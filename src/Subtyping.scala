import scala.collection.immutable._
import scala.io.Source
import java.io._
import java.time._
import sys.process._

object Subtyping
{
  val limit = 64
  val debug = false
  val path = 1
  val k = 1

  def main(args: Array[String]) =
  {
    try 
    {
      val source = Source.fromFile("benchmarks.txt")
      for (line <- source.getLines())
      {
        if (line.startsWith("%")) then		// comment out some benchmarks
          ;
        else
        {
          val fields = line.replaceAll(" ", "").split(",")
          val subfile = fields(0)
          val superfile = fields(1)
          val result = fields(2)

          val start_parse = System.nanoTime
          val subtype = Graph.reader("multi-party-benchmarks/" + subfile + ".txt").get
          val supertype = Graph.reader("multi-party-benchmarks/" + superfile + ".txt").get
          val end_parse = System.nanoTime
          val parse_duration = (end_parse - start_parse) / 1e6d
          println("subtype, supertype, parse = " + subfile + ", " + superfile + ", " + parse_duration.round + "ms")
       
          val start = System.nanoTime
          val check = is_subtype(subtype, supertype, k, path, debug)
          val middle = System.nanoTime
          val check_dual = if check._1.isDefined then (None, 0, None) else is_subtype_dual(subtype, supertype, k, path, debug)
          val end = System.nanoTime

          assert((check._1.isDefined || check_dual._1.isDefined).toString.equals(result))

          val duration = (middle - start) / 1e6d
          val duration_dual = (end - middle) / 1e6d

          println(subfile + " < " + superfile + ":\t(" + check._1.isDefined + ", " + check_dual._1.isDefined + ") in " + check._2 + "+" + check_dual._2 +
                "steps and " + duration.round + "+" + duration_dual.round + "ms")

          val certificates = "./certificates"
          val dir = new File(certificates)          
          if dir.mkdir() then println("creating directory " + dir)

          val problem = "./certificates/" + subfile + "-" + superfile          
          val subdir = new File(problem)          
          if subdir.mkdir() then println("creating subdirectory " + subdir)
           
          val auto_latex = false
          val sim = if check._1.isDefined then check._1.get else check_dual._1.get
          val delay = if check._1.isDefined then check._3.get else check_dual._3.get

          for (index <- sim.keys)
          { 
            Graph.latex(sim(index), problem + "/sim-" + index.reverse.mkString("-"))
            if auto_latex then ("pdflatex " + problem + "/sim-" + index.reverse.mkString("-") + ".tex") . !
          }

          Graph.latex(subtype, problem + "/subtype") 
          Graph.latex(Graph.resetCo(supertype), problem + "/supertype") 
          latex_env(delay, problem + "/env")

          if auto_latex then
          {
            ("pdflatex " + problem + "/subtype.tex") . !
            ("pdflatex " + problem + "/supertype.tex") . !
            ("pdflatex " + problem + "/env.tex") . !
          }

        }
      }
      source.close() 
    }
    catch
    {
      case e: FileNotFoundException => println("Could not open: " + e.getMessage)
      case e: ArithmeticException   => println("Oh dear: " + e.getMessage)
    }
  }

  def is_subtype_dual(subtype: Node, supertype: Node, degree: Int, path: Int, debug: Boolean = false) =
    is_subtype(Graph.dualise(supertype), Graph.dualise(subtype), degree, path, debug)
  
  def is_subtype(subtype: Node, supertype: Node, degree: Int, path: Int, debug: Boolean = false) = // parameter is the stats on the fixpoint algorithm
  {
    assert(Graph.is_well_formed_type(subtype))
    assert(Graph.is_well_formed_type(supertype))

    val co_supertype = Graph.resetCo(supertype)
    val wp = Graph.widening_points_path_sensitivity(subtype, path)

    if (debug)
    {
      println("path, widening_points = " + path + ", " + wp)
      Graph.latex(subtype, "subtype") 
      Graph.latex(co_supertype, "supertype") 
    }

    buildSimGraph(List(List(subtype)), wp, ListMap(List(subtype.id) -> co_supertype), Map.empty, Map.empty, degree, path, 0, debug)
  }

  def buildSimGraph(todo: List[List[Node]], wp: Set[List[Int]], sim: ListMap[List[Int], Node], env: Map[List[Int], Set[String]], delay: Map[List[Int], Set[String]],
                    degree: Int, path: Int, loop: Int, debug: Boolean = false): (Option[Map[List[Int], Node]], Int, Option[Map[List[Int], Set[String]]]) =
  {
 
    if (loop >= limit) then throw new ArithmeticException("exceeded loop limit " + loop)

    if (debug)
    {
      println()
      println("loop   = " + loop)
      println("todo   = " + todo.map(nodes => nodes.map(node => node.id)))
      println("wp     = " + wp)
      println("sim    = " + sim.toList.map((key, node) => (key, node.id)))
      println("env    = " + env)
      println("delay  = " + delay)
    }

    if (todo.isEmpty) (Some(sim), loop, Some(delay))
    else
    {
      val nodes = todo.head
      val ids = nodes.map(node => node.id)

      nodes.head match
      {
        case Branch(dir, role, cases) =>
        {
          val labels = cases.keys.toList
          val derivs = labels.map(label => Derivative.derivative(dir, role, label, sim(ids), degree, loop))

          if (debug)
          {
            Graph.latex(sim(ids), "sim--" + loop + "--" + ids.mkString("-"))
            //println("derivs = " + derivs.map(deriv => deriv.isDefined))
          }

          if dir && derivs.exists(deriv => deriv.isEmpty) then		        					// send
          {
            val label = (labels zip derivs).find((label, deriv) => deriv.isEmpty).get._1
            if (debug) println("send derivative failed on " + ids.mkString("-") + " for " + label)
            (None, loop, None)
          }
          else if !dir && derivs.forall(deriv => deriv.isEmpty) then							// recv
          {
            if (debug) println("recv derivative failed on " + ids.mkString("-") + " for all " + labels)
            (None, loop, None)
          }
          else if !dir && !Derivative.recv_coverage(sim(ids), role, labels) then					// recv coverage
          {
            if (debug) println("recv coverage failed on " + ids.mkString("-") + " for all " + labels)
            (None, loop, None)
          }
          else if env.contains(ids) && !Graph.first_actions(sim(ids)).subsetOf(env(ids)) then
          {
            if (debug)
            {
              println("ids                     = " + ids)
              println("first_actions(sim(ids)) = " + Graph.first_actions(sim(ids)))
              println("env(ids))               = " + env(ids))
            }
            (None, loop, None)												// violation of progress condition
          }
          else
          {
            val update = (labels zip derivs).collect{ case (label, deriv) if deriv.isDefined => (cases(label).deref, deriv.get) }
            val change = update.toList.filterNot((node, deriv) => sim.contains(node.id::ids.take(path-1)) && Graph.subset(deriv, sim(node.id::ids.take(path-1))))

            if (debug)
            {
              println("labels = " + labels)
              println("update = " + update.map((node, deriv) => node.id))
              println("change = " + change.map((node, deriv) => node.id))
            }

            val new_todo  = work_merge(todo.tail, change.map((node, deriv) => node::nodes.take(path-1)))
            val new_sim   = graph_merge(sim, wp, ListMap.empty ++ change.map((node, deriv) => (node.id::ids.take(path-1), deriv)), debug)
            val new_env   = env_merge(env.updated(ids, Set.empty), Graph.action(dir, role))
            val new_delay = if env.contains(ids) then delay + (ids -> env(ids)) else delay

            buildSimGraph(new_todo, wp, new_sim, new_env, new_delay, degree, path, loop + 1, debug) 
          }
        }
        case End() => 
        {
          if Graph.subset(sim(ids), nodes.head) then buildSimGraph(todo.tail, wp, sim, env, delay, degree, path, loop + 1, debug) else (None, loop, None)
        }
        case _ => assert(false)
      }
    }
  }

  def env_merge(env: Map[List[Int], Set[String]], action: String) =
  {
    Map.empty ++ env.keys.map(id => id -> env(id).incl(action))
  }

  def work_merge(old_nodes: List[List[Node]], new_nodes: List[List[Node]], dfs: Boolean = true): List[List[Node]] =
  {
    if (dfs) then new_nodes.concat(old_nodes.filterNot(old_node => new_nodes.exists(new_node => old_node == new_node)))
    else work_merge(new_nodes, old_nodes, !dfs)
  }

  def graph_merge(sim1: ListMap[List[Int], Node], wp: Set[List[Int]], sim2: ListMap[List[Int], Node], debug: Boolean = false): ListMap[List[Int], Node] =
  {
    val keys = (sim1.keySet ++ sim2.keySet).toList	// toList to necessary to avoid HashSets

    val nodes = keys.map(key => if wp.contains(key) && sim1.contains(key) && sim2.contains(key) then
                                  Graph.widen44(Graph.union(sim1(key), sim2(key)), 1)
                                else if sim2.contains(key) then
                                  sim2.apply(key)
                                else
                                  sim1.apply(key))

    ListMap.empty ++ (keys zip nodes)
  }

  def latex_env(env: Map[List[Int], Set[String]], file: String): Unit =
  {
    val wr = new BufferedWriter(new FileWriter(file + ".tex"))

    wr.write("\\documentclass{article}\n")
    wr.write("\\usepackage{a4wide}\n")
    wr.write("\\usepackage{fancyhdr}\n")
    wr.write("\\usepackage{datetime}\n")

    wr.write("\\lhead{" + file + ".tex}\n") 
    wr.write("\\rhead{" + LocalTime.now + " on " + LocalDate.now + "}\n")
    wr.write("\\fancyfoot{}\n")

    wr.write("\\begin{document}\n")
    wr.write("\\thispagestyle{fancy}\n")
    wr.write("$\\Gamma'(n)$ records $\\Gamma(n)$ when node $n$ was last reached in the simulation\n")
    wr.write("\\begin{center}\n")
    wr.write("\\[ \\Gamma' = \n")
    if env.isEmpty then
    {
      wr.write("\\emptyset")
    }
    else
    {
      wr.write("\\left\\{\\begin{array}{@{}r@{\\;}c@{\\;}l@{}}\n")
      for (index <- env.keys)
      {
        wr.write(index.reverse.mkString("-") + " & \\mapsto & \\{" + env(index).toList.mkString(", ") + "\\}\\\\\n")
      }
      wr.write("\\end{array}\\right\\}\n")
    }
    wr.write("\\]\n")
    wr.write("\\end{center}\n")
    wr.write("\\end{document}\n")
    wr.close()
  }

}
