import java.io._
import java.time._
import scala.collection.mutable.HashSet
import scala.collection.mutable.HashMap
import scala.collection.immutable.ListSet
import scala.annotation.tailrec

class Graph(root: Node) 
{
  def get_root:Node = root

  def subset(that: Graph) = Graph.subset(root, that.get_root)

  override def toString: String = root.toString
}

object Graph
{
  def main(args: Array[String]) =
  {
    val root1 = Graph.reader("multi-party-benchmarks/murgia-t.txt").get
    val root2 = Graph.reader("multi-party-benchmarks/murgia-q.txt").get

    val cycles1 = widening_points(root1)
    val cycles2 = widening_points(root2)

    clear_log
    subtype(true, root1, root2, cycles1, cycles2, 10)
  } 

  def subtype(send: Boolean, root1: Node, root2: Node, cycles1: Set[Int], cycles2: Set[Int], stop: Int): Unit =
  {
    graph_log(root1) 
    graph_log(root2) 
    append_log("subtype(" + send + ", node-" + root1.id + ", node-" + root2.id + ", " + stop + ")")

    val depth = 2

    val actions1 = first_actions(root1)
    val actions2 = first_actions(root2)

    val dirs1: Set[Boolean] = actions1.foldLeft(Set.empty)((acc, tuple) => acc.incl(tuple._1))
    val dirs2: Set[Boolean] = actions2.foldLeft(Set.empty)((acc, tuple) => acc.incl(tuple._1))

    assert (dirs1.size == 1)
    assert (dirs2.size == 1)

    val dir1 = dirs1.head
    val dir2 = dirs2.head

    val recv = !send
    val can_send = dir1
    val can_recv = !dir2

    if (send && can_send || !can_recv)
    {
      assert (actions1.size == 1)
      val role = actions1.head._2
      val label = actions1.head._3
      println("send = " + role + "!" + label)
      val deriv = send_derivative(role, label, root2, depth)
      assert (deriv.isDefined)

      graph_log(deriv.get) 
      append_log("send_derivative(" + role + ", " + label + ", node" + root2.id + ", " + depth + ") = node" + deriv.get.id)

      if (stop > 0) subtype(!(send && can_send), root1, deriv.get, cycles1, cycles2, stop - 1)
    }
    else if (recv && can_recv || !can_send)
    {
      assert (actions2.size == 1)
      val role = actions2.head._2
      val label = actions2.head._3
      println("recv = " + role + "?" + label)
      val deriv = recv_derivative(role, label, root1, depth)
      assert (deriv.isDefined)

      graph_log(deriv.get) 
      append_log("recv_derivative(" + role + ", " + label + ", node" + root1.id + ", " + depth + ") = node" + deriv.get.id)
    
      if (stop > 0) subtype(!(recv && can_recv), deriv.get, root2, cycles1, cycles2, stop - 1)
    }
    else assert(false)
  } 

  def apply(root: Node): Graph = new Graph(root)
 
  /* this can be generalised by adapting the table-filling algorithm on page 157 to tree automata */ 
  def subset(node1: Node, node2: Node): Boolean =
  {
    assert (is_normalised(node2)) 
    subset(node1, node2, Nil)
  }
  
  def subset(node1: Node, node2: Node, dejavu: List[(Int, Int)]): Boolean = 
  {
    if dejavu.contains((node1.id, node2.id)) then true
    else
    {
      val new_dejavu = dejavu.appended((node1.id, node2.id))
      (node1, node2) match 
      {
        case (Hole(node), _)            => subset(node, node2, new_dejavu)
        case (_, Hole(node))            => subset(node1, node, new_dejavu)
        case (End(), End())             => true
        case (Or(cases: List[Node]), _) => 
        {
          cases.foldLeft(true)((acc, node) => acc && subset(node, node2, new_dejavu))
        }
        case (_, Or(cases: List[node])) =>
        {
          cases.foldLeft(false)((acc, node) => acc || subset(node1, node, new_dejavu))
        } 
        case (Branch(dir1: Boolean, role1: String, cases1: Map[String, Node]), Branch(dir2: Boolean, role2: String, cases2: Map[String, Node])) =>
        {
          if (!dir1.equals(dir2) || !role1.equals(role2)) then false
          else 
          {
            val keys1 = cases1.keySet
            val keys2 = cases2.keySet
            if !keys1.subsetOf(keys2) then false
            else if !keys2.subsetOf(keys1) then false
            else 
            {
              val labels = keys1.toList
              labels.foldLeft(true)((acc, label) => acc && subset(cases1.get(label).get, cases2.get(label).get, new_dejavu))
            }
          }
        }
        case (_, _) => false
      }
    }
  } 

  def merge(root: Node, equivs: List[List[Node]]) = normalise(List(root), equivs)
  
  def union(node1: Node, node2: Node) = normalise(List(node1, node2)) 

  def normalise(node: Node): Node = 
  {
    if (is_normalised(node)) then node else
    {
      val norm = normalise(List(node))
      assert (is_normalised(norm))
      norm
    }
  }

  def normalise(disjuncts: List[Node], equivs: List[List[Node]] = Nil, dejavu: Map[Set[Int], Node] = Map.empty): Node = 
  {
    // println("dejavu = " + dejavu.keySet)
    val nodes = normalise_contract(normalise_expand(disjuncts, equivs), Nil)
    
    if (nodes.size == 1 && is_normalised(nodes.head) && equivs.isEmpty) then duplicate(nodes.head) /* ensure absence of sharing */
    else
    {
      val key = nodes.map(node => node.id).toSet

      if (dejavu.contains(key)) then dejavu.apply(key)
      else 
      {
        val hole = Hole()  
        val new_dejavu = dejavu + (key -> hole)
    
        val groups = normalise_divvy(nodes)

        val normalised_groups = groups.map(group => normalise_group(group, equivs, new_dejavu))
        hole.set(if (normalised_groups.size == 1) normalised_groups.head else Or.apply(normalised_groups))
      
        hole 
      }
    }
  }

  def filter_equivs(equivs: List[List[Node]], target: Node, residual: List[List[Node]] = Nil): Option[(List[Node], List[List[Node]])] = equivs match
  {
    case Nil => None
    case equiv::equivs => if equiv.exists(node => node.id == target.id) then Some(equiv, equivs.concat(residual)) else filter_equivs(equivs, target, equiv::residual)
  }

  def normalise_expand(nodes: List[Node], equivs: List[List[Node]]): List[Node] = nodes match
  {
    case Nil         => Nil
    case node::nodes => filter_equivs(equivs, node) match
    {
      case None                  => normalise_expand_node(node::nodes, equivs)
      case Some(equiv, residual) => normalise_expand_node(equiv.concat(nodes), residual) 
    }
  }

  def normalise_expand_node(nodes: List[Node], equivs: List[List[Node]]): List[Node] = nodes match
  {
    case Nil                => Nil
    case Hole(hole)::nodes  => normalise_expand(hole::nodes, equivs) 
    case Or(cases)::nodes   => normalise_expand(cases.concat(nodes), equivs)
    case node::nodes        => node::normalise_expand(nodes, equivs)
  } 

  def normalise_contract(nodes: List[Node], ids: List[Int]): List[Node] = nodes match
  {
    case Nil => Nil
    case node::nodes => if (ids.contains(node.id)) then normalise_contract(nodes, ids) else node::normalise_contract(nodes, node.id::ids)
  } 

  def normalise_divvy(nodes: List[Node]): List[List[Node]] = nodes match
  {
    case Nil => Nil
    case node::nodes => normalise_divvy(nodes, Nil, List(node))
  }
  
  def normalise_divvy(nodes: List[Node], residual: List[Node], group: List[Node]): List[List[Node]] = 
  {
    (nodes, group) match
    {
      case (Nil, _)                               => group::normalise_divvy(residual)
      case (_, Nil)                               => assert(false)
      case (node::nodes, node_group::nodes_group) =>
      {
        val cmp = node.compare(node_group)
        if (cmp == 0) normalise_divvy(nodes, residual, group.appended(node)) else normalise_divvy(nodes, residual.appended(node), group)
      } 
    }
  } 

  def normalise_group(nodes: List[Node], equivs: List[List[Node]], dejavu: Map[Set[Int], Node]): Node = 
  {
    if (nodes.size == 1 && equivs.isEmpty && is_normalised(nodes.head)) then duplicate(nodes.head) /* ensure absence of sharing */
    else nodes match
    {
      case Nil => assert(false)
      case node::rest => node match
      {
        case End() => 
        {
          assert(normalise_end(rest))
          node
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) => 
        {
          val labels = cases.keySet.toList
          val norms = labels.map(label => normalise(normalise_branch(nodes, label), equivs, dejavu))
          Branch.apply(dir, role, labels zip norms)
        }
        case _ => assert(false)
      }
    }
  }

  def normalise_end(nodes: List[Node]): Boolean = nodes match
  {
    case Nil         => true
    case End()::rest => normalise_end(rest)
    case _           => false
  }

  def normalise_branch(nodes: List[Node], label: String): List[Node] = nodes match
  {
    case Nil => Nil
    case Branch(dir: Boolean, role: String, cases: Map[String, Node])::rest => cases.apply(label)::normalise_branch(rest, label)
    case _ => assert(false)
  }

  def duplicate(root: Node, dejavu: Map[Int, Node] = Map.empty): Node =
  {
    if (dejavu.contains(root.id)) dejavu.apply(root.id)
    else
    {
      val hole = Hole()  
      val new_dejavu = dejavu + (root.id -> hole)

      val dup = root match
      {
        case End() => End.apply
        case Hole(node) => duplicate(node, new_dejavu)
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) => 
        {
          val labels = cases.keySet.toList
          val map = labels.map(label => (label, duplicate(cases.apply(label), new_dejavu)))
          Branch.apply(dir, role, map)
        }
        case Or(cases: List[Node]) => 
        {
          val nodes = cases.map(node => duplicate(node, new_dejavu))
          Or.apply(nodes)
        }
      }

      hole.set(dup)
      dup
    }
  }

  def send_derivative(role: String, label: String, node: Node, degree: Int): Option[Node] =
  {
    val deriv = Delta(role, label, node, degree, Map.empty)
    deriv match
    {
      case Maybe(None) => None
      case _    => Some(normalise(derivative_trim(deriv)))
    }
  }
  
  def recv_derivative(role: String, label: String, node: Node, degree: Int): Option[Node] =
  {
    val deriv = delta(false, role, label, node, degree, Map.empty)
    deriv match
    {
      case Maybe(None) => None
      case _    => Some(normalise(derivative_trim(deriv)))
    }
  }

  def depth_indent(depth: Int): Unit = for (i <- (1 to depth)) print("  ")
  
  def Delta(role: String, label: String, node: Node, degree: Int, dejavu: Map[Int, Node]): Maybe = 
  {
    /* println("node, dejavu.keySet = " + node + ", " + dejavu.keySet) */

    if (!is_disjunctive(node))
    {
      val deriv = Delta_degree(role, label, node, degree, Nil)
      Maybe.apply(deriv)
    }
    else if (dejavu.contains(node.id)) Maybe.apply(Some(dejavu.get(node.id).get))
    else node match
    { 
      case Hole(node) => Delta(role, label, node, degree, dejavu)
      case Or(cases) => 
      {
        val maybe = Maybe()  
        val new_dejavu = dejavu + (node.id -> maybe)
    
        val derivs = cases.map(node => Delta(role, label, node, degree, new_dejavu))

        /* println("or       = " + node)
        println("or cases = " + derivs.map(deriv => deriv.isNone)) */

        val deriv = if (derivs.foldLeft(false)((acc, deriv) => acc || deriv.isNone)) None else Some(Or.apply(derivs))
         
        maybe.set(deriv)
        maybe
      }
      case Branch(br_dir: Boolean, br_role: String, cases: Map[String, Node]) =>
      {
        val maybe = Maybe()  
        val new_dejavu = dejavu + (node.id -> maybe)

        val deriv: Option[Node] = if (true == br_dir)
        {
          if (role.equals(br_role))
          {
            if (!cases.contains(label)) None else Some(cases.get(label).get)
          }
          else 
          {
            val br_labels = cases.keySet.toList
            val nodes = br_labels.map(l => cases.get(l).get)
            val derivs = br_labels.map(br_label => Delta(role, label, cases.get(br_label).get, degree, new_dejavu))

            val map = (br_labels zip derivs).filter((label, deriv) => !deriv.isNone)
            if (map.isEmpty) None else Some(Branch.apply(br_dir, br_role, map)) 
          }
        }
        else
        {
          val br_labels = cases.keySet.toList
          val derivs = br_labels.map(br_label => Delta(role, label, cases.get(br_label).get, degree, new_dejavu)) 
          /* if derivs.contains(None) then None else Some(Branch.apply(br_dir, br_role, br_labels zip (derivs.flatten))) */
          
          val map = (br_labels zip derivs).filter((label, deriv) => !deriv.isNone)
          Some(Branch.apply(br_dir, br_role, map))
        }

        maybe.set(deriv) 
        maybe
      }
      case End() => Maybe.apply(None)
    }
  }

  def Delta_degree(role: String, label: String, node: Node, degree: Int, branch: List[Int]): Option[Node] = 
  {
    if (branch.count(id => id == node.id) >= degree) then None
    else
    {
      val new_branch = branch.appended(node.id)
      node match
      { 
        case Hole(node) => Delta_degree(role, label, node, degree, new_branch)
        case Or(cases)  => assert(false)
        case Branch(br_dir: Boolean, br_role: String, cases: Map[String, Node]) =>
        {
          if (true == br_dir)
          {
            if (role.equals(br_role))
            {
              if (!cases.contains(label)) None else Some(cases.get(label).get)
            }
            else 
            {
              val br_labels = cases.keySet.toList
              val derivs = br_labels.map(br_label => Delta_degree(role, label, cases.get(br_label).get, degree, new_branch))
              val map = (br_labels zip derivs).filter((label, deriv) => deriv.isDefined).map((label, deriv) => (label, deriv.get))
              if (map.isEmpty) None else Some(Branch.apply(br_dir, br_role, map))
            }
          }
          else
          {
            val br_labels = cases.keySet.toList
            val derivs = br_labels.map(br_label => Delta_degree(role, label, cases.get(br_label).get, degree, new_branch))
            if derivs.contains(None) then None else Some(Branch.apply(br_dir, br_role, br_labels zip (derivs.flatten)))
          }
        }
        case End() => None
      }
    }
  }

  def delta(dir: Boolean, role: String, label: String, node: Node, degree: Int, dejavu: Map[Int, Node]): Maybe = 
  {
    /* println("node, dejavu.keySet = " + node + ", " + dejavu.keySet) */

    if (!is_disjunctive(node))
    {
      val deriv = delta_degree(dir, role, label, node, degree, Nil)
      Maybe.apply(deriv)
    }
    else if (dejavu.contains(node.id)) Maybe.apply(Some(dejavu.get(node.id).get))
    else node match
    { 
      case Hole(node) => delta(dir, role, label, node, degree, dejavu)
      case Or(cases) => 
      {
        val maybe = Maybe()  
        val new_dejavu = dejavu + (node.id -> maybe)
    
        val derivs = cases.map(node => delta(dir, role, label, node, degree, new_dejavu))

        /* println("or       = " + node)
        println("or cases = " + derivs.map(deriv => deriv.isNone)) */

        val deriv = if (derivs.foldLeft(false)((acc, deriv) => acc || deriv.isNone)) None else Some(Or.apply(derivs))
         
        maybe.set(deriv)
        maybe
      }
      case Branch(br_dir: Boolean, br_role: String, cases: Map[String, Node]) =>
      {
        val maybe = Maybe()  
        val new_dejavu = dejavu + (node.id -> maybe)

        val deriv: Option[Node] = if (dir == br_dir)
        {
          if (role.equals(br_role))
          {
            if (!cases.contains(label)) None else Some(cases.get(label).get)
          }
          else 
          {
            val br_labels = cases.keySet.toList
            val nodes = br_labels.map(l => cases.get(l).get)
            val derivs = br_labels.map(br_label => delta(dir, role, label, cases.get(br_label).get, degree, new_dejavu))

            val map = (br_labels zip derivs).filter((label, deriv) => !deriv.isNone)
            if (map.isEmpty) None else Some(Branch.apply(br_dir, br_role, map)) 
          }
        }
        else
        {
          val br_labels = cases.keySet.toList
          val derivs = br_labels.map(br_label => delta(dir, role, label, cases.get(br_label).get, degree, new_dejavu)) 
          /* if derivs.contains(None) then None else Some(Branch.apply(br_dir, br_role, br_labels zip (derivs.flatten))) */
          
          val map = (br_labels zip derivs).filter((label, deriv) => !deriv.isNone)
          Some(Branch.apply(br_dir, br_role, map))
        }

        maybe.set(deriv) 
        maybe
      }
      case End() => Maybe.apply(None)
    }
  }

  def delta_degree(dir: Boolean, role: String, label: String, node: Node, degree: Int, branch: List[Int]): Option[Node] = 
  {
    if (branch.count(id => id == node.id) >= degree) then None
    else
    {
      val new_branch = branch.appended(node.id)
      node match
      { 
        case Hole(node) => delta_degree(dir, role, label, node, degree, new_branch)
        case Or(cases)  => assert(false)
        case Branch(br_dir: Boolean, br_role: String, cases: Map[String, Node]) =>
        {
          if (dir == br_dir)
          {
            if (role.equals(br_role))
            {
              if (!cases.contains(label)) None else Some(cases.get(label).get)
            }
            else 
            {
              val br_labels = cases.keySet.toList
              val derivs = br_labels.map(br_label => delta_degree(dir, role, label, cases.get(br_label).get, degree, new_branch))
              val map = (br_labels zip derivs).filter((label, deriv) => deriv.isDefined).map((label, deriv) => (label, deriv.get))
              if (map.isEmpty) None else Some(Branch.apply(br_dir, br_role, map))
            }
          }
          else
          {
            val br_labels = cases.keySet.toList
            val derivs = br_labels.map(br_label => delta_degree(dir, role, label, cases.get(br_label).get, degree, new_branch))
            if derivs.contains(None) then None else Some(Branch.apply(br_dir, br_role, br_labels zip (derivs.flatten)))
          }
        }
        case End() => None
      }
    }
  }




  def derivative_trim(node: Node, dejavu: Map[Int, Node] = Map.empty): Node = 
  {
    //println("dejavu = " + dejavu)
    if (dejavu.contains(node.id))
    {
      // println("match node.id = " + node.id)
      // val trim = dejavu.get(node.id).get
      val trim = dejavu.apply(node.id)
      assert (trim != null)
      trim
    }
    else
    {
      val hole = Hole()  
      val new_dejavu = dejavu + (node.id -> hole)

      val deriv = node match
      { 
        case Maybe(None)       => assert(false) 
        case Maybe(Some(node)) => derivative_trim(node, dejavu) 
        case Hole(node)        => derivative_trim(node, dejavu)
        case Or(cases)         => 
        {
          val derivs = cases.map(node => derivative_trim(node, new_dejavu))
          Or.apply(derivs)
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          val labels = cases.keySet.toList
          val derivs = labels.map(label => derivative_trim(cases.apply(label), new_dejavu))
          Branch.apply(dir, role, labels zip derivs)
        }
        case End() => node
      }
      hole.set(deriv) 
      hole
    }
  }







  def tree_width(node: Node): Int = tree_width(node, Nil)

  def tree_width(root: Node, branch: List[Int]): Int =
  {
    if (branch.contains(root.id)) then 0
    else
    {
      val new_branch = branch.appended(root.id)
      root match
      {
        case Hole(node) => tree_width(node, new_branch)
        case End()      => 0
        case Or(cases)  => cases.foldLeft(-1)((acc, node) => acc + 1 + tree_width(node, new_branch))
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          val labels = cases.keySet.toList
          labels.foldLeft(-1)((acc, label) => acc + 1 + tree_width(cases.apply(label), new_branch))
        }
      }
    }
  }

  def latex(root: Node, file: String): Unit =
  {
    val wr = new BufferedWriter(new FileWriter(file + ".tex"))

    wr.write("\\documentclass{article}\n")
    wr.write("\\usepackage{a4wide}\n")
    wr.write("\\usepackage{tikz}\n")
    wr.write("\\usepackage{ifthen}\n")
    wr.write("\\usetikzlibrary{automata}\n")
    wr.write("\\usepackage{datetime}\n")

    wr.write("\\title{" + file + ".tex}\n") 
    wr.write("\\author{subtyper@kent.ac.uk}\n")
    wr.write("\\date{" + LocalTime.now + " on " + LocalDate.now + "}\n")

    wr.write("\\begin{document}\n")
    wr.write("\\maketitle\n")
    wr.write("\\newif\\ifntiny\n")
    wr.write("\\ntinyfalse\n")
    wr.write("%\\ntinytrue\n")

    wr.write("\\thispagestyle{empty}\n")

    wr.write("\\begin{center}\n")
    wr.write("\\resizebox{!}{0.25\\textheight}{\n")
    wr.write("\\begin{tabular}{c}\n")
    tikz_picture(root, wr)
    wr.write("\\end{tabular}}\n")
    wr.write("\\end{center}\n")

    wr.write("\\end{document}\n")
    wr.close()
  }

  def tikz_picture(root: Node): String = 
  {
    val map = raw_nodes(root)

    var sb = new StringBuilder()

    sb ++= "\\begin{tikzpicture}[rotate = 0]\n"
    sb ++= "%\\begin{tikzpicture}[rotate = 90]\n"
    sb ++= "\\tikzset{initial text=$ $}\n\n"
    
    sb ++= tikz_nodes(map) + "\n"

    sb ++= tikz_edges(root, map) + "\n"

    sb ++= "\\end{tikzpicture}\n"
    sb.toString   
  }

  def tikz_picture(root: Node, wr: BufferedWriter) = 
  {
    wr.write("\\begin{tikzpicture}[rotate = 0]\n")
    wr.write("%\\begin{tikzpicture}[rotate = 90]\n")
    wr.write("\\tikzset{initial text=$ $}\n\n")
    
    val map = raw_nodes(root)
    tikz_nodes(map, wr) 
    wr.write("\n")
    tikz_edges(root, map, wr)
    wr.write("\n")
    wr.write("\\end{tikzpicture}\n")
  }

  def tikz_nodes(map: Map[Int, (Int, Int, String)]): String = 
  {
    var sb = new StringBuilder()
    for ((id, triple) <- map.toList)
    {
      val triple = map.apply(id)
      val x = triple._1
      val y = triple._2
      val label = triple._3
      sb ++= "\\node[" + (if (y == 0) then "initial, state" else "state") + "]"
      sb ++= " at " + (x, y) + " (n" + id + ") {$" + label + "$\\,\\ifntiny{\\tiny " + id + "}\\fi};\n"
    }
    sb.toString
  }

  def tikz_nodes(map: Map[Int, (Int, Int, String)], wr: BufferedWriter) = 
  {
    for ((id, triple) <- map.toList)
    {
      val triple = map.apply(id)
      val x = triple._1
      val y = triple._2
      val label = triple._3
      wr.write("\\node[" + (if (y == 0) then "initial, state" else "state") + "]")
      wr.write(" at " + (x, y) + " (n" + id + ") {$" + label + "$\\,\\ifntiny{\\tiny " + id + "}\\fi};\n")
    }
  }

  def raw_nodes(root: Node): Map[Int, (Int, Int, String)] = raw_nodes(root, 0, 0, Nil)._2

  def raw_nodes(root: Node, x: Int, y: Int, branch: List[Int]): (Int, Map[Int, (Int, Int, String)]) =
  {
    if (branch.contains(root.id)) then (x, Map.empty)
    else
    {
      val new_branch = branch.appended(root.id)
      root match
      {
        // case Maybe(node) => raw_nodes(node.get, x, y, new_branch)  /* extra for debugging */
        case Hole(node) => raw_nodes(node, x, y, new_branch)
        case End()      => (x, Map(root.id -> (x, y, "end")))
        case Or(cases: List[Node]) =>
        {
          val nodes = cases.map(node => node.deref).filter(node => !new_branch.contains(node.id))

          var new_x = x
          var new_log: Map[Int, (Int, Int, String)] = Map.empty
          var more = 0
          for (node <- nodes)
          {
            val pair = raw_nodes(node, new_x + more, y - 2, new_branch) 
            new_x = pair._1 
            new_log = new_log ++ pair._2
            more = 2
          }
          val middle = (x + new_x) / 2
          (new_x, new_log + (root.id -> (middle, y, Node.tikz_union)))
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          val labels = cases.keySet.toList.sorted
          val nodes = labels.map(label => cases.apply(label).deref).filter(node => !new_branch.contains(node.id))

          var new_x = x
          var new_log: Map[Int, (Int, Int, String)] = Map.empty
          var more = 0
          for (node <- nodes)
          {
            val pair = raw_nodes(node, new_x + more, y - 2, new_branch) 
            new_x = pair._1 
            new_log = new_log ++ pair._2
            more = 2
          }
          val middle = (x + new_x) / 2
          (new_x, new_log + (root.id -> (middle, y, role + (if (dir) then "!" else "?"))))
        }
      }
    }
  }

  def tikz_edges(root: Node, map: Map[Int, (Int, Int, String)]): String =
  {
    val triples = raw_edges(root, Nil)
    var sb = new StringBuilder()
    for ((id_from, txt, id_to) <- triples)
    {
      sb ++= "\\draw[->, thick] (n" + id_from + ") edge " 

      val x_from = map.apply(id_from)._1
      val x_to = map.apply(id_to)._1

      val y_from = map.apply(id_from)._2
      val y_to = map.apply(id_to)._2

      if (y_from > y_to) sb ++= "[left]" 
      else if (y_from == y_to) sb ++= "[above, loop left]"
      else if (x_from > x_to) sb ++= "[left, bend left]"
      else sb ++= "[right, bend right]"
      sb ++= " node {" + txt + "} (n" + id_to + ");\n"
    }
    sb.toString
  }

  def tikz_edges(root: Node, map: Map[Int, (Int, Int, String)], wr: BufferedWriter) =
  {
    val triples = raw_edges(root, Nil)
    for ((id_from, txt, id_to) <- triples)
    {
      wr.write("\\draw[->, thick] (n" + id_from + ") edge ")

      val x_from = map.apply(id_from)._1
      val x_to = map.apply(id_to)._1

      val y_from = map.apply(id_from)._2
      val y_to = map.apply(id_to)._2

      if (y_from > y_to) wr.write("[left]")
      else if (y_from == y_to) wr.write("[above, loop left]")
      else if (x_from > x_to) wr.write("[left, bend left]")
      else wr.write("[right, bend right]")
      wr.write(" node {" + txt + "} (n" + id_to + ");\n")
    }
  }

  def raw_edges(root: Node, branch: List[Int]): List[(Int, String, Int)] =
  {
    if (branch.contains(root.id)) then Nil
    else
    {
      val new_branch = branch.appended(root.id)
      root match
      {
        // case Maybe(node) => raw_edges(node.get, new_branch)   /* for debugging */
        case Hole(node) => raw_edges(node, new_branch)
        case End()      => Nil
        case Or(cases: List[Node]) =>
        {
          val nodes = cases.map(node => node.deref)
          nodes.foldLeft(nodes.map(node => (root.id, "", node.id)))( (acc, node) => acc.concat(raw_edges(node, new_branch)))
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          val labels = cases.keySet.toList
          val nodes = labels.map(label => cases.apply(label).deref)
          val seed = (labels zip nodes).map((label, node) => (root.id, label, node.id))

          nodes.foldLeft(seed)((acc, node) => acc.concat(raw_edges(node, new_branch)))
        }
      }
    }
  }

  def depth(root: Node, target: Node, branch: List[Node] = Nil, expect_or: Int = 1): Int  = 
  {
    if (root == target) root match
    {
      case Or(_)           => 0
      case Branch(_, _, _) => expect_or
      case End()           => expect_or
      case _               => assert(false)
    }
    else if branch.contains(root) then -1
    else
    {  
      val new_branch = branch.appended(root)
      root match 
      {
        case Hole(root) => depth(root, target, new_branch, expect_or)
        case Or(cases)  => 
        {
          val depths = cases.map(node => depth(node, target, new_branch, 0)).filter(depth => depth >= 0)
          if (depths.isEmpty) -1 else depths.foldLeft(0)((acc, depth) => Math.max(acc, depth)) 
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          val labels = cases.keySet.toList
          val depths = labels.map(label => depth(cases.apply(label), target, new_branch, 1)).filter(depth => depth >= 0)
          if (depths.isEmpty) -1 else 1 + expect_or + depths.foldLeft(0)((acc, depth) => Math.max(acc, depth))
        }
        case End()      => -1
      }
    }
  }

  def is_normalised(node: Node, branch: List[Int] = Nil): Boolean = 
  {
    if branch.contains(node.id) then true
    else
    {  
      val new_branch = branch.appended(node.id)
      node match 
      {
        case Hole(node) => is_normalised(node, new_branch)
        case Or(cases) =>
        {
          /* val filtered_cases = cases.filter(node => is_disjunctive(node))
          val keys = filtered_cases.map(node => node.key) */
          val keys = cases.map(node => node.key) 
          if (keys.exists(key => key.equals("or"))) false
          else cases.foldLeft(keys.size == keys.distinct.size)((acc, node) => acc && is_normalised(node, new_branch))
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          cases.keySet.toList.foldLeft(true)((acc, label) => acc && is_normalised(cases.get(label).get, new_branch))
        }
        case End() => true
      }
    }
  }

  def is_pf_normalised(node: Node, branch: List[Int] = Nil): Boolean = 
  {
    if branch.contains(node.id) then true
    else
    {  
      val new_branch = branch.appended(node.id)
      node match 
      {
        case Hole(node) => is_pf_normalised(node, new_branch)
        case Or(cases) =>
        {
          val keys = cases.map(node => node.key)
          cases.foldLeft(keys.size == keys.distinct.size)((acc, node) => acc && is_pf_normalised(node, new_branch))
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          cases.keySet.toList.foldLeft(true)((acc, label) => acc && is_pf_normalised(cases.get(label).get, new_branch))
        }
        case End() => true
      }
    }
  }

  def is_bipartite(node: Node): Boolean = 
  {
    node match 
    {
      case Hole(node) => is_bipartite(node)
      case Or(cases)  => is_bipartite(true, node, Nil)
      case Branch(dir: Boolean, role: String, cases: Map[String, Node]) => is_bipartite(false, node, Nil)
      case End()      => true
    }
  }

  def is_bipartite(or_node: Boolean, node: Node, branch: List[Int]): Boolean = 
  {
    if branch.contains(node.id) then true
    else
    {  
      val new_branch = branch.appended(node.id)
      node match 
      {
        case Hole(node) => is_bipartite(or_node, node, new_branch)
        case Or(cases) =>
        {
          cases.foldLeft(or_node)((acc, node) => acc && is_bipartite(false, node, new_branch))
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          val labels = cases.keySet.toList
          labels.foldLeft(!or_node)((acc, label) => acc && is_bipartite(true, cases.apply(label), new_branch))
        }
        case End() => !or_node
      }
    }
  }
  
  def bipartite(root: Node): Node = 
  {
    root match 
    {
      case Hole(node) => bipartite(node)
      case Or(cases)  => bipartite(true, root)
      case Branch(dir: Boolean, role: String, cases: Map[String, Node]) => bipartite(false, root)
      case End()      => bipartite(false, root)
    }
  }

  def bipartite(or_node: Boolean, root: Node, dejavu: Map[Int, Node] = Map.empty): Node = 
  {
    if dejavu.contains(root.id) then dejavu.apply(root.id)
    else
    {  
      val hole = Hole()
      val new_dejavu = dejavu + (root.id -> hole)

      val bi = root match 
      {
        case Hole(node) => bipartite(or_node, node, new_dejavu)
        case Or(cases) =>
        {
          assert(or_node)
          Or.apply(cases.map(node => bipartite(false, node, new_dejavu)))
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          val labels = cases.keySet.toList
          val br = Branch.apply(dir, role, labels zip labels.map(label => bipartite(true, cases.apply(label), new_dejavu)))
          if (or_node) then Or.apply(br) else br
        }
        case End() => if (or_node) then Or.apply(root) else root
      }

      hole.set(bi)
      bi
    }
  }

  def debipartite(root: Node, dejavu: Map[Int, Node] = Map.empty): Node = 
  {
    if dejavu.contains(root.id) then dejavu.apply(root.id)
    else
    {  
      val hole = Hole()
      val new_dejavu = dejavu + (root.id -> hole)

      val debi = root match 
      {
        case Hole(node) => debipartite(node, new_dejavu)
        case Or(cases) =>
        {
          val nodes = cases.map(node => debipartite(node, new_dejavu))
          if (nodes.size == 1) nodes.head else Or.apply(nodes)
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          val labels = cases.keySet.toList
          Branch.apply(dir, role, labels zip labels.map(label => debipartite(cases.apply(label), new_dejavu)))
        }
        case End() => root
      }

      hole.set(debi)
      debi
    }
  }

  def is_disjunctive(node: Node, branch: List[Int] = Nil): Boolean = 
  {
    if branch.contains(node.id) then false
    else
    {  
      val new_branch = branch.appended(node.id)
      node match 
      {
        case Hole(node) => is_disjunctive(node, new_branch)
        case Or(cases)  => true
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          cases.keySet.toList.foldLeft(false)((acc, label) => acc || is_disjunctive(cases.get(label).get, new_branch))
        }
        case End() => false
      }
    }
  }

  def is_maybe_free(node: Node): Boolean = is_maybe_free(node, Nil)

  def is_maybe_free(node: Node, branch: List[Int]): Boolean = 
  {
    if branch.contains(node.id) then true
    else
    {  
      val new_branch = branch.appended(node.id)
      node match 
      {
        case Maybe(node) => false
        case Hole(node) => is_acyclic(node, new_branch)
        case Or(cases)  => cases.foldLeft(true)((acc, node) => acc && is_maybe_free(node, new_branch))
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
          cases.keySet.toList.foldLeft(true)((acc, label) => acc && is_maybe_free(cases.get(label).get, new_branch))
        case End() => true
      }
    }
  }

  def is_acyclic(node: Node): Boolean = is_acyclic(node, Nil)

  def is_acyclic(node: Node, branch: List[Int]): Boolean = 
  {
    if branch.contains(node.id) then false
    else
    {  
      val new_branch = branch.appended(node.id)
      node match 
      {
        case Hole(node) => is_acyclic(node, new_branch)
        case Or(cases)  => cases.foldLeft(true)((acc, node) => acc && is_acyclic(node, new_branch))
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
          cases.keySet.toList.foldLeft(true)((acc, label) => acc && is_acyclic(cases.get(label).get, new_branch))
        case End() => true
      }
    }
  }

  def widen(root_old: Node, root_new: Node, loop: Int = 0): Node =
  {
    assert(subset(root_old, root_new))
    if (false) root_new  /* to aid with debugging */
    else
    {
      println("roots = (" + root_old.id + ", " + root_new.id + ")")

      if (subset(root_new, root_old)) then root_old
      else
      {

        assert(is_pf_normalised(root_old))
        assert(is_pf_normalised(root_new))

        val clash_triples = widening_clash_triples(root_old, root_new)
        println("clash_triples = " + clash_triples.map((n1, n2, n3) => (n1.id, n2.id, n3.id)))
        cycle_introduction_rule(root_old, root_new, clash_triples) match
        {
          case None => replacement_rule(root_old, root_new, clash_triples) match
          {
            case None                   => 
            {
              println(loop + ": no rule applicable")
              root_new
            }
            case Some(node, ancestor)   => 
            {
              println("replacement rule: " + node.id + " -> " + ancestor.id)
              val subs = merge(root_new, List(List(node, ancestor)))
              latex(subs, "subs" + loop) 
              widen(root_old, subs, loop + 1)
            }
          }
          case Some(node, ancestor) => 
          {
            println("cycle rule: " + node.id + " -> " + ancestor.id)
            val subs = substitute(root_new, node, ancestor)
            latex(subs, "subs" + loop) 
            widen(root_old, subs, loop + 1)
          }
        }
      }
    }
  }

  def substitute(root: Node, node: Node, old_ancestor: Node, new_ancestor: Option[Node] = None, dejavu: Map[Int, Node] = Map.empty): Node =
  {
    if root.equals(node) then new_ancestor.get
    else if !intersect(root, List(node)) then root
    else if dejavu.contains(root.id) then dejavu.apply(root.id)
    else
    {
      val hole = Hole()  
      val new_dejavu = dejavu + (root.id -> hole)
      val updated_ancestor = if root.equals(old_ancestor) then Some(hole) else new_ancestor

      val cycle = root match
      {
        case End() => End.apply
        case Hole(root) => substitute(root, node, old_ancestor, updated_ancestor, new_dejavu)
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) => 
        {
          val labels = cases.keySet.toList
          val nodes = labels.map(label => substitute(cases.apply(label), node, old_ancestor, updated_ancestor, new_dejavu))
          Branch.apply(dir, role, labels zip nodes)
        }
        case Or(cases: List[Node]) => 
        {
          Or.apply(cases.map(root => substitute(root, node, old_ancestor, updated_ancestor, new_dejavu)))
        }
      }

      hole.set(cycle)
      cycle
    }
  } 

  def correspondence_set(root1: Node, root2: Node): List[(Node, Node)] = correspondence_set(List((root1.deref, root2.deref)), ListSet.empty, root1, root2)

  def correspondence_set(todo: List[(Node, Node)], dejavu: ListSet[(Node, Node)], root1: Node, root2: Node): List[(Node, Node)] = todo match
  {
    case Nil                  => dejavu.toList
    case (node1, node2)::todo => 
    {
      if (dejavu.contains((node1, node2))) correspondence_set(todo, dejavu, root1, root2)
      else
      {
        val new_dejavu = dejavu.incl((node1, node2))

        val depth1 = depth(root1, node1) 
        val depth2 = depth(root2, node2) 

        if (depth1 == depth2 && node1.pf_equals(node2)) then 
        {
          val succs1 = node1.succs.map(node => node.deref)
          val succs2 = node2.succs.map(node => node.deref)
          correspondence_set(todo.concat(succs1 zip succs2), new_dejavu, root1, root2)
        }
        else correspondence_set(todo, new_dejavu, root1, root2)
      }
    }
  } 

  def widening_clash_triples(root_old: Node, root_new: Node): List[(Node, Node, Node)] =
  {
    val cs = correspondence_set(root_old, root_new)
    println("cs = " + cs.map((n1, n2) => (n1.id, n2.id)))

    val tc = cs.filterNot((node1, node2) => depth(root_old, node1) == depth(root_new, node2) && node1.pf_equals(node2)) 
    println("tc = " + tc.map((n1, n2) => (n1.id, n2.id)))

    val wtc = tc.filter((node1, node2) => !node2.pf.isEmpty && ((!node1.pf_equals(node2) && depth(root_old, node1) == depth(root_new, node2)) || 
                                                                depth(root_old, node1) < depth(root_new, node2)))
    println("** wtc-depths = " + wtc.map((n1, n2) => (depth(root_old, n1), depth(root_new, n2))))
    println("wtc = " + wtc.map((n1, n2) => (n1.id, n2.id)))
    wtc.map((node_old, node_new) => ancestors(root_new, node_new).get.map(node_anc => (node_old, node_new, node_anc))).flatten
  }

  def cycle_introduction_rule(root_old: Node, root_new: Node, clash_triples: List[(Node, Node, Node)]): Option[(Node, Node)] =
  {
    val filtered_triples = clash_triples.filter((node_old, node_new, node_anc) => subset(node_new, node_anc))
    
    val filtered_pairs = filtered_triples.map((node_old, node_new, node_anc) => (node_new, node_anc))

    if (filtered_pairs.isEmpty) None else Some(filtered_pairs.head)
  }

  def replacement_rule(root_old: Node, root_new: Node, clash_triples: List[(Node, Node, Node)]): Option[(Node, Node)] =
  {
    val filtered_triples = clash_triples.filter((node_old, node_new, node_anc) => !subset(node_new, node_anc) && 
                                                                            depth(root_old, node_old) >= depth(root_new, node_anc) && 
                                                                            (node_new.pf_subset(node_anc) || depth(root_old, node_old) < depth(root_new, node_new)))
    
    val filtered_pairs = filtered_triples.map((node_old, node_new, node_anc) => (node_new, node_anc))

    if (filtered_pairs.isEmpty) None else Some(filtered_pairs.head)
  }
  
  def dfs_repeated_pf(root: Node, dejavu: List[Int], branch: Map[Set[String], Node]): Option[(Node, Node)] = 
  {
    if dejavu.contains(root.id) then None
    else 
    {
      root match
      {
        case Hole(node) => dfs_repeated_pf(node, dejavu, branch)
        case _          =>
        {
          // val pf = root.pf(2)
          val pf = root.pf(1)
          if branch.contains(pf) then Some(root, branch.apply(pf))
          else
          {
            val new_dejavu = dejavu.appended(root.id)
            val new_branch = branch + (pf -> root)
            root match
            {
              case Hole(node) => assert(false)
              case Or(cases)  => 
              {
                cases.foldLeft(None:Option[(Node, Node)])((acc:Option[(Node, Node)], node: Node) => if acc.isEmpty then dfs_repeated_pf(node, new_dejavu, new_branch) else acc)
              }
              case Branch(dir, role, cases) =>
              {
                val nodes = cases.keySet.map(label => cases.apply(label))
                nodes.foldLeft(None:Option[(Node, Node)])((acc:Option[(Node, Node)], node: Node) => if acc.isEmpty then dfs_repeated_pf(node, new_dejavu, new_branch) else acc)
              }
              case End()    => None
            }
          }
        }
      }
    }
  }

  def closure(equivs: List[List[Node]]): List[List[Node]] = equivs match
  {
    case Nil           => Nil
    case equiv::equivs => closure(equivs, Nil, equiv)
  }

  def closure(equivs: List[List[Node]], done: List[List[Node]], acc: List[Node]): List[List[Node]] = equivs match
  {
    case Nil           => acc::closure(done)
    case equiv::equivs => if equiv.exists(node1 => acc.exists(node2 => node1.id == node2.id)) then 
                            closure(equivs, done, union(acc, equiv))
                          else
                            closure(equivs, equiv::done, acc)
  }

  def union(xs: List[Node], ys: List[Node]): List[Node] = xs match
  {
    case Nil   => ys
    case x::xs => if ys.exists(y => x.id == y.id) then union(xs, ys) else x::union(xs, ys)
  }

  def dfs_harvest_pf(root: Node, dejavu: List[Int], branch: Map[Set[String], Node], acc: List[List[Node]]): List[List[Node]] = 
  {
    if dejavu.contains(root.id) then acc
    else 
    {
      root match
      {
        case Hole(node) => dfs_harvest_pf(node, dejavu, branch, acc)
        case _          =>
        {
          // val pf = root.pf(2)
          val pf = root.pf(1)
          if branch.contains(pf) then List(root, branch.apply(pf))::acc
          else
          {
            val new_dejavu = dejavu.appended(root.id)
            val new_branch = branch + (pf -> root)
            root match
            {
              case Hole(node) => assert(false)
              case Or(cases)  => 
              {
                cases.foldLeft(acc:List[List[Node]])((acc2:List[List[Node]], node: Node) => dfs_harvest_pf(node, new_dejavu, new_branch, acc2))
              }
              case Branch(dir, role, cases) =>
              {
                val nodes = cases.keySet.map(label => cases.apply(label))
                nodes.foldLeft(acc:List[List[Node]])((acc2:List[List[Node]], node: Node) => dfs_harvest_pf(node, new_dejavu, new_branch, acc2))
              }
              case End()    => acc
            }
          }
        }
      }
    }
  }

  @tailrec def widen2(root: Node, loop: Int = 0): Node =
  {
    val pair = dfs_repeated_pf(root, Nil, Map.empty)
    pair match
    {
      case None                   => 
      {
        println("widening step " + loop + ": no rule applicable")
        root
      }
      case Some((node, ancestor)) => 
      {
        if subset(node, ancestor) then
        {
          println("widening step " + loop + ": introduce cycle from " + node.id + " to " + ancestor.id)
          val subs = substitute(root, node, ancestor)
          // latex(subs, "subs" + loop) 
          widen2(subs, loop + 1)
        }
        else
        {
          println("widening step " + loop + ": merge " + node.id + " and " + ancestor.id)
          val subs = merge(root, List(List(node, ancestor)))
          // latex(subs, "subs" + loop) 
          widen2(subs, loop + 1) 
        }
      }
    }
  }

  /* normalisation needs to be reworked using bfs rather than dfs */

  def widen3(root: Node): Node =
  {
    val equivs: List[List[Node]] = dfs_harvest_pf(root, Nil, Map.empty, Nil)
    println("equivs = " + equivs.map(equiv => equiv.map(node => node.id)))
    val close = closure(equivs)
    println("close = " + close.map(equiv => equiv.map(node => node.id)))
    if close.isEmpty then root else merge(root, close)
  }

  def children(root: Node): List[Node] = children(List(root), Nil, Nil)

  def children(todo: List[Node], dejavu: List[Int], kids: List[Node]): List[Node] = todo match
  {
    case Nil        => kids
    case root::todo =>
    {
      if dejavu.contains(root.id) then children(todo, dejavu, kids)
      else root match
      {
        case Hole(node) => children(todo.concat(root.succs), dejavu.appended(root.id), kids)
        case _          => children(todo.concat(root.succs), dejavu.appended(root.id), kids.appended(root))
      }
    }
  }

  def ancestors(root: Node, node: Node): Option[List[Node]] = 
  {
    val branches = ancestors(root.deref, node, Nil) 
    if (branches.size == 0) None
    else if (branches.size == 1) Some(branches.head)
    else assert(false)
  }

  def ancestors(root: Node, node: Node, branch: List[Node] = Nil): List[List[Node]] = 
  {
    if (root.id == node.id) then List(branch) /* ambiguous definition in TPLP paper */
    // if (root.id == node.id) then List(branch.appended(root))
    else if branch.map(node => node.id).contains(root.id) then Nil
    else
    {  
      val new_branch = branch.appended(root)
      root match 
      {
        case Hole(root) => ancestors(root, node, new_branch)
        case Or(cases)  => 
        {
          cases.foldLeft(Nil:List[List[Node]])((acc, root) => acc.concat(ancestors(root.deref, node, new_branch)))
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          val nodes = cases.keySet.toList.map(label => cases.apply(label))
          nodes.foldLeft(Nil:List[List[Node]])((acc, root) => acc.concat(ancestors(root.deref, node, new_branch)))
        }
        case End()      => Nil
      }
    }
  }

  def intersect(root: Node, targets: List[Node], branch: List[Int] = Nil): Boolean = 
  {
    if targets.exists(node => root.id == node.id) then true
    else if branch.contains(root.id) then false
    else
    {  
      val new_branch = branch.appended(root.id)
      root match 
      {
        case Hole(root) => intersect(root, targets, new_branch)
        case Or(cases)  => 
        {
          cases.foldLeft(false)((acc, root) => if acc then acc else intersect(root, targets, new_branch))
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          val nodes = cases.keySet.toList.map(label => cases.apply(label))
          nodes.foldLeft(false)((acc, root) => if acc then acc else intersect(root, targets, new_branch))
        }
        case End()      => false
      }
    }
  }


  def size(root: Node, branch: List[Int] = Nil): Int = /* sum of or, branch and end nodes only */
  {
    if branch.contains(root.id) then 0
    else
    {  
      val new_branch = branch.appended(root.id)
      root match 
      {
        case Hole(root) => size(root, new_branch)
        case Or(cases)  => 
        {
          cases.foldLeft(1)((acc, root) => acc + size(root, new_branch))
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          val nodes = cases.keySet.toList.map(label => cases.apply(label))
          nodes.foldLeft(1)((acc, root) => acc + size(root, new_branch))
        }
        case End()      => 1
      }
    }
  }

  def reader(rd_file: String): Option[Node] = SessionTypeParser.reader(rd_file) match
  {
    case Some(st) => Some(st.convert)
    case None     => None
  }
 
  def widening_points(root: Node, branch: List[Int] = Nil): Set[Int] =
  {
    if branch.contains(root.id) then Set(root.id)
    else
    {  
      val new_branch = branch.appended(root.id)
      root match 
      {
        case Hole(node) => widening_points(node, new_branch)
        case Or(cases)  => 
        {
          cases.foldLeft(Set.empty)((acc, node) => acc.concat(widening_points(node, new_branch)))
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          val nodes = cases.keySet.toList.map(label => cases.apply(label))
          nodes.foldLeft(Set.empty)((acc, node) => acc.concat(widening_points(node, new_branch)))
        }
        case End()      => Set.empty
      }
    }
  }

  def first_actions(root: Node, branch: List[Int] = Nil): Set[(Boolean, String, String)] =
  {
    if branch.contains(root.id) then Set.empty
    else
    {  
      val new_branch = branch.appended(root.id)
      root match 
      {
        case Hole(node) => first_actions(node, new_branch)
        case Or(cases)  => 
        {
          cases.foldLeft(Set.empty)((acc, node) => acc.concat(first_actions(node, new_branch)))
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          val labels = cases.keySet.toList
          labels.foldLeft(Set.empty)((acc, label) => acc.incl((dir, role, label)))
        }
        case End()      => Set.empty
      }
    }
  }

  def clear_log: Unit =
  {
    val pw = new PrintWriter("log/trace.txt")
    pw.print("")
    pw.close
  }

  def append_log(msg: String): Unit =
  {
    val fw = new FileWriter("log/trace.txt", true)
    fw.write(msg + "\n")
    fw.close
  }

  def graph_log(node: Node): Unit =
  {
    latex(node, "log/node-" + node.id) 
  }

}
