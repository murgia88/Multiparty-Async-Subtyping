import java.io._
import java.time._
import scala.collection.mutable.HashSet
import scala.collection.mutable.HashMap
import scala.collection.immutable.ListSet
import scala.collection.immutable.TreeMap
import scala.collection.immutable.ListMap
import scala.collection.immutable.IntMap
import scala.annotation.tailrec

object Graph
{
  def main(args: Array[String]) =
  {
    val hole = Hole()  
    val or = Or.apply(tail(2), Branch.recv("p", "a", hole))
    hole.set(or)
    val node = Branch.recv("p", "b", Branch.recv("p", "a", or))
    latex(node, "node") 

    println("sharing free = " + is_sharing_free(node))
   
    val depth = 2					// pf depth
    val debug = true 

    //val start = System.nanoTime
    // val loop = widen2(node, depth, debug)		// first clash
    // val loop = widen3(node, depth, debug)		// selection of cycle over unify (uses subtype)
    // val loop = widen4(node, depth, debug)		// two-step widening
    //val loop = widen5(node, depth, debug)	
    //val finish = System.nanoTime
    //val duration = (finish - start) / 1e6d

    val squash = widen44(node, depth, debug)
    latex(squash, "squash") 
  }

  def tail(length: Int): Node =
  {
    //if (length <= 0) resetCo(End.apply)
    if (length <= 0) end_replacement
    else Branch.recv("p", "b", Branch.recv("p", "a", tail(length - 1)))
  }

  def end_replacement: Node =
  {
    val hole = Hole()
    val node = Branch.recv("p", "b", Branch.recv("p", "a", hole))
    hole.set(node)
    resetCo(node)
  }

  /* this can be generalised by adapting the table-filling algorithm on page 157 to tree automata */ 
  def subset(node1: Node, node2: Node): Boolean =
  {
    if is_normalised(node2) then subset(node1, node2, Nil)
    else
    {
      latex(node2, "subset")
      assert(false) 
    }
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

  def unify(root: Node, equivs: List[List[Node]], debug: Boolean = false) = 
  {
     if debug then latex(root, "unify")
     normalise(List(root), equivs, debug).deref // remove top-level indirection for debugging
  }
  
  def union(node1: Node, node2: Node, debug: Boolean = false) = normalise(List(node1, node2), Nil, debug).deref   // remove the top level indirection for debugging 

  def normalise(node: Node, debug: Boolean = false): Node = normalise(List(node), Nil, debug)
  
  def normalise(nodes: List[Node], equivs: List[List[Node]], debug: Boolean): Node = 
  {
    if (nodes.size == 1 && equivs.isEmpty && is_normalised(nodes.head) && is_sharing_free(nodes.head)) then nodes.head else
    {
      val norm = normalise(nodes, equivs, Map.empty, debug).deref  // the deref aids with debugging
      if !is_normalised(norm) then 
      {
        latex(norm, "norm")
        assert(false)
      }
      else if !is_sharing_free(norm) then
      {
        latex(norm, "norm")
        assert(false)
      }
      else if !is_well_formed(norm) then
      {
        println("nodes.size = " + nodes.size)
        latex(nodes.head, "boot")
        latex(norm, "norm")
        assert(false)
      }
      else norm
    }
  }

  def normalise(disjuncts: List[Node], equivs: List[List[Node]], dejavu: Map[Set[Int], Node], debug: Boolean): Node = 
  {
    val expand = normalise_expand(disjuncts, equivs)
    val (co_expand, nonco_expand) = expand.partition(node => node.isCo)
    val co_nodes = co_expand.groupBy(node => node.getCo.get).foldLeft(Nil:List[Node])((acc, pair) => pair._2.head::acc)
    val nonco_nodes = nonco_expand.groupBy(node => node.id).foldLeft(Nil:List[Node])((acc, pair) => pair._2.head::acc)

    if (debug)
    {
      println()
      //println("dejavu    = " + dejavu.keySet)
      println("equivs       = " + equivs.map(equiv => equiv.map(n => n.id)))
      println("disjuncts    = " + disjuncts.map(n => n.id))
      println("expand       = " + expand.map(n => n.id))
      println("nonco_nodes  = " + nonco_nodes.map(n => n.id))
      println("co_nodes     = " + co_nodes.map(n => n.id))
    }

    if (nonco_nodes.size == 1 && equivs.isEmpty && is_normalised(nonco_nodes.head) && is_sharing_free(nonco_nodes.head)) then
      duplicate(Or.apply(nonco_nodes.head::co_nodes)) /* ensure absence of sharing */
    else
    {
      val key = nonco_nodes.map(node => node.id).toSet ++ co_nodes.map(node => node.getCo.get)

      if (dejavu.contains(key)) then dejavu.apply(key)
      else 
      {
        val hole = Hole()  
        val new_dejavu = dejavu + (key -> hole)
    
        val groups = normalise_divvy(nonco_nodes)
        if (debug) println("groups    = " + groups.map(group => group.map(n => n.id)))

        val normalised_groups = groups.map(group => normalise_group(group, equivs, new_dejavu, debug))
        hole.set(Or.apply(normalised_groups.concat(co_nodes)))
      
        hole 
      }
    }
  }

  def filter_equivs(equivs: List[List[Node]], target: Node, residual: List[List[Node]] = Nil): Option[(List[Node], List[List[Node]])] = equivs match
  {
    case Nil => None
    case equiv::equivs => if equiv.exists(node => node.id == target.id) then Some(equiv, equivs.concat(residual)) else filter_equivs(equivs, target, equiv::residual)
  }

  @tailrec def normalise_expand_acc(nodes: List[Node], acc: List[Node]): List[Node] = nodes match
  {
    case Nil                => acc
    case Hole(hole)::nodes  => normalise_expand_acc(hole::nodes, acc) 
    case Or(cases)::nodes   => normalise_expand_acc(cases.concat(nodes), acc)
    case node::nodes        => normalise_expand_acc(nodes, node::acc)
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
        if cmp != 0 then normalise_divvy(nodes, residual.appended(node), group)
        else normalise_divvy(nodes, residual, group.appended(node)) 
      } 
    }
  } 

  def normalise_group(nodes: List[Node], equivs: List[List[Node]], dejavu: Map[Set[Int], Node], debug: Boolean): Node = 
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
          val norms = labels.map(label => normalise(normalise_branch(nodes, label), equivs, dejavu, debug))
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
    case Branch(dir: Boolean, role: String, cases: Map[String, Node])::rest => cases.apply(label).deref::normalise_branch(rest, label)
    case _   => assert(false)
  }

  def resetCo(root: Node, dejavu: IntMap[Node] = IntMap.empty): Node =
  {
    if (dejavu.contains(root.id)) dejavu.apply(root.id)
    else
    {
      val hole = Hole()  
      val new_dejavu = dejavu + (root.id -> hole)

      val dup = root match
      {
        case n @ End()  => End.apply(Some(n.id))
        case Hole(node) => resetCo(node, new_dejavu)
        case n @ Branch(dir: Boolean, role: String, cases: Map[String, Node]) => 
        {
          val labels = cases.keySet.toList
          val map = labels.map(label => (label, resetCo(cases.apply(label), new_dejavu)))
          Branch.apply(dir, role, map, Some(n.id))
        }
        case n @ Or(cases: List[Node]) => 
        {
          val nodes = cases.map(node => resetCo(node, new_dejavu))
          Or.apply(nodes, Some(n.id))
        }
      }

      hole.set(dup)
      dup
    }
  }

  def duplicate(root: Node, dejavu: IntMap[Node] = IntMap.empty): Node =
  {
    if root.isCo then root
    else if dejavu.contains(root.id) then dejavu.apply(root.id)
    else
    {
      val hole = Hole()  
      val new_dejavu = dejavu + (root.id -> hole)

      val dup = root match
      {
        case End() => End.apply
        case Hole(node) => duplicate(node, new_dejavu)
        case Branch(dir, role, cases) => 
        {
          val map =  cases.keySet.toList.map(label => (label, duplicate(cases.apply(label), new_dejavu)))
          Branch.apply(dir, role, map)
        }
        case Or(cases: List[Node]) => Or.apply(cases.map(node => duplicate(node, new_dejavu)))
      }

      hole.set(dup)
      dup
    }
  }

  def dualise(root: Node, dejavu: IntMap[Node] = IntMap.empty): Node =     
  {
    if (dejavu.contains(root.id)) dejavu.apply(root.id)
    else
    {
      val hole = Hole()
      val new_dejavu = dejavu + (root.id -> hole)

      val dual = root match
      { 
        case End() => End.apply
        case Hole(node) => dualise(node, new_dejavu)
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        { 
          val labels = cases.keySet.toList
          val map = labels.map(label => (label, dualise(cases.apply(label), new_dejavu)))
          Branch.apply(!dir, role, map)
        } 
        case Or(cases: List[Node]) => assert(false)
      }

      hole.set(dual)
      dual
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
    wr.write("\\usepackage{adjustbox}\n")
    wr.write("\\usepackage{fancyhdr}\n")
    wr.write("\\usepackage{tikz}\n")
    wr.write("\\usepackage{ifthen}\n")
    wr.write("\\usetikzlibrary{automata}\n")
    wr.write("\\usepackage{datetime}\n")

    wr.write("\\lhead{" + file + ".tex}\n") 
    wr.write("\\rhead{" + LocalTime.now + " on " + LocalDate.now + "}\n")
    wr.write("\\fancyfoot{}\n")

    wr.write("\\begin{document}\n")
    wr.write("\\newif\\ifntiny\n")
    wr.write("%\\ntinyfalse\n")
    wr.write("\\ntinytrue\n")

    wr.write("\\thispagestyle{fancy}\n")

    wr.write("\\begin{center}\n")
    wr.write("\\maxsizebox{!}{0.475\\textheight}{\n")
    wr.write("\\minsizebox{\\textwidth}{!}{\n")
    wr.write("\\begin{tabular}{@{}c@{}}\n")
    tikz_picture(root, wr)
    wr.write("\\end{tabular}}}\n")
    wr.write("\\end{center}\n")

    wr.write("\\end{document}\n")
    wr.close()
  }

  def tikz_picture(root: Node, wr: BufferedWriter) = 
  {
    val map = raw_nodes(root)
    // println("map = " + map.keySet)

    wr.write("% node count = " + map.size + "\n")
    wr.write("\\begin{tikzpicture}[rotate = 0]\n")
    wr.write("%\\begin{tikzpicture}[rotate = 90]\n")
    wr.write("\\tikzset{initial text=$ $}\n\n")
    tikz_nodes(map, wr) 
    wr.write("\n")
    tikz_edges(root, map, wr)
    wr.write("\n")
    wr.write("\\end{tikzpicture}\n")
  }

  def tikz_nodes(map: Map[List[Int], (Int, Int, String, Boolean, Int)], wr: BufferedWriter) = 
  {
    for ((index, triple) <- map.toList)
    {
      val triple = map.apply(index)
      val x = triple._1
      val y = triple._2
      val label = triple._3
      val co = triple._4
      val id = triple._5
      //wr.write("\\node[" + (if (y == 0) then "initial, state" else "state") + "]")
      wr.write("\\node[" + tikz_node_annotation(y, co) + "]")
      wr.write(" at " + (x, y) + " (n" + index.mkString("n") + ") {$" + label + "$\\,\\ifntiny{\\tiny " + id + "}\\fi};\n")
    }
  }

  def tikz_node_annotation(y: Int, co: Boolean) = (y, co) match
  {
    case (0, true) => "initial, accepting, state"
    case (0, false) => "initial, state"
    case (_, true) => "accepting, state"
    case (_, false) => "state"
  }

  def raw_nodes(root: Node): Map[List[Int], (Int, Int, String, Boolean, Int)] = raw_nodes(root, 0, 0, Nil, Nil)._2

  def raw_nodes(root: Node, x: Int, y: Int, index: List[Int], branch: List[Int]): (Int, Map[List[Int], (Int, Int, String, Boolean, Int)]) =
  {
    // println("top: root, index, branch = " + root.id + ", " + index + ", " + branch)
    if branch.contains(root.id) then (x, Map.empty)
    else
    {
      val new_branch = branch.appended(root.id)
      root match
      {
        case n @ Hole(node) => 
        {
          // println("hole: n, index = " + n.id + ", " + index)
          raw_nodes(node, x, y, index, branch)
        }
        case n @ End()  => (x, Map(index -> (x, y, "end", n.isCo, n.id)))
        case n @ Or(cases: List[Node]) =>
        {
          //val nodes = cases.map(node => node.deref).filter(node => !new_branch.contains(node.id))
          //println("or: n, index = " + n.id + ", " + index)
          val nodes = cases.map(node => node.deref)

          var new_x = x
          var new_log: Map[List[Int], (Int, Int, String, Boolean, Int)] = Map.empty
          var more = 0
          for (child <- Range(0, nodes.size))
          {
            val pair = raw_nodes(nodes.apply(child), new_x + more, y - 2, index.appended(child), new_branch) 
            new_x = pair._1 
            new_log = new_log ++ pair._2
            more = 1
          }
          val middle = (x + new_x + 1) / 2
          (new_x, new_log + (index -> (middle, y, Node.tikz_union, n.isCo, n.id)))
        }
        case n @ Branch(dir, role, cases) =>
        {
          // println("br: n, index = " + n.id + ", " + index)
          val labels = cases.keySet.toList.sorted
          val nodes = labels.map(label => cases.apply(label).deref)

          var new_x = x
          var new_log: Map[List[Int], (Int, Int, String, Boolean, Int)] = Map.empty
          var more = 0
          for (child <- Range(0, nodes.size))
          {
            val pair = raw_nodes(nodes.apply(child), new_x + more, y - 2, index.appended(child), new_branch) 
            new_x = pair._1 
            new_log = new_log ++ pair._2
            more = 1
          }
          val middle = (x + new_x + 1) / 2
          (new_x, new_log + (index -> (middle, y, role + (if dir then "!" else "?"), n.isCo, n.id)))
        }
      }
    }
  }

  def tikz_edges(root: Node, map: Map[List[Int], (Int, Int, String, Boolean, Int)], wr: BufferedWriter) =
  {
    val triples = raw_edges(root, Nil, IntMap.empty)

    for ((id_from, txt, id_to) <- triples)
    {
      wr.write("\\draw[->, thick] (n" + id_from.mkString("n") + ") edge ")

      val x_from = map.apply(id_from)._1
      val x_to = map.apply(id_to)._1

      val y_from = map.apply(id_from)._2
      val y_to = map.apply(id_to)._2

      if (y_from > y_to) wr.write("[near start, left]")
      else if (y_from == y_to) wr.write("[near start, above, loop left]")
      else if (x_from > x_to) wr.write("[near start, left, bend left]")
      else wr.write("[near start, right, bend right]")
      wr.write(" node {" + txt + "} (n" + id_to.mkString("n") + ");\n")
    }
  }

  def lookup(node: Node, index: List[Int], branch: Map[Int, List[Int]]) =
  {
    if branch.contains(node.id) then branch(node.id) else index
  }

  def raw_edges(root: Node, index: List[Int], branch: IntMap[List[Int]]): List[(List[Int], String, List[Int])] =
  {
    if branch.contains(root.id) then Nil
    else
    {
      val new_branch = branch + (root.id -> index)
      root match
      {
        case Hole(node)            => raw_edges(node, index, branch)
        case End()                 => Nil
        case Or(cases: List[Node]) =>
        {
          val nodes = cases.map(node => node.deref)
          val childs = List.range(0, nodes.size)

          val seed = childs.map(child => (index, "", lookup(nodes(child), index.appended(child), branch)))	/* or node should not self-reference */
          childs.foldLeft(seed)((acc, child) => acc.concat(raw_edges(nodes.apply(child), index.appended(child), new_branch)))
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          val labels = cases.keySet.toList.sorted
          val nodes = labels.map(label => cases.apply(label).deref)
          val childs = List.range(0, nodes.size)

          val seed = (labels zip childs).map((label, child) => (index, label, lookup(nodes(child), index.appended(child), new_branch))) /* branch can self-reference */
          childs.foldLeft(seed)((acc, child) => acc.concat(raw_edges(nodes(child), index.appended(child), new_branch)))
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
          val filtered_cases = cases.map(node => node.deref).filterNot(node => node.isCo)
          val keys = filtered_cases.map(node => node.key) 
          if (keys.exists(key => key.equals("or"))) then false
          else filtered_cases.foldLeft(keys.size == keys.distinct.size)((acc, node) => acc && is_normalised(node, new_branch))
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          cases.keySet.toList.foldLeft(true)((acc, label) => acc && is_normalised(cases.get(label).get, new_branch))
        }
        case End() => true
      }
    }
  }

  def is_sharing_free(node: Node): Boolean = is_sharing_free(node: Node, Nil, Set.empty) match
  {
    case dup: Int      => false 
    case set: Set[Int] => true
  }
  
  def is_sharing_free(node: Node, branch: List[Int] = Nil, dejavu: Int | Set[Int]): Int | Set[Int] = 
  {
    if node.isCo || branch.contains(node.id) then dejavu
    else
    {  
      val new_branch = node.id::branch
      val new_dejavu: Int | Set[Int] = dejavu match
      {
        case dup: Int      => dup
        case set: Set[Int] => if set.contains(node.id) then node.id else set.incl(node.id)
      }
      node match 
      {
        case Hole(node) => is_sharing_free(node, branch, dejavu)
        case Or(cases) =>
        {
          cases.foldLeft(new_dejavu)((acc, node) => is_sharing_free(node, new_branch, acc))
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          cases.keySet.foldLeft(new_dejavu)((acc, label) => is_sharing_free(cases(label), new_branch, acc))
        }
        case End() => dejavu
      }
    }
  }

  /* def is_sharing_free(node: Node, branch: List[Int] = Nil, dejavu: Option[Set[Int]]): Option[Set[Int]] = 
  {
    if node.isCo || branch.contains(node.id) then dejavu
    else
    {  
      val new_branch = node.id::branch
      val new_dejavu = dejavu match
      {
        case None      => None
        case Some(set) => if set.contains(node.id) then None else Some(set.incl(node.id))
      }
      node match 
      {
        case Hole(node) => is_sharing_free(node, new_branch, new_dejavu)
        case Or(cases) =>
        {
          cases.foldLeft(new_dejavu)((acc, node) => is_sharing_free(node, new_branch, acc))
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          cases.keySet.foldLeft(new_dejavu)((acc, label) => is_sharing_free(cases(label), new_branch, acc))
        }
        case End() => dejavu
      }
    }
  } */

  def is_well_formed(node: Node, branch: List[Int] = Nil): Boolean = 
  {
    if branch.contains(node.id) then false
    else if node.isCo then true
    else
    {  
      val new_branch = branch.appended(node.id)
      node match 
      {
        case Hole(node) => is_well_formed(node, new_branch)
        case Or(cases) =>
        {
          cases.foldLeft(false)((acc, node) => acc || is_well_formed(node, new_branch))
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          cases.keySet.toList.foldLeft(true)((acc, label) => acc && is_well_formed(cases.get(label).get, new_branch))
        }
        case End() => false
      }
    }
  }

  def is_well_formed_type(node: Node, branch: List[Int] = Nil): Boolean = 
  {
    if branch.contains(node.id) then true
    else
    {  
      val new_branch = branch.appended(node.id)
      node match 
      {
        case Hole(node) => is_well_formed_type(node, new_branch)
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          cases.keySet.toList.foldLeft(true)((acc, label) => acc && is_well_formed_type(cases.get(label).get, new_branch))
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
          val filtered_cases = cases.filterNot(node => node.isCo)
          val keys = filtered_cases.map(node => node.key)
          filtered_cases.foldLeft(keys.size == keys.distinct.size)((acc, node) => acc && is_pf_normalised(node, new_branch))
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          cases.keySet.toList.foldLeft(true)((acc, label) => acc && is_pf_normalised(cases.get(label).get, new_branch))
        }
        case End() => true
      }
    }
  }

  /* def is_disjunctive(node: Node, branch: List[Int] = Nil): Boolean = 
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
  } */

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
              val subs = unify(root_new, List(List(node, ancestor)))
              // latex(subs, "subs" + loop) 
              widen(root_old, subs, loop + 1)
            }
          }
          case Some(node, ancestor) => 
          {
            println("cycle rule: " + node.id + " -> " + ancestor.id)
            val subs = normalise(substitute(root_new, node, ancestor))		
            // latex(subs, "subs" + loop) 
            widen(root_old, subs, loop + 1)
          }
        }
      }
    }
  }

  def substitute(root: Node, node: Node, old_ancestor: Node): Node = normalise(substitute(root, node, old_ancestor, None, IntMap.empty).deref)

  def substitute(root: Node, node: Node, old_ancestor: Node, new_ancestor: Option[Node] = None, dejavu: IntMap[Node] = IntMap.empty): Node =
  {
    if root.equals(node) then new_ancestor.get
    else if !includes(root, node) then root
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

  def flatten(root: Node, dejavu: IntMap[Node] = IntMap.empty): Node =
  {
    if is_normalised(root) then root
    else if dejavu.contains(root.id) then dejavu(root.id)
    else
    {
      val hole = Hole()  
      val new_dejavu = dejavu + (root.id -> hole)

      val flat = root match
      {
        case n @ End() => n
        case Hole(node) => flatten(node, new_dejavu)
        case n @ Branch(dir: Boolean, role: String, cases: Map[String, Node]) => 
        {
          val labels = cases.keySet.toList
          val nodes = labels.map(label => flatten(cases(label), new_dejavu))
          Branch.apply(dir, role, labels zip nodes, n.getCo)
        }
        case Or(cases: List[Node]) => 
        {
          val flats = cases.map(node => flatten(node, new_dejavu))
          val nodes = flats.foldLeft(Nil:List[Node])((acc, node) => node match { case Or(cases) => acc.concat(cases)
                                                                                 case _         => acc.appended(node) })
          Or.apply(nodes)
        }
      }

      hole.set(flat)
      flat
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
  
  def dfs_repeated_pf(root: Node, depth: Int, dejavu: List[Int], branch: Map[Set[String], Node]): Option[(Node, Node)] = 
  {
    if dejavu.contains(root.id) then None
    else 
    {
      root match
      {
        case Hole(node) => dfs_repeated_pf(node, depth, dejavu, branch)
        case _          =>
        {
          val pf = root.pf(depth)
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
                cases.foldLeft(None:Option[(Node, Node)])((acc:Option[(Node, Node)], node: Node) => if acc.isEmpty then dfs_repeated_pf(node, depth, new_dejavu, new_branch) else acc)
              }
              case Branch(dir, role, cases) =>
              {
                val nodes = cases.keySet.map(label => cases.apply(label))
                nodes.foldLeft(None:Option[(Node, Node)])((acc:Option[(Node, Node)], node: Node) => if acc.isEmpty then dfs_repeated_pf(node, depth, new_dejavu, new_branch) else acc)
              }
              case End()    => None
            }
          }
        }
      }
    }
  }

  type AbsNode = (List[Int], Set[String], Node)

  def jungle_harvest(root: Node, depth: Int, dejavu: List[Int], indexs: List[Int], acc: List[AbsNode]): List[AbsNode] = 
  {
    if dejavu.contains(root.id) then acc
    else 
    {
      val new_dejavu = root.id::dejavu
      val new_acc = (indexs, root.pf(depth), root)::acc

      root match
      {
        case Hole(node) => jungle_harvest(node, depth, dejavu, indexs, acc)
        case Or(cases)  => 
        {
          val children = Range(0, cases.size)
          children.foldLeft(new_acc)((acc, index) => jungle_harvest(cases(index), depth, new_dejavu, indexs.appended(index), acc))
        }
        case Branch(dir, role, cases) =>
        {
          val labels = cases.keySet.toList
          val children = Range(0, cases.size)
          children.foldLeft(new_acc)((acc, index) => jungle_harvest(cases(labels(index)), depth, new_dejavu, indexs.appended(index), acc))
        }
        case End() => new_acc
      }
    }
  }

  def node_harvest(root: Node, dejavu: List[Int], acc: IntMap[Node]): IntMap[Node] = 
  {
    if dejavu.contains(root.id) then acc
    else 
    {
      val new_dejavu = root.id::dejavu
      val new_acc = acc.updated(root.id, root)

      if root.isCo then new_acc else root match
      {
        case Hole(node) => node_harvest(node, dejavu, acc)
        case Or(cases)  => 
        {
          cases.foldLeft(new_acc)((acc, node) => node_harvest(node, new_dejavu, acc))
        }
        case Branch(dir, role, cases) =>
        {
          val nodes = cases.keySet.map(label => cases(label))
          nodes.foldLeft(new_acc)((acc, node) => node_harvest(node, new_dejavu, acc))
        }
        case End() => new_acc
      }
    }
  }

  def ancestor_harvest(root: Node, depth: Int, dejavu: List[(Int, Set[String])], acc: (IntMap[Int], IntMap[List[Int]])): (IntMap[Int], IntMap[List[Int]]) = 
  {
    if root.isCo || dejavu.exists(pair => pair._1.equals(root.id)) then acc
    else 
    {
      val pf = root.pf(depth)
      val new_dejavu = dejavu.appended((root.id, pf))
      val ancestor = new_dejavu.find(pair => pair._2.equals(pf)).get._1

      val (ancestor_map, equiv_map) = acc
      val new_ancestor_map = ancestor_map.updated(root.id, ancestor)
      val new_equiv_map = equiv_map.updated(ancestor, root.id::(if equiv_map.contains(ancestor) then equiv_map(ancestor) else Nil))
      val new_acc = (new_ancestor_map, new_equiv_map)

      root match
      {
        case Hole(node) => ancestor_harvest(node, depth, dejavu, acc)
        case Or(cases)  => 
        {
          cases.foldLeft(new_acc)((acc, node) => ancestor_harvest(node, depth, new_dejavu, acc))
        }
        case Branch(dir, role, cases) =>
        {
          val nodes = cases.keySet.map(label => cases(label))
          nodes.foldLeft(new_acc)((acc, node) => ancestor_harvest(node, depth, new_dejavu, acc))
        }
        case End() => new_acc
      }
    }
  }

  def is_widened(root: Node, depth: Int): Boolean = is_widened(root, depth, Nil).isEmpty
  
  def is_widened(root: Node, depth: Int, dejavu: List[(Int, Set[String])]): Option[(Int, Int)] = 
  {
    if root.isCo || dejavu.exists(pair => pair._1.equals(root.id)) then None
    else 
    {
      val pf = root.pf(depth)
      val new_dejavu = dejavu.appended((root.id, pf))

      root match
      {
        case Hole(node) => is_widened(node, depth, dejavu)
        case Or(cases)  => 
        {
          val pair = dejavu.find(pair => pair._2.equals(pf)) 
          val acc = if pair.isDefined then Some((root.id, pair.get._1)) else None

          cases.foldLeft(acc)((acc, node) => if acc.isDefined then acc else is_widened(node, depth, new_dejavu))
        }
        case Branch(dir, role, cases) =>
        {
          val pair = dejavu.find(pair => pair._2.equals(pf)) 
          val acc = if pair.isDefined then Some((root.id, pair.get._1)) else None

          val nodes = cases.keySet.map(label => cases(label))
          nodes.foldLeft(acc)((acc, node) => if acc.isDefined then acc else is_widened(node, depth, new_dejavu))
        }
        case End() => None
      }
    }
  }

  def jungle_harvest2(root: Node, depth: Int, dejavu: List[Int] = Nil, acc: Map[Set[String], Set[Node]] = Map.empty): Map[Set[String], Set[Node]] = 
  {
    if dejavu.contains(root.id) then acc
    else 
    {
      val new_dejavu = root.id::dejavu
      val pf = root.pf(depth)
      val new_acc = acc.updated(pf, if acc.contains(pf) then acc(pf).incl(root) else Set(root))

      root match
      {
        case Hole(node) => jungle_harvest2(node, depth, dejavu, acc)
        case Or(cases)  => 
        {
          cases.foldLeft(new_acc)((acc, node) => jungle_harvest2(node, depth, new_dejavu, acc))
        }
        case Branch(dir, role, cases) =>
        {
          val nodes = cases.keySet.toList.map(label => cases(label))
          nodes.foldLeft(new_acc)((acc, node) => jungle_harvest2(node, depth, new_dejavu, acc))
        }
        case End() => new_acc
      }
    }
  }

  def widen4(root: Node, depth: Int = 1, debug: Boolean = false): Node =
  {
    val result = widen4(root, depth, 0, debug)
    normalise(result)
  }

  def widen4(root: Node, depth: Int, loop: Int, debug: Boolean): Node =
  {
    val start = System.nanoTime
    val triples = jungle_harvest(root, depth, Nil, Nil, Nil)
    val middle = System.nanoTime
    val groups = triples.groupBy(triple => triple._2).values.map(group => group.map(triple => triple._1))
    val equivs: List[List[List[Int]]] = groups.foldLeft(Nil: List[List[List[Int]]])((acc, group) => acc.concat(group_stems(List(group.head), Nil, group.tail)))
    
    // if (debug) println("widening step " + loop + ": merge " + equivs.map(equiv => equiv.map(indexs => if indexs.isEmpty then "\u03B5" else indexs.mkString(""))))
    val equiv = equivs.find(equiv => equiv.size != 1)
    if (debug && equiv.isDefined) then println("widening step " + loop + ": merge " + equiv.get.map(indexs => if indexs.isEmpty then "\u03B5" else indexs.mkString("")))

    if equivs.forall(equiv => equiv.size == 1) then return root
    else
    {
      val skeleton = ListMap[List[List[Int]], Hole]() ++ equivs.map(equiv => (equiv -> Hole()))		
      val map = ListMap[List[Int], Node]() ++ triples.map(triple => (triple._1 -> triple._3))	
      val inv = IntMap[List[Int]]() ++ triples.map(triple => (triple._3.id -> triple._1))	

      println("skeleton, map, inv = " + skeleton.size + ", " + map.size + ", " + inv.size)

      for (equiv <- skeleton.keys)
      {
        val result = map(equiv.head) match 
        {
          case Hole(node) => assert(false)
          case Or(cases)  => 
          {
            nodes_to_disjunct(equiv.foldLeft(Nil: List[Node])((acc, indexs) => acc.concat(or_selector(map(indexs)))), skeleton, inv)
          }
          case n @ Branch(dir, role, cases) =>
          {
            val labels = cases.keySet.toList.sorted
            val nodes = labels.map(label => nodes_to_disjunct(equiv.map(indexs => branch_selector(map(indexs), dir, role, label)), skeleton, inv))
            Branch.apply(dir, role, labels zip nodes, n.getCo)
          }
          case n @ End() =>
          {
            assert(equiv.size == 1)
            End.apply(n.getCo)
          }
        }
        skeleton(equiv).set(result) 
      }

      //normalise(skeleton(skeleton.keySet.find(equiv => equiv.contains(Nil)).get))
      val finish = System.nanoTime
      if (debug)
      {
        val duration1 = (middle - start) / 1e6d
        val duration2 = (finish - middle) / 1e6d
        println("duration1, duration2 = " + duration1 + ", " + duration2)
      }
      skeleton(skeleton.keySet.find(equiv => equiv.contains(Nil)).get)
    }
  }

  def widen44(root: Node, depth: Int, debug: Boolean = false): Node = 
  {
    val reduce = widen44(root, depth, 0, debug)  /* not necessarily sharing free */
    if !is_well_formed(reduce) then 		 /* not necessarily widened either: consider or node with {p?a} for pf set with 2 children each with {p?a} */
    {
      latex(reduce, "reduce")
      assert(false)
    }
    else normalise(reduce)
  }
  
  def widen44(root: Node, depth: Int, loop: Int, debug: Boolean): Node =
  {
    val start = System.nanoTime
    val inv_map = node_harvest(root, Nil, IntMap.empty)
    val midway = System.nanoTime
    val (ancestor_map, equiv_map) = ancestor_harvest(root, depth, Nil, (IntMap.empty, IntMap.empty))
    val halfway = System.nanoTime
    
    if (debug)
    {
      println("ancestor_map = " + ancestor_map)
      println("equiv_map = " + equiv_map)
    }

    if equiv_map.forall(maplet => maplet._2.size == 1) then return root
    else
    {
      val skeleton_map = IntMap[Hole]() ++ equiv_map.map(maplet => (maplet._1 -> Hole()))		
      
      if (debug) println("skeleton_map, ancestor_map, equiv_map, inv_map = " + skeleton_map.size + ", " + ancestor_map.size + ", " + equiv_map.size + ", " + inv_map.size)

      for (maplet <- equiv_map)
      {
        if (debug) println("maplet = " + maplet)

        val result = inv_map(maplet._1) match 
        {
          case Hole(node) => assert(false)
          case Or(cases)  => 
          {
            val nodes = normalise_expand_acc(maplet._2.foldLeft(Nil:List[Node])((acc, id) => acc.concat(or_selector(inv_map(id)))), Nil)
                
            val (co_nodes, nonco_nodes) = nodes.partition(node => node.isCo)
            val distinct_co_nodes = co_nodes.groupBy(node => node.getCo.get).foldLeft(Nil:List[Node])((acc, pair) => pair._2.head::acc)
            val distinct_nonco_nodes: List[Node] = nonco_nodes.map(node => ancestor_map(node.id)).distinct.map(id => skeleton_map(id))

            Or.apply(distinct_nonco_nodes.concat(distinct_co_nodes))
          }
          case n @ Branch(dir, role, cases) =>
          {
            if n.isCo then n
            else
            {
              val labels = cases.keySet.toList
              var pairs = List[(String, Node)]()
              for (label <- labels)
              {
                val nodes = normalise_expand_acc(maplet._2.map(id => branch_selector(inv_map(id), dir, role, label)), Nil)
                
                val (co_nodes, nonco_nodes) = nodes.partition(node => node.isCo)
                val distinct_co_nodes = co_nodes.groupBy(node => node.getCo.get).foldLeft(Nil:List[Node])((acc, pair) => pair._2.head::acc)
                val distinct_nonco_nodes: List[Node] = nonco_nodes.map(node => ancestor_map(node.id)).distinct.map(id => skeleton_map(id))

                pairs = (label, Or.apply(distinct_nonco_nodes.concat(distinct_co_nodes)))::pairs
              }
              Branch.apply(dir, role, pairs)
            }
          }
          case n @ End() => n
        }
        skeleton_map(maplet._1).set(result) 
      }

      val entry = skeleton_map(root.id)

      if (debug)
      {
        val finish = System.nanoTime
        val duration1 = (midway - start) / 1e6d
        val duration2 = (halfway - midway) / 1e6d
        val duration3 = (finish - halfway) / 1e6d

        println("duration1, duration2, duration3 = " + duration1.round + ", " + duration2.round + ", " + duration3.round)
      }
      
      entry
    }
  }
  
  def branch_selector(node: Node, dir: Boolean, role: String, label: String): Node = node match
  {
    case Branch(dir, role, cases) => cases(label)
    case _                        => assert(false)
  }

  def or_selector(node: Node): List[Node] = node match
  {
    case Or(cases) => cases
    case _         => assert(false)
  }

  def nodes_to_disjunct(nodes: List[Node], skeleton: Map[List[List[Int]], Node], inv: Map[Int, List[Int]]): Node = 
  {
    val equivs = skeleton.keySet
    // println("nodes = " + nodes.map(node => node.deref.id))
    // println("invs = " + nodes.map(node => inv(node.deref.id)))

    val disjuncts = nodes.map(node => equivs.find(equiv => equiv.contains(inv(node.deref.id))).get).distinct
    Or.apply(disjuncts.map(disjunct => skeleton(disjunct)))
  }

  def group_stems(todo: List[List[Int]], done: List[List[Int]], residual: List[List[Int]]): List[List[List[Int]]] = todo match
  {
    case Nil          => done::(if residual.isEmpty then Nil else group_stems(List(residual.head), Nil, residual.tail))
    case indexs::todo => 
    {
      val pair = residual.partition(stem => stem.startsWith(indexs, 0) || indexs.startsWith(stem, 0))
      group_stems(todo.concat(pair._1), indexs::done, pair._2)
    }
  }

  @tailrec def group_stems_acc(todo: List[List[Int]], done: List[List[Int]], residual: List[List[Int]], acc:List[List[List[Int]]] = Nil): List[List[List[Int]]] = todo match
  {
    case Nil          => if residual.isEmpty then (done::acc).reverse else group_stems_acc(List(residual.head), Nil, residual.tail, done::acc)
    case indexs::todo => 
    {
      val pair = residual.partition(stem => stem.startsWith(indexs, 0) || indexs.startsWith(stem, 0))
      group_stems_acc(todo.concat(pair._1), indexs::done, pair._2, acc)
    }
  }

  def dfs_all_pf(root: Node, depth: Int, dejavu: List[Int], branch: Map[Set[String], Node], collect: List[(Node, Node)] = Nil): List[(Node, Node)] = 
  {
    if dejavu.contains(root.id) then collect
    else 
    {
      root match
      {
        case Hole(node) => dfs_all_pf(node, depth, dejavu, branch, collect)
        case _          =>
        {
          val pf = root.pf(depth)
          if branch.contains(pf) then (root, branch.apply(pf))::collect
          else
          {
            val new_dejavu = root.id::dejavu
            val new_branch = branch + (pf -> root)
            root match
            {
              case Hole(node) => assert(false)
              case Or(cases)  => 
              {
                cases.foldLeft(collect)((acc:List[(Node, Node)], node: Node) => dfs_all_pf(node, depth, new_dejavu, new_branch, acc))
              }
              case Branch(dir, role, cases) =>
              {
                val nodes = cases.keySet.map(label => cases.apply(label))
                nodes.foldLeft(collect)((acc:List[(Node, Node)], node: Node) => dfs_all_pf(node, depth, new_dejavu, new_branch, acc))
              }
              case End()    => collect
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

  def widen2(root: Node, depth: Int = 1, debug: Boolean = false): Node = widen2(root, depth, 0, debug)
  
  @tailrec def widen2(root: Node, depth:Int, loop: Int, debug: Boolean): Node =
  {
    val pair = dfs_repeated_pf(root, depth, Nil, Map.empty)
    pair match
    {
      case None                   => 
      {
        if (debug) println("widening step " + loop + ": no rule applicable")
        root
      }
      case Some((node, ancestor)) => 
      {
        if subset(node, ancestor) then
        {
          val subs = substitute(root, node, ancestor)
          if (debug)
          {
            println("widening step " + loop + ": introduce cycle from " + node.id + " to " + ancestor.id)
            latex(subs, "subs" + loop) 
          }
          assert (is_normalised(subs))
          widen2(subs, depth, loop + 1, debug)
        }
        else
        {
          val subs = unify(root, List(List(node, ancestor)))
          if (debug)
          {
            println("widening step " + loop + ": unify " + node.id + " and " + ancestor.id)
            latex(subs, "subs" + loop) 
          }
          widen2(subs, depth, loop + 1, debug) 
        }
      }
    }
  }

  /* normalisation needs to be reworked using bfs rather than dfs */

  def widen3(root: Node, depth: Int = 1, debug: Boolean = false): Node = widen3(root, depth, 0, debug)
  
  @tailrec def widen3(root: Node, depth: Int, loop: Int, debug: Boolean): Node =
  {
    val pairs = dfs_all_pf(root, depth, Nil, Map.empty, Nil)
    if (debug) println("clashes = " + pairs.map((node, ancestor) => (node.id, ancestor.id)))

    if (pairs.isEmpty) root
    else
    {
      pairs.find((node, ancestor) => subset(node, ancestor)) match
      {
        case Some((node, ancestor)) => 
        {
          val subs = substitute(root, node, ancestor)
          if (debug)
          {
            println("widening step " + loop + ": introduce cycle from " + node.id + " to " + ancestor.id)
            latex(subs, "subs" + loop) 
          }
          assert (is_normalised(subs))
          widen3(subs, depth, loop + 1, debug)
        }
        case None                   => 
        {
          //val equivs = pairs.map((node, ancestor) => List(node, ancestor))
          //val subs = unify(root, equivs)
          val pair = pairs.head
          val subs = unify(root, List(List(pair._1, pair._2)))
          if (debug)
          {
            println("widening step " + loop + ": unify " + pair._1.id + " and " + pair._2.id)
            latex(subs, "subs" + loop) 
          }
          widen3(subs, depth, loop + 1, debug) 
        }
      }
    }
  }

  @tailrec def compress(root: Node, depth: Int, loop: Int, debug: Boolean): Node =
  {
    val pairs = dfs_all_pf(root, depth, Nil, Map.empty, Nil)
    if (debug) println("clashes = " + pairs.map((node, ancestor) => (node.id, ancestor.id)))

    if (pairs.isEmpty) root
    else
    {
      pairs.find((node, ancestor) => subset(node, ancestor)) match
      {
        case Some((node, ancestor)) => 
        {
          val subs = substitute(root, node, ancestor)
          if (debug)
          {
            println("compression step " + loop + ": introduce cycle from " + node.id + " to " + ancestor.id)
            latex(subs, "subs" + loop) 
          }
          assert (is_normalised(subs))
          compress(subs, depth, loop + 1, debug)
        }
        case None                   => root
      }
    }
  }

  def widen5(root: Node, depth: Int, debug: Boolean): Node =
  {
    val equivs = jungle_harvest2(root, depth)
    println("equivs = " + equivs)
    pf_normalise(root.pf(depth), depth, equivs, Map.empty, debug)
  }

  def pf_normalise(pf: Set[String], depth: Int, equivs: Map[Set[String], Set[Node]], dejavu: Map[Set[String], Node], debug: Boolean): Node = 
  {
    if (debug) println("pf = " + pf)

    if dejavu.contains(pf) then dejavu(pf)
    else 
    {
      val hole = Hole()  
      val new_dejavu = dejavu + (pf -> hole)
    
      //val groups = normalise_divvy(normalise_expand(equivs(pf).toList, Nil))
      val pfs = normalise_expand(equivs(pf).toList, Nil).map(node => node.pf(depth)).distinct
      val groups = pfs.map(pf => equivs(pf).toList)

      if (debug) println("pfs = " + pfs)
      //if (debug) println("groups = " + groups.map(group => group.map(node => node.id)))

      val normalised_groups = pfs.map(pf => pf_normalise_group(equivs(pf).toList, depth, equivs, new_dejavu, debug))

      hole.set(Or.apply(normalised_groups))
      hole 
    }
  }

  def pf_normalise_group(nodes: List[Node], depth: Int, equivs: Map[Set[String], Set[Node]], dejavu: Map[Set[String], Node], debug: Boolean): Node = 
  {
    if (nodes.size == 1 && nodes.head.isCo)
    {  
      if is_normalised(nodes.head) then nodes.head
      else 
      {
        latex(nodes.head, "co")
        assert(false)
      }
    }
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
          val norms = labels.map(label => Or.apply(normalise_branch(nodes, label).map(node => node.pf(depth)).distinct.map(pf => pf_normalise(pf, depth, equivs, dejavu, debug))))
          Branch.apply(dir, role, labels zip norms)
        }
        case _ => assert(false)
      }
    }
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

  def includes(root: Node, target: Node, branch: List[Int] = Nil): Boolean = 
  {
    if root.id == target.id then true
    else if branch.contains(root.id) then false
    else
    {  
      val new_branch = root.id::branch
      root match 
      {
        case Hole(root) => includes(root, target, new_branch)
        case Or(cases)  => 
        {
          cases.foldLeft(false)((acc, root) => if acc then acc else includes(root, target, new_branch)) 
        }
        case Branch(dir, role, cases) =>
        {
          val nodes = cases.keySet.toList.map(label => cases.apply(label)) 
          nodes.foldLeft(false)((acc, root) => if acc then acc else includes(root, target, new_branch))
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

  def widening_points_path_sensitivity(root: Node, k: Int, branch: List[Int] = Nil): Set[List[Int]] =
  {
    val path_sensitive_node = root.id::branch.take(k-1)
    if branch.containsSlice(path_sensitive_node) then Set(path_sensitive_node)
    else root match 
    {
      case Hole(node) => widening_points_path_sensitivity(node, k, branch)
      case Or(cases)  => 
      {
        cases.foldLeft(Set.empty)((acc, node) => acc.concat(widening_points_path_sensitivity(node, k, root.id::branch)))
      }
      case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
      {
        val nodes = cases.keySet.toList.map(label => cases.apply(label))
        nodes.foldLeft(Set.empty)((acc, node) => acc.concat(widening_points_path_sensitivity(node, k, root.id::branch)))
      }
      case End()      => Set.empty
    }
  }

  def first_actions(root: Node, branch: List[Int] = Nil): Set[String] =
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
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) => Set(action(dir, role))
        case End()      => Set.empty
      }
    }
  }

  def action(dir: Boolean, role: String) = dir match
  {
    case true  => role + "!"
    case false => role + "?"
  }

}
