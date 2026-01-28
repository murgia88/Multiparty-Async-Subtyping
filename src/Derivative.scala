import java.io._
import java.time._
import scala.collection.mutable.HashSet
import scala.collection.mutable.HashMap
import scala.collection.immutable.ListSet
import scala.collection.immutable.IntMap
import scala.annotation.tailrec

object Derivative
{

  def main(args: Array[String]) =
  {
    val hole = Hole()
    hole.set(Branch.recv("p", "a", Branch.recv("p", "b", Branch.recv("p", "a", Branch.recv("p", "b", Branch.send("p", "x", hole, "y", hole))))))
    val tail = Graph.resetCo(hole)

    val hole1 = Hole()
    val hole2 = Hole()

    hole1.set(Branch.recv("p", "a", Or.apply(hole1, hole2)))
    hole2.set(Branch.recv("p", "b", Or.apply(hole1, tail)))
    Graph.latex(hole2, "hole2")
    
    val deriv = Delta("p", "x", hole2, 1).get
    Graph.latex(deriv, "deriv")

    val norm = Graph.widen4(deriv, 1, false)
    Graph.latex(norm, "norm")
  }

  def derivative(dir: Boolean, role: String, label: String, node: Node, degree: Int, loop: Int = 0): Option[Node] =
  {
    if dir then Delta(role, label, node, degree) else delta(role, label, node, loop)
    /* deriv match
    {
      case None => None
      case Some(root) => 
      {
        val big = Graph.size(root)
        println("warning: " + root.id + ", " + big)
        Some(root)
      }
    } */
  }

  def Delta(role: String, label: String, node: Node, degree: Int, debug: Boolean = false): Option[Node] =
  {
    val deriv = Delta(role, label, node, degree, IntMap.empty) 
    deriv match
    {
      case Maybe(None) => None
      case _           => Some(Graph.normalise(derivative_trim(deriv))) 
      /* case _           => Some(derivative_trim(deriv)) */
    }
  }
  
  def Delta(role: String, label: String, node: Node, degree: Int, dejavu: IntMap[Node]): Maybe = 
  {
    if (node.isCo)
    {
      val deriv = Delta_type(role, label, node, degree, Nil)
      Maybe.apply(deriv)
    }
    else if dejavu.contains(node.id) then Maybe.apply(Some(dejavu.get(node.id).get))
    else node match
    { 
      case Hole(node) => Delta(role, label, node, degree, dejavu)
      case Or(cases) => 
      {
        val maybe = Maybe()  
        val new_dejavu = dejavu + (node.id -> maybe)
    
        val derivs = cases.map(node => Delta(role, label, node.deref, degree, new_dejavu))

        /* println("or       = " + node)
        println("or cases = " + derivs.map(deriv => deriv.isNone)) */

        val deriv = if (derivs.foldLeft(false)((acc, deriv) => acc || deriv.isNone)) None else Some(Or.apply(derivs))
         
        maybe.set(deriv)
        maybe
      }
      case Branch(true, br_role, cases) =>
      {
        val maybe = Maybe()  
        val new_dejavu = dejavu + (node.id -> maybe)

        val deriv: Option[Node] = if (role.equals(br_role))
        {
          if (!cases.contains(label)) None else Some(cases.get(label).get)
        }
        else 
        {
          val br_labels = cases.keySet.toList
          val nodes = br_labels.map(l => cases.get(l).get)
          val derivs = br_labels.map(br_label => Delta(role, label, cases.apply(br_label).deref, degree, new_dejavu))

          val map = (br_labels zip derivs).filter((label, deriv) => !deriv.isNone)
          if (map.isEmpty) None else Some(Branch.apply(true, br_role, map)) 
        }

        maybe.set(deriv) 
        maybe
      }
      case Branch(false, br_role, cases) =>
      {
        val maybe = Maybe()  
        val new_dejavu = dejavu + (node.id -> maybe)

        val br_labels = cases.keySet.toList
        val derivs = br_labels.map(br_label => Delta(role, label, cases.apply(br_label).deref, degree, new_dejavu)) 
          
        val map = (br_labels zip derivs).filter((label, deriv) => !deriv.isNone)

        maybe.set(Some(Branch.apply(false, br_role, map)))
        maybe
      }
      case End() => Maybe.apply(None)
    }
  }

  def Delta_type(role: String, label: String, node: Node, degree: Int, branch: List[Int]): Option[Node] = 
  {
    if (branch.count(id => id == node.id) >= degree) then None
    else
    {
      val new_branch = branch.appended(node.id)
      node match
      { 
        case Hole(node) => Delta_type(role, label, node, degree, new_branch)
        case Or(cases)  => assert(false)
        case Branch(true, br_role, cases) =>
        {
          if (role.equals(br_role))
          {
            if (!cases.contains(label)) None else Some(cases.get(label).get)
          }
          else 
          {
            val br_labels = cases.keySet.toList
            val derivs = br_labels.map(br_label => Delta_type(role, label, cases.apply(br_label), degree, new_branch))
            val map = (br_labels zip derivs).filter((label, deriv) => deriv.isDefined).map((label, deriv) => (label, deriv.get))
            if (map.isEmpty) None else Some(Branch.apply(true, br_role, map))
          }
        }
        case Branch(false, br_role, cases) =>
        {
          val br_labels = cases.keySet.toList
          val derivs = br_labels.map(br_label => Delta_type(role, label, cases.apply(br_label), degree, new_branch))
          if derivs.contains(None) then None else Some(Branch.apply(false, br_role, br_labels zip (derivs.flatten)))
        }
        case End() => None
      }
    }
  }

  def delta(role: String, label: String, node: Node, loop: Int): Option[Node] = 
  {
    recv_derivative(node,role,label) match
    {
      case None => None
      case Some(deriv) => Some(Graph.normalise(deriv))
    }
  }

  def delta_type(root: Node, role: String, label: String, dejavu: List[Int] = Nil, loop: Int = 0): Option[Node] = 
  {
    if dejavu.contains(root.id) then None
    else root match
    {
      case End() => None
      case Hole(node) => delta_type(node, role, label, dejavu, loop+1)
      case Or(_) => assert(false)
      case Branch(dir, roleB, cases) => 
      {
        if dir then None //dir = true means node is output
        else if role.equals(roleB) then
        {
          if cases.contains(label) then Some(cases(label)) else None
        }
        else 
        {
          val cases_options = cases.map((s,n) => (s -> delta_type(n, role, label, root.id::dejavu, loop+1)))
          val new_cases = cases_options.filter((s,o) => o.isDefined).map((s,o) => (s -> o.get))
          if (new_cases.isEmpty) None else Some(Branch.apply(dir, roleB, new_cases))
        }
      }
    }
  }
  
  def recv_derivative(node: Node, role: String, action: String, dejavu: IntMap[Node] = IntMap.empty): Option[Node] = 
  {
    if dejavu.contains(node.id) then Some(dejavu.apply(node.id))
    else if node.isCo then delta_type(node, role, action)
    else node match
    {
      case End() => None
      case Hole(node) => recv_derivative(node, role, action, dejavu)
      case Branch(dir, roleB, cases) =>
      {
        if (dir) then None
        else if (role.equals(roleB)) then if cases.contains(action) then Some(cases.apply(action)) else None
        else
        {
          val hole = Hole()
          val new_dejavu = dejavu + (node.id -> hole)

          val cases_options = cases.map((a,n) => (a -> recv_derivative(n,role,action,new_dejavu)))
          val new_cases = cases_options.filter((s,o) => o.isDefined).map((s,o) => (s -> o.get))

          if new_cases.isEmpty then None 
          else 
          {
            hole.set(Branch.apply(dir, roleB, new_cases))
            Some(hole)
          }
        }
      } 
      case Or(cases) =>
      {
        val hole = Hole()
        val new_dejavu = dejavu + (node.id -> hole)

        val cases_options = cases.map(n => recv_derivative(n,role,action,new_dejavu))
        val new_cases = cases_options.filter(o => o.isDefined).map(o => o.get)

        if new_cases.isEmpty then None 
        else 
        {
          hole.set(if new_cases.size == 1 then new_cases.head else Or.apply(new_cases))
          Some(hole)
        }
      }
    }
  }
 
  def recv_coverage(root: Node, role: String, labels: List[String], dejavu: List[Int] = Nil): Boolean = 
  {
    if dejavu.contains(root.id) then !root.isCo
    else root match
    {
      case End()                       => false
      case Hole(node)                  => recv_coverage(node, role, labels, dejavu)
      case Branch(true, _, _)          => false
      case Branch(false, roleB, cases) => if role.equals(roleB) then
                                            labels.exists(label => cases.contains(label))
                                          else
                                            cases.keys.foldLeft(true)((acc, label) => acc && recv_coverage(cases(label), role, labels, root.id::dejavu))
      case Or(cases)                   => cases.foldLeft(true)((acc, node) => acc && recv_coverage(node, role, labels, root.id::dejavu))
    }
  } 

  def derivative_trim(node: Node, dejavu: IntMap[Node] = IntMap.empty): Node = 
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
        case n @ Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          val labels = cases.keySet.toList
          val derivs = labels.map(label => derivative_trim(cases.apply(label), new_dejavu))
          Branch.apply(dir, role, labels zip derivs, n.getCo)
        }
        case n @ End() => End.apply(n.getCo)
      }
      hole.set(deriv) 
      hole
    }
  }

}
