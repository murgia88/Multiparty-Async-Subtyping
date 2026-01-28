import scala.collection.immutable.List
import scala.collection.immutable.Set

case class Or(cases: List[Node]) extends Node
{
  def cycles(branch: List[Int]) =
  {
    if branch.contains(id) then List(id)
    else
    {
      val new_branch = branch.appended(id)
      val loops = cases.map(node => node.cycles(new_branch))
      val merge = loops.foldRight(List.empty[Int])((acc:List[Int], l: List[Int]) => { acc.concat(l) })
      merge.distinct
    }
  }

  def toString(cycles: List[Int], branch: List[Int]): String =                                           
  { 
    val new_branch = branch.appended(id)
    if branch.contains(id) then
      "t" + subscript(id)
    else
    {
      val prefix = if cycles.contains(id) then mu + "t" + subscript(id) + "." else ""
      val suffix = cases.map(hole => hole.toString(cycles, new_branch)).mkString(union + debug)

      if cases.size == 1 then
        prefix + suffix
      else 
        prefix + "(" + suffix + ")"
    }
  }

  def key = "or"
  def pf(depth: Int) =
  {
    val sets = cases.map(node => node.pf(depth))
    sets.foldRight(Set.empty)((acc:Set[String], set: Set[String]) => { acc.union(set) })
  }

  def succs = key_ordered_cases
  def key_ordered_cases = 
  {
    val keys = cases.map(node => node.key)
    (keys zip cases).sortBy(_._1).map(pair => pair._2)
  }
}

object Or
{
  def apply(node: Node): Node = apply(List(node))
  
  def apply(node1: Node, node2: Node): Node = apply(List(node1, node2))
  
  def apply(cases: List[Node]): Node = 
  {
    if (cases.size == 0) assert(false)
    else if (cases.size == 1) cases.head
    else new Or(cases) 
  }

  def apply(cases: List[Node], co: Option[Int]): Node = 
  {
    val node = apply(cases) 
    node.setCo(co)
    node
  }
}
