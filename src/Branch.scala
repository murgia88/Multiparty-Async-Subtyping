case class Branch(dir: Boolean, role: String, cases: Map[String, Node]) extends Node
{
  /* dir = true for send and false for recv */

  def separator = if (dir) then oplus + debug else ampersand + debug

  def key = role + dir_render + "(" + cases.keySet.toList.sorted.mkString("-") + ")"
  def pf(depth: Int): Set[String] = 
  {
    if depth == 0 then Set("")
    else if isCo then Set(getCo.get.toString)
    else 
    {
      val labels = cases.keySet.toList.sorted
      val sets: List[Set[String]] = labels.map(label => cases.apply(label).pf(depth - 1))
      val prod: List[List[String]] = Node.product(sets)
      val tuples = prod.map(tuple => (labels zip tuple).map((label, pf) => role + dir_render + label + (if pf.isEmpty then pf else ".(" + pf + ")")).mkString("+"))
      tuples.toSet
    }
  }

  def dir_render: String = if (dir) then "!" else "?"

  def succs = cases.keySet.toList.sorted.map(label => cases.apply(label))

  def cycles(branch: List[Int]) =
  {
    if branch.contains(id) then List(id)
    else
    {
      val new_branch = branch.appended(id)
      val loops = cases.toList.map((label, node) => node.cycles(new_branch))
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
      val suffix = cases.toList.map((label, hole) => role + "!" + debug + label + "." + hole.toString(cycles, new_branch)).mkString(separator)
      if cases.size == 1 then
        prefix + suffix
      else
        prefix + "(" + suffix + ")"
    }
  }
  
}

object Branch 
{
  def send(role: String, label: String, node: Node): Node = apply(true, role, Map(label -> node))

  def send(role: String, label1: String, node1: Node, label2: String, node2: Node): Node =
    apply(true, role, Map(label1 -> node1, label2 -> node2))

  def recv(role: String, label: String, node: Node): Node = apply(false, role, Map(label -> node))

  def recv(role: String, label1: String, node1: Node, label2: String, node2: Node): Node =
    apply(false, role, Map(label1 -> node1, label2 -> node2))

  def apply(dir: Boolean, role: String, cases: List[(String, Node)]): Node = apply(dir, role, cases.toMap)
  
  def apply(dir: Boolean, role: String, cases: Map[String, Node]): Node = new Branch(dir, role, cases)
  
  def apply(dir: Boolean, role: String, cases: List[(String, Node)], co: Option[Int]): Node = 
  {
    val node = apply(dir, role, cases)
    node.setCo(co)
    node
  }

  def apply(dir: Boolean, role: String, cases: Map[String, Node], co: Option[Int]): Node = 
  {
    val node = apply(dir, role, cases)
    node.setCo(co)
    node
  }

}
