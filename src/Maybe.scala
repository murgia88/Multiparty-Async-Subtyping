case class Maybe(private var node: Option[Node] = null) extends Node
{
  override def isNone: Boolean = (node != null) && !get.isDefined   // Definately None

  def get: Option[Node] = 
  {
    assert (node != null)
    node
  }
  
  def set(_node: Option[Node]): Unit =
  {
    assert (node == null)
    node = _node
  }

  def cycles(branch: List[Int]) = 
  {
    val maybe = get
    if (maybe.isDefined) then maybe.get.cycles(branch) else Nil
  }

  override def toString: String = 
  {
    val maybe = get
    if (maybe.isDefined) then "<" + get.toString + ">" else "None"
  }

  def toString(cycles: List[Int], branch: List[Int]) = 
  {
   val maybe = get
   if (maybe.isDefined) then "<" + maybe.get.toString(cycles, branch) + ">" else "None"
  }

  def key = get.get.key
  //def pf = get.get.pf
  def pf(depth: Int) = get.get.pf(depth)
  def succs = get.get.succs

  def compare(that: Maybe): Int = get.get.compare(that)
}
