case class Hole(private var node: Node = null) extends Node
{
  def get: Node = 
  {
    assert (node != null)
    node
  }
  
  def set(_node: Node): Unit =
  {
    assert (node == null)
    node = _node
  }

  def isDefined: Boolean = node != null 
  def cycles(branch: List[Int]) = if (isDefined) then get.cycles(branch) else Nil
  override def toString: String = if (isDefined) then get.toString else "{null}"
  def toString(cycles: List[Int], branch: List[Int]) = if (isDefined) then get.toString(cycles, branch) else "{null}"

  def key = get.key
  override def pf = get.pf
  override def pf(depth: Int) = get.pf(depth)
  def succs = get.succs

  def compare(that: Hole): Int = get.compare(that)

  override def deref = get.deref
}
