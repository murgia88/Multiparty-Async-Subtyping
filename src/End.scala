case class End() extends Node
{
  def successors: List[Node] = List()

  def cycles(branch: List[Int]) = Nil

  override def toString: String = "end" + debug 

  def toString(cycles: List[Int], branch: List[Int]): String = 
    if cycles.contains(id) then id + colon + "end" else "end" + debug

  def key = "end"
  def pf(depth: Int) = 
  {
    if depth == 0 then Set("") 
    else if isCo then Set(getCo.get.toString)
    else Set(key)
  }
  def succs = Nil
}

object End
{
   def apply: Node = new End()
   def apply(co: Option[Int]): Node = 
   {
     val node = apply
     node.setCo(co)
     node
   }
}
