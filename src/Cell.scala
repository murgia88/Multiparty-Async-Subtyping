class Cell(val value: Int, p: => Cell, n: => Cell)
{
  lazy val prev = p
  lazy val next = n
}

object Cell
{
  def main(args: Array[String]) =
  {
    lazy val e1: Cell = Cell.apply(1, null, e2)
    lazy val e2: Cell = Cell.apply(2, e1, e3)
    lazy val e3: Cell = Cell.apply(3, e2, null)

    println(e1.next.next.value)
    println(e3.prev.prev.value)
    println(e1.next.next.prev.value)
  }

  def apply(value: Int, p: => Cell, n: => Cell) = new Cell(value, p, n) 
}
