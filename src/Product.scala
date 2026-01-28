import scala.collection.immutable.Set 

object Product
{
  def main(args: Array[String]) = 
  {
    val s1 = Set("a", "b")
    val s2 = Set("c", "d")
    val s3 = Set("e")
    val prod = product(List(s1, s2, s3)).map(tuple => tuple.mkString("+"))
    println("prod = " + prod)
  }

  def product(sets: List[Set[String]]): List[List[String]] = sets match
  {
    case Nil       => List(Nil)
    case set::sets => 
    {
      val elems = set.toList
      val tuples = product(sets)
      for (elem <- elems; tuple <- tuples) yield elem::tuple
    } 
  }

}
