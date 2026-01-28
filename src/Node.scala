import scala.collection.immutable.Set 

abstract class Node(private var co: Option[Int] = None) extends Ordered[Node]
{
  val mu: String = "\u03bc"
  val colon: String = ":"
  val maplet: String = "\u21A6"
  val oplus: String = "\u2295"
  val ampersand: String = "\u0026" 
  val union: String = "\u222a" 

  private val unicode = Array("\u2080", "\u2081", "\u2082", "\u2083", "\u2084", "\u2085", "\u2086", "\u2087", "\u2088", "\u2089")
  def subscript(id: Int) = id.toString.toList.map{ x => unicode(x.toInt - '0'.toInt) }.mkString

  val id: Int = Node.unique_id
  override def equals(that: Any): Boolean = that match
  {
    case node: Node => id.equals(node.id)
    case _ 	    => false
  } 
  val debug: String = if (true) then subscript(id) else "" 

  def isNone: Boolean = false
  
  def cycles(branch: List[Int]): List[Int]
  override def toString: String = toString(cycles(Nil), Nil)
  def toString(cycles: List[Int], branch: List[Int]): String 

  def key: String
  def pf: Set[String] = pf(1)
  def pf(depth: Int): Set[String]
  def succs: List[Node]
  def pf_equals(that: Node): Boolean =
  {
    val pf1 = this.pf
    val pf2 = that.pf
    pf1.subsetOf(pf2) && pf2.subsetOf(pf1)
  }
  def pf_subset(that: Node): Boolean = this.pf.subsetOf(that.pf) 
  
  def setCo(id: Option[Int]): Unit = { co = id }
  def getCo: Option[Int] = co
  def isCo = co.isDefined

  def compare(that: Node): Int = key.compare(that.key)

  def deref: Node = this
}

object Node
{
  val tikz_oplus: String = "\\oplus"
  val tikz_ampersand: String = "\\&" 
  val tikz_union: String = "\\cup" 

  private var fresh_id = 0
  def memory_usage: Int = fresh_id

  def unique_id: Int =
  {
    val id = fresh_id
    fresh_id = fresh_id + 1
    id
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
