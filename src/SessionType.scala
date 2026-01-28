import scala.collection.mutable.HashSet
import scala.collection.mutable.HashMap

enum SessionType {
  case Rec(rvar: String, t:SessionType)
  case Var(name: String)
  case Choice(list: List[(Char,String,SessionType)])
  case MChoice(list: List[(String,Char,String,SessionType)])
  case Fin

  override def toString: String = this match
  {
    case Fin          => "end"
    case Rec(v,st)    => "rec " + v + " . " + st
    case Var(x)       => x.toString
    case Choice(list) => 
    {
      val s = list.map((c, s, st) => "p" + c + s + "; " + st).mkString(", ")
      if (list.size > 1) then "[" + s + "]" else s
    }
    case MChoice(list) => 
    {
      val s = list.map((p, c, s, st) => p + c + s + "; " + st).mkString(", ")
      if (list.size > 1) then "[" + s + "]" else s
    }
  }

  def isWellFormed() = isWellFormedAux(this,List())

  private def isWellFormedAux(st:SessionType, env:List[String]):Boolean = st match
    case Fin => true
    case Rec(v,st1) => isContractive(st1,List(v)) && isWellFormedAux(st1,v::env)
    case Var(v) => env.contains(v)
    case Choice(list) => if list.isEmpty then false
      else (list.head._1.equals('!') || list.head._1.equals('?')) && list.forall(x => x._1.equals(list.head._1)) &&
        noDuplicates(list.map(x => (x._2))) && list.forall(x => isWellFormedAux(x._3,env))
    case MChoice(list) => if list.isEmpty then false
      else (list.head._2.equals('!') || list.head._2.equals('?')) && list.forall(x => x._2.equals(list.head._2)) &&
        noDuplicates(list.map(x => (x._3))) && list.forall(x => isWellFormedAux(x._4,env))

  private def noDuplicates(list:List[String]):Boolean = 
  list match
      case Nil => true
      case x::list1 => !list1.contains(x) && noDuplicates(list1)
      
  private def isContractive(st:SessionType,list:List[String]):Boolean = st match
  	case Rec(v,st1) => isContractive(st1,v::list)
  	case Var(v) => !list.contains(v)
  	case _ => true

  def convert = SessionType.convert(this, Map.empty)
}

object SessionType
{
  def convert(st: SessionType, dejavu: Map[String, Node]): Node = st match
  {
    case Fin => End.apply
    case Rec(v, st) => 
    {
      val hole = Hole()
      val new_dejavu = dejavu + (v -> hole)

      val conv = convert(st, new_dejavu)
      hole.set(conv)
      conv
    }
    case Var(v) => dejavu.apply(v)
    case Choice(list) =>
    {
      val dir = list.head.equals('!')
      val labels = list.map(tuple => tuple._2)
      val nodes = list.map(tuple => convert(tuple._3, dejavu))
      Branch.apply(dir, "dummy", labels zip nodes)
    }
    case MChoice(list) =>
    {
      val dir = list.head._2.equals('!')
      val role = list.head._1
      val labels = list.map(tuple => tuple._3)
      val nodes = list.map(tuple => convert(tuple._4, dejavu))
      Branch.apply(dir, role, labels zip nodes)
    }
  }

}
