import scala.util.parsing.combinator.*
import java.io.*

object Subtyping
{
  def main(args: Array[String]) =
  {
    //var newG = Graph.reader("src/main/scala/multi-party-benchmarks/trickySup.txt").get
    var newG = Graph.reader("multi-party-benchmarks/trickySup.txt").get
    var oldG = newG
    var loop = 0
    while 
    ({
      println("loop = " + loop)
      oldG = newG
      newG = Graph.send_derivative("q", "a", oldG, 2).get
      // newG = Graph.widen2(newG)
      val size1 = Graph.size(newG) 
      println("done newG1 (" + size1 + ")")
      Graph.latex(newG, "newG1-" + loop)
      newG = Graph.send_derivative("q", "a", newG, 2).get
      // newG = Graph.widen2(newG)
      val size2 = Graph.size(newG) 
      println("done newG2 (" + size2 + ")")
      Graph.latex(newG, "newG2-" + loop)
      newG = Graph.send_derivative("p", "a", newG, 2).get
      // newG = Graph.widen2(newG)
      val size3 = Graph.size(newG) 
      println("done newG3 (" + size3 + ")")
      Graph.latex(newG, "newG3-" + loop)
      newG = Graph.send_derivative("p", "b", newG, 2).get
      // newG = Graph.widen2(newG)
      val size4 = Graph.size(newG) 
      println("done newG4 (" + size4 + ")")
      Graph.latex(newG, "newG4-" + loop)
      val cont = !Graph.subset(newG, oldG)
      if (cont)
      {
        val norm = Graph.union(oldG, newG)
        Graph.latex(oldG, "oldG-" + loop)
        Graph.latex(newG, "newG-" + loop)
        Graph.latex(norm, "norm-" + loop)
        // val wide = Graph.widen(oldG, norm)
        // val wide = Graph.widen2(norm)
        val wide = Graph.widen2(norm)
        println("done wide (" + Graph.size(wide) + ")")
        Graph.latex(wide, "wide-" + loop)
        newG = wide
        loop = loop + 1
      }
      cont
    }) {}
    Graph.latex(newG,"result")
  }
  
}
