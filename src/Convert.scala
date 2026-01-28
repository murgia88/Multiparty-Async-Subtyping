import scala.util.parsing.combinator.*
import java.io.*

object Convert
{
  def main(args: Array[String]) =
  {
    if (args.size == 1)
    {
      val benchmark = args(0)
      val rd_file = "binary-benchmarks/" + benchmark + ".txt"
      val wr_file = "multi-party-benchmarks/" + benchmark + ".txt"

      val parser = new SessionTypeParser()
      val rd = scala.io.Source.fromFile(new File(rd_file)).mkString.mkString.replaceAll("\\s","") 

      /* val rd = new FileReader(new File(rd_file)) */

      parser.parse(parser.sessionType, rd) match
      {
        case parser.Success(result, next) => 
        {
          val wr = new FileWriter(new File(wr_file))
          wr.write(result.toString)
          wr.close()
        }
        case parser.Failure(msg, next) => println("parsing failed on with [" + msg + "]{" + next + "}")
      }
    }
    else println("nothing to do")
  }
}
