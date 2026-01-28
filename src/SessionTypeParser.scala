import scala.util.parsing.combinator.*
import java.io.*

class SessionTypeParser extends RegexParsers {

  private val reserved = Set("end", "End", "Rec", "rec")

  def varExpr: Parser[String] = """[A-Z]+[a-zA-Z0-9]*""".r.filter(s => !reserved.contains(s))	// start with upper case

  def party: Parser[String] = """[a-z]+[a-zA-Z0-9]*""".r.filter(s => !reserved.contains(s))	// start with lower case

  def label: Parser[String] = """[a-zA-Z]+[a-zA-Z0-9]*""".r.filter(s => !reserved.contains(s))

  def recK: Parser[String] = "Rec" | "rec"

  def mode: Parser[Char] =  '!' | '?' ^^ {_.toChar}

  // def cmode: Parser[Char] =  '+' | '&' ^^ {_.toChar}

  def openSquare: Parser[String] = "+[" | "&[" | "["
  def openCurly: Parser[String] = "+{" | "&{" | "{"

  def rvar: Parser[SessionType] = varExpr ^^ {s => SessionType.Var(s)}

  def rec: Parser[SessionType] = (recK ~ varExpr ~ "." ~ sessionType) ^^ {case r ~ x ~ dot ~ t => SessionType.Rec(x,t)}

  def end: Parser[SessionType] = "end" ^^ {_ => SessionType.Fin} | "End" ^^ {_ => SessionType.Fin}

  def act: Parser[(Char,String,SessionType)] = 
    (mode ~ label ~ ";" ~ sessionType) ^^ {case m ~ l ~ sep ~ t => (m,l,t)} | 
    (mode ~ label) ^^ {case m ~ l => (m,l,SessionType.Fin)}

  def mact: Parser[(String,Char,String,SessionType)] = 
    (party ~ mode ~ label ~ ";" ~ sessionType) ^^ {case p ~ m ~ l ~ sep ~ t => (p,m,l,t)} | 
    (party ~ mode ~ label) ^^ {case p ~ m ~ l => (p,m,l,SessionType.Fin)}

  def actL: Parser[List[(Char,String,SessionType)]] = rep1sep(act, ",")

  def mactL: Parser[List[(String,Char,String,SessionType)]] = rep1sep(mact, ",") 

  def choice: Parser[SessionType] = 
    openSquare ~ actL ~ "]" ^^ {case sep1 ~ list ~ sep2 => SessionType.Choice(list)} | 
    act ^^ {r => SessionType.Choice(List(r))} |
    openCurly ~ actL ~ "}" ^^ {case sep1 ~ list ~ sep2 => SessionType.Choice(list)}

  def mchoice: Parser[SessionType] = 
    openSquare ~ mactL ~ "]" ^^ {case sep1 ~ list ~ sep2 => SessionType.MChoice(list)} | 
    mact ^^ {r => SessionType.MChoice(List(r))} |
    openCurly ~ mactL ~ "}" ^^ {case sep1 ~ list ~ sep2 => SessionType.MChoice(list)}

  def sessionType[SessionType] = end | rec | rvar | choice | mchoice

}

object SessionTypeParser
{
  def reader(rd_file: String): Option[SessionType] =
  {
    val rd = scala.io.Source.fromFile(new File(rd_file)).mkString.mkString.replaceAll("\\s","")
    val parser = new SessionTypeParser()

    parser.parse(parser.sessionType, rd) match
    {
      case parser.Success(result, next) => Some(result)
      case _                            => throw new RuntimeException("parsing failed on " + rd_file)
    }
  }
}
