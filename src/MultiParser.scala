import scala.util.parsing.combinator.*

class MultiParser extends RegexParsers {

  private val reserved = Set("end","End","Rec","rec")

  def varExpr: Parser[String] = """[a-zA-Z]+[a-zA-Z0-9]*""".r.filter(s => !reserved.contains(s))

  def recK: Parser[String] = "Rec" | "rec"

  def mode: Parser[Char] =  '!' | '?' ^^ {_.toChar}

  def cmode: Parser[Char] =  '+' | '&' ^^ {_.toChar}

  def label: Parser[String] = """[a-zA-Z]+[a-zA-Z0-9]*""".r.filter(s => !reserved.contains(s))

  def party: Parser[String] = """[a-zA-Z]+[a-zA-Z0-9]*""".r.filter(s => !reserved.contains(s))

  def rvar: Parser[SessionType] = varExpr ^^ {s => SessionType.Var(s)}

  def rec: Parser[SessionType] = (recK ~ varExpr ~ ".\\s*".r ~ sessionType) ^^ {case r ~ x ~ dot ~ t => SessionType.Rec(x,t)}

  def end: Parser[SessionType] = "end" ^^ {_ => SessionType.End} | "End" ^^ {_ => SessionType.End}

  def act: Parser[(String,Char,String,SessionType)] =
   (party ~ mode ~ label ~ ";\\s*".r ~ sessionType) ^^ {case p ~ m ~ l ~ sep ~ t => (p,m,l,t)} | (party ~ mode ~ label) ^^ {case p ~ m ~ l => (p,m,l,SessionType.End)}

  def actL: Parser[List[(String,Char,String,SessionType)]] = repsep(act,",\\s*".r) //^^ {case list => act::list.map(x => x._3)}

  def choice: Parser[SessionType] = cmode ~ """[""" ~ actL ~ """]""" ^^ {case m ~ sep1 ~ list ~ sep2 => SessionType.Choice(list)} |
    """[""" ~ actL ~ """]""" ^^ {case sep1 ~ list ~ sep2 => SessionType.Choice(list)} | act ^^ {r => SessionType.Choice(List(r))} |
    cmode ~ """{""" ~ actL ~ """}""" ^^ {case m ~ sep1 ~ list ~ sep2 => SessionType.Choice(list)} |
    """{""" ~ actL ~ """}""" ^^ {case sep1 ~ list ~ sep2 => SessionType.Choice(list)}

  def sessionType[SessionType] = end | rec | rvar | choice
}
