import scala.util.parsing.combinator.*
import java.io.*

object Crash
{

  var loops = 10
  
  def main1(args: Array[String]) =
  {
        //var oldG = Graph.reader("src/main/scala/multi-party-benchmarks/trickySup.txt").get
        var oldG = Graph.reader("multi-party-benchmarks/trickySup.txt").get
        var newG = oldG
        while 
        ({
                scala.io.StdIn.readLine()
                oldG = newG
                newG = Graph.normalise(Graph.send_derivative("q", "a", oldG, 2).get)
                Graph.latex(newG,"der1")
                assert(false)
                newG = Graph.normalise(Graph.send_derivative("q", "a", newG, 2).get)
                newG = Graph.normalise(Graph.send_derivative("p", "a", newG, 2).get)
                newG = Graph.normalise(Graph.send_derivative("p", "b", newG, 2).get)
//                val norm = Graph.union(Graph.normalise(oldG),Graph.normalise(newG))
                scala.io.StdIn.readLine()
                loops = 200000
                println("###################################################")
                val toNorm = Or.apply(oldG,newG)
                println("TO NORM")
                println(toNorm)
                println(uglyPrint(toNorm))
//                println(uglyPrint(toNorm))
//                println("")
//                println(remNestedHoles(toNorm))
//                println(uglyPrint(remNestedHoles(toNorm)))
//                Graph.latex(toNorm,"toNorm")
                val norm = normalise(toNorm,scala.collection.mutable.Map[Int,Hole](),scala.collection.mutable.Map[Set[Int],Hole](),
                        scala.collection.mutable.Set[Int]())
//                val norm = Graph.normalise(toNorm)           
                Graph.latex(norm,"norm")
                println("NORM")
                println(norm)
                println(uglyPrint(norm))
//                val norm = normalise(toNorm)
//                assert(false)
                scala.io.StdIn.readLine()
                println("Old")
                println(oldG)
                println("New")
                println(newG)
                println("Norm")
                println(norm)
                Graph.latex(norm,"norm")
                val wideAux = Graph.widen(oldG,norm)
                println("@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@")
                println(wideAux)
                Graph.latex(wideAux,"wideAux")
                loops = 100000
//                val wide = Graph.normalise(wideAux)
                val wide = normalise(wideAux,scala.collection.mutable.Map[Int,Hole](),scala.collection.mutable.Map[Set[Int],Hole](),
                        scala.collection.mutable.Set[Int]())
                println("Wide")
                println(wide)
                println(uglyPrint(wide))
                Graph.latex(wide,"wide")
//                newG = Graph.debipartite(wide)
                newG = wide
                !Graph.subset(newG,oldG)
        }) {}
        Graph.latex(newG,"wide1")
  }
  
  def main2(args: Array[String]) =
  {
//        loops = 10
        val end = End.apply
        val hole = Hole()
        val g1 = Branch.send("cons", "hd", end, "tl", hole)
        val g2 = Or.apply(Branch.send("cons", "hd", end, "tl", end),Branch.send("cons", "hd", end, "tl", g1))
        hole.set(g2)
        println(hole)
        Graph.latex(hole,"g2")
//        val bip = Graph.bipartite(g2)
//        assert(Graph.is_bipartite(g2))
        val norm = normalise(hole,scala.collection.mutable.Map[Int,Hole](),scala.collection.mutable.Map[Set[Int],Hole](),
                scala.collection.mutable.Set[Int]())
        Graph.latex(norm,"norm")
        println(norm)
  }
  
  def main3(args: Array[String]) =
  {
        loops = 100
        val end = End.apply
        val hole = Hole()
        val holei = Hole()
        val g1 = Branch.send("cons", "hd", End.apply, "tl", hole)
        val g2 = Or.apply(Branch.send("cons", "hd", End.apply, "tl", End.apply),Branch.send("cons", "hd", End.apply, "tl", g1))
        hole.set(g2)
        val g2i = Or.apply(Branch.send("cons", "hd", End.apply, "tl", End.apply),Branch.send("cons", "hd", End.apply, "tl", Branch.send(
                "cons", "hd", End.apply, "tl", holei)))
        holei.set(g2i)
        val g = Or.apply(hole,holei)
        val holeii = Hole()
        holeii.set(g)
        println(uglyPrint(holeii))
//        assert(false)
        Graph.latex(holeii,"g")
//        val bip = Graph.bipartite(g2)
//        assert(Graph.is_bipartite(g2))
//        scala.io.StdIn.readLine()
//        val input = polish(holeii)
//        println("Polished")
//        println(input)
//        println(uglyPrint(input))
        val norm = normalise(holeii,scala.collection.mutable.Map[Int,Hole](),scala.collection.mutable.Map[Set[Int],Hole](),
                scala.collection.mutable.Set[Int]())
        Graph.latex(norm,"norm")
        println(norm)
  }
  
  def main4(args: Array[String]) =
  {
        val Q = Hole()
        Q.set(Branch.recv("q","a",
                        Branch.recv("q","a",
                                Branch.recv("p","a",
                                        Branch.recv("p","b",Q)))))
        var derG = Branch.recv("q","a",Q) //p?a.q?a.p?b
        var oldG:Node = Q
        var newG = Graph.union(Q,derG)
        var wideG = Graph.widen(oldG,newG)
        oldG = wideG
        val aux1 = Branch.recv("p","b",Q)
        val aux2 = Branch.recv("q","a",
                                Branch.recv("p","b",Q))
        derG = Branch.recv("q","a",
                Or.apply(List(aux1,aux2))) //p?a.q?a
        newG = Graph.union(oldG,derG)
        wideG = Graph.widen(oldG,newG)
        println(wideG)
        println(Graph.subset(wideG,oldG))
        oldG = wideG
        derG = Branch.recv("q","a",
                Or.apply(List(
                        Branch.recv("q","a",Q),
                        Q))) //p?b
        derG = Graph.normalise(derG)
        newG = Graph.union(oldG,derG)
        wideG = Graph.widen(oldG,newG)
        println(wideG)
        println(Graph.subset(wideG,oldG))
        Graph.latex(wideG,"res")
//        q!₂₀₁a.(
//                q!₁₈₈a.(μt₁₄₇.p!₁₄₇a.p!₁₄₆b.q!₁₄₅a.q!₁₄₄a.t₁₄₇∪₁₈₇
//                        q!₁₇₅a.(p!₁₆₄a.μt₁₆₃.p!₁₆₃b.q!₁₆₂a.q!₁₆₁a.p!₁₆₀a.t₁₆₃∪₁₇₄
//                                μt₁₇₃.q!₁₇₃a.p!₁₇₂a.p!₁₇₁b.q!₁₇₀a.t₁₇₃)∪₁₈₇
//                        p!₁₈₆b.μt₁₈₅.q!₁₈₅a.q!₁₈₄a.p!₁₈₃a.p!₁₈₂b.t₁₈₅)∪₂₀₀
//                p!₁₉₉b.μt₁₉₈.q!₁₉₈a.q!₁₉₇a.p!₁₉₆a.p!₁₉₅b.t₁₉₈)
        oldG = wideG
        derG = Branch.recv("q","a",
                Or.apply(List(
                        Branch.recv("p","b",Q),
                        Branch.recv("q","a",
                                Or.apply(List(
                                        Branch.recv("p","b",Q),
                                        Branch.recv("q","a",
                                                Branch.recv("p","b",Q)))))))) //p?a.q?a
        derG = Graph.normalise(derG)
        newG = Graph.union(oldG,derG)
        wideG = Graph.widen(oldG,newG)
        println(wideG)
        println(Graph.subset(wideG,oldG))
        Graph.latex(wideG,"res1")
//        q!₃₆₂a.(
//                q!₃₄₉a.μt₃₄₈.(μt₃₃₄.p!₃₃₄a.p!₃₃₃b.q!₃₃₂a.q!₃₃₁a.t₃₃₄∪₃₄₈
//                              q!₃₃₆a.t₃₄₈∪₃₄₈
//                              p!₃₄₇b.μt₃₄₆.q!₃₄₆a.q!₃₄₅a.p!₃₄₄a.p!₃₄₃b.t₃₄₆)∪₃₆₁
//                p!₃₆₀b.μt₃₅₉.q!₃₅₉a.q!₃₅₈a.p!₃₅₇a.p!₃₅₆b.t₃₅₉)
        oldG = wideG
        derG = Branch.recv("q","a",
                Or.apply(List(
                        Branch.recv("q","a",Q),
                        Q))) //p?b
        derG = Graph.normalise(derG)
        newG = Graph.union(oldG,derG)
        wideG = Graph.widen(oldG,newG)
        println(wideG) //Returns same as before!
        println(Graph.subset(wideG,oldG)) //Returns TRUE!
        Graph.latex(wideG,"res2")       
        oldG = wideG
        val hole = Hole()
        derG = Branch.recv("q","a",hole)
        hole.set(
                Or.apply(List(
                        Branch.recv("p","b",Q),
                        Branch.recv("q","a",hole)))) //p?a.q?a
        derG = Graph.normalise(derG)
//        newG = Graph.union(oldG,derG)
//        wideG = Graph.widen(oldG,newG)
//        println(wideG) 
        println(derG)
        println(Graph.subset(derG,oldG)) //Returns TRUE!
        Graph.latex(wideG,"res3")
//        q!₅₃₃a.μt₅₃₆.(p!₅₃₄b.μt₄.q!₄a.q!₃a.p!₂a.p!₁b.t₄∪₅₃₆
//                      q!₅₃₅a.t₅₃₆)
}

  def main5(args: Array[String]) =
  {
        val Q = Hole()
        Q.set(Branch.recv("q","a",
                        Branch.recv("q","a",
                                Branch.recv("p","a",
                                        Branch.recv("p","b",Q)))))
//        println(Q)
        var oldG:Node = Q
        var newG:Node = Q 
        var loop = 0
        while 
        ({
//                scala.io.StdIn.readLine()
                oldG = newG
                println("old")
//                println(oldG)
                if (!always_recv(oldG,"p")) then assert(false)
                println("hello")
                val der1 = Graph.normalise(recv_der(oldG,"p","a").get) //p?a
                println("der1")
//                println(der1)
                if (!always_recv(der1,"q")) then assert(false)
                val der2 = Graph.normalise(recv_der(der1,"q","a").get) //q?a
                println("der2")
//                println(der2)
                if (!always_recv(der2,"p")) then assert(false)
                val der3 = Graph.normalise(recv_der(der2,"p","b").get) //p?b
                println("der3")
//                println(der3)
                val norm = Graph.union(oldG,der3)
//                val wide = Graph.widen(oldG,norm)
                val wide = Graph.widen2(norm)
                newG = wide
                assert(is_well_founded(newG))
//                println(newG)
                loop += 1
                !Graph.subset(newG,oldG) && loop <= 10
        }){}
        println(loop)
        println("Yes!!!!!!!")
        println(newG)
        Graph.latex(newG,"fix")
  }
  
  def main(args: Array[String]) =
  {
//        val Q = Hole()
//        Q.set(Branch.recv("q","a",
//                        Branch.recv("q","a",
//                                Branch.recv("p","a",
//                                        Branch.recv("p","b",Q)))))
//        var supertype = dual(Graph.reader("src/main/scala/multi-party-benchmarks/trickySub.txt").get)
//        supertype = Graph.resetCo(supertype)  /* mark all the nodes as coinductive */
//        assert(false)
//        val subtype = dual(Graph.reader("src/main/scala/multi-party-benchmarks/trickySup.txt").get) 
//        val T = Hole()
//        T.set(Branch.apply(false,"p",
//                List(("a", Branch.recv("q","a",T)),
//                  ("b",T))))
//        var supertype: Node = Graph.reader("src/main/scala/multi-party-benchmarks/march3testb2.txt").get
//        val subtype = Graph.reader("src/main/scala/multi-party-benchmarks/march3testa1.txt").get
        val subtype = Graph.reader("multi-party-benchmarks/ctxta1.txt").get
        var supertype: Node = Graph.reader("multi-party-benchmarks/ctxta2.txt").get
        supertype = Graph.resetCo(supertype)  /* mark all the nodes as coinductive */
        println(subtype)  
        println(supertype)
//        assert(false)  
        println(is_subtype(subtype,supertype,2))
  }
  
  def normalise(g: Node, dejavu: scala.collection.mutable.Map[Int,Hole], dejavuG: scala.collection.mutable.Map[Set[Int],Hole],
        normal: scala.collection.mutable.Set[Int]): Node =
  {
//        assert (Graph.is_bipartite(g))
        if (loops == 0) 
        {
//                Graph.latex(g,"g")
                println(g)
                assert(false)
        }
        loops = loops - 1
        println("normalise")
        println(g.id)
        println(g)
//        println(uglyPrint(g))
        println(dejavu)
//        scala.io.StdIn.readLine()
//        if (dejavu.contains(g.id)) then 
//        {
//                println("dejavu")
//                val r = dejavu.apply(g.id)
//                r                
//        }
//        else
        if (normal.contains(g.id)) then 
        {
                println("In normal")
                g
        }
        else g match
        {
                case End() => 
                {
                        val ret = End.apply
                        normal += ret.id
                        ret
                }
                case Hole(node) => {
                        println("Hole!")
//                        if (dejavu.values.exists(_.id == g.id)) then g
//                        else 
                        if (dejavu.contains(g.id)) then 
                        {
                                println("dejavu")
                                val ret = dejavu.apply(g.id)
//                                if (!ret.isDefined) then ret.set(node)
                                normal += ret.id
                                ret
                        }
                        else
                        {
        //                        scala.io.StdIn.readLine()
                                val hole = Hole()
                                dejavu += (g.id -> hole)
                                val norm = normalise(node, dejavu, dejavuG, normal)
        //                        scala.io.StdIn.readLine()
                                hole.set(norm)
                                hole
                        }
                }
//                assert(false) //TODO
                case Branch(dir: Boolean, role: String, cases: Map[String, Node]) => 
                {
                        val ret = Branch.apply(dir,role,cases.map((s,n) => (s,normalise(n, dejavu, dejavuG, normal))))
                        normal += ret.id
                        ret
                }
                case Or(cases: List[Node]) => 
                {
//                        val aux_cases = cases.map(n => normalise(n,dejavu,dejavuG, normal))
//                        if (g.id == 19) then scala.io.StdIn.readLine()
                        val groups = getGround(Or.apply(cases),List()).groupBy(_.key).toList
                        if (g.id == 19) then println("##############")
                        
                        val new_cases = groups.map((k,list) => normaliseGroup(list,dejavu,dejavuG, normal))
                        if (g.id == 19) then scala.io.StdIn.readLine()
                        println("bla")
                        val ret = Or.apply(new_cases)
                        normal += ret.id
                        ret
//                        val newCases = groups.map((s,list) => normaliseGroup(list, dejavu)).toList
//                        Or.apply(newCases)
                }
        }
  }
  
  def getGround(node: Node, visited: List[Int]): List[Node] =
  {
        node match
        {
                case Or(cases: List[Node]) => cases.foldLeft(List())((acc:List[Node],node) => acc ++ getGround(node, visited))
                case Hole(node1: Node) => 
                {
                        println("Skipping:")
                        println(node.id)
                        if (visited.contains(node.id)) then List() else getGround(node1, node.id::visited)
                }
                case _ => node::Nil
        }
  }
  
  def normaliseGroup(nodes: List[Node], dejavu: scala.collection.mutable.Map[Int,Hole],dejavuG: scala.collection.mutable.Map[Set[Int],Hole],
        normal: scala.collection.mutable.Set[Int]):Node =
  {
        assert(nodes != Nil)
        val ids = nodes.map(_.id).toSet
        if (dejavuG.contains(ids)) then dejavuG.apply(ids)
        else if (nodes.length <= 1) then normalise(nodes.head,dejavu,dejavuG,normal)
        else{
                println("group")
                println(nodes)
                println(dejavu)
                println(ids)
                val hole = Hole()
                dejavuG += (ids -> hole)
                nodes.head match
                {
                        case End() => 
                        {
                                hole.set(End.apply)
                        }
                        case Hole(node) => assert(false) //should not happen
                        case Or(cases: List[Node]) => assert(false) //should not happen
                        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
                        {
                                val new_cases = cases.map((label,_) => (label,normalise(
                                        Or.apply(nodes.map(n => succFromLabel(n,label))),dejavu,dejavuG,normal)))
                                hole.set(Branch.apply(dir,role,new_cases))
                        }
                }
                hole
        }
  }
  
  def succFromLabel(node: Node, label: String): Node =
  {
        node match
        {
                case Branch(dir: Boolean, role: String, cases: Map[String, Node]) => cases.apply(label)
                case _ => assert(false)
        }
  }
  
  def uglyPrint(node: Node): String = uglyPrintAux(node, List[Int](),10)
  
  def uglyPrintAux(node: Node, visited: List[Int], k: Int): String = 
  {
        if (k == 0) then node.toString
        if (visited.contains(node.id)) then node.id.toString
        else{
                node match
                {
                        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) => "Branch" + node.debug + "(" + dir.toString + "," + role + "," + cases.map((s,n) => s + ":" + uglyPrintAux(n,visited,k-1)).toString + ")"
                        case End() => "end"
                        case Or(cases: List[Node]) => "Or" + node.debug + "("+cases.map(n => uglyPrintAux(n,visited,k-1)).toString + ")"
                        case Hole(n: Node) => "Hole" + node.debug + "(" + uglyPrintAux(n,(node.id)::visited,k-1) + ")"
                }
        }
  }
  
  def recGet(hole: Hole): Node = 
  {
        assert(hole.isDefined)
        hole.get match
        {
                case Hole(n: Node) => recGet(Hole(n))
                case _ => hole.get
        }
  }
  
  def holesToRemove(node: Node): List[Int] = holesToRemoveAcc(node, List[Int]())
  
  def holesToRemoveAcc(node: Node, acc: List[Int]): List[Int] =
  {
//        val new_acc = (hole.id)::acc
        node match
                case Hole(n: Node) => holesToRemoveAcc(n,(node.id)::acc)
                case _ => acc
  }
  
  def remHolesFromOrs(node: Node): Node = remHolesFromOrsAux(node, Map[Int,Node](), false)
  
  def remHolesFromOrsAux(node: Node, dejavu: Map[Int,Node], inOr: Boolean): Node =
  {
        if (dejavu.contains(node.id)) then dejavu.apply(node.id)
        else node match
        {
                case Or(cases: List[Node]) => Or.apply(cases.map(n => remHolesFromOrsAux(n,dejavu,true)))
                case End() => End.apply
                case Branch(dir: Boolean, role: String, cases: Map[String, Node]) => Branch.apply(dir,role,cases.map(
                        (s:String,n:Node) =>(s,remHolesFromOrsAux(n,dejavu,false))))
                case Hole(n: Node) => if (inOr) then remHolesFromOrsAux(n,dejavu,true) 
                                      else
                                      {
                                        val hole = Hole()
                                        hole.set(remHolesFromOrsAux(n,dejavu + (node.id -> hole),true))
                                        hole
                                      } 
        }
  }
  
  def polish(node: Node): Node = polishAux(node, Map[Int,Node](), false)
  
  def polishAux(node: Node, dejavu: Map[Int,Node], inOr: Boolean): Node =
  {
        if (dejavu.contains(node.id)) then dejavu.apply(node.id)
        else node match
        {
                case Or(cases: List[Node]) => 
                {
                        val new_cases = getGround(node, List())
                        Or.apply(new_cases.map(n => polishAux(n,dejavu,true)))                
                }
                case End() => End.apply
                case Branch(dir: Boolean, role: String, cases: Map[String, Node]) => Branch.apply(dir,role,cases.map(
                        (s:String,n:Node) =>(s,polishAux(n,dejavu,false))))
                case Hole(n: Node) => 
//polishAux(n,dejavu,true)
                                      if (inOr) then polishAux(n,dejavu,true) 
                                      else
                                      {
                                        val hole = Hole()
                                        hole.set(polishAux(n,dejavu + (node.id -> hole),true))
                                        hole
                                      } 
        }
  }
  
  //It doesn't work if a node is directly contained in more than one hole
  def remNestedHoles(node: Node): Node = remNestedHolesAux(node, List[Int](), Map[Int,Node]())
  
  def remNestedHolesAux(node: Node, visited: List[Int], substitution: Map[Int,Node]): Node =
  {
        if (substitution.contains(node.id)) then substitution.apply(node.id)
        else if (visited.contains(node.id)) node
        else node match
        {
                case End() => node
                case Or(cases: List[Node]) => Or.apply(cases.map(n => remNestedHolesAux(n,(node.id)::visited,substitution)))
                case Branch(dir: Boolean, role: String, cases: Map[String, Node]) => 
                        Branch.apply(dir, role, cases.map((s,n) => (s,remNestedHolesAux(n,(node.id)::visited,substitution))))
                case Hole(n: Node) => 
                {
                        val toRemove = holesToRemove(n)
                        val new_substitution = substitution ++ mkSubst(toRemove,node)
                        val ret = Hole()
                        ret.set(remNestedHolesAux(recGet(Hole(n)),(node.id)::visited,new_substitution))
                        ret
                }
        }
  }
  
  def mkSubst(keys: List[Int],value: Node): Map[Int,Node] =
  {
        keys match
        {
                case Nil => Map[Int,Node]()
                case hd::tl => mkSubst(tl,value) + (hd -> value)
        }
  }
  
  def recv_der_type(node: Node, role: String, action: String, visited: List[Int] = List[Int]()): Option[Node] = 
  {
        if (visited.contains(node.id)) then None
        else
        {
                node match
                {
                        case End() => None
                        case Hole(n: Node) => 
                        {
                                val der = recv_der_type(n, role, action, visited)
                                der.map(n => {
                                        val hole = Hole()
                                        hole.set(n)
                                        hole})
                        }
                        case Or(_) => assert(false)
                        case Branch(dir: Boolean, roleB: String, cases: Map[String, Node]) => 
                        {
                                if (dir) then None //dir = true means node is output
                                else if (role.equals(roleB)) then if (cases.contains(action)) Some(cases.apply(action)) else None
                                else 
                                {
                                        val new_visited = node.id :: visited
                                        val cases_options = cases.map((s,n) => (s -> recv_der_type(n,role,action,new_visited)))
                                        val new_cases = cases_options.filter((s,o) => o.isDefined).map((s,o) => (s -> o.get))
                                        if (new_cases.isEmpty) None else Some(Branch.apply(dir,roleB,new_cases))
                                }
                        }
                }
        }
  }
  
  def recv_der(node: Node, role: String, action: String): Option[Node] = recv_der_aux(node,role,action).map(n => Graph.normalise(n))
  
  def recv_der_aux(node: Node, role: String, action: String, dejavu: Map[Int, Node] = Map[Int, Node]()): Option[Node] = 
  {
//        assert(is_well_founded(node))
        if (dejavu.contains(node.id)) then Some(dejavu.apply(node.id))
        else if (!Graph.is_disjunctive(node)) then recv_der_type(node, role, action)
        else
        {
                node match
                {
                        case End() => None
                        case Hole(n: Node) => 
                        {
                                val der = recv_der_aux(n, role, action, dejavu)
                                der.map(n => {
                                        val hole = Hole()
                                        hole.set(n)
                                        hole})
                        }
                        recv_der_aux(n, role, action, dejavu)
                        case Branch(dir: Boolean, roleB: String, cases: Map[String, Node]) =>
                        {
                                if (dir) then None
                                else if (role.equals(roleB)) then if (cases.contains(action)) Some(cases.apply(action)) else None
                                else
                                {
                                        val hole = Hole()
                                        val new_dejavu = dejavu + (node.id -> hole)
                                        val cases_options = cases.map((a,n) => (a -> recv_der_aux(n,role,action,new_dejavu)))
                                        val new_cases = cases_options.filter((s,o) => o.isDefined).map((s,o) => (s -> o.get))
                                        if (new_cases.isEmpty) then None 
                                        else 
                                        {
                                                hole.set(Branch.apply(dir,roleB,new_cases))
                                                Some(hole)
                                        }
                                }
                        } 
                        case Or(cases: List[Node]) =>
                        {
                                val hole = Hole()
                                val new_dejavu = dejavu + (node.id -> hole)
                                val cases_options = cases.map(n => recv_der_aux(n,role,action,new_dejavu))
                                val new_cases = cases_options.filter(o => o.isDefined).map(o => o.get)
                                if (new_cases.isEmpty) then None 
                                else 
                                {
                                        hole.set(Or.apply(new_cases))
                                        Some(hole)
                                }
                        }
                }
        }
  }
  
  def always_recv_type(node: Node, role: String, visited: List[Int] = List[Int]()): Boolean =
  {
        if (visited.contains(node.id)) then false
        else
        {
//                println(node)
//                println(visited)
                node match
                {
                        case End() => false
                        case Or(_) => assert(false)
                        case Hole(n: Node) => always_recv_type(n, role, visited)
                        case Branch(dir: Boolean, roleB: String, cases: Map[String, Node]) => 
                        {
                                if (dir) then false
                                else if (role.equals(roleB)) then true
                                else
                                {
                                       val new_visited = node.id :: visited
                                       cases.foldLeft(true)((acc:Boolean,element:(String,Node)) => acc &&
                                        always_recv_type(element._2,role,new_visited)) 
                                }
                        }
                }
        }
  }
  
  def always_recv(node: Node, role: String, visited: List[Int] = List[Int]()): Boolean =
  {
        if (visited.contains(node.id)) then true
        else if (!Graph.is_disjunctive(node)) then always_recv_type(node,role)
        else
        {
                node match
                {
                        case End() => false
                        case Or(cases: List[Node]) => 
                        {
                                val new_visited = node.id :: visited
                                cases.foldLeft(true)((acc:Boolean, n:Node) => acc && always_recv(n,role,new_visited))
                        }
                        case Hole(n: Node) => always_recv(n, role, visited)
                        case Branch(dir: Boolean, roleB: String, cases: Map[String, Node]) => 
                        {
                                if (dir) then false
                                else if (role.equals(roleB)) then true
                                else
                                {
                                       val new_visited = node.id :: visited
                                       cases.foldLeft(true)((acc:Boolean,element:(String,Node)) => acc && always_recv(element._2,role,new_visited)) 
                                }
                        }
                }
        }
  }
  
  //Requires (always_recv(node, role)) 
  def recv_labels(node: Node, role: String, visited:List[Int] = List()): Set[String] = 
  {
//        assert(always_recv(node, role))
//        println(node)
//        println(role)
        if visited.contains(node.id) then Set()
        else node match
        {
                case End() => Set()
                case Hole(n: Node) => recv_labels(n, role, visited)
                case Or(cases: List[Node]) => cases.foldLeft(Set())((acc,n) => acc ++ recv_labels(n,role,node.id::visited))
                case Branch(dir: Boolean, roleB: String, cases: Map[String, Node]) => 
                {
                        if (dir) then Set()
                        else if (role.equals(roleB)) then cases.keys.toSet
                        else cases.foldLeft(Set())((acc,element:(String,Node)) => acc ++ recv_labels(element._2,role,node.id::visited))
                }
        }
  }
  
  def is_well_founded(node: Node, visited: List[Int] = List[Int]()): Boolean =
  {
        if (visited.contains(node.id)) then false
        else if (!Graph.is_disjunctive(node)) then true
        else
        {
                node match
                {
                        case End() => true
                        case Hole(n: Node) => is_well_founded(n, visited)
                        case Branch(dir: Boolean, roleB: String, cases: Map[String, Node]) => 
                        {
                                val new_visited = node.id::visited
                                cases.foldLeft(true)((acc,element:(String,Node)) => acc && is_well_founded(element._2, new_visited)) //every subterm is well founded
                        }
                        case Or(cases: List[Node]) => 
                        {
                                val new_visited = node.id::visited
                                cases.foldLeft(false)((acc,n) => acc || is_well_founded(n, new_visited)) //some subterm is well founded
                        } 
                }
        }
  }
  
  def get_states(node: Node, dejavu: List[Node] = List[Node](), visited: List[Int] = List[Int]()): List[Node] =
  {
        if (visited.contains(node.id)) then dejavu
        else
        {
                node match
                {
                        case Hole(n: Node) => get_states(n,dejavu,visited)
                        case End() => node::dejavu
                        case Or(cases: List[Node]) => 
                        {
                                val new_dejavu = node::dejavu
                                val new_visited = node.id::visited
                                cases.foldLeft(List[Node]())((acc,n) => acc ::: get_states(n,new_dejavu, new_visited))
                        }
                        case Branch(dir: Boolean, roleB: String, cases: Map[String, Node]) =>
                        {
                                val new_dejavu = node::dejavu
                                val new_visited = node.id::visited
                                cases.foldLeft(List[Node]())((acc,pair) => acc ::: get_states(pair._2, new_dejavu, new_visited))
                        }
                }
        }
  }
  
//  def emptySimGraph(node: Node): Map[Int,Option[Node]] = 
//  {
//        
//        if acc.contains(node.id) then acc
//        else
//        {
//                node match
//                {
//                        case Hole(n: Node) => emptySimGraph(n,acc)
//                        case End() => acc + (node.id -> None)
//                        case Or(cases: List[Node]) => 
//                        {
//                                val new_acc = acc + (node.id -> None)
//                                cases.foldLeft(Map[Int,Option[Node]]())((acci:Map[Int,Option[Node]],n) => acci ++ emptySimGraph(n, acc))
//                        }
//                        case Branch(dir: Boolean, roleB: String, cases: Map[String, Node]) =>
//                        {
//                                val new_acc = acc + (node.id -> None)
//                                cases.foldLeft(Map[Int,Option[Node]]())((acci:Map[Int,Option[Node]],pair) => acci ++ emptySimGraph(pair._2, acc))
//                        }
//                }
//        }
//  }

  def inner(node: Node): Node = 
  {
        node match
        {
                case Hole(n) => inner(n)
                case _ => node
        }
  }

  def moves(node: Node): Set[(String,Node)] = 
  {
        node match
        {
                case End() => Set()
                case Or(_) => assert(false)
                case Hole(n:Node) => moves(n)
                case Branch(dir: Boolean, roleB: String, cases: Map[String, Node]) =>
                {
                        cases.foldLeft(Set())((acc: Set[(String,Node)],pair: (String,Node)) => acc + ((pair._1,inner(pair._2))))
                }
        }
  }
  
  def is_sending(node: Node): Boolean = 
  {
        node match
        {
                case End() => false
                case Or(_) => assert(false)
                case Hole(n:Node) => is_sending(n)
                case Branch(dir: Boolean, roleB: String, cases: Map[String, Node]) => dir
        }
  }
  
  def is_receiving(node: Node): Boolean = 
  {
        node match
        {
                case End() => false
                case Or(_) => assert(false)
                case Hole(n:Node) => is_receiving(n)
                case Branch(dir: Boolean, roleB: String, cases: Map[String, Node]) => !dir
        }
  }
  
  //requires is_receiving(node) || is_sending(node)
  def principal_role(node: Node): String =
//  assert(is_receiving(node) || is_sending(node))
  {
        node match
        {
                case End() => assert(false)
                case Or(_) => assert(false)
                case Hole(n:Node) => principal_role(n)
                case Branch(dir: Boolean, roleB: String, cases: Map[String, Node]) => roleB
        }
  }
  
  def one_step_send(node: Node, role: String, moves: Set[(String,Node)], degree: Int): Option[Map[Int,Option[Node]]] = 
  {
        val aux = moves.map((label, continuation) => (continuation.id,Graph.send_derivative(role,label,node,degree)))
        if aux.exists((element) => element._2.isEmpty) then None else Some(aux.foldLeft(Map[Int,Option[Node]]())((acc,pair) => acc + pair))
  }
  
  def one_step_recv(node: Node, role: String, moves: Set[(String,Node)]): Option[Map[Int,Option[Node]]] =
  {
//        println("one_step_recv")
//        println(node)
//        println(role)
//        println(moves)
        if (!always_recv(node, role)) then None
        else
        {
                val labels = recv_labels(node, role)
//                println(labels)
                if (!labels.subsetOf(moves.map(pair => pair._1))) then None
                else
                {
                        Some(moves.foldLeft(Map[Int,Option[Node]]())((acc,element) => acc + (element._2.id -> recv_der(node,role,element._1))))
                } 
        }
  }
  
  def mergeSimGraph(g1: Option[Map[Int,Option[Node]]], g2: Option[Map[Int,Option[Node]]]): Option[Map[Int,Option[Node]]] = 
  {
        (g1,g2) match
        {
                case(None,_) => None
                case(_,None) => None
                case(Some(map1),Some(map2)) =>
                {
//                        assert(map1.keys.equals(map2.keys))
                        val keys = map1.keys ++ map2.keys
                        Some(keys.foldLeft(Map[Int,Option[Node]]())((acc,id) => acc +
                                {
                                        val opt1 = map1.applyOrElse(id,(idi) => None:Option[Node])
                                        val opt2 = map2.applyOrElse(id,(idi) => None:Option[Node])
                                        (opt1,opt2) match
                                        {
                                                case (None,_) => id -> opt2
                                                case (_,None) => id -> opt1
                                                case (Some(n1),Some(n2)) => id -> Some(Graph.union(n1,n2))
                                        }
                                }
                        ))
                }
        }
  }
  
  def subset_simGraph(simGraph1:Option[Map[Int,Option[Node]]],simGraph2:Option[Map[Int,Option[Node]]]):Boolean = 
  {
        assert(simGraph2.isDefined)
        if simGraph1.isEmpty then true
        else
        {
                val g1 = simGraph1.get
                val g2 = simGraph2.get
                g1.keys.foldLeft(true)((acc,id) => acc && 
                {
                        val opt1 = g1.apply(id)
                        val opt2 = g2.apply(id)
                        (opt1,opt2) match
                        {
                                case (None,None) => true
                                case (None,_) => false
                                case (_,None) => false
                                case (Some(node1),Some(node2)) => Graph.subset(node1,node2)
                        }
                })
        }
  }
  
  def is_normalised_simGraph(simGraph: Option[Map[Int,Option[Node]]]): Boolean =
  {
        if simGraph.isEmpty then true
        else
        {
                val g = simGraph.get
                g.foldLeft(true)((acc,pair) => acc &&
                {
                        if pair._2.isEmpty then true
                        else Graph.is_normalised(pair._2.get)
                })
        }
  }
  
  def widen_simGraph(simGraph: Option[Map[Int,Option[Node]]], wp: Set[Int]): Option[Map[Int,Option[Node]]] =
  {
        simGraph.map(g => 
                g.map((id,opt) => 
                {
                        if wp.contains(id) && opt.isDefined then id -> Some(Graph.widen2(opt.get))
                        else id -> opt
                }))
  }
  
  def widening_points(root: Node, branch: List[Int] = Nil): Set[Int] =
  {
    if branch.contains(root.id) then Set(inner(root).id)
    else
    {  
      val new_branch = branch.appended(root.id)
      root match 
      {
        case Hole(node) => widening_points(node, new_branch)
        case Or(cases)  => 
        {
          cases.foldLeft(Set.empty)((acc, node) => acc.concat(widening_points(node, new_branch)))
        }
        case Branch(dir: Boolean, role: String, cases: Map[String, Node]) =>
        {
          val nodes = cases.keySet.toList.map(label => cases.apply(label))
          nodes.foldLeft(Set.empty)((acc, node) => acc.concat(widening_points(node, new_branch)))
        }
        case End()      => Set.empty
      }
    }
  }
  
  def is_subtype(subtype: Node, supertype: Node, degree: Int): Boolean = 
  {
        assert(!Graph.is_disjunctive(subtype) && !Graph.is_disjunctive(supertype))
        val states = get_states(subtype)
//        assert(false)
        val empty_map = states.foldLeft(Map[Int,Option[Node]]())((acc,n) => acc + (n.id -> None))
        buildSimGraph(states, widening_points(subtype),empty_map + (inner(subtype).id -> Some(supertype)),degree).isDefined
  }
  
  def buildSimGraph(states: List[Node], wp: Set[Int], simGraph: Map[Int,Option[Node]], degree: Int): Option[Map[Int,Option[Node]]] =
  {
        println(wp)
//        assert(false)
        var loop = 0
//        println(states)
        val id_to_state: Map[Int,Node] = states.map(n => (n.id,n)).toMap
//        println(id_to_state)
        val moves_map = (id: Int) => moves(id_to_state.apply(id))
//        println(moves_map(14))
        val emptySimGraph: Option[Map[Int,Option[Node]]] = Some(states.map(n => (n.id,None:Option[Node])).toMap)
        var simGraph_old: Option[Map[Int,Option[Node]]] = Some(simGraph)
        var simGraph_new = simGraph_old
        while
        ({
                println(loop)
//                println(simGraph_new)
                simGraph_old = simGraph_new
                simGraph_new = simGraph_old.get.foldLeft(emptySimGraph)((acc:Option[Map[Int,Option[Node]]],pair: (Int,Option[Node])) =>
                {
                        val state = id_to_state.apply(pair._1)
                        val opt = pair._2
                        if !opt.isDefined then acc
                        else if is_sending(state) then
                        {
                                val p_role = principal_role(state)
                                val node = opt.get
                                val aux = one_step_send(node,p_role,moves_map(state.id),degree)
                                if (aux.isDefined) then mergeSimGraph(acc,aux) else None
                        }
                        else if is_receiving(state) then
                        {
                                val p_role = principal_role(state)
                                val node = opt.get
                                val aux = one_step_recv(node,p_role,moves_map(state.id))
//                                println("Aux")
//                                println(aux)
//                                println(node)
//                                println(moves_map(state.id))
                                if (aux.isDefined) then mergeSimGraph(acc,aux) else None
                        }
                        else acc
                })
                simGraph_new = mergeSimGraph(simGraph_old,simGraph_new)
//                assert(subset_simGraph(simGraph_old,simGraph_new))
//                println(simGraph_new.get.keys)
                simGraph_new = widen_simGraph(simGraph_new,wp)
//                println(simGraph_new.isDefined)
//                println(simGraph_new.get.keys)
//                println(simGraph_old.get.keys)
//                assert(subset_simGraph(simGraph_old,simGraph_new))
//                println(simGraph_new)
                println("##################")
                loop += 1
                !subset_simGraph(simGraph_new,simGraph_old)
        }) {}
//        println(simGraph_new)
//        Graph.latex(simGraph_new.get.apply(7).get,"myRes")
        simGraph_new
  }
  
//  def dual(node: Node, dejavu: Map[Node,Node] = Map[Node,Node]()): Node = 
//  {
//        if dejavu.contains(node) then dejavu.apply(node)
//        else node match
//        {
//                case End() => End.apply
//                case Hole(n:Node) => 
//                {
//                        val hole = Hole()
//                        val ret = dual(n, dejavu + (node -> hole))
//                        hole.set(ret)
//                        ret
//                }
//                case Or(cases:List[Node]) => Or.apply(cases.map(n => dual(n, dejavu)))
//                case Branch(dir: Boolean, roleB: String, cases: Map[String, Node]) => Branch.apply(!dir,roleB,cases.map(
//                        (label,n) => (label -> dual(n,dejavu))))
//        }
//  }
 
}

