Graph.class: Graph.scala Branch.class Or.class End.class Hole.class Maybe.class Convert.class
	scalac Graph.scala -cp .:scala-parser-combinators_3-2.1.0.jar

Convert.class: Convert.scala SessionTypeParser.class
	scalac Convert.scala -cp .:scala-parser-combinators_3-2.1.0.jar

SessionTypeParser.class: SessionTypeParser.scala SessionType.class
	scalac SessionTypeParser.scala -cp .:scala-parser-combinators_3-2.1.0.jar

SessionType.class: SessionType.scala Branch.class End.class Hole.class
	scalac SessionType.scala

Or.class: Or.scala Hole.class
	scalac Or.scala

Branch.class: Branch.scala Hole.class
	scalac Branch.scala

End.class: End.scala Hole.class
	scalac End.scala

Hole.class: Hole.scala Node.class
	scalac Hole.scala

Maybe.class: Maybe.scala Node.class
	scalac Maybe.scala

Node.class: Node.scala
	scalac Node.scala

