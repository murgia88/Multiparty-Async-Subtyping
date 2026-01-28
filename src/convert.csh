#!/bin/csh
foreach i (`cat binary-benchmarks.txt`)
echo doing $i
scala Convert $i -cp scala-parser-combinators_3-2.1.0.jar
end
