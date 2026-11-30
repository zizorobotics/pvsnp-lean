import Main

open GuardedPooling

example (rows : List NoFallbackOneInThree.Triple) :
    (NoFallbackOneInThree.affineRefutesCounted rows).2 ≤
      18 * (8 * rows.length)^2 + Affine.preprocessingEliminationLimit (8 * rows.length) :=
  NoFallbackOneInThree.affineRefutesCounted_le rows

#eval IO.println "Polynomial upper bound equation: W_affine(m) <= 18*(8*m)^2 + (24*m+3)^2*(896*m^2+136*m) + 1 = O(m^4)."
#eval IO.println "Lean states this bound for every row list, where m is the number of exactly-one constraints."
#eval IO.println "The bound covers counted affine-refutation work: parity scans and metered elimination."

