import NoFallbackOneInThree
import NoSearchRefuter
import Main

#check GuardedPooling.NoFallbackOneInThree.affineRefutesCounted_le
#check GuardedPooling.NoSearchRefuter.pureScanBudget_le
#check GuardedPooling.NoSearchRefuter.affineConflictCounted_le
#check GuardedPooling.NoSearchRefuter.refutes_sound
#check nonSearchVerdict_sound
#print axioms GuardedPooling.NoFallbackOneInThree.affineRefutesCounted_le
#print axioms nonSearchVerdict_sound

#eval IO.println "W_affine(m) <= 18*(8*m)^2 + (24*m+3)^2*(896*m^2+136*m) + 1 = O(m^4)."
#eval IO.println "This bound covers the affine refutation counter. It is not a complete bit-cost theorem for all preprocessing and remaining verdict mechanisms."

