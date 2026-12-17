import SevenLonger

/- When the Mirror Breaks, §2. S.A.I.L. · Michael S. Moniz · Preprint v1.0.
   State the two necessary integer bounds together. The unique-minimum
   argument from throughEight does not need the upper bound on length.
   NearTie.unique_pair is imported unchanged from the preceding paper. -/
namespace Nine
open PrefixArithmetic NearTie

theorem necessaryBounds {L : List Int} {d : Int} (h2 : 2 ≤ L.length)
    (hp : ∀ x ∈ L, 0 < x) (hd : d ∈ L) (hm : ∀ x ∈ L, d ≤ x)
    (hit : attainable L) (no : ¬ Mirror L) :
    2 ≤ L.count d ∧ L.count d + 7 ≤ L.length := by
  have pos : 0 < L.count d := List.count_pos_iff.mpr hd
  have ne : L.count d ≠ 1 := by
    intro once
    exact no (pair_mirrored hp (unique_pair hp hd hm once h2))
  have many : 2 ≤ L.count d := by omega
  exact ⟨many, sevenLonger hp hm many hit no⟩

end Nine

#check Nine.necessaryBounds
#print axioms Nine.necessaryBounds
