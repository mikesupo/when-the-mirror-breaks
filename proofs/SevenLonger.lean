import MirrorNine

/- S.A.I.L. · Michael S. Moniz · Preprint v1.0 · 16 December 2026
   Strong form. Even with arbitrary multiplicity of the minimum, seven
   strictly longer entries are necessary and seven suffice. -/
namespace Nine
open PrefixArithmetic NearTie
variable {L A B : List Int} {d : Int}

theorem outside (pa : A.Perm L) (pb : B.Perm L) (hi : interlaces A B)
    (hp : ∀ x ∈ L, 0 < x) (hm : ∀ x ∈ L, d ≤ x) (no : ¬ Mirror L) (hk : 9 ≤ L.length) :
    (∀ i, i < 4 → A[i]? = some d → i = 0) ∧
    (∀ i, i < 4 → B[i]? = some d → i = 3) := by
  have la := pa.length_eq
  constructor
  · intro i h4 h
    by_cases t : i = 0
    · exact t
    have a := (hi i (by omega) (by omega)).2
    rw [take_succ_sum h] at a
    have := deep pa pb hi hp hm no i (by omega) (by omega) (by omega)
    omega
  · intro i h4 h
    have q : (B.take i).sum < (A.take (i+1)).sum := by
      by_cases z : i = 0
      · subst i
        cases A with
        | nil => simp at la;omega
        | cons x xs => simpa using hp x (pa.subset (by simp))
      · exact (hi i (by omega) (by omega)).2
    have v := take_succ_sum h
    have := deep pa pb hi hp hm no (i+1) (by omega) (by omega) (by omega)
    omega

theorem cap {P : List Int} {a : Nat} (e : ∀ i, i < 4 → P[i]? = some d → i = a) :
    (P.take 4).count d ≤ 1 := by
  by_cases t : 2 ≤ (P.take 4).count d
  · obtain ⟨i,j,hij,hi,hj⟩ := two_indices t
    rw [List.getElem?_take] at hi hj
    split at hi <;> try contradiction
    split at hj <;> try contradiction
    have := e i (by assumption) hi
    have := e j (by assumption) hj
    omega
  · omega

theorem front {P : List Int} (len : 9 ≤ P.length) (back : (P.reverse.take 4).count d ≤ 1)
    (few : P.length < P.count d + 7) :
    0 < (P.take 4).count d := by
  rw [List.take_reverse,(List.reverse_perm _).count_eq] at back
  have split1 := congrArg (List.count d) (List.take_append_drop (P.length-4) P)
  rw [List.count_append] at split1
  have split2 := congrArg (List.count d) (List.take_append_drop 4 (P.take (P.length-4)))
  rw [List.count_append,List.take_take,Nat.min_eq_left (by omega : 4 ≤ P.length-4)] at split2
  have c := List.count_le_length (a:=d) (l:=(P.take (P.length-4)).drop 4)
  rw [List.length_drop,List.length_take] at c
  omega

theorem sevenLonger (hp : ∀ x ∈ L, 0 < x) (hm : ∀ x ∈ L, d ≤ x)
    (m : 2 ≤ L.count d) (h : attainable L) (no : ¬ Mirror L) :
    L.count d + 7 ≤ L.length := by
  have c := List.count_le_length (a:=d) (l:=L)
  have hk : 9 ≤ L.length := by
    by_cases t : L.length ≤ 8
    · exact False.elim (no (throughEight hp (by omega) t h))
    · omega
  obtain ⟨A,B,pa,pb,hi⟩ := h
  obtain ⟨a,b⟩ := outside pa pb hi hp hm no hk
  obtain ⟨br,ar⟩ := outside ((List.reverse_perm _).trans pb)
    ((List.reverse_perm _).trans pa) (flip pa pb hi hp) hp hm no hk
  have la := pa.length_eq
  have lb := pb.length_eq
  have ca := pa.count_eq d
  have cb := pb.count_eq d
  by_cases enough : L.count d + 7 ≤ L.length
  · exact enough
  have u := front (by omega) (cap ar) (by omega)
  have v := front (by omega) (cap br) (by omega)
  have ha := cap a
  have hb := cap b
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (List.count_pos_iff.mp v)
  rw [List.getElem?_take] at hj
  split at hj <;> try contradiction
  have je := b j (by assumption) hj
  subst j
  have g := hi 4 (by decide) (by omega)
  have p := (hi 3 (by decide) (by omega)).2
  have e := take_succ_sum hj
  change (B.take 4).sum = (B.take 3).sum + d at e
  change (B.take 3).sum < (A.take 4).sum at p
  apply False.elim
  apply no
  apply fromPrefix pa pb hi hp hm 4 (by decide) (by omega) (by omega)
  exact centerFit hp hm no (fits_sub pa (List.take_sublist 4 A))
    (fits_sub pb (List.take_sublist 4 B)) (by rw [List.length_take];omega)
    (by rw [List.length_take];omega) m (by omega) (by omega) g.1 (by omega)

theorem sharpForEveryMultiplicity (m : Nat) (hm : 2 ≤ m) :
    ∃ L : List Int, L.count 2 = m ∧ L.length = m+7 ∧ (∀ x ∈ L, 2 ≤ x ∧ x ≤ 29)
      ∧ attainable L ∧ ¬ Mirror L := by
  obtain ⟨hl,hp,h,n⟩ := family (m-2)
  refine ⟨walls (m-2),?_,by omega,hp,h,n⟩
  simp [walls,core]
  omega

#print axioms sevenLonger
#print axioms sharpForEveryMultiplicity
end Nine
