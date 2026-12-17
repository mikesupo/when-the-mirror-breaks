/-
S.A.I.L. | Michael S. Moniz | Near-ties and the last reversal | 15 December 2026
Formalization by Claude (Anthropic). Lean 4.19.0, core only, on the published modules
Interlacing.lean and CommonMiddle.lean of "The last reversal with unary lengths" v1.0.
-/
import CommonMiddle

namespace NearTie
open PrefixArithmetic

/-- S and T fit disjointly inside L, as indexed entries. -/
def Fits (L S T : List Int) : Prop := ∀ x, S.count x + T.count x ≤ L.count x

/-- A near-tie below v of size at most n: disjoint groups of equal size whose sums
    differ by a positive amount smaller than v. -/
def Tie (L : List Int) (v : Int) (n : Nat) : Prop :=
  ∃ S T : List Int, S.length = T.length ∧ S.length ≤ n ∧ Fits L S T ∧
    0 < S.sum - T.sum ∧ S.sum - T.sum < v

theorem Tie.mono {L : List Int} {v : Int} {n n' : Nat} (h : Tie L v n) (hn : n ≤ n') :
    Tie L v n' := by
  obtain ⟨S,T,h1,h2,h3,h4,h5⟩ := h
  exact ⟨S,T,h1,by omega,h3,h4,h5⟩

theorem perm_sum {A B : List Int} (p : A.Perm B) : A.sum = B.sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sum_erase {T : List Int} {x : Int} (h : x ∈ T) :
    T.sum = x + (T.erase x).sum := by
  rw [perm_sum (List.perm_cons_erase h), List.sum_cons]

/-- Cancelling common entries keeps the difference of sums and leaves disjoint lists. -/
private theorem cancel (S : List Int) : ∀ T : List Int, ∃ S' T' : List Int,
    S'.length + T.length = T'.length + S.length ∧ S'.length ≤ S.length ∧
    S'.sum - T'.sum = S.sum - T.sum ∧
    (∀ x, S'.count x ≤ S.count x) ∧ (∀ x, T'.count x ≤ T.count x) ∧
    (∀ x, S'.count x = 0 ∨ T'.count x = 0) := by
  induction S with
  | nil =>
    intro T
    refine ⟨[],T,by simp,by simp,by simp,by simp,fun _ => Nat.le_refl _,by simp⟩
  | cons x xs ih =>
    intro T
    by_cases hx : x ∈ T
    · obtain ⟨S',T',h1,h2,h3,h4,h5,h6⟩ := ih (T.erase x)
      have hl := List.length_erase_of_mem hx
      have hpos := List.length_pos_of_mem hx
      have hs := sum_erase hx
      refine ⟨S',T',?_,?_,?_,?_,?_,h6⟩
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
      · simp only [List.sum_cons]; omega
      · intro y; have := h4 y; have := List.count_le_count_cons (a := y) (b := x) (l := xs); omega
      · intro y; exact Nat.le_trans (h5 y) ((List.erase_sublist).count_le y)
    · obtain ⟨S',T',h1,h2,h3,h4,h5,h6⟩ := ih T
      refine ⟨x::S',T',?_,?_,?_,?_,h5,?_⟩
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
      · simp only [List.sum_cons]; omega
      · intro y; have := h4 y; simp only [List.count_cons]; split <;> omega
      · intro y
        by_cases hy : y = x
        · subst hy
          right
          have := h5 y
          have : T.count y = 0 := List.count_eq_zero_of_not_mem hx
          omega
        · have := h6 y
          have hxy : ¬ x = y := fun h => hy h.symm
          simp only [List.count_cons, beq_iff_eq, hxy, if_false, Nat.add_zero]
          exact this

/-- Two equal-length groups that each fit in L and differ by an amount in (0, v)
    give a near-tie of at most that size. -/
theorem reduceTie {L S T : List Int} {v : Int} (hl : S.length = T.length)
    (hS : ∀ x, S.count x ≤ L.count x) (hT : ∀ x, T.count x ≤ L.count x)
    (lo : 0 < S.sum - T.sum) (hi : S.sum - T.sum < v) : Tie L v S.length := by
  obtain ⟨S',T',h1,h2,h3,h4,h5,h6⟩ := cancel S T
  refine ⟨S',T',by omega,h2,?_,by omega,by omega⟩
  intro x
  have := h4 x; have := h5 x; have := h6 x; have := hS x; have := hT x
  omega

#print axioms reduceTie

theorem sum_app (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.cons_append, List.sum_cons, List.sum_cons, ih]; omega

theorem take_succ_sum {A : List Int} {j : Nat} {x : Int} (h : A[j]? = some x) :
    (A.take (j+1)).sum = (A.take j).sum + x := by
  rw [List.take_succ, sum_app, h]
  simp

theorem take_drop_sum (A : List Int) (j : Nat) :
    (A.take j).sum + (A.drop j).sum = A.sum := by
  rw [← sum_app, List.take_append_drop]

theorem fits_sub {L A X : List Int} (p : A.Perm L) (s : X.Sublist A) :
    ∀ x, X.count x ≤ L.count x := by
  intro x
  rw [← p.count_eq x]
  exact s.count_le x

/-- A gap in (0, v) after j steps gives a near-tie of size at most min j (k - j):
    compare the prefixes, or the suffixes. -/
theorem gapTie {L A B : List Int} {v : Int} {j : Nat} (hA : A.Perm L) (hB : B.Perm L)
    (hj : j ≤ A.length)
    (lo : 0 < (B.take j).sum - (A.take j).sum) (hi : (B.take j).sum - (A.take j).sum < v) :
    Tie L v (min j (A.length - j)) := by
  have hlen : B.length = A.length := (hB.trans hA.symm).length_eq
  by_cases hc : j ≤ A.length - j
  · have t := reduceTie (L:=L) (S:=B.take j) (T:=A.take j) (by simp [hlen])
      (fits_sub hB (List.take_sublist _ _)) (fits_sub hA (List.take_sublist _ _)) lo hi
    simp only [List.length_take] at t
    exact t.mono (by omega)
  · have sA := take_drop_sum A j
    have sB := take_drop_sum B j
    have eq : A.sum = B.sum := (perm_sum hA).trans (perm_sum hB).symm
    have t := reduceTie (L:=L) (v:=v) (S:=A.drop j) (T:=B.drop j) (by simp [hlen])
      (fits_sub hA (List.drop_sublist _ _)) (fits_sub hB (List.drop_sublist _ _))
      (by omega) (by omega)
    simp only [List.length_drop] at t
    exact t.mono (by omega)

/-- N1 (i): a copy of v at position j + 1 >= 2 of the first order. -/
theorem gapA {L A B : List Int} {v : Int} {j : Nat} (hA : A.Perm L) (hB : B.Perm L)
    (hi : interlaces A B) (h0 : 0 < j) (hv : A[j]? = some v) :
    Tie L v (min j (A.length - j)) := by
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hv
  obtain ⟨l, r⟩ := hi j h0 hj
  rw [take_succ_sum hv] at r
  exact gapTie hA hB (by omega) (by omega) (by omega)

/-- N1 (ii): a copy of v at position j + 1 of the second order, 2 <= j + 1 <= k - 1. -/
theorem gapB {L A B : List Int} {v : Int} {j : Nat} (hA : A.Perm L) (hB : B.Perm L)
    (hi : interlaces A B) (h0 : 0 < j) (hk : j + 1 < A.length) (hv : B[j]? = some v) :
    Tie L v (min (j+1) (A.length - (j+1))) := by
  obtain ⟨_, r1⟩ := hi j h0 (by omega)
  obtain ⟨l2, _⟩ := hi (j+1) (by omega) hk
  have e := take_succ_sum hv
  exact gapTie (j := j+1) hA hB (by omega) (by omega) (by omega)

theorem two_indices {A : List Int} {v : Int} (h : 2 ≤ A.count v) :
    ∃ i j : Nat, i < j ∧ A[i]? = some v ∧ A[j]? = some v := by
  induction A with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.count_cons] at h
    by_cases hx : x = v
    · subst hx
      have h1 : 0 < xs.count x := by simp only [beq_self_eq_true, if_true] at h; omega
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.count_pos_iff.mp h1)
      exact ⟨0, j+1, by omega, by simp, by simpa using hj⟩
    · have h2 : 2 ≤ xs.count v := by simp only [beq_iff_eq, hx, if_false] at h; omega
      obtain ⟨i, j, hij, hi, hj⟩ := ih h2
      exact ⟨i+1, j+1, by omega, by simpa using hi, by simpa using hj⟩

/-- N1, sharp form. If L is YES and some value v occurs at least twice, L has a
    near-tie below v of size at most (k - 1) / 2. No positivity is needed. -/
theorem tie_of_attainable {L : List Int} {v : Int} (hat : attainable L)
    (h2 : 2 ≤ L.count v) : Tie L v ((L.length - 1) / 2) := by
  obtain ⟨A, B, hA, hB, hi⟩ := hat
  have hk : A.length = L.length := hA.length_eq
  have hkB : B.length = L.length := hB.length_eq
  rw [← hk]
  obtain ⟨i1, i2, h12, hv1, hv2⟩ := two_indices (by rw [hA.count_eq]; exact h2)
  obtain ⟨hi2, _⟩ := List.getElem?_eq_some_iff.mp hv2
  by_cases c2 : min i2 (A.length - i2) ≤ (A.length - 1) / 2
  · exact (gapA hA hB hi (by omega) hv2).mono c2
  by_cases c1 : 0 < i1
  · exact (gapA hA hB hi c1 hv1).mono (by omega)
  have e1 : i1 = 0 := by omega
  subst e1
  -- now k = 2s + 2, A[0] = v and A[s+1] = v
  obtain ⟨j1, j2, hj12, hw1, hw2⟩ := two_indices (A := B) (by rw [hB.count_eq]; exact h2)
  obtain ⟨hj2, _⟩ := List.getElem?_eq_some_iff.mp hw2
  cases A with
  | nil => simp at hi2
  | cons a rest =>
    have ha : a = v := by simpa using hv1
    subst ha
    cases B with
    | nil => simp at hj2
    | cons b brest =>
      have hb0 : 0 < j1 := by
        by_cases z : j1 = 0
        · subst z
          have hb : b = a := by simpa using hw1
          obtain ⟨l1, _⟩ := hi 1 (by omega) (by simp at hi2 ⊢; omega)
          simp [hb] at l1
        · omega
      simp only [List.length_cons] at hk hkB hi2 hj2 c2 ⊢
      by_cases c3 : j1 = rest.length / 2
      · -- the copies of v cancel in the prefixes of length s + 1
        subst c3
        have s1 : ((b :: brest).take (rest.length / 2 + 1)).sum
            = ((b :: brest).take (rest.length / 2)).sum + a := take_succ_sum hw1
        have s2 : ((a :: rest).take (rest.length / 2 + 1)).sum
            = a + (rest.take (rest.length / 2)).sum := by
          rw [List.take_succ_cons, List.sum_cons]
        have s3 := take_succ_sum hv2
        obtain ⟨l, r⟩ := hi i2 (by omega) (by simp; omega)
        have ei : i2 = rest.length / 2 + 1 := by omega
        subst ei
        rw [s3] at r
        have t := reduceTie (L := L) (v := a) (S := (b :: brest).take (rest.length / 2))
          (T := rest.take (rest.length / 2))
          (by simp only [List.length_take, List.length_cons]; omega)
          (fits_sub hB (List.take_sublist _ _))
          (fits_sub hA ((List.take_sublist _ _).trans (List.sublist_cons_self a rest)))
          (by omega) (by omega)
        simp only [List.length_take, List.length_cons] at t
        exact t.mono (by omega)
      · have t := gapB hA hB hi hb0 (by simp; omega) hw1
        simp only [List.length_cons] at t
        exact t.mono (by omega)

#print axioms gapA
#print axioms gapB
#print axioms tie_of_attainable

/-- Two walls x < y whose difference is below every other wall. -/
def PairRule (L : List Int) : Prop :=
  ∃ x y : Int, ∃ Z : List Int, (x :: y :: Z).Perm L ∧ x < y ∧ ∀ z ∈ Z, y - x < z

/-- Two disjoint pairs P = (p1, p2), Q = (q1, q2) whose sums differ by a positive amount
    below every wall outside P. -/
def TwoPairRule (L : List Int) : Prop :=
  ∃ p1 p2 q1 q2 : Int, ∃ Z : List Int, (p1 :: p2 :: q1 :: q2 :: Z).Perm L ∧
    0 < q1 + q2 - (p1 + p2) ∧ q1 + q2 - (p1 + p2) < q1 ∧ q1 + q2 - (p1 + p2) < q2 ∧
    ∀ z ∈ Z, q1 + q2 - (p1 + p2) < z

def SmallTie (L : List Int) : Prop := PairRule L ∨ TwoPairRule L

/-- S2, one pair: the mirrored witness (x, Z, y), (y, Z, x). -/
theorem pair_attainable {L : List Int} (hpos : ∀ x ∈ L, 0 < x) (h : PairRule L) :
    attainable L := by
  obtain ⟨x, y, Z, p, hxy, hz⟩ := h
  have hx : 0 < x := hpos x (p.subset (by simp))
  refine universalZBypass L [x] [y] Z (by simpa using p) ?_ ?_
  · simp only [validPrefix]; omega
  · intro z hm; have := hz z hm; simp; omega

private theorem two_sorted {L : List Int} (p1 p2 q1 q2 : Int) (Z : List Int)
    (p : (p1 :: p2 :: q1 :: q2 :: Z).Perm L) (hp : 0 < p1) (h12 : p1 ≤ p2) (h21 : q2 ≤ q1)
    (g0 : 0 < q1 + q2 - (p1 + p2)) (gq : q1 + q2 - (p1 + p2) < q2)
    (gz : ∀ z ∈ Z, q1 + q2 - (p1 + p2) < z) : attainable L := by
  refine universalZBypass L [p1, p2] [q1, q2] Z (by simpa using p) ?_ ?_
  · simp only [validPrefix]; omega
  · intro z hm; have := gz z hm; simp; omega

/-- S2, two pairs: the mirrored witness (p1, p2, Z, q2, q1), (q1, q2, Z, p2, p1) with
    p1 = min P and q1 = max Q. -/
theorem twoPair_attainable {L : List Int} (hpos : ∀ x ∈ L, 0 < x) (h : TwoPairRule L) :
    attainable L := by
  obtain ⟨p1, p2, q1, q2, Z, p, g0, g1, g2, gz⟩ := h
  have hp1 : 0 < p1 := hpos p1 (p.subset (by simp))
  have hp2 : 0 < p2 := hpos p2 (p.subset (by simp))
  have sp : (p2 :: p1 :: q1 :: q2 :: Z).Perm L := (List.Perm.swap p1 p2 _).trans p
  have sq : (p1 :: p2 :: q2 :: q1 :: Z).Perm L :=
    (((List.Perm.swap q1 q2 Z).cons p2).cons p1).trans p
  have sb : (p2 :: p1 :: q2 :: q1 :: Z).Perm L :=
    (List.Perm.swap p1 p2 _).trans sq
  by_cases c1 : p1 ≤ p2 <;> by_cases c2 : q2 ≤ q1
  · exact two_sorted p1 p2 q1 q2 Z p hp1 c1 c2 g0 g2 gz
  · exact two_sorted p1 p2 q2 q1 Z sq hp1 c1 (by omega) (by omega) (by omega)
      (fun z hz => by have := gz z hz; omega)
  · exact two_sorted p2 p1 q1 q2 Z sp hp2 (by omega) c2 (by omega) (by omega)
      (fun z hz => by have := gz z hz; omega)
  · exact two_sorted p2 p1 q2 q1 Z sb hp2 (by omega) (by omega) (by omega) (by omega)
      (fun z hz => by have := gz z hz; omega)

/-- S2: a pair or two pairs that nearly tie always give YES, for every k. -/
theorem small_attainable {L : List Int} (hpos : ∀ x ∈ L, 0 < x) (h : SmallTie L) :
    attainable L := h.elim (pair_attainable hpos) (twoPair_attainable hpos)

theorem sub_perm : ∀ (X L : List Int), (∀ x, X.count x ≤ L.count x) →
    ∃ Z : List Int, (X ++ Z).Perm L
  | [], L, _ => ⟨L, by simp⟩
  | x :: xs, L, h => by
    have hx : x ∈ L := List.count_pos_iff.mp (by have := h x; simp at this; omega)
    have h' : ∀ y, xs.count y ≤ (L.erase x).count y := by
      intro y
      have := h y
      rw [List.count_erase]
      rw [List.count_cons] at this
      split at this <;> simp_all <;> omega
    obtain ⟨Z, hZ⟩ := sub_perm xs (L.erase x) h'
    exact ⟨Z, (hZ.cons x).trans (List.perm_cons_erase hx).symm⟩

theorem exists_min : ∀ (L : List Int), L ≠ [] → ∃ m ∈ L, ∀ x ∈ L, m ≤ x
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: t, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_min (b :: t) (by simp)
    by_cases c : a ≤ m
    · refine ⟨a, by simp, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := hmin x hx; omega
    · refine ⟨m, List.mem_cons_of_mem a hm, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact hmin x hx

/-- A unique shortest wall m and the next shortest y form a pair. -/
theorem unique_pair {L : List Int} {m : Int} (hpos : ∀ x ∈ L, 0 < x) (hm : m ∈ L)
    (hmin : ∀ x ∈ L, m ≤ x) (h1 : L.count m = 1) (hlen : 2 ≤ L.length) : PairRule L := by
  have hR : L.erase m ≠ [] := by
    intro e
    have := List.length_erase_of_mem hm
    rw [e] at this
    simp at this
    omega
  obtain ⟨y, hy, hymin⟩ := exists_min (L.erase m) hR
  have hyL : y ∈ L := List.mem_of_mem_erase hy
  have hc : (L.erase m).count m = 0 := by
    rw [List.count_erase_self]; omega
  have hne : y ≠ m := by
    intro e; subst e
    have := List.count_pos_iff.mpr hy
    omega
  have hmy : m < y := by have := hmin y hyL; omega
  have hm0 : 0 < m := hpos m hm
  refine ⟨m, y, (L.erase m).erase y, ?_, hmy, ?_⟩
  · exact (((List.perm_cons_erase hy).symm).cons m).trans (List.perm_cons_erase hm).symm
  · intro z hz
    have := hymin z (List.mem_of_mem_erase hz)
    omega

theorem fits_count {L S T : List Int} (h : Fits L S T) :
    ∀ x, (S ++ T).count x ≤ L.count x := by
  intro x; rw [List.count_append]; exact h x

/-- A near-tie of size at most 1 below the shortest wall is the pair rule. -/
theorem tie1_pair {L : List Int} {m : Int} (hmin : ∀ x ∈ L, m ≤ x) (h : Tie L m 1) :
    PairRule L := by
  obtain ⟨S, T, hl, hn, hf, lo, hi⟩ := h
  match S, T, hl, hn with
  | [], [], _, _ => simp at lo
  | [y], [x], _, _ =>
    obtain ⟨Z, hZ⟩ := sub_perm _ _ (fits_count hf)
    simp only [List.sum_cons, List.sum_nil] at lo hi
    refine ⟨x, y, Z, (List.Perm.swap y x Z).trans (by simpa using hZ), by omega, ?_⟩
    intro z hz
    have := hmin z (hZ.subset (by simp [hz]))
    omega

/-- A near-tie of size at most 2 below the shortest wall gives a pair or two pairs. -/
theorem tie2_small {L : List Int} {m : Int} (hmin : ∀ x ∈ L, m ≤ x) (h : Tie L m 2) :
    SmallTie L := by
  obtain ⟨S, T, hl, hn, hf, lo, hi⟩ := h
  match S, T, hl, hn with
  | [], [], _, _ => simp at lo
  | [y], [x], _, _ => exact Or.inl (tie1_pair hmin ⟨[y], [x], rfl, by simp, hf, lo, hi⟩)
  | [q1, q2], [p1, p2], _, _ =>
    obtain ⟨Z, hZ⟩ := sub_perm _ _ (fits_count hf)
    simp only [List.sum_cons, List.sum_nil] at lo hi
    have hp : (p1 :: p2 :: q1 :: q2 :: Z).Perm L := by
      have c := ((List.perm_append_comm (l₁ := [p1, p2]) (l₂ := [q1, q2])).append_right Z)
      have c1 : (p1 :: p2 :: q1 :: q2 :: Z).Perm (q1 :: q2 :: p1 :: p2 :: Z) := by
        simpa using c
      have c2 : (q1 :: q2 :: p1 :: p2 :: Z).Perm L := by simpa using hZ
      exact c1.trans c2
    have m1 := hmin q1 (hZ.subset (by simp))
    have m2 := hmin q2 (hZ.subset (by simp))
    refine Or.inr ⟨p1, p2, q1, q2, Z, hp, by omega, by omega, by omega, ?_⟩
    intro z hz
    have := hmin z (hZ.subset (by simp [hz]))
    omega

/-- R4 to R6. For at most six positive walls, YES exactly when a pair or two pairs nearly
    tie. -/
theorem upToSix {L : List Int} (hpos : ∀ x ∈ L, 0 < x) (h2 : 2 ≤ L.length)
    (h6 : L.length ≤ 6) : attainable L ↔ SmallTie L := by
  refine ⟨fun hat => ?_, small_attainable hpos⟩
  obtain ⟨m, hm, hmin⟩ := exists_min L (by intro e; subst e; simp at h2)
  by_cases c : 2 ≤ L.count m
  · exact tie2_small hmin ((tie_of_attainable hat c).mono (by omega))
  · have : 0 < L.count m := List.count_pos_iff.mpr hm
    exact Or.inl (unique_pair hpos hm hmin (by omega) h2)

/-- R4. For at most four positive walls, YES exactly when the pair rule holds. -/
theorem upToFour {L : List Int} (hpos : ∀ x ∈ L, 0 < x) (h2 : 2 ≤ L.length)
    (h4 : L.length ≤ 4) : attainable L ↔ PairRule L := by
  refine ⟨fun hat => ?_, pair_attainable hpos⟩
  obtain ⟨m, hm, hmin⟩ := exists_min L (by intro e; subst e; simp at h2)
  by_cases c : 2 ≤ L.count m
  · exact tie1_pair hmin ((tie_of_attainable hat c).mono (by omega))
  · have : 0 < L.count m := List.count_pos_iff.mpr hm
    exact unique_pair hpos hm hmin (by omega) h2

#print axioms small_attainable
#print axioms upToSix
#print axioms upToFour

end NearTie
