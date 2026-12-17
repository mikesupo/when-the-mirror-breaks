import NearTie

/- S.A.I.L. · Michael S. Moniz · 16 December 2026
   Preprint v1.0. Astra (ChatGPT).
   The four short-tie lemmas adapt Claude's NearTie.lean, Apache-2.0.
   Terms and declarations from the two earlier preprints are imported unchanged. -/
namespace Nine
open PrefixArithmetic NearTie

/-- Disjoint mirrored heads, in the sense of the unary-lengths paper. -/
def Mirror (L : List Int) : Prop :=
  ∃ P Q Z : List Int, (P ++ Q ++ Z).Perm L ∧ validPrefix 0 P Q ∧
    ∀ z ∈ Z, Q.sum - P.sum < z

theorem toInterlacing {L : List Int} (h : Mirror L) : attainable L := by
  obtain ⟨P,Q,Z,hp,hv,hz⟩ := h
  exact universalZBypass L P Q Z hp hv hz

theorem mirrorOf (L P Q Z : List Int) (hp : (P ++ Q ++ Z).Perm L)
    (hv : validPrefix 0 P Q) (hz : ∀ z ∈ Z, Q.sum - P.sum < z) : Mirror L :=
  ⟨P,Q,Z,hp,hv,hz⟩

/-- S2, one pair: the mirrored witness (x, Z, y), (y, Z, x). -/
theorem pair_mirrored {L : List Int} (hpos : ∀ x ∈ L, 0 < x) (h : PairRule L) :
    Mirror L := by
  obtain ⟨x, y, Z, p, hxy, hz⟩ := h
  have hx : 0 < x := hpos x (p.subset (by simp))
  refine mirrorOf L [x] [y] Z (by simpa using p) ?_ ?_
  · simp only [validPrefix]; omega
  · intro z hm; have := hz z hm; simp; omega

theorem two_sorted {L : List Int} (p1 p2 q1 q2 : Int) (Z : List Int)
    (p : (p1 :: p2 :: q1 :: q2 :: Z).Perm L) (hp : 0 < p1) (h12 : p1 ≤ p2) (h21 : q2 ≤ q1)
    (g0 : 0 < q1 + q2 - (p1 + p2)) (gq : q1 + q2 - (p1 + p2) < q2)
    (gz : ∀ z ∈ Z, q1 + q2 - (p1 + p2) < z) : Mirror L := by
  refine mirrorOf L [p1, p2] [q1, q2] Z (by simpa using p) ?_ ?_
  · simp only [validPrefix]; omega
  · intro z hm; have := gz z hm; simp; omega

/-- S2, two pairs: the mirrored witness (p1, p2, Z, q2, q1), (q1, q2, Z, p2, p1) with
    p1 = min P and q1 = max Q. -/
theorem twoPair_mirrored {L : List Int} (hpos : ∀ x ∈ L, 0 < x) (h : TwoPairRule L) :
    Mirror L := by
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
theorem small_mirrored {L : List Int} (hpos : ∀ x ∈ L, 0 < x) (h : SmallTie L) :
    Mirror L := h.elim (pair_mirrored hpos) (twoPair_mirrored hpos)


variable {L A B : List Int} {d : Int}

/-- Convert all strict prefix inequalities into the recursive head predicate. -/
theorem vp_of_bounds : ∀ (P Q : List Int) (g : Int), P.length = Q.length →
    (P = [] → 0 < g) →
    (∀ i, i < P.length →
       g + (Q.take i).sum < (P.take (i+1)).sum ∧
       (P.take (i+1)).sum < g + (Q.take (i+1)).sum) → validPrefix g P Q
  | [], [], g, _, h, _ => h rfl
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | x::xs, y::ys, g, hl, _, h => by
    have t := h 0 (by simp)
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil] at t
    refine ⟨by omega, by omega, vp_of_bounds xs ys (g+y-x) (by simpa using hl)
      (fun _ => by omega) ?_⟩
    intro i hi
    have e := h (i+1) (by simpa using hi)
    simp only [List.take_succ_cons, List.sum_cons] at e
    omega

theorem fromPrefix (pa : A.Perm L) (pb : B.Perm L) (hi : interlaces A B)
    (hp : ∀ x ∈ L, 0 < x) (hm : ∀ x ∈ L, d ≤ x)
    (j : Nat) (hj : 0 < j) (hk : j < A.length)
    (gap : (B.take j).sum - (A.take j).sum < d)
    (fits : Fits L (A.take j) (B.take j)) : Mirror L := by
  obtain ⟨Z,hz⟩ := sub_perm _ _ (fits_count fits)
  have eq := pa.length_eq.trans pb.length_eq.symm
  have ln : (A.take j).length = j := by rw [List.length_take]; omega
  refine ⟨_,_,Z,hz, vp_of_bounds _ _ _ (by simp [eq]) ?_ ?_, ?_⟩
  · intro he
    rw [he,List.length_nil] at ln
    omega
  · intro i h
    have e := (hi (i+1) (by omega) (by omega)).1
    rw [List.take_take,List.take_take,List.take_take,Nat.min_eq_left (by omega : i ≤ j),
      Nat.min_eq_left (by omega : i+1 ≤ j)]
    by_cases h0 : i = 0
    · subst i
      have pos : 0 < (A.take (0+1)).sum := by
        cases A with
        | nil => simp at hk
        | cons x xs => simpa using hp x (pa.subset (by simp))
      simp only [List.take_zero,List.sum_nil]
      omega
    · have := hi i (by omega) (by omega)
      omega
  · intro z h
    have := hm z (hz.subset (List.mem_append_right _ h))
    omega

/-- Cancel one common term. Both remaining groups still fit separately. -/
theorem cancelOne {P Q : List Int} {x : Int}
    (ha : ∀ y, P.count y ≤ L.count y) (hb : ∀ y, Q.count y ≤ L.count y)
    (hl : P.length = Q.length) (len : P.length ≤ 3)
    (u : x ∈ P) (v : x ∈ Q)
    (pos : P.sum < Q.sum) (gap : Q.sum - P.sum < d) : Tie L d 2 := by
  have sp := perm_sum (List.perm_cons_erase u)
  have sq := perm_sum (List.perm_cons_erase v)
  simp only [List.sum_cons] at sp sq
  have lp := List.length_erase_of_mem u
  have lq := List.length_erase_of_mem v
  have t := reduceTie (L:=L) (S:=Q.erase x) (T:=P.erase x) (v:=d) (by omega)
    (fun y => Nat.le_trans (List.erase_sublist.count_le y) (hb y))
    (fun y => Nat.le_trans (List.erase_sublist.count_le y) (ha y)) (by omega) (by omega)
  exact t.mono (by omega)

theorem early (pa : A.Perm L) (pb : B.Perm L) (hi : interlaces A B)
    (hp : ∀ x ∈ L, 0 < x) (hm : ∀ x ∈ L, d ≤ x)
    (j : Nat) (hj : 0 < j) (hk : j < A.length) (h3 : j ≤ 3)
    (gap : (B.take j).sum - (A.take j).sum < d) : Mirror L := by
  have ha := fits_sub pa (List.take_sublist j A)
  have hb := fits_sub pb (List.take_sublist j B)
  have eq := pa.length_eq.trans pb.length_eq.symm
  by_cases hc : ∃ x, x ∈ A.take j ∧ x ∈ B.take j
  · obtain ⟨x,u,v⟩ := hc
    exact small_mirrored hp (tie2_small hm (cancelOne ha hb (by simp [eq])
      (by rw [List.length_take]; omega) u v (hi j hj hk).1 gap))
  · apply fromPrefix pa pb hi hp hm j hj hk gap
    intro x
    have := ha x
    have := hb x
    by_cases h : x ∈ A.take j
    · have e := List.count_eq_zero_of_not_mem (show x ∉ B.take j from fun z => hc ⟨x,h,z⟩)
      omega
    · rw [List.count_eq_zero_of_not_mem h]; omega

theorem revsum (C : List Int) (i : Nat) :
    (C.reverse.take i).sum = C.sum - (C.take (C.length-i)).sum := by
  rw [List.take_reverse, perm_sum (List.reverse_perm _)]
  have := take_drop_sum C (C.length-i)
  omega

theorem flip (pa : A.Perm L) (pb : B.Perm L) (hi : interlaces A B) :
    (∀ x ∈ L, 0 < x) → interlaces B.reverse A.reverse := by
  intro hp
  intro i hi0 hik
  rw [List.length_reverse] at hik
  have len := pa.length_eq.trans pb.length_eq.symm
  have tot := (perm_sum pa).trans (perm_sum pb).symm
  rw [revsum,revsum,revsum,← len]
  have first := hi (A.length-i) (by omega) (by omega)
  by_cases ht : A.length = i+1
  · rw [show A.length-(i+1) = 0 by omega, List.take_zero, List.sum_nil]
    have t : 0 < (A.take (A.length-i)).sum := by
      rw [show A.length-i = 1 by omega]
      cases A with
      | nil => simp at ht
      | cons x xs =>
        have px := hp x (pa.subset (by simp))
        simpa using px
    omega
  · have other := hi (A.length-(i+1)) (by omega) (by omega)
    rw [show A.length-(i+1)+1 = A.length-i by omega] at other
    omega

/-- Without a mirror a small gap has at least four steps to each end. -/
theorem deep (pa : A.Perm L) (pb : B.Perm L) (hi : interlaces A B)
    (hp : ∀ x ∈ L, 0 < x) (hm : ∀ x ∈ L, d ≤ x) (no : ¬ Mirror L)
    (j : Nat) (hj : 0 < j) (hk : j < A.length)
    (gap : (B.take j).sum - (A.take j).sum < d) : 4 ≤ j ∧ j+4 ≤ A.length := by
  have len := pa.length_eq.trans pb.length_eq.symm
  have tot := (perm_sum pa).trans (perm_sum pb).symm
  constructor
  · by_cases h : j ≤ 3
    · exact False.elim (no (early pa pb hi hp hm j hj hk h gap))
    · omega
  · by_cases h : A.length-j ≤ 3
    · apply False.elim
      apply no
      apply early ((List.reverse_perm _).trans pb) ((List.reverse_perm _).trans pa)
        (flip pa pb hi hp) hp hm (A.length-j) (by omega)
        (by rw [List.length_reverse];omega) h
      rw [revsum,revsum,← len,show A.length-(A.length-j) = j by omega]
      omega
    · omega

theorem amin (pa : A.Perm L) (pb : B.Perm L) (hi : interlaces A B)
    (hp : ∀ x ∈ L, 0 < x) (hm : ∀ x ∈ L, d ≤ x) (no : ¬ Mirror L)
    (hk : A.length ≤ 8) (i : Nat) (ha : A[i]? = some d) : i = 0 ∨ i = 4 := by
  by_cases hz : i = 0
  · exact Or.inl hz
  obtain ⟨he,_⟩ := List.getElem?_eq_some_iff.mp ha
  have t := (hi i (by omega) he).2
  rw [take_succ_sum ha] at t
  have := deep pa pb hi hp hm no i (by omega) he (by omega)
  omega

theorem bmin (pa : A.Perm L) (pb : B.Perm L) (hi : interlaces A B)
    (hp : ∀ x ∈ L, 0 < x) (hm : ∀ x ∈ L, d ≤ x) (no : ¬ Mirror L)
    (hk : A.length ≤ 8) (i : Nat) (hb : B[i]? = some d) : i = 3 ∨ i+1 = B.length := by
  have len := pa.length_eq.trans pb.length_eq.symm
  obtain ⟨he,_⟩ := List.getElem?_eq_some_iff.mp hb
  by_cases hz : i+1 = B.length
  · exact Or.inr hz
  have t : (B.take i).sum < (A.take (i+1)).sum := by
    by_cases h0 : i = 0
    · subst i
      cases A with
      | nil => simp at len;omega
      | cons x xs => simpa using hp x (pa.subset (by simp))
    · exact (hi i (by omega) (by omega)).2
  have q := take_succ_sum hb
  have := deep pa pb hi hp hm no (i+1) (by omega) (by omega) (by omega)
  omega

theorem oneInFour {P : List Int} {i : Nat}
    (hu : i < 4) (hx : P[i]? = some d)
    (he : ∀ j, j < 4 → P[j]? = some d → j = i) :
    (P.take 4).count d = 1 := by
  have t : d ∈ P.take 4 := List.mem_iff_getElem?.mpr ⟨i,by
    rw [List.getElem?_take_of_lt hu];exact hx⟩
  have u := List.count_pos_iff.mpr t
  by_cases h : 2 ≤ (P.take 4).count d
  · obtain ⟨a,b,hab,ha,hb⟩ := two_indices h
    rw [List.getElem?_take] at ha hb
    split at ha <;> try contradiction
    split at hb <;> try contradiction
    have := he a (by assumption) ha
    have := he b (by assumption) hb
    omega
  · omega

theorem centerFit {P Q : List Int}
    (hp : ∀ x ∈ L, 0 < x) (hm : ∀ x ∈ L, d ≤ x) (no : ¬ Mirror L)
    (ha : ∀ y, P.count y ≤ L.count y) (hb : ∀ y, Q.count y ≤ L.count y)
    (hl : P.length = 4) (hr : Q.length = 4)
    (m : 2 ≤ L.count d) (u : P.count d = 1) (v : Q.count d = 1)
    (pos : P.sum < Q.sum) (gap : Q.sum - P.sum < d) : Fits L P Q := by
  intro x
  by_cases hd : x = d
  · subst x;omega
  have l := ha x
  have r := hb x
  by_cases conflict : P.count x + Q.count x ≤ L.count x
  · exact conflict
  have p : d ∈ P := List.count_pos_iff.mp (by omega)
  have q : d ∈ Q := List.count_pos_iff.mp (by omega)
  have xs : x ∈ P.erase d := List.count_pos_iff.mp (by rw [List.count_erase_of_ne hd];omega)
  have xt : x ∈ Q.erase d := List.count_pos_iff.mp (by rw [List.count_erase_of_ne hd];omega)
  have sp := perm_sum (List.perm_cons_erase p)
  have sq := perm_sum (List.perm_cons_erase q)
  simp only [List.sum_cons] at sp sq
  have lp := List.length_erase_of_mem p
  have lq := List.length_erase_of_mem q
  exact False.elim (no (small_mirrored hp (tie2_small hm (cancelOne
    (fun y => Nat.le_trans (List.erase_sublist.count_le y) (ha y))
    (fun y => Nat.le_trans (List.erase_sublist.count_le y) (hb y)) (by omega) (by omega)
    xs xt (by omega) (by omega)))))

theorem throughEight (hp : ∀ x ∈ L, 0 < x) (h2 : 2 ≤ L.length) (hk : L.length ≤ 8)
    (hit : attainable L) : Mirror L := by
  apply Classical.byContradiction
  intro no
  obtain ⟨d,hm,hmin⟩ := exists_min L (by intro e; subst L; simp at h2)
  have cnt := List.count_pos_iff.mpr hm
  have m : 2 ≤ L.count d := by
    by_cases h : L.count d = 1
    · exact False.elim (no (pair_mirrored hp (unique_pair hp hm hmin h h2)))
    · omega
  obtain ⟨A,B,pa,pb,hi⟩ := hit
  have la := pa.length_eq
  have lb := pb.length_eq
  have ax := amin pa pb hi hp hmin no (by omega)
  have bx := bmin pa pb hi hp hmin no (by omega)
  obtain ⟨i,j,ij,u,v⟩ := two_indices (A:=A) (v:=d) (by rw [pa.count_eq];exact m)
  obtain ⟨a,b,ab,s,t⟩ := two_indices (A:=B) (v:=d) (by rw [pb.count_eq];exact m)
  have ai := ax i u
  have aj := ax j v
  have ba := bx a s
  have bb := bx b t
  have je : j = 4 := by omega
  subst j
  obtain ⟨h4,_⟩ := List.getElem?_eq_some_iff.mp v
  have c1 := oneInFour (by omega : i < 4) u (fun z hz h => by have := ax z h;omega)
  have c2 := oneInFour (by omega : a < 4) s (fun z hz h => by have := bx z h;omega)
  have g := hi 4 (by decide) h4
  rw [take_succ_sum v] at g
  apply no
  apply fromPrefix pa pb hi hp hmin 4 (by decide) h4 (by omega)
  exact centerFit hp hmin no (fits_sub pa (List.take_sublist 4 A))
    (fits_sub pb (List.take_sublist 4 B)) (by rw [List.length_take];omega)
    (by rw [List.length_take];omega) m c1 c2 g.1 (by omega)

theorem iffEight (hp : ∀ x ∈ L, 0 < x) (h2 : 2 ≤ L.length) (hk : L.length ≤ 8) :
    attainable L ↔ Mirror L :=
  ⟨throughEight hp h2 hk, toInterlacing⟩

#print axioms throughEight
#print axioms iffEight
end Nine
