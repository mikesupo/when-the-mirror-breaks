import Interlacing

/-
S.A.I.L. · Michael S. Moniz · 14 December 2026
Common-middle construction supplied by Neon, adapted and compiled by ChatGPT.
The proof fixes the induction argument order and normalizes append associativity.
The theorem is sufficient. It states no converse.
-/

namespace PrefixArithmetic

/-- Generalized middle increment: if every wall in Z exceeds g,
    playing Z identically on both sides stays strictly below every ceiling. -/
private theorem incrementGen (g : Int) (Z : List Int) (hz : ∀ z ∈ Z, g < z)
    (j : Nat) (hj : j < Z.length) : g + (Z.take j).sum < (Z.take (j + 1)).sum := by
  induction Z generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simpa using hz x (by simp)
    | succ j =>
      have hh := ih (fun y hy => hz y (List.mem_cons_of_mem _ hy)) j (by simpa using hj)
      rw [List.take_succ_cons, List.take_succ_cons, List.sum_cons, List.sum_cons]
      omega

/-- Any multiset Z with all walls strictly larger than g > 0 realizes gap g. -/
theorem commonMiddleGen (g : Int) (hg : 0 < g) (Z : List Int) (hz : ∀ z ∈ Z, g < z) :
    realize g Z := by
  refine ⟨Z, Z, List.Perm.refl _, List.Perm.refl _, rfl, rfl, ?_⟩
  intro j hj
  exact ⟨Or.inr (by omega), incrementGen g Z hz j hj⟩

/-- Inductive predicate for a valid interlacing prefix pair (P, Q) starting at gap g.
    Ends with final gap g_r = g + Q.sum - P.sum > 0. -/
def validPrefix (g : Int) : List Int → List Int → Prop
  | [], [] => 0 < g
  | p :: ps, q :: qs => g < p ∧ 0 < g + q - p ∧ validPrefix (g + q - p) ps qs
  | _, _ => False

/-- Inductive bypass engine: wraps (P, Q) around any common middle Z whose walls
    all exceed the terminal gap g + Q.sum - P.sum. -/
theorem bypassWrap (g : Int) (P Q Z : List Int)
    (hpq : validPrefix g P Q)
    (hz : ∀ z ∈ Z, g + Q.sum - P.sum < z) :
    realize g (P ++ Q ++ Z) := by
  induction P generalizing Q g with
  | nil =>
    cases Q with
    | nil =>
      simp only [List.nil_append, List.sum_nil] at hz ⊢
      exact commonMiddleGen g hpq Z (fun z h => by have := hz z h; omega)
    | cons _ _ => exact False.elim hpq
  | cons p ps ih =>
    cases Q with
    | nil => exact False.elim hpq
    | cons q qs =>
      obtain ⟨hgp, hpos, hrest⟩ := hpq
      have hz' : ∀ z ∈ Z, (g + q - p) + qs.sum - ps.sum < z := by
        intro z h
        have := hz z h
        simp only [List.sum_cons] at this
        omega
      have sub : realize (g + q - p) (ps ++ qs ++ Z) := ih (g + q - p) qs hrest hz'
      have hw : realize g (p :: q :: (ps ++ qs ++ Z)) := wrap g p q _ hpos hgp sub
      refine realizePerm ?_ hw
      simp only [List.cons_append, List.append_assoc]
      exact List.Perm.cons p (List.perm_middle.symm)

/-- Universal Z-Bypass Theorem: if L splits into P ++ Q ++ Z where (P, Q) interlaces
    from gap 0 to a positive terminal gap strictly below every wall in Z, then L is
    automatically attainable regardless of what gates or items sit in Z. -/
theorem universalZBypass (L P Q Z : List Int)
    (hperm : (P ++ Q ++ Z).Perm L)
    (hpq : validPrefix 0 P Q)
    (hz : ∀ z ∈ Z, Q.sum - P.sum < z) :
    attainable L := by
  have hreal : realize 0 L :=
    realizePerm hperm (bypassWrap 0 P Q Z hpq (fun z h => by have := hz z h; omega))
  obtain ⟨A, B, pa, pb, _, _, hs⟩ := hreal
  refine ⟨A, B, pa, pb, ?_⟩
  intro j hj hk
  have h1 := hs j hk
  omega

#print axioms commonMiddleGen
#print axioms bypassWrap
#print axioms universalZBypass

end PrefixArithmetic
