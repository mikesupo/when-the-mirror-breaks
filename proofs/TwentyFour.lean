import SevenLonger
/- S.A.I.L. · Michael S. Moniz · Preprint v1.0
   Claude (Anthropic) supplied the list and nine-wall witness.
   Astra (ChatGPT) extended it and checked interlacing and absence of a
   mirror. The stronger four-mismatch count is a separate hand argument. -/
namespace Nine
open PrefixArithmetic NearTie
def core24 : List Int := [7,9,9,14,14,19,24]
def walls24 (n : Nat) := core24 ++ List.replicate (n+2) (2 : Int)
theorem safe24 : safe 7 0 core24 = true ∧ safe 7 2 core24 = true := by
  set_option maxRecDepth 20000 in
    decide +kernel

theorem countSmall24 {W : List Int} (h : FitsLarge W core24) (w : Walk 0 W) :
    W.count 2 ≤ 1 := by
  cases W with
  | nil => simp
  | cons x t =>
    have hx : 0 < x := w.1
    have u : Walk x t := by simpa using w.2
    by_cases ex : x = 2
    · subst x
      have hh : FitsLarge t core24 := fun y e => Nat.le_trans List.count_le_count_cons (h y e)
      have := neverTwo 7 2 core24 t safe24.2 (by decide) hh u
      simp [this]
    · have hmem : x ∈ core24 := List.count_pos_iff.mp (by have := h x ex;simp at this;omega)
      have b := safe24.1
      rw [safe] at b
      simp only [Bool.and_eq_true, List.all_eq_true] at b
      have e := b.2 x hmem
      simp [show ¬ x ≤ 0 by omega] at e
      have ht := neverTwo 6 x (core24.erase x) t e hx (eraseLarge h) u
      simp [List.count_cons,ex,ht]

theorem noOne24 (n : Nat) : ¬ One (walls24 n) := by
  rintro ⟨W,p,w⟩
  have h : FitsLarge W core24 := by
    intro x e
    rw [p.count_eq,walls24,List.count_append,List.count_replicate]
    simp [Ne.symm e]
  have c := countSmall24 h w
  rw [p.count_eq,walls24,List.count_append,List.count_replicate] at c
  simp at c
  omega

theorem noMirror24 (n : Nat) : ¬ Mirror (walls24 n) :=
  fun h => noOne24 n (toOne h)

def left24 (n : Nat) : List Int :=
  [9,9,14,14] ++ (List.replicate (n+1) 2 ++ [2,19,7,24])
def right24 (n : Nat) : List Int :=
  [14,7,24,2] ++ (List.replicate (n+1) 2 ++ [9,14,9,19])

theorem middle24 (n : Nat) : Lane 1
    (List.replicate n 2 ++ [2,19,7,24])
    (List.replicate n 2 ++ [9,14,9,19]) := by
  induction n with
  | zero => simp [Lane]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,List.cons_append,Lane]
    exact ⟨by decide,fun _ => by decide,ih⟩

theorem shuffle24 (U V : List Int) (n : Nat)
    (p : (U ++ V).Perm (core24 ++ [2])) :
    (U ++ (List.replicate (n+1) 2 ++ V)).Perm (walls24 n) := by
  apply List.perm_iff_count.mpr
  intro y
  have h := p.count_eq y
  simp only [List.count_append,List.count_cons,List.count_nil] at h
  simp only [walls24,List.count_append,List.count_replicate]
  split <;> rename_i he
  · simp only [he,if_true] at h
    omega
  · simp [he] at h
    omega

theorem works24 (n : Nat) : attainable (walls24 n) := by
  have p : (left24 n).Perm (walls24 n) := shuffle24 [9,9,14,14] [2,19,7,24] n (by decide)
  have q : (right24 n).Perm (walls24 n) := shuffle24 [14,7,24,2] [9,14,9,19] n (by decide)
  have z : Lane 0 (left24 n) (right24 n) := by
    exact ⟨by decide,fun _ => by decide,by decide,fun _ => by decide,
      by decide,fun _ => by decide,by decide,fun _ => by decide,middle24 (n+1)⟩
  refine ⟨_,_,p,q,?_⟩
  intro j hj hk
  simpa using laneBounds _ _ 0 z j hk (Or.inl (by omega))

theorem family24 (n : Nat) :
    (walls24 n).length = 9+n ∧ (∀ x ∈ walls24 n, 2 ≤ x ∧ x ≤ 24) ∧
      attainable (walls24 n) ∧ ¬ Mirror (walls24 n) := by
  refine ⟨?_,?_, works24 n, noMirror24 n⟩
  · simp [walls24,core24];omega
  · intro x h
    simp [walls24,core24] at h
    omega

end Nine
