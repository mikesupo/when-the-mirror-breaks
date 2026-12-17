import OneCopy

/- S.A.I.L. · Michael S. Moniz · Preprint v1.0 · 16 December 2026
   Seven fixed walls, and two or more copies of 2. -/
namespace Nine
open PrefixArithmetic NearTie

def core : List Int := [12,14,14,14,19,24,29]
def walls (n : Nat) := core ++ List.replicate (n+2) (2 : Int)

/-- All positive paths using at most this inventory avoid residual 1.
    Fuel bounds only this finite check of the seven nonminimum entries. -/
def safe : Nat → Int → List Int → Bool
  | 0, r, L => decide (r ≠ 1) && L.isEmpty
  | n+1, r, L => decide (r ≠ 1) &&
      L.all (fun x => decide (x ≤ r) || safe n (x-r) (L.erase x))

theorem safeCore : safe 7 0 core = true ∧ safe 7 2 core = true := by
  set_option maxRecDepth 20000 in
    decide +kernel

def FitsLarge (W L : List Int) : Prop := ∀ y, y ≠ 2 → W.count y ≤ L.count y

theorem eraseLarge {x : Int} {T L : List Int} (h : FitsLarge (x::T) L) :
    FitsLarge T (L.erase x) := by
  intro y hy
  have p := h y hy
  by_cases e : y = x
  · subst y
    rw [List.count_erase_self]
    simp at p
    omega
  · rw [List.count_erase_of_ne e]
    exact Nat.le_trans List.count_le_count_cons p

theorem neverTwo : ∀ (n : Nat) (r : Int) (L W : List Int), safe n r L = true →
    0 < r → FitsLarge W L → Walk r W → W.count 2 = 0 := by
  intro n
  induction n with
  | zero =>
    intro r L W hs hr h w
    simp [safe] at hs
    obtain ⟨nr,e⟩ := hs
    cases W with
    | nil => simp
    | cons x t =>
      have hx : r < x := w.1
      have := h x (by omega)
      simp [e] at this
  | succ n ih =>
    intro r L W hs hr h w
    simp only [safe,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
    cases W with
    | nil => simp
    | cons x t =>
      have hx : r < x := w.1
      have ne : x ≠ 2 := by omega
      have hmem : x ∈ L := List.count_pos_iff.mp (by have := h x ne;simp at this;omega)
      have b := hs.2 x hmem
      simp [show ¬ x ≤ r by omega] at b
      have ht := ih (x-r) (L.erase x) t b (by omega) (eraseLarge h) w.2
      simp [List.count_cons,ne,ht]

theorem countSmall {W : List Int} (h : FitsLarge W core) (w : Walk 0 W) :
    W.count 2 ≤ 1 := by
  cases W with
  | nil => simp
  | cons x t =>
    have hx : 0 < x := w.1
    have u : Walk x t := by simpa using w.2
    by_cases ex : x = 2
    · subst x
      have hh : FitsLarge t core := fun y e => Nat.le_trans List.count_le_count_cons (h y e)
      have := neverTwo 7 2 core t safeCore.2 (by decide) hh u
      simp [this]
    · have hmem : x ∈ core := List.count_pos_iff.mp (by have := h x ex;simp at this;omega)
      have b := safeCore.1
      rw [safe] at b
      simp only [Bool.and_eq_true, List.all_eq_true] at b
      have e := b.2 x hmem
      simp [show ¬ x ≤ 0 by omega] at e
      have ht := neverTwo 6 x (core.erase x) t e hx (eraseLarge h) u
      simp [List.count_cons,ex,ht]

theorem noOne (n : Nat) : ¬ One (walls n) := by
  rintro ⟨W,p,w⟩
  have h : FitsLarge W core := by
    intro x e
    rw [p.count_eq,walls,List.count_append,List.count_replicate]
    simp [Ne.symm e]
  have c := countSmall h w
  rw [p.count_eq,walls,List.count_append,List.count_replicate] at c
  simp at c
  omega

theorem noMirror (n : Nat) : ¬ Mirror (walls n) :=
  fun h => noOne n (toOne h)

#print axioms safeCore
#print axioms noOne
#print axioms noMirror
end Nine
