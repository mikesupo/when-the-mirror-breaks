import NoMirror

/- S.A.I.L. · Michael S. Moniz · Preprint v1.0 · 16 December 2026
   Exact least length for an interlacing that admits no mirrored witness. -/
namespace Nine
open PrefixArithmetic NearTie

def Lane (g : Int) : List Int → List Int → Prop
  | [], [] => g = 0
  | p::ps, q::qs => g < p ∧ (ps ≠ [] → 0 < g+q-p) ∧ Lane (g+q-p) ps qs
  | _, _ => False

theorem laneBounds : ∀ (A B : List Int) (g : Int), Lane g A B →
    ∀ j, j < A.length → (j ≠ 0 ∨ 0 < g) →
    (A.take j).sum < g + (B.take j).sum ∧
      g + (B.take j).sum < (A.take (j+1)).sum
  | [], _, _, _, j, hj, _ => by simp at hj
  | _::_, [], _, h, _, _, _ => False.elim h
  | p::ps, q::qs, g, h, j, hj, he => by
    obtain ⟨a,b,c⟩ := h
    cases j with
    | zero => simp only [List.take_zero,List.take_succ_cons,List.sum_cons,List.sum_nil];omega
    | succ j =>
      have t : j < ps.length := by simpa using hj
      have e := laneBounds ps qs (g+q-p) c j t
        (Or.inr (b (List.ne_nil_of_length_pos (by omega))))
      simp only [List.take_succ_cons,List.sum_cons]
      omega

def left (n : Nat) : List Int :=
  [14,19,14,14] ++ (List.replicate (n+1) 2 ++ [2,24,12,29])
def right (n : Nat) : List Int :=
  [29,12,19,2] ++ (List.replicate (n+1) 2 ++ [14,14,24,14])

theorem middle (n : Nat) : Lane 1
    (List.replicate n 2 ++ [2,24,12,29])
    (List.replicate n 2 ++ [14,14,24,14]) := by
  induction n with
  | zero => simp [Lane]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,List.cons_append,Lane]
    exact ⟨by decide,fun _ => by decide,ih⟩

theorem shuffle (U V : List Int) (n : Nat)
    (p : (U ++ V).Perm (core ++ [2])) :
    (U ++ (List.replicate (n+1) 2 ++ V)).Perm (walls n) := by
  apply List.perm_iff_count.mpr
  intro y
  have h := p.count_eq y
  simp only [List.count_append,List.count_cons,List.count_nil] at h
  simp only [walls,List.count_append,List.count_replicate]
  split <;> rename_i he
  · simp only [he,if_true] at h
    omega
  · simp [he] at h
    omega

theorem works (n : Nat) : attainable (walls n) := by
  have p : (left n).Perm (walls n) := shuffle [14,19,14,14] [2,24,12,29] n (by decide)
  have q : (right n).Perm (walls n) := shuffle [29,12,19,2] [14,14,24,14] n (by decide)
  have z : Lane 0 (left n) (right n) := by
    exact ⟨by decide,fun _ => by decide,by decide,fun _ => by decide,
      by decide,fun _ => by decide,by decide,fun _ => by decide,middle (n+1)⟩
  refine ⟨_,_,p,q,?_⟩
  intro j hj hk
  simpa using laneBounds _ _ 0 z j hk (Or.inl (by omega))

theorem family (n : Nat) :
    (walls n).length = 9+n ∧ (∀ x ∈ walls n, 2 ≤ x ∧ x ≤ 29) ∧
      attainable (walls n) ∧ ¬ Mirror (walls n) := by
  refine ⟨?_,?_, works n, noMirror n⟩
  · simp [walls,core];omega
  · intro x h
    simp [walls,core] at h
    omega

theorem exactBoundary (k : Nat) (hk : 2 ≤ k) :
    (∃ L : List Int, L.length = k ∧ (∀ x ∈ L, 0 < x) ∧ attainable L ∧ ¬ Mirror L)
    ↔ 9 ≤ k := by
  constructor
  · rintro ⟨L,hl,hp,h,no⟩
    by_cases t : 9 ≤ k
    · exact t
    · exact False.elim (no (throughEight hp (by omega) (by omega) h))
  · intro h9
    obtain ⟨hl,hp,h,no⟩ := family (k-9)
    exact ⟨walls (k-9),by omega,fun x hx => by have := hp x hx;omega,h,no⟩

#print axioms works
#print axioms family
#print axioms exactBoundary
end Nine
