import MirrorBound

/- S.A.I.L. · Michael S. Moniz · Preprint v1.0 · 16 December 2026
   The original mirror condition is equivalent to playing one copy
   with every residual strictly positive, including the last. -/
namespace Nine
open PrefixArithmetic NearTie

def Walk (r : Int) : List Int → Prop
  | [] => 0 < r
  | x::xs => r < x ∧ Walk (x-r) xs

def One (L : List Int) : Prop := ∃ W : List Int, W.Perm L ∧ Walk 0 W

theorem finishZ (Z : List Int) (r : Int) (hr : 0 < r) (hz : ∀ z ∈ Z, r < z) :
    ∃ W : List Int, W.Perm Z ∧ Walk r W := by
  by_cases h : Z = []
  · subst Z
    exact ⟨[],List.Perm.refl _,hr⟩
  obtain ⟨m,u,b⟩ := exists_min Z h
  have l := List.length_erase_of_mem u
  have lt := List.length_pos_of_mem u
  have p := hz m u
  obtain ⟨T,pt,wt⟩ := finishZ (Z.erase m) (m-r) (by omega)
    (fun z w => by have := b z (List.erase_sublist.subset w);omega)
  exact ⟨m::T,(pt.cons m).trans (List.perm_cons_erase u).symm,p,wt⟩
termination_by Z.length
decreasing_by omega

theorem joinHead : ∀ (P Q Z : List Int) (r : Int), validPrefix r P Q →
    (∀ z ∈ Z, r+Q.sum-P.sum < z) →
    ∃ W : List Int, W.Perm (P++Q++Z) ∧ Walk r W
  | [], [], Z, r, hv, hz => by
    simp only [List.nil_append]
    exact finishZ Z r hv (by simpa using hz)
  | [], _::_, _, _, hv, _ => False.elim hv
  | _::_, [], _, _, hv, _ => False.elim hv
  | p::ps, q::qs, Z, r, hv, hz => by
    obtain ⟨a,b,c⟩ := hv
    obtain ⟨T,pt,wt⟩ := joinHead ps qs Z (r+q-p) c
      (fun z h => by have := hz z h;simp only [List.sum_cons] at this;omega)
    refine ⟨p::q::T,?_,a,by omega,?_⟩
    · simp only [List.cons_append,List.append_assoc] at pt ⊢
      exact ((pt.cons q).cons p).trans (List.Perm.cons p List.perm_middle.symm)
    · rw [show q-(p-r)=r+q-p by omega]
      exact wt

theorem toOne {L : List Int} (h : Mirror L) : One L := by
  obtain ⟨P,Q,Z,perm,hv,hz⟩ := h
  obtain ⟨W,p,w⟩ := joinHead P Q Z 0 hv (by simpa using hz)
  exact ⟨W,p.trans perm,w⟩

theorem splitWalk : ∀ (W : List Int) (r : Int), (2 ≤ W.length ∨ 0 < r) →
    Walk r W → ∃ P Q Z : List Int, (P++Q++Z).Perm W ∧ validPrefix r P Q ∧
      ∀ z ∈ Z, r + Q.sum - P.sum < z
  | [], r, _, h => ⟨[],[],[],List.Perm.refl _,h,by simp⟩
  | [x], r, e, h => by
    have p : 0 < r := by simpa using e
    refine ⟨[],[],[x],List.Perm.refl _,p,?_⟩
    simpa using (show r < x from h.1)
  | p::q::T, r, _, h => by
    obtain ⟨a,b,c⟩ := h
    have e : 0 < r+q-p := by omega
    rw [show q-(p-r)=r+q-p by omega] at c
    obtain ⟨P,Q,Z,u,v,w⟩ := splitWalk T (r+q-p) (Or.inr e) c
    refine ⟨p::P,q::Q,Z,?_,⟨a,e,v⟩,?_⟩
    · simp only [List.cons_append,List.append_assoc] at u ⊢
      exact (List.Perm.cons p List.perm_middle).trans ((u.cons q).cons p)
    · intro z hz
      have := w z hz
      simp only [List.sum_cons]
      omega

theorem oneIff {L : List Int} (h2 : 2 ≤ L.length) : One L ↔ Mirror L := by
  refine ⟨?_,toOne⟩
  rintro ⟨W,p,w⟩
  obtain ⟨P,Q,Z,u,v,z⟩ := splitWalk W 0 (Or.inl (by rw [p.length_eq];exact h2)) w
  exact ⟨P,Q,Z,u.trans p,v,by simpa using z⟩

#print axioms oneIff
end Nine
