/-
S.A.I.L. | Michael S. Moniz | Fixed lengths, C1 revision | 14 December 2026
Formalization by ChatGPT. Lean 4.19.0 with Std only.
The final theorem starts from permutations of the actual encoded length list.
No prefix masks, unit gap, coefficient restrictions or residual inequalities
are supplied by the caller. The real-valued reversal criterion and bit costs
are treated in the companion paper.
-/
import Std

namespace PrefixArithmetic



def Pair113 (u v : Nat) : Prop :=
  (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨ (u = 3 ∧ v = 4)

theorem obstruction113 {a b c d : Nat}
    (ha : Pair113 a c) (hb : Pair113 b d) :
    ¬(a < b ∧ b < c ∧ c < d) := by
  unfold Pair113 at *
  omega

def Triple1114 (u v w : Nat) : Prop :=
  (u = 1 ∧ v = 2 ∧ w = 3) ∨ (u = 1 ∧ v = 2 ∧ w = 6) ∨
  (u = 1 ∧ v = 5 ∧ w = 6) ∨ (u = 4 ∧ v = 5 ∧ w = 6)

theorem obstruction1114 {a b c d e f : Nat}
    (hb : Triple1114 b d f) (ha : 0 < a) :
    ¬(a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f) := by
  unfold Triple1114 at *
  omega

theorem splitTwo (x y : Int) (h₁ : x < y) (h₂ : y < x + 2) :
    y - x = 1 := by omega

/-- v is the quotient contribution of all multiples of ten.
    d is the net number of 2s, e the coefficient of the special length. -/
theorem residue (v d e : Int) (hd : -2 ≤ d ∧ d ≤ 2) (he : -1 ≤ e ∧ e ≤ 1)
    (h : 10*v + 2*d - e = 1) : v = 0 ∧ (e = -1 ∨ e = 1) := by
  omega

theorem noCarry (n q r : Int) (hn : 0 < n)
    (hr : -n < r ∧ r < n) (h : n*q + r = 0) : q = 0 ∧ r = 0 := by
  have hn' : 0 ≤ n := by omega
  by_cases hz : q = 0
  · subst q
    simp at h
    exact ⟨rfl, h⟩
  by_cases hpos : 1 ≤ q
  · have hh := Int.mul_le_mul_of_nonneg_left hpos hn'
    rw [Int.mul_one] at hh
    omega
  · have hneg : q ≤ -1 := by omega
    have hh := Int.mul_le_mul_of_nonneg_left hneg hn'
    rw [Int.mul_neg_one] at hh
    omega

structure Digit where
  x : Int
  a : Int
  b : Int

def valid : List Digit → Prop
  | [] => True
  | d :: ds => (-1 ≤ d.a ∧ d.a ≤ 1) ∧ (-1 ≤ d.b ∧ d.b ≤ 1) ∧ valid ds

def tagError : List Digit → Int
  | [] => 0
  | d :: ds => (d.a + d.b - 1) + 4 * tagError ds

def payload : List Digit → Int
  | [] => 0
  | d :: ds => d.b * d.x + payload ds

/-- The ordinary choice of taking or skipping each input, with its requested sum. -/
def subsetTotal : List Int → Int → Prop
  | [], t => t = 0
  | x :: xs, t => subsetTotal xs t ∨ subsetTotal xs (t-x)

/-- A zero base-4 tag error forces exactly one selection in every pair. -/
theorem tagChoice (ds : List Digit) (ok : valid ds) (h : tagError ds = 0) :
    (∀ d ∈ ds, (d.a = 1 ∧ d.b = 0) ∨ (d.a = 0 ∧ d.b = 1)) ∧
    subsetTotal (ds.map Digit.x) (payload ds) := by
  induction ds with
  | nil => simp [subsetTotal, payload]
  | cons d ds ih =>
    change ( -1 ≤ d.a ∧ d.a ≤ 1) ∧ (-1 ≤ d.b ∧ d.b ≤ 1) ∧ valid ds at ok
    change d.a + d.b - 1 + 4 * tagError ds = 0 at h
    have hd : (d.a = 1 ∧ d.b = 0) ∨ (d.a = 0 ∧ d.b = 1) := by omega
    have ht : tagError ds = 0 := by omega
    obtain ⟨all, sub⟩ := ih ok.2.2 ht
    constructor
    · intro e he
      rcases List.mem_cons.mp he with he | he
      · subst e
        exact hd
      · exact all e he
    · rw [List.map_cons, subsetTotal, payload]
      rcases hd with h0 | h1
      · left
        simpa [h0.2] using sub
      · right
        rw [h1.2, Int.one_mul, show d.x + payload ds - d.x = payload ds from by omega]
        exact sub

/-- After orienting the special coefficient to -1, the normalized residual is
    H*q + (C*tagError + payload - target). H = W/10.
    The statement takes the two explicit residual bounds as hypotheses. -/
theorem decode (ds : List Digit) (H C q target : Int) (ok : valid ds)
    (hp : 0 < H) (hc : 0 < C)
    (outer : -H < C * tagError ds + (payload ds - target) ∧
              C * tagError ds + (payload ds - target) < H)
    (inner : -C < payload ds - target ∧ payload ds - target < C)
    (h : H*q + (C * tagError ds + (payload ds - target)) = 0) :
    subsetTotal (ds.map Digit.x) target := by
  have hz := (noCarry H q _ hp outer h).2
  obtain ⟨ht, hv⟩ := noCarry C (tagError ds) _ hc inner hz
  rw [← (show payload ds = target from by omega)]
  exact (tagChoice ds ok ht).2

#print axioms obstruction113
#print axioms obstruction1114
#print axioms splitTwo
#print axioms residue
#print axioms noCarry
#print axioms tagChoice
#print axioms decode


/-- The jth pair of proper prefixes is ordered A then B.
    For j = k-1 the next A prefix is the total. -/
def interlaces (A B : List Int) : Prop :=
  ∀ j : Nat, 0 < j → j < A.length →
    (A.take j).sum < (B.take j).sum ∧ (B.take j).sum < (A.take (j+1)).sum

def attainable (L : List Int) : Prop :=
  ∃ A B : List Int, A.Perm L ∧ B.Perm L ∧ interlaces A B

def adjacentTotals (L : List Int) : Prop :=
  ∃ x y : Int, subsetTotal L x ∧ subsetTotal L y ∧ y-x = 1

theorem prefixMember (A : List Int) (j : Nat) : subsetTotal A (A.take j).sum := by
  induction A generalizing j with
  | nil => simp [subsetTotal]
  | cons x xs ih =>
    cases j with
    | zero => exact Or.inl (ih 0)
    | succ j =>
      right
      rw [List.take_succ_cons, List.sum_cons, show x+(xs.take j).sum-x=(xs.take j).sum by omega]
      exact ih j

theorem transport {A B : List Int} (h : A.Perm B) (t : Int) :
    subsetTotal A t → subsetTotal B t := by
  induction h generalizing t with
  | nil => exact id
  | cons x _ ih =>
    intro h
    exact Or.imp (ih t) (ih (t-x)) h
  | swap x y zs =>
    simp only [subsetTotal]
    rw [show t-y-x=t-x-y by omega]
    intro h
    rcases h with (h|h)|(h|h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  | trans _ _ ih1 ih2 => exact fun h => ih2 _ (ih1 _ h)

private theorem sumCat (xs ys : List Int) : (xs++ys).sum = xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.cons_append, List.sum_cons, List.sum_cons, ih]; omega

theorem unitSplit (rest : List Int) (h : attainable (2::2::rest)) :
    adjacentTotals (2::2::rest) := by
  obtain ⟨A,B,hA,hB,hi⟩ := h
  have hc : 2 ≤ A.count 2 := by
    rw [hA.count_eq]
    simp [List.count_cons]
  cases A with
  | nil => simp at hc
  | cons x xs =>
    have hm : (2:Int) ∈ xs := by
      apply List.count_pos_iff.mp
      rw [List.count_cons] at hc
      split at hc <;> omega
    obtain ⟨ys,zs,rfl⟩ := List.mem_iff_append.mp hm
    let j := ys.length+1
    have hj : j < (x::(ys++2::zs)).length := by simp [j]
    obtain ⟨l,r⟩ := hi j (by unfold j; omega) hj
    have hs : ((x::(ys++2::zs)).take (j+1)).sum =
        ((x::(ys++2::zs)).take j).sum + 2 := by
      unfold j
      rw [List.take_succ_cons, List.take_succ_cons, List.take_append, List.take_left,
          List.sum_cons, List.sum_cons, sumCat]
      simp [Int.add_assoc]
    rw [hs] at r
    exact ⟨_,_,transport hA _ (prefixMember _ j),transport hB _ (prefixMember _ j),
      splitTwo _ _ l r⟩

def scale (xs : List Int) (t : Int) : Int := 1+t+xs.sum
def tags (C : Int) : List Int → Int
  | [] => 0
  | _::xs => C + tags (4*C) xs
def pairs (H C : Int) : List Int → List Int
  | [] => []
  | x::xs => (10*H+10*C) :: (10*H+10*(C+x)) :: pairs H (4*C) xs

def pads (n : Nat) (H : Int) (ys : List Int) :=
  List.replicate n (10*H) ++ ys

def encode (xs : List Int) (t : Int) : List Int :=
  let C := scale xs t
  let H := C*4^xs.length
  let U := t+tags C xs
  2 :: 2 :: (10*H + 10*U - 1) :: pads (xs.length-1) H (pairs H C xs)

theorem signedHead (w a b : Int) (ys : List Int)
    (ha : subsetTotal (w::ys) a) (hb : subsetTotal (w::ys) b) :
    ∃ (c i j : Int), (-1 ≤ c ∧ c ≤ 1) ∧ subsetTotal ys i ∧ subsetTotal ys j ∧
      b-a = c*w+(j-i) := by
  rcases ha with h|h <;> rcases hb with g|g
  · exact ⟨0, a,b,by decide,h,g,by simp⟩
  · exact ⟨1, a,b-w,by decide,h,g,by rw [Int.one_mul]; omega⟩
  · exact ⟨-1,a-w,b,by decide,h,g,by rw [Int.neg_one_mul]; omega⟩
  · exact ⟨0,a-w,b-w,by decide,h,g,by rw [Int.zero_mul]; omega⟩

def packed (xs : List Int) (H C delta : Int) : Prop :=
  ∃ (ds : List Digit) (q : Int), ds.map Digit.x = xs ∧ valid ds ∧
    delta = 10*(H*q + (C*tagError ds + payload ds + tags C xs))

theorem pairDifference (xs : List Int) (H C a b : Int)
    (ha : subsetTotal (pairs H C xs) a) (hb : subsetTotal (pairs H C xs) b) :
    packed xs H C (b-a) := by
  induction xs generalizing C a b with
  | nil =>
    simp only [pairs,subsetTotal] at ha hb
    exact ⟨[],0,rfl,True.intro, by simp [ha,hb,tagError,payload,tags]⟩
  | cons x xs ih =>
    rw [pairs] at ha hb
    obtain ⟨u,a₁,b₁,hu,h₁,h₂,eq₁⟩ := signedHead _ _ _ _ ha hb
    obtain ⟨v,a₂,b₂,hv,h₃,h₄,eq₂⟩ := signedHead _ _ _ _ h₁ h₂
    obtain ⟨ds,q,eqx,ok,eq⟩ := ih _ _ _ h₃ h₄
    refine ⟨⟨x,u,v⟩::ds,q+u+v,by simp [eqx],⟨hu,hv,ok⟩,?_⟩
    simp only [tagError,payload,tags,Int.mul_add,Int.mul_sub,Int.mul_one,Int.mul_assoc]
    rw [Int.mul_left_comm C 4, Int.mul_comm C u, Int.mul_comm C v,
        Int.mul_comm H u, Int.mul_comm H v]
    rw [Int.mul_add u, Int.mul_left_comm u 10, Int.mul_left_comm u 10] at eq₁
    rw [Int.mul_add v, Int.mul_left_comm v 10, Int.mul_left_comm v 10, Int.mul_add v] at eq₂
    rw [Int.mul_assoc 4 C] at eq
    omega

theorem bigDifference (xs : List Int) (n : Nat) (H C a b : Int)
    (ha : subsetTotal (pads n H (pairs H C xs)) a)
    (hb : subsetTotal (pads n H (pairs H C xs)) b) :
    packed xs H C (b-a) := by
  induction n generalizing a b with
  | zero => exact pairDifference xs H C a b ha hb
  | succ n ih =>
    simp only [pads,List.replicate_succ,List.cons_append] at ha hb
    obtain ⟨d,i,j,_,hi,hj,eq⟩ := signedHead _ _ _ _ ha hb
    obtain ⟨ds,q,hx,ok,h⟩ := ih _ _ hi hj
    refine ⟨ds,q+d,hx,ok,?_⟩
    rw [Int.mul_add H q, Int.mul_comm H d]
    rw [Int.mul_left_comm d 10] at eq
    omega

theorem nonnegSum (xs : List Int) (hx : ∀ x ∈ xs, 0 < x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hp := hx x (by simp)
    have ht := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    rw [List.sum_cons]
    omega

theorem payloadBound (ds : List Digit) (ok : valid ds)
    (hx : ∀ x ∈ ds.map Digit.x, 0 < x) :
    -(ds.map Digit.x).sum ≤ payload ds ∧ payload ds ≤ (ds.map Digit.x).sum := by
  induction ds with
  | nil => simp [payload]
  | cons d ds ih =>
    rw [valid] at ok
    rw [List.map_cons] at hx
    have hp := hx d.x (by simp)
    have hh := ih ok.2.2 (fun x h => hx x (List.mem_cons_of_mem _ h))
    have hb := ok.2.1
    rw [List.map_cons, List.sum_cons, payload]
    have h : d.b = -1 ∨ d.b = 0 ∨ d.b = 1 := by omega
    rcases h with h|h|h <;> rw [h] <;> simp only [Int.neg_one_mul,Int.zero_mul,Int.one_mul] <;> omega

theorem tagBound (ds : List Digit) (ok : valid ds) :
    -(4:Int)^ds.length < tagError ds ∧ tagError ds < (4:Int)^ds.length := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    rw [valid] at ok
    have h := ih ok.2.2
    rw [List.length_cons, Int.pow_succ, tagError]
    omega

theorem solvePacked (xs : List Int) (C H t delta : Int) (hx : ∀ x ∈ xs, 0 < x)
    (ht : 0 < t) (ec : C = scale xs t) (eh : H = C*4^xs.length)
    (hp : packed xs H C delta) (eq : delta = 10*(H+(t+tags C xs))) :
    subsetTotal xs t := by
  obtain ⟨ds,q,rfl,ok,ed⟩ := hp
  have ha := nonnegSum _ hx
  unfold scale at ec
  have hc : 0 < C := by omega
  have hh : 0 < H := by rw [eh]; exact Int.mul_pos hc (Int.pow_pos (by decide))
  have ep := payloadBound ds ok hx
  have inner : -C < payload ds - t ∧ payload ds - t < C := by omega
  have htgs := tagBound ds ok
  rw [List.length_map] at eh
  have h₁ := Int.mul_le_mul_of_nonneg_left
    (show -(4:Int)^ds.length + 1 ≤ tagError ds by omega) (show 0 ≤ C by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_left
    (show tagError ds ≤ (4:Int)^ds.length - 1 by omega) (show 0 ≤ C by omega)
  rw [Int.mul_add,Int.mul_neg,Int.mul_one] at h₁
  rw [Int.mul_sub,Int.mul_one] at h₂
  apply decode ds H C (q-1) t ok hh hc _ inner
  · rw [Int.mul_sub H,Int.mul_one]
    omega
  · omega

/-- Any two subset totals a unit apart in this constructed list already
    suffice. Their cardinalities are irrelevant. This is a stronger premise
    relaxation than restricting to equal-length prefixes. -/
theorem recover (xs : List Int) (t : Int) (hx : ∀ x ∈ xs, 0 < x) (ht : 0 < t)
    (h : adjacentTotals (encode xs t)) : subsetTotal xs t := by
  let C := scale xs t
  let H := C*4^xs.length
  let U := t + tags C xs
  let Y := 10*H + 10*U - 1
  let rest := pads (xs.length-1) H (pairs H C xs)
  obtain ⟨a,b,ha,hb,unit⟩ := h
  change subsetTotal (2::2::Y::rest) a at ha
  change subsetTotal (2::2::Y::rest) b at hb
  obtain ⟨d₁,i,j,hd₁,hi,hj,e₁⟩ := signedHead _ _ _ _ ha hb
  obtain ⟨d₂,k,l,hd₂,hk,hl,e₂⟩ := signedHead _ _ _ _ hi hj
  obtain ⟨e,p,q,he,hp,hq,e₃⟩ := signedHead _ _ _ _ hk hl
  have hf := bigDifference xs (xs.length-1) H C p q hp hq
  have hm : ∃ r : Int, q-p = 10*r := by
    obtain ⟨ds,r,_,_,eq⟩ := hf
    exact ⟨_,eq⟩
  obtain ⟨r,hr⟩ := hm
  have hres : 10*(r+e*(H+U)) + 2*(d₁+d₂) - e = 1 := by
    unfold Y at e₃
    rw [Int.mul_sub, Int.mul_one, Int.mul_add, Int.mul_left_comm e 10 H, Int.mul_left_comm e 10 U] at e₃
    rw [Int.mul_add e]
    omega
  obtain ⟨hz,hcases⟩ := residue _ _ _ (by omega) he hres
  rcases hcases with hneg|hpos
  · rw [hneg,Int.neg_one_mul] at hz
    apply solvePacked xs C H t (q-p) hx ht rfl rfl hf
    change q-p = 10*(H+U)
    omega
  · rw [hpos,Int.one_mul] at hz
    have hr' := bigDifference xs (xs.length-1) H C q p hq hp
    apply solvePacked xs C H t (p-q) hx ht rfl rfl hr'
    change p-q = 10*(H+U)
    omega

theorem reverseReduction (xs : List Int) (t : Int)
    (hx : ∀ x ∈ xs, 0 < x) (ht : 0 < t)
    (h : attainable (encode xs t)) : subsetTotal xs t :=
  recover xs t hx ht (unitSplit _ h)

#print axioms unitSplit
#print axioms pairDifference
#print axioms bigDifference
#print axioms payloadBound
#print axioms tagBound
#print axioms solvePacked
#print axioms recover
#print axioms reverseReduction

/- Construct interlacing orders for every YES input.
   In a segment we enter and leave with the same gap g. -/
def segment (g : Int) (A B : List Int) : Prop :=
  A.length = B.length ∧ A.sum = B.sum ∧
  ∀ j : Nat, j < A.length →
    (j = 0 ∨ (A.take j).sum < g + (B.take j).sum) ∧
    g + (B.take j).sum < (A.take (j+1)).sum

def realize (g : Int) (L : List Int) : Prop :=
  ∃ A B : List Int, A.Perm L ∧ B.Perm L ∧ segment g A B

theorem realizePerm {g : Int} {L R : List Int} (p : L.Perm R) (h : realize g L) :
    realize g R := by
  obtain ⟨A,B,pa,pb,hs⟩ := h
  exact ⟨A,B,pa.trans p,pb.trans p,hs⟩

private theorem increment (Z : List Int) (hz : ∀ z ∈ Z, 1 < z)
    (j : Nat) (hj : j < Z.length) : 1 + (Z.take j).sum < (Z.take (j+1)).sum := by
  induction Z generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simpa using hz x (by simp)
    | succ j =>
      have hh := ih (fun y hy => hz y (List.mem_cons_of_mem _ hy)) j (by simpa using hj)
      rw [List.take_succ_cons,List.take_succ_cons,List.sum_cons,List.sum_cons]
      omega

theorem commonMiddle (Z : List Int) (hz : ∀ z ∈ Z, 1 < z) : realize 1 Z := by
  refine ⟨Z,Z,List.Perm.refl _,List.Perm.refl _,rfl,rfl,?_⟩
  intro j hj
  exact ⟨Or.inr (by omega), increment Z hz j hj⟩

theorem wrap (g p q : Int) (L : List Int) (lo : 0 < g+q-p) (hi : g < p)
    (h : realize (g+q-p) L) : realize g (p::q::L) := by
  obtain ⟨A,B,pa,pb,hl,hs,hh⟩ := h
  have ra : (A++[q]).Perm (q::L) :=
    (List.perm_append_comm (l₁:=A) (l₂:=[q])).trans (pa.cons q)
  have rb : (B++[p]).Perm (p::L) :=
    (List.perm_append_comm (l₁:=B) (l₂:=[p])).trans (pb.cons p)
  refine ⟨p::(A++[q]),q::(B++[p]),ra.cons p,(rb.cons q).trans (List.Perm.swap p q L),?_,?_,?_⟩
  · simp [hl]
  · simp only [List.sum_cons,sumCat,List.sum_nil]; omega
  · intro j hj
    cases j with
    | zero => simp [hi]
    | succ i =>
      simp only [List.length_cons,List.length_append,List.length_nil] at hj
      rw [List.take_succ_cons, List.take_succ_cons, List.take_succ_cons,
          List.sum_cons, List.sum_cons, List.sum_cons]
      rw [List.take_append_of_le_length (l₁:=A) (l₂:=[q]) (i:=i) (by omega),
          List.take_append_of_le_length (l₁:=B) (l₂:=[p]) (i:=i) (by omega)]
      by_cases hc : i < A.length
      · rw [List.take_append_of_le_length (l₁:=A) (l₂:=[q]) (i:=i+1) (by omega)]
        obtain ⟨ha,hb⟩ := hh i hc
        rcases ha with h0|hpos
        · subst i
          simp only [List.take_zero,List.sum_nil] at *
          omega
        · omega
      · have ea : i = A.length := by omega
        have eb : i = B.length := by omega
        rw [List.take_of_length_le (l:=A) (by omega),
            List.take_of_length_le (l:=B) (by omega),
            List.take_of_length_le (l:=A++[q]) (by simp [ea]),sumCat]
        simp only [List.sum_cons,List.sum_nil]
        omega

/-- Sum of the excesses over the padding length W. -/
def cost (W : Int) : List Int → Int
  | [] => 0
  | x::xs => (x-W)+cost W xs

private theorem costNonneg (W : Int) (Q : List Int) (h : ∀ q ∈ Q, W < q) :
    0 ≤ cost W Q := by
  induction Q with
  | nil => exact Int.le_refl _
  | cons q Q ih =>
    have hq := h q (by simp)
    have hp := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [cost]
    omega

theorem mirror (H W Y : Int) (n : Nat) (Q Z : List Int) (g : Int)
    (hw : 10*H = W) (len : Q.length = n+1) (hq : ∀ q ∈ Q, W < q) (hz : ∀ z ∈ Z, 1 < z)
    (hy : W ≤ Y) (hg : 0 ≤ g) (hl : g + cost W Q < W) (he : g + cost W Q = Y-W+1) :
    realize g (Y :: pads n H (Q ++ Z)) := by
  induction n generalizing Q g with
  | zero =>
    cases Q with
    | nil => simp at len
    | cons q qs =>
      have hnil : qs = [] := by simpa using len
      subst qs
      simp only [cost] at hl he
      have h0 := hq q (by simp)
      have ho : g+q-Y=1 := by omega
      exact wrap g Y q Z (by omega) (by omega) (by rw [ho]; exact commonMiddle Z hz)
  | succ n ih =>
    cases Q with
    | nil => simp at len
    | cons q qs =>
      have hq0 := hq q (by simp)
      have hqs : ∀ x ∈ qs, W < x := fun x hx => hq x (List.mem_cons_of_mem _ hx)
      have hcost := costNonneg W qs hqs
      rw [cost] at hl he
      have sub := ih qs (g+q-W) (by simpa using len) hqs (by omega) (by omega) (by omega)
      have hh := wrap g W q _ (by omega) (by omega) sub
      refine realizePerm ?_ hh
      simp only [pads,List.cons_append,List.replicate_succ,hw]
      apply List.Perm.trans (List.Perm.cons W (List.Perm.swap Y q _))
      apply List.Perm.trans (List.Perm.swap Y W _)
      exact List.Perm.cons Y (List.Perm.cons W List.perm_middle.symm)

private theorem tagsIdentity (xs : List Int) (C : Int) :
    3 * tags C xs = C * 4^xs.length - C := by
  induction xs generalizing C with
  | nil => simp [tags]
  | cons x xs ih =>
    have h := ih (4*C)
    rw [Int.mul_assoc 4 C] at h
    rw [tags,List.length_cons,Int.pow_succ,← Int.mul_assoc C]
    omega

private theorem tagsNonneg (xs : List Int) (C : Int) (hc : 0 < C) :
    0 ≤ tags C xs := by
  induction xs generalizing C with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    rw [tags]
    have ht := ih (4*C) (by omega)
    omega

theorem choosePairs (xs : List Int) (t H C : Int) (hx : ∀ x ∈ xs, 0 < x)
    (hc : 0 < C) (h : subsetTotal xs t) :
    ∃ Q R : List Int, (Q++R).Perm (pairs H C xs) ∧ Q.length = xs.length ∧
      (∀ w ∈ Q, 10*H < w) ∧ (∀ w ∈ R, 10*H < w) ∧
      cost (10*H) Q = 10*(tags C xs + t) := by
  induction xs generalizing C t with
  | nil =>
    rw [subsetTotal] at h
    exact ⟨[],[],List.Perm.refl _,rfl,by simp,by simp,by simp [cost,tags,h]⟩
  | cons x xs ih =>
    have hx₀ := hx x (by simp)
    have hx₁ : ∀ y ∈ xs, 0 < y := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    let p := 10*H + 10*C
    let q := 10*H + 10*(C+x)
    have hp : 10*H < p := by unfold p; omega
    have hq : 10*H < q := by unfold q; omega
    rcases h with no|yes
    · obtain ⟨Q,R,pe,le,hs,hr,eq⟩ := ih t (4*C) hx₁ (by omega) no
      refine ⟨p::Q,q::R,?_,by simp [le],?_,?_,?_⟩
      · exact List.Perm.cons p (List.perm_middle.trans (List.Perm.cons q pe))
      · simp [hp]; exact hs
      · simp [hq]; exact hr
      · rw [cost,eq,tags]
        unfold p
        omega
    · obtain ⟨Q,R,pe,le,hs,hr,eq⟩ := ih (t-x) (4*C) hx₁ (by omega) yes
      refine ⟨q::Q,p::R,?_,by simp [le],?_,?_,?_⟩
      · exact (List.Perm.cons q (List.perm_middle.trans (List.Perm.cons p pe))).trans
          (List.Perm.swap p q _)
      · simp [hq]; exact hs
      · simp [hp]; exact hr
      · rw [cost,eq,tags]
        unfold q
        omega

theorem forwardReduction (xs : List Int) (t : Int)
    (hx : ∀ x ∈ xs, 0 < x) (ht : 0 < t) (h : subsetTotal xs t) :
    attainable (encode xs t) := by
  have ne : 0 < xs.length := by
    cases xs with
    | nil => rw [subsetTotal] at h; omega
    | cons x xs => simp
  let C := scale xs t
  let H := C*4^xs.length
  let U := t + tags C xs
  let Y := 10*H + 10*U - 1
  have hc : t < C := by
    have h0 := nonnegSum xs hx
    unfold C scale
    omega
  have ht0 := tagsNonneg xs C (by omega)
  have hh : 0 < U ∧ U < H := by
    have hid := tagsIdentity xs C
    unfold U H
    omega
  obtain ⟨Q,R,pe,le,hq,hr,eq⟩ := choosePairs xs t H C hx (by omega) h
  have hz : ∀ z ∈ R++[2,2], 1 < z := by
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · have h1 := hr z hz; omega
    · simp at hz; omega
  have pre := mirror H (10*H) Y (xs.length-1) Q (R++[2,2]) 0
    rfl (by omega) hq hz (by unfold Y; omega) (by decide) (by unfold U at hh; omega)
    (by unfold Y U; omega)
  have p : realize 0 (encode xs t) := by
    refine realizePerm ?_ pre
    let ww := List.replicate (xs.length-1) (10*H)
    change (Y :: (ww ++ (Q ++ (R ++ [2,2])))).Perm
      (2::2::Y::(ww ++ pairs H C xs))
    rw [← List.append_assoc Q R,← List.append_assoc ww,← List.cons_append]
    apply List.Perm.trans (List.perm_append_comm (l₂:=[2,2]))
    exact List.Perm.cons 2 (List.Perm.cons 2 (List.Perm.cons Y (pe.append_left ww)))
  obtain ⟨A,B,pa,pb,_,_,hs⟩ := p
  refine ⟨A,B,pa,pb,?_⟩
  intro j hj hk
  have h1 := hs j hk
  omega

theorem reduction (xs : List Int) (t : Int) (hx : ∀ x ∈ xs, 0 < x) (ht : 0 < t) :
    subsetTotal xs t ↔ attainable (encode xs t) :=
  ⟨forwardReduction xs t hx ht, reverseReduction xs t hx ht⟩

theorem adjacentCriterion (xs : List Int) (t : Int)
    (hx : ∀ x ∈ xs, 0 < x) (ht : 0 < t) :
    attainable (encode xs t) ↔ adjacentTotals (encode xs t) :=
  ⟨fun h => unitSplit _ h, fun h => forwardReduction xs t hx ht (recover xs t hx ht h)⟩

#print axioms wrap
#print axioms mirror
#print axioms choosePairs
#print axioms forwardReduction
#print axioms reduction
#print axioms adjacentCriterion

private theorem pairProperties (xs : List Int) (C H : Int) (hc : 0 < C)
    (hx : ∀ x ∈ xs, 0 < x) :
    (pairs H C xs).length = 2*xs.length ∧
    ∀ w ∈ pairs H C xs, 10*H < w ∧ w ≤ 10*H + 10*(tags C xs + xs.sum) := by
  induction xs generalizing C with
  | nil => simp [pairs]
  | cons x xs ih =>
    have h1 := hx x (by simp)
    have h2 : ∀ y ∈ xs, 0 < y := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have h3 := nonnegSum xs h2
    have h4 := tagsNonneg xs (4*C) (by omega)
    obtain ⟨hl,hw⟩ := ih (4*C) (by omega) h2
    rw [pairs]
    constructor
    · simp only [List.length_cons]; omega
    · intro w ho
      rw [tags,List.sum_cons]
      simp only [List.mem_cons] at ho
      rcases ho with h|h|h
      · omega
      · omega
      · have hb := hw w h; omega

/-- The output consists of the two explicit short walls, followed by
    3n lengths between 4 and 20*C*4^n, with both inequalities strict. -/
theorem shape (xs : List Int) (t : Int) (ne : 0 < xs.length)
    (hx : ∀ x ∈ xs, 0 < x) (ht : 0 < t) :
    ∃ rest : List Int, encode xs t = 2::2::rest ∧ rest.length = 3*xs.length ∧
       ∀ w ∈ rest, 4 < w ∧ w < 20*(scale xs t*4^xs.length) := by
  let C := scale xs t
  let H := C*4^xs.length
  let U := t+tags C xs
  have hxs := nonnegSum xs hx
  have hc : 0 < C := by unfold C scale; omega
  have hcc : C = 1+t+xs.sum := rfl
  have hn := tagsNonneg xs C hc
  have hh : H = 3*tags C xs+C := by
    have hi := tagsIdentity xs C
    unfold H
    omega
  obtain ⟨hl,hw⟩ := pairProperties xs C H hc hx
  refine ⟨(10*H+10*U-1)::pads (xs.length-1) H (pairs H C xs),rfl,?_,?_⟩
  · simp only [pads,List.length_cons,List.length_append,List.length_replicate]
    omega
  · intro w ho
    change 4 < w ∧ w < 20*H
    simp only [List.mem_cons,pads,List.mem_append,List.mem_replicate] at ho
    unfold U at ho
    rcases ho with h|h|h
    · omega
    · omega
    · have hb := hw w h; omega
#print axioms shape

end PrefixArithmetic
