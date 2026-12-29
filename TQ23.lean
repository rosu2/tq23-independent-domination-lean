/-
Modified for TQ23 by the rosu2 research project with AI assistance.
Adapted from @EugeneDraitsev, Left to Solve PR 346241 (Apache-2.0).
We combined the statement and proof, consolidated imports, removed the
statement placeholder and gave OMA.solution its explicit type. We added
axiom checks and the Audit23 independent domination formalization.
See NOTICE for provenance and the scope of the upstream license.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Domination number of the 23-by-23 toroidal queens graph

Source: https://oeis.org/A279402 (A. Zabolotskii, C. M. Mynhardt)
Catalogue: https://lefttosolve.com/p/toroidal-queen-domination-number
Credit: @EugeneDraitsev

Each coordinate lies in ZMod 23. Equality of differences or of sums captures
the two kinds of wrapped diagonal. A queen covers its own square as well.
Different queens may attack one another.
-/

namespace OMA.S_toroidal_queen_domination_number

abbrev Square := ZMod 23 × ZMod 23

def Dominates (D : Finset Square) : Prop :=
  ∀ x y : ZMod 23, ∃ q ∈ D,
    x = q.1 ∨ y = q.2 ∨ x - y = q.1 - q.2 ∨ x + y = q.1 + q.2

end OMA.S_toroidal_queen_domination_number

-- Problem: toroidal-queen-domination-number
-- Upstream: https://oeis.org/A279402
-- Credit: @EugeneDraitsev

/-!
For a putative cover with 11 queens translate the centroid to zero.
Use the four monic polynomials A, B, S, D of the projected coordinates
x, y, x+y, x-y. Their product in these four linear forms vanishes on
the entire grid over the field of order 23.

Compare with the transposed cover. In descending degree, the two
unknowns at level k are the differences of coefficients of A and B,
and of D and its reflection. Sum against y^k and x*y^(k-1).
Only the central coefficient of total degree 44 survives. The two
equations are independent for each k from 2 to 11. Hence the row
and column projections agree. Reflection and a diagonal change of
coordinates give two symmetric projections, one axial and one diagonal.
Removing a duplicate line would contradict a moment of degree one.

The two missing sets thus consist of six opposite pairs each.
The parallelogram identity relates their sums of squares.
The final finite check groups the 462 possible lists of representatives
by this invariant and finds a missed square in every compatible pair.
The upper bound is an independent explicit placement.
-/

namespace Toroidal

open OMA.S_toroidal_queen_domination_number
open Finset Polynomial
abbrev K := ZMod 23
local instance prime23 : Fact (Nat.Prime 23) := ⟨by decide⟩


/-- The two-variable homogeneous moments that survive summation on the board. -/
def μ (a b c d : ℕ) : K :=
  ∑ x : K, ∑ y : K, x^a * y^b * (x+y)^c * (x-y)^d

lemma power_top : ∑ x : K, x^22 = -1 := by
  have he (x : K) : x ^ 22 = 1 - (if x=0 then (1:K) else 0) := by
    by_cases h : x=0
    · simp [h]
    · have hp := FiniteField.pow_card_sub_one_eq_one x h
      rw [ZMod.card] at hp
      rw [if_neg h, sub_zero]
      exact hp
  simp_rw [he]
  rw [sum_sub_distrib,sum_const,card_univ,ZMod.card,sum_ite_eq']
  simp [nsmul_eq_mul]
  decide

lemma power_low (i : ℕ) (hi : i < 22) : ∑ x : K, x^i = 0 :=
  FiniteField.sum_pow_lt_card_sub_one K i (by rw [ZMod.card];exact hi)

/-- Central coefficient, computed using (x+y)(x-y)=x²-y² whenever possible. -/
def central (a b : ℕ) : ℕ → ℕ → K
  | 0, 0 => if a=22 ∧ b=22 then 1 else 0
  | 0, d+1 => central (a+1) b 0 d - central a (b+1) 0 d
  | c+1, 0 => central (a+1) b c 0 + central a (b+1) c 0
  | c+1, d+1 => central (a+2) b c d - central a (b+2) c d
termination_by c d => c+d

lemma moment_eq (a b c d : ℕ) (h : a+b+c+d ≤ 44) :
    μ a b c d = central a b c d := by
  match c,d with
  | 0, 0 =>
    simp only [μ,pow_zero,mul_one,←mul_sum,←sum_mul]
    rw [central]
    by_cases ha : a < 22
    · rw [power_low _ ha,zero_mul,if_neg (by omega)]
    by_cases hb : b < 22
    · rw [power_low _ hb,mul_zero,if_neg (by omega)]
    obtain rfl : a=22 := by omega
    obtain rfl : b=22 := by omega
    rw [if_pos ⟨rfl,rfl⟩,power_top,neg_one_mul,neg_neg]
  | 0, d+1 =>
    rw [central,←moment_eq (a+1) b 0 d (by omega),←moment_eq a (b+1) 0 d (by omega)]
    unfold μ
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    ring
  | c+1, 0 =>
    rw [central,←moment_eq (a+1) b c 0 (by omega),←moment_eq a (b+1) c 0 (by omega)]
    unfold μ
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro y _
    ring
  | c+1, d+1 =>
    rw [central,←moment_eq (a+2) b c d (by omega),←moment_eq a (b+2) c d (by omega)]
    unfold μ
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    ring
termination_by c+d

lemma central_low (a b c d : ℕ) (h : a+b+c+d < 44) :
    central a b c d = 0 := by
  match c,d with
  | 0, 0 => rw [central,if_neg (by omega)]
  | 0, d+1 =>
    rw [central,central_low (a+1) b 0 d (by omega),central_low a (b+1) 0 d (by omega),sub_zero]
  | c+1, 0 =>
    rw [central,central_low (a+1) b c 0 (by omega),central_low a (b+1) c 0 (by omega),add_zero]
  | c+1, d+1 =>
    rw [central,central_low (a+2) b c d (by omega),central_low a (b+2) c d (by omega),sub_zero]
termination_by c+d

def coefX (k i : ℕ) := central (i+(11-k)) (k-i+11) 11 11 -
  central (i+11) (k-i+(11-k)) 11 11

def coefD (k i : ℕ) := central (i+11) (k-i+11) 11 (11-k)

def det (k : ℕ) : K := coefX k 0 * coefD k 1 - coefX k 1 * coefD k 0

set_option maxHeartbeats 2000000 in
lemma det_ne (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 11) : det k ≠ 0 := by
  interval_cases k <;> decide +kernel

def weigh (A B S D : K[X]) (u v : ℕ) : K :=
  ∑ x : K, ∑ y : K, (x^u*y^v) * ((A.eval x * B.eval y) * (S.eval (x+y) * D.eval (x-y)))

def box (a b c d : ℕ) :=
  (range (a+1) ×ˢ range (b+1)) ×ˢ (range (c+1) ×ˢ range (d+1))

lemma expand_four (A B S D : K[X]) {a b c d : ℕ}
    (ha : A.natDegree ≤ a) (hb : B.natDegree ≤ b)
    (hc : S.natDegree ≤ c) (hd : D.natDegree ≤ d) (x y : K) :
    (A.eval x * B.eval y) * (S.eval (x+y) * D.eval (x-y)) =
      ∑ p ∈ box a b c d, ((A.coeff p.1.1*x^p.1.1)*(B.coeff p.1.2*y^p.1.2))*
        ((S.coeff p.2.1*(x+y)^p.2.1)*(D.coeff p.2.2*(x-y)^p.2.2)) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le ha),eval_eq_sum_range' (Nat.lt_succ_of_le hb),
      eval_eq_sum_range' (Nat.lt_succ_of_le hc),eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  unfold box
  simp only [sum_product,Finset.sum_mul_sum]
  apply sum_congr rfl
  intro x₀ _
  rw [sum_comm]

lemma corner (A B S D : K[X]) {a b c d : ℕ}
    (ha : A.natDegree ≤ a) (hb : B.natDegree ≤ b)
    (hc : S.natDegree ≤ c) (hd : D.natDegree ≤ d)
    (u v : ℕ) (h : u+v+a+b+c+d ≤ 44) :
    weigh A B S D u v = (A.coeff a*B.coeff b)*(S.coeff c*D.coeff d)*central (u+a) (v+b) c d := by
  unfold weigh
  simp_rw [expand_four _ _ _ _ ha hb hc hd,mul_sum]
  have commute (g : K → K → (ℕ × ℕ) × (ℕ × ℕ) → K) :
      (∑ x : K, ∑ y : K, ∑ p ∈ box a b c d, g x y p) =
      ∑ p ∈ box a b c d, ∑ x : K, ∑ y : K, g x y p := by
    conv_lhs =>
      arg 2;ext x
      rw [sum_comm]
    rw [sum_comm]
  rw [commute]
  have term (a' b' c' d' : ℕ) (h' : u+v+a'+b'+c'+d' ≤ 44) :
      (∑ x : K, ∑ y : K, x^u*y^v * ((A.coeff a'*x^a'*(B.coeff b'*y^b'))*
        (S.coeff c'*(x+y)^c'*(D.coeff d'*(x-y)^d')))) =
      (A.coeff a'*B.coeff b')*(S.coeff c'*D.coeff d')*central (u+a') (v+b') c' d' := by
    rw [←moment_eq _ _ _ _ (by omega)]
    unfold μ
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    ring
  rw [sum_eq_single ((a,b),(c,d))]
  · exact term a b c d h
  · rintro ⟨⟨a',b'⟩,c',d'⟩ hp hne
    simp only [box,mem_product,mem_range] at hp
    simp only [ne_eq,Prod.mk.injEq] at hne
    have hh : u+a'+(v+b')+c'+d'<44 := by omega
    exact (term a' b' c' d' (by omega)).trans (by rw [central_low _ _ _ _ hh,mul_zero])
  · simp [box]

/-- The projections on each axis are encoded by a monic polynomial. -/
def Full (A : K[X]) : Prop := A.natDegree ≤ 11 ∧ A.coeff 11=1
def ZeroGrid (A B S D : K[X]) : Prop :=
  ∀ x y : K, (A.eval x * B.eval y) * (S.eval (x+y) * D.eval (x-y))=0

variable {A B S D E : K[X]}

lemma compare_weight (h : ZeroGrid A B S D) (h' : ZeroGrid B A S E) (i j : ℕ) :
    weigh (A-B) B S D i j - weigh B (A-B) S D i j + weigh B A S (D-E) i j=0 := by
  unfold weigh
  rw [←sum_sub_distrib,←sum_add_distrib]
  apply sum_eq_zero
  intro x _
  rw [←sum_sub_distrib,←sum_add_distrib]
  apply sum_eq_zero
  intro y _
  simp only [eval_sub]
  linear_combination x^i*y^j*h x y - x^i*y^j*h' x y

lemma one_weight (fA : Full A) (fB : Full B) (fS : Full S) (fD : Full D)
    (h : ZeroGrid A B S D) (h' : ZeroGrid B A S E)
    {k : ℕ} (hk : k ≤ 11) (ha : (A-B).natDegree ≤ 11-k)
    (hd : (D-E).natDegree ≤ 11-k) (i : ℕ) (hi : i ≤ k) :
    coefX k i * (A-B).coeff (11-k) + coefD k i * (D-E).coeff (11-k)=0 := by
  have he := compare_weight h h' i (k-i)
  rw [corner _ _ _ _ ha fB.1 fS.1 fD.1 _ _ (by omega),
    corner _ _ _ _ fB.1 ha fS.1 fD.1 _ _ (by omega),
    corner _ _ _ _ fB.1 fA.1 fS.1 hd _ _ (by omega), fA.2, fB.2, fS.2, fD.2] at he
  unfold coefX coefD
  linear_combination he

lemma vanish_step (fA : Full A) (fB : Full B) (fS : Full S) (fD : Full D)
    (h : ZeroGrid A B S D) (h' : ZeroGrid B A S E)
    {k : ℕ} (hk : 2 ≤ k) (hle : k ≤ 11) (ha : (A-B).natDegree ≤ 11-k)
    (hd : (D-E).natDegree ≤ 11-k) :
    (A-B).coeff (11-k)=0 ∧ (D-E).coeff (11-k)=0 := by
  have h0 := one_weight fA fB fS fD h h' hle ha hd 0 (by omega)
  have h1 := one_weight fA fB fS fD h h' hle ha hd 1 (by omega)
  have dd := det_ne _ hk hle
  have eliminate (v : K) (hv : det k*v=0) : v=0 := (mul_eq_zero.mp hv).resolve_left dd
  constructor
  · apply eliminate
    unfold det
    linear_combination coefD k 1*h0 - coefD k 0*h1
  · apply eliminate
    unfold det
    linear_combination coefX k 0*h1 - coefX k 1*h0

lemma sub_bound (fa : Full A) (fb : Full B) (ca : A.coeff 10=0) (cb : B.coeff 10=0) :
    (A-B).natDegree ≤ 9 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_sub]
  by_cases h : n=10
  · rw [h,ca,cb,sub_zero]
  by_cases h' : n=11
  · rw [h',fa.2,fb.2,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < n by have := fa.1;omega),
      coeff_eq_zero_of_natDegree_lt (show B.natDegree < n by have := fb.1;omega),sub_zero]

lemma swap_polynomials (fA : Full A) (fB : Full B) (fS : Full S) (fD : Full D)
    (fE : Full E) (h : ZeroGrid A B S D) (h' : ZeroGrid B A S E)
    (ca : A.coeff 10=0) (cb : B.coeff 10=0) (cd : D.coeff 10=0) (ce : E.coeff 10=0) :
    A=B ∧ D=E := by
  have bounds : ∀ i : ℕ, i ≤ 9 → (A-B).natDegree ≤ 9-i ∧ (D-E).natDegree ≤ 9-i := by
    intro i hi
    induction i with
    | zero => exact ⟨sub_bound fA fB ca cb,sub_bound fD fE cd ce⟩
    | succ i ih =>
      obtain ⟨ha,hd⟩ := ih (by omega)
      have hh := vanish_step fA fB fS fD h h' (k:=i+2) (by omega) (by omega)
        (by omega) (by omega)
      have drop (P : K[X]) (hP : P.natDegree ≤ 9-i) (hp : P.coeff (11-(i+2))=0) :
          P.natDegree ≤ 9-(i+1) := by
        apply natDegree_le_iff_coeff_eq_zero.mpr
        intro n hn
        by_cases he : n=11-(i+2)
        · rw [he,hp]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
      exact ⟨drop _ ha hh.1,drop _ hd hh.2⟩
  obtain ⟨ha,hd⟩ := bounds 9 (by decide)
  have hh := vanish_step fA fB fS fD h h' (k:=11) (by decide) le_rfl ha hd
  have finish (P : K[X]) (hP : P.natDegree ≤ 0) (hp : P.coeff 0=0) : P=0 := by
    ext n
    rw [coeff_zero]
    by_cases hn : n=0
    · rw [hn,hp]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  exact ⟨sub_eq_zero.mp (finish _ ha hh.1),sub_eq_zero.mp (finish _ hd hh.2)⟩

variable {P : Finset Square} {a b : Square → K}

/-- Work with four parallel classes, keeping one entry per queen. -/
def Lines (P : Finset Square) (a b : Square → K) : Prop :=
  ∀ x y : K, x ∈ P.image a ∨ y ∈ P.image b ∨
    x+y ∈ P.image (a+b) ∨ x-y ∈ P.image (a-b)

structure Board (P : Finset Square) (a b : Square → K) : Prop where
  size : P.card=11
  sx : ∑ q ∈ P, a q=0
  sy : ∑ q ∈ P, b q=0
  cover : Lines P a b

def center (P : Finset Square) (a : Square → K) : K := (∑ q ∈ P, a q)/11

lemma center_sum (h : P.card=11) (f : Square → K) :
    ∑ q ∈ P, (f q-center P f)=0 := by
  rw [sum_sub_distrib,sum_const,h,nsmul_eq_mul,Nat.cast_ofNat]
  unfold center
  rw [mul_div_cancel₀ _ (by decide : (11:K)≠0),sub_self]

lemma centered (h : P.card=11) (hp : Dominates P) :
    Board P (fun q => q.1 - center P Prod.fst) (fun q => q.2 - center P Prod.snd) := by
  refine ⟨h,center_sum h Prod.fst,center_sum h Prod.snd,?_⟩
  intro x y
  obtain ⟨q,hq,e|e|e|e⟩ := hp (x+center P Prod.fst) (y+center P Prod.snd)
  · exact Or.inl (mem_image.mpr ⟨q,hq,by linear_combination -e⟩)
  · exact Or.inr (Or.inl (mem_image.mpr ⟨q,hq,by linear_combination -e⟩))
  · exact Or.inr (Or.inr (Or.inr (mem_image.mpr ⟨q,hq,by rw [Pi.sub_apply];linear_combination -e⟩)))
  · exact Or.inr (Or.inr (Or.inl (mem_image.mpr ⟨q,hq,by rw [Pi.add_apply];linear_combination -e⟩)))

lemma Board.swap (h : Board P a b) : Board P b a := by
  refine ⟨h.size,h.sy,h.sx,fun x y => ?_⟩
  rcases h.cover y x with h1|h2|h3|h4
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · rw [add_comm y,add_comm a] at h3
    exact Or.inr (Or.inr (Or.inl h3))
  · obtain ⟨q,hq,e⟩ := mem_image.mp h4
    rw [Pi.sub_apply] at e
    exact Or.inr (Or.inr (Or.inr (mem_image.mpr ⟨q,hq,by rw [Pi.sub_apply];linear_combination -e⟩)))

lemma Board.flip (h : Board P a b) : Board P a (-b) := by
  refine ⟨h.size,h.sx,by simp only [Pi.neg_apply,sum_neg_distrib,h.sy,neg_zero],fun x y => ?_⟩
  rcases h.cover x (-y) with h1|h2|h3|h4
  · exact Or.inl h1
  · obtain ⟨q,hq,e⟩ := mem_image.mp h2
    exact Or.inr (Or.inl (mem_image.mpr ⟨q,hq,by rw [Pi.neg_apply,e,neg_neg]⟩))
  · rw [sub_neg_eq_add]
    rw [←sub_eq_add_neg] at h3
    exact Or.inr (Or.inr (Or.inr h3))
  · rw [sub_neg_eq_add] at h4
    rw [←sub_eq_add_neg]
    exact Or.inr (Or.inr (Or.inl h4))

lemma Board.turn (h : Board P a b) : Board P (a+b) (a-b) := by
  refine ⟨h.size,by simp only [Pi.add_apply,sum_add_distrib,h.sx,h.sy,add_zero],
    by simp only [Pi.sub_apply,sum_sub_distrib,h.sx,h.sy,sub_zero],fun x y => ?_⟩
  have two : (2:K)≠0 := by decide
  rcases h.cover ((x+y)/2) ((x-y)/2) with h1|h2|h3|h4
  · obtain ⟨q,hq,e⟩ := mem_image.mp h1
    have e' := (eq_div_iff two).mp e
    exact Or.inr (Or.inr (Or.inl (mem_image.mpr ⟨q,hq,by simp only [Pi.add_apply,Pi.sub_apply];linear_combination e'⟩)))
  · obtain ⟨q,hq,e⟩ := mem_image.mp h2
    have e' := (eq_div_iff two).mp e
    exact Or.inr (Or.inr (Or.inr (mem_image.mpr ⟨q,hq,by simp only [Pi.add_apply,Pi.sub_apply];linear_combination e'⟩)))
  · rw [show (x+y)/2+(x-y)/2=x by field_simp;ring] at h3
    exact Or.inl h3
  · rw [show (x+y)/2-(x-y)/2=y by field_simp;ring] at h4
    exact Or.inr (Or.inl h4)

noncomputable def rootsOf (P : Finset Square) (a : Square → K) : K[X] :=
  ∏ q ∈ P, (X-C (a q))

lemma roots_degree (P : Finset Square) (a : Square → K) :
    (rootsOf P a).natDegree=P.card ∧ (rootsOf P a).coeff P.card=1 := by
  have h : (rootsOf P a).natDegree=P.card := by
    unfold rootsOf
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have m : (rootsOf P a).Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  exact ⟨h,by rw [←h];exact m.coeff_natDegree⟩

lemma roots_full (hp : P.card=11) (a : Square → K) : Full (rootsOf P a) := by
  have hh := roots_degree P a
  rw [hp] at hh
  exact ⟨hh.1.le,hh.2⟩

lemma roots_next (hp : P.card=11) (hs : ∑ q ∈ P, a q=0) :
    (rootsOf P a).coeff 10=0 := by
  have hh := prod_X_sub_C_coeff_card_pred P a (by omega)
  rw [hp,hs,neg_zero] at hh
  exact hh

lemma roots_zero (P : Finset Square) (a : Square → K) (z : K) :
    (rootsOf P a).eval z=0 ↔ z ∈ P.image a := by
  simp only [rootsOf,eval_prod,eval_sub,eval_X,eval_C,prod_eq_zero_iff,sub_eq_zero,mem_image]
  simp only [eq_comm (a:=z)]

lemma Board.grid (h : Board P a b) :
    ZeroGrid (rootsOf P a) (rootsOf P b) (rootsOf P (a+b)) (rootsOf P (a-b)) := by
  intro x y
  simp only [mul_eq_zero,roots_zero]
  rcases h.cover x y with h1|h2|h3|h4
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr h2)
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr h4)

lemma Board.eq_image (h : Board P a b) : P.image a = P.image b := by
  have h' := h.swap.grid
  rw [add_comm b a] at h'
  have he := swap_polynomials (roots_full h.size a) (roots_full h.size b)
    (roots_full h.size (a+b)) (roots_full h.size (a-b)) (roots_full h.size (b-a)) h.grid h'
    (roots_next h.size h.sx) (roots_next h.size h.sy)
    (roots_next h.size (by simp [sum_sub_distrib,h.sx,h.sy]))
    (roots_next h.size (by simp [sum_sub_distrib,h.sx,h.sy]))
  ext z
  rw [←roots_zero,←roots_zero,he.1]

/-- A repeated vertical line could be removed. The resulting product of
degree 43 would still vanish, contradicting its moment of weight y. -/
lemma Board.inj (h : Board P a b) : Set.InjOn a (↑P : Set Square) := by
  intro q hq r hr he
  change q ∈ P at hq
  change r ∈ P at hr
  by_contra hn
  have zz : ZeroGrid (rootsOf (P.erase q) a) (rootsOf P b) (rootsOf P (a+b))
      (rootsOf P (a-b)) := by
    intro x y
    rcases h.cover x y with h1|h2|h3|h4
    · have h1' : x ∈ (P.erase q).image a := by
        obtain ⟨p,hp,e⟩ := mem_image.mp h1
        by_cases ep : p=q
        · subst p
          exact mem_image.mpr ⟨r,mem_erase.mpr ⟨Ne.symm hn,hr⟩,he.symm.trans e⟩
        exact mem_image.mpr ⟨p,mem_erase.mpr ⟨ep,hp⟩,e⟩
      rw [(roots_zero _ _ _).mpr h1',zero_mul,zero_mul]
    · rw [(roots_zero _ _ _).mpr h2,mul_zero,zero_mul]
    · rw [(roots_zero _ _ _).mpr h3,zero_mul,mul_zero]
    · rw [(roots_zero _ _ _).mpr h4,mul_zero,mul_zero]
  have hw : weigh (rootsOf (P.erase q) a) (rootsOf P b) (rootsOf P (a+b))
      (rootsOf P (a-b)) 0 1 = 0 := by
    simp only [weigh,zz _ _, mul_zero,sum_const_zero]
  have hs := roots_degree (P.erase q) a
  rw [card_erase_of_mem hq,h.size,show 11-1=10 by decide] at hs
  have hb := roots_full h.size b
  have hc := roots_full h.size (a+b)
  have hd := roots_full h.size (a-b)
  rw [corner _ _ _ _ hs.1.le hb.1 hc.1 hd.1 _ _ (by decide),hs.2,hb.2,hc.2,hd.2,
    one_mul,one_mul,one_mul] at hw
  exact (by decide +kernel : central (0+10) (1+11) 11 11 ≠ 0) hw

lemma Board.card (h : Board P a b) : (P.image a).card = 11 :=
  (card_image_of_injOn h.inj).trans h.size

def SymmSet (T : Finset K) : Prop := ∀ z : K, z ∈ T ↔ -z ∈ T

lemma Board.symm (h : Board P a b) : SymmSet (P.image a) := by
  intro z
  conv_lhs => rw [h.flip.eq_image]
  conv_rhs => rw [h.eq_image]
  simp only [mem_image,Pi.neg_apply,neg_eq_iff_eq_neg]

def moment2 (T : Finset K) : K := ∑ x ∈ T, x^2

lemma Board.square_sum (h : Board P a b) :
    moment2 (P.image (a+b)) = 2*moment2 (P.image a) := by
  have hh : moment2 (P.image (a+b)) + moment2 (P.image (a-b)) =
      2*moment2 (P.image a)+2*moment2 (P.image b) := by
    unfold moment2
    rw [sum_image h.turn.inj, sum_image h.turn.swap.inj,sum_image h.inj,sum_image h.swap.inj,
      ←sum_add_distrib,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro q _
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  rw [←h.eq_image,←h.turn.eq_image] at hh
  apply mul_left_cancel₀ (by decide : (2:K)≠0)
  rw [two_mul,two_mul (2*moment2 (P.image a))]
  exact hh

/-- The nonzero pairs in K have representatives 1,...,11. -/
def reps : List ℕ := [1,2,3,4,5,6,7,8,9,10,11]
def choices : List (List ℕ) := reps.sublistsLen 6

def sqsum (l : List ℕ) : ℕ := (l.map (fun x => x*x)).sum
def dots (l : List ℕ) (u : ℕ) : Bool :=
  l.contains (u%23) || l.contains (23-u%23)

def hole (c e : List ℕ) : Bool :=
  c.any (fun x => c.any (fun y => dots e (x+y) && dots e (x+23-y)))

def groupTest (k : ℕ) : Bool :=
  let cc := choices.filter (fun c => sqsum c%23 == k)
  let ee := choices.filter (fun e => sqsum e%23 == 2*k%23)
  cc.all (fun c => ee.all (hole c))

set_option maxHeartbeats 2500000 in
lemma all_groups : (List.range 23).all groupTest = true := by decide +kernel

def pairs : List ℕ → List K
  | [] => []
  | r::l => (r:K)::-(r:K)::pairs l

def fullList : List K := 0::pairs reps

lemma fullList_nodup : fullList.Nodup := by decide +kernel

lemma fullList_eq : fullList.toFinset=univ := by
  apply eq_univ_of_card
  rw [List.toFinset_card_of_nodup fullList_nodup,ZMod.card]
  rfl

lemma pairs_len (l : List ℕ) : (pairs l).length=2*l.length := by
  induction l with
  | nil => rfl
  | cons r l ih => simp only [pairs,List.length_cons,ih];omega

lemma pairs_sq (l : List ℕ) : ((pairs l).map (fun x => x^2)).sum = 2*(sqsum l:K) := by
  unfold sqsum
  induction l with
  | nil => simp [pairs]
  | cons r l ih =>
    simp only [pairs,List.map_cons,List.sum_cons,ih,Nat.cast_add,Nat.cast_mul]
    ring

lemma pairs_filter (T : Finset K) (hs : SymmSet T) (l : List ℕ) :
    (pairs l).filter (fun x => decide (x ∉ T)) =
    pairs (l.filter (fun x => decide ((x:K) ∉ T))) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    by_cases h : (r:K) ∈ T
    · have h' := (hs _).mp h
      simp only [pairs,List.filter_cons,decide_eq_true_eq,h,h',not_true_eq_false,if_false,ih]
    · have h' : -(r:K) ∉ T := fun e => h ((hs _).mpr e)
      simp only [pairs,List.filter_cons,decide_eq_true_eq,h,h',not_false_eq_true,if_true,ih]

def holes (T : Finset K) : List ℕ := reps.filter (fun x => decide ((x:K) ∉ T))

lemma holes_spec {T : Finset K} (ht : T.card=11) (hs : SymmSet T) :
    holes T ∈ choices ∧ moment2 T + 2*(sqsum (holes T):K)=0 := by
  let l := fullList.filter (fun x => decide (x ∉ T))
  have hl : l.toFinset=Tᶜ := by
    unfold l
    rw [List.toFinset_filter,fullList_eq]
    ext x
    simp
  have hn : l.Nodup := fullList_nodup.filter _
  have len : l.length=12 := by
    rw [←List.toFinset_card_of_nodup hn,hl,card_compl,ZMod.card,ht]
  have he : l=pairs (holes T) := by
    unfold l fullList at len ⊢
    rw [List.filter_cons,pairs_filter T hs] at len ⊢
    split
    · split at len
      · rw [List.length_cons,pairs_len] at len
        omega
      · contradiction
    · rfl
  rw [he,pairs_len] at len
  refine ⟨List.mem_sublistsLen.mpr ⟨List.filter_sublist,by omega⟩,?_⟩
  have hall := sum_add_sum_compl T (fun x => x^2)
  rw [power_low 2 (by decide),←hl,List.sum_toFinset _ hn,he,pairs_sq] at hall
  exact hall

lemma dot_out {T : Finset K} (hs : SymmSet T) {n : ℕ}
    (h : dots (holes T) n=true) : (n:K) ∉ T := by
  simp only [dots,Bool.or_eq_true,List.contains_iff_mem,holes,List.mem_filter,decide_eq_true_eq] at h
  rcases h with ⟨_,h1⟩|⟨_,h1⟩
  · rw [ZMod.natCast_mod] at h1
    exact h1
  · rw [Nat.cast_sub (by have := Nat.mod_lt n (by decide : 0 < 23);omega),
        Nat.cast_ofNat,show (23:K)=0 by decide,zero_sub,ZMod.natCast_mod] at h1
    exact fun h0 => h1 ((hs _).mp h0)

lemma square_residue {T U : Finset K} (ht : T.card=11) (hs : SymmSet T)
    (hu : U.card=11) (hv : SymmSet U) (he : moment2 U = 2*moment2 T) :
    hole (holes T) (holes U) = true := by
  obtain ⟨a,b⟩ := holes_spec ht hs
  obtain ⟨c,d⟩ := holes_spec hu hv
  have hh : (sqsum (holes U):K) = 2*(sqsum (holes T):K) := by
    apply mul_left_cancel₀ (by decide : (2:K)≠0)
    linear_combination d - he - 2*b
  have e := congrArg ZMod.val hh
  rw [←Nat.cast_ofNat (R:=K) (n:=2),←Nat.cast_mul,ZMod.val_natCast,ZMod.val_natCast,
      Nat.mul_mod] at e
  have hres : sqsum (holes U)%23 = (2*(sqsum (holes T)%23))%23 := e
  have h := List.all_eq_true.mp all_groups (sqsum (holes T)%23)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  unfold groupTest at h
  exact List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_filter.mpr ⟨a,by simp⟩))
    _ (List.mem_filter.mpr ⟨c,by simpa only [beq_iff_eq] using hres⟩)

lemma no_board (h : Board P a b) : False := by
  have he := square_residue h.card h.symm h.turn.card h.turn.symm h.square_sum
  simp only [hole,List.any_eq_true,Bool.and_eq_true] at he
  obtain ⟨x,hx,y,hy,hs,hd⟩ := he
  have hx' : (x:K) ∉ P.image a := of_decide_eq_true (List.mem_filter.mp hx).2
  have hy' : (y:K) ∉ P.image a := of_decide_eq_true (List.mem_filter.mp hy).2
  have hle : y ≤ 23 := by
    have := (List.mem_filter.mp hy).1
    simp [reps] at this
    omega
  have hs' := dot_out h.turn.symm hs
  have hd' := dot_out h.turn.symm hd
  rw [Nat.cast_add] at hs'
  rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_ofNat,
      show (23:K)=0 by decide,add_zero] at hd'
  have hc := h.cover x y
  rw [←h.eq_image,←h.turn.eq_image] at hc
  exact hc.elim hx' (fun hr => hr.elim hy' (fun ht => ht.elim hs' hd'))

lemma lower (D : Finset Square) (h : Dominates D) : 12 ≤ D.card := by
  by_contra! hsmall
  have boardSize : 11 ≤ Fintype.card Square := by
    unfold Square
    rw [Fintype.card_prod,ZMod.card]
    decide
  obtain ⟨P,hP,hc⟩ := exists_superset_card_eq (show D.card ≤ 11 by omega) boardSize
  apply no_board (centered hc _)
  intro x y
  obtain ⟨q,hq,e⟩ := h x y
  exact ⟨q,hP hq,e⟩

def placement : Finset Square :=
  {(5,9),(19,12),(22,20),(11,19),(2,15),(4,19),
    (13,0),(16,18),(19,3),(10,6),(12,13),(3,2)}

set_option maxHeartbeats 1500000 in
lemma upper : ∃ D : Finset Square, D.card=12 ∧ Dominates D := by
  refine ⟨placement,by decide +kernel,?_⟩
  unfold Dominates
  decide +kernel

end Toroidal

open OMA.S_toroidal_queen_domination_number
theorem OMA.solution : (∃ D : Finset Square, D.card = 12 ∧ Dominates D) ∧
    ∀ D : Finset Square, Dominates D → 12 ≤ D.card := by
  exact ⟨Toroidal.upper, Toroidal.lower⟩
#print axioms OMA.solution
open OMA.S_toroidal_queen_domination_number
namespace Audit23
def independent (D : Finset Square) : Prop :=
  ∀ q ∈ D, ∀ p ∈ D, q ≠ p →
    q.1 ≠ p.1 ∧ q.2 ≠ p.2 ∧ q.1 - q.2 ≠ p.1 - p.2 ∧ q.1 + q.2 ≠ p.1 + p.2

def muse : Finset Square :=
  {(0,16),(2,22),(3,3),(4,10),(8,4),(9,21),(10,15),(14,9),(15,0),(16,20),(20,14),(21,5)}
def dot : Finset Square :=
  {(6,15),(8,16),(14,2),(15,4),(16,6),(17,8),(18,22),(19,1),(20,3),(21,5),(13,0),(11,7)}
def f (p : Square) : Square := (20-2*(p.1+p.2),16+2*(p.1-p.2))
set_option maxHeartbeats 5000000
theorem mapping : muse.image f = dot := by decide +kernel
theorem muse_ok : muse.card = 12 ∧ independent muse ∧ Dominates muse := by
  unfold independent Dominates
  decide +kernel
theorem dot_ok : dot.card = 12 ∧ independent dot ∧ Dominates dot := by
  unfold independent Dominates
  decide +kernel
theorem exact23 :
    (∃ D : Finset Square, D.card = 12 ∧ independent D ∧ Dominates D) ∧
    ∀ D : Finset Square, independent D → Dominates D → 12 ≤ D.card :=
  ⟨⟨muse, muse_ok⟩,fun D _ h => OMA.solution.2 D h⟩
#print axioms mapping
#print axioms dot_ok
#print axioms exact23
end Audit23
