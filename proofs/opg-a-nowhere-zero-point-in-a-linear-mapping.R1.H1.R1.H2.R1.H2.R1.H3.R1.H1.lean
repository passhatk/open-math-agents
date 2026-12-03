import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Finset.Sum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Module

-- Credit: @passhatk (reuses f5_through_twelve base machinery from @menelikbaye-digitalmethod)

namespace JaegerPivot
open Finset
abbrev F := ZMod 5

def factor (a b h : ℕ) (z t : F) : F :=
  (z*(1+t))^h * (z+t)^(a-h) * (1+t*z)^(b-h) * (1+t)^(12-a-b+h)

def coefficients : ℕ → ℕ → F × F × F × F
  | 1, 4 => (0, 0, 0, 4)
  | 4, 1 => (0, 0, 4, 0)
  | 1, 5 => (4, 0, 0, 1)
  | 5, 1 => (4, 0, 0, 1)
  | 2, 4 => (3, 4, 0, 2)
  | 4, 2 => (3, 4, 0, 2)
  | _, _ => (0,0,0,0)

def target (a b : ℕ) := (a+b)/2
def pattern (a b : ℕ) : Prop :=
  (a=1 ∧ b=4) ∨ (a=4 ∧ b=1) ∨ (a=1 ∧ b=5) ∨
    (a=5 ∧ b=1) ∨ (a=2 ∧ b=4) ∨ (a=4 ∧ b=2)
instance (a b : ℕ) : Decidable (pattern a b) := by unfold pattern; infer_instance

def extract (k : ℕ) (f : F → F → F) (t : F) := ∑ z : F, z^(4-k)*f z t
def score (a b : ℕ) (f : F → F → F) : F :=
  let c := coefficients a b
  c.1*f 0 1 + c.2.1*extract (target a b) f 1 +
    c.2.2.1*extract (target a b) f 2 + c.2.2.2*extract (target a b) f 3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem table : ∀ a b h : Fin 6, pattern a.val b.val → h.val ≤ min a.val b.val →
    score a.val b.val (factor a.val b.val h.val) = 1 := by decide +kernel

theorem factor_score (a b h : ℕ) (pat : pattern a b) (hh : h ≤ min a b) :
    score a b (factor a b h) = 1 := by
  have sizes : a < 6 ∧ b < 6 := by unfold pattern at pat; omega
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨h,by omega⟩ pat hh

private theorem orth_table : ∀ k : Fin 4, 2 ≤ k.val → ∀ d : Fin 7, d.val ≤ 2*k.val+1 → d.val ≠ k.val →
    (∑ z : F, z^(4-k.val)*z^d.val) = 0 := by decide +kernel

theorem filter_vanish (a b d : ℕ) (pat : pattern a b) (hd : d ≤ a+b) (ne : d ≠ target a b) :
    (∑ z : F, z^(4-target a b)*z^d) = 0 := by
  have bound : 2 ≤ target a b ∧ target a b < 4 ∧ d < 7 := by
    unfold pattern at pat; unfold target; omega
  exact orth_table ⟨_,bound.2.1⟩ bound.1 ⟨_,bound.2.2⟩ (by change d ≤ 2*target a b+1; unfold pattern at pat; unfold target; omega) ne

end JaegerPivot

namespace JaegerPivot
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def factorIn (m a b h : ℕ) (z t : F) : F :=
  (z*(1+t))^h * (z+t)^(a-h) * (1+t*z)^(b-h) * (1+t)^(m-a-b+h)

def normalize (m : ℕ) (t : F) : F := (1+t)^12/(1+t)^m

/-- The marked coordinates number at most six. All other dimensions only
contribute a scalar, so the same finite-field filters work in every dimension. -/
theorem normalize_factor (m a b h : ℕ) (hm : 7 ≤ m) (hab : a+b ≤ 6) (_hh : h ≤ min a b)
    (z t : F) : normalize m t * factorIn m a b h z t = factor a b h z t := by
  let c := 1+t
  have tail : c^12/c^m*c^(m-a-b+h) = c^(12-a-b+h) := by
    by_cases hc : c=0
    · simp [hc,zero_pow (by omega : 12-a-b+h ≠ 0)]
    · rw [div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ hc),← pow_add,← pow_add]
      congr 1
      omega
  unfold normalize factorIn factor
  change c^12/c^m*(_*c^(m-a-b+h)) = _*c^(12-a-b+h)
  rw [← tail]; ring

end JaegerPivot

namespace JaegerPivotRank
open JaegerPivot
open Finset Matrix

variable {N : Type*} [Fintype N] [DecidableEq N]
def mark {I : Type*} [DecidableEq I] (S : Finset I) (z : F) (i : I) :=
  if i ∈ S then z else 1

def pencil (A : Matrix N N F) (S T : Finset N) (z t : F) : Matrix N N F :=
  Matrix.of fun i j => A i j * (mark S z j + t*mark T z i)

private theorem product_factor (S Q : Finset N) (z t : F) (bound : S.card + Q.card ≤ Fintype.card N) :
    (∏ i, (mark S z i + t * mark Q z i)) =
      factorIn (Fintype.card N) S.card Q.card (S ∩ Q).card z t := by
  classical
  have form (i : N) : mark S z i+t*mark Q z i =
      if i ∈ S then (if i ∈ Q then z*(1+t) else z+t)
      else (if i ∈ Q then 1+t*z else 1+t) := by
    unfold mark
    split_ifs <;> ring
  simp_rw [form]
  rw [Finset.prod_ite,Finset.prod_ite,Finset.prod_ite]
  have e1 : (univ.filter fun i : N => i ∈ S) = S := by ext; simp
  have e2 : (univ.filter fun i : N => i ∉ S) = Sᶜ := by ext; simp
  have inter : Sᶜ ∩ Q = Q \ S := by ext; simp; tauto
  have complement : Sᶜ \ Q = (S ∪ Q)ᶜ := by ext; simp
  have count := card_inter_add_card_union S Q
  have h1 := card_le_card (inter_subset_left (s₁ := S) (s₂ := Q))
  have h2 := card_le_card (inter_subset_right (s₁ := S) (s₂ := Q))
  have other : Fintype.card N-(S ∪ Q).card = Fintype.card N-S.card-Q.card+(S ∩ Q).card := by omega
  rw [e1,e2]
  simp only [Finset.filter_mem_eq_inter,← Finset.sdiff_eq_filter,prod_const,
    inter,complement,card_compl,card_sdiff,other,factorIn,Finset.inter_comm Q S]
  ring

private theorem extract_sum {ι : Type*} [Fintype ι] (k : ℕ) (g : ι → F → F → F) (t : F) :
    extract k (fun z t => ∑ i, g i z t) t = ∑ i, extract k (g i) t := by
  unfold extract
  simp_rw [mul_sum]
  rw [sum_comm]

private theorem score_sum {ι : Type*} [Fintype ι] (a b : ℕ) (g : ι → F → F → F) :
    score a b (fun z t => ∑ i, g i z t) = ∑ i, score a b (g i) := by
  simp only [score,extract_sum,mul_sum,sum_add_distrib]

private theorem score_mul (a b : ℕ) (c : F) (g : F → F → F) :
    score a b (fun z t => c*g z t) = c*score a b g := by
  have extc (t : F) : extract (target a b) (fun z t => c*g z t) t =
      c*extract (target a b) g t := by
    unfold extract
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  simp only [score,extc]
  ring

/-- The finite Fourier filters recover det A from the balanced-weight part of
the doubled determinant and its specialization at the zero weight. -/
theorem pencil_score (A : Matrix N N F) (S T : Finset N) (pat : pattern S.card T.card) (dim : 7 ≤ Fintype.card N) :
    score S.card T.card (fun z t => normalize (Fintype.card N) t * (pencil A S T z t).det) = A.det := by
  classical
  let Q (s : Equiv.Perm N) := T.map s.symm.toEmbedding
  let h (s : Equiv.Perm N) := (S ∩ Q s).card
  let c (s : Equiv.Perm N) := ((Equiv.Perm.sign s : ℤ) : F) * ∏ i, A (s i) i
  have hc (s) : (Q s).card = T.card := Finset.card_map _
  have bound : S.card+T.card ≤ 6 := by unfold pattern at pat; omega
  have expan (z t : F) : normalize (Fintype.card N) t * (pencil A S T z t).det =
      ∑ s : Equiv.Perm N, c s * factor S.card T.card (h s) z t := by
    rw [Matrix.det_apply',mul_sum]
    apply sum_congr rfl
    intro s _
    have meq (i : N) : mark T z (s i) = mark (Q s) z i := by simp [Q,mark]
    simp only [pencil,Matrix.of_apply,prod_mul_distrib,meq,c,mul_assoc]
    rw [product_factor S (Q s) z t (by rw [hc]; omega),hc]
    have small : h s ≤ min S.card T.card := le_min (card_le_card inter_subset_left)
      ((card_le_card inter_subset_right).trans_eq (hc s))
    have nf := normalize_factor (Fintype.card N) S.card T.card (h s) dim bound small z t
    change _ * (_ * (_ * factorIn _ _ _ (h s) z t)) = _ * (_ * factor _ _ (h s) z t)
    rw [← nf]; ring
  simp_rw [expan]
  rw [score_sum,Matrix.det_apply']
  apply sum_congr rfl
  intro s _
  have small : h s ≤ min S.card T.card := le_min (card_le_card inter_subset_left)
    ((card_le_card inter_subset_right).trans_eq (hc s))
  rw [score_mul,factor_score _ _ _ pat small,mul_one]

end JaegerPivotRank

namespace JaegerSplit
open Finset Matrix
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- Expand a determinant row by row. Each summand records which of the marked
rows came from the right-hand system. -/
theorem expand (L B : Matrix I I R) (c : I → R) (T : Finset I) (z : R) :
    (L + Matrix.of fun i j => (c i * (if i ∈ T then z else 1))*B i j).det =
    ∑ K : Finset I, z^(K ∩ T).card * ((∏ i ∈ K, c i) *
      (Matrix.of (K.piecewise (fun i => B i) (fun i => L i))).det) := by
  classical
  let D := (Matrix.detRowAlternating : (I → R) [⋀^I]→ₗ[R] R)
  let u (i : I) := c i * (if i ∈ T then z else 1)
  let U := fun i : I => u i • B i
  let V := fun i : I => L i
  have eqn : L + (Matrix.of fun i j => (c i*(if i ∈ T then z else 1))*B i j) =
      Matrix.of (U+V) := by ext i j; exact add_comm _ _
  have split : (Matrix.of (U+V)).det = ∑ K : Finset I, D (K.piecewise U V) :=
    D.map_add_univ U V
  rw [eqn,split]
  apply sum_congr rfl
  intro K _
  let v := K.piecewise (fun i => B i) (fun i => L i)
  let r (i : I) := if i ∈ K then u i else 1
  have piece : K.piecewise U V = fun i => r i • v i := by
    funext i; by_cases hi : i ∈ K <;> simp [U,V,v,r,Finset.piecewise,hi]
  rw [piece,D.map_smul_univ]
  have weight : (∏ i, r i) = (∏ i ∈ K,c i)*z^(K ∩ T).card := by
    simp only [r,u,prod_ite_mem,univ_inter,prod_mul_distrib,prod_const]
  rw [weight,smul_eq_mul]
  change ((∏ i ∈ K,c i)*z^(K ∩ T).card)*(Matrix.of v).det =
    z^(K ∩ T).card*((∏ i ∈ K,c i)*(Matrix.of v).det)
  ring

end JaegerSplit

namespace JaegerPivotRank
open JaegerPivot
variable {n : ℕ}
open Finset Matrix

def leftRows (A : Matrix (Fin n) (Fin n) F) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F := fromBlocks 1 0 A 0
def rightRows (A : Matrix (Fin n) (Fin n) F) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F := fromBlocks 0 1 0 A
def mask (A : Matrix (Fin n) (Fin n) F) (K : Finset (Fin n ⊕ Fin n)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F :=
  K.piecewise (rightRows A) (leftRows A)

private def rowCoeff (t : F) : (Fin n ⊕ Fin n) → F := Sum.elim (fun _ => -1) (fun _ => t)
private def amplitude (K : Finset (Fin n ⊕ Fin n)) (t : F) : F := ∏ i ∈ K, rowCoeff t i

private theorem block_pencil (A : Matrix (Fin n) (Fin n) F) (S T : Finset (Fin n)) (z t : F) :
    (pencil A S T z t).det =
    (leftRows A + (Matrix.of fun i j => rowCoeff t i * mark (S.disjSum T) z i *
      rightRows A i j)).det := by
  have mat : leftRows A + (Matrix.of fun i j => rowCoeff t i * mark (S.disjSum T) z i *
      rightRows A i j) = fromBlocks 1 (-diagonal (mark S z)) A
        (diagonal (fun i => t*mark T z i) * A) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [leftRows,rightRows,rowCoeff]
      | inr j => (by_cases eqn : i = j <;> simp [leftRows,rightRows,rowCoeff,mark,eqn]); split <;> rfl
    | inr i =>
      cases j <;> simp [leftRows,rightRows,rowCoeff,mark,diagonal_mul,mul_assoc]
  rw [mat,det_fromBlocks_one₁₁]
  congr 1
  ext i j
  simp [pencil,diagonal_mul,mul_diagonal]
  ring

theorem mask_expansion (A : Matrix (Fin n) (Fin n) F) (S T : Finset (Fin n)) (z t : F) :
    (pencil A S T z t).det = ∑ K : Finset (Fin n ⊕ Fin n), z^(K ∩ S.disjSum T).card *
      (amplitude K t * (mask A K).det) := by
  rw [block_pencil]
  exact JaegerSplit.expand (leftRows A) (rightRows A) (rowCoeff t) (S.disjSum T) z

private theorem extract_zero_of_masks (A : Matrix (Fin n) (Fin n) F) (S T : Finset (Fin n))
    (pat : pattern S.card T.card)
    (bad : ∀ K : Finset (Fin n ⊕ Fin n), (K ∩ S.disjSum T).card = target S.card T.card → (mask A K).det=0)
    (t : F) : extract (target S.card T.card) (fun z t => (pencil A S T z t).det) t = 0 := by
  classical
  unfold extract
  simp_rw [mask_expansion,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro K _
  by_cases eqn : (K ∩ S.disjSum T).card = target S.card T.card
  · simp [bad K eqn]
  · simp_rw [← mul_assoc,← Finset.sum_mul]
    have bound := (card_le_card (inter_subset_right (s₁ := K) (s₂ := S.disjSum T))).trans_eq
      (card_disjSum S T)
    simp only [filter_vanish _ _ _ pat bound eqn,zero_mul]

theorem exists_balanced_mask (A : Matrix (Fin n) (Fin n) F) (S T : Finset (Fin n)) (pat : pattern S.card T.card)
    (dim : 7 ≤ n) (unit : IsUnit A.det) (singular : (pencil A S T 0 1).det=0) :
    ∃ K : Finset (Fin n ⊕ Fin n), (K ∩ S.disjSum T).card = target S.card T.card ∧ (mask A K).det ≠ 0 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_contra! bad
  have extc (t : F) : extract (target S.card T.card)
      (fun z t => normalize n t * (pencil A S T z t).det) t = 0 := by
    calc
      _ = normalize n t * extract (target S.card T.card) (fun z t => (pencil A S T z t).det) t := by
        unfold extract; rw [mul_sum]; apply sum_congr rfl
        intro z _; ring
      _ = 0 := by rw [extract_zero_of_masks A S T pat bad,mul_zero]
  have h := pencil_score A S T pat (by simpa using dim)
  simp only [score,Fintype.card_fin,singular,extc,mul_zero,add_zero] at h
  exact unit.ne_zero h.symm

end JaegerPivotRank

namespace JaegerCounting
open Finset
abbrev Table := ℕ × ℕ → ℕ
def grid (n : ℕ) := (range (n+1)) ×ˢ (range (n+1))

inductive Rule where
  | marg (dual flip : Bool) (k : ℕ)
  | zero (dual : Bool) (i j : ℕ)
  | moment (reverse : Bool) (s t : ℕ)
  deriving DecidableEq, Repr

def extCount (n k w : ℕ) : ℕ := if w ≤ k then (n-w).choose (k-w) else 0
def coef (n : ℕ) (r : Rule) (b : Bool) (w : ℕ × ℕ) : ℤ :=
  match r with
  | .marg d flip k => if b = d ∧ (if flip then w.2 else w.1) = k then 1 else 0
  | .zero d i j => if b = d ∧ w = (i,j) then 1 else 0
  | .moment d s t =>
    if b = d then ↑((n-w.1).choose s * (n-w.2).choose t)
    else -(↑(5^(n-(s+t)) * (extCount n s w.1 * extCount n t w.2)) : ℤ)
def rhs (n : ℕ) : Rule → ℤ
  | .marg _ _ k => ↑(n.choose k * 4^k)
  | _ => 0

def eval (n : ℕ) (f : Bool → ℕ × ℕ → ℤ) (W V : Table) : ℤ :=
  (∑ p ∈ grid n, f false p * ↑(W p)) + ∑ p ∈ grid n, f true p * ↑(V p)
def Valid (n : ℕ) (W V : Table) (r : Rule) := eval n (coef n r) W V = rhs n r
abbrev Certificate := List (ℤ × Rule)
def combined (n : ℕ) : Certificate → Bool → ℕ × ℕ → ℤ
  | [],_,_ => 0
  | (a,r)::rs,b,p => a * coef n r b p + combined n rs b p
def total (n : ℕ) : Certificate → ℤ
  | [] => 0
  | (a,r)::rs => a * rhs n r + total n rs

theorem sum_valid {n : ℕ} (W V : Table) (c : Certificate)
    (h : ∀ z ∈ c, Valid n W V z.2) : eval n (combined n c) W V = total n c := by
  induction c with
  | nil => simp [eval,combined,total]
  | cons z c ih =>
    obtain ⟨a,r⟩ := z
    have hr := h (a,r) (List.mem_cons_self ..)
    have hi := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    change eval n (coef n r) W V = rhs n r at hr
    simp only [eval] at hi hr ⊢
    simp only [combined,total,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    linear_combination a*hr + hi

def check (n : ℕ) (c : Certificate) : Bool :=
  decide (total n c < 0) && decide (∀ p ∈ grid n,
    0 ≤ combined n c false p ∧ 0 ≤ combined n c true p)

theorem impossible {n : ℕ} (W V : Table) (c : Certificate) (hc : check n c = true)
    (h : ∀ z ∈ c, Valid n W V z.2) : False := by
  obtain ⟨bad,pos⟩ := Bool.and_eq_true_iff.mp hc
  have neg : total n c < 0 := of_decide_eq_true bad
  have positive (p) (hp : p ∈ grid n) :
      0 ≤ combined n c false p ∧ 0 ≤ combined n c true p := by
    exact (of_decide_eq_true pos) p hp
  have hn : 0 ≤ eval n (combined n c) W V := by
    exact add_nonneg
      (sum_nonneg fun p hp => mul_nonneg (positive p hp).1 (Int.natCast_nonneg _))
      (sum_nonneg fun p hp => mul_nonneg (positive p hp).2 (Int.natCast_nonneg _))
  rw [sum_valid W V c h] at hn
  exact (not_lt_of_ge hn) neg

end JaegerCounting

open Module
open scoped BigOperators

namespace JaegerMoment

variable {F V W : Type*} [Field F] [Fintype F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]

/-- For projection onto a fixed set of coordinates, the kernel of the dual map
counts the dual vectors supported on those coordinates. -/
theorem card_ker_eq_pow_mul_card_dual_ker (f : V →ₗ[F] W)
    [Fintype f.ker] [Fintype f.dualMap.ker] (hd : finrank F W ≤ finrank F V) :
    Fintype.card f.ker = Fintype.card F ^ (finrank F V - finrank F W) *
      Fintype.card f.dualMap.ker := by
  have hr := f.finrank_range_add_finrank_ker
  have hd' := Subspace.finrank_add_finrank_dualAnnihilator_eq f.range
  rw [← f.ker_dualMap_eq_dualAnnihilator_range] at hd'
  have hdim : finrank F f.ker = finrank F V - finrank F W + finrank F f.dualMap.ker := by
    omega
  rw [Module.card_eq_pow_finrank (K := F) (V := f.ker),
    Module.card_eq_pow_finrank (K := F) (V := f.dualMap.ker), hdim, pow_add]

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def dotDual (F : Type*) [Field F] (ι : Type*)
    [Fintype ι] [DecidableEq ι] : (ι → F) ≃ₗ[F] Module.Dual F (ι → F) :=
  (Pi.basisFun F ι).toDualEquiv

omit [Fintype F] in
private theorem dotDual_apply (x y : ι → F) : dotDual F ι x y = dotProduct x y := by
  let b := Pi.basisFun F ι
  let f : Module.Dual F (ι → F) :=
    { toFun := fun z => dotProduct x z
      map_add' := fun v w => by simp [dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact mul_left_comm (x i) r (v i) }
  have h : b.toDual x = f := by
    apply b.ext
    intro i
    rw [Basis.toDual_apply_left]
    simp only [b, Pi.basisFun_apply, Pi.basisFun_repr]
    change x i = dotProduct x (Pi.single i (1 : F))
    rw [dotProduct_single_one]
  change b.toDualEquiv x y = _
  rw [Basis.toDualEquiv_apply, h]
  rfl

private def projection (C : Submodule F (ι → F)) (s : Finset ι) : C →ₗ[F] (s → F) where
  toFun x i := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def extendZero (s : Finset ι) (x : s → F) (i : ι) : F :=
  if hi : i ∈ s then x ⟨i, hi⟩ else 0

omit [Fintype F] in
private theorem dotProduct_extendZero (s : Finset ι) (x : s → F) (y : ι → F) :
    dotProduct (extendZero s x) y = dotProduct x (fun i : s => y i) := by
  classical
  unfold dotProduct
  calc
    _ = ∑ i ∈ s, extendZero s x i * y i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp [extendZero, hi]
    _ = ∑ i : s, extendZero s x i * y i := (Finset.sum_coe_sort _ _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [extendZero, i.property]

omit [Fintype F] [Fintype ι] in
private theorem extendZero_restrict (s : Finset ι) (y : ι → F)
    (h : ∀ i ∉ s, y i = 0) : extendZero s (fun i : s => y i) = y := by
  funext i
  by_cases hi : i ∈ s
  · simp [extendZero, hi]
  · simp [extendZero, hi, h i hi]

private def vanishingKernelEquiv (C : Submodule F (ι → F)) (s : Finset ι) :
    ↥(projection C s).ker ≃ {x : C // ∀ i ∈ s, x.val i = 0} where
  toFun x := ⟨x.val, fun i hi => congrFun (LinearMap.mem_ker.mp x.property) ⟨i, hi⟩⟩
  invFun x := ⟨x.val, LinearMap.mem_ker.mpr (funext fun i => x.property i.val i.property)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private noncomputable def supportedDualEquiv (C : Submodule F (ι → F)) (s : Finset ι) :
    ↥(projection C s).dualMap.ker ≃
      {y : ι → F // (∀ i ∉ s, y i = 0) ∧ ∀ x : C, dotProduct y x.val = 0} where
  toFun z := ⟨extendZero s ((dotDual F s).symm z.val), by
    refine ⟨fun i hi => by simp [extendZero, hi], ?_⟩
    intro x
    rw [dotProduct_extendZero, ← dotDual_apply, LinearEquiv.apply_symm_apply]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp z.property) x⟩
  invFun y := ⟨dotDual F s (fun i : s => y.val i), LinearMap.mem_ker.mpr (by
    ext x
    change dotDual F s (fun i : s => y.val i) (fun i : s => x.val i) = 0
    rw [dotDual_apply, ← dotProduct_extendZero, extendZero_restrict s _ y.property.1]
    exact y.property.2 x)⟩
  left_inv z := by
    apply Subtype.ext
    apply (dotDual F s).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext i
    simp [extendZero, i.property]
  right_inv y := by
    apply Subtype.ext
    change extendZero s ((dotDual F s).symm (dotDual F s (fun i : s => y.val i))) = y.val
    rw [LinearEquiv.symm_apply_apply, extendZero_restrict s _ y.property.1]

/-- The counting identity for a fixed coordinate set in a linear code. -/
theorem card_vanishing_eq_pow_mul_card_supported_dual
    (C : Submodule F (ι → F)) (s : Finset ι) (hs : s.card ≤ finrank F C) :
    Nat.card {x : C // ∀ i ∈ s, x.val i = 0} =
      Fintype.card F ^ (finrank F C - s.card) *
      Nat.card {y : ι → F // (∀ i ∉ s, y i = 0) ∧ ∀ x : C, dotProduct y x.val = 0} := by
  classical
  let f := projection C s
  let : Fintype f.ker := Fintype.ofFinite _
  let : Fintype (Module.Dual F (s → F)) := Fintype.ofEquiv (s → F) (dotDual F s)
  let : Fintype f.dualMap.ker := Fintype.ofFinite _
  have hs' : finrank F (s → F) = s.card := by simp [finrank_fintype_fun_eq_card]
  rw [← Nat.card_congr (vanishingKernelEquiv C s), ← Nat.card_congr (supportedDualEquiv C s),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← hs']
  exact card_ker_eq_pow_mul_card_dual_ker f (hs' ▸ hs)

/-- Clearing the field-size factor gives a projection identity valid at every order. -/
theorem card_vanishing_scaled (C : Submodule F (ι → F)) (s : Finset ι) :
    Fintype.card F ^ s.card * Nat.card {x : C // ∀ i ∈ s, x.val i = 0} =
    Fintype.card F ^ finrank F C *
      Nat.card {y : ι → F // (∀ i ∉ s, y i = 0) ∧ ∀ x : C, dotProduct y x.val = 0} := by
  classical
  let f := projection C s
  let : Fintype f.ker := Fintype.ofFinite _
  let : Fintype (Module.Dual F (s → F)) := Fintype.ofEquiv (s → F) (dotDual F s)
  let : Fintype f.dualMap.ker := Fintype.ofFinite _
  have rank := f.finrank_range_add_finrank_ker
  have dual := Subspace.finrank_add_finrank_dualAnnihilator_eq f.range
  rw [← f.ker_dualMap_eq_dualAnnihilator_range] at dual
  have size : finrank F (s → F) = s.card := by simp [finrank_fintype_fun_eq_card]
  rw [← Nat.card_congr (vanishingKernelEquiv C s), ← Nat.card_congr (supportedDualEquiv C s),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := f.ker),
    Module.card_eq_pow_finrank (K := F) (V := f.dualMap.ker), ← pow_add, ← pow_add]
  congr 1
  omega

end Coordinates

end JaegerMoment




open scoped BigOperators
open Finset

namespace JaegerMoment

variable {I J X Y : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype X] [Fintype Y]

def extensions (n k w : ℕ) : ℕ :=
  if w ≤ k then (n - w).choose (k - w) else 0

private theorem countInside (u : Finset I) (k : ℕ) :
    (∑ s ∈ (univ : Finset I).powersetCard k, if s ⊆ u then 1 else 0) =
      u.card.choose k := by
  classical
  rw [← card_filter, ← card_powersetCard]
  congr 1
  ext s
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  exact and_comm

private theorem countOutside (u : Finset I) (k : ℕ) :
    (∑ s ∈ (univ : Finset I).powersetCard k, if u ⊆ s then 1 else 0) =
      extensions (Fintype.card I) k u.card := by
  classical
  rw [← card_filter, extensions]
  split_ifs with h
  · simpa using card_filter_powersetCard_subset u univ k (subset_univ _) h
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hs, hus⟩ := mem_filter.mp hs
    exact h ((card_le_card hus).trans_eq (mem_powersetCard.mp hs).2)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem interchange (S : Finset (Finset I)) (T : Finset (Finset J)) {Z : Type*} [Fintype Z] (f : Finset I → Z → ℕ)
      (g : Finset J → Z → ℕ) :
      (∑ z : Z, (∑ s ∈ S, f s z) * ∑ t ∈ T, g t z) =
        ∑ s ∈ S, ∑ t ∈ T, ∑ z : Z, f s z * g t z := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]

/-- Summing fixed-coordinate projection identities gives the two-block binomial moments.
The factor is constant for the selected block sizes. -/
theorem mixed_moment_of_projections
    (u : X → Finset I) (v : X → Finset J) (u' : Y → Finset I) (v' : Y → Finset J)
    (a b factor : ℕ)
    (projection : ∀ s ∈ (univ : Finset I).powersetCard a,
      ∀ t ∈ (univ : Finset J).powersetCard b,
      (∑ x : X, (if s ⊆ u x then 1 else 0) * (if t ⊆ v x then 1 else 0)) =
        factor * ∑ y : Y, (if u' y ⊆ s then 1 else 0) * (if v' y ⊆ t then 1 else 0)) :
    (∑ x : X, (u x).card.choose a * (v x).card.choose b) =
      factor * ∑ y : Y, extensions (Fintype.card I) a (u' y).card *
        extensions (Fintype.card J) b (v' y).card := by
  classical
  let S := (univ : Finset I).powersetCard a
  let T := (univ : Finset J).powersetCard b
  simp_rw [← countInside, ← countOutside]
  rw [interchange S T (fun s x => if s ⊆ u x then 1 else 0) (fun t x => if t ⊆ v x then 1 else 0), interchange S T (fun s y => if u' y ⊆ s then 1 else 0) (fun t y => if v' y ⊆ t then 1 else 0), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun t ht => projection s hs t ht)

end JaegerMoment


namespace JaegerMoment

open Finset Module
open scoped BigOperators

private theorem sum_pair_indicators {X : Type*} [Fintype X]
    (P Q : X → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ x : X, (if P x then 1 else 0) * (if Q x then 1 else 0)) =
      Nat.card {x : X // P x ∧ Q x} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

variable {F I J : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def zeroPositions {K : Type*} [Fintype K] (v : K → F) : Finset K :=
  univ.filter fun i => v i = 0

def supportPositions {K : Type*} [Fintype K] (v : K → F) : Finset K :=
  univ.filter fun i => v i ≠ 0

abbrev OrthogonalWords (C : Submodule F (I ⊕ J → F)) :=
  {y : I ⊕ J → F // ∀ x : C, dotProduct y x.val = 0}

omit [Fintype F] [DecidableEq I] [DecidableEq J] in
private theorem vanish_iff (v : I ⊕ J → F) (s : Finset I) (t : Finset J) :
    (s ⊆ zeroPositions (v ∘ Sum.inl) ∧ t ⊆ zeroPositions (v ∘ Sum.inr)) ↔
      ∀ i ∈ s.disjSum t, v i = 0 := by
  simp only [zeroPositions, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.comp_apply]
  constructor
  · rintro ⟨h, k⟩ (i | j) hi
    · exact h (by simpa using hi)
    · exact k (by simpa using hi)
  · intro h
    exact ⟨fun i hi => h (.inl i) (by simpa using hi),
      fun j hj => h (.inr j) (by simpa using hj)⟩

omit [Fintype F] in
private theorem supported_iff (v : I ⊕ J → F) (s : Finset I) (t : Finset J) :
    (supportPositions (v ∘ Sum.inl) ⊆ s ∧ supportPositions (v ∘ Sum.inr) ⊆ t) ↔
      ∀ i ∉ s.disjSum t, v i = 0 := by
  simp only [supportPositions, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.comp_apply]
  constructor
  · rintro ⟨h, k⟩ (i | j) hi
    · by_contra hn
      exact hi (Finset.inl_mem_disjSum.mpr (h hn))
    · by_contra hn
      exact hi (Finset.inr_mem_disjSum.mpr (k hn))
  · intro h
    constructor
    · intro i hi
      by_contra hn
      exact hi (h (.inl i) (by simpa using hn))
    · intro j hj
      by_contra hn
      exact hj (h (.inr j) (by simpa using hn))

/-- Two-block binomial moments for a code and its orthogonal code, over any finite field. -/
theorem code_two_block_moments (C : Submodule F (I ⊕ J → F))
    [Fintype C] [Fintype (OrthogonalWords C)] (a b : ℕ) (hab : a + b ≤ finrank F C) :
    (∑ x : C, (zeroPositions (x.val ∘ Sum.inl)).card.choose a *
      (zeroPositions (x.val ∘ Sum.inr)).card.choose b) =
      Fintype.card F ^ (finrank F C - (a + b)) * ∑ y : OrthogonalWords C,
        extensions (Fintype.card I) a (supportPositions (y.val ∘ Sum.inl)).card *
        extensions (Fintype.card J) b (supportPositions (y.val ∘ Sum.inr)).card := by
  classical
  apply mixed_moment_of_projections
  intro s hs t ht
  have hsize : (s.disjSum t).card = a + b := by
    rw [Finset.card_disjSum, (Finset.mem_powersetCard.mp hs).2, (Finset.mem_powersetCard.mp ht).2]
  rw [sum_pair_indicators, sum_pair_indicators]
  have h := card_vanishing_eq_pow_mul_card_supported_dual C (s.disjSum t) (hsize ▸ hab)
  rw [hsize] at h
  refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun x : C => vanish_iff x.val s t)) ?_
  rw [h]
  congr 1
  apply Nat.card_congr
  exact {
    toFun := fun y => ⟨⟨y.val, y.property.2⟩, (supported_iff _ s t).mpr y.property.1⟩
    invFun := fun y => ⟨y.val.val, (supported_iff _ s t).mp y.property, y.val.property⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }

end JaegerMoment


namespace JaegerMoment

open Finset Module
open scoped BigOperators

variable {F I J : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def blockWeights (v : I ⊕ J → F) : ℕ × ℕ :=
  ((supportPositions (v ∘ Sum.inl)).card, (supportPositions (v ∘ Sum.inr)).card)

def weightTable {X : Type*} [Fintype X] (words : X → I ⊕ J → F) (w : ℕ × ℕ) : ℕ :=
  (univ.filter fun x => blockWeights (words x) = w).card

def weightPairs (I J : Type*) [Fintype I] [Fintype J] : Finset (ℕ × ℕ) :=
  (range (Fintype.card I + 1)) ×ˢ (range (Fintype.card J + 1))

omit [Fintype F] [DecidableEq I] [DecidableEq J] in
private theorem sum_by_weight {X : Type*} [Fintype X] (words : X → I ⊕ J → F)
    (f : ℕ × ℕ → ℕ) :
    (∑ w ∈ weightPairs I J, weightTable words w * f w) =
    ∑ x : X, f (blockWeights (words x)) := by
  have hm : ∀ x ∈ (univ : Finset X), blockWeights (words x) ∈ weightPairs I J := by
    intro x _
    simp only [weightPairs, blockWeights, mem_product, mem_range, Nat.lt_succ_iff]
    exact ⟨Finset.card_le_univ _, Finset.card_le_univ _⟩
  simpa [weightTable] using Finset.sum_fiberwise_of_maps_to' hm f

omit [Fintype F] in
private theorem zero_count {K : Type*} [Fintype K] (v : K → F) :
    (zeroPositions v).card = Fintype.card K - (supportPositions v).card := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset K)) (fun i => v i = 0)
  simp only [card_univ] at h
  exact Nat.eq_sub_of_add_eq h

/-- The equations for the split weight enumerators in the certificate, indexed by actual
support sizes. The conditional in `extensions` handles the case of a negative lower index. -/
theorem table_moment_equation (C : Submodule F (I ⊕ J → F))
    [Fintype C] [Fintype (OrthogonalWords C)] (a b : ℕ) (hab : a + b ≤ finrank F C) :
    (∑ w ∈ weightPairs I J, weightTable (fun x : C => x.val) w *
      ((Fintype.card I - w.1).choose a * (Fintype.card J - w.2).choose b)) =
    Fintype.card F ^ (finrank F C - (a + b)) *
      ∑ w ∈ weightPairs I J, weightTable (fun y : OrthogonalWords C => y.val) w *
        (extensions (Fintype.card I) a w.1 * extensions (Fintype.card J) b w.2) := by
  rw [sum_by_weight _ (fun w => (Fintype.card I - w.1).choose a *
    (Fintype.card J - w.2).choose b),
    sum_by_weight _ (fun w => extensions (Fintype.card I) a w.1 *
      extensions (Fintype.card J) b w.2)]
  simpa only [blockWeights, zero_count] using code_two_block_moments C a b hab

end JaegerMoment


namespace JaegerMoment

open Finset Module Matrix
open scoped BigOperators

variable {F I J : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def graphWord (A : Matrix J I F) (x : I → F) : I ⊕ J → F :=
  Sum.elim x (A.mulVec x)

def dualWord (A : Matrix J I F) (y : J → F) : I ⊕ J → F :=
  Sum.elim (-(vecMul y A)) y

private def graphMap (A : Matrix J I F) : (I → F) →ₗ[F] (I ⊕ J → F) where
  toFun := graphWord A
  map_add' x y := by funext k; cases k <;> simp [graphWord, Matrix.mulVec_add]
  map_smul' c x := by funext k; cases k <;> simp [graphWord, Matrix.mulVec_smul]

private noncomputable def graphEquiv (A : Matrix J I F) :
    (I → F) ≃ₗ[F] (graphMap A).range :=
  LinearEquiv.ofInjective (graphMap A) fun _ _ h => funext fun i => congrFun h (.inl i)

omit [Fintype F] [DecidableEq F] [DecidableEq I] [DecidableEq J] in
private theorem dual_graph_orthogonal (A : Matrix J I F) (y : J → F) (x : I → F) :
    dotProduct (dualWord A y) (graphWord A x) = 0 := by
  simp [dualWord, graphWord, Matrix.dotProduct_mulVec]

private noncomputable def dualEquiv (A : Matrix J I F) :
    (J → F) ≃ OrthogonalWords (graphMap A).range where
  toFun y := ⟨dualWord A y, fun x => by
    obtain ⟨v, hv⟩ := x.property
    rw [← hv]
    exact dual_graph_orthogonal A y v⟩
  invFun y := y.val ∘ Sum.inr
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    funext k
    cases k with
    | inr j => rfl
    | inl i =>
      have h := y.property (graphEquiv A (Pi.single i 1))
      change dotProduct y.val (graphWord A (Pi.single i 1)) = 0 at h
      conv at h => lhs; arg 1; rw [← Sum.elim_comp_inl_inr y.val]
      rw [graphWord, sumElim_dotProduct_sumElim, Matrix.dotProduct_mulVec,
        dotProduct_single_one, dotProduct_single_one] at h
      exact (eq_neg_of_add_eq_zero_left h).symm

omit [Fintype F] [DecidableEq I] [DecidableEq J] in
private theorem weightTable_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (x : X → I ⊕ J → F) (y : Y → I ⊕ J → F) (h : ∀ i, x i = y (e i))
    (w : ℕ × ℕ) : weightTable x w = weightTable y w := by
  unfold weightTable
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv fun i => by rw [h i])

/-- The certificate's moment equations for an actual matrix, with its primal and dual
weight tables indexed by input and output vectors respectively. -/
theorem matrix_table_moments (A : Matrix J I F) (a b : ℕ) (hab : a + b ≤ Fintype.card I) :
    (∑ w ∈ weightPairs I J, weightTable (graphWord A) w *
      ((Fintype.card I - w.1).choose a * (Fintype.card J - w.2).choose b)) =
    Fintype.card F ^ (Fintype.card I - (a + b)) *
      ∑ w ∈ weightPairs I J, weightTable (dualWord A) w *
        (extensions (Fintype.card I) a w.1 * extensions (Fintype.card J) b w.2) := by
  classical
  let C := (graphMap A).range
  let : Fintype C := Fintype.ofEquiv (I → F) (graphEquiv A).toEquiv
  let : Fintype (OrthogonalWords C) := Fintype.ofEquiv (J → F) (dualEquiv A)
  have hd : finrank F C = Fintype.card I := by
    rw [← (graphEquiv A).finrank_eq, finrank_fintype_fun_eq_card]
  have h := table_moment_equation C a b (hd ▸ hab)
  rw [hd] at h
  have hp := weightTable_equiv (graphEquiv A).toEquiv (graphWord A)
    (fun x : C => x.val) (fun _ => rfl)
  have hq := weightTable_equiv (dualEquiv A) (dualWord A)
    (fun y : OrthogonalWords C => y.val) (fun _ => rfl)
  simpa only [← hp, ← hq] using h

end JaegerMoment


namespace JaegerMoment

open Finset
open scoped BigOperators

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

omit [Fintype F] [DecidableEq I] in
private theorem mem_supportPositions (v : I → F) (i : I) :
    i ∈ supportPositions v ↔ v i ≠ 0 := by simp [supportPositions]

private def fixedSupportEquiv (s : Finset I) :
    {v : I → F // supportPositions v = s} ≃ (s → {a : F // a ≠ 0}) where
  toFun v i := ⟨v.val i, (mem_supportPositions _ _).mp (by rw [v.property]; exact i.property)⟩
  invFun f := ⟨fun i => if h : i ∈ s then (f ⟨i,h⟩).val else 0, by
    ext i
    rw [mem_supportPositions]
    by_cases h : i ∈ s <;> simp [h, (f _).property]⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · simp [hi]
    · have hz : v.val i = 0 := by
        by_contra hn
        exact hi (v.property ▸ (mem_supportPositions _ _).mpr hn)
      simp [hi, hz]
  right_inv f := by
    funext i
    apply Subtype.ext
    simp [i.property]

/-- The number of input vectors of a given weight, including zero and the out-of-range cases. -/
theorem card_words_of_weight (k : ℕ) :
    (univ.filter (fun v : I → F => (supportPositions v).card = k)).card =
      (Fintype.card I).choose k * (Fintype.card F - 1)^k := by
  classical
  have hf := Finset.sum_card_fiberwise_eq_card_filter (univ : Finset (I → F))
    ((univ : Finset I).powersetCard k) supportPositions
  simp only [mem_powersetCard, subset_univ, true_and] at hf
  rw [← hf]
  calc
    _ = ∑ _s ∈ (univ : Finset I).powersetCard k, (Fintype.card F - 1)^k := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [← Fintype.card_subtype, Fintype.card_congr (fixedSupportEquiv (F := F) s),
        Fintype.card_fun, Fintype.card_coe, (mem_powersetCard.mp hs).2]
      congr 1
      simp
    _ = _ := by simp [card_powersetCard]

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
/-- A block projection that is a bijection gives the binomial marginal of the table. -/
theorem table_marginal {X K : Type*} [Fintype X] [Fintype K] [DecidableEq K]
    (words : X → I ⊕ J → F) (coord : ℕ × ℕ → ℕ) (e : X ≃ (K → F))
    (h : ∀ x, coord (blockWeights (words x)) = (supportPositions (e x)).card) (k : ℕ) :
    (∑ w ∈ weightPairs I J, weightTable words w * (if coord w = k then 1 else 0)) =
    (Fintype.card K).choose k * (Fintype.card F - 1)^k := by
  rw [sum_by_weight words (fun w => if coord w = k then 1 else 0)]
  simp_rw [h]
  rw [e.sum_comp (fun v => if (supportPositions v).card = k then 1 else 0), ← Finset.card_filter]
  exact card_words_of_weight k

end JaegerMoment



namespace JaegerMoment

open Finset Matrix
open scoped BigOperators

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

omit [Fintype F] [DecidableEq I] in
private theorem support_neg (v : I → F) : supportPositions (-v) = supportPositions v := by
  ext i
  simp [supportPositions]

def marginal {X : Type*} [Fintype X] (words : X → I ⊕ I → F) (c : ℕ × ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ w ∈ weightPairs I I, weightTable words w * (if c w = k then 1 else 0)

theorem four_matrix_marginals (A : Matrix I I F) (ha : IsUnit A.det) (k : ℕ) :
    let m := (Fintype.card I).choose k * (Fintype.card F - 1)^k
    marginal (graphWord A) Prod.fst k = m ∧ marginal (graphWord A) Prod.snd k = m ∧
    marginal (dualWord A) Prod.fst k = m ∧ marginal (dualWord A) Prod.snd k = m := by
  classical
  have hu := A.isUnit_iff_isUnit_det.mpr ha
  let e := Equiv.ofBijective A.mulVec
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩
  let d := Equiv.ofBijective A.vecMul
    ⟨Matrix.vecMul_injective_iff_isUnit.mpr hu, Matrix.vecMul_surjective_iff_isUnit.mpr hu⟩
  exact ⟨table_marginal _ _ (Equiv.refl (I → F)) (fun _ => rfl) k,
    table_marginal _ _ e (fun _ => rfl) k,
    table_marginal _ _ d (fun y => congrArg Finset.card (support_neg (A.vecMul y))) k,
    table_marginal _ _ (Equiv.refl (I → F)) (fun _ => rfl) k⟩

omit [Fintype F] [DecidableEq I] in
private theorem full_support (v : I → F) :
    (supportPositions v).card = Fintype.card I ↔ ∀ i, v i ≠ 0 := by
  rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
  simp [supportPositions]

/-- The extreme cell of the primal table counts exactly the witnesses in the conjecture. -/
theorem full_cell_positive_iff (A : Matrix I I F) :
    0 < weightTable (graphWord A) (Fintype.card I, Fintype.card I) ↔
      ∃ x y : I → F, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y := by
  simp only [weightTable, Finset.card_pos, Finset.Nonempty, Finset.mem_filter,
    Finset.mem_univ, true_and, blockWeights, Prod.mk.injEq, full_support]
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, A.mulVec x, hx, hy, rfl⟩
  · rintro ⟨x, _, hx, hy, rfl⟩
    exact ⟨x, hx, hy⟩

end JaegerMoment




namespace JaegerMoment

open Finset Matrix
open scoped BigOperators

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

omit [Fintype F] [DecidableEq I] in
private theorem dual_weights (A : Matrix I I F) (x : I → F) :
    blockWeights (dualWord A x) = (blockWeights (graphWord A.transpose x)).swap := by
  change ((supportPositions (-(x ᵥ* A))).card,(supportPositions x).card) =
    ((supportPositions (A.transpose *ᵥ x)).card,(supportPositions x).card)
  rw [Matrix.mulVec_transpose,support_neg]

/-- The moment equations with the two codes interchanged. -/
theorem dual_matrix_table_moments (A : Matrix I I F) (a b : ℕ) (hab : a+b ≤ Fintype.card I) :
    (∑ w ∈ weightPairs I I, weightTable (dualWord A) w *
      ((Fintype.card I - w.1).choose a * (Fintype.card I - w.2).choose b)) =
    Fintype.card F ^ (Fintype.card I - (a+b)) *
      ∑ w ∈ weightPairs I I, weightTable (graphWord A) w *
        (extensions (Fintype.card I) a w.1 * extensions (Fintype.card I) b w.2) := by
  classical
  have h := matrix_table_moments A.transpose b a (by omega)
  simp only [sum_by_weight] at h ⊢
  simp only [dual_weights,transpose_transpose,Prod.fst_swap,Prod.snd_swap] at h ⊢
  simpa only [Nat.add_comm b a,Nat.mul_comm] using h

end JaegerMoment




namespace JaegerMoment

open Finset Matrix
open scoped BigOperators

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

omit [Fintype F] in
private theorem support_singleton (i : I) (c : F) (hc : c ≠ 0) :
    supportPositions (Pi.single i c : I → F) = {i} := by
  ext j
  by_cases h : j = i <;> simp [supportPositions, Pi.single_apply,h,hc]

omit [Fintype F] in
private theorem support_column (A : Matrix I I F) (i : I) (c : F) (hc : c ≠ 0) :
    supportPositions (A.mulVec (Pi.single i c)) = supportPositions (A.col i) := by
  rw [Matrix.mulVec_single]
  ext j
  rw [mem_supportPositions,mem_supportPositions]
  change A j i * c ≠ 0 ↔ A j i ≠ 0
  simp [hc]

/-- The weight-one row counts the columns of each weight, with one input
for each possible nonzero scalar on the chosen coordinate. -/
theorem weight_one_columns (A : Matrix I I F) (j : ℕ) :
    weightTable (graphWord A) (1,j) =
      (univ.filter fun i => (supportPositions (A.col i)).card = j).card * (Fintype.card F-1) := by
  classical
  let X := {i : I // (supportPositions (A.col i)).card = j} × {c : F // c ≠ 0}
  let Y := {v : I → F // blockWeights (graphWord A v) = (1,j)}
  let f : X → Y := fun u => ⟨Pi.single u.1.val u.2.val, by
    change ((supportPositions (Pi.single u.1.val u.2.val)).card,
      (supportPositions (A.mulVec (Pi.single u.1.val u.2.val))).card) = _
    rw [support_singleton _ _ u.2.property,card_singleton,support_column _ _ _ u.2.property,u.1.property]⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨i,hi⟩,⟨c,hc⟩⟩ ⟨⟨k,hk⟩,⟨d,hd⟩⟩ he
    have hh : (Pi.single i c : I → F) = Pi.single k d := congrArg Subtype.val he
    have hpos := congrArg supportPositions hh
    rw [support_singleton _ _ hc,support_singleton _ _ hd,Finset.singleton_inj] at hpos
    subst k
    have hcd := congrFun hh i
    simp at hcd
    subst d
    rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨v,hv⟩
    change ((supportPositions v).card,(supportPositions (A.mulVec v)).card) = (1,j) at hv
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hv
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h₁
    have hn : v i ≠ 0 := (mem_supportPositions _ _).mp (hi ▸ mem_singleton_self i)
    have he : v = Pi.single i (v i) := by
      funext k
      by_cases hk : k = i
      · subst k; simp
      · have hz : v k = 0 := by
          by_contra hh
          have hmem := (mem_supportPositions _ _).mpr hh
          rw [hi,mem_singleton] at hmem
          exact hk hmem
        simp [hk,hz]
    have hj : (supportPositions (A.col i)).card = j := by
      rw [he,support_column _ _ _ hn] at h₂
      exact h₂
    exact ⟨(⟨i,hj⟩,⟨v i,hn⟩),Subtype.ext he.symm⟩
  have sizes := Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)
  change Fintype.card X = Fintype.card Y at sizes
  unfold weightTable
  rw [← Fintype.card_subtype,← Fintype.card_subtype]
  change Fintype.card Y = _
  rw [← sizes]
  simp only [X,Fintype.card_prod]
  congr 1
  simp

end JaegerMoment




namespace JaegerMoment

open Finset Matrix
open scoped BigOperators

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

omit [Fintype F] in
/-- Normalizing the first nonzero coordinate leaves the output support unchanged. -/
private theorem normalize_two_columns (A : Matrix I I F) (i k : I) (c d : F) (hc : c ≠ 0) :
    supportPositions (A.mulVec (Pi.single i c + Pi.single k d)) =
      supportPositions (A.col i + (d/c) • A.col k) := by
  rw [Matrix.mulVec_add,Matrix.mulVec_single,Matrix.mulVec_single]
  ext r
  rw [mem_supportPositions,mem_supportPositions]
  change (A r i*c + A r k*d ≠ 0) ↔ (A r i + (d/c)*A r k ≠ 0)
  rw [show A r i*c + A r k*d = (A r i+(d/c)*A r k)*c by field_simp]
  simp [hc]

private abbrev nonzeroValue := {x : F // x ≠ 0}

private def normalizePair :
    (nonzeroValue (F:=F) × nonzeroValue (F:=F)) ≃
      (nonzeroValue (F:=F) × nonzeroValue (F:=F)) where
  toFun p := (p.1,⟨p.2.val/p.1.val,div_ne_zero p.2.property p.1.property⟩)
  invFun p := (p.1,⟨p.2.val*p.1.val,mul_ne_zero p.2.property p.1.property⟩)
  left_inv p := by ext <;> simp [p.1.property]
  right_inv p := by ext <;> simp [p.1.property]

/-- For each fixed pair of input coordinates, every nonzero cancellation ratio
is represented by exactly q-1 pairs of nonzero coefficients. -/
theorem column_pair_ratio_count (A : Matrix I I F) (i k : I) (j : ℕ) :
    (univ.filter fun p : {c : F // c ≠ 0} × {c : F // c ≠ 0} =>
      (supportPositions (A.mulVec (Pi.single i p.1.val + Pi.single k p.2.val))).card = j).card =
    (Fintype.card F-1) * (univ.filter fun d : {c : F // c ≠ 0} =>
      (supportPositions (A.col i + d.val • A.col k)).card = j).card := by
  classical
  let e := normalizePair (F:=F)
  let P (p : nonzeroValue (F:=F) × nonzeroValue (F:=F)) :=
    (supportPositions (A.mulVec (Pi.single i p.1.val + Pi.single k p.2.val))).card = j
  let Q (d : nonzeroValue (F:=F)) := (supportPositions (A.col i + d.val • A.col k)).card = j
  have eqv : {p // P p} ≃ {p : nonzeroValue (F:=F) × nonzeroValue (F:=F) // Q p.2} :=
    e.subtypeEquiv fun p => by
      dsimp [P,Q,e,normalizePair]
      rw [normalize_two_columns _ _ _ _ _ p.1.property]
  let separate : {p : nonzeroValue (F:=F) × nonzeroValue (F:=F) // Q p.2} ≃
        nonzeroValue (F:=F) × {d // Q d} :=
    { toFun := fun p => (p.val.1,⟨p.val.2,p.property⟩)
      invFun := fun p => ⟨(p.1,p.2.val),p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hq : Fintype.card (nonzeroValue (F:=F)) = Fintype.card F-1 := by
    simp [nonzeroValue]
  rw [← Fintype.card_subtype,← Fintype.card_subtype]
  change Fintype.card {p // P p} = _ * Fintype.card {d // Q d}
  rw [Fintype.card_congr (eqv.trans separate),Fintype.card_prod,hq]

end JaegerMoment



namespace JaegerMoment

open Finset

variable {F I : Type*} [Field F] [Fintype F] [Fintype I] [DecidableEq I] [DecidableEq F]

omit [Fintype F] in
/-- Inside the union of two column supports, a coordinate vanishes at exactly
the ratio prescribed by its two entries. -/
theorem column_cancellations (u v : I → F) (c : F) :
    (supportPositions (u + c • v)).card +
      (univ.filter fun i => v i ≠ 0 ∧ -u i / v i = c).card =
      (supportPositions u ∪ supportPositions v).card := by
  classical
  let S := supportPositions (u + c • v)
  let T := univ.filter fun i => v i ≠ 0 ∧ -u i / v i = c
  have cancel (i : I) (hv : v i ≠ 0) : (-u i / v i = c) ↔ u i + c*v i = 0 := by
    rw [div_eq_iff hv]
    constructor <;> intro h <;> linear_combination -h
  have hS (i : I) : i ∈ S ↔ u i + c*v i ≠ 0 := by simp [S,supportPositions]
  have hT (i : I) : i ∈ T ↔ v i ≠ 0 ∧ u i+c*v i = 0 := by
    simp only [T,mem_filter,mem_univ,true_and]
    by_cases hv : v i = 0
    · simp [hv]
    · simp [hv,cancel i hv]
  have hdis : Disjoint S T := Finset.disjoint_left.mpr fun i hi ht =>
    (hS i).mp hi ((hT i).mp ht).2
  have hu : S ∪ T = supportPositions u ∪ supportPositions v := by
    ext i
    rw [mem_union,mem_union,hS,hT,mem_supportPositions,mem_supportPositions]
    by_cases hv : v i = 0
    · simp [hv]
    · by_cases hs : u i + c*v i = 0 <;> simp [hv,hs]
  rw [← hu,Finset.card_union_of_disjoint hdis]

end JaegerMoment

namespace JaegerPrimal
open Finset Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A parameter on an affine line avoids all moving coordinate zeros
when there are fewer moving coordinates than field elements. -/
theorem avoid_line_zeros {I : Type*} [Fintype I] (x v : I → F)
    (fixed : ∀ i, v i = 0 → x i ≠ 0)
    (few : (univ.filter (fun i => v i ≠ 0)).card < Fintype.card F) :
    ∃ t : F, ∀ i, x i + t * v i ≠ 0 := by
  classical
  let moving := univ.filter (fun i => v i ≠ 0)
  let bad := moving.image (fun i => -x i / v i)
  have hlt : bad.card < (univ : Finset F).card := by
    rw [card_univ]
    exact card_image_le.trans_lt few
  obtain ⟨t,_,h⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨t, fun i => ?_⟩
  by_cases vi : v i = 0
  · simpa [vi] using fixed i vi
  · intro zero
    apply h
    apply mem_image.mpr
    refine ⟨i,by simpa [moving] using vi,?_⟩
    apply (div_eq_iff vi).mpr
    exact (neg_eq_of_add_eq_zero_right zero)

private def insertZero {n : ℕ} (i : Fin (n+1)) :
    (Fin n → F) →ₗ[F] (Fin (n+1) → F) where
  toFun x := i.insertNth 0 x
  map_add' x y := by funext k; induction k using i.succAboveCases <;> simp
  map_smul' a x := by funext k; induction k using i.succAboveCases <;> simp

private def projectAway {n : ℕ} (r : Fin (n+1)) (w : Fin (n+1) → F) :
    (Fin (n+1) → F) →ₗ[F] (Fin n → F) where
  toFun y k := y (r.succAbove k) - (w (r.succAbove k) / w r) * y r
  map_add' x y := by funext k; simp [mul_add]; ring
  map_smul' a x := by funext k; simp; ring

/-- For a nonzero direction, if the combined support of the direction and
its image has size less than the field, a solution one dimension lower lifts. -/
theorem transfer_sparse_direction {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (hA : IsUnit A.det) (v : Fin (n+1) → F) (hv : v ≠ 0)
    (few : (univ.filter (fun k => v k ≠ 0)).card +
      (univ.filter (fun k => A.mulVec v k ≠ 0)).card < Fintype.card F)
    (smaller : ∀ M : Matrix (Fin n) (Fin n) F, IsUnit M.det →
      ∃ x y : Fin n → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ M.mulVec x=y) :
    ∃ x y : Fin (n+1) → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ A.mulVec x=y := by
  classical
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr hA)
  let w := A.mulVec v
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨r,hr⟩ : ∃ r, w r ≠ 0 := by
    by_contra! h
    apply hv
    apply inj
    simpa using (show w = 0 from funext h)
  let E := insertZero (F:=F) i
  let L := (projectAway r w).comp (A.mulVecLin.comp E)
  let M := L.toMatrix'
  have mval (x : Fin n → F) (k : Fin n) :
      M.mulVec x k = A.mulVec (E x) (r.succAbove k) -
        (w (r.succAbove k)/w r)*A.mulVec (E x) r := congrFun (L.toMatrix'_mulVec x) k
  have injM : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let y := A.mulVec (E x)
    let t := y r / w r
    have hy : y = t • w := by
      funext l
      refine r.succAboveCases ?_ (fun k => ?_) l
      · change y r = y r / w r * w r
        field_simp
      · have hk := congrFun hx k
        change M.mulVec x k = 0 at hk
        rw [mval] at hk
        change y (r.succAbove k) - (w (r.succAbove k)/w r) * y r = 0 at hk
        change y (r.succAbove k) = (y r / w r) * w (r.succAbove k)
        rw [sub_eq_zero.mp hk]
        ring
    have hxv : E x = t • v := inj (by rw [Matrix.mulVec_smul]; exact hy)
    have hti := congrFun hxv i
    change i.insertNth (α := fun _ => F) 0 x i = t * v i at hti
    rw [Fin.insertNth_apply_same] at hti
    have ht := (mul_eq_zero.mp hti.symm).resolve_right hi
    funext k
    have hk := congrFun hxv (i.succAbove k)
    simpa [E,insertZero,ht] using hk
  obtain ⟨x,y,hx,hy,hxy⟩ := smaller M
    (M.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp injM))
  let u := E x
  let z := A.mulVec u
  let X := Sum.elim u z
  let V := Sum.elim v w
  have fixed : ∀ k, V k = 0 → X k ≠ 0 := by
    intro k
    cases k with
    | inl k =>
      change v k = 0 → E x k ≠ 0
      refine i.succAboveCases (fun h => (hi h).elim) (fun j _ => ?_) k
      simpa [E,insertZero] using hx j
    | inr k =>
      change w k = 0 → z k ≠ 0
      refine r.succAboveCases (fun h => (hr h).elim) (fun j hj => ?_) k
      have eqn := (mval x j).symm.trans (congrFun hxy j)
      simpa [z,u,hj] using (show A.mulVec (E x) (r.succAbove j) -
        (w (r.succAbove j)/w r)*A.mulVec (E x) r ≠ 0 from eqn ▸ hy j)
  have few' : (univ.filter (fun k => V k ≠ 0)).card < Fintype.card F := by
    have split : univ.filter (fun k => V k ≠ 0) =
        (univ.filter (fun k => v k ≠ 0)).disjSum (univ.filter (fun k => w k ≠ 0)) := by
      ext k
      cases k <;> simp [V]
    rw [split,Finset.card_disjSum]
    exact few
  obtain ⟨t,ht⟩ := avoid_line_zeros X V fixed few'
  exact ⟨u + t • v,z + t • w,fun k => ht (.inl k),fun k => ht (.inr k),
    by rw [Matrix.mulVec_add,Matrix.mulVec_smul]⟩

end JaegerPrimal

namespace JaegerForms
open Module Matrix
variable {F I J V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Any independent family of linear forms is part of a coordinate system. -/
theorem complete_forms (f : I → Module.Dual F V) (hf : LinearIndependent F f) :
    ∃ E : V ≃ₗ[F] (Fin (finrank F V) → F),
      ∀ i, ∃ k, ∀ x, E x k = f i x := by
  classical
  let h := hf.linearIndepOn_id
  let s := h.extend (Set.subset_univ (Set.range f))
  let b : Basis s F (Module.Dual F V) := Basis.extend h
  let := Fintype.ofFinite s
  have hc : Fintype.card s = finrank F V := by
    rw [← finrank_eq_card_basis b,Subspace.dual_finrank_eq]
  let e := Fintype.equivFinOfCardEq hc
  let b' := b.reindex e
  let E := (Module.evalEquiv F V).trans (b'.constr (M' := F) F).symm
  refine ⟨E,fun i => ?_⟩
  let j : s := ⟨f i,h.subset_extend _ (Set.mem_range_self i)⟩
  refine ⟨e j,fun x => ?_⟩
  change (b'.constr F).symm (Module.evalEquiv F V x) (e j) = _
  rw [Basis.constr_symm_apply]
  change (b.reindex e (e j)) x = _
  rw [Basis.reindex_apply,Equiv.symm_apply_apply]
  exact congrArg (fun l : Module.Dual F V => l x) (Basis.extend_apply_self h j)

/-- The square-matrix nowhere-zero theorem in dimension dim V implies the
corresponding result for two independent families of forms on V. -/
theorem avoid_two_families (f : I → Module.Dual F V) (g : J → Module.Dual F V)
    (hf : LinearIndependent F f) (hg : LinearIndependent F g)
    (hn : ∀ A : Matrix (Fin (finrank F V)) (Fin (finrank F V)) F, IsUnit A.det →
      ∃ x y, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y) :
    ∃ u : V, (∀ i, f i u ≠ 0) ∧ ∀ j, g j u ≠ 0 := by
  classical
  obtain ⟨E,he⟩ := complete_forms f hf
  obtain ⟨G,hg'⟩ := complete_forms g hg
  let L := E.symm.trans G
  let A := L.toLinearMap.toMatrix'
  have act (v) : A.mulVec v = L v := L.toLinearMap.toMatrix'_mulVec v
  have inj : Function.Injective A.mulVec := fun x y eqn =>
    L.injective (by simpa only [act] using eqn)
  obtain ⟨x,y,hx,hy,hxy⟩ := hn A (A.isUnit_iff_isUnit_det.mp
    (Matrix.mulVec_injective_iff_isUnit.mp inj))
  refine ⟨E.symm x,fun i => ?_,fun j => ?_⟩
  · obtain ⟨k,hk⟩ := he i
    rw [← hk,E.apply_symm_apply]
    exact hx k
  · obtain ⟨k,hk⟩ := hg' j
    rw [← hk]
    change L x k ≠ 0
    rw [← act,hxy]
    exact hy k

omit [FiniteDimensional F V] in
/-- Restricting to two hyperplanes preserves prescribed coordinates when
each equation has its own correcting vector in the coordinate kernel. -/
theorem restrict_two_surjective {W : Type*} [AddCommGroup W] [Module F W]
    (Z : V →ₗ[F] W) (hZ : Function.Surjective Z) (L K : Module.Dual F V)
    (p v : V) (hp : Z p = 0) (hv : Z v = 0)
    (hlp : L p ≠ 0) (hlv : L v = 0) (hkv : K v ≠ 0) :
    Function.Surjective (Z.comp (LinearMap.ker L ⊓ LinearMap.ker K).subtype) := by
  intro a
  obtain ⟨u,hu⟩ := hZ a
  let z := u - (L u / L p) • p
  have hz : L z = 0 := by simp [z,div_mul_cancel₀ _ hlp]
  have hza : Z z = a := by simp [z,hu,hp]
  let t := z - (K z / K v) • v
  have hlt : L t = 0 := by simp [t,hz,hlv]
  have hkt : K t = 0 := by simp [t,div_mul_cancel₀ _ hkv]
  exact ⟨⟨t,hlt,hkt⟩,by change Z t = a; simp [t,hza,hv]⟩

omit [FiniteDimensional F V] in
/-- Coordinate forms of a surjective linear map are independent. -/
theorem independent_coordinates [Fintype I] (Z : V →ₗ[F] (I → F))
    (hZ : Function.Surjective Z) :
    LinearIndependent F (fun i => (LinearMap.proj i).comp Z) := by
  classical
  let b := Pi.basisFun F I
  have h := b.dualBasis.linearIndependent.map' Z.dualMap
    (LinearMap.ker_eq_bot.mpr (LinearMap.dualMap_injective_of_surjective hZ))
  have eqn : (fun i : I => (LinearMap.proj i).comp Z) = (Z.dualMap ∘ b.dualBasis) := by
    funext i
    ext x
    change Z x i = b.dualBasis i (Z x)
    rw [Basis.dualBasis_apply]
    exact (Pi.basisFun_repr F I (Z x) i).symm
  rw [eqn]
  exact h

end JaegerForms

namespace JaegerMoving
open Finset Matrix

theorem exists_good_pair {I J : Type*} [Fintype I] [Fintype J]
    (P Q : I → J → Prop)
    (hp : ∀ i k j, P i j → P k j → i=k) (hq : ∀ i j l, Q i j → Q i l → j=l)
    (wide : Fintype.card I + Fintype.card J < Fintype.card I * Fintype.card J) :
    ∃ i j, ¬ P i j ∧ ¬ Q i j := by
  classical
  let s := (univ : Finset (I × J)).filter (fun p => P p.1 p.2)
  let t := (univ : Finset (I × J)).filter (fun p => Q p.1 p.2)
  have hs : s.card ≤ Fintype.card J := by
    rw [← card_univ]
    apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
    intro a ha b hb eqn
    exact Prod.ext (hp _ _ _ (mem_filter.mp ha).2 (eqn ▸ (mem_filter.mp hb).2)) eqn
  have ht : t.card ≤ Fintype.card I := by
    rw [← card_univ]
    apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
    intro a ha b hb eqn
    exact Prod.ext eqn (hq _ _ _ (mem_filter.mp ha).2 (eqn ▸ (mem_filter.mp hb).2))
  have lt : (s ∪ t).card < (univ : Finset (I × J)).card := by
    rw [card_univ,Fintype.card_prod]
    exact (card_union_le s t).trans_lt ((Nat.add_le_add hs ht).trans_lt (by omega))
  obtain ⟨⟨i,j⟩,_,h⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨i,j,by simpa [s,t,not_or] using h⟩

variable {F N : Type*} [Field F] [DecidableEq F] [Fintype N] [DecidableEq N]
abbrev Moving (v : N → F) := {k : N // v k ≠ 0}

noncomputable def difference (A : Matrix N N F) (v : N → F)
    (i : Moving v) (j : Moving (A.mulVec v)) : Module.Dual F (N → F) :=
  (v i)⁻¹ • LinearMap.proj i.val - (A.mulVec v j)⁻¹ • ((LinearMap.proj j.val).comp A.mulVecLin)

omit [DecidableEq F] [DecidableEq N] in
theorem difference_apply (A : Matrix N N F) (v : N → F)
    (i : Moving v) (j : Moving (A.mulVec v)) (x : N → F) :
    difference A v i j x = x i / v i - A.mulVec x j / A.mulVec v j := by
  simp [difference,div_eq_inv_mul]

/-- Select a pair whose normalized difference can be corrected by varying
moving coordinates in either the input basis or the output basis. -/
theorem select_pair (A B : Matrix N N F) (hAB : A*B=1) (v : N → F)
    (wide : Fintype.card (Moving v) + Fintype.card (Moving (A.mulVec v)) <
      Fintype.card (Moving v) * Fintype.card (Moving (A.mulVec v))) :
    ∃ (i : Moving v) (j : Moving (A.mulVec v)),
      (∃ k : Moving v, difference A v i j (Pi.single k.val 1) ≠ 0) ∧
      ∃ l : Moving (A.mulVec v), difference A v i j (B.mulVec (Pi.single l.val 1)) ≠ 0 := by
  classical
  let P (i : Moving v) (j : Moving (A.mulVec v)) :=
    ∀ k : Moving v, difference A v i j (Pi.single k.val 1) = 0
  let Q (i : Moving v) (j : Moving (A.mulVec v)) :=
    ∀ l : Moving (A.mulVec v), difference A v i j (B.mulVec (Pi.single l.val 1)) = 0
  have hp i k j (hi : P i j) (hk : P k j) : i = k := by
    by_contra h
    have hne : k.val ≠ i.val := fun e => h (Subtype.ext e.symm)
    have a := hi i
    have b := hk i
    rw [difference_apply,Pi.single_eq_same] at a
    rw [difference_apply,Pi.single_eq_of_ne hne] at b
    simp only [zero_div,zero_sub,neg_eq_zero] at b
    rw [b,sub_zero] at a
    exact (one_div_ne_zero i.property) a
  have hq i j l (hj : Q i j) (hl : Q i l) : j = l := by
    by_contra h
    have hne : l.val ≠ j.val := fun e => h (Subtype.ext e.symm)
    have a := hj j
    have b := hl j
    rw [difference_apply,Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec,Pi.single_eq_same] at a
    rw [difference_apply,Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec,Pi.single_eq_of_ne hne] at b
    simp only [zero_div,sub_zero] at b
    rw [b,zero_sub,neg_eq_zero] at a
    exact (one_div_ne_zero j.property) a
  obtain ⟨i,j,hi,hj⟩ := exists_good_pair P Q hp hq wide
  exact ⟨i,j,by simpa [P] using hi,by simpa [Q] using hj⟩

end JaegerMoving

namespace JaegerMoving
open Finset Matrix Module
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem avoid_line_with_repeat {I : Type*} [Fintype I] (x v : I → F)
    (fixed : ∀ i, v i = 0 → x i ≠ 0)
    (few : (univ.filter (fun i => v i ≠ 0)).card ≤ Fintype.card F)
    (i j : I) (hne : i ≠ j) (hi : v i ≠ 0) (hj : v j ≠ 0)
    (same : x i / v i = x j / v j) : ∃ t : F, ∀ k, x k + t*v k ≠ 0 := by
  classical
  let s := univ.filter (fun k => v k ≠ 0)
  let f := fun k => -(x k / v k)
  have lt : (s.image f).card < s.card := by
    apply lt_of_le_of_ne card_image_le
    intro eqn
    apply hne
    exact (card_image_iff.mp eqn) (by simpa [s] using hi) (by simpa [s] using hj)
      (congrArg Neg.neg same)
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card
    (show (s.image f).card < (univ : Finset F).card by simpa using lt.trans_le few)
  refine ⟨t,fun k => ?_⟩
  by_cases hk : v k = 0
  · simpa [hk] using fixed k hk
  · intro hz
    apply ht
    apply mem_image.mpr
    refine ⟨k,by simpa [s] using hk,?_⟩
    change -(x k / v k) = t
    rw [← neg_div]
    exact (div_eq_iff hk).mpr (neg_eq_of_add_eq_zero_right hz)

private abbrev Fixed {N : Type*} (v : N → F) := {k : N // v k = 0}

private def keepFixed {N : Type*} (v : N → F) : (N → F) →ₗ[F] (Fixed v → F) :=
  LinearMap.pi (fun i : Fixed v => LinearMap.proj i.val)

omit [Fintype F] in
private theorem keepFixed_surjective {N : Type*} (v : N → F) :
    Function.Surjective (keepFixed v) := by
  intro y
  refine ⟨fun k => if h : v k = 0 then y ⟨k,h⟩ else 0,?_⟩
  funext k
  exact dif_pos k.property

omit [Fintype F] [DecidableEq F] in
private theorem keepFixed_zero {N : Type*} (v : N → F) : keepFixed v v = 0 :=
  funext fun k => k.property

omit [Fintype F] [DecidableEq F] in
private theorem keepFixed_single {N : Type*} [DecidableEq N] (v : N → F) (i : Moving v) :
    keepFixed v (Pi.single i.val 1) = 0 := by
  funext k
  apply Pi.single_eq_of_ne
  intro h
  exact i.property (h ▸ k.property)

/-- When the two supports together have at most q elements and their product
is larger than their sum, the affine line can be chosen with a repeated
forbidden parameter. A least-dimensional counterexample has no such direction. -/
theorem transfer_collision {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) (hAB : A*B=1)
    (v : Fin n → F)
    (few : Fintype.card (Moving v) + Fintype.card (Moving (A.mulVec v)) ≤ Fintype.card F)
    (wide : Fintype.card (Moving v) + Fintype.card (Moving (A.mulVec v)) <
      Fintype.card (Moving v) * Fintype.card (Moving (A.mulVec v)))
    (smaller : ∀ m < n, ∀ M : Matrix (Fin m) (Fin m) F, IsUnit M.det →
      ∃ x y, (∀ k, x k ≠ 0) ∧ (∀ k, y k ≠ 0) ∧ M.mulVec x = y) :
    ∃ x y, (∀ k, x k ≠ 0) ∧ (∀ k, y k ≠ 0) ∧ A.mulVec x = y := by
  classical
  let w := A.mulVec v
  obtain ⟨i,j,⟨k,hk⟩,⟨l,hl⟩⟩ := select_pair A B hAB v wide
  let L := difference A v i j
  let K : Module.Dual F (Fin n → F) := LinearMap.proj i.val
  let H := LinearMap.ker L ⊓ LinearMap.ker K
  have hLv : L v = 0 := by simp [L,difference_apply,div_self i.property,div_self j.property]
  have hKv : K v ≠ 0 := i.property
  have proper : H ≠ ⊤ := by
    intro eqn
    have hv : v ∈ H := eqn ▸ Submodule.mem_top
    exact hKv hv.2
  have dim : finrank F H < n := by simpa using Submodule.finrank_lt proper
  let X := (keepFixed v).comp H.subtype
  let Z := ((keepFixed w).comp A.mulVecLin).comp H.subtype
  have sx : Function.Surjective X := JaegerForms.restrict_two_surjective
    (keepFixed v) (keepFixed_surjective _) L K _ v (keepFixed_single v k)
    (keepFixed_zero v) hk hLv hKv
  have right (y : Fin n → F) : A.mulVec (B.mulVec y) = y := by
    rw [Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]
  have sa : Function.Surjective A.mulVecLin := fun y => ⟨B.mulVec y,right y⟩
  have sz : Function.Surjective Z := JaegerForms.restrict_two_surjective
    ((keepFixed w).comp A.mulVecLin) ((keepFixed_surjective w).comp sa) L K _ v
    (by change keepFixed w (A.mulVec (B.mulVec (Pi.single l.val 1))) = 0
        rw [right]; exact keepFixed_single w l)
    (keepFixed_zero w) hl hLv hKv
  obtain ⟨u,hu,hz⟩ := JaegerForms.avoid_two_families _ _
    (JaegerForms.independent_coordinates X sx) (JaegerForms.independent_coordinates Z sz)
    (smaller _ dim)
  let a := u.val
  let b := A.mulVec a
  let x := Sum.elim a b
  let d := Sum.elim v w
  have xfixed : ∀ t, d t = 0 → x t ≠ 0 := by
    intro t
    cases t with
    | inl t => exact fun h => hu ⟨t,h⟩
    | inr t => exact fun h => hz ⟨t,h⟩
  have ds : univ.filter (fun t => d t ≠ 0) =
      (univ.filter (fun t => v t ≠ 0)).disjSum (univ.filter (fun t => w t ≠ 0)) := by
    ext t
    cases t <;> simp [d]
  have size : (univ.filter (fun t => d t ≠ 0)).card ≤ Fintype.card F := by
    rw [ds,card_disjSum]
    simpa [Moving,Fintype.card_subtype,w] using few
  have match' : a i / v i = b j / w j := by
    have eqn : L a = 0 := u.property.1
    exact sub_eq_zero.mp ((difference_apply A v i j a).symm.trans eqn)
  obtain ⟨t,ht⟩ := avoid_line_with_repeat x d xfixed size (.inl i.val) (.inr j.val)
    (by simp) i.property j.property match'
  exact ⟨a + t • v,b + t • w,fun k => ht (.inl k),fun k => ht (.inr k),
    by rw [Matrix.mulVec_add,Matrix.mulVec_smul]⟩

end JaegerMoving

namespace JaegerMatrix
open JaegerCounting JaegerMoment Finset Matrix
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev F := ZMod 5
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) F
abbrev W {n} (A : Mat n) := weightTable (graphWord A)
abbrev V {n} (A : Mat n) := weightTable (dualWord A)
abbrev Witness {n} (A : Mat n) :=
  ∃ x y, (∀ k, x k ≠ 0) ∧ (∀ k, y k ≠ 0) ∧ A.mulVec x = y
abbrev Good (n : ℕ) := ∀ A : Mat n, IsUnit A.det → Witness A

private theorem weighted_indicator (P : Prop) [Decidable P] (x : ℕ) :
    ((if P then 1 else 0) : ℤ) * (x : ℤ) = ↑(x * (if P then 1 else 0 : ℕ)) := by
  by_cases h : P <;> simp [h]

theorem marg_valid {n} (A : Mat n) (ha : IsUnit A.det) (d f : Bool) (k : ℕ) :
    Valid n (W A) (V A) (.marg d f k) := by
  have h := four_matrix_marginals A ha k
  simp only [Fintype.card_fin,ZMod.card] at h
  obtain ⟨h0,h1,h2,h3⟩ := h
  simp [marginal,weightPairs,mul_ite] at h0 h1 h2 h3
  cases d <;> cases f <;>
    simp [Valid,eval,coef,rhs,grid] <;>
    first | exact_mod_cast h0 | exact_mod_cast h1 | exact_mod_cast h2 | exact_mod_cast h3

private theorem moment_nat {n s t} (W V : Table)
    (h : (∑ p ∈ grid n, W p * ((n-p.1).choose s * (n-p.2).choose t)) =
      5^(n-(s+t)) * ∑ p ∈ grid n, V p * (extCount n s p.1 * extCount n t p.2)) :
    (∑ p ∈ grid n, (↑((n-p.1).choose s * (n-p.2).choose t) : ℤ) * ↑(W p)) +
    (∑ p ∈ grid n, -(↑(5^(n-(s+t))*(extCount n s p.1 * extCount n t p.2)) : ℤ) * ↑(V p)) = 0 := by
  rw [Finset.mul_sum] at h
  have hc := congrArg (fun a : ℕ => (a : ℤ)) h
  push_cast at hc ⊢
  simp only [neg_mul,Finset.sum_neg_distrib]
  rw [← sub_eq_add_neg,sub_eq_zero]
  convert hc using 1 <;> apply Finset.sum_congr rfl <;> intro p _ <;> ring

theorem moment_valid {n} (A : Mat n) (d : Bool) (s t : ℕ) (hst : s+t ≤ n) :
    Valid n (W A) (V A) (.moment d s t) := by
  have hst' : s+t ≤ Fintype.card (Fin n) := by simpa using hst
  cases d with
  | false =>
    have h := matrix_table_moments A s t hst'
    simp only [Fintype.card_fin,ZMod.card] at h
    have got := moment_nat (n:=n) (s:=s) (t:=t) (W A) (V A)
      (by simpa only [grid,weightPairs,Fintype.card_fin,extCount,extensions] using h)
    simpa only [Valid,eval,coef,rhs,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] using got
  | true =>
    have h := dual_matrix_table_moments A s t hst'
    simp only [Fintype.card_fin,ZMod.card] at h
    have got := moment_nat (n:=n) (s:=s) (t:=t) (V A) (W A)
      (by simpa only [grid,weightPairs,Fintype.card_fin,extCount,extensions] using h)
    rw [add_comm] at got
    simpa only [Valid,eval,coef,rhs,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] using got

theorem zero_valid {n} (A : Mat n) (d : Bool) (i j : ℕ)
    (h : (if d then V A else W A) (i,j) = 0) :
    Valid n (W A) (V A) (.zero d i j) := by
  have hz (T : Table) (ht : T (i,j) = 0) :
      ∑ p ∈ grid n, ((if p = (i,j) then 1 else 0 : ℤ) * ↑(T p)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : p = (i,j) <;> simp [hp,ht]
  cases d <;> simpa [Valid,eval,coef,rhs] using hz _ h

end JaegerMatrix

namespace JaegerRectangle
open Submodule Module
variable {F I U V : Type*} [Field F] [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V] [FiniteDimensional F U]

def slice (L D K : Module.Dual F U) : Submodule F (LinearMap.ker L) :=
  LinearMap.ker (D.comp (LinearMap.ker L).subtype) ⊓
    LinearMap.ker (K.comp (LinearMap.ker L).subtype)

def includeSlice (L D K : Module.Dual F U) : slice L D K →ₗ[F] U :=
  (LinearMap.ker L).subtype.comp (slice L D K).subtype

theorem avoid_surjective {I J : Type*} [Fintype I] [Fintype J]
    (X : U →ₗ[F] (I → F)) (Y : U →ₗ[F] (J → F))
    (sx : Function.Surjective X) (sy : Function.Surjective Y)
    (small : ∀ A : Matrix (Fin (finrank F U)) (Fin (finrank F U)) F, IsUnit A.det →
      ∃ x y, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y) :
    ∃ u : U, (∀ i, X u i ≠ 0) ∧ ∀ j, Y u j ≠ 0 :=
  JaegerForms.avoid_two_families _ _ (JaegerForms.independent_coordinates X sx)
    (JaegerForms.independent_coordinates Y sy) small

omit [FiniteDimensional F U] in
/-- Two independent restrictions on the moving coordinates can be imposed
while keeping the map to the fixed coordinates surjective. -/
theorem preserve (Z : U →ₗ[F] V) (sur : Function.Surjective Z) (L D K : Module.Dual F U)
    (vectors : I → U) (zero : ∀ i, Z (vectors i) = 0) (v : U) (zv : Z v = 0)
    (lv : L v = 0) (dv : D v = 0) (kv : K v ≠ 0)
    (first : (fun i => L (vectors i)) ≠ 0)
    (second : (fun i => D (vectors i)) ∉ span F {fun i => L (vectors i)}) :
    Function.Surjective (Z.comp (includeSlice L D K)) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, L (vectors i) ≠ 0 := by
    by_contra! h
    exact first (funext h)
  let p := vectors i
  have hp : L p ≠ 0 := hi
  let a := D p / L p
  obtain ⟨j,hj⟩ : ∃ j, D (vectors j) ≠ a * L (vectors j) := by
    by_contra! h
    exact second (mem_span_singleton.mpr ⟨a,(funext h).symm⟩)
  let q := vectors j - (L (vectors j)/L p) • p
  have lq : L q = 0 := by simp [q,div_mul_cancel₀ _ hp]
  have dq : D q ≠ 0 := by
    intro h
    apply hj
    have eqn : D (vectors j) = (L (vectors j)/L p)*D p := sub_eq_zero.mp (by simpa [q] using h)
    rw [eqn]
    dsimp [a]
    ring
  have zq : Z q = 0 := by simp [q,p,zero]
  let E := LinearMap.ker L
  let Z' := Z.comp E.subtype
  have sur' : Function.Surjective Z' := by
    intro b
    obtain ⟨x,hx⟩ := sur b
    let y := x - (L x/L p) • p
    exact ⟨⟨y,by change L y = 0; simp [y,div_mul_cancel₀ _ hp]⟩,
      by change Z y = b; simp [y,p,zero,hx]⟩
  exact JaegerForms.restrict_two_surjective Z' sur' (D.comp E.subtype) (K.comp E.subtype)
    (⟨q,lq⟩ : E) (⟨v,lv⟩ : E) zq zv dq dv kv

/-- When two distinct pairs of moving forms have equal forbidden parameters,
their image has at least two fewer elements. -/
theorem two_repetitions {T S : Type*} [Fintype T] [DecidableEq T] [DecidableEq S]
    (f : T → S) (a b c d : T) (hab : a ≠ b) (hcd : c ≠ d)
    (different : ¬ ((a=c ∧ b=d) ∨ (a=d ∧ b=c))) (one : f a = f b) (two : f c = f d) :
    (Finset.univ.image f).card + 2 ≤ Fintype.card T := by
  classical
  have step (i j : T) (hij : i ≠ j) (hi : i ≠ c) (hi' : i ≠ d) (h : f i = f j) :
      (Finset.univ.image f).card + 2 ≤ Fintype.card T := by
    let s := (Finset.univ : Finset T).erase i
    have co : c ∈ s := Finset.mem_erase.mpr ⟨hi.symm,Finset.mem_univ _⟩
    have do' : d ∈ s := Finset.mem_erase.mpr ⟨hi'.symm,Finset.mem_univ _⟩
    have miss : (s.image f).card < s.card := by
      apply lt_of_le_of_ne Finset.card_image_le
      intro e
      exact hcd ((Finset.card_image_iff.mp e) co do' two)
    have same : (Finset.univ.image f) = s.image f := by
      ext y
      constructor
      · rintro hy
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
        by_cases hk : k = i
        · subst k
          exact Finset.mem_image.mpr ⟨j,by simp [s,hij.symm],h.symm⟩
        · exact Finset.mem_image.mpr ⟨k,by simp [s,hk],rfl⟩
      · exact fun hy => Finset.image_mono f (Finset.subset_univ _) hy
    have count := Finset.card_erase_add_one (s:=Finset.univ) (Finset.mem_univ i)
    change s.card + 1 = Finset.univ.card at count
    rw [Finset.card_univ] at count
    rw [same]
    omega
  by_cases h : a ≠ c ∧ a ≠ d
  · exact step a b hab h.1 h.2 one
  · apply step b a hab.symm _ _ one.symm <;> grind

end JaegerRectangle

namespace JaegerEdges
open Submodule
variable {F U V T : Type*} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

def edge (f : T → U) (e : T × T) := f e.1 - f e.2
def rich (F : Type*) [Field F] {U T : Type*} [AddCommGroup U] [Module F U] (f : T → U) :=
  ∀ u : U, ∃ e, edge f e ∉ span F {u}

theorem line_eq {u v : U} (hu : u ≠ 0) (hm : u ∈ span F {v}) : span F {u} = span F {v} := by
  obtain ⟨c,hc⟩ := mem_span_singleton.mp hm
  have hn : c ≠ 0 := by rintro rfl; simp_all
  apply le_antisymm (by rw [span_singleton_le_iff_mem]; exact hm)
  rw [span_singleton_le_iff_mem]
  exact mem_span_singleton.mpr ⟨c⁻¹,by rw [← hc,smul_smul,inv_mul_cancel₀ hn,one_smul]⟩

theorem rich_of_triangle (f : T → U) (a b : T × T)
    (ha : edge f a ≠ 0) (hb : edge f b ∉ span F {edge f a}) : rich F f := by
  intro u
  by_cases h : edge f a ∈ span F {u}
  · refine ⟨b,?_⟩
    rwa [← line_eq ha h]
  · exact ⟨a,h⟩

omit [Module F V] in
private theorem all_edges (f : T → U) (g : T → V) (D : Submodule F U)
    (varies : ∃ e, edge g e ≠ 0)
    (cross : ∀ e, edge g e ≠ 0 → edge f e ∈ D) (e : T × T) : edge f e ∈ D := by
  obtain ⟨a,b⟩ := e
  by_cases h : g a = g b
  · obtain ⟨⟨c,d⟩,hne⟩ := varies
    obtain ⟨k,hk⟩ : ∃ k, g a ≠ g k := by
      by_contra! same
      exact hne (sub_eq_zero.mpr ((same c).symm.trans (same d)))
    have one := cross (a,k) (sub_ne_zero.mpr hk)
    have two := cross (b,k) (sub_ne_zero.mpr (h ▸ hk))
    have hd := D.sub_mem one two
    simpa [edge,sub_sub_sub_cancel_right] using hd
  · exact cross (a,b) (sub_ne_zero.mpr h)

private theorem varies (f : T → U) (h : rich F f) : ∃ e, edge f e ≠ 0 := by
  obtain ⟨e,he⟩ := h 0
  exact ⟨e,fun hz => he (by rw [hz]; exact zero_mem _)⟩

private theorem cross_outside (f : T → U) (g : T → V) (hf : rich F f) (hg : rich F g)
    (u : U) : ∃ e, edge g e ≠ 0 ∧ edge f e ∉ span F {u} := by
  by_contra! h
  obtain ⟨e,he⟩ := hf u
  exact he (all_edges f g _ (varies g hg) h e)

/-- Two configurations each spanning at least two affine directions have
two edges whose differences are independent in both configurations. -/
theorem independent_edges (f : T → U) (g : T → V) (hf : rich F f) (hg : rich F g) :
    ∃ a b : T × T, edge f a ≠ 0 ∧ edge g a ≠ 0 ∧
      edge f b ∉ span F {edge f a} ∧ edge g b ∉ span F {edge g a} := by
  obtain ⟨a,ga,fa'⟩ := cross_outside f g hf hg 0
  have fa : edge f a ≠ 0 := fun h => fa' (by rw [h]; exact zero_mem _)
  obtain ⟨b,gb,fb⟩ := cross_outside f g hf hg (edge f a)
  by_cases good : edge g b ∈ span F {edge g a}
  · obtain ⟨c,fc,gc⟩ := cross_outside g f hg hf (edge g a)
    by_cases ca : edge f c ∈ span F {edge f a}
    · refine ⟨b,c,fun h => fb (by rw [h]; exact zero_mem _),gb,?_,?_⟩
      · intro cb
        apply fb
        rw [← line_eq fc ca,line_eq fc cb]
        exact mem_span_singleton_self _
      · rwa [line_eq gb good]
    · exact ⟨a,c,fa,ga,ca,gc⟩
  · exact ⟨a,b,fa,ga,fb,good⟩

end JaegerEdges

namespace JaegerRectangle
open JaegerEdges JaegerMoving Submodule Matrix Module
variable {F N : Type*} [Field F] [Fintype N] [DecidableEq N]

private theorem rich_coordinates {P T : Type*} [Fintype P] [DecidableEq P]
    (f : T → P → F) (label : P → T) (c : P → F) (nz : ∀ i, c i ≠ 0)
    (atLabel : ∀ i k, f (label i) k = if i = k then c i else 0)
    (three : 2 < Fintype.card P) : rich F f := by
  obtain ⟨i,j,k,hij,hik,hjk⟩ := Fintype.two_lt_card_iff.mp three
  apply rich_of_triangle f (label i,label j) (label i,label k)
  · intro h
    have eqn := congrFun h i
    simp [edge,atLabel,hij.symm,nz] at eqn
  · intro h
    obtain ⟨a,ha⟩ := mem_span_singleton.mp h
    have h := congrFun ha k
    simp [edge,atLabel,hik,hjk,nz] at h

abbrev Label (A : Matrix N N F) (v : N → F) := Moving v ⊕ Moving (A.mulVec v)
noncomputable def normal (A : Matrix N N F) (v : N → F) : Label A v → Module.Dual F (N → F)
  | .inl i => (v i)⁻¹ • LinearMap.proj i.val
  | .inr j => (A.mulVec v j)⁻¹ • (LinearMap.proj j.val).comp A.mulVecLin

omit [DecidableEq N] in
theorem normal_at_v (A : Matrix N N F) (v : N → F) (e : Label A v) : normal A v e v = 1 := by
  cases e with
  | inl i => exact inv_mul_cancel₀ i.property
  | inr j => exact inv_mul_cancel₀ j.property

noncomputable def inputView (A : Matrix N N F) (v : N → F) (e : Label A v) (k : Moving v) : F :=
  normal A v e (Pi.single k.val 1)
noncomputable def outputView (A B : Matrix N N F) (v : N → F)
    (e : Label A v) (l : Moving (A.mulVec v)) : F :=
  normal A v e (B.mulVec (Pi.single l.val 1))

theorem rich_input [DecidableEq F] (A : Matrix N N F) (v : N → F) (three : 2 < Fintype.card (Moving v)) :
    rich F (inputView A v) := by
  classical
  apply rich_coordinates (inputView A v) Sum.inl (fun i : Moving v => (v i)⁻¹)
    (fun i => inv_ne_zero i.property) _ three
  intro i k
  change (v i)⁻¹ * (Pi.single k.val (1 : F) : N → F) i.val = _
  by_cases h : i = k
  · subst k
    simp
  · have ne : i.val ≠ k.val := fun e => h (Subtype.ext e)
    simp [h,Pi.single_eq_of_ne ne]

theorem rich_output [DecidableEq F] (A B : Matrix N N F) (hAB : A*B=1) (v : N → F)
    (three : 2 < Fintype.card (Moving (A.mulVec v))) : rich F (outputView A B v) := by
  classical
  apply rich_coordinates (outputView A B v) Sum.inr (fun j : Moving (A.mulVec v) => (A.mulVec v j)⁻¹)
    (fun j => inv_ne_zero j.property) _ three
  intro i k
  change (A.mulVec v i)⁻¹ * A.mulVec (B.mulVec (Pi.single k.val 1)) i.val = _
  rw [Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]
  by_cases h : i = k
  · subst k
    simp
  · have ne : i.val ≠ k.val := fun e => h (Subtype.ext e)
    simp [h,Pi.single_eq_of_ne ne]

end JaegerRectangle

namespace JaegerRectangle
open JaegerEdges JaegerMoving Submodule Matrix Module Finset
variable {F N : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype N] [DecidableEq N]

private def staticProj (v : N → F) : (N → F) →ₗ[F] ({i : N // v i = 0} → F) :=
  LinearMap.pi fun i => LinearMap.proj i.val
omit [Fintype F] [Fintype N] [DecidableEq N] in
private theorem static_sur (v : N → F) : Function.Surjective (staticProj v) := by
  intro y
  exact ⟨fun k => if h : v k = 0 then y ⟨k,h⟩ else 0,funext fun k => dif_pos k.property⟩
omit [Fintype F] [DecidableEq F] [Fintype N] [DecidableEq N] in
private theorem static_v (v : N → F) : staticProj v v = 0 := funext fun k => k.property
omit [Fintype F] [DecidableEq F] [Fintype N] in
private theorem static_single (v : N → F) (k : Moving v) : staticProj v (Pi.single k.val 1) = 0 := by
  funext l
  change (Pi.single k.val 1 : N → F) l.val = 0
  apply Pi.single_eq_of_ne
  intro eqn
  exact k.property (eqn ▸ l.property)

omit [Fintype F] [DecidableEq F] in
private theorem shift_nonzero {x v t : F} (hv : v ≠ 0) (ht : -(v⁻¹*x) ≠ t) :
    x + t*v ≠ 0 := by
  intro hz
  apply ht
  rw [← div_eq_inv_mul,← neg_div]
  exact (div_eq_iff hv).mpr (neg_eq_of_add_eq_zero_right hz)

private theorem lift_line {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (v x : Fin n → F)
    (a b : Label A v × Label A v)
    (few : Fintype.card (Moving v) + Fintype.card (Moving (A.mulVec v)) ≤ Fintype.card F + 1)
    (fa : edge (inputView A v) a ≠ 0)
    (fb : edge (inputView A v) b ∉ span F {edge (inputView A v) a})
    (aEq : normal A v a.1 x = normal A v a.2 x)
    (bEq : normal A v b.1 x = normal A v b.2 x)
    (fixX : ∀ k : {k // v k = 0}, x k.val ≠ 0)
    (fixY : ∀ k : {k // A.mulVec v k = 0}, A.mulVec x k.val ≠ 0) :
    ∃ x y, (∀ k, x k ≠ 0) ∧ (∀ k, y k ≠ 0) ∧ A.mulVec x = y := by
  classical
  let w := A.mulVec v
  let f := inputView A v
  let y := A.mulVec x
  let bad (e : Label A v) := -(normal A v e x)
  have badA : bad a.1 = bad a.2 := congrArg Neg.neg aEq
  have badB : bad b.1 = bad b.2 := congrArg Neg.neg bEq
  have distinctA : a.1 ≠ a.2 := by intro eqn; apply fa; simp [edge,eqn]
  have distinctB : b.1 ≠ b.2 := by intro eqn; apply fb; simp [edge,eqn]
  have different : ¬ ((a.1=b.1 ∧ a.2=b.2) ∨ (a.1=b.2 ∧ a.2=b.1)) := by
    rintro (⟨e₁,e₂⟩|⟨e₁,e₂⟩)
    · apply fb
      simp [edge,e₁,e₂]
    · apply fb
      have hn := (span F {edge f a}).neg_mem (mem_span_singleton_self _)
      simpa [edge,e₁,e₂] using hn
  have bound := two_repetitions bad a.1 a.2 b.1 b.2 distinctA distinctB different badA badB
  have card : Fintype.card (Label A v) = Fintype.card (Moving v) + Fintype.card (Moving w) :=
    Fintype.card_sum
  have limited : (univ.image bad).card + 2 ≤ Fintype.card F + 1 := bound.trans (by rw [card]; exact few)
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.image bad).card < (univ : Finset F).card by rw [card_univ]; omega)
  have miss (e : Label A v) : bad e ≠ t := fun he => ht (mem_image.mpr ⟨e,mem_univ _,he⟩)
  refine ⟨x + t • v,y + t • w,?_,?_,by rw [Matrix.mulVec_add,Matrix.mulVec_smul]⟩
  · intro k
    by_cases h : v k = 0
    · have nonzero : x k ≠ 0 := fixX ⟨k,h⟩
      simpa [h] using nonzero
    · exact shift_nonzero h (miss (.inl ⟨k,h⟩))
  · intro k
    by_cases h : w k = 0
    · have nonzero : y k ≠ 0 := fixY ⟨k,h⟩
      simpa [h] using nonzero
    · exact shift_nonzero h (miss (.inr ⟨k,h⟩))

set_option maxHeartbeats 1200000 in
/-- Two coincidences of forbidden line parameters remove a direction whose
two supports both have at least three entries and total at most q+1. -/
theorem transfer_rectangle {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) (hAB : A*B=1)
    (v : Fin n → F) (hi : 2 < Fintype.card (Moving v)) (ho : 2 < Fintype.card (Moving (A.mulVec v)))
    (few : Fintype.card (Moving v) + Fintype.card (Moving (A.mulVec v)) ≤ Fintype.card F + 1)
    (smaller : ∀ m < n, ∀ M : Matrix (Fin m) (Fin m) F, IsUnit M.det →
      ∃ x y, (∀ k, x k ≠ 0) ∧ (∀ k, y k ≠ 0) ∧ M.mulVec x = y) :
    ∃ x y, (∀ k, x k ≠ 0) ∧ (∀ k, y k ≠ 0) ∧ A.mulVec x = y := by
  classical
  let w := A.mulVec v
  let f := inputView A v
  let g := outputView A B v
  obtain ⟨a,b,fa,ga,fb,gb⟩ := independent_edges f g (rich_input A v hi) (rich_output A B hAB v ho)
  let L := normal A v a.1 - normal A v a.2
  let D := normal A v b.1 - normal A v b.2
  have lv : L v = 0 := by simp [L,normal_at_v]
  have dv : D v = 0 := by simp [D,normal_at_v]
  obtain ⟨i,_,_,_,_,_⟩ := Fintype.two_lt_card_iff.mp hi
  let K : Module.Dual F (Fin n → F) := LinearMap.proj i.val
  have kv : K v ≠ 0 := i.property
  let inc := includeSlice L D K
  let X := (staticProj v).comp inc
  let Y := ((staticProj w).comp A.mulVecLin).comp inc
  have sx : Function.Surjective X := preserve (staticProj v) (static_sur v) L D K
    (fun k : Moving v => Pi.single k.val 1) (static_single v) v (static_v v) lv dv kv fa fb
  have right (y : Fin n → F) : A.mulVec (B.mulVec y) = y := by
    rw [Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]
  have sa : Function.Surjective A.mulVecLin := fun y => ⟨B.mulVec y,right y⟩
  have sy : Function.Surjective Y := preserve ((staticProj w).comp A.mulVecLin)
    ((static_sur w).comp sa) L D K (fun l : Moving w => B.mulVec (Pi.single l.val 1))
    (fun l => by change staticProj w (A.mulVec (B.mulVec _)) = 0; rw [right]; exact static_single w l)
    v (static_v w) lv dv kv ga gb
  have proper : LinearMap.ker L ≠ ⊤ := by
    intro h
    apply fa
    funext k
    change L (Pi.single k.val 1) = 0
    exact (show Pi.single k.val 1 ∈ LinearMap.ker L by rw [h]; exact Submodule.mem_top)
  have dim : finrank F (slice L D K) < n := by
    have h := (Submodule.finrank_le (slice L D K)).trans_lt (Submodule.finrank_lt proper)
    simpa using h
  obtain ⟨u,hx,hy⟩ := avoid_surjective (F:=F) (U:=slice L D K)
    (I:={k // v k = 0}) (J:={k // w k = 0}) X Y sx sy (smaller _ dim)
  let x := inc u
  exact lift_line A v x a b few fa fb
    (sub_eq_zero.mp (show L x = 0 from u.val.property))
    (sub_eq_zero.mp (show D x = 0 from u.property.1)) hx hy

end JaegerRectangle

namespace JaegerMatrix
open JaegerCounting JaegerMoment Finset Matrix

theorem rectangle {n} (A : Mat n) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < n, Good m) : Valid n (W A) (V A) (.zero false 3 3) := by
  apply zero_valid
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hm
  have eqn := (Finset.mem_filter.mp hm).2
  change ((supportPositions x).card,(supportPositions (A.mulVec x)).card) = (3,3) at eqn
  obtain ⟨hx,hy⟩ := Prod.mk.inj eqn
  have cx : Fintype.card (JaegerMoving.Moving x) = 3 := by
    simpa [JaegerMoving.Moving,Fintype.card_subtype,supportPositions] using hx
  have cy : Fintype.card (JaegerMoving.Moving (A.mulVec x)) = 3 := by
    simpa [JaegerMoving.Moving,Fintype.card_subtype,supportPositions] using hy
  apply no
  exact JaegerRectangle.transfer_rectangle A A⁻¹ (Matrix.mul_nonsing_inv A ha) x
    (by omega) (by omega) (by simp [cx,cy,ZMod.card]) smaller

end JaegerMatrix

namespace JaegerPivotRank
open JaegerPivot
variable {n : ℕ}
open Finset Matrix Module JaegerMoment

def values (A : Matrix (Fin n) (Fin n) F) (x : (Fin n) → F) : (Fin n ⊕ Fin n) → F := Sum.elim x (A.mulVec x)
def nzSet {I : Type*} [Fintype I] (x : I → F) : Finset I := univ.filter fun i => x i ≠ 0

private theorem pencil_kills (A : Matrix (Fin n) (Fin n) F) (v : (Fin n) → F) :
    let S := nzSet v; let T := nzSet (A.mulVec v)
    (pencil A S T 0 1).mulVec v = 0 := by
  classical
  funext i
  change (∑ j, (A i j * (mark (nzSet v) 0 j + 1*mark (nzSet (A.mulVec v)) 0 i))*v j)=0
  have identity (j : (Fin n)) : A i j * (mark (nzSet v) 0 j + 1*mark (nzSet (A.mulVec v)) 0 i)*v j =
      mark (nzSet (A.mulVec v)) 0 i * (A i j * v j) := by
    by_cases hz : v j = 0 <;> simp [hz,mark,nzSet]
  simp_rw [identity]
  rw [← mul_sum]
  change mark (nzSet (A.mulVec v)) 0 i * (A.mulVec v i) = 0
  by_cases hi : A.mulVec v i = 0 <;> simp [hi,mark,nzSet]

theorem pencil_singular (A : Matrix (Fin n) (Fin n) F) (v : (Fin n) → F) (hv : v ≠ 0) :
    (pencil A (nzSet v) (nzSet (A.mulVec v)) 0 1).det = 0 := by
  let M := pencil A (nzSet v) (nzSet (A.mulVec v)) 0 1
  by_contra h
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  have hz : M.mulVec v = 0 := pencil_kills A v
  apply hv
  calc
    _ = (M⁻¹*M).mulVec v := by rw [M.nonsing_inv_mul hu,one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec,hz,mulVec_zero]

def projection (A : Matrix (Fin n) (Fin n) F) (K : Finset (Fin n ⊕ Fin n)) : ((Fin n) → F) →ₗ[F] (K → F) where
  toFun x k := values A x k.val
  map_add' x y := by funext k; obtain ⟨i,hi⟩ := k; cases i <;> simp [values,Matrix.mulVec_add]
  map_smul' c x := by funext k; obtain ⟨i,hi⟩ := k; cases i <;> simp [values,Matrix.mulVec_smul]

theorem mask_val (A : Matrix (Fin n) (Fin n) F) (K : Finset (Fin n ⊕ Fin n)) (u : (Fin n ⊕ Fin n) → F) (j : (Fin n ⊕ Fin n)) :
    (mask A K).mulVec u j =
    if j ∈ K then values A (u ∘ Sum.inr) j else values A (u ∘ Sum.inl) j := by
  classical
  by_cases hj : j ∈ K
  · rw [if_pos hj]
    change dotProduct (if j ∈ K then (rightRows A) j else (leftRows A) j) u = _
    rw [if_pos hj]
    change (rightRows A).mulVec u j = _
    rw [rightRows,fromBlocks_mulVec]; simp [values]
  · rw [if_neg hj]
    change dotProduct (if j ∈ K then (rightRows A) j else (leftRows A) j) u = _
    rw [if_neg hj]
    change (leftRows A).mulVec u j = _
    rw [leftRows,fromBlocks_mulVec]; simp [values]

theorem projection_bijective (A : Matrix (Fin n) (Fin n) F) (K : Finset (Fin n ⊕ Fin n)) (h : (mask A K).det ≠ 0) :
    Function.Bijective (projection A K) ∧ Function.Bijective (projection A Kᶜ) := by
  classical
  let M := mask A K
  have unit : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  have inj : Function.Injective M.mulVec := by
    intro x y eqn
    have hh := congrArg M⁻¹.mulVec eqn
    rwa [mulVec_mulVec,mulVec_mulVec,M.nonsing_inv_mul unit,one_mulVec,one_mulVec] at hh
  have onto : Function.Surjective M.mulVec := fun y => ⟨M⁻¹.mulVec y,by
    rw [mulVec_mulVec,M.mul_nonsing_inv unit,one_mulVec]⟩
  have rightEq (x : (Fin n) → F) (i : (Fin n ⊕ Fin n)) : M.mulVec (Sum.elim 0 x) i =
      if i ∈ K then values A x i else 0 := by
    rw [mask_val]
    simp [values]
  have leftEq (x : (Fin n) → F) (i : (Fin n ⊕ Fin n)) : M.mulVec (Sum.elim x 0) i =
      if i ∈ K then 0 else values A x i := by
    rw [mask_val]
    simp [values]
  constructor
  · constructor
    · intro x y eqn
      have e : M.mulVec (Sum.elim 0 x) = M.mulVec (Sum.elim 0 y) := by
        funext i; rw [rightEq,rightEq]; split_ifs with hi
        · exact congrFun eqn ⟨i,hi⟩
        · rfl
      exact funext fun i => congrFun (inj e) (.inr i)
    · intro y
      obtain ⟨w,hw⟩ := onto (fun i => if hi : i ∈ K then y ⟨i,hi⟩ else 0)
      refine ⟨w ∘ Sum.inr,funext fun i => ?_⟩
      have eqn := congrFun hw i.val
      simpa [M,mask_val,i.property,projection] using eqn
  · constructor
    · intro x y eqn
      have e : M.mulVec (Sum.elim x 0) = M.mulVec (Sum.elim y 0) := by
        funext i; rw [leftEq,leftEq]; split_ifs with hi
        · rfl
        · exact congrFun eqn ⟨i,mem_compl.mpr hi⟩
      exact funext fun i => congrFun (inj e) (.inl i)
    · intro y
      obtain ⟨w,hw⟩ := onto (fun i => if hi : i ∈ Kᶜ then y ⟨i,hi⟩ else 0)
      refine ⟨w ∘ Sum.inl,funext fun i => ?_⟩
      have eqn := congrFun hw i.val
      simpa [M,mask_val,i.property,mem_compl.mp i.property,projection] using eqn

end JaegerPivotRank

namespace JaegerPivotRank
open JaegerPivot
variable {n : ℕ}
open Finset Matrix Module JaegerMoving

private theorem marked {A : Matrix (Fin n) (Fin n) F} (v : (Fin n) → F) (i : (Fin n ⊕ Fin n)) :
    i ∈ (nzSet v).disjSum (nzSet (A.mulVec v)) ↔ values A v i ≠ 0 := by
  cases i <;> simp [values,nzSet]

private theorem moving_reindex {A : Matrix (Fin n) (Fin n) F} (v : (Fin n) → F) (K : Finset (Fin n ⊕ Fin n)) (e : (Fin n) ≃ K) :
    Fintype.card (Moving (fun i => values A v (e i).val)) =
      (K ∩ (nzSet v).disjSum (nzSet (A.mulVec v))).card := by
  classical
  let red := (nzSet v).disjSum (nzSet (A.mulVec v))
  let eqv : Moving (fun i => values A v (e i).val) ≃ (K ∩ red : Finset (Fin n ⊕ Fin n)) := {
    toFun := fun i => ⟨(e i.val).val,mem_inter.mpr ⟨(e i.val).property,(marked v _).mpr i.property⟩⟩
    invFun := fun j => ⟨e.symm ⟨j.val,(mem_inter.mp j.property).1⟩,by
      simpa using (marked v _).mp (mem_inter.mp j.property).2⟩
    left_inv := fun i => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun j => Subtype.ext (by simp) }
  exact (Fintype.card_congr eqv).trans (Fintype.card_coe _)

private theorem split_card {I : Type*} [Fintype I] [DecidableEq I] (K R : Finset I) :
    (K ∩ R).card + (Kᶜ ∩ R).card = R.card := by
  have sub : Kᶜ ∩ R = R \ K := by ext; simp; tauto
  rw [sub,inter_comm,card_inter_add_card_sdiff]

set_option maxHeartbeats 1200000 in
theorem pivot_transfer (A : Matrix (Fin n) (Fin n) F) (ha : IsUnit A.det) (v : (Fin n) → F)
    (pat : pattern (nzSet v).card (nzSet (A.mulVec v)).card)
    (dim : 7 ≤ n) (smaller : ∀ m < n, JaegerMatrix.Good m) : JaegerMatrix.Witness A := by
  classical
  let S := nzSet v
  let T := nzSet (A.mulVec v)
  have hv : v ≠ 0 := by
    intro heq
    have hz : (nzSet v).card = 0 := by simp [nzSet,heq]
    unfold pattern at pat
    omega
  obtain ⟨K,hbal,hdet⟩ := exists_balanced_mask A S T pat dim ha (pencil_singular A v hv)
  obtain ⟨bijK,bijC⟩ := projection_bijective A K hdet
  let RX := LinearEquiv.ofBijective (projection A K) bijK
  let RY := LinearEquiv.ofBijective (projection A Kᶜ) bijC
  let e : (Fin n) ≃ K := Fintype.equivOfCardEq (by
    simpa only [finrank_fintype_fun_eq_card] using RX.finrank_eq)
  let f : (Fin n) ≃ (Kᶜ : Finset (Fin n ⊕ Fin n)) := Fintype.equivOfCardEq (by
    simpa only [finrank_fintype_fun_eq_card] using RY.finrank_eq)
  let X := RX.trans (LinearEquiv.funCongrLeft F F e)
  let Y := RY.trans (LinearEquiv.funCongrLeft F F f)
  let L := X.symm.trans Y
  let B := L.toLinearMap.toMatrix'
  have bval (x : (Fin n) → F) : B.mulVec x = L x := L.toLinearMap.toMatrix'_mulVec x
  have bu : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (fun x y h => L.injective (by simpa only [bval] using h)))
  have link (x : (Fin n) → F) : B.mulVec (X x) = Y x := by rw [bval]; simp [L]
  have xm : Fintype.card (Moving (X v)) = target S.card T.card :=
    (moving_reindex v K e).trans hbal
  have ym : Fintype.card (Moving (B.mulVec (X v))) = (Kᶜ ∩ S.disjSum T).card := by
    rw [link]; exact moving_reindex v Kᶜ f
  have parts : (K ∩ S.disjSum T).card + (Kᶜ ∩ S.disjSum T).card = S.card + T.card := by
    exact (split_card K (S.disjSum T)).trans (card_disjSum S T)
  have endpoints : (Fintype.card (Moving (X v))=2 ∧
      Fintype.card (Moving (B.mulVec (X v)))=3) ∨
      (Fintype.card (Moving (X v))=3 ∧ Fintype.card (Moving (B.mulVec (X v)))=3) := by
    change pattern S.card T.card at pat
    unfold pattern at pat
    unfold target at xm hbal
    omega
  have win : JaegerMatrix.Witness B := by
    rcases endpoints with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · apply JaegerMoving.transfer_collision B B⁻¹ (B.mul_nonsing_inv bu) (X v)
      · simp [h1,h2,ZMod.card,F]
      · simp [h1,h2]
      · exact smaller
    · apply JaegerRectangle.transfer_rectangle B B⁻¹ (B.mul_nonsing_inv bu) (X v)
          (by omega) (by omega) _ smaller
      simp [h1,h2,ZMod.card,F]
  obtain ⟨x,y,hx,hy,hxy⟩ := win
  let u := X.symm x
  have xu : X u = x := X.apply_symm_apply x
  have yu : Y u = y := by rw [← link,xu,hxy]
  have allnz (j : (Fin n ⊕ Fin n)) : values A u j ≠ 0 := by
    by_cases hj : j ∈ K
    · obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
      have eqn := congrFun xu i
      change values A u (e i).val = x i at eqn
      rw [hi] at eqn
      exact fun hz => hx i (eqn.symm.trans hz)
    · obtain ⟨i,hi⟩ := f.surjective ⟨j,mem_compl.mpr hj⟩
      have eqn := congrFun yu i
      change values A u (f i).val = y i at eqn
      rw [hi] at eqn
      exact fun hz => hy i (eqn.symm.trans hz)
  exact ⟨u,_,fun i => allnz (.inl i),fun i => allnz (.inr i),rfl⟩

end JaegerPivotRank

namespace JaegerCounting

def allowed (n : ℕ) : Rule → Bool
  | .marg _ _ _ => true
  | .moment _ s t => decide (s + t ≤ n)
  | .zero d i j => decide (¬ (i = 0 ↔ j = 0) ∨ (d = false ∧
      (i = n ∧ j = n ∨ 0 < (i + j) ∧ (i + j) < 5 ∨ (i + j) ≤ 5 ∧ (i + j) < (i * j))) ∨
      d = true ∧ ((i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2)))

def verified (n : ℕ) (c : Certificate) : Bool :=
  check n c && c.all (fun z => allowed n z.2)

def cert1 : Certificate := [
  (-1, .marg false false 1),
  (1, .zero false 1 0),
  (1, .zero false 1 1)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem checked1 : verified 1 cert1 = true := by decide +kernel

def cert2 : Certificate := [
  (-1, .marg false false 2),
  (1, .zero false 2 0),
  (1, .zero false 2 1),
  (1, .zero false 2 2)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem checked2 : verified 2 cert2 = true := by decide +kernel

def cert3 : Certificate := [
  (-1, .marg false false 1),
  (1, .zero false 1 0),
  (1, .zero false 1 1),
  (1, .zero false 1 2),
  (1, .zero false 1 3)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem checked3 : verified 3 cert3 = true := by decide +kernel

def cert4 : Certificate := [
  (34, .marg false false 0),
  (30, .marg false true 0),
  (10, .zero false 0 1),
  (-2, .marg false false 1),
  (20, .zero false 1 0),
  (35, .zero false 1 1),
  (20, .zero false 1 2),
  (5, .zero false 1 3),
  (2, .marg false false 2),
  (20, .zero false 2 1),
  (10, .zero false 2 2),
  (6, .marg false false 3),
  (5, .zero false 3 1),
  (-10, .marg false true 4),
  (10, .zero false 4 4),
  (4, .moment false 1 0),
  (-5, .moment false 1 1)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem checked4 : verified 4 cert4 = true := by decide +kernel

def cert5 : Certificate := [
  (53011, .marg false false 0),
  (58209, .marg false true 0),
  (6375, .zero false 0 1),
  (-330, .marg false false 1),
  (-1194, .marg false true 1),
  (28000, .zero false 1 1),
  (10400, .zero false 1 2),
  (2600, .zero false 1 3),
  (-46, .marg false false 2),
  (-597, .marg false true 2),
  (10400, .zero false 2 1),
  (2425, .zero false 2 2),
  (238, .marg false false 3),
  (2600, .zero false 3 1),
  (522, .marg false false 4),
  (597, .marg false true 4),
  (-1194, .marg false false 5),
  (-806, .marg false true 5),
  (2000, .zero false 5 5),
  (60000, .zero true 0 2),
  (60000, .zero true 2 0),
  (597, .moment false 0 1),
  (284, .moment false 1 0),
  (-1825, .moment false 1 1),
  (1650, .moment false 1 2),
  (-1150, .moment false 1 3),
  (1650, .moment false 2 1),
  (-1200, .moment false 2 2),
  (-1150, .moment false 3 1)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem checked5 : verified 5 cert5 = true := by decide +kernel

def cert6 : Certificate := [
  (3738888, .marg false false 0),
  (3026760, .marg false true 0),
  (87970, .marg false false 1),
  (82320, .marg false true 1),
  (804000, .zero false 1 1),
  (240000, .zero false 1 2),
  (71250, .zero false 1 3),
  (-4948, .marg false false 2),
  (-9120, .marg false true 2),
  (240000, .zero false 2 1),
  (25500, .zero false 2 2),
  (-1866, .marg false false 3),
  (-4560, .marg false true 3),
  (71250, .zero false 3 1),
  (1216, .marg false false 4),
  (4298, .marg false false 5),
  (4560, .marg false true 5),
  (-9120, .marg false false 6),
  (-7380, .marg false true 6),
  (16500, .zero false 6 6),
  (1845000, .zero true 0 2),
  (1845000, .zero true 2 0),
  (4560, .moment false 0 1),
  (3082, .moment false 1 0),
  (-16500, .moment false 1 1),
  (16500, .moment false 1 2),
  (-15750, .moment false 1 3),
  (13500, .moment false 1 4),
  (16500, .moment false 2 1),
  (-16500, .moment false 2 2),
  (15000, .moment false 2 3),
  (-15750, .moment false 3 1),
  (15000, .moment false 3 2),
  (13500, .moment false 4 1),
  (56250, .moment true 1 5),
  (10500, .moment true 2 4),
  (10875, .moment true 3 3),
  (10500, .moment true 4 2),
  (56250, .moment true 5 1)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem checked6 : verified 6 cert6 = true := by decide +kernel

def cert7 : Certificate := [
  (358652530, .marg false false 0),
  (504304306, .marg false true 0),
  (11206399, .marg false false 1),
  (11236514, .marg false true 1),
  (72125000, .zero false 1 1),
  (19937500, .zero false 1 2),
  (7078125, .zero false 1 3),
  (-302232, .marg false false 2),
  (-268778, .marg false true 2),
  (19937500, .zero false 2 1),
  (875000, .zero false 2 2),
  (-201488, .marg false false 3),
  (-164695, .marg false true 3),
  (7078125, .zero false 3 1),
  (-100744, .marg false false 4),
  (-60612, .marg false true 4),
  (43471, .marg false true 5),
  (100744, .marg false false 6),
  (147554, .marg false true 6),
  (-251637, .marg false false 7),
  (-201488, .marg false true 7),
  (453125, .zero false 7 7),
  (254625000, .zero true 0 2),
  (254625000, .zero true 2 0),
  (104083, .moment false 0 1),
  (100744, .moment false 1 0),
  (-453125, .moment false 1 1),
  (453125, .moment false 1 2),
  (-453125, .moment false 1 3),
  (453125, .moment false 1 4),
  (-359375, .moment false 1 5),
  (453125, .moment false 2 1),
  (-453125, .moment false 2 2),
  (453125, .moment false 2 3),
  (-453125, .moment false 2 4),
  (265625, .moment false 2 5),
  (-453125, .moment false 3 1),
  (453125, .moment false 3 2),
  (-453125, .moment false 3 3),
  (453125, .moment false 3 4),
  (453125, .moment false 4 1),
  (-453125, .moment false 4 2),
  (453125, .moment false 4 3),
  (-359375, .moment false 5 1),
  (265625, .moment false 5 2),
  (312500, .moment true 1 5),
  (2156250, .moment true 1 6),
  (34375, .moment true 2 4),
  (87500, .moment true 3 3),
  (34375, .moment true 4 2),
  (312500, .moment true 5 1),
  (2156250, .moment true 6 1)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem checked7 : verified 7 cert7 = true := by decide +kernel

def cert8 : Certificate := [
  (58827583060, .marg false false 0),
  (48574539180, .marg false true 0),
  (1940828948, .marg false false 1),
  (1953693844, .marg false true 1),
  (10605468750, .zero false 1 1),
  (3490625000, .zero false 1 2),
  (1067734375, .zero false 1 3),
  (-10862664, .marg false false 2),
  (-1213992, .marg false true 2),
  (3490625000, .zero false 2 1),
  (686250000, .zero false 2 2),
  (114843750, .zero false 2 3),
  (-7241776, .marg false false 3),
  (-809328, .marg false true 3),
  (1067734375, .zero false 3 1),
  (114843750, .zero false 3 2),
  (-3620888, .marg false false 4),
  (-404664, .marg false true 4),
  (3620888, .marg false false 6),
  (404664, .marg false true 6),
  (7241776, .marg false false 7),
  (809328, .marg false true 7),
  (-7887336, .marg false false 8),
  (-17536008, .marg false true 8),
  (18750000, .zero false 8 8),
  (42315000000, .zero true 0 2),
  (42315000000, .zero true 2 0),
  (6673344, .moment false 0 0),
  (404664, .moment false 0 1),
  (3620888, .moment false 1 0),
  (-18750000, .moment false 1 1),
  (18750000, .moment false 1 2),
  (-18750000, .moment false 1 3),
  (18750000, .moment false 1 4),
  (-18750000, .moment false 1 5),
  (20156250, .moment false 1 6),
  (18750000, .moment false 2 1),
  (-18750000, .moment false 2 2),
  (18750000, .moment false 2 3),
  (-18750000, .moment false 2 4),
  (18750000, .moment false 2 5),
  (-18750000, .moment false 3 1),
  (18750000, .moment false 3 2),
  (-18187500, .moment false 3 3),
  (16500000, .moment false 3 4),
  (18750000, .moment false 4 1),
  (-18750000, .moment false 4 2),
  (16500000, .moment false 4 3),
  (-18750000, .moment false 5 1),
  (18750000, .moment false 5 2),
  (20156250, .moment false 6 1),
  (473828125, .moment true 1 7),
  (14062500, .moment true 2 6),
  (13125000, .moment true 3 5),
  (9750000, .moment true 4 4),
  (13125000, .moment true 5 3),
  (14062500, .moment true 6 2),
  (473828125, .moment true 7 1)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem checked8 : verified 8 cert8 = true := by decide +kernel

def cert9 : Certificate := [
  (436988256204, .marg false false 0),
  (282680379108, .marg false true 0),
  (57875000000, .zero false 0 1),
  (17817036420, .marg false false 1),
  (17930263840, .marg false true 1),
  (212318750000, .zero false 1 0),
  (237911718750, .zero false 1 1),
  (84354687500, .zero false 1 2),
  (20970312500, .zero false 1 3),
  (-168245864, .marg false false 2),
  (-77663928, .marg false true 2),
  (84354687500, .zero false 2 1),
  (24909765625, .zero false 2 2),
  (4157421875, .zero false 2 3),
  (-126184398, .marg false false 3),
  (-58247946, .marg false true 3),
  (20970312500, .zero false 3 1),
  (4157421875, .zero false 3 2),
  (-84122932, .marg false false 4),
  (-38831964, .marg false true 4),
  (-42061466, .marg false false 5),
  (-19415982, .marg false true 5),
  (42061466, .marg false false 7),
  (19415982, .marg false true 7),
  (84122932, .marg false false 8),
  (38831964, .marg false true 8),
  (-166784352, .marg false false 9),
  (-234720804, .marg false true 9),
  (292968750, .zero false 9 9),
  (360656250000, .marg true false 0),
  (360656250000, .marg true true 0),
  (4113323437500, .zero true 0 2),
  (5843750000, .marg true false 1),
  (5843750000, .marg true true 1),
  (148040625000, .zero true 1 2),
  (4113323437500, .zero true 2 0),
  (148040625000, .zero true 2 1),
  (171875000, .marg true false 3),
  (171875000, .marg true true 3),
  (108536406, .moment false 0 0),
  (19415982, .moment false 0 1),
  (42061466, .moment false 1 0),
  (-292968750, .moment false 1 1),
  (292968750, .moment false 1 2),
  (-292968750, .moment false 1 3),
  (292968750, .moment false 1 4),
  (-292968750, .moment false 1 5),
  (292968750, .moment false 1 6),
  (110156250, .moment false 1 7),
  (292968750, .moment false 2 1),
  (-292968750, .moment false 2 2),
  (292968750, .moment false 2 3),
  (-292968750, .moment false 2 4),
  (292968750, .moment false 2 5),
  (-251953125, .moment false 2 6),
  (747656250, .moment false 2 7),
  (-292968750, .moment false 3 1),
  (292968750, .moment false 3 2),
  (-291796875, .moment false 3 3),
  (288281250, .moment false 3 4),
  (-281250000, .moment false 3 5),
  (146484375, .moment false 3 6),
  (292968750, .moment false 4 1),
  (-292968750, .moment false 4 2),
  (288281250, .moment false 4 3),
  (-274218750, .moment false 4 4),
  (253906250, .moment false 4 5),
  (-292968750, .moment false 5 1),
  (292968750, .moment false 5 2),
  (-281250000, .moment false 5 3),
  (253906250, .moment false 5 4),
  (292968750, .moment false 6 1),
  (-251953125, .moment false 6 2),
  (146484375, .moment false 6 3),
  (110156250, .moment false 7 1),
  (747656250, .moment false 7 2),
  (-171875000, .moment true 1 6),
  (1203125000, .moment true 1 7),
  (171875000, .moment true 2 6),
  (50781250, .moment true 4 4),
  (-171875000, .moment true 6 1),
  (171875000, .moment true 6 2),
  (1203125000, .moment true 7 1)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem checked9 : verified 9 cert9 = true := by decide +kernel

end JaegerCounting

namespace JaegerCounting

def allowedPivot (n : ℕ) (r : Rule) : Bool := allowed n r ||
  match r with
  | .zero false i j => decide ((i=3 ∧ j=3) ∨ JaegerPivot.pattern i j)
  | _ => false

def pivotData11 : Certificate := [
  (458940598960081753234, .marg false false 0),
  (536440951872958781250, .marg false true 0),
  (4904315857744993847, .marg false false 1),
  (4895076447548984375, .marg false true 1),
  (125584372898146093750, .zero false 1 1),
  (47370988610509812500, .zero false 1 2),
  (23530310693535515625, .zero false 1 3),
  (47370988610509812500, .zero false 2 1),
  (9113849242652306250, .zero false 2 2),
  (2371387867637600000, .zero false 2 3),
  (-2502340261419232, .marg false false 3),
  (23530310693535515625, .zero false 3 1),
  (2371387867637600000, .zero false 3 2),
  (125257326675468750, .zero false 3 3),
  (-2478279297367124, .marg false false 4),
  (-1732389411751776, .marg false false 5),
  (-866194705875888, .marg false false 6),
  (866194705875888, .marg false false 8),
  (1732389411751776, .marg false false 9),
  (2598584117627664, .marg false false 10),
  (-5996467217902698, .marg false false 11),
  (-9461246041406250, .marg false true 11),
  (9461246041406250, .zero false 11 11),
  (206044554818097187500, .marg true false 0),
  (203412886874897875000, .marg true true 0),
  (2220287276419985128125, .zero true 0 2),
  (49071650322581578125, .zero true 1 2),
  (2213444939767666915625, .zero true 2 0),
  (49071650322581578125, .zero true 2 1),
  (10336361689106250, .marg true false 3),
  (10336361689106250, .marg true true 3),
  (5996467217902698, .moment false 0 0),
  (866194705875888, .moment false 1 0),
  (-9461246041406250, .moment false 1 1),
  (9461246041406250, .moment false 1 2),
  (-9461246041406250, .moment false 1 3),
  (9461246041406250, .moment false 1 4),
  (-9461246041406250, .moment false 1 5),
  (9461246041406250, .moment false 1 6),
  (-9461246041406250, .moment false 1 7),
  (9461246041406250, .moment false 1 8),
  (192737240083390625, .moment false 1 9),
  (9461246041406250, .moment false 2 1),
  (-9461246041406250, .moment false 2 2),
  (9461246041406250, .moment false 2 3),
  (-9461246041406250, .moment false 2 4),
  (9461246041406250, .moment false 2 5),
  (-9461246041406250, .moment false 2 6),
  (9461246041406250, .moment false 2 7),
  (-9461246041406250, .moment false 2 8),
  (2203717852612500, .moment false 2 9),
  (-9461246041406250, .moment false 3 1),
  (9461246041406250, .moment false 3 2),
  (-9461246041406250, .moment false 3 3),
  (9461246041406250, .moment false 3 4),
  (-9461246041406250, .moment false 3 5),
  (9461246041406250, .moment false 3 6),
  (-9461246041406250, .moment false 3 7),
  (9461246041406250, .moment false 3 8),
  (9461246041406250, .moment false 4 1),
  (-9461246041406250, .moment false 4 2),
  (9461246041406250, .moment false 4 3),
  (-9461246041406250, .moment false 4 4),
  (9461246041406250, .moment false 4 5),
  (-9461246041406250, .moment false 4 6),
  (9461246041406250, .moment false 4 7),
  (-9461246041406250, .moment false 5 1),
  (9461246041406250, .moment false 5 2),
  (-9461246041406250, .moment false 5 3),
  (9461246041406250, .moment false 5 4),
  (-9457014005156250, .moment false 5 5),
  (9435853823906250, .moment false 5 6),
  (9461246041406250, .moment false 6 1),
  (-9461246041406250, .moment false 6 2),
  (9461246041406250, .moment false 6 3),
  (-9461246041406250, .moment false 6 4),
  (9435853823906250, .moment false 6 5),
  (-120304820260540, .moment false 7 0),
  (-9461246041406250, .moment false 7 1),
  (9461246041406250, .moment false 7 2),
  (-9461246041406250, .moment false 7 3),
  (9461246041406250, .moment false 7 4),
  (9461246041406250, .moment false 8 1),
  (-9461246041406250, .moment false 8 2),
  (9461246041406250, .moment false 8 3),
  (192737240083390625, .moment false 9 1),
  (2203717852612500, .moment false 9 2),
  (354959327625000, .moment true 1 7),
  (-13176036310106250, .moment true 1 8),
  (105805790996456250, .moment true 1 9),
  (1202061929665734375, .moment true 1 10),
  (-709918655250000, .moment true 2 7),
  (16015710931106250, .moment true 2 8),
  (1064877982875000, .moment true 3 7),
  (72244439741250, .moment true 4 4),
  (-361222198706250, .moment true 4 5),
  (1874474656031250, .moment true 4 6),
  (-361222198706250, .moment true 5 4),
  (1861778547281250, .moment true 5 5),
  (1874474656031250, .moment true 6 4),
  (354959327625000, .moment true 7 1),
  (-709918655250000, .moment true 7 2),
  (1064877982875000, .moment true 7 3),
  (-13176036310106250, .moment true 8 1),
  (16015710931106250, .moment true 8 2),
  (105805790996456250, .moment true 9 1),
  (1202061929665734375, .moment true 10 1),
  (12364443867432781250, .zero false 1 4),
  (12364443867432781250, .zero false 4 1),
  (5027929730394484375, .zero false 1 5),
  (5027929730394484375, .zero false 5 1),
  (768056766594840625, .zero false 2 4),
  (768056766594840625, .zero false 4 2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
theorem checkPivot11 : check 11 pivotData11 &&
    pivotData11.all (fun z => allowedPivot 11 z.2) := by decide +kernel

def pivotData12 : Certificate := [
  (541973362915041878369676, .marg false false 0),
  (582836690907984941332500, .marg false true 0),
  (8907712157118298754514, .marg false false 1),
  (8906630521768970001000, .marg false true 1),
  (133642663144930187677500, .zero false 1 1),
  (50744894060619397963500, .zero false 1 2),
  (26306455922772201129000, .zero false 1 3),
  (50744894060619397963500, .zero false 2 1),
  (8825638622831550192500, .zero false 2 2),
  (2285384762307494514000, .zero false 2 3),
  (-348914628815726940, .marg false false 3),
  (26306455922772201129000, .zero false 3 1),
  (2285384762307494514000, .zero false 3 2),
  (61230029485023000000, .zero false 3 3),
  (-372175604070108736, .marg false false 4),
  (-273316459238986103, .marg false false 5),
  (-139565851526290776, .marg false false 6),
  (139565851526290776, .marg false false 8),
  (279131703052581552, .marg false false 9),
  (418697554578872328, .marg false false 10),
  (558263406105163104, .marg false false 11),
  (-2029262879284896120, .marg false false 12),
  (-2727092136916350000, .marg false true 12),
  (2727092136916350000, .zero false 12 12),
  (242008583384104514475500, .marg true false 0),
  (240990915716725310900500, .marg true true 0),
  (2614213540044733614051000, .zero true 0 2),
  (46917777300511766122500, .zero true 1 2),
  (2610651703208906401538500, .zero true 2 0),
  (46917777300511766122500, .zero true 2 1),
  (8827016364256094000, .marg true false 3),
  (8827016364256094000, .marg true true 3),
  (530042356614697500, .marg true false 4),
  (530042356614697500, .marg true true 4),
  (2029262879284896120, .moment false 0 0),
  (139565851526290776, .moment false 1 0),
  (-2727092136916350000, .moment false 1 1),
  (2727092136916350000, .moment false 1 2),
  (-2727092136916350000, .moment false 1 3),
  (2727092136916350000, .moment false 1 4),
  (-2727092136916350000, .moment false 1 5),
  (2727092136916350000, .moment false 1 6),
  (-2727092136916350000, .moment false 1 7),
  (2727092136916350000, .moment false 1 8),
  (-2727092136916350000, .moment false 1 9),
  (207472627498858196750, .moment false 1 10),
  (2727092136916350000, .moment false 2 1),
  (-2727092136916350000, .moment false 2 2),
  (2727092136916350000, .moment false 2 3),
  (-2727092136916350000, .moment false 2 4),
  (2727092136916350000, .moment false 2 5),
  (-2727092136916350000, .moment false 2 6),
  (2727092136916350000, .moment false 2 7),
  (-2727092136916350000, .moment false 2 8),
  (3279218342820131250, .moment false 2 9),
  (-2727092136916350000, .moment false 3 1),
  (2727092136916350000, .moment false 3 2),
  (-2727092136916350000, .moment false 3 3),
  (2727092136916350000, .moment false 3 4),
  (-2727092136916350000, .moment false 3 5),
  (2727092136916350000, .moment false 3 6),
  (-2722346158591710000, .moment false 3 7),
  (2689124310319230000, .moment false 3 8),
  (2727092136916350000, .moment false 4 1),
  (-2727092136916350000, .moment false 4 2),
  (2727092136916350000, .moment false 4 3),
  (-2727092136916350000, .moment false 4 4),
  (2727092136916350000, .moment false 4 5),
  (-2727092136916350000, .moment false 4 6),
  (2708108223617790000, .moment false 4 7),
  (-2727092136916350000, .moment false 5 1),
  (2727092136916350000, .moment false 5 2),
  (-2727092136916350000, .moment false 5 3),
  (2727092136916350000, .moment false 5 4),
  (-2727092136916350000, .moment false 5 5),
  (2727092136916350000, .moment false 5 6),
  (2727092136916350000, .moment false 6 1),
  (-2727092136916350000, .moment false 6 2),
  (2727092136916350000, .moment false 6 3),
  (-2727092136916350000, .moment false 6 4),
  (2727092136916350000, .moment false 6 5),
  (-5815243813595449, .moment false 7 0),
  (-2727092136916350000, .moment false 7 1),
  (2727092136916350000, .moment false 7 2),
  (-2722346158591710000, .moment false 7 3),
  (2708108223617790000, .moment false 7 4),
  (2727092136916350000, .moment false 8 1),
  (-2727092136916350000, .moment false 8 2),
  (2689124310319230000, .moment false 8 3),
  (-2727092136916350000, .moment false 9 1),
  (3279218342820131250, .moment false 9 2),
  (207472627498858196750, .moment false 10 1),
  (-530042356614697500, .moment true 1 8),
  (-4056635154723816500, .moment true 1 9),
  (64418257594899552500, .moment true 1 10),
  (1938390627636342595250, .moment true 1 11),
  (10477186226010000, .moment true 2 6),
  (-73340303582070000, .moment true 2 7),
  (823403570942977500, .moment true 2 8),
  (3176551511738976500, .moment true 2 9),
  (17800831392723557250, .moment true 2 10),
  (-31431558678030000, .moment true 3 6),
  (220020910746210000, .moment true 3 7),
  (-1071285698718175500, .moment true 3 8),
  (4212615534940653750, .moment true 3 9),
  (1026399574494000, .moment true 4 4),
  (-5131997872470000, .moment true 4 5),
  (78259110973470000, .moment true 4 6),
  (-475965806599710000, .moment true 4 7),
  (2575220830527870000, .moment true 4 8),
  (-5131997872470000, .moment true 5 4),
  (81392529960630000, .moment true 5 5),
  (-516147073936830000, .moment true 5 6),
  (2679632353669950000, .moment true 5 7),
  (10477186226010000, .moment true 6 2),
  (-31431558678030000, .moment true 6 3),
  (78259110973470000, .moment true 6 4),
  (-516147073936830000, .moment true 6 5),
  (2719743965382150000, .moment true 6 6),
  (-73340303582070000, .moment true 7 2),
  (220020910746210000, .moment true 7 3),
  (-475965806599710000, .moment true 7 4),
  (2679632353669950000, .moment true 7 5),
  (-530042356614697500, .moment true 8 1),
  (823403570942977500, .moment true 8 2),
  (-1071285698718175500, .moment true 8 3),
  (2575220830527870000, .moment true 8 4),
  (-4056635154723816500, .moment true 9 1),
  (3176551511738976500, .moment true 9 2),
  (4212615534940653750, .moment true 9 3),
  (64418257594899552500, .moment true 10 1),
  (17800831392723557250, .moment true 10 2),
  (1938390627636342595250, .moment true 11 1),
  (14217406104711597600000, .zero false 1 4),
  (14217406104711597600000, .zero false 4 1),
  (5871227358259038640750, .zero false 1 5),
  (5871227358259038640750, .zero false 5 1),
  (801330492806273824000, .zero false 2 4),
  (801330492806273824000, .zero false 4 2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
theorem checkPivot12 : check 12 pivotData12 &&
    pivotData12.all (fun z => allowedPivot 12 z.2) := by decide +kernel

end JaegerCounting

namespace JaegerMatrix
open JaegerCounting JaegerMoment Finset Matrix

private theorem empty_cell {I T : Type*} [Fintype I] [Fintype T]
    (f : T → I ⊕ I → F) (p : ℕ × ℕ) (h : ∀ x, blockWeights (f x) ≠ p) :
    weightTable f p = 0 := by
  classical
  simp [weightTable,h]

private theorem support_zero {I : Type*} [Fintype I] (v : I → F) :
    (supportPositions v).card = 0 ↔ v = 0 := by
  classical
  constructor
  · intro h
    have he := card_eq_zero.mp h
    funext i
    by_contra hi
    have hm : i ∈ supportPositions v := mem_filter.mpr ⟨mem_univ _,hi⟩
    simp [he] at hm
  · rintro rfl
    simp [supportPositions]

private theorem axes_of_iff {I T : Type*} [Fintype I] [Fintype T] (f g : T → I → F)
    (h : ∀ x, f x = 0 ↔ g x = 0) (i j : ℕ) (mismatch : ¬ (i=0 ↔ j=0)) :
    weightTable (fun x => Sum.elim (f x) (g x)) (i,j) = 0 := by
  apply empty_cell
  intro x eqn
  apply mismatch
  change ((supportPositions (f x)).card,(supportPositions (g x)).card) = (i,j) at eqn
  rw [← (Prod.mk.inj eqn).1,← (Prod.mk.inj eqn).2,support_zero,support_zero]
  exact h x

theorem axes {n} (A : Mat n) (ha : IsUnit A.det) (d : Bool) (i j : ℕ)
    (h : ¬ (i=0 ↔ j=0)) : Valid n (W A) (V A) (.zero d i j) := by
  apply zero_valid
  have hu := A.isUnit_iff_isUnit_det.mpr ha
  cases d with
  | false =>
    apply axes_of_iff id A.mulVec _ i j h
    intro x
    exact ⟨fun hz => by rw [show x = 0 from hz,Matrix.mulVec_zero],
      fun hz => Matrix.mulVec_injective_iff_isUnit.mpr hu (by simpa using hz)⟩
  | true =>
    apply axes_of_iff (fun y => -(A.vecMul y)) id _ i j h
    intro y
    simp only [neg_eq_zero,id_eq]
    exact ⟨fun hz => Matrix.vecMul_injective_iff_isUnit.mpr hu (by simpa using hz),
      fun h => by simp [h]⟩

theorem full {n} (A : Mat n) (no : ¬ Witness A) : Valid n (W A) (V A) (.zero false n n) := by
  apply zero_valid
  exact Nat.eq_zero_of_not_pos (fun h => no ((full_cell_positive_iff A).mp (by simpa using h)))

theorem sparse {n} (A : Mat n) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < n, Good m) (i j : ℕ) (pos : 0 < i+j) (low : i+j<5) :
    Valid n (W A) (V A) (.zero false i j) := by
  apply zero_valid
  apply empty_cell
  intro x eqn
  change ((supportPositions x).card,(supportPositions (A.mulVec x)).card) = (i,j) at eqn
  obtain ⟨hx,hy⟩ := Prod.mk.inj eqn
  have nz : x ≠ 0 := by
    intro he
    subst x
    simp [supportPositions] at hx hy
    omega
  cases n with
  | zero => exact nz (funext fun k => Fin.elim0 k)
  | succ m =>
    apply no
    apply JaegerPrimal.transfer_sparse_direction A ha x nz _ (smaller m (by omega))
    change (supportPositions x).card + (supportPositions (A.mulVec x)).card < Fintype.card F
    simpa only [hx,hy,ZMod.card] using low

theorem collision {n} (A : Mat n) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < n, Good m) (i j : ℕ) (low : i+j ≤ 5) (wide : i+j < i*j) :
    Valid n (W A) (V A) (.zero false i j) := by
  apply zero_valid
  apply empty_cell
  intro x eqn
  change ((supportPositions x).card,(supportPositions (A.mulVec x)).card) = (i,j) at eqn
  obtain ⟨hx,hy⟩ := Prod.mk.inj eqn
  have cx : Fintype.card (JaegerMoving.Moving x) = i := by
    simpa [JaegerMoving.Moving,Fintype.card_subtype,supportPositions] using hx
  have cy : Fintype.card (JaegerMoving.Moving (A.mulVec x)) = j := by
    simpa [JaegerMoving.Moving,Fintype.card_subtype,supportPositions] using hy
  apply no
  exact JaegerMoving.transfer_collision A A⁻¹ (Matrix.mul_nonsing_inv A ha) x
    (by simpa only [cx,cy,ZMod.card] using low) (by simpa only [cx,cy] using wide) smaller

end JaegerMatrix

namespace JaegerTwoRow
open Finset Matrix
open scoped BigOperators
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem choose_ratio (a b u v : F) (ha : a ≠ 0) (h : a*u+b*v=1)
    (hq : 4 ≤ Fintype.card F) :
    ∃ c : F, c ≠ 0 ∧ a*c+b ≠ 0 ∧ u ≠ c*v := by
  classical
  let bad : Finset F := {0,-b/a,u/v}
  have hlt : bad.card < (univ : Finset F).card :=
    lt_of_le_of_lt Finset.card_le_three (by rw [card_univ]; omega)
  obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hex : c ≠ 0 ∧ c ≠ -b/a ∧ c ≠ u/v := by simpa [bad] using hc
  refine ⟨c,hex.1,?_,?_⟩
  · intro hx
    apply hex.2.1
    apply (eq_div_iff ha).mpr
    linear_combination hx
  · intro hx
    by_cases hv : v=0
    · simp [hv] at hx
      simp [hx,hv] at h
    · exact hex.2.2 ((eq_div_iff hv).mpr hx.symm)

omit [Fintype F] [DecidableEq F] in
/-- Contract an input coordinate when its ratio keeps the deleted output nonzero
and excludes the kernel line of the other outputs. -/
private theorem transfer_at_ratio {n : ℕ} (A B : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (_hAB : A*B=1) (hBA : B*A=1) (r i : Fin (n+1)) (j : Fin n) (c : F)
    (hc : c ≠ 0) (separate : B.col r i ≠ c * B.col r (i.succAbove j))
    (keep : ∀ x : Fin (n+1) → F, (∀ l, x l ≠ 0) →
      x i = c*x (i.succAbove j) → A.mulVec x r ≠ 0)
    (smaller : ∀ M : Matrix (Fin n) (Fin n) F, IsUnit M.det →
      ∃ x y : Fin n → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ M.mulVec x=y) :
    ∃ x y : Fin (n+1) → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ A.mulVec x=y := by
  classical
  let embedRatio (i : Fin (n+1)) (j : Fin n) (c : F) :
      (Fin n → F) →ₗ[F] (Fin (n+1) → F) := {
    toFun x := i.insertNth (c*x j) x
    map_add' x y := by
      funext k
      induction k using i.succAboveCases <;> simp [mul_add]
    map_smul' b x := by
      funext k
      induction k using i.succAboveCases <;> simp [mul_left_comm] }
  let deleteIndex (r : Fin (n+1)) :
      (Fin (n+1) → F) →ₗ[F] (Fin n → F) := {
    toFun x k := x (r.succAbove k)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  let w := B.col r
  let E := embedRatio i j c
  let L := (deleteIndex r).comp (A.mulVecLin.comp E)
  let M := L.toMatrix'
  have mval (x : Fin n → F) (t : Fin n) : M.mulVec x t = A.mulVec (E x) (r.succAbove t) := by
    exact congrFun (L.toMatrix'_mulVec x) t
  have hinj : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let y := A.mulVec (E x)
    have ys : y = Pi.single r (y r) := by
      funext t
      refine r.succAboveCases ?_ (fun t => ?_) t
      · simp
      ·
        have ht : M.mulVec x t = 0 := congrFun hx t
        simpa [y,← mval,Pi.single_apply,Fin.succAbove_ne] using ht
    have col : E x = B.mulVec (Pi.single r (y r)) := by
      calc
        _ = B.mulVec y := by dsimp [y]; rw [Matrix.mulVec_mulVec,hBA,Matrix.one_mulVec]
        _ = _ := congrArg B.mulVec ys
    rw [Matrix.mulVec_single] at col
    have atI := congrFun col i
    have atJ := congrFun col (i.succAbove j)
    change i.insertNth (α := fun _ => F) (c*x j) x i = w i * y r at atI
    change i.insertNth (α := fun _ => F) (c*x j) x (i.succAbove j) = w (i.succAbove j) * y r at atJ
    simp only [Fin.insertNth_apply_same] at atI
    simp only [Fin.insertNth_apply_succAbove] at atJ
    have hy : (w i-c*w (i.succAbove j))*y r = 0 := by linear_combination -atI+c*atJ
    have hz := (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr separate)
    funext t
    have hv := congrFun col (i.succAbove t)
    change i.insertNth (α := fun _ => F) (c*x j) x (i.succAbove t) = w (i.succAbove t)*y r at hv
    simpa [hz] using hv
  have hdet := M.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  obtain ⟨x,y,hx,hy,hxy⟩ := smaller M hdet
  have nz (t : Fin (n+1)) : E x t ≠ 0 := by
    induction t using i.succAboveCases <;> simp [E,embedRatio,hc,hx]
  refine ⟨E x,A.mulVec (E x),nz,?_,rfl⟩
  intro t
  refine r.succAboveCases ?_ (fun t => ?_) t
  · exact keep (E x) nz (by simp [E,embedRatio])
  · rw [← mval,hxy]; exact hy t


theorem sparse_transfer {n : ℕ} (A B : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (hAB : A*B=1) (hBA : B*A=1) (r i : Fin (n+1)) (j : Fin n) (a b : F)
    (ha : a≠0) (hrow : ∀ x, A.mulVec x r = a*x i+b*x (i.succAbove j))
    (hq : 4 ≤ Fintype.card F)
    (smaller : ∀ M : Matrix (Fin n) (Fin n) F, IsUnit M.det →
      ∃ x y : Fin n → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ M.mulVec x=y) :
    ∃ x y : Fin (n+1) → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ A.mulVec x=y := by
  classical
  let w := B.col r
  have hw : A.mulVec w = Pi.single r 1 := by
    dsimp [w]
    rw [← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]
  have eqn := hrow w
  rw [hw,Pi.single_eq_same] at eqn
  obtain ⟨c,hc,nonzero,separate⟩ := choose_ratio a b (w i) (w (i.succAbove j)) ha eqn.symm hq
  refine transfer_at_ratio A B hAB hBA r i j c hc separate ?_ smaller
  intro x hx rel
  rw [hrow,rel,← mul_assoc,← add_mul]
  exact mul_ne_zero nonzero (hx _)


end JaegerTwoRow

namespace JaegerMatrix
open JaegerMoment JaegerCounting Finset Matrix

private theorem dot_support {n} (u x : Fin n → F) :
    u ⬝ᵥ x = ∑ k ∈ supportPositions u, u k*x k := by
  classical
  symm
  apply Finset.sum_subset (subset_univ _)
  intro k _ h
  have hz : u k = 0 := by simpa [supportPositions] using h
  simp [hz]

private theorem one_two {n} (A B : Mat n) (hab : A*B=1) (hba : B*A=1)
    (u : Fin n → F) (hu : (supportPositions u).card = 1)
    (hv : (supportPositions (A.vecMul u)).card = 2)
    (smaller : ∀ m < n, Good m) : Witness A := by
  classical
  obtain ⟨r,hs⟩ := card_eq_one.mp hu
  obtain ⟨i,j,hij,hp⟩ := card_eq_two.mp hv
  have hr : u r ≠ 0 := (mem_filter.mp (show r ∈ supportPositions u by simp [hs])).2
  have hi : A.vecMul u i ≠ 0 := (mem_filter.mp (show i ∈ supportPositions (A.vecMul u) by simp [hp])).2
  cases n with
  | zero => exact Fin.elim0 r
  | succ m =>
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hij.symm
    apply JaegerTwoRow.sparse_transfer A B hab hba r i k
      (A.vecMul u i / u r) (A.vecMul u j / u r) (div_ne_zero hi hr) _
      (by rw [ZMod.card]; decide) (smaller m (by omega))
    intro x
    have eqn := Matrix.dotProduct_mulVec u A x
    rw [dot_support u,hs,sum_singleton,dot_support (A.vecMul u),hp,sum_pair hij] at eqn
    rw [hk]
    field_simp [hr]
    linear_combination eqn

theorem dual_one_two {n} (A : Mat n) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < n, Good m) (i j : ℕ) (shape : (i=2 ∧ j=1) ∨ (i=1 ∧ j=2)) :
    Valid n (W A) (V A) (.zero true i j) := by
  classical
  apply zero_valid
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y mem
  have eqn := (Finset.mem_filter.mp mem).2
  change ((supportPositions (-(A.vecMul y))).card,(supportPositions y).card) = (i,j) at eqn
  have same : supportPositions (-(A.vecMul y)) = supportPositions (A.vecMul y) := by
    ext k
    simp [supportPositions]
  rw [same] at eqn
  obtain ⟨hz,hy⟩ := Prod.mk.inj eqn
  have hab := Matrix.mul_nonsing_inv A ha
  have hba := Matrix.nonsing_inv_mul A ha
  apply no
  rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact one_two A A⁻¹ hab hba y hy hz smaller
  · have restore : (A⁻¹).vecMul (A.vecMul y) = y := by
      rw [Matrix.vecMul_vecMul,hab,Matrix.vecMul_one]
    obtain ⟨v,w,hv,hw,he⟩ := one_two A⁻¹ A hba hab (A.vecMul y) hz (by rw [restore]; exact hy) smaller
    refine ⟨w,v,hw,hv,?_⟩
    rw [← he,Matrix.mulVec_mulVec,hab,Matrix.one_mulVec]

end JaegerMatrix

namespace JaegerMatrix
open JaegerCounting

theorem valid_of_allowed {n} (A : Mat n) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < n, Good m) (r : Rule) (ok : allowed n r = true) :
    Valid n (W A) (V A) r := by
  cases r with
  | marg d f k => exact marg_valid A ha d f k
  | moment d s t => exact moment_valid A d s t (of_decide_eq_true ok)
  | zero d i j =>
    rcases of_decide_eq_true ok with h | ⟨rfl, h | h | h⟩ | ⟨rfl,h⟩
    · exact axes A ha d i j h
    · obtain ⟨rfl,rfl⟩ := h
      exact full A no
    · exact sparse A ha no smaller i j h.1 h.2
    · exact collision A ha no smaller i j h.1 h.2
    · exact dual_one_two A ha no smaller i j h

/-- The Alon–Jaeger–Tarsi conjecture for matrices of order at most nine
over the five-element field. -/
theorem f5_through_nine (n : ℕ) (hn : n ≤ 9) : Good n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A ha
    by_contra no
    have smaller (m) (hm : m < n) : Good m := ih m hm (by omega)
    have use_cert (c : Certificate) (hc : verified n c = true) : False := by
      obtain ⟨hcheck,allowedRows⟩ := Bool.and_eq_true_iff.mp hc
      apply impossible (W A) (V A) c hcheck
      intro z hz
      exact valid_of_allowed A ha no smaller z.2 (List.all_eq_true.mp allowedRows z hz)
    interval_cases n
    · apply no
      exact ⟨0,0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,Matrix.mulVec_zero _⟩
    · exact use_cert _ checked1
    · exact use_cert _ checked2
    · exact use_cert _ checked3
    · exact use_cert _ checked4
    · exact use_cert _ checked5
    · exact use_cert _ checked6
    · exact use_cert _ checked7
    · exact use_cert _ checked8
    · exact use_cert _ checked9

end JaegerMatrix

namespace JaegerCounting
def tenData : Certificate := [
  (9176945058746494306, .marg false false 0),
  (5750296334848770230, .marg false true 0),
  (1859758713585626160, .zero false 1 1),
  (691744109652272590, .zero false 1 2),
  (190801342809291545, .zero false 1 3),
  (-288216856430976, .marg false false 2),
  (691624019295426350, .zero false 2 1),
  (236007399152461300, .zero false 2 2),
  (59092318311655300, .zero false 2 3),
  (-216162642323232, .marg false false 3),
  (190741297630868425, .zero false 3 1),
  (59092318311655300, .zero false 3 2),
  (13664328867289800, .zero false 3 3),
  (-144108428215488, .marg false false 4),
  (-72054214107744, .marg false false 5),
  (72054214107744, .marg false false 7),
  (144108428215488, .marg false false 8),
  (216162642323232, .marg false false 9),
  (-412239221824524, .marg false false 10),
  (-700456078255500, .marg false true 10),
  (700456078255500, .zero false 10 10),
  (5637486683755124100, .marg true false 0),
  (5633883973049736900, .marg true true 0),
  (42447414107369356400, .zero true 0 2),
  (236535870152039850, .marg true false 1),
  (236175599081501130, .marg true true 1),
  (1311372964654737950, .zero true 1 2),
  (42446213203800894000, .zero true 2 0),
  (1311252874297891710, .zero true 2 1),
  (412239221824524, .moment false 0 0),
  (72054214107744, .moment false 1 0),
  (-700456078255500, .moment false 1 1),
  (700456078255500, .moment false 1 2),
  (-700456078255500, .moment false 1 3),
  (700456078255500, .moment false 1 4),
  (-700456078255500, .moment false 1 5),
  (700456078255500, .moment false 1 6),
  (-700456078255500, .moment false 1 7),
  (7670472563573750, .moment false 1 8),
  (700456078255500, .moment false 2 1),
  (-700456078255500, .moment false 2 2),
  (700456078255500, .moment false 2 3),
  (-700456078255500, .moment false 2 4),
  (700456078255500, .moment false 2 5),
  (-700456078255500, .moment false 2 6),
  (1361372206217100, .moment false 2 7),
  (-700456078255500, .moment false 3 1),
  (700456078255500, .moment false 3 2),
  (-700456078255500, .moment false 3 3),
  (700456078255500, .moment false 3 4),
  (-692253144333975, .moment false 3 5),
  (651238474726350, .moment false 3 6),
  (700456078255500, .moment false 4 1),
  (-700456078255500, .moment false 4 2),
  (700456078255500, .moment false 4 3),
  (-700456078255500, .moment false 4 4),
  (667644342569400, .moment false 4 5),
  (-700456078255500, .moment false 5 1),
  (700456078255500, .moment false 5 2),
  (-692253144333975, .moment false 5 3),
  (667644342569400, .moment false 5 4),
  (700456078255500, .moment false 6 1),
  (-700456078255500, .moment false 6 2),
  (651238474726350, .moment false 6 3),
  (-700456078255500, .moment false 7 1),
  (1361372206217100, .moment false 7 2),
  (7670472563573750, .moment false 8 1),
  (13429974092325, .moment true 1 5),
  (-80579844553950, .moment true 1 6),
  (571056072256950, .moment true 1 7),
  (-3064291479715200, .moment true 1 8),
  (22908003312830120, .moment true 1 9),
  (-26859948184650, .moment true 2 5),
  (161159689107900, .moment true 2 6),
  (-1142112144513900, .moment true 2 7),
  (6128582959430400, .moment true 2 8),
  (40289922276975, .moment true 3 5),
  (-241739533661850, .moment true 3 6),
  (1713168216770850, .moment true 3 7),
  (-53719896369300, .moment true 4 5),
  (503585664138900, .moment true 4 6),
  (13429974092325, .moment true 5 1),
  (-26859948184650, .moment true 5 2),
  (40289922276975, .moment true 5 3),
  (-53719896369300, .moment true 5 4),
  (536397399825000, .moment true 5 5),
  (-80579844553950, .moment true 6 1),
  (161159689107900, .moment true 6 2),
  (-241739533661850, .moment true 6 3),
  (503585664138900, .moment true 6 4),
  (571056072256950, .moment true 7 1),
  (-1142112144513900, .moment true 7 2),
  (1713168216770850, .moment true 7 3),
  (-3064291479715200, .moment true 8 1),
  (6128582959430400, .moment true 8 2),
  (22847958134407000, .moment true 9 1)]
def allowedTen (r : Rule) : Bool := allowed 10 r || decide (r = .zero false 3 3)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem tenData_checked : check 10 tenData && tenData.all (fun z => allowedTen z.2) := by
  decide +kernel
end JaegerCounting

namespace JaegerMatrix
open JaegerCounting

/-- Every invertible square matrix of order at most ten over the field of
five elements maps a nowhere-zero vector to a nowhere-zero vector. -/
theorem f5_through_ten (n : ℕ) (hn : n ≤ 10) : Good n := by
  by_cases hs : n ≤ 9
  · exact f5_through_nine n hs
  have he : n = 10 := by omega
  subst n
  intro A ha
  by_contra no
  have small (m) (hm : m < 10) : Good m := f5_through_nine m (by omega)
  obtain ⟨check,rows⟩ := Bool.and_eq_true_iff.mp tenData_checked
  apply impossible (W A) (V A) tenData check
  intro z hz
  have ok := List.all_eq_true.mp rows z hz
  rcases Bool.or_eq_true_iff.mp (show allowedTen z.2 = true from ok) with h|h
  · exact valid_of_allowed A ha no small _ h
  · rw [show z.2 = .zero false 3 3 from of_decide_eq_true h]
    exact rectangle A ha no small

end JaegerMatrix

namespace JaegerMatrix
open JaegerCounting JaegerMoment JaegerPivot Finset

private theorem pivot_zero {n : ℕ} (dim : 7 ≤ n) (A : Mat n) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < n, Good m) (i j : ℕ) (pat : pattern i j) :
    Valid n (W A) (V A) (.zero false i j) := by
  apply zero_valid
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  have pair := (mem_filter.mp hv).2
  change ((JaegerPivotRank.nzSet v).card,(JaegerPivotRank.nzSet (A.mulVec v)).card) = (i,j) at pair
  obtain ⟨h1,h2⟩ := Prod.mk.inj pair
  exact no (JaegerPivotRank.pivot_transfer A ha v (by rwa [h1,h2]) dim smaller)

theorem pivot_complete {n : ℕ} (dim : 7 ≤ n) (smaller : ∀ m < n, Good m)
    (c : Certificate) (checked : check n c && c.all (fun z => allowedPivot n z.2)) : Good n := by
  intro A ha
  by_contra no
  obtain ⟨good,rows⟩ := Bool.and_eq_true_iff.mp checked
  apply impossible (W A) (V A) c good
  intro z hz
  have ok := List.all_eq_true.mp rows z hz
  rcases Bool.or_eq_true_iff.mp (show allowedPivot n z.2 = true from ok) with old | extra
  · exact valid_of_allowed A ha no smaller z.2 old
  · generalize h : z.2 = r at extra ⊢
    cases r with
    | marg _ _ _ => contradiction
    | moment _ _ _ => contradiction
    | zero d i j =>
      cases d with
      | true => contradiction
      | false =>
        rcases of_decide_eq_true extra with ⟨rfl,rfl⟩ | pat
        · exact rectangle A ha no smaller
        · exact pivot_zero dim A ha no smaller i j pat


/-- In dimensions eleven and twelve, balancing the support on a complementary
pair of coordinate bases supplies the extra vanishing rows in the moment certificate. -/
theorem f5_through_twelve (n : ℕ) (hn : n ≤ 12) : Good n := by
  have eleven : Good 11 := pivot_complete (by decide) (fun m hm => f5_through_ten m (by omega))
    _ checkPivot11
  by_cases h : n ≤ 10
  · exact f5_through_ten n h
  rcases (by omega : n=11 ∨ n=12) with rfl|rfl
  · exact eleven
  · apply pivot_complete (by decide) _ _ checkPivot12
    intro m hm
    by_cases h : m ≤ 10
    · exact f5_through_ten m h
    · simpa only [show m=11 by omega] using eleven

end JaegerMatrix

namespace JaegerPivotRank
open Finset Matrix JaegerMoving JaegerMatrix

private theorem pos_weight {I : Type*} [Fintype I] (v : I → F) (hv : v ≠ 0) : 0 < (nzSet v).card := by
  classical
  apply card_pos.mpr
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

/-- A least-dimensional counterexample over F5 cannot contain any nonzero
graph vector of total Hamming weight at most six. -/
theorem six_direction {n : ℕ} (dim : 7 ≤ n) (A : Mat n) (ha : IsUnit A.det)
    (v : Fin n → F) (hv : v ≠ 0) (few : (nzSet v).card + (nzSet (A.mulVec v)).card ≤ 6)
    (smaller : ∀ m < n, Good m) : Witness A := by
  let a := (nzSet v).card
  let b := (nzSet (A.mulVec v)).card
  have apos : 0 < a := pos_weight v hv
  have img : A.mulVec v ≠ 0 := fun h => hv (Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr ha) (by simpa using h))
  have bpos : 0 < b := pos_weight _ img
  change a+b ≤ 6 at few
  by_cases low : a+b < 5
  · cases n with
    | zero => omega
    | succ m =>
      apply JaegerPrimal.transfer_sparse_direction A ha v hv _ (smaller m (by omega))
      change (nzSet v).card+(nzSet (A.mulVec v)).card < Fintype.card (ZMod 5)
      simpa only [ZMod.card] using low
  have wa : Fintype.card (Moving v) = a := by simp [Moving,a,nzSet,Fintype.card_subtype]
  have wb : Fintype.card (Moving (A.mulVec v)) = b := by simp [Moving,b,nzSet,Fintype.card_subtype]
  by_cases p : JaegerPivot.pattern a b
  · exact pivot_transfer A ha v p dim smaller
  unfold JaegerPivot.pattern at p
  have cases : (a=2 ∧ b=3) ∨ (a=3 ∧ b=2) ∨ (a=3 ∧ b=3) := by omega
  rcases cases with h|h|h
  · apply JaegerMoving.transfer_collision A A⁻¹ (A.mul_nonsing_inv ha) v _ _ smaller <;>
      simp [wa,wb,h.1,h.2,ZMod.card,JaegerMatrix.F]
  · apply JaegerMoving.transfer_collision A A⁻¹ (A.mul_nonsing_inv ha) v _ _ smaller <;>
      simp [wa,wb,h.1,h.2,ZMod.card,JaegerMatrix.F]
  · apply JaegerRectangle.transfer_rectangle A A⁻¹ (A.mul_nonsing_inv ha) v _ _ _ smaller <;>
      simp [wa,wb,h.1,h.2,ZMod.card,JaegerMatrix.F]

end JaegerPivotRank

namespace JaegerN13
open JaegerMoment JaegerMatrix JaegerCounting Finset Matrix

/-! ### Private Helpers -/

private theorem isUnit_det_inv {n : ℕ} (A : Mat n) (ha : IsUnit A.det) : IsUnit A⁻¹.det := by
  refine isUnit_iff_exists_inv.mpr ⟨A.det, ?_⟩
  rw [← Matrix.det_mul, Matrix.nonsing_inv_mul A ha, Matrix.det_one]

private theorem supportPositions_neg {I : Type*} [Fintype I] (v : I → F) :
    supportPositions (-v) = supportPositions v := by
  ext i
  simp [supportPositions]

private theorem dot_support_ab {n : ℕ} (u x : Fin n → F) :
    u ⬝ᵥ x = ∑ k ∈ supportPositions u, u k * x k := by
  classical
  symm
  apply Finset.sum_subset (subset_univ _)
  intro k _ h
  have hz : u k = 0 := by simpa [supportPositions] using h
  simp [hz]

private theorem V_eq_zero_of_valid {n : ℕ} (A : Mat n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : Valid n (W A) (V A) (.zero true i j)) : V A (i, j) = 0 := by
  have hmem : (i, j) ∈ grid n := by
    simp [grid, Nat.lt_succ_of_le hi, Nat.lt_succ_of_le hj]
  unfold Valid eval coef rhs at h
  simp only [Bool.false_eq_true, false_and, ↓reduceIte, zero_mul, sum_const_zero, zero_add,
    true_and] at h
  rw [Finset.sum_eq_single (i, j)] at h
  · simp only [↓reduceIte, one_mul] at h
    exact Int.natCast_eq_zero.mp h
  · intro p _ hp
    simp [hp]
  · intro hnot
    exact absurd hmem hnot

private theorem weightTable_pos_of_eq {n : ℕ} {f : (Fin n → F) → Fin n ⊕ Fin n → F}
    {p : ℕ × ℕ} (x : Fin n → F) (hx : blockWeights (f x) = p) :
    0 < weightTable f p :=
  Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩

private theorem weightTable_eq_zero_of_forall {n : ℕ} {f : (Fin n → F) → Fin n ⊕ Fin n → F}
    {p : ℕ × ℕ} (h : ∀ x : Fin n → F, blockWeights (f x) ≠ p) :
    weightTable f p = 0 :=
  Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
    h x (Finset.mem_filter.mp hx).2)

private theorem V_eq_zero_of_inv {n : ℕ} (A : Mat n) (ha : IsUnit A.det) (i j : ℕ)
    (h : V A⁻¹ (j, i) = 0) : V A (i, j) = 0 := by
  apply weightTable_eq_zero_of_forall
  intro y heqn
  change ((supportPositions (-(A.vecMul y))).card, (supportPositions y).card) = (i, j) at heqn
  rw [supportPositions_neg] at heqn
  obtain ⟨hz, hyw⟩ := Prod.mk.inj heqn
  let z := A.vecMul y
  have hrestore : (A⁻¹).vecMul z = y := by
    dsimp [z]
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A ha, Matrix.vecMul_one]
  have hpos : 0 < V A⁻¹ (j, i) := by
    apply weightTable_pos_of_eq z
    change ((supportPositions (-(A⁻¹.vecMul z))).card, (supportPositions z).card) = (j, i)
    rw [supportPositions_neg, hrestore, hyw, hz]
  omega

/-! ### 1. Inv-symmetry Helpers -/

theorem witness_inv_iff {n : ℕ} (A : Mat n) (ha : IsUnit A.det) : Witness A⁻¹ ↔ Witness A := by
  have hab := Matrix.mul_nonsing_inv A ha
  have hba := Matrix.nonsing_inv_mul A ha
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    refine ⟨y, x, hy, hx, ?_⟩
    rw [← hxy, Matrix.mulVec_mulVec, hab, Matrix.one_mulVec]
  · rintro ⟨x, y, hx, hy, hxy⟩
    refine ⟨y, x, hy, hx, ?_⟩
    rw [← hxy, Matrix.mulVec_mulVec, hba, Matrix.one_mulVec]

theorem dist7_inv (A : Mat 13) (ha : IsUnit A.det)
    (hdist : ∀ v : Fin 13 → F, v ≠ 0 →
      7 ≤ (supportPositions v).card + (supportPositions (A.mulVec v)).card) :
    ∀ v : Fin 13 → F, v ≠ 0 →
      7 ≤ (supportPositions v).card + (supportPositions (A⁻¹.mulVec v)).card := by
  intro v hv
  let u := A⁻¹.mulVec v
  have hAu : A.mulVec u = v := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A ha, Matrix.one_mulVec]
  have hu : u ≠ 0 := by
    intro h0
    apply hv
    rw [← hAu, h0, Matrix.mulVec_zero]
  have h7 := hdist u hu
  rw [hAu, Nat.add_comm] at h7
  exact h7

/-! ### 2. Module A: Dual Distance d^perp >= 5 & Row/Column Weight Bounds -/

theorem primal_le_six_zero (A : Mat 13)
    (hdist : ∀ v : Fin 13 → F, v ≠ 0 →
      7 ≤ (supportPositions v).card + (supportPositions (A.mulVec v)).card)
    (i j : ℕ) (h1 : 1 ≤ i + j) (h6 : i + j ≤ 6) : W A (i, j) = 0 := by
  apply weightTable_eq_zero_of_forall
  intro x heqn
  change ((supportPositions x).card, (supportPositions (A.mulVec x)).card) = (i, j) at heqn
  obtain ⟨hi, hj⟩ := Prod.mk.inj heqn
  have hne : x ≠ 0 := by
    intro h0
    subst x
    simp [supportPositions] at hi hj
    omega
  have h7 := hdist x hne
  omega

theorem dual_one_one (A : Mat 13) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < 13, Good m) : V A (1, 1) = 0 := by
  apply weightTable_eq_zero_of_forall
  intro y heqn
  change ((supportPositions (-(A.vecMul y))).card, (supportPositions y).card) = (1, 1) at heqn
  rw [supportPositions_neg] at heqn
  obtain ⟨hv, hu⟩ := Prod.mk.inj heqn
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hu
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hv
  have hyr : y r ≠ 0 := (Finset.mem_filter.mp (show r ∈ supportPositions y by simp [hr])).2
  have hvi : A.vecMul y i ≠ 0 :=
    (Finset.mem_filter.mp (show i ∈ supportPositions (A.vecMul y) by simp [hi])).2
  apply no
  refine JaegerTwoRow.sparse_transfer A A⁻¹ (Matrix.mul_nonsing_inv A ha)
    (Matrix.nonsing_inv_mul A ha) r i 0 (A.vecMul y i / y r) 0 (div_ne_zero hvi hyr) ?_
    (by rw [ZMod.card]; decide) (smaller 12 (by omega))
  intro x
  have eqn := Matrix.dotProduct_mulVec y A x
  rw [dot_support_ab y, hr, Finset.sum_singleton,
    dot_support_ab (A.vecMul y), hi, Finset.sum_singleton] at eqn
  apply mul_left_cancel₀ hyr
  have h1 : y r * (A.vecMul y i / y r) = A.vecMul y i := mul_div_cancel₀ _ hyr
  linear_combination eqn - x i * h1

private theorem mul_neg_div_cancel (a b z : F) (ha : a ≠ 0) :
    a * (-(b / a) * z) + b * z = 0 := by
  have h : a * (b / a) = b := mul_div_cancel₀ b ha
  linear_combination -z * h

private theorem cramer_row1 (a b c d x y : F) (hD : a * d - b * c ≠ 0) :
    x - (d * x - b * y) / (a * d - b * c) * a - (a * y - c * x) / (a * d - b * c) * b = 0 := by
  apply mul_left_cancel₀ hD
  have h1 : (a * d - b * c) * ((d * x - b * y) / (a * d - b * c)) = d * x - b * y :=
    mul_div_cancel₀ _ hD
  have h2 : (a * d - b * c) * ((a * y - c * x) / (a * d - b * c)) = a * y - c * x :=
    mul_div_cancel₀ _ hD
  linear_combination -a * h1 - b * h2

private theorem cramer_row2 (a b c d x y : F) (hD : a * d - b * c ≠ 0) :
    y - (d * x - b * y) / (a * d - b * c) * c - (a * y - c * x) / (a * d - b * c) * d = 0 := by
  apply mul_left_cancel₀ hD
  have h1 : (a * d - b * c) * ((d * x - b * y) / (a * d - b * c)) = d * x - b * y :=
    mul_div_cancel₀ _ hD
  have h2 : (a * d - b * c) * ((a * y - c * x) / (a * d - b * c)) = a * y - c * x :=
    mul_div_cancel₀ _ hD
  linear_combination -c * h1 - d * h2

private theorem cancel_two_of_three_forms (A B : Mat 13) (hab : A * B = 1)
    (smaller : ∀ m < 13, Good m) (r i j k : Fin 13)
    (hij : i ≠ j) (hik : i ≠ k) (a b d : F)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hd0 : d ≠ 0)
    (hrow : ∀ x : Fin 13 → F, A.mulVec x r = a * x i + b * x j + d * x k)
    (hpair : a * B.col r i + b * B.col r j ≠ 0) : Witness A := by
  classical
  let w := B.col r
  have hw : A.mulVec w = Pi.single r 1 := by
    dsimp [w]
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, hab, Matrix.one_mulVec]
  let L : Module.Dual F (Fin 13 → F) := a • LinearMap.proj i + b • LinearMap.proj j
  have hL (x : Fin 13 → F) : L x = a * x i + b * x j := by simp [L]
  have hLw : L w ≠ 0 := by rw [hL]; exact hpair
  let H := LinearMap.ker L
  have hproper : H ≠ ⊤ := fun he =>
    hLw (LinearMap.mem_ker.mp (show w ∈ H from he ▸ Submodule.mem_top))
  have hdim : Module.finrank F H < 13 := by simpa using Submodule.finrank_lt hproper
  let X : H →ₗ[F] ({t : Fin 13 // t ≠ i} → F) :=
    LinearMap.pi (fun t => (LinearMap.proj t.val).comp H.subtype)
  have hX : Function.Surjective X := by
    intro z
    let u : Fin 13 → F := fun t => if ht : t = i then -(b / a) * z ⟨j, hij.symm⟩ else z ⟨t, ht⟩
    have huH : u ∈ H := by
      rw [LinearMap.mem_ker, hL]
      simp only [u, dif_pos rfl, dif_neg hij.symm]
      exact mul_neg_div_cancel a b (z ⟨j, hij.symm⟩) ha0
    refine ⟨⟨u, huH⟩, funext fun t => ?_⟩
    dsimp only [X, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.proj_apply, u]
    exact dif_neg t.property
  let Y : H →ₗ[F] ({t : Fin 13 // t ≠ r} → F) :=
    LinearMap.pi (fun t => ((LinearMap.proj t.val).comp A.mulVecLin).comp H.subtype)
  have hY : Function.Surjective Y := by
    intro z
    let y0 : Fin 13 → F := fun t => if ht : t = r then 0 else z ⟨t, ht⟩
    let x0 : Fin 13 → F := B.mulVec y0
    have hx0 : A.mulVec x0 = y0 := by
      dsimp [x0]
      rw [Matrix.mulVec_mulVec, hab, Matrix.one_mulVec]
    let u : Fin 13 → F := x0 - (L x0 / L w) • w
    have huH : u ∈ H := by
      rw [LinearMap.mem_ker]
      dsimp only [u]
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hLw, sub_self]
    refine ⟨⟨u, huH⟩, funext fun t => ?_⟩
    dsimp only [Y, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.proj_apply, Matrix.mulVecLin_apply, u]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, hx0, hw,
      Pi.single_eq_of_ne t.property, smul_zero, sub_zero]
    dsimp only [y0]
    exact dif_neg t.property
  obtain ⟨u, huX, huY⟩ := JaegerForms.avoid_two_families _ _
    (JaegerForms.independent_coordinates X hX) (JaegerForms.independent_coordinates Y hY)
    (smaller _ hdim)
  have hu_ne (t : Fin 13) (ht : t ≠ i) : u.val t ≠ 0 := huX ⟨t, ht⟩
  have hAu_ne (t : Fin 13) (ht : t ≠ r) : A.mulVec u.val t ≠ 0 := huY ⟨t, ht⟩
  have hLu : a * u.val i + b * u.val j = 0 := by
    rw [← hL]
    exact LinearMap.mem_ker.mp u.property
  refine ⟨u.val, A.mulVec u.val, fun t => ?_, fun t => ?_, rfl⟩
  · by_cases ht : t = i
    · subst ht
      intro hz
      rw [hz, mul_zero, zero_add] at hLu
      exact (mul_eq_zero.mp hLu).elim hb0 (hu_ne j hij.symm)
    · exact hu_ne t ht
  · by_cases ht : t = r
    · subst ht
      rw [hrow, hLu, zero_add]
      exact mul_ne_zero hd0 (hu_ne k hik.symm)
    · exact hAu_ne t ht

theorem dual_three_one (A : Mat 13) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < 13, Good m) : V A (3, 1) = 0 := by
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ha
  generalize A⁻¹ = B at hAB
  apply weightTable_eq_zero_of_forall
  intro y heqn
  change ((supportPositions (-(A.vecMul y))).card, (supportPositions y).card) = (3, 1) at heqn
  rw [supportPositions_neg] at heqn
  obtain ⟨hv, hu⟩ := Prod.mk.inj heqn
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hu
  obtain ⟨i, j, k, hij, hik, hjk, hijk⟩ := Finset.card_eq_three.mp hv
  have hyr : y r ≠ 0 := (Finset.mem_filter.mp (show r ∈ supportPositions y by simp [hr])).2
  have hvi : A.vecMul y i ≠ 0 :=
    (Finset.mem_filter.mp (show i ∈ supportPositions (A.vecMul y) by simp [hijk])).2
  have hvj : A.vecMul y j ≠ 0 :=
    (Finset.mem_filter.mp (show j ∈ supportPositions (A.vecMul y) by simp [hijk])).2
  have hvk : A.vecMul y k ≠ 0 :=
    (Finset.mem_filter.mp (show k ∈ supportPositions (A.vecMul y) by simp [hijk])).2
  let a := A.vecMul y i / y r
  let b := A.vecMul y j / y r
  let d := A.vecMul y k / y r
  have ha0 : a ≠ 0 := div_ne_zero hvi hyr
  have hb0 : b ≠ 0 := div_ne_zero hvj hyr
  have hd0 : d ≠ 0 := div_ne_zero hvk hyr
  have hrow : ∀ x : Fin 13 → F, A.mulVec x r = a * x i + b * x j + d * x k := by
    intro x
    have eqn := Matrix.dotProduct_mulVec y A x
    rw [dot_support_ab y, hr, Finset.sum_singleton, dot_support_ab (A.vecMul y), hijk] at eqn
    simp only [Finset.sum_insert (show i ∉ ({j, k} : Finset (Fin 13)) by simp [hij, hik]),
      Finset.sum_pair hjk] at eqn
    dsimp [a, b, d]
    apply mul_left_cancel₀ hyr
    have h1 : y r * (A.vecMul y i / y r) = A.vecMul y i := mul_div_cancel₀ _ hyr
    have h2 : y r * (A.vecMul y j / y r) = A.vecMul y j := mul_div_cancel₀ _ hyr
    have h3 : y r * (A.vecMul y k / y r) = A.vecMul y k := mul_div_cancel₀ _ hyr
    linear_combination eqn - x i * h1 - x j * h2 - x k * h3
  let w := B.col r
  have hw : A.mulVec w = Pi.single r 1 := by
    dsimp [w]
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  have hsum : a * w i + b * w j + d * w k = 1 := by
    have h := hrow w
    rw [hw, Pi.single_eq_same] at h
    exact h.symm
  apply no
  by_cases hab : a * w i + b * w j ≠ 0
  · exact cancel_two_of_three_forms A B hAB smaller r i j k hij hik a b d ha0 hb0 hd0 hrow hab
  by_cases had : a * w i + d * w k ≠ 0
  · exact cancel_two_of_three_forms A B hAB smaller r i k j hik hij a d b ha0 hd0 hb0
      (fun x => by rw [hrow]; ring) had
  have hbd : b * w j + d * w k ≠ 0 := by
    intro hf
    have hab0 : a * w i + b * w j = 0 := not_ne_iff.mp hab
    have had0 : a * w i + d * w k = 0 := not_ne_iff.mp had
    have h2 : (2 : F) = 0 := by
      linear_combination -2 * hsum + hab0 + had0 + hf
    exact (by decide : (2 : F) ≠ 0) h2
  exact cancel_two_of_three_forms A B hAB smaller r j k i hjk hij.symm b d a hb0 hd0 ha0
    (fun x => by rw [hrow]; ring) hbd

theorem dual_one_three (A : Mat 13) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < 13, Good m) : V A (1, 3) = 0 :=
  V_eq_zero_of_inv A ha 1 3
    (dual_three_one A⁻¹ (isUnit_det_inv A ha) (fun h => no ((witness_inv_iff A ha).mp h)) smaller)

private theorem dual_two_two_forms (A B : Mat 13) (hAB : A * B = 1)
    (smaller : ∀ m < 13, Good m) (r1 r2 c1 c2 : Fin 13) (hr : r1 ≠ r2) (hc : c1 ≠ c2)
    (v1 v2 w1 w2 : F) (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0) (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0)
    (hrel : ∀ x : Fin 13 → F,
      v1 * A.mulVec x r1 + v2 * A.mulVec x r2 = w1 * x c1 + w2 * x c2) : Witness A := by
  classical
  let L : Module.Dual F (Fin 13 → F) := w1 • LinearMap.proj c1 + w2 • LinearMap.proj c2
  have hL (x : Fin 13 → F) : L x = w1 * x c1 + w2 * x c2 := by simp [L]
  let H := LinearMap.ker L
  have hproper : H ≠ ⊤ := by
    intro he
    have hmem : Pi.single c1 (1 : F) ∈ H := he ▸ Submodule.mem_top
    have hz : L (Pi.single c1 (1 : F)) = 0 := LinearMap.mem_ker.mp hmem
    rw [hL, Pi.single_eq_same, Pi.single_eq_of_ne hc.symm] at hz
    simp only [mul_one, mul_zero, add_zero] at hz
    exact hw1 hz
  have hdim : Module.finrank F H < 13 := by simpa using Submodule.finrank_lt hproper
  let X : H →ₗ[F] ({t : Fin 13 // t ≠ c1} → F) :=
    LinearMap.pi (fun t => (LinearMap.proj t.val).comp H.subtype)
  have hX : Function.Surjective X := by
    intro z
    let u : Fin 13 → F := fun t => if ht : t = c1 then -(w2 / w1) * z ⟨c2, hc.symm⟩ else z ⟨t, ht⟩
    have huH : u ∈ H := by
      rw [LinearMap.mem_ker, hL]
      simp only [u, dif_pos rfl, dif_neg hc.symm]
      exact mul_neg_div_cancel w1 w2 (z ⟨c2, hc.symm⟩) hw1
    refine ⟨⟨u, huH⟩, funext fun t => ?_⟩
    dsimp only [X, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.proj_apply, u]
    exact dif_neg t.property
  let Y : H →ₗ[F] ({t : Fin 13 // t ≠ r1} → F) :=
    LinearMap.pi (fun t => ((LinearMap.proj t.val).comp A.mulVecLin).comp H.subtype)
  have hY : Function.Surjective Y := by
    intro z
    let y0 : Fin 13 → F := fun t => if ht : t = r1 then -(v2 / v1) * z ⟨r2, hr.symm⟩ else z ⟨t, ht⟩
    let u : Fin 13 → F := B.mulVec y0
    have hAu : A.mulVec u = y0 := by
      dsimp [u]
      rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
    have huH : u ∈ H := by
      rw [LinearMap.mem_ker, hL, ← hrel u, hAu]
      simp only [y0, dif_pos rfl, dif_neg hr.symm]
      exact mul_neg_div_cancel v1 v2 (z ⟨r2, hr.symm⟩) hv1
    refine ⟨⟨u, huH⟩, funext fun t => ?_⟩
    dsimp only [Y, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.proj_apply, Matrix.mulVecLin_apply]
    rw [hAu]
    dsimp only [y0]
    exact dif_neg t.property
  obtain ⟨u, huX, huY⟩ := JaegerForms.avoid_two_families _ _
    (JaegerForms.independent_coordinates X hX) (JaegerForms.independent_coordinates Y hY)
    (smaller _ hdim)
  have hu_ne (t : Fin 13) (ht : t ≠ c1) : u.val t ≠ 0 := huX ⟨t, ht⟩
  have hAu_ne (t : Fin 13) (ht : t ≠ r1) : A.mulVec u.val t ≠ 0 := huY ⟨t, ht⟩
  have hLu : w1 * u.val c1 + w2 * u.val c2 = 0 := by
    rw [← hL]
    exact LinearMap.mem_ker.mp u.property
  have hRu : v1 * A.mulVec u.val r1 + v2 * A.mulVec u.val r2 = 0 := by
    rw [hrel u.val, hLu]
  refine ⟨u.val, A.mulVec u.val, fun t => ?_, fun t => ?_, rfl⟩
  · by_cases ht : t = c1
    · subst ht
      intro hz
      rw [hz, mul_zero, zero_add] at hLu
      exact (mul_eq_zero.mp hLu).elim hw2 (hu_ne c2 hc.symm)
    · exact hu_ne t ht
  · by_cases ht : t = r1
    · subst ht
      intro hz
      rw [hz, mul_zero, zero_add] at hRu
      exact (mul_eq_zero.mp hRu).elim hv2 (hAu_ne r2 hr.symm)
    · exact hAu_ne t ht

theorem dual_two_two (A : Mat 13) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < 13, Good m) : V A (2, 2) = 0 := by
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ha
  generalize A⁻¹ = B at hAB
  apply weightTable_eq_zero_of_forall
  intro y heqn
  change ((supportPositions (-(A.vecMul y))).card, (supportPositions y).card) = (2, 2) at heqn
  rw [supportPositions_neg] at heqn
  obtain ⟨hv, hu⟩ := Prod.mk.inj heqn
  obtain ⟨r1, r2, hr, hsupp_y⟩ := Finset.card_eq_two.mp hu
  obtain ⟨c1, c2, hc, hsupp_v⟩ := Finset.card_eq_two.mp hv
  have hv1 : y r1 ≠ 0 := (Finset.mem_filter.mp (show r1 ∈ supportPositions y by simp [hsupp_y])).2
  have hv2 : y r2 ≠ 0 := (Finset.mem_filter.mp (show r2 ∈ supportPositions y by simp [hsupp_y])).2
  have hw1 : A.vecMul y c1 ≠ 0 :=
    (Finset.mem_filter.mp (show c1 ∈ supportPositions (A.vecMul y) by simp [hsupp_v])).2
  have hw2 : A.vecMul y c2 ≠ 0 :=
    (Finset.mem_filter.mp (show c2 ∈ supportPositions (A.vecMul y) by simp [hsupp_v])).2
  have hrel : ∀ x : Fin 13 → F,
      y r1 * A.mulVec x r1 + y r2 * A.mulVec x r2 = A.vecMul y c1 * x c1 + A.vecMul y c2 * x c2 := by
    intro x
    have eqn := Matrix.dotProduct_mulVec y A x
    rw [dot_support_ab y, hsupp_y, Finset.sum_pair hr,
      dot_support_ab (A.vecMul y), hsupp_v, Finset.sum_pair hc] at eqn
    exact eqn
  exact no (dual_two_two_forms A B hAB smaller r1 r2 c1 c2 hr hc
    (y r1) (y r2) (A.vecMul y c1) (A.vecMul y c2) hv1 hv2 hw1 hw2 hrel)

theorem dual_le_four_zero (A : Mat 13) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < 13, Good m) (i j : ℕ) (h1 : 1 ≤ i + j) (h4 : i + j ≤ 4) :
    V A (i, j) = 0 := by
  match i, j with
  | 0, 0 => omega
  | 0, k + 1 =>
    exact V_eq_zero_of_valid A (by omega) (by omega) (axes A ha true 0 (k + 1) (by simp))
  | k + 1, 0 =>
    exact V_eq_zero_of_valid A (by omega) (by omega) (axes A ha true (k + 1) 0 (by simp))
  | 1, 1 => exact dual_one_one A ha no smaller
  | 2, 1 =>
    exact V_eq_zero_of_valid A (by omega) (by omega)
      (dual_one_two A ha no smaller 2 1 (Or.inl ⟨rfl, rfl⟩))
  | 1, 2 =>
    exact V_eq_zero_of_valid A (by omega) (by omega)
      (dual_one_two A ha no smaller 1 2 (Or.inr ⟨rfl, rfl⟩))
  | 3, 1 => exact dual_three_one A ha no smaller
  | 1, 3 => exact dual_one_three A ha no smaller
  | 2, 2 => exact dual_two_two A ha no smaller
  | 1, _ + 4 => omega
  | 2, _ + 3 => omega
  | 3, _ + 2 => omega
  | _ + 4, _ + 1 => omega

theorem row_wt_ge_four (A : Mat 13) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < 13, Good m) (r : Fin 13) :
    4 ≤ (supportPositions (A r)).card := by
  by_contra hlt
  have hlt' : (supportPositions (A r)).card < 4 := Nat.lt_of_not_ge hlt
  let w := (supportPositions (A r)).card
  let y : Fin 13 → F := Pi.single r 1
  have hsy : supportPositions y = {r} := by
    ext k
    by_cases hk : k = r <;> simp [supportPositions, y, Pi.single_apply, hk]
  have hvy : A.vecMul y = A r := by
    funext j
    simp [Matrix.vecMul, dotProduct, y, Pi.single_apply]
  have hpos : 0 < V A (w, 1) := by
    apply weightTable_pos_of_eq y
    change ((supportPositions (-(A.vecMul y))).card, (supportPositions y).card) = (w, 1)
    rw [supportPositions_neg, hvy, hsy, Finset.card_singleton]
  have hzero : V A (w, 1) = 0 := dual_le_four_zero A ha no smaller w 1 (by omega) (by omega)
  omega

theorem col_wt_ge_six (A : Mat 13)
    (hdist : ∀ v : Fin 13 → F, v ≠ 0 →
      7 ≤ (supportPositions v).card + (supportPositions (A.mulVec v)).card)
    (j : Fin 13) : 6 ≤ (supportPositions (fun i => A i j)).card := by
  let v : Fin 13 → F := Pi.single j 1
  have hv : v ≠ 0 := by
    intro h0
    have h1 : v j = 0 := congrFun h0 j
    simp [v] at h1
  have hsv : supportPositions v = {j} := by
    ext k
    by_cases hk : k = j <;> simp [supportPositions, v, Pi.single_apply, hk]
  have hAv : A.mulVec v = fun i => A i j := by
    funext i
    simp [Matrix.mulVec, dotProduct, v, Pi.single_apply]
  have h7 := hdist v hv
  rw [hsv, Finset.card_singleton, hAv] at h7
  omega

theorem dual_pair_wt_ge_three (A : Mat 13) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < 13, Good m) (r s : Fin 13) (hne : r ≠ s) (c : F) (hc : c ≠ 0) :
    3 ≤ (supportPositions (A r + c • A s)).card := by
  by_contra hlt
  have hlt' : (supportPositions (A r + c • A s)).card < 3 := Nat.lt_of_not_ge hlt
  let w := (supportPositions (A r + c • A s)).card
  let y : Fin 13 → F := Pi.single r 1 + Pi.single s c
  have hsy : supportPositions y = {r, s} := by
    ext k
    by_cases hkr : k = r
    · subst hkr
      simp [supportPositions, y, Pi.single_apply, hne]
    · by_cases hks : k = s
      · subst hks
        simp [supportPositions, y, Pi.single_apply, hkr, hc]
      · simp [supportPositions, y, Pi.single_apply, hkr, hks]
  have hvy : A.vecMul y = A r + c • A s := by
    funext j
    simp [Matrix.vecMul, dotProduct, y, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  have hpos : 0 < V A (w, 2) := by
    apply weightTable_pos_of_eq y
    change ((supportPositions (-(A.vecMul y))).card, (supportPositions y).card) = (w, 2)
    rw [supportPositions_neg, hvy, hsy, Finset.card_pair hne]
  have hzero : V A (w, 2) = 0 := dual_le_four_zero A ha no smaller w 2 (by omega) (by omega)
  omega

/-! ### 3. Module B: Theorem 1.1 (No (4, 2)-Block) -/

private theorem sum_fin4_perm {α : Type*} [AddCommMonoid α] (f : Fin 4 → α)
    (i j k l : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (∑ m : Fin 4, f m) = f i + f j + f k + f l := by
  have huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    have h1 : i ∉ ({j, k, l} : Finset (Fin 4)) := by simp [hij, hik, hil]
    have h2 : j ∉ ({k, l} : Finset (Fin 4)) := by simp [hjk, hjl]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair hkl]
    decide
  rw [← huniv]
  have h1 : i ∉ ({j, k, l} : Finset (Fin 4)) := by simp [hij, hik, hil]
  have h2 : j ∉ ({k, l} : Finset (Fin 4)) := by simp [hjk, hjl]
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair hkl]
  ac_rfl

private theorem no_four_two_det (A B : Mat 13) (hab : A * B = 1) (no : ¬ Witness A)
    (smaller : ∀ m < 13, Good m) (r1 r2 : Fin 13)
    (idx : Fin 4 → Fin 13) (hidx : Function.Injective idx)
    (α b : Fin 4 → F) (hα : ∀ m, α m ≠ 0) (hb : ∀ m, b m ≠ 0) (hbinj : Function.Injective b)
    (hrow1 : ∀ x : Fin 13 → F, A.mulVec x r1 = ∑ m : Fin 4, α m * x (idx m))
    (hrow2 : ∀ x : Fin 13 → F, A.mulVec x r2 = ∑ m : Fin 4, b m * α m * x (idx m))
    (i j k l : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (α i * B.col r1 (idx i) + α j * B.col r1 (idx j)) *
      (b k * (α k * B.col r2 (idx k)) + b l * (α l * B.col r2 (idx l))) -
    (α i * B.col r2 (idx i) + α j * B.col r2 (idx j)) *
      (b k * (α k * B.col r1 (idx k)) + b l * (α l * B.col r1 (idx l))) = 0 := by
  classical
  by_contra hD
  let u1 := B.col r1
  let u2 := B.col r2
  have hu1 : A.mulVec u1 = Pi.single r1 1 := by
    dsimp [u1]
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, hab, Matrix.one_mulVec]
  have hu2 : A.mulVec u2 = Pi.single r2 1 := by
    dsimp [u2]
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, hab, Matrix.one_mulVec]
  let L1 : Module.Dual F (Fin 13 → F) :=
    α i • LinearMap.proj (idx i) + α j • LinearMap.proj (idx j)
  let L2 : Module.Dual F (Fin 13 → F) :=
    (b k * α k) • LinearMap.proj (idx k) + (b l * α l) • LinearMap.proj (idx l)
  have hL1 (x : Fin 13 → F) : L1 x = α i * x (idx i) + α j * x (idx j) := by simp [L1]
  have hL2 (x : Fin 13 → F) : L2 x = b k * α k * x (idx k) + b l * α l * x (idx l) := by
    simp [L2]
  have hD' : L1 u1 * L2 u2 - L1 u2 * L2 u1 ≠ 0 := by
    simpa only [hL1, hL2, mul_assoc] using hD
  let H : Submodule F (Fin 13 → F) := LinearMap.ker L1 ⊓ LinearMap.ker L2
  have hproper : H ≠ ⊤ := by
    intro he
    have hmem : Pi.single (idx i) (1 : F) ∈ H := he ▸ Submodule.mem_top
    have hz : L1 (Pi.single (idx i) (1 : F)) = 0 := LinearMap.mem_ker.mp hmem.1
    have hij' : idx j ≠ idx i := fun h => hij (hidx h).symm
    rw [hL1, Pi.single_eq_same, Pi.single_eq_of_ne hij'] at hz
    simp only [mul_one, mul_zero, add_zero] at hz
    exact hα i hz
  have hdim : Module.finrank F H < 13 := by simpa using Submodule.finrank_lt hproper
  have hne_ij : idx i ≠ idx j := fun h => hij (hidx h)
  have hne_ik : idx i ≠ idx k := fun h => hik (hidx h)
  have hne_il : idx i ≠ idx l := fun h => hil (hidx h)
  have hne_jk : idx j ≠ idx k := fun h => hjk (hidx h)
  have hne_jl : idx j ≠ idx l := fun h => hjl (hidx h)
  have hne_kl : idx k ≠ idx l := fun h => hkl (hidx h)
  let X : H →ₗ[F] ({t : Fin 13 // t ≠ idx i ∧ t ≠ idx k} → F) :=
    LinearMap.pi (fun t => (LinearMap.proj t.val).comp H.subtype)
  have hX : Function.Surjective X := by
    intro z
    let u : Fin 13 → F := fun t =>
      if hti : t = idx i then -(α j / α i) * z ⟨idx j, hne_ij.symm, hne_jk⟩
      else if htk : t = idx k then -(b l * α l / (b k * α k)) * z ⟨idx l, hne_il.symm, hne_kl.symm⟩
      else z ⟨t, hti, htk⟩
    have huH : u ∈ H := by
      refine ⟨?_, ?_⟩
      · change L1 u = 0
        rw [hL1]
        simp only [u, dif_pos rfl, dif_neg hne_ij.symm, dif_neg hne_jk]
        exact mul_neg_div_cancel (α i) (α j) (z ⟨idx j, hne_ij.symm, hne_jk⟩) (hα i)
      · change L2 u = 0
        rw [hL2]
        simp only [u, dif_neg hne_ik.symm, dif_neg hne_il.symm, dif_neg hne_kl.symm]
        exact mul_neg_div_cancel (b k * α k) (b l * α l)
          (z ⟨idx l, hne_il.symm, hne_kl.symm⟩) (mul_ne_zero (hb k) (hα k))
    refine ⟨⟨u, huH⟩, funext fun t => ?_⟩
    dsimp only [X, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.proj_apply, u]
    rw [dif_neg t.property.1, dif_neg t.property.2]
  let Y : H →ₗ[F] ({t : Fin 13 // t ≠ r1 ∧ t ≠ r2} → F) :=
    LinearMap.pi (fun t => ((LinearMap.proj t.val).comp A.mulVecLin).comp H.subtype)
  have hY : Function.Surjective Y := by
    intro z
    let y0 : Fin 13 → F := fun t =>
      if h1 : t = r1 then 0 else if h2 : t = r2 then 0 else z ⟨t, h1, h2⟩
    let x0 : Fin 13 → F := B.mulVec y0
    have hx0 : A.mulVec x0 = y0 := by
      dsimp [x0]
      rw [Matrix.mulVec_mulVec, hab, Matrix.one_mulVec]
    let D := L1 u1 * L2 u2 - L1 u2 * L2 u1
    let c1 := (L2 u2 * L1 x0 - L1 u2 * L2 x0) / D
    let c2 := (L1 u1 * L2 x0 - L2 u1 * L1 x0) / D
    let u : Fin 13 → F := x0 - c1 • u1 - c2 • u2
    have huH : u ∈ H := by
      refine ⟨?_, ?_⟩
      · change L1 u = 0
        dsimp only [u, c1, c2, D]
        rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        exact cramer_row1 (L1 u1) (L1 u2) (L2 u1) (L2 u2) (L1 x0) (L2 x0) hD'
      · change L2 u = 0
        dsimp only [u, c1, c2, D]
        rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        exact cramer_row2 (L1 u1) (L1 u2) (L2 u1) (L2 u2) (L1 x0) (L2 x0) hD'
    refine ⟨⟨u, huH⟩, funext fun t => ?_⟩
    dsimp only [Y, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.proj_apply, Matrix.mulVecLin_apply, u]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hx0, hu1, hu2,
      Pi.single_eq_of_ne t.property.1, Pi.single_eq_of_ne t.property.2,
      smul_zero, smul_zero, sub_zero, sub_zero]
    dsimp only [y0]
    rw [dif_neg t.property.1, dif_neg t.property.2]
  obtain ⟨u, huX, huY⟩ := JaegerForms.avoid_two_families _ _
    (JaegerForms.independent_coordinates X hX) (JaegerForms.independent_coordinates Y hY)
    (smaller _ hdim)
  have hu_ne (t : Fin 13) (h1 : t ≠ idx i) (h2 : t ≠ idx k) : u.val t ≠ 0 := huX ⟨t, h1, h2⟩
  have hAu_ne (t : Fin 13) (h1 : t ≠ r1) (h2 : t ≠ r2) : A.mulVec u.val t ≠ 0 := huY ⟨t, h1, h2⟩
  have hL1u : α i * u.val (idx i) + α j * u.val (idx j) = 0 := by
    rw [← hL1]
    exact LinearMap.mem_ker.mp u.property.1
  have hL2u : b k * α k * u.val (idx k) + b l * α l * u.val (idx l) = 0 := by
    rw [← hL2]
    exact LinearMap.mem_ker.mp u.property.2
  have huj : u.val (idx j) ≠ 0 := hu_ne (idx j) hne_ij.symm hne_jk
  have hul : u.val (idx l) ≠ 0 := hu_ne (idx l) hne_il.symm hne_kl.symm
  apply no
  refine ⟨u.val, A.mulVec u.val, fun t => ?_, fun t => ?_, rfl⟩
  · by_cases hti : t = idx i
    · rw [hti]
      intro hz
      rw [hz, mul_zero, zero_add] at hL1u
      exact (mul_eq_zero.mp hL1u).elim (hα j) huj
    · by_cases htk : t = idx k
      · rw [htk]
        intro hz
        rw [hz, mul_zero, zero_add] at hL2u
        exact (mul_eq_zero.mp hL2u).elim (mul_ne_zero (hb l) (hα l)) hul
      · exact hu_ne t hti htk
  · by_cases ht1 : t = r1
    · rw [ht1]
      intro hz
      have h1 : A.mulVec u.val r1 = α i * u.val (idx i) + α j * u.val (idx j) +
          α k * u.val (idx k) + α l * u.val (idx l) := by
        rw [hrow1 u.val, sum_fin4_perm _ i j k l hij hik hil hjk hjl hkl]
      have hprod : (b k - b l) * (α l * u.val (idx l)) = 0 := by
        linear_combination b k * hz - b k * h1 - b k * hL1u - hL2u
      have hbk_ne : b k - b l ≠ 0 := sub_ne_zero.mpr (fun h => hkl (hbinj h))
      exact (mul_eq_zero.mp hprod).elim hbk_ne (mul_ne_zero (hα l) hul)
    · by_cases ht2 : t = r2
      · rw [ht2]
        intro hz
        have h2 : A.mulVec u.val r2 = b i * α i * u.val (idx i) + b j * α j * u.val (idx j) +
            b k * α k * u.val (idx k) + b l * α l * u.val (idx l) := by
          rw [hrow2 u.val, sum_fin4_perm _ i j k l hij hik hil hjk hjl hkl]
        have hprod : (b j - b i) * (α j * u.val (idx j)) = 0 := by
          linear_combination hz - h2 - b i * hL1u - hL2u
        have hbj_ne : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hbinj h).symm)
        exact (mul_eq_zero.mp hprod).elim hbj_ne (mul_ne_zero (hα j) huj)
      · exact hAu_ne t ht1 ht2

private theorem no_four_two_algebra (b p q : Fin 4 → F)
    (hp_sum : p 0 + p 1 + p 2 + p 3 = 1)
    (hq_sum : q 0 + q 1 + q 2 + q 3 = 0)
    (hbp_sum : b 0 * p 0 + b 1 * p 1 + b 2 * p 2 + b 3 * p 3 = 0)
    (hbq_sum : b 0 * q 0 + b 1 * q 1 + b 2 * q 2 + b 3 * q 3 = 1)
    (hdet : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      (p i + p j) * (b k * q k + b l * q l) - (q i + q j) * (b k * p k + b l * p l) = 0) :
    False := by
  have e01 := hdet 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e23 := hdet 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e02 := hdet 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e13 := hdet 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e03 := hdet 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e12 := hdet 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd01 : (p 0 - b 0 * q 0) + (p 1 - b 1 * q 1) = 0 := by
    linear_combination e01 - e23 + (b 0 * q 0 + b 1 * q 1) * hp_sum - (p 0 + p 1) * hbq_sum
      - (b 0 * p 0 + b 1 * p 1) * hq_sum + (q 0 + q 1) * hbp_sum
  have hd02 : (p 0 - b 0 * q 0) + (p 2 - b 2 * q 2) = 0 := by
    linear_combination e02 - e13 + (b 0 * q 0 + b 2 * q 2) * hp_sum - (p 0 + p 2) * hbq_sum
      - (b 0 * p 0 + b 2 * p 2) * hq_sum + (q 0 + q 2) * hbp_sum
  have hd12 : (p 1 - b 1 * q 1) + (p 2 - b 2 * q 2) = 0 := by
    linear_combination e12 - e03 + (b 1 * q 1 + b 2 * q 2) * hp_sum - (p 1 + p 2) * hbq_sum
      - (b 1 * p 1 + b 2 * p 2) * hq_sum + (q 1 + q 2) * hbp_sum
  have hd03 : (p 0 - b 0 * q 0) + (p 3 - b 3 * q 3) = 0 := by
    linear_combination e03 - e12 + (b 0 * q 0 + b 3 * q 3) * hp_sum - (p 0 + p 3) * hbq_sum
      - (b 0 * p 0 + b 3 * p 3) * hq_sum + (q 0 + q 3) * hbp_sum
  have h2ne : (2 : F) ≠ 0 := by decide
  have hp0 : p 0 = b 0 * q 0 := by
    have h : 2 * (p 0 - b 0 * q 0) = 0 := by linear_combination hd01 + hd02 - hd12
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h2ne)
  have hp1 : p 1 = b 1 * q 1 := by linear_combination hd01 - hp0
  have hp2 : p 2 = b 2 * q 2 := by linear_combination hd02 - hp0
  have hp3 : p 3 = b 3 * q 3 := by linear_combination hd03 - hp0
  rw [hp0, hp1, hp2, hp3] at e01 e23 e02 e13 e03 e12
  have hfinal : (2 : F) = 0 := by
    linear_combination
      (e01 + e23 + e02 + e13 + e03 + e12)
      - 2 * (b 0 * q 0 + b 1 * q 1 + b 2 * q 2 + b 3 * q 3 + 1) * hbq_sum
      + 2 * (b 0 * (b 0 * q 0) + b 1 * (b 1 * q 1) + b 2 * (b 2 * q 2) + b 3 * (b 3 * q 3)) * hq_sum
  exact h2ne hfinal

theorem no_four_two_block (A : Mat 13) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < 13, Good m) (r1 r2 : Fin 13) (hne : r1 ≠ r2) :
    5 ≤ (supportPositions (A r1) ∪ supportPositions (A r2)).card := by
  classical
  by_contra hlt
  have hlt' : (supportPositions (A r1) ∪ supportPositions (A r2)).card < 5 := Nat.lt_of_not_ge hlt
  let S := supportPositions (A r1) ∪ supportPositions (A r2)
  have hS_le : S.card ≤ 4 := Nat.lt_succ_iff.mp hlt'
  have hr1_ge : 4 ≤ (supportPositions (A r1)).card := row_wt_ge_four A ha no smaller r1
  have hr2_ge : 4 ≤ (supportPositions (A r2)).card := row_wt_ge_four A ha no smaller r2
  have hr1_sub : supportPositions (A r1) ⊆ S := Finset.subset_union_left
  have hr2_sub : supportPositions (A r2) ⊆ S := Finset.subset_union_right
  have hS_card : S.card = 4 := by
    have := Finset.card_le_card hr1_sub
    omega
  have hsupp1 : supportPositions (A r1) = S :=
    Finset.eq_of_subset_of_card_le hr1_sub (by omega)
  have hsupp2 : supportPositions (A r2) = S :=
    Finset.eq_of_subset_of_card_le hr2_sub (by omega)
  let e : Fin 4 ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  let idx : Fin 4 → Fin 13 := fun m => (e m).val
  have hidx_inj : Function.Injective idx := fun m1 m2 h =>
    e.injective (Subtype.ext h)
  have hS_eq_img : S = Finset.univ.image idx := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hj
      exact ⟨e.symm ⟨j, hj⟩, by simp [idx]⟩
    · rintro ⟨m, rfl⟩
      exact (e m).property
  let α : Fin 4 → F := fun m => A r1 (idx m)
  let β : Fin 4 → F := fun m => A r2 (idx m)
  let b : Fin 4 → F := fun m => β m / α m
  have hα : ∀ m, α m ≠ 0 := fun m => by
    have hm : idx m ∈ supportPositions (A r1) := hsupp1.symm ▸ (e m).property
    exact (Finset.mem_filter.mp hm).2
  have hβ : ∀ m, β m ≠ 0 := fun m => by
    have hm : idx m ∈ supportPositions (A r2) := hsupp2.symm ▸ (e m).property
    exact (Finset.mem_filter.mp hm).2
  have hb : ∀ m, b m ≠ 0 := fun m => div_ne_zero (hβ m) (hα m)
  have hβ_eq : ∀ m, β m = b m * α m := fun m => (div_mul_cancel₀ (β m) (hα m)).symm
  have hbinj : Function.Injective b := by
    intro m1 m2 hbm
    by_contra hmne
    have hsub : supportPositions (A r2 + (-b m1) • A r1) ⊆ S \ {idx m1, idx m2} := by
      intro j hj
      have hjne : A r2 j + (-b m1) * A r1 j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hjS : j ∈ S := by
        by_contra hnot
        have h1 : A r1 j = 0 := by
          by_contra hnz
          exact hnot (hsupp1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
        have h2 : A r2 j = 0 := by
          by_contra hnz
          exact hnot (hsupp2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
        exact hjne (by simp [h1, h2])
      refine Finset.mem_sdiff.mpr ⟨hjS, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro rfl
        apply hjne
        change β m1 + (-b m1) * α m1 = 0
        rw [hβ_eq m1]; ring
      · rintro rfl
        apply hjne
        change β m2 + (-b m1) * α m2 = 0
        rw [hbm, hβ_eq m2]; ring
    have hpair_sub : ({idx m1, idx m2} : Finset (Fin 13)) ⊆ S := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj2
      · exact (e m1).property
      · rw [Finset.mem_singleton.mp hj2]
        exact (e m2).property
    have hcard_le : (supportPositions (A r2 + (-b m1) • A r1)).card ≤ 2 := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpair_sub, hS_card,
        Finset.card_pair (fun h => hmne (hidx_inj h))] at hle
      omega
    have hge3 := dual_pair_wt_ge_three A ha no smaller r2 r1 hne.symm (-b m1)
      (neg_ne_zero.mpr (hb m1))
    omega
  have hrow1 : ∀ x : Fin 13 → F, A.mulVec x r1 = ∑ m : Fin 4, α m * x (idx m) := by
    intro x
    change A r1 ⬝ᵥ x = _
    rw [dot_support_ab, hsupp1, hS_eq_img,
      Finset.sum_image (fun m1 _ m2 _ h => hidx_inj h)]
  have hrow2 : ∀ x : Fin 13 → F, A.mulVec x r2 = ∑ m : Fin 4, b m * α m * x (idx m) := by
    intro x
    change A r2 ⬝ᵥ x = _
    rw [dot_support_ab, hsupp2, hS_eq_img,
      Finset.sum_image (fun m1 _ m2 _ h => hidx_inj h)]
    apply Finset.sum_congr rfl
    intro m _
    change β m * x (idx m) = b m * α m * x (idx m)
    rw [hβ_eq m]
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ha
  generalize A⁻¹ = B at hAB
  let p : Fin 4 → F := fun m => α m * B.col r1 (idx m)
  let q : Fin 4 → F := fun m => α m * B.col r2 (idx m)
  have hu1 : A.mulVec (B.col r1) = Pi.single r1 1 := by
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  have hu2 : A.mulVec (B.col r2) = Pi.single r2 1 := by
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  have hp_sum : p 0 + p 1 + p 2 + p 3 = 1 := by
    have h := hrow1 (B.col r1)
    rw [hu1, Pi.single_eq_same, Fin.sum_univ_four] at h
    exact h.symm
  have hq_sum : q 0 + q 1 + q 2 + q 3 = 0 := by
    have h := hrow1 (B.col r2)
    rw [hu2, Pi.single_eq_of_ne hne, Fin.sum_univ_four] at h
    exact h.symm
  have hbp_sum : b 0 * p 0 + b 1 * p 1 + b 2 * p 2 + b 3 * p 3 = 0 := by
    have h := hrow2 (B.col r1)
    rw [hu1, Pi.single_eq_of_ne hne.symm, Fin.sum_univ_four] at h
    simpa only [p, mul_assoc] using h.symm
  have hbq_sum : b 0 * q 0 + b 1 * q 1 + b 2 * q 2 + b 3 * q 3 = 1 := by
    have h := hrow2 (B.col r2)
    rw [hu2, Pi.single_eq_same, Fin.sum_univ_four] at h
    simpa only [q, mul_assoc] using h.symm
  exact no_four_two_algebra b p q hp_sum hq_sum hbp_sum hbq_sum
    (fun i j k l hij hik hil hjk hjl hkl =>
      no_four_two_det A B hAB no smaller r1 r2 idx hidx_inj α b hα hb hbinj hrow1 hrow2
        i j k l hij hik hil hjk hjl hkl)

end JaegerN13


namespace JaegerN13
open Finset Matrix JaegerCounting JaegerMoment JaegerMatrix

def gtCoef (w : ℕ) : ℤ :=
  match w with
  | 4 => 26 | 5 => 29 | 6 => 22 | 7 => 15 | 8 => 9
  | 9 => 1 | 10 => -7 | 11 => -16 | 12 => -25 | 13 => -35
  | _ => 0

def cutCoef (inv : Bool) (b : Bool) (p : ℕ × ℕ) : ℤ :=
  let q := if inv then (p.2, p.1) else p
  match b with
  | false => if q.1 = 1 ∧ 6 ≤ q.2 ∧ q.2 ≤ 13 then -(↑(q.2.choose 2) : ℤ) else 0
  | true =>
      if q = (3, 2) then 4
      else if q.2 = 1 ∧ 4 ≤ q.1 ∧ q.1 ≤ 13 then -(gtCoef q.1)
      else 0

-- ---------------------------------------------------------------------------
-- Support helpers & inverse weight-table symmetry
-- ---------------------------------------------------------------------------

private theorem mem_supp {n : ℕ} (v : Fin n → F) (i : Fin n) :
    i ∈ supportPositions v ↔ v i ≠ 0 := by
  simp [supportPositions]

private theorem supp_neg {n : ℕ} (v : Fin n → F) :
    supportPositions (-v) = supportPositions v := by
  ext i
  simp [supportPositions]

private theorem supp_smul {n : ℕ} (c : F) (hc : c ≠ 0) (v : Fin n → F) :
    supportPositions (c • v) = supportPositions v := by
  ext i
  simp [supportPositions, hc]

theorem W_inv {n : ℕ} (A : JaegerMatrix.Mat n) (ha : IsUnit A.det) (i j : ℕ) :
    JaegerMatrix.W A⁻¹ (i, j) = JaegerMatrix.W A (j, i) := by
  have hab := Matrix.mul_nonsing_inv A ha
  have hba := Matrix.nonsing_inv_mul A ha
  let e : (Fin n → F) ≃ (Fin n → F) := {
    toFun := A.mulVec
    invFun := A⁻¹.mulVec
    left_inv := fun x => by rw [Matrix.mulVec_mulVec, hba, Matrix.one_mulVec]
    right_inv := fun y => by rw [Matrix.mulVec_mulVec, hab, Matrix.one_mulVec]
  }
  unfold JaegerMatrix.W weightTable
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine (Fintype.card_congr (e.subtypeEquiv fun x => ?_)).symm
  change blockWeights (graphWord A x) = (j, i) ↔
    blockWeights (graphWord A⁻¹ (A.mulVec x)) = (i, j)
  have hinv : A⁻¹.mulVec (A.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, hba, Matrix.one_mulVec]
  simp only [blockWeights, graphWord, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    hinv, Prod.mk.injEq, and_comm]

theorem V_inv {n : ℕ} (A : JaegerMatrix.Mat n) (ha : IsUnit A.det) (i j : ℕ) :
    JaegerMatrix.V A⁻¹ (i, j) = JaegerMatrix.V A (j, i) := by
  have hab := Matrix.mul_nonsing_inv A ha
  have hba := Matrix.nonsing_inv_mul A ha
  let e : (Fin n → F) ≃ (Fin n → F) := {
    toFun := A.vecMul
    invFun := A⁻¹.vecMul
    left_inv := fun y => by dsimp only; rw [Matrix.vecMul_vecMul, hab, Matrix.vecMul_one]
    right_inv := fun z => by dsimp only; rw [Matrix.vecMul_vecMul, hba, Matrix.vecMul_one]
  }
  unfold JaegerMatrix.V weightTable
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine (Fintype.card_congr (e.subtypeEquiv fun y => ?_)).symm
  change blockWeights (dualWord A y) = (j, i) ↔
    blockWeights (dualWord A⁻¹ (A.vecMul y)) = (i, j)
  have hinv : A⁻¹.vecMul (A.vecMul y) = y := by
    rw [Matrix.vecMul_vecMul, hab, Matrix.vecMul_one]
  simp only [blockWeights, dualWord, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    hinv, supp_neg, Prod.mk.injEq, and_comm]

-- ---------------------------------------------------------------------------
-- Module C: Bridges, overlap double-counting, projective weight-sum,
-- pairwise k(r, s) classification, and linear-algebraic cluster bounds
-- ---------------------------------------------------------------------------

def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2

def kPair {n : ℕ} (A : JaegerMatrix.Mat n) (r s : Fin n) : ℕ :=
  (univ.filter fun c : F => c ≠ 0 ∧ (supportPositions (A r + c • A s)).card = 3).card

def overlap {n : ℕ} (A : JaegerMatrix.Mat n) (r s : Fin n) : ℕ :=
  (supportPositions (A r) ∩ supportPositions (A s)).card

theorem W_one_col {n : ℕ} (A : JaegerMatrix.Mat n) (d : ℕ) :
    JaegerMatrix.W A (1, d) =
      4 * (univ.filter fun j : Fin n => (supportPositions (fun i => A i j)).card = d).card := by
  have h := JaegerMoment.weight_one_columns A d
  simp only [ZMod.card] at h
  change JaegerMatrix.W A (1, d) = _ at h
  rw [h, Nat.mul_comm]
  rfl

theorem V_row_one {n : ℕ} (A : JaegerMatrix.Mat n) (w : ℕ) :
    JaegerMatrix.V A (w, 1) =
      4 * (univ.filter fun r : Fin n => (supportPositions (A r)).card = w).card := by
  have hswap : JaegerMatrix.V A (w, 1) = JaegerMatrix.W A.transpose (1, w) := by
    unfold JaegerMatrix.V JaegerMatrix.W weightTable
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, blockWeights, dualWord, graphWord,
      Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec_transpose, supp_neg,
      Prod.mk.injEq, and_comm]
  rw [hswap, W_one_col]
  rfl

private theorem pair_eq_of_set_eq {n : ℕ} {r1 s1 r2 s2 : Fin n}
    (h1 : r1 < s1) (h2 : r2 < s2) (heq : ({r1, s1} : Finset (Fin n)) = {r2, s2}) :
    r1 = r2 ∧ s1 = s2 := by
  have hr1 : r1 ∈ ({r2, s2} : Finset (Fin n)) := heq ▸ mem_insert_self r1 {s1}
  have hs1 : s1 ∈ ({r2, s2} : Finset (Fin n)) := heq ▸ mem_insert_of_mem (mem_singleton_self s1)
  have hr2 : r2 ∈ ({r1, s1} : Finset (Fin n)) := heq.symm ▸ mem_insert_self r2 {s2}
  simp only [mem_insert, mem_singleton] at hr1 hs1 hr2
  rcases hr1 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> rcases hr2 with h | h
  all_goals first
    | exact ⟨rfl, rfl⟩
    | (exfalso; omega)

private theorem vecMul_two_entries {n : ℕ} (A : JaegerMatrix.Mat n)
    {r s : Fin n} (hne : r ≠ s) (a c : F) :
    A.vecMul (fun i => if i = r then a else if i = s then a * c else 0) =
      a • (A r + c • A s) := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [Finset.sum_eq_add r s hne
    (fun i _ ⟨hir, his⟩ => by simp [hir, his])
    (fun hr => absurd (mem_univ r) hr)
    (fun hs => absurd (mem_univ s) hs)]
  simp only [if_true, hne.symm, if_false]
  ring

private theorem supp_two_entries {n : ℕ} {r s : Fin n} (hne : r ≠ s)
    {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) :
    supportPositions (fun i => if i = r then a else if i = s then a * c else 0) = {r, s} := by
  ext i
  rw [mem_supp]
  by_cases hir : i = r
  · subst hir; simp [ha]
  · by_cases his : i = s
    · subst his; simp [hir, mul_ne_zero ha hc]
    · simp [hir, his]

theorem V_three_two {n : ℕ} (A : JaegerMatrix.Mat n) :
    JaegerMatrix.V A (3, 2) = 4 * ∑ p ∈ orderedPairs n, kPair A p.1 p.2 := by
  classical
  let PType := {p : Fin n × Fin n // p.1 < p.2}
  let X := (Σ p : PType, {c : F // c ≠ 0 ∧ (supportPositions (A p.val.1 + c • A p.val.2)).card = 3}) ×
    {a : F // a ≠ 0}
  let Y := {y : Fin n → F // blockWeights (dualWord A y) = (3, 2)}
  let mkY (r s : Fin n) (a c : F) : Fin n → F :=
    fun i => if i = r then a else if i = s then a * c else 0
  let f : X → Y := fun ⟨⟨⟨⟨r, s⟩, hrs⟩, ⟨c, hc, hwt⟩⟩, ⟨a, ha⟩⟩ =>
    ⟨mkY r s a c, by
      have hne : r ≠ s := ne_of_lt hrs
      change ((supportPositions (-(A.vecMul (mkY r s a c)))).card,
        (supportPositions (mkY r s a c)).card) = (3, 2)
      rw [supp_neg, vecMul_two_entries A hne a c, supp_smul a ha, hwt,
        supp_two_entries hne ha hc, Finset.card_pair hne]⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨⟨⟨r1, s1⟩, h1⟩, ⟨c1, hc1, hw1⟩⟩, ⟨a1, ha1⟩⟩
      ⟨⟨⟨⟨r2, s2⟩, h2⟩, ⟨c2, hc2, hw2⟩⟩, ⟨a2, ha2⟩⟩ heq
    have hy : mkY r1 s1 a1 c1 = mkY r2 s2 a2 c2 := congrArg Subtype.val heq
    have hsupp := congrArg supportPositions hy
    rw [supp_two_entries (ne_of_lt h1) ha1 hc1, supp_two_entries (ne_of_lt h2) ha2 hc2] at hsupp
    obtain ⟨rfl, rfl⟩ := pair_eq_of_set_eq h1 h2 hsupp
    have ha_eq : a1 = a2 := by
      have h := congrFun hy r1
      simp [mkY] at h
      exact h
    subst ha_eq
    have hc_eq : c1 = c2 := by
      have h := congrFun hy s1
      simp [mkY, (ne_of_lt h1).symm] at h
      exact h.resolve_right ha1
    subst hc_eq
    rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    change ((supportPositions (-(A.vecMul y))).card, (supportPositions y).card) = (3, 2) at hy
    obtain ⟨h3, h2⟩ := Prod.mk.inj hy
    rw [supp_neg] at h3
    obtain ⟨u, v, huv, hsupp⟩ := Finset.card_eq_two.mp h2
    have ⟨r, s, hrs, hsupp'⟩ : ∃ r s : Fin n, r < s ∧ supportPositions y = {r, s} := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact ⟨u, v, hlt, hsupp⟩
      · exact ⟨v, u, hgt, by rw [hsupp, Finset.pair_comm]⟩
    have hne : r ≠ s := ne_of_lt hrs
    have hr : y r ≠ 0 := (mem_supp y r).mp (hsupp' ▸ mem_insert_self r {s})
    have hs : y s ≠ 0 := (mem_supp y s).mp (hsupp' ▸ mem_insert_of_mem (mem_singleton_self s))
    let a : F := y r
    let c : F := y s / y r
    have ha : a ≠ 0 := hr
    have hc : c ≠ 0 := div_ne_zero hs hr
    have hac : a * c = y s := mul_div_cancel₀ (y s) hr
    have hy_eq : mkY r s a c = y := by
      funext i
      by_cases hir : i = r
      · subst hir; simp [mkY, a]
      · by_cases his : i = s
        · subst his; simp [mkY, hir, hac]
        · have hz : y i = 0 := by
            by_contra hnz
            have hm := (mem_supp y i).mpr hnz
            rw [hsupp', mem_insert, mem_singleton] at hm
            exact hm.elim hir his
          simp [mkY, hir, his, hz]
    have hwt : (supportPositions (A r + c • A s)).card = 3 := by
      rw [← supp_smul a ha, ← vecMul_two_entries A hne a c]
      change (supportPositions (A.vecMul (mkY r s a c))).card = 3
      rw [hy_eq]
      exact h3
    exact ⟨⟨⟨⟨(r, s), hrs⟩, ⟨c, hc, hwt⟩⟩, ⟨a, ha⟩⟩, Subtype.ext hy_eq⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  change Fintype.card X = Fintype.card Y at hcard
  unfold JaegerMatrix.V weightTable
  rw [← Fintype.card_subtype]
  change Fintype.card Y = _
  rw [← hcard]
  simp only [X, Fintype.card_prod, Fintype.card_sigma]
  have hnz : Fintype.card {a : F // a ≠ 0} = 4 := by
    have h := Fintype.card_subtype_compl (fun a : F => a = 0)
    simp only [ZMod.card, Fintype.card_unique] at h
    exact h
  rw [hnz, Nat.mul_comm]
  congr 1
  have hsum : (∑ p : PType, Fintype.card {c : F // c ≠ 0 ∧ (supportPositions (A p.val.1 + c • A p.val.2)).card = 3}) =
      ∑ p : PType, kPair A p.val.1 p.val.2 := by
    apply Finset.sum_congr rfl
    intro p _
    unfold kPair
    rw [Fintype.card_subtype]
  rw [hsum]
  exact (Finset.sum_subtype (orderedPairs n) (p := fun p : Fin n × Fin n => p.1 < p.2)
    (fun _ => by simp [orderedPairs]) (fun p => kPair A p.1 p.2)).symm

private theorem two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, ih]
    cases k with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private theorem card_orderedPairs_filter {n : ℕ} (S : Finset (Fin n)) :
    ((orderedPairs n).filter fun p => p.1 ∈ S ∧ p.2 ∈ S).card = S.card.choose 2 := by
  have hlt : ((orderedPairs n).filter fun p => p.1 ∈ S ∧ p.2 ∈ S) =
      S.offDiag.filter (fun p => p.1 < p.2) := by
    ext ⟨r, s⟩
    simp only [orderedPairs, mem_filter, mem_univ, true_and, mem_offDiag]
    constructor
    · rintro ⟨hlt, hr, hs⟩
      exact ⟨⟨hr, hs, ne_of_lt hlt⟩, hlt⟩
    · rintro ⟨⟨hr, hs, _⟩, hlt⟩
      exact ⟨hlt, hr, hs⟩
  have hgt_card : (S.offDiag.filter fun p => p.2 < p.1).card =
      (S.offDiag.filter fun p => p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro ⟨r, s⟩ hp
      simp only [mem_filter, mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    · intro p1 _ p2 _ h
      exact Prod.swap_injective h
    · intro ⟨r, s⟩ hp
      simp only [mem_filter, mem_offDiag] at hp
      exact ⟨(s, r), by simp [mem_offDiag, hp.1.1, hp.1.2.1, hp.1.2.2.symm, hp.2], rfl⟩
  have hpart : (S.offDiag.filter fun p => p.1 < p.2).card +
      (S.offDiag.filter fun p => ¬ (p.1 < p.2)).card = S.offDiag.card :=
    Finset.card_filter_add_card_filter_not _
  have hnot : (S.offDiag.filter fun p => ¬ (p.1 < p.2)) =
      S.offDiag.filter fun p => p.2 < p.1 := by
    ext ⟨r, s⟩
    simp only [mem_filter, mem_offDiag]
    constructor
    · rintro ⟨⟨hr, hs, hne⟩, hnl⟩
      exact ⟨⟨hr, hs, hne⟩, lt_of_le_of_ne (not_lt.mp hnl) hne.symm⟩
    · rintro ⟨⟨hr, hs, hne⟩, hlt⟩
      exact ⟨⟨hr, hs, hne⟩, not_lt_of_gt hlt⟩
  have hsub : S.card * S.card - S.card = S.card * (S.card - 1) := by
    cases h : S.card with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_succ, Nat.add_sub_cancel]
  rw [hlt]
  rw [hnot, hgt_card, Finset.offDiag_card, hsub, ← two_mul_choose_two] at hpart
  omega

theorem overlap_double_count {n : ℕ} (A : JaegerMatrix.Mat n) :
    ∑ p ∈ orderedPairs n, overlap A p.1 p.2 =
      ∑ j : Fin n, ((supportPositions (fun i => A i j)).card).choose 2 := by
  have hov : ∀ p : Fin n × Fin n, overlap A p.1 p.2 =
      ∑ j : Fin n, if A p.1 j ≠ 0 ∧ A p.2 j ≠ 0 then 1 else 0 := by
    intro p
    unfold overlap
    rw [← Finset.card_filter]
    congr 1
    ext j
    simp [supportPositions]
  simp_rw [hov]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.card_filter]
  have hfilt : ((orderedPairs n).filter fun p => A p.1 j ≠ 0 ∧ A p.2 j ≠ 0) =
      ((orderedPairs n).filter fun p => p.1 ∈ supportPositions (fun i => A i j) ∧
        p.2 ∈ supportPositions (fun i => A i j)) := by
    ext p
    simp [supportPositions]
  rw [hfilt, card_orderedPairs_filter]

theorem four_mul_overlap_sum (A : JaegerMatrix.Mat 13)
    (hcol : ∀ j : Fin 13, 6 ≤ (supportPositions (fun i => A i j)).card) :
    4 * ∑ p ∈ orderedPairs 13, overlap A p.1 p.2 =
      ∑ d ∈ Finset.Icc 6 13, d.choose 2 * JaegerMatrix.W A (1, d) := by
  rw [overlap_double_count]
  have hmaps : ∀ j ∈ (univ : Finset (Fin 13)),
      (supportPositions (fun i => A i j)).card ∈ Finset.Icc 6 13 := by
    intro j _
    rw [Finset.mem_Icc]
    exact ⟨hcol j, by simpa using Finset.card_le_univ (supportPositions (fun i => A i j))⟩
  have hfib := Finset.sum_fiberwise_of_maps_to' hmaps (fun d => d.choose 2)
  rw [← hfib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_const, smul_eq_mul, W_one_col]
  ring

private theorem coord_weight_sum : ∀ x y : F,
    (if x ≠ 0 ∨ y ≠ 0 then (5 : ℕ) else 0) =
      (if x ≠ 0 then 1 else 0) + (if y ≠ 0 then 1 else 0) +
      ∑ c ∈ (univ : Finset F).filter (· ≠ 0), if x + c * y ≠ 0 then 1 else 0 := by
  decide

theorem proj_weight_sum {n : ℕ} (u v : Fin n → F) :
    5 * (supportPositions u ∪ supportPositions v).card =
      (supportPositions u).card + (supportPositions v).card +
      ∑ c ∈ (univ : Finset F).filter (· ≠ 0), (supportPositions (u + c • v)).card := by
  have hlhs : 5 * (supportPositions u ∪ supportPositions v).card =
      ∑ j : Fin n, if u j ≠ 0 ∨ v j ≠ 0 then (5 : ℕ) else 0 := by
    have hu : supportPositions u ∪ supportPositions v =
        univ.filter (fun j : Fin n => u j ≠ 0 ∨ v j ≠ 0) := by
      ext j; simp [supportPositions]
    rw [hu, Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : u j ≠ 0 ∨ v j ≠ 0 <;> simp [h]
  have hr1 : (supportPositions u).card = ∑ j : Fin n, if u j ≠ 0 then (1 : ℕ) else 0 := by
    rw [supportPositions, Finset.card_filter]
  have hr2 : (supportPositions v).card = ∑ j : Fin n, if v j ≠ 0 then (1 : ℕ) else 0 := by
    rw [supportPositions, Finset.card_filter]
  have hr3 : (∑ c ∈ (univ : Finset F).filter (· ≠ 0), (supportPositions (u + c • v)).card) =
      ∑ j : Fin n, ∑ c ∈ (univ : Finset F).filter (· ≠ 0), if u j + c * v j ≠ 0 then (1 : ℕ) else 0 := by
    have hcard (c : F) : (supportPositions (u + c • v)).card =
        ∑ j : Fin n, if u j + c * v j ≠ 0 then (1 : ℕ) else 0 := by
      rw [supportPositions, Finset.card_filter]
      rfl
    simp_rw [hcard]
    rw [Finset.sum_comm]
  rw [hlhs, hr1, hr2, hr3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact coord_weight_sum (u j) (v j)

def HMat (w₁ w₂ : ℕ) : ℤ :=
  if (w₁ : ℤ) - w₂ ≤ 3 ∧ (w₂ : ℤ) - w₁ ≤ 3 then
    max (-max 0 ((w₁ : ℤ) + w₂ - 13))
      (4 - max (max 0 ((w₁ : ℤ) + w₂ - 13)) (((w₁ : ℤ) + w₂ - 2) / 2))
  else
    -max 0 ((w₁ : ℤ) + w₂ - 13)

private theorem HMat_symm (w₁ w₂ : ℕ) : HMat w₁ w₂ = HMat w₂ w₁ := by
  unfold HMat
  have hadd : (w₁ : ℤ) + w₂ = (w₂ : ℤ) + w₁ := add_comm _ _
  simp only [hadd, and_comm]

def excess (A : JaegerMatrix.Mat 13) (r s : Fin 13) : ℤ :=
  if kPair A r s = 2 then
    if (supportPositions (A r)).card = 6 ∧ (supportPositions (A s)).card = 6 then 2 else 3
  else 0

private theorem supp_add_smul_subset {n : ℕ} (u v : Fin n → F) (c : F) :
    supportPositions (u + c • v) ⊆ supportPositions u ∪ supportPositions v := by
  intro j hj
  rw [mem_supp] at hj
  rw [mem_union, mem_supp, mem_supp]
  by_cases hu : u j = 0
  · by_cases hv : v j = 0
    · exfalso; apply hj; simp [hu, hv]
    · exact Or.inr hv
  · exact Or.inl hu

private theorem symmDiff_subset_add_smul {n : ℕ} (u v : Fin n → F) (c : F) (hc : c ≠ 0) :
    (supportPositions u \ supportPositions v) ∪ (supportPositions v \ supportPositions u) ⊆
      supportPositions (u + c • v) := by
  intro j hj
  rw [mem_supp]
  rw [mem_union, mem_sdiff, mem_sdiff, mem_supp, mem_supp] at hj
  rcases hj with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · have hv0 : v j = 0 := not_not.mp hv
    simp [hv0, hu]
  · have hu0 : u j = 0 := not_not.mp hu
    simp [hu0, mul_ne_zero hc hv]

private theorem pair_k_facts (A : JaegerMatrix.Mat 13)
    (hrow : ∀ r : Fin 13, 4 ≤ (supportPositions (A r)).card)
    (hno42 : ∀ r1 r2 : Fin 13, r1 ≠ r2 →
      5 ≤ (supportPositions (A r1) ∪ supportPositions (A r2)).card)
    (r s : Fin 13) (hne : r ≠ s) :
    let w₁ := (supportPositions (A r)).card
    let w₂ := (supportPositions (A s)).card
    let t := overlap A r s
    let m := (supportPositions (A r) ∪ supportPositions (A s)).card
    let k := kPair A r s
    k ≤ 2 ∧
    (k = 2 →
      (m = 5 ∧ ((w₁ = 4 ∧ w₂ = 5) ∨ (w₁ = 5 ∧ w₂ = 4) ∨ (w₁ = 5 ∧ w₂ = 5))) ∨
      (m = 6 ∧ w₁ = 6 ∧ w₂ = 6)) ∧
    (4 * (k : ℤ) - (t : ℤ) ≤ HMat w₁ w₂ + excess A r s) := by
  dsimp only
  set w₁ := (supportPositions (A r)).card
  set w₂ := (supportPositions (A s)).card
  set t := overlap A r s
  set m := (supportPositions (A r) ∪ supportPositions (A s)).card
  set k := kPair A r s
  have hw1_lo : 4 ≤ w₁ := hrow r
  have hw2_lo : 4 ≤ w₂ := hrow s
  have hm_lo : 5 ≤ m := hno42 r s hne
  have hm_hi : m ≤ 13 := by
    simpa using Finset.card_le_univ (supportPositions (A r) ∪ supportPositions (A s))
  have htm : t + m = w₁ + w₂ := Finset.card_inter_add_card_union _ _
  have hw1_le_m : w₁ ≤ m := Finset.card_le_card subset_union_left
  have hw2_le_m : w₂ ≤ m := Finset.card_le_card subset_union_right
  have ht_le_w1 : t ≤ w₁ := Finset.card_le_card inter_subset_left
  have ht_le_w2 : t ≤ w₂ := Finset.card_le_card inter_subset_right
  set S_nz : Finset F := (univ : Finset F).filter (· ≠ 0)
  have hSnz_card : S_nz.card = 4 := by decide
  set S₃ : Finset F := S_nz.filter (fun c => (supportPositions (A r + c • A s)).card = 3)
  set S_oth : Finset F := S_nz.filter (fun c => ¬ (supportPositions (A r + c • A s)).card = 3)
  have hS3_eq : S₃ = univ.filter (fun c : F => c ≠ 0 ∧ (supportPositions (A r + c • A s)).card = 3) := by
    ext c; simp [S₃, S_nz]
  have hk_eq : k = S₃.card := by unfold k kPair; rw [hS3_eq]
  have hk_le4 : k ≤ 4 := by
    rw [hk_eq, ← hSnz_card]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hsum_le : (∑ c ∈ S_nz, (supportPositions (A r + c • A s)).card) ≤ 3 * k + m * (4 - k) := by
    have hpart := Finset.sum_filter_add_sum_filter_not S_nz
      (fun c => (supportPositions (A r + c • A s)).card = 3)
      (fun c => (supportPositions (A r + c • A s)).card)
    have h1 : (∑ c ∈ S₃, (supportPositions (A r + c • A s)).card) = 3 * k := by
      have hconst : ∑ c ∈ S₃, (supportPositions (A r + c • A s)).card = ∑ _c ∈ S₃, 3 := by
        apply Finset.sum_congr rfl
        intro c hc
        exact (Finset.mem_filter.mp hc).2
      rw [hconst, Finset.sum_const, smul_eq_mul, hk_eq, Nat.mul_comm]
    have hcard_oth : S_oth.card = 4 - k := by
      have hfc := Finset.card_filter_add_card_filter_not (s := S_nz)
        (fun c => (supportPositions (A r + c • A s)).card = 3)
      change S₃.card + S_oth.card = S_nz.card at hfc
      omega
    have h2 : (∑ c ∈ S_oth, (supportPositions (A r + c • A s)).card) ≤ m * (4 - k) := by
      calc (∑ c ∈ S_oth, (supportPositions (A r + c • A s)).card)
          ≤ ∑ _c ∈ S_oth, m := by
            apply Finset.sum_le_sum
            intro c _
            exact Finset.card_le_card (supp_add_smul_subset (A r) (A s) c)
        _ = S_oth.card * m := by rw [Finset.sum_const, smul_eq_mul]
        _ = m * (4 - k) := by rw [hcard_oth, Nat.mul_comm]
    change (∑ c ∈ S₃, (supportPositions (A r + c • A s)).card) +
        (∑ c ∈ S_oth, (supportPositions (A r + c • A s)).card) = _ at hpart
    rw [← hpart]
    exact Nat.add_le_add (le_of_eq h1) h2
  have hproj := proj_weight_sum (A r) (A s)
  have hmain : 5 * m ≤ w₁ + w₂ + 3 * k + m * (4 - k) := by
    change 5 * m = w₁ + w₂ + ∑ c ∈ S_nz, (supportPositions (A r + c • A s)).card at hproj
    omega
  have hk1_t : 1 ≤ k → w₁ + w₂ ≤ 2 * t + 3 := by
    intro hk1
    have hneS3 : S₃.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c, hc⟩ := hneS3
    rw [hS3_eq, Finset.mem_filter] at hc
    obtain ⟨_, hc0, hwt3⟩ := hc
    have hsub := symmDiff_subset_add_smul (A r) (A s) c hc0
    have hcard_le := Finset.card_le_card hsub
    rw [hwt3] at hcard_le
    have hdisj : Disjoint (supportPositions (A r) \ supportPositions (A s))
        (supportPositions (A s) \ supportPositions (A r)) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    rw [Finset.card_union_of_disjoint hdisj] at hcard_le
    have hs1 : (supportPositions (A r) \ supportPositions (A s)).card + t = w₁ :=
      Finset.card_sdiff_add_card_inter (supportPositions (A r)) (supportPositions (A s))
    have hs2 : (supportPositions (A s) \ supportPositions (A r)).card + t = w₂ := by
      have := Finset.card_sdiff_add_card_inter (supportPositions (A s)) (supportPositions (A r))
      rw [Finset.inter_comm] at this
      exact this
    omega
  have hk_le2 : k ≤ 2 := by
    by_contra hgt
    have hk34 : k = 3 ∨ k = 4 := by omega
    rcases hk34 with h | h <;> rw [h] at hmain <;> omega
  have hk2_cls : k = 2 →
      (m = 5 ∧ ((w₁ = 4 ∧ w₂ = 5) ∨ (w₁ = 5 ∧ w₂ = 4) ∨ (w₁ = 5 ∧ w₂ = 5))) ∨
      (m = 6 ∧ w₁ = 6 ∧ w₂ = 6) := by
    intro hk2
    rw [hk2] at hmain
    omega
  have hineq : 4 * (k : ℤ) - (t : ℤ) ≤ HMat w₁ w₂ + excess A r s := by
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with hk0 | hk1 | hk2
    · have hex : excess A r s = 0 := by unfold excess; change (if k = 2 then _ else 0) = 0; simp [hk0]
      rw [hk0, hex]
      unfold HMat
      split_ifs <;> omega
    · have ht1 : w₁ + w₂ ≤ 2 * t + 3 := hk1_t (by omega)
      have hex : excess A r s = 0 := by unfold excess; change (if k = 2 then _ else 0) = 0; simp [hk1]
      rw [hk1, hex]
      unfold HMat
      have hcond : (w₁ : ℤ) - w₂ ≤ 3 ∧ (w₂ : ℤ) - w₁ ≤ 3 := by omega
      rw [if_pos hcond]
      omega
    · have hcls := hk2_cls hk2
      have hex : excess A r s = if w₁ = 6 ∧ w₂ = 6 then 2 else 3 := by
        unfold excess
        change (if k = 2 then if w₁ = 6 ∧ w₂ = 6 then 2 else 3 else 0) = _
        simp [hk2]
      rw [hk2, hex]
      rcases hcls with ⟨hm5, ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩⟩ | ⟨hm6, hw1, hw2⟩
      · have ht4 : t = 4 := by omega
        rw [hw1, hw2, ht4]; decide
      · have ht4 : t = 4 := by omega
        rw [hw1, hw2, ht4]; decide
      · have ht5 : t = 5 := by omega
        rw [hw1, hw2, ht5]; decide
      · have ht6 : t = 6 := by omega
        rw [hw1, hw2, ht6]; decide
  exact ⟨hk_le2, hk2_cls, hineq⟩

theorem card_rows_supported_in (A : JaegerMatrix.Mat 13) (ha : IsUnit A.det)
    (S : Finset (Fin 13)) :
    (univ.filter fun r : Fin 13 => supportPositions (A r) ⊆ S).card ≤ S.card := by
  classical
  set T : Finset (Fin 13) := univ.filter fun r : Fin 13 => supportPositions (A r) ⊆ S
  let f : (T → F) → (S → F) := fun c j => ∑ r : T, c r * A r.val j.val
  have hinj : Function.Injective f := by
    intro c₁ c₂ hfc
    let y : Fin 13 → F := fun r => if h : r ∈ T then c₁ ⟨r, h⟩ - c₂ ⟨r, h⟩ else 0
    have hy : A.vecMul y = 0 := by
      ext j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      have hsumT : (∑ r : Fin 13, y r * A r j) = ∑ r : T, (c₁ r - c₂ r) * A r.val j := by
        calc (∑ r : Fin 13, y r * A r j)
            = ∑ r ∈ T, y r * A r j := by
                symm
                apply Finset.sum_subset (subset_univ T)
                intro r _ hr
                simp [y, hr]
          _ = ∑ r ∈ T.attach, (c₁ r - c₂ r) * A r.val j := by
                rw [← Finset.sum_attach T (fun r => y r * A r j)]
                apply Finset.sum_congr rfl
                intro r _
                simp [y, r.property]
          _ = ∑ r : T, (c₁ r - c₂ r) * A r.val j := rfl
      rw [hsumT]
      by_cases hj : j ∈ S
      · have hfj : f c₁ ⟨j, hj⟩ = f c₂ ⟨j, hj⟩ := congrFun hfc ⟨j, hj⟩
        simp only [f] at hfj
        have : (∑ r : T, (c₁ r - c₂ r) * A r.val j) =
            (∑ r : T, c₁ r * A r.val j) - (∑ r : T, c₂ r * A r.val j) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro r _
          ring
        rw [this, sub_eq_zero]
        exact hfj
      · apply Finset.sum_eq_zero
        intro r _
        have hrS : supportPositions (A r.val) ⊆ S := (Finset.mem_filter.mp r.property).2
        have hArj : A r.val j = 0 := by
          by_contra hnz
          exact hj (hrS ((mem_supp (A r.val) j).mpr hnz))
        rw [hArj, mul_zero]
    have hu := A.isUnit_iff_isUnit_det.mpr ha
    have hinj_vm := Matrix.vecMul_injective_iff_isUnit.mpr hu
    have hy0 : y = 0 := hinj_vm (by simpa [Matrix.vecMul_zero] using hy)
    funext r
    have hr0 : y r.val = 0 := congrFun hy0 r.val
    simp only [y, r.property, dite_true] at hr0
    exact sub_eq_zero.mp hr0
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fun, Fintype.card_coe, ZMod.card] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 5)).mp hcard

private theorem sum_orderedPairs_symm {n : ℕ} (g : Fin n → Fin n → ℤ) :
    (∑ p ∈ orderedPairs n, (g p.1 p.2 + g p.2 p.1)) + (∑ r : Fin n, g r r) =
      ∑ r : Fin n, ∑ s : Fin n, g r s := by
  have hprod : (∑ r : Fin n, ∑ s : Fin n, g r s) = ∑ p : Fin n × Fin n, g p.1 p.2 := by
    rw [Fintype.sum_prod_type]
  rw [hprod]
  let P_lt := orderedPairs n
  let P_gt := (univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1
  let P_eq := (univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2
  have hd1 : Disjoint P_lt P_gt := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [P_lt, orderedPairs, P_gt, mem_filter, mem_univ, true_and] at h1 h2
    exact not_lt_of_gt h1 h2
  have hd2 : Disjoint (P_lt ∪ P_gt) P_eq := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [mem_union, P_lt, orderedPairs, P_gt, P_eq, mem_filter, mem_univ, true_and] at h1 h2
    rcases h1 with h | h <;> rw [h2] at h <;> exact lt_irrefl _ h
  have huniv : P_lt ∪ P_gt ∪ P_eq = univ := by
    ext ⟨r, s⟩
    simp only [mem_union, P_lt, orderedPairs, P_gt, P_eq, mem_filter, mem_univ, true_and, iff_true]
    rcases lt_trichotomy r s with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  rw [← huniv, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_add_distrib]
  have hgt : (∑ p ∈ P_gt, g p.1 p.2) = ∑ p ∈ P_lt, g p.2 p.1 := by
    refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro ⟨r, s⟩ hp
      simp only [P_gt, P_lt, orderedPairs, mem_filter, mem_univ, true_and] at hp ⊢
      exact hp
    · intro p1 _ p2 _ h
      exact Prod.swap_injective h
    · intro ⟨r, s⟩ hp
      simp only [P_lt, orderedPairs, mem_filter, mem_univ, true_and] at hp
      exact ⟨(s, r), by simp [P_gt, hp], rfl⟩
    · intro ⟨r, s⟩ _
      rfl
  have heq : (∑ p ∈ P_eq, g p.1 p.2) = ∑ r : Fin n, g r r := by
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro ⟨r1, s1⟩ h1 ⟨r2, s2⟩ h2 h
      simp only [P_eq, mem_filter, mem_univ, true_and] at h1 h2
      dsimp only at h
      exact Prod.ext h (h1.symm.trans (h.trans h2))
    · intro r _
      exact ⟨(r, r), by simp [P_eq], rfl⟩
    · intro ⟨r, s⟩ hp
      simp only [P_eq, mem_filter, mem_univ, true_and] at hp
      rw [hp]
  rw [hgt, heq]

private theorem subset_of_union_card_eq {n : ℕ} {A B : Finset (Fin n)} (h : (A ∪ B).card = B.card) :
    A ⊆ B := by
  have heq : B = A ∪ B := Finset.eq_of_subset_of_card_le subset_union_right (le_of_eq h)
  exact heq.symm ▸ subset_union_left

private theorem excess_sum_le (A : JaegerMatrix.Mat 13) (ha : IsUnit A.det)
    (hrow : ∀ r : Fin 13, 4 ≤ (supportPositions (A r)).card)
    (hno42 : ∀ r1 r2 : Fin 13, r1 ≠ r2 →
      5 ≤ (supportPositions (A r1) ∪ supportPositions (A r2)).card) :
    (∑ p ∈ orderedPairs 13, excess A p.1 p.2) ≤
      12 * ↑((univ.filter fun r : Fin 13 => (supportPositions (A r)).card = 5).card) +
      5 * ↑((univ.filter fun r : Fin 13 => (supportPositions (A r)).card = 6).card) := by
  let charge (r₀ r : Fin 13) : ℤ :=
    if r ≠ r₀ ∧ supportPositions (A r) ⊆ supportPositions (A r₀) then
      if (supportPositions (A r₀)).card = 5 then 3
      else if (supportPositions (A r₀)).card = 6 then 1
      else 0
    else 0
  have hcharge_nonneg : ∀ r₀ r : Fin 13, 0 ≤ charge r₀ r := by
    intro r₀ r
    simp only [charge]
    split_ifs <;> omega
  have hpt : ∀ p ∈ orderedPairs 13, excess A p.1 p.2 ≤ charge p.1 p.2 + charge p.2 p.1 := by
    intro ⟨r, s⟩ hp
    dsimp only
    have hlt : r < s := (Finset.mem_filter.mp hp).2
    have hne : r ≠ s := ne_of_lt hlt
    by_cases hk2 : kPair A r s = 2
    · obtain ⟨_, hcls, _⟩ := pair_k_facts A hrow hno42 r s hne
      have hcases := hcls hk2
      rcases hcases with ⟨hm5, ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩⟩ | ⟨hm6, hw1, hw2⟩
      · have hsub : supportPositions (A r) ⊆ supportPositions (A s) :=
          subset_of_union_card_eq (by rw [hm5, hw2])
        have hch : charge s r = 3 := by simp [charge, hne, hsub, hw2]
        have hex : excess A r s = 3 := by simp [excess, hk2, hw1]
        have h0 := hcharge_nonneg r s
        omega
      · have hsub : supportPositions (A s) ⊆ supportPositions (A r) :=
          subset_of_union_card_eq (by rw [Finset.union_comm, hm5, hw1])
        have hch : charge r s = 3 := by simp [charge, hne.symm, hsub, hw1]
        have hex : excess A r s = 3 := by simp [excess, hk2, hw1]
        have h0 := hcharge_nonneg s r
        omega
      · have hsub1 : supportPositions (A s) ⊆ supportPositions (A r) :=
          subset_of_union_card_eq (by rw [Finset.union_comm, hm5, hw1])
        have hsub2 : supportPositions (A r) ⊆ supportPositions (A s) :=
          subset_of_union_card_eq (by rw [hm5, hw2])
        have hch1 : charge r s = 3 := by simp [charge, hne.symm, hsub1, hw1]
        have hch2 : charge s r = 3 := by simp [charge, hne, hsub2, hw2]
        have hex : excess A r s = 3 := by simp [excess, hk2, hw1]
        omega
      · have hsub1 : supportPositions (A s) ⊆ supportPositions (A r) :=
          subset_of_union_card_eq (by rw [Finset.union_comm, hm6, hw1])
        have hsub2 : supportPositions (A r) ⊆ supportPositions (A s) :=
          subset_of_union_card_eq (by rw [hm6, hw2])
        have hch1 : charge r s = 1 := by simp [charge, hne.symm, hsub1, hw1]
        have hch2 : charge s r = 1 := by simp [charge, hne, hsub2, hw2]
        have hex : excess A r s = 2 := by simp [excess, hk2, hw1, hw2]
        omega
    · have hex : excess A r s = 0 := by simp [excess, hk2]
      have h1 := hcharge_nonneg r s
      have h2 := hcharge_nonneg s r
      omega
  have hdiag : (∑ r : Fin 13, charge r r) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    simp [charge]
  have hstep1 : (∑ p ∈ orderedPairs 13, excess A p.1 p.2) ≤
      ∑ r₀ : Fin 13, ∑ r : Fin 13, charge r₀ r := by
    calc (∑ p ∈ orderedPairs 13, excess A p.1 p.2)
        ≤ ∑ p ∈ orderedPairs 13, (charge p.1 p.2 + charge p.2 p.1) :=
          Finset.sum_le_sum hpt
      _ = (∑ p ∈ orderedPairs 13, (charge p.1 p.2 + charge p.2 p.1)) + ∑ r : Fin 13, charge r r := by
          rw [hdiag, add_zero]
      _ = ∑ r₀ : Fin 13, ∑ r : Fin 13, charge r₀ r :=
          sum_orderedPairs_symm charge
  have hrow_bound (r₀ : Fin 13) : (∑ r : Fin 13, charge r₀ r) ≤
      (if (supportPositions (A r₀)).card = 5 then (12 : ℤ) else 0) +
      (if (supportPositions (A r₀)).card = 6 then (5 : ℤ) else 0) := by
    set T := univ.filter fun r : Fin 13 => supportPositions (A r) ⊆ supportPositions (A r₀)
    have hTle : T.card ≤ (supportPositions (A r₀)).card :=
      card_rows_supported_in A ha (supportPositions (A r₀))
    have hr0_mem : r₀ ∈ T := by simp [T]
    have herase : (univ.filter fun r : Fin 13 => r ≠ r₀ ∧ supportPositions (A r) ⊆ supportPositions (A r₀)) =
        T.erase r₀ := by
      ext r
      simp [T]
    have hcard_other : (univ.filter fun r : Fin 13 =>
        r ≠ r₀ ∧ supportPositions (A r) ⊆ supportPositions (A r₀)).card + 1 ≤
        (supportPositions (A r₀)).card := by
      rw [herase, Finset.card_erase_add_one hr0_mem]
      exact hTle
    by_cases h5 : (supportPositions (A r₀)).card = 5
    · have hsum : (∑ r : Fin 13, charge r₀ r) =
          3 * ↑((univ.filter fun r : Fin 13 => r ≠ r₀ ∧ supportPositions (A r) ⊆ supportPositions (A r₀)).card) := by
        simp only [charge, h5, if_true, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hsum]
      simp only [h5, if_true, show (5 : ℕ) ≠ 6 by decide, if_false, add_zero]
      omega
    · by_cases h6 : (supportPositions (A r₀)).card = 6
      · have hsum : (∑ r : Fin 13, charge r₀ r) =
            ↑((univ.filter fun r : Fin 13 => r ≠ r₀ ∧ supportPositions (A r) ⊆ supportPositions (A r₀)).card) := by
          simp only [charge, h6, show (6 : ℕ) ≠ 5 by decide, if_false, if_true,
            Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul, mul_one]
        rw [hsum]
        simp only [h6, show (6 : ℕ) ≠ 5 by decide, if_false, if_true, zero_add]
        omega
      · have hsum : (∑ r : Fin 13, charge r₀ r) = 0 := by
          apply Finset.sum_eq_zero
          intro r _
          simp [charge, h5, h6]
        rw [hsum]
        simp [h5, h6]
  calc (∑ p ∈ orderedPairs 13, excess A p.1 p.2)
      ≤ ∑ r₀ : Fin 13, ∑ r : Fin 13, charge r₀ r := hstep1
    _ ≤ ∑ r₀ : Fin 13, ((if (supportPositions (A r₀)).card = 5 then (12 : ℤ) else 0) +
          (if (supportPositions (A r₀)).card = 6 then (5 : ℤ) else 0)) :=
        Finset.sum_le_sum fun r₀ _ => hrow_bound r₀
    _ = 12 * ↑((univ.filter fun r : Fin 13 => (supportPositions (A r)).card = 5).card) +
        5 * ↑((univ.filter fun r : Fin 13 => (supportPositions (A r)).card = 6).card) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        ring

-- ---------------------------------------------------------------------------
-- Module D: Cleared-denominator 7-square integer SOS & final cut theorems
-- ---------------------------------------------------------------------------

def gbFin (i : Fin 10) : ℤ :=
  match i.val with
  | 0 => 26 | 1 => 17 | 2 => 17 | 3 => 15 | 4 => 9
  | 5 => 1 | 6 => -7 | 7 => -16 | 8 => -25 | _ => -35

def HFin (i j : Fin 10) : ℤ := HMat (i.val + 4) (j.val + 4)

def sosSD (i j : Fin 10) : ℤ :=
  342720 * (-203) + 1113840 * (HFin i i + 2 * gbFin i + HFin j j + 2 * gbFin j) -
    28959840 * HFin i j

def sqVec (i0 j0 : Fin 10) (a b : ℤ) (i : Fin 10) : ℤ :=
  (if i = i0 then a else 0) - (if i = j0 then b else 0)

def sosP (i j : Fin 10) : ℤ :=
  5320 * sqVec 0 1 34 9 i * sqVec 0 1 34 9 j +
  425544 * sqVec 0 5 5 6 i * sqVec 0 5 5 6 j +
  456960 * sqVec 0 6 1 6 i * sqVec 0 6 1 6 j +
  499800 * sqVec 1 4 3 10 i * sqVec 1 4 3 10 j +
  276080 * sqVec 1 5 2 9 i * sqVec 1 5 2 9 j +
  70992 * sqVec 6 9 7 10 i * sqVec 6 9 7 10 j +
  11305 * sqVec 7 8 16 9 i * sqVec 7 8 16 9 j

def sosR (i j : Fin 10) : ℤ := sosSD i j - sosP i j

private theorem sosR_nonneg : ∀ i j : Fin 10, 0 ≤ sosR i j := by decide

private theorem quad_rank_one_nonneg (C : ℤ) (hC : 0 ≤ C) (v n : Fin 10 → ℤ) :
    0 ≤ ∑ i : Fin 10, ∑ j : Fin 10, (C * v i * v j) * n i * n j := by
  have heq : (∑ i : Fin 10, ∑ j : Fin 10, (C * v i * v j) * n i * n j) =
      C * ((∑ i : Fin 10, v i * n i) * (∑ j : Fin 10, v j * n j)) := by
    calc (∑ i : Fin 10, ∑ j : Fin 10, (C * v i * v j) * n i * n j)
        = ∑ i : Fin 10, (C * v i * n i) * (∑ j : Fin 10, v j * n j) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = (∑ i : Fin 10, C * v i * n i) * (∑ j : Fin 10, v j * n j) := by
            rw [← Finset.sum_mul]
      _ = C * ((∑ i : Fin 10, v i * n i) * (∑ j : Fin 10, v j * n j)) := by
            rw [← mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
  rw [heq]
  exact mul_nonneg hC (mul_self_nonneg _)

theorem sos_quad_le (n : Fin 10 → ℤ) (hn : ∀ i : Fin 10, 0 ≤ n i)
    (hsum : ∑ i : Fin 10, n i = 13) :
    (∑ i : Fin 10, ∑ j : Fin 10, HFin i j * n i * n j) - (∑ i : Fin 10, HFin i i * n i) ≤
      2 * (∑ i : Fin 10, gbFin i * n i) - 406 := by
  have hP_nonneg : 0 ≤ ∑ i : Fin 10, ∑ j : Fin 10, sosP i j * n i * n j := by
    have hsplit : (∑ i : Fin 10, ∑ j : Fin 10, sosP i j * n i * n j) =
        (∑ i : Fin 10, ∑ j : Fin 10, (5320 * sqVec 0 1 34 9 i * sqVec 0 1 34 9 j) * n i * n j) +
        (∑ i : Fin 10, ∑ j : Fin 10, (425544 * sqVec 0 5 5 6 i * sqVec 0 5 5 6 j) * n i * n j) +
        (∑ i : Fin 10, ∑ j : Fin 10, (456960 * sqVec 0 6 1 6 i * sqVec 0 6 1 6 j) * n i * n j) +
        (∑ i : Fin 10, ∑ j : Fin 10, (499800 * sqVec 1 4 3 10 i * sqVec 1 4 3 10 j) * n i * n j) +
        (∑ i : Fin 10, ∑ j : Fin 10, (276080 * sqVec 1 5 2 9 i * sqVec 1 5 2 9 j) * n i * n j) +
        (∑ i : Fin 10, ∑ j : Fin 10, (70992 * sqVec 6 9 7 10 i * sqVec 6 9 7 10 j) * n i * n j) +
        (∑ i : Fin 10, ∑ j : Fin 10, (11305 * sqVec 7 8 16 9 i * sqVec 7 8 16 9 j) * n i * n j) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold sosP
      ring
    rw [hsplit]
    have h0 := quad_rank_one_nonneg 5320 (by omega) (sqVec 0 1 34 9) n
    have h1 := quad_rank_one_nonneg 425544 (by omega) (sqVec 0 5 5 6) n
    have h2 := quad_rank_one_nonneg 456960 (by omega) (sqVec 0 6 1 6) n
    have h3 := quad_rank_one_nonneg 499800 (by omega) (sqVec 1 4 3 10) n
    have h4 := quad_rank_one_nonneg 276080 (by omega) (sqVec 1 5 2 9) n
    have h5 := quad_rank_one_nonneg 70992 (by omega) (sqVec 6 9 7 10) n
    have h6 := quad_rank_one_nonneg 11305 (by omega) (sqVec 7 8 16 9) n
    linarith
  have hR_nonneg : 0 ≤ ∑ i : Fin 10, ∑ j : Fin 10, sosR i j * n i * n j := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (mul_nonneg (sosR_nonneg i j) (hn i)) (hn j)
  have hSD_nonneg : 0 ≤ ∑ i : Fin 10, ∑ j : Fin 10, sosSD i j * n i * n j := by
    have hdecomp : (∑ i : Fin 10, ∑ j : Fin 10, sosSD i j * n i * n j) =
        (∑ i : Fin 10, ∑ j : Fin 10, sosP i j * n i * n j) +
        (∑ i : Fin 10, ∑ j : Fin 10, sosR i j * n i * n j) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold sosR
      ring
    rw [hdecomp]
    exact add_nonneg hP_nonneg hR_nonneg
  have hSD_eval : (∑ i : Fin 10, ∑ j : Fin 10, sosSD i j * n i * n j) =
      28959840 * (2 * (∑ i : Fin 10, gbFin i * n i) - 406 -
        ((∑ i : Fin 10, ∑ j : Fin 10, HFin i j * n i * n j) - (∑ i : Fin 10, HFin i i * n i))) := by
    have h1 : (∑ i : Fin 10, ∑ j : Fin 10, (342720 * (-203 : ℤ)) * n i * n j) =
        28959840 * (-406 : ℤ) := by
      have : (∑ i : Fin 10, ∑ j : Fin 10, (342720 * (-203 : ℤ)) * n i * n j) =
          (342720 * (-203 : ℤ)) * ((∑ i : Fin 10, n i) * (∑ j : Fin 10, n j)) := by
        calc (∑ i : Fin 10, ∑ j : Fin 10, (342720 * (-203 : ℤ)) * n i * n j)
            = ∑ i : Fin 10, ((342720 * (-203 : ℤ)) * n i) * (∑ j : Fin 10, n j) := by
                apply Finset.sum_congr rfl
                intro i _
                rw [Finset.mul_sum]
          _ = (∑ i : Fin 10, (342720 * (-203 : ℤ)) * n i) * (∑ j : Fin 10, n j) := by
                rw [← Finset.sum_mul]
          _ = (342720 * (-203 : ℤ)) * ((∑ i : Fin 10, n i) * (∑ j : Fin 10, n j)) := by
                rw [← Finset.mul_sum, mul_assoc]
      rw [this, hsum]
      ring
    have h2 : (∑ i : Fin 10, ∑ j : Fin 10, (1113840 * (HFin i i + 2 * gbFin i)) * n i * n j) =
        14479920 * ((∑ i : Fin 10, HFin i i * n i) + 2 * (∑ i : Fin 10, gbFin i * n i)) := by
      have : (∑ i : Fin 10, ∑ j : Fin 10, (1113840 * (HFin i i + 2 * gbFin i)) * n i * n j) =
          1113840 * ((∑ i : Fin 10, (HFin i i + 2 * gbFin i) * n i) * (∑ j : Fin 10, n j)) := by
        calc (∑ i : Fin 10, ∑ j : Fin 10, (1113840 * (HFin i i + 2 * gbFin i)) * n i * n j)
            = ∑ i : Fin 10, (1113840 * (HFin i i + 2 * gbFin i) * n i) * (∑ j : Fin 10, n j) := by
                apply Finset.sum_congr rfl
                intro i _
                rw [Finset.mul_sum]
          _ = (∑ i : Fin 10, 1113840 * (HFin i i + 2 * gbFin i) * n i) * (∑ j : Fin 10, n j) := by
                rw [← Finset.sum_mul]
          _ = 1113840 * ((∑ i : Fin 10, (HFin i i + 2 * gbFin i) * n i) * (∑ j : Fin 10, n j)) := by
                rw [← mul_assoc]
                congr 1
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i _
                ring
      rw [this, hsum]
      have hlin : (∑ i : Fin 10, (HFin i i + 2 * gbFin i) * n i) =
          (∑ i : Fin 10, HFin i i * n i) + 2 * (∑ i : Fin 10, gbFin i * n i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hlin]
      ring
    have h3 : (∑ i : Fin 10, ∑ j : Fin 10, (1113840 * (HFin j j + 2 * gbFin j)) * n i * n j) =
        14479920 * ((∑ j : Fin 10, HFin j j * n j) + 2 * (∑ j : Fin 10, gbFin j * n j)) := by
      rw [Finset.sum_comm]
      have hcomm : (∑ j : Fin 10, ∑ i : Fin 10, 1113840 * (HFin j j + 2 * gbFin j) * n i * n j) =
          ∑ j : Fin 10, ∑ i : Fin 10, 1113840 * (HFin j j + 2 * gbFin j) * n j * n i := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hcomm]
      exact h2
    have h4 : (∑ i : Fin 10, ∑ j : Fin 10, (28959840 * HFin i j) * n i * n j) =
        28959840 * (∑ i : Fin 10, ∑ j : Fin 10, HFin i j * n i * n j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hsplit : (∑ i : Fin 10, ∑ j : Fin 10, sosSD i j * n i * n j) =
        (∑ i : Fin 10, ∑ j : Fin 10, (342720 * (-203 : ℤ)) * n i * n j) +
        (∑ i : Fin 10, ∑ j : Fin 10, (1113840 * (HFin i i + 2 * gbFin i)) * n i * n j) +
        (∑ i : Fin 10, ∑ j : Fin 10, (1113840 * (HFin j j + 2 * gbFin j)) * n i * n j) -
        (∑ i : Fin 10, ∑ j : Fin 10, (28959840 * HFin i j) * n i * n j) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold sosSD
      ring
    rw [hsplit, h1, h2, h3, h4]
    ring
  rw [hSD_eval] at hSD_nonneg
  omega

private theorem sum_rows_by_weight (A : JaegerMatrix.Mat 13)
    (hrow : ∀ r : Fin 13, 4 ≤ (supportPositions (A r)).card)
    (f : ℕ → ℤ) :
    (∑ r : Fin 13, f (supportPositions (A r)).card) =
      ∑ i : Fin 10, f (i.val + 4) *
        ↑((univ.filter fun r : Fin 13 => (supportPositions (A r)).card = i.val + 4).card) := by
  let g (r : Fin 13) : Fin 10 :=
    ⟨(supportPositions (A r)).card - 4, by
      have hhi : (supportPositions (A r)).card ≤ 13 := by
        simpa using Finset.card_le_univ (supportPositions (A r))
      have hlo := hrow r
      omega⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin 13)))
    (t := (univ : Finset (Fin 10))) (g := g) (fun _ _ => mem_univ _)
    (fun r => f (supportPositions (A r)).card)
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro i _
  have hfilt : (univ.filter fun r : Fin 13 => g r = i) =
      univ.filter fun r : Fin 13 => (supportPositions (A r)).card = i.val + 4 := by
    ext r
    simp only [mem_filter, mem_univ, true_and, Fin.ext_iff]
    have hlo := hrow r
    dsimp only [g]
    omega
  rw [hfilt]
  have hconst : (∑ r ∈ univ.filter (fun r : Fin 13 => (supportPositions (A r)).card = i.val + 4),
      f (supportPositions (A r)).card) =
      ∑ _r ∈ univ.filter (fun r : Fin 13 => (supportPositions (A r)).card = i.val + 4), f (i.val + 4) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [(Finset.mem_filter.mp hr).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem eval_cutA_table (W V : JaegerCounting.Table) :
    JaegerCounting.eval 13 (cutCoef false) W V =
      4 * ↑(V (3, 2)) -
      (∑ d ∈ Finset.Icc 6 13, (↑(d.choose 2) : ℤ) * ↑(W (1, d))) -
      (∑ i : Fin 10, gtCoef (i.val + 4) * ↑(V (i.val + 4, 1))) := by
  unfold JaegerCounting.eval JaegerCounting.grid
  rw [Finset.sum_product, Finset.sum_product]
  have hW : (∑ i ∈ range 14, ∑ j ∈ range 14, cutCoef false false (i, j) * ↑(W (i, j))) =
      -(∑ d ∈ Finset.Icc 6 13, (↑(d.choose 2) : ℤ) * ↑(W (1, d))) := by
    rw [Finset.sum_eq_single 1]
    · have hinner : (∑ j ∈ range 14, cutCoef false false (1, j) * ↑(W (1, j))) =
          ∑ d ∈ Finset.Icc 6 13, -(↑(d.choose 2) : ℤ) * ↑(W (1, d)) := by
        have hsub : Finset.Icc 6 13 ⊆ range 14 := by
          intro d hd
          rw [Finset.mem_Icc] at hd
          rw [Finset.mem_range]
          omega
        rw [← Finset.sum_subset hsub]
        · apply Finset.sum_congr rfl
          intro d hd
          rw [Finset.mem_Icc] at hd
          simp [cutCoef, hd.1, hd.2]
        · intro d _ hd2
          rw [Finset.mem_Icc] at hd2
          simp [cutCoef, hd2]
      rw [hinner, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro d _
      ring
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      simp [cutCoef, hi]
    · intro h1
      exact absurd (by decide : 1 ∈ range 14) h1
  have hV : (∑ i ∈ range 14, ∑ j ∈ range 14, cutCoef false true (i, j) * ↑(V (i, j))) =
      4 * ↑(V (3, 2)) -
      (∑ i : Fin 10, gtCoef (i.val + 4) * ↑(V (i.val + 4, 1))) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_add 2 1 (by decide : (2 : ℕ) ≠ 1)
      (fun j _ ⟨hj2, hj1⟩ => by
        apply Finset.sum_eq_zero
        intro i _
        have hne : (i, j) ≠ (3, 2) := by intro h; exact hj2 (Prod.mk.inj h).2
        simp [cutCoef, hne, hj1])
      (fun h2 => absurd (by decide : 2 ∈ range 14) h2)
      (fun h1 => absurd (by decide : 1 ∈ range 14) h1)]
    have hj2 : (∑ i ∈ range 14, cutCoef false true (i, 2) * ↑(V (i, 2))) =
        4 * ↑(V (3, 2)) := by
      rw [Finset.sum_eq_single 3]
      · simp [cutCoef]
      · intro i _ hi
        have hne : (i, 2) ≠ (3, 2) := by intro h; exact hi (Prod.mk.inj h).1
        simp [cutCoef, hne]
      · intro h3
        exact absurd (by decide : 3 ∈ range 14) h3
    have hj1 : (∑ i ∈ range 14, cutCoef false true (i, 1) * ↑(V (i, 1))) =
        -(∑ i : Fin 10, gtCoef (i.val + 4) * ↑(V (i.val + 4, 1))) := by
      have hsub : Finset.Icc 4 13 ⊆ range 14 := by
        intro w hw
        rw [Finset.mem_Icc] at hw
        rw [Finset.mem_range]
        omega
      rw [← Finset.sum_subset hsub]
      · rw [← Finset.sum_neg_distrib]
        refine (Finset.sum_bij (fun (i : Fin 10) _ => i.val + 4) ?_ ?_ ?_ ?_).symm
        · intro i _
          rw [Finset.mem_Icc]
          omega
        · intro i1 _ i2 _ h
          ext; omega
        · intro w hw
          rw [Finset.mem_Icc] at hw
          exact ⟨⟨w - 4, by omega⟩, mem_univ _, by dsimp only; omega⟩
        · intro i _
          have hne : (i.val + 4, 1) ≠ (3, 2) := by
            intro h; exact absurd (Prod.mk.inj h).2 (by decide)
          have h4 : 4 ≤ i.val + 4 := by omega
          have h13 : i.val + 4 ≤ 13 := by omega
          simp only [cutCoef, Bool.false_eq_true, ↓reduceIte, hne, h4, h13, and_self]
          ring
      · intro w _ hw
        rw [Finset.mem_Icc] at hw
        have hne : (w, 1) ≠ (3, 2) := by
          intro h; exact absurd (Prod.mk.inj h).2 (by decide)
        simp [cutCoef, hne, hw]
    rw [hj2, hj1]
    ring
  rw [hW, hV]
  ring

private theorem eval_cutAinv_table (W V W' V' : JaegerCounting.Table)
    (hW : ∀ i j, W' (i, j) = W (j, i)) (hV : ∀ i j, V' (i, j) = V (j, i)) :
    JaegerCounting.eval 13 (cutCoef true) W V =
      JaegerCounting.eval 13 (cutCoef false) W' V' := by
  unfold JaegerCounting.eval JaegerCounting.grid
  apply congrArg₂ (· + ·)
  · refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [mem_product] at hp ⊢
      exact ⟨hp.2, hp.1⟩
    · intro p1 _ p2 _ h
      exact Prod.swap_injective h
    · intro ⟨i, j⟩ hp
      simp only [mem_product] at hp
      exact ⟨(j, i), mem_product.mpr ⟨hp.2, hp.1⟩, rfl⟩
    · intro ⟨i, j⟩ _
      dsimp only [Prod.swap]
      rw [hW j i]
      rfl
  · refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [mem_product] at hp ⊢
      exact ⟨hp.2, hp.1⟩
    · intro p1 _ p2 _ h
      exact Prod.swap_injective h
    · intro ⟨i, j⟩ hp
      simp only [mem_product] at hp
      exact ⟨(j, i), mem_product.mpr ⟨hp.2, hp.1⟩, rfl⟩
    · intro ⟨i, j⟩ _
      dsimp only [Prod.swap]
      rw [hV j i]
      rfl

theorem cutA_valid (A : JaegerMatrix.Mat 13) (ha : IsUnit A.det)
    (hrow : ∀ r : Fin 13, 4 ≤ (JaegerMoment.supportPositions (A r)).card)
    (hcol : ∀ j : Fin 13, 6 ≤ (JaegerMoment.supportPositions (fun i => A i j)).card)
    (hpair : ∀ r s : Fin 13, r ≠ s → ∀ c : JaegerMatrix.F, c ≠ 0 →
      3 ≤ (JaegerMoment.supportPositions (A r + c • A s)).card)
    (hno42 : ∀ r1 r2 : Fin 13, r1 ≠ r2 →
      5 ≤ (JaegerMoment.supportPositions (A r1) ∪ JaegerMoment.supportPositions (A r2)).card) :
    JaegerCounting.eval 13 (cutCoef false) (JaegerMatrix.W A) (JaegerMatrix.V A) ≤ -812 := by
  let _ := hpair
  set n : Fin 10 → ℤ := fun i =>
    ↑((univ.filter fun r : Fin 13 => (supportPositions (A r)).card = i.val + 4).card)
  have hn_nonneg : ∀ i : Fin 10, 0 ≤ n i := fun i => Int.natCast_nonneg _
  have hn_sum : ∑ i : Fin 10, n i = 13 := by
    have h := sum_rows_by_weight A hrow (fun _ => (1 : ℤ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      one_mul] at h
    exact h.symm
  have hsum_pair :
      4 * (↑(∑ p ∈ orderedPairs 13, kPair A p.1 p.2) : ℤ) -
        (↑(∑ p ∈ orderedPairs 13, overlap A p.1 p.2) : ℤ) ≤
      (∑ p ∈ orderedPairs 13, HMat (supportPositions (A p.1)).card (supportPositions (A p.2)).card) +
        (∑ p ∈ orderedPairs 13, excess A p.1 p.2) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
    exact (pair_k_facts A hrow hno42 p.1 p.2 hne).2.2
  have hH_sum :
      2 * (∑ p ∈ orderedPairs 13, HMat (supportPositions (A p.1)).card (supportPositions (A p.2)).card) =
      (∑ i : Fin 10, ∑ j : Fin 10, HFin i j * n i * n j) - (∑ i : Fin 10, HFin i i * n i) := by
    let g (r s : Fin 13) : ℤ := HMat (supportPositions (A r)).card (supportPositions (A s)).card
    change 2 * (∑ p ∈ orderedPairs 13, g p.1 p.2) = _
    have hsym := sum_orderedPairs_symm g
    have h2 : (∑ p ∈ orderedPairs 13, (g p.1 p.2 + g p.2 p.1)) =
        2 * ∑ p ∈ orderedPairs 13, g p.1 p.2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      have : g p.2 p.1 = g p.1 p.2 := HMat_symm _ _
      omega
    have hdiag : (∑ r : Fin 13, g r r) = ∑ i : Fin 10, HFin i i * n i := by
      simpa [g, HFin, n] using sum_rows_by_weight A hrow (fun w => HMat w w)
    have hfull : (∑ r : Fin 13, ∑ s : Fin 13, g r s) =
        ∑ i : Fin 10, ∑ j : Fin 10, HFin i j * n i * n j := by
      have hinner (r : Fin 13) : (∑ s : Fin 13, g r s) =
          ∑ j : Fin 10, HMat (supportPositions (A r)).card (j.val + 4) * n j :=
        sum_rows_by_weight A hrow (fun w => HMat (supportPositions (A r)).card w)
      simp_rw [hinner]
      rw [Finset.sum_comm]
      have houter (j : Fin 10) :
          (∑ r : Fin 13, HMat (supportPositions (A r)).card (j.val + 4) * n j) =
          ∑ i : Fin 10, HFin i j * n i * n j := by
        have h := sum_rows_by_weight A hrow (fun w => HMat w (j.val + 4) * n j)
        rw [h]
        apply Finset.sum_congr rfl
        intro i _
        unfold HFin
        ring
      simp_rw [houter]
      rw [Finset.sum_comm]
    omega
  have hsos := sos_quad_le n hn_nonneg hn_sum
  have hH_le : (∑ p ∈ orderedPairs 13, HMat (supportPositions (A p.1)).card (supportPositions (A p.2)).card) ≤
      (∑ i : Fin 10, gbFin i * n i) - 203 := by
    omega
  have hex_le : (∑ p ∈ orderedPairs 13, excess A p.1 p.2) ≤ 12 * n 1 + 5 * n 2 := by
    simpa [n] using excess_sum_le A ha hrow hno42
  have hgt_sum : (∑ i : Fin 10, gbFin i * n i) + (12 * n 1 + 5 * n 2) =
      ∑ i : Fin 10, gtCoef (i.val + 4) * n i := by
    have hdiff : ∀ i : Fin 10, gtCoef (i.val + 4) =
        gbFin i + (if i = 1 then 12 else 0) + (if i = 2 then 5 else 0) := by
      decide
    have h1 : (∑ i : Fin 10, (if i = (1 : Fin 10) then (12 : ℤ) else 0) * n i) = 12 * n 1 := by
      rw [Finset.sum_eq_single (1 : Fin 10)]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (mem_univ _) h
    have h2 : (∑ i : Fin 10, (if i = (2 : Fin 10) then (5 : ℤ) else 0) * n i) = 5 * n 2 := by
      rw [Finset.sum_eq_single (2 : Fin 10)]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (mem_univ _) h
    calc (∑ i : Fin 10, gbFin i * n i) + (12 * n 1 + 5 * n 2)
        = (∑ i : Fin 10, gbFin i * n i) +
          (∑ i : Fin 10, (if i = (1 : Fin 10) then (12 : ℤ) else 0) * n i) +
          (∑ i : Fin 10, (if i = (2 : Fin 10) then (5 : ℤ) else 0) * n i) := by
            rw [h1, h2]; ring
      _ = ∑ i : Fin 10, gtCoef (i.val + 4) * n i := by
            simp only [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            rw [hdiff i]
            ring
  have hcomb :
      4 * (↑(∑ p ∈ orderedPairs 13, kPair A p.1 p.2) : ℤ) -
        (↑(∑ p ∈ orderedPairs 13, overlap A p.1 p.2) : ℤ) ≤
      (∑ i : Fin 10, gtCoef (i.val + 4) * n i) - 203 := by
    omega
  have hV32 : (↑(JaegerMatrix.V A (3, 2)) : ℤ) =
      4 * (↑(∑ p ∈ orderedPairs 13, kPair A p.1 p.2) : ℤ) := by
    rw [V_three_two A, Nat.cast_mul, Nat.cast_ofNat]
  have hW1 : (∑ d ∈ Finset.Icc 6 13, (↑(d.choose 2) : ℤ) * ↑(JaegerMatrix.W A (1, d))) =
      4 * (↑(∑ p ∈ orderedPairs 13, overlap A p.1 p.2) : ℤ) := by
    calc (∑ d ∈ Finset.Icc 6 13, (↑(d.choose 2) : ℤ) * ↑(JaegerMatrix.W A (1, d)))
        = ↑(∑ d ∈ Finset.Icc 6 13, d.choose 2 * JaegerMatrix.W A (1, d)) := by
            rw [Nat.cast_sum]
            apply Finset.sum_congr rfl
            intro d _
            rw [Nat.cast_mul]
      _ = ↑(4 * ∑ p ∈ orderedPairs 13, overlap A p.1 p.2) := by
            rw [← four_mul_overlap_sum A hcol]
      _ = 4 * (↑(∑ p ∈ orderedPairs 13, overlap A p.1 p.2) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_ofNat]
  have hVw1 : (∑ i : Fin 10, gtCoef (i.val + 4) * ↑(JaegerMatrix.V A (i.val + 4, 1))) =
      4 * (∑ i : Fin 10, gtCoef (i.val + 4) * n i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [V_row_one A (i.val + 4), Nat.cast_mul, Nat.cast_ofNat]
    change gtCoef (i.val + 4) * (4 * n i) = 4 * (gtCoef (i.val + 4) * n i)
    ring
  rw [eval_cutA_table (JaegerMatrix.W A) (JaegerMatrix.V A), hV32, hW1, hVw1]
  linarith

theorem cutAinv_valid (A : JaegerMatrix.Mat 13) (ha : IsUnit A.det)
    (hrow : ∀ r : Fin 13, 4 ≤ (JaegerMoment.supportPositions (A⁻¹ r)).card)
    (hcol : ∀ j : Fin 13, 6 ≤ (JaegerMoment.supportPositions (fun i => A⁻¹ i j)).card)
    (hpair : ∀ r s : Fin 13, r ≠ s → ∀ c : JaegerMatrix.F, c ≠ 0 →
      3 ≤ (JaegerMoment.supportPositions (A⁻¹ r + c • A⁻¹ s)).card)
    (hno42 : ∀ r1 r2 : Fin 13, r1 ≠ r2 →
      5 ≤ (JaegerMoment.supportPositions (A⁻¹ r1) ∪ JaegerMoment.supportPositions (A⁻¹ r2)).card) :
    JaegerCounting.eval 13 (cutCoef true) (JaegerMatrix.W A) (JaegerMatrix.V A) ≤ -812 := by
  have ha_inv : IsUnit A⁻¹.det :=
    isUnit_iff_exists_inv.mpr ⟨A.det, by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul A ha, Matrix.det_one]⟩
  have hcut := cutA_valid A⁻¹ ha_inv hrow hcol hpair hno42
  have heq := eval_cutAinv_table (JaegerMatrix.W A) (JaegerMatrix.V A)
    (JaegerMatrix.W A⁻¹) (JaegerMatrix.V A⁻¹) (W_inv A ha) (V_inv A ha)
  rw [heq]
  exact hcut

end JaegerN13


namespace JaegerN13

structure Cert13 where
  rules : JaegerCounting.Certificate
  muA : ℤ
  muAinv : ℤ

def combined13 (c : Cert13) (b : Bool) (p : ℕ × ℕ) : ℤ :=
  JaegerCounting.combined 13 c.rules b p +
    c.muA * cutCoef false b p +
    c.muAinv * cutCoef true b p

def total13 (c : Cert13) : ℤ :=
  JaegerCounting.total 13 c.rules + c.muA * (-812) + c.muAinv * (-812)

def allowed13 : JaegerCounting.Rule → Bool
  | .marg _ _ _ => true
  | .moment _ s t => decide (s + t ≤ 13)
  | .zero d i j => decide (¬ (i = 0 ↔ j = 0) ∨
      (d = false ∧ ((i = 13 ∧ j = 13) ∨ (1 ≤ i + j ∧ i + j ≤ 6))) ∨
      (d = true ∧ (1 ≤ i + j ∧ i + j ≤ 4)))

private def checkRow13 (c : Cert13) (i : ℕ) : Bool :=
  (List.range 14).all fun j =>
    decide (0 ≤ combined13 c false (i, j)) && decide (0 ≤ combined13 c true (i, j))

def check13 (c : Cert13) : Bool :=
  decide (0 ≤ c.muA) &&
  decide (0 ≤ c.muAinv) &&
  decide (total13 c < 0) &&
  (List.range 14).all (checkRow13 c) &&
  c.rules.all (fun z => allowed13 z.2)

theorem check13_allowed (c : Cert13) (hc : check13 c = true) :
    ∀ z ∈ c.rules, allowed13 z.2 = true := by
  unfold check13 at hc
  simp only [Bool.and_eq_true] at hc
  exact List.all_eq_true.mp hc.2

private theorem checkRows13_spec (c : Cert13) (h : (List.range 14).all (checkRow13 c) = true) :
    ∀ p ∈ JaegerCounting.grid 13,
      0 ≤ combined13 c false p ∧ 0 ≤ combined13 c true p := by
  intro p hp
  have hp' : p.1 < 14 ∧ p.2 < 14 := by
    simpa [JaegerCounting.grid, Finset.mem_product, Finset.mem_range] using hp
  have hi := List.all_eq_true.mp h p.1 (List.mem_range.mpr hp'.1)
  have hj := List.all_eq_true.mp hi p.2 (List.mem_range.mpr hp'.2)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  exact hj

private theorem eval_combined13 (W V : JaegerCounting.Table) (c : Cert13) :
    JaegerCounting.eval 13 (combined13 c) W V =
      JaegerCounting.eval 13 (JaegerCounting.combined 13 c.rules) W V +
      c.muA * JaegerCounting.eval 13 (cutCoef false) W V +
      c.muAinv * JaegerCounting.eval 13 (cutCoef true) W V := by
  simp only [JaegerCounting.eval, combined13, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]
  ring

theorem impossible13 (W V : JaegerCounting.Table) (c : Cert13)
    (hc : check13 c = true)
    (hr : ∀ z ∈ c.rules, JaegerCounting.Valid 13 W V z.2)
    (hA : JaegerCounting.eval 13 (cutCoef false) W V ≤ -812)
    (hAinv : JaegerCounting.eval 13 (cutCoef true) W V ≤ -812) : False := by
  unfold check13 at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hmuA, hmuAinv⟩, htot⟩, hgrid⟩, _⟩ := hc
  have hpos := checkRows13_spec c hgrid
  have heq : JaegerCounting.eval 13 (JaegerCounting.combined 13 c.rules) W V =
      JaegerCounting.total 13 c.rules := JaegerCounting.sum_valid W V c.rules hr
  have h1 : c.muA * JaegerCounting.eval 13 (cutCoef false) W V ≤ c.muA * (-812) :=
    mul_le_mul_of_nonneg_left hA hmuA
  have h2 : c.muAinv * JaegerCounting.eval 13 (cutCoef true) W V ≤ c.muAinv * (-812) :=
    mul_le_mul_of_nonneg_left hAinv hmuAinv
  have hle : JaegerCounting.eval 13 (combined13 c) W V ≤ total13 c := by
    rw [eval_combined13, heq]
    unfold total13
    linarith
  have hnn : 0 ≤ JaegerCounting.eval 13 (combined13 c) W V :=
    add_nonneg
      (Finset.sum_nonneg fun p hp => mul_nonneg (hpos p hp).1 (Int.natCast_nonneg _))
      (Finset.sum_nonneg fun p hp => mul_nonneg (hpos p hp).2 (Int.natCast_nonneg _))
  linarith

private def swapRule : JaegerCounting.Rule → JaegerCounting.Rule
  | .marg d flip k => .marg d (!flip) k
  | .zero d i j => .zero d j i
  | .moment d s t => .moment d t s

private def expandPairs : JaegerCounting.Certificate → JaegerCounting.Certificate
  | [] => []
  | (a, r) :: rs => (a, r) :: (a, swapRule r) :: expandPairs rs

private theorem swapRule_involutive (r : JaegerCounting.Rule) : swapRule (swapRule r) = r := by
  cases r with
  | marg d flip k => cases flip <;> rfl
  | zero d i j => rfl
  | moment d s t => rfl

private theorem coef_swapRule (n : ℕ) (r : JaegerCounting.Rule) (b : Bool) (p : ℕ × ℕ) :
    JaegerCounting.coef n (swapRule r) b (p.2, p.1) = JaegerCounting.coef n r b p := by
  cases r with
  | marg d flip k => cases flip <;> simp [swapRule, JaegerCounting.coef]
  | zero d i j => simp [swapRule, JaegerCounting.coef, Prod.ext_iff, and_comm]
  | moment d s t => simp [swapRule, JaegerCounting.coef, mul_comm, add_comm]

private theorem combined_append (n : ℕ) (c1 c2 : JaegerCounting.Certificate)
    (b : Bool) (p : ℕ × ℕ) :
    JaegerCounting.combined n (c1 ++ c2) b p =
      JaegerCounting.combined n c1 b p + JaegerCounting.combined n c2 b p := by
  induction c1 with
  | nil => simp [JaegerCounting.combined]
  | cons z c1 ih =>
    obtain ⟨a, r⟩ := z
    simp [JaegerCounting.combined, ih, add_assoc]

private def sumDiagAux : JaegerCounting.Certificate → Bool → ℕ × ℕ → ℤ → ℤ
  | [], _, _, acc => acc
  | (a, r) :: rs, b, p, acc =>
    let v := JaegerCounting.coef 13 r b p
    sumDiagAux rs b p (if v = 0 then acc else acc + a * v)

private def sumPairsAux : JaegerCounting.Certificate → Bool → ℕ × ℕ → ℤ → ℤ
  | [], _, _, acc => acc
  | (a, r) :: rs, b, p, acc =>
    let v := JaegerCounting.coef 13 r b p + JaegerCounting.coef 13 (swapRule r) b p
    sumPairsAux rs b p (if v = 0 then acc else acc + a * v)

private theorem sumDiagAux_eq (rs : JaegerCounting.Certificate) (b : Bool) (p : ℕ × ℕ) (acc : ℤ) :
    sumDiagAux rs b p acc = acc + JaegerCounting.combined 13 rs b p := by
  induction rs generalizing acc with
  | nil => simp [sumDiagAux, JaegerCounting.combined]
  | cons z rs ih =>
    obtain ⟨a, r⟩ := z
    simp only [sumDiagAux, JaegerCounting.combined]
    rw [ih]
    split_ifs with hv
    · rw [hv]; ring
    · ring

private theorem sumPairsAux_eq (rs : JaegerCounting.Certificate) (b : Bool) (p : ℕ × ℕ) (acc : ℤ) :
    sumPairsAux rs b p acc = acc + JaegerCounting.combined 13 (expandPairs rs) b p := by
  induction rs generalizing acc with
  | nil => simp [sumPairsAux, expandPairs, JaegerCounting.combined]
  | cons z rs ih =>
    obtain ⟨a, r⟩ := z
    simp only [sumPairsAux, expandPairs, JaegerCounting.combined]
    rw [ih]
    split_ifs with hv
    · have h0 : a * JaegerCounting.coef 13 r b p +
          a * JaegerCounting.coef 13 (swapRule r) b p = 0 := by
        rw [← mul_add, hv, mul_zero]
      linarith
    · ring

private theorem combined_diag_swap (n : ℕ) (rs : JaegerCounting.Certificate)
    (hd : rs.all (fun z => decide (swapRule z.2 = z.2)) = true) (b : Bool) (p : ℕ × ℕ) :
    JaegerCounting.combined n rs b (p.2, p.1) = JaegerCounting.combined n rs b p := by
  induction rs with
  | nil => rfl
  | cons z rs ih =>
    obtain ⟨a, r⟩ := z
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hd
    simp only [JaegerCounting.combined]
    have hc := coef_swapRule n r b p
    rw [hd.1] at hc
    rw [hc, ih hd.2]

private theorem combined_expandPairs_swap (n : ℕ) (rs : JaegerCounting.Certificate)
    (b : Bool) (p : ℕ × ℕ) :
    JaegerCounting.combined n (expandPairs rs) b (p.2, p.1) =
      JaegerCounting.combined n (expandPairs rs) b p := by
  induction rs with
  | nil => rfl
  | cons z rs ih =>
    obtain ⟨a, r⟩ := z
    simp only [expandPairs, JaegerCounting.combined]
    have h1 := coef_swapRule n r b p
    have h2 := coef_swapRule n (swapRule r) b p
    rw [swapRule_involutive] at h2
    rw [h1, h2, ih]
    ring

private theorem cutCoef_swap (inv b : Bool) (p : ℕ × ℕ) :
    cutCoef inv b (p.2, p.1) = cutCoef (!inv) b p := by
  cases inv <;> rfl

private def diagRules13 : JaegerCounting.Certificate := [
  (54407485410746, .zero false 1 1),
  (3916752449308, .zero false 2 2),
  (21901136474, .zero false 3 3),
  (403900130, .zero false 13 13),
  (-403900131, .moment false 1 1),
  (-403900131, .moment false 2 2),
  (-403900131, .moment false 3 3),
  (-403900131, .moment false 4 4),
  (-403900131, .moment false 5 5),
  (-403900131, .moment false 6 6),
  (1518885, .moment true 5 5),
  (76981049, .moment true 6 6)]

private def pairRules13 : JaegerCounting.Certificate := [
  (-94408748913924, .marg false false 0),
  (16390521642256, .marg false false 1),
  (113660731688, .marg false false 2),
  (15976639491, .marg false false 3),
  (9787914066, .marg false false 4),
  (5376012695, .marg false false 5),
  (2436726530, .marg false false 6),
  (690613195, .marg false false 7),
  (-137915309, .marg false false 8),
  (-325011238, .marg false false 9),
  (-146713754, .marg false false 10),
  (120946810, .marg false false 11),
  (201950066, .marg false false 12),
  (-201950065, .marg false false 13),
  (114212153182491, .marg true false 0),
  (-600800857007, .marg true false 1),
  (102906141598, .marg true false 2),
  (-14485199299, .marg true false 3),
  (918527875, .marg true false 4),
  (20473799296082, .zero false 1 2),
  (9452725790761, .zero false 1 3),
  (3687231169497, .zero false 1 4),
  (974798000811, .zero false 2 3),
  (331530157205, .zero false 2 4),
  (11228112354904, .zero true 1 2),
  (81003256, .moment false 0 2),
  (105654052, .moment false 0 3),
  (-381674439, .moment false 0 4),
  (381664495, .moment false 0 5),
  (-381663383, .moment false 0 6),
  (381558016, .moment false 0 7),
  (-380671051, .moment false 0 8),
  (373906521, .moment false 0 9),
  (-372661921, .moment false 0 10),
  (-88963827096, .moment false 0 11),
  (7801740898808, .moment false 0 12),
  (403900131, .moment false 1 2),
  (-403900131, .moment false 1 3),
  (403900131, .moment false 1 4),
  (-403900131, .moment false 1 5),
  (403900131, .moment false 1 6),
  (-403900131, .moment false 1 7),
  (403900131, .moment false 1 8),
  (-403900131, .moment false 1 9),
  (403900131, .moment false 1 10),
  (22921162233, .moment false 1 11),
  (-2995414096754, .moment false 1 12),
  (403900131, .moment false 2 3),
  (-403900131, .moment false 2 4),
  (403900131, .moment false 2 5),
  (-403900131, .moment false 2 6),
  (403900131, .moment false 2 7),
  (-403900131, .moment false 2 8),
  (403900131, .moment false 2 9),
  (-403900131, .moment false 2 10),
  (12779074875, .moment false 2 11),
  (403900131, .moment false 3 4),
  (-403900131, .moment false 3 5),
  (403900131, .moment false 3 6),
  (-403324950, .moment false 3 7),
  (399298686, .moment false 3 8),
  (-378372814, .moment false 3 9),
  (286670327, .moment false 3 10),
  (403900131, .moment false 4 5),
  (-403900131, .moment false 4 6),
  (401599409, .moment false 4 7),
  (-385205648, .moment false 4 8),
  (313393244, .moment false 4 9),
  (403900131, .moment false 5 6),
  (-398148324, .moment false 5 7),
  (356442170, .moment false 5 8),
  (394112067, .moment false 6 7),
  (17635521704, .moment true 0 10),
  (-291392780546, .moment true 0 11),
  (-7425175038997, .moment true 0 12),
  (-608085499, .moment true 1 9),
  (2930532586, .moment true 1 10),
  (-4295255790, .moment true 1 11),
  (297643124, .moment true 2 9),
  (173891172, .moment true 2 10),
  (12799253, .moment true 3 9),
  (507642, .moment true 4 6),
  (-3553489, .moment true 4 7),
  (41327771, .moment true 4 8),
  (-11651513, .moment true 5 6),
  (63357195, .moment true 5 7)]

def cert13 : Cert13 :=
  { rules := diagRules13 ++ expandPairs pairRules13,
    muA := 295964138005,
    muAinv := 295964138005 }

private def evalSym13 (b : Bool) (p : ℕ × ℕ) : ℤ :=
  let s1 := sumDiagAux diagRules13 b p 0
  let s2 := sumPairsAux pairRules13 b p s1
  let c := cutCoef false b p + cutCoef true b p
  if c = 0 then s2 else s2 + 295964138005 * c

private theorem evalSym13_eq (b : Bool) (p : ℕ × ℕ) :
    evalSym13 b p = combined13 cert13 b p := by
  simp only [evalSym13, sumDiagAux_eq, sumPairsAux_eq, combined13, cert13, combined_append,
    zero_add]
  split_ifs with hc
  · have h0 : (295964138005 : ℤ) * cutCoef false b p +
        (295964138005 : ℤ) * cutCoef true b p = 0 := by
      rw [← mul_add, hc, mul_zero]
    linarith
  · ring

private theorem diagRules13_sym :
    diagRules13.all (fun z => decide (swapRule z.2 = z.2)) = true := by decide +kernel

private theorem cert13_swap (b : Bool) (p : ℕ × ℕ) :
    combined13 cert13 b (p.2, p.1) = combined13 cert13 b p := by
  simp only [combined13, cert13, combined_append, combined_diag_swap 13 diagRules13 diagRules13_sym,
    combined_expandPairs_swap, cutCoef_swap, Bool.not_false, Bool.not_true]
  ring

private def checkSymSpan13 (i j0 len : ℕ) : Bool :=
  (List.range len).all fun k =>
    decide (0 ≤ evalSym13 false (i, j0 + k)) &&
    decide (0 ≤ evalSym13 true (i, j0 + k))

private theorem checkSymSpan13_spec (i j0 len : ℕ)
    (h : checkSymSpan13 i j0 len = true) (j : ℕ) (hj1 : j0 ≤ j) (hj2 : j < j0 + len) :
    0 ≤ combined13 cert13 false (i, j) ∧ 0 ≤ combined13 cert13 true (i, j) := by
  have hk := List.all_eq_true.mp h (j - j0) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq, evalSym13_eq] at hk
  have heq : j0 + (j - j0) = j := by omega
  simpa only [heq] using hk

private theorem cert13_head :
    (decide (0 ≤ cert13.muA) && decide (0 ≤ cert13.muAinv) &&
      decide (total13 cert13 < 0) &&
      cert13.rules.all (fun z => allowed13 z.2)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u0a : checkSymSpan13 0 0 7 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u0b : checkSymSpan13 0 7 7 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u1a : checkSymSpan13 1 1 7 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u1b : checkSymSpan13 1 8 6 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u2a : checkSymSpan13 2 2 6 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u2b : checkSymSpan13 2 8 6 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u3a : checkSymSpan13 3 3 6 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u3b : checkSymSpan13 3 9 5 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u4a : checkSymSpan13 4 4 5 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u4b : checkSymSpan13 4 9 5 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u5a : checkSymSpan13 5 5 5 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u5b : checkSymSpan13 5 10 4 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u6 : checkSymSpan13 6 6 8 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u7 : checkSymSpan13 7 7 7 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u8 : checkSymSpan13 8 8 6 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u9 : checkSymSpan13 9 9 5 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u10 : checkSymSpan13 10 10 4 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u11 : checkSymSpan13 11 11 3 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u12 : checkSymSpan13 12 12 2 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cert13_u13 : checkSymSpan13 13 13 1 = true := by decide +kernel

private theorem cert13_upper (i j : ℕ) (hi : i < 14) (hj : j < 14) (hij : i ≤ j) :
    0 ≤ combined13 cert13 false (i, j) ∧ 0 ≤ combined13 cert13 true (i, j) := by
  match i with
  | 0 =>
    by_cases h : j < 7
    · exact checkSymSpan13_spec 0 0 7 cert13_u0a j (by omega) h
    · exact checkSymSpan13_spec 0 7 7 cert13_u0b j (by omega) (by omega)
  | 1 =>
    by_cases h : j < 8
    · exact checkSymSpan13_spec 1 1 7 cert13_u1a j (by omega) h
    · exact checkSymSpan13_spec 1 8 6 cert13_u1b j (by omega) (by omega)
  | 2 =>
    by_cases h : j < 8
    · exact checkSymSpan13_spec 2 2 6 cert13_u2a j (by omega) h
    · exact checkSymSpan13_spec 2 8 6 cert13_u2b j (by omega) (by omega)
  | 3 =>
    by_cases h : j < 9
    · exact checkSymSpan13_spec 3 3 6 cert13_u3a j (by omega) h
    · exact checkSymSpan13_spec 3 9 5 cert13_u3b j (by omega) (by omega)
  | 4 =>
    by_cases h : j < 9
    · exact checkSymSpan13_spec 4 4 5 cert13_u4a j (by omega) h
    · exact checkSymSpan13_spec 4 9 5 cert13_u4b j (by omega) (by omega)
  | 5 =>
    by_cases h : j < 10
    · exact checkSymSpan13_spec 5 5 5 cert13_u5a j (by omega) h
    · exact checkSymSpan13_spec 5 10 4 cert13_u5b j (by omega) (by omega)
  | 6 => exact checkSymSpan13_spec 6 6 8 cert13_u6 j (by omega) (by omega)
  | 7 => exact checkSymSpan13_spec 7 7 7 cert13_u7 j (by omega) (by omega)
  | 8 => exact checkSymSpan13_spec 8 8 6 cert13_u8 j (by omega) (by omega)
  | 9 => exact checkSymSpan13_spec 9 9 5 cert13_u9 j (by omega) (by omega)
  | 10 => exact checkSymSpan13_spec 10 10 4 cert13_u10 j (by omega) (by omega)
  | 11 => exact checkSymSpan13_spec 11 11 3 cert13_u11 j (by omega) (by omega)
  | 12 => exact checkSymSpan13_spec 12 12 2 cert13_u12 j (by omega) (by omega)
  | 13 => exact checkSymSpan13_spec 13 13 1 cert13_u13 j (by omega) (by omega)
  | _ + 14 => omega

theorem cert13_checked : check13 cert13 = true := by
  have hhead := cert13_head
  simp only [Bool.and_eq_true] at hhead
  unfold check13
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨hhead.1.1.1, hhead.1.1.2⟩, hhead.1.2⟩, ?_⟩, hhead.2⟩
  rw [List.all_eq_true]
  intro i hi
  rw [checkRow13, List.all_eq_true]
  intro j hj
  have hi' : i < 14 := List.mem_range.mp hi
  have hj' : j < 14 := List.mem_range.mp hj
  have hcell : 0 ≤ combined13 cert13 false (i, j) ∧ 0 ≤ combined13 cert13 true (i, j) := by
    by_cases hij : i ≤ j
    · exact cert13_upper i j hi' hj' hij
    · rw [← cert13_swap false (i, j), ← cert13_swap true (i, j)]
      exact cert13_upper j i hj' hi' (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact hcell

end JaegerN13

namespace JaegerN13
open JaegerMoment JaegerMatrix JaegerCounting Finset Matrix

theorem valid13_of_allowed (A : Mat 13) (ha : IsUnit A.det) (no : ¬ Witness A)
    (hdist : ∀ v : Fin 13 → F, v ≠ 0 →
      7 ≤ (supportPositions v).card + (supportPositions (A.mulVec v)).card)
    (smaller : ∀ m < 13, Good m) (r : Rule) (ok : allowed13 r = true) :
    Valid 13 (W A) (V A) r := by
  cases r with
  | marg d f k => exact marg_valid A ha d f k
  | moment d s t => exact moment_valid A d s t (of_decide_eq_true ok)
  | zero d i j =>
    rcases of_decide_eq_true ok with hax | ⟨rfl, ⟨rfl, rfl⟩ | ⟨h1, h6⟩⟩ | ⟨rfl, h1, h4⟩
    · exact axes A ha d i j hax
    · exact full A no
    · apply zero_valid
      rw [if_neg Bool.false_ne_true]
      exact primal_le_six_zero A hdist i j h1 h6
    · apply zero_valid
      rw [if_pos rfl]
      exact dual_le_four_zero A ha no smaller i j h1 h4

theorem n13_of_dist7 (A : Mat 13) (ha : IsUnit A.det)
    (hdist : ∀ v : Fin 13 → F, v ≠ 0 →
      7 ≤ (supportPositions v).card + (supportPositions (A.mulVec v)).card) :
    Witness A := by
  by_contra no
  have smaller : ∀ m < 13, Good m := fun m hm => f5_through_twelve m (by omega)
  have hainv : IsUnit A⁻¹.det :=
    isUnit_iff_exists_inv.mpr ⟨A.det, by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul A ha, Matrix.det_one]⟩
  have noinv : ¬ Witness A⁻¹ := fun h => no ((witness_inv_iff A ha).mp h)
  have hdistinv := dist7_inv A ha hdist
  have hrules : ∀ z ∈ cert13.rules, Valid 13 (W A) (V A) z.2 := fun z hz =>
    valid13_of_allowed A ha no hdist smaller z.2 (check13_allowed cert13 cert13_checked z hz)
  have hA : eval 13 (cutCoef false) (W A) (V A) ≤ -812 :=
    cutA_valid A ha
      (row_wt_ge_four A ha no smaller)
      (col_wt_ge_six A hdist)
      (dual_pair_wt_ge_three A ha no smaller)
      (no_four_two_block A ha no smaller)
  have hAinv : eval 13 (cutCoef true) (W A) (V A) ≤ -812 :=
    cutAinv_valid A ha
      (row_wt_ge_four A⁻¹ hainv noinv smaller)
      (col_wt_ge_six A⁻¹ hdistinv)
      (dual_pair_wt_ge_three A⁻¹ hainv noinv smaller)
      (no_four_two_block A⁻¹ hainv noinv smaller)
  exact impossible13 (W A) (V A) cert13 cert13_checked hrules hA hAinv

end JaegerN13

theorem OMA.solution : OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro A ha _
  by_cases hdist : ∀ v : Fin 13 → JaegerMatrix.F, v ≠ 0 →
      7 ≤ (JaegerMoment.supportPositions v).card + (JaegerMoment.supportPositions (A.mulVec v)).card
  · exact JaegerN13.n13_of_dist7 A ha hdist
  · obtain ⟨v, hv, hlt⟩ : ∃ v : Fin 13 → JaegerMatrix.F, v ≠ 0 ∧
        (JaegerPivotRank.nzSet v).card + (JaegerPivotRank.nzSet (A.mulVec v)).card ≤ 6 := by
      by_contra h
      exact hdist (fun v hv => by
        by_contra hlt
        exact h ⟨v, hv, by
          change (JaegerMoment.supportPositions v).card +
            (JaegerMoment.supportPositions (A.mulVec v)).card ≤ 6
          omega⟩)
    exact JaegerPivotRank.six_direction (by decide) A ha v hv hlt
      (fun m hm => JaegerMatrix.f5_through_twelve m (by omega))
