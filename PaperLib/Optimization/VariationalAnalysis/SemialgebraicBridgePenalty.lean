/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Convergence
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Semialgebraic Bridge Penalties, KL Property, and Block sPALM Convergence

Semialgebraicity, Kurdyka--Łojasiewicz (`KL`) variational theory, and cyclic block `sPALM`
convergence for multi-block weighted $\ell^q$ ($0 < q \le 1$) bridge penalties and quadratic
composite objectives.

## Main declarations

- `VariationalAnalysis.isSemialgebraicMap_abs_rpow_rat`,
  `VariationalAnalysis.isSemialgebraicEReal_weightedAbsRpow`
- `VariationalAnalysis.multiBlockWeightedLq`, `VariationalAnalysis.quadAddMultiBlockWeightedLq`,
  `VariationalAnalysis.isSemialgebraicEReal_multiBlockWeightedLq`,
  `VariationalAnalysis.isSemialgebraicEReal_quadAddMultiBlockWeightedLq`,
  `VariationalAnalysis.isSubdiffKLFun_quadAddMultiBlockWeightedLq`,
  `VariationalAnalysis.multiBlockEuclideanEquiv`,
  `VariationalAnalysis.tendsto_of_isBlockSPalmSeq_quadAddMultiBlockWeightedLq`
- `VariationalAnalysis.exists_nontrivial_semialgebraic_bridge_witness`
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Matrix NNReal RealInnerProductSpace

namespace VariationalAnalysis

/-! ### 1. Semialgebraicity of Rational Absolute Powers and Weighted Bridge Penalties -/

section SemialgebraicPower

private lemma const_mul_rpow_rat_eq_iff {c t v : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    {a b : ℕ} (hb : 0 < b) :
    c * t ^ ((a : ℝ) / b) = v ↔ 0 ≤ v ∧ v ^ b = c ^ b * t ^ a := by
  have hpow : (c * t ^ ((a : ℝ) / b)) ^ b = c ^ b * t ^ a := by
    rw [mul_pow, ← Real.rpow_natCast (t ^ ((a : ℝ) / b)) b, ← Real.rpow_mul ht,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hb.ne'), Real.rpow_natCast]
  exact ⟨by rintro rfl; exact ⟨mul_nonneg hc (Real.rpow_nonneg ht _), hpow⟩,
    fun ⟨hv, hp⟩ ↦ (pow_left_inj₀ (mul_nonneg hc (Real.rpow_nonneg ht _)) hv hb.ne').1
      (hpow.trans hp.symm)⟩

private lemma isSemialgebraicMap_const_mul_abs_rpow_rat (c : ℝ) {a b : ℕ}
    (_ha : 0 < a) (hb : 0 < b) :
    TauCeti.IsSemialgebraicMap
      (fun x : Fin 1 → ℝ ↦ (![c * |x 0| ^ ((a : ℝ) / b)] : Fin 1 → ℝ)) := by
  rw [TauCeti.isSemialgebraicMap_def]
  let u : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ := MvPolynomial.X (Sum.inl 0)
  let v : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ := MvPolynomial.X (Sum.inr 0)
  let vPoly : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ := if 0 ≤ c then v else -v
  let pPos : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ := vPoly ^ b - MvPolynomial.C (|c| ^ b) * u ^ a
  let pNeg : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ := vPoly ^ b - MvPolynomial.C (|c| ^ b) * (-u) ^ a
  have hset : Equiv.sumArrowEquivProdArrow (Fin 1) (Fin 1) ℝ ⁻¹'
      Set.univ.graphOn (fun x : Fin 1 → ℝ ↦ (![c * |x 0| ^ ((a : ℝ) / b)] : Fin 1 → ℝ)) =
      ({z : Fin 1 ⊕ Fin 1 → ℝ | 0 ≤ MvPolynomial.eval z u} ∩
        ({z : Fin 1 ⊕ Fin 1 → ℝ | 0 ≤ MvPolynomial.eval z vPoly} ∩
          {z : Fin 1 ⊕ Fin 1 → ℝ | MvPolynomial.eval z pPos = 0})) ∪
      ({z : Fin 1 ⊕ Fin 1 → ℝ | MvPolynomial.eval z u < 0} ∩
        ({z : Fin 1 ⊕ Fin 1 → ℝ | 0 ≤ MvPolynomial.eval z vPoly} ∩
          {z : Fin 1 ⊕ Fin 1 → ℝ | MvPolynomial.eval z pNeg = 0})) := by
    ext z
    rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn]
    simp only [Set.mem_univ, true_and, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [funext_iff, Fin.forall_fin_one]
    dsimp only [Function.comp_apply, Matrix.cons_val_zero]
    have hvPoly : MvPolynomial.eval z vPoly =
        if 0 ≤ c then z (Sum.inr 0) else -(z (Sum.inr 0)) := by
      by_cases hc : 0 ≤ c <;> simp [vPoly, v, hc]
    have hc_iff : ∀ t : ℝ, 0 ≤ t →
        (c * t ^ ((a : ℝ) / b) = z (Sum.inr 0) ↔ 0 ≤ MvPolynomial.eval z vPoly ∧
          (MvPolynomial.eval z vPoly) ^ b = |c| ^ b * t ^ a) := fun t ht ↦ by
      by_cases hc : 0 ≤ c
      · simp only [hvPoly, hc, ↓reduceIte, abs_of_nonneg hc]
        exact const_mul_rpow_rat_eq_iff hc ht hb
      · simp only [hvPoly, hc, ↓reduceIte, abs_of_neg (lt_of_not_ge hc)]
        rw [← const_mul_rpow_rat_eq_iff (neg_nonneg.2 (le_of_not_ge hc)) ht hb]
        constructor <;> intro h <;> linarith
    simp only [u, pPos, pNeg, map_sub, map_pow, map_mul, map_neg, MvPolynomial.eval_X,
      MvPolynomial.eval_C, sub_eq_zero]
    rcases le_or_gt 0 (z (Sum.inl 0)) with h0 | h0
    · rw [abs_of_nonneg h0, hc_iff _ h0]
      exact ⟨fun h ↦ Or.inl ⟨h0, h⟩, fun h ↦ h.elim (·.2) (fun h2 ↦ False.elim (not_lt.2 h0 h2.1))⟩
    · rw [abs_of_neg h0, hc_iff _ (neg_pos.2 h0).le]
      exact ⟨fun h ↦ Or.inr ⟨h0, h⟩, fun h ↦ h.elim (fun h1 ↦ False.elim (not_le.2 h0 h1.1)) (·.2)⟩
  rw [hset]
  exact ((TauCeti.isSemialgebraic_eval_nonneg u).inter
    ((TauCeti.isSemialgebraic_eval_nonneg vPoly).inter
      (TauCeti.isSemialgebraic_eval_eq_zero pPos))).union
    ((TauCeti.isSemialgebraic_eval_neg u).inter
      ((TauCeti.isSemialgebraic_eval_nonneg vPoly).inter
        (TauCeti.isSemialgebraic_eval_eq_zero pNeg)))

/-- For positive integers `a` and `b`, the scalar map `x ↦ |x| ^ (a / b)` is semialgebraic. -/
theorem isSemialgebraicMap_abs_rpow_rat {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    TauCeti.IsSemialgebraicMap
      (fun x : Fin 1 → ℝ ↦ (![|x 0| ^ ((a : ℝ) / b)] : Fin 1 → ℝ)) := by
  simpa using isSemialgebraicMap_const_mul_abs_rpow_rat 1 ha hb

private lemma isSemialgebraicEReal_const_mul_coord_abs_rpow {n : ℕ} (c : ℝ) (k : Fin n)
    {q : ℚ} (hq : 0 < q) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun θ : Fin n → ℝ ↦ ((c * |θ k| ^ (q : ℝ) : ℝ) : EReal)) := by
  have hnum : 0 < q.num := Rat.num_pos.2 hq
  have hnum_eq : (q.num : ℝ) = (q.num.natAbs : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hnum]
  have hq_eq : (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by rw [Rat.cast_def, hnum_eq]
  have hcomp := (isSemialgebraicMap_const_mul_abs_rpow_rat c
    (Int.natAbs_pos.2 hnum.ne') q.pos).comp_eval (fun _ : Fin 1 ↦ MvPolynomial.X k)
  have hfun : (fun θ : Fin n → ℝ ↦ (![c * |θ k| ^ (q : ℝ)] : Fin 1 → ℝ)) =
      (fun x : Fin 1 → ℝ ↦ (![c * |x 0| ^ ((q.num.natAbs : ℝ) / q.den)] : Fin 1 → ℝ)) ∘
        fun x (_ : Fin 1) ↦ MvPolynomial.eval x (MvPolynomial.X k) := by
    ext θ i; fin_cases i; simp [hq_eq]
  rw [← hfun] at hcomp
  exact VariationalAnalysis.isSemialgebraicEReal_coe_fin1 hcomp

private lemma isSemialgebraicEReal_sum_mul_abs_rpow {n : ℕ} (s : Finset (Fin n))
    (coeff : Fin n → ℝ) (exp : Fin n → ℚ) (hexp : ∀ k ∈ s, 0 < exp k) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun θ : Fin n → ℝ ↦ ((∑ k ∈ s, coeff k * |θ k| ^ (exp k : ℝ) : ℝ) : EReal)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using VariationalAnalysis.isSemialgebraicEReal_const 0
  | insert a s ha ih =>
    have hadd := VariationalAnalysis.isSemialgebraicEReal_add
      (isSemialgebraicEReal_const_mul_coord_abs_rpow (coeff a) a
        (hexp a (Finset.mem_insert_self a s)))
      (ih fun k hk ↦ hexp k (Finset.mem_insert_of_mem hk))
    have hfun : (fun θ : Fin n → ℝ ↦
        ((∑ k ∈ insert a s, coeff k * |θ k| ^ (exp k : ℝ) : ℝ) : EReal)) =
        fun θ : Fin n → ℝ ↦ ((coeff a * |θ a| ^ (exp a : ℝ) : ℝ) : EReal) +
          ((∑ k ∈ s, coeff k * |θ k| ^ (exp k : ℝ) : ℝ) : EReal) :=
      funext fun θ ↦ by rw [Finset.sum_insert ha, EReal.coe_add]
    rw [hfun]; exact hadd

/-- For any dimension `p`, rational exponent `q ∈ (0, 1]`, and weights `w : Fin p → ℝ`,
the weighted $\ell^q$ bridge penalty $\theta \mapsto \sum_j w_j |\theta_j|^q$ coerced to `EReal`
is semialgebraic. -/
theorem isSemialgebraicEReal_weightedAbsRpow (p : ℕ) (q : ℚ) (hq : 0 < q ∧ q ≤ 1)
    (w : Fin p → ℝ) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun θ : Fin p → ℝ ↦ ((∑ j : Fin p, w j * |θ j| ^ (q : ℝ) : ℝ) : EReal)) :=
  isSemialgebraicEReal_sum_mul_abs_rpow Finset.univ w (fun _ ↦ q) fun _ _ ↦ hq.1

end SemialgebraicPower

/-! ### 2. Multi-Block Bridge Objectives, Semialgebraicity, KL, and Block sPALM Convergence -/

section MultiBlockBridge

/-- Multi-block weighted $\ell^q$ bridge penalty
$\lambda \sum_{i=0}^{m-1} \sum_{j=0}^{p_i - 1} w_{i, j} |\theta_{i, j}|^{q_i}$. -/
def multiBlockWeightedLq {m : ℕ} (p : Fin m → ℕ) (q : Fin m → ℚ) (lam : ℝ)
    (w : ∀ i, Fin (p i) → ℝ) (θ : Fin (∑ i, p i) → ℝ) : ℝ :=
  lam * ∑ i : Fin m, ∑ j : Fin (p i), w i j * |θ (finSigmaFinEquiv ⟨i, j⟩)| ^ (q i : ℝ)

lemma multiBlockWeightedLq_def {m : ℕ} (p : Fin m → ℕ) (q : Fin m → ℚ) (lam : ℝ)
    (w : ∀ i, Fin (p i) → ℝ) (θ : Fin (∑ i, p i) → ℝ) :
    multiBlockWeightedLq p q lam w θ =
      lam * ∑ i : Fin m, ∑ j : Fin (p i), w i j * |θ (finSigmaFinEquiv ⟨i, j⟩)| ^ (q i : ℝ) := rfl

@[simp, grind =]
lemma multiBlockWeightedLq_apply {m : ℕ} (p : Fin m → ℕ) (q : Fin m → ℚ) (lam : ℝ)
    (w : ∀ i, Fin (p i) → ℝ) (θ : Fin (∑ i, p i) → ℝ) :
    multiBlockWeightedLq p q lam w θ =
      lam * ∑ i : Fin m, ∑ j : Fin (p i), w i j * |θ (finSigmaFinEquiv ⟨i, j⟩)| ^ (q i : ℝ) := rfl

/-- Composite quadratic-loss plus multi-block weighted $\ell^q$ bridge objective. -/
def quadAddMultiBlockWeightedLq {m : ℕ} (p : Fin m → ℕ) (q : Fin m → ℚ) (lam : ℝ)
    (w : ∀ i, Fin (p i) → ℝ) (G : Matrix (Fin (∑ i, p i)) (Fin (∑ i, p i)) ℝ)
    (θ_tilde θ : Fin (∑ i, p i) → ℝ) : ℝ :=
  ((θ - θ_tilde) ⬝ᵥ (G *ᵥ (θ - θ_tilde))) / 2 + multiBlockWeightedLq p q lam w θ

lemma quadAddMultiBlockWeightedLq_def {m : ℕ} (p : Fin m → ℕ) (q : Fin m → ℚ) (lam : ℝ)
    (w : ∀ i, Fin (p i) → ℝ) (G : Matrix (Fin (∑ i, p i)) (Fin (∑ i, p i)) ℝ)
    (θ_tilde θ : Fin (∑ i, p i) → ℝ) :
    quadAddMultiBlockWeightedLq p q lam w G θ_tilde θ =
      ((θ - θ_tilde) ⬝ᵥ (G *ᵥ (θ - θ_tilde))) / 2 + multiBlockWeightedLq p q lam w θ := rfl

@[simp, grind =]
lemma quadAddMultiBlockWeightedLq_apply {m : ℕ} (p : Fin m → ℕ) (q : Fin m → ℚ) (lam : ℝ)
    (w : ∀ i, Fin (p i) → ℝ) (G : Matrix (Fin (∑ i, p i)) (Fin (∑ i, p i)) ℝ)
    (θ_tilde θ : Fin (∑ i, p i) → ℝ) :
    quadAddMultiBlockWeightedLq p q lam w G θ_tilde θ =
      ((θ - θ_tilde) ⬝ᵥ (G *ᵥ (θ - θ_tilde))) / 2 + multiBlockWeightedLq p q lam w θ := rfl

/-- Multi-block extension: for `m : ℕ`, block sizes `p : Fin m → ℕ`, rational exponents
`q : Fin m → ℚ` with `∀ i, 0 < q i ∧ q i ≤ 1`, `lam : ℝ`, and weights `w : ∀ i, Fin (p i) → ℝ`,
the multi-block weighted $\ell^q$ bridge penalty coerced to `EReal` is semialgebraic. -/
theorem isSemialgebraicEReal_multiBlockWeightedLq (m : ℕ) (p : Fin m → ℕ)
    (q : Fin m → ℚ) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (lam : ℝ) (w : ∀ i, Fin (p i) → ℝ) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun θ : Fin (∑ i, p i) → ℝ ↦
        ((lam * ∑ i : Fin m, ∑ j : Fin (p i),
          w i j * |θ (finSigmaFinEquiv ⟨i, j⟩)| ^ (q i : ℝ) : ℝ) : EReal)) := by
  let coeff : Fin (∑ i, p i) → ℝ :=
    fun k ↦ lam * w (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  let exp : Fin (∑ i, p i) → ℚ := fun k ↦ q (finSigmaFinEquiv.symm k).1
  have hsum := isSemialgebraicEReal_sum_mul_abs_rpow Finset.univ coeff exp
    fun k _ ↦ (hq (finSigmaFinEquiv.symm k).1).1
  have hfun : (fun θ : Fin (∑ i, p i) → ℝ ↦
      ((lam * ∑ i : Fin m, ∑ j : Fin (p i),
        w i j * |θ (finSigmaFinEquiv ⟨i, j⟩)| ^ (q i : ℝ) : ℝ) : EReal)) =
      fun θ ↦ ((∑ k : Fin (∑ i, p i), coeff k * |θ k| ^ (exp k : ℝ) : ℝ) : EReal) := by
    ext θ; congr 1
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    rw [(Fintype.sum_sigma (fun x : (i : Fin m) × Fin (p i) ↦
      lam * (w x.1 x.2 * |θ (finSigmaFinEquiv x)| ^ (q x.1 : ℝ)))).symm]
    refine Fintype.sum_equiv finSigmaFinEquiv _ (fun k ↦ coeff k * |θ k| ^ (exp k : ℝ)) fun x ↦ ?_
    dsimp only [coeff, exp]
    generalize hy : finSigmaFinEquiv.symm (finSigmaFinEquiv x) = y
    rw [finSigmaFinEquiv.symm_apply_apply] at hy; subst hy; ring
  rw [hfun]; exact hsum

/-- The quadratic loss `((θ - θ_tilde) ⬝ᵥ (G *ᵥ (θ - θ_tilde))) / 2` plus multi-block weighted
$\ell^q$ bridge penalty ($q_i \in (0, 1]$) coerced to `EReal` is semialgebraic. -/
theorem isSemialgebraicEReal_quadAddMultiBlockWeightedLq (m : ℕ) (p : Fin m → ℕ)
    (q : Fin m → ℚ) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (lam : ℝ) (w : ∀ i, Fin (p i) → ℝ)
    (G : Matrix (Fin (∑ i, p i)) (Fin (∑ i, p i)) ℝ) (θ_tilde : Fin (∑ i, p i) → ℝ) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun θ : Fin (∑ i, p i) → ℝ ↦
        ((((θ - θ_tilde) ⬝ᵥ (G *ᵥ (θ - θ_tilde))) / 2 +
          lam * ∑ i : Fin m, ∑ j : Fin (p i),
            w i j * |θ (finSigmaFinEquiv ⟨i, j⟩)| ^ (q i : ℝ) : ℝ) : EReal)) := by
  let N : ℕ := ∑ i, p i
  let Pquad : MvPolynomial (Fin N) ℝ := MvPolynomial.C (1 / 2 : ℝ) *
    ∑ a : Fin N, (MvPolynomial.X a - MvPolynomial.C (θ_tilde a)) *
      ∑ b : Fin N, MvPolynomial.C (G a b) * (MvPolynomial.X b - MvPolynomial.C (θ_tilde b))
  have hquad_eq : ∀ θ : Fin N → ℝ,
      MvPolynomial.eval θ Pquad = ((θ - θ_tilde) ⬝ᵥ (G *ᵥ (θ - θ_tilde))) / 2 := fun θ ↦ by
    simp only [Pquad, map_mul, map_sum, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
      dotProduct, Matrix.mulVec, Pi.sub_apply]; ring
  have hadd := VariationalAnalysis.isSemialgebraicEReal_add
    (VariationalAnalysis.isSemialgebraicEReal_mvPolynomial Pquad)
    (isSemialgebraicEReal_multiBlockWeightedLq m p q hq lam w)
  have hfun : (fun θ : Fin N → ℝ ↦
      ((((θ - θ_tilde) ⬝ᵥ (G *ᵥ (θ - θ_tilde))) / 2 +
        lam * ∑ i : Fin m, ∑ j : Fin (p i),
          w i j * |θ (finSigmaFinEquiv ⟨i, j⟩)| ^ (q i : ℝ) : ℝ) : EReal)) =
      fun θ ↦ ((MvPolynomial.eval θ Pquad : ℝ) : EReal) +
        ((lam * ∑ i : Fin m, ∑ j : Fin (p i),
          w i j * |θ (finSigmaFinEquiv ⟨i, j⟩)| ^ (q i : ℝ) : ℝ) : EReal) :=
    funext fun θ ↦ by rw [hquad_eq θ, ← EReal.coe_add]
  rw [hfun]; exact hadd

/-- Every quadratic-loss plus multi-block weighted $\ell^q$ bridge objective ($q_i \in (0, 1]$) is a
subdifferential Kurdyka--Łojasiewicz function. -/
theorem isSubdiffKLFun_quadAddMultiBlockWeightedLq (m : ℕ) (p : Fin m → ℕ)
    (q : Fin m → ℚ) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (lam : ℝ) (w : ∀ i, Fin (p i) → ℝ)
    (G : Matrix (Fin (∑ i, p i)) (Fin (∑ i, p i)) ℝ) (θ_tilde : Fin (∑ i, p i) → ℝ) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun θ : Fin (∑ i, p i) → ℝ ↦ (quadAddMultiBlockWeightedLq p q lam w G θ_tilde θ : EReal)) :=
  VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal
    (isSemialgebraicEReal_quadAddMultiBlockWeightedLq m p q hq lam w G θ_tilde)

/-- Canonical continuous linear equivalence between `Fin (∑ i, p i) → ℝ` and
`PiLp 2 (fun i : Fin m ↦ EuclideanSpace ℝ (Fin (p i)))`. -/
def multiBlockEuclideanEquiv {m : ℕ} (p : Fin m → ℕ) :
    (Fin (∑ i, p i) → ℝ) ≃L[ℝ] PiLp 2 (fun i : Fin m ↦ EuclideanSpace ℝ (Fin (p i))) where
  toFun θ := WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun j ↦ θ (finSigmaFinEquiv ⟨i, j⟩)))
  invFun z k := z (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  left_inv θ := by ext k; simp
  right_inv z := by
    refine PiLp.ext fun i ↦ PiLp.ext fun j ↦ ?_; dsimp only
    generalize hy : finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩) = y
    rw [finSigmaFinEquiv.symm_apply_apply] at hy; subst hy; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (PiLp.continuousLinearEquiv 2 ℝ
    (fun i : Fin m ↦ EuclideanSpace ℝ (Fin (p i)))).symm.continuous.comp (continuous_pi fun i ↦
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (p i) ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun j ↦ continuous_apply _))
  continuous_invFun := continuous_pi fun k ↦
    (PiLp.continuous_apply 2 (fun _ : Fin (p (finSigmaFinEquiv.symm k).1) ↦ ℝ)
      (finSigmaFinEquiv.symm k).2).comp (PiLp.continuous_apply 2
        (fun i : Fin m ↦ EuclideanSpace ℝ (Fin (p i))) (finSigmaFinEquiv.symm k).1)

@[simp, grind =]
lemma multiBlockEuclideanEquiv_apply {m : ℕ} (p : Fin m → ℕ)
    (θ : Fin (∑ i, p i) → ℝ) (i : Fin m) (j : Fin (p i)) :
    multiBlockEuclideanEquiv p θ i j = θ (finSigmaFinEquiv ⟨i, j⟩) := rfl

@[simp, grind =]
lemma multiBlockEuclideanEquiv_symm_apply {m : ℕ} (p : Fin m → ℕ)
    (z : PiLp 2 (fun i : Fin m ↦ EuclideanSpace ℝ (Fin (p i)))) (k : Fin (∑ i, p i)) :
    (multiBlockEuclideanEquiv p).symm z k =
      z (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2 := rfl

/-- Global finite-length convergence of cyclic multi-block `sPALM` for quadratic bridge
objectives with rational exponents $q_i \in (0, 1]$. -/
theorem tendsto_of_isBlockSPalmSeq_quadAddMultiBlockWeightedLq (m : ℕ) (p : Fin m → ℕ)
    (q : Fin m → ℚ) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (lam : ℝ) (w : ∀ i, Fin (p i) → ℝ)
    (G : Matrix (Fin (∑ i, p i)) (Fin (∑ i, p i)) ℝ) (θ_tilde : Fin (∑ i, p i) → ℝ)
    {gH : PiLp 2 (fun i : Fin m ↦ EuclideanSpace ℝ (Fin (p i))) →
      PiLp 2 (fun i : Fin m ↦ EuclideanSpace ℝ (Fin (p i)))}
    {δ : Fin m → ℝ} {α_low α_max : ℝ} {α : ℕ → Fin m → ℝ}
    {z : ℕ → PiLp 2 (fun i : Fin m ↦ EuclideanSpace ℝ (Fin (p i)))}
    (hH_deriv : ∀ u, HasFDerivAt
      (fun v ↦ (((multiBlockEuclideanEquiv p).symm v - θ_tilde) ⬝ᵥ
        (G *ᵥ ((multiBlockEuclideanEquiv p).symm v - θ_tilde))) / 2)
      (innerSL ℝ (gH u)) u)
    (hgH_lip_bdd : ∀ s : Set (PiLp 2 (fun i : Fin m ↦ EuclideanSpace ℝ (Fin (p i)))),
      Bornology.IsBounded s → ∃ M ≥ (0 : ℝ), ∀ u ∈ s, ∀ v ∈ s, ‖gH u - gH v‖ ≤ M * ‖u - v‖)
    (hsp : PaperLib.Optimization.IsBlockSPalmSeq
      (fun v ↦ (((multiBlockEuclideanEquiv p).symm v - θ_tilde) ⬝ᵥ
        (G *ᵥ ((multiBlockEuclideanEquiv p).symm v - θ_tilde))) / 2)
      gH (fun i (u : EuclideanSpace ℝ (Fin (p i))) ↦
        ((lam * ∑ j : Fin (p i), w i j * |u j| ^ (q i : ℝ) : ℝ) : EReal))
      δ α_low α_max α z)
    (hbdd : Bornology.IsBounded (Set.range z)) :
    let H := fun v : PiLp 2 (fun i : Fin m ↦ EuclideanSpace ℝ (Fin (p i))) ↦
      (((multiBlockEuclideanEquiv p).symm v - θ_tilde) ⬝ᵥ
        (G *ᵥ ((multiBlockEuclideanEquiv p).symm v - θ_tilde))) / 2
    let f : ∀ i : Fin m, EuclideanSpace ℝ (Fin (p i)) → EReal :=
      fun i u ↦ ((lam * ∑ j : Fin (p i), w i j * |u j| ^ (q i : ℝ) : ℝ) : EReal)
    (∀ x ∈ PaperLib.Optimization.omegaLimitSet z,
      (0 : PiLp 2 (fun i : Fin m ↦ EuclideanSpace ℝ (Fin (p i))) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (PaperLib.Optimization.blockCompositeObj H f) x) ∧
      Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧
      ∃ z_star, Tendsto z atTop (𝓝 z_star) ∧
        (0 : PiLp 2 (fun i : Fin m ↦ EuclideanSpace ℝ (Fin (p i))) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff
            (PaperLib.Optimization.blockCompositeObj H f) z_star := by
  intro H f
  have hf_lsc : ∀ i : Fin m, LowerSemicontinuous (f i) := fun i ↦
    (continuous_coe_real_ereal.comp (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((Real.continuous_rpow_const
        (Rat.cast_nonneg.2 (hq i).1.le)).comp (continuous_abs.comp
          (PiLp.continuous_apply 2 (fun _ : Fin (p i) ↦ ℝ) j)))))).lowerSemicontinuous
  have hsa : VariationalAnalysis.IsSemialgebraicEReal
      (PaperLib.Optimization.blockCompositeObj H f ∘ multiBlockEuclideanEquiv p) := by
    have hcomp_eq : (PaperLib.Optimization.blockCompositeObj H f ∘ multiBlockEuclideanEquiv p) =
        fun θ : Fin (∑ i, p i) → ℝ ↦
          ((((θ - θ_tilde) ⬝ᵥ (G *ᵥ (θ - θ_tilde))) / 2 +
            lam * ∑ i : Fin m, ∑ j : Fin (p i),
              w i j * |θ (finSigmaFinEquiv ⟨i, j⟩)| ^ (q i : ℝ) : ℝ) : EReal) := by
      ext θ
      simp only [Function.comp_apply, PaperLib.Optimization.blockCompositeObj_def, H, f,
        ContinuousLinearEquiv.symm_apply_apply, multiBlockEuclideanEquiv_apply]
      have hcoe_sum : ∀ s : Finset (Fin m),
          ((∑ i ∈ s, (lam * ∑ j : Fin (p i), w i j * |θ (finSigmaFinEquiv ⟨i, j⟩)| ^ (q i : ℝ) :
            ℝ) : ℝ) : EReal) =
            ∑ i ∈ s, ((lam * ∑ j : Fin (p i),
              w i j * |θ (finSigmaFinEquiv ⟨i, j⟩)| ^ (q i : ℝ) : ℝ) : EReal) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]
      rw [Finset.mul_sum, ← hcoe_sum Finset.univ, ← EReal.coe_add]
    rw [hcomp_eq]
    exact isSemialgebraicEReal_quadAddMultiBlockWeightedLq m p q hq lam w G θ_tilde
  exact PaperLib.Optimization.tendsto_of_isBlockSPalmSeq_of_isSemialgebraicEReal
    (multiBlockEuclideanEquiv p) hsp (fun _ _ ↦ EReal.coe_ne_bot _)
    (fun i ↦ ⟨0, EReal.coe_ne_top _⟩) hf_lsc hH_deriv hgH_lip_bdd hsa hbdd

end MultiBlockBridge



section Witnesses

/-- `[Nontrivial]` positive witness: the two-block quadratic plus $L_{1/2}$ bridge objective on
`Fin 2 → ℝ` is `VariationalAnalysis.IsSemialgebraicEReal`, `VariationalAnalysis.IsSubdiffKLFun`, and
attains its global minimum at `![1, 0]` when $\tilde{\theta} = ![3/2, 0]$. -/
theorem exists_nontrivial_semialgebraic_bridge_witness :
    let p : Fin 2 → ℕ := fun _ ↦ 1
    let q : Fin 2 → ℚ := fun _ ↦ 1 / 2
    let w : ∀ i : Fin 2, Fin (p i) → ℝ := fun _ _ ↦ 1
    let G : Matrix (Fin 2) (Fin 2) ℝ := 1
    let θ_tilde : Fin 2 → ℝ := ![3 / 2, 0]
    let θ_hat : Fin 2 → ℝ := ![1, 0]
    VariationalAnalysis.IsSemialgebraicEReal
      (fun θ : Fin 2 → ℝ ↦ (quadAddMultiBlockWeightedLq p q 1 w G θ_tilde θ : EReal)) ∧
      VariationalAnalysis.IsSubdiffKLFun
        (fun θ : Fin 2 → ℝ ↦ (quadAddMultiBlockWeightedLq p q 1 w G θ_tilde θ : EReal)) ∧
      (∀ θ : Fin 2 → ℝ,
        ((θ_hat - θ_tilde) ⬝ᵥ (G *ᵥ (θ_hat - θ_tilde))) / 2 +
          1 * ∑ j : Fin 2, (1 : ℝ) * |θ_hat j| ^ ((1 / 2 : ℚ) : ℝ) ≤
        ((θ - θ_tilde) ⬝ᵥ (G *ᵥ (θ - θ_tilde))) / 2 +
          1 * ∑ j : Fin 2, (1 : ℝ) * |θ j| ^ ((1 / 2 : ℚ) : ℝ)) := by
  intro p q w G θ_tilde θ_hat
  have hq : ∀ i : Fin 2, 0 < q i ∧ q i ≤ 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  refine ⟨isSemialgebraicEReal_quadAddMultiBlockWeightedLq 2 p q hq 1 w G θ_tilde,
    isSubdiffKLFun_quadAddMultiBlockWeightedLq 2 p q hq 1 w G θ_tilde, fun θ ↦ ?_⟩
  simp only [G, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, θ_hat, θ_tilde,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat, ← Real.sqrt_eq_rpow]
  have hlhs : ((1 - 3 / 2 : ℝ) * (1 - 3 / 2) + (0 - 0) * (0 - 0)) / 2 +
      (Real.sqrt |(1 : ℝ)| + Real.sqrt |(0 : ℝ)|) = 9 / 8 := by norm_num
  rw [hlhs]
  have hterm1 : (9 / 8 : ℝ) ≤ (θ 0 - 3 / 2) * (θ 0 - 3 / 2) / 2 + Real.sqrt |θ 0| := by
    set s : ℝ := Real.sqrt |θ 0|
    have _hs : 0 ≤ s := Real.sqrt_nonneg _
    have habs : |θ 0| = s ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
    have hsq_ge : (θ 0 - 3 / 2) * (θ 0 - 3 / 2) ≥ (s ^ 2 - 3 / 2) ^ 2 := by
      rw [← habs]; rcases le_total 0 (θ 0) with h | h
      · rw [abs_of_nonneg h]; ring_nf; rfl
      · rw [abs_of_nonpos h]; nlinarith
    have _hpoly : (s ^ 2 - 3 / 2) ^ 2 / 2 + s - 9 / 8 = s * (s - 1) ^ 2 * (s + 2) / 2 := by ring
    have hfac_nn : 0 ≤ s * (s - 1) ^ 2 * (s + 2) / 2 := by positivity
    linarith
  have hterm2 : (0 : ℝ) ≤ (θ 1 - 0) * (θ 1 - 0) / 2 + Real.sqrt |θ 1| :=
    add_nonneg (div_nonneg (mul_self_nonneg _) zero_le_two) (Real.sqrt_nonneg _)
  linarith


end Witnesses

end VariationalAnalysis

end
