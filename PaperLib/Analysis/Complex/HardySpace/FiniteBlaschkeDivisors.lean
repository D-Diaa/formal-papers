/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import PaperLib.Analysis.Complex.HardySpace.ModelSpace
public import PaperLib.Analysis.Complex.HardySpace.Sarason
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Analysis.Fourier.Hardy.Multiplier

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Finite Blaschke Factorization, Model-Space Dimension, and Inner Divisors

Develops single boundary Blaschke factors $b_a \in L^\infty(\mathbb{T})$, rational numerator and
denominator factorization $B_\sigma = \overline{D_\sigma} z^q D_\sigma^{-1}$ for finite Blaschke
products with arbitrary repeated zeros $\sigma : \mathrm{Fin}\, q \to \mathbb{D}$, exact complex
dimension $\dim_{\mathbb{C}} K_{B_\sigma} = q$ of arbitrary finite-Blaschke model spaces, zero
factorization and classification of inner divisors of finite Blaschke products, and universal
greatest common inner divisors between a finite Blaschke product and an arbitrary inner multiplier.

All results are proved under standard Lean axioms.

## Main declarations

- `HardySpace.blaschkeFactorLp`, `HardySpace.blaschkeFactorLp_def`,
  `HardySpace.ae_blaschkeFactorLp`, `HardySpace.isInnerMultiplier_blaschkeFactorLp`,
  `HardySpace.blaschkeFactorLp_mem_hardyMultiplierAlgebra`,
  `HardySpace.diskFunction_toeplitz_blaschkeFactorLp`: single boundary Blaschke factors
  $b_a \in H^\infty(\mathbb{T})$ for $a \in \mathbb{D}$.
- `HardySpace.blaschkeNum`, `HardySpace.blaschkeNum_def`, `HardySpace.eval_blaschkeNum`,
  `HardySpace.monic_blaschkeNum`, `HardySpace.natDegree_blaschkeNum`,
  `HardySpace.eval_blaschkeNum_ne_zero_of_one_le_norm`, `HardySpace.blaschkeDenom`,
  `HardySpace.blaschkeDenom_def`, `HardySpace.blaschkeDenomInv`, `HardySpace.blaschkeDenomInv_def`,
  `HardySpace.ae_blaschkeDenom`, `HardySpace.ae_blaschkeDenomInv`,
  `HardySpace.blaschkeDenom_mem_hardyMultiplierAlgebra`,
  `HardySpace.blaschkeDenomInv_mem_hardyMultiplierAlgebra`,
  `HardySpace.blaschkeDenom_mul_blaschkeDenomInv`,
  `HardySpace.blaschkeDenomInv_mul_blaschkeDenom`,
  `HardySpace.ae_star_blaschkeDenom_mul_fourierLp`,
  `HardySpace.blaschkeBoundaryMultiplier_factorization`,
  `HardySpace.ae_blaschkeBoundaryMultiplier_eq_div`: polynomial numerator and $H^\infty(\mathbb{T})$
  invertible denominator factorization of $B_\sigma$.
- `HardySpace.innerModelSpace_fourierLp_natCast_eq_span`,
  `HardySpace.finrank_innerModelSpace_fourierLp_natCast`,
  `HardySpace.finrank_innerModelSpace_blaschke`: exact complex dimension
  $\dim_{\mathbb{C}} K_{B_\sigma} = q$ for arbitrary finite Blaschke tuples
  $\sigma : \mathrm{Fin}\, q \to \mathbb{D}$.
- `HardySpace.exists_innerDivisor_of_diskFunction_eq_zero`,
  `HardySpace.isFiniteBlaschke_of_inner_dvd`, `HardySpace.exists_finiteBlaschkeInnerGCD`,
  `HardySpace.finrank_innerModelSpace_blaschke_two_witness`: inner zero extraction, inner-divisor
  classification for finite Blaschke products, universal inner GCD with arbitrary inner multipliers,
  and a repeated-zero degree-$2$ witness.

## References

- N. K. Nikolski, *Operators, Functions, and Systems: An Easy Reading*, Vol. 1, AMS (2002).
- S. R. Garcia, J. Mashreghi, and W. T. Ross, *Introduction to Model Spaces and their Operators*,
  Cambridge University Press (2016).

## Source notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal Polynomial

namespace HardySpace

/-! ### Private Helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma toC_mem_closedBall (t : UnitAddCircle) : toC t ∈ closedBall (0 : ℂ) 1 :=
  sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _))

private lemma circle_coe_ne_zero (z : Circle) : (z : ℂ) ≠ 0 := by
  intro h; have := Circle.norm_coe z; rw [h, norm_zero] at this; exact zero_ne_one this

private lemma toC_ne_zero (t : UnitAddCircle) : toC t ≠ 0 :=
  circle_coe_ne_zero (AddCircle.toCircle t)

private lemma star_toC_eq_inv (z : Circle) : star (z : ℂ) = (z : ℂ)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]; norm_num

private lemma ae_fourierLp_eq_toC_zpow (k : ℤ) :
    ∀ᵐ t : UnitAddCircle ∂μT, fourierLp (T := 1) ∞ k t = (toC t) ^ k :=
  (coeFn_fourierLp (T := 1) ∞ k).mono fun t ht ↦ by
    rw [ht, fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]

private lemma continuousOn_prod {α ι : Type*} [TopologicalSpace α] {s : Finset ι} {U : Set α}
    {f : ι → α → ℂ} (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableOn_prod {ι : Type*} {s : Finset ι} {U : Set ℂ}
    {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun x ↦ ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def radSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radSeq_pos (n : ℕ) : 0 < radSeq n := by
  have h : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp only [radSeq]; linarith

private lemma radSeq_lt_one (n : ℕ) : radSeq n < 1 := sub_lt_self 1 (by positivity)

private lemma tendsto_radSeq : Tendsto radSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma one_sub_star_mul_ne_zero {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ closedBall (0 : ℂ) 1) : 1 - star a * z ≠ 0 := by
  rw [Complex.star_def]
  exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.mp hz) (mem_ball_zero_iff.mp ha)

private lemma mem_hardyMultiplierAlgebra_of_holomorphic_closedBall
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (ball 0 1))
    (hF_cont : ContinuousOn F (closedBall 0 1))
    {a : Lp ℂ ∞ μT} (ha : ∀ᵐ t : UnitAddCircle ∂μT, a t = F (toC t)) :
    a ∈ TauCeti.hardyMultiplierAlgebra := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hF_cont
  refine (TauCeti.mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae (M := M)
    hF_diff (fun w hw ↦ hM w (ball_subset_closedBall hw))
    radSeq_pos radSeq_lt_one tendsto_radSeq ?_).1
  filter_upwards [ha] with t ht
  rw [ht]
  have hlim : Tendsto (fun n ↦ (radSeq n : ℂ) * toC t) atTop (𝓝 (toC t)) := by
    simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp tendsto_radSeq).mul_const (toC t)
  have hmem : ∀ n, (radSeq n : ℂ) * toC t ∈ closedBall (0 : ℂ) 1 := fun n ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (radSeq_pos n).le, Circle.norm_coe, mul_one]
    exact (radSeq_lt_one n).le
  exact (hF_cont (toC t) (toC_mem_closedBall t)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Filter.Eventually.of_forall hmem))

private lemma mulOp_mem_hardySubmodule {a : Lp ℂ ∞ μT} (ha : a ∈ TauCeti.hardyMultiplierAlgebra)
    {f : Lp ℂ 2 μT} (hf : f ∈ TauCeti.hardySubmodule) :
    Lp.multiplicationOperator (E := ℂ) a f ∈ TauCeti.hardySubmodule :=
  (TauCeti.mapsTo_multiplicationOperator_hardySubmodule_iff a).mpr
    ((TauCeti.mem_hardyMultiplierAlgebra_iff a).mp ha) hf

private lemma star_mul_self_of_isInnerMultiplier {θ : Lp ℂ ∞ μT}
    (hθ : TauCeti.IsInnerMultiplier θ) : star θ * θ = 1 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul (star θ) θ, Lp.coeFn_star θ, Lp.coeFn_one (E := ℂ) (μ := μT),
    hθ.ae_norm_eq_one] with t hmul hstar hone hnorm
  rw [hmul, Pi.mul_apply, hstar, Pi.star_apply, hone, Pi.one_apply, Complex.star_def,
    Complex.conj_mul', hnorm]
  norm_num

private lemma mul_star_self_of_isInnerMultiplier {θ : Lp ℂ ∞ μT}
    (hθ : TauCeti.IsInnerMultiplier θ) : θ * star θ = 1 := by
  rw [mul_comm]; exact star_mul_self_of_isInnerMultiplier hθ

private lemma mul_left_cancel_of_isInnerMultiplier {θ a b : Lp ℂ ∞ μT}
    (hθ : TauCeti.IsInnerMultiplier θ) (h : θ * a = θ * b) : a = b := by
  have h1 : star θ * (θ * a) = star θ * (θ * b) := congrArg (star θ * ·) h
  simpa only [← mul_assoc, star_mul_self_of_isInnerMultiplier hθ, one_mul] using h1

private lemma isInnerMultiplier_of_isInnerMultiplier_eq_mul {θ δ η : Lp ℂ ∞ μT}
    (hθ : TauCeti.IsInnerMultiplier θ) (hδ : TauCeti.IsInnerMultiplier δ)
    (hη_H : η ∈ TauCeti.hardyMultiplierAlgebra) (heq : θ = δ * η) :
    TauCeti.IsInnerMultiplier η := by
  refine TauCeti.isInnerMultiplier_iff.mpr ⟨hη_H, ?_⟩
  filter_upwards [hθ.ae_norm_eq_one, hδ.ae_norm_eq_one, Lp.coeFn_mul δ η] with t hθ1 hδ1 hmul
  have h1 : ‖δ t * η t‖ = 1 := by rw [← Pi.mul_apply, ← hmul, ← heq, hθ1]
  rw [norm_mul, hδ1, one_mul] at h1
  exact h1

private lemma diskFunction_toeplitz_mul_hardyBasis_zero {a b : Lp ℂ ∞ μT}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) (hb : b ∈ TauCeti.hardyMultiplierAlgebra)
    {w : ℂ} (hw : ‖w‖ < 1) :
    (TauCeti.toeplitz (a * b) (TauCeti.hardyBasis 0)).diskFunction w =
      (TauCeti.toeplitz a (TauCeti.hardyBasis 0)).diskFunction w *
        (TauCeti.toeplitz b (TauCeti.hardyBasis 0)).diskFunction w := by
  have hcomp := TauCeti.toeplitz_comp_of_analytic a b
    ((TauCeti.mem_hardyMultiplierAlgebra_iff b).mp hb)
  have happ : TauCeti.toeplitz (a * b) (TauCeti.hardyBasis 0) =
      TauCeti.toeplitz a (TauCeti.toeplitz b (TauCeti.hardyBasis 0)) := by
    have := congrArg (fun T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace ↦
      T (TauCeti.hardyBasis 0)) hcomp.symm
    simpa only [ContinuousLinearMap.comp_apply] using this
  rw [happ, TauCeti.diskFunction_toeplitz_apply ha _ hw]

/-! ### Section 1: Single Blaschke Factor and Finite-Blaschke Factorization -/

section BlaschkeFactorization

/-- The single boundary Blaschke factor $b_a(z) = (z - a) / (1 - \overline{a} z)$ in
$L^\infty(\mathbb{T})$ for $a \in \mathbb{D}$. -/
def blaschkeFactorLp (a : ℂ) (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  TauCeti.blaschkeBoundaryMultiplier ![a] fun i ↦ Fin.cases ha (fun j ↦ j.elim0) i

/-- Definitional formula for `HardySpace.blaschkeFactorLp`. -/
theorem blaschkeFactorLp_def (a : ℂ) (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    blaschkeFactorLp a ha =
      TauCeti.blaschkeBoundaryMultiplier ![a] fun i ↦ Fin.cases ha (fun j ↦ j.elim0) i :=
  (rfl)

/-- Almost-everywhere boundary formula for `HardySpace.blaschkeFactorLp`. -/
theorem ae_blaschkeFactorLp (a : ℂ) (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
      blaschkeFactorLp a ha t =
        ((AddCircle.toCircle t : ℂ) - a) / (1 - star a * (AddCircle.toCircle t : ℂ)) :=
  (TauCeti.ae_blaschkeBoundaryMultiplier ![a]
    (fun i ↦ Fin.cases ha (fun j ↦ j.elim0) i)).mono fun t ht ↦ by
    rw [blaschkeFactorLp_def, ht, Complex.finiteBlaschkeProd_apply]
    simp [Complex.blaschkeFactor_def]

/-- Every single boundary Blaschke factor is an inner multiplier. -/
theorem isInnerMultiplier_blaschkeFactorLp (a : ℂ) (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.IsInnerMultiplier (blaschkeFactorLp a ha) :=
  TauCeti.isInnerMultiplier_blaschkeBoundaryMultiplier ![a]
    fun i ↦ Fin.cases ha (fun j ↦ j.elim0) i

/-- Every single boundary Blaschke factor belongs to $H^\infty(\mathbb{T})$. -/
theorem blaschkeFactorLp_mem_hardyMultiplierAlgebra (a : ℂ) (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    blaschkeFactorLp a ha ∈ TauCeti.hardyMultiplierAlgebra :=
  (isInnerMultiplier_blaschkeFactorLp a ha).mem_hardyMultiplierAlgebra

/-- Action of `HardySpace.blaschkeFactorLp` on Hardy disk functions. -/
@[simp]
theorem diskFunction_toeplitz_blaschkeFactorLp (a : ℂ) (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (f : TauCeti.HardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    (TauCeti.toeplitz (blaschkeFactorLp a ha) f).diskFunction z =
      ((z - a) / (1 - star a * z)) * f.diskFunction z := by
  rw [blaschkeFactorLp_def,
    TauCeti.diskFunction_toeplitz_blaschkeBoundaryMultiplier _ _ f hz,
    Complex.finiteBlaschkeProd_apply]
  simp [Complex.blaschkeFactor_def]

/-- The monic polynomial numerator $\prod_{i=1}^q (X - \sigma_i)$ associated to a finite
tuple $\sigma : \mathrm{Fin}\, q \to \mathbb{C}$. -/
def blaschkeNum {q : ℕ} (σ : Fin q → ℂ) : Polynomial ℂ :=
  ∏ i : Fin q, (Polynomial.X - Polynomial.C (σ i))

/-- Definitional formula for `HardySpace.blaschkeNum`. -/
theorem blaschkeNum_def {q : ℕ} (σ : Fin q → ℂ) :
    blaschkeNum σ = ∏ i : Fin q, (Polynomial.X - Polynomial.C (σ i)) :=
  (rfl)

/-- Evaluation formula for `HardySpace.blaschkeNum`. -/
@[simp]
theorem eval_blaschkeNum {q : ℕ} (σ : Fin q → ℂ) (z : ℂ) :
    (blaschkeNum σ).eval z = ∏ i : Fin q, (z - σ i) := by
  rw [blaschkeNum_def, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- `HardySpace.blaschkeNum σ` is monic. -/
theorem monic_blaschkeNum {q : ℕ} (σ : Fin q → ℂ) : (blaschkeNum σ).Monic := by
  rw [blaschkeNum_def]
  exact Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (σ i)

/-- `HardySpace.blaschkeNum σ` has degree `q`. -/
@[simp]
theorem natDegree_blaschkeNum {q : ℕ} (σ : Fin q → ℂ) : (blaschkeNum σ).natDegree = q := by
  rw [blaschkeNum_def, Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦
    Polynomial.monic_X_sub_C (σ i)]
  simp

/-- For $\sigma : \mathrm{Fin}\, q \to \mathbb{D}$, `HardySpace.blaschkeNum σ` does not vanish at
any point with $\|z\| \ge 1$ (in particular, it has no zeros on $\mathbb{T}$). -/
theorem eval_blaschkeNum_ne_zero_of_one_le_norm {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    (blaschkeNum σ).eval z ≠ 0 := by
  rw [eval_blaschkeNum, Finset.prod_ne_zero_iff]
  intro i _ hsub
  have hlt : ‖σ i‖ < 1 := mem_ball_zero_iff.mp (hσ i)
  rw [(sub_eq_zero.mp hsub).symm] at hlt
  linarith

/-- The denominator factor $\prod_{i=1}^q (1 - \overline{\sigma_i} z)$ in $L^\infty(\mathbb{T})$
associated to a finite Blaschke tuple $\sigma : \mathrm{Fin}\, q \to \mathbb{D}$. -/
def blaschkeDenom {q : ℕ} (σ : Fin q → ℂ) (_hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
    ⟨fun t : UnitAddCircle ↦ ∏ i : Fin q, (1 - star (σ i) * (AddCircle.toCircle t : ℂ)),
      continuous_finsetProd Finset.univ fun _ _ ↦
        continuous_const.sub (continuous_const.mul
          (continuous_subtype_val.comp AddCircle.continuous_toCircle))⟩

/-- Definitional formula for `HardySpace.blaschkeDenom`. -/
theorem blaschkeDenom_def {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    blaschkeDenom σ hσ =
      ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
        ⟨fun t : UnitAddCircle ↦ ∏ i : Fin q, (1 - star (σ i) * (AddCircle.toCircle t : ℂ)),
          continuous_finsetProd Finset.univ fun _ _ ↦
            continuous_const.sub (continuous_const.mul
              (continuous_subtype_val.comp AddCircle.continuous_toCircle))⟩ :=
  (rfl)

/-- The inverse denominator factor $\prod_{i=1}^q (1 - \overline{\sigma_i} z)^{-1}$ in
$L^\infty(\mathbb{T})$ associated to a finite Blaschke tuple $\sigma : \mathrm{Fin}\, q \to
\mathbb{D}$. -/
def blaschkeDenomInv {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
    ⟨fun t : UnitAddCircle ↦
        ∏ i : Fin q, (1 - star (σ i) * (AddCircle.toCircle t : ℂ))⁻¹,
      continuous_finsetProd Finset.univ fun i _ ↦
        (continuous_const.sub (continuous_const.mul
          (continuous_subtype_val.comp AddCircle.continuous_toCircle))).inv₀ fun t ↦
          TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
            (Circle.norm_coe (AddCircle.toCircle t)).le (mem_ball_zero_iff.mp (hσ i))⟩

/-- Definitional formula for `HardySpace.blaschkeDenomInv`. -/
theorem blaschkeDenomInv_def {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    blaschkeDenomInv σ hσ =
      ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
        ⟨fun t : UnitAddCircle ↦
            ∏ i : Fin q, (1 - star (σ i) * (AddCircle.toCircle t : ℂ))⁻¹,
          continuous_finsetProd Finset.univ fun i _ ↦
            (continuous_const.sub (continuous_const.mul
              (continuous_subtype_val.comp AddCircle.continuous_toCircle))).inv₀ fun t ↦
              TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
                (Circle.norm_coe (AddCircle.toCircle t)).le (mem_ball_zero_iff.mp (hσ i))⟩ :=
  (rfl)

/-- Almost-everywhere formula for `HardySpace.blaschkeDenom`. -/
theorem ae_blaschkeDenom {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
      blaschkeDenom σ hσ t = ∏ i : Fin q, (1 - star (σ i) * (AddCircle.toCircle t : ℂ)) :=
  ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT _

/-- Almost-everywhere formula for `HardySpace.blaschkeDenomInv`. -/
theorem ae_blaschkeDenomInv {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
      blaschkeDenomInv σ hσ t =
        ∏ i : Fin q, (1 - star (σ i) * (AddCircle.toCircle t : ℂ))⁻¹ :=
  ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT _

/-- The Blaschke denominator polynomial belongs to the analytic multiplier algebra
$H^\infty(\mathbb{T})$. -/
theorem blaschkeDenom_mem_hardyMultiplierAlgebra {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    blaschkeDenom σ hσ ∈ TauCeti.hardyMultiplierAlgebra :=
  mem_hardyMultiplierAlgebra_of_holomorphic_closedBall
    (differentiableOn_prod fun _ _ ↦
      (differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id))
    (continuousOn_prod fun _ _ ↦
      continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
    (ae_blaschkeDenom σ hσ)

/-- The inverse Blaschke denominator belongs to the analytic multiplier algebra
$H^\infty(\mathbb{T})$. -/
theorem blaschkeDenomInv_mem_hardyMultiplierAlgebra {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    blaschkeDenomInv σ hσ ∈ TauCeti.hardyMultiplierAlgebra :=
  mem_hardyMultiplierAlgebra_of_holomorphic_closedBall
    (differentiableOn_prod fun i _ ↦
      ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id)).inv
        fun _ hz ↦ one_sub_star_mul_ne_zero (hσ i) (ball_subset_closedBall hz))
    (continuousOn_prod fun i _ ↦
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).inv₀
        fun _ hz ↦ one_sub_star_mul_ne_zero (hσ i) hz)
    (ae_blaschkeDenomInv σ hσ)

/-- `blaschkeDenom` and `blaschkeDenomInv` are right inverses in $L^\infty(\mathbb{T})$. -/
@[simp]
theorem blaschkeDenom_mul_blaschkeDenomInv {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    blaschkeDenom σ hσ * blaschkeDenomInv σ hσ = 1 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul (blaschkeDenom σ hσ) (blaschkeDenomInv σ hσ),
    ae_blaschkeDenom σ hσ, ae_blaschkeDenomInv σ hσ,
    Lp.coeFn_one (E := ℂ) (μ := μT)] with t hmul hd hdi hone
  rw [hmul, Pi.mul_apply, hd, hdi, hone, Pi.one_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦
    mul_inv_cancel₀ (one_sub_star_mul_ne_zero (hσ i) (toC_mem_closedBall t))

/-- `blaschkeDenomInv` and `blaschkeDenom` are left inverses in $L^\infty(\mathbb{T})$. -/
@[simp]
theorem blaschkeDenomInv_mul_blaschkeDenom {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    blaschkeDenomInv σ hσ * blaschkeDenom σ hσ = 1 := by
  rw [mul_comm]
  exact blaschkeDenom_mul_blaschkeDenomInv σ hσ

/-- Almost-everywhere numerator identity
$\overline{D_\sigma(z)} z^q = \prod_{i=1}^q (z - \sigma_i)$ on $\mathbb{T}$. -/
theorem ae_star_blaschkeDenom_mul_fourierLp {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
      (star (blaschkeDenom σ hσ) * fourierLp (T := 1) ∞ (q : ℤ)) t =
        (blaschkeNum σ).eval (AddCircle.toCircle t : ℂ) := by
  filter_upwards [Lp.coeFn_mul (star (blaschkeDenom σ hσ)) (fourierLp (T := 1) ∞ (q : ℤ)),
    Lp.coeFn_star (blaschkeDenom σ hσ), ae_blaschkeDenom σ hσ,
    ae_fourierLp_eq_toC_zpow (q : ℤ)] with t hmul hst hd hfq
  rw [hmul, Pi.mul_apply, hst, Pi.star_apply, hd, hfq, zpow_natCast, eval_blaschkeNum]
  have hpow : (toC t) ^ q = ∏ _i : Fin q, toC t := by
    simp [Finset.prod_const, Finset.card_univ]
  rw [hpow, star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [star_sub, star_one, star_mul', star_star, star_toC_eq_inv]
  have hz : toC t ≠ 0 := toC_ne_zero t
  field_simp [hz]

/-- Factorization of a finite Blaschke boundary multiplier as
$B_\sigma = \overline{D_\sigma} \, z^q \, D_\sigma^{-1}$ in $L^\infty(\mathbb{T})$. -/
theorem blaschkeBoundaryMultiplier_factorization {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.blaschkeBoundaryMultiplier σ hσ =
      star (blaschkeDenom σ hσ) * fourierLp (T := 1) ∞ (q : ℤ) * blaschkeDenomInv σ hσ := by
  apply Lp.ext
  filter_upwards [TauCeti.ae_blaschkeBoundaryMultiplier σ hσ,
    Lp.coeFn_mul (star (blaschkeDenom σ hσ) * fourierLp (T := 1) ∞ (q : ℤ))
      (blaschkeDenomInv σ hσ),
    ae_star_blaschkeDenom_mul_fourierLp σ hσ, ae_blaschkeDenomInv σ hσ] with t hB hm1 hnum hdi
  rw [hB, hm1, Pi.mul_apply, hnum, hdi, eval_blaschkeNum, Complex.finiteBlaschkeProd_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Complex.blaschkeFactor_def, ← Complex.star_def, div_eq_mul_inv]

/-- Almost-everywhere rational quotient representation
$B_\sigma(z) = \frac{\prod_{i=1}^q (z - \sigma_i)}{\prod_{i=1}^q (1 - \overline{\sigma_i} z)}$
on $\mathbb{T}$. -/
theorem ae_blaschkeBoundaryMultiplier_eq_div {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
      TauCeti.blaschkeBoundaryMultiplier σ hσ t =
        (blaschkeNum σ).eval (AddCircle.toCircle t : ℂ) / blaschkeDenom σ hσ t := by
  filter_upwards [TauCeti.ae_blaschkeBoundaryMultiplier σ hσ,
    ae_blaschkeDenom σ hσ] with t hB hd
  rw [hB, eval_blaschkeNum, hd, Complex.finiteBlaschkeProd_apply, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Complex.blaschkeFactor_def, ← Complex.star_def]

end BlaschkeFactorization

/-! ### Section 2: Exact Dimension of Finite-Blaschke Model Spaces -/

section BlaschkeModelDimension

/-- The model space of the inner monomial $z^q$ is the span of the first $q$ Hardy basis vectors. -/
theorem innerModelSpace_fourierLp_natCast_eq_span (q : ℕ) :
    TauCeti.innerModelSpace (fourierLp (T := 1) ∞ (q : ℤ)) =
      Submodule.span ℂ (Set.range fun i : Fin q ↦ TauCeti.hardyBasis i.val) := by
  apply le_antisymm
  · intro f hf
    rw [TauCeti.innerModelSpace_def, Submodule.mem_orthogonal] at hf
    have hf_repr : ∀ n : ℕ, q ≤ n → TauCeti.hardyBasis.repr f n = 0 := by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      have h0 : ⟪TauCeti.toeplitz (fourierLp (T := 1) ∞ (q : ℤ)) (TauCeti.hardyBasis m), f⟫_ℂ = 0 :=
        hf _ ⟨TauCeti.hardyBasis m, rfl⟩
      rw [TauCeti.toeplitz_fourierLp_natCast_hardyBasis] at h0
      rwa [HilbertBasis.repr_apply_apply]
    have hsum : ∑ i : Fin q, TauCeti.hardyBasis.repr f i.val • TauCeti.hardyBasis i.val = f := by
      apply TauCeti.hardyBasis.repr.injective
      ext k
      rw [map_sum]
      simp only [lp.coeFn_sum, Finset.sum_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, HilbertBasis.repr_self, lp.single_apply]
      by_cases hk : k < q
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro j _ hjk; simp [show k ≠ j.val from fun h ↦ hjk (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · push Not at hk; rw [hf_repr k hk]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [show k ≠ j.val by omega]
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, TauCeti.innerModelSpace_def, Submodule.mem_orthogonal]
    rintro _ ⟨g, rfl⟩
    have h0 : ⟪TauCeti.hardyBasis i.val,
        TauCeti.toeplitz (fourierLp (T := 1) ∞ (q : ℤ)) g⟫_ℂ = 0 := by
      rw [← HilbertBasis.repr_apply_apply, TauCeti.hardyBasis_repr,
        TauCeti.coe_toeplitz_fourierLp_natCast_apply, TauCeti.fourierCoeff_fourierLp_smul]
      exact TauCeti.HardySpace.fourierCoeff_eq_zero g (by omega)
    change ⟪TauCeti.toeplitz (fourierLp (T := 1) ∞ (q : ℤ)) g, TauCeti.hardyBasis i.val⟫_ℂ = 0
    rw [← inner_conj_symm, h0, map_zero]

/-- The model space $K_{z^q}$ has complex dimension $q$. -/
@[simp]
theorem finrank_innerModelSpace_fourierLp_natCast (q : ℕ) :
    Module.finrank ℂ (TauCeti.innerModelSpace (fourierLp (T := 1) ∞ (q : ℤ))) = q := by
  rw [innerModelSpace_fourierLp_natCast_eq_span q]
  have hli : LinearIndependent ℂ (fun i : Fin q ↦ TauCeti.hardyBasis i.val) :=
    (TauCeti.hardyBasis.orthonormal.comp Fin.val Fin.val_injective).linearIndependent
  rw [finrank_span_eq_card hli, Fintype.card_fin]

private def innerModelSpaceBlaschkeEquiv {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) :
    TauCeti.innerModelSpace (fourierLp (T := 1) ∞ (q : ℤ)) ≃ₗ[ℂ]
      TauCeti.innerModelSpace (TauCeti.blaschkeBoundaryMultiplier σ hσ) := by
  let D := blaschkeDenom σ hσ
  let Di := blaschkeDenomInv σ hσ
  let B := TauCeti.blaschkeBoundaryMultiplier σ hσ
  let Z := fourierLp (T := 1) ∞ (q : ℤ)
  have hD : D ∈ TauCeti.hardyMultiplierAlgebra := blaschkeDenom_mem_hardyMultiplierAlgebra σ hσ
  have hDi : Di ∈ TauCeti.hardyMultiplierAlgebra := blaschkeDenomInv_mem_hardyMultiplierAlgebra σ hσ
  have hB : B ∈ TauCeti.hardyMultiplierAlgebra :=
    TauCeti.blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra σ hσ
  have hZ : Z ∈ TauCeti.hardyMultiplierAlgebra :=
    (TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff (q : ℤ)).mpr (Int.natCast_nonneg q)
  have hDDi : D * Di = 1 := blaschkeDenom_mul_blaschkeDenomInv σ hσ
  have hDiD : Di * D = 1 := blaschkeDenomInv_mul_blaschkeDenom σ hσ
  have hfac : B = star D * Z * Di := blaschkeBoundaryMultiplier_factorization σ hσ
  have hTcomp : ∀ {a b : Lp ℂ ∞ μT}, b ∈ TauCeti.hardyMultiplierAlgebra →
      ∀ f : TauCeti.HardySpace,
        TauCeti.toeplitz a (TauCeti.toeplitz b f) = TauCeti.toeplitz (a * b) f := by
    intro a b hb f
    have := congrArg (fun T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace ↦ T f)
      (TauCeti.toeplitz_comp_of_analytic a b ((TauCeti.mem_hardyMultiplierAlgebra_iff b).mp hb))
    simpa only [ContinuousLinearMap.comp_apply] using this
  have hT1 : ∀ f : TauCeti.HardySpace, TauCeti.toeplitz (1 : Lp ℂ ∞ μT) f = f := fun f ↦ by
    rw [show (1 : Lp ℂ ∞ μT) = algebraMap ℂ _ 1 from (map_one _).symm,
      TauCeti.toeplitz_algebraMap, one_smul, ContinuousLinearMap.id_apply]
  have hstar_mul_eq : star Di * star D = 1 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_mul (star Di) (star D), Lp.coeFn_star Di, Lp.coeFn_star D,
      Lp.coeFn_mul Di D, Lp.coeFn_one (E := ℂ) (μ := μT)] with t hm1 hs1 hs2 hm2 hone
    rw [hm1, Pi.mul_apply, hs1, hs2, Pi.star_apply, Pi.star_apply, ← star_mul', ← Pi.mul_apply,
      ← hm2, hDiD, hone, Pi.one_apply, star_one]
  have hmap_fwd : ∀ f ∈ TauCeti.innerModelSpace Z,
      TauCeti.toeplitz Di f ∈ TauCeti.innerModelSpace B := by
    intro f hf
    rw [TauCeti.innerModelSpace_def, Submodule.mem_orthogonal] at hf ⊢
    rintro _ ⟨g, rfl⟩
    change ⟪TauCeti.toeplitz B g, TauCeti.toeplitz Di f⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, TauCeti.adjoint_toeplitz, hTcomp hB g]
    have hsym : star Di * B = Z * Di := by
      rw [hfac, ← mul_assoc, ← mul_assoc, hstar_mul_eq, one_mul]
    rw [hsym, ← hTcomp hDi g]
    exact hf _ ⟨TauCeti.toeplitz Di g, rfl⟩
  have hmap_bwd : ∀ f ∈ TauCeti.innerModelSpace B,
      TauCeti.toeplitz D f ∈ TauCeti.innerModelSpace Z := by
    intro f hf
    rw [TauCeti.innerModelSpace_def, Submodule.mem_orthogonal] at hf ⊢
    rintro _ ⟨g, rfl⟩
    change ⟪TauCeti.toeplitz Z g, TauCeti.toeplitz D f⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, TauCeti.adjoint_toeplitz, hTcomp hZ g]
    have hsym : star D * Z = B * D := by
      rw [hfac, mul_assoc (star D * Z), hDiD, mul_one]
    rw [hsym, ← hTcomp hD g]
    exact hf _ ⟨TauCeti.toeplitz D g, rfl⟩
  exact
    { toFun := fun x ↦ ⟨TauCeti.toeplitz Di x.1, hmap_fwd x.1 x.2⟩
      invFun := fun y ↦ ⟨TauCeti.toeplitz D y.1, hmap_bwd y.1 y.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (TauCeti.toeplitz Di) x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (TauCeti.toeplitz Di) c x.1)
      left_inv := fun x ↦ Subtype.ext (by dsimp only; rw [hTcomp hDi, hDDi, hT1])
      right_inv := fun y ↦ Subtype.ext (by dsimp only; rw [hTcomp hD, hDiD, hT1]) }

/-- Every finite-Blaschke model space $K_{B_\sigma}$ with $\sigma : \mathrm{Fin}\, q \to
\mathbb{D}$ (repetitions allowed) has complex dimension $q$. -/
@[simp]
theorem finrank_innerModelSpace_blaschke {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    Module.finrank ℂ (TauCeti.innerModelSpace (TauCeti.blaschkeBoundaryMultiplier σ hσ)) = q := by
  rw [← (innerModelSpaceBlaschkeEquiv σ hσ).finrank_eq, finrank_innerModelSpace_fourierLp_natCast]

end BlaschkeModelDimension

/-! ### Section 3: Inner Divisors and Greatest Common Inner Divisors -/

section InnerDivisorsAndGCD

/-- If an inner multiplier $\alpha$ has a zero at $a \in \mathbb{D}$, then the single Blaschke
factor $b_a$ divides $\alpha$ in the semigroup of inner multipliers. -/
theorem exists_innerDivisor_of_diskFunction_eq_zero
    {α : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hα : TauCeti.IsInnerMultiplier α)
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hz : (TauCeti.toeplitz α (TauCeti.hardyBasis 0)).diskFunction a = 0) :
    ∃ β : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      TauCeti.IsInnerMultiplier β ∧ α = blaschkeFactorLp a ha * β := by
  let b := blaschkeFactorLp a ha
  have hb_inner : TauCeti.IsInnerMultiplier b := isInnerMultiplier_blaschkeFactorLp a ha
  let β := star b * α
  have hmul : b * β = α := by
    dsimp only [β]; rw [← mul_assoc, mul_star_self_of_isInnerMultiplier hb_inner, one_mul]
  have hnorm : ∀ᵐ t : UnitAddCircle ∂μT, ‖β t‖ = 1 := by
    filter_upwards [Lp.coeFn_mul (star b) α, Lp.coeFn_star b, hb_inner.ae_norm_eq_one,
      hα.ae_norm_eq_one] with t hm hs hb1 hα1
    rw [hm, Pi.mul_apply, hs, Pi.star_apply, norm_mul, norm_star, hb1, hα1, one_mul]
  obtain ⟨h, hh, _⟩ := TauCeti.exists_unique_hardyShift_sub_smul_eq_of_diskFunction_eq_zero
    (TauCeti.toeplitz α (TauCeti.hardyBasis 0)) ha hz
  let d := (1 : Lp ℂ ∞ μT) - star a • fourierLp (T := 1) ∞ 1
  have hd_H : d ∈ TauCeti.hardyMultiplierAlgebra :=
    sub_mem (one_mem _) (Subalgebra.smul_mem _
      ((TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr (by omega)) _)
  have hdb : d * b = fourierLp (T := 1) ∞ 1 - algebraMap ℂ (Lp ℂ ∞ μT) a := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_mul d b,
      Lp.coeFn_sub (1 : Lp ℂ ∞ μT) (star a • fourierLp (T := 1) ∞ 1),
      Lp.coeFn_one (E := ℂ) (μ := μT), Lp.coeFn_smul (star a) (fourierLp (T := 1) ∞ 1),
      ae_fourierLp_eq_toC_zpow 1, ae_blaschkeFactorLp a ha,
      Lp.coeFn_sub (fourierLp (T := 1) ∞ 1) (algebraMap ℂ (Lp ℂ ∞ μT) a),
      Lp.coeFn_algebraMap (R := ℂ) (μ := μT) a] with t h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, Pi.mul_apply, h2, Pi.sub_apply, h3, Pi.one_apply, h4, Pi.smul_apply, smul_eq_mul,
      h5, zpow_one, h6, h7, Pi.sub_apply, h5, zpow_one, h8, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact mul_div_cancel₀ _ (one_sub_star_mul_ne_zero ha (toC_mem_closedBall t))
  have hβ_e0 : β • (TauCeti.hardyBasis 0 : Lp ℂ 2 μT) = d • (h : Lp ℂ 2 μT) := by
    have hhh : (fourierLp (T := 1) ∞ 1 + (-a) • (1 : Lp ℂ ∞ μT)) • (h : Lp ℂ 2 μT) =
        α • (TauCeti.hardyBasis 0 : Lp ℂ 2 μT) := by
      have hcoe := congrArg (Subtype.val : TauCeti.HardySpace → Lp ℂ 2 μT) hh
      rw [Submodule.coe_sub, Submodule.coe_smul, TauCeti.hardyShift_def,
        TauCeti.coe_toeplitz_fourierLp_one_apply,
        TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hα.mem_hardyMultiplierAlgebra,
        Lp.multiplicationOperator_apply] at hcoe
      rw [← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_add,
        Lp.multiplicationOperator_smul, add_apply, smul_apply,
        Lp.multiplicationOperator_apply, show (1 : Lp ℂ ∞ μT) = algebraMap ℂ _ 1 from
          (map_one _).symm, Lp.multiplicationOperator_algebraMap, one_smul,
        ContinuousLinearMap.id_apply, neg_smul, ← sub_eq_add_neg]
      exact hcoe
    have hdb' : d * b = fourierLp (T := 1) ∞ 1 + (-a) • (1 : Lp ℂ ∞ μT) := by
      rw [hdb, sub_eq_add_neg, neg_smul, ← Algebra.algebraMap_eq_smul_one]
    have hmul_star : star b • ((d * b) • (h : Lp ℂ 2 μT)) =
        star b • (α • (TauCeti.hardyBasis 0 : Lp ℂ 2 μT)) := by rw [hdb', hhh]
    simp only [← Lp.multiplicationOperator_apply, ← ContinuousLinearMap.comp_apply,
      Lp.multiplicationOperator_comp_multiplicationOperator] at hmul_star
    have hleft : star b * (d * b) = d := by
      rw [mul_comm d b, ← mul_assoc, star_mul_self_of_isInnerMultiplier hb_inner, one_mul]
    rw [hleft] at hmul_star
    simpa only [Lp.multiplicationOperator_apply] using hmul_star.symm
  have hβ_H : β ∈ TauCeti.hardyMultiplierAlgebra := by
    rw [TauCeti.mem_hardyMultiplierAlgebra_iff]
    intro n hn
    have hmem : β • (TauCeti.hardyBasis 0 : Lp ℂ 2 μT) ∈ TauCeti.hardySubmodule := by
      rw [hβ_e0, ← Lp.multiplicationOperator_apply]
      exact mulOp_mem_hardySubmodule hd_H h.property
    have h0 := (TauCeti.mem_hardySubmodule_iff _).mp hmem n hn
    simpa only [TauCeti.coe_hardyBasis, Nat.cast_zero, TauCeti.fourierCoeff_smul_fourierBasis,
      sub_zero] using h0
  exact ⟨β, TauCeti.isInnerMultiplier_iff.mpr ⟨hβ_H, hnorm⟩, hmul.symm⟩

private lemma blaschkeBoundaryMultiplier_zero
    (σ : Fin 0 → ℂ) (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) :
    TauCeti.blaschkeBoundaryMultiplier σ hσ = 1 := by
  apply Lp.ext
  filter_upwards [TauCeti.ae_blaschkeBoundaryMultiplier σ hσ,
    Lp.coeFn_one (E := ℂ) (μ := μT)] with t h1 h2
  rw [h1, h2, Pi.one_apply, Complex.finiteBlaschkeProd_apply]; simp

private lemma blaschkeBoundaryMultiplier_succAbove {q : ℕ} (σ : Fin (q + 1) → ℂ)
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) (j : Fin (q + 1)) :
    TauCeti.blaschkeBoundaryMultiplier σ hσ =
      blaschkeFactorLp (σ j) (hσ j) *
        TauCeti.blaschkeBoundaryMultiplier (fun i : Fin q ↦ σ (j.succAbove i))
          (fun i ↦ hσ (j.succAbove i)) := by
  apply Lp.ext
  filter_upwards [TauCeti.ae_blaschkeBoundaryMultiplier σ hσ,
    Lp.coeFn_mul (blaschkeFactorLp (σ j) (hσ j))
      (TauCeti.blaschkeBoundaryMultiplier (fun i : Fin q ↦ σ (j.succAbove i))
        (fun i ↦ hσ (j.succAbove i))),
    ae_blaschkeFactorLp (σ j) (hσ j),
    TauCeti.ae_blaschkeBoundaryMultiplier (fun i : Fin q ↦ σ (j.succAbove i))
      (fun i ↦ hσ (j.succAbove i))] with t hB hmul hb hBs
  rw [hB, hmul, Pi.mul_apply, hb, hBs, Complex.finiteBlaschkeProd_apply,
    Complex.finiteBlaschkeProd_apply, Fin.prod_univ_succAbove _ j, Complex.blaschkeFactor_def,
    ← Complex.star_def]

private lemma blaschkeBoundaryMultiplier_succ {q : ℕ} (σ : Fin (q + 1) → ℂ)
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) :
    TauCeti.blaschkeBoundaryMultiplier σ hσ =
      blaschkeFactorLp (σ 0) (hσ 0) *
        TauCeti.blaschkeBoundaryMultiplier (fun i : Fin q ↦ σ i.succ) (fun i ↦ hσ i.succ) :=
  blaschkeBoundaryMultiplier_succAbove σ hσ 0

private lemma blaschkeBoundaryMultiplier_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (σ : Fin n → ℂ)
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1) :
    TauCeti.blaschkeBoundaryMultiplier (σ ∘ e) (fun i ↦ hσ (e i)) =
      TauCeti.blaschkeBoundaryMultiplier σ hσ := by
  apply Lp.ext
  filter_upwards [TauCeti.ae_blaschkeBoundaryMultiplier (σ ∘ e) (fun i ↦ hσ (e i)),
    TauCeti.ae_blaschkeBoundaryMultiplier σ hσ] with t h1 h2
  rw [h1, h2, Complex.finiteBlaschkeProd_apply, Complex.finiteBlaschkeProd_apply]
  exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

private lemma isInnerMultiplier_eq_circle_smul_one_of_dvd_one {δ : Lp ℂ ∞ μT}
    (hδ : TauCeti.IsInnerMultiplier δ)
    (hdvd : ∃ η, TauCeti.IsInnerMultiplier η ∧ (1 : Lp ℂ ∞ μT) = δ * η) :
    ∃ c : Circle, δ = (c : ℂ) • (1 : Lp ℂ ∞ μT) := by
  rcases hdvd with ⟨η, hη, h1⟩
  let x := TauCeti.toeplitz δ (TauCeti.hardyBasis 0)
  let y := TauCeti.toeplitz η (TauCeti.hardyBasis 0)
  have hprod0 : x.diskFunction 0 * y.diskFunction 0 = 1 := by
    rw [← diskFunction_toeplitz_mul_hardyBasis_zero hδ.mem_hardyMultiplierAlgebra
      hη.mem_hardyMultiplierAlgebra (by simp), ← h1,
      show (1 : Lp ℂ ∞ μT) = algebraMap ℂ _ 1 from (map_one _).symm,
      TauCeti.toeplitz_algebraMap, one_smul, ContinuousLinearMap.id_apply,
      TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero]
  have hleδ : ‖x.diskFunction 0‖ ≤ 1 := by
    simpa [hδ.norm_eq_one] using TauCeti.norm_diskFunction_toeplitz_hardyBasis_zero_le
      hδ.mem_hardyMultiplierAlgebra (w := 0) (by simp)
  have hleη : ‖y.diskFunction 0‖ ≤ 1 := by
    simpa [hη.norm_eq_one] using TauCeti.norm_diskFunction_toeplitz_hardyBasis_zero_le
      hη.mem_hardyMultiplierAlgebra (w := 0) (by simp)
  have hnorm0 : ‖x.diskFunction 0‖ = 1 := by
    have h1n : ‖x.diskFunction 0‖ * ‖y.diskFunction 0‖ = 1 := by
      rw [← norm_mul, hprod0, norm_one]
    nlinarith [norm_nonneg (x.diskFunction 0), norm_nonneg (y.diskFunction 0)]
  let c : Circle := ⟨x.diskFunction 0, mem_sphere_zero_iff_norm.mpr hnorm0⟩
  have hinner0 : ⟪TauCeti.hardyBasis 0, x⟫_ℂ = (c : ℂ) := by
    rw [← HilbertBasis.repr_apply_apply, TauCeti.hardyBasis_repr, Nat.cast_zero,
      ← TauCeti.HardySpace.diskFunction_apply_zero]
  have hx_norm : ‖x‖ = 1 := by
    rw [TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hδ, TauCeti.hardyBasis.orthonormal.1 0]
  have hadj0 : ContinuousLinearMap.adjoint TauCeti.hardyShift x = 0 := by
    have hsq := TauCeti.norm_sq_eq_norm_inner_hardyBasis_zero_sq_add_norm_adjoint_hardyShift_sq x
    rw [hx_norm, hinner0, Circle.norm_coe] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hx_eq : x = (c : ℂ) • TauCeti.hardyBasis 0 := by
    have hdec := TauCeti.eq_inner_hardyBasis_zero_add_hardyShift_adjoint x
    rw [hinner0, hadj0, TauCeti.hardyShift.map_zero, add_zero] at hdec
    exact hdec
  refine ⟨c, TauCeti.eq_of_eqOn_diskFunction_toeplitz hδ.mem_hardyMultiplierAlgebra
    (Subalgebra.smul_mem _ (one_mem _) (c : ℂ)) fun w _ ↦ ?_⟩
  rw [show TauCeti.toeplitz δ (TauCeti.hardyBasis 0) = x from rfl, hx_eq,
    TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero,
    mul_one, show ((c : ℂ) • (1 : Lp ℂ ∞ μT)) = algebraMap ℂ _ (c : ℂ) from
      (Algebra.algebraMap_eq_smul_one _).symm,
    TauCeti.toeplitz_algebraMap, smul_apply, ContinuousLinearMap.id_apply,
    TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero,
    mul_one]

/-- **Classification of inner divisors of finite Blaschke products.** Every inner divisor of a
finite Blaschke boundary multiplier $B_\sigma$ ($\sigma : \mathrm{Fin}\, q \to \mathbb{D}$) in
$H^\infty(\mathbb{T})$ is a unimodular scalar multiple of a finite Blaschke boundary multiplier of
degree $k \le q$. -/
theorem isFiniteBlaschke_of_inner_dvd {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1)
    {δ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hδ : TauCeti.IsInnerMultiplier δ)
    (hdvd : ∃ η ∈ TauCeti.hardyMultiplierAlgebra,
      TauCeti.blaschkeBoundaryMultiplier σ hσ = δ * η) :
    ∃ (k : ℕ) (τ : Fin k → ℂ) (hτ : ∀ i, τ i ∈ Metric.ball (0 : ℂ) 1) (c : Circle),
      k ≤ q ∧ δ = (c : ℂ) • TauCeti.blaschkeBoundaryMultiplier τ hτ := by
  induction q generalizing δ with
  | zero =>
    rcases hdvd with ⟨η, hη_H, hB⟩
    have hη : TauCeti.IsInnerMultiplier η := isInnerMultiplier_of_isInnerMultiplier_eq_mul
      (TauCeti.isInnerMultiplier_blaschkeBoundaryMultiplier σ hσ) hδ hη_H hB
    rw [blaschkeBoundaryMultiplier_zero σ hσ] at hB
    obtain ⟨c, hc⟩ := isInnerMultiplier_eq_circle_smul_one_of_dvd_one hδ ⟨η, hη, hB⟩
    exact ⟨0, Fin.elim0, fun i ↦ i.elim0, c, le_rfl,
      by rw [blaschkeBoundaryMultiplier_zero, hc]⟩
  | succ q ih =>
    rcases hdvd with ⟨η, hη_H, hB⟩
    have hη : TauCeti.IsInnerMultiplier η := isInnerMultiplier_of_isInnerMultiplier_eq_mul
      (TauCeti.isInnerMultiplier_blaschkeBoundaryMultiplier σ hσ) hδ hη_H hB
    have hσ0_norm : ‖σ 0‖ < 1 := mem_ball_zero_iff.mp (hσ 0)
    have hzero : (TauCeti.toeplitz δ (TauCeti.hardyBasis 0)).diskFunction (σ 0) *
        (TauCeti.toeplitz η (TauCeti.hardyBasis 0)).diskFunction (σ 0) = 0 := by
      rw [← diskFunction_toeplitz_mul_hardyBasis_zero hδ.mem_hardyMultiplierAlgebra
        hη.mem_hardyMultiplierAlgebra hσ0_norm, ← hB,
        TauCeti.diskFunction_toeplitz_blaschkeBoundaryMultiplier σ hσ _ hσ0_norm,
        Complex.finiteBlaschkeProd_apply, Fin.prod_univ_succ, Complex.blaschkeFactor_self,
        zero_mul, zero_mul]
    have hB_succ := blaschkeBoundaryMultiplier_succ σ hσ
    rcases mul_eq_zero.mp hzero with hδ0 | hη0
    · obtain ⟨δ', hδ', hδ_eq⟩ := exists_innerDivisor_of_diskFunction_eq_zero hδ (hσ 0) hδ0
      have hB' : TauCeti.blaschkeBoundaryMultiplier (fun i : Fin q ↦ σ i.succ)
          (fun i ↦ hσ i.succ) = δ' * η := by
        apply mul_left_cancel_of_isInnerMultiplier (isInnerMultiplier_blaschkeFactorLp (σ 0) (hσ 0))
        rw [← hB_succ, hB, hδ_eq, mul_assoc]
      obtain ⟨k, τ, hτ, c, hk, hδ'_eq⟩ :=
        ih (fun i ↦ σ i.succ) (fun i ↦ hσ i.succ) hδ' ⟨η, hη.mem_hardyMultiplierAlgebra, hB'⟩
      let τ' : Fin (k + 1) → ℂ := Fin.cons (σ 0) τ
      have hτ' : ∀ i, τ' i ∈ ball (0 : ℂ) 1 := Fin.cases (hσ 0) hτ
      refine ⟨k + 1, τ', hτ', c, Nat.succ_le_succ hk, ?_⟩
      have hBτ' : TauCeti.blaschkeBoundaryMultiplier τ' hτ' =
          blaschkeFactorLp (σ 0) (hσ 0) * TauCeti.blaschkeBoundaryMultiplier τ hτ := by
        simpa [τ'] using blaschkeBoundaryMultiplier_succ τ' hτ'
      rw [hBτ', ← mul_smul_comm, ← hδ'_eq, hδ_eq]
    · obtain ⟨η', hη', hη_eq⟩ := exists_innerDivisor_of_diskFunction_eq_zero hη (hσ 0) hη0
      have hB' : TauCeti.blaschkeBoundaryMultiplier (fun i : Fin q ↦ σ i.succ)
          (fun i ↦ hσ i.succ) = δ * η' := by
        apply mul_left_cancel_of_isInnerMultiplier (isInnerMultiplier_blaschkeFactorLp (σ 0) (hσ 0))
        rw [← hB_succ, hB, hη_eq]; ring
      obtain ⟨k, τ, hτ, c, hk, hδ_eq⟩ :=
        ih (fun i ↦ σ i.succ) (fun i ↦ hσ i.succ) hδ ⟨η', hη'.mem_hardyMultiplierAlgebra, hB'⟩
      exact ⟨k, τ, hτ, c, Nat.le_succ_of_le hk, hδ_eq⟩

private lemma finiteBlaschke_dvd_left_of_coprime {m : ℕ} (ρ : Fin m → ℂ)
    (hρ : ∀ i, ρ i ∈ ball (0 : ℂ) 1) :
    ∀ {p k : ℕ} (τ₁ : Fin p → ℂ) (hτ₁ : ∀ i, τ₁ i ∈ ball (0 : ℂ) 1)
      (τ₂ : Fin k → ℂ) (hτ₂ : ∀ i, τ₂ i ∈ ball (0 : ℂ) 1)
      {ψ_q : Lp ℂ ∞ μT}, TauCeti.IsInnerMultiplier ψ_q →
      (∀ i : Fin k, (TauCeti.toeplitz ψ_q (TauCeti.hardyBasis 0)).diskFunction (τ₂ i) ≠ 0) →
      (∃ η₁, TauCeti.IsInnerMultiplier η₁ ∧
        TauCeti.blaschkeBoundaryMultiplier τ₁ hτ₁ * TauCeti.blaschkeBoundaryMultiplier τ₂ hτ₂ =
          TauCeti.blaschkeBoundaryMultiplier ρ hρ * η₁) →
      (∃ η₂, TauCeti.IsInnerMultiplier η₂ ∧
        TauCeti.blaschkeBoundaryMultiplier τ₁ hτ₁ * ψ_q =
          TauCeti.blaschkeBoundaryMultiplier ρ hρ * η₂) →
      ∃ η₃, TauCeti.IsInnerMultiplier η₃ ∧
        TauCeti.blaschkeBoundaryMultiplier τ₁ hτ₁ =
          TauCeti.blaschkeBoundaryMultiplier ρ hρ * η₃ := by
  induction m with
  | zero =>
    intro p k τ₁ hτ₁ _ _ _ _ _ _ _
    rw [blaschkeBoundaryMultiplier_zero ρ hρ]
    exact ⟨TauCeti.blaschkeBoundaryMultiplier τ₁ hτ₁,
      TauCeti.isInnerMultiplier_blaschkeBoundaryMultiplier τ₁ hτ₁, (one_mul _).symm⟩
  | succ m ih =>
    intro p k τ₁ hτ₁ τ₂ hτ₂ ψ_q hψ_q hcop h1 h2
    rcases h1 with ⟨η₁, hη₁, h1eq⟩
    rcases h2 with ⟨η₂, hη₂, h2eq⟩
    have hρ0_norm : ‖ρ 0‖ < 1 := mem_ball_zero_iff.mp (hρ 0)
    have hBρ0 : (TauCeti.toeplitz (TauCeti.blaschkeBoundaryMultiplier ρ hρ)
        (TauCeti.hardyBasis 0)).diskFunction (ρ 0) = 0 := by
      rw [TauCeti.diskFunction_toeplitz_blaschkeBoundaryMultiplier ρ hρ _ hρ0_norm,
        Complex.finiteBlaschkeProd_apply, Fin.prod_univ_succ, Complex.blaschkeFactor_self,
        zero_mul, zero_mul]
    have hval1 : Complex.finiteBlaschkeProd τ₁ (ρ 0) * Complex.finiteBlaschkeProd τ₂ (ρ 0) = 0 := by
      have hv := congrArg (fun a : Lp ℂ ∞ μT ↦
        (TauCeti.toeplitz a (TauCeti.hardyBasis 0)).diskFunction (ρ 0)) h1eq
      rw [diskFunction_toeplitz_mul_hardyBasis_zero
          (TauCeti.blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra τ₁ hτ₁)
          (TauCeti.blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra τ₂ hτ₂) hρ0_norm,
        diskFunction_toeplitz_mul_hardyBasis_zero
          (TauCeti.blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra ρ hρ)
          hη₁.mem_hardyMultiplierAlgebra hρ0_norm, hBρ0, zero_mul,
        TauCeti.diskFunction_toeplitz_blaschkeBoundaryMultiplier τ₁ hτ₁ _ hρ0_norm,
        TauCeti.diskFunction_toeplitz_blaschkeBoundaryMultiplier τ₂ hτ₂ _ hρ0_norm,
        TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, mul_one, mul_one] at hv
      exact hv
    have hval2 : Complex.finiteBlaschkeProd τ₁ (ρ 0) *
        (TauCeti.toeplitz ψ_q (TauCeti.hardyBasis 0)).diskFunction (ρ 0) = 0 := by
      have hv := congrArg (fun a : Lp ℂ ∞ μT ↦
        (TauCeti.toeplitz a (TauCeti.hardyBasis 0)).diskFunction (ρ 0)) h2eq
      rw [diskFunction_toeplitz_mul_hardyBasis_zero
          (TauCeti.blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra τ₁ hτ₁)
          hψ_q.mem_hardyMultiplierAlgebra hρ0_norm,
        diskFunction_toeplitz_mul_hardyBasis_zero
          (TauCeti.blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra ρ hρ)
          hη₂.mem_hardyMultiplierAlgebra hρ0_norm, hBρ0, zero_mul,
        TauCeti.diskFunction_toeplitz_blaschkeBoundaryMultiplier τ₁ hτ₁ _ hρ0_norm,
        TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, mul_one] at hv
      exact hv
    have hτ1_zero : Complex.finiteBlaschkeProd τ₁ (ρ 0) = 0 := by
      by_contra hne
      have hτ2_zero := (mul_eq_zero.mp hval1).resolve_left hne
      have hψ_zero := (mul_eq_zero.mp hval2).resolve_left hne
      rw [Complex.finiteBlaschkeProd_apply, Finset.prod_eq_zero_iff] at hτ2_zero
      rcases hτ2_zero with ⟨i, _, hi⟩
      rw [Complex.blaschkeFactor_def, div_eq_zero_iff] at hi
      have heq : ρ 0 = τ₂ i := sub_eq_zero.mp <| hi.resolve_right <|
        one_sub_star_mul_ne_zero (hτ₂ i) (ball_subset_closedBall (hρ 0))
      rw [heq] at hψ_zero; exact hcop i hψ_zero
    rw [Complex.finiteBlaschkeProd_apply, Finset.prod_eq_zero_iff] at hτ1_zero
    rcases hτ1_zero with ⟨j, _, hj⟩
    rw [Complex.blaschkeFactor_def, div_eq_zero_iff] at hj
    have hj_eq : τ₁ j = ρ 0 := (sub_eq_zero.mp <| hj.resolve_right <|
      one_sub_star_mul_ne_zero (hτ₁ j) (ball_subset_closedBall (hρ 0))).symm
    cases p with
    | zero => exact j.elim0
    | succ p' =>
      have hBρ_s := blaschkeBoundaryMultiplier_succ ρ hρ
      have hBτ1_s := blaschkeBoundaryMultiplier_succAbove τ₁ hτ₁ j
      have hbf_eq : blaschkeFactorLp (τ₁ j) (hτ₁ j) = blaschkeFactorLp (ρ 0) (hρ 0) := by congr 1
      rw [hbf_eq] at hBτ1_s
      have h1' : TauCeti.blaschkeBoundaryMultiplier (fun i : Fin p' ↦ τ₁ (j.succAbove i))
          (fun i ↦ hτ₁ (j.succAbove i)) * TauCeti.blaschkeBoundaryMultiplier τ₂ hτ₂ =
          TauCeti.blaschkeBoundaryMultiplier (fun i : Fin m ↦ ρ i.succ)
            (fun i ↦ hρ i.succ) * η₁ := by
        apply mul_left_cancel_of_isInnerMultiplier (isInnerMultiplier_blaschkeFactorLp (ρ 0) (hρ 0))
        rw [← mul_assoc, ← hBτ1_s, h1eq, hBρ_s, mul_assoc]
      have h2' : TauCeti.blaschkeBoundaryMultiplier (fun i : Fin p' ↦ τ₁ (j.succAbove i))
          (fun i ↦ hτ₁ (j.succAbove i)) * ψ_q =
          TauCeti.blaschkeBoundaryMultiplier (fun i : Fin m ↦ ρ i.succ)
            (fun i ↦ hρ i.succ) * η₂ := by
        apply mul_left_cancel_of_isInnerMultiplier (isInnerMultiplier_blaschkeFactorLp (ρ 0) (hρ 0))
        rw [← mul_assoc, ← hBτ1_s, h2eq, hBρ_s, mul_assoc]
      obtain ⟨η₃, hη₃, h3eq⟩ := ih (fun i ↦ ρ i.succ) (fun i ↦ hρ i.succ)
        (fun i ↦ τ₁ (j.succAbove i)) (fun i ↦ hτ₁ (j.succAbove i)) τ₂ hτ₂ hψ_q hcop
        ⟨η₁, hη₁, h1'⟩ ⟨η₂, hη₂, h2'⟩
      exact ⟨η₃, hη₃, by rw [hBτ1_s, hBρ_s, h3eq, mul_assoc]⟩

private lemma exists_finiteBlaschkeInnerGCD_aux {n : ℕ} (σ : Fin n → ℂ)
    (hσ : ∀ i, σ i ∈ ball (0 : ℂ) 1)
    {ψ : Lp ℂ ∞ μT} (hψ : TauCeti.IsInnerMultiplier ψ) :
    ∃ (k : ℕ) (_hk : k ≤ n)
      (τ_gcd : Fin (n - k) → ℂ) (hτ_gcd : ∀ i, τ_gcd i ∈ ball (0 : ℂ) 1)
      (τ_quot : Fin k → ℂ) (hτ_quot : ∀ i, τ_quot i ∈ ball (0 : ℂ) 1)
      (ψ_quot : Lp ℂ ∞ μT),
      TauCeti.IsInnerMultiplier ψ_quot ∧
      TauCeti.blaschkeBoundaryMultiplier σ hσ =
        TauCeti.blaschkeBoundaryMultiplier τ_gcd hτ_gcd *
          TauCeti.blaschkeBoundaryMultiplier τ_quot hτ_quot ∧
      ψ = TauCeti.blaschkeBoundaryMultiplier τ_gcd hτ_gcd * ψ_quot ∧
      (∀ i : Fin k,
        (TauCeti.toeplitz ψ_quot (TauCeti.hardyBasis 0)).diskFunction (τ_quot i) ≠ 0) := by
  induction n generalizing ψ with
  | zero =>
    refine ⟨0, le_rfl, Fin.elim0, fun i ↦ i.elim0, Fin.elim0, fun i ↦ i.elim0, ψ, hψ, ?_, ?_,
      fun i ↦ i.elim0⟩
    · rw [blaschkeBoundaryMultiplier_zero, blaschkeBoundaryMultiplier_zero, one_mul]
    · rw [blaschkeBoundaryMultiplier_zero, one_mul]
  | succ n ih =>
    have hBσ := blaschkeBoundaryMultiplier_succ σ hσ
    by_cases hz : (TauCeti.toeplitz ψ (TauCeti.hardyBasis 0)).diskFunction (σ 0) = 0
    · obtain ⟨ψ', hψ', hψ_eq⟩ := exists_innerDivisor_of_diskFunction_eq_zero hψ (hσ 0) hz
      obtain ⟨k, hk, τ_gcd', hτ_gcd', τ_quot, hτ_quot, ψ_quot, hψ_quot, hB', hψ', hcop⟩ :=
        ih (fun i ↦ σ i.succ) (fun i ↦ hσ i.succ) hψ'
      let e : Fin (n + 1 - k) ≃ Fin ((n - k) + 1) := finCongr (by omega)
      let τ_cons : Fin ((n - k) + 1) → ℂ := Fin.cons (σ 0) τ_gcd'
      have hτ_cons : ∀ i, τ_cons i ∈ ball (0 : ℂ) 1 := Fin.cases (hσ 0) hτ_gcd'
      have hBgcd : TauCeti.blaschkeBoundaryMultiplier (τ_cons ∘ e) (fun i ↦ hτ_cons (e i)) =
          blaschkeFactorLp (σ 0) (hσ 0) * TauCeti.blaschkeBoundaryMultiplier τ_gcd' hτ_gcd' := by
        rw [blaschkeBoundaryMultiplier_equiv e τ_cons hτ_cons]
        simpa [τ_cons] using blaschkeBoundaryMultiplier_succ τ_cons hτ_cons
      exact ⟨k, Nat.le_succ_of_le hk, τ_cons ∘ e, fun i ↦ hτ_cons (e i), τ_quot, hτ_quot, ψ_quot,
        hψ_quot, by rw [hBσ, hB', hBgcd, mul_assoc], by rw [hψ_eq, hψ', hBgcd, mul_assoc], hcop⟩
    · obtain ⟨k, hk, τ_gcd, hτ_gcd, τ_quot', hτ_quot', ψ_quot, hψ_quot, hB', hψ', hcop⟩ :=
        ih (fun i ↦ σ i.succ) (fun i ↦ hσ i.succ) hψ
      have hψ_q_nz : (TauCeti.toeplitz ψ_quot (TauCeti.hardyBasis 0)).diskFunction (σ 0) ≠ 0 := by
        intro h0
        apply hz
        rw [hψ', diskFunction_toeplitz_mul_hardyBasis_zero
            (TauCeti.blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra τ_gcd hτ_gcd)
            hψ_quot.mem_hardyMultiplierAlgebra (mem_ball_zero_iff.mp (hσ 0)), h0, mul_zero]
      let τ_quot : Fin (k + 1) → ℂ := Fin.cons (σ 0) τ_quot'
      have hτ_quot : ∀ i, τ_quot i ∈ ball (0 : ℂ) 1 := Fin.cases (hσ 0) hτ_quot'
      have hBquot : TauCeti.blaschkeBoundaryMultiplier τ_quot hτ_quot =
          blaschkeFactorLp (σ 0) (hσ 0) * TauCeti.blaschkeBoundaryMultiplier τ_quot' hτ_quot' := by
        simpa [τ_quot] using blaschkeBoundaryMultiplier_succ τ_quot hτ_quot
      let e : Fin (n + 1 - (k + 1)) ≃ Fin (n - k) := finCongr (Nat.succ_sub_succ_eq_sub n k)
      exact ⟨k + 1, Nat.succ_le_succ hk, τ_gcd ∘ e, fun i ↦ hτ_gcd (e i), τ_quot, hτ_quot, ψ_quot,
        hψ_quot, by rw [blaschkeBoundaryMultiplier_equiv e τ_gcd hτ_gcd, hBσ, hB', hBquot]; ring,
        by rw [blaschkeBoundaryMultiplier_equiv e τ_gcd hτ_gcd, hψ'], Fin.cases hψ_q_nz hcop⟩

/-- **Greatest common inner divisor of a finite Blaschke product and an arbitrary inner
multiplier.** For any finite Blaschke tuple $\sigma : \mathrm{Fin}\, n \to \mathbb{D}$ and any
inner multiplier $\alpha$, there exist $m \le n$, $\tau : \mathrm{Fin}\, m \to \mathbb{D}$, and
inner multipliers $\theta_1, \alpha_1$ such that $B_\sigma = B_\tau \theta_1$,
$\alpha = B_\tau \alpha_1$, $\theta_1$ and $\alpha_1$ share no common zeros in $\mathbb{D}$ (and
every common inner divisor of $\theta_1$ and $\alpha_1$ is a unimodular constant), and $B_\tau$
satisfies the universal inner-GCD property. -/
theorem exists_finiteBlaschkeInnerGCD {n : ℕ} (σ : Fin n → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1)
    {α : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hα : TauCeti.IsInnerMultiplier α) :
    ∃ (m : ℕ) (_hm : m ≤ n)
      (τ : Fin m → ℂ) (hτ : ∀ i, τ i ∈ Metric.ball (0 : ℂ) 1)
      (θ₁ α₁ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
      TauCeti.IsInnerMultiplier θ₁ ∧
      TauCeti.IsInnerMultiplier α₁ ∧
      TauCeti.blaschkeBoundaryMultiplier σ hσ =
        TauCeti.blaschkeBoundaryMultiplier τ hτ * θ₁ ∧
      α = TauCeti.blaschkeBoundaryMultiplier τ hτ * α₁ ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        ¬ ((TauCeti.toeplitz θ₁ (TauCeti.hardyBasis 0)).diskFunction w = 0 ∧
           (TauCeti.toeplitz α₁ (TauCeti.hardyBasis 0)).diskFunction w = 0)) ∧
      (∀ δ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)), TauCeti.IsInnerMultiplier δ →
        (((∃ η₁ ∈ TauCeti.hardyMultiplierAlgebra, θ₁ = δ * η₁) ∧
          (∃ η₂ ∈ TauCeti.hardyMultiplierAlgebra, α₁ = δ * η₂)) →
          ∃ c : Circle, δ = (c : ℂ) • (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))) ∧
      (∀ δ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)), TauCeti.IsInnerMultiplier δ →
        (((∃ η₁ ∈ TauCeti.hardyMultiplierAlgebra,
            TauCeti.blaschkeBoundaryMultiplier σ hσ = δ * η₁) ∧
          (∃ η₂ ∈ TauCeti.hardyMultiplierAlgebra, α = δ * η₂)) ↔
          ∃ η₃ ∈ TauCeti.hardyMultiplierAlgebra,
            TauCeti.blaschkeBoundaryMultiplier τ hτ = δ * η₃)) := by
  obtain ⟨k, hk, τ_gcd, hτ_gcd, τ_quot, hτ_quot, ψ_quot, hψ_quot, hB_eq, hα_eq, hcop⟩ :=
    exists_finiteBlaschkeInnerGCD_aux σ hσ hα
  let θ₁ := TauCeti.blaschkeBoundaryMultiplier τ_quot hτ_quot
  have hθ₁ : TauCeti.IsInnerMultiplier θ₁ :=
    TauCeti.isInnerMultiplier_blaschkeBoundaryMultiplier τ_quot hτ_quot
  have hno_zero : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ¬ ((TauCeti.toeplitz θ₁ (TauCeti.hardyBasis 0)).diskFunction w = 0 ∧
         (TauCeti.toeplitz ψ_quot (TauCeti.hardyBasis 0)).diskFunction w = 0) := by
    rintro w hw ⟨hwθ, hwψ⟩
    have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    rw [TauCeti.diskFunction_toeplitz_blaschkeBoundaryMultiplier τ_quot hτ_quot _ hw_norm,
      TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, mul_one,
      Complex.finiteBlaschkeProd_apply, Finset.prod_eq_zero_iff] at hwθ
    rcases hwθ with ⟨i, _, hi⟩
    rw [Complex.blaschkeFactor_def, div_eq_zero_iff] at hi
    have heq : w = τ_quot i := sub_eq_zero.mp <| hi.resolve_right <|
      one_sub_star_mul_ne_zero (hτ_quot i) (ball_subset_closedBall hw)
    rw [heq] at hwψ
    exact hcop i hwψ
  refine ⟨n - k, Nat.sub_le n k, τ_gcd, hτ_gcd, θ₁, ψ_quot, hθ₁, hψ_quot, hB_eq, hα_eq,
    hno_zero, ?_, ?_⟩
  · rintro δ hδ ⟨⟨η₁, hη₁_H, h1⟩, ⟨η₂, hη₂_H, h2⟩⟩
    obtain ⟨p, ρ, hρ, c, _, rfl⟩ := isFiniteBlaschke_of_inner_dvd τ_quot hτ_quot hδ ⟨η₁, hη₁_H, h1⟩
    cases p with
    | zero =>
      exact ⟨c, by rw [blaschkeBoundaryMultiplier_zero]⟩
    | succ p' =>
      exfalso
      have hη₁ : TauCeti.IsInnerMultiplier η₁ :=
        isInnerMultiplier_of_isInnerMultiplier_eq_mul hθ₁ hδ hη₁_H h1
      have hη₂ : TauCeti.IsInnerMultiplier η₂ :=
        isInnerMultiplier_of_isInnerMultiplier_eq_mul hψ_quot hδ hη₂_H h2
      have hρ0 : ρ 0 ∈ Metric.ball (0 : ℂ) 1 := hρ 0
      have hρ0_norm : ‖ρ 0‖ < 1 := mem_ball_zero_iff.mp hρ0
      have hBρ0 : (TauCeti.toeplitz (TauCeti.blaschkeBoundaryMultiplier ρ hρ)
          (TauCeti.hardyBasis 0)).diskFunction (ρ 0) = 0 := by
        rw [TauCeti.diskFunction_toeplitz_blaschkeBoundaryMultiplier ρ hρ _ hρ0_norm,
          Complex.finiteBlaschkeProd_apply, Fin.prod_univ_succ, Complex.blaschkeFactor_self,
          zero_mul, zero_mul]
      have hδ0 : (TauCeti.toeplitz ((c : ℂ) • TauCeti.blaschkeBoundaryMultiplier ρ hρ)
          (TauCeti.hardyBasis 0)).diskFunction (ρ 0) = 0 := by
        rw [map_smul, smul_apply, TauCeti.HardySpace.diskFunction_smul, hBρ0, mul_zero]
      have hθ0 : (TauCeti.toeplitz θ₁ (TauCeti.hardyBasis 0)).diskFunction (ρ 0) = 0 := by
        rw [h1, diskFunction_toeplitz_mul_hardyBasis_zero hδ.mem_hardyMultiplierAlgebra
          hη₁.mem_hardyMultiplierAlgebra hρ0_norm, hδ0, zero_mul]
      have hψ0 : (TauCeti.toeplitz ψ_quot (TauCeti.hardyBasis 0)).diskFunction (ρ 0) = 0 := by
        rw [h2, diskFunction_toeplitz_mul_hardyBasis_zero hδ.mem_hardyMultiplierAlgebra
          hη₂.mem_hardyMultiplierAlgebra hρ0_norm, hδ0, zero_mul]
      exact hno_zero (ρ 0) hρ0 ⟨hθ0, hψ0⟩
  · intro δ hδ
    constructor
    · rintro ⟨⟨η₁, hη₁_H, h1⟩, ⟨η₂, hη₂_H, h2⟩⟩
      have hη₁ : TauCeti.IsInnerMultiplier η₁ := isInnerMultiplier_of_isInnerMultiplier_eq_mul
        (TauCeti.isInnerMultiplier_blaschkeBoundaryMultiplier σ hσ) hδ hη₁_H h1
      have hη₂ : TauCeti.IsInnerMultiplier η₂ :=
        isInnerMultiplier_of_isInnerMultiplier_eq_mul hα hδ hη₂_H h2
      obtain ⟨m', ρ, hρ, c, _, rfl⟩ := isFiniteBlaschke_of_inner_dvd σ hσ hδ ⟨η₁, hη₁_H, h1⟩
      have h1' : TauCeti.blaschkeBoundaryMultiplier τ_gcd hτ_gcd *
          TauCeti.blaschkeBoundaryMultiplier τ_quot hτ_quot =
          TauCeti.blaschkeBoundaryMultiplier ρ hρ * ((c : ℂ) • η₁) := by
        rw [← hB_eq, h1, smul_mul_assoc, mul_smul_comm]
      have h2' : TauCeti.blaschkeBoundaryMultiplier τ_gcd hτ_gcd * ψ_quot =
          TauCeti.blaschkeBoundaryMultiplier ρ hρ * ((c : ℂ) • η₂) := by
        rw [← hα_eq, h2, smul_mul_assoc, mul_smul_comm]
      obtain ⟨η₃, hη₃, h3⟩ := finiteBlaschke_dvd_left_of_coprime ρ hρ τ_gcd hτ_gcd τ_quot hτ_quot
        hψ_quot hcop ⟨(c : ℂ) • η₁, hη₁.smul_circle c, h1'⟩
        ⟨(c : ℂ) • η₂, hη₂.smul_circle c, h2'⟩
      refine ⟨((c⁻¹ : Circle) : ℂ) • η₃, (hη₃.smul_circle c⁻¹).mem_hardyMultiplierAlgebra, ?_⟩
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, Circle.coe_inv_eq_conj, ← Complex.star_def,
        star_toC_eq_inv, mul_inv_cancel₀ (circle_coe_ne_zero c), one_smul, h3]
    · rintro ⟨η₃, hη₃_H, h3⟩
      exact ⟨⟨η₃ * θ₁, mul_mem hη₃_H hθ₁.mem_hardyMultiplierAlgebra,
          by rw [hB_eq, h3, mul_assoc]⟩,
        ⟨η₃ * ψ_quot, mul_mem hη₃_H hψ_quot.mem_hardyMultiplierAlgebra,
          by rw [hα_eq, h3, mul_assoc]⟩⟩

/-! ### Non-Degenerate Concrete Witness -/

/-- Concrete repeated-zero witness: the degree-$2$ finite Blaschke product with a double zero at
$1/2$ factors as `blaschkeFactorLp (1/2) * blaschkeFactorLp (1/2)` and has complex model-space
dimension $\dim_{\mathbb{C}} K_{B_\sigma} = 2$. -/
theorem finrank_innerModelSpace_blaschke_two_witness :
    ∃ (σ : Fin 2 → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1),
      σ 0 = (1 / 2 : ℂ) ∧ σ 1 = (1 / 2 : ℂ) ∧
      (∃ ha : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1,
        TauCeti.blaschkeBoundaryMultiplier σ hσ =
          blaschkeFactorLp (1 / 2 : ℂ) ha * blaschkeFactorLp (1 / 2 : ℂ) ha) ∧
      Module.finrank ℂ (TauCeti.innerModelSpace (TauCeti.blaschkeBoundaryMultiplier σ hσ)) = 2 := by
  let σ : Fin 2 → ℂ := fun _ ↦ (1 / 2 : ℂ)
  have ha : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hσ : ∀ i : Fin 2, σ i ∈ ball (0 : ℂ) 1 := fun _ ↦ ha
  refine ⟨σ, hσ, rfl, rfl, ⟨ha, ?_⟩, finrank_innerModelSpace_blaschke σ hσ⟩
  rw [blaschkeBoundaryMultiplier_succ σ hσ]
  congr 1
  apply Lp.ext
  filter_upwards [TauCeti.ae_blaschkeBoundaryMultiplier (fun i : Fin 1 ↦ σ i.succ)
    (fun i ↦ hσ i.succ), ae_blaschkeFactorLp (1 / 2 : ℂ) ha] with t h1 h2
  rw [h1, h2, Complex.finiteBlaschkeProd_apply]
  simp [σ, Complex.blaschkeFactor_def, map_ofNat]

end InnerDivisorsAndGCD

end HardySpace
