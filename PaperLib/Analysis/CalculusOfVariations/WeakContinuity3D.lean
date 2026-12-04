/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.NullLagrangian3D

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Minor Integrability and Interior Distributional Identities in 3D

This module establishes $L^p$, $L^{p/2}$, and $L^{p/3}$ membership, uniform `eLpNorm` bounds,
and integrability on bounded open sets for the entries, cofactor entries, and Jacobian determinant
of the weak deformation gradient of three-dimensional vector Sobolev maps
$y \in W^{1,p}(\Omega, \mathbb{R}^3)$, together with the distributional boundary curl and
cofactor flux functionals (`distBoundaryCurl`, `distBoundaryCofactor`) and the interior
distributional curl-free, cofactor divergence, and determinant divergence identities on bounded
Lipschitz domains $\Omega \subset E_3$ for $p > 3$.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Gradient InnerProductSpace
  Matrix Matrix.Norms.Frobenius NNReal Topology

namespace CalculusOfVariations

namespace W1pVec3

/-! ### Section 1: $L^p / L^{p/2} / L^{p/3}$ Membership and Bounds of Minors -/

section MinorBounds

variable {Ω : Opens E3} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

private def innerBasisCLM (j : Fin 3) : E3 →L[ℝ] ℝ :=
  innerSL ℝ (e3Basis j)

private lemma innerBasisCLM_apply (j : Fin 3) (v : E3) :
    innerBasisCLM j v = ⟪v, e3Basis j⟫_ℝ := by
  rw [innerBasisCLM, innerSL_apply_apply, real_inner_comm]

private lemma holderTriple_half (q : ℝ≥0∞) :
    ENNReal.HolderTriple q q (q / 2) :=
  ⟨by
    rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)), div_eq_mul_inv, two_mul]⟩

private lemma holderTriple_third (q : ℝ≥0∞) :
    ENNReal.HolderTriple q (q / 2) (q / 3) :=
  ⟨by
    rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      div_eq_mul_inv, div_eq_mul_inv]
    calc q⁻¹ + 2 * q⁻¹ = (1 + 2 : ℝ≥0∞) * q⁻¹ := by rw [add_mul, one_mul]
      _ = 3 * q⁻¹ := by norm_num⟩

private lemma one_lt_div_two_of_three_lt {q : ℝ≥0} (hq : 3 < q) : (1 : ℝ≥0∞) < (q : ℝ≥0∞) / 2 := by
  have h2q : (2 : ℝ≥0∞) < (q : ℝ≥0∞) := by
    exact_mod_cast (lt_trans (by norm_num : (2 : ℝ≥0) < 3) hq)
  exact (ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)).mpr
    (by simpa using h2q)

private lemma one_lt_div_three_of_three_lt {q : ℝ≥0} (hq : 3 < q) :
    (1 : ℝ≥0∞) < (q : ℝ≥0∞) / 3 := by
  have h3q : (3 : ℝ≥0∞) < (q : ℝ≥0∞) := by exact_mod_cast hq
  exact (ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)).mpr
    (by simpa using h3q)

private lemma memLp_finset_sum_fun {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) q μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) q μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x
        rw [Finset.sum_insert ha]
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma eLpNorm_mul_le_of_holderTriple {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (q₁ q₂ r : ℝ≥0∞) (hht : ENNReal.HolderTriple q₁ q₂ r) (hr : 0 < r) (f g : α → ℝ) :
    eLpNorm (fun x ↦ f x * g x) r μ ≤ eLpNorm f q₁ μ * eLpNorm g q₂ μ := by
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (μ := μ) (p := q₁) (q := q₂) (r := r)
    (fun a b : ℝ ↦ a * b) 1 continuous_mul
    (Filter.Eventually.of_forall fun x ↦ by simp [norm_mul]) hr (f := f) (g := g)
  simpa only [NNReal.coe_one, ENNReal.coe_one, one_mul] using h

private lemma eLpNorm_finset_sum_le {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} (hq : 1 ≤ q) (s : Finset ι) {f : ι → α → ℝ} :
    eLpNorm (fun x ↦ ∑ i ∈ s, f i x) q μ ≤ ∑ i ∈ s, eLpNorm (f i) q μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
        ext x
        simp [Finset.sum_insert ha]
      rw [hsum, Finset.sum_insert ha]
      exact (eLpNorm_add_le (f := f a) (g := fun x ↦ ∑ i ∈ s, f i x) hq).trans
        (add_le_add le_rfl ih)

/-- Each entry `(deformationGradMat y · i j)` of the weak deformation gradient belongs to
`L^p(Ω)`. -/
theorem memLp_deformationGradMat_apply (y : W1pVec3 Ω p) (i j : Fin 3) :
    MemLp (fun x ↦ deformationGradMat y x i j) (p : ℝ≥0∞)
      (volume.restrict (Ω : Set E3)) := by
  have h := (innerBasisCLM j).comp_memLp' (Lp.memLp (W1p.gradient (y i)))
  simpa only [Function.comp_def, innerBasisCLM_apply, deformationGradMat_apply] using h

/-- The $L^p(\Omega)$ `eLpNorm` of `(deformationGradMat y · i j)` is bounded by
`‖W1p.gradient (y i)‖ₑ`. -/
theorem eLpNorm_deformationGradMat_apply_le (y : W1pVec3 Ω p) (i j : Fin 3) :
    eLpNorm (fun x ↦ deformationGradMat y x i j) (p : ℝ≥0∞)
      (volume.restrict (Ω : Set E3)) ≤ ‖W1p.gradient (y i)‖ₑ := by
  have hle : ∀ x : E3, ‖deformationGradMat y x i j‖ ≤ ‖W1p.gradient (y i) x‖ := fun x ↦ by
    rw [deformationGradMat_apply, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (W1p.gradient (y i) x) (e3Basis j)).trans_eq
      (by rw [e3Basis.norm_eq_one j, mul_one])
  calc eLpNorm (fun x ↦ deformationGradMat y x i j) (p : ℝ≥0∞) (volume.restrict (Ω : Set E3))
      ≤ eLpNorm (fun x ↦ ‖W1p.gradient (y i) x‖) (p : ℝ≥0∞) (volume.restrict (Ω : Set E3)) :=
        eLpNorm_mono_real (memLp_deformationGradMat_apply y i j).aestronglyMeasurable hle
    _ = ‖W1p.gradient (y i)‖ₑ := by
        rw [eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.eNorm_def]

/-- On a bounded open set `Ω ⊆ E3`, each entry `(deformationGradMat y · i j)` is integrable on
`Ω`. -/
theorem integrableOn_deformationGradMat_apply (hb : IsBounded (Ω : Set E3))
    (y : W1pVec3 Ω p) (i j : Fin 3) :
    IntegrableOn (fun x ↦ deformationGradMat y x i j) (Ω : Set E3) volume := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E3)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact (memLp_deformationGradMat_apply y i j).integrable Fact.out

/-- Each entry `(Matrix.cofactor3 (deformationGradMat y ·) i j)` belongs to `L^{p/2}(Ω)`. -/
theorem memLp_cofactor3_deformationGradMat_apply (y : W1pVec3 Ω p) (i j : Fin 3) :
    MemLp (fun x ↦ Matrix.cofactor3 (deformationGradMat y x) i j) ((p : ℝ≥0∞) / 2)
      (volume.restrict (Ω : Set E3)) := by
  have : ENNReal.HolderTriple (p : ℝ≥0∞) (p : ℝ≥0∞) ((p : ℝ≥0∞) / 2) :=
    holderTriple_half (p : ℝ≥0∞)
  have hfun : (fun x ↦ Matrix.cofactor3 (deformationGradMat y x) i j) =
      fun x ↦ (1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
        (Matrix.leviCivita3 i a b * Matrix.leviCivita3 j β γ) *
          (deformationGradMat y x a β * deformationGradMat y x b γ) := by
    ext x
    rw [Matrix.cofactor3_apply_eq_leviCivita3]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring
  rw [hfun]
  refine MemLp.const_mul ?_ (1 / 2 : ℝ)
  refine memLp_finset_sum_fun Finset.univ fun a _ ↦
    memLp_finset_sum_fun Finset.univ fun b _ ↦
      memLp_finset_sum_fun Finset.univ fun β _ ↦
        memLp_finset_sum_fun Finset.univ fun γ _ ↦ ?_
  exact ((memLp_deformationGradMat_apply y a β).mul
    (memLp_deformationGradMat_apply y b γ)).const_mul _

/-- Uniform $L^{p/2}(\Omega)$ `eLpNorm` bound on `Matrix.cofactor3 (deformationGradMat y ·) i j` in
terms of `⨆ k : Fin 3, ‖W1p.gradient (y k)‖ₑ` for `3 < p`. -/
theorem eLpNorm_cofactor3_deformationGradMat_apply_le (hp : 3 < p) (y : W1pVec3 Ω p)
    (i j : Fin 3) :
    eLpNorm (fun x ↦ Matrix.cofactor3 (deformationGradMat y x) i j) ((p : ℝ≥0∞) / 2)
      (volume.restrict (Ω : Set E3)) ≤
        81 * (⨆ k : Fin 3, ‖W1p.gradient (y k)‖ₑ) ^ 2 := by
  let μ := volume.restrict (Ω : Set E3)
  let M : ℝ≥0∞ := ⨆ k : Fin 3, ‖W1p.gradient (y k)‖ₑ
  have hq : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) / 2 := (one_lt_div_two_of_three_lt hp).le
  have hq0 : (0 : ℝ≥0∞) < (p : ℝ≥0∞) / 2 := zero_lt_one.trans_le hq
  have : ENNReal.HolderTriple (p : ℝ≥0∞) (p : ℝ≥0∞) ((p : ℝ≥0∞) / 2) :=
    holderTriple_half (p : ℝ≥0∞)
  let idx : Finset (Fin 3 × Fin 3 × Fin 3 × Fin 3) := Finset.univ
  have hle_pt : ∀ x : E3, ‖Matrix.cofactor3 (deformationGradMat y x) i j‖ ≤
      ∑ t ∈ idx, ‖deformationGradMat y x t.1 t.2.2.1 *
        deformationGradMat y x t.2.1 t.2.2.2‖ := fun x ↦ by
    rw [Matrix.cofactor3_apply_eq_leviCivita3, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hsum_abs : |∑ a : Fin 3, ∑ b : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
        Matrix.leviCivita3 i a b * Matrix.leviCivita3 j β γ *
          deformationGradMat y x a β * deformationGradMat y x b γ| ≤
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
          |deformationGradMat y x a β * deformationGradMat y x b γ| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_))))
      have hε : |Matrix.leviCivita3 i a b * Matrix.leviCivita3 j β γ| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Matrix.abs_leviCivita3_le_one i a b)).trans
          (Matrix.abs_leviCivita3_le_one j β γ)
      calc |Matrix.leviCivita3 i a b * Matrix.leviCivita3 j β γ *
            deformationGradMat y x a β * deformationGradMat y x b γ|
          = |Matrix.leviCivita3 i a b * Matrix.leviCivita3 j β γ| *
              |deformationGradMat y x a β * deformationGradMat y x b γ| := by
            rw [mul_assoc, abs_mul]
        _ ≤ 1 * |deformationGradMat y x a β * deformationGradMat y x b γ| :=
            mul_le_mul_of_nonneg_right hε (abs_nonneg _)
        _ = |deformationGradMat y x a β * deformationGradMat y x b γ| := one_mul _
    have hrew : (∑ a : Fin 3, ∑ b : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
        |deformationGradMat y x a β * deformationGradMat y x b γ|) =
        ∑ t ∈ idx, ‖deformationGradMat y x t.1 t.2.2.1 *
          deformationGradMat y x t.2.1 t.2.2.2‖ := by
      simp only [idx, Real.norm_eq_abs, Fintype.sum_prod_type]
    have hnonneg : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
        |deformationGradMat y x a β * deformationGradMat y x b γ| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hterm : ∀ t : Fin 3 × Fin 3 × Fin 3 × Fin 3,
      eLpNorm (fun x ↦ ‖deformationGradMat y x t.1 t.2.2.1 *
        deformationGradMat y x t.2.1 t.2.2.2‖) ((p : ℝ≥0∞) / 2) μ ≤ M ^ 2 := fun t ↦ by
    have hmeas_t : AEStronglyMeasurable (fun x ↦ deformationGradMat y x t.1 t.2.2.1 *
        deformationGradMat y x t.2.1 t.2.2.2) μ :=
      (memLp_deformationGradMat_apply y t.1 t.2.2.1).aestronglyMeasurable.mul
        (memLp_deformationGradMat_apply y t.2.1 t.2.2.2).aestronglyMeasurable
    have hmul := eLpNorm_mul_le_of_holderTriple (μ := μ) (p : ℝ≥0∞) (p : ℝ≥0∞) ((p : ℝ≥0∞) / 2)
      (holderTriple_half (p : ℝ≥0∞)) hq0
      (fun x ↦ deformationGradMat y x t.1 t.2.2.1)
      (fun x ↦ deformationGradMat y x t.2.1 t.2.2.2)
    rw [eLpNorm_norm _ hmeas_t, sq]
    refine hmul.trans (mul_le_mul' ?_ ?_)
    · exact (eLpNorm_deformationGradMat_apply_le y t.1 t.2.2.1).trans
        (le_iSup (fun k : Fin 3 ↦ ‖W1p.gradient (y k)‖ₑ) t.1)
    · exact (eLpNorm_deformationGradMat_apply_le y t.2.1 t.2.2.2).trans
        (le_iSup (fun k : Fin 3 ↦ ‖W1p.gradient (y k)‖ₑ) t.2.1)
  have hmeas_cof : AEStronglyMeasurable
      (fun x ↦ Matrix.cofactor3 (deformationGradMat y x) i j) μ :=
    (memLp_cofactor3_deformationGradMat_apply y i j).aestronglyMeasurable
  calc eLpNorm (fun x ↦ Matrix.cofactor3 (deformationGradMat y x) i j) ((p : ℝ≥0∞) / 2) μ
      ≤ eLpNorm (fun x ↦ ∑ t ∈ idx, ‖deformationGradMat y x t.1 t.2.2.1 *
          deformationGradMat y x t.2.1 t.2.2.2‖) ((p : ℝ≥0∞) / 2) μ :=
        eLpNorm_mono_real hmeas_cof hle_pt
    _ ≤ ∑ t ∈ idx, eLpNorm (fun x ↦ ‖deformationGradMat y x t.1 t.2.2.1 *
          deformationGradMat y x t.2.1 t.2.2.2‖) ((p : ℝ≥0∞) / 2) μ :=
        eLpNorm_finset_sum_le hq idx
    _ ≤ ∑ _t ∈ idx, M ^ 2 := Finset.sum_le_sum fun t _ ↦ hterm t
    _ = 81 * M ^ 2 := by simp [idx]

/-- On a bounded open set `Ω ⊆ E3` with `3 < p`, each cofactor entry
`Matrix.cofactor3 (deformationGradMat y ·) i j` is integrable on `Ω`. -/
theorem integrableOn_cofactor3_deformationGradMat_apply (hb : IsBounded (Ω : Set E3))
    (hp : 3 < p) (y : W1pVec3 Ω p) (i j : Fin 3) :
    IntegrableOn (fun x ↦ Matrix.cofactor3 (deformationGradMat y x) i j) (Ω : Set E3) volume := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E3)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact (memLp_cofactor3_deformationGradMat_apply y i j).integrable
    (one_lt_div_two_of_three_lt hp).le

private lemma det_eq_sum_row0_cofactor3 (F : Matrix (Fin 3) (Fin 3) ℝ) :
    F.det = ∑ α : Fin 3, F 0 α * Matrix.cofactor3 F 0 α := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) (Matrix.mul_cofactor3_transpose F)
  simpa [Matrix.mul_apply] using h.symm

/-- The Jacobian determinant `(deformationGradMat y ·).det` belongs to `L^{p/3}(Ω)`. -/
theorem memLp_det_deformationGradMat (y : W1pVec3 Ω p) :
    MemLp (fun x ↦ (deformationGradMat y x).det) ((p : ℝ≥0∞) / 3)
      (volume.restrict (Ω : Set E3)) := by
  have : ENNReal.HolderTriple (p : ℝ≥0∞) ((p : ℝ≥0∞) / 2) ((p : ℝ≥0∞) / 3) :=
    holderTriple_third (p : ℝ≥0∞)
  have hfun : (fun x ↦ (deformationGradMat y x).det) =
      fun x ↦ ∑ α : Fin 3,
        deformationGradMat y x 0 α * Matrix.cofactor3 (deformationGradMat y x) 0 α := by
    ext x
    exact det_eq_sum_row0_cofactor3 (deformationGradMat y x)
  rw [hfun]
  exact memLp_finset_sum_fun Finset.univ fun α _ ↦
    (memLp_deformationGradMat_apply y 0 α).mul (memLp_cofactor3_deformationGradMat_apply y 0 α)

/-- Uniform $L^{p/3}(\Omega)$ `eLpNorm` bound on `(deformationGradMat y ·).det` in terms of
`⨆ k : Fin 3, ‖W1p.gradient (y k)‖ₑ` for `3 < p`. -/
theorem eLpNorm_det_deformationGradMat_le (hp : 3 < p) (y : W1pVec3 Ω p) :
    eLpNorm (fun x ↦ (deformationGradMat y x).det) ((p : ℝ≥0∞) / 3)
      (volume.restrict (Ω : Set E3)) ≤
        243 * (⨆ k : Fin 3, ‖W1p.gradient (y k)‖ₑ) ^ 3 := by
  let μ := volume.restrict (Ω : Set E3)
  let M : ℝ≥0∞ := ⨆ k : Fin 3, ‖W1p.gradient (y k)‖ₑ
  have hq : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) / 3 := (one_lt_div_three_of_three_lt hp).le
  have hq0 : (0 : ℝ≥0∞) < (p : ℝ≥0∞) / 3 := zero_lt_one.trans_le hq
  have : ENNReal.HolderTriple (p : ℝ≥0∞) ((p : ℝ≥0∞) / 2) ((p : ℝ≥0∞) / 3) :=
    holderTriple_third (p : ℝ≥0∞)
  have hfun : (fun x ↦ (deformationGradMat y x).det) =
      fun x ↦ ∑ α : Fin 3,
        deformationGradMat y x 0 α * Matrix.cofactor3 (deformationGradMat y x) 0 α := by
    ext x
    exact det_eq_sum_row0_cofactor3 (deformationGradMat y x)
  rw [hfun]
  calc eLpNorm (fun x ↦ ∑ α : Fin 3,
          deformationGradMat y x 0 α * Matrix.cofactor3 (deformationGradMat y x) 0 α)
          ((p : ℝ≥0∞) / 3) μ
      ≤ ∑ α : Fin 3, eLpNorm (fun x ↦
          deformationGradMat y x 0 α * Matrix.cofactor3 (deformationGradMat y x) 0 α)
          ((p : ℝ≥0∞) / 3) μ :=
        eLpNorm_finset_sum_le hq Finset.univ
    _ ≤ ∑ _α : Fin 3, M * (81 * M ^ 2) := Finset.sum_le_sum fun α _ ↦
        (eLpNorm_mul_le_of_holderTriple (p : ℝ≥0∞) ((p : ℝ≥0∞) / 2) ((p : ℝ≥0∞) / 3)
            (holderTriple_third (p : ℝ≥0∞)) hq0 _ _).trans
          (mul_le_mul'
            ((eLpNorm_deformationGradMat_apply_le y 0 α).trans
              (le_iSup (fun k : Fin 3 ↦ ‖W1p.gradient (y k)‖ₑ) 0))
            (eLpNorm_cofactor3_deformationGradMat_apply_le hp y 0 α))
    _ = 243 * M ^ 3 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- On a bounded open set `Ω ⊆ E3` with `3 < p`, `(deformationGradMat y ·).det` is integrable on
`Ω`. -/
theorem integrableOn_det_deformationGradMat (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    (y : W1pVec3 Ω p) :
    IntegrableOn (fun x ↦ (deformationGradMat y x).det) (Ω : Set E3) volume := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E3)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact (memLp_det_deformationGradMat y).integrable (one_lt_div_three_of_three_lt hp).le

end MinorBounds

/-! ### Section 2: Interior Distributional Null-Lagrangian Identities -/

section DistributionalIdentities

variable {Ω : Opens E3} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- Distributional boundary curl functional
`∑_{j,k} ε_{m j k} ∫_Ω (∇y)_{i j} ⟨∇ψ, e_k⟩ dx`, representing the formal boundary pairing
`∫_{∂Ω} ψ (∇y × N)_{i m} dσ` on `Ω` for `y : W1pVec3 Ω p` and `ψ : E3 → ℝ`. -/
def distBoundaryCurl (y : W1pVec3 Ω p) (ψ : E3 → ℝ) (i m : Fin 3) : ℝ :=
  ∑ j : Fin 3, ∑ k : Fin 3, (Matrix.leviCivita3 m j k : ℝ) *
    ∫ x in (Ω : Set E3), deformationGradMat y x i j * ⟪∇ ψ x, e3Basis k⟫_ℝ

/-- Definitional formula for `W1pVec3.distBoundaryCurl`. -/
theorem distBoundaryCurl_def (y : W1pVec3 Ω p) (ψ : E3 → ℝ) (i m : Fin 3) :
    distBoundaryCurl y ψ i m =
      ∑ j : Fin 3, ∑ k : Fin 3, (Matrix.leviCivita3 m j k : ℝ) *
        ∫ x in (Ω : Set E3), deformationGradMat y x i j * ⟪∇ ψ x, e3Basis k⟫_ℝ := by
  rfl

/-- Distributional boundary cofactor flux functional
`∑_k ∫_Ω (cof ∇y)_{i k} ⟨∇ψ, e_k⟩ dx`, representing the formal boundary pairing
`∫_{∂Ω} ψ (cof ∇y · N)_i dσ` on `Ω` for `y : W1pVec3 Ω p` and `ψ : E3 → ℝ`. -/
def distBoundaryCofactor (y : W1pVec3 Ω p) (ψ : E3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ k : Fin 3, ∫ x in (Ω : Set E3),
    Matrix.cofactor3 (deformationGradMat y x) i k * ⟪∇ ψ x, e3Basis k⟫_ℝ

/-- Definitional formula for `W1pVec3.distBoundaryCofactor`. -/
theorem distBoundaryCofactor_def (y : W1pVec3 Ω p) (ψ : E3 → ℝ) (i : Fin 3) :
    distBoundaryCofactor y ψ i =
      ∑ k : Fin 3, ∫ x in (Ω : Set E3),
        Matrix.cofactor3 (deformationGradMat y x) i k * ⟪∇ ψ x, e3Basis k⟫_ℝ := by
  rfl

private lemma integrable_grad_mul_contDiff_of_hasCompactSupport
    (hb : IsBounded (Ω : Set E3)) (y : W1pVec3 Ω p) {g : E3 → ℝ}
    (hg : Continuous g) (hsupp : HasCompactSupport g) (i j : Fin 3) :
    Integrable (fun x ↦ deformationGradMat y x i j * g x) (volume.restrict (Ω : Set E3)) := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hsupp
  simpa only [mul_comm] using (integrableOn_deformationGradMat_apply hb y i j).bdd_mul
    hg.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ hC x)

private lemma integrable_grad_mul_grad_test_of_hasCompactSupport
    (hb : IsBounded (Ω : Set E3)) (y : W1pVec3 Ω p) {φ : E3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) (i j k : Fin 3) :
    Integrable (fun x ↦ deformationGradMat y x i j * ⟪∇ φ x, e3Basis k⟫_ℝ)
      (volume.restrict (Ω : Set E3)) := by
  have hg : Continuous fun x ↦ ⟪∇ φ x, e3Basis k⟫_ℝ := by
    have hf : Continuous fun x ↦ fderiv ℝ φ x (e3Basis k) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    simpa only [inner_gradient_left] using hf
  have hgs : HasCompactSupport fun x ↦ ⟪∇ φ x, e3Basis k⟫_ℝ := by
    simpa only [inner_gradient_left] using hsupp.fderiv_apply ℝ (e3Basis k)
  exact integrable_grad_mul_contDiff_of_hasCompactSupport hb y hg hgs i j

private lemma setIntegral_deformationGradMat_mul_eq_neg
    (u : W1p volume Ω (p : ℝ≥0∞)) {φ : E3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ (Ω : Set E3))
    (j : Fin 3) :
    ∫ x in (Ω : Set E3), ⟪W1p.gradient u x, e3Basis j⟫_ℝ * φ x =
      -∫ x in (Ω : Set E3), W1p.value u x * ⟪∇ φ x, e3Basis j⟫_ℝ := by
  let ψ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hsupp, hφΩ⟩
  have hweak := (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (e3Basis j)
    |>.integral_lineDeriv_smul_eq_neg_integral_smul ψ
  have hL : ∫ x, lineDeriv ℝ (ψ : E3 → ℝ) x (e3Basis j) • (W1p.value u : E3 → ℝ) x =
      ∫ x in (Ω : Set E3), W1p.value u x * ⟪∇ φ x, e3Basis j⟫_ℝ := by
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul ψ]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    have hdiff : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)).differentiableAt
    change lineDeriv ℝ φ x (e3Basis j) * W1p.value u x = W1p.value u x * ⟪∇ φ x, e3Basis j⟫_ℝ
    rw [hdiff.lineDeriv_eq_fderiv, ← inner_gradient_left, mul_comm]
  have hR : ∫ x, (ψ : E3 → ℝ) x • (innerSL ℝ (W1p.gradient u x)) (e3Basis j) =
      ∫ x in (Ω : Set E3), ⟪W1p.gradient u x, e3Basis j⟫_ℝ * φ x := by
    rw [← TauCeti.setIntegral_smul_eq_integral_smul ψ]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    change φ x * ⟪W1p.gradient u x, e3Basis j⟫_ℝ = ⟪W1p.gradient u x, e3Basis j⟫_ℝ * φ x
    rw [mul_comm]
  rw [hL, hR] at hweak
  linarith

private lemma fderiv_inner_grad_symm {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (x v w : E3) :
    fderiv ℝ (fun z ↦ ⟪∇ f z, w⟫_ℝ) x v = fderiv ℝ (fun z ↦ ⟪∇ f z, v⟫_ℝ) x w := by
  have hvw : ∀ a b : E3, fderiv ℝ (fun z ↦ ⟪∇ f z, b⟫_ℝ) x a = fderiv ℝ (fderiv ℝ f) x a b := by
    intro a b
    simp_rw [inner_gradient_left]
    have hcd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
    rw [fderiv_clm_apply hcd (differentiableAt_const b)]
    simp
  rw [hvw v w, hvw w v]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

/-- **Distributional curl-free identity**: for any `y : W1pVec3 Ω p` on a bounded open set
`Ω ⊆ E3` and any smooth compactly supported test function `φ` with `tsupport φ ⊆ Ω`,
`∫_Ω ((∇y)_{i j} ∂_k φ - (∇y)_{i k} ∂_j φ) dx = 0`. -/
theorem setIntegral_deformationGradMat_curl_eq_zero (hb : IsBounded (Ω : Set E3))
    (y : W1pVec3 Ω p) {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ (Ω : Set E3)) (i j k : Fin 3) :
    ∫ x in (Ω : Set E3),
      (deformationGradMat y x i j * ⟪∇ φ x, e3Basis k⟫_ℝ -
        deformationGradMat y x i k * ⟪∇ φ x, e3Basis j⟫_ℝ) = 0 := by
  have hint₁ := integrable_grad_mul_grad_test_of_hasCompactSupport hb y hφ hsupp i j k
  have hint₂ := integrable_grad_mul_grad_test_of_hasCompactSupport hb y hφ hsupp i k j
  rw [integral_sub hint₁ hint₂]
  have hphi_j : ContDiff ℝ ∞ fun x ↦ ⟪∇ φ x, e3Basis j⟫_ℝ := by
    have hf : ContDiff ℝ ∞ fun x ↦ fderiv ℝ φ x (e3Basis j) :=
      (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    simpa only [inner_gradient_left] using hf
  have hphi_k : ContDiff ℝ ∞ fun x ↦ ⟪∇ φ x, e3Basis k⟫_ℝ := by
    have hf : ContDiff ℝ ∞ fun x ↦ fderiv ℝ φ x (e3Basis k) :=
      (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    simpa only [inner_gradient_left] using hf
  have hsupp_j : HasCompactSupport fun x ↦ ⟪∇ φ x, e3Basis j⟫_ℝ := by
    simpa only [inner_gradient_left] using hsupp.fderiv_apply ℝ (e3Basis j)
  have hsupp_k : HasCompactSupport fun x ↦ ⟪∇ φ x, e3Basis k⟫_ℝ := by
    simpa only [inner_gradient_left] using hsupp.fderiv_apply ℝ (e3Basis k)
  have hts_j : tsupport (fun x ↦ ⟪∇ φ x, e3Basis j⟫_ℝ) ⊆ (Ω : Set E3) := by
    simpa only [inner_gradient_left] using
      (tsupport_fderiv_apply_subset ℝ (e3Basis j) (f := φ)).trans hφΩ
  have hts_k : tsupport (fun x ↦ ⟪∇ φ x, e3Basis k⟫_ℝ) ⊆ (Ω : Set E3) := by
    simpa only [inner_gradient_left] using
      (tsupport_fderiv_apply_subset ℝ (e3Basis k) (f := φ)).trans hφΩ
  have heq₁ := setIntegral_deformationGradMat_mul_eq_neg (y i) hphi_k hsupp_k hts_k j
  have heq₂ := setIntegral_deformationGradMat_mul_eq_neg (y i) hphi_j hsupp_j hts_j k
  simp only [deformationGradMat_apply]
  rw [heq₁, heq₂]
  have hcomm : ∀ x, ⟪∇ (fun z ↦ ⟪∇ φ z, e3Basis k⟫_ℝ) x, e3Basis j⟫_ℝ =
      ⟪∇ (fun z ↦ ⟪∇ φ z, e3Basis j⟫_ℝ) x, e3Basis k⟫_ℝ := fun x ↦ by
    rw [inner_gradient_left, inner_gradient_left]
    exact fderiv_inner_grad_symm hφ x (e3Basis j) (e3Basis k)
  simp_rw [hcomm]
  ring

private lemma denseRange_w1p_ofTestFunction_top
    {L : ℝ≥0} (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) :
    DenseRange fun φ : 𝓓((⊤ : Opens E3), ℝ) ↦
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ (p : ℝ≥0∞) φ) :=
  W1p.denseRange_restrictL_ofTestFunctionₗ_top ENNReal.coe_ne_top hΩ hb

private lemma smooth_restrict_eq_top {φ : 𝓓((⊤ : Opens E3), ℝ)} :
    let u := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ (p : ℝ≥0∞) φ)
    W1p.value u =ᵐ[volume.restrict (Ω : Set E3)] (φ : E3 → ℝ) ∧
      W1p.gradient u =ᵐ[volume.restrict (Ω : Set E3)] ∇ (φ : E3 → ℝ) := by
  intro u
  constructor
  · exact W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω ≤ ⊤) φ
  · have hg := W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ (p : ℝ≥0∞) φ)
    have htop := ae_restrict_of_ae (s := (Ω : Set E3))
      (W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := (p : ℝ≥0∞)) φ)
    exact hg.trans htop

private lemma smooth_cofactor3_divergence_identity
    (u : Fin 3 → E3 → ℝ) (hu : ∀ i : Fin 3, ContDiff ℝ ∞ (u i))
    {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ (Ω : Set E3)) (i α : Fin 3) :
    ∫ x in (Ω : Set E3),
      Matrix.cofactor3 (Matrix.of fun r s ↦ ⟪∇ (u r) x, e3Basis s⟫_ℝ) i α * φ x =
      -(1 / 2 : ℝ) * ∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
        (Matrix.leviCivita3 i j k : ℝ) * (Matrix.leviCivita3 α β γ : ℝ) *
          ∫ x in (Ω : Set E3), u j x * ⟪∇ (u k) x, e3Basis γ⟫_ℝ * ⟪∇ φ x, e3Basis β⟫_ℝ := by
  have hcont_grad : ∀ r s : Fin 3, Continuous fun x ↦ ⟪∇ (u r) x, e3Basis s⟫_ℝ := fun r s ↦ by
    simp_rw [inner_gradient_left]
    exact ((hu r).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcont_phi_grad : ∀ β : Fin 3, Continuous fun x ↦ ⟪∇ φ x, e3Basis β⟫_ℝ := fun β ↦ by
    simp_rw [inner_gradient_left]
    exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsupp_phi_grad : ∀ β : Fin 3, HasCompactSupport fun x ↦ ⟪∇ φ x, e3Basis β⟫_ℝ := fun β ↦ by
    simpa only [inner_gradient_left] using hsupp.fderiv_apply ℝ (e3Basis β)
  have hi_b : ∀ j k β γ : Fin 3,
      IntegrableOn (fun x ↦ ⟪∇ (u j) x, e3Basis β⟫_ℝ * ⟪∇ (u k) x, e3Basis γ⟫_ℝ * φ x)
        (Ω : Set E3) volume := fun j k β γ ↦
    (((hcont_grad j β).mul (hcont_grad k γ)).mul hφ.continuous
      |>.integrable_of_hasCompactSupport hsupp.mul_left).integrableOn
  have hU_comm : ∀ j k β γ : Fin 3,
      ∫ x in (Ω : Set E3), ⟪∇ (u j) x, e3Basis β⟫_ℝ * ⟪∇ (u k) x, e3Basis γ⟫_ℝ * φ x =
        -(∫ x in (Ω : Set E3), u j x * ⟪∇ (u k) x, e3Basis γ⟫_ℝ * ⟪∇ φ x, e3Basis β⟫_ℝ) -
          ∫ x in (Ω : Set E3),
            u j x * fderiv ℝ (fun z ↦ ⟪∇ (u k) z, e3Basis γ⟫_ℝ) x (e3Basis β) * φ x := by
    intro j k β γ
    let g : E3 → ℝ := fun x ↦ ⟪∇ (u k) x, e3Basis γ⟫_ℝ * φ x
    have hg : ContDiff ℝ 1 g := by
      have hk : ContDiff ℝ 1 fun x ↦ fderiv ℝ (u k) x (e3Basis γ) :=
        ((hu k).fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
      have hk' : ContDiff ℝ 1 fun x ↦ ⟪∇ (u k) x, e3Basis γ⟫_ℝ := by
        simpa only [inner_gradient_left] using hk
      exact hk'.mul (hφ.of_le (by simp))
    have hgs : HasCompactSupport g := hsupp.mul_left
    have hzero : ∫ x, fderiv ℝ (fun z ↦ u j z * g z) x (e3Basis β) = 0 :=
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
        (((hu j).of_le (by simp)).mul hg) hgs.mul_left (e3Basis β)
    have hts : tsupport (fun z ↦ fderiv ℝ (fun w ↦ u j w * g w) z (e3Basis β)) ⊆
        (Ω : Set E3) := by
      have h1 : tsupport (fun z ↦ u j z * g z) ⊆ tsupport φ :=
        tsupport_mul_subset_right.trans tsupport_mul_subset_right
      exact (tsupport_fderiv_apply_subset ℝ (e3Basis β)).trans (h1.trans hφΩ)
    have hset : ∫ x in (Ω : Set E3), fderiv ℝ (fun z ↦ u j z * g z) x (e3Basis β) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hts h)), hzero]
    have hderiv : ∀ x, fderiv ℝ (fun z ↦ u j z * g z) x (e3Basis β) =
        u j x * ⟪∇ (u k) x, e3Basis γ⟫_ℝ * ⟪∇ φ x, e3Basis β⟫_ℝ +
          ⟪∇ (u j) x, e3Basis β⟫_ℝ * ⟪∇ (u k) x, e3Basis γ⟫_ℝ * φ x +
          u j x * fderiv ℝ (fun z ↦ ⟪∇ (u k) z, e3Basis γ⟫_ℝ) x (e3Basis β) * φ x := by
      intro x
      have hduj : DifferentiableAt ℝ (u j) x := ((hu j).differentiable (by simp)).differentiableAt
      have hduk : DifferentiableAt ℝ (fun z ↦ ⟪∇ (u k) z, e3Basis γ⟫_ℝ) x := by
        have h : ContDiff ℝ 1 fun z ↦ fderiv ℝ (u k) z (e3Basis γ) :=
          ((hu k).fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
        simpa only [inner_gradient_left] using (h.differentiable (by simp)).differentiableAt
      have hdφ : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)).differentiableAt
      have hdg : HasFDerivAt g
          (⟪∇ (u k) x, e3Basis γ⟫_ℝ • fderiv ℝ φ x +
            φ x • fderiv ℝ (fun z ↦ ⟪∇ (u k) z, e3Basis γ⟫_ℝ) x) x :=
        hduk.hasFDerivAt.mul hdφ.hasFDerivAt
      have hprod := hduj.hasFDerivAt.fun_mul hdg
      rw [hprod.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, g, inner_gradient_left]
      ring
    simp_rw [hderiv] at hset
    have hi₁_a : IntegrableOn
        (fun x ↦ u j x * ⟪∇ (u k) x, e3Basis γ⟫_ℝ * ⟪∇ φ x, e3Basis β⟫_ℝ) (Ω : Set E3) volume :=
      ((((hu j).continuous.mul (hcont_grad k γ)).mul
        (hcont_phi_grad β)).integrable_of_hasCompactSupport
          (hsupp_phi_grad β).mul_left).integrableOn
    have hi₂ : IntegrableOn
        (fun x ↦ u j x * fderiv ℝ (fun z ↦ ⟪∇ (u k) z, e3Basis γ⟫_ℝ) x (e3Basis β) * φ x)
        (Ω : Set E3) volume := by
      have hc : Continuous fun z ↦ fderiv ℝ (fun w ↦ ⟪∇ (u k) w, e3Basis γ⟫_ℝ) z (e3Basis β) := by
        have h : ContDiff ℝ 1 fun w ↦ fderiv ℝ (u k) w (e3Basis γ) :=
          ((hu k).fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
        simpa only [inner_gradient_left] using
          (h.continuous_fderiv (by simp)).clm_apply continuous_const
      exact (((hu j).continuous.mul hc).mul hφ.continuous
        |>.integrable_of_hasCompactSupport hsupp.mul_left).integrableOn
    have hadd₁ := integral_add (hi₁_a.add (hi_b j k β γ)) hi₂
    have hadd₂ := integral_add hi₁_a (hi_b j k β γ)
    simp only [Pi.add_apply] at hadd₁ hadd₂
    rw [hadd₁, hadd₂] at hset
    linarith
  have hL_expand : (fun x ↦ Matrix.cofactor3 (Matrix.of fun r s ↦ ⟪∇ (u r) x, e3Basis s⟫_ℝ) i α *
      φ x) = fun x ↦ ∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
        (1 / 2 : ℝ) * (Matrix.leviCivita3 i j k : ℝ) * (Matrix.leviCivita3 α β γ : ℝ) *
          (⟪∇ (u j) x, e3Basis β⟫_ℝ * ⟪∇ (u k) x, e3Basis γ⟫_ℝ * φ x) := by
    ext x
    rw [Matrix.cofactor3_apply_eq_leviCivita3, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp only [Matrix.of_apply]
    ring
  rw [hL_expand]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun β _ ↦ integrable_finsetSum _ fun γ _ ↦
      (hi_b j k β γ).const_mul _]
  simp_rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun β _ ↦
    integrable_finsetSum _ fun γ _ ↦ (hi_b _ k β γ).const_mul _]
  simp_rw [integral_finsetSum _ fun β _ ↦ integrable_finsetSum _ fun γ _ ↦
    (hi_b _ _ β γ).const_mul _]
  simp_rw [integral_finsetSum _ fun γ _ ↦ (hi_b _ _ _ γ).const_mul _]
  simp_rw [integral_const_mul, hU_comm]
  have hvanish : ∀ j k : Fin 3,
      ∑ β : Fin 3, ∑ γ : Fin 3, (Matrix.leviCivita3 α β γ : ℝ) *
        ∫ x in (Ω : Set E3),
          u j x * fderiv ℝ (fun z ↦ ⟪∇ (u k) z, e3Basis γ⟫_ℝ) x (e3Basis β) * φ x = 0 := by
    intro j k
    set S := ∑ β : Fin 3, ∑ γ : Fin 3, (Matrix.leviCivita3 α β γ : ℝ) *
      ∫ x in (Ω : Set E3),
        u j x * fderiv ℝ (fun z ↦ ⟪∇ (u k) z, e3Basis γ⟫_ℝ) x (e3Basis β) * φ x
    have hneg : S = -S := by
      dsimp only [S]
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Matrix.leviCivita3_swap_right α β γ]
      simp_rw [fderiv_inner_grad_symm (hu k) _ (e3Basis γ) (e3Basis β)]
      ring
    linarith
  have hcancel : ∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
      (1 / 2 : ℝ) * (Matrix.leviCivita3 i j k : ℝ) * (Matrix.leviCivita3 α β γ : ℝ) *
        (-(∫ x in (Ω : Set E3), u j x * ⟪∇ (u k) x, e3Basis γ⟫_ℝ * ⟪∇ φ x, e3Basis β⟫_ℝ) -
          ∫ x in (Ω : Set E3),
            u j x * fderiv ℝ (fun z ↦ ⟪∇ (u k) z, e3Basis γ⟫_ℝ) x (e3Basis β) * φ x) =
      -(1 / 2 : ℝ) * ∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
        (Matrix.leviCivita3 i j k : ℝ) * (Matrix.leviCivita3 α β γ : ℝ) *
          ∫ x in (Ω : Set E3), u j x * ⟪∇ (u k) x, e3Basis γ⟫_ℝ * ⟪∇ φ x, e3Basis β⟫_ℝ := by
    have hsplit : ∀ j k β γ : Fin 3,
        (1 / 2 : ℝ) * (Matrix.leviCivita3 i j k : ℝ) * (Matrix.leviCivita3 α β γ : ℝ) *
          (-(∫ x in (Ω : Set E3), u j x * ⟪∇ (u k) x, e3Basis γ⟫_ℝ * ⟪∇ φ x, e3Basis β⟫_ℝ) -
            ∫ x in (Ω : Set E3),
              u j x * fderiv ℝ (fun z ↦ ⟪∇ (u k) z, e3Basis γ⟫_ℝ) x (e3Basis β) * φ x) =
        (-(1 / 2 : ℝ) * ((Matrix.leviCivita3 i j k : ℝ) * (Matrix.leviCivita3 α β γ : ℝ) *
            ∫ x in (Ω : Set E3), u j x * ⟪∇ (u k) x, e3Basis γ⟫_ℝ * ⟪∇ φ x, e3Basis β⟫_ℝ)) -
          (1 / 2 : ℝ) * (Matrix.leviCivita3 i j k : ℝ) * ((Matrix.leviCivita3 α β γ : ℝ) *
            ∫ x in (Ω : Set E3),
              u j x * fderiv ℝ (fun z ↦ ⟪∇ (u k) z, e3Basis γ⟫_ℝ) x (e3Basis β) * φ x) := by
      intro _ _ _ _
      ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hvanish, mul_zero,
      Finset.sum_const_zero, sub_zero]
  exact hcancel

private lemma measure_rpow_one_sub_inv_ne_top (hb : IsBounded (Ω : Set E3))
    {r : ℝ≥0∞} (hr : 1 ≤ r) :
    volume (Ω : Set E3) ^ (1 - 1 / r.toReal) ≠ ⊤ := by
  have h1 : 0 ≤ 1 - 1 / r.toReal := by
    rcases eq_or_ne r ⊤ with rfl | hrtop
    · simp
    · have hr1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrtop hr
      have hrpos : 0 < r.toReal := zero_lt_one.trans_le hr1
      linarith [(div_le_one hrpos).mpr hr1]
  exact (ENNReal.rpow_lt_top_of_nonneg h1 hb.measure_lt_top.ne).ne

private lemma enorm_setIntegral_mul_le_of_bdd
    {r : ℝ≥0∞} (hr : 1 ≤ r) (h ψ : E3 → ℝ) {C : ℝ} (hC0 : 0 ≤ C) (hψ : ∀ x, |ψ x| ≤ C) :
    ‖∫ x in (Ω : Set E3), h x * ψ x‖ₑ ≤
      ENNReal.ofReal C * volume (Ω : Set E3) ^ (1 - 1 / r.toReal) *
        eLpNorm h r (volume.restrict (Ω : Set E3)) := by
  let μ := volume.restrict (Ω : Set E3)
  have hμ_univ : μ Set.univ = volume (Ω : Set E3) := Measure.restrict_apply_univ _
  calc ‖∫ x, h x * ψ x ∂μ‖ₑ
      ≤ ∫⁻ x, ‖h x * ψ x‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x, ENNReal.ofReal C * ‖h x‖ₑ ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul,
          ← ENNReal.ofReal_mul hC0, mul_comm C]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hψ x) (abs_nonneg _))
    _ = ENNReal.ofReal C * ∫⁻ x, ‖h x‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * eLpNorm h 1 μ :=
        mul_le_mul_right lintegral_eNorm_le_eLpNorm_one _
    _ ≤ ENNReal.ofReal C *
          (eLpNorm h r μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / r.toReal)) :=
        mul_le_mul_right (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hr zero_lt_one) _
    _ = ENNReal.ofReal C * volume (Ω : Set E3) ^ (1 - 1 / r.toReal) * eLpNorm h r μ := by
        rw [hμ_univ, ENNReal.toReal_one, div_one]
        ring

private lemma tendsto_of_enorm_sub_le_tendsto_zero {a : ℕ → ℝ} {a₀ : ℝ} {R : ℕ → ℝ≥0∞}
    (hle : ∀ n, ‖a n - a₀‖ₑ ≤ R n) (hR : Tendsto R atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 a₀) := by
  have hen : Tendsto (fun n ↦ ‖a n - a₀‖ₑ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR (fun _ ↦ zero_le) hle
  have hreal : Tendsto (fun n ↦ (‖a n - a₀‖ₑ).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hen
  simp only [toReal_eNorm, ENNReal.toReal_zero] at hreal
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hreal

private lemma tendsto_setIntegral_mul_of_eLpNorm_tendsto (hb : IsBounded (Ω : Set E3))
    {r : ℝ≥0∞} (hr : 1 ≤ r) {h : ℕ → E3 → ℝ} {h₀ ψ : E3 → ℝ}
    (hh_int : ∀ n, Integrable (fun x ↦ h n x * ψ x) (volume.restrict (Ω : Set E3)))
    (hh₀_int : Integrable (fun x ↦ h₀ x * ψ x) (volume.restrict (Ω : Set E3)))
    (hh_lim : Tendsto (fun n ↦ eLpNorm (fun x ↦ h n x - h₀ x) r (volume.restrict (Ω : Set E3)))
      atTop (𝓝 0))
    {C : ℝ} (hC0 : 0 ≤ C) (hψ : ∀ x, |ψ x| ≤ C) :
    Tendsto (fun n ↦ ∫ x in (Ω : Set E3), h n x * ψ x) atTop
      (𝓝 (∫ x in (Ω : Set E3), h₀ x * ψ x)) := by
  let K : ℝ≥0∞ := ENNReal.ofReal C * volume (Ω : Set E3) ^ (1 - 1 / r.toReal)
  have hK_top : K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_rpow_one_sub_inv_ne_top hb hr)
  let R : ℕ → ℝ≥0∞ := fun n ↦
    K * eLpNorm (fun x ↦ h n x - h₀ x) r (volume.restrict (Ω : Set E3))
  refine tendsto_of_enorm_sub_le_tendsto_zero (R := R) (fun n ↦ ?_) ?_
  · rw [← integral_sub (hh_int n) hh₀_int]
    have hfun : (fun x ↦ h n x * ψ x - h₀ x * ψ x) = fun x ↦ (h n x - h₀ x) * ψ x := by
      ext x; ring
    rw [hfun]
    exact enorm_setIntegral_mul_le_of_bdd hr (fun x ↦ h n x - h₀ x) ψ hC0 hψ
  · simpa [R] using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
      hh_lim (Or.inr hK_top)

private lemma tendsto_setIntegral_mul_mul_of_eLpNorm_tendsto
    (hb : IsBounded (Ω : Set E3)) {q₁ q₂ r : ℝ≥0∞}
    (hq₂ : 1 ≤ q₂) (hr : 1 ≤ r) (hht : ENNReal.HolderTriple q₁ q₂ r)
    {f : ℕ → E3 → ℝ} {f₀ : E3 → ℝ} {g : ℕ → E3 → ℝ} {g₀ : E3 → ℝ} {ψ : E3 → ℝ}
    (hf_int : ∀ n, Integrable (fun x ↦ f n x * g n x * ψ x) (volume.restrict (Ω : Set E3)))
    (hf₀_int : Integrable (fun x ↦ f₀ x * g₀ x * ψ x) (volume.restrict (Ω : Set E3)))
    (hf_lim : Tendsto (fun n ↦ eLpNorm (fun x ↦ f n x - f₀ x) q₁ (volume.restrict (Ω : Set E3)))
      atTop (𝓝 0))
    (hg_lim : Tendsto (fun n ↦ eLpNorm (fun x ↦ g n x - g₀ x) q₂ (volume.restrict (Ω : Set E3)))
      atTop (𝓝 0))
    (hf₀_mem : MemLp f₀ q₁ (volume.restrict (Ω : Set E3)))
    (hg₀_mem : MemLp g₀ q₂ (volume.restrict (Ω : Set E3)))
    {C : ℝ} (hC0 : 0 ≤ C) (hψ : ∀ x, |ψ x| ≤ C) :
    Tendsto (fun n ↦ ∫ x in (Ω : Set E3), f n x * g n x * ψ x) atTop
      (𝓝 (∫ x in (Ω : Set E3), f₀ x * g₀ x * ψ x)) := by
  let μ := volume.restrict (Ω : Set E3)
  let K : ℝ≥0∞ := ENNReal.ofReal C * volume (Ω : Set E3) ^ (1 - 1 / r.toReal)
  have hK_top : K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_rpow_one_sub_inv_ne_top hb hr)
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hle : ∀ n,
      ‖(∫ x in (Ω : Set E3), f n x * g n x * ψ x) -
          ∫ x in (Ω : Set E3), f₀ x * g₀ x * ψ x‖ₑ ≤
        K * (eLpNorm (fun x ↦ f n x - f₀ x) q₁ μ *
            (eLpNorm (fun x ↦ g n x - g₀ x) q₂ μ + eLpNorm g₀ q₂ μ) +
          eLpNorm f₀ q₁ μ * eLpNorm (fun x ↦ g n x - g₀ x) q₂ μ) := fun n ↦ by
    rw [← integral_sub (hf_int n) hf₀_int]
    have hfun : (fun x ↦ f n x * g n x * ψ x - f₀ x * g₀ x * ψ x) =
        fun x ↦ (f n x * g n x - f₀ x * g₀ x) * ψ x := by
      ext x; ring
    rw [hfun]
    refine (enorm_setIntegral_mul_le_of_bdd hr (fun x ↦ f n x * g n x - f₀ x * g₀ x)
      ψ hC0 hψ).trans ?_
    refine mul_le_mul_right ?_ K
    have hsplit : (fun x ↦ f n x * g n x - f₀ x * g₀ x) =
        (fun x ↦ (f n x - f₀ x) * g n x) + fun x ↦ f₀ x * (g n x - g₀ x) := by
      ext x; dsimp only [Pi.add_apply]; ring
    rw [hsplit]
    refine (eLpNorm_add_le hr).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_mul_le_of_holderTriple q₁ q₂ r hht hr0 _ _).trans ?_
      refine mul_le_mul_right ?_ _
      have hgn : g n = (fun x ↦ g n x - g₀ x) + g₀ := by ext x; simp
      conv_lhs => rw [hgn]
      exact eLpNorm_add_le hq₂
    · exact eLpNorm_mul_le_of_holderTriple q₁ q₂ r hht hr0 _ _
  refine tendsto_of_enorm_sub_le_tendsto_zero hle ?_
  have h1 : Tendsto (fun n ↦ eLpNorm (fun x ↦ g n x - g₀ x) q₂ μ + eLpNorm g₀ q₂ μ)
      atTop (𝓝 (eLpNorm g₀ q₂ μ)) := by
    simpa using hg_lim.add tendsto_const_nhds
  have ht1 : Tendsto (fun n ↦ eLpNorm (fun x ↦ f n x - f₀ x) q₁ μ *
      (eLpNorm (fun x ↦ g n x - g₀ x) q₂ μ + eLpNorm g₀ q₂ μ)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul hf_lim (Or.inr hg₀_mem.eLpNorm_lt_top.ne) h1
      (Or.inr ENNReal.zero_ne_top)
  have ht2 : Tendsto (fun n ↦ eLpNorm f₀ q₁ μ * eLpNorm (fun x ↦ g n x - g₀ x) q₂ μ)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
      hg_lim (Or.inr hf₀_mem.eLpNorm_lt_top.ne)
  simpa using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
    (by simpa only [add_zero] using ht1.add ht2) (Or.inr hK_top)

private lemma exists_smooth_approx_w1pVec3 {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3))
    (y : W1pVec3 Ω p) :
    ∃ ψ : ℕ → Fin 3 → 𝓓((⊤ : Opens E3), ℝ),
      let u : ℕ → W1pVec3 Ω p := fun n i ↦
        W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ (p : ℝ≥0∞) (ψ n i))
      ∀ i : Fin 3, Tendsto (fun n ↦ u n i) atTop (𝓝 (y i)) := by
  have hd := denseRange_w1p_ofTestFunction_top (Ω := Ω) (p := p) hΩ hb
  have hex : ∀ (n : ℕ) (i : Fin 3), ∃ φ : 𝓓((⊤ : Opens E3), ℝ),
      dist (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ (p : ℝ≥0∞) φ)) (y i) <
        1 / ((n : ℝ) + 1) := fun n i ↦ by
    obtain ⟨φ, hφ⟩ := Metric.mem_closure_range_iff.mp (hd.closure_range ▸ mem_univ (y i))
      (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨φ, dist_comm (y i) _ ▸ hφ⟩
  choose ψ hψ using hex
  refine ⟨ψ, fun i ↦ ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hψ n i).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

private lemma eLpNorm_value_sub_tendsto {u : ℕ → W1p volume Ω (p : ℝ≥0∞)}
    {v : W1p volume Ω (p : ℝ≥0∞)} (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ W1p.value (u n) x - W1p.value v x) (p : ℝ≥0∞)
      (volume.restrict (Ω : Set E3))) atTop (𝓝 0) := by
  have hv : Tendsto (fun n ↦ W1p.value (u n)) atTop (𝓝 (W1p.value v)) :=
    (W1p.tendsto_iff_value_gradient.mp hu).1
  have hnorm : Tendsto (fun n ↦ ‖W1p.value (u n) - W1p.value v‖ₑ) atTop (𝓝 0) := by
    have h0 :=
      (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hv)
    simpa only [Function.comp_def, ofReal_norm, ENNReal.ofReal_zero] using h0
  refine hnorm.congr fun n ↦ ?_
  rw [Lp.eNorm_def]
  exact eLpNorm_congr_ae (Lp.coeFn_sub (W1p.value (u n)) (W1p.value v))

private lemma eLpNorm_grad_sub_tendsto {u : ℕ → W1pVec3 Ω p} {y : W1pVec3 Ω p}
    (hu : ∀ i : Fin 3, Tendsto (fun n ↦ u n i) atTop (𝓝 (y i))) (i j : Fin 3) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ deformationGradMat (u n) x i j - deformationGradMat y x i j)
      (p : ℝ≥0∞) (volume.restrict (Ω : Set E3))) atTop (𝓝 0) := by
  let μ := volume.restrict (Ω : Set E3)
  have hg : Tendsto (fun n ↦ W1p.gradient (u n i)) atTop (𝓝 (W1p.gradient (y i))) :=
    (W1p.tendsto_iff_value_gradient.mp (hu i)).2
  have hnorm : Tendsto (fun n ↦ ‖W1p.gradient (u n i) - W1p.gradient (y i)‖ₑ) atTop (𝓝 0) := by
    have h0 :=
      (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hg)
    simpa only [Function.comp_def, ofReal_norm, ENNReal.ofReal_zero] using h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm (fun _ ↦ zero_le)
    fun n ↦ ?_
  have hae : ∀ᵐ x ∂μ,
      ‖deformationGradMat (u n) x i j - deformationGradMat y x i j‖ₑ ≤
        ‖(W1p.gradient (u n i) - W1p.gradient (y i)) x‖ₑ := by
    filter_upwards [Lp.coeFn_sub (W1p.gradient (u n i)) (W1p.gradient (y i))] with x hx
    rw [deformationGradMat_apply, deformationGradMat_apply, ← inner_sub_left,
      Real.eNorm_eq_ofReal_abs]
    have hle : |⟪W1p.gradient (u n i) x - W1p.gradient (y i) x, e3Basis j⟫_ℝ| ≤
        ‖(W1p.gradient (u n i) - W1p.gradient (y i)) x‖ := by
      rw [hx, Pi.sub_apply]
      exact (abs_real_inner_le_norm _ _).trans_eq (by rw [e3Basis.norm_eq_one j, mul_one])
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ofReal_norm _)
  calc eLpNorm (fun x ↦ deformationGradMat (u n) x i j - deformationGradMat y x i j)
          (p : ℝ≥0∞) μ
      ≤ eLpNorm (fun x ↦ (W1p.gradient (u n i) - W1p.gradient (y i)) x) (p : ℝ≥0∞) μ :=
        eLpNorm_mono_eNorm_ae
          ((memLp_deformationGradMat_apply (u n) i j).aestronglyMeasurable.sub
            (memLp_deformationGradMat_apply y i j).aestronglyMeasurable) hae
    _ = ‖W1p.gradient (u n i) - W1p.gradient (y i)‖ₑ := by rw [← Lp.eNorm_def]

private lemma eLpNorm_cofactor3_sub_tendsto (hp : 3 < p) {u : ℕ → W1pVec3 Ω p} {y : W1pVec3 Ω p}
    (hu : ∀ i : Fin 3, Tendsto (fun n ↦ u n i) atTop (𝓝 (y i))) (i α : Fin 3) :
    Tendsto (fun n ↦ eLpNorm
      (fun x ↦ Matrix.cofactor3 (deformationGradMat (u n) x) i α -
        Matrix.cofactor3 (deformationGradMat y x) i α)
      ((p : ℝ≥0∞) / 2) (volume.restrict (Ω : Set E3))) atTop (𝓝 0) := by
  let μ := volume.restrict (Ω : Set E3)
  have hq : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) / 2 := (one_lt_div_two_of_three_lt hp).le
  have hq0 : (0 : ℝ≥0∞) < (p : ℝ≥0∞) / 2 := zero_lt_one.trans_le hq
  have hht : ENNReal.HolderTriple (p : ℝ≥0∞) (p : ℝ≥0∞) ((p : ℝ≥0∞) / 2) :=
    holderTriple_half (p : ℝ≥0∞)
  let R : ℕ → ℝ≥0∞ := fun n ↦
    ∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
      (eLpNorm (fun x ↦ deformationGradMat (u n) x j β - deformationGradMat y x j β)
          (p : ℝ≥0∞) μ *
        (eLpNorm (fun x ↦ deformationGradMat (u n) x k γ - deformationGradMat y x k γ)
            (p : ℝ≥0∞) μ +
          ‖W1p.gradient (y k)‖ₑ) +
        ‖W1p.gradient (y j)‖ₑ *
          eLpNorm (fun x ↦ deformationGradMat (u n) x k γ - deformationGradMat y x k γ)
            (p : ℝ≥0∞) μ)
  have hR : Tendsto R atTop (𝓝 0) := by
    have hterm : ∀ j k β γ : Fin 3, Tendsto (fun n ↦
        eLpNorm (fun x ↦ deformationGradMat (u n) x j β - deformationGradMat y x j β)
            (p : ℝ≥0∞) μ *
          (eLpNorm (fun x ↦ deformationGradMat (u n) x k γ - deformationGradMat y x k γ)
              (p : ℝ≥0∞) μ +
            ‖W1p.gradient (y k)‖ₑ) +
          ‖W1p.gradient (y j)‖ₑ *
            eLpNorm (fun x ↦ deformationGradMat (u n) x k γ - deformationGradMat y x k γ)
              (p : ℝ≥0∞) μ) atTop (𝓝 0) := fun j k β γ ↦ by
      have h1 : Tendsto (fun n ↦
          eLpNorm (fun x ↦ deformationGradMat (u n) x k γ - deformationGradMat y x k γ)
              (p : ℝ≥0∞) μ +
            ‖W1p.gradient (y k)‖ₑ) atTop (𝓝 ‖W1p.gradient (y k)‖ₑ) := by
        simpa using (eLpNorm_grad_sub_tendsto hu k γ).add tendsto_const_nhds
      have ha : Tendsto (fun n ↦
          eLpNorm (fun x ↦ deformationGradMat (u n) x j β - deformationGradMat y x j β)
              (p : ℝ≥0∞) μ *
            (eLpNorm (fun x ↦ deformationGradMat (u n) x k γ - deformationGradMat y x k γ)
                (p : ℝ≥0∞) μ +
              ‖W1p.gradient (y k)‖ₑ)) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.mul (eLpNorm_grad_sub_tendsto hu j β)
          (Or.inr eNorm_ne_top) h1 (Or.inr ENNReal.zero_ne_top)
      have hb' : Tendsto (fun n ↦
          ‖W1p.gradient (y j)‖ₑ *
            eLpNorm (fun x ↦ deformationGradMat (u n) x k γ - deformationGradMat y x k γ)
              (p : ℝ≥0∞) μ) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
          (eLpNorm_grad_sub_tendsto hu k γ) (Or.inr eNorm_ne_top)
      simpa using ha.add hb'
    have hsum := tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_finsetSum Finset.univ fun k _ ↦
        tendsto_finsetSum Finset.univ fun β _ ↦
          tendsto_finsetSum Finset.univ fun γ _ ↦ hterm j k β γ
    simpa only [Finset.sum_const_zero] using hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR (fun _ ↦ zero_le)
    fun n ↦ ?_
  · have hmeas : AEStronglyMeasurable (fun x ↦ Matrix.cofactor3 (deformationGradMat (u n) x) i α -
        Matrix.cofactor3 (deformationGradMat y x) i α) μ :=
      (memLp_cofactor3_deformationGradMat_apply (u n) i α).aestronglyMeasurable.sub
        (memLp_cofactor3_deformationGradMat_apply y i α).aestronglyMeasurable
    have hpt : ∀ x, ‖Matrix.cofactor3 (deformationGradMat (u n) x) i α -
        Matrix.cofactor3 (deformationGradMat y x) i α‖ ≤
        ∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
          (|(deformationGradMat (u n) x j β - deformationGradMat y x j β) *
              deformationGradMat (u n) x k γ| +
            |deformationGradMat y x j β *
              (deformationGradMat (u n) x k γ - deformationGradMat y x k γ)|) := fun x ↦ by
      rw [Matrix.cofactor3_apply_eq_leviCivita3, Matrix.cofactor3_apply_eq_leviCivita3,
        ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      have hsub_sum :
          (∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
              Matrix.leviCivita3 i j k * Matrix.leviCivita3 α β γ *
                deformationGradMat (u n) x j β * deformationGradMat (u n) x k γ) -
            (∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
              Matrix.leviCivita3 i j k * Matrix.leviCivita3 α β γ *
                deformationGradMat y x j β * deformationGradMat y x k γ) =
          ∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
            Matrix.leviCivita3 i j k * Matrix.leviCivita3 α β γ *
              ((deformationGradMat (u n) x j β - deformationGradMat y x j β) *
                  deformationGradMat (u n) x k γ +
                deformationGradMat y x j β *
                  (deformationGradMat (u n) x k γ - deformationGradMat y x k γ)) := by
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring
      rw [hsub_sum]
      have hsum_le : |∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
          Matrix.leviCivita3 i j k * Matrix.leviCivita3 α β γ *
            ((deformationGradMat (u n) x j β - deformationGradMat y x j β) *
                deformationGradMat (u n) x k γ +
              deformationGradMat y x j β *
                (deformationGradMat (u n) x k γ - deformationGradMat y x k γ))| ≤
          ∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
            (|(deformationGradMat (u n) x j β - deformationGradMat y x j β) *
                deformationGradMat (u n) x k γ| +
              |deformationGradMat y x j β *
                (deformationGradMat (u n) x k γ - deformationGradMat y x k γ)|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_))))
        have hε : |Matrix.leviCivita3 i j k * Matrix.leviCivita3 α β γ| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _)
            (Matrix.abs_leviCivita3_le_one i j k)).trans (Matrix.abs_leviCivita3_le_one α β γ)
        calc |Matrix.leviCivita3 i j k * Matrix.leviCivita3 α β γ * _|
            = |Matrix.leviCivita3 i j k * Matrix.leviCivita3 α β γ| * |_ + _| := abs_mul _ _
          _ ≤ 1 * |_ + _| := mul_le_mul_of_nonneg_right hε (abs_nonneg _)
          _ ≤ |_ + _| := one_mul _ |>.le
          _ ≤ _ := abs_add_le _ _
      have hnonneg : 0 ≤ ∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
          (|(deformationGradMat (u n) x j β - deformationGradMat y x j β) *
              deformationGradMat (u n) x k γ| +
            |deformationGradMat y x j β *
              (deformationGradMat (u n) x k γ - deformationGradMat y x k γ)|) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    refine (eLpNorm_mono_real hmeas hpt).trans ?_
    refine (eLpNorm_finset_sum_le hq Finset.univ).trans (Finset.sum_le_sum fun j _ ↦
      (eLpNorm_finset_sum_le hq Finset.univ).trans (Finset.sum_le_sum fun k _ ↦
        (eLpNorm_finset_sum_le hq Finset.univ).trans (Finset.sum_le_sum fun β _ ↦
          (eLpNorm_finset_sum_le hq Finset.univ).trans (Finset.sum_le_sum fun γ _ ↦ ?_))))
    have hadd : (fun x ↦
        |(deformationGradMat (u n) x j β - deformationGradMat y x j β) *
            deformationGradMat (u n) x k γ| +
          |deformationGradMat y x j β *
            (deformationGradMat (u n) x k γ - deformationGradMat y x k γ)|) =
        (fun x ↦ |(deformationGradMat (u n) x j β - deformationGradMat y x j β) *
            deformationGradMat (u n) x k γ|) +
          fun x ↦ |deformationGradMat y x j β *
            (deformationGradMat (u n) x k γ - deformationGradMat y x k γ)| := rfl
    rw [hadd]
    refine (eLpNorm_add_le hq).trans (add_le_add ?_ ?_)
    · have hmul := eLpNorm_mul_le_of_holderTriple (μ := μ) (p : ℝ≥0∞) (p : ℝ≥0∞)
        ((p : ℝ≥0∞) / 2) hht hq0
        (fun x ↦ deformationGradMat (u n) x j β - deformationGradMat y x j β)
        (fun x ↦ deformationGradMat (u n) x k γ)
      have heq_abs : (fun x ↦ |(deformationGradMat (u n) x j β - deformationGradMat y x j β) *
          deformationGradMat (u n) x k γ|) = fun x ↦
            ‖(deformationGradMat (u n) x j β - deformationGradMat y x j β) *
              deformationGradMat (u n) x k γ‖ := by
        ext x; simp [Real.norm_eq_abs]
      have hmeas_prod : AEStronglyMeasurable
          (fun x ↦ (deformationGradMat (u n) x j β - deformationGradMat y x j β) *
            deformationGradMat (u n) x k γ) μ :=
        ((memLp_deformationGradMat_apply (u n) j β).aestronglyMeasurable.sub
          (memLp_deformationGradMat_apply y j β).aestronglyMeasurable).mul
            (memLp_deformationGradMat_apply (u n) k γ).aestronglyMeasurable
      rw [heq_abs, eLpNorm_norm _ hmeas_prod]
      refine hmul.trans (mul_le_mul_right ?_ _)
      have hsplit_g : (fun x ↦ deformationGradMat (u n) x k γ) =
          (fun x ↦ deformationGradMat (u n) x k γ - deformationGradMat y x k γ) +
            fun x ↦ deformationGradMat y x k γ := by
        ext x; dsimp only [Pi.add_apply]; ring
      rw [hsplit_g]
      exact (eLpNorm_add_le (Fact.out : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞))).trans
        (add_le_add le_rfl (eLpNorm_deformationGradMat_apply_le y k γ))
    · have hmul := eLpNorm_mul_le_of_holderTriple (μ := μ) (p : ℝ≥0∞) (p : ℝ≥0∞)
        ((p : ℝ≥0∞) / 2) hht hq0
        (fun x ↦ deformationGradMat y x j β)
        (fun x ↦ deformationGradMat (u n) x k γ - deformationGradMat y x k γ)
      have heq_abs : (fun x ↦ |deformationGradMat y x j β *
          (deformationGradMat (u n) x k γ - deformationGradMat y x k γ)|) = fun x ↦
            ‖deformationGradMat y x j β *
              (deformationGradMat (u n) x k γ - deformationGradMat y x k γ)‖ := by
        ext x; simp [Real.norm_eq_abs]
      have hmeas_prod : AEStronglyMeasurable
          (fun x ↦ deformationGradMat y x j β *
            (deformationGradMat (u n) x k γ - deformationGradMat y x k γ)) μ :=
        (memLp_deformationGradMat_apply y j β).aestronglyMeasurable.mul
          ((memLp_deformationGradMat_apply (u n) k γ).aestronglyMeasurable.sub
            (memLp_deformationGradMat_apply y k γ).aestronglyMeasurable)
      rw [heq_abs, eLpNorm_norm _ hmeas_prod]
      exact hmul.trans (mul_le_mul_left (eLpNorm_deformationGradMat_apply_le y j β) _)

private lemma integrable_value_mul_grad_mul_contDiff (hb : IsBounded (Ω : Set E3))
    (hp : 3 < p) (y : W1pVec3 Ω p) {g : E3 → ℝ} (hg : Continuous g) (hsupp : HasCompactSupport g)
    (j k γ : Fin 3) :
    Integrable (fun x ↦ W1p.value (y j) x * deformationGradMat y x k γ * g x)
      (volume.restrict (Ω : Set E3)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E3)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have : ENNReal.HolderTriple (p : ℝ≥0∞) (p : ℝ≥0∞) ((p : ℝ≥0∞) / 2) :=
    holderTriple_half (p : ℝ≥0∞)
  have hmem : MemLp (fun x ↦ W1p.value (y j) x * deformationGradMat y x k γ) ((p : ℝ≥0∞) / 2)
      (volume.restrict (Ω : Set E3)) :=
    (Lp.memLp (W1p.value (y j))).mul (memLp_deformationGradMat_apply y k γ)
  have hint := hmem.integrable (one_lt_div_two_of_three_lt hp).le
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hsupp
  simpa only [mul_comm (g _)] using hint.bdd_mul hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ hC x)

private lemma integrable_cofactor_mul_contDiff (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    (y : W1pVec3 Ω p) {g : E3 → ℝ} (hg : Continuous g) (hsupp : HasCompactSupport g)
    (i α : Fin 3) :
    Integrable (fun x ↦ Matrix.cofactor3 (deformationGradMat y x) i α * g x)
      (volume.restrict (Ω : Set E3)) := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hsupp
  simpa only [mul_comm (g _)] using
    (integrableOn_cofactor3_deformationGradMat_apply hb hp y i α).bdd_mul
      hg.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ hC x)

/-- **Interior distributional cofactor identity**: for any `y : W1pVec3 Ω p` (`3 < p`) on a
bounded Lipschitz domain `Ω ⊆ E3` and any smooth compactly supported test function `φ` with
`tsupport φ ⊆ Ω`,
`∫_Ω (cof ∇y)_{i α} φ dx = -(1/2) ∑_{j,k,β,γ} ε_{ijk} ε_{αβγ} ∫_Ω y_j (∇y)_{k γ} ∂_β φ dx`. -/
theorem cofactor3_divergence_identity {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    (y : W1pVec3 Ω p) {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ (Ω : Set E3)) (i α : Fin 3) :
    ∫ x in (Ω : Set E3), Matrix.cofactor3 (deformationGradMat y x) i α * φ x =
      -(1 / 2 : ℝ) * ∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
        (Matrix.leviCivita3 i j k : ℝ) * (Matrix.leviCivita3 α β γ : ℝ) *
          ∫ x in (Ω : Set E3),
            W1p.value (y j) x * deformationGradMat y x k γ * ⟪∇ φ x, e3Basis β⟫_ℝ := by
  obtain ⟨ψ, hu⟩ := exists_smooth_approx_w1pVec3 hΩ hb y
  let u : ℕ → W1pVec3 Ω p := fun n r ↦
    W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ (p : ℝ≥0∞) (ψ n r))
  have heq_n : ∀ n : ℕ,
      ∫ x in (Ω : Set E3), Matrix.cofactor3 (deformationGradMat (u n) x) i α * φ x =
        -(1 / 2 : ℝ) * ∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
          (Matrix.leviCivita3 i j k : ℝ) * (Matrix.leviCivita3 α β γ : ℝ) *
            ∫ x in (Ω : Set E3),
              W1p.value (u n j) x * deformationGradMat (u n) x k γ * ⟪∇ φ x, e3Basis β⟫_ℝ := by
    intro n
    have hae_val : ∀ r, W1p.value (u n r) =ᵐ[volume.restrict (Ω : Set E3)] (ψ n r : E3 → ℝ) :=
      fun r ↦ (smooth_restrict_eq_top (Ω := Ω) (p := p) (φ := ψ n r)).1
    have hae_grad : ∀ r s, (fun x ↦ deformationGradMat (u n) x r s) =ᵐ[volume.restrict (Ω : Set E3)]
        fun x ↦ ⟪∇ (ψ n r : E3 → ℝ) x, e3Basis s⟫_ℝ := fun r s ↦ by
      filter_upwards [(smooth_restrict_eq_top (Ω := Ω) (p := p) (φ := ψ n r)).2] with x hx
      rw [deformationGradMat_apply, hx]
    have hL : ∫ x in (Ω : Set E3), Matrix.cofactor3 (deformationGradMat (u n) x) i α * φ x =
        ∫ x in (Ω : Set E3),
          Matrix.cofactor3 (Matrix.of fun r s ↦ ⟪∇ (ψ n r : E3 → ℝ) x, e3Basis s⟫_ℝ) i α * φ x := by
      refine integral_congr_ae ?_
      have hall : ∀ᵐ x ∂volume.restrict (Ω : Set E3),
          ∀ r s : Fin 3, deformationGradMat (u n) x r s = ⟪∇ (ψ n r : E3 → ℝ) x, e3Basis s⟫_ℝ :=
        ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun s ↦ hae_grad r s
      filter_upwards [hall] with x hx
      have hm : deformationGradMat (u n) x =
          Matrix.of fun r s ↦ ⟪∇ (ψ n r : E3 → ℝ) x, e3Basis s⟫_ℝ := by
        ext r s; exact hx r s
      rw [hm]
    have hR : ∀ j k β γ : Fin 3,
        ∫ x in (Ω : Set E3),
            W1p.value (u n j) x * deformationGradMat (u n) x k γ * ⟪∇ φ x, e3Basis β⟫_ℝ =
          ∫ x in (Ω : Set E3),
            (ψ n j : E3 → ℝ) x * ⟪∇ (ψ n k : E3 → ℝ) x, e3Basis γ⟫_ℝ * ⟪∇ φ x, e3Basis β⟫_ℝ := by
      intro j k β γ
      refine integral_congr_ae ?_
      filter_upwards [hae_val j, hae_grad k γ] with x hx₁ hx₂
      rw [hx₁, hx₂]
    rw [hL]
    simp_rw [hR]
    exact smooth_cofactor3_divergence_identity (fun r ↦ (ψ n r : E3 → ℝ))
      (fun r ↦ (ψ n r).contDiff) hφ hsupp hφΩ i α
  have hLHS : Tendsto
      (fun n ↦ ∫ x in (Ω : Set E3), Matrix.cofactor3 (deformationGradMat (u n) x) i α * φ x)
      atTop (𝓝 (∫ x in (Ω : Set E3), Matrix.cofactor3 (deformationGradMat y x) i α * φ x)) := by
    obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hsupp
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    exact tendsto_setIntegral_mul_of_eLpNorm_tendsto hb (one_lt_div_two_of_three_lt hp).le
      (fun n ↦ integrable_cofactor_mul_contDiff hb hp (u n) hφ.continuous hsupp i α)
      (integrable_cofactor_mul_contDiff hb hp y hφ.continuous hsupp i α)
      (eLpNorm_cofactor3_sub_tendsto hp hu i α) hC0 hC
  have hRHS_term : ∀ j k β γ : Fin 3, Tendsto (fun n ↦ ∫ x in (Ω : Set E3),
        W1p.value (u n j) x * deformationGradMat (u n) x k γ * ⟪∇ φ x, e3Basis β⟫_ℝ) atTop
      (𝓝 (∫ x in (Ω : Set E3),
        W1p.value (y j) x * deformationGradMat y x k γ * ⟪∇ φ x, e3Basis β⟫_ℝ)) := by
    intro j k β γ
    have hc : Continuous fun x ↦ ⟪∇ φ x, e3Basis β⟫_ℝ := by
      simp_rw [inner_gradient_left]
      exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hs : HasCompactSupport fun x ↦ ⟪∇ φ x, e3Basis β⟫_ℝ := by
      simpa only [inner_gradient_left] using hsupp.fderiv_apply ℝ (e3Basis β)
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    exact tendsto_setIntegral_mul_mul_of_eLpNorm_tendsto hb (Fact.out : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞))
      (one_lt_div_two_of_three_lt hp).le (holderTriple_half (p : ℝ≥0∞))
      (fun n ↦ integrable_value_mul_grad_mul_contDiff hb hp (u n) hc hs j k γ)
      (integrable_value_mul_grad_mul_contDiff hb hp y hc hs j k γ)
      (eLpNorm_value_sub_tendsto (hu j)) (eLpNorm_grad_sub_tendsto hu k γ)
      (Lp.memLp (W1p.value (y j))) (memLp_deformationGradMat_apply y k γ) hC0 hC
  have hRHS : Tendsto (fun n ↦ -(1 / 2 : ℝ) * ∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3,
      ∑ γ : Fin 3, (Matrix.leviCivita3 i j k : ℝ) * (Matrix.leviCivita3 α β γ : ℝ) *
        ∫ x in (Ω : Set E3),
          W1p.value (u n j) x * deformationGradMat (u n) x k γ * ⟪∇ φ x, e3Basis β⟫_ℝ) atTop
      (𝓝 (-(1 / 2 : ℝ) * ∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
        (Matrix.leviCivita3 i j k : ℝ) * (Matrix.leviCivita3 α β γ : ℝ) *
          ∫ x in (Ω : Set E3),
            W1p.value (y j) x * deformationGradMat y x k γ * ⟪∇ φ x, e3Basis β⟫_ℝ)) :=
    tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_finsetSum Finset.univ fun k _ ↦
        tendsto_finsetSum Finset.univ fun β _ ↦
          tendsto_finsetSum Finset.univ fun γ _ ↦
            tendsto_const_nhds.mul (hRHS_term j k β γ))
  exact tendsto_nhds_unique hLHS (hRHS.congr fun n ↦ (heq_n n).symm)

private lemma smooth_det_divergence_identity
    (u : Fin 3 → E3 → ℝ) (hu : ∀ i : Fin 3, ContDiff ℝ ∞ (u i))
    {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ (Ω : Set E3)) :
    ∫ x in (Ω : Set E3), (Matrix.of fun r s ↦ ⟪∇ (u r) x, e3Basis s⟫_ℝ).det * φ x =
      -∑ α : Fin 3, ∫ x in (Ω : Set E3),
        u 0 x * Matrix.cofactor3 (Matrix.of fun r s ↦ ⟪∇ (u r) x, e3Basis s⟫_ℝ) 0 α *
          ⟪∇ φ x, e3Basis α⟫_ℝ := by
  let F : E3 → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦ Matrix.of fun r s ↦ ⟪∇ (u r) x, e3Basis s⟫_ℝ
  have hF_cd : ∀ r s : Fin 3, ContDiff ℝ ∞ fun x ↦ F x r s := fun r s ↦ by
    have h : ContDiff ℝ ∞ fun x ↦ fderiv ℝ (u r) x (e3Basis s) :=
      ((hu r).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    simpa only [F, Matrix.of_apply, inner_gradient_left] using h
  have hcof_cd : ∀ i α : Fin 3, ContDiff ℝ ∞ fun x ↦ Matrix.cofactor3 (F x) i α := fun i α ↦ by
    have hfun : (fun x ↦ Matrix.cofactor3 (F x) i α) = fun x ↦ (1 / 2 : ℝ) *
        ∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
          (Matrix.leviCivita3 i j k * Matrix.leviCivita3 α β γ) * (F x j β * F x k γ) := by
      ext x
      rw [Matrix.cofactor3_apply_eq_leviCivita3]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring
    rw [hfun]
    exact contDiff_const.mul (ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦
      ContDiff.sum fun β _ ↦ ContDiff.sum fun γ _ ↦
        contDiff_const.mul ((hF_cd j β).mul (hF_cd k γ)))
  have hpiola : ∀ x, ∑ α : Fin 3, fderiv ℝ (fun z ↦ Matrix.cofactor3 (F z) 0 α) x (e3Basis α) =
      0 := fun x ↦
    Matrix.sum_fderiv_cofactor3_eq_zero_of_comm F e3Basis x
      (fun r s ↦ ((hF_cd r s).differentiable (by simp)).differentiableAt)
      (fun β α r ↦ fderiv_inner_grad_symm (hu r) x (e3Basis β) (e3Basis α)) 0
  have hcont_phi_grad : ∀ α : Fin 3, Continuous fun x ↦ ⟪∇ φ x, e3Basis α⟫_ℝ := fun α ↦ by
    simp_rw [inner_gradient_left]
    exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsupp_phi_grad : ∀ α : Fin 3, HasCompactSupport fun x ↦ ⟪∇ φ x, e3Basis α⟫_ℝ := fun α ↦ by
    simpa only [inner_gradient_left] using hsupp.fderiv_apply ℝ (e3Basis α)
  have hi_1 : ∀ α : Fin 3, IntegrableOn
      (fun x ↦ F x 0 α * Matrix.cofactor3 (F x) 0 α * φ x) (Ω : Set E3) volume := fun α ↦
    ((((hF_cd 0 α).continuous.mul (hcof_cd 0 α).continuous).mul
      hφ.continuous).integrable_of_hasCompactSupport hsupp.mul_left).integrableOn
  have hi_2 : ∀ α : Fin 3, IntegrableOn
      (fun x ↦ u 0 x * Matrix.cofactor3 (F x) 0 α * ⟪∇ φ x, e3Basis α⟫_ℝ)
      (Ω : Set E3) volume := fun α ↦
    ((((hu 0).continuous.mul (hcof_cd 0 α).continuous).mul
      (hcont_phi_grad α)).integrable_of_hasCompactSupport
        (hsupp_phi_grad α).mul_left).integrableOn
  have hsum_alpha : ∀ α : Fin 3,
      (∫ x in (Ω : Set E3), F x 0 α * Matrix.cofactor3 (F x) 0 α * φ x) +
        (∫ x in (Ω : Set E3), u 0 x * Matrix.cofactor3 (F x) 0 α * ⟪∇ φ x, e3Basis α⟫_ℝ) +
        ∫ x in (Ω : Set E3),
          u 0 x * fderiv ℝ (fun z ↦ Matrix.cofactor3 (F z) 0 α) x (e3Basis α) * φ x = 0 := by
    intro α
    let g : E3 → ℝ := fun x ↦ Matrix.cofactor3 (F x) 0 α * φ x
    have hg : ContDiff ℝ 1 g := ((hcof_cd 0 α).of_le (by simp)).mul (hφ.of_le (by simp))
    have hzero : ∫ x, fderiv ℝ (fun z ↦ u 0 z * g z) x (e3Basis α) = 0 :=
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
        (((hu 0).of_le (by simp)).mul hg) hsupp.mul_left.mul_left (e3Basis α)
    have hts : tsupport (fun z ↦ fderiv ℝ (fun w ↦ u 0 w * g w) z (e3Basis α)) ⊆
        (Ω : Set E3) :=
      (tsupport_fderiv_apply_subset ℝ (e3Basis α)).trans
        ((tsupport_mul_subset_right.trans tsupport_mul_subset_right).trans hφΩ)
    have hset : ∫ x in (Ω : Set E3), fderiv ℝ (fun z ↦ u 0 z * g z) x (e3Basis α) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hts h)), hzero]
    have hderiv : ∀ x, fderiv ℝ (fun z ↦ u 0 z * g z) x (e3Basis α) =
        F x 0 α * Matrix.cofactor3 (F x) 0 α * φ x +
          u 0 x * Matrix.cofactor3 (F x) 0 α * ⟪∇ φ x, e3Basis α⟫_ℝ +
          u 0 x * fderiv ℝ (fun z ↦ Matrix.cofactor3 (F z) 0 α) x (e3Basis α) * φ x := by
      intro x
      have hdu0 : DifferentiableAt ℝ (u 0) x := ((hu 0).differentiable (by simp)).differentiableAt
      have hdc : DifferentiableAt ℝ (fun z ↦ Matrix.cofactor3 (F z) 0 α) x :=
        ((hcof_cd 0 α).differentiable (by simp)).differentiableAt
      have hdφ : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)).differentiableAt
      have hdg : HasFDerivAt g
          (Matrix.cofactor3 (F x) 0 α • fderiv ℝ φ x +
            φ x • fderiv ℝ (fun z ↦ Matrix.cofactor3 (F z) 0 α) x) x :=
        hdc.hasFDerivAt.mul hdφ.hasFDerivAt
      have hprod := hdu0.hasFDerivAt.fun_mul hdg
      rw [hprod.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, g, F, Matrix.of_apply, inner_gradient_left]
      ring
    simp_rw [hderiv] at hset
    have hi_3 : IntegrableOn
        (fun x ↦ u 0 x * fderiv ℝ (fun z ↦ Matrix.cofactor3 (F z) 0 α) x (e3Basis α) * φ x)
        (Ω : Set E3) volume :=
      ((((hu 0).continuous.mul (((hcof_cd 0 α).continuous_fderiv (by simp)).clm_apply
        continuous_const)).mul hφ.continuous).integrable_of_hasCompactSupport
          hsupp.mul_left).integrableOn
    have hadd₁ := integral_add ((hi_1 α).add (hi_2 α)) hi_3
    have hadd₂ := integral_add (hi_1 α) (hi_2 α)
    simp only [Pi.add_apply] at hadd₁ hadd₂
    rw [hadd₁, hadd₂] at hset
    exact hset
  have hi_3 : ∀ α : Fin 3, IntegrableOn
      (fun x ↦ u 0 x * fderiv ℝ (fun z ↦ Matrix.cofactor3 (F z) 0 α) x (e3Basis α) * φ x)
      (Ω : Set E3) volume := fun α ↦
    ((((hu 0).continuous.mul (((hcof_cd 0 α).continuous_fderiv (by simp)).clm_apply
      continuous_const)).mul hφ.continuous).integrable_of_hasCompactSupport
        hsupp.mul_left).integrableOn
  have hsum_all := Finset.sum_eq_zero fun α (_ : α ∈ Finset.univ) ↦ hsum_alpha α
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_all
  have h1_eq : (∑ α : Fin 3, ∫ x in (Ω : Set E3), F x 0 α * Matrix.cofactor3 (F x) 0 α * φ x) =
      ∫ x in (Ω : Set E3), (F x).det * φ x := by
    rw [← integral_finsetSum _ fun α _ ↦ hi_1 α]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    rw [det_eq_sum_row0_cofactor3, Finset.sum_mul]
  have h3_eq : (∑ α : Fin 3, ∫ x in (Ω : Set E3),
      u 0 x * fderiv ℝ (fun z ↦ Matrix.cofactor3 (F z) 0 α) x (e3Basis α) * φ x) = 0 := by
    rw [← integral_finsetSum _ fun α _ ↦ hi_3 α]
    have hzero_fun : (fun x ↦ ∑ α : Fin 3,
        u 0 x * fderiv ℝ (fun z ↦ Matrix.cofactor3 (F z) 0 α) x (e3Basis α) * φ x) =
        fun _ ↦ 0 := by
      ext x
      have hf : (∑ α : Fin 3,
          u 0 x * fderiv ℝ (fun z ↦ Matrix.cofactor3 (F z) 0 α) x (e3Basis α) * φ x) =
          u 0 x * (∑ α : Fin 3, fderiv ℝ (fun z ↦ Matrix.cofactor3 (F z) 0 α) x (e3Basis α)) *
            φ x := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hf, hpiola x, mul_zero, zero_mul]
    rw [hzero_fun, integral_zero]
  rw [h1_eq, h3_eq, add_zero] at hsum_all
  linarith

private lemma integrable_det_mul_contDiff (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    (y : W1pVec3 Ω p) {g : E3 → ℝ} (hg : Continuous g) (hsupp : HasCompactSupport g) :
    Integrable (fun x ↦ (deformationGradMat y x).det * g x) (volume.restrict (Ω : Set E3)) := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hsupp
  simpa only [mul_comm (g _)] using (integrableOn_det_deformationGradMat hb hp y).bdd_mul
    hg.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ hC x)

private lemma integrable_value_mul_cofactor_mul_contDiff (hb : IsBounded (Ω : Set E3))
    (hp : 3 < p) (y : W1pVec3 Ω p) {g : E3 → ℝ} (hg : Continuous g) (hsupp : HasCompactSupport g)
    (i α : Fin 3) :
    Integrable (fun x ↦ W1p.value (y 0) x * Matrix.cofactor3 (deformationGradMat y x) i α * g x)
      (volume.restrict (Ω : Set E3)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E3)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have : ENNReal.HolderTriple (p : ℝ≥0∞) ((p : ℝ≥0∞) / 2) ((p : ℝ≥0∞) / 3) :=
    holderTriple_third (p : ℝ≥0∞)
  have hmem : MemLp (fun x ↦ W1p.value (y 0) x * Matrix.cofactor3 (deformationGradMat y x) i α)
      ((p : ℝ≥0∞) / 3) (volume.restrict (Ω : Set E3)) :=
    (Lp.memLp (W1p.value (y 0))).mul (memLp_cofactor3_deformationGradMat_apply y i α)
  have hint := hmem.integrable (one_lt_div_three_of_three_lt hp).le
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hsupp
  simpa only [mul_comm (g _)] using hint.bdd_mul hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ hC x)

/-- **Interior distributional determinant divergence identity**: for any `y : W1pVec3 Ω p`
(`3 < p`) on a bounded Lipschitz domain `Ω ⊆ E3` and any smooth compactly supported test
function `φ` with `tsupport φ ⊆ Ω`,
`∫_Ω det(∇y) φ dx = -∑_α ∫_Ω y_0 (cof ∇y)_{0 α} ∂_α φ dx`. -/
theorem det_divergence_identity {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    (y : W1pVec3 Ω p) {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ (Ω : Set E3)) :
    ∫ x in (Ω : Set E3), (deformationGradMat y x).det * φ x =
      -∑ α : Fin 3, ∫ x in (Ω : Set E3),
        W1p.value (y 0) x * Matrix.cofactor3 (deformationGradMat y x) 0 α *
          ⟪∇ φ x, e3Basis α⟫_ℝ := by
  obtain ⟨ψ, hu⟩ := exists_smooth_approx_w1pVec3 hΩ hb y
  let u : ℕ → W1pVec3 Ω p := fun n r ↦
    W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ (p : ℝ≥0∞) (ψ n r))
  have heq_n : ∀ n : ℕ,
      ∫ x in (Ω : Set E3), (deformationGradMat (u n) x).det * φ x =
        -∑ α : Fin 3, ∫ x in (Ω : Set E3),
          W1p.value (u n 0) x * Matrix.cofactor3 (deformationGradMat (u n) x) 0 α *
            ⟪∇ φ x, e3Basis α⟫_ℝ := by
    intro n
    have hae_val : W1p.value (u n 0) =ᵐ[volume.restrict (Ω : Set E3)] (ψ n 0 : E3 → ℝ) :=
      (smooth_restrict_eq_top (Ω := Ω) (p := p) (φ := ψ n 0)).1
    have hae_grad : ∀ r s, (fun x ↦ deformationGradMat (u n) x r s) =ᵐ[volume.restrict (Ω : Set E3)]
        fun x ↦ ⟪∇ (ψ n r : E3 → ℝ) x, e3Basis s⟫_ℝ := fun r s ↦ by
      filter_upwards [(smooth_restrict_eq_top (Ω := Ω) (p := p) (φ := ψ n r)).2] with x hx
      rw [deformationGradMat_apply, hx]
    have hall : ∀ᵐ x ∂volume.restrict (Ω : Set E3),
        ∀ r s : Fin 3, deformationGradMat (u n) x r s = ⟪∇ (ψ n r : E3 → ℝ) x, e3Basis s⟫_ℝ :=
      ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun s ↦ hae_grad r s
    have hL : ∫ x in (Ω : Set E3), (deformationGradMat (u n) x).det * φ x =
        ∫ x in (Ω : Set E3), (Matrix.of fun r s ↦ ⟪∇ (ψ n r : E3 → ℝ) x, e3Basis s⟫_ℝ).det *
          φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hall] with x hx
      have hm : deformationGradMat (u n) x =
          Matrix.of fun r s ↦ ⟪∇ (ψ n r : E3 → ℝ) x, e3Basis s⟫_ℝ := by
        ext r s; exact hx r s
      rw [hm]
    have hR : ∀ α : Fin 3,
        ∫ x in (Ω : Set E3),
            W1p.value (u n 0) x * Matrix.cofactor3 (deformationGradMat (u n) x) 0 α *
              ⟪∇ φ x, e3Basis α⟫_ℝ =
          ∫ x in (Ω : Set E3),
            (ψ n 0 : E3 → ℝ) x *
              Matrix.cofactor3 (Matrix.of fun r s ↦ ⟪∇ (ψ n r : E3 → ℝ) x, e3Basis s⟫_ℝ) 0 α *
              ⟪∇ φ x, e3Basis α⟫_ℝ := by
      intro α
      refine integral_congr_ae ?_
      filter_upwards [hae_val, hall] with x hx₁ hx₂
      have hm : deformationGradMat (u n) x =
          Matrix.of fun r s ↦ ⟪∇ (ψ n r : E3 → ℝ) x, e3Basis s⟫_ℝ := by
        ext r s; exact hx₂ r s
      rw [hx₁, hm]
    rw [hL]
    simp_rw [hR]
    exact smooth_det_divergence_identity (fun r ↦ (ψ n r : E3 → ℝ))
      (fun r ↦ (ψ n r).contDiff) hφ hsupp hφΩ
  have hLHS_term : ∀ α : Fin 3, Tendsto (fun n ↦ ∫ x in (Ω : Set E3),
        deformationGradMat (u n) x 0 α * Matrix.cofactor3 (deformationGradMat (u n) x) 0 α * φ x)
      atTop (𝓝 (∫ x in (Ω : Set E3),
        deformationGradMat y x 0 α * Matrix.cofactor3 (deformationGradMat y x) 0 α * φ x)) := by
    intro α
    obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hsupp
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    have hint_n : ∀ n, Integrable (fun x ↦ deformationGradMat (u n) x 0 α *
        Matrix.cofactor3 (deformationGradMat (u n) x) 0 α * φ x)
        (volume.restrict (Ω : Set E3)) := fun n ↦ by
      have : IsFiniteMeasure (volume.restrict (Ω : Set E3)) :=
        isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
      have : ENNReal.HolderTriple (p : ℝ≥0∞) ((p : ℝ≥0∞) / 2) ((p : ℝ≥0∞) / 3) :=
        holderTriple_third (p : ℝ≥0∞)
      have hm := (memLp_deformationGradMat_apply (u n) 0 α).fun_mul (r := (p : ℝ≥0∞) / 3)
        (memLp_cofactor3_deformationGradMat_apply (u n) 0 α)
      simpa only [mul_comm (φ _)] using
        (hm.integrable (one_lt_div_three_of_three_lt hp).le).bdd_mul
          hφ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ hC x)
    have hint_y : Integrable (fun x ↦ deformationGradMat y x 0 α *
        Matrix.cofactor3 (deformationGradMat y x) 0 α * φ x)
        (volume.restrict (Ω : Set E3)) := by
      have : IsFiniteMeasure (volume.restrict (Ω : Set E3)) :=
        isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
      have : ENNReal.HolderTriple (p : ℝ≥0∞) ((p : ℝ≥0∞) / 2) ((p : ℝ≥0∞) / 3) :=
        holderTriple_third (p : ℝ≥0∞)
      have hm := (memLp_deformationGradMat_apply y 0 α).fun_mul (r := (p : ℝ≥0∞) / 3)
        (memLp_cofactor3_deformationGradMat_apply y 0 α)
      simpa only [mul_comm (φ _)] using
        (hm.integrable (one_lt_div_three_of_three_lt hp).le).bdd_mul
          hφ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ hC x)
    exact tendsto_setIntegral_mul_mul_of_eLpNorm_tendsto hb (one_lt_div_two_of_three_lt hp).le
      (one_lt_div_three_of_three_lt hp).le (holderTriple_third (p : ℝ≥0∞)) hint_n hint_y
      (eLpNorm_grad_sub_tendsto hu 0 α) (eLpNorm_cofactor3_sub_tendsto hp hu 0 α)
      (memLp_deformationGradMat_apply y 0 α) (memLp_cofactor3_deformationGradMat_apply y 0 α) hC0 hC
  have hLHS : Tendsto (fun n ↦ ∫ x in (Ω : Set E3), (deformationGradMat (u n) x).det * φ x)
      atTop (𝓝 (∫ x in (Ω : Set E3), (deformationGradMat y x).det * φ x)) := by
    have hrew : ∀ z : W1pVec3 Ω p,
        ∫ x in (Ω : Set E3), (deformationGradMat z x).det * φ x =
          ∑ α : Fin 3, ∫ x in (Ω : Set E3),
            deformationGradMat z x 0 α * Matrix.cofactor3 (deformationGradMat z x) 0 α * φ x := by
      intro z
      have hfun : (fun x ↦ (deformationGradMat z x).det * φ x) =
          fun x ↦ ∑ α : Fin 3,
            deformationGradMat z x 0 α * Matrix.cofactor3 (deformationGradMat z x) 0 α * φ x := by
        ext x
        rw [det_eq_sum_row0_cofactor3, Finset.sum_mul]
      rw [hfun]
      refine integral_finsetSum _ fun α _ ↦ ?_
      have : IsFiniteMeasure (volume.restrict (Ω : Set E3)) :=
        isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
      have : ENNReal.HolderTriple (p : ℝ≥0∞) ((p : ℝ≥0∞) / 2) ((p : ℝ≥0∞) / 3) :=
        holderTriple_third (p : ℝ≥0∞)
      have hm := (memLp_deformationGradMat_apply z 0 α).fun_mul (r := (p : ℝ≥0∞) / 3)
        (memLp_cofactor3_deformationGradMat_apply z 0 α)
      obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hsupp
      simpa only [mul_comm (φ _)] using
        (hm.integrable (one_lt_div_three_of_three_lt hp).le).bdd_mul
          hφ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ hC x)
    simp_rw [hrew]
    exact tendsto_finsetSum Finset.univ fun α _ ↦ hLHS_term α
  have hRHS_term : ∀ α : Fin 3, Tendsto (fun n ↦ ∫ x in (Ω : Set E3),
        W1p.value (u n 0) x * Matrix.cofactor3 (deformationGradMat (u n) x) 0 α *
          ⟪∇ φ x, e3Basis α⟫_ℝ) atTop
      (𝓝 (∫ x in (Ω : Set E3),
        W1p.value (y 0) x * Matrix.cofactor3 (deformationGradMat y x) 0 α *
          ⟪∇ φ x, e3Basis α⟫_ℝ)) := by
    intro α
    have hc : Continuous fun x ↦ ⟪∇ φ x, e3Basis α⟫_ℝ := by
      simp_rw [inner_gradient_left]
      exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hs : HasCompactSupport fun x ↦ ⟪∇ φ x, e3Basis α⟫_ℝ := by
      simpa only [inner_gradient_left] using hsupp.fderiv_apply ℝ (e3Basis α)
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    exact tendsto_setIntegral_mul_mul_of_eLpNorm_tendsto hb (one_lt_div_two_of_three_lt hp).le
      (one_lt_div_three_of_three_lt hp).le (holderTriple_third (p : ℝ≥0∞))
      (fun n ↦ integrable_value_mul_cofactor_mul_contDiff hb hp (u n) hc hs 0 α)
      (integrable_value_mul_cofactor_mul_contDiff hb hp y hc hs 0 α)
      (eLpNorm_value_sub_tendsto (hu 0)) (eLpNorm_cofactor3_sub_tendsto hp hu 0 α)
      (Lp.memLp (W1p.value (y 0))) (memLp_cofactor3_deformationGradMat_apply y 0 α) hC0 hC
  have hRHS : Tendsto (fun n ↦ -∑ α : Fin 3, ∫ x in (Ω : Set E3),
        W1p.value (u n 0) x * Matrix.cofactor3 (deformationGradMat (u n) x) 0 α *
          ⟪∇ φ x, e3Basis α⟫_ℝ) atTop
      (𝓝 (-∑ α : Fin 3, ∫ x in (Ω : Set E3),
        W1p.value (y 0) x * Matrix.cofactor3 (deformationGradMat y x) 0 α *
          ⟪∇ φ x, e3Basis α⟫_ℝ)) :=
    (tendsto_finsetSum Finset.univ fun α _ ↦ hRHS_term α).neg
  exact tendsto_nhds_unique hLHS (hRHS.congr fun n ↦ (heq_n n).symm)

end DistributionalIdentities

end W1pVec3

end CalculusOfVariations
