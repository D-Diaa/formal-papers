/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.JacquetShalikaBound.CompleteSymmetricPole
public import PaperLib.NumberTheory.Automorphic.JacquetShalikaBound.LocalRankinEuler
public import PaperLib.NumberTheory.Automorphic.JacquetShalikaBound.Summary
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reproducing-Kernel Finiteness, Parabolic Reduction, and Jacquet–Shalika Edge Nonvanishing

Harish-Chandra's abstract Hilbert–Schmidt reproducing-kernel finiteness engine (LNM 62, 1968,
Ch. I, Lemma 1) and an abstract parabolic constant-term rank-nullity reduction conditioned on
finite-dimensional Levi targets and a cuspidal HS kernel (inspired by LNM 62, Ch. I, Thm. 1) on
the combinatorial standard-parabolic index sets of $\mathrm{GL}_n$ and real $U(p, q)$, together
with Jacquet–Shalika $\mathrm{Re}(s) = 1$ edge nonvanishing and global Euler-product bounds
(Amer. J. Math. 103, 1981).
-/
public section
open scoped Topology BigOperators
open MeasureTheory AutomorphicForm
namespace PaperLib.AutomorphicForm
/-! ### 1. Harish-Chandra's Reproducing-Kernel Finiteness Engine -/
section HarishChandraEngine
variable {X : Type*} [MeasurableSpace X]
/-- Pointwise-$L^2$ reproducing bound on a complex subspace `V` of functions `X → ℂ`. -/
@[expose] def HasPointwiseL2Bound (μ : Measure X) (V : Submodule ℂ (X → ℂ)) (κ : X → ℝ) : Prop :=
  (∀ x : X, 0 ≤ κ x) ∧ Integrable (fun x : X ↦ κ x ^ 2) μ ∧
    (∀ f ∈ V, AEStronglyMeasurable f μ ∧ Integrable (fun x : X ↦ ‖f x‖ ^ 2) μ) ∧
    (∀ f ∈ V, ∀ x : X, ‖f x‖ ≤ κ x * Real.sqrt (∫ y : X, ‖f y‖ ^ 2 ∂μ))
/-- Hilbert–Schmidt reproducing integral kernel on a complex subspace `V` of functions `X → ℂ`. -/
@[expose] def IsHilbertSchmidtReproducingKernel (μ : Measure X) (V : Submodule ℂ (X → ℂ))
    (K : X → X → ℂ) : Prop :=
  (∀ x : X, AEStronglyMeasurable (K x) μ ∧ Integrable (fun y : X ↦ ‖K x y‖ ^ 2) μ) ∧
    Integrable (fun x : X ↦ ∫ y : X, ‖K x y‖ ^ 2 ∂μ) μ ∧
    (∀ f ∈ V, AEStronglyMeasurable f μ ∧ Integrable (fun x : X ↦ ‖f x‖ ^ 2) μ) ∧
    (∀ f ∈ V, ∀ x : X, f x = ∫ y : X, K x y * f y ∂μ)
/-- Squared Hilbert–Schmidt norm `∫ x, ∫ y, ‖K x y‖ ^ 2 ∂μ ∂μ` of an integral kernel `K`. -/
@[expose] noncomputable def hilbertSchmidtNormSq (μ : Measure X) (K : X → X → ℂ) : ℝ :=
  ∫ x : X, ∫ y : X, ‖K x y‖ ^ 2 ∂μ ∂μ
/-- The squared Hilbert–Schmidt norm of the zero kernel is zero. -/
@[simp] theorem hilbertSchmidtNormSq_zero (μ : Measure X) :
    hilbertSchmidtNormSq μ (fun _ _ ↦ (0 : ℂ)) = 0 := by simp [hilbertSchmidtNormSq]
/-- Nonnegativity of `hilbertSchmidtNormSq`. -/
theorem hilbertSchmidtNormSq_nonneg (μ : Measure X) (K : X → X → ℂ) :
    0 ≤ hilbertSchmidtNormSq μ K :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
private lemma integrable_norm_mul_of_sq {μ : Measure X} {f g : X → ℂ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun y ↦ ‖f y‖ ^ 2) μ) (hg2 : Integrable (fun y ↦ ‖g y‖ ^ 2) μ) :
    Integrable (fun y ↦ ‖f y‖ * ‖g y‖) μ :=
  ((hf2.add hg2).div_const 2).mono' (hf.norm.mul hg.norm) (.of_forall fun y ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖f y‖ - ‖g y‖)])
private lemma integrable_star_mul_of_sq {μ : Measure X} {f g : X → ℂ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun y ↦ ‖f y‖ ^ 2) μ) (hg2 : Integrable (fun y ↦ ‖g y‖ ^ 2) μ) :
    Integrable (fun y ↦ star (f y) * g y) μ :=
  (integrable_norm_mul_of_sq hf hg hf2 hg2).mono'
    ((continuous_star.comp_aestronglyMeasurable hf).mul hg)
    (.of_forall fun y ↦ by rw [norm_mul, norm_star])
private lemma integral_norm_mul_le_sqrt_mul_sqrt {μ : Measure X} {f g : X → ℂ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun y ↦ ‖f y‖ ^ 2) μ) (hg2 : Integrable (fun y ↦ ‖g y‖ ^ 2) μ) :
    (∫ y, ‖f y‖ * ‖g y‖ ∂μ) ≤
      Real.sqrt (∫ y, ‖f y‖ ^ 2 ∂μ) * Real.sqrt (∫ y, ‖g y‖ ^ 2 ∂μ) := by
  set A := ∫ y, ‖f y‖ ^ 2 ∂μ; set B := ∫ y, ‖g y‖ ^ 2 ∂μ; set I := ∫ y, ‖f y‖ * ‖g y‖ ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hfg := integrable_norm_mul_of_sq hf hg hf2 hg2
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * I + B := fun t ↦ by
    have hge : 0 ≤ ∫ y, (t ^ 2 * ‖f y‖ ^ 2 - 2 * t * (‖f y‖ * ‖g y‖) + ‖g y‖ ^ 2) ∂μ :=
      integral_nonneg fun y ↦ by change 0 ≤ _; nlinarith [sq_nonneg (t * ‖f y‖ - ‖g y‖)]
    have hsub : Integrable (fun y ↦ t ^ 2 * ‖f y‖ ^ 2 - 2 * t * (‖f y‖ * ‖g y‖)) μ :=
      (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    rwa [integral_add hsub hg2, integral_sub (hf2.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at hge
  have hsq : I ^ 2 ≤ A * B := by
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · suffices I = 0 by simp [this, ← hA0]
      by_contra hne; have hq := hquad ((B + 1) / (2 * I))
      rw [← hA0, mul_zero, zero_sub, show 2 * ((B + 1) / (2 * I)) * I = B + 1 by
        field_simp [(lt_of_le_of_ne hI (Ne.symm hne)).ne']] at hq; linarith
    · have hq := hquad (I / A)
      rw [show (I / A) ^ 2 * A - 2 * (I / A) * I + B = (A * B - I ^ 2) / A by
        field_simp [hApos.ne']; ring, div_nonneg_iff] at hq
      rcases hq with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  exact (Real.sqrt_sq hI).symm.trans_le ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_mul hA B))
/-- **Cauchy–Schwarz Reproducing Estimate**: every Hilbert–Schmidt reproducing kernel `K` on `V`
induces a pointwise-$L^2$ bound with squared $L^2$-integral `hilbertSchmidtNormSq μ K`. -/
theorem hasPointwiseL2Bound_of_hilbertSchmidtKernel {μ : Measure X} {V : Submodule ℂ (X → ℂ)}
    {K : X → X → ℂ} (hK : IsHilbertSchmidtReproducingKernel μ V K) :
    HasPointwiseL2Bound μ V (fun x ↦ Real.sqrt (∫ y, ‖K x y‖ ^ 2 ∂μ)) ∧
      (∫ x, (Real.sqrt (∫ y, ‖K x y‖ ^ 2 ∂μ)) ^ 2 ∂μ) = hilbertSchmidtNormSq μ K := by
  have hsq : (fun x : X ↦ (Real.sqrt (∫ y, ‖K x y‖ ^ 2 ∂μ)) ^ 2) =
      fun x : X ↦ ∫ y, ‖K x y‖ ^ 2 ∂μ :=
    funext fun _ ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  refine ⟨⟨fun _ ↦ Real.sqrt_nonneg _, hsq.symm ▸ hK.2.1, hK.2.2.1, fun f hf x ↦ ?_⟩,
    by rw [hsq, hilbertSchmidtNormSq]⟩
  rw [hK.2.2.2 f hf x]
  exact (norm_integral_le_integral_norm _).trans ((by simp_rw [norm_mul] :
    (∫ y, ‖K x y * f y‖ ∂μ) = ∫ y, ‖K x y‖ * ‖f y‖ ∂μ).trans_le
    (integral_norm_mul_le_sqrt_mul_sqrt (hK.1 x).1 (hK.2.2.1 f hf).1 (hK.1 x).2 (hK.2.2.1 f hf).2))
private noncomputable def l2Pairing (μ : Measure X) (f g : X → ℂ) : ℂ := ∫ y, star (f y) * g y ∂μ
private lemma l2Pairing_self {μ : Measure X} (f : X → ℂ) :
    l2Pairing μ f f = ((∫ y : X, ‖f y‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [l2Pairing, show (fun y : X ↦ star (f y) * f y) = fun y ↦ ((‖f y‖ ^ 2 : ℝ) : ℂ) by
    ext y; rw [RCLike.star_def, mul_comm, RCLike.mul_conj]; norm_cast]; exact integral_ofReal
private lemma l2Pairing_conj_symm {μ : Measure X} (f g : X → ℂ) :
    star (l2Pairing μ f g) = l2Pairing μ g f := by
  rw [l2Pairing, l2Pairing, RCLike.star_def, ← integral_conj]
  exact integral_congr_ae (.of_forall fun _ ↦ by
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm])
private lemma l2Pairing_smul_right {μ : Measure X} (c : ℂ) (f g : X → ℂ) :
    l2Pairing μ f (c • g) = c * l2Pairing μ f g := by
  rw [l2Pairing, l2Pairing, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
private lemma l2Pairing_smul_left {μ : Measure X} (c : ℂ) (f g : X → ℂ) :
    l2Pairing μ (c • f) g = star c * l2Pairing μ f g := by
  rw [← l2Pairing_conj_symm g, l2Pairing_smul_right, star_mul', l2Pairing_conj_symm]
private lemma l2Pairing_sum_right {ι : Type*} (s : Finset ι) {μ : Measure X}
    {V : Submodule ℂ (X → ℂ)} {κ : X → ℝ} (hV : HasPointwiseL2Bound μ V κ)
    {f : X → ℂ} (hf : f ∈ V) (g : ι → V) :
    l2Pairing μ f (∑ i ∈ s, (g i : X → ℂ)) = ∑ i ∈ s, l2Pairing μ f (g i : X → ℂ) := by
  simp_rw [l2Pairing]
  rw [← integral_finsetSum s fun i _ ↦
    integrable_star_mul_of_sq (hV.2.2.1 f hf).1 (hV.2.2.1 (g i).1 (g i).2).1
      (hV.2.2.1 f hf).2 (hV.2.2.1 (g i).1 (g i).2).2]
  exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [Finset.sum_apply, Finset.mul_sum])
private lemma exists_orthonormal_of_linearIndependent {μ : Measure X} {V : Submodule ℂ (X → ℂ)}
    {κ : X → ℝ} (hV : HasPointwiseL2Bound μ V κ) {m : ℕ} (v : Fin m → V)
    (hv : LinearIndependent ℂ v) :
    ∃ u : Fin m → V,
      (∀ i j : Fin m, l2Pairing μ (u i).1 (u j).1 = if i = j then 1 else 0) ∧
        Submodule.span ℂ (Set.range u) ≤ Submodule.span ℂ (Set.range v) := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨u₀, hu₀_orth, hu₀_span⟩ :=
      ih (Fin.init v) (hv.comp Fin.castSucc (Fin.castSucc_injective k))
    let proj : V := ∑ j : Fin k, l2Pairing μ (u₀ j).1 (v (Fin.last k)).1 • u₀ j
    let w : V := v (Fin.last k) - proj
    have hproj_mem : proj ∈ Submodule.span ℂ (Set.range u₀) :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hw_ne : w ≠ 0 := fun hw0 ↦ (linearIndependent_iff_notMem_span.mp hv (Fin.last k))
      (Submodule.span_mono (by
        rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, ⟨Set.mem_univ _, Fin.castSucc_ne_last j⟩, rfl⟩)
        (hu₀_span ((sub_eq_zero.mp hw0).symm ▸ hproj_mem)))
    have hw_orth : ∀ j : Fin k, l2Pairing μ (u₀ j).1 w.1 = 0 := fun j ↦ by
      have hint : ∀ f g : V, Integrable (fun y ↦ star (f.1 y) * g.1 y) μ := fun f g ↦
        integrable_star_mul_of_sq (hV.2.2.1 _ f.2).1 (hV.2.2.1 _ g.2).1
          (hV.2.2.1 _ f.2).2 (hV.2.2.1 _ g.2).2
      have hsub : l2Pairing μ (u₀ j).1 w.1 =
          l2Pairing μ (u₀ j).1 (v (Fin.last k)).1 - l2Pairing μ (u₀ j).1 proj.1 := by
        rw [l2Pairing, l2Pairing, l2Pairing, ← integral_sub (hint _ _) (hint _ _)]
        exact integral_congr_ae (.of_forall fun y ↦ mul_sub _ _ _)
      rw [hsub, show proj.1 = ∑ r : Fin k,
          ((l2Pairing μ (u₀ r).1 (v (Fin.last k)).1 • u₀ r : V) : X → ℂ) by simp [proj],
        l2Pairing_sum_right Finset.univ hV (u₀ j).2, Finset.sum_eq_single j]
      · simp [SetLike.val_smul, l2Pairing_smul_right, hu₀_orth j j]
      · exact fun r _ hrj ↦ by simp [SetLike.val_smul, l2Pairing_smul_right, hu₀_orth j r, hrj.symm]
      · exact fun h ↦ absurd (Finset.mem_univ j) h
    have hnorm_pos : 0 < ∫ y : X, ‖w.1 y‖ ^ 2 ∂μ :=
      lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun heq ↦
        hw_ne (Subtype.ext (funext fun x ↦ by
          have hle := hV.2.2.2 w.1 w.2 x; rw [← heq, Real.sqrt_zero, mul_zero] at hle
          exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))))
    set c : ℝ := Real.sqrt (∫ y : X, ‖w.1 y‖ ^ 2 ∂μ)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hnorm_pos
    let uLast : V := ((c⁻¹ : ℝ) : ℂ) • w; let u : Fin (k + 1) → V := Fin.snoc u₀ uLast
    have huLast_orth : ∀ j : Fin k, l2Pairing μ (u₀ j).1 uLast.1 = 0 := fun j ↦ by
      change l2Pairing μ _ (((c⁻¹ : ℝ) : ℂ) • w.1) = 0
      rw [l2Pairing_smul_right, hw_orth j, mul_zero]
    have huLast_self : l2Pairing μ uLast.1 uLast.1 = 1 := by
      have hsq : c ^ 2 = ∫ y : X, ‖w.1 y‖ ^ 2 ∂μ := Real.sq_sqrt hnorm_pos.le
      change l2Pairing μ (((c⁻¹ : ℝ) : ℂ) • w.1) (((c⁻¹ : ℝ) : ℂ) • w.1) = 1
      rw [l2Pairing_smul_left, l2Pairing_smul_right, RCLike.star_def, Complex.conj_ofReal,
        l2Pairing_self, ← hsq]; norm_cast; field_simp [hc_pos.ne']
    have hu0_v : Submodule.span ℂ (Set.range u₀) ≤ Submodule.span ℂ (Set.range v) :=
      hu₀_span.trans (Submodule.span_mono (by rintro _ ⟨r, rfl⟩; exact ⟨r.castSucc, rfl⟩))
    refine ⟨u, fun i j ↦ Fin.lastCases (Fin.lastCases (by simp [u, huLast_self]) (fun j' ↦ by
        simp only [u, Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j').symm, ↓reduceIte]
        exact star_eq_zero.mp (by rw [l2Pairing_conj_symm, huLast_orth j'])) j) (fun i' ↦
        Fin.lastCases (by
          simp only [u, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last i', ↓reduceIte]
          exact huLast_orth i') (fun j' ↦ by simp [u, hu₀_orth i' j']) j) i,
      Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ Fin.lastCases (by
        simp only [u, Fin.snoc_last]; exact Submodule.smul_mem _ _
          (Submodule.sub_mem _ (Submodule.subset_span ⟨Fin.last k, rfl⟩) (hu0_v hproj_mem)))
        (fun j ↦ by simpa [u] using hu0_v (Submodule.subset_span ⟨j, rfl⟩)) i⟩
/-- **Pointwise Bergman-Kernel Bessel Bound** (Harish-Chandra, LNM 62, Ch. I, §2, Lemma 1). -/
theorem sum_norm_sq_le_of_orthonormal {μ : Measure X} {V : Submodule ℂ (X → ℂ)} {κ : X → ℝ}
    (hV : HasPointwiseL2Bound μ V κ) {m : ℕ} (u : Fin m → V)
    (horth : ∀ i j : Fin m, ∫ y : X, star ((u i : X → ℂ) y) * (u j : X → ℂ) y ∂μ =
      if i = j then 1 else 0) (x : X) :
    ∑ j : Fin m, ‖(u j : X → ℂ) x‖ ^ 2 ≤ κ x ^ 2 := by
  let f : Fin m → V := fun j ↦ star ((u j).1 x) • u j; let g : V := ∑ j : Fin m, f j
  set S : ℝ := ∑ j : Fin m, ‖(u j).1 x‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcoe : (g : X → ℂ) = ∑ j : Fin m, (f j : X → ℂ) := by simp [g]
  have hgx : g.1 x = (S : ℂ) := by
    rw [hcoe, Finset.sum_apply, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change star ((u j).1 x) * (u j).1 x = ((‖(u j).1 x‖ ^ 2 : ℝ) : ℂ)
    rw [RCLike.star_def, mul_comm, RCLike.mul_conj]; norm_cast
  have hpair : l2Pairing μ g.1 g.1 = (S : ℂ) := by
    have hleft : l2Pairing μ g.1 g.1 = ∑ i : Fin m, l2Pairing μ (f i).1 g.1 := star_injective (by
      rw [l2Pairing_conj_symm, show l2Pairing μ g.1 g.1 = l2Pairing μ g.1 (∑ i : Fin m, (f i).1)
        from congrArg (l2Pairing μ g.1) hcoe, l2Pairing_sum_right Finset.univ hV g.2 f, star_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (l2Pairing_conj_symm (f i).1 g.1).symm)
    rw [hleft, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcoe, l2Pairing_sum_right Finset.univ hV (f i).2 f, Finset.sum_eq_single i]
    · simp only [f, SetLike.val_smul, l2Pairing_smul_left, l2Pairing_smul_right, star_star]
      rw [show l2Pairing μ (u i).1 (u i).1 = 1 by simpa [l2Pairing] using horth i i, mul_one,
        RCLike.star_def, mul_comm, RCLike.mul_conj]; norm_cast
    · exact fun j _ hji ↦ by
        simp [f, SetLike.val_smul, l2Pairing_smul_left, l2Pairing_smul_right,
          show l2Pairing μ (u i).1 (u j).1 = 0 by simpa [l2Pairing, hji.symm] using horth i j]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  have hbound := hV.2.2.2 g.1 g.2 x
  have hint_eq : (∫ y : X, ‖g.1 y‖ ^ 2 ∂μ) = S := by
    have h := congrArg Complex.re (l2Pairing_self (μ := μ) g.1)
    rw [hpair, Complex.ofReal_re, Complex.ofReal_re] at h; exact h.symm
  rw [hgx, hint_eq, Complex.norm_real, Real.norm_of_nonneg hS_nn] at hbound
  rcases eq_or_lt_of_le hS_nn with hS0 | hSpos
  · exact hS0 ▸ sq_nonneg (κ x)
  · exact (Real.sq_sqrt hS_nn).symm ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (le_of_mul_le_mul_right (by rwa [Real.mul_self_sqrt hS_nn]) (Real.sqrt_pos.mpr hSpos)) 2
/-- **Quantitative Cardinality Bound on Linearly Independent Families**. -/
theorem card_le_integral_of_linearIndependent {μ : Measure X} {V : Submodule ℂ (X → ℂ)}
    {κ : X → ℝ} (hV : HasPointwiseL2Bound μ V κ) {m : ℕ} (v : Fin m → V)
    (hv : LinearIndependent ℂ v) : (m : ℝ) ≤ ∫ x : X, κ x ^ 2 ∂μ := by
  obtain ⟨u, hu_orth, -⟩ := exists_orthonormal_of_linearIndependent hV v hv
  have hmono := integral_mono
    (integrable_finsetSum Finset.univ fun j _ ↦ (hV.2.2.1 (u j).1 (u j).2).2)
    hV.2.1 (sum_norm_sq_le_of_orthonormal hV u hu_orth)
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hV.2.2.1 (u j).1 (u j).2).2] at hmono
  have hterm : ∀ j : Fin m, (∫ x : X, ‖(u j).1 x‖ ^ 2 ∂μ) = 1 := fun j ↦ by
    have h1 := congrArg Complex.re (l2Pairing_self (μ := μ) (u j).1)
    simp only [hu_orth j j, ↓reduceIte, Complex.one_re, Complex.ofReal_re] at h1; exact h1.symm
  simpa [hterm] using hmono
private lemma finiteDimensional_and_finrank_le_of_linIndep_bound {W : Type*}
    [AddCommGroup W] [Module ℂ W] {N : ℕ}
    (hN : ∀ (m : ℕ) (v : Fin m → W), LinearIndependent ℂ v → m ≤ N) :
    FiniteDimensional ℂ W ∧ Module.finrank ℂ W ≤ N := by
  classical
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun m ↦ ∃ v : Fin m → W, LinearIndependent ℂ v
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), ⟨Fin.elim0, linearIndependent_empty_type⟩⟩⟩
  let d : ℕ := S.max' hS_ne; have hd_mem : d ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hd_mem).2
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := eq_top_iff.mpr fun w _ ↦ by
    by_contra hw; have := Finset.le_max' S (d + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hN _ _ (hv.finCons hw))), ⟨_, hv.finCons hw⟩⟩)
    omega
  let b : Module.Basis (Fin d) ℂ W := Module.Basis.mk hv (by rw [hspan])
  exact ⟨Module.Finite.of_basis b, by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hd_mem).1)⟩
/-- **Harish-Chandra Pointwise-$L^2$ Finiteness Theorem** (LNM 62, Ch. I, §2, Lemma 1). -/
theorem finiteDimensional_of_pointwiseL2Bound {μ : Measure X} {V : Submodule ℂ (X → ℂ)}
    {κ : X → ℝ} (hV : HasPointwiseL2Bound μ V κ) :
    FiniteDimensional ℂ V ∧ Module.finrank ℂ V ≤ Nat.floor (∫ x : X, κ x ^ 2 ∂μ) :=
  finiteDimensional_and_finrank_le_of_linIndep_bound fun _ v hv ↦
    Nat.le_floor (card_le_integral_of_linearIndependent hV v hv)
/-- **Harish-Chandra Hilbert–Schmidt Reproducing Kernel Theorem** (LNM 62, Ch. I, §3). -/
theorem finiteDimensional_of_hilbertSchmidtKernel {μ : Measure X} {V : Submodule ℂ (X → ℂ)}
    {K : X → X → ℂ} (hK : IsHilbertSchmidtReproducingKernel μ V K) :
    FiniteDimensional ℂ V ∧ Module.finrank ℂ V ≤ Nat.floor (hilbertSchmidtNormSq μ K) := by
  obtain ⟨hb, hint⟩ := hasPointwiseL2Bound_of_hilbertSchmidtKernel hK
  simpa only [hint] using finiteDimensional_of_pointwiseL2Bound hb
end HarishChandraEngine
/-! ### 2. Abstract Parabolic Constant-Term Reduction on $\mathrm{GL}_n$ and Real $U(p, q)$ -/
section AutomorphicSpaces
section GeneralParabolics
variable {X : Type*} {P : Type*}
variable {LeviSpace : P → Type*} [∀ p : P, AddCommGroup (LeviSpace p)]
  [∀ p : P, Module ℂ (LeviSpace p)]
/-- Abstract cuspidal subspace `V₀ ≤ V` cut out as the joint kernel of linear maps
`constTerm p : V →ₗ[ℂ] LeviSpace p` over an index type `P` of proper standard parabolics. -/
@[expose] def cuspForms (V : Submodule ℂ (X → ℂ)) (constTerm : ∀ p : P, V →ₗ[ℂ] LeviSpace p) :
    Submodule ℂ (X → ℂ) :=
  Submodule.map V.subtype (⨅ p : P, LinearMap.ker (constTerm p))
/-- Every cusp form belongs to the ambient automorphic space `V`. -/
@[simp] theorem cuspForms_le (V : Submodule ℂ (X → ℂ))
    (constTerm : ∀ p : P, V →ₗ[ℂ] LeviSpace p) : cuspForms V constTerm ≤ V :=
  fun _ ⟨g, _, hg⟩ ↦ hg ▸ g.2
/-- Membership characterization of `cuspForms`. -/
theorem mem_cuspForms_iff (V : Submodule ℂ (X → ℂ))
    (constTerm : ∀ p : P, V →ₗ[ℂ] LeviSpace p) {f : X → ℂ} :
    f ∈ cuspForms V constTerm ↔ ∃ hf : f ∈ V, ∀ p : P, constTerm p ⟨f, hf⟩ = 0 :=
  ⟨fun ⟨⟨_, hg⟩, hker, h⟩ ↦
      h ▸ ⟨hg, fun p ↦ LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hker p)⟩,
   fun ⟨hf, h0⟩ ↦
      ⟨⟨f, hf⟩, (Submodule.mem_iInf _).mpr fun p ↦ LinearMap.mem_ker.mpr (h0 p), rfl⟩⟩
/-- When `P` is empty (cocompact or definite groups), `cuspForms V constTerm = V`. -/
theorem cuspForms_eq_of_isEmpty [IsEmpty P] (V : Submodule ℂ (X → ℂ))
    (constTerm : ∀ p : P, V →ₗ[ℂ] LeviSpace p) : cuspForms V constTerm = V :=
  le_antisymm (cuspForms_le V constTerm) fun _ hf ↦ (mem_cuspForms_iff V constTerm).mpr
    ⟨hf, isEmptyElim⟩
/-- Abstract cuspidal finite-dimensionality from a Hilbert–Schmidt reproducing kernel. -/
theorem cuspForms_finiteDimensional [MeasurableSpace X] {μ : Measure X}
    (V : Submodule ℂ (X → ℂ)) (constTerm : ∀ p : P, V →ₗ[ℂ] LeviSpace p) {K : X → X → ℂ}
    (hK : IsHilbertSchmidtReproducingKernel μ (cuspForms V constTerm) K) :
    FiniteDimensional ℂ (cuspForms V constTerm) ∧
      Module.finrank ℂ (cuspForms V constTerm) ≤ Nat.floor (hilbertSchmidtNormSq μ K) :=
  finiteDimensional_of_hilbertSchmidtKernel hK
/-- **Abstract Parabolic Constant-Term Rank-Nullity Reduction** (inspired by Harish-Chandra,
LNM 62, 1968, Ch. I, Thm. 1): conditioned on finite-dimensional Levi targets and a cuspidal
Hilbert–Schmidt reproducing kernel, `V` is finite-dimensional with an explicit rank bound. -/
theorem automorphicForms_finiteDimensional [MeasurableSpace X] {μ : Measure X} [Fintype P]
    [∀ p : P, FiniteDimensional ℂ (LeviSpace p)] (V : Submodule ℂ (X → ℂ))
    (constTerm : ∀ p : P, V →ₗ[ℂ] LeviSpace p) {K : X → X → ℂ}
    (hK : IsHilbertSchmidtReproducingKernel μ (cuspForms V constTerm) K) :
    FiniteDimensional ℂ V ∧
      Module.finrank ℂ V ≤ Nat.floor (hilbertSchmidtNormSq μ K) +
        ∑ p : P, Module.finrank ℂ (LeviSpace p) := by
  obtain ⟨_, hcusp_rank⟩ := cuspForms_finiteDimensional V constTerm hK
  let totalCT : V →ₗ[ℂ] (∀ p : P, LeviSpace p) := LinearMap.pi constTerm
  have hker_eq : LinearMap.ker totalCT = ⨅ p : P, LinearMap.ker (constTerm p) := by
    ext f; simp [totalCT, Submodule.mem_iInf, funext_iff]
  let eKer : LinearMap.ker totalCT ≃ₗ[ℂ] cuspForms V constTerm :=
    (LinearEquiv.ofEq _ _ hker_eq).trans
      (Submodule.equivMapOfInjective V.subtype Subtype.val_injective _)
  have : FiniteDimensional ℂ (LinearMap.ker totalCT) := Module.Finite.equiv eKer.symm
  have : FiniteDimensional ℂ (∀ p : P, LeviSpace p) := Module.Finite.pi
  have : FiniteDimensional ℂ (V ⧸ LinearMap.ker totalCT) :=
    Module.Finite.equiv totalCT.quotKerEquivRange.symm
  have hforms_fin : FiniteDimensional ℂ V :=
    Module.Finite.of_submodule_quotient (LinearMap.ker totalCT)
  have hker_rank := eKer.finrank_eq
  have hrange_le : Module.finrank ℂ (LinearMap.range totalCT) ≤
      ∑ p : P, Module.finrank ℂ (LeviSpace p) :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_pi_fintype ℂ)
  have hadd := LinearMap.finrank_range_add_finrank_ker totalCT; exact ⟨hforms_fin, by omega⟩
end GeneralParabolics
/-- Combinatorial index type of proper standard parabolic subgroups of $\mathrm{GL}_n$. -/
@[expose] def ProperParabolicGL (n : ℕ) : Type := {I : Finset (Fin (n - 1)) // I ≠ Finset.univ}
/-- Finite-type structure on `ProperParabolicGL n`. -/
instance instFintypeProperParabolicGL (n : ℕ) : Fintype (ProperParabolicGL n) :=
  inferInstanceAs (Fintype {I : Finset (Fin (n - 1)) // I ≠ Finset.univ})
/-- Exact count of proper standard parabolics of $\mathrm{GL}_n$ (with $\mathbb{N}$-truncated
subtraction `0 - 1 = 0`, matching `2 ^ (n - 1) - 1` for `1 ≤ n` and `0` at `n = 0`). -/
@[simp] theorem card_properParabolicGL (n : ℕ) :
    Fintype.card (ProperParabolicGL n) = 2 ^ (n - 1) - 1 := by
  classical
  change Fintype.card {I : Finset (Fin (n - 1)) // I ≠ Finset.univ} = 2 ^ (n - 1) - 1
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_finset, Fintype.card_fin]
/-- Combinatorial index type of proper standard parabolics of real $U(p, q)$. -/
@[expose] def ProperParabolicUnitary (p q : ℕ) : Type :=
  {I : Finset (Fin (min p q)) // I ≠ Finset.univ}
/-- Finite-type structure on `ProperParabolicUnitary p q`. -/
instance instFintypeProperParabolicUnitary (p q : ℕ) : Fintype (ProperParabolicUnitary p q) :=
  inferInstanceAs (Fintype {I : Finset (Fin (min p q)) // I ≠ Finset.univ})
/-- Exact count of proper standard parabolics of real $U(p, q)$. -/
@[simp] theorem card_properParabolicUnitary (p q : ℕ) :
    Fintype.card (ProperParabolicUnitary p q) = 2 ^ (min p q) - 1 := by
  classical
  change Fintype.card {I : Finset (Fin (min p q)) // I ≠ Finset.univ} = 2 ^ (min p q) - 1
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_finset, Fintype.card_fin]
/-- A totally definite unitary group $U(n) = U(n, 0)$ has no proper standard parabolics. -/
instance instIsEmptyProperParabolicUnitaryZero (n : ℕ) : IsEmpty (ProperParabolicUnitary n 0) :=
  ⟨fun ⟨_, hne⟩ ↦ hne (by ext x; exact Fin.elim0 (x.cast (Nat.min_zero n)))⟩
/-- Specialization of the abstract parabolic reduction to the $\mathrm{GL}_n$ index set. -/
theorem glN_automorphicForms_finiteDimensional (n : ℕ) {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {LeviSpace : ProperParabolicGL n → Type*} [∀ p, AddCommGroup (LeviSpace p)]
    [∀ p, Module ℂ (LeviSpace p)] [∀ p, FiniteDimensional ℂ (LeviSpace p)]
    (V : Submodule ℂ (X → ℂ)) (constTerm : ∀ p : ProperParabolicGL n, V →ₗ[ℂ] LeviSpace p)
    {K : X → X → ℂ} (hK : IsHilbertSchmidtReproducingKernel μ (cuspForms V constTerm) K) :
    FiniteDimensional ℂ V ∧
      Module.finrank ℂ V ≤ Nat.floor (hilbertSchmidtNormSq μ K) +
        ∑ p : ProperParabolicGL n, Module.finrank ℂ (LeviSpace p) :=
  automorphicForms_finiteDimensional V constTerm hK
/-- Specialization of the abstract parabolic reduction to the real $U(p, q)$ index set. -/
theorem unitary_automorphicForms_finiteDimensional (p q : ℕ) {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {LeviSpace : ProperParabolicUnitary p q → Type*}
    [∀ r, AddCommGroup (LeviSpace r)] [∀ r, Module ℂ (LeviSpace r)]
    [∀ r, FiniteDimensional ℂ (LeviSpace r)]
    (V : Submodule ℂ (X → ℂ)) (constTerm : ∀ r : ProperParabolicUnitary p q, V →ₗ[ℂ] LeviSpace r)
    {K : X → X → ℂ} (hK : IsHilbertSchmidtReproducingKernel μ (cuspForms V constTerm) K) :
    FiniteDimensional ℂ V ∧
      Module.finrank ℂ V ≤ Nat.floor (hilbertSchmidtNormSq μ K) +
        ∑ r : ProperParabolicUnitary p q, Module.finrank ℂ (LeviSpace r) :=
  automorphicForms_finiteDimensional V constTerm hK
/-- Specialization to totally definite $U(n, 0)$: emptiness of `ProperParabolicUnitary n 0`
forces `cuspForms V constTerm = V` and removes the Levi finiteness hypothesis. -/
theorem definiteUnitary_automorphicForms_finiteDimensional (n : ℕ) {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {LeviSpace : ProperParabolicUnitary n 0 → Type*}
    [∀ r, AddCommGroup (LeviSpace r)] [∀ r, Module ℂ (LeviSpace r)]
    (V : Submodule ℂ (X → ℂ)) (constTerm : ∀ r : ProperParabolicUnitary n 0, V →ₗ[ℂ] LeviSpace r)
    {K : X → X → ℂ} (hK : IsHilbertSchmidtReproducingKernel μ (cuspForms V constTerm) K) :
    cuspForms V constTerm = V ∧
      FiniteDimensional ℂ V ∧ Module.finrank ℂ V ≤ Nat.floor (hilbertSchmidtNormSq μ K) := by
  have : ∀ r : ProperParabolicUnitary n 0, FiniteDimensional ℂ (LeviSpace r) := isEmptyElim
  exact ⟨cuspForms_eq_of_isEmpty V constTerm, by
    simpa [Finset.sum_eq_zero (fun r _ ↦ isEmptyElim r)] using
      unitary_automorphicForms_finiteDimensional n 0 V constTerm hK⟩
end AutomorphicSpaces
/-! ### 3. Global Rankin–Selberg Euler-Product Convergence and Isobaric Lifting -/
section GlobalRankinEuler
/-- Degree-`(r + 1)` logarithmic Newton power-sum term of `localRankinEulerS n m q α β s`. -/
@[expose] noncomputable def localRankinLogTerm (n m : ℕ) (q : ℝ) (α : Fin n → ℂ) (β : Fin m → ℂ)
    (s : ℂ) (r : ℕ) : ℂ :=
  satakeNewtonPowerSum n α (r + 1) * satakeNewtonPowerSum m β (r + 1) *
    ((q : ℂ) ^ (-s)) ^ (r + 1) / ((r + 1 : ℕ) : ℂ)
/-- Local Rankin–Selberg logarithmic Euler series. -/
@[expose] noncomputable def localRankinLogSum (n m : ℕ) (q : ℝ) (α : Fin n → ℂ) (β : Fin m → ℂ)
    (s : ℂ) : ℂ :=
  ∑' r : ℕ, localRankinLogTerm n m q α β s r
/-- Nonnegative real local self-Rankin–Selberg logarithmic energy at real `σ`. -/
@[expose] noncomputable def localSelfRankinEnergy (n : ℕ) (q : ℝ) (α : Fin n → ℂ) (σ : ℝ) : ℝ :=
  ∑' r : ℕ, ‖satakeNewtonPowerSum n α (r + 1)‖ ^ 2 * (q ^ (-σ)) ^ (r + 1) / ((r + 1 : ℕ) : ℝ)
/-- Nonnegativity of `localSelfRankinEnergy` for `0 ≤ q`. -/
theorem localSelfRankinEnergy_nonneg (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (α : Fin n → ℂ) (σ : ℝ) :
    0 ≤ localSelfRankinEnergy n q α σ :=
  tsum_nonneg fun r ↦ div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (Real.rpow_nonneg hq _) _))
    (Nat.cast_nonneg (r + 1))
private lemma summable_self_energy_term {n : ℕ} {q : ℝ} (hq : 1 < q) {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q) {σ : ℝ} (hσ : 1 ≤ σ) :
    Summable fun r : ℕ ↦ ‖satakeNewtonPowerSum n α (r + 1)‖ ^ 2 *
      (q ^ (-σ)) ^ (r + 1) / ((r + 1 : ℕ) : ℝ) := by
  have hsummC := (localRankinEulerS_eq_exp_tsum_powerSum_of_jacquetShalika hq hα
    (β := conjSatake n α) (fun j ↦ by simpa only [norm_conjSatake_apply] using hα j)
    (by simpa using hσ : 1 ≤ (σ : ℂ).re)).1
  have hcpow : (q : ℂ) ^ (-(σ : ℂ)) = ((q ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_cpow (zero_lt_one.trans hq).le]
  exact Complex.summable_ofReal.mp (hsummC.congr fun r ↦ by
    rw [satakeNewtonPowerSum_mul_conjSatake, hcpow]; push_cast; rfl)
/-- Exponential of `localRankinLogSum` recovers `localRankinEulerS` across `1 ≤ s.re`. -/
theorem exp_localRankinLogSum_eq_localRankinEulerS {n m : ℕ} {q : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) :
    Complex.exp (localRankinLogSum n m q α β s) = localRankinEulerS n m q α β s :=
  (localRankinEulerS_eq_exp_tsum_powerSum_of_jacquetShalika hq hα hβ hs).2.symm
/-- Pointwise Cauchy–Schwarz dominance of `localRankinLogSum` by local self-energies. -/
theorem norm_localRankinLogSum_le_energy_avg {n m : ℕ} {q : ℝ} {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) :
    Summable (fun r : ℕ ↦ ‖localRankinLogTerm n m q α β s r‖) ∧
      ‖localRankinLogSum n m q α β s‖ ≤
        (localSelfRankinEnergy n q α s.re + localSelfRankinEnergy m q β s.re) / 2 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have ha := summable_self_energy_term hq hα hs; have hb := summable_self_energy_term hq hβ hs
  have hdom := (ha.add hb).div_const 2
  have hle : ∀ r : ℕ, ‖localRankinLogTerm n m q α β s r‖ ≤
      (‖satakeNewtonPowerSum n α (r + 1)‖ ^ 2 * (q ^ (-s.re)) ^ (r + 1) / ((r + 1 : ℕ) : ℝ) +
        ‖satakeNewtonPowerSum m β (r + 1)‖ ^ 2 * (q ^ (-s.re)) ^ (r + 1) / ((r + 1 : ℕ) : ℝ)) /
        2 := fun r ↦ by
    rw [localRankinLogTerm, norm_div, norm_mul, norm_mul, norm_pow,
      Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re, Complex.norm_natCast]
    have ham : ‖satakeNewtonPowerSum n α (r + 1)‖ * ‖satakeNewtonPowerSum m β (r + 1)‖ ≤
        (‖satakeNewtonPowerSum n α (r + 1)‖ ^ 2 + ‖satakeNewtonPowerSum m β (r + 1)‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg
        (‖satakeNewtonPowerSum n α (r + 1)‖ - ‖satakeNewtonPowerSum m β (r + 1)‖)]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ham
      (pow_nonneg (Real.rpow_nonneg hq0.le _) _)) (Nat.cast_nonneg _)).trans_eq (by ring)
  have hns : Summable fun r ↦ ‖localRankinLogTerm n m q α β s r‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hdom
  refine ⟨hns, (norm_tsum_le_tsum_norm hns).trans ?_⟩
  have hts := hns.tsum_le_tsum hle hdom; rwa [tsum_div_const, ha.tsum_add hb] at hts
/-- Explicit geometric upper bound on `localSelfRankinEnergy` under `‖α i‖ ≤ q ^ θ` (`2 θ < σ`). -/
theorem localSelfRankinEnergy_le_of_bound {n : ℕ} {q θ σ : ℝ} (hq : 1 < q)
    {α : Fin n → ℂ} (hα : ∀ i : Fin n, ‖α i‖ ≤ q ^ θ) (hσ : 2 * θ < σ) :
    localSelfRankinEnergy n q α σ ≤
      (n : ℝ) ^ 2 * q ^ (2 * θ - σ) / (1 - q ^ (2 * θ - σ)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; set ρ : ℝ := q ^ (2 * θ - σ)
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hq0.le _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have hdom := (summable_geometric_of_lt_one hρ0 hρ1).mul_left ((n : ℝ) ^ 2 * ρ)
  have hle : ∀ r : ℕ, ‖satakeNewtonPowerSum n α (r + 1)‖ ^ 2 *
      (q ^ (-σ)) ^ (r + 1) / ((r + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * ρ * ρ ^ r := fun r ↦ by
    have hps : ‖satakeNewtonPowerSum n α (r + 1)‖ ≤ (n : ℝ) * (q ^ θ) ^ (r + 1) := by
      calc ‖∑ i : Fin n, (α i) ^ (r + 1)‖ ≤ ∑ i : Fin n, ‖(α i) ^ (r + 1)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, (q ^ θ) ^ (r + 1) := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hα i) _
        _ = _ := by simp
    have hsq : ‖satakeNewtonPowerSum n α (r + 1)‖ ^ 2 ≤ (n : ℝ) ^ 2 * ((q ^ θ) ^ 2) ^ (r + 1) :=
      (pow_le_pow_left₀ (norm_nonneg _) hps 2).trans_eq (by ring)
    have hqpow : (q ^ θ) ^ 2 * q ^ (-σ) = ρ := by
      rw [sq, ← Real.rpow_add hq0, ← Real.rpow_add hq0]; congr 1; ring
    have hnum : ‖satakeNewtonPowerSum n α (r + 1)‖ ^ 2 * (q ^ (-σ)) ^ (r + 1) ≤
        (n : ℝ) ^ 2 * ρ * ρ ^ r :=
      (mul_le_mul_of_nonneg_right hsq (pow_nonneg (Real.rpow_nonneg hq0.le _) _)).trans_eq
        (by rw [mul_assoc, ← mul_pow, hqpow, pow_succ']; ring)
    exact (div_le_self (mul_nonneg (sq_nonneg _) (pow_nonneg (Real.rpow_nonneg hq0.le _) _))
      (by exact_mod_cast Nat.succ_pos r)).trans hnum
  exact (Summable.of_nonneg_of_le (fun r ↦ div_nonneg (mul_nonneg (sq_nonneg _)
      (pow_nonneg (Real.rpow_nonneg hq0.le _) _)) (Nat.cast_nonneg _)) hle hdom
    |>.tsum_le_tsum hle hdom).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv])
/-- Global unramified Rankin–Selberg logarithmic Euler sum outside `S`. -/
@[expose] noncomputable def globalRankinLog {ι : Type*} {S₁ S₂ : Finset ι} {n m : ℕ}
    (F₁ : UnramifiedMirabolicFamily ι S₁ n) (F₂ : UnramifiedMirabolicFamily ι S₂ m)
    (S : Finset ι) (s : ℂ) : ℂ :=
  ∑' v : {v : ι // v ∉ S}, localRankinLogSum (n + 1) (m + 1) (F₁.q v.1)
    (F₁.satake v.1) (F₂.satake v.1) s
/-- Global unramified Rankin–Selberg Euler product `exp (globalRankinLog F₁ F₂ S s)`. -/
@[expose] noncomputable def globalRankinEulerS {ι : Type*} {S₁ S₂ : Finset ι} {n m : ℕ}
    (F₁ : UnramifiedMirabolicFamily ι S₁ n) (F₂ : UnramifiedMirabolicFamily ι S₂ m)
    (S : Finset ι) (s : ℂ) : ℂ := Complex.exp (globalRankinLog F₁ F₂ S s)
/-- Global contragredient-conjugated Rankin–Selberg Euler product `L^S(s, conj F₁ × conj F₂)`. -/
@[expose] noncomputable def globalConjRankinEulerS {ι : Type*} {S₁ S₂ : Finset ι} {n m : ℕ}
    (F₁ : UnramifiedMirabolicFamily ι S₁ n) (F₂ : UnramifiedMirabolicFamily ι S₂ m)
    (S : Finset ι) (s : ℂ) : ℂ :=
  Complex.exp (∑' v : {v : ι // v ∉ S}, localRankinLogSum (n + 1) (m + 1) (F₁.q v.1)
    (conjSatake (n + 1) (F₁.satake v.1)) (conjSatake (m + 1) (F₂.satake v.1)) s)
/-- Global contragredient self-Rankin–Selberg Euler product `L^S(s, F × conj F)`. -/
@[expose] noncomputable def globalSelfRankinEulerS {ι : Type*} {S₀ : Finset ι} {n : ℕ}
    (F : UnramifiedMirabolicFamily ι S₀ n) (S : Finset ι) (s : ℂ) : ℂ :=
  Complex.exp (∑' v : {v : ι // v ∉ S}, localRankinLogSum (n + 1) (n + 1) (F.q v.1)
    (F.satake v.1) (conjSatake (n + 1) (F.satake v.1)) s)
/-- Unfolding formula for `globalSelfRankinEulerS`. -/
theorem globalSelfRankinEulerS_def {ι : Type*} {S₀ : Finset ι} {n : ℕ}
    (F : UnramifiedMirabolicFamily ι S₀ n) (S : Finset ι) (s : ℂ) :
    globalSelfRankinEulerS F S s = Complex.exp (∑' v : {v : ι // v ∉ S},
      localRankinLogSum (n + 1) (n + 1) (F.q v.1)
        (F.satake v.1) (conjSatake (n + 1) (F.satake v.1)) s) := rfl
/-- **Jacquet–Shalika Global Euler-Product Convergence and Modulus Bounds**. -/
theorem globalRankinEulerS_hasProd_and_bounds {ι : Type*} {S₁ S₂ : Finset ι} {n m : ℕ}
    (F₁ : UnramifiedMirabolicFamily ι S₁ n) (F₂ : UnramifiedMirabolicFamily ι S₂ m)
    (S : Finset ι) (hS₁ : S₁ ⊆ S)
    (hα : ∀ v, v ∉ S → ∀ i : Fin (n + 1), ‖F₁.satake v i‖ < Real.sqrt (F₁.q v))
    (hβ : ∀ v, v ∉ S → ∀ j : Fin (m + 1), ‖F₂.satake v j‖ < Real.sqrt (F₁.q v))
    {s : ℂ} (hs : 1 ≤ s.re)
    (hE₁ : Summable fun v : {v : ι // v ∉ S} ↦
      localSelfRankinEnergy (n + 1) (F₁.q v.1) (F₁.satake v.1) s.re)
    (hE₂ : Summable fun v : {v : ι // v ∉ S} ↦
      localSelfRankinEnergy (m + 1) (F₁.q v.1) (F₂.satake v.1) s.re) :
    HasProd (fun v : {v : ι // v ∉ S} ↦ localRankinEulerS (n + 1) (m + 1) (F₁.q v.1)
        (F₁.satake v.1) (F₂.satake v.1) s) (globalRankinEulerS F₁ F₂ S s) ∧
      globalRankinEulerS F₁ F₂ S s ≠ 0 ∧
      Real.exp (-((∑' v : {v : ι // v ∉ S},
          localSelfRankinEnergy (n + 1) (F₁.q v.1) (F₁.satake v.1) s.re +
        ∑' v : {v : ι // v ∉ S},
          localSelfRankinEnergy (m + 1) (F₁.q v.1) (F₂.satake v.1) s.re) / 2)) ≤
        ‖globalRankinEulerS F₁ F₂ S s‖ ∧
      ‖globalRankinEulerS F₁ F₂ S s‖ ≤
        Real.exp ((∑' v : {v : ι // v ∉ S},
            localSelfRankinEnergy (n + 1) (F₁.q v.1) (F₁.satake v.1) s.re +
          ∑' v : {v : ι // v ∉ S},
            localSelfRankinEnergy (m + 1) (F₁.q v.1) (F₂.satake v.1) s.re) / 2) := by
  have hdom := (hE₁.add hE₂).div_const 2
  have hle : ∀ v : {v : ι // v ∉ S},
      ‖localRankinLogSum (n + 1) (m + 1) (F₁.q v.1) (F₁.satake v.1) (F₂.satake v.1) s‖ ≤
        (localSelfRankinEnergy (n + 1) (F₁.q v.1) (F₁.satake v.1) s.re +
          localSelfRankinEnergy (m + 1) (F₁.q v.1) (F₂.satake v.1) s.re) / 2 := fun v ↦
    (norm_localRankinLogSum_le_energy_avg (F₁.one_lt_q fun h ↦ v.2 (hS₁ h))
      (hα v.1 v.2) (hβ v.1 v.2) hs).2
  have hns := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hdom
  have hre := abs_le.mp ((Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hns).trans
    ((hns.tsum_le_tsum hle hdom).trans_eq (by rw [tsum_div_const, hE₁.tsum_add hE₂]))))
  refine ⟨?_, Complex.exp_ne_zero _,
    by rw [globalRankinEulerS, Complex.norm_exp]; exact Real.exp_le_exp.mpr hre.1,
    by rw [globalRankinEulerS, Complex.norm_exp]; exact Real.exp_le_exp.mpr hre.2⟩
  unfold globalRankinEulerS globalRankinLog; convert hns.of_norm.hasSum.cexp using 1; ext v
  exact (exp_localRankinLogSum_eq_localRankinEulerS (F₁.one_lt_q fun h ↦ v.2 (hS₁ h))
    (hα v.1 v.2) (hβ v.1 v.2) hs).symm
/-- Conjugation symmetry `globalConjRankinEulerS F₁ F₂ S (star s) = star (globalRankinEulerS ...)`.
Unconditional in `s` via totalized `tsum = 0` on non-summable series (convergent on `1 < s.re`). -/
theorem globalConjRankinEulerS_star {ι : Type*} {S₁ S₂ : Finset ι} {n m : ℕ}
    (F₁ : UnramifiedMirabolicFamily ι S₁ n) (F₂ : UnramifiedMirabolicFamily ι S₂ m)
    (S : Finset ι) (hS₁ : S₁ ⊆ S) (s : ℂ) :
    globalConjRankinEulerS F₁ F₂ S (star s) = star (globalRankinEulerS F₁ F₂ S s) := by
  rw [globalConjRankinEulerS, globalRankinEulerS, globalRankinLog, RCLike.star_def,
    ← Complex.exp_conj, Complex.conj_tsum]; congr 1; refine tsum_congr fun v ↦ ?_
  have hq0 : 0 < F₁.q v.1 := zero_lt_one.trans (F₁.one_lt_q fun h ↦ v.2 (hS₁ h))
  rw [localRankinLogSum, localRankinLogSum, Complex.conj_tsum]; refine tsum_congr fun r ↦ ?_
  simp only [localRankinLogTerm, satakeNewtonPowerSum_conjSatake, RCLike.star_def, map_div₀,
    map_mul, map_pow, map_natCast]; congr 3
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne'),
    ← Complex.exp_conj, ← Complex.ofReal_log hq0.le]; simp [map_mul, Complex.conj_ofReal]
/-- Auxiliary twisted isobaric Satake tuple `q ^ (-i t) · α ⊞ conjSatake m β`. -/
@[expose] noncomputable def twistedIsobaricSatake (n m : ℕ) (q t : ℝ) (α : Fin n → ℂ)
    (β : Fin m → ℂ) : Fin (n + m) → ℂ :=
  Fin.append (fun i ↦ ((q : ℂ) ^ (-((t : ℂ) * Complex.I))) * α i) (conjSatake m β)
/-- Exact Hermitian-square decomposition of the `(r + 1)`-th Newton power sum of
`twistedIsobaricSatake`. -/
theorem norm_sq_satakeNewtonPowerSum_twistedIsobaric {n m : ℕ} {q : ℝ} (hq : 0 < q) (t : ℝ)
    (α : Fin n → ℂ) (β : Fin m → ℂ) (r : ℕ) :
    ((‖satakeNewtonPowerSum (n + m) (twistedIsobaricSatake n m q t α β) (r + 1)‖ ^ 2 : ℝ) : ℂ) =
      ((‖satakeNewtonPowerSum n α (r + 1)‖ ^ 2 : ℝ) : ℂ) +
      ((‖satakeNewtonPowerSum m β (r + 1)‖ ^ 2 : ℝ) : ℂ) +
      satakeNewtonPowerSum n α (r + 1) * satakeNewtonPowerSum m β (r + 1) *
        ((q : ℂ) ^ (-((t : ℂ) * Complex.I))) ^ (r + 1) +
      satakeNewtonPowerSum n (conjSatake n α) (r + 1) *
        satakeNewtonPowerSum m (conjSatake m β) (r + 1) *
        ((q : ℂ) ^ ((t : ℂ) * Complex.I)) ^ (r + 1) := by
  set ω : ℂ := (q : ℂ) ^ (-((t : ℂ) * Complex.I)) with hω_def
  set ω' : ℂ := (q : ℂ) ^ ((t : ℂ) * Complex.I) with hω'_def
  have hω_conj : star ω = ω' := by
    rw [hω_def, hω'_def, RCLike.star_def,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'),
      ← Complex.exp_conj, ← Complex.ofReal_log hq.le]; congr 1; simp [map_mul, Complex.conj_ofReal]
  have hpow_mul : ω ^ (r + 1) * ω' ^ (r + 1) = 1 := by
    rw [← mul_pow, hω_def, hω'_def, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq.ne')]
    simp
  have hps : satakeNewtonPowerSum (n + m) (twistedIsobaricSatake n m q t α β) (r + 1) =
      ω ^ (r + 1) * satakeNewtonPowerSum n α (r + 1) + star (satakeNewtonPowerSum m β (r + 1)) := by
    rw [twistedIsobaricSatake, satakeNewtonPowerSum_append, satakeNewtonPowerSum_conjSatake]
    congr 1; simp only [satakeNewtonPowerSum_def, mul_pow, Finset.mul_sum, hω_def]
  rw [← satakeNewtonPowerSum_mul_conjSatake, satakeNewtonPowerSum_conjSatake, hps, star_add,
    star_mul', star_pow, star_star, hω_conj, ← satakeNewtonPowerSum_mul_conjSatake,
    ← satakeNewtonPowerSum_mul_conjSatake]
  simp only [satakeNewtonPowerSum_conjSatake]
  calc _ = (ω ^ (r + 1) * ω' ^ (r + 1)) * (satakeNewtonPowerSum n α (r + 1) *
        star (satakeNewtonPowerSum n α (r + 1))) + satakeNewtonPowerSum m β (r + 1) *
        star (satakeNewtonPowerSum m β (r + 1)) + satakeNewtonPowerSum n α (r + 1) *
        satakeNewtonPowerSum m β (r + 1) * ω ^ (r + 1) + star (satakeNewtonPowerSum n α (r + 1)) *
        star (satakeNewtonPowerSum m β (r + 1)) * ω' ^ (r + 1) := by ring
    _ = _ := by rw [hpow_mul, one_mul]
/-- Determinant modulus preservation for `twistedIsobaricSatake`. -/
theorem norm_prod_twistedIsobaricSatake {n m : ℕ} {q : ℝ} (hq : 0 < q) (t : ℝ)
    {α : Fin n → ℂ} {β : Fin m → ℂ} (hα : ‖∏ i : Fin n, α i‖ = 1) (hβ : ‖∏ j : Fin m, β j‖ = 1) :
    ‖∏ k : Fin (n + m), twistedIsobaricSatake n m q t α β k‖ = 1 := by
  have hω : ‖(q : ℂ) ^ (-((t : ℂ) * Complex.I))‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq]; simp
  rw [twistedIsobaricSatake, Fin.prod_univ_add, norm_mul, norm_prod, norm_prod]
  simp only [Fin.append_left, Fin.append_right, norm_mul, hω, one_mul, norm_conjSatake_apply]
  rw [← norm_prod, ← norm_prod, hα, hβ, mul_one]
end GlobalRankinEuler
/-! ### 4. Newton Power-Sum Bound, Landau Singularity Engine, and Edge Nonvanishing -/
section JacquetShalikaEdgeNonvanishing
/-- **Newton Power-Sum Lower Bound**: for `N ≥ 1` and `1 ≤ ‖∏ i, γ i‖`, some `1 ≤ r ≤ N`
satisfies `1 ≤ ‖satakeNewtonPowerSum N γ r‖`. -/
theorem exists_norm_satakeNewtonPowerSum_ge_one {N : ℕ} (hN : 1 ≤ N) (γ : Fin N → ℂ)
    (hdet : 1 ≤ ‖∏ i : Fin N, γ i‖) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ N ∧ 1 ≤ ‖satakeNewtonPowerSum N γ r‖ := by
  by_contra hnot; push Not at hnot
  have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  set ε : ℝ := (Finset.Icc 1 N).sup' hne fun r ↦ ‖satakeNewtonPowerSum N γ r‖
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun r ↦ ‖satakeNewtonPowerSum N γ r‖) (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
  have hε1 : ε < 1 := (Finset.sup'_lt_iff hne).mpr fun r hr ↦
    hnot r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2
  have hp : ∀ r, 1 ≤ r → r ≤ N → ‖satakeNewtonPowerSum N γ r‖ ≤ ε := fun r h1 h2 ↦
    Finset.le_sup' (fun k ↦ ‖satakeNewtonPowerSum N γ k‖) (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  let ev : MvPolynomial (Fin N) ℂ →+* ℂ := MvPolynomial.eval γ
  have hev_p : ∀ r, ev (MvPolynomial.psum (Fin N) ℂ r) = satakeNewtonPowerSum N γ r := fun r ↦ by
    simp [ev, MvPolynomial.psum, satakeNewtonPowerSum_def]
  have hes : ∀ k, 1 ≤ k → k ≤ N → ‖ev (MvPolynomial.esymm (Fin N) ℂ k)‖ ≤ ε := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk1 hkN
      have hnewt := congrArg (norm ∘ ev) (MvPolynomial.mul_esymm_eq_sum (Fin N) ℂ k)
      simp only [Function.comp_apply, map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
        hev_p, norm_mul, Complex.norm_natCast, norm_pow, norm_neg, norm_one, one_pow,
        one_mul] at hnewt
      have hcard : (((Finset.antidiagonal k).filter fun a ↦ a.1 < k).card : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (Finset.card_range k ▸ Finset.card_le_card_of_injOn Prod.fst
          (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
          (fun a ha b hb hab ↦ Prod.ext hab (by
            have := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
            have := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hb).1; omega)))
      have hsum_le : ‖∑ a ∈ Finset.antidiagonal k with a.1 < k, (-1 : ℂ) ^ a.1 *
          ev (MvPolynomial.esymm (Fin N) ℂ a.1) * satakeNewtonPowerSum N γ a.2‖ ≤ (k : ℝ) * ε := by
        calc _ ≤ ∑ a ∈ Finset.antidiagonal k with a.1 < k, ‖(-1 : ℂ) ^ a.1 *
              ev (MvPolynomial.esymm (Fin N) ℂ a.1) * satakeNewtonPowerSum N γ a.2‖ :=
                norm_sum_le _ _
          _ ≤ ∑ _a ∈ Finset.antidiagonal k with _a.1 < k, ε := Finset.sum_le_sum fun a ha ↦ by
            rcases Finset.mem_filter.mp ha with ⟨hanti, hlt⟩
            have := Finset.mem_antidiagonal.mp hanti
            rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            rcases Nat.eq_zero_or_pos a.1 with ha1 | ha1
            · rw [ha1, MvPolynomial.esymm_zero, map_one, norm_one, one_mul]
              exact hp a.2 (by omega) (by omega)
            · have := mul_le_mul (ih a.1 hlt ha1 (by omega)) (hp a.2 (by omega) (by omega))
                (norm_nonneg _) hε0; nlinarith
          _ = (((Finset.antidiagonal k).filter fun a ↦ a.1 < k).card : ℝ) * ε := by simp
          _ ≤ (k : ℝ) * ε := mul_le_mul_of_nonneg_right hcard hε0
      exact le_of_mul_le_mul_left (hnewt.trans_le hsum_le) (Nat.cast_pos.mpr (by omega))
  have heN : ev (MvPolynomial.esymm (Fin N) ℂ N) = ∏ i : Fin N, γ i := by
    have hpc : Finset.powersetCard N (Finset.univ : Finset (Fin N)) = {Finset.univ} := by
      simpa [Fintype.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin N))
    rw [MvPolynomial.esymm, hpc, Finset.sum_singleton, map_prod]; simp [ev]
  have hle := hes N hN le_rfl; rw [heN] at hle; linarith
private lemma pow_le_const_mul_exp {x : ℝ} (hx : 0 ≤ x) (c : ℝ) (hc : 0 < c) (j : ℕ) :
    x ^ j ≤ c ^ j * (j.factorial : ℝ) * Real.exp (x / c) := by
  have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))).mp
    (Real.pow_div_factorial_le_exp (x / c) (div_nonneg hx hc.le) j)
  rw [div_pow] at h1; have h2 := mul_le_mul_of_nonneg_left h1 (pow_pos hc j).le
  have : c ^ j * (x ^ j / c ^ j) = x ^ j := by field_simp [(pow_pos hc j).ne']
  linarith
private lemma iteratedDeriv_nonneg_exp_series {κ : Type*} (b w : κ → ℝ)
    (hb : ∀ k, 0 ≤ b k) (hw : ∀ k, 0 ≤ w k)
    (hconv : ∀ σ : ℝ, 1 < σ → Summable fun k ↦ b k * Real.exp (-σ * w k)) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∑' k : κ, (b k : ℂ) * Complex.exp (-(w k : ℂ) * s))
      {z : ℂ | 3 / 2 < z.re} ∧
    ∀ (j : ℕ) (z : ℂ), 3 / 2 < z.re →
      iteratedDeriv j (fun s : ℂ ↦ ∑' k : κ, (b k : ℂ) * Complex.exp (-(w k : ℂ) * s)) z =
        ∑' k : κ, (b k : ℂ) * (-(w k : ℂ)) ^ j * Complex.exp (-(w k : ℂ) * z) := by
  let U : Set ℂ := {z : ℂ | 3 / 2 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let g : ℕ → κ → ℂ → ℂ := fun j k z ↦ (b k : ℂ) * (-(w k : ℂ)) ^ j * Complex.exp (-(w k : ℂ) * z)
  have hbound : ∀ (j : ℕ) (k : κ) (z : ℂ), z ∈ U →
      ‖g j k z‖ ≤ (4 ^ j * (j.factorial : ℝ)) * (b k * Real.exp (-(5 / 4) * w k)) :=
    fun j k z hz ↦ by
      rw [show g j k z = _ from rfl, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (hb k), Real.norm_of_nonneg (hw k), Complex.norm_exp,
        show (-(w k : ℂ) * z).re = -w k * z.re by simp]
      have hexp : Real.exp (w k / 4) * Real.exp (-w k * z.re) ≤ Real.exp (-(5 / 4) * w k) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by have : 3 / 2 < z.re := hz; nlinarith [hw k])
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_const_mul_exp (hw k) 4 (by norm_num) j) (hb k)) (Real.exp_nonneg _)).trans
        ((by ring : _ = 4 ^ j * (j.factorial : ℝ) *
            (b k * (Real.exp (w k / 4) * Real.exp (-w k * z.re)))).trans_le
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (hb k)) (by positivity)))
  have hstep : ∀ (j : ℕ) (z : ℂ), z ∈ U →
      HasDerivAt (fun s ↦ ∑' k, g j k s) (∑' k, g (j + 1) k z) z := fun j z hz ↦ by
    refine hasDerivAt_tsum_of_isPreconnected
      ((hconv (5 / 4) (by norm_num)).mul_left (4 ^ (j + 1) * ((j + 1).factorial : ℝ))) hU_open
      (convex_halfSpace_re_gt (3 / 2)).isPreconnected (fun k y _ ↦ ?_)
      (fun k y hy ↦ hbound (j + 1) k y hy) (by norm_num [U] : (2 : ℂ) ∈ U)
      (Summable.of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ hbound j k 2 (by norm_num [U])) ((hconv (5 / 4) (by norm_num)).mul_left _))) hz
    convert ((by simpa using (hasDerivAt_id y).const_mul (-(w k : ℂ)) :
      HasDerivAt (fun s : ℂ ↦ -(w k : ℂ) * s) (-(w k : ℂ)) y).cexp.const_mul
        ((b k : ℂ) * (-(w k : ℂ)) ^ j)) using 1; simp only [g, pow_succ]; ring
  have hiter : ∀ (j : ℕ) (z : ℂ), z ∈ U →
      iteratedDeriv j (fun s ↦ ∑' k, g 0 k s) z = ∑' k, g j k z := fun j ↦ by
    induction j with
    | zero => intro z _; simp [iteratedDeriv_zero]
    | succ m ih => intro z hz; rw [iteratedDeriv_succ,
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hz, ih⟩).deriv_eq,
        (hstep m z hz).deriv]
  rw [show (fun s : ℂ ↦ ∑' k : κ, (b k : ℂ) * Complex.exp (-(w k : ℂ) * s)) =
      fun s ↦ ∑' k, g 0 k s by ext s; simp [g]]
  exact ⟨fun z hz ↦ (hstep 0 z hz).differentiableAt.differentiableWithinAt, hiter⟩
/-- **Landau Singularity Theorem for Exponential Nonnegative Dirichlet Series**. -/
theorem landau_exp_nonneg_series_summable {κ : Type*} (b w : κ → ℝ)
    (hb : ∀ k, 0 ≤ b k) (hw : ∀ k, 0 ≤ w k)
    (hconv : ∀ σ : ℝ, 1 < σ → Summable fun k ↦ b k * Real.exp (-σ * w k))
    {Φ : ℂ → ℂ} {R : NNReal} {σ₀ : ℝ} (hσ₀ : σ₀ < 2) (hR : 2 - σ₀ < (R : ℝ))
    (hΦ_diff : DifferentiableOn ℂ Φ (Metric.closedBall (2 : ℂ) R))
    (hΦ_eq : ∀ s : ℂ, 1 < s.re →
      Φ s = Complex.exp (∑' k : κ, (b k : ℂ) * Complex.exp (-(w k : ℂ) * s))) :
    Summable fun k : κ ↦ b k * Real.exp (-σ₀ * w k) := by
  let H : ℂ → ℂ := fun s ↦ ∑' k : κ, (b k : ℂ) * Complex.exp (-(w k : ℂ) * s)
  let U : Set ℂ := {z : ℂ | 3 / 2 < z.re}; have h2U : (2 : ℂ) ∈ U := by norm_num [U]
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨hH_diff, hH_iter⟩ := iteratedDeriv_nonneg_exp_series b w hb hw hconv
  let a : ℕ → ℝ := fun j ↦ ∑' k : κ, b k * w k ^ j * Real.exp (-2 * w k)
  let c : ℕ → ℝ := fun j ↦ ((-1 : ℂ) ^ j * iteratedDeriv j (fun s ↦ Complex.exp (H s)) 2).re
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦
    tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (hb k) (pow_nonneg (hw k) j)) (Real.exp_nonneg _)
  have hH_val : ∀ j : ℕ, (-1 : ℂ) ^ j * iteratedDeriv j H 2 = (a j : ℂ) := fun j ↦ by
    rw [hH_iter j 2 h2U, ← tsum_mul_left, Complex.ofReal_tsum]; refine tsum_congr fun k ↦ ?_
    rw [show (-1 : ℂ) ^ j * ((b k : ℂ) * (-(w k : ℂ)) ^ j * Complex.exp (-(w k : ℂ) * 2)) =
      (b k : ℂ) * ((-1 : ℂ) ^ j * (-(w k : ℂ)) ^ j) * Complex.exp (-(w k : ℂ) * 2) by ring,
      show (-1 : ℂ) ^ j * (-(w k : ℂ)) ^ j = ((w k ^ j : ℝ) : ℂ) by rw [← mul_pow]; simp,
      show Complex.exp (-(w k : ℂ) * 2) = ((Real.exp (-2 * w k) : ℝ) : ℂ) by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring]; push_cast; rfl
  have hE0 : (-1 : ℂ) ^ 0 * iteratedDeriv 0 (fun s ↦ Complex.exp (H s)) 2 = (Real.exp (a 0) : ℂ) :=
    by rw [pow_zero, one_mul, iteratedDeriv_zero,
      show H 2 = (a 0 : ℂ) by simpa [a] using hH_val 0, ← Complex.ofReal_exp]
  have hc0 : c 0 = Real.exp (a 0) := by dsimp only [c]; rw [hE0, Complex.ofReal_re]
  have hE_ind : ∀ j : ℕ, (-1 : ℂ) ^ j * iteratedDeriv j (fun s ↦ Complex.exp (H s)) 2 = (c j : ℂ) ∧
      0 ≤ c j ∧ a j ≤ c j := fun j ↦ by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases j with _ | m
      · exact ⟨hc0 ▸ hE0, hc0 ▸ (Real.exp_pos _).le, hc0 ▸ by linarith [Real.add_one_le_exp (a 0)]⟩
      · have hU2 : U ∈ 𝓝 (2 : ℂ) := hU_open.mem_nhds h2U
        have heq_d : deriv (fun s ↦ Complex.exp (H s)) =ᶠ[𝓝 (2 : ℂ)]
            fun s ↦ deriv H s * Complex.exp (H s) :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU2, fun z hz ↦ by
            rw [(hH_diff.differentiableAt (hU_open.mem_nhds hz)).hasDerivAt.cexp.deriv, mul_comm]⟩
        set S : ℝ := ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * a (r + 1) * c (m - r)
        have hsign : (-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1)
            (fun s ↦ Complex.exp (H s)) 2 = (S : ℂ) := by
          rw [iteratedDeriv_succ', heq_d.iteratedDeriv_eq m, iteratedDeriv_fun_mul
            (((hH_diff.deriv hU_open).contDiffOn hU_open (n := m)).contDiffAt hU2)
            ((hH_diff.cexp.contDiffOn hU_open (n := m)).contDiffAt hU2),
            Finset.mul_sum, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [← iteratedDeriv_succ', show (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) ^ (r + 1) *
            (-1 : ℂ) ^ (m - r) by rw [← pow_add]; congr 1; omega, ← show (m.choose r : ℂ) *
              ((-1 : ℂ) ^ (r + 1) * iteratedDeriv (r + 1) H 2) *
              ((-1 : ℂ) ^ (m - r) * iteratedDeriv (m - r) (fun s ↦ Complex.exp (H s)) 2) =
              (((m.choose r : ℝ) * a (r + 1) * c (m - r) : ℝ) : ℂ) by
                rw [hH_val (r + 1), (ih (m - r) (by omega)).1]; push_cast; rfl]; ring
        have hcm : c (m + 1) = S := by dsimp only [c]; rw [hsign, Complex.ofReal_re]
        have htnn : ∀ r ∈ Finset.range (m + 1), 0 ≤ (m.choose r : ℝ) * a (r + 1) * c (m - r) :=
          fun r hr ↦ have : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha_nn _)) (ih (m - r) (by omega)).2.1
        refine ⟨hcm ▸ hsign, hcm ▸ Finset.sum_nonneg htnn, hcm ▸ le_trans ?_
          (Finset.single_le_sum htnn (Finset.mem_range.mpr (Nat.lt_succ_self m)))⟩
        rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, hc0]
        exact le_mul_of_one_le_right (ha_nn _) (Real.one_le_exp (ha_nn 0))
  have hΦ_nhds : Φ =ᶠ[𝓝 (2 : ℂ)] fun s ↦ Complex.exp (H s) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨{s : ℂ | 1 < s.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num), hΦ_eq⟩
  have hhas_C := (hΦ_diff.hasFPowerSeriesOnBall
    (by exact_mod_cast (show (0 : ℝ) < (R : ℝ) by linarith) :
      (0 : NNReal) < R)).hasSum_iteratedFDeriv
    (by rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe]
        change ‖((σ₀ - 2 : ℝ) : ℂ)‖ < (R : ℝ)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith)
  rw [show (2 : ℂ) + ((σ₀ - 2 : ℝ) : ℂ) = (σ₀ : ℂ) by push_cast; ring] at hhas_C
  have hhas_R : HasSum (fun j : ℕ ↦ (j.factorial : ℝ)⁻¹ * (2 - σ₀) ^ j * c j) (Φ (σ₀ : ℂ)).re :=
    (Complex.reCLM.hasSum hhas_C).congr_fun fun j ↦ by
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hΦ_nhds.iteratedDeriv_eq j, smul_eq_mul, smul_eq_mul,
        show (((σ₀ - 2 : ℝ) : ℂ)) ^ j = ((2 - σ₀ : ℝ) : ℂ) ^ j * (-1 : ℂ) ^ j by
          rw [← mul_pow]; congr 1; push_cast; ring,
        show (j.factorial : ℂ)⁻¹ * (((2 - σ₀ : ℝ) : ℂ) ^ j * (-1 : ℂ) ^ j *
          iteratedDeriv j (fun s ↦ Complex.exp (H s)) 2) =
          (((j.factorial : ℝ)⁻¹ * (2 - σ₀) ^ j : ℝ) : ℂ) *
            ((-1 : ℂ) ^ j * iteratedDeriv j (fun s ↦ Complex.exp (H s)) 2) by push_cast; ring]
      exact (Complex.re_ofReal_mul _ _).symm
  refine summable_of_sum_le (c := (Φ (σ₀ : ℂ)).re)
    (fun k ↦ mul_nonneg (hb k) (Real.exp_nonneg _)) fun I ↦ ?_
  have htend : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ I, b k * Real.exp (-2 * w k) *
      ∑ j ∈ Finset.range (N + 1), ((2 - σ₀) * w k) ^ j / (j.factorial : ℝ))
      Filter.atTop (𝓝 (∑ k ∈ I, b k * Real.exp (-σ₀ * w k))) := by
    classical
    induction I using Finset.induction_on with
    | empty => simp
    | insert k _ hk ih =>
      simp only [Finset.sum_insert hk]; refine Filter.Tendsto.add ?_ ih
      have hexp : HasSum (fun j : ℕ ↦ ((2 - σ₀) * w k) ^ j / (j.factorial : ℝ))
          (Real.exp ((2 - σ₀) * w k)) := by
        simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((2 - σ₀) * w k)
      have hlim := (hexp.tendsto_sum_nat.comp
        (Filter.tendsto_add_atTop_nat 1)).const_mul (b k * Real.exp (-2 * w k))
      rwa [mul_assoc, ← Real.exp_add, show -2 * w k + (2 - σ₀) * w k = -σ₀ * w k by ring] at hlim
  refine le_of_tendsto htend (.of_forall fun N ↦ ?_)
  rw [show (∑ k ∈ I, b k * Real.exp (-2 * w k) *
      ∑ j ∈ Finset.range (N + 1), ((2 - σ₀) * w k) ^ j / (j.factorial : ℝ)) =
      ∑ j ∈ Finset.range (N + 1), (j.factorial : ℝ)⁻¹ * (2 - σ₀) ^ j *
        ∑ k ∈ I, b k * w k ^ j * Real.exp (-2 * w k) by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring]
  refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by
    have hnn : ∀ k : κ, 0 ≤ b k * w k ^ j * Real.exp (-2 * w k) := fun k ↦
      mul_nonneg (mul_nonneg (hb k) (pow_nonneg (hw k) _)) (Real.exp_nonneg _)
    have hsumm_j : Summable fun k : κ ↦ b k * w k ^ j * Real.exp (-2 * w k) :=
      .of_nonneg_of_le hnn (fun k ↦
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_const_mul_exp (hw k) 2 (by norm_num) j) (hb k)) (Real.exp_nonneg _)).trans_eq
            (by rw [show Real.exp (-(3 / 2) * w k) = Real.exp (w k / 2) * Real.exp (-2 * w k)
              by rw [← Real.exp_add]; congr 1; ring]; ring))
        ((hconv (3 / 2) (by norm_num)).mul_left (2 ^ j * (j.factorial : ℝ)))
    exact (hsumm_j.sum_le_tsum I fun k _ ↦ hnn k).trans (hE_ind j).2.2)
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg (by linarith) _))).trans
    (hhas_R.tsum_eq ▸ hhas_R.summable.sum_le_tsum (Finset.range (N + 1)) fun j _ ↦
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg (by linarith) _))
        (hE_ind j).2.1)
private lemma summable_localRankinLogSum_of_energy {V : Type*} {n m : ℕ}
    (q : V → ℝ) (α : V → Fin n → ℂ) (β : V → Fin m → ℂ) {s : ℂ} (hs : 1 ≤ s.re)
    (hq : ∀ v, 1 < q v) (hα : ∀ v i, ‖α v i‖ < Real.sqrt (q v))
    (hβ : ∀ v j, ‖β v j‖ < Real.sqrt (q v))
    (hE₁ : Summable fun v ↦ localSelfRankinEnergy n (q v) (α v) s.re)
    (hE₂ : Summable fun v ↦ localSelfRankinEnergy m (q v) (β v) s.re) :
    Summable fun v : V ↦ localRankinLogSum n m (q v) (α v) (β v) s :=
  Summable.of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun v ↦ (norm_localRankinLogSum_le_energy_avg (hq v) (hα v) (hβ v) hs).2)
    ((hE₁.add hE₂).div_const 2))
section EdgeNonvanishingMain
variable {ι : Type*} {S₁ S₂ : Finset ι} {n m : ℕ}
  (F₁ : UnramifiedMirabolicFamily ι S₁ n) (F₂ : UnramifiedMirabolicFamily ι S₂ m)
  (S : Finset ι) (hS₁ : S₁ ⊆ S) (hq_eq : ∀ v, v ∉ S → F₁.q v = F₂.q v)
  (hα : ∀ v, v ∉ S → ∀ i : Fin (n + 1), ‖F₁.satake v i‖ < Real.sqrt (F₁.q v))
  (hβ : ∀ v, v ∉ S → ∀ j : Fin (m + 1), ‖F₂.satake v j‖ < Real.sqrt (F₁.q v))
  (hdet₁ : ∀ v, v ∉ S → ‖∏ i : Fin (n + 1), F₁.satake v i‖ = 1)
  (hdet₂ : ∀ v, v ∉ S → ‖∏ j : Fin (m + 1), F₂.satake v j‖ = 1)
  (hdiv : ¬ Summable fun v : {v : ι // v ∉ S} ↦ (F₁.q v.1)⁻¹)
  (hE₁ : ∀ σ : ℝ, 1 < σ → Summable fun v : {v : ι // v ∉ S} ↦
    localSelfRankinEnergy (n + 1) (F₁.q v.1) (F₁.satake v.1) σ)
  (hE₂ : ∀ σ : ℝ, 1 < σ → Summable fun v : {v : ι // v ∉ S} ↦
    localSelfRankinEnergy (m + 1) (F₁.q v.1) (F₂.satake v.1) σ)
  (L₁ L₂ L Ltilde g₁ g₂ : ℂ → ℂ) {R : NNReal}
  (hR : 2 - 1 / (((n + 1) + (m + 1) : ℕ) : ℝ) < (R : ℝ))
  (hL₁_eq : ∀ s : ℂ, 1 < s.re → L₁ s = globalSelfRankinEulerS F₁ S s)
  (hL₂_eq : ∀ s : ℂ, 1 < s.re → L₂ s = globalSelfRankinEulerS F₂ S s)
  (hL_eq : ∀ s : ℂ, 1 < s.re → L s = globalRankinEulerS F₁ F₂ S s)
  (hLtilde_eq : ∀ s : ℂ, 1 < s.re → Ltilde s = globalConjRankinEulerS F₁ F₂ S s)
  (hg₁_diff : DifferentiableOn ℂ g₁ (Metric.closedBall (2 : ℂ) R))
  (hg₂_diff : DifferentiableOn ℂ g₂ (Metric.closedBall (2 : ℂ) R))
  (hg₁_eq : ∀ s : ℂ, s ≠ 1 → g₁ s = (s - 1) * L₁ s)
  (hg₂_eq : ∀ s : ℂ, s ≠ 1 → g₂ s = (s - 1) * L₂ s)
include F₁ F₂ S hS₁ hq_eq hα hβ hdet₁ hdet₂ hdiv hE₁ hE₂ L₁ L₂ L Ltilde g₁ g₂ hR hL₁_eq hL₂_eq
  hL_eq hLtilde_eq hg₁_diff hg₂_diff hg₁_eq hg₂_eq
/-- **Jacquet–Shalika $\mathrm{Re}(s) = 1$ Edge Nonvanishing Theorem**
(Jacquet–Shalika, *Amer. J. Math.* **103**, 1981, Part I §5 & Part II §3). -/
theorem jacquetShalika_edge_nonvanishing (t : ℝ)
    (hL_diff : DifferentiableOn ℂ (fun s ↦ L (s + (t : ℂ) * Complex.I))
      (Metric.closedBall (2 : ℂ) R))
    (hLtilde_diff : DifferentiableOn ℂ (fun s ↦ Ltilde (s - (t : ℂ) * Complex.I))
      (Metric.closedBall (2 : ℂ) R)) : L (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  intro hzero; set N : ℕ := (n + 1) + (m + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set σ₀ : ℝ := 1 / (N : ℝ)
  have hσ₀_lt1 : σ₀ < 1 := by rw [div_lt_one hN_pos]; exact_mod_cast (show 1 < N by omega)
  have h1_nhds : Metric.closedBall (2 : ℂ) R ∈ 𝓝 (1 : ℂ) := Metric.closedBall_mem_nhds_of_mem
    (by rw [Metric.mem_ball, dist_eq_norm, show ‖(1 : ℂ) - 2‖ = 1 by norm_num]; linarith)
  let f₁ : ℂ → ℂ := fun s ↦ L (s + (t : ℂ) * Complex.I)
  let f₂ : ℂ → ℂ := fun s ↦ Ltilde (s - (t : ℂ) * Complex.I)
  have hf₂_zero : f₂ 1 = 0 := by
    have hray : Filter.Tendsto (fun k : ℕ ↦ ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ)) Filter.atTop
        (𝓝 (1 : ℂ)) := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    have heq : ∀ k : ℕ, f₂ ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ) =
        star (f₁ ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ)) := fun k ↦ by
      set σ : ℝ := 1 + 1 / ((k : ℝ) + 1)
      have hσ1 : 1 < σ := by dsimp [σ]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      have hstar : star ((σ : ℂ) + (t : ℂ) * Complex.I) = (σ : ℂ) - (t : ℂ) * Complex.I := by
        rw [RCLike.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
          Complex.conj_I]; ring
      dsimp only [f₁, f₂]; rw [hL_eq _ (by simp [hσ1]), hLtilde_eq _ (by simp [hσ1]), ← hstar]
      exact globalConjRankinEulerS_star F₁ F₂ S hS₁ _
    exact (tendsto_nhds_unique ((hLtilde_diff.differentiableAt h1_nhds).continuousAt.tendsto.comp
      hray) ((continuous_star.continuousAt.tendsto.comp
        ((hL_diff.differentiableAt h1_nhds).continuousAt.tendsto.comp hray)).congr
          fun k ↦ (heq k).symm)).trans (by rw [hzero, star_zero])
  let Φ : ℂ → ℂ := fun s ↦ g₁ s * g₂ s * dslope f₁ 1 s * dslope f₂ 1 s
  have hΦ_diff : DifferentiableOn ℂ Φ (Metric.closedBall (2 : ℂ) R) :=
    ((hg₁_diff.mul hg₂_diff).mul ((Complex.differentiableOn_dslope h1_nhds).mpr hL_diff)).mul
      ((Complex.differentiableOn_dslope h1_nhds).mpr hLtilde_diff)
  let V := {v : ι // v ∉ S}; let qv : V → ℝ := fun v ↦ F₁.q v.1
  let αv := fun v : V ↦ F₁.satake v.1; let βv := fun v : V ↦ F₂.satake v.1
  let αvc := fun v : V ↦ conjSatake (n + 1) (αv v); let βvc := fun v : V ↦ conjSatake (m + 1) (βv v)
  let γ : V → Fin N → ℂ := fun v ↦ twistedIsobaricSatake (n + 1) (m + 1) (qv v) t (αv v) (βv v)
  let b : V × ℕ → ℝ := fun p ↦ ‖satakeNewtonPowerSum N (γ p.1) (p.2 + 1)‖ ^ 2 / ((p.2 + 1 : ℕ) : ℝ)
  let w : V × ℕ → ℝ := fun p ↦ ((p.2 + 1 : ℕ) : ℝ) * Real.log (qv p.1)
  have hq_gt1 : ∀ v : V, 1 < qv v := fun v ↦ F₁.one_lt_q fun h ↦ v.2 (hS₁ h)
  have hαv : ∀ v i, ‖αv v i‖ < Real.sqrt (qv v) := fun v ↦ hα v.1 v.2
  have hβv : ∀ v j, ‖βv v j‖ < Real.sqrt (qv v) := fun v ↦ hβ v.1 v.2
  have hαc : ∀ v i, ‖αvc v i‖ < Real.sqrt (qv v) := fun v i ↦ by simpa [αvc] using hαv v i
  have hβc : ∀ v j, ‖βvc v j‖ < Real.sqrt (qv v) := fun v j ↦ by simpa [βvc] using hβv v j
  have hb_nn : ∀ p, 0 ≤ b p := fun p ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hw_nn : ∀ p, 0 ≤ w p := fun p ↦ mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (hq_gt1 p.1)).le
  have hconv : ∀ σ : ℝ, 1 < σ → Summable fun p : V × ℕ ↦ b p * Real.exp (-σ * w p) := fun σ hσ ↦ by
    let p₁ (v : V) (r : ℕ) := satakeNewtonPowerSum (n + 1) (αv v) (r + 1)
    let p₂ (v : V) (r : ℕ) := satakeNewtonPowerSum (m + 1) (βv v) (r + 1)
    have hnn : ∀ (d : ℕ) (α : Fin d → ℂ) (v : V) (r : ℕ), 0 ≤ ‖satakeNewtonPowerSum d α (r + 1)‖ ^ 2
        * ((qv v) ^ (-σ)) ^ (r + 1) / ((r + 1 : ℕ) : ℝ) := fun _ _ v _ ↦
      div_nonneg (mul_nonneg (sq_nonneg _)
        (pow_nonneg (Real.rpow_nonneg (zero_lt_one.trans (hq_gt1 v)).le _) _)) (Nat.cast_nonneg _)
    have hprod_s : Summable fun p : V × ℕ ↦ 2 * (‖p₁ p.1 p.2‖ ^ 2 * ((qv p.1) ^ (-σ)) ^ (p.2 + 1) /
        ((p.2 + 1 : ℕ) : ℝ) + ‖p₂ p.1 p.2‖ ^ 2 * ((qv p.1) ^ (-σ)) ^ (p.2 + 1) /
        ((p.2 + 1 : ℕ) : ℝ)) := by
      refine Summable.mul_left 2 ?_
      rw [summable_prod_of_nonneg fun p ↦ add_nonneg (hnn _ _ p.1 p.2) (hnn _ _ p.1 p.2)]
      refine ⟨fun v ↦ (summable_self_energy_term (hq_gt1 v) (hαv v) hσ.le).add
        (summable_self_energy_term (hq_gt1 v) (hβv v) hσ.le), ?_⟩
      simpa only [show (fun v : V ↦ ∑' r : ℕ, _) = fun v : V ↦
          localSelfRankinEnergy (n + 1) (qv v) (αv v) σ +
          localSelfRankinEnergy (m + 1) (qv v) (βv v) σ from funext fun v ↦
        (summable_self_energy_term (hq_gt1 v) (hαv v) hσ.le).tsum_add
          (summable_self_energy_term (hq_gt1 v) (hβv v) hσ.le)] using (hE₁ σ hσ).add (hE₂ σ hσ)
    refine .of_nonneg_of_le (fun p ↦ mul_nonneg (hb_nn p) (Real.exp_nonneg _)) (fun p ↦ ?_) hprod_s
    have hq0 : 0 < qv p.1 := zero_lt_one.trans (hq_gt1 p.1)
    have hps_tri : ‖satakeNewtonPowerSum N (γ p.1) (p.2 + 1)‖ ≤ ‖p₁ p.1 p.2‖ + ‖p₂ p.1 p.2‖ := by
      rw [show satakeNewtonPowerSum N (γ p.1) (p.2 + 1) =
          ((qv p.1 : ℂ) ^ (-((t : ℂ) * Complex.I))) ^ (p.2 + 1) * p₁ p.1 p.2 + star (p₂ p.1 p.2) by
        dsimp only [γ, p₁, p₂, twistedIsobaricSatake]
        rw [satakeNewtonPowerSum_append, satakeNewtonPowerSum_conjSatake]
        congr 1; simp only [satakeNewtonPowerSum_def, mul_pow, Finset.mul_sum]]
      have hω : ‖((qv p.1 : ℂ) ^ (-((t : ℂ) * Complex.I)))‖ = 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]; simp
      exact (norm_add_le _ _).trans (by rw [norm_mul, norm_pow, hω, one_pow, one_mul, norm_star])
    have hps_sq : ‖satakeNewtonPowerSum N (γ p.1) (p.2 + 1)‖ ^ 2 ≤
        2 * (‖p₁ p.1 p.2‖ ^ 2 + ‖p₂ p.1 p.2‖ ^ 2) := by
      have := pow_le_pow_left₀ (norm_nonneg _) hps_tri 2
      nlinarith [sq_nonneg (‖p₁ p.1 p.2‖ - ‖p₂ p.1 p.2‖)]
    dsimp only [b]; rw [show Real.exp (-σ * w p) = ((qv p.1) ^ (-σ)) ^ (p.2 + 1) by
      dsimp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, Real.rpow_def_of_pos hq0]
      congr 1; ring]
    exact (by ring : _ = ‖satakeNewtonPowerSum N (γ p.1) (p.2 + 1)‖ ^ 2 *
        ((qv p.1) ^ (-σ)) ^ (p.2 + 1) / ((p.2 + 1 : ℕ) : ℝ)).trans_le
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hps_sq
        (pow_nonneg (Real.rpow_nonneg hq0.le _) _)) (Nat.cast_nonneg _)).trans_eq (by ring))
  have hΦ_eq : ∀ s : ℂ, 1 < s.re →
      Φ s = Complex.exp (∑' p : V × ℕ, (b p : ℂ) * Complex.exp (-(w p : ℂ) * s)) := fun s hs ↦ by
    have hs1 : s ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hs; exact lt_irrefl 1 hs
    rw [show Φ s = L₁ s * L₂ s * f₁ s * f₂ s by
        dsimp only [Φ]
        rw [hg₁_eq s hs1, hg₂_eq s hs1, dslope_of_ne _ hs1, dslope_of_ne _ hs1, slope_def_field,
          slope_def_field, show f₁ 1 = 0 from hzero, hf₂_zero, sub_zero, sub_zero]
        field_simp [sub_ne_zero.mpr hs1]]
    dsimp only [f₁, f₂]
    rw [hL₁_eq s hs, hL₂_eq s hs, hL_eq _ (by simpa using hs), hLtilde_eq _ (by simpa using hs),
      globalSelfRankinEulerS, globalSelfRankinEulerS, globalRankinEulerS, globalRankinLog,
      globalConjRankinEulerS, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    have hprod_C : Summable fun p : V × ℕ ↦ (b p : ℂ) * Complex.exp (-(w p : ℂ) * s) :=
      Summable.of_norm ((hconv s.re hs).congr fun p ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb_nn p), Complex.norm_exp]
        congr 2; simp [mul_comm])
    have hE₁c : Summable fun v ↦ localSelfRankinEnergy (n + 1) (qv v) (αvc v) s.re := by
      simpa only [localSelfRankinEnergy, αvc, satakeNewtonPowerSum_conjSatake, norm_star]
        using hE₁ s.re hs
    have hE₂c : Summable fun v ↦ localSelfRankinEnergy (m + 1) (qv v) (βvc v) s.re := by
      simpa only [localSelfRankinEnergy, βvc, satakeNewtonPowerSum_conjSatake, norm_star]
        using hE₂ s.re hs
    have hG1 := summable_localRankinLogSum_of_energy qv αv αvc hs.le hq_gt1 hαv hαc
      (hE₁ s.re hs) hE₁c
    have hG2 : Summable fun v ↦ localRankinLogSum (m + 1) (m + 1) (F₂.q v.1) (βv v) (βvc v) s :=
      (summable_localRankinLogSum_of_energy qv βv βvc hs.le hq_gt1 hβv hβc (hE₂ s.re hs)
        hE₂c).congr fun v ↦ by dsimp only [qv]; rw [hq_eq v.1 v.2]
    have hG3 := summable_localRankinLogSum_of_energy qv αv βv (s := s + (t : ℂ) * Complex.I)
      (by simpa using hs.le) hq_gt1 hαv hβv (by simpa using hE₁ s.re hs)
      (by simpa using hE₂ s.re hs)
    have hG4 := summable_localRankinLogSum_of_energy qv αvc βvc (s := s - (t : ℂ) * Complex.I)
      (by simpa using hs.le) hq_gt1 hαc hβc (by simpa using hE₁c) (by simpa using hE₂c)
    rw [hprod_C.tsum_prod' (fun v ↦ hprod_C.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2),
      ← hG1.tsum_add hG2, ← (hG1.add hG2).tsum_add hG3, ← ((hG1.add hG2).add hG3).tsum_add hG4]
    refine (tsum_congr fun v ↦ ?_).symm; have hq0 : 0 < qv v := zero_lt_one.trans (hq_gt1 v)
    have hsA := (norm_localRankinLogSum_le_energy_avg (hq_gt1 v) (hαv v) (hαc v) hs.le).1.of_norm
    have hsB := (norm_localRankinLogSum_le_energy_avg (hq_gt1 v) (hβv v) (hβc v) hs.le).1.of_norm
    have hsC := (norm_localRankinLogSum_le_energy_avg (hq_gt1 v) (hαv v) (hβv v)
      (s := s + (t : ℂ) * Complex.I) (by simpa using hs.le)).1.of_norm
    have hsD := (norm_localRankinLogSum_le_energy_avg (hq_gt1 v) (hαc v) (hβc v)
      (s := s - (t : ℂ) * Complex.I) (by simpa using hs.le)).1.of_norm
    rw [← hq_eq v.1 v.2, localRankinLogSum, localRankinLogSum, localRankinLogSum, localRankinLogSum,
      ← hsA.tsum_add hsB, ← (hsA.add hsB).tsum_add hsC, ← ((hsA.add hsB).add hsC).tsum_add hsD]
    refine tsum_congr fun r ↦ ?_
    have hc : ∀ z : ℂ, ((qv v : ℂ) ^ (-(s + z))) ^ (r + 1) =
        ((qv v : ℂ) ^ (-s)) ^ (r + 1) * ((qv v : ℂ) ^ (-z)) ^ (r + 1) := fun z ↦ by
      rw [← mul_pow, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq0.ne')]; congr 2; ring
    dsimp only [b, localRankinLogTerm]
    rw [Complex.ofReal_div, Complex.ofReal_natCast,
      show Complex.exp (-(w (v, r) : ℂ) * s) = ((qv v : ℂ) ^ (-s)) ^ (r + 1) by
        dsimp only [w]; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne'),
          ← Complex.exp_nat_mul, ← Complex.ofReal_log hq0.le]; congr 1; push_cast; ring,
      hc ((t : ℂ) * Complex.I),
      show ((qv v : ℂ) ^ (-(s - (t : ℂ) * Complex.I))) ^ (r + 1) =
          ((qv v : ℂ) ^ (-s)) ^ (r + 1) * ((qv v : ℂ) ^ ((t : ℂ) * Complex.I)) ^ (r + 1) by
        simpa only [sub_eq_add_neg, neg_neg] using hc (-((t : ℂ) * Complex.I)),
      norm_sq_satakeNewtonPowerSum_twistedIsobaric hq0 t (αv v) (βv v) r,
      satakeNewtonPowerSum_mul_conjSatake, satakeNewtonPowerSum_mul_conjSatake]; ring
  have hlandau :=
    landau_exp_nonneg_series_summable b w hb_nn hw_nn hconv (by linarith) hR hΦ_diff hΦ_eq
  choose r hr1 hrN hr_ge using fun v : V ↦ exists_norm_satakeNewtonPowerSum_ge_one (by omega) (γ v)
    (by rw [norm_prod_twistedIsobaricSatake (zero_lt_one.trans (hq_gt1 v)) t
      (hdet₁ v.1 v.2) (hdet₂ v.1 v.2)])
  have hmul := Summable.of_nonneg_of_le (fun v ↦ mul_nonneg (div_nonneg zero_le_one hN_pos.le)
      (inv_nonneg.mpr (zero_lt_one.trans (hq_gt1 v)).le)) (fun v ↦ by
    have hq0 : 0 < qv v := zero_lt_one.trans (hq_gt1 v)
    have hr_sub : r v - 1 + 1 = r v := Nat.sub_add_cancel (hr1 v)
    have hr_le : (r v : ℝ) ≤ (N : ℝ) := by exact_mod_cast hrN v
    refine mul_le_mul (by
        dsimp only [b]; rw [hr_sub]
        exact (one_div_le_one_div_of_le (Nat.cast_pos.mpr (hr1 v)) hr_le).trans
          (div_le_div_of_nonneg_right (by nlinarith [hr_ge v]) (Nat.cast_nonneg _)))
      (by
        rw [show -σ₀ * w (v, r v - 1) = -((r v : ℝ) / (N : ℝ)) * Real.log (qv v) by
            dsimp only [w, σ₀]; rw [hr_sub]; ring, ← Real.rpow_neg_one, Real.rpow_def_of_pos hq0]
        exact Real.exp_le_exp.mpr
          (by nlinarith [(div_le_one hN_pos).mpr hr_le, Real.log_pos (hq_gt1 v)]))
      (inv_nonneg.mpr hq0.le) (hb_nn (v, r v - 1)))
    (hlandau.comp_injective fun _ _ h ↦ congrArg Prod.fst h)
  exact hdiv (by simpa [one_div, inv_mul_cancel_left₀ hN_pos.ne'] using hmul.mul_left (N : ℝ))
/-- **Jacquet–Shalika Closed Half-Plane Nonvanishing (`Re(s) ≥ 1`)**. -/
theorem jacquetShalika_closed_halfPlane_nonvanishing {s : ℂ} (hs : 1 ≤ s.re)
    (hL_diff : DifferentiableOn ℂ (fun z ↦ L (z + (s.im : ℂ) * Complex.I))
      (Metric.closedBall (2 : ℂ) R))
    (hLtilde_diff : DifferentiableOn ℂ (fun z ↦ Ltilde (z - (s.im : ℂ) * Complex.I))
      (Metric.closedBall (2 : ℂ) R)) : L s ≠ 0 := by
  rcases eq_or_lt_of_le hs with hre1 | hgt1
  · rw [show s = 1 + (s.im : ℂ) * Complex.I from Complex.ext (by simp [hre1]) (by simp)]
    exact jacquetShalika_edge_nonvanishing F₁ F₂ S hS₁ hq_eq hα hβ hdet₁ hdet₂ hdiv hE₁ hE₂
      L₁ L₂ L Ltilde g₁ g₂ hR hL₁_eq hL₂_eq hL_eq hLtilde_eq hg₁_diff hg₂_diff hg₁_eq hg₂_eq
      s.im hL_diff hLtilde_diff
  · rw [hL_eq s hgt1]; exact Complex.exp_ne_zero _
end EdgeNonvanishingMain
/-- Trivial $\mathrm{GL}_1$ unramified mirabolic family with Satake parameter `![1]`. -/
@[expose] noncomputable def trivialGL1Family {ι : Type*} {S : Finset ι} {n : ℕ}
    (F : UnramifiedMirabolicFamily ι S n) : UnramifiedMirabolicFamily ι S 0 where
  q := F.q; satake _ := ![1]
  kirillov _ hv := mkGL1MirabolicKirillovSpace (F.one_lt_q hv) one_ne_zero
/-- Residue-cardinality field of `trivialGL1Family F` at a place `v`. -/
@[simp] theorem trivialGL1Family_q {ι : Type*} {S : Finset ι} {n : ℕ}
    (F : UnramifiedMirabolicFamily ι S n) (v : ι) : (trivialGL1Family F).q v = F.q v := rfl
/-- Satake parameter tuple of `trivialGL1Family F` at a place `v`. -/
@[simp] theorem trivialGL1Family_satake {ι : Type*} {S : Finset ι} {n : ℕ}
    (F : UnramifiedMirabolicFamily ι S n) (v : ι) : (trivialGL1Family F).satake v = ![1] := rfl
/-- **Jacquet–Shalika Standard $L$-Function Edge Nonvanishing (`GL_{n+1}`, `n ≥ 1`)**. -/
theorem jacquetShalika_standard_edge_nonvanishing {ι : Type*} {S₀ : Finset ι} {n : ℕ}
    (hn : 1 ≤ n) (F : UnramifiedMirabolicFamily ι S₀ n) (S : Finset ι) (hS : S₀ ⊆ S)
    (hdet : ∀ v, v ∉ S → ‖∏ i : Fin (n + 1), F.satake v i‖ = 1)
    (hdiv : ¬ Summable fun v : {v : ι // v ∉ S} ↦ (F.q v.1)⁻¹)
    (hE : ∀ σ : ℝ, 1 < σ → Summable fun v : {v : ι // v ∉ S} ↦
      localSelfRankinEnergy (n + 1) (F.q v.1) (F.satake v.1) σ)
    (hζ_conv : ∀ σ : ℝ, 1 < σ → Summable fun v : {v : ι // v ∉ S} ↦
      localSelfRankinEnergy 1 (F.q v.1) ![1] σ)
    (L₁ ζ L Ltilde g₁ gζ : ℂ → ℂ) (t : ℝ) {R : NNReal}
    (hR : 2 - 1 / (((n + 1) + 1 : ℕ) : ℝ) < (R : ℝ))
    (hL₁_eq : ∀ s : ℂ, 1 < s.re → L₁ s = globalSelfRankinEulerS F S s)
    (hζ_eq : ∀ s : ℂ, 1 < s.re → ζ s = globalSelfRankinEulerS (trivialGL1Family F) S s)
    (hL_eq : ∀ s : ℂ, 1 < s.re → L s = globalRankinEulerS F (trivialGL1Family F) S s)
    (hLtilde_eq : ∀ s : ℂ, 1 < s.re → Ltilde s = globalConjRankinEulerS F (trivialGL1Family F) S s)
    (hg₁_diff : DifferentiableOn ℂ g₁ (Metric.closedBall (2 : ℂ) R))
    (hgζ_diff : DifferentiableOn ℂ gζ (Metric.closedBall (2 : ℂ) R))
    (hg₁_eq : ∀ s : ℂ, s ≠ 1 → g₁ s = (s - 1) * L₁ s)
    (hgζ_eq : ∀ s : ℂ, s ≠ 1 → gζ s = (s - 1) * ζ s)
    (hL_diff : DifferentiableOn ℂ (fun s ↦ L (s + (t : ℂ) * Complex.I))
      (Metric.closedBall (2 : ℂ) R))
    (hLtilde_diff : DifferentiableOn ℂ (fun s ↦ Ltilde (s - (t : ℂ) * Complex.I))
      (Metric.closedBall (2 : ℂ) R)) : L (1 + (t : ℂ) * Complex.I) ≠ 0 :=
  jacquetShalika_edge_nonvanishing F (trivialGL1Family F) S hS (fun _ _ ↦ rfl)
    (fun v hv i ↦ F.jacquet_shalika_bound hn (fun h ↦ hv (hS h)) i)
    (fun v hv j ↦ by
      fin_cases j; change ‖(1 : ℂ)‖ < Real.sqrt (F.q v); rw [norm_one]
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one (F.one_lt_q fun h ↦ hv (hS h)))
    hdet (fun _ _ ↦ by simp [trivialGL1Family]) hdiv hE hζ_conv L₁ ζ L Ltilde g₁ gζ hR
    hL₁_eq hζ_eq hL_eq hLtilde_eq hg₁_diff hgζ_diff hg₁_eq hgζ_eq t hL_diff hLtilde_diff
end JacquetShalikaEdgeNonvanishing
/-! ### 5. Concrete Ground Evaluations and Drop-One Sharpness Counterexamples -/
section GroundEvaluationsAndSharpness
private lemma not_finiteDimensional_of_linIndep {W : Type*} [AddCommGroup W] [Module ℂ W]
    (v : ℕ → W) (hv : LinearIndependent ℂ v) : ¬ FiniteDimensional ℂ W := fun _ ↦ by
  have hle := (hv.comp (fun i : Fin (Module.finrank ℂ W + 1) ↦ i.1)
    Fin.val_injective).fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle; omega
/-- **Tight Finite-Measure Evaluation of Harish-Chandra's Hilbert–Schmidt Bound** on
`(Fin 3, Measure.count)`. -/
theorem harishChandra_fin3_proj_finrank_eq_two :
    let K : Fin 3 → Fin 3 → ℂ := fun i j ↦ if i = j ∧ i.1 < 2 then 1 else 0
    let V : Submodule ℂ (Fin 3 → ℂ) := LinearMap.ker (LinearMap.proj (R := ℂ) (2 : Fin 3))
    IsHilbertSchmidtReproducingKernel Measure.count V K ∧
      hilbertSchmidtNormSq Measure.count K = 2 ∧ Module.finrank ℂ V = 2 := by
  intro K V
  have hfin : ∀ g : Fin 3 → ℝ, Integrable g Measure.count := fun _ ↦
    integrable_count_iff.mpr (hasSum_fintype _).summable
  have hK : IsHilbertSchmidtReproducingKernel Measure.count V K :=
    ⟨fun _ ↦ ⟨(measurable_of_countable _).aestronglyMeasurable, hfin _⟩, hfin _,
      fun _ _ ↦ ⟨(measurable_of_countable _).aestronglyMeasurable, hfin _⟩, fun f hf x ↦ by
        rw [integral_count]; have hf2 : f 2 = 0 := LinearMap.mem_ker.mp hf
        fin_cases x <;> simp [K, hf2]⟩
  have hhs : hilbertSchmidtNormSq Measure.count K = 2 := by
    rw [hilbertSchmidtNormSq]; simp [K, Fin.sum_univ_three]; norm_num
  have hle : Module.finrank ℂ V ≤ 2 := by
    have h := (finiteDimensional_of_hilbertSchmidtKernel hK).2; rw [hhs] at h; simpa using h
  have hli : LinearIndependent ℂ (fun i : Fin 2 ↦
      (⟨fun j : Fin 3 ↦ if j.1 = i.1 then 1 else 0, by simp [V]; omega⟩ : V)) :=
    linearIndependent_iff'.mpr fun s c hsum j hj ↦ by
      have hev := congrArg (fun f : V ↦ f.1 ⟨j.1, by omega⟩) hsum
      simp only [Finset.sum_apply, Submodule.coe_sum, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hev
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by
        simp [show j.1 ≠ i.1 from fun h ↦ hij (Fin.ext h.symm)]) (absurd hj)] at hev
      simpa using hev
  exact ⟨hK, hhs, le_antisymm hle (by simpa using hli.fintype_card_le_finrank)⟩
/-- **Ground Evaluation of Proper Standard Parabolic Counts**. -/
theorem properParabolic_counts_eval :
    Fintype.card (ProperParabolicGL 1) = 0 ∧ Fintype.card (ProperParabolicGL 2) = 1 ∧
      Fintype.card (ProperParabolicGL 3) = 3 ∧ Fintype.card (ProperParabolicUnitary 3 0) = 0 ∧
      Fintype.card (ProperParabolicUnitary 2 1) = 1 ∧
      Fintype.card (ProperParabolicUnitary 3 2) = 3 := by simp
/-- **Ground Sharpness of Newton's Power-Sum Bound (`r ≤ N`)** on fourth roots of unity. -/
theorem newton_powerSum_fourthRoots_sharp :
    let γ : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]
    ‖∏ i : Fin 4, γ i‖ = 1 ∧ satakeNewtonPowerSum 4 γ 1 = 0 ∧ satakeNewtonPowerSum 4 γ 2 = 0 ∧
      satakeNewtonPowerSum 4 γ 3 = 0 ∧ ‖satakeNewtonPowerSum 4 γ 4‖ = 4 := by
  intro γ
  refine ⟨by rw [show (∏ i : Fin 4, γ i) = -1 by simp [γ, Fin.prod_univ_four], norm_neg, norm_one],
    by simp [γ, satakeNewtonPowerSum_def, Fin.sum_univ_four],
    by simp [γ, satakeNewtonPowerSum_def, Fin.sum_univ_four, Complex.I_sq],
    by simp [γ, satakeNewtonPowerSum_def, Fin.sum_univ_four, pow_succ],
    by rw [show satakeNewtonPowerSum 4 γ 4 = (4 : ℂ) by
      simp [γ, satakeNewtonPowerSum_def, Fin.sum_univ_four, pow_succ]; ring]; norm_num⟩
/-- **Ground Global Infinite Euler-Product Evaluation (`GL_3 × GL_3` at `s = 2`)** atop live
`natTemperedGL3MirabolicFamily`. -/
theorem natTempered_gl3_globalRankin_at_two :
    let S : Finset ℕ := {0, 1}
    HasProd (fun v : {v : ℕ // v ∉ S} ↦ localRankinEulerS 3 3 (v.1 : ℝ)
        (natTemperedGL3MirabolicFamily.satake v.1) (natTemperedGL3MirabolicFamily.satake v.1) 2)
        (globalRankinEulerS natTemperedGL3MirabolicFamily natTemperedGL3MirabolicFamily S 2) ∧
      globalRankinEulerS natTemperedGL3MirabolicFamily natTemperedGL3MirabolicFamily S 2 ≠ 0 := by
  intro S
  have hβ : ∀ v, v ∉ S → ∀ j : Fin 3, ‖natTemperedGL3MirabolicFamily.satake v j‖ < Real.sqrt v :=
    fun v hv j ↦ (tempered_gl2_gl3_mirabolic_witness (natTemperedGL3MirabolicFamily.one_lt_q hv)
      (s := 2) (by norm_num)).2.2.2.1 j |>.2
  have hE : Summable fun v : {v : ℕ // v ∉ S} ↦
      localSelfRankinEnergy 3 (v.1 : ℝ) (natTemperedGL3MirabolicFamily.satake v.1) 2 := by
    refine .of_nonneg_of_le (fun v ↦ localSelfRankinEnergy_nonneg 3 (Nat.cast_nonneg _) _ _)
      (fun v ↦ ?_) (((Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (2 : ℝ))).mul_left 18
        ).comp_injective Subtype.val_injective)
    have hv2 : (2 : ℝ) ≤ (v.1 : ℝ) := by
      have : v.1 ≠ 0 := fun h ↦ v.2 (by simp [S, h])
      have : v.1 ≠ 1 := fun h ↦ v.2 (by simp [S, h]); exact_mod_cast (show 2 ≤ v.1 by omega)
    have hv1 : (1 : ℝ) < (v.1 : ℝ) := lt_of_lt_of_le one_lt_two hv2
    have hle := localSelfRankinEnergy_le_of_bound (n := 3)
      (α := natTemperedGL3MirabolicFamily.satake v.1) hv1 (θ := 0) (σ := 2) (fun j ↦ by
        rw [Real.rpow_zero, natTemperedGL3MirabolicFamily_satake]
        fin_cases j <;> first | exact norm_one.le | exact Complex.norm_I.le |
          (change ‖(-Complex.I : ℂ)‖ ≤ 1; rw [norm_neg, Complex.norm_I])) (by norm_num)
    have hrho : (v.1 : ℝ) ^ (2 * (0 : ℝ) - 2) ≤ 1 / 2 :=
      (Real.rpow_le_rpow_of_exponent_le hv1.le (by norm_num : 2 * (0 : ℝ) - 2 ≤ -1)).trans
        (by rw [Real.rpow_neg_one, ← one_div]; exact one_div_le_one_div_of_le two_pos hv2)
    refine (hle.trans (div_le_div_of_nonneg_left (c := 1 / 2) (by positivity) (by norm_num)
      (by linarith))).trans_eq ?_
    dsimp only [Function.comp_apply]
    rw [show (2 * (0 : ℝ) - 2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (zero_lt_one.trans hv1).le]
    ring
  have hmain := globalRankinEulerS_hasProd_and_bounds natTemperedGL3MirabolicFamily
    natTemperedGL3MirabolicFamily S subset_rfl hβ hβ (s := 2) (by norm_num) hE hE
  exact ⟨hmain.1, hmain.2.1⟩
/-- **Drop-One Sharpness (Hilbert–Schmidt Integrability)** on `(ℕ, Measure.count)`. -/
theorem infiniteDim_of_nonHilbertSchmidt_kernel :
    let K : ℕ → ℕ → ℂ := fun i j ↦ if i = j then 1 else 0
    let δ : ℕ → ℕ → ℂ := fun n k ↦ if k = n then 1 else 0
    let V : Submodule ℂ (ℕ → ℂ) := Submodule.span ℂ (Set.range δ)
    (∀ x : ℕ, AEStronglyMeasurable (K x) Measure.count ∧
        Integrable (fun y : ℕ ↦ ‖K x y‖ ^ 2) Measure.count) ∧
      (∀ f ∈ V, AEStronglyMeasurable f Measure.count ∧
        Integrable (fun x : ℕ ↦ ‖f x‖ ^ 2) Measure.count) ∧
      (∀ f ∈ V, ∀ x : ℕ, f x = ∫ y : ℕ, K x y * f y ∂Measure.count) ∧
      ¬ Integrable (fun x : ℕ ↦ ∫ y : ℕ, ‖K x y‖ ^ 2 ∂Measure.count) Measure.count ∧
      ¬ FiniteDimensional ℂ V := by
  intro K δ V
  have hpt : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (x : ℕ) (g : ℕ → E), (∀ y, y ≠ x → g y = 0) →
      Integrable g Measure.count ∧ ∫ y : ℕ, g y ∂Measure.count = g x := fun x g hg ↦
    have hint : Integrable g Measure.count := integrable_count_iff.mpr
      (summable_of_ne_finset_zero (s := {x}) fun y hy ↦ by
        simp [hg y (Finset.mem_singleton.not.mp hy)])
    ⟨hint, by rw [integral_countable hint, tsum_eq_single x fun y hy ↦ by simp [hg y hy]]
              simp [Measure.real]⟩
  have hfin_supp : ∀ f ∈ V, (Function.support f).Finite := fun f hf ↦
    Submodule.span_induction (fun _ ⟨n, hn⟩ ↦ hn ▸ (Set.finite_singleton n).subset fun k hk ↦ by
        by_contra hne; exact hk (by simp [δ, show k ≠ n from hne])) (by simp)
      (fun _ _ _ _ h1 h2 ↦ (h1.union h2).subset (Function.support_add _ _))
      (fun _ _ _ h1 ↦ h1.subset fun k hk hfk ↦ hk (by simp [hfk])) hf
  refine ⟨fun x ↦ ⟨(measurable_of_countable _).aestronglyMeasurable,
      (hpt x (fun y ↦ ‖K x y‖ ^ 2) fun y hy ↦ by simp [K, hy.symm]).1⟩,
    fun f hf ↦ ⟨(measurable_of_countable _).aestronglyMeasurable,
      integrable_count_iff.mpr (summable_of_ne_finset_zero (s := (hfin_supp f hf).toFinset)
        fun x hx ↦ by
          have hfx : f x = 0 := by by_contra hne; exact hx ((hfin_supp f hf).mem_toFinset.mpr hne)
          simp [hfx])⟩,
    fun f _ x ↦ by
      simpa [K] using (hpt x (fun y ↦ K x y * f y) fun y hy ↦ by simp [K, hy.symm]).2.symm,
    fun hint ↦ by
      have h1 : ∀ x : ℕ, (∫ y : ℕ, ‖K x y‖ ^ 2 ∂Measure.count) = 1 := fun x ↦ by
        rw [(hpt x (fun y ↦ ‖K x y‖ ^ 2) fun y hy ↦ by simp [K, hy.symm]).2]; simp [K]
      simp_rw [h1] at hint
      exact one_ne_zero (tendsto_nhds_unique (by simp :
        Filter.Tendsto (fun _ : ℕ ↦ ‖(1 : ℝ)‖) Filter.atTop (𝓝 (1 : ℝ)))
        (integrable_count_iff.mp hint).tendsto_atTop_zero),
    not_finiteDimensional_of_linIndep (fun n ↦ (⟨δ n, Submodule.subset_span ⟨n, rfl⟩⟩ : V))
      (linearIndependent_iff'.mpr fun s c hsum j hj ↦ by
        have hev := congrArg (fun f : V ↦ f.1 j) hsum
        simp only [Finset.sum_apply, Submodule.coe_sum, SetLike.val_smul, Pi.smul_apply,
          smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hev
        rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [δ, hij.symm]) (absurd hj)] at hev
        simpa [δ] using hev)⟩
/-- **Drop-One Sharpness (Reproducing Bound at Finite Volume)** on `[0, 1]`. -/
theorem no_pointwiseL2Bound_polySubspace_unitInterval :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let V : Submodule ℂ (ℝ → ℂ) := Submodule.span ℂ (Set.range fun k : ℕ ↦ fun x : ℝ ↦ (x : ℂ) ^ k)
    μ Set.univ = 1 ∧ ¬ FiniteDimensional ℂ V ∧ ∀ κ : ℝ → ℝ, ¬ HasPointwiseL2Bound μ V κ := by
  intro μ V
  have hinf : ¬ FiniteDimensional ℂ V := not_finiteDimensional_of_linIndep
    (fun k ↦ (⟨fun x : ℝ ↦ (x : ℂ) ^ k, Submodule.subset_span ⟨k, rfl⟩⟩ : V))
    (linearIndependent_iff'.mpr fun s c hsum j hj ↦ by
      let P : Polynomial ℂ := ∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ i
      have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
        ((Set.infinite_range_of_injective Nat.cast_injective).mono (by
          rintro _ ⟨n, rfl⟩; have hev := congrArg (fun f : V ↦ f.1 (n : ℝ)) hsum
          simp only [Finset.sum_apply, Submodule.coe_sum, SetLike.val_smul, Pi.smul_apply,
            smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hev
          change Polynomial.evalRingHom (n : ℂ) P = 0; simpa [P, map_sum] using hev))
      have hcoeff : P.coeff j = c j := by
        change Polynomial.lcoeff ℂ j P = c j
        rw [show P = _ from rfl, map_sum, Finset.sum_eq_single j
          (fun i _ hij ↦ by simp [Polynomial.lcoeff_apply, hij.symm]) (absurd hj)]
        simp [Polynomial.lcoeff_apply]
      rw [← hcoeff, hP0, Polynomial.coeff_zero])
  exact ⟨by simp [μ, Real.volume_Icc], hinf,
    fun κ hκ ↦ hinf (finiteDimensional_of_pointwiseL2Bound hκ).1⟩
/-- **Drop-One Sharpness (Harmonic Divergence)** for `q_k = 2 ^ (k + 1)` at `σ₀ = 1 / 2`. -/
theorem geometric_places_converge_below_one_sharpness :
    Summable (fun k : ℕ ↦ ((2 : ℝ) ^ (k + 1))⁻¹) ∧
      Summable (fun k : ℕ ↦
        localSelfRankinEnergy 2 ((2 : ℝ) ^ (k + 1)) temperedDepthZeroGL2Satake (1 / 2)) := by
  refine ⟨by simpa only [one_div, mul_inv, inv_pow, pow_succ] using
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_right (2⁻¹ : ℝ), ?_⟩
  set ρ : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)); have hρ0 : 0 ≤ ρ := Real.rpow_nonneg zero_le_two _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  refine .of_nonneg_of_le (fun k ↦ localSelfRankinEnergy_nonneg 2 (by positivity) _ _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (4 * ρ / (1 - ρ)))
  have hle := localSelfRankinEnergy_le_of_bound (n := 2) (α := temperedDepthZeroGL2Satake)
    (one_lt_pow₀ one_lt_two (Nat.succ_ne_zero k)) (θ := 0) (σ := 1 / 2)
    (fun i ↦ by rw [Real.rpow_zero, norm_temperedDepthZeroGL2Satake_eq_one]) (by norm_num)
  rw [show ((2 : ℝ) ^ (k + 1)) ^ (2 * (0 : ℝ) - 1 / 2) = ρ * ρ ^ k by
    rw [show (2 * (0 : ℝ) - 1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two, show ((k + 1 : ℕ) : ℝ) * -(1 / 2 : ℝ) =
        -(1 / 2 : ℝ) + -(1 / 2 : ℝ) * (k : ℝ) by push_cast; ring,
      Real.rpow_add two_pos, Real.rpow_mul zero_le_two, Real.rpow_natCast]] at hle
  exact (hle.trans (div_le_div_of_nonneg_left (c := 1 - ρ) (by positivity) (by linarith)
    (by nlinarith [pow_le_one₀ hρ0 hρ1.le (n := k)]))).trans_eq (by ring)
/-- **Drop-One Sharpness (Strict Jacquet–Shalika Bound `< √q`)** at the $\mathrm{GL}_2$ trivial
representation. -/
theorem satake_boundary_pole_sharpness {q : ℝ} (hq : 1 < q) :
    (∀ i : Fin 2, ‖gl2TrivialSatake q i‖ ≤ Real.sqrt q) ∧
      localRankinDenom 2 2 (gl2TrivialSatake q) (conjSatake 2 (gl2TrivialSatake q))
        ((q : ℂ) ^ (-(1 : ℂ))) = 0 := by
  have hsh := gl2_trivial_rep_boundary_sharpness hq; refine ⟨fun i ↦ ?_, hsh.2.2.2.2⟩
  fin_cases i
  · exact hsh.2.2.2.1.le
  · have hsq1 : 1 ≤ Real.sqrt q := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq.le
    change ‖((Real.sqrt q : ℂ))⁻¹‖ ≤ Real.sqrt q
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg q)]
    exact (inv_le_one_of_one_le₀ hsq1).trans hsq1
end GroundEvaluationsAndSharpness
end PaperLib.AutomorphicForm
end
