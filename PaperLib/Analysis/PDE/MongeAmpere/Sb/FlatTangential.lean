/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.FlatReflection
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Restriction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder
import TauCeti.Analysis.PDE.Regularity.FlatBoundary
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.Topology.MetricSpace.Holder

/-!
# Tangential Schauder regularity for divergence-form PDEs at a flat boundary

For a uniformly elliptic block-diagonal divergence-form equation `-div(a ∇u) = f` on a half-ball
`B_R⁺` with `C²` coefficients `a`, `α`-Hölder right-hand side `f` vanishing on `{x 0 = 0}`, and
homogeneous boundary condition `u = 0` on `{x 0 = 0}`, this module establishes `C^{1,α}` gradient
regularity and `C^{0,α}` regularity of all tangential second derivatives `∇(∂_γ u)` (`γ ≠ 0`) up to
the flat boundary on `closedBall 0 (R / 2)`.

## Main declarations

* `TauCeti.PDE.matrixBilinearForm_reflect0_of_block`: reflection invariance of block-diagonal
  matrix bilinear forms.
* `TauCeti.PDE.energyFormH1_oddReflect_eq_setIntegral`: the odd reflection `ũ` of `u` solves the
  even-reflected equation `-div(ã ∇ũ) = oddReflect f` on `B_r`.
* `TauCeti.PDE.exists_divField_of_holderOnWith`: represents an `α`-Hölder scalar function on a ball
  as the weak divergence of an `α`-Hölder vector field.
* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_neg_sub_of_lipschitzOnWith`: moves a weak
  directional derivative across a Lipschitz-coefficient energy form.
* `TauCeti.PDE.exists_holderOnWith_grad_and_tangential_hessian_of_flat_vanish`: full `C^{1,α}`
  gradient and `C^{0,α}` tangential Hessian regularity up to `{x 0 = 0}`.
-/

public section

noncomputable section

open Filter InnerProductSpace LineDeriv Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

open MongeAmpere (ballOpen reflect0 reflect0_apply_zero oddReflect)

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Block-diagonal reflection algebra and half-ball localization -/

section ReflectionAlgebra

/-- A matrix whose `(0, j)` and `(j, 0)` entries vanish for `j ≠ 0` has `reflect0`-invariant
bilinear form. -/
theorem matrixBilinearForm_reflect0_of_block {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hblock : ∀ j : Fin (m + 1), j ≠ 0 → A 0 j = 0 ∧ A j 0 = 0)
    (η ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    matrixBilinearForm A (reflect0 m η) (reflect0 m ξ) = matrixBilinearForm A η ξ := by
  simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp only [reflect0_apply_zero]
      ring
    · simp [(hblock j hj).1]
  · by_cases hj : j = 0
    · subst hj
      simp [(hblock i hi).2]
    · simp [reflect0_apply_ne _ hi, reflect0_apply_ne _ hj]

/-- Gradient of `φ ∘ reflect0 m` equals `reflect0 m ∘ (∇ φ) ∘ reflect0 m`. -/
theorem gradient_comp_reflect0 {m : ℕ} {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hφ : DifferentiableAt ℝ φ (reflect0 m x)) :
    ∇ (fun y ↦ φ (reflect0 m y)) x = reflect0 m (∇ φ (reflect0 m x)) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  have hd : HasFDerivAt (fun y ↦ φ (reflect0 m y))
      ((fderiv ℝ φ (reflect0 m x)).comp (reflect0 m).toContinuousLinearMap) x :=
    hφ.hasFDerivAt.comp x (reflect0 m).toContinuousLinearMap.hasFDerivAt
  rw [inner_gradient_left, hd.fderiv, ContinuousLinearMap.comp_apply,
    inner_reflect0_left, inner_gradient_left]
  rfl

/-- Intersecting `halfBallOpen m R` with `ballOpen m r` gives `halfBallOpen m r` when `r ≤ R`. -/
theorem halfBallOpen_inf_ballOpen {m : ℕ} {r R : ℝ} (hr : r ≤ R) :
    halfBallOpen m R ⊓ ballOpen m r = halfBallOpen m r := by
  ext x
  simp only [Opens.coe_inf, mem_inter_iff]
  exact ⟨fun ⟨⟨_, hx0⟩, hxr⟩ ↦ ⟨hxr, hx0⟩, fun ⟨hxr, hx0⟩ ↦ ⟨⟨ball_subset_ball hr hxr, hx0⟩, hxr⟩⟩

/-- Helper: restricting the local `W1p0` vanishing condition along an inclusion of open sets `V ≤ Ω`
that agrees with `Ω` inside an open set `U`. -/
private theorem restrict_hu0_of_le {m : ℕ} {Ω U V : Opens (Euc m)}
    (hle : V ≤ Ω) (hinter : (Ω : Set (Euc m)) ∩ (U : Set (Euc m)) = (V : Set (Euc m)) ∩ U)
    {u : W1p volume Ω 2}
    (hu0 : ∀ ψ : Euc m → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (U : Set (Euc m)) →
      ∃ v : W1p0 volume Ω 2,
        W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω] fun x ↦ ψ x * W1p.value u x) :
    ∀ ψ : Euc m → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (U : Set (Euc m)) →
      ∃ v : W1p0 volume V 2,
        W1p.value (v : W1p volume V 2) =ᵐ[volume.restrict V]
          fun x ↦ ψ x * W1p.value (W1p.restrictL hle u) x := by
  have hle_set : (V : Set (Euc m)) ⊆ (Ω : Set (Euc m)) := SetLike.coe_subset_coe.2 hle
  intro ψ hψ_cd hψ_cpt hψ_supp
  obtain ⟨v, hv⟩ := hu0 ψ hψ_cd hψ_cpt hψ_supp
  have hv_mem : W1p.restrictL hle (v : W1p volume Ω 2) ∈ w1p0Submodule volume V 2 := by
    refine W1p.mem_w1p0Submodule_of_inter_eq_of_isCompact
      (Ω := Ω) (U := U) (V := V) (K := tsupport ψ) hinter hψ_cpt.isCompact hψ_supp v.2 ?_ ?_
    · filter_upwards [hv] with x hx hnx
      rw [hx, image_eq_zero_of_notMem_tsupport hnx, zero_mul]
    · filter_upwards [W1p.value_restrictL_ae hle (v : W1p volume Ω 2),
        ae_restrict_mem V.isOpen.measurableSet] with x hx hxr
      rw [hx, indicator_of_mem (hle_set hxr)]
  refine ⟨⟨W1p.restrictL hle (v : W1p volume Ω 2), hv_mem⟩, ?_⟩
  filter_upwards [W1p.value_restrictL_ae hle (v : W1p volume Ω 2),
    W1p.value_restrictL_ae hle u, ae_restrict_of_ae_restrict_of_subset hle_set hv] with x h1 h2 h3
  rw [h1, h2, h3]

/-- The flat-boundary vanishing condition `hu0` passes from `halfBallOpen m R` to any smaller
`halfBallOpen m r` (`r ≤ R`). -/
theorem restrict_hu0_halfBallOpen {m : ℕ} {r R : ℝ} (hr : r ≤ R)
    {u : W1p volume (halfBallOpen m R) 2}
    (hu0 : ∀ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R →
      ∃ v : W1p0 volume (halfBallOpen m R) 2,
        W1p.value (v : W1p volume (halfBallOpen m R) 2) =ᵐ[volume.restrict (halfBallOpen m R)]
          fun x ↦ ψ x * W1p.value u x) :
    ∀ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r →
      ∃ v : W1p0 volume (halfBallOpen m r) 2,
        W1p.value (v : W1p volume (halfBallOpen m r) 2) =ᵐ[volume.restrict (halfBallOpen m r)]
          fun x ↦ ψ x * W1p.value (W1p.restrictL
            (fun _ hx ↦ ⟨ball_subset_ball hr hx.1, hx.2⟩ :
              halfBallOpen m r ≤ halfBallOpen m R) u) x :=
  restrict_hu0_of_le (Ω := halfBallOpen m R) (U := ballOpen m r) (V := halfBallOpen m r)
    (fun _ hx ↦ ⟨ball_subset_ball hr hx.1, hx.2⟩)
    (by
      ext x
      simp only [mem_inter_iff]
      exact ⟨fun ⟨⟨_, hx0⟩, hxr⟩ ↦ ⟨⟨hxr, hx0⟩, hxr⟩,
        fun ⟨⟨hxr, hx0⟩, _⟩ ↦ ⟨⟨ball_subset_ball hr hxr, hx0⟩, hxr⟩⟩)
    (fun ψ h1 h2 h3 ↦ hu0 ψ h1 h2 (h3.trans (ball_subset_ball hr)))

end ReflectionAlgebra

/-! ## Weak equation for the odd reflection on a full ball -/

section ReflectedEquation

/-- If `u ∈ H¹(B_r⁺)` solves `-div(a ∇u) = f` on `B_r⁺` with block-diagonal `a`, then its odd
reflection `ũ ∈ H¹(B_r)` solves `-div(ã ∇ũ) = oddReflect f` against test functions on `B_r`. -/
theorem energyFormH1_oddReflect_eq_setIntegral {m : ℕ} {r : ℝ}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam Lam : ℝ}
    (ha_ue : UniformlyEllipticOn (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r) a lam Lam)
    (ha_cont : ∀ i j, ContinuousOn (fun x ↦ a x i j)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r))
    (ha_block : ∀ x ∈ (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ∀ j : Fin (m + 1), j ≠ 0 → a x 0 j = 0 ∧ a x j 0 = 0)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf_int : IntegrableOn (oddReflect f) (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r) volume)
    {u : W1p volume (halfBallOpen m r) 2} {uT : W1p volume (ballOpen m r) 2}
    (huT_grad : W1p.gradient uT =ᵐ[volume.restrict (ballOpen m r)]
      gradOddReflectHalf r (W1p.gradient u))
    (hu : ∀ v : W1p0 volume (halfBallOpen m r) 2,
      energyFormH1 a 0 0 u (v : W1p volume (halfBallOpen m r) 2) =
        ∫ x in halfBallOpen m r, f x * W1p.value (v : W1p volume (halfBallOpen m r) 2) x)
    (φ : 𝓓(ballOpen m r, ℝ)) :
    energyFormH1 (evenReflectMatrix a) 0 0 uT (W1p.ofTestFunctionₗ volume (ballOpen m r) 2 φ) =
      ∫ x in ballOpen m r, oddReflect f x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
  have hS : MeasurableSet (halfBallOpen m r : Set (Euc m)) :=
    (halfBallOpen m r).isOpen.measurableSet
  let _ : IsFiniteMeasure (volume.restrict (ballOpen m r : Set (Euc m))) :=
    isFiniteMeasure_restrict.2 (measure_ball_lt_top (x := (0 : Euc m)) (r := r)).ne
  let _ : IsFiniteMeasure (volume.restrict (halfBallOpen m r : Set (Euc m))) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top
      (measure_ball_lt_top (x := (0 : Euc m)) (r := r)).ne
      (measure_mono (inter_subset_left : (halfBallOpen m r : Set (Euc m)) ⊆ ball 0 r)))
  -- Construct `ψ(x) = φ(x) - φ(reflect0 m x) ∈ H¹₀(B_r⁺)`.
  let ψ : Euc m → ℝ := fun x ↦ (φ : Euc m → ℝ) x - (φ : Euc m → ℝ) (reflect0 m x)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    φ.contDiff.sub (φ.contDiff.comp (reflect0 m).toContinuousLinearEquiv.contDiff)
  have hψ_cpt : HasCompactSupport ψ :=
    φ.hasCompactSupport.sub (φ.hasCompactSupport.comp_homeomorph (reflect0 m).toHomeomorph)
  have hψ_supp : tsupport ψ ⊆ ball (0 : Euc m) r := by
    refine (tsupport_sub _ _).trans (union_subset φ.tsupport_subset ?_)
    intro x hx
    have hts := tsupport_comp_subset_preimage (φ : Euc m → ℝ) (reflect0 m).continuous hx
    exact reflect0_mem_ball.1 (φ.tsupport_subset hts)
  have hψ_zero : ∀ x : Euc m, x 0 = 0 → ψ x = 0 := fun x hx0 ↦ by
    simp [ψ, reflect0_eq_self_of_zero hx0]
  have hψ_mem : MemLp ψ 2 (volume.restrict (halfBallOpen m r)) := by
    obtain ⟨C, hC⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_cpt
    exact MemLp.of_bound hψ_cd.continuous.aestronglyMeasurable C (ae_of_all _ hC)
  have hgψ_mem : MemLp (∇ ψ) 2 (volume.restrict (halfBallOpen m r)) := by
    have hc : Continuous (∇ ψ) :=
      ((InnerProductSpace.toDual ℝ (Euc m)).symm.continuous).comp
        (hψ_cd.continuous_fderiv (by simp))
    have hcpt : HasCompactSupport (∇ ψ) := (hψ_cpt.fderiv (𝕜 := ℝ)).comp_left (map_zero _)
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcpt
    exact MemLp.of_bound hc.aestronglyMeasurable C (ae_of_all _ hC)
  obtain ⟨v, hv_val, hv_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn (hψ_cd.of_le (by simp)).contDiffOn
      hψ_mem hgψ_mem
  have hv0 : v ∈ w1p0Submodule volume (halfBallOpen m r) 2 := by
    refine W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
      (isBounded_ball.subset inter_subset_left) hψ_cd.continuous.continuousOn ?_ hv_val
    intro x hx
    have hx_cl : x ∈ closure (ball (0 : Euc m) r ∩ {z : Euc m | 0 < z 0}) := hx.1
    have hx_nint : x ∉ ball (0 : Euc m) r ∩ {z : Euc m | 0 < z 0} := by
      simpa [(halfBallOpen m r).isOpen.interior_eq] using hx.2
    have hx_nn : 0 ≤ x 0 :=
      closure_minimal
        (inter_subset_right.trans fun z hz ↦ show (0 : ℝ) ≤ z 0 from le_of_lt hz)
        (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous) hx_cl
    by_cases hx0 : x 0 = 0
    · exact hψ_zero x hx0
    · have hpos : 0 < x 0 := lt_of_le_of_ne hx_nn (Ne.symm hx0)
      have hnb : x ∉ ball (0 : Euc m) r := fun hb ↦ hx_nint ⟨hb, hpos⟩
      exact image_eq_zero_of_notMem_tsupport fun hs ↦ hnb (hψ_supp hs)
  have hgradψ : ∀ x : Euc m, ∇ ψ x =
      ∇ (φ : Euc m → ℝ) x - reflect0 m (∇ (φ : Euc m → ℝ) (reflect0 m x)) := fun x ↦ by
    have h1 : DifferentiableAt ℝ (fun y ↦ (φ : Euc m → ℝ) y) x :=
      φ.contDiff.differentiable (by simp) x
    have h2 : DifferentiableAt ℝ (fun y ↦ (φ : Euc m → ℝ) (reflect0 m y)) x :=
      (φ.contDiff.differentiable (by simp) (reflect0 m x)).comp x
        (reflect0 m).toContinuousLinearMap.differentiableAt
    have hsub : ∇ ψ x = ∇ (φ : Euc m → ℝ) x - ∇ (fun y ↦ (φ : Euc m → ℝ) (reflect0 m y)) x := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_gradient_left, inner_sub_left, inner_gradient_left, inner_gradient_left]
      change fderiv ℝ (fun y ↦ (φ : Euc m → ℝ) y - (φ : Euc m → ℝ) (reflect0 m y)) x w = _
      rw [fderiv_fun_sub h1 h2, sub_apply]
    rw [hsub, gradient_comp_reflect0 (φ.contDiff.differentiable (by simp) (reflect0 m x))]
  -- Continuity and integrability of the reflected energy integrand on `B_r`.
  have hgφ_cont : Continuous (∇ (φ : Euc m → ℝ)) :=
    ((InnerProductSpace.toDual ℝ (Euc m)).symm.continuous).comp
      (φ.contDiff.continuous_fderiv (by simp))
  have hgφ_cpt : HasCompactSupport (∇ (φ : Euc m → ℝ)) :=
    (φ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left (map_zero _)
  obtain ⟨Cφ, hCφ⟩ := hgφ_cont.bounded_above_of_compact_support hgφ_cpt
  have hG_int : IntegrableOn (gradOddReflectHalf r (W1p.gradient u))
      (ball (0 : Euc m) r) volume :=
    ((Lp.memLp (W1p.gradient uT)).ae_eq huT_grad).integrable one_le_two
  have hint_lhs : IntegrableOn (fun x ↦ matrixBilinearForm (evenReflectMatrix a x)
      (∇ (φ : Euc m → ℝ) x) (gradOddReflectHalf r (W1p.gradient u) x))
      (ball (0 : Euc m) r) volume := by
    have hfun_eq : (fun x ↦ matrixBilinearForm (evenReflectMatrix a x)
        (∇ (φ : Euc m → ℝ) x) (gradOddReflectHalf r (W1p.gradient u) x)) =
        fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (∇ (φ : Euc m → ℝ) x i) *
            (evenReflectMatrix a x i j * gradOddReflectHalf r (W1p.gradient u) x j) := by
      ext x
      simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    have haesm : AEStronglyMeasurable (fun x ↦ matrixBilinearForm (evenReflectMatrix a x)
        (∇ (φ : Euc m → ℝ) x) (gradOddReflectHalf r (W1p.gradient u) x))
        (volume.restrict (ball (0 : Euc m) r)) := by
      rw [hfun_eq]
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
      have ha_ij : ContinuousOn (fun x ↦ evenReflectMatrix a x i j) (ball (0 : Euc m) r) :=
        (ha_cont i j).comp (lipschitzWith_one_fold0 m).continuous.continuousOn
          fun _ hx ↦ fold0_mem_ball hx
      exact (((EuclideanSpace.proj i).continuous.comp hgφ_cont).aestronglyMeasurable).mul
        ((ha_ij.aestronglyMeasurable isOpen_ball.measurableSet).mul
          ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable
            hG_int.aestronglyMeasurable))
    refine (hG_int.norm.const_mul (Lam * Cφ)).mono' haesm ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    have hbd := ha_ue.upper_bound (fold0_mem_ball hx) (∇ (φ : Euc m → ℝ) x)
      (gradOddReflectHalf r (W1p.gradient u) x)
    rw [Real.norm_eq_abs, matrixBilinearForm_apply]
    refine hbd.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hCφ x) ha_ue.upper_nonneg) (norm_nonneg _)
  have hint_rhs : IntegrableOn (fun x ↦ oddReflect f x * (φ : Euc m → ℝ) x)
      (ball (0 : Euc m) r) volume := by
    obtain ⟨Mφ, hMφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    have h1 := Integrable.bdd_mul hf_int φ.continuous.aestronglyMeasurable (ae_of_all _ hMφ)
    exact h1.congr (ae_of_all _ fun x ↦ mul_comm _ _)
  have hgrad_pos : ∀ x ∈ (halfBallOpen m r : Set (Euc m)),
      gradOddReflectHalf r (W1p.gradient u) x = W1p.gradient u x := fun x hx ↦ by
    have hnr : reflect0 m x ∉ (halfBallOpen m r : Set (Euc m)) := fun h ↦ by
      have : 0 < -x 0 := by simpa [reflect0_apply_zero] using h.2
      have hx0 : 0 < x 0 := hx.2; linarith
    change (halfBallOpen m r : Set (Euc m)).indicator (W1p.gradient u) x -
      reflect0 m ((halfBallOpen m r : Set (Euc m)).indicator (W1p.gradient u) (reflect0 m x)) = _
    simp [indicator_of_mem hx, indicator_of_notMem hnr]
  have hgrad_neg : ∀ x ∈ (halfBallOpen m r : Set (Euc m)),
      gradOddReflectHalf r (W1p.gradient u) (reflect0 m x) =
        -reflect0 m (W1p.gradient u x) := fun x hx ↦ by
    have hnr : reflect0 m x ∉ (halfBallOpen m r : Set (Euc m)) := fun h ↦ by
      have : 0 < -x 0 := by simpa [reflect0_apply_zero] using h.2
      have hx0 : 0 < x 0 := hx.2; linarith
    change (halfBallOpen m r : Set (Euc m)).indicator (W1p.gradient u) (reflect0 m x) -
      reflect0 m ((halfBallOpen m r : Set (Euc m)).indicator (W1p.gradient u)
        (reflect0 m (reflect0 m x))) = _
    simp [indicator_of_notMem hnr, indicator_of_mem hx, reflect0_reflect0]
  -- Rewrite LHS via `setIntegral_ball_eq_add_reflect0` and reduce to `energyFormH1 a 0 0 u v`.
  have hlhs_eq : energyFormH1 (evenReflectMatrix a) 0 0 uT
      (W1p.ofTestFunctionₗ volume (ballOpen m r) 2 φ) =
      energyFormH1 a 0 0 u v := by
    rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral]
    have h1 : ∫ x in ballOpen m r, matrixBilinearForm (evenReflectMatrix a x)
        (W1p.gradient (W1p.ofTestFunctionₗ volume (ballOpen m r) 2 φ) x) (W1p.gradient uT x) =
        ∫ x in ball (0 : Euc m) r, matrixBilinearForm (evenReflectMatrix a x)
          (∇ (φ : Euc m → ℝ) x) (gradOddReflectHalf r (W1p.gradient u) x) := by
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ, huT_grad] with x hφx hgx
      rw [W1p.gradient_ofTestFunctionₗ, hφx, hgx]
    rw [h1, setIntegral_ball_eq_add_reflect0 hint_lhs]
    have hpos : ∫ x in halfBallOpen m r, matrixBilinearForm (evenReflectMatrix a x)
        (∇ (φ : Euc m → ℝ) x) (gradOddReflectHalf r (W1p.gradient u) x) =
        ∫ x in halfBallOpen m r, matrixBilinearForm (a x)
          (∇ (φ : Euc m → ℝ) x) (W1p.gradient u x) :=
      setIntegral_congr_fun hS fun x hx ↦ by
        rw [evenReflectMatrix_of_nonneg a (le_of_lt hx.2), hgrad_pos x hx]
    have hneg : ∫ x in halfBallOpen m r, matrixBilinearForm (evenReflectMatrix a (reflect0 m x))
        (∇ (φ : Euc m → ℝ) (reflect0 m x)) (gradOddReflectHalf r (W1p.gradient u) (reflect0 m x)) =
        ∫ x in halfBallOpen m r, -matrixBilinearForm (a x)
          (reflect0 m (∇ (φ : Euc m → ℝ) (reflect0 m x))) (W1p.gradient u x) :=
      setIntegral_congr_fun hS fun x hx ↦ by
        rw [evenReflectMatrix_reflect0, evenReflectMatrix_of_nonneg a (le_of_lt hx.2),
          hgrad_neg x hx, map_neg,
          ← matrixBilinearForm_reflect0_of_block (ha_block x hx)
            (∇ (φ : Euc m → ℝ) (reflect0 m x)) (reflect0 m (W1p.gradient u x)), reflect0_reflect0]
    have hint_p : IntegrableOn (fun x ↦ matrixBilinearForm (a x)
        (∇ (φ : Euc m → ℝ) x) (W1p.gradient u x)) (halfBallOpen m r) volume :=
      (hint_lhs.mono_set inter_subset_left).congr_fun (fun x hx ↦ by
        dsimp only
        rw [evenReflectMatrix_of_nonneg a (le_of_lt hx.2), hgrad_pos x hx]) hS
    have hint_n : IntegrableOn (fun x ↦ -matrixBilinearForm (a x)
        (reflect0 m (∇ (φ : Euc m → ℝ) (reflect0 m x))) (W1p.gradient u x))
        (halfBallOpen m r) volume := by
      have hcomp : IntegrableOn (fun x ↦ matrixBilinearForm (evenReflectMatrix a (reflect0 m x))
          (∇ (φ : Euc m → ℝ) (reflect0 m x))
          (gradOddReflectHalf r (W1p.gradient u) (reflect0 m x)))
          (halfBallOpen m r) volume := by
        have hsub : reflect0 m '' (halfBallOpen m r : Set (Euc m)) ⊆ ball (0 : Euc m) r := by
          rintro _ ⟨x, hx, rfl⟩; exact reflect0_mem_ball.2 hx.1
        have hmp := (measurePreserving_reflect0 m).restrict_image_emb
          (reflect0 m).toHomeomorph.isOpenEmbedding.measurableEmbedding
          (halfBallOpen m r : Set (Euc m))
        exact hmp.integrable_comp_of_integrable (hint_lhs.mono_set hsub)
      refine hcomp.congr_fun (fun x hx ↦ ?_) hS
      dsimp only
      rw [evenReflectMatrix_reflect0, evenReflectMatrix_of_nonneg a (le_of_lt hx.2),
        hgrad_neg x hx, map_neg,
        ← matrixBilinearForm_reflect0_of_block (ha_block x hx)
          (∇ (φ : Euc m → ℝ) (reflect0 m x)) (reflect0 m (W1p.gradient u x)), reflect0_reflect0]
    rw [hpos, hneg, ← integral_add hint_p hint_n]
    refine integral_congr_ae ?_
    filter_upwards [hv_grad] with x hx
    rw [hx, hgradψ, map_sub, sub_apply, sub_eq_add_neg]
  -- Rewrite RHS via `setIntegral_ball_eq_add_reflect0` and compare with `hu ⟨v, hv0⟩`.
  have hrhs_eq : ∫ x in ballOpen m r, oddReflect f x * (φ : Euc m → ℝ) x =
      ∫ x in halfBallOpen m r, f x * W1p.value v x := by
    change ∫ x in ball (0 : Euc m) r, oddReflect f x * (φ : Euc m → ℝ) x = _
    rw [setIntegral_ball_eq_add_reflect0 hint_rhs]
    have hpos : ∫ x in halfBallOpen m r, oddReflect f x * (φ : Euc m → ℝ) x =
        ∫ x in halfBallOpen m r, f x * (φ : Euc m → ℝ) x :=
      setIntegral_congr_fun hS fun x hx ↦ by rw [oddReflect_of_nonneg f (le_of_lt hx.2)]
    have hneg : ∫ x in halfBallOpen m r,
        oddReflect f (reflect0 m x) * (φ : Euc m → ℝ) (reflect0 m x) =
        ∫ x in halfBallOpen m r, -(f x * (φ : Euc m → ℝ) (reflect0 m x)) :=
      setIntegral_congr_fun hS fun x hx ↦ by
        have hlt : (reflect0 m x) 0 < 0 := by
          rw [reflect0_apply_zero]; have hx0 : 0 < x 0 := hx.2; linarith
        rw [oddReflect_of_neg f hlt, reflect0_reflect0, neg_mul]
    have hint_p : IntegrableOn (fun x ↦ f x * (φ : Euc m → ℝ) x) (halfBallOpen m r) volume :=
      (hint_rhs.mono_set inter_subset_left).congr_fun
        (fun x hx ↦ by dsimp only; rw [oddReflect_of_nonneg f (le_of_lt hx.2)]) hS
    have hint_n : IntegrableOn (fun x ↦ -(f x * (φ : Euc m → ℝ) (reflect0 m x)))
        (halfBallOpen m r) volume := by
      have hcomp : IntegrableOn (fun x ↦ oddReflect f (reflect0 m x) *
          (φ : Euc m → ℝ) (reflect0 m x)) (halfBallOpen m r) volume := by
        have hsub : reflect0 m '' (halfBallOpen m r : Set (Euc m)) ⊆ ball (0 : Euc m) r := by
          rintro _ ⟨x, hx, rfl⟩; exact reflect0_mem_ball.2 hx.1
        have hmp := (measurePreserving_reflect0 m).restrict_image_emb
          (reflect0 m).toHomeomorph.isOpenEmbedding.measurableEmbedding
          (halfBallOpen m r : Set (Euc m))
        exact hmp.integrable_comp_of_integrable (hint_rhs.mono_set hsub)
      refine hcomp.congr_fun (fun x hx ↦ ?_) hS
      dsimp only
      have hlt : (reflect0 m x) 0 < 0 := by
        rw [reflect0_apply_zero]; have hx0 : 0 < x 0 := hx.2; linarith
      rw [oddReflect_of_neg f hlt, reflect0_reflect0, neg_mul]
    rw [hpos, hneg, ← integral_add hint_p hint_n]
    refine integral_congr_ae ?_
    filter_upwards [hv_val] with x hx
    rw [hx]
    change f x * (φ : Euc m → ℝ) x + -(f x * (φ : Euc m → ℝ) (reflect0 m x)) =
      f x * ((φ : Euc m → ℝ) x - (φ : Euc m → ℝ) (reflect0 m x))
    ring
  rw [hlhs_eq, hrhs_eq]
  exact hu ⟨v, hv0⟩

end ReflectedEquation

/-! ## Divergence-form primitive of a Hölder function on a ball -/

section DivergencePrimitive

/-- Represent an `α`-Hölder scalar function `f` on `ball 0 R` as the weak divergence of an
`α`-Hölder vector field `G` on `ball 0 R`: `∫_{B_R} ⟪G, ∇φ⟫ = ∫_{B_R} f φ`. -/
theorem exists_divField_of_holderOnWith {m : ℕ} {R : ℝ} (hR : 0 < R)
    {α Kf : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : HolderOnWith Kf α f (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)) :
    ∃ (G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) (KG : ℝ≥0),
      HolderOnWith KG α G (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) ∧
      ∀ φ : 𝓓(ballOpen m R, ℝ),
        ∫ x in ballOpen m R, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ =
          ∫ x in ballOpen m R, f x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
  let M : ℝ := |f 0| + (Kf : ℝ) * R ^ (α : ℝ)
  have hM : 0 ≤ M := by positivity
  have hf_bdd : ∀ x ∈ ball (0 : Euc m) R, |f x| ≤ M := fun x hx ↦ by
    have h0 : (0 : Euc m) ∈ ball (0 : Euc m) R := mem_ball_self hR
    have hd := hf.dist_le hx h0
    rw [Real.dist_eq, dist_zero_right] at hd
    have hpow : ‖x‖ ^ (α : ℝ) ≤ R ^ (α : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) (le_of_lt (by simpa [mem_ball, dist_zero_right] using hx))
        α.coe_nonneg
    have h1 : |f x| - |f 0| ≤ |f x - f 0| := abs_sub_abs_le_abs_sub (f x) (f 0)
    have h2 : (Kf : ℝ) * ‖x‖ ^ (α : ℝ) ≤ (Kf : ℝ) * R ^ (α : ℝ) :=
      mul_le_mul_of_nonneg_left hpow Kf.coe_nonneg
    linarith
  obtain ⟨fe, hfe_hol, hfe_bdd, hfe_eq⟩ :=
    exists_holderWith_extension hα hα1 hM hf hf_bdd
  have hfe_cont : Continuous fe := hfe_hol.continuous hα
  let e0 : Euc m := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let h : Euc m → ℝ := fun x ↦ ∫ s in (0 : ℝ)..(x 0), fe (x + (s - x 0) • e0)
  let G : Euc m → Euc m := fun x ↦ (-h x) • e0
  -- Helper: transverse projection `x ↦ x - (x 0) • e0` is 1-Lipschitz.
  have hproj_norm : ∀ x y : Euc m, ‖(x - (x 0) • e0) - (y - (y 0) • e0)‖ ≤ ‖x - y‖ := fun x y ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    by_cases hi : i = 0
    · subst hi
      have h0 : ((x - x 0 • e0) - (y - y 0 • e0)) 0 = 0 := by
        simp [e0, EuclideanSpace.single]
      rw [h0, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
    · simp [e0, EuclideanSpace.single, hi]
  -- `G` is `α`-Hölder on every ball `ball 0 R'` (`R' > 0`).
  have hG_hol_any : ∀ R' : ℝ, 0 < R' →
      HolderOnWith ((R' * (Kf : ℝ) + M * (2 * R') ^ (1 - (α : ℝ))).toNNReal) α G
        (ball (0 : Euc m) R') := fun R' hR' ↦ by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hKG_nonneg : 0 ≤ R' * (Kf : ℝ) + M * (2 * R') ^ (1 - (α : ℝ)) := by positivity
    rw [Real.coe_toNNReal _ hKG_nonneg]
    have hdistG : dist (G x) (G y) = |h y - h x| := by
      rw [dist_eq_norm]
      change ‖(-h x) • e0 - (-h y) • e0‖ = |h y - h x|
      rw [← sub_smul, norm_smul, he0, mul_one, Real.norm_eq_abs]
      ring_nf
    rw [hdistG]
    let fx : ℝ → ℝ := fun s ↦ fe ((x - (x 0) • e0) + s • e0)
    let fy : ℝ → ℝ := fun s ↦ fe ((y - (y 0) • e0) + s • e0)
    have hfx_cont : Continuous fx :=
      hfe_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hfy_cont : Continuous fy :=
      hfe_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hhx : h x = ∫ s in (0 : ℝ)..(x 0), fx s := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      congr 1; module
    have hhy : h y = ∫ s in (0 : ℝ)..(y 0), fy s := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      congr 1; module
    have hsplit : h y - h x =
        (∫ s in (0 : ℝ)..(x 0), (fy s - fx s)) + ∫ s in (x 0)..(y 0), fy s := by
      rw [hhx, hhy, intervalIntegral.integral_sub (hfy_cont.intervalIntegrable (μ := volume) _ _)
        (hfx_cont.intervalIntegrable (μ := volume) _ _)]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hfy_cont.intervalIntegrable (μ := volume) (0 : ℝ) (x 0))
        (hfy_cont.intervalIntegrable (μ := volume) (x 0) (y 0))
      linarith
    have hx0_le : |x 0| ≤ R' := by
      have h1 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
      exact h1.trans (le_of_lt (by simpa [mem_ball, dist_zero_right] using hx))
    have hterm1 : |∫ s in (0 : ℝ)..(x 0), (fy s - fx s)| ≤
        R' * (Kf : ℝ) * dist x y ^ (α : ℝ) := by
      have hpt : ∀ s ∈ uIoc (0 : ℝ) (x 0), ‖fy s - fx s‖ ≤ (Kf : ℝ) * dist x y ^ (α : ℝ) :=
        fun s _ ↦ by
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          refine (hfe_hol.dist_le _ _).trans ?_
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg ?_ α.coe_nonneg)
            Kf.coe_nonneg
          rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, norm_sub_rev]
          exact hproj_norm x y
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero] at hint_le
      calc |∫ s in (0 : ℝ)..(x 0), (fy s - fx s)|
          ≤ (Kf : ℝ) * dist x y ^ (α : ℝ) * |x 0| := hint_le
        _ ≤ (Kf : ℝ) * dist x y ^ (α : ℝ) * R' :=
            mul_le_mul_of_nonneg_left hx0_le (by positivity)
        _ = R' * (Kf : ℝ) * dist x y ^ (α : ℝ) := by ring
    have hterm2 : |∫ s in (x 0)..(y 0), fy s| ≤
        M * (2 * R') ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
      have hpt : ∀ s ∈ uIoc (x 0) (y 0), ‖fy s‖ ≤ M := fun s _ ↦ by
        rw [Real.norm_eq_abs]; exact hfe_bdd _
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs] at hint_le
      have hxy0 : |y 0 - x 0| ≤ dist x y := by
        rw [dist_eq_norm, norm_sub_rev]
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - x) 0
      have hdist_le : dist x y ≤ 2 * R' := by
        calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
          _ ≤ R' + R' := add_le_add (le_of_lt (by simpa [mem_ball] using hx))
              (le_of_lt (by simpa [mem_ball, dist_comm] using hy))
          _ = 2 * R' := by ring
      have hpow : dist x y ≤ (2 * R') ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
        have h1 : dist x y = dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
          rw [← Real.rpow_add_of_nonneg dist_nonneg (sub_nonneg.2 (by exact_mod_cast hα1))
            α.coe_nonneg, sub_add_cancel, Real.rpow_one]
        conv_lhs => rw [h1]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow dist_nonneg hdist_le (sub_nonneg.2 (by exact_mod_cast hα1)))
          (Real.rpow_nonneg dist_nonneg _)
      calc |∫ s in (x 0)..(y 0), fy s|
          ≤ M * |y 0 - x 0| := hint_le
        _ ≤ M * dist x y := mul_le_mul_of_nonneg_left hxy0 hM
        _ ≤ M * ((2 * R') ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow hM
        _ = M * (2 * R') ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by ring
    rw [hsplit]
    calc |(∫ s in (0 : ℝ)..(x 0), (fy s - fx s)) + ∫ s in (x 0)..(y 0), fy s|
        ≤ |∫ s in (0 : ℝ)..(x 0), (fy s - fx s)| + |∫ s in (x 0)..(y 0), fy s| := abs_add_le _ _
      _ ≤ R' * (Kf : ℝ) * dist x y ^ (α : ℝ) +
            M * (2 * R') ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := add_le_add hterm1 hterm2
      _ = (R' * (Kf : ℝ) + M * (2 * R') ^ (1 - (α : ℝ))) * dist x y ^ (α : ℝ) := by ring
  -- Weak divergence identity via `orthogonalLineEquiv` and 1D FTC on `[-R, R]`.
  refine ⟨G, _, hG_hol_any R hR, fun φ ↦ ?_⟩
  have hG_cont : Continuous G := continuous_iff_continuousAt.2 fun x ↦
    ((hG_hol_any (‖x‖ + 1) (by positivity)).continuousOn hα).continuousAt
      (isOpen_ball.mem_nhds (by simp [mem_ball]))
  have hgφ_cont : Continuous (∇ (φ : Euc m → ℝ)) :=
    ((InnerProductSpace.toDual ℝ (Euc m)).symm.continuous).comp
      (φ.contDiff.continuous_fderiv (by simp))
  have hgφ_cpt : HasCompactSupport (∇ (φ : Euc m → ℝ)) :=
    (φ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left (map_zero _)
  have hint_L : Integrable (fun x ↦ ⟪G x, ∇ (φ : Euc m → ℝ) x⟫_ℝ) volume :=
    (hG_cont.inner hgφ_cont).integrable_of_hasCompactSupport
      (hgφ_cpt.mono fun x hx h0 ↦ hx (by dsimp only; rw [h0, inner_zero_right]))
  have hint_R : Integrable (fun x ↦ fe x * (φ : Euc m → ℝ) x) volume :=
    (hfe_cont.mul φ.continuous).integrable_of_hasCompactSupport (φ.hasCompactSupport.mul_left)
  have hsetL : ∫ x in ballOpen m R, ⟪G x, ∇ (φ : Euc m → ℝ) x⟫_ℝ =
      ∫ x, ⟪G x, ∇ (φ : Euc m → ℝ) x⟫_ℝ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have h0 : ∇ (φ : Euc m → ℝ) x = 0 := by
        rw [gradient, fderiv_of_notMem_tsupport ℝ fun hmem ↦ hx (φ.tsupport_subset hmem),
          map_zero]
      simp [h0]
  have hsetR : ∫ x in ballOpen m R, f x * (φ : Euc m → ℝ) x =
      ∫ x, fe x * (φ : Euc m → ℝ) x := by
    rw [setIntegral_congr_fun (ballOpen m R).isOpen.measurableSet fun x hx ↦ by rw [← hfe_eq x hx]]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [φ.zero_on_compl hx]
  rw [hsetL, hsetR]
  have hmp := measurePreserving_orthogonalLineEquiv e0 he0
  have hemb := (orthogonalLineEquiv e0 he0).toHomeomorph.measurableEmbedding
  have hL_p : Integrable (fun p : (ℝ ∙ e0)ᗮ × ℝ ↦
      ⟪G (orthogonalLineEquiv e0 he0 p), ∇ (φ : Euc m → ℝ) (orthogonalLineEquiv e0 he0 p)⟫_ℝ)
      (volume.prod volume) := hmp.integrable_comp_of_integrable hint_L
  have hR_p : Integrable (fun p : (ℝ ∙ e0)ᗮ × ℝ ↦
      fe (orthogonalLineEquiv e0 he0 p) * (φ : Euc m → ℝ) (orthogonalLineEquiv e0 he0 p))
      (volume.prod volume) := hmp.integrable_comp_of_integrable hint_R
  rw [← hmp.integral_comp hemb (fun x ↦ ⟪G x, ∇ (φ : Euc m → ℝ) x⟫_ℝ),
    ← hmp.integral_comp hemb (fun x ↦ fe x * (φ : Euc m → ℝ) x),
    integral_prod _ hL_p, integral_prod _ hR_p]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  -- For fixed `y ∈ (ℝ ∙ e0)ᗮ`, integrate along `t ↦ y + t • e0` via FTC on `[-R, R]`.
  have hy0 : (y : Euc m) 0 = 0 := by
    have horth : ⟪(y : Euc m), e0⟫_ℝ = 0 := by
      have hmem := y.2
      rw [Submodule.mem_orthogonal] at hmem
      exact real_inner_comm (y : Euc m) e0 ▸ hmem e0 (Submodule.subset_span (mem_singleton e0))
    simpa [e0, EuclideanSpace.inner_single_right] using horth
  let H1 : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, fe ((y : Euc m) + s • e0)
  let K1 : ℝ → ℝ := fun t ↦ (φ : Euc m → ℝ) ((y : Euc m) + t • e0)
  let K1' : ℝ → ℝ := fun t ↦ ⟪e0, ∇ (φ : Euc m → ℝ) ((y : Euc m) + t • e0)⟫_ℝ
  have hcoord : ∀ t : ℝ, ((y : Euc m) + t • e0) 0 = t := fun t ↦ by
    simp [hy0, e0, EuclideanSpace.single]
  have hH1_eq : ∀ t : ℝ, h ((y : Euc m) + t • e0) = H1 t := fun t ↦ by
    simp only [h, H1, hcoord]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    congr 1; module
  have hL_eq : ∀ t : ℝ, ⟪G (orthogonalLineEquiv e0 he0 (y, t)),
      ∇ (φ : Euc m → ℝ) (orthogonalLineEquiv e0 he0 (y, t))⟫_ℝ = -H1 t * K1' t := fun t ↦ by
    simp only [orthogonalLineEquiv_apply, G, K1', real_inner_smul_left, hH1_eq]
  have hR_eq : ∀ t : ℝ, fe (orthogonalLineEquiv e0 he0 (y, t)) *
      (φ : Euc m → ℝ) (orthogonalLineEquiv e0 he0 (y, t)) =
      fe ((y : Euc m) + t • e0) * K1 t := fun t ↦ by
    simp only [orthogonalLineEquiv_apply, K1]
  simp_rw [hL_eq, hR_eq]
  -- Support of `K1` and `K1'` is inside `(-R, R)`.
  have hvanish : ∀ t : ℝ, R ≤ |t| → K1 t = 0 ∧ K1' t = 0 := fun t ht ↦ by
    have hout : (y : Euc m) + t • e0 ∉ ball (0 : Euc m) R := by
      rw [mem_ball, dist_zero_right, not_lt]
      have h1 : |t| ≤ ‖(y : Euc m) + t • e0‖ := by
        simpa [Real.norm_eq_abs, hcoord t] using PiLp.norm_apply_le ((y : Euc m) + t • e0) 0
      exact ht.trans h1
    refine ⟨φ.zero_on_compl hout, ?_⟩
    have h0 : ∇ (φ : Euc m → ℝ) ((y : Euc m) + t • e0) = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport ℝ fun hm ↦ hout (φ.tsupport_subset hm), map_zero]
    rw [show K1' t = ⟪e0, ∇ (φ : Euc m → ℝ) ((y : Euc m) + t • e0)⟫_ℝ from rfl, h0,
      inner_zero_right]
  have hfe_line_c : Continuous (fun s : ℝ ↦ fe ((y : Euc m) + s • e0)) :=
    hfe_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hderivH : ∀ t : ℝ, HasDerivAt H1 (fe ((y : Euc m) + t • e0)) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hfe_line_c.intervalIntegrable _ _)
      (hfe_line_c.stronglyMeasurableAtFilter _ _) hfe_line_c.continuousAt
  have hderivK : ∀ t : ℝ, HasDerivAt K1 (K1' t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ (y : Euc m) + s • e0) e0 t := by
      simpa using ((hasDerivAt_id t).smul_const e0).const_add (y : Euc m)
    have hcomp := (φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hline
    have hval : (fderiv ℝ (φ : Euc m → ℝ) ((y : Euc m) + t • e0)) e0 = K1' t := by
      rw [show K1' t = ⟪e0, ∇ (φ : Euc m → ℝ) ((y : Euc m) + t • e0)⟫_ℝ from rfl,
        real_inner_comm, inner_gradient_left]
    rw [hval] at hcomp
    exact hcomp
  have hderivProd : ∀ t ∈ uIcc (-R) R,
      HasDerivAt (fun s ↦ H1 s * K1 s) (fe ((y : Euc m) + t • e0) * K1 t + H1 t * K1' t) t :=
    fun t _ ↦ (hderivH t).mul (hderivK t)
  have hH1_cont : Continuous H1 := continuous_iff_continuousAt.2 fun t ↦ (hderivH t).continuousAt
  have hK1_cont : Continuous K1 :=
    φ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hK1'_cont : Continuous K1' := continuous_const.inner
    (hgφ_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hi1 : IntervalIntegrable (fun t ↦ fe ((y : Euc m) + t • e0) * K1 t) volume (-R) R :=
    (hfe_line_c.mul hK1_cont).intervalIntegrable (-R) R
  have hi2 : IntervalIntegrable (fun t ↦ H1 t * K1' t) volume (-R) R :=
    (hH1_cont.mul hK1'_cont).intervalIntegrable (-R) R
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivProd (hi1.add hi2)
  have hbdR : K1 R = 0 := (hvanish R (by rw [abs_of_pos hR])).1
  have hbdL : K1 (-R) = 0 := (hvanish (-R) (by rw [abs_neg, abs_of_pos hR])).1
  rw [hbdR, hbdL, mul_zero, mul_zero, sub_self, intervalIntegral.integral_add hi1 hi2] at hftc
  have hint_eq1 : ∫ t : ℝ, -H1 t * K1' t = ∫ t in (-R)..R, -H1 t * K1' t := by
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    have habs : R ≤ |t| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [(hvanish t habs).2]
  have hint_eq2 : ∫ t : ℝ, fe ((y : Euc m) + t • e0) * K1 t =
      ∫ t in (-R)..R, fe ((y : Euc m) + t • e0) * K1 t := by
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    have habs : R ≤ |t| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [(hvanish t habs).1]
  rw [hint_eq1, hint_eq2]
  have hneg : ∫ t in (-R)..R, -H1 t * K1' t = -∫ t in (-R)..R, H1 t * K1' t := by
    simp_rw [neg_mul, intervalIntegral.integral_neg]
  linarith

end DivergencePrimitive

/-! ## Differentiating an energy form with Lipschitz coefficients -/

section LipschitzDifferentiation

private theorem energyFormH1_ofTestFunctionₗ_eq_sum_sum' {m : ℕ}
    {Omega : Opens (Euc m)} {a : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (ha : ∀ i j, ContinuousOn (fun x ↦ a x i j) Omega) (w : W1p volume Omega 2)
    (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 a 0 0 w (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      ∑ i, ∑ j, ∫ x, lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i) •
        (a x i j • innerSL ℝ (W1p.gradient w x) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j)) := by
  set b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hloc : ∀ i j, LocallyIntegrableOn
      (fun x ↦ a x i j • innerSL ℝ (W1p.gradient w x) (b j)) Omega volume := fun i j ↦
    ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn (b j)).locallyIntegrableOn_deriv.continuousOn_smul
      Omega.isOpen.isLocallyClosed (ha i j)
  have hB : ∀ (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (η ξ : Euc m),
      matrixBilinearForm A η ξ = ∑ i, ∑ j, ⟪η, b i⟫_ℝ * (A i j * innerSL ℝ ξ (b j)) :=
    fun A η ξ ↦ by
      simp only [b, innerSL_apply_apply, EuclideanSpace.inner_basisFun_real,
        matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [energyFormH1_zero_zero_eq_setIntegral]
  calc ∫ x in Omega, matrixBilinearForm (a x)
        (W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ) x) (W1p.gradient w x)
      = ∫ x in Omega, ∑ i, ∑ j, lineDeriv ℝ (φ : Euc m → ℝ) x (b i) •
          (a x i j • innerSL ℝ (W1p.gradient w x) (b j)) := by
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
        rw [W1p.gradient_ofTestFunctionₗ, hx, hB]
        simp only [smul_eq_mul, inner_gradient_left,
          (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    _ = ∑ i, ∑ j, ∫ x in Omega, lineDeriv ℝ (φ : Euc m → ℝ) x (b i) •
          (a x i j • innerSL ℝ (W1p.gradient w x) (b j)) := by
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          (integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc i j) φ (b i)).restrict]
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦
          (integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc i j) φ (b i)).restrict
    _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (b i)

/-- Move a weak directional derivative `∂_e` across a Lipschitz-coefficient energy form whose
directional derivative `∂_e a` is continuous on `Omega`. -/
theorem energyFormH1_ofTestFunctionₗ_eq_neg_sub_of_lipschitzOnWith {m : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {e : EuclideanSpace ℝ (Fin (m + 1))}
    (ha_lip : ∀ i j, ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ a x i j) Omega)
    (ha_ld : ∀ i j, ContinuousOn (fun x ↦ lineDeriv ℝ (fun y ↦ a y i j) x e) Omega)
    {u d : W1p volume Omega 2}
    (hd : HasWeakLineDerivOn volume Omega (W1p.value u) (W1p.value d) e)
    (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      -energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 (∂_{e} φ)) -
        energyFormH1 (fun x ↦ Matrix.of fun i j ↦ lineDeriv ℝ (fun y ↦ a y i j) x e) 0 0 u
          (W1p.ofTestFunctionₗ volume Omega 2 φ) := by
  have hΩ : IsLocallyClosed (Omega : Set (Euc m)) := Omega.isOpen.isLocallyClosed
  have ha_cont : ∀ i j, ContinuousOn (fun x ↦ a x i j) Omega := fun i j ↦ by
    obtain ⟨K, hK⟩ := ha_lip i j
    exact hK.continuousOn
  rw [energyFormH1_ofTestFunctionₗ_eq_sum_sum' ha_cont,
    energyFormH1_ofTestFunctionₗ_eq_sum_sum' ha_cont,
    energyFormH1_ofTestFunctionₗ_eq_sum_sum' (fun i j ↦ by simpa using ha_ld i j)]
  simp only [Matrix.of_apply, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  set b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hcomm : ∀ j, HasWeakLineDerivOn volume Omega (fun x ↦ innerSL ℝ (W1p.gradient u x) (b j))
      (fun x ↦ innerSL ℝ (W1p.gradient d x) (b j)) e := fun j ↦
    hd.comm ((W1p.hasWeakFDerivOn d).hasWeakLineDerivOn (b j))
      ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b j))
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨K, hK⟩ := ha_lip i j
  have h := ((hcomm j).lipschitzOnWith_smul hK).integral_lineDeriv_smul_eq_neg_integral_smul
    (∂_{b i} φ)
  have hint₁ := TestFunction.integrable_smul (∂_{b i} φ)
    ((hcomm j).locallyIntegrableOn_deriv.continuousOn_smul hΩ hK.continuousOn)
  have hint₂ := TestFunction.integrable_smul (∂_{b i} φ)
    ((hcomm j).locallyIntegrableOn.continuousOn_smul hΩ (ha_ld i j))
  simp only [smul_add] at h
  rw [integral_add hint₁ hint₂] at h
  simp only [TestFunction.lineDerivOp_apply,
    TestFunction.lineDeriv_lineDerivOp_comm φ (b i) e] at h ⊢
  linear_combination h

end LipschitzDifferentiation

/-! ## Gradient and tangential Hessian Hölder regularity at a flat boundary -/

section MainTheorem

/-- Helper: a `C¹` scalar function on an open ball `ball 0 R` is Lipschitz and bounded on any
smaller `closedBall 0 r` (`r < R`). -/
private theorem exists_lipschitzOnWith_of_contDiffOn_ball {m : ℕ} {R r : ℝ} (hrR : r < R)
    {g : Euc m → ℝ} (hg : ContDiffOn ℝ 1 g (ball (0 : Euc m) R)) :
    ∃ (K : ℝ≥0) (M : ℝ), 0 ≤ M ∧
      LipschitzOnWith K g (closedBall (0 : Euc m) r) ∧
      ∀ x ∈ closedBall (0 : Euc m) r, |g x| ≤ M := by
  have hsub : closedBall (0 : Euc m) r ⊆ ball (0 : Euc m) R := closedBall_subset_ball hrR
  have hll : LocallyLipschitzOn (ball (0 : Euc m) R) g := fun x hx ↦ by
    obtain ⟨K, t, ht, hK⟩ := ((hg x hx).contDiffAt (isOpen_ball.mem_nhds hx)).exists_lipschitzOnWith
    exact ⟨K, t, nhdsWithin_le_nhds ht, hK⟩
  obtain ⟨K, hK⟩ := (hll.mono hsub).exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 r)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc m) r).exists_bound_of_continuousOn
    (hg.continuousOn.mono hsub)
  refine ⟨K, max M 0, le_max_right _ _, hK, fun x hx ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hM x hx).trans (le_max_left _ _)

/-- Helper: product of two bounded `α`-Hölder scalar functions on a set `s` is `α`-Hölder on `s`. -/
private theorem holderOnWith_mul_of_bdd {X : Type*} [PseudoMetricSpace X]
    {α Ka Kb : ℝ≥0} {Ma Mb : ℝ} (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb)
    {s : Set X} {a b : X → ℝ}
    (ha : HolderOnWith Ka α a s) (haM : ∀ x ∈ s, |a x| ≤ Ma)
    (hb : HolderOnWith Kb α b s) (hbM : ∀ x ∈ s, |b x| ≤ Mb) :
    HolderOnWith ((Ma * (Kb : ℝ) + Mb * (Ka : ℝ)).toNNReal) α (fun x ↦ a x * b x) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have hnn : 0 ≤ Ma * (Kb : ℝ) + Mb * (Ka : ℝ) := by positivity
  rw [Real.coe_toNNReal _ hnn, Real.dist_eq]
  have hsp : a x * b x - a y * b y = a x * (b x - b y) + (a x - a y) * b y := by ring
  rw [hsp]
  have h1 : |a x * (b x - b y)| ≤ Ma * ((Kb : ℝ) * dist x y ^ (α : ℝ)) := by
    rw [abs_mul]
    exact mul_le_mul (haM x hx) (by simpa [Real.dist_eq] using hb.dist_le hx hy)
      (abs_nonneg _) hMa
  have h2 : |(a x - a y) * b y| ≤ ((Ka : ℝ) * dist x y ^ (α : ℝ)) * Mb := by
    rw [abs_mul]
    exact mul_le_mul (by simpa [Real.dist_eq] using ha.dist_le hx hy) (hbM y hy)
      (abs_nonneg _) (by positivity)
  calc |a x * (b x - b y) + (a x - a y) * b y|
      ≤ |a x * (b x - b y)| + |(a x - a y) * b y| := abs_add_le _ _
    _ ≤ Ma * ((Kb : ℝ) * dist x y ^ (α : ℝ)) + ((Ka : ℝ) * dist x y ^ (α : ℝ)) * Mb :=
        add_le_add h1 h2
    _ = (Ma * (Kb : ℝ) + Mb * (Ka : ℝ)) * dist x y ^ (α : ℝ) := by ring

/-- Helper: differentiate the reflected equation in tangential direction `γ ≠ 0` and apply
divergence-form Schauder to obtain `α`-Hölder tangential Hessian entries on `closedBall 0 r₃`. -/
private theorem exists_holderOnWith_tangential_step {m : ℕ} {R r₁ r₂ r₃ δ : ℝ}
    (hr₁_lt : r₁ < R) (hr₂_lt : r₂ < r₁) (hr₃_lt : r₃ < r₂) (hδ_pos : 0 < δ)
    (hthick₂ : thickening δ (closedBall (0 : Euc m) r₃) ⊆ closedBall (0 : Euc m) r₂)
    {α Kf KaT : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {a : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam Lam : ℝ}
    (ha_cd : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ a x i j) (ball (0 : Euc m) R))
    (haT_ue : UniformlyEllipticOn (closedBall (0 : Euc m) r₁) (evenReflectMatrix a) lam Lam)
    (hKaT : HolderOnWith KaT α (fun x ↦ matrixBilinearForm (evenReflectMatrix a x))
      (closedBall (0 : Euc m) r₁))
    (haT_lip_entry : ∀ i j, ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ evenReflectMatrix a x i j)
      (closedBall (0 : Euc m) r₁))
    {f : Euc m → ℝ}
    (hf_odd_hol : HolderOnWith (2 * Kf) α (oddReflect f) (ball (0 : Euc m) R))
    (hf_odd_int : IntegrableOn (oddReflect f) (ball (0 : Euc m) r₁) volume)
    {W : Wkp volume (halfBallOpen m r₁) 2 2} {uT : W1p volume (ballOpen m r₁) 2}
    (huT_grad : W1p.gradient uT =ᵐ[volume.restrict (ballOpen m r₁)]
      gradOddReflectHalf r₁ (W1p.gradient (Wkp.firstOrder 1 W)))
    (huT_pde : ∀ φ : 𝓓(ballOpen m r₁, ℝ),
      energyFormH1 (evenReflectMatrix a) 0 0 uT
          (W1p.ofTestFunctionₗ volume (ballOpen m r₁) 2 φ) =
        ∫ x in ballOpen m r₁, oddReflect f x * (φ : Euc m → ℝ) x)
    {G : Euc m → Euc m} {KG₂ : ℝ≥0}
    (hG_ae : W1p.gradient uT =ᵐ[volume.restrict (ballOpen m r₁)] G)
    (hG_hol_r₂ : HolderOnWith KG₂ α G (closedBall (0 : Euc m) r₂))
    {γ : Fin (m + 1)} (hγ : γ ≠ 0) :
    ∃ (Hγ : Euc m → Euc m) (KHγ : ℝ≥0),
      HolderOnWith KHγ α Hγ (closedBall (0 : Euc m) r₃) ∧
      ∀ᵐ x ∂volume.restrict (halfBallOpen m r₃),
        ∀ i : Fin (m + 1), ⟪Hγ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
          ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i (1 : ℝ)),
            EuclideanSpace.single γ (1 : ℝ)⟫_ℝ := by
  let _ : IsFiniteMeasure (volume.restrict (ballOpen m r₁ : Set (Euc m))) :=
    isFiniteMeasure_restrict.2 (measure_ball_lt_top (x := (0 : Euc m)) (r := r₁)).ne
  let aT := evenReflectMatrix a
  let eγ : Euc m := EuclideanSpace.single γ (1 : ℝ)
  obtain ⟨d, _, hd_weak, hd_grad⟩ := exists_tangentialDeriv_oddReflect_w1p W huT_grad hγ
  let daT : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun x ↦
    Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ a y i j) (fold0 x) eγ
  have hld_aT : ∀ i j, ∀ x ∈ (ballOpen m r₁ : Set (Euc m)),
      lineDeriv ℝ (fun y ↦ aT y i j) x eγ = daT x i j := fun i j x hx ↦ by
    have hd_a : ∀ i' j', DifferentiableOn ℝ (fun y ↦ a y i' j') (ball (0 : Euc m) R) :=
      fun i' j' ↦ ((ha_cd i' j').of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn
        one_ne_zero
    exact lineDeriv_evenReflectMatrix_tangential hd_a hγ i j (ball_subset_ball hr₁_lt.le hx)
  have hdaT_lip : ∀ i j, ∃ (K : ℝ≥0) (M : ℝ), 0 ≤ M ∧
      LipschitzOnWith K (fun x ↦ daT x i j) (closedBall (0 : Euc m) r₁) ∧
      ∀ x ∈ closedBall (0 : Euc m) r₁, |daT x i j| ≤ M := fun i j ↦ by
    have hcd1 : ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y eγ) (ball (0 : Euc m) R) :=
      ((ha_cd i j).fderiv_of_isOpen isOpen_ball (by norm_num)).clm_apply contDiffOn_const
    obtain ⟨K, M, hM, hK, hbM⟩ := exists_lipschitzOnWith_of_contDiffOn_ball hr₁_lt hcd1
    refine ⟨K, M, hM, ?_, fun x hx ↦ hbM (fold0 x) (fold0_mem_closedBall hx)⟩
    have hcomp := hK.comp ((lipschitzWith_one_fold0 m).lipschitzOnWith (s := closedBall 0 r₁))
      (fun _ hx ↦ fold0_mem_closedBall hx)
    rw [mul_one] at hcomp
    exact hcomp
  have haT_ld_cont : ∀ i j, ContinuousOn (fun x ↦ lineDeriv ℝ (fun y ↦ aT y i j) x eγ)
      (ballOpen m r₁) := fun i j ↦ by
    obtain ⟨_, _, _, hK, _⟩ := hdaT_lip i j
    exact (hK.continuousOn.mono ball_subset_closedBall).congr fun x hx ↦ hld_aT i j x hx
  -- Construct the divergence-form RHS vector field `Gγ` for `d = ∂_γ uT`.
  let Gγ : Euc m → Euc m := fun x ↦
    (-oddReflect f x) • eγ - WithLp.toLp 2 ((daT x) *ᵥ (G x))
  have hd_pde : ∀ φ : 𝓓(ballOpen m r₁, ℝ),
      energyFormH1 aT 0 0 d (W1p.ofTestFunctionₗ volume (ballOpen m r₁) 2 φ) =
        ∫ x in ballOpen m r₁, ⟪Gγ x, ∇ (φ : Euc m → ℝ) x⟫_ℝ := fun φ ↦ by
    have hdiff := energyFormH1_ofTestFunctionₗ_eq_neg_sub_of_lipschitzOnWith
      (fun i j ↦ by
        obtain ⟨K, hK⟩ := haT_lip_entry i j
        exact ⟨K, hK.mono ball_subset_closedBall⟩)
      haT_ld_cont hd_weak φ
    rw [hdiff, huT_pde (∂_{eγ} φ)]
    have hterm1 : -(∫ x in ballOpen m r₁, oddReflect f x * ((∂_{eγ} φ : 𝓓(ballOpen m r₁, ℝ)) :
        Euc m → ℝ) x) =
        ∫ x in ballOpen m r₁, ⟪(-oddReflect f x) • eγ, ∇ (φ : Euc m → ℝ) x⟫_ℝ := by
      rw [← integral_neg]
      refine setIntegral_congr_fun (ballOpen m r₁).isOpen.measurableSet fun x _ ↦ ?_
      rw [TestFunction.lineDerivOp_apply,
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, ← inner_gradient_left,
        real_inner_smul_left, real_inner_comm]
      ring
    have hterm2 : -energyFormH1
        (fun x ↦ Matrix.of fun i j ↦ lineDeriv ℝ (fun y ↦ aT y i j) x eγ) 0 0 uT
        (W1p.ofTestFunctionₗ volume (ballOpen m r₁) 2 φ) =
        ∫ x in ballOpen m r₁, ⟪-(WithLp.toLp 2 ((daT x) *ᵥ (G x))),
          ∇ (φ : Euc m → ℝ) x⟫_ℝ := by
      rw [energyFormH1_zero_zero_eq_setIntegral, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ, hG_ae,
        ae_restrict_mem (ballOpen m r₁).isOpen.measurableSet] with x hφx hGx hx
      rw [W1p.gradient_ofTestFunctionₗ, hφx, hGx]
      have hmat : Matrix.of (fun i j ↦ lineDeriv ℝ (fun y ↦ aT y i j) x eγ) = daT x := by
        ext i j; exact hld_aT i j x hx
      rw [hmat, matrixBilinearForm_apply, inner_neg_left,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp
    have hgφ_c : Continuous (∇ (φ : Euc m → ℝ)) :=
      ((InnerProductSpace.toDual ℝ (Euc m)).symm.continuous).comp
        (φ.contDiff.continuous_fderiv (by simp))
    have hgφ_cpt : HasCompactSupport (∇ (φ : Euc m → ℝ)) :=
      (φ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left (map_zero _)
    have hint1 : IntegrableOn (fun x ↦ ⟪(-oddReflect f x) • eγ, ∇ (φ : Euc m → ℝ) x⟫_ℝ)
        (ballOpen m r₁) volume := by
      have hinner_c : Continuous (fun x ↦ ⟪eγ, ∇ (φ : Euc m → ℝ) x⟫_ℝ) :=
        continuous_const.inner hgφ_c
      obtain ⟨C, hC⟩ := hinner_c.bounded_above_of_compact_support
        (hgφ_cpt.mono fun x hx h0 ↦ hx (by dsimp only; rw [h0, inner_zero_right]))
      have h1 := Integrable.bdd_mul hf_odd_int.neg hinner_c.aestronglyMeasurable (ae_of_all _ hC)
      exact h1.congr (ae_of_all _ fun x ↦ by dsimp only; rw [real_inner_smul_left, mul_comm]; rfl)
    have hint2 : IntegrableOn (fun x ↦ ⟪-(WithLp.toLp 2 ((daT x) *ᵥ (G x))),
        ∇ (φ : Euc m → ℝ) x⟫_ℝ) (ballOpen m r₁) volume := by
      have hda_bdd : ∃ Cda : ℝ, 0 ≤ Cda ∧ ∀ x ∈ closedBall (0 : Euc m) r₁,
          ∀ v : Euc m, ‖WithLp.toLp 2 ((daT x) *ᵥ v)‖ ≤ Cda * ‖v‖ := by
        choose _ Mij hMij _ hbMij using hdaT_lip
        refine ⟨∑ i, ∑ j, Mij i j, Finset.sum_nonneg fun i _ ↦
          Finset.sum_nonneg fun j _ ↦ hMij i j, fun x hx v ↦ ?_⟩
        have h1 : ‖WithLp.toLp 2 ((daT x) *ᵥ v)‖ ≤ ∑ i, |((daT x) *ᵥ v) i| := by
          rw [EuclideanSpace.norm_eq]
          have hsq : ∑ i : Fin (m + 1), ‖((daT x) *ᵥ v) i‖ ^ 2 ≤
              (∑ i : Fin (m + 1), |((daT x) *ᵥ v) i|) ^ 2 := by
            simpa [Real.norm_eq_abs] using
              Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
                (f := fun i : Fin (m + 1) ↦ |((daT x) *ᵥ v) i|) (fun _ _ ↦ abs_nonneg _)
          exact (Real.sqrt_le_sqrt hsq).trans_eq
            (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        refine h1.trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
        exact mul_le_mul (hbMij i j x hx) hvj (abs_nonneg _) (hMij i j)
      obtain ⟨Cda, hCda, hda_norm⟩ := hda_bdd
      obtain ⟨Cφ, hCφ⟩ := hgφ_c.bounded_above_of_compact_support hgφ_cpt
      have hG_i : IntegrableOn G (ballOpen m r₁) volume :=
        Integrable.congr ((Lp.memLp (W1p.gradient uT)).integrable one_le_two) hG_ae
      have hda_cont_mat : ContinuousOn daT (ballOpen m r₁) :=
        continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ by
          obtain ⟨_, _, _, hK, _⟩ := hdaT_lip i j
          exact hK.continuousOn.mono ball_subset_closedBall
      have haesm : AEStronglyMeasurable
          (fun x ↦ ⟪-(WithLp.toLp 2 ((daT x) *ᵥ (G x))), ∇ (φ : Euc m → ℝ) x⟫_ℝ)
          (volume.restrict (ballOpen m r₁)) := by
        have hmv : AEStronglyMeasurable (fun x ↦ WithLp.toLp 2 ((daT x) *ᵥ (G x)))
            (volume.restrict (ballOpen m r₁)) := by
          have hsum_meas : AEStronglyMeasurable
              (fun x ↦ ∑ i : Fin (m + 1), (∑ j : Fin (m + 1), daT x i j * G x j) •
                EuclideanSpace.single i (1 : ℝ)) (volume.restrict (ballOpen m r₁)) :=
            Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
              (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ by
                have hda_c : ContinuousOn (fun x ↦ daT x i j) (ballOpen m r₁) :=
                  (continuous_apply j).comp_continuousOn
                    ((continuous_apply i).comp_continuousOn hda_cont_mat)
                exact (hda_c.aestronglyMeasurable isOpen_ball.measurableSet).mul
                  ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable
                    hG_i.aestronglyMeasurable)).smul_const (EuclideanSpace.single i (1 : ℝ))
          refine hsum_meas.congr (ae_of_all _ fun x ↦ ?_)
          ext i
          simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply]
        exact hmv.neg.inner hgφ_c.aestronglyMeasurable
      refine (hG_i.norm.const_mul (Cda * Cφ)).mono' haesm ?_
      filter_upwards [ae_restrict_mem (ballOpen m r₁).isOpen.measurableSet] with x hx
      rw [Real.norm_eq_abs, inner_neg_left, abs_neg]
      calc |⟪WithLp.toLp 2 ((daT x) *ᵥ (G x)), ∇ (φ : Euc m → ℝ) x⟫_ℝ|
          ≤ ‖WithLp.toLp 2 ((daT x) *ᵥ (G x))‖ * ‖∇ (φ : Euc m → ℝ) x‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (Cda * ‖G x‖) * Cφ :=
            mul_le_mul (hda_norm x (ball_subset_closedBall hx) (G x)) (hCφ x)
              (norm_nonneg _) (by positivity)
        _ = Cda * Cφ * ‖G x‖ := by ring
    rw [sub_eq_add_neg, hterm1, hterm2, ← integral_add hint1 hint2]
    refine setIntegral_congr_fun (ballOpen m r₁).isOpen.measurableSet fun x _ ↦ ?_
    rw [show Gγ x = (-oddReflect f x) • eγ - WithLp.toLp 2 ((daT x) *ᵥ (G x)) from rfl,
      inner_sub_left, inner_neg_left, sub_eq_add_neg]
  -- Show `Gγ` is `α`-Hölder on `closedBall 0 r₂`.
  have hGγ_hol : ∃ KGγ : ℝ≥0, HolderOnWith KGγ α Gγ (closedBall (0 : Euc m) r₂) := by
    have hG_bdd : ∃ MG : ℝ, 0 ≤ MG ∧ ∀ x ∈ closedBall (0 : Euc m) r₂, ‖G x‖ ≤ MG := by
      obtain ⟨MG, hMG⟩ := (isCompact_closedBall (0 : Euc m) r₂).exists_bound_of_continuousOn
        (hG_hol_r₂.continuousOn hα)
      exact ⟨max MG 0, le_max_right _ _, fun x hx ↦ (hMG x hx).trans (le_max_left _ _)⟩
    obtain ⟨MG, hMG, hG_le⟩ := hG_bdd
    have hcoord_hol : ∀ i : Fin (m + 1), ∃ Ki : ℝ≥0,
        HolderOnWith Ki α (fun x ↦ Gγ x i) (closedBall (0 : Euc m) r₂) := fun i ↦ by
      have ht1 : ∃ K1 : ℝ≥0, HolderOnWith K1 α (fun x ↦ (-oddReflect f x) * eγ i)
          (closedBall (0 : Euc m) r₂) := by
        refine ⟨(2 * Kf) * ‖eγ i‖₊, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
        rw [Real.dist_eq, ← sub_mul, abs_mul, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]
        have hsub : -oddReflect f x - -oddReflect f y = -(oddReflect f x - oddReflect f y) := by
          ring
        rw [hsub, abs_neg]
        have hle := (hf_odd_hol.mono (closedBall_subset_ball (hr₂_lt.trans hr₁_lt))).dist_le hx hy
        rw [Real.dist_eq] at hle
        calc |oddReflect f x - oddReflect f y| * |eγ i|
            ≤ ((2 * Kf : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) * |eγ i| :=
              mul_le_mul_of_nonneg_right hle (abs_nonneg _)
          _ = ((2 * Kf : ℝ≥0) : ℝ) * |eγ i| * dist x y ^ (α : ℝ) := by ring
      have ht2 : ∀ j : Fin (m + 1), ∃ Kij : ℝ≥0,
          HolderOnWith Kij α (fun x ↦ daT x i j * G x j) (closedBall (0 : Euc m) r₂) :=
        fun j ↦ by
          obtain ⟨L, M, hM, hL, hbM⟩ := hdaT_lip i j
          have hda_h : HolderOnWith (L + 2 * M.toNNReal) α (fun x ↦ daT x i j)
              (closedBall (0 : Euc m) r₂) :=
            (hL.mono (closedBall_subset_closedBall hr₂_lt.le)).holderOnWith_of_norm_le
              (fun x hx ↦ by
                rw [Real.norm_eq_abs, Real.coe_toNNReal _ hM]
                exact hbM x (closedBall_subset_closedBall hr₂_lt.le hx)) hα1.le
          have hGj_h : HolderOnWith KG₂ α (fun x ↦ G x j) (closedBall (0 : Euc m) r₂) :=
            HolderOnWith.of_dist_le fun x hx y hy ↦ by
              have h1 : |G x j - G y j| ≤ ‖G x - G y‖ := by
                simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (G x - G y) j
              rw [Real.dist_eq]
              exact h1.trans (by simpa [dist_eq_norm] using hG_hol_r₂.dist_le hx hy)
          have hGj_b : ∀ x ∈ closedBall (0 : Euc m) r₂, |G x j| ≤ MG := fun x hx ↦
            (show |G x j| ≤ ‖G x‖ by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (G x) j).trans (hG_le x hx)
          exact ⟨_, holderOnWith_mul_of_bdd hM hMG hda_h
            (fun x hx ↦ hbM x (closedBall_subset_closedBall hr₂_lt.le hx)) hGj_h hGj_b⟩
      choose K1 hK1 using ht1
      choose Kij hKij using ht2
      refine ⟨K1 + ∑ j, Kij j, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
      have hGγ_i : ∀ z : Euc m, Gγ z i =
          (-oddReflect f z) * eγ i - ∑ j : Fin (m + 1), daT z i j * G z j := fun z ↦ by
        simp [Gγ, Matrix.mulVec, dotProduct]
      rw [hGγ_i x, hGγ_i y, Real.dist_eq]
      have hsp : (-oddReflect f x * eγ i - ∑ j, daT x i j * G x j) -
          (-oddReflect f y * eγ i - ∑ j, daT y i j * G y j) =
          ((-oddReflect f x * eγ i) - (-oddReflect f y * eγ i)) -
          ∑ j, (daT x i j * G x j - daT y i j * G y j) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hsp]
      have hsum_le : |∑ j, (daT x i j * G x j - daT y i j * G y j)| ≤
          ((∑ j, Kij j : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        push_cast
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦ by
          simpa [Real.dist_eq] using (hKij j).dist_le hx hy
      have h1_le : |(-oddReflect f x * eγ i) - (-oddReflect f y * eγ i)| ≤
          (K1 : ℝ) * dist x y ^ (α : ℝ) := by
        rw [← Real.dist_eq]
        exact hK1.dist_le hx hy
      calc |((-oddReflect f x * eγ i) - (-oddReflect f y * eγ i)) -
            ∑ j, (daT x i j * G x j - daT y i j * G y j)|
          ≤ |(-oddReflect f x * eγ i) - (-oddReflect f y * eγ i)| +
            |∑ j, (daT x i j * G x j - daT y i j * G y j)| := abs_sub _ _
        _ ≤ (K1 : ℝ) * dist x y ^ (α : ℝ) + ((∑ j, Kij j : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) :=
            add_le_add h1_le hsum_le
        _ = ((K1 + ∑ j, Kij j : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring
    choose Ki hKi using hcoord_hol
    refine ⟨∑ i, Ki i, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin (m + 1), ‖(Gγ x - Gγ y) i‖ ^ 2 ≤
        (∑ i : Fin (m + 1), |Gγ x i - Gγ y i|) ^ 2 := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using
        Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
          (f := fun i : Fin (m + 1) ↦ |Gγ x i - Gγ y i|) (fun _ _ ↦ abs_nonneg _)
    refine ((Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))).trans ?_
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ by simpa [Real.dist_eq] using (hKi i).dist_le hx hy
  obtain ⟨KGγ, hKGγ⟩ := hGγ_hol
  have hthick₂_ball : thickening δ (closedBall (0 : Euc m) r₃) ⊆ ball (0 : Euc m) r₁ :=
    hthick₂.trans (closedBall_subset_ball hr₂_lt)
  obtain ⟨Csc, _, hCsc⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := m) hα hα1 (lam := lam) (Lam := Lam) (M := (KaT : ℝ) * δ ^ (α : ℝ))
  let Hγ : Euc m → Euc m :=
    TauCeti.MeasureTheory.preciseRepresentative volume (W1p.gradient d : Euc m → Euc m)
  have hHγ_hol :=
    hCsc (haT_ue.mono_set (closedBall_subset_closedBall (hr₃_lt.trans hr₂_lt).le))
      (hKaT.mono (hthick₂_ball.trans ball_subset_closedBall))
      (hKGγ.mono hthick₂) le_rfl hd_pde hδ_pos hthick₂_ball
  have hHγ_ae : W1p.gradient d =ᵐ[volume.restrict (ballOpen m r₁)] Hγ :=
    TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative isOpen_ball
      (IntegrableOn.locallyIntegrableOn ((Lp.memLp (W1p.gradient d)).integrable one_le_two))
  have hsub3 : (halfBallOpen m r₃ : Set (Euc m)) ⊆ halfBallOpen m r₁ :=
    fun _ hx ↦ ⟨ball_subset_ball (hr₃_lt.trans hr₂_lt).le hx.1, hx.2⟩
  have hsub3b : (halfBallOpen m r₃ : Set (Euc m)) ⊆ ballOpen m r₁ :=
    hsub3.trans inter_subset_left
  refine ⟨Hγ, _, hHγ_hol, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub3b hHγ_ae,
    ae_restrict_of_ae_restrict_of_subset hsub3 hd_grad] with x h1 h2 i
  rw [← h1, h2 i]

/-- Helper (Step 1): local boundary `W^{2,2}` regularity on `halfBallOpen m (3 * R / 4)`. -/
private theorem exists_w22_of_flat_vanish {m : ℕ} {R : ℝ} (hR : 0 < R)
    {a : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam Lam : ℝ}
    (ha_ue : UniformlyEllipticOn (ball (0 : Euc m) R) a lam Lam)
    (ha_cd : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ a x i j) (ball (0 : Euc m) R))
    {f : Euc m → ℝ} (hf_mem_R : MemLp f 2 (volume.restrict (halfBallOpen m R)))
    {u : W1p volume (halfBallOpen m R) 2}
    (hu : ∀ v : W1p0 volume (halfBallOpen m R) 2,
      energyFormH1 a 0 0 u (v : W1p volume (halfBallOpen m R) 2) =
        ∫ x in halfBallOpen m R, f x * W1p.value (v : W1p volume (halfBallOpen m R) 2) x)
    (hu0 : ∀ ψ : Euc m → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball (0 : Euc m) R →
      ∃ v : W1p0 volume (halfBallOpen m R) 2,
        W1p.value (v : W1p volume (halfBallOpen m R) 2) =ᵐ[volume.restrict (halfBallOpen m R)]
          fun x ↦ ψ x * W1p.value u x) :
    ∃ W : Wkp volume (halfBallOpen m (3 * R / 4)) 2 2,
      Wkp.lowerOrder 1 W = W1p.restrictL
        (fun _ hx ↦ ⟨ball_subset_ball (by linarith) hx.1, hx.2⟩ :
          halfBallOpen m (3 * R / 4) ≤ halfBallOpen m R) u := by
  let r₁ : ℝ := 3 * R / 4
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_lt : r₁ < R := by dsimp [r₁]; linarith
  have hle₁ : halfBallOpen m r₁ ≤ halfBallOpen m R :=
    fun _ hx ↦ ⟨ball_subset_ball hr₁_lt.le hx.1, hx.2⟩
  let Hspace : Opens (Euc m) :=
    ⟨{x : Euc m | 0 < ⟪x, EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)⟫_ℝ},
      isOpen_lt continuous_const (continuous_id.inner continuous_const)⟩
  have hΩU : (halfBallOpen m R : Set (Euc m)) ∩ (ballOpen m (7 * R / 8) : Set (Euc m)) =
      (Hspace : Set (Euc m)) ∩ (ballOpen m (7 * R / 8) : Set (Euc m)) := by
    ext x
    simp only [mem_inter_iff, Opens.coe_mk, mem_ofPred_eq,
      Hspace, EuclideanSpace.inner_single_right, one_mul]
    exact ⟨fun ⟨⟨_, hx0⟩, hx7⟩ ↦ ⟨hx0, hx7⟩,
      fun ⟨hx0, hx7⟩ ↦ ⟨⟨ball_subset_ball (by linarith) hx7, hx0⟩, hx7⟩⟩
  have ha_lip_7 : ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ matrixBilinearForm (a x))
      ((halfBallOpen m R : Set (Euc m)) ∩ (ballOpen m (7 * R / 8) : Set (Euc m))) := by
    have hll := locallyLipschitzOn_matrixBilinearForm_of_contDiffOn isOpen_ball
      fun i j ↦ (ha_cd i j).of_le (by norm_num)
    obtain ⟨K, hK⟩ := (hll.mono
      (closedBall_subset_ball (by linarith : 7 * R / 8 < R))).exists_lipschitzOnWith_of_compact
      (isCompact_closedBall 0 (7 * R / 8))
    exact ⟨K, hK.mono fun _ hx ↦ ball_subset_closedBall hx.2⟩
  obtain ⟨Ka7, hKa7⟩ := ha_lip_7
  have hu_lp : ∀ v : W1p0 volume (halfBallOpen m R) 2,
      energyFormH1 a 0 0 u (v : W1p volume (halfBallOpen m R) 2) =
        ∫ x in halfBallOpen m R, (hf_mem_R.toLp f) x *
          W1p.value (v : W1p volume (halfBallOpen m R) 2) x := fun v ↦ by
    rw [hu v]
    refine integral_congr_ae ?_
    filter_upwards [hf_mem_R.coeFn_toLp] with x hx
    rw [hx]
  have hW_inf := UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_halfSpace
    (Omega := halfBallOpen m R) (H := Hspace) (U := ballOpen m (7 * R / 8)) (V := ballOpen m r₁)
    (ν := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) (c₀ := 0)
    (by simp) (fun _ ↦ Iff.rfl) hΩU
    (ha_ue.mono_set fun _ hx ↦ hx.1.1) hKa7 MemLp.zero MemLp.zero hu_lp
    (fun ψ h1 h2 h3 ↦ hu0 ψ h1 h2 (h3.trans (ball_subset_ball (by linarith))))
    (by
      have hcl : closure (ball (0 : Euc m) r₁) = closedBall 0 r₁ := closure_ball 0 hr₁_pos.ne'
      change IsCompact (closure (ball (0 : Euc m) r₁))
      rw [hcl]; exact isCompact_closedBall 0 r₁)
    (by
      have hcl : closure (ball (0 : Euc m) r₁) = closedBall 0 r₁ := closure_ball 0 hr₁_pos.ne'
      change closure (ball (0 : Euc m) r₁) ⊆ ball 0 (7 * R / 8)
      rw [hcl]; exact closedBall_subset_ball (by dsimp [r₁]; linarith))
  have hinf_eq : halfBallOpen m R ⊓ ballOpen m r₁ = halfBallOpen m r₁ :=
    halfBallOpen_inf_ballOpen hr₁_lt.le
  obtain ⟨W₀, hW₀⟩ := hW_inf
  refine ⟨hinf_eq ▸ W₀, ?_⟩
  have haux : ∀ (O : Opens (Euc m)) (hO : O = halfBallOpen m r₁) (hle : O ≤ halfBallOpen m R)
      (W' : Wkp volume O 2 2), Wkp.lowerOrder 1 W' = W1p.restrictL hle u →
      Wkp.lowerOrder 1 (hO ▸ W') = W1p.restrictL hle₁ u := by
    rintro O rfl hle W' h
    exact h
  exact haux _ hinf_eq inf_le_left W₀ hW₀

/-- Helper (Step 3): Lipschitz entries, `α`-Hölder bilinear form, and uniform ellipticity of
`evenReflectMatrix a` on `closedBall 0 r₁` (`r₁ < R`). -/
private theorem exists_evenReflectMatrix_regularity {m : ℕ} {r₁ R : ℝ} (hr₁_lt : r₁ < R)
    {α : ℝ≥0} (hα1 : α < 1)
    {a : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam Lam : ℝ}
    (ha_ue : UniformlyEllipticOn (ball (0 : Euc m) R) a lam Lam)
    (ha_cd : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ a x i j) (ball (0 : Euc m) R)) :
    (∀ i j, ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ evenReflectMatrix a x i j)
      (closedBall (0 : Euc m) r₁)) ∧
    (∃ Ka : ℝ≥0, HolderOnWith Ka α (fun x ↦ matrixBilinearForm (evenReflectMatrix a x))
      (closedBall (0 : Euc m) r₁)) ∧
    UniformlyEllipticOn (closedBall (0 : Euc m) r₁) (evenReflectMatrix a) lam Lam := by
  let aT := evenReflectMatrix a
  have haT_lip_entry : ∀ i j, ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ aT x i j)
      (closedBall (0 : Euc m) r₁) := fun i j ↦ by
    obtain ⟨K, _, _, hK, _⟩ :=
      exists_lipschitzOnWith_of_contDiffOn_ball hr₁_lt ((ha_cd i j).of_le (by norm_num))
    refine ⟨K, ?_⟩
    have hcomp := hK.comp ((lipschitzWith_one_fold0 m).lipschitzOnWith (s := closedBall 0 r₁))
      (fun _ hx ↦ fold0_mem_closedBall hx)
    rw [mul_one] at hcomp
    exact hcomp
  have haT_hol_bilin : ∃ Ka : ℝ≥0, HolderOnWith Ka α (fun x ↦ matrixBilinearForm (aT x))
      (closedBall (0 : Euc m) r₁) := by
    choose Kij hKij using haT_lip_entry
    have hL : LipschitzOnWith (∑ i, ∑ j, Kij i j) (fun x ↦ matrixBilinearForm (aT x))
        (closedBall (0 : Euc m) r₁) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [dist_eq_norm, ← matrixBilinearForm_sub]
      refine (norm_matrixBilinearForm_le_sum_abs _).trans ?_
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Matrix.sub_apply, ← Real.dist_eq]
      exact (hKij i j).dist_le_mul x hx y hy
    have hM : ∀ x ∈ closedBall (0 : Euc m) r₁, ‖matrixBilinearForm (aT x)‖ ≤ Lam.toNNReal :=
      fun x hx ↦ by
        rw [Real.coe_toNNReal _ ha_ue.upper_nonneg]
        exact ha_ue.opNorm_matrixBilinearForm_le
          (closedBall_subset_ball hr₁_lt (fold0_mem_closedBall hx))
    exact ⟨_, hL.holderOnWith_of_norm_le hM hα1.le⟩
  have haT_ue : UniformlyEllipticOn (closedBall (0 : Euc m) r₁) aT lam Lam :=
    uniformlyEllipticOn_iff.2 ⟨ha_ue.pos, ha_ue.le, fun _ hx ↦
      ⟨fun ξ ↦ ha_ue.lower_bound (closedBall_subset_ball hr₁_lt (fold0_mem_closedBall hx)) ξ,
       fun η ξ ↦ ha_ue.upper_bound (closedBall_subset_ball hr₁_lt (fold0_mem_closedBall hx)) η ξ⟩⟩
  exact ⟨haT_lip_entry, haT_hol_bilin, haT_ue⟩

/-- Helper (Steps 2–5): given `W ∈ W^{2,2}(B_{r₁}⁺)` extending `u|_{B_{r₁}⁺}` for abstract radii
`r₃ < r₂ < r₁ < R`, run odd reflection and both Schauder steps to obtain `C^{0,α}` gradient `G`
and tangential Hessian `H` on `closedBall 0 r₃`. -/
private theorem exists_holderOnWith_grad_and_tangential_hessian_aux
    {m : ℕ} {R r₁ r₂ r₃ δ : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < R) (hr₂_lt : r₂ < r₁) (hr₃_lt : r₃ < r₂)
    (hδ_pos : 0 < δ)
    (hthick₁ : thickening δ (closedBall (0 : Euc m) r₂) ⊆ ball (0 : Euc m) r₁)
    (hthick₂ : thickening δ (closedBall (0 : Euc m) r₃) ⊆ closedBall (0 : Euc m) r₂)
    {α Kf : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {a : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam Lam : ℝ}
    (ha_ue : UniformlyEllipticOn (ball (0 : Euc m) R) a lam Lam)
    (ha_cd : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ a x i j) (ball (0 : Euc m) R))
    (ha_block : ∀ x ∈ (halfBallOpen m R : Set (Euc m)),
      ∀ j : Fin (m + 1), j ≠ 0 → a x 0 j = 0 ∧ a x j 0 = 0)
    {f : Euc m → ℝ} {Mf : ℝ}
    (hf_odd_hol : HolderOnWith (2 * Kf) α (oddReflect f) (ball (0 : Euc m) R))
    (hf_odd_bdd : ∀ x ∈ ball (0 : Euc m) R, |oddReflect f x| ≤ Mf)
    {u : W1p volume (halfBallOpen m R) 2}
    (hu : ∀ v : W1p0 volume (halfBallOpen m R) 2,
      energyFormH1 a 0 0 u (v : W1p volume (halfBallOpen m R) 2) =
        ∫ x in halfBallOpen m R, f x * W1p.value (v : W1p volume (halfBallOpen m R) 2) x)
    (hu0 : ∀ ψ : Euc m → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball (0 : Euc m) R →
      ∃ v : W1p0 volume (halfBallOpen m R) 2,
        W1p.value (v : W1p volume (halfBallOpen m R) 2) =ᵐ[volume.restrict (halfBallOpen m R)]
          fun x ↦ ψ x * W1p.value u x)
    (W : Wkp volume (halfBallOpen m r₁) 2 2)
    (hW_low : Wkp.lowerOrder 1 W = W1p.restrictL
      (fun _ hx ↦ ⟨ball_subset_ball hr₁_lt.le hx.1, hx.2⟩ :
        halfBallOpen m r₁ ≤ halfBallOpen m R) u) :
    ∃ (uT : W1p volume (ballOpen m r₁) 2)
      (G : Euc m → Euc m) (KG : ℝ≥0)
      (H : ∀ γ : Fin (m + 1), γ ≠ 0 → Euc m → Euc m)
      (KH : ∀ γ : Fin (m + 1), γ ≠ 0 → ℝ≥0),
      W1p.value uT =ᵐ[volume.restrict (ballOpen m r₁)]
        oddReflectHalf r₁ (W1p.value (Wkp.firstOrder 1 W)) ∧
      W1p.gradient uT =ᵐ[volume.restrict (ballOpen m r₁)] G ∧
      HolderOnWith KG α G (closedBall (0 : Euc m) r₃) ∧
      (∀ γ (hγ : γ ≠ 0), HolderOnWith (KH γ hγ) α (H γ hγ) (closedBall (0 : Euc m) r₃)) ∧
      (∀ γ (hγ : γ ≠ 0), ∀ᵐ x ∂volume.restrict (halfBallOpen m r₃),
        ∀ i : Fin (m + 1), ⟪H γ hγ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
          ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i (1 : ℝ)),
            EuclideanSpace.single γ (1 : ℝ)⟫_ℝ) := by
  have hle₁ : halfBallOpen m r₁ ≤ halfBallOpen m R :=
    fun _ hx ↦ ⟨ball_subset_ball hr₁_lt.le hx.1, hx.2⟩
  let _ : IsFiniteMeasure (volume.restrict (ballOpen m r₁ : Set (Euc m))) :=
    isFiniteMeasure_restrict.2 (measure_ball_lt_top (x := (0 : Euc m)) (r := r₁)).ne
  let u₁ : W1p volume (halfBallOpen m r₁) 2 := W1p.restrictL hle₁ u
  have hu₁_eq : Wkp.firstOrder 1 W = u₁ := (Wkp.firstOrder_one W).trans hW_low
  obtain ⟨uT, huT_val, huT_grad⟩ :=
    exists_oddReflect_w1p u₁ (restrict_hu0_halfBallOpen hr₁_lt.le hu0)
  have hu₁_eq_pde : ∀ v : W1p0 volume (halfBallOpen m r₁) 2,
      energyFormH1 a 0 0 u₁ (v : W1p volume (halfBallOpen m r₁) 2) =
        ∫ x in halfBallOpen m r₁, f x * W1p.value (v : W1p volume (halfBallOpen m r₁) 2) x :=
    energyFormH1_restrictL_eq_setIntegral hle₁ hu
  have hf_odd_int : IntegrableOn (oddReflect f) (ball (0 : Euc m) r₁) volume := by
    let _ : IsFiniteMeasure (volume.restrict (ball (0 : Euc m) r₁)) :=
      isFiniteMeasure_restrict.2 (measure_ball_lt_top (x := (0 : Euc m)) (r := r₁)).ne
    have hcont : ContinuousOn (oddReflect f) (ball (0 : Euc m) r₁) :=
      (hf_odd_hol.continuousOn hα).mono (ball_subset_ball hr₁_lt.le)
    refine (MemLp.of_bound (hcont.aestronglyMeasurable isOpen_ball.measurableSet) Mf ?_).integrable
      one_le_two
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact hf_odd_bdd x (ball_subset_ball hr₁_lt.le hx)
  have huT_pde : ∀ φ : 𝓓(ballOpen m r₁, ℝ),
      energyFormH1 (evenReflectMatrix a) 0 0 uT (W1p.ofTestFunctionₗ volume (ballOpen m r₁) 2 φ) =
        ∫ x in ballOpen m r₁, oddReflect f x * (φ : Euc m → ℝ) x :=
    energyFormH1_oddReflect_eq_setIntegral
      (ha_ue.mono_set (ball_subset_ball hr₁_lt.le))
      (fun i j ↦ ((ha_cd i j).continuousOn).mono (ball_subset_ball hr₁_lt.le))
      (fun x hx ↦ ha_block x (SetLike.coe_subset_coe.2 hle₁ hx)) hf_odd_int huT_grad hu₁_eq_pde
  obtain ⟨haT_lip_entry, ⟨KaT, hKaT⟩, haT_ue⟩ :=
    exists_evenReflectMatrix_regularity hr₁_lt hα1 ha_ue ha_cd
  obtain ⟨G0, KG0, hG0_hol, hG0_div⟩ :=
    exists_divField_of_holderOnWith hr₁_pos hα hα1.le (hf_odd_hol.mono (ball_subset_ball hr₁_lt.le))
  obtain ⟨Csc, _, hCsc⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := m) hα hα1 (lam := lam) (Lam := Lam) (M := (KaT : ℝ) * δ ^ (α : ℝ))
  let G : Euc m → Euc m :=
    TauCeti.MeasureTheory.preciseRepresentative volume (W1p.gradient uT : Euc m → Euc m)
  have hG_hol_r₂ : HolderOnWith
      (Csc * (KG0 + δ ^ (-(((m : ℝ) + 1) / 2 + α)) * ‖W1p.gradient uT‖)).toNNReal α
      G (closedBall (0 : Euc m) r₂) :=
    hCsc (haT_ue.mono_set (closedBall_subset_closedBall hr₂_lt.le))
      (hKaT.mono (hthick₁.trans ball_subset_closedBall))
      (hG0_hol.mono hthick₁) le_rfl
      (fun φ ↦ by rw [huT_pde φ, ← hG0_div φ]) hδ_pos hthick₁
  have hG_ae : W1p.gradient uT =ᵐ[volume.restrict (ballOpen m r₁)] G :=
    TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative isOpen_ball
      (IntegrableOn.locallyIntegrableOn ((Lp.memLp (W1p.gradient uT)).integrable one_le_two))
  have huT_grad_W : W1p.gradient uT =ᵐ[volume.restrict (ballOpen m r₁)]
      gradOddReflectHalf r₁ (W1p.gradient (Wkp.firstOrder 1 W)) := by
    rw [hu₁_eq]; exact huT_grad
  have huT_val_W : W1p.value uT =ᵐ[volume.restrict (ballOpen m r₁)]
      oddReflectHalf r₁ (W1p.value (Wkp.firstOrder 1 W)) := by
    rw [hu₁_eq]; exact huT_val
  have htang_step : ∀ γ : Fin (m + 1), γ ≠ 0 →
      ∃ (Hγ : Euc m → Euc m) (KHγ : ℝ≥0),
        HolderOnWith KHγ α Hγ (closedBall (0 : Euc m) r₃) ∧
        ∀ᵐ x ∂volume.restrict (halfBallOpen m r₃),
          ∀ i : Fin (m + 1), ⟪Hγ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
            ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i (1 : ℝ)),
              EuclideanSpace.single γ (1 : ℝ)⟫_ℝ := fun γ hγ ↦
    exists_holderOnWith_tangential_step hr₁_lt hr₂_lt hr₃_lt hδ_pos hthick₂ hα hα1
      ha_cd haT_ue hKaT haT_lip_entry hf_odd_hol hf_odd_int huT_grad_W
      huT_pde hG_ae hG_hol_r₂ hγ
  choose H KH hH_hol hH_ae using htang_step
  exact ⟨uT, G, _, H, KH, huT_val_W, hG_ae,
    hG_hol_r₂.mono (closedBall_subset_closedBall hr₃_lt.le), hH_hol, hH_ae⟩

/-- **Boundary `C^{1,α}` gradient and `C^{0,α}` tangential Hessian regularity at a flat boundary.**
Let `a` be uniformly elliptic, `C²` on `ball 0 R`, and block-diagonal on `halfBallOpen m R`. Let `f`
be `α`-Hölder on `ball 0 R ∩ {0 ≤ x 0}` and vanish on `{x 0 = 0}`. If `u ∈ H¹(B_R⁺)` is a weak
solution of `-div(a ∇u) = f` vanishing on `{x 0 = 0}` in the sense of `hu0`, then:
1. `u` extends to `W ∈ W^{2,2}(B_{3R/4}⁺)` with odd reflection `uT ∈ H¹(B_{3R/4})`.
2. The precise representative `G` of `∇uT` is `α`-Hölder on `closedBall 0 (R / 2)`.
3. For every tangential direction `γ ≠ 0`, the precise representative `H γ hγ` of `∇(∂_γ uT)` is
   `α`-Hölder on `closedBall 0 (R / 2)` and agrees a.e. on `halfBallOpen m (R / 2)` with the
   second weak derivatives `Wkp.iteratedGradient 1 W · · e_γ`. -/
theorem exists_holderOnWith_grad_and_tangential_hessian_of_flat_vanish
    {m : ℕ} {R : ℝ} (hR : 0 < R)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam Lam : ℝ}
    (ha_ue : UniformlyEllipticOn (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) a lam Lam)
    (ha_cd : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ a x i j)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    (ha_block : ∀ x ∈ (halfBallOpen m R : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ∀ j : Fin (m + 1), j ≠ 0 → a x 0 j = 0 ∧ a x j 0 = 0)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Kf : ℝ≥0}
    (hf_hol : HolderOnWith Kf α f
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ {x | 0 ≤ x 0}))
    (hf_zero : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, x 0 = 0 → f x = 0)
    {u : W1p volume (halfBallOpen m R) 2}
    (hu : ∀ v : W1p0 volume (halfBallOpen m R) 2,
      energyFormH1 a 0 0 u (v : W1p volume (halfBallOpen m R) 2) =
        ∫ x in halfBallOpen m R, f x * W1p.value (v : W1p volume (halfBallOpen m R) 2) x)
    (hu0 : ∀ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R →
      ∃ v : W1p0 volume (halfBallOpen m R) 2,
        W1p.value (v : W1p volume (halfBallOpen m R) 2) =ᵐ[volume.restrict (halfBallOpen m R)]
          fun x ↦ ψ x * W1p.value u x) :
    ∃ (W : Wkp volume (halfBallOpen m (3 * R / 4)) 2 2)
      (uT : W1p volume (ballOpen m (3 * R / 4)) 2)
      (G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) (KG : ℝ≥0)
      (H : ∀ γ : Fin (m + 1), γ ≠ 0 →
        EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
      (KH : ∀ γ : Fin (m + 1), γ ≠ 0 → ℝ≥0),
      Wkp.lowerOrder 1 W = W1p.restrictL
        (fun _ hx ↦ ⟨ball_subset_ball (by linarith) hx.1, hx.2⟩ :
          halfBallOpen m (3 * R / 4) ≤ halfBallOpen m R) u ∧
      W1p.value uT =ᵐ[volume.restrict (ballOpen m (3 * R / 4))]
        oddReflectHalf (3 * R / 4) (W1p.value (Wkp.firstOrder 1 W)) ∧
      W1p.gradient uT =ᵐ[volume.restrict (ballOpen m (3 * R / 4))] G ∧
      HolderOnWith KG α G (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (R / 2)) ∧
      (∀ γ (hγ : γ ≠ 0), HolderOnWith (KH γ hγ) α (H γ hγ)
        (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (R / 2))) ∧
      (∀ γ (hγ : γ ≠ 0), ∀ᵐ x ∂volume.restrict (halfBallOpen m (R / 2)),
        ∀ i : Fin (m + 1), ⟪H γ hγ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
          ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i (1 : ℝ)),
            EuclideanSpace.single γ (1 : ℝ)⟫_ℝ) := by
  let _ : IsFiniteMeasure (volume.restrict (halfBallOpen m R : Set (Euc m))) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top
      (measure_ball_lt_top (x := (0 : Euc m)) (r := R)).ne
      (measure_mono (inter_subset_left : (halfBallOpen m R : Set (Euc m)) ⊆ ball 0 R)))
  have hf_odd_hol : HolderOnWith (2 * Kf) α (oddReflect f) (ball (0 : Euc m) R) :=
    holderOnWith_oddReflect (convex_ball 0 R) (fun _ hx ↦ reflect0_mem_ball.2 hx) hf_hol hf_zero
  have hf_bdd_R : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ x ∈ ball (0 : Euc m) R, |oddReflect f x| ≤ Mf := by
    refine ⟨|oddReflect f 0| + (2 * Kf : ℝ≥0) * R ^ (α : ℝ), by positivity, fun x hx ↦ ?_⟩
    have hd := hf_odd_hol.dist_le hx (mem_ball_self hR)
    rw [Real.dist_eq, dist_zero_right] at hd
    have hpow : ‖x‖ ^ (α : ℝ) ≤ R ^ (α : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) (le_of_lt (by simpa [mem_ball, dist_zero_right] using hx))
        α.coe_nonneg
    have h1 := abs_sub_abs_le_abs_sub (oddReflect f x) (oddReflect f 0)
    have h2 : ((2 * Kf : ℝ≥0) : ℝ) * ‖x‖ ^ (α : ℝ) ≤ ((2 * Kf : ℝ≥0) : ℝ) * R ^ (α : ℝ) :=
      mul_le_mul_of_nonneg_left hpow (2 * Kf).coe_nonneg
    linarith
  obtain ⟨Mf, _, hf_odd_bdd⟩ := hf_bdd_R
  have hf_mem_R : MemLp f 2 (volume.restrict (halfBallOpen m R)) := by
    have hcont : ContinuousOn f (halfBallOpen m R) :=
      (hf_hol.continuousOn hα).mono fun x hx ↦ ⟨hx.1, show (0 : ℝ) ≤ x 0 from le_of_lt hx.2⟩
    refine MemLp.of_bound (hcont.aestronglyMeasurable (halfBallOpen m R).isOpen.measurableSet) Mf ?_
    filter_upwards [ae_restrict_mem (halfBallOpen m R).isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, ← oddReflect_of_nonneg f (le_of_lt hx.2)]
    exact hf_odd_bdd x hx.1
  obtain ⟨W, hW_low⟩ := exists_w22_of_flat_vanish hR ha_ue ha_cd hf_mem_R hu hu0
  have hthick₁ : thickening (R / 16) (closedBall (0 : Euc m) (5 * R / 8)) ⊆
      ball (0 : Euc m) (3 * R / 4) := by
    intro x hx
    rw [mem_thickening_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    rw [mem_ball, dist_zero_right]
    have hy' : ‖y‖ ≤ 5 * R / 8 := by simpa [mem_closedBall, dist_zero_right] using hy
    have htri : ‖x‖ ≤ dist x y + ‖y‖ := by simpa [dist_zero_right] using dist_triangle x y 0
    linarith
  have hthick₂ : thickening (R / 16) (closedBall (0 : Euc m) (R / 2)) ⊆
      closedBall (0 : Euc m) (5 * R / 8) := by
    intro x hx
    rw [mem_thickening_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    rw [mem_closedBall, dist_zero_right]
    have hy' : ‖y‖ ≤ R / 2 := by simpa [mem_closedBall, dist_zero_right] using hy
    have htri : ‖x‖ ≤ dist x y + ‖y‖ := by simpa [dist_zero_right] using dist_triangle x y 0
    linarith
  obtain ⟨uT, G, KG, H, KH, h1, h2, h3, h4, h5⟩ :=
    exists_holderOnWith_grad_and_tangential_hessian_aux
      (r₁ := 3 * R / 4) (r₂ := 5 * R / 8) (r₃ := R / 2) (δ := R / 16)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      hthick₁ hthick₂ hα hα1 ha_ue ha_cd ha_block hf_odd_hol hf_odd_bdd hu hu0 W hW_low
  exact ⟨W, uT, G, KG, H, KH, hW_low, h1, h2, h3, h4, h5⟩

end MainTheorem

end TauCeti.PDE

end

end
