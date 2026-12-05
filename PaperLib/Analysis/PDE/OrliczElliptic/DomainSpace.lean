module

public import PaperLib.Analysis.OrliczSobolev.HomogeneousSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule

/-!
# Inhomogeneous Orlicz–Sobolev Spaces on Open Domains

This module develops the inhomogeneous Orlicz–Sobolev Banach spaces
`PaperLib.MeasureTheory.W1Phi E Φ μ Ω` and their homogeneous-Dirichlet closed subspaces
`PaperLib.MeasureTheory.W1Phi0 E Φ μ Ω` on an open subset `Ω` of a finite-dimensional real inner
product space `E`, together with reflexivity under two-sided Simonenko scaling bounds, the
continuous embedding into `TauCeti.W1p μ Ω 1`, and the sharp Orlicz–Poincaré modular inequality
on bounded Euclidean domains. Stampacchia truncations, compact-support approximation, and
essential boundary limit criteria are developed in
`PaperLib.Analysis.PDE.OrliczElliptic.BoundaryTruncation`.

## Main declarations
* `PaperLib.MeasureTheory.luxemburgNorm_le_max_rpow_integral`,
  `PaperLib.MeasureTheory.OrliczSpace.surjective_inclusionInDoubleDual`:
  modular-to-Luxemburg upper bound and reflexivity of `OrliczSpace E Φ ν` under `1 < ℓ ≤ m`.
* `PaperLib.MeasureTheory.W1Phi`, `PaperLib.MeasureTheory.W1Phi.ext`,
  `PaperLib.MeasureTheory.W1Phi.norm_def`,
  `PaperLib.MeasureTheory.W1Phi.instNormedAddCommGroup`,
  `PaperLib.MeasureTheory.W1Phi.instNormedSpace`,
  `PaperLib.MeasureTheory.W1Phi.instCompleteSpace`,
  `PaperLib.MeasureTheory.W1Phi.surjective_inclusionInDoubleDual`,
  `PaperLib.MeasureTheory.W1Phi.valueL`, `PaperLib.MeasureTheory.W1Phi.gradientL`,
  `PaperLib.MeasureTheory.W1Phi.ofTestFunctionₗ`, `PaperLib.MeasureTheory.W1Phi.const`,
  `PaperLib.MeasureTheory.W1Phi.restrict`, `PaperLib.MeasureTheory.W1Phi.ofContDiffOn`,
  `PaperLib.MeasureTheory.w1Phi0Submodule`, `PaperLib.MeasureTheory.W1Phi0`,
  `PaperLib.MeasureTheory.w1Phi0Submodule_subset_of_isClosed`.
* `PaperLib.MeasureTheory.W1Phi.toW1pOneCLM`,
  `PaperLib.MeasureTheory.W1Phi.toW1pOneCLM_mem_w1p0Submodule`,
  `PaperLib.MeasureTheory.W1Phi.integral_div_diam_le_integral_gradient`,
  `PaperLib.MeasureTheory.nontrivial_w1Phi0_unitBall_fin2`.
-/

public noncomputable section
open Filter MeasureTheory Set Topology TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### 1. Modular–Luxemburg Upper Bound and Reflexivity of `OrliczSpace` -/

section ModularBoundAndReflexivity

/-- **Modular-to-Luxemburg upper bound**: under `HasScalingBounds Φ ℓ m` (`0 < ℓ ≤ m`), every
`f ∈ MemOrlicz (toYoungFunction Φ) f ν` satisfies
`luxemburgNorm Φ f ν ≤ max ((∫ x, Φ ‖f x‖ ∂ν) ^ (1 / ℓ)) ((∫ x, Φ ‖f x‖ ∂ν) ^ (1 / m))`. -/
theorem luxemburgNorm_le_max_rpow_integral {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] {Φ : ℝ → ℝ} {ℓ m : ℝ} (hΦ : IsNFunction Φ) (hℓ : 0 < ℓ)
    (hℓm : ℓ ≤ m) (hsc : HasScalingBounds Φ ℓ m) {f : α → E} {ν : Measure α}
    (hf : MemOrlicz (toYoungFunction Φ) f ν) :
    luxemburgNorm Φ f ν ≤
      max ((∫ x, Φ ‖f x‖ ∂ν) ^ (1 / ℓ)) ((∫ x, Φ ‖f x‖ ∂ν) ^ (1 / m)) := by
  have hm : 0 < m := lt_of_lt_of_le hℓ hℓm
  have hmod := simonenkoLower_luxemburgNorm_le_integral hΦ hℓ hℓm hsc hf
  set r := luxemburgNorm Φ f ν; have hr_nn : 0 ≤ r := luxemburgNorm_nonneg Φ f ν
  rcases le_or_gt r 1 with hr1 | hr1
  · rw [simonenkoLower_of_le_one hℓ hℓm hr_nn hr1] at hmod
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hr_nn m) hmod (one_div_pos.2 hm).le
    rw [← Real.rpow_mul hr_nn, mul_one_div_cancel hm.ne', Real.rpow_one] at hpow
    exact hpow.trans (le_max_right _ _)
  · rw [simonenkoLower_of_one_le hℓm hr1.le] at hmod
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hr_nn ℓ) hmod (one_div_pos.2 hℓ).le
    rw [← Real.rpow_mul hr_nn, mul_one_div_cancel hℓ.ne', Real.rpow_one] at hpow
    exact hpow.trans (le_max_left _ _)

private theorem orliczSpace_dual_equiv_exists {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {ν : Measure α} [SigmaFinite ν]
    (hΔ2c : SatisfiesDelta2 (toYoungFunction (nComplement Φ)))
    (Λ : StrongDual ℝ (OrliczSpace E (nComplement Φ) ν)) :
    ∃ u : OrliczSpace E Φ ν, ∀ v : OrliczSpace E (nComplement Φ) ν,
      OrliczSpace.orliczPairing u v = Λ v := by
  obtain ⟨u, hu, _⟩ := OrliczSpace.exists_orliczClosurePairing_eq
    (Λ.comp (orliczClosure E (nComplement Φ) ν).subtypeL)
  exact ⟨u, fun v ↦ by
    have hv : v ∈ orliczClosure E (nComplement Φ) ν := by
      rw [OrliczSpace.orliczClosure_eq_top hΔ2c]; trivial
    simpa using DFunLike.congr_fun hu ⟨v, hv⟩⟩

/-- **Reflexivity of `OrliczSpace E Φ ν`** under two-sided Simonenko scaling bounds `1 < ℓ ≤ m`
on a finite-dimensional real inner product space `E` and `σ`-finite measure `ν`. -/
theorem OrliczSpace.surjective_inclusionInDoubleDual {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {ν : Measure α} [SigmaFinite ν]
    {ℓ m : ℝ} (hℓ1 : 1 < ℓ) (hℓm : ℓ ≤ m) (hsc : HasScalingBounds Φ ℓ m) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (OrliczSpace E Φ ν)) := by
  have hΔ2 : SatisfiesDelta2 (toYoungFunction Φ) := hsc.satisfiesDelta2 hΦ.out hℓm
  have hsc_c := hsc.hasScalingBounds_nComplement hΦ.out hℓ1 hℓm
  have hconj_le : m / (m - 1) ≤ ℓ / (ℓ - 1) := by
    rw [div_le_div_iff₀ (sub_pos.2 (lt_of_lt_of_le hℓ1 hℓm)) (sub_pos.2 hℓ1)]; nlinarith
  have hΔ2c : SatisfiesDelta2 (toYoungFunction (nComplement Φ)) :=
    hsc_c.satisfiesDelta2 hΦ.out.nComplement hconj_le
  have hbiconj : nComplement (nComplement Φ) = Φ := hΦ.out.nComplement_nComplement
  let P : OrliczSpace E (nComplement Φ) ν →L[ℝ] StrongDual ℝ (OrliczSpace E Φ ν) :=
    (OrliczSpace.orliczPairing (α := α) (E := E) (Φ := Φ) (μ := ν)).flip
  have hP_surj : Function.Surjective P := fun Λ ↦ by
    let Ψ := nComplement Φ
    let e : OrliczSpace E (nComplement Ψ) ν ≃L[ℝ] OrliczSpace E Φ ν :=
      { toFun := fun f ↦ ⟨f.1, by simpa only [OrliczSpace.mem_iff, Ψ, hbiconj] using f.2⟩
        invFun := fun f ↦ ⟨f.1, by simpa only [OrliczSpace.mem_iff, Ψ, hbiconj] using f.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ Subtype.ext rfl
        continuous_toFun := Isometry.continuous fun f g ↦ by
          change eLuxemburgNorm (toYoungFunction Φ) (-⇑f + ⇑g) ν =
            eLuxemburgNorm (toYoungFunction (nComplement Ψ)) (-⇑f + ⇑g) ν
          simp only [Ψ, hbiconj]
        continuous_invFun := Isometry.continuous fun f g ↦ by
          change eLuxemburgNorm (toYoungFunction (nComplement Ψ)) (-⇑f + ⇑g) ν =
            eLuxemburgNorm (toYoungFunction Φ) (-⇑f + ⇑g) ν
          simp only [Ψ, hbiconj] }
    have hΔ2_biconj : SatisfiesDelta2 (toYoungFunction (nComplement Ψ)) := by
      simpa only [Ψ, hbiconj] using hΔ2
    obtain ⟨v, hv⟩ := orliczSpace_dual_equiv_exists (Φ := Ψ) hΔ2_biconj
      (Λ.comp e.toContinuousLinearMap)
    refine ⟨v, ContinuousLinearMap.ext fun u ↦ ?_⟩
    calc P v u = ∫ x, ⟪u x, v x⟫_ℝ ∂ν := rfl
      _ = ∫ x, ⟪v x, (e.symm u) x⟫_ℝ ∂ν :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only; rw [real_inner_comm]; rfl)
      _ = Λ (e (e.symm u)) := hv (e.symm u)
      _ = Λ u := by simp
  intro Φ_dd
  obtain ⟨u, hu⟩ := orliczSpace_dual_equiv_exists (Φ := Φ) hΔ2c (Φ_dd.comp P)
  exact ⟨u, ContinuousLinearMap.ext fun Λ ↦ let ⟨_, hv⟩ := hP_surj Λ; hv ▸ hu _⟩

end ModularBoundAndReflexivity

/-! ### 2. Inhomogeneous Orlicz–Sobolev Spaces `W1Phi` and `W1Phi0` -/

section W1PhiDefinition
variable (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] (Φ : ℝ → ℝ) [Fact (IsNFunction Φ)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)

/-- The **inhomogeneous Orlicz–Sobolev space** `W1Phi E Φ μ Ω` ($W^{1,\Phi}(\Omega)$): pairs
`(value, gradient) ∈ OrliczSpace ℝ Φ (μ.restrict Ω) × OrliczSpace E Φ (μ.restrict Ω)` where
`gradient` is the weak Fréchet gradient of `value` on `Ω`, endowed with the exact Luxemburg sum
norm `‖u‖ = ‖u.value‖ + ‖u.gradient‖`. -/
structure W1Phi where
  /-- Scalar function equivalence class in $L^\Phi(\Omega; \mu)$. -/
  value : OrliczSpace ℝ Φ (μ.restrict Ω)
  /-- Weak Fréchet gradient equivalence class in $L^\Phi(\Omega; \mu; E)$. -/
  gradient : OrliczSpace E Φ (μ.restrict Ω)
  /-- Proof that `gradient` represents the weak Fréchet derivative of `value` on `Ω`. -/
  hasWeakFDerivOn_prop : TauCeti.HasWeakFDerivOn μ Ω value (fun x ↦ innerSL ℝ (gradient x))

end W1PhiDefinition

section W1PhiBasic
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

omit [μ.IsAddHaarMeasure] in
/-- **Extensionality of `W1Phi` by value component**: uniqueness of weak derivatives determines
the gradient component. -/
@[ext]
theorem W1Phi.ext {u v : W1Phi E Φ μ Ω} (h : u.value = v.value) : u = v := by
  have hg : u.gradient = v.gradient := OrliczSpace.ext <|
    (u.hasWeakFDerivOn_prop.ae_eq (h ▸ v.hasWeakFDerivOn_prop)).mono fun _ hx ↦ innerSL_inj.mp hx
  cases u; cases v; cases h; cases hg; rfl

instance W1Phi.instZero : Zero (W1Phi E Φ μ Ω) where
  zero :=
    { value := 0, gradient := 0
      hasWeakFDerivOn_prop := by
        refine (TauCeti.hasWeakFDerivOn_zero.congr_ae
          (OrliczSpace.coeFn_zero (E := ℝ) (Φ := Φ) (μ := μ.restrict Ω)).symm).congr_ae_deriv ?_
        filter_upwards [OrliczSpace.coeFn_zero (E := E) (Φ := Φ) (μ := μ.restrict Ω)] with x hx
        rw [hx, Pi.zero_apply, Pi.zero_apply, map_zero] }

instance W1Phi.instAdd : Add (W1Phi E Φ μ Ω) where
  add u v :=
    { value := u.value + v.value, gradient := u.gradient + v.gradient
      hasWeakFDerivOn_prop := by
        refine ((u.hasWeakFDerivOn_prop.add v.hasWeakFDerivOn_prop).congr_ae
          (OrliczSpace.coeFn_add u.value v.value).symm).congr_ae_deriv ?_
        filter_upwards [OrliczSpace.coeFn_add u.gradient v.gradient] with x hx
        rw [hx, Pi.add_apply, Pi.add_apply, map_add] }

instance W1Phi.instNeg : Neg (W1Phi E Φ μ Ω) where
  neg u :=
    { value := -u.value, gradient := -u.gradient
      hasWeakFDerivOn_prop := by
        refine (u.hasWeakFDerivOn_prop.neg.congr_ae
          (OrliczSpace.coeFn_neg u.value).symm).congr_ae_deriv ?_
        filter_upwards [OrliczSpace.coeFn_neg u.gradient] with x hx
        rw [hx, Pi.neg_apply, Pi.neg_apply, map_neg] }

instance W1Phi.instSub : Sub (W1Phi E Φ μ Ω) where
  sub u v :=
    { value := u.value - v.value, gradient := u.gradient - v.gradient
      hasWeakFDerivOn_prop := by
        refine ((u.hasWeakFDerivOn_prop.sub v.hasWeakFDerivOn_prop).congr_ae
          (OrliczSpace.coeFn_sub u.value v.value).symm).congr_ae_deriv ?_
        filter_upwards [OrliczSpace.coeFn_sub u.gradient v.gradient] with x hx
        rw [hx, Pi.sub_apply, Pi.sub_apply, map_sub] }

instance W1Phi.instSMul : SMul ℝ (W1Phi E Φ μ Ω) where
  smul c u :=
    { value := c • u.value, gradient := c • u.gradient
      hasWeakFDerivOn_prop := by
        refine ((u.hasWeakFDerivOn_prop.const_smul c).congr_ae
          (OrliczSpace.coeFn_smul c u.value).symm).congr_ae_deriv ?_
        filter_upwards [OrliczSpace.coeFn_smul c u.gradient] with x hx
        change c • innerSL ℝ (u.gradient x) = innerSL ℝ ((c • u.gradient) x)
        rw [hx, Pi.smul_apply, map_smul] }

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
@[simp, grind =] theorem W1Phi.value_zero : (0 : W1Phi E Φ μ Ω).value = 0 := rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
@[simp, grind =] theorem W1Phi.gradient_zero : (0 : W1Phi E Φ μ Ω).gradient = 0 := rfl

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
@[simp, grind =] theorem W1Phi.value_add (u v : W1Phi E Φ μ Ω) :
    (u + v).value = u.value + v.value := rfl

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
@[simp, grind =] theorem W1Phi.gradient_add (u v : W1Phi E Φ μ Ω) :
    (u + v).gradient = u.gradient + v.gradient := rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
@[simp, grind =] theorem W1Phi.value_neg (u : W1Phi E Φ μ Ω) : (-u).value = -u.value := rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
@[simp, grind =] theorem W1Phi.gradient_neg (u : W1Phi E Φ μ Ω) :
    (-u).gradient = -u.gradient := rfl

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
@[simp, grind =] theorem W1Phi.value_sub (u v : W1Phi E Φ μ Ω) :
    (u - v).value = u.value - v.value := rfl

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
@[simp, grind =] theorem W1Phi.gradient_sub (u v : W1Phi E Φ μ Ω) :
    (u - v).gradient = u.gradient - v.gradient := rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
@[simp, grind =] theorem W1Phi.value_smul (c : ℝ) (u : W1Phi E Φ μ Ω) :
    (c • u).value = c • u.value := rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
@[simp, grind =] theorem W1Phi.gradient_smul (c : ℝ) (u : W1Phi E Φ μ Ω) :
    (c • u).gradient = c • u.gradient := rfl

instance W1Phi.instAddCommGroup : AddCommGroup (W1Phi E Φ μ Ω) where
  add_assoc a b c := W1Phi.ext (add_assoc a.value b.value c.value)
  zero_add a := W1Phi.ext (zero_add a.value)
  add_zero a := W1Phi.ext (add_zero a.value)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := W1Phi.ext (neg_add_cancel a.value)
  add_comm a b := W1Phi.ext (add_comm a.value b.value)
  sub_eq_add_neg a b := W1Phi.ext (sub_eq_add_neg a.value b.value)

instance W1Phi.instModule : Module ℝ (W1Phi E Φ μ Ω) where
  one_smul a := W1Phi.ext (one_smul ℝ a.value)
  mul_smul c d a := W1Phi.ext (mul_smul c d a.value)
  smul_zero c := W1Phi.ext (smul_zero c)
  smul_add c a b := W1Phi.ext (smul_add c a.value b.value)
  add_smul c d a := W1Phi.ext (add_smul c d a.value)
  zero_smul a := W1Phi.ext (zero_smul ℝ a.value)

/-- The **exact Luxemburg sum norm** `‖u‖ = ‖u.value‖ + ‖u.gradient‖` on `W1Phi E Φ μ Ω`. -/
instance W1Phi.instNorm : Norm (W1Phi E Φ μ Ω) where norm u := ‖u.value‖ + ‖u.gradient‖

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Definitional unfolding of the exact Luxemburg sum norm on `W1Phi E Φ μ Ω`. -/
theorem W1Phi.norm_def (u : W1Phi E Φ μ Ω) : ‖u‖ = ‖u.value‖ + ‖u.gradient‖ := rfl

instance W1Phi.instNormedAddCommGroup : NormedAddCommGroup (W1Phi E Φ μ Ω) :=
  fast_instance%
  AddGroupNorm.toNormedAddCommGroup
    { toFun := (norm : W1Phi E Φ μ Ω → ℝ)
      map_zero' := by simp [W1Phi.norm_def]
      neg' := fun u ↦ by simp [W1Phi.norm_def]
      add_le' := fun u v ↦ by
        change ‖(u + v).value‖ + ‖(u + v).gradient‖ ≤
          (‖u.value‖ + ‖u.gradient‖) + (‖v.value‖ + ‖v.gradient‖)
        rw [W1Phi.value_add, W1Phi.gradient_add]
        linarith [norm_add_le u.value v.value, norm_add_le u.gradient v.gradient]
      eq_zero_of_map_eq_zero' := fun u hu ↦ by
        change ‖u.value‖ + ‖u.gradient‖ = 0 at hu
        exact W1Phi.ext (norm_eq_zero.1
          (by linarith [norm_nonneg u.value, norm_nonneg u.gradient])) }

instance W1Phi.instNormedSpace : NormedSpace ℝ (W1Phi E Φ μ Ω) where
  norm_smul_le c u := by
    change ‖(c • u).value‖ + ‖(c • u).gradient‖ ≤ ‖c‖ * (‖u.value‖ + ‖u.gradient‖)
    simp only [W1Phi.value_smul, W1Phi.gradient_smul, norm_smul, mul_add, le_rfl]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem W1Phi.norm_value_le (u : W1Phi E Φ μ Ω) : ‖u.value‖ ≤ ‖u‖ := by
  change ‖u.value‖ ≤ ‖u.value‖ + ‖u.gradient‖; linarith [norm_nonneg u.gradient]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem W1Phi.norm_gradient_le (u : W1Phi E Φ μ Ω) : ‖u.gradient‖ ≤ ‖u‖ := by
  change ‖u.gradient‖ ≤ ‖u.value‖ + ‖u.gradient‖; linarith [norm_nonneg u.value]

/-- The continuous linear value projection `W1Phi E Φ μ Ω →L[ℝ] OrliczSpace ℝ Φ (μ.restrict Ω)`. -/
@[expose] def W1Phi.valueL : W1Phi E Φ μ Ω →L[ℝ] OrliczSpace ℝ Φ (μ.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := W1Phi.value, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ by rw [one_mul]; exact W1Phi.norm_value_le u

omit [μ.IsAddHaarMeasure] in
@[simp, grind =] theorem W1Phi.valueL_apply (u : W1Phi E Φ μ Ω) : W1Phi.valueL u = u.value := rfl

/-- The continuous linear gradient projection
`W1Phi E Φ μ Ω →L[ℝ] OrliczSpace E Φ (μ.restrict Ω)`. -/
@[expose] def W1Phi.gradientL : W1Phi E Φ μ Ω →L[ℝ] OrliczSpace E Φ (μ.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := W1Phi.gradient, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ by rw [one_mul]; exact W1Phi.norm_gradient_le u

omit [μ.IsAddHaarMeasure] in
@[simp, grind =] theorem W1Phi.gradientL_apply (u : W1Phi E Φ μ Ω) :
    W1Phi.gradientL u = u.gradient := rfl

omit [μ.IsAddHaarMeasure] in
theorem W1Phi.tendsto_iff {ι : Type*} {l : Filter ι} {u : ι → W1Phi E Φ μ Ω}
    {u₀ : W1Phi E Φ μ Ω} :
    Tendsto u l (𝓝 u₀) ↔
      Tendsto (fun i ↦ (u i).value) l (𝓝 u₀.value) ∧
        Tendsto (fun i ↦ (u i).gradient) l (𝓝 u₀.gradient) := by
  refine ⟨fun h ↦ ⟨(W1Phi.valueL.continuous.tendsto u₀).comp h,
    (W1Phi.gradientL.continuous.tendsto u₀).comp h⟩, fun ⟨hv, hg⟩ ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hv hg ⊢
  have heq : (fun i ↦ ‖u i - u₀‖) =
      fun i ↦ ‖(u i).value - u₀.value‖ + ‖(u i).gradient - u₀.gradient‖ := funext fun _ ↦ rfl
  rw [heq]; simpa only [add_zero] using hv.add hg

/-- Unconditional **completeness of `W1Phi E Φ μ Ω`** (no `Δ₂` condition required): weak
differentiability passes to `OrliczSpace` norm limits via Orlicz–Hölder on compact test supports. -/
instance W1Phi.instCompleteSpace : CompleteSpace (W1Phi E Φ μ Ω) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete
    (W1Phi.valueL.lipschitzWith.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete
    (W1Phi.gradientL.lipschitzWith.uniformContinuous.comp_cauchySeq hu)
  have hwk : TauCeti.HasWeakFDerivOn μ Ω v₀ (fun x ↦ innerSL ℝ (g₀ x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]; intro w
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance,
      locallyIntegrableOn_of_locallyIntegrable_restrict (OrliczSpace.locallyIntegrable v₀),
      ((innerSL ℝ w).locallyIntegrableOn_comp
        (locallyIntegrableOn_of_locallyIntegrable_restrict
          (OrliczSpace.locallyIntegrable g₀))).congr
        (Eventually.of_forall fun _ ↦ by simp [real_inner_comm]),
      fun φ ↦ ?_⟩
    have hK_meas := φ.hasCompactSupport.isCompact.measurableSet
    have hK_fin : (μ.restrict Ω) (tsupport (φ : E → ℝ)) ≠ ∞ :=
      ((Measure.restrict_apply_le _ _).trans_lt φ.hasCompactSupport.isCompact.measure_lt_top).ne
    obtain ⟨M_φ, hM_φ, hbd_φ, hbd_gφ⟩ :=
      (φ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
    have hmem_dφ : MemOrlicz (toYoungFunction (nComplement Φ))
        (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x w) (μ.restrict Ω) :=
      memOrlicz_of_bdd_support (Φ := nComplement Φ)
        (((TestFunction.lineDerivCLM ℝ w (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ)).continuous.aestronglyMeasurable
          ).congr (Eventually.of_forall fun x ↦
            TestFunction.lineDerivCLM_apply_of_le (k := (⊤ : ℕ∞)) le_top))
        hK_meas hK_fin (mul_nonneg hM_φ (norm_nonneg w))
        (fun x ↦ by
          rw [((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv]
          calc ‖fderiv ℝ (φ : E → ℝ) x w‖
              ≤ ‖fderiv ℝ (φ : E → ℝ) x‖ * ‖w‖ := (fderiv ℝ (φ : E → ℝ) x).le_opNorm w
            _ = ‖∇ (φ : E → ℝ) x‖ * ‖w‖ := by rw [_root_.gradient, LinearIsometryEquiv.norm_map]
            _ ≤ M_φ * ‖w‖ := mul_le_mul_of_nonneg_right (hbd_gφ x) (norm_nonneg w))
        (fun x hx ↦ TauCeti.lineDeriv_of_notMem_tsupport hx w)
    have hmem_φw : MemOrlicz (toYoungFunction (nComplement Φ))
        (fun x ↦ (φ : E → ℝ) x • w) (μ.restrict Ω) :=
      memOrlicz_of_bdd_support (Φ := nComplement Φ)
        (φ.continuous.smul continuous_const).aestronglyMeasurable
        hK_meas hK_fin (mul_nonneg hM_φ (norm_nonneg w))
        (fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hbd_φ x) (norm_nonneg w))
        (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    let v₁ := hmem_dφ.toOrliczSpace _; let v₂ := hmem_φw.toOrliczSpace _
    have h1_eq : ∀ f : OrliczSpace ℝ Φ (μ.restrict Ω),
        OrliczSpace.orliczPairing f v₁ = ∫ x, lineDeriv ℝ (φ : E → ℝ) x w • f x ∂μ := fun f ↦ by
      rw [OrliczSpace.orliczPairing_apply]
      calc ∫ x in (Ω : Set E), ⟪f x, v₁ x⟫_ℝ ∂μ
          = ∫ x in (Ω : Set E), lineDeriv ℝ (φ : E → ℝ) x w • f x ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [OrliczSpace.coeFn_toOrliczSpace hmem_dφ] with x hx
              rw [hx]; simp [RCLike.inner_apply, smul_eq_mul]
        _ = ∫ x, lineDeriv ℝ (φ : E → ℝ) x w • f x ∂μ :=
              setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
                rw [TauCeti.lineDeriv_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)) w,
                  zero_smul]
    have h2_eq : ∀ g : OrliczSpace E Φ (μ.restrict Ω),
        OrliczSpace.orliczPairing g v₂ = ∫ x, (φ : E → ℝ) x • innerSL ℝ (g x) w ∂μ := fun g ↦ by
      rw [OrliczSpace.orliczPairing_apply]
      calc ∫ x in (Ω : Set E), ⟪g x, v₂ x⟫_ℝ ∂μ
          = ∫ x in (Ω : Set E), (φ : E → ℝ) x • innerSL ℝ (g x) w ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [OrliczSpace.coeFn_toOrliczSpace hmem_φw] with x hx
              rw [hx, real_inner_smul_right, innerSL_apply_apply, smul_eq_mul]
        _ = ∫ x, (φ : E → ℝ) x • innerSL ℝ (g x) w ∂μ :=
              setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
                rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), zero_smul]
    have ht1 : Tendsto (fun n ↦ ∫ x, lineDeriv ℝ (φ : E → ℝ) x w • (u n).value x ∂μ) atTop
        (𝓝 (∫ x, lineDeriv ℝ (φ : E → ℝ) x w • v₀ x ∂μ)) := by
      have ht := ((OrliczSpace.orliczPairing.flip v₁).continuous.tendsto v₀).comp hv₀
      rw [ContinuousLinearMap.flip_apply, h1_eq v₀] at ht
      exact ht.congr fun n ↦ by
        simp only [Function.comp_def, W1Phi.valueL_apply, ContinuousLinearMap.flip_apply, h1_eq]
    have ht2 : Tendsto (fun n ↦ ∫ x, (φ : E → ℝ) x • innerSL ℝ ((u n).gradient x) w ∂μ) atTop
        (𝓝 (∫ x, (φ : E → ℝ) x • innerSL ℝ (g₀ x) w ∂μ)) := by
      have ht := ((OrliczSpace.orliczPairing.flip v₂).continuous.tendsto g₀).comp hg₀
      rw [ContinuousLinearMap.flip_apply, h2_eq g₀] at ht
      exact ht.congr fun n ↦ by
        simp only [Function.comp_def, W1Phi.gradientL_apply, ContinuousLinearMap.flip_apply, h2_eq]
    have hzero : ∀ n, ∫ x, lineDeriv ℝ (φ : E → ℝ) x w • (u n).value x ∂μ +
        ∫ x, (φ : E → ℝ) x • innerSL ℝ ((u n).gradient x) w ∂μ = 0 := fun n ↦
      eq_neg_iff_add_eq_zero.1 (((u n).hasWeakFDerivOn_prop.hasWeakLineDerivOn
        w).integral_lineDeriv_smul_eq_neg_integral_smul φ)
    have hsum : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop
        (𝓝 (∫ x, lineDeriv ℝ (φ : E → ℝ) x w • v₀ x ∂μ +
          ∫ x, (φ : E → ℝ) x • innerSL ℝ (g₀ x) w ∂μ)) := by
      simpa only [hzero] using ht1.add ht2
    exact eq_neg_iff_add_eq_zero.2 (tendsto_nhds_unique hsum tendsto_const_nhds)
  exact ⟨⟨v₀, g₀, hwk⟩, W1Phi.tendsto_iff.2 ⟨hv₀, hg₀⟩⟩

/-- **Reflexivity of `W1Phi E Φ μ Ω`** under two-sided Simonenko scaling bounds `1 < ℓ ≤ m`. -/
theorem W1Phi.surjective_inclusionInDoubleDual {ℓ m : ℝ} (hℓ1 : 1 < ℓ) (hℓm : ℓ ≤ m)
    (hsc : HasScalingBounds Φ ℓ m) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1Phi E Φ μ Ω)) := by
  let P := OrliczSpace ℝ Φ (μ.restrict Ω) × OrliczSpace E Φ (μ.restrict Ω)
  let J : W1Phi E Φ μ Ω →L[ℝ] P := W1Phi.valueL.prod W1Phi.gradientL
  have hJ_bound : ∀ u : W1Phi E Φ μ Ω, ‖u‖ ≤ 2 * ‖J u‖ := fun u ↦ by
    have h1 : ‖u.value‖ ≤ ‖J u‖ := le_max_left _ _
    have h2 : ‖u.gradient‖ ≤ ‖J u‖ := le_max_right _ _
    rw [W1Phi.norm_def]; linarith
  let S : Submodule ℝ P := LinearMap.range J.toLinearMap
  have hmem : ∀ y : S, ∃ u : W1Phi E Φ μ Ω, J u = y := fun y ↦ y.2
  have hS_closed : IsClosed (S : Set P) := by
    rw [← isSeqClosed_iff_isClosed]; intro y y₀ hy hy_lim
    choose u hu using hy
    have hu' : ∀ n, J (u n) = y n := fun n ↦ hu n
    have hu_cauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hy_lim.cauchySeq (ε / 2) (half_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hmn : ‖J (u m - u n)‖ < ε / 2 := by
        simpa only [dist_eq_norm, ← hu' m, ← hu' n, ← map_sub] using hN m hm n hn
      rw [dist_eq_norm]; linarith [hJ_bound (u m - u n)]
    obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hu_cauchy
    have hu_lim : Tendsto (fun n ↦ J (u n)) atTop (𝓝 y₀) :=
      hy_lim.congr' (Eventually.of_forall fun n ↦ (hu' n).symm)
    exact ⟨u₀, tendsto_nhds_unique ((J.continuous.tendsto u₀).comp hu₀) hu_lim⟩
  let e : W1Phi E Φ μ Ω ≃L[ℝ] S :=
    { toFun := fun u ↦ ⟨J u, ⟨u, rfl⟩⟩, invFun := fun y ↦ (hmem y).choose
      left_inv := fun u ↦ W1Phi.ext (congrArg Prod.fst (hmem ⟨J u, ⟨u, rfl⟩⟩).choose_spec)
      right_inv := fun y ↦ Subtype.ext (hmem y).choose_spec
      map_add' := fun u v ↦ Subtype.ext (map_add J u v)
      map_smul' := fun c u ↦ Subtype.ext (map_smul J c u)
      continuous_toFun := J.continuous.subtype_mk _
      continuous_invFun := (LipschitzWith.of_dist_le_mul (K := 2) fun y₁ y₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        have h1 := hJ_bound ((hmem y₁).choose - (hmem y₂).choose)
        have hsub : J ((hmem y₁).choose - (hmem y₂).choose) = (y₁ : P) - (y₂ : P) := by
          rw [map_sub, (hmem y₁).choose_spec, (hmem y₂).choose_spec]
        simpa [hsub] using h1).continuous }
  have hP_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P) := by
    intro Φ_dd
    obtain ⟨x, hx⟩ := OrliczSpace.surjective_inclusionInDoubleDual (E := ℝ) (ν := μ.restrict Ω)
      hℓ1 hℓm hsc (Φ_dd.comp ((ContinuousLinearMap.fst ℝ _ _).precomp ℝ))
    obtain ⟨y, hy⟩ := OrliczSpace.surjective_inclusionInDoubleDual (E := E) (ν := μ.restrict Ω)
      hℓ1 hℓm hsc (Φ_dd.comp ((ContinuousLinearMap.snd ℝ _ _).precomp ℝ))
    refine ⟨(x, y), ContinuousLinearMap.ext fun f ↦ ?_⟩
    have hf : f = (f.comp (ContinuousLinearMap.inl ℝ _ _)).comp (ContinuousLinearMap.fst ℝ _ _) +
        (f.comp (ContinuousLinearMap.inr ℝ _ _)).comp (ContinuousLinearMap.snd ℝ _ _) :=
      ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by
        change f (a, b) = f (a, 0) + f (0, b)
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have h1 := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.inl ℝ _ _))) hx
    have h2 := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.inr ℝ _ _))) hy
    simp only [NormedSpace.dual_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.precomp_apply] at h1 h2
    rw [NormedSpace.dual_def]; conv_rhs => rw [hf]
    rw [map_add, ← h1, ← h2, ← map_add]
    change f (x, y) = f ((x, 0) + (0, y))
    rw [Prod.mk_add_mk, add_zero, zero_add]
  exact e.surjective_inclusionInDoubleDual_iff.mpr
    (S.surjective_inclusionInDoubleDual hS_closed hP_refl)

end W1PhiBasic

/-! ### 3. Constructors, Restriction, and `W1Phi0` -/

section W1PhiConstructors
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
  {μ : Measure E} [μ.IsAddHaarMeasure]

variable (E Φ μ) in
/-- Linear embedding `𝓓(Ω, ℝ) →ₗ[ℝ] W1Phi E Φ μ Ω` of compactly supported smooth test functions. -/
def W1Phi.ofTestFunctionₗ (Ω : Opens E) : 𝓓(Ω, ℝ) →ₗ[ℝ] W1Phi E Φ μ Ω where
  toFun φ :=
    { value := (memOrlicz_testFunction (μ := μ.restrict Ω) hΦ.out φ).toOrliczSpace (φ : E → ℝ)
      gradient := (memOrlicz_gradient_testFunction (μ := μ.restrict Ω) hΦ.out φ).toOrliczSpace
        (fun x ↦ ∇ (φ : E → ℝ) x)
      hasWeakFDerivOn_prop := by
        refine ((TauCeti.hasWeakFDerivOn_testFunction (μ := μ) φ).congr_ae
          (OrliczSpace.coeFn_toOrliczSpace _).symm).congr_ae_deriv ?_
        filter_upwards [OrliczSpace.coeFn_toOrliczSpace
          (memOrlicz_gradient_testFunction (μ := μ.restrict Ω) hΦ.out φ)] with x hx
        rw [hx] }
  map_add' φ ψ := W1Phi.ext <| OrliczSpace.ext <| by
    filter_upwards [OrliczSpace.coeFn_toOrliczSpace
        (memOrlicz_testFunction (μ := μ.restrict Ω) hΦ.out (φ + ψ)),
      OrliczSpace.coeFn_add
        ((memOrlicz_testFunction (μ := μ.restrict Ω) hΦ.out φ).toOrliczSpace (φ : E → ℝ))
        ((memOrlicz_testFunction (μ := μ.restrict Ω) hΦ.out ψ).toOrliczSpace (ψ : E → ℝ)),
      OrliczSpace.coeFn_toOrliczSpace (memOrlicz_testFunction (μ := μ.restrict Ω) hΦ.out φ),
      OrliczSpace.coeFn_toOrliczSpace (memOrlicz_testFunction (μ := μ.restrict Ω) hΦ.out ψ)]
      with x h1 h2 h3 h4
    change _ = ((_ + _ : OrliczSpace ℝ Φ (μ.restrict Ω)) : E → ℝ) x
    rw [h1, h2, Pi.add_apply, h3, h4, FunLike.coe_add, Pi.add_apply]
  map_smul' c φ := W1Phi.ext <| OrliczSpace.ext <| by
    filter_upwards [OrliczSpace.coeFn_toOrliczSpace
        (memOrlicz_testFunction (μ := μ.restrict Ω) hΦ.out (c • φ)),
      OrliczSpace.coeFn_smul c
        ((memOrlicz_testFunction (μ := μ.restrict Ω) hΦ.out φ).toOrliczSpace (φ : E → ℝ)),
      OrliczSpace.coeFn_toOrliczSpace (memOrlicz_testFunction (μ := μ.restrict Ω) hΦ.out φ)]
      with x h1 h2 h3
    change _ = ((c • _ : OrliczSpace ℝ Φ (μ.restrict Ω)) : E → ℝ) x
    rw [h1, h2, Pi.smul_apply, h3, FunLike.coe_smul, Pi.smul_apply]

theorem W1Phi.value_ofTestFunctionₗ_ae {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    ⇑(W1Phi.ofTestFunctionₗ E Φ μ Ω φ).value =ᵐ[μ.restrict Ω] (φ : E → ℝ) :=
  OrliczSpace.coeFn_toOrliczSpace (memOrlicz_testFunction (μ := μ.restrict Ω) hΦ.out φ)

theorem W1Phi.gradient_ofTestFunctionₗ_ae {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    ⇑(W1Phi.ofTestFunctionₗ E Φ μ Ω φ).gradient =ᵐ[μ.restrict Ω] fun x ↦ ∇ (φ : E → ℝ) x :=
  OrliczSpace.coeFn_toOrliczSpace (memOrlicz_gradient_testFunction (μ := μ.restrict Ω) hΦ.out φ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem memOrlicz_const_restrict {Ω : Opens E} (hμΩ : μ (Ω : Set E) ≠ ∞) (c : ℝ) :
    MemOrlicz (toYoungFunction Φ) (fun _ : E ↦ c) (μ.restrict Ω) :=
  memOrlicz_of_bdd_support (Φ := Φ) aestronglyMeasurable_const MeasurableSet.univ
    (by simpa [Measure.restrict_apply_univ] using hμΩ) (norm_nonneg c) (fun _ ↦ le_rfl)
    (fun _ hx ↦ (hx trivial).elim)

/-- Constant function `c` as an element of `W1Phi E Φ μ Ω` on any open set `Ω` of finite measure,
with weak gradient `0`. -/
@[expose] def W1Phi.const {Ω : Opens E} (hμΩ : μ (Ω : Set E) ≠ ∞) (c : ℝ) : W1Phi E Φ μ Ω where
  value := (memOrlicz_const_restrict (μ := μ) hμΩ c).toOrliczSpace (fun _ ↦ c)
  gradient := 0
  hasWeakFDerivOn_prop := by
    have hconst : TauCeti.HasWeakFDerivOn μ Ω (fun _ : E ↦ c) 0 :=
      TauCeti.hasWeakFDerivOn_iff.2 fun _ ↦ TauCeti.hasWeakLineDerivOn_const c
    refine (hconst.congr_ae (OrliczSpace.coeFn_toOrliczSpace
      (memOrlicz_const_restrict (μ := μ) hμΩ c)).symm).congr_ae_deriv ?_
    filter_upwards [OrliczSpace.coeFn_zero (E := E) (Φ := Φ) (μ := μ.restrict Ω)] with x hx
    rw [hx, Pi.zero_apply, Pi.zero_apply, map_zero]

theorem W1Phi.value_const_ae {Ω : Opens E} (hμΩ : μ (Ω : Set E) ≠ ∞) (c : ℝ) :
    ⇑(W1Phi.const (Φ := Φ) (μ := μ) hμΩ c).value =ᵐ[μ.restrict Ω] fun _ ↦ c :=
  OrliczSpace.coeFn_toOrliczSpace (memOrlicz_const_restrict (μ := μ) hμΩ c)

@[simp, grind =] theorem W1Phi.gradient_const {Ω : Opens E} (hμΩ : μ (Ω : Set E) ≠ ∞) (c : ℝ) :
    (W1Phi.const (Φ := Φ) (μ := μ) hμΩ c).gradient = 0 := rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem memOrlicz_restrict_mono {F : Type*} [NormedAddCommGroup F] {Ω Ω' : Opens E}
    (h : Ω' ≤ Ω) (f : OrliczSpace F Φ (μ.restrict Ω)) :
    MemOrlicz (toYoungFunction Φ) (f : E → F) (μ.restrict Ω') := by
  have hle : μ.restrict (Ω' : Set E) ≤ μ.restrict (Ω : Set E) :=
    Measure.restrict_mono (SetLike.coe_subset_coe.2 h) le_rfl
  refine memOrlicz_iff.2 ⟨(OrliczSpace.aestronglyMeasurable f).mono_measure hle, ?_⟩
  have hnorm : eLuxemburgNorm (toYoungFunction Φ) f (μ.restrict Ω') ≤
      eLuxemburgNorm (toYoungFunction Φ) f (μ.restrict Ω) := by
    rw [eLuxemburgNorm_def, eLuxemburgNorm_def]
    exact le_iInf₂ fun c hc ↦ le_iInf fun hint ↦
      iInf₂_le_of_le c hc (iInf_le _ ((lintegral_mono' hle le_rfl).trans hint))
  exact hnorm.trans_lt (OrliczSpace.eLuxemburgNorm_lt_top f)

/-- Contractive continuous linear restriction `W1Phi E Φ μ Ω →L[ℝ] W1Phi E Φ μ Ω'` for `Ω' ≤ Ω`. -/
def W1Phi.restrict {Ω Ω' : Opens E} (h : Ω' ≤ Ω) : W1Phi E Φ μ Ω →L[ℝ] W1Phi E Φ μ Ω' :=
  have hle : μ.restrict (Ω' : Set E) ≤ μ.restrict (Ω : Set E) :=
    Measure.restrict_mono (SetLike.coe_subset_coe.2 h) le_rfl
  LinearMap.mkContinuous
    { toFun := fun u ↦
        { value := (memOrlicz_restrict_mono h u.value).toOrliczSpace u.value
          gradient := (memOrlicz_restrict_mono h u.gradient).toOrliczSpace u.gradient
          hasWeakFDerivOn_prop := by
            refine ((u.hasWeakFDerivOn_prop.mono h).congr_ae
              (OrliczSpace.coeFn_toOrliczSpace _).symm).congr_ae_deriv ?_
            filter_upwards [OrliczSpace.coeFn_toOrliczSpace
              (memOrlicz_restrict_mono h u.gradient)] with x hx; rw [hx] }
      map_add' := fun u v ↦ W1Phi.ext <| OrliczSpace.ext <| by
        filter_upwards [OrliczSpace.coeFn_toOrliczSpace (memOrlicz_restrict_mono h (u + v).value),
          OrliczSpace.coeFn_add ((memOrlicz_restrict_mono h u.value).toOrliczSpace u.value)
            ((memOrlicz_restrict_mono h v.value).toOrliczSpace v.value),
          OrliczSpace.coeFn_toOrliczSpace (memOrlicz_restrict_mono h u.value),
          OrliczSpace.coeFn_toOrliczSpace (memOrlicz_restrict_mono h v.value),
          ae_mono hle (OrliczSpace.coeFn_add u.value v.value)] with x h1 h2 h3 h4 h5
        change ((memOrlicz_restrict_mono h (u + v).value).toOrliczSpace (u + v).value : E → ℝ) x =
          (((memOrlicz_restrict_mono h u.value).toOrliczSpace u.value +
            (memOrlicz_restrict_mono h v.value).toOrliczSpace v.value :
            OrliczSpace ℝ Φ (μ.restrict Ω')) : E → ℝ) x
        rw [h1, h2, Pi.add_apply, h3, h4, show (u + v).value x = (u.value + v.value) x from rfl, h5,
          Pi.add_apply]
      map_smul' := fun c u ↦ W1Phi.ext <| OrliczSpace.ext <| by
        filter_upwards [OrliczSpace.coeFn_toOrliczSpace (memOrlicz_restrict_mono h (c • u).value),
          OrliczSpace.coeFn_smul c ((memOrlicz_restrict_mono h u.value).toOrliczSpace u.value),
          OrliczSpace.coeFn_toOrliczSpace (memOrlicz_restrict_mono h u.value),
          ae_mono hle (OrliczSpace.coeFn_smul c u.value)] with x h1 h2 h3 h4
        change ((memOrlicz_restrict_mono h (c • u).value).toOrliczSpace (c • u).value : E → ℝ) x =
          ((c • (memOrlicz_restrict_mono h u.value).toOrliczSpace u.value :
            OrliczSpace ℝ Φ (μ.restrict Ω')) : E → ℝ) x
        rw [h1, h2, Pi.smul_apply, h3, show (c • u).value x = (c • u.value) x from rfl, h4,
          Pi.smul_apply] }
    1 fun u ↦ by
      rw [one_mul]
      change ‖(memOrlicz_restrict_mono h u.value).toOrliczSpace u.value‖ +
          ‖(memOrlicz_restrict_mono h u.gradient).toOrliczSpace u.gradient‖ ≤
        ‖u.value‖ + ‖u.gradient‖
      rw [OrliczSpace.norm_toOrliczSpace, OrliczSpace.norm_toOrliczSpace,
        OrliczSpace.norm_def, OrliczSpace.norm_def, luxemburgNorm_def, luxemburgNorm_def,
        luxemburgNorm_def, luxemburgNorm_def]
      have hmono_v : (eLuxemburgNorm (toYoungFunction Φ) u.value (μ.restrict Ω')).toReal ≤
          (eLuxemburgNorm (toYoungFunction Φ) u.value (μ.restrict Ω)).toReal :=
        ENNReal.toReal_mono (OrliczSpace.eLuxemburgNorm_ne_top u.value) <| by
          rw [eLuxemburgNorm_def, eLuxemburgNorm_def]
          exact le_iInf₂ fun c hc ↦ le_iInf fun hint ↦
            iInf₂_le_of_le c hc (iInf_le _ ((lintegral_mono' hle le_rfl).trans hint))
      have hmono_g : (eLuxemburgNorm (toYoungFunction Φ) u.gradient (μ.restrict Ω')).toReal ≤
          (eLuxemburgNorm (toYoungFunction Φ) u.gradient (μ.restrict Ω)).toReal :=
        ENNReal.toReal_mono (OrliczSpace.eLuxemburgNorm_ne_top u.gradient) <| by
          rw [eLuxemburgNorm_def, eLuxemburgNorm_def]
          exact le_iInf₂ fun c hc ↦ le_iInf fun hint ↦
            iInf₂_le_of_le c hc (iInf_le _ ((lintegral_mono' hle le_rfl).trans hint))
      exact add_le_add hmono_v hmono_g

omit [μ.IsAddHaarMeasure] in
theorem W1Phi.value_restrict_ae {Ω Ω' : Opens E} (h : Ω' ≤ Ω) (u : W1Phi E Φ μ Ω) :
    ⇑(W1Phi.restrict h u).value =ᵐ[μ.restrict Ω'] u.value :=
  OrliczSpace.coeFn_toOrliczSpace (memOrlicz_restrict_mono h u.value)

omit [μ.IsAddHaarMeasure] in
theorem W1Phi.gradient_restrict_ae {Ω Ω' : Opens E} (h : Ω' ≤ Ω) (u : W1Phi E Φ μ Ω) :
    ⇑(W1Phi.restrict h u).gradient =ᵐ[μ.restrict Ω'] u.gradient :=
  OrliczSpace.coeFn_toOrliczSpace (memOrlicz_restrict_mono h u.gradient)

/-- Construct an element of `W1Phi E Φ μ Ω` from a `C¹` function `f` on `Ω` whose value and
classical gradient `∇ f` both belong to `MemOrlicz` on `μ.restrict Ω`. -/
def W1Phi.ofContDiffOn {Ω : Opens E} {f : E → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    (hf_mem : MemOrlicz (toYoungFunction Φ) f (μ.restrict Ω))
    (hg_mem : MemOrlicz (toYoungFunction Φ) (∇ f) (μ.restrict Ω)) :
    W1Phi E Φ μ Ω where
  value := hf_mem.toOrliczSpace f
  gradient := hg_mem.toOrliczSpace (∇ f)
  hasWeakFDerivOn_prop := by
    refine ((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hf).congr_ae
      (OrliczSpace.coeFn_toOrliczSpace hf_mem).symm).congr_ae_deriv ?_
    filter_upwards [OrliczSpace.coeFn_toOrliczSpace hg_mem] with x hx; rw [hx]

theorem W1Phi.value_ofContDiffOn_ae {Ω : Opens E} {f : E → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    (hf_mem : MemOrlicz (toYoungFunction Φ) f (μ.restrict Ω))
    (hg_mem : MemOrlicz (toYoungFunction Φ) (∇ f) (μ.restrict Ω)) :
    ⇑(W1Phi.ofContDiffOn hf hf_mem hg_mem).value =ᵐ[μ.restrict Ω] f :=
  OrliczSpace.coeFn_toOrliczSpace hf_mem

theorem W1Phi.gradient_ofContDiffOn_ae {Ω : Opens E} {f : E → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    (hf_mem : MemOrlicz (toYoungFunction Φ) f (μ.restrict Ω))
    (hg_mem : MemOrlicz (toYoungFunction Φ) (∇ f) (μ.restrict Ω)) :
    ⇑(W1Phi.ofContDiffOn hf hf_mem hg_mem).gradient =ᵐ[μ.restrict Ω] ∇ f :=
  OrliczSpace.coeFn_toOrliczSpace hg_mem

variable (E Φ μ) in
/-- **The homogeneous-Dirichlet Orlicz–Sobolev closed submodule `W^{1,\Phi}_0(\Omega)`** inside
`W1Phi E Φ μ Ω`, defined as the norm closure of
`LinearMap.range (W1Phi.ofTestFunctionₗ E Φ μ Ω)`. -/
def w1Phi0Submodule (Ω : Opens E) : ClosedSubmodule ℝ (W1Phi E Φ μ Ω) :=
  (LinearMap.range (W1Phi.ofTestFunctionₗ E Φ μ Ω)).closure

variable (E Φ μ) in
/-- **The homogeneous-Dirichlet Orlicz–Sobolev Banach space `W^{1,\Phi}_0(\Omega)`**. -/
abbrev W1Phi0 (Ω : Opens E) := (w1Phi0Submodule E Φ μ Ω).toSubmodule

instance W1Phi0.instCompleteSpace {Ω : Opens E} : CompleteSpace (W1Phi0 E Φ μ Ω) :=
  (w1Phi0Submodule E Φ μ Ω).isClosed.completeSpace_coe

theorem W1Phi.ofTestFunctionₗ_mem_w1Phi0Submodule {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    W1Phi.ofTestFunctionₗ E Φ μ Ω φ ∈ w1Phi0Submodule E Φ μ Ω :=
  Submodule.mem_closure_iff.2 (Submodule.le_topologicalClosure _ ⟨φ, rfl⟩)

theorem w1Phi0Submodule_subset_of_isClosed {Ω : Opens E} {s : Set (W1Phi E Φ μ Ω)}
    (hs : IsClosed s) (h : ∀ φ : 𝓓(Ω, ℝ), W1Phi.ofTestFunctionₗ E Φ μ Ω φ ∈ s) :
    (w1Phi0Submodule E Φ μ Ω : Set (W1Phi E Φ μ Ω)) ⊆ s := by
  rw [w1Phi0Submodule, Submodule.coe_closure, LinearMap.coe_range]
  exact closure_minimal (by rintro _ ⟨φ, rfl⟩; exact h φ) hs

end W1PhiConstructors

/-! ### 4. Embedding into `W^{1,1}` and Sharp Orlicz–Poincaré Modular Inequality -/

section EmbeddingAndPoincare

section ToW1pOne
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem W1Phi.memLp_one_restrict_self {F : Type*} [NormedAddCommGroup F] {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (f : OrliczSpace F Φ (μ.restrict Ω)) :
    MemLp f 1 (μ.restrict (Ω : Set E)) := by
  have hμΩ : (μ.restrict (Ω : Set E)) (Ω : Set E) ≠ ∞ := by
    rw [Measure.restrict_apply Ω.isOpen.measurableSet, inter_self]; exact hΩ.measure_lt_top.ne
  have h1 := OrliczSpace.integrableOn_of_measure_ne_top f Ω.isOpen.measurableSet hμΩ
  rwa [IntegrableOn, Measure.restrict_restrict_of_subset le_rfl, ← memLp_one_iff_integrable] at h1

/-- Continuous linear embedding of `OrliczSpace F Φ (μ.restrict Ω)` into `L¹(Ω; μ)` on a bounded
open set `Ω`. -/
def W1Phi.restrictToL1Self {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) :
    OrliczSpace F Φ (μ.restrict Ω) →L[ℝ] Lp F 1 (μ.restrict Ω) :=
  have hμΩ : (μ.restrict (Ω : Set E)) (Ω : Set E) ≠ ∞ := by
    rw [Measure.restrict_apply Ω.isOpen.measurableSet, inter_self]; exact hΩ.measure_lt_top.ne
  let C := 2 * ‖OrliczSpace.indicatorConst (Φ := nComplement Φ) (μ := μ.restrict Ω)
    Ω.isOpen.measurableSet hμΩ (1 : ℝ)‖
  LinearMap.mkContinuous
    { toFun := fun f ↦ (W1Phi.memLp_one_restrict_self hΩ f).toLp f
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(W1Phi.memLp_one_restrict_self hΩ (f + g)).coeFn_toLp,
          Lp.coeFn_add ((W1Phi.memLp_one_restrict_self hΩ f).toLp f)
            ((W1Phi.memLp_one_restrict_self hΩ g).toLp g),
          (W1Phi.memLp_one_restrict_self hΩ f).coeFn_toLp,
          (W1Phi.memLp_one_restrict_self hΩ g).coeFn_toLp, OrliczSpace.coeFn_add f g]
          with x h1 h2 h3 h4 h5
        change ((W1Phi.memLp_one_restrict_self hΩ (f + g)).toLp (f + g) : E → F) x =
          (((W1Phi.memLp_one_restrict_self hΩ f).toLp f +
            (W1Phi.memLp_one_restrict_self hΩ g).toLp g : Lp F 1 (μ.restrict Ω)) : E → F) x
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(W1Phi.memLp_one_restrict_self hΩ (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((W1Phi.memLp_one_restrict_self hΩ f).toLp f),
          (W1Phi.memLp_one_restrict_self hΩ f).coeFn_toLp, OrliczSpace.coeFn_smul c f]
          with x h1 h2 h3 h4
        change ((W1Phi.memLp_one_restrict_self hΩ (c • f)).toLp (c • f) : E → F) x =
          ((c • (W1Phi.memLp_one_restrict_self hΩ f).toLp f : Lp F 1 (μ.restrict Ω)) : E → F) x
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    C fun f ↦ by
      change ‖(W1Phi.memLp_one_restrict_self hΩ f).toLp f‖ ≤ C * ‖f‖
      rw [L1.norm_eq_integral_norm]
      have hrr : (μ.restrict (Ω : Set E)).restrict (Ω : Set E) = μ.restrict (Ω : Set E) :=
        Measure.restrict_restrict_of_subset le_rfl
      have h_eq : ∫ x, ‖(W1Phi.memLp_one_restrict_self hΩ f).toLp f x‖ ∂μ.restrict Ω =
          ∫ x, ‖f x‖ ∂μ.restrict Ω :=
        integral_congr_ae ((W1Phi.memLp_one_restrict_self hΩ f).coeFn_toLp.mono fun _ hx ↦
          congrArg norm hx)
      have h_eq2 : ∫ x, ‖f x‖ ∂μ.restrict Ω = ∫ x in (Ω : Set E), ‖f x‖ ∂μ.restrict Ω :=
        congrArg (fun ν ↦ ∫ x, ‖f x‖ ∂ν) hrr.symm
      rw [h_eq, h_eq2]; exact OrliczSpace.setIntegral_norm_le f Ω.isOpen.measurableSet hμΩ

/-- Continuous linear embedding `W1Phi E Φ μ Ω →L[ℝ] TauCeti.W1p μ Ω 1` on any bounded open set
`Ω` (so `μ Ω < ∞`). -/
def W1Phi.toW1pOneCLM {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) :
    W1Phi E Φ μ Ω →L[ℝ] TauCeti.W1p μ Ω 1 :=
  let M₁ := (W1Phi.restrictToL1Self (F := ℝ) hΩ).comp W1Phi.valueL
  let M₂ := (W1Phi.restrictToL1Self (F := E) hΩ).comp W1Phi.gradientL
  LinearMap.mkContinuous
    { toFun := fun u ↦ TauCeti.W1p.mk (M₁ u) (M₂ u) <| by
        dsimp only [M₁, M₂, ContinuousLinearMap.comp_apply, W1Phi.valueL_apply,
          W1Phi.gradientL_apply, W1Phi.restrictToL1Self, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk]
        refine (u.hasWeakFDerivOn_prop.congr_ae
          (W1Phi.memLp_one_restrict_self hΩ u.value).coeFn_toLp.symm).congr_ae_deriv ?_
        filter_upwards [(W1Phi.memLp_one_restrict_self hΩ u.gradient).coeFn_toLp] with x hx
        rw [hx]
      map_add' := fun u v ↦ TauCeti.W1p.ext
        (by rw [TauCeti.W1p.value_mk, map_add, ← TauCeti.W1p.valueL_apply, map_add,
            TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, TauCeti.W1p.value_mk,
            TauCeti.W1p.value_mk])
        (by rw [TauCeti.W1p.gradient_mk, map_add, ← TauCeti.W1p.gradientL_apply, map_add,
            TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradient_mk,
            TauCeti.W1p.gradient_mk])
      map_smul' := fun c u ↦ TauCeti.W1p.ext
        (by rw [TauCeti.W1p.value_mk, map_smul, ← TauCeti.W1p.valueL_apply, map_smul,
            TauCeti.W1p.valueL_apply, TauCeti.W1p.value_mk]; rfl)
        (by rw [TauCeti.W1p.gradient_mk, map_smul, ← TauCeti.W1p.gradientL_apply, map_smul,
            TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradient_mk]; rfl) }
    (‖M₁‖ + ‖M₂‖) fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (TauCeti.W1p.norm_le_norm_value_add_norm_gradient _).trans ?_
      rw [TauCeti.W1p.value_mk, TauCeti.W1p.gradient_mk, add_mul]
      exact add_le_add (M₁.le_opNorm u) (M₂.le_opNorm u)

theorem W1Phi.value_toW1pOneCLM_ae {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (u : W1Phi E Φ μ Ω) :
    ⇑(TauCeti.W1p.value (W1Phi.toW1pOneCLM hΩ u)) =ᵐ[μ.restrict Ω] u.value := by
  have h1 : TauCeti.W1p.value (W1Phi.toW1pOneCLM hΩ u) =
      (W1Phi.restrictToL1Self (F := ℝ) hΩ) u.value := by
    rw [W1Phi.toW1pOneCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      TauCeti.W1p.value_mk]; rfl
  rw [h1, W1Phi.restrictToL1Self, LinearMap.mkContinuous_apply]
  exact (W1Phi.memLp_one_restrict_self hΩ u.value).coeFn_toLp

theorem W1Phi.gradient_toW1pOneCLM_ae {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (u : W1Phi E Φ μ Ω) :
    ⇑(TauCeti.W1p.gradient (W1Phi.toW1pOneCLM hΩ u)) =ᵐ[μ.restrict Ω] u.gradient := by
  have h1 : TauCeti.W1p.gradient (W1Phi.toW1pOneCLM hΩ u) =
      (W1Phi.restrictToL1Self (F := E) hΩ) u.gradient := by
    rw [W1Phi.toW1pOneCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      TauCeti.W1p.gradient_mk]; rfl
  rw [h1, W1Phi.restrictToL1Self, LinearMap.mkContinuous_apply]
  exact (W1Phi.memLp_one_restrict_self hΩ u.gradient).coeFn_toLp

/-- `W1Phi.toW1pOneCLM hΩ` maps `w1Phi0Submodule E Φ μ Ω` into `TauCeti.w1p0Submodule μ Ω 1`. -/
theorem W1Phi.toW1pOneCLM_mem_w1p0Submodule {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    {u : W1Phi E Φ μ Ω} (hu : u ∈ w1Phi0Submodule E Φ μ Ω) :
    W1Phi.toW1pOneCLM hΩ u ∈ TauCeti.w1p0Submodule μ Ω 1 := by
  refine w1Phi0Submodule_subset_of_isClosed
    ((TauCeti.w1p0Submodule μ Ω 1).isClosed.preimage (W1Phi.toW1pOneCLM hΩ).continuous) ?_ hu
  intro φ
  have heq : W1Phi.toW1pOneCLM hΩ (W1Phi.ofTestFunctionₗ E Φ μ Ω φ) =
      TauCeti.W1p.ofTestFunctionₗ μ Ω 1 φ :=
    TauCeti.W1p.ext_value <| Lp.ext <| (W1Phi.value_toW1pOneCLM_ae hΩ _).trans
      ((W1Phi.value_ofTestFunctionₗ_ae φ).trans (TauCeti.W1p.value_ofTestFunctionₗ_ae φ).symm)
  rw [Set.mem_preimage, SetLike.mem_coe, heq]
  exact TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ

end ToW1pOne

section SharpPoincare

private lemma memOrlicz_norm_coe_poincare {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {ν : Measure α}
    (f : OrliczSpace F Φ ν) :
    MemOrlicz (toYoungFunction Φ) (fun x ↦ ‖f x‖) ν :=
  memOrlicz_iff.2 ⟨(OrliczSpace.aestronglyMeasurable f).norm, by
    rw [eLuxemburgNorm_congr_nnnorm_ae (g := f) (Eventually.of_forall fun _ ↦ by simp)]
    exact OrliczSpace.eLuxemburgNorm_lt_top f⟩

private theorem integral_phi_div_le_integral_deriv_Icc {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {a b d : ℝ} (hd : 0 < d) (hab : a < b) (hbad : b - a ≤ d)
    (hsupp : Function.support g ⊆ Icc a b) :
    ∫ t, Φ (|g t| / d) ≤ ∫ t, Φ |deriv g t| := by
  have hga : g a = 0 := by
    refine tendsto_nhds_unique (f := g) (l := 𝓝[<] a)
      hg.continuous.continuousAt.continuousWithinAt.tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    by_contra h; exact absurd (hsupp (Function.mem_support.2 fun h' ↦ h h'.symm)).1 (not_le.2 ht)
  have hba : 0 < b - a := sub_pos.2 hab
  have hg'_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hint_g' : IntegrableOn (fun s ↦ |deriv g s|) (Icc a b) volume :=
    hg'_cont.abs.integrableOn_Icc
  have hint_Φg' : IntegrableOn (fun s ↦ Φ |deriv g s|) (Icc a b) volume :=
    (hΦ.continuous.comp hg'_cont.abs).integrableOn_Icc
  have hpt : ∀ t ∈ Icc a b, Φ (|g t| / d) ≤ (b - a)⁻¹ * ∫ s in Icc a b, Φ |deriv g s| := by
    intro t ht
    have hftc : g t = ∫ s in a..t, deriv g s := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (hg.differentiable one_ne_zero x).hasDerivAt) (hg'_cont.intervalIntegrable a t)
      linarith [hga]
    have hle_int : |g t| ≤ ∫ s in Icc a b, |deriv g s| := by
      rw [hftc, intervalIntegral.integral_of_le ht.1]
      calc |∫ s in Ioc a t, deriv g s|
          = ‖∫ s in Ioc a t, deriv g s‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in Ioc a t, ‖deriv g s‖ := norm_integral_le_integral_norm _
        _ = ∫ s in Ioc a t, |deriv g s| := by simp_rw [Real.norm_eq_abs]
        _ ≤ ∫ s in Icc a b, |deriv g s| := setIntegral_mono_set hint_g'
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
    have hle_avg : |g t| / d ≤ ⨍ s in Icc a b, |deriv g s| ∂volume := by
      rw [setAverage_eq, Real.volume_real_Icc_of_le hab.le, smul_eq_mul, ← div_eq_inv_mul]
      exact (div_le_div_of_nonneg_right hle_int hd.le).trans
        (div_le_div_of_nonneg_left (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
          hba hbad)
    have hjensen := hΦ.convexOn.map_set_average_le hΦ.continuous.continuousOn isClosed_univ
      (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.2 hba).ne')
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (Eventually.of_forall fun _ ↦ trivial) hint_g' hint_Φg'
    have hmono := hΦ.strictMonoOn_Ici.monotoneOn (div_nonneg (abs_nonneg _) hd.le)
      (by rw [setAverage_eq, Real.volume_real_Icc_of_le hab.le, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.2 hba.le)
            (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)) hle_avg
    refine (hmono.trans hjensen).trans_eq ?_
    rw [setAverage_eq, Real.volume_real_Icc_of_le hab.le, smul_eq_mul]
  have hΦg'_int : Integrable (fun t ↦ Φ |deriv g t|) volume :=
    (hΦ.continuous.comp hg'_cont.abs).integrable_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_Icc fun t ht ↦ by
        have hd0 : deriv g t = 0 := Function.notMem_support.1 fun h ↦
          ht (closure_minimal hsupp isClosed_Icc (support_deriv_subset h))
        simp [hd0, hΦ.map_zero])
  calc ∫ t, Φ (|g t| / d)
      = ∫ t in Icc a b, Φ (|g t| / d) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
          have hg0 : g t = 0 := by_contra fun h ↦ ht (hsupp (Function.mem_support.2 h))
          simp [hg0, hΦ.map_zero]).symm
    _ ≤ ∫ _ in Icc a b, (b - a)⁻¹ * ∫ s in Icc a b, Φ |deriv g s| :=
        setIntegral_mono_on ((hΦ.continuous.comp (hg.continuous.abs.div_const d)).integrableOn_Icc)
          (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
          measurableSet_Icc hpt
    _ = ∫ s in Icc a b, Φ |deriv g s| := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hba.ne', one_mul]
    _ ≤ ∫ t, Φ |deriv g t| :=
        setIntegral_le_integral hΦg'_int (Eventually.of_forall fun _ ↦ hΦ.nonneg _)

private theorem integral_div_diam_le_integral_gradient_testFunction {n : ℕ} [NeZero n]
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        Φ (|(φ : EuclideanSpace ℝ (Fin n) → ℝ) x| /
          Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∂volume ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        Φ ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ∂volume := by
  rcases (Ω : Set (EuclideanSpace ℝ (Fin n))).eq_empty_or_nonempty with hΩ_empty | ⟨x₀, hx₀⟩
  · simp [hΩ_empty]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  subst hm
  set d := Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))
  let i0 : Fin (m + 1) := 0
  have hsingle_norm : ‖EuclideanSpace.single i0 (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hd_pos : 0 < d := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
    let y : EuclideanSpace ℝ (Fin (m + 1)) := x₀ + (r / 2) • EuclideanSpace.single i0 (1 : ℝ)
    have hy : y ∈ (Ω : Set _) := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hr).le, hsingle_norm, mul_one]; exact half_lt_self hr
    have hdist : 0 < dist y x₀ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hr).le,
        hsingle_norm, mul_one]; exact half_pos hr
    exact hdist.trans_le (Metric.dist_le_diam_of_mem hΩ hy hx₀)
  let chart : ℝ × (Fin m → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun z ↦ WithLp.toLp 2 (i0.insertNth z.1 z.2)
  have hmp : MeasurePreserving chart (volume.prod volume) volume := by
    have h1 : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i0).symm
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))
        (volume : Measure (Fin (m + 1) → ℝ)) := by
      simpa [volume_pi] using
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) i0).symm
    have heq : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i0).symm =
        fun z : ℝ × (Fin m → ℝ) ↦ i0.insertNth z.1 z.2 := rfl
    exact (PiLp.volume_preserving_toLp (Fin (m + 1))).comp (heq ▸ h1)
  have hchart_me : MeasurableEmbedding chart :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).measurableEmbedding.comp
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i0).symm.measurableEmbedding
  have hchart_line : ∀ (y : Fin m → ℝ) (t : ℝ),
      chart (t, y) = WithLp.toLp 2 (i0.insertNth (0 : ℝ) y) +
        t • EuclideanSpace.single i0 (1 : ℝ) := fun y t ↦ by
    have hpi : i0.insertNth t y = i0.insertNth (0 : ℝ) y + t • Pi.single i0 (1 : ℝ) := by
      funext j; refine Fin.succAboveCases i0 ?_ ?_ j <;> simp
    simp [chart, hpi]
  let S_coord : Set ℝ := (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x i0) '' (Ω : Set _)
  let a : ℝ := sInf S_coord; let b : ℝ := sSup S_coord
  have himg_ne : S_coord.Nonempty := ⟨x₀ i0, x₀, hx₀, rfl⟩
  have hcoord_le : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ∀ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))), |x i0 - y i0| ≤ d := fun x hx y hy ↦ by
    have h1 := PiLp.dist_apply_le x y i0
    rw [Real.dist_eq] at h1; exact h1.trans (Metric.dist_le_diam_of_mem hΩ hx hy)
  have hmem_Icc : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))), x i0 ∈ Icc a b := fun x hx ↦
    ⟨csInf_le ⟨x₀ i0 - d, by rintro _ ⟨z, hz, rfl⟩; linarith [(abs_le.1 (hcoord_le z hz x₀ hx₀)).1]⟩
        ⟨x, hx, rfl⟩,
      le_csSup ⟨x₀ i0 + d, by
          rintro _ ⟨z, hz, rfl⟩; linarith [(abs_le.1 (hcoord_le z hz x₀ hx₀)).2]⟩
        ⟨x, hx, rfl⟩⟩
  have hab_lt : a < b := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
    let x₁ : EuclideanSpace ℝ (Fin (m + 1)) := x₀ + (r / 2) • EuclideanSpace.single i0 (1 : ℝ)
    have hx₁ : x₁ ∈ (Ω : Set _) := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hr).le, hsingle_norm, mul_one]; exact half_lt_self hr
    have h1 := (hmem_Icc x₀ hx₀).1; have h2 := (hmem_Icc x₁ hx₁).2
    have hx₁_val : x₁ i0 = x₀ i0 + r / 2 := by simp [x₁]
    linarith [half_pos hr]
  have hbad : b - a ≤ d := by
    have hsub : b ≤ a + d := csSup_le himg_ne <| by
      rintro _ ⟨x, hx, rfl⟩
      have hle_a : x i0 - d ≤ a := le_csInf himg_ne <| by
        rintro _ ⟨y, hy, rfl⟩; linarith [(abs_le.1 (hcoord_le x hx y hy)).2]
      linarith
    linarith
  have hΦφ_int : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      Φ (|(φ : _ → ℝ) x| / d)) volume :=
    (hΦ.continuous.comp (φ.continuous.abs.div_const d)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro φ.hasCompactSupport.isCompact fun x hx ↦ by
        change Φ (|(φ : _ → ℝ) x| / d) = 0
        rw [image_eq_zero_of_notMem_tsupport hx, abs_zero, zero_div, hΦ.map_zero])
  have hΦg_int : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      Φ ‖∇ (φ : _ → ℝ) x‖) volume :=
    (hΦ.continuous.comp (ContDiff.continuous_gradient φ.contDiff (by simp)).norm)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.intro φ.hasCompactSupport.isCompact
        fun x hx ↦ by
          have hfd : fderiv ℝ (φ : _ → ℝ) x = 0 :=
            Function.notMem_support.1 fun h ↦ hx (support_fderiv_subset ℝ h)
          simp [_root_.gradient, hfd, hΦ.map_zero])
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), abs_zero, zero_div,
          hΦ.map_zero],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hfd : fderiv ℝ (φ : _ → ℝ) x = 0 :=
          Function.notMem_support.1 fun h ↦ hx (φ.tsupport_subset (support_fderiv_subset ℝ h))
        simp [_root_.gradient, hfd, hΦ.map_zero],
      ← hmp.integral_comp hchart_me (fun x ↦ Φ (|(φ : _ → ℝ) x| / d)),
      ← hmp.integral_comp hchart_me (fun x ↦ Φ ‖∇ (φ : _ → ℝ) x‖)]
  have h1_int := hmp.integrable_comp_of_integrable hΦφ_int
  have h2_int := hmp.integrable_comp_of_integrable hΦg_int
  change ∫ x, ((fun z ↦ Φ (|(φ : _ → ℝ) z| / d)) ∘ chart) x ∂(volume.prod volume) ≤
      ∫ x, ((fun z ↦ Φ ‖∇ (φ : _ → ℝ) z‖) ∘ chart) x ∂(volume.prod volume)
  rw [integral_prod_symm _ h1_int, integral_prod_symm _ h2_int]
  refine integral_mono h1_int.integral_prod_right h2_int.integral_prod_right fun y ↦ ?_
  let g : ℝ → ℝ := fun t ↦ (φ : _ → ℝ) (chart (t, y))
  have hg_cd : ContDiff ℝ 1 g := (φ.contDiff.of_le (by simp)).comp <| by
    simp_rw [hchart_line]; exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hderiv_le : ∀ t : ℝ, |deriv g t| ≤ ‖∇ (φ : _ → ℝ) (chart (t, y))‖ := fun t ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ chart (s, y)) (EuclideanSpace.single i0 (1 : ℝ)) t := by
      simp_rw [hchart_line]
      simpa using (hasDerivAt_id t |>.smul_const (EuclideanSpace.single i0 (1 : ℝ))).const_add
        (WithLp.toLp 2 (i0.insertNth (0 : ℝ) y))
    have hdg :=
      ((φ.contDiff.differentiable (by simp)) (chart (t, y))).hasFDerivAt.comp_hasDerivAt t hl
    change |deriv ((φ : _ → ℝ) ∘ fun s ↦ chart (s, y)) t| ≤ _
    rw [hdg.deriv, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ (φ : _ → ℝ) (chart (t, y)) (EuclideanSpace.single i0 1)‖
        ≤ ‖fderiv ℝ (φ : _ → ℝ) (chart (t, y))‖ * ‖EuclideanSpace.single i0 (1 : ℝ)‖ :=
          (fderiv ℝ (φ : _ → ℝ) (chart (t, y))).le_opNorm _
      _ = ‖∇ (φ : _ → ℝ) (chart (t, y))‖ := by
          rw [_root_.gradient, LinearIsometryEquiv.norm_map, hsingle_norm, mul_one]
  have hsupp_g : Function.support g ⊆ Icc a b := fun t ht ↦ by
    simpa [chart] using hmem_Icc (chart (t, y)) (φ.tsupport_subset (subset_tsupport _ ht))
  refine (integral_phi_div_le_integral_deriv_Icc hΦ hg_cd hd_pos hab_lt hbad hsupp_g).trans
    (integral_mono ?_ ?_ fun t ↦
      hΦ.strictMonoOn_Ici.monotoneOn (abs_nonneg _) (norm_nonneg _) (hderiv_le t))
  · exact (hΦ.continuous.comp (hg_cd.continuous_deriv le_rfl).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_Icc fun t ht ↦ by
        have hd0 : deriv g t = 0 := Function.notMem_support.1 fun h ↦
          ht (closure_minimal hsupp_g isClosed_Icc (support_deriv_subset h))
        simp [hd0, hΦ.map_zero])
  · have hline_cont : Continuous fun t : ℝ ↦ chart (t, y) := by simp_rw [hchart_line]; fun_prop
    exact (hΦ.continuous.comp
      ((ContDiff.continuous_gradient φ.contDiff (by simp)).comp hline_cont).norm)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc fun t ht ↦ by
        have hnotΩ : chart (t, y) ∉ (Ω : Set _) := fun hmem ↦
          ht (by simpa [chart] using hmem_Icc (chart (t, y)) hmem)
        have hfd : fderiv ℝ (φ : _ → ℝ) (chart (t, y)) = 0 :=
          Function.notMem_support.1 fun h ↦ hnotΩ (φ.tsupport_subset (support_fderiv_subset ℝ h))
        simp [_root_.gradient, hfd, hΦ.map_zero])

private theorem continuous_integral_phi_norm {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {ν : Measure α}
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ)) :
    Continuous fun f : OrliczSpace F Φ ν ↦ ∫ x, Φ ‖f x‖ ∂ν := by
  rw [continuous_iff_seqContinuous]; intro a f ha
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hnorm_zero := tendsto_iff_norm_sub_tendsto_zero.1 (ha.comp hns)
  choose N hN using fun k : ℕ ↦
    eventually_atTop.1
      (hnorm_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (1 / 2) ^ (k + 2))))
  let ψ : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  let d : ℕ → OrliczSpace ℝ Φ ν := fun k ↦
    (memOrlicz_norm_coe_poincare (a (ns (ψ k)) - f)).toOrliczSpace
      (fun x ↦ ‖(a (ns (ψ k)) - f) x‖)
  have hd_norm : ∀ k, ‖d k‖ ≤ (1 / 2 : ℝ) ^ (k + 2) := fun k ↦ by
    rw [OrliczSpace.norm_toOrliczSpace, luxemburgNorm_def,
      eLuxemburgNorm_congr_nnnorm_ae (g := (a (ns (ψ k)) - f : OrliczSpace F Φ ν))
        (Eventually.of_forall fun _ ↦ by simp),
      ← luxemburgNorm_def, ← OrliczSpace.norm_def]
    cases k with
    | zero => exact (hN 0 (N 0) le_rfl).le
    | succ k => exact (hN (k + 1) _ (le_max_right _ _)).le
  have hpart : ∀ K : ℕ,
      ∫⁻ x, toYoungFunction Φ (∑ k ∈ Finset.range K, ‖a (ns (ψ k)) x - f x‖₊) ∂ν ≤ 1 := fun K ↦ by
    let SK : OrliczSpace ℝ Φ ν := ∑ k ∈ Finset.range K, d k
    have hSK_norm : ‖SK‖ ≤ 1 := by
      calc ‖SK‖ ≤ ∑ k ∈ Finset.range K, ‖d k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 2) := Finset.sum_le_sum fun k _ ↦ hd_norm k
        _ = (1 / 4 : ℝ) * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
        _ ≤ (1 / 4 : ℝ) * 2 := mul_le_mul_of_nonneg_left
            (by simpa [one_div] using sum_geometric_two_le K) (by norm_num)
        _ ≤ 1 := by norm_num
    have hSK_le : ∫⁻ x, toYoungFunction Φ ‖SK x‖₊ ∂ν ≤ 1 := by
      rw [← orliczModular_def, ← eLuxemburgNorm_le_one_iff hΦ.out.isYoungFunction
        (OrliczSpace.aestronglyMeasurable SK), ← OrliczSpace.enorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 hSK_norm
    refine (lintegral_congr_ae ?_).symm.trans_le hSK_le
    filter_upwards [OrliczSpace.coeFn_finsetSum (Finset.range K) d,
      ae_all_iff.2 fun k ↦ OrliczSpace.coeFn_toOrliczSpace
        (memOrlicz_norm_coe_poincare (a (ns (ψ k)) - f)),
      ae_all_iff.2 fun k ↦ OrliczSpace.coeFn_sub (a (ns (ψ k))) f] with x h1 h2 h3
    have hSKx : SK x = ∑ k ∈ Finset.range K, ‖a (ns (ψ k)) x - f x‖ := by
      change (∑ k ∈ Finset.range K, d k) x = _
      rw [h1, Finset.sum_apply, Finset.sum_congr rfl fun k _ ↦ h2 k]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show (a (ns (ψ k)) - f) x = a (ns (ψ k)) x - f x from h3 k]
    rw [hSKx, Real.nnNorm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    congr 1; ext; simp
  have hmeas_part : ∀ K : ℕ, Measurable fun x ↦
      toYoungFunction Φ (∑ k ∈ Finset.range K, ‖a (ns (ψ k)) x - f x‖₊) := fun K ↦
    hΦ.out.isYoungFunction.measurable.comp (Finset.measurable_sum _ fun k _ ↦
      (((OrliczSpace.stronglyMeasurable (a (ns (ψ k)))).sub
        (OrliczSpace.stronglyMeasurable f)).nnNorm).measurable)
  have hsup_le :
      ∫⁻ x, (⨆ K, toYoungFunction Φ (∑ k ∈ Finset.range K, ‖a (ns (ψ k)) x - f x‖₊)) ∂ν ≤ 1 := by
    rw [lintegral_iSup hmeas_part fun K₁ K₂ hK x ↦ hΦ.out.isYoungFunction.monotone
      (Finset.sum_le_sum_of_subset (Finset.range_mono hK))]
    exact iSup_le hpart
  have hae_summ : ∀ᵐ x ∂ν, Summable (fun k ↦ ‖a (ns (ψ k)) x - f x‖) := by
    filter_upwards [ae_lt_top (Measurable.iSup hmeas_part) (hsup_le.trans_lt ENNReal.one_lt_top).ne]
      with x hx
    lift (⨆ K, toYoungFunction Φ (∑ k ∈ Finset.range K, ‖a (ns (ψ k)) x - f x‖₊)) to ℝ≥0
      using hx.ne with B hB
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (ENNReal.tendsto_nhds_top_iff_nnreal.1 hΦ.out.isYoungFunction.tendsto_atTop B)
    refine summable_of_sum_range_le (c := (M : ℝ)) (fun _ ↦ norm_nonneg _) fun K ↦ ?_
    have hKle : ∑ k ∈ Finset.range K, ‖a (ns (ψ k)) x - f x‖₊ ≤ M := by
      by_contra hgt; push Not at hgt
      have h2 : toYoungFunction Φ (∑ k ∈ Finset.range K, ‖a (ns (ψ k)) x - f x‖₊) ≤ (B : ℝ≥0∞) := by
        rw [hB]
        exact le_iSup (fun K ↦ toYoungFunction Φ (∑ k ∈ Finset.range K, ‖a (ns (ψ k)) x - f x‖₊)) K
      exact ((hM _ hgt.le).trans_le h2).false
    simpa only [NNReal.coe_sum, coe_nnNorm] using NNReal.coe_le_coe.2 hKle
  let S : α → ℝ := fun x ↦ ∑' k, ‖a (ns (ψ k)) x - f x‖
  have hS_meas : AEStronglyMeasurable S ν := aestronglyMeasurable_of_tendsto_ae atTop
    (fun K ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      ((OrliczSpace.stronglyMeasurable (a (ns (ψ k)))).sub
        (OrliczSpace.stronglyMeasurable f)).norm.aestronglyMeasurable)
    (hae_summ.mono fun x hx ↦ hx.hasSum.tendsto_sum_nat)
  have hS_mem : MemOrlicz (toYoungFunction Φ) S ν := by
    refine memOrlicz_iff.2 ⟨hS_meas, (eLuxemburgNorm_le_one_iff hΦ.out.isYoungFunction
      hS_meas |>.2 ?_).trans_lt ENNReal.one_lt_top⟩
    rw [orliczModular_def]
    refine (lintegral_mono_ae (hae_summ.mono fun x hx ↦ ?_)).trans hsup_le
    let Sx : ℝ≥0 := ⟨S x, tsum_nonneg fun _ ↦ norm_nonneg _⟩
    have h1 : Tendsto (fun K ↦ ∑ k ∈ Finset.range K, ‖a (ns (ψ k)) x - f x‖₊) atTop (𝓝 Sx) := by
      rw [← NNReal.tendsto_coe]; exact hx.hasSum.tendsto_sum_nat.congr fun K ↦ by simp
    have h2 : Tendsto (fun K ↦ toYoungFunction Φ (∑ k ∈ Finset.range K, ‖a (ns (ψ k)) x - f x‖₊))
        atTop (𝓝 (toYoungFunction Φ Sx)) := by
      have hc := ((ENNReal.continuous_ofReal.comp
        (hΦ.out.continuous.comp NNReal.continuous_coe)).tendsto Sx).comp h1
      simpa [Function.comp_def, toYoungFunction_apply] using hc
    change toYoungFunction Φ ‖S x‖₊ ≤ _
    rw [show ‖S x‖₊ = Sx from NNReal.eq (Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _))]
    exact le_of_tendsto' h2 fun K ↦ le_iSup
      (fun K ↦ toYoungFunction Φ (∑ k ∈ Finset.range K, ‖a (ns (ψ k)) x - f x‖₊)) K
  let H : OrliczSpace ℝ Φ ν :=
    (memOrlicz_norm_coe_poincare f).toOrliczSpace _ + hS_mem.toOrliczSpace S
  have hH_int : Integrable (fun x ↦ Φ (H x)) ν := by
    have hmod : orliczModular (toYoungFunction Φ) H ν < ∞ :=
      ((memOrlicz_iff_orliczModular_lt_top hΦ.out.isYoungFunction hΔ2).1
        (OrliczSpace.memOrlicz H)).2
    rw [orliczModular_def] at hmod
    refine (lintegral_ofReal_ne_top_iff_integrable
      (hΦ.out.continuous.comp_aestronglyMeasurable (OrliczSpace.aestronglyMeasurable H))
      (Eventually.of_forall fun _ ↦ hΦ.out.nonneg _)).1 ?_
    have hnn : ∀ᵐ x ∂ν, 0 ≤ H x := by
      filter_upwards [OrliczSpace.coeFn_add ((memOrlicz_norm_coe_poincare f).toOrliczSpace _)
          (hS_mem.toOrliczSpace S),
        OrliczSpace.coeFn_toOrliczSpace (memOrlicz_norm_coe_poincare f),
        OrliczSpace.coeFn_toOrliczSpace hS_mem] with x hH hf0 hS
      rw [hH, Pi.add_apply, hf0, hS]
      exact add_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)
    refine (lintegral_congr_ae (hnn.mono fun x hx ↦ ?_)).trans_ne hmod.ne
    rw [toYoungFunction_apply, coe_nnNorm, Real.norm_of_nonneg hx]
  refine ⟨ψ, tendsto_integral_of_dominated_convergence (fun x ↦ Φ (H x))
    (fun n ↦ hΦ.out.continuous.comp_aestronglyMeasurable
      (OrliczSpace.aestronglyMeasurable (a (ns (ψ n)))).norm)
    hH_int (fun n ↦ ?_) (hae_summ.mono fun x hx ↦ ?_)⟩
  · filter_upwards [OrliczSpace.coeFn_add ((memOrlicz_norm_coe_poincare f).toOrliczSpace _)
        (hS_mem.toOrliczSpace S),
      OrliczSpace.coeFn_toOrliczSpace (memOrlicz_norm_coe_poincare f),
      OrliczSpace.coeFn_toOrliczSpace hS_mem, hae_summ] with x hH hf0 hS hx
    rw [Real.norm_of_nonneg (hΦ.out.nonneg _)]
    have hnn_x : 0 ≤ H x := by
      rw [hH, Pi.add_apply, hf0, hS]
      exact add_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)
    have hle_x : ‖a (ns (ψ n)) x‖ ≤ H x := by
      rw [hH, Pi.add_apply, hf0, hS]
      calc ‖a (ns (ψ n)) x‖ = ‖f x + (a (ns (ψ n)) x - f x)‖ := by rw [add_sub_cancel]
        _ ≤ ‖f x‖ + ‖a (ns (ψ n)) x - f x‖ := norm_add_le _ _
        _ ≤ ‖f x‖ + S x := add_le_add le_rfl (hx.le_tsum n fun _ _ ↦ norm_nonneg _)
    exact hΦ.out.strictMonoOn_Ici.monotoneOn (norm_nonneg _) hnn_x hle_x
  · have hae_x : Tendsto (fun n ↦ a (ns (ψ n)) x) atTop (𝓝 (f x)) :=
      tendsto_iff_norm_sub_tendsto_zero.2
        (hx.tendsto_cofinite_zero.mono_left Filter.atTop_le_cofinite)
    exact (hΦ.out.continuous.tendsto ‖f x‖).comp hae_x.norm

/-- **Sharp Orlicz–Poincaré modular inequality on `W1Phi0`**: on any bounded open subset `Ω` of
`EuclideanSpace ℝ (Fin n)` (`[NeZero n]`), under global `Δ₂`, every
`u ∈ w1Phi0Submodule (EuclideanSpace ℝ (Fin n)) Φ volume Ω` satisfies
`∫ x, Φ (|u.value x| / diam Ω) ∂volume.restrict Ω ≤ ∫ x, Φ ‖u.gradient x‖ ∂volume.restrict Ω`. -/
theorem W1Phi.integral_div_diam_le_integral_gradient {n : ℕ} [NeZero n] {Φ : ℝ → ℝ}
    [hΦ : Fact (IsNFunction Φ)] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ))
    {u : W1Phi (EuclideanSpace ℝ (Fin n)) Φ volume Ω}
    (hu : u ∈ w1Phi0Submodule (EuclideanSpace ℝ (Fin n)) Φ volume Ω) :
    ∫ x, Φ (|u.value x| / Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∂volume.restrict Ω ≤
      ∫ x, Φ ‖u.gradient x‖ ∂volume.restrict Ω := by
  set d := Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let vL := W1Phi.valueL (E := EuclideanSpace ℝ (Fin n)) (Φ := Φ) (μ := volume) (Ω := Ω)
  let scale : W1Phi (EuclideanSpace ℝ (Fin n)) Φ volume Ω →L[ℝ]
      OrliczSpace ℝ Φ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := d⁻¹ • vL
  have hcont_L : Continuous fun v : W1Phi (EuclideanSpace ℝ (Fin n)) Φ volume Ω ↦
      ∫ x, Φ (|v.value x| / d) ∂volume.restrict Ω := by
    have heq : (fun v : W1Phi (EuclideanSpace ℝ (Fin n)) Φ volume Ω ↦
        ∫ x, Φ (|v.value x| / d) ∂volume.restrict Ω) =
        fun v ↦ ∫ x, Φ ‖(scale v) x‖ ∂volume.restrict Ω := funext fun v ↦
      integral_congr_ae <| (OrliczSpace.coeFn_smul d⁻¹ v.value).mono fun x hx ↦ by
        change Φ (|v.value x| / d) = Φ ‖(d⁻¹ • v.value) x‖
        rw [hx, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
          abs_of_nonneg Metric.diam_nonneg, inv_mul_eq_div]
    rw [heq]
    exact (continuous_integral_phi_norm (F := ℝ) hΔ2).comp scale.continuous
  have hcont_R : Continuous fun v : W1Phi (EuclideanSpace ℝ (Fin n)) Φ volume Ω ↦
      ∫ x, Φ ‖v.gradient x‖ ∂volume.restrict Ω :=
    (continuous_integral_phi_norm (F := EuclideanSpace ℝ (Fin n)) hΔ2).comp
      W1Phi.gradientL.continuous
  refine w1Phi0Submodule_subset_of_isClosed (isClosed_le hcont_L hcont_R) (fun φ ↦ ?_) hu
  have hL : ∫ x, Φ (|(W1Phi.ofTestFunctionₗ _ Φ volume Ω φ).value x| / d) ∂volume.restrict Ω =
      ∫ x in (Ω : Set _), Φ (|(φ : _ → ℝ) x| / d) ∂volume :=
    integral_congr_ae ((W1Phi.value_ofTestFunctionₗ_ae (Φ := Φ) φ).mono fun x hx ↦ by
      dsimp only; rw [hx])
  have hR : ∫ x, Φ ‖(W1Phi.ofTestFunctionₗ _ Φ volume Ω φ).gradient x‖ ∂volume.restrict Ω =
      ∫ x in (Ω : Set _), Φ ‖∇ (φ : _ → ℝ) x‖ ∂volume :=
    integral_congr_ae ((W1Phi.gradient_ofTestFunctionₗ_ae (Φ := Φ) φ).mono fun x hx ↦ by
      dsimp only; rw [hx])
  change ∫ x, Φ (|(W1Phi.ofTestFunctionₗ _ Φ volume Ω φ).value x| / d) ∂volume.restrict Ω ≤
      ∫ x, Φ ‖(W1Phi.ofTestFunctionₗ _ Φ volume Ω φ).gradient x‖ ∂volume.restrict Ω
  rw [hL, hR]
  exact integral_div_diam_le_integral_gradient_testFunction hΦ.out hΩ φ

end SharpPoincare

end EmbeddingAndPoincare

/-! ### 5. Non-Vacuity Witness on the Planar Unit Disk -/

section NonVacuityWitness

/-- Non-vacuity witness on the planar unit disk `B(0, 1) ⊂ ℝ²`: for any $N$-function `Φ`, the
space `W1Phi0 (EuclideanSpace ℝ (Fin 2)) Φ volume ⟨Metric.ball 0 1, Metric.isOpen_ball⟩` contains
a nonzero element (hence both `W1Phi` and `W1Phi0` are nontrivial). -/
theorem nontrivial_w1Phi0_unitBall_fin2 {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] :
    Nontrivial (W1Phi0 (EuclideanSpace ℝ (Fin 2)) Φ volume
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  obtain ⟨g, hgs, hgc, hg, _, hgx⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (Ω.isOpen.mem_nhds (Metric.mem_ball_self zero_lt_one))
  let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
  let u : W1Phi0 (EuclideanSpace ℝ (Fin 2)) Φ volume Ω :=
    ⟨W1Phi.ofTestFunctionₗ _ Φ volume Ω φ, W1Phi.ofTestFunctionₗ_mem_w1Phi0Submodule φ⟩
  refine ⟨⟨u, 0, fun h ↦ ?_⟩⟩
  have hv0 : (u.1.value : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω] 0 :=
    (OrliczSpace.ext_iff.1 (congrArg (fun w : W1Phi0 _ Φ volume Ω ↦ w.1.value) h)).trans
      OrliczSpace.coeFn_zero
  have heq : EqOn (φ : EuclideanSpace ℝ (Fin 2) → ℝ) 0 (Ω : Set _) :=
    Measure.eqOn_open_of_ae_eq ((W1Phi.value_ofTestFunctionₗ_ae φ).symm.trans hv0)
      Ω.isOpen φ.continuous.continuousOn continuousOn_const
  have hg0 : g 0 = 0 := heq (Metric.mem_ball_self zero_lt_one)
  linarith

end NonVacuityWitness

end PaperLib.MeasureTheory
