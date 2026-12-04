module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Norm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uncurling Metrics and Incomplete Unital Norms on Inner-Product Algebras

This file develops the theory of uncurling metrics and incomplete unital norms on real normed
unital associative algebras equipped with an inner product.

## Main Definitions
* `InnerProductSpace.IsUncurlingMetric`: A symmetric continuous linear endomorphism `L` of a real
  normed unital associative inner-product algebra `A` such that `t ↦ L (Ring.inverse t)` has a
  symmetric Fréchet derivative on a neighborhood of `1 : A`.
* `InnerProductSpace.IsNormalizedUncurlingMetric`: An uncurling metric satisfying
  `⟪s, L (Ring.inverse s)⟫_ℝ = c` on a neighborhood of `1 : A`.
* `InnerProductSpace.unitalNorm`: The exponential potential `s ↦ Real.exp (φ s / c)` associated
  to a logarithmic potential `φ` of `s ↦ innerSL ℝ (L (Ring.inverse s))`.
* `InnerProductSpace.IsMatrixUncurlingMetric` and `InnerProductSpace.directSumGeomMean`:
  Matrix uncurling metrics on `Fin n → ℝ` and the incomplete unital geometric-mean norm
  `s ↦ (∏ i, |s i|) ^ ((n : ℝ)⁻¹)`.

## Main Results
* `InnerProductSpace.extDeriv_innerSL_ringInverse_eq_zero_iff`: Symmetry of the Fréchet
  derivative of `t ↦ L (Ring.inverse t)` is equivalent to closedness of the differential 1-form
  `t ↦ innerSL ℝ (L (Ring.inverse t))`.
* `InnerProductSpace.exists_logPotential_of_isUncurlingMetric`,
  `InnerProductSpace.integral_inner_ringInverse_eq_sub`, and
  `InnerProductSpace.exp_pathIntegral_unitalNorm`: Existence of a local logarithmic potential on
  convex unit neighborhoods via the Poincaré lemma, path-integral recovery, and path independence.
* `InnerProductSpace.unitalNorm_smul_eq` and
  `InnerProductSpace.inner_ringInverse_eq_of_locallyHomogeneous`: Euler homogeneous function
  characterization linking local radial homogeneity of `unitalNorm` to normalization of `L`.
* `InnerProductSpace.isNormalizedUncurlingMetric_id_real`,
  `InnerProductSpace.isNormalizedUncurlingMetric_star_quaternion`,
  `InnerProductSpace.exp_pathIntegral_quaternionConj_eq_norm`,
  `InnerProductSpace.isNormalizedMatrixUncurlingMetric_one`,
  `InnerProductSpace.not_isMatrixUncurlingMetric_swapMatrix2`, and
  `InnerProductSpace.exp_pathIntegral_eq_directSumGeomMean`: Canonical instantiations on `ℝ`,
  `Quaternion ℝ`, and `Fin n → ℝ` / `EuclideanSpace ℝ (Fin n)`.
-/

open scoped Topology Quaternion Matrix

public section

namespace InnerProductSpace

/-! ### General Uncurling Metrics and Exterior-Derivative Characterization -/

/-- A continuous linear operator `L : A →L[ℝ] A` on a real normed unital associative inner-product
algebra is an *uncurling metric* if `L` is symmetric and there exists a neighborhood `U` of
`1 : A` consisting of units such that `t ↦ L (Ring.inverse t)` is Fréchet differentiable on `U`
with symmetric Fréchet derivative at every point of `U`. -/
@[expose]
def IsUncurlingMetric {A : Type*} [NormedRing A] [InnerProductSpace ℝ A]
    (L : A →L[ℝ] A) : Prop :=
  (L : A →ₗ[ℝ] A).IsSymmetric ∧
    ∃ U ∈ 𝓝 (1 : A), (∀ s ∈ U, IsUnit s) ∧
      ∀ s ∈ U, DifferentiableAt ℝ (fun t ↦ L (Ring.inverse t)) s ∧
        ∀ u v : A,
          ⟪fderiv ℝ (fun t ↦ L (Ring.inverse t)) s u, v⟫_ℝ =
            ⟪u, fderiv ℝ (fun t ↦ L (Ring.inverse t)) s v⟫_ℝ

/-- Definitional unfolding of `IsUncurlingMetric`. -/
theorem isUncurlingMetric_def {A : Type*} [NormedRing A] [InnerProductSpace ℝ A] :
    IsUncurlingMetric (A := A) = fun (L : A →L[ℝ] A) ↦
      (L : A →ₗ[ℝ] A).IsSymmetric ∧
        ∃ U ∈ 𝓝 (1 : A), (∀ s ∈ U, IsUnit s) ∧
          ∀ s ∈ U, DifferentiableAt ℝ (fun t ↦ L (Ring.inverse t)) s ∧
            ∀ u v : A,
              ⟪fderiv ℝ (fun t ↦ L (Ring.inverse t)) s u, v⟫_ℝ =
                ⟪u, fderiv ℝ (fun t ↦ L (Ring.inverse t)) s v⟫_ℝ :=
  rfl

/-- Characterization of `IsUncurlingMetric`. -/
theorem isUncurlingMetric_iff {A : Type*} [NormedRing A] [InnerProductSpace ℝ A]
    (L : A →L[ℝ] A) :
    IsUncurlingMetric L ↔
      (L : A →ₗ[ℝ] A).IsSymmetric ∧
        ∃ U ∈ 𝓝 (1 : A), (∀ s ∈ U, IsUnit s) ∧
          ∀ s ∈ U, DifferentiableAt ℝ (fun t ↦ L (Ring.inverse t)) s ∧
            ∀ u v : A,
              ⟪fderiv ℝ (fun t ↦ L (Ring.inverse t)) s u, v⟫_ℝ =
                ⟪u, fderiv ℝ (fun t ↦ L (Ring.inverse t)) s v⟫_ℝ :=
  Iff.rfl

/-- An uncurling metric is symmetric as a linear endomorphism. -/
theorem IsUncurlingMetric.isSymmetric {A : Type*} [NormedRing A] [InnerProductSpace ℝ A]
    {L : A →L[ℝ] A} (hL : IsUncurlingMetric L) : (L : A →ₗ[ℝ] A).IsSymmetric :=
  hL.1

/-- Real scalar multiples of an uncurling metric are uncurling metrics. -/
theorem IsUncurlingMetric.smul {A : Type*} [NormedRing A] [InnerProductSpace ℝ A]
    {L : A →L[ℝ] A} (hL : IsUncurlingMetric L) (a : ℝ) :
    IsUncurlingMetric (a • L) := by
  refine ⟨fun u v ↦ ?_, ?_⟩
  · change ⟪(a • L) u, v⟫_ℝ = ⟪u, (a • L) v⟫_ℝ
    simp only [smul_apply, real_inner_smul_left, real_inner_smul_right]
    exact congrArg (a * ·) (hL.1 u v)
  · obtain ⟨U, hU, hunit, hdiff⟩ := hL.2
    refine ⟨U, hU, hunit, fun s hs ↦ ?_⟩
    obtain ⟨hd, hsymm⟩ := hdiff s hs
    have hfun : (fun t ↦ (a • L) (Ring.inverse t)) = fun t ↦ a • L (Ring.inverse t) := rfl
    refine ⟨?_, fun u v ↦ ?_⟩
    · rw [hfun]
      exact hd.const_smul a
    · rw [hfun, fderiv_fun_const_smul hd a]
      simp only [smul_apply, real_inner_smul_left, real_inner_smul_right]
      exact congrArg (a * ·) (hsymm u v)

/-- The sum of two uncurling metrics is an uncurling metric. -/
theorem IsUncurlingMetric.add {A : Type*} [NormedRing A] [InnerProductSpace ℝ A]
    {L₁ L₂ : A →L[ℝ] A} (hL₁ : IsUncurlingMetric L₁) (hL₂ : IsUncurlingMetric L₂) :
    IsUncurlingMetric (L₁ + L₂) := by
  refine ⟨fun u v ↦ ?_, ?_⟩
  · change ⟪(L₁ + L₂) u, v⟫_ℝ = ⟪u, (L₁ + L₂) v⟫_ℝ
    simp only [add_apply, inner_add_left, inner_add_right]
    exact congrArg₂ (· + ·) (hL₁.1 u v) (hL₂.1 u v)
  · obtain ⟨U₁, hU₁, hunit₁, hdiff₁⟩ := hL₁.2
    obtain ⟨U₂, hU₂, _, hdiff₂⟩ := hL₂.2
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun s hs ↦ hunit₁ s hs.1, fun s hs ↦ ?_⟩
    obtain ⟨hd₁, hsymm₁⟩ := hdiff₁ s hs.1
    obtain ⟨hd₂, hsymm₂⟩ := hdiff₂ s hs.2
    have hfun : (fun t ↦ (L₁ + L₂) (Ring.inverse t)) =
        (fun t ↦ L₁ (Ring.inverse t)) + (fun t ↦ L₂ (Ring.inverse t)) := rfl
    refine ⟨?_, fun u v ↦ ?_⟩
    · rw [hfun]
      exact hd₁.add hd₂
    · rw [hfun, fderiv_add hd₁ hd₂]
      simp only [add_apply, inner_add_left, inner_add_right]
      rw [hsymm₁ u v, hsymm₂ u v]

private noncomputable def innerRightCLM {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : E) : E →L[ℝ] ℝ :=
  innerSL ℝ w

private lemma innerRightCLM_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w x : E) : innerRightCLM w x = ⟪x, w⟫_ℝ := by
  rw [innerRightCLM, innerSL_apply_apply, real_inner_comm]

private noncomputable def ofSubsingletonCLM (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : (E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
      map_add' := fun f g ↦ by
        ext v
        rfl
      map_smul' := fun r f ↦ by
        ext v
        rfl }
    1
    (fun f ↦ by
      rw [one_mul, ContinuousAlternatingMap.opNorm_le_iff (norm_nonneg f)]
      intro v
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
      exact f.le_opNorm (v 0))

/-- Closedness of the differential 1-form `t ↦ innerSL ℝ (L (Ring.inverse t))` at `s` is
equivalent to symmetry of the Fréchet derivative of `t ↦ L (Ring.inverse t)` at `s`. -/
theorem extDeriv_innerSL_ringInverse_eq_zero_iff {A : Type*} [NormedRing A]
    [InnerProductSpace ℝ A] (L : A →L[ℝ] A) {s : A}
    (hs : DifferentiableAt ℝ (fun t ↦ L (Ring.inverse t)) s) :
    extDeriv (fun t ↦ ContinuousAlternatingMap.ofSubsingleton ℝ A ℝ (0 : Fin 1)
      (innerSL ℝ (L (Ring.inverse t)))) s = 0 ↔
      ∀ u v : A,
        ⟪fderiv ℝ (fun t ↦ L (Ring.inverse t)) s u, v⟫_ℝ =
          ⟪u, fderiv ℝ (fun t ↦ L (Ring.inverse t)) s v⟫_ℝ := by
  let F : A → A := fun t ↦ L (Ring.inverse t)
  let ω : A → A [⋀^Fin 1]→L[ℝ] ℝ := fun t ↦ ofSubsingletonCLM A (innerSL ℝ (F t))
  have hω_diff : DifferentiableAt ℝ ω s := by
    have h1 : DifferentiableAt ℝ (fun t ↦ innerSL ℝ (F t)) s :=
      (innerSL ℝ : A →L[ℝ] (A →L[ℝ] ℝ)).differentiableAt.comp s hs
    exact (ofSubsingletonCLM A).differentiableAt.comp s h1
  have heval : ∀ v : Fin 2 → A,
      extDeriv ω s v = ⟪fderiv ℝ F s (v 0), v 1⟫_ℝ - ⟪v 0, fderiv ℝ F s (v 1)⟫_ℝ := by
    intro v
    rw [extDeriv_apply hω_diff v, Fin.sum_univ_two]
    have h0 : (fun t ↦ ω t ((0 : Fin 2).removeNth v)) = fun t ↦ innerRightCLM (v 1) (F t) := by
      ext t
      exact (innerRightCLM_apply (v 1) (F t)).symm
    have h1 : (fun t ↦ ω t ((1 : Fin 2).removeNth v)) = fun t ↦ innerRightCLM (v 0) (F t) := by
      ext t
      exact (innerRightCLM_apply (v 0) (F t)).symm
    rw [h0, h1]
    have hd0 : fderiv ℝ (fun t ↦ innerRightCLM (v 1) (F t)) s =
        (innerRightCLM (v 1)).comp (fderiv ℝ F s) :=
      (innerRightCLM (v 1)).hasFDerivAt.comp s hs.hasFDerivAt |>.fderiv
    have hd1 : fderiv ℝ (fun t ↦ innerRightCLM (v 0) (F t)) s =
        (innerRightCLM (v 0)).comp (fderiv ℝ F s) :=
      (innerRightCLM (v 0)).hasFDerivAt.comp s hs.hasFDerivAt |>.fderiv
    rw [hd0, hd1]
    simp [innerRightCLM_apply, real_inner_comm, sub_eq_add_neg]
  change extDeriv ω s = 0 ↔ _
  constructor
  · intro hzero u v
    have hv := congrArg (fun α ↦ α ![u, v]) hzero
    rw [heval ![u, v]] at hv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv
    exact sub_eq_zero.mp hv
  · intro hsymm
    ext v
    rw [heval v]
    exact sub_eq_zero.mpr (hsymm (v 0) (v 1))

/-- A *normalized uncurling metric* with normalization constant `c : ℝ` is an uncurling metric
`L` satisfying `⟪s, L (Ring.inverse s)⟫_ℝ = c` on a neighborhood of `1 : A`. -/
@[expose]
def IsNormalizedUncurlingMetric {A : Type*} [NormedRing A] [InnerProductSpace ℝ A]
    (L : A →L[ℝ] A) (c : ℝ) : Prop :=
  IsUncurlingMetric L ∧ ∃ U ∈ 𝓝 (1 : A), ∀ s ∈ U, ⟪s, L (Ring.inverse s)⟫_ℝ = c

/-- Definitional unfolding of `IsNormalizedUncurlingMetric`. -/
theorem isNormalizedUncurlingMetric_def {A : Type*} [NormedRing A] [InnerProductSpace ℝ A] :
    IsNormalizedUncurlingMetric (A := A) = fun (L : A →L[ℝ] A) (c : ℝ) ↦
      IsUncurlingMetric L ∧ ∃ U ∈ 𝓝 (1 : A), ∀ s ∈ U, ⟪s, L (Ring.inverse s)⟫_ℝ = c :=
  rfl

/-- Characterization of `IsNormalizedUncurlingMetric`. -/
theorem isNormalizedUncurlingMetric_iff {A : Type*} [NormedRing A] [InnerProductSpace ℝ A]
    (L : A →L[ℝ] A) (c : ℝ) :
    IsNormalizedUncurlingMetric L c ↔
      IsUncurlingMetric L ∧ ∃ U ∈ 𝓝 (1 : A), ∀ s ∈ U, ⟪s, L (Ring.inverse s)⟫_ℝ = c :=
  Iff.rfl

/-- At the multiplicative identity `1 : A`, a normalized uncurling metric satisfies
`⟪(1 : A), L 1⟫_ℝ = c`. -/
theorem IsNormalizedUncurlingMetric.inner_one {A : Type*} [NormedRing A]
    [InnerProductSpace ℝ A] {L : A →L[ℝ] A} {c : ℝ}
    (hL : IsNormalizedUncurlingMetric L c) :
    ⟪(1 : A), L 1⟫_ℝ = c := by
  obtain ⟨U, hU, hnorm⟩ := hL.2
  have h1 := hnorm 1 (mem_of_mem_nhds hU)
  rwa [Ring.inverse_one] at h1

/-! ### Poincaré-Lemma Potential, Path-Integral Recovery, and Euler Homogeneity -/

/-- On an open convex set `V` where `t ↦ L (Ring.inverse t)` is Fréchet differentiable with
symmetric derivative, there exists a scalar potential `φ : A → ℝ` vanishing at `1` whose Fréchet
derivative at every `s ∈ V` is `innerSL ℝ (L (Ring.inverse s))`. -/
theorem exists_logPotential_of_isUncurlingMetric {A : Type*} [NormedRing A]
    [InnerProductSpace ℝ A] (L : A →L[ℝ] A) {V : Set A}
    (hV_open : IsOpen V) (hV_conv : Convex ℝ V)
    (hF_diff : ∀ s ∈ V, DifferentiableAt ℝ (fun t ↦ L (Ring.inverse t)) s)
    (hF_symm : ∀ s ∈ V, ∀ u v : A,
      ⟪fderiv ℝ (fun t ↦ L (Ring.inverse t)) s u, v⟫_ℝ =
        ⟪u, fderiv ℝ (fun t ↦ L (Ring.inverse t)) s v⟫_ℝ) :
    ∃ φ : A → ℝ, φ 1 = 0 ∧ ∀ s ∈ V, HasFDerivAt φ (innerSL ℝ (L (Ring.inverse s))) s := by
  let F : A → A := fun t ↦ L (Ring.inverse t)
  let ω : A → A →L[ℝ] ℝ := fun s ↦ innerSL ℝ (F s)
  have hω_diff : DifferentiableOn ℝ ω V := fun s hs ↦
    ((innerSL ℝ : A →L[ℝ] (A →L[ℝ] ℝ)).differentiableAt.comp s
      (hF_diff s hs)).differentiableWithinAt
  have hω_symm : ∀ a ∈ V, ∀ x y : A, fderiv ℝ ω a x y = fderiv ℝ ω a y x := by
    intro a ha x y
    have hd : fderiv ℝ ω a = (innerSL ℝ : A →L[ℝ] (A →L[ℝ] ℝ)).comp (fderiv ℝ F a) :=
      (innerSL ℝ : A →L[ℝ] (A →L[ℝ] ℝ)).hasFDerivAt.comp a
        (hF_diff a ha).hasFDerivAt |>.fderiv
    rw [hd]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [hF_symm a ha x y, real_inner_comm]
  obtain ⟨φ₀, hφ₀⟩ :=
    hV_conv.exists_forall_hasFDerivAt_of_fderiv_symmetric hV_open hω_diff hω_symm
  refine ⟨fun s ↦ φ₀ s - φ₀ 1, sub_self _, fun s hs ↦ ?_⟩
  exact (hφ₀ s hs).sub_const (φ₀ 1)

/-- Fundamental theorem of calculus along a `C¹` curve `γ` in a set `V` where `φ` is a potential
for `s ↦ innerSL ℝ (L (Ring.inverse s))`. -/
theorem integral_inner_ringInverse_eq_sub {A : Type*} [NormedRing A]
    [InnerProductSpace ℝ A] (L : A →L[ℝ] A) {V : Set A} {φ : A → ℝ}
    (hF_diff : ∀ s ∈ V, DifferentiableAt ℝ (fun t ↦ L (Ring.inverse t)) s)
    (hφ : ∀ s ∈ V, HasFDerivAt φ (innerSL ℝ (L (Ring.inverse s))) s)
    {γ : ℝ → A} (hγ_diff : ContDiffOn ℝ 1 γ (Set.Icc 0 1))
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ V) :
    ∫ t in (0 : ℝ)..1, ⟪L (Ring.inverse (γ t)), deriv γ t⟫_ℝ = φ (γ 1) - φ (γ 0) := by
  have hcont : ContinuousOn (φ ∘ γ) (Set.Icc 0 1) := by
    intro t ht
    exact (hφ (γ t) (hγ_mem t ht)).continuousAt.continuousWithinAt.comp
      (hγ_diff.continuousOn t ht) (Set.mapsTo_univ _ _)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (φ ∘ γ) ⟪L (Ring.inverse (γ t)), deriv γ t⟫_ℝ t := by
    intro t ht
    have hγ_at : DifferentiableAt ℝ γ t :=
      (hγ_diff.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero
    have hcomp := (hφ (γ t) (hγ_mem t (Set.Ioo_subset_Icc_self ht))).comp_hasDerivAt t
      hγ_at.hasDerivAt
    simpa [Function.comp_def] using hcomp
  have hint : IntervalIntegrable (fun t ↦ ⟪L (Ring.inverse (γ t)), deriv γ t⟫_ℝ)
      MeasureTheory.volume 0 1 := by
    have hF_cont : ContinuousOn (fun t ↦ L (Ring.inverse (γ t))) (Set.Icc 0 1) := by
      intro t ht
      exact (hF_diff (γ t) (hγ_mem t ht)).continuousAt.continuousWithinAt.comp
        (hγ_diff.continuousOn t ht) (Set.mapsTo_univ _ _)
    have hd_cont : ContinuousOn (derivWithin γ (Set.Icc 0 1)) (Set.Icc 0 1) := by
      have hfderiv := hγ_diff.continuousOn_fderivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
      exact (ContinuousLinearMap.apply ℝ A (1 : ℝ)).continuous.comp_continuousOn hfderiv
    have hg_cont : ContinuousOn
        (fun t ↦ ⟪L (Ring.inverse (γ t)), derivWithin γ (Set.Icc 0 1) t⟫_ℝ)
        (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact hF_cont.inner hd_cont
    refine hg_cont.intervalIntegrable.congr_ae ?_
    rw [Set.uIoc_of_le zero_le_one, Filter.EventuallyEq,
      ← MeasureTheory.ae_restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint

/-- The unital norm associated to a logarithmic potential `φ : A → ℝ` and normalization
constant `c : ℝ`, given by `s ↦ Real.exp (φ s / c)`. -/
@[expose]
noncomputable def unitalNorm {A : Type*} (φ : A → ℝ) (c : ℝ) (s : A) : ℝ :=
  Real.exp (φ s / c)

/-- Definitional unfolding of `unitalNorm`. -/
theorem unitalNorm_def {A : Type*} (φ : A → ℝ) (c : ℝ) :
    unitalNorm (A := A) φ c = fun s ↦ Real.exp (φ s / c) :=
  rfl

/-- Application rule for `unitalNorm`. -/
@[simp]
theorem unitalNorm_apply {A : Type*} (φ : A → ℝ) (c : ℝ) (s : A) :
    unitalNorm φ c s = Real.exp (φ s / c) :=
  rfl

/-- Normalization of `unitalNorm` at `1 : A` when `φ 1 = 0`. -/
theorem unitalNorm_one {A : Type*} [One A] {φ : A → ℝ} (hφ1 : φ 1 = 0) (c : ℝ) :
    unitalNorm φ c 1 = 1 := by
  simp [hφ1]

/-- `unitalNorm` takes strictly positive values everywhere. -/
theorem unitalNorm_pos {A : Type*} (φ : A → ℝ) (c : ℝ) (s : A) :
    0 < unitalNorm φ c s :=
  Real.exp_pos _

/-- Fréchet derivative of `unitalNorm φ c` at `s`, expressing the logarithmic gradient identity
`∇ u(s) / u(s) = c⁻¹ • L (Ring.inverse s)`. -/
theorem hasFDerivAt_unitalNorm {A : Type*} [NormedRing A] [InnerProductSpace ℝ A]
    {L : A →L[ℝ] A} {φ : A → ℝ} {c : ℝ} {s : A}
    (hφ : HasFDerivAt φ (innerSL ℝ (L (Ring.inverse s))) s) :
    HasFDerivAt (unitalNorm φ c)
      (innerSL ℝ ((unitalNorm φ c s / c) • L (Ring.inverse s))) s := by
  have hdiv : HasFDerivAt (fun x ↦ c⁻¹ * φ x) (c⁻¹ • innerSL ℝ (L (Ring.inverse s))) s :=
    hφ.const_mul c⁻¹
  have hexp : HasFDerivAt (fun x ↦ Real.exp (c⁻¹ * φ x))
      (Real.exp (c⁻¹ * φ s) • (c⁻¹ • innerSL ℝ (L (Ring.inverse s)))) s :=
    hdiv.exp
  have hfun : unitalNorm φ c = fun x ↦ Real.exp (c⁻¹ * φ x) := by
    ext x
    simp [div_eq_inv_mul]
  rw [hfun]
  convert hexp using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, div_eq_inv_mul]
  ring

/-- Path independence and exponential path-integral recovery of `unitalNorm φ c s` along any
`C¹` curve from `1` to `s` inside `V`. -/
theorem exp_pathIntegral_unitalNorm {A : Type*} [NormedRing A] [InnerProductSpace ℝ A]
    (L : A →L[ℝ] A) {V : Set A} {φ : A → ℝ} (c : ℝ) (hφ1 : φ 1 = 0)
    (hF_diff : ∀ x ∈ V, DifferentiableAt ℝ (fun t ↦ L (Ring.inverse t)) x)
    (hφ : ∀ x ∈ V, HasFDerivAt φ (innerSL ℝ (L (Ring.inverse x))) x)
    {s : A} {γ : ℝ → A} (hγ_diff : ContDiffOn ℝ 1 γ (Set.Icc 0 1))
    (hγ0 : γ 0 = 1) (hγ1 : γ 1 = s)
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ V) :
    Real.exp (c⁻¹ * ∫ t in (0 : ℝ)..1, ⟪L (Ring.inverse (γ t)), deriv γ t⟫_ℝ) =
      unitalNorm φ c s := by
  rw [integral_inner_ringInverse_eq_sub L hF_diff hφ hγ_diff hγ_mem, hγ0, hγ1, hφ1, sub_zero,
    unitalNorm_apply, div_eq_inv_mul]

/-- Positive radial homogeneity of `unitalNorm φ c` along segments in `V` when `L` is
normalized by `⟪x, L (Ring.inverse x)⟫_ℝ = c` on `V`. -/
theorem unitalNorm_smul_eq {A : Type*} [NormedRing A] [InnerProductSpace ℝ A]
    {L : A →L[ℝ] A} {V : Set A} {φ : A → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hφ : ∀ x ∈ V, HasFDerivAt φ (innerSL ℝ (L (Ring.inverse x))) x)
    (hnorm : ∀ x ∈ V, ⟪x, L (Ring.inverse x)⟫_ℝ = c)
    {s : A} {α : ℝ} (hα : 0 < α)
    (hseg : ∀ t ∈ Set.Icc (min 1 α) (max 1 α), t • s ∈ V) :
    unitalNorm φ c (α • s) = α * unitalNorm φ c s := by
  let g : ℝ → ℝ := fun t ↦ φ (t • s) - c * Real.log t
  have hmin_pos : 0 < min 1 α := lt_min zero_lt_one hα
  have hderiv : ∀ t ∈ Set.Icc (min 1 α) (max 1 α), HasDerivAt g 0 t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hmin_pos ht.1
    have hline : HasDerivAt (fun r : ℝ ↦ r • s) s t := by
      simpa using (hasDerivAt_id t).smul_const s
    have h1 : HasDerivAt (fun r : ℝ ↦ φ (r • s))
        (innerSL ℝ (L (Ring.inverse (t • s))) s) t :=
      (hφ (t • s) (hseg t ht)).comp_hasDerivAt t hline
    have hinner : innerSL ℝ (L (Ring.inverse (t • s))) s = c * t⁻¹ := by
      rw [innerSL_apply_apply]
      have hmul : t * ⟪L (Ring.inverse (t • s)), s⟫_ℝ = c := by
        calc
          t * ⟪L (Ring.inverse (t • s)), s⟫_ℝ
              = ⟪L (Ring.inverse (t • s)), t • s⟫_ℝ := by rw [real_inner_smul_right]
          _ = ⟪t • s, L (Ring.inverse (t • s))⟫_ℝ := real_inner_comm _ _
          _ = c := hnorm (t • s) (hseg t ht)
      calc
        ⟪L (Ring.inverse (t • s)), s⟫_ℝ
            = (t * ⟪L (Ring.inverse (t • s)), s⟫_ℝ) * t⁻¹ := by
              rw [mul_comm t, mul_assoc, mul_inv_cancel₀ ht_pos.ne', mul_one]
        _ = c * t⁻¹ := by rw [hmul]
    have h2 : HasDerivAt (fun r : ℝ ↦ c * Real.log r) (c * t⁻¹) t := by
      convert ((hasDerivAt_id t).log ht_pos.ne').const_mul c using 2
      · rfl
      · rw [id_eq, one_div]
    have hsub := h1.sub h2
    rw [hinner, sub_self] at hsub
    exact hsub
  have hint_zero : ∫ _ in (min 1 α)..(max 1 α), (0 : ℝ) = g (max 1 α) - g (min 1 α) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le min_le_max
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
      intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint_zero
  have hg_eq : g α = g 1 := by
    have hmax_min : g (max 1 α) = g (min 1 α) := sub_eq_zero.mp hint_zero.symm
    rcases le_total 1 α with h1α | hα1
    · simp only [max_eq_right h1α, min_eq_left h1α] at hmax_min
      exact hmax_min
    · simp only [max_eq_left hα1, min_eq_right hα1] at hmax_min
      exact hmax_min.symm
  have hφ_eq : φ (α • s) / c = φ s / c + Real.log α := by
    simp only [g, one_smul, Real.log_one, mul_zero, sub_zero] at hg_eq
    have h1 : φ (α • s) = φ s + c * Real.log α := eq_add_of_sub_eq hg_eq
    rw [h1, add_div, mul_div_cancel_left₀ _ hc]
  simp only [unitalNorm_apply, hφ_eq, Real.exp_add, Real.exp_log hα, mul_comm]

/-- Converse Euler homogeneity theorem: if a positive function `u : A → ℝ` has logarithmic
gradient `c⁻¹ • L (Ring.inverse s)` at `s` and is locally positively homogeneous of degree `1`
along the ray `α ↦ α • s` near `α = 1`, then `⟪s, L (Ring.inverse s)⟫_ℝ = c`. -/
theorem inner_ringInverse_eq_of_locallyHomogeneous {A : Type*} [NormedRing A]
    [InnerProductSpace ℝ A] {L : A →L[ℝ] A} {c : ℝ} (hc : c ≠ 0) {s : A} {u : A → ℝ}
    (hu_pos : 0 < u s)
    (hu_fderiv : HasFDerivAt u (innerSL ℝ ((u s / c) • L (Ring.inverse s))) s)
    (hhom : ∀ᶠ α in 𝓝 (1 : ℝ), u (α • s) = α * u s) :
    ⟪s, L (Ring.inverse s)⟫_ℝ = c := by
  have hline : HasDerivAt (fun α : ℝ ↦ α • s) s 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const s
  have hu_fderiv' : HasFDerivAt u (innerSL ℝ ((u s / c) • L (Ring.inverse s))) ((1 : ℝ) • s) := by
    rwa [one_smul]
  have hd1 : HasDerivAt (fun α : ℝ ↦ u (α • s))
      (innerSL ℝ ((u s / c) • L (Ring.inverse s)) s) 1 :=
    hu_fderiv'.comp_hasDerivAt (1 : ℝ) hline
  have hd2 : HasDerivAt (fun α : ℝ ↦ α * u s) (u s) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (u s)
  have hd1' : HasDerivAt (fun α : ℝ ↦ u (α • s)) (u s) 1 :=
    hd2.congr_of_eventuallyEq hhom
  have heq : innerSL ℝ ((u s / c) • L (Ring.inverse s)) s = u s := hd1.unique hd1'
  simp only [innerSL_apply_apply, real_inner_smul_left] at heq
  rw [real_inner_comm] at heq
  have hdiv : (u s / c) * ⟪s, L (Ring.inverse s)⟫_ℝ = (u s / c) * c := by
    rw [heq, div_mul_cancel₀ _ hc]
  exact mul_left_cancel₀ (div_ne_zero hu_pos.ne' hc) hdiv

/-! ### Canonical Benchmark Algebras and Direct-Sum Algebra -/

/-- On `ℝ`, the identity operator `ContinuousLinearMap.id ℝ ℝ` is a normalized uncurling metric
with normalization constant `1`. -/
theorem isNormalizedUncurlingMetric_id_real :
    IsNormalizedUncurlingMetric (ContinuousLinearMap.id ℝ ℝ) 1 := by
  refine ⟨⟨fun u v ↦ ?_, ?_⟩, {x : ℝ | x ≠ 0}, isOpen_ne.mem_nhds one_ne_zero, fun s hs ↦ ?_⟩
  · simp [mul_comm]
  · refine ⟨{x : ℝ | x ≠ 0}, isOpen_ne.mem_nhds one_ne_zero, fun s hs ↦ hs.isUnit, fun s hs ↦ ?_⟩
    have hinv : HasFDerivAt (fun t : ℝ ↦ Ring.inverse t)
        (-ContinuousLinearMap.mulLeftRight ℝ ℝ s⁻¹ s⁻¹) s := by
      simpa using hasFDerivAt_ringInverse (𝕜 := ℝ) (Units.mk0 s hs)
    refine ⟨hinv.differentiableAt, fun u v ↦ ?_⟩
    change ⟪fderiv ℝ (fun t : ℝ ↦ Ring.inverse t) s u, v⟫_ℝ =
      ⟪u, fderiv ℝ (fun t : ℝ ↦ Ring.inverse t) s v⟫_ℝ
    rw [hinv.fderiv]
    simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, RCLike.inner_apply, conj_trivial]
    ring
  · simp only [ContinuousLinearMap.id_apply, Ring.inverse_eq_inv, RCLike.inner_apply,
      conj_trivial, inv_mul_cancel₀ hs]

/-- Quaternion conjugation as a continuous `ℝ`-linear endomorphism of `Quaternion ℝ`. -/
@[expose]
noncomputable def quaternionConjCLM : Quaternion ℝ →L[ℝ] Quaternion ℝ :=
  LinearMap.mkContinuous
    { toFun := star
      map_add' := star_add
      map_smul' := fun r q ↦ by simp }
    1
    (fun q ↦ by simp)

/-- Application rule for `quaternionConjCLM`. -/
@[simp]
theorem quaternionConjCLM_apply (q : Quaternion ℝ) : quaternionConjCLM q = star q :=
  rfl

private lemma quaternion_mul_re_comm (a b : Quaternion ℝ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]
  ring

/-- On `Quaternion ℝ`, quaternion conjugation `quaternionConjCLM` is a normalized uncurling
metric with normalization constant `1`. -/
theorem isNormalizedUncurlingMetric_star_quaternion :
    IsNormalizedUncurlingMetric quaternionConjCLM 1 := by
  refine ⟨⟨fun u v ↦ ?_, ?_⟩, {q : Quaternion ℝ | q ≠ 0},
    isOpen_ne.mem_nhds one_ne_zero, fun q hq ↦ ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, quaternionConjCLM_apply, Quaternion.inner_def,
      star_star]
    rw [← star_mul, Quaternion.re_star, quaternion_mul_re_comm]
  · refine ⟨{q : Quaternion ℝ | q ≠ 0}, isOpen_ne.mem_nhds one_ne_zero,
      fun q hq ↦ hq.isUnit, fun q hq ↦ ?_⟩
    let uq : (Quaternion ℝ)ˣ := Units.mk0 q hq
    have hinv : HasFDerivAt (fun t : Quaternion ℝ ↦ Ring.inverse t)
        (-ContinuousLinearMap.mulLeftRight ℝ (Quaternion ℝ) q⁻¹ q⁻¹) q := by
      simpa [uq] using hasFDerivAt_ringInverse (𝕜 := ℝ) uq
    have hcomp : HasFDerivAt (fun t : Quaternion ℝ ↦ quaternionConjCLM (Ring.inverse t))
        (quaternionConjCLM.comp (-ContinuousLinearMap.mulLeftRight ℝ (Quaternion ℝ) q⁻¹ q⁻¹)) q :=
      quaternionConjCLM.hasFDerivAt.comp q hinv
    refine ⟨hcomp.differentiableAt, fun u v ↦ ?_⟩
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
      quaternionConjCLM_apply, star_neg, star_mul, star_star, Quaternion.inner_def, neg_mul,
      mul_neg]
    refine congrArg Neg.neg ?_
    calc
      (star q⁻¹ * (star u * star q⁻¹) * star v).re
          = (star ((v * (q⁻¹ * u * q⁻¹)))).re := by simp [mul_assoc]
      _ = (v * (q⁻¹ * u * q⁻¹)).re := Quaternion.re_star _
      _ = (u * (q⁻¹ * v * q⁻¹)).re := by
          have h1 : (v * (q⁻¹ * u * q⁻¹)).re = ((q⁻¹ * u * q⁻¹) * v).re :=
            quaternion_mul_re_comm _ _
          have h2 : ((q⁻¹ * u * q⁻¹) * v).re = (q⁻¹ * u * (q⁻¹ * v)).re := by
            simp only [mul_assoc]
          have h3 : (q⁻¹ * u * (q⁻¹ * v)).re = ((q⁻¹ * v) * (q⁻¹ * u)).re :=
            quaternion_mul_re_comm _ _
          have h4 : ((q⁻¹ * v) * (q⁻¹ * u)).re = ((q⁻¹ * v * q⁻¹) * u).re := by
            simp only [mul_assoc]
          rw [h1, h2, h3, h4, quaternion_mul_re_comm]
  · simp [Ring.inverse_eq_inv, Quaternion.inner_def, mul_inv_cancel₀ hq]

/-- Exponential path-integral recovery of the Euclidean quaternion norm `‖q‖` along any `C¹`
curve in `Quaternion ℝ \ {0}` from `1` to `q`. -/
theorem exp_pathIntegral_quaternionConj_eq_norm {q : Quaternion ℝ}
    {γ : ℝ → Quaternion ℝ} (hγ_diff : ContDiffOn ℝ 1 γ (Set.Icc 0 1))
    (hγ0 : γ 0 = 1) (hγ1 : γ 1 = q)
    (hγ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0) :
    Real.exp (∫ t in (0 : ℝ)..1,
      ⟪quaternionConjCLM (Ring.inverse (γ t)), deriv γ t⟫_ℝ) = ‖q‖ := by
  let V : Set (Quaternion ℝ) := {x | x ≠ 0}
  let φ : Quaternion ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.log ⟪x, x⟫_ℝ
  have hF_diff : ∀ x ∈ V, DifferentiableAt ℝ (fun t ↦ quaternionConjCLM (Ring.inverse t)) x :=
    fun x hx ↦ quaternionConjCLM.differentiableAt.comp x (differentiableAt_inverse hx.isUnit)
  have hφ : ∀ x ∈ V, HasFDerivAt φ (innerSL ℝ (quaternionConjCLM (Ring.inverse x))) x := by
    intro x hx
    have hx_inner_pos : 0 < ⟪x, x⟫_ℝ := real_inner_self_pos.mpr hx
    have hsq : HasFDerivAt (fun y : Quaternion ℝ ↦ ⟪y, y⟫_ℝ)
        (innerSL ℝ x + innerSL ℝ x) x := by
      have hid : HasFDerivAt (fun y : Quaternion ℝ ↦ y)
        (ContinuousLinearMap.id ℝ (Quaternion ℝ)) x :=
        hasFDerivAt_id x
      have h := hid.inner ℝ hid
      convert h using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [real_inner_comm]
    have hlog : HasFDerivAt φ
        ((1 / 2 : ℝ) • ((⟪x, x⟫_ℝ)⁻¹ • (innerSL ℝ x + innerSL ℝ x))) x :=
      (hsq.log hx_inner_pos.ne').const_mul (1 / 2 : ℝ)
    convert hlog using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hinv : quaternionConjCLM (Ring.inverse x) = (⟪x, x⟫_ℝ)⁻¹ • x := by
      simp only [quaternionConjCLM_apply, Ring.inverse_eq_inv, Quaternion.inv_def,
        Quaternion.normSq_eq_norm_mul_self, real_inner_self_eq_norm_sq, sq]
      ext <;> simp
    rw [hinv]
    simp only [smul_apply, add_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  rw [integral_inner_ringInverse_eq_sub quaternionConjCLM hF_diff hφ hγ_diff hγ_ne, hγ0, hγ1]
  have hq_ne : q ≠ 0 := hγ1 ▸ hγ_ne 1 ⟨zero_le_one, le_rfl⟩
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
  have hφ1 : φ 1 = 0 := by simp [φ]
  have hφq : φ q = Real.log ‖q‖ := by
    simp only [φ, real_inner_self_eq_norm_sq, Real.log_pow, Nat.cast_ofNat]
    ring
  rw [hφ1, hφq, sub_zero, Real.exp_log hq_pos]

/-- Matrix uncurling metric predicate on `Fin n → ℝ`: a symmetric matrix `M` whose pullback
along coordinatewise inversion has symmetric Jacobian with respect to the Euclidean dot product
on a neighborhood of `1 : Fin n → ℝ`. -/
@[expose]
def IsMatrixUncurlingMetric {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M.IsSymm ∧
    ∃ U ∈ 𝓝 (1 : Fin n → ℝ), (∀ s ∈ U, ∀ i, s i ≠ 0) ∧
      ∀ s ∈ U, ∀ u v : Fin n → ℝ,
        (fderiv ℝ (fun t : Fin n → ℝ ↦ M.mulVec t⁻¹) s u) ⬝ᵥ v =
          u ⬝ᵥ (fderiv ℝ (fun t : Fin n → ℝ ↦ M.mulVec t⁻¹) s v)

/-- Definitional unfolding of `IsMatrixUncurlingMetric`. -/
theorem isMatrixUncurlingMetric_def {n : ℕ} :
    IsMatrixUncurlingMetric (n := n) = fun M ↦
      M.IsSymm ∧
        ∃ U ∈ 𝓝 (1 : Fin n → ℝ), (∀ s ∈ U, ∀ i, s i ≠ 0) ∧
          ∀ s ∈ U, ∀ u v : Fin n → ℝ,
            (fderiv ℝ (fun t : Fin n → ℝ ↦ M.mulVec t⁻¹) s u) ⬝ᵥ v =
              u ⬝ᵥ (fderiv ℝ (fun t : Fin n → ℝ ↦ M.mulVec t⁻¹) s v) :=
  rfl

/-- Characterization of `IsMatrixUncurlingMetric`. -/
theorem isMatrixUncurlingMetric_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsMatrixUncurlingMetric M ↔
      M.IsSymm ∧
        ∃ U ∈ 𝓝 (1 : Fin n → ℝ), (∀ s ∈ U, ∀ i, s i ≠ 0) ∧
          ∀ s ∈ U, ∀ u v : Fin n → ℝ,
            (fderiv ℝ (fun t : Fin n → ℝ ↦ M.mulVec t⁻¹) s u) ⬝ᵥ v =
              u ⬝ᵥ (fderiv ℝ (fun t : Fin n → ℝ ↦ M.mulVec t⁻¹) s v) :=
  Iff.rfl

/-- Normalized matrix uncurling metric predicate on `Fin n → ℝ` with constant `c : ℝ`. -/
@[expose]
def IsNormalizedMatrixUncurlingMetric {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) : Prop :=
  IsMatrixUncurlingMetric M ∧ ∃ U ∈ 𝓝 (1 : Fin n → ℝ), ∀ s ∈ U, s ⬝ᵥ M.mulVec s⁻¹ = c

/-- Definitional unfolding of `IsNormalizedMatrixUncurlingMetric`. -/
theorem isNormalizedMatrixUncurlingMetric_def {n : ℕ} :
    IsNormalizedMatrixUncurlingMetric (n := n) = fun M c ↦
      IsMatrixUncurlingMetric M ∧ ∃ U ∈ 𝓝 (1 : Fin n → ℝ), ∀ s ∈ U, s ⬝ᵥ M.mulVec s⁻¹ = c :=
  rfl

/-- Characterization of `IsNormalizedMatrixUncurlingMetric`. -/
theorem isNormalizedMatrixUncurlingMetric_iff {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    IsNormalizedMatrixUncurlingMetric M c ↔
      IsMatrixUncurlingMetric M ∧ ∃ U ∈ 𝓝 (1 : Fin n → ℝ), ∀ s ∈ U, s ⬝ᵥ M.mulVec s⁻¹ = c :=
  Iff.rfl

/-- In the standard basis of `Fin n → ℝ`, the left-multiplication matrix of `s` is
`Matrix.diagonal s`. -/
theorem leftMulMatrix_pi_basisFun {n : ℕ} (s : Fin n → ℝ) :
    Algebra.leftMulMatrix (Pi.basisFun ℝ (Fin n)) s = Matrix.diagonal s := by
  ext i j
  simp only [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply, Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h]

/-- The algebra norm of `s : Fin n → ℝ` over `ℝ` equals the product of its coordinates. -/
theorem algebraNorm_pi_eq_prod {n : ℕ} (s : Fin n → ℝ) :
    Algebra.norm ℝ s = ∏ i, s i := by
  rw [Algebra.norm_eq_matrix_det (Pi.basisFun ℝ (Fin n)) s, leftMulMatrix_pi_basisFun,
    Matrix.det_diagonal]

private lemma isUnit_pi_real_iff {n : ℕ} (s : Fin n → ℝ) :
    IsUnit s ↔ ∀ i, s i ≠ 0 := by
  simp [Pi.isUnit_iff, isUnit_iff_ne_zero]

/-- The locus of vectors in `Fin n → ℝ` with all coordinates nonzero is open. -/
theorem isOpen_setOf_coord_ne_zero (n : ℕ) :
    IsOpen {s : Fin n → ℝ | ∀ i, s i ≠ 0} := by
  have heq : {s : Fin n → ℝ | ∀ i, s i ≠ 0} = ⋂ i : Fin n, {s : Fin n → ℝ | s i ≠ 0} := by
    ext s
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ (continuous_apply i).isOpen_preimage _ isOpen_ne

/-- On vectors with all coordinates nonzero, `Ring.inverse` agrees with coordinatewise
inversion. -/
theorem ringInverse_pi_eq_inv {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i ≠ 0) :
    Ring.inverse s = s⁻¹ := by
  have hu : IsUnit s := (isUnit_pi_real_iff s).mpr hs
  have hinv : Ring.inverse s = ((hu.unit⁻¹ : (Fin n → ℝ)ˣ) : Fin n → ℝ) :=
    Ring.inverse_unit hu.unit
  rw [hinv]
  ext i
  have h1 : (((hu.unit⁻¹ : (Fin n → ℝ)ˣ) : Fin n → ℝ) * s) i = 1 := congrFun hu.val_inv_mul i
  exact mul_right_cancel₀ (hs i) (h1.trans (by simp [inv_mul_cancel₀ (hs i)]))

/-- Fréchet derivative of coordinatewise inversion on `Fin n → ℝ` at a point with nonzero
coordinates. -/
theorem hasFDerivAt_pi_inv {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i ≠ 0) :
    HasFDerivAt (fun t : Fin n → ℝ ↦ t⁻¹)
      (Matrix.diagonal (fun i ↦ -((s i) ^ 2)⁻¹)).mulVecLin.toContinuousLinearMap s := by
  have hpi : HasFDerivAt (fun t : Fin n → ℝ ↦ fun i ↦ (t i)⁻¹)
      (ContinuousLinearMap.pi fun i ↦
        (-((s i) ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) s := by
    rw [hasFDerivAt_pi]
    intro i
    have hcoord : HasFDerivAt (fun t : Fin n → ℝ ↦ t i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) s :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
    have hinv := (hasDerivAt_inv (hs i)).comp_hasFDerivAt s hcoord
    convert hinv using 1
    ext u
    simp
  convert hpi using 1
  ext u i
  simp [Matrix.mulVec, Matrix.diagonal_apply, dotProduct]

/-- Fréchet derivative of `Ring.inverse` on `Fin n → ℝ` at a point with nonzero coordinates. -/
theorem hasFDerivAt_pi_ringInverse {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i ≠ 0) :
    HasFDerivAt (Ring.inverse : (Fin n → ℝ) → (Fin n → ℝ))
      (Matrix.diagonal (fun i ↦ -((s i) ^ 2)⁻¹)).mulVecLin.toContinuousLinearMap s := by
  refine (hasFDerivAt_pi_inv hs).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_setOf_coord_ne_zero n).mem_nhds hs] with t ht
  exact ringInverse_pi_eq_inv ht

/-- Evaluation of the Fréchet derivative of coordinatewise inversion via a diagonal matrix. -/
theorem fderiv_pi_inv_eq_diagonal_mulVec {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i ≠ 0)
    (u : Fin n → ℝ) :
    fderiv ℝ (fun t : Fin n → ℝ ↦ t⁻¹) s u =
      (Matrix.diagonal (fun i ↦ -((s i) ^ 2)⁻¹)).mulVec u := by
  rw [(hasFDerivAt_pi_inv hs).fderiv]
  rfl

/-- Every diagonal matrix `Matrix.diagonal d` is a matrix uncurling metric on `Fin n → ℝ`. -/
theorem isMatrixUncurlingMetric_diagonal {n : ℕ} (d : Fin n → ℝ) :
    IsMatrixUncurlingMetric (Matrix.diagonal d) := by
  refine ⟨Matrix.isSymm_diagonal d, {s : Fin n → ℝ | ∀ i, s i ≠ 0},
    (isOpen_setOf_coord_ne_zero n).mem_nhds (fun _ ↦ one_ne_zero), fun _ hs ↦ hs,
    fun s hs u v ↦ ?_⟩
  let Lmat : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (Matrix.diagonal d).mulVecLin.toContinuousLinearMap
  have hcomp : HasFDerivAt (fun t : Fin n → ℝ ↦ (Matrix.diagonal d).mulVec t⁻¹)
      (Lmat.comp (Matrix.diagonal (fun i ↦ -((s i) ^ 2)⁻¹)).mulVecLin.toContinuousLinearMap) s :=
    Lmat.hasFDerivAt.comp s (hasFDerivAt_pi_inv hs)
  rw [hcomp.fderiv]
  simp only [Lmat, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The identity matrix `1 : Matrix (Fin n) (Fin n) ℝ` is a matrix uncurling metric. -/
theorem isMatrixUncurlingMetric_one (n : ℕ) :
    IsMatrixUncurlingMetric (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simpa using isMatrixUncurlingMetric_diagonal (fun _ : Fin n ↦ (1 : ℝ))

private lemma dotProduct_mulVec_one_inv {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i ≠ 0) :
    s ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℝ).mulVec s⁻¹ = (n : ℝ) := by
  simp [Matrix.one_mulVec, dotProduct, mul_inv_cancel₀ (hs _)]

/-- The identity matrix `1 : Matrix (Fin n) (Fin n) ℝ` is a normalized matrix uncurling metric
with normalization constant `n`. -/
theorem isNormalizedMatrixUncurlingMetric_one (n : ℕ) :
    IsNormalizedMatrixUncurlingMetric (1 : Matrix (Fin n) (Fin n) ℝ) n := by
  refine ⟨isMatrixUncurlingMetric_one n, {s : Fin n → ℝ | ∀ i, s i ≠ 0},
    (isOpen_setOf_coord_ne_zero n).mem_nhds (fun _ ↦ one_ne_zero),
    fun _ hs ↦ dotProduct_mulVec_one_inv hs⟩

/-- The `2 × 2` swap matrix, which is symmetric yet fails the uncurling condition. -/
@[expose]
def swapMatrix2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1

/-- `swapMatrix2` is a symmetric matrix. -/
theorem isSymm_swapMatrix2 : swapMatrix2.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `swapMatrix2` is not a matrix uncurling metric. -/
theorem not_isMatrixUncurlingMetric_swapMatrix2 :
    ¬ IsMatrixUncurlingMetric swapMatrix2 := by
  rintro ⟨_, U, hU, hne, hsymm⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
  have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  let s : Fin 2 → ℝ := ![1, 1 + ε]
  have hs_mem : s ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ_pos]
    intro i
    fin_cases i <;> simp [s, abs_of_pos hε_pos, hε_lt, hδ_pos]
  have hs_ne : ∀ i, s i ≠ 0 := hne s hs_mem
  let Lswap : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := swapMatrix2.mulVecLin.toContinuousLinearMap
  have hcomp : HasFDerivAt (fun t : Fin 2 → ℝ ↦ swapMatrix2.mulVec t⁻¹)
      (Lswap.comp (Matrix.diagonal (fun i ↦ -((s i) ^ 2)⁻¹)).mulVecLin.toContinuousLinearMap) s :=
    Lswap.hasFDerivAt.comp s (hasFDerivAt_pi_inv hs_ne)
  have heq := hsymm s hs_mem ![1, 0] ![0, 1]
  rw [hcomp.fderiv] at heq
  simp only [Lswap, swapMatrix2, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, dotProduct, Fin.sum_univ_two,
    Matrix.mulVec, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, s] at heq
  norm_num at heq
  rcases heq with h0 | hneg <;> linarith

/-- Witness showing that symmetry of a matrix is strictly weaker than being a matrix uncurling
metric. -/
theorem exists_symmetric_not_isMatrixUncurlingMetric :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M.IsSymm ∧ ¬ IsMatrixUncurlingMetric M :=
  ⟨swapMatrix2, isSymm_swapMatrix2, not_isMatrixUncurlingMetric_swapMatrix2⟩

/-- Product of absolute values of coordinates on `Fin n → ℝ`. -/
@[expose]
def directSumAbsProd {n : ℕ} (s : Fin n → ℝ) : ℝ :=
  ∏ i, |s i|

/-- Definitional unfolding of `directSumAbsProd`. -/
theorem directSumAbsProd_def {n : ℕ} :
    directSumAbsProd (n := n) = fun s ↦ ∏ i, |s i| :=
  rfl

/-- Application rule for `directSumAbsProd`. -/
@[simp]
theorem directSumAbsProd_apply {n : ℕ} (s : Fin n → ℝ) :
    directSumAbsProd s = ∏ i, |s i| :=
  rfl

/-- The geometric mean `s ↦ (∏ i, |s i|) ^ ((n : ℝ)⁻¹)` on the direct-sum algebra `Fin n → ℝ`,
which defines an incomplete unital norm induced by the identity uncurling metric. -/
@[expose]
noncomputable def directSumGeomMean {n : ℕ} (s : Fin n → ℝ) : ℝ :=
  (∏ i, |s i|) ^ ((n : ℝ)⁻¹)

/-- Definitional unfolding of `directSumGeomMean`. -/
theorem directSumGeomMean_def {n : ℕ} :
    directSumGeomMean (n := n) = fun s ↦ (∏ i, |s i|) ^ ((n : ℝ)⁻¹) :=
  rfl

/-- Application rule for `directSumGeomMean`. -/
@[simp]
theorem directSumGeomMean_apply {n : ℕ} (s : Fin n → ℝ) :
    directSumGeomMean s = (∏ i, |s i|) ^ ((n : ℝ)⁻¹) :=
  rfl

/-- `directSumGeomMean` evaluates to `1` at the multiplicative identity `1 : Fin n → ℝ`. -/
theorem directSumGeomMean_one (n : ℕ) :
    directSumGeomMean (1 : Fin n → ℝ) = 1 := by
  simp

/-- `directSumGeomMean` is everywhere nonnegative. -/
theorem directSumGeomMean_nonneg {n : ℕ} (s : Fin n → ℝ) :
    0 ≤ directSumGeomMean s :=
  Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) _

/-- `directSumGeomMean` is strictly positive whenever all coordinates are nonzero. -/
theorem directSumGeomMean_pos {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i ≠ 0) :
    0 < directSumGeomMean s :=
  Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ abs_pos.mpr (hs i)) _

/-- `directSumGeomMean` is nonzero whenever all coordinates are nonzero. -/
theorem directSumGeomMean_ne_zero {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i ≠ 0) :
    directSumGeomMean s ≠ 0 :=
  (directSumGeomMean_pos hs).ne'

/-- Positive degree-`1` homogeneity of `directSumGeomMean` for `0 < n`. -/
theorem directSumGeomMean_smul_of_nonneg {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 ≤ α)
    (s : Fin n → ℝ) :
    directSumGeomMean (α • s) = α * directSumGeomMean s := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [directSumGeomMean_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hα,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Real.mul_rpow (pow_nonneg hα n) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _),
    ← Real.rpow_natCast, Real.rpow_rpow_inv hα hn_ne]

/-- Absolute homogeneity of `directSumGeomMean` under arbitrary real scaling for `0 < n`. -/
theorem directSumGeomMean_smul {n : ℕ} (hn : 0 < n) (α : ℝ) (s : Fin n → ℝ) :
    directSumGeomMean (α • s) = |α| * directSumGeomMean s := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [directSumGeomMean_apply, Pi.smul_apply, smul_eq_mul, abs_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Real.mul_rpow (pow_nonneg (abs_nonneg α) n)
    (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _),
    ← Real.rpow_natCast, Real.rpow_rpow_inv (abs_nonneg α) hn_ne]

/-- On `Fin n → ℝ`, `directSumGeomMean s` equals `|Algebra.norm ℝ s| ^ ((n : ℝ)⁻¹)`. -/
theorem abs_algebraNorm_pi_rpow_eq_directSumGeomMean {n : ℕ} (s : Fin n → ℝ) :
    |Algebra.norm ℝ s| ^ ((n : ℝ)⁻¹) = directSumGeomMean s := by
  rw [algebraNorm_pi_eq_prod, Finset.abs_prod, directSumGeomMean_apply]

private lemma hasDerivAt_abs_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ |y|) (x / |x|) x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have habs : |x| = -x := abs_of_neg hlt
    have hev : (fun y : ℝ ↦ |y|) =ᶠ[𝓝 x] fun y ↦ -y := by
      filter_upwards [gt_mem_nhds hlt] with y hy using abs_of_neg hy
    have hd : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
    convert hd.congr_of_eventuallyEq hev using 1
    rw [habs, div_neg, div_self hx]
  · exact (hx rfl).elim
  · have habs : |x| = x := abs_of_pos hgt
    have hev : (fun y : ℝ ↦ |y|) =ᶠ[𝓝 x] fun y ↦ y := by
      filter_upwards [lt_mem_nhds hgt] with y hy using abs_of_pos hy
    convert (hasDerivAt_id x).congr_of_eventuallyEq hev using 1
    rw [habs, div_self hx]

/-- Fréchet derivative of `directSumAbsProd` at a vector with all coordinates nonzero. -/
theorem hasFDerivAt_directSumAbsProd {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i ≠ 0) :
    HasFDerivAt directSumAbsProd
      (∑ i : Fin n, (directSumAbsProd s * (s i)⁻¹) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) s := by
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun t : Fin n → ℝ ↦ |t i|)
        ((s i / |s i|) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) s := by
    intro i _
    have h1 := (hasDerivAt_abs_of_ne_zero (hs i)).comp_hasFDerivAt s
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
    convert h1 using 1
    ext (u : Fin n → ℝ)
    simp
  have hprod := HasFDerivAt.finsetProd hcoord
  have heq_fderiv :
      (∑ i ∈ Finset.univ, (∏ j ∈ Finset.univ.erase i, |s j|) •
        ((s i / |s i|) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)) =
      ∑ i : Fin n, (directSumAbsProd s * (s i)⁻¹) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext (u : Fin n → ℝ)
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, directSumAbsProd_apply]
    have hsplit : (∏ j : Fin n, |s j|) = |s i| * ∏ j ∈ Finset.univ.erase i, |s j| :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ |s j|) (Finset.mem_univ i)).symm
    have habs_ne : |s i| ≠ 0 := abs_ne_zero.mpr (hs i)
    rw [hsplit]
    field_simp [habs_ne, hs i]
    rw [sq_abs]
  exact heq_fderiv ▸ hprod

/-- Logarithmic gradient identity for `directSumAbsProd`:
`(directSumAbsProd s)⁻¹ * fderiv ℝ directSumAbsProd s u = s⁻¹ ⬝ᵥ u`. -/
theorem logGrad_directSumAbsProd {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i ≠ 0)
    (u : Fin n → ℝ) :
    (directSumAbsProd s)⁻¹ * fderiv ℝ directSumAbsProd s u = s⁻¹ ⬝ᵥ u := by
  have hpos : 0 < directSumAbsProd s :=
    Finset.prod_pos fun i _ ↦ abs_pos.mpr (hs i)
  rw [(hasFDerivAt_directSumAbsProd hs).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, dotProduct, Pi.inv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Fréchet derivative of `directSumGeomMean` at a vector with all coordinates nonzero. -/
theorem hasFDerivAt_directSumGeomMean {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i ≠ 0) :
    HasFDerivAt directSumGeomMean
      (∑ i : Fin n, ((n : ℝ)⁻¹ * directSumGeomMean s * (s i)⁻¹) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) s := by
  have hpos : 0 < directSumAbsProd s :=
    Finset.prod_pos fun i _ ↦ abs_pos.mpr (hs i)
  have hrpow :=
    HasFDerivAt.rpow_const (hasFDerivAt_directSumAbsProd hs) (p := (n : ℝ)⁻¹) (Or.inl hpos.ne')
  have hrpow_sub :
      (∏ i : Fin n, |s i|) ^ ((n : ℝ)⁻¹ - 1) * (∏ i : Fin n, |s i|) =
        (∏ i : Fin n, |s i|) ^ ((n : ℝ)⁻¹) := by
    calc
      (∏ i : Fin n, |s i|) ^ ((n : ℝ)⁻¹ - 1) * (∏ i : Fin n, |s i|)
          = (∏ i : Fin n, |s i|) ^ (((n : ℝ)⁻¹ - 1) + 1) := by
            rw [← directSumAbsProd_apply, Real.rpow_add hpos, Real.rpow_one]
      _ = (∏ i : Fin n, |s i|) ^ ((n : ℝ)⁻¹) := by ring_nf
  have heq_fderiv :
      (((n : ℝ)⁻¹ * directSumAbsProd s ^ ((n : ℝ)⁻¹ - 1)) •
        ∑ i : Fin n, (directSumAbsProd s * (s i)⁻¹) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) =
      ∑ i : Fin n, ((n : ℝ)⁻¹ * directSumGeomMean s * (s i)⁻¹) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext (u : Fin n → ℝ)
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, directSumGeomMean_apply,
      directSumAbsProd_apply]
    calc
      (n : ℝ)⁻¹ * (∏ j, |s j|) ^ ((n : ℝ)⁻¹ - 1) * ((∏ j, |s j|) * (s i)⁻¹ * u i)
          = (n : ℝ)⁻¹ * ((∏ j, |s j|) ^ ((n : ℝ)⁻¹ - 1) * (∏ j, |s j|)) * (s i)⁻¹ * u i := by
            ring
      _ = (n : ℝ)⁻¹ * (∏ j, |s j|) ^ ((n : ℝ)⁻¹) * (s i)⁻¹ * u i := by
            rw [hrpow_sub]
  exact heq_fderiv ▸ hrpow

/-- Logarithmic gradient identity for `directSumGeomMean`:
`(directSumGeomMean s)⁻¹ * fderiv ℝ directSumGeomMean s u = (n : ℝ)⁻¹ * (s⁻¹ ⬝ᵥ u)`. -/
theorem logGrad_directSumGeomMean {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i ≠ 0)
    (u : Fin n → ℝ) :
    (directSumGeomMean s)⁻¹ * fderiv ℝ directSumGeomMean s u = (n : ℝ)⁻¹ * (s⁻¹ ⬝ᵥ u) := by
  have hpos : 0 < directSumGeomMean s := directSumGeomMean_pos hs
  rw [(hasFDerivAt_directSumGeomMean hs).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, dotProduct, Pi.inv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    (directSumGeomMean s)⁻¹ * ((n : ℝ)⁻¹ * directSumGeomMean s * (s i)⁻¹ * u i)
        = ((directSumGeomMean s)⁻¹ * directSumGeomMean s) * ((n : ℝ)⁻¹ * ((s i)⁻¹ * u i)) := by
          ring
    _ = (n : ℝ)⁻¹ * ((s i)⁻¹ * u i) := by
          rw [inv_mul_cancel₀ hpos.ne', one_mul]

/-- Degree-`(-1)` scaling equivariance of the logarithmic gradient of `directSumGeomMean` for
`α ≠ 0`. -/
theorem logGrad_directSumGeomMean_smul {n : ℕ} {s : Fin n → ℝ}
    (hs : ∀ i, s i ≠ 0) {α : ℝ} (hα : α ≠ 0) (u : Fin n → ℝ) :
    (directSumGeomMean (α • s))⁻¹ * fderiv ℝ directSumGeomMean (α • s) u =
      α⁻¹ * ((directSumGeomMean s)⁻¹ * fderiv ℝ directSumGeomMean s u) := by
  have hαs : ∀ i, (α • s) i ≠ 0 := fun i ↦ mul_ne_zero hα (hs i)
  rw [logGrad_directSumGeomMean hαs u, logGrad_directSumGeomMean hs u]
  simp only [dotProduct, Pi.inv_apply, Pi.smul_apply, smul_eq_mul, mul_inv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The affine unit-interval line segment `t ↦ (1 - t) • x + t • y` joining `x` to `y`. -/
@[expose]
def unitLineSegment {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) (t : ℝ) : E :=
  (1 - t) • x + t • y

/-- Definitional unfolding of `unitLineSegment`. -/
theorem unitLineSegment_def {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    unitLineSegment x y = fun t : ℝ ↦ (1 - t) • x + t • y :=
  rfl

/-- Application rule for `unitLineSegment`. -/
@[simp]
theorem unitLineSegment_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) (t : ℝ) :
    unitLineSegment x y t = (1 - t) • x + t • y :=
  rfl

/-- At `t = 0`, `unitLineSegment x y` evaluates to `x`. -/
theorem unitLineSegment_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    unitLineSegment x y 0 = x := by
  simp

/-- At `t = 1`, `unitLineSegment x y` evaluates to `y`. -/
theorem unitLineSegment_one {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    unitLineSegment x y 1 = y := by
  simp

private lemma continuousOn_finset_sum_univ {n : ℕ} {g : Fin n → ℝ → ℝ} {s : Set ℝ}
    (hg : ∀ i : Fin n, ContinuousOn (g i) s) :
    ContinuousOn (fun t ↦ ∑ i : Fin n, g i t) s := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a S ha ih =>
    have heq : (fun t ↦ ∑ i ∈ insert a S, g i t) = fun t ↦ g a t + ∑ i ∈ S, g i t := by
      ext t
      exact Finset.sum_insert ha
    rw [heq]
    exact (hg a).add ih

/-- Exponential path-integral recovery of `directSumGeomMean s` along any `C¹` curve `γ` in the
invertible locus of `Fin n → ℝ` joining `1` to `s`. -/
theorem exp_pathIntegral_eq_directSumGeomMean_of_contDiffOn {n : ℕ} {s : Fin n → ℝ}
    {γ : ℝ → Fin n → ℝ} (hγ_diff : ContDiffOn ℝ 1 γ (Set.Icc 0 1))
    (hγ0 : γ 0 = 1) (hγ1 : γ 1 = s)
    (hγ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, γ t i ≠ 0) :
    Real.exp ((n : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (γ t)⁻¹ ⬝ᵥ deriv γ t) =
      directSumGeomMean s := by
  let φ : (Fin n → ℝ) → ℝ := fun x ↦ Real.log (directSumGeomMean x)
  have hcont : ContinuousOn (φ ∘ γ) (Set.Icc 0 1) := by
    intro t ht
    have hpos : 0 < directSumGeomMean (γ t) := directSumGeomMean_pos (hγ_ne t ht)
    have hd : DifferentiableAt ℝ φ (γ t) :=
      ((hasFDerivAt_directSumGeomMean (hγ_ne t ht)).log hpos.ne').differentiableAt
    exact hd.continuousAt.continuousWithinAt.comp (hγ_diff.continuousOn t ht) (Set.mapsTo_univ _ _)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (φ ∘ γ) ((n : ℝ)⁻¹ * ((γ t)⁻¹ ⬝ᵥ deriv γ t)) t := by
    intro t ht
    have ht_cc := Set.Ioo_subset_Icc_self ht
    have hpos : 0 < directSumGeomMean (γ t) := directSumGeomMean_pos (hγ_ne t ht_cc)
    have hφ_at : HasFDerivAt φ
        ((directSumGeomMean (γ t))⁻¹ •
          ∑ i : Fin n, ((n : ℝ)⁻¹ * directSumGeomMean (γ t) * (γ t i)⁻¹) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) (γ t) :=
      (hasFDerivAt_directSumGeomMean (hγ_ne t ht_cc)).log hpos.ne'
    have hγ_at : DifferentiableAt ℝ γ t :=
      (hγ_diff.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero
    have hcomp := hφ_at.comp_hasDerivAt t hγ_at.hasDerivAt
    convert hcomp using 1
    simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, dotProduct, Pi.inv_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      (n : ℝ)⁻¹ * ((γ t i)⁻¹ * deriv γ t i)
          = ((directSumGeomMean (γ t))⁻¹ * directSumGeomMean (γ t)) *
              ((n : ℝ)⁻¹ * ((γ t i)⁻¹ * deriv γ t i)) := by
            rw [inv_mul_cancel₀ hpos.ne', one_mul]
      _ = (directSumGeomMean (γ t))⁻¹ *
            ((n : ℝ)⁻¹ * directSumGeomMean (γ t) * (γ t i)⁻¹ * deriv γ t i) := by
            ring
  have hint : IntervalIntegrable (fun t ↦ (n : ℝ)⁻¹ * ((γ t)⁻¹ ⬝ᵥ deriv γ t))
      MeasureTheory.volume 0 1 := by
    have hinv_cont : ContinuousOn (fun t ↦ (γ t)⁻¹) (Set.Icc 0 1) := by
      refine continuousOn_pi.mpr fun i ↦ ?_
      exact ((continuous_apply i).comp_continuousOn hγ_diff.continuousOn).inv₀
        fun t ht ↦ hγ_ne t ht i
    have hd_cont : ContinuousOn (derivWithin γ (Set.Icc 0 1)) (Set.Icc 0 1) := by
      have hfderiv := hγ_diff.continuousOn_fderivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
      exact (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (1 : ℝ)).continuous.comp_continuousOn hfderiv
    have hg_cont : ContinuousOn
        (fun t ↦ (n : ℝ)⁻¹ * ((γ t)⁻¹ ⬝ᵥ derivWithin γ (Set.Icc 0 1) t)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      refine continuousOn_const.mul (continuousOn_finset_sum_univ fun i ↦ ?_)
      exact ((continuous_apply i).comp_continuousOn hinv_cont).mul
        ((continuous_apply i).comp_continuousOn hd_cont)
    refine hg_cont.intervalIntegrable.congr_ae ?_
    rw [Set.uIoc_of_le zero_le_one, Filter.EventuallyEq,
      ← MeasureTheory.ae_restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hftc, Function.comp_apply, Function.comp_apply, hγ0, hγ1]
  have hs_ne : ∀ i, s i ≠ 0 := hγ1 ▸ hγ_ne 1 ⟨zero_le_one, le_rfl⟩
  simp only [φ, directSumGeomMean_one, Real.log_one, sub_zero,
    Real.exp_log (directSumGeomMean_pos hs_ne)]

/-- Euclidean-space formulation of exponential path-integral recovery on `EuclideanSpace ℝ (Fin n)`:
integrating the inner product against the coordinatewise inverse along any `C¹` path in the
invertible locus from `WithLp.toLp 2 1` to `s` recovers `directSumGeomMean (WithLp.ofLp s)`. -/
theorem exp_pathIntegral_eq_directSumGeomMean {n : ℕ} {s : EuclideanSpace ℝ (Fin n)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ_diff : ContDiffOn ℝ 1 γ (Set.Icc 0 1))
    (hγ0 : γ 0 = WithLp.toLp 2 (1 : Fin n → ℝ)) (hγ1 : γ 1 = s)
    (hγ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, WithLp.ofLp (γ t) i ≠ 0) :
    Real.exp ((n : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
      ⟪WithLp.toLp 2 (WithLp.ofLp (γ t))⁻¹, deriv γ t⟫_ℝ) =
      directSumGeomMean (WithLp.ofLp s) := by
  let ofLpCLM : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  let γ' : ℝ → Fin n → ℝ := fun t ↦ WithLp.ofLp (γ t)
  have hγ'_diff : ContDiffOn ℝ 1 γ' (Set.Icc 0 1) :=
    ofLpCLM.contDiff.comp_contDiffOn hγ_diff
  have hγ'0 : γ' 0 = 1 := by simp [γ', hγ0]
  have hγ'1 : γ' 1 = WithLp.ofLp s := by simp [γ', hγ1]
  have hint_eq :
      (∫ t in (0 : ℝ)..1, ⟪WithLp.toLp 2 (WithLp.ofLp (γ t))⁻¹, deriv γ t⟫_ℝ) =
        ∫ t in (0 : ℝ)..1, (γ' t)⁻¹ ⬝ᵥ deriv γ' t := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [MeasureTheory.Ioo_ae_eq_Ioc] with t hiff ht
    have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := hiff.mpr ht
    have hγ_at : DifferentiableAt ℝ γ t :=
      (hγ_diff.contDiffAt (Icc_mem_nhds ht_oo.1 ht_oo.2)).differentiableAt one_ne_zero
    have hderiv_eq : deriv γ' t = WithLp.ofLp (deriv γ t) := by
      have hcomp := ofLpCLM.hasFDerivAt.comp_hasDerivAt t hγ_at.hasDerivAt
      exact hcomp.deriv
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp, hderiv_eq,
      dotProduct_comm]
  rw [hint_eq]
  exact exp_pathIntegral_eq_directSumGeomMean_of_contDiffOn hγ'_diff hγ'0 hγ'1 hγ_ne

/-- Along the straight-line segment `unitLineSegment 1 s` from `1` to a strictly positive vector
`s : Fin n → ℝ`, the exponential path integral evaluates directly to `directSumGeomMean s`. -/
theorem exp_pathIntegral_unitLineSegment_eq_directSumGeomMean {n : ℕ} {s : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) :
    Real.exp ((n : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
      (unitLineSegment 1 s t)⁻¹ ⬝ᵥ deriv (unitLineSegment 1 s) t) =
      directSumGeomMean s := by
  have hdiff : ContDiffOn ℝ 1 (unitLineSegment (1 : Fin n → ℝ) s) (Set.Icc 0 1) := by
    refine ContDiff.contDiffOn ?_
    unfold unitLineSegment
    fun_prop
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, unitLineSegment (1 : Fin n → ℝ) s t i ≠ 0 := by
    intro t ht i
    simp only [unitLineSegment_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one]
    have hpos : 0 < (1 - t) + t * s i := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · norm_num
      · have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have h2 : 0 < t * s i := mul_pos ht0 (hs i)
        linarith
    exact hpos.ne'
  exact exp_pathIntegral_eq_directSumGeomMean_of_contDiffOn hdiff (unitLineSegment_zero 1 s)
    (unitLineSegment_one 1 s) hne

end InnerProductSpace
