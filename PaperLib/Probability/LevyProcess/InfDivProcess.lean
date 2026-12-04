module

public import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Measure.LevyConvergence

/-!
# Infinitely Divisible, Pure-Jump, and Gaussian Stationary Processes

Path-space laws of infinitely divisible, pure-jump ($\mathrm{ID}_p$), and centered Gaussian
processes on `G → ℝ`, together with:
1. Path-space predicates (`IsInfinitelyDivisibleLaw`, `IsPureJumpLaw`, `IsCenteredGaussianLaw`),
   basic implications, and finite-dimensional characteristic-function nonvanishing.
2. `exists_gaussian_conv_pureJump_law`: process-level Lévy–Khintchine decomposition into
   stationary centered Gaussian and pure-jump laws via `projectiveLimitExtension`, with
   `TendstoInMeasure` transfer.
3. `exists_shiftInvariant_levyMeasure_of_isPureJumpLaw`: Maruyama $\sigma$-finite
   left-shift-invariant Borel Lévy measure `ℓ` and constant drift `b : ℝ` for countable `G`.
4. Non-vacuity and separation witnesses on `ℤ → ℝ`.

## Main declarations

* `IsInfinitelyDivisibleLaw`, `isInfinitelyDivisibleLaw_def`, `isInfinitelyDivisibleLaw_iff`,
  `IsInfinitelyDivisibleLaw.charFun_finite_ne_zero`, `IsPureJumpLaw`, `isPureJumpLaw_def`,
  `isPureJumpLaw_iff`, `IsPureJumpLaw.isInfinitelyDivisibleLaw`, `IsCenteredGaussianLaw`,
  `isCenteredGaussianLaw_def`, `isCenteredGaussianLaw_iff`,
  `IsCenteredGaussianLaw.isInfinitelyDivisibleLaw`.
* `isInfinitelyDivisible_of_tendstoInMeasure`, `isPureJumpInfDiv_of_coord_marginals`,
  `IsInfinitelyDivisibleLaw.isPureJumpLaw_of_eval`.
* `exists_gaussian_conv_pureJump_law`, `exists_shiftInvariant_levyMeasure_of_isPureJumpLaw`.
* `isCenteredGaussianLaw_dirac_zero`, `isPureJumpLaw_dirac_zero`,
  `isInfinitelyDivisibleLaw_dirac_zero`, `isCenteredGaussianLaw_const_stdGaussian`,
  `isPureJumpLaw_const_compoundPoisson`, `not_isInfinitelyDivisibleLaw_symmBernoulli`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Path-space predicates and basic implications -/

section Predicates

variable {G : Type*}

private lemma measurable_toLp {d : ℕ} (gs : Fin d → G) :
    Measurable (fun (x : G → ℝ) ↦ WithLp.toLp 2 (fun i ↦ x (gs i))) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.measurable.comp
    (Measurable.of_eval fun i ↦ measurable_pi_apply (gs i))

private lemma isProbMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance

private lemma isInfinitelyDivisible_of_isGaussian {d : ℕ} {ν : Measure (Euc d)}
    [IsGaussian ν] : IsInfinitelyDivisible ν := by
  let m : Euc d := ∫ x, x ∂ν; let e := fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)
  let Q : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ covarianceBilin ν (e i) (e j)
  have hsym (i j : Fin d) : covarianceBilin ν (e j) (e i) = covarianceBilin ν (e i) (e j) := by
    simpa using (isPosSemidef_covarianceBilin (μ := ν)).eq (e j) (e i)
  have hQ_eq (u : Euc d) : covarianceBilin ν u u = u.ofLp ⬝ᵥ Q.mulVec u.ofLp := by
    have hu : u = ∑ i : Fin d, (u i) • e i := by
      ext k; simp [e, EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hu]
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, Q]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym i j]; ring
  have hQpsd : Q.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by simpa [Q] using hsym i j) fun v ↦ by
      have hv : star v ⬝ᵥ Q.mulVec v =
          covarianceBilin ν (WithLp.toLp 2 v) (WithLp.toLp 2 v) := by
        simpa [star_trivial] using (hQ_eq (WithLp.toLp 2 v)).symm
      exact hv ▸ (isPosSemidef_covarianceBilin (μ := ν)).nonneg (WithLp.toLp 2 v)
  have hν_eq : ν = multivariateGaussian m Q := Measure.ext_of_charFun (funext fun u ↦ by
    rw [IsGaussian.charFun_eq', charFun_multivariateGaussian hQpsd, hQ_eq u]; simp [m])
  exact hν_eq ▸ isInfinitelyDivisible_multivariateGaussian m hQpsd

/-- A probability measure $\mu$ on `G → ℝ` is *infinitely divisible* if every finite-dimensional
Euclidean marginal `WithLp.toLp 2 (fun i ↦ x (gs i))` is infinitely divisible. -/
def IsInfinitelyDivisibleLaw (μ : Measure (G → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (d : ℕ) (gs : Fin d → G),
    IsInfinitelyDivisible (μ.map (fun (x : G → ℝ) ↦ WithLp.toLp 2 (fun i ↦ x (gs i))))

/-- Defining equation for `ProbabilityTheory.IsInfinitelyDivisibleLaw`. -/
theorem isInfinitelyDivisibleLaw_def (μ : Measure (G → ℝ)) : IsInfinitelyDivisibleLaw μ ↔
    IsProbabilityMeasure μ ∧ ∀ (d : ℕ) (gs : Fin d → G),
      IsInfinitelyDivisible (μ.map fun x ↦ WithLp.toLp 2 (fun i ↦ x (gs i))) := Iff.rfl

@[simp, grind =]
theorem isInfinitelyDivisibleLaw_iff (μ : Measure (G → ℝ)) : IsInfinitelyDivisibleLaw μ ↔
    IsProbabilityMeasure μ ∧ ∀ (d : ℕ) (gs : Fin d → G),
      IsInfinitelyDivisible (μ.map fun x ↦ WithLp.toLp 2 (fun i ↦ x (gs i))) := Iff.rfl

/-- Every infinitely divisible path law is a probability measure. -/
theorem IsInfinitelyDivisibleLaw.isProbabilityMeasure {μ : Measure (G → ℝ)}
    (hμ : IsInfinitelyDivisibleLaw μ) : IsProbabilityMeasure μ := hμ.1

/-- Every finite-dimensional Euclidean marginal of an infinitely divisible law is infinitely
divisible. -/
theorem IsInfinitelyDivisibleLaw.isInfinitelyDivisible_map {μ : Measure (G → ℝ)}
    (hμ : IsInfinitelyDivisibleLaw μ) (d : ℕ) (gs : Fin d → G) :
    IsInfinitelyDivisible (μ.map (fun (x : G → ℝ) ↦ WithLp.toLp 2 (fun i ↦ x (gs i)))) := hμ.2 d gs

/-- Nonvanishing of the finite-dimensional characteristic function in `charFun` form. -/
theorem IsInfinitelyDivisibleLaw.charFun_map_ne_zero {μ : Measure (G → ℝ)}
    (hμ : IsInfinitelyDivisibleLaw μ) (d : ℕ) (gs : Fin d → G)
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (μ.map (fun (x : G → ℝ) ↦ WithLp.toLp 2 (fun i ↦ x (gs i)))) u ≠ 0 :=
  (hμ.isInfinitelyDivisible_map d gs).charFun_ne_zero u

/-- Every finite-dimensional characteristic function of an infinitely divisible path law is
nonzero. -/
theorem IsInfinitelyDivisibleLaw.charFun_finite_ne_zero {μ : Measure (G → ℝ)}
    (hμ : IsInfinitelyDivisibleLaw μ) (d : ℕ) (gs : Fin d → G) (t : Fin d → ℝ) :
    ∫ x, Complex.exp (Complex.I * ∑ i, t i * x (gs i)) ∂μ ≠ 0 := by
  have hchar : charFun (μ.map (fun (x : G → ℝ) ↦ WithLp.toLp 2 (fun i ↦ x (gs i))))
      (WithLp.toLp 2 t) = ∫ x, Complex.exp (Complex.I * ∑ i, t i * x (gs i)) ∂μ := by
    rw [charFun_apply, integral_map (measurable_toLp gs).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hinner : ⟪WithLp.toLp 2 (fun i ↦ x (gs i)), WithLp.toLp 2 t⟫ = ∑ i, t i * x (gs i) := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp
    dsimp only; rw [hinner, mul_comm, Complex.ofReal_sum, Finset.mul_sum]
  exact hchar ▸ hμ.charFun_map_ne_zero d gs (WithLp.toLp 2 t)

/-- A probability measure $\mu$ on `G → ℝ` is *pure-jump infinitely divisible* ($\mathrm{ID}_p$)
if every finite-dimensional Euclidean marginal is pure-jump infinitely divisible. -/
def IsPureJumpLaw (μ : Measure (G → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (d : ℕ) (gs : Fin d → G),
    IsPureJumpInfDiv (μ.map (fun (x : G → ℝ) ↦ WithLp.toLp 2 (fun i ↦ x (gs i))))

/-- Defining equation for `ProbabilityTheory.IsPureJumpLaw`. -/
theorem isPureJumpLaw_def (μ : Measure (G → ℝ)) : IsPureJumpLaw μ ↔
    IsProbabilityMeasure μ ∧ ∀ (d : ℕ) (gs : Fin d → G),
      IsPureJumpInfDiv (μ.map fun x ↦ WithLp.toLp 2 (fun i ↦ x (gs i))) := Iff.rfl

@[simp, grind =]
theorem isPureJumpLaw_iff (μ : Measure (G → ℝ)) : IsPureJumpLaw μ ↔
    IsProbabilityMeasure μ ∧ ∀ (d : ℕ) (gs : Fin d → G),
      IsPureJumpInfDiv (μ.map fun x ↦ WithLp.toLp 2 (fun i ↦ x (gs i))) := Iff.rfl

/-- Every pure-jump path law is a probability measure. -/
theorem IsPureJumpLaw.isProbabilityMeasure {μ : Measure (G → ℝ)} (hμ : IsPureJumpLaw μ) :
    IsProbabilityMeasure μ := hμ.1

/-- Every finite-dimensional Euclidean marginal of a pure-jump path law is pure-jump infinitely
divisible. -/
theorem IsPureJumpLaw.isPureJumpInfDiv_map {μ : Measure (G → ℝ)} (hμ : IsPureJumpLaw μ)
    (d : ℕ) (gs : Fin d → G) :
    IsPureJumpInfDiv (μ.map (fun (x : G → ℝ) ↦ WithLp.toLp 2 (fun i ↦ x (gs i)))) := hμ.2 d gs

/-- Every pure-jump path law is infinitely divisible. -/
theorem IsPureJumpLaw.isInfinitelyDivisibleLaw {μ : Measure (G → ℝ)} (hμ : IsPureJumpLaw μ) :
    IsInfinitelyDivisibleLaw μ := ⟨hμ.1, fun d gs ↦ (hμ.2 d gs).isInfinitelyDivisible⟩

/-- A probability measure $\mu$ on `G → ℝ` is a *centered Gaussian law* if every
finite-dimensional coordinate restriction has a Gaussian law and every coordinate has mean zero.
-/
def IsCenteredGaussianLaw (μ : Measure (G → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧
    (∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ) ∧ ∀ g : G, ∫ x, x g ∂μ = 0

/-- Defining equation for `ProbabilityTheory.IsCenteredGaussianLaw`. -/
theorem isCenteredGaussianLaw_def (μ : Measure (G → ℝ)) : IsCenteredGaussianLaw μ ↔
    IsProbabilityMeasure μ ∧ (∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ) ∧
      ∀ g : G, ∫ x, x g ∂μ = 0 := Iff.rfl

@[simp, grind =]
theorem isCenteredGaussianLaw_iff (μ : Measure (G → ℝ)) : IsCenteredGaussianLaw μ ↔
    IsProbabilityMeasure μ ∧ (∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ) ∧
      ∀ g : G, ∫ x, x g ∂μ = 0 := Iff.rfl

/-- Every centered Gaussian path law is a probability measure. -/
theorem IsCenteredGaussianLaw.isProbabilityMeasure {μ : Measure (G → ℝ)}
    (hμ : IsCenteredGaussianLaw μ) : IsProbabilityMeasure μ := hμ.1

/-- Every finite-dimensional restriction under a centered Gaussian path law has a Gaussian law. -/
theorem IsCenteredGaussianLaw.hasGaussianLaw {μ : Measure (G → ℝ)}
    (hμ : IsCenteredGaussianLaw μ) (F : Finset G) :
    HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ := hμ.2.1 F

/-- Every coordinate evaluation under a centered Gaussian path law has mean zero. -/
theorem IsCenteredGaussianLaw.integral_eval {μ : Measure (G → ℝ)}
    (hμ : IsCenteredGaussianLaw μ) (g : G) : ∫ x, x g ∂μ = 0 := hμ.2.2 g

/-- Every centered Gaussian path law is infinitely divisible. -/
theorem IsCenteredGaussianLaw.isInfinitelyDivisibleLaw {μ : Measure (G → ℝ)}
    (hμ : IsCenteredGaussianLaw μ) : IsInfinitelyDivisibleLaw μ := by
  classical
  refine ⟨hμ.1, fun d gs ↦ ?_⟩
  let F : Finset G := Finset.univ.image gs
  let L : (F → ℝ) →L[ℝ] Euc d :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin d ↦ ContinuousLinearMap.proj (R := ℝ)
        ⟨gs i, Finset.mem_image_of_mem gs (Finset.mem_univ i)⟩)
  have hL : (L ∘ fun (x : G → ℝ) (g : F) ↦ x g) =
      fun (x : G → ℝ) ↦ WithLp.toLp 2 (fun i ↦ x (gs i)) := by ext x i; simp [L]
  have : IsGaussian (μ.map (fun (x : G → ℝ) ↦ WithLp.toLp 2 (fun i ↦ x (gs i)))) :=
    (hL ▸ (hμ.hasGaussianLaw F).map L).isGaussian_map
  exact isInfinitelyDivisible_of_isGaussian

end Predicates

/-! ### Finite-dimensional Euclidean bridge helpers -/

section Helpers

variable {G : Type*}

private def equivFin (F : Finset G) : F ≃ Fin F.card :=
  (Fintype.equivFin F).trans (finCongr (Fintype.card_coe F))

private def toEucCLE (F : Finset G) : (F → ℝ) ≃L[ℝ] Euc F.card where
  toFun y := WithLp.toLp 2 (fun i ↦ y ((equivFin F).symm i))
  invFun z g := z (equivFin F g)
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  continuous_toFun :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin F.card ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  continuous_invFun := continuous_pi fun _ ↦ PiLp.continuous_apply 2 _ _

@[simp] private lemma toEucCLE_apply (F : Finset G) (y : F → ℝ) (i : Fin F.card) :
    toEucCLE F y i = y ((equivFin F).symm i) := rfl

@[simp] private lemma toEucCLE_symm_apply (F : Finset G) (z : Euc F.card) (g : F) :
    (toEucCLE F).symm z g = z (equivFin F g) := rfl

private def coordTuple (F : Finset G) : Fin F.card → G := fun i ↦ ((equivFin F).symm i).1

private lemma map_toEucCLE_restrict (μ : Measure (G → ℝ)) (F : Finset G) :
    (μ.map F.restrict).map (toEucCLE F) =
      μ.map (fun x ↦ WithLp.toLp 2 (fun i ↦ x (coordTuple F i))) := by
  rw [Measure.map_map (toEucCLE F).continuous.measurable (Finset.measurable_restrict F)]; rfl

private def restrictCLM {I J : Finset G} (hJI : J ⊆ I) : (I → ℝ) →L[ℝ] (J → ℝ) :=
  ContinuousLinearMap.pi fun j : J ↦ ContinuousLinearMap.proj (R := ℝ) ⟨j.1, hJI j.2⟩

private lemma map_restrict_clm (μ : Measure (G → ℝ)) {I J : Finset G} (hJI : J ⊆ I) :
    (μ.map I.restrict).map (restrictCLM hJI) = μ.map J.restrict := by
  rw [Measure.map_map (restrictCLM hJI).continuous.measurable (Finset.measurable_restrict I)]; rfl

private def shiftCLM [Group G] [DecidableEq G] (g : G) (F : Finset G) :
    (F.image (fun h ↦ g⁻¹ * h) → ℝ) →L[ℝ] (F → ℝ) :=
  ContinuousLinearMap.pi fun h : F ↦ ContinuousLinearMap.proj (R := ℝ)
    ⟨g⁻¹ * h.1, Finset.mem_image_of_mem (fun a ↦ g⁻¹ * a) h.2⟩

private lemma measurable_leftShift [Group G] (g : G) :
    Measurable (fun (x : G → ℝ) h ↦ x (g⁻¹ * h)) :=
  Measurable.of_eval fun h ↦ measurable_pi_apply (g⁻¹ * h)

private lemma map_restrict_leftShift [Group G] [DecidableEq G] (μ : Measure (G → ℝ))
    (g : G) (F : Finset G) :
    (μ.map (fun (x : G → ℝ) h ↦ x (g⁻¹ * h))).map F.restrict =
      (μ.map (F.image (fun h ↦ g⁻¹ * h)).restrict).map (shiftCLM g F) := by
  rw [Measure.map_map (Finset.measurable_restrict F) (measurable_leftShift g),
    Measure.map_map (shiftCLM g F).continuous.measurable (Finset.measurable_restrict _)]; rfl

private lemma triplet_map_linearMap_unique {d m : ℕ} {μd : Measure (Euc d)}
    {μm : Measure (Euc m)} (hd : IsInfinitelyDivisible μd) (hm : IsInfinitelyDivisible μm)
    (L : Euc d →ₗ[ℝ] Euc m) (hmap : μd.map L = μm) :
    (LevyTriplet.ofInfinitelyDivisible hd).mapLinear L = LevyTriplet.ofInfinitelyDivisible hm := by
  symm; refine ofInfinitelyDivisible_eq hm ?_
  rw [← levyKhintchineSemigroup_map_linearMap,
    levyKhintchineSemigroup_ofInfinitelyDivisible, hmap]

end Helpers

/-! ### Process Lévy–Khintchine decomposition -/

section ProcessDecomp

variable {G : Type*}

private def eucTriplet {μ : Measure (G → ℝ)} (hμ : IsInfinitelyDivisibleLaw μ)
    (F : Finset G) : LevyTriplet F.card :=
  LevyTriplet.ofInfinitelyDivisible (hμ.isInfinitelyDivisible_map F.card (coordTuple F))

private def pureJumpTriplet {μ : Measure (G → ℝ)} (hμ : IsInfinitelyDivisibleLaw μ)
    (F : Finset G) : LevyTriplet F.card :=
  ⟨(eucTriplet hμ F).drift, 0, Matrix.PosSemidef.zero,
    (eucTriplet hμ F).levyMeasure, (eucTriplet hμ F).isLevyMeasure⟩

private def gaussFamily {μ : Measure (G → ℝ)} (hμ : IsInfinitelyDivisibleLaw μ)
    (F : Finset G) : Measure (F → ℝ) :=
  (multivariateGaussian 0 (eucTriplet hμ F).cov).map (toEucCLE F).symm

private def pureJumpFamily {μ : Measure (G → ℝ)} (hμ : IsInfinitelyDivisibleLaw μ)
    (F : Finset G) : Measure (F → ℝ) :=
  (levyKhintchineSemigroup (pureJumpTriplet hμ F) 1).map (toEucCLE F).symm

private lemma isProbabilityMeasure_gaussFamily {μ : Measure (G → ℝ)}
    (hμ : IsInfinitelyDivisibleLaw μ) (F : Finset G) : IsProbabilityMeasure (gaussFamily hμ F) :=
  isProbMap (toEucCLE F).symm.continuous.measurable

private lemma isProbabilityMeasure_pureJumpFamily {μ : Measure (G → ℝ)}
    (hμ : IsInfinitelyDivisibleLaw μ) (F : Finset G) :
    IsProbabilityMeasure (pureJumpFamily hμ F) :=
  isProbMap (toEucCLE F).symm.continuous.measurable

private lemma gaussFamily_conv_pureJumpFamily {μ : Measure (G → ℝ)}
    (hμ : IsInfinitelyDivisibleLaw μ) (F : Finset G) :
    gaussFamily hμ F ∗ pureJumpFamily hμ F = μ.map F.restrict := by
  have := hμ.isProbabilityMeasure; let τ := eucTriplet hμ F
  have hadd :
      (LevyTriplet.gaussian 0 τ.cov τ.cov_posSemidef).add (pureJumpTriplet hμ F) = τ := by
    ext : 1 <;> simp [pureJumpTriplet, τ]
  have hgau1 : multivariateGaussian 0 τ.cov =
      levyKhintchineSemigroup (LevyTriplet.gaussian 0 τ.cov τ.cov_posSemidef) 1 := by
    simpa using (levyKhintchineSemigroup_gaussian 0 τ.cov τ.cov_posSemidef 1).symm
  have heuc : multivariateGaussian 0 τ.cov ∗ levyKhintchineSemigroup (pureJumpTriplet hμ F) 1 =
      (μ.map F.restrict).map (toEucCLE F) := by
    rw [hgau1, ← levyKhintchineSemigroup_add, hadd]; dsimp only [τ, eucTriplet]
    rw [levyKhintchineSemigroup_ofInfinitelyDivisible, map_toEucCLE_restrict]
  have hm := congrArg (Measure.map (toEucCLE F).symm.toContinuousLinearMap) heuc
  rw [Measure.map_conv_continuousLinearMap] at hm; simp only [ContinuousLinearEquiv.coe_coe] at hm
  rw [Measure.map_map (toEucCLE F).symm.continuous.measurable
    (toEucCLE F).continuous.measurable] at hm
  simpa [gaussFamily, pureJumpFamily, τ] using hm

private lemma eucTriplet_map_clm {μ : Measure (G → ℝ)} (hμ : IsInfinitelyDivisibleLaw μ)
    {I J : Finset G} (L : (I → ℝ) →L[ℝ] (J → ℝ))
    (hL : (μ.map I.restrict).map L = μ.map J.restrict) :
    (eucTriplet hμ I).mapLinear (((toEucCLE J).toContinuousLinearMap.comp
      (L.comp (toEucCLE I).symm.toContinuousLinearMap)).toLinearMap) = eucTriplet hμ J := by
  let Lc : Euc I.card →L[ℝ] Euc J.card :=
    (toEucCLE J).toContinuousLinearMap.comp (L.comp (toEucCLE I).symm.toContinuousLinearMap)
  have hmap_euc : ((μ.map I.restrict).map (toEucCLE I)).map Lc.toLinearMap =
      (μ.map J.restrict).map (toEucCLE J) := by
    change Measure.map (⇑Lc) ((μ.map I.restrict).map (toEucCLE I)) = _
    rw [Measure.map_map Lc.continuous.measurable (toEucCLE I).continuous.measurable,
      show (Lc : Euc I.card → Euc J.card) ∘ toEucCLE I = (toEucCLE J) ∘ L from by
        ext y i; simp [Lc],
      ← Measure.map_map (toEucCLE J).continuous.measurable L.continuous.measurable, hL]
  exact triplet_map_linearMap_unique (hμ.isInfinitelyDivisible_map I.card (coordTuple I))
    (hμ.isInfinitelyDivisible_map J.card (coordTuple J)) Lc.toLinearMap
    (by simpa [map_toEucCLE_restrict] using hmap_euc)

private lemma decompFamily_map_clm {μ : Measure (G → ℝ)} (hμ : IsInfinitelyDivisibleLaw μ)
    {I J : Finset G} (L : (I → ℝ) →L[ℝ] (J → ℝ))
    (hL : (μ.map I.restrict).map L = μ.map J.restrict) :
    (gaussFamily hμ I).map L = gaussFamily hμ J ∧
      (pureJumpFamily hμ I).map L = pureJumpFamily hμ J := by
  let Lc : Euc I.card →L[ℝ] Euc J.card :=
    (toEucCLE J).toContinuousLinearMap.comp (L.comp (toEucCLE I).symm.toContinuousLinearMap)
  let τI := eucTriplet hμ I; let τJ := eucTriplet hμ J
  have hτ_map : τI.mapLinear Lc.toLinearMap = τJ := eucTriplet_map_clm hμ L hL
  have hpull (m : Measure (Euc I.card)) :
      (m.map (toEucCLE I).symm).map L = (m.map Lc.toLinearMap).map (toEucCLE J).symm := by
    rw [Measure.map_map L.continuous.measurable (toEucCLE I).symm.continuous.measurable,
      show L ∘ (toEucCLE I).symm = (toEucCLE J).symm ∘ (Lc : Euc I.card → Euc J.card) from by
        ext z j; simp [Lc],
      ← Measure.map_map (toEucCLE J).symm.continuous.measurable Lc.continuous.measurable]; rfl
  constructor
  · rw [gaussFamily, hpull, gaussFamily]; congr 1
    have hgt : (LevyTriplet.gaussian 0 τI.cov τI.cov_posSemidef).mapLinear Lc.toLinearMap =
        LevyTriplet.gaussian 0 τJ.cov τJ.cov_posSemidef := by
      ext : 1 <;> [simp; simpa [τI, τJ] using congrArg LevyTriplet.cov hτ_map; simp]
    have hg (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef) :
        multivariateGaussian 0 Q = levyKhintchineSemigroup (LevyTriplet.gaussian 0 Q hQ) 1 := by
      simpa using (levyKhintchineSemigroup_gaussian 0 Q hQ 1).symm
    rw [hg _ _ τI.cov_posSemidef, levyKhintchineSemigroup_map_linearMap, hgt,
      ← hg _ _ τJ.cov_posSemidef]
  · rw [pureJumpFamily, hpull, pureJumpFamily, levyKhintchineSemigroup_map_linearMap]
    congr 2; ext : 1 <;>
      [simpa [pureJumpTriplet, τI, τJ] using congrArg LevyTriplet.drift hτ_map;
      simp [pureJumpTriplet];
      simpa [pureJumpTriplet, τI, τJ] using congrArg LevyTriplet.levyMeasure hτ_map]

private lemma isProjectiveMeasureFamily_gauss_pureJump {μ : Measure (G → ℝ)}
    (hμ : IsInfinitelyDivisibleLaw μ) :
    IsProjectiveMeasureFamily (α := fun _ ↦ ℝ) (gaussFamily hμ) ∧
      IsProjectiveMeasureFamily (α := fun _ ↦ ℝ) (pureJumpFamily hμ) :=
  have := hμ.isProbabilityMeasure
  ⟨fun _ _ hJI ↦ (decompFamily_map_clm hμ (restrictCLM hJI) (map_restrict_clm μ hJI)).1.symm,
    fun _ _ hJI ↦ (decompFamily_map_clm hμ (restrictCLM hJI) (map_restrict_clm μ hJI)).2.symm⟩

private lemma norm_cexp_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 * |θ| := by
  by_cases hθ : |θ| ≤ 1
  · have hsub := Complex.norm_exp_sub_one_sub_id_le (by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hθ : ‖(θ : ℂ) * Complex.I‖ ≤ 1)
    have h0 := norm_add_le (Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I)
      ((θ : ℂ) * Complex.I)
    simp only [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one] at h0 hsub; nlinarith [abs_nonneg θ]
  · have htri : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
    nlinarith [not_le.mp hθ]

private lemma tendsto_integral_norm_cexp_sub_one_of_tendstoInMeasure {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hYm : ∀ n, Measurable (Y n)) (hY : TendstoInMeasure P Y atTop (0 : Ω → ℝ)) (t : ℝ) :
    Tendsto (fun n ↦ ∫ ω, ‖Complex.exp ((t * Y n ω : ℝ) * Complex.I) - 1‖ ∂P) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; set δ : ℝ := min 1 (ε / (4 * (|t| + 1)))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (by
    simpa [Real.norm_eq_abs] using (tendstoInMeasure_iff_measureReal_norm.mp hY) δ
      (lt_min zero_lt_one (by positivity))) (ε / 4) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_lt : P.real {ω | δ ≤ |Y n ω|} < ε / 4 := by
    simpa [dist_zero_right, Real.norm_of_nonneg measureReal_nonneg] using hN n hn
  have hs : MeasurableSet {ω | δ ≤ |Y n ω|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet.preimage (hYm n)
  have hle2 (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
  have hint : Integrable (fun ω ↦ ‖Complex.exp ((t * Y n ω : ℝ) * Complex.I) - 1‖) P :=
    Integrable.of_bound (((by fun_prop : Continuous fun x : ℝ ↦
      ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖).measurable.comp
      ((measurable_const (a := t)).mul (hYm n))).aestronglyMeasurable) 2 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hle2 _)
  have h1 : ∫ ω in {ω | δ ≤ |Y n ω|}, ‖Complex.exp ((t * Y n ω : ℝ) * Complex.I) - 1‖ ∂P ≤
      2 * P.real {ω | δ ≤ |Y n ω|} :=
    (setIntegral_mono_on hint.integrableOn (integrableOn_const (C := (2 : ℝ)) (hs :=
      measure_ne_top _ _)) hs fun _ _ ↦ hle2 _).trans_eq (by
        rw [setIntegral_const, smul_eq_mul, mul_comm])
  have h2 : ∫ ω in {ω | δ ≤ |Y n ω|}ᶜ,
      ‖Complex.exp ((t * Y n ω : ℝ) * Complex.I) - 1‖ ∂P ≤ ε / 2 := by
    refine (setIntegral_mono_on hint.integrableOn (integrableOn_const (C := 2 * (|t| * δ))
      (hs := measure_ne_top _ _)) hs.compl fun ω hω ↦ (norm_cexp_mul_I_sub_one_le _).trans (by
        rw [abs_mul]; gcongr; exact (not_le.mp (by simpa using hω)).le)).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    refine (mul_le_of_le_one_right (by positivity) (by simp)).trans ?_
    calc 2 * (|t| * δ) ≤ 2 * (|t| * (ε / (4 * (|t| + 1)))) := by gcongr; exact min_le_right _ _
      _ = (|t| / (|t| + 1)) * (ε / 2) := by field_simp; ring
      _ ≤ 1 * (ε / 2) := by gcongr; exact (div_le_one (by positivity)).mpr (by linarith)
      _ = ε / 2 := one_mul _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
    ← integral_add_compl hs hint]; linarith

private lemma tendsto_charFun_one_of_tendstoInMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hYm : ∀ n, Measurable (Y n)) (hY : TendstoInMeasure P Y atTop (0 : Ω → ℝ)) (t : ℝ) :
    Tendsto (fun n ↦ charFun (P.map (Y n)) t) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_integral_norm_cexp_sub_one_of_tendstoInMeasure hYm hY t)
  rw [charFun_apply_real, integral_map (hYm n).aemeasurable (by fun_prop)]
  have hsub := integral_sub (Integrable.of_bound (((by fun_prop : Continuous fun x : ℝ ↦
    Complex.exp ((x : ℂ) * Complex.I)).measurable.comp
    ((measurable_const (a := t)).mul (hYm n))).aestronglyMeasurable) 1 (ae_of_all _ fun ω ↦ by
      dsimp only [Function.comp_apply, Pi.mul_apply]; rw [Complex.norm_exp_ofReal_mul_I]))
    (integrable_const (μ := P) (1 : ℂ))
  simp only [integral_const, probReal_univ, one_smul] at hsub
  simp_rw [← Complex.ofReal_mul]; exact hsub ▸ norm_integral_le_integral_norm _

/-- **Closure of infinite divisibility under convergence in measure**: if a sequence of
$\mathbb{R}^d$-valued random vectors with infinitely divisible laws converges in measure to a
measurable random vector `X₀`, then the law of `X₀` is infinitely divisible. -/
theorem isInfinitelyDivisible_of_tendstoInMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ n, Measurable (X n)) (hX₀m : Measurable X₀)
    (hID : ∀ n, IsInfinitelyDivisible (P.map (X n))) (hX : TendstoInMeasure P X atTop X₀) :
    IsInfinitelyDivisible (P.map X₀) := by
  have := isProbMap (μ := P) hX₀m; refine isInfinitelyDivisible_of_tendsto_charFun hID fun u ↦ ?_
  let Y : ℕ → Ω → ℝ := fun n ω ↦ ⟪X n ω - X₀ ω, u⟫
  have hYm (n : ℕ) : Measurable (Y n) :=
    (continuous_inner.comp (.prodMk continuous_id continuous_const)).measurable.comp
      ((hXm n).sub hX₀m)
  have hY : TendstoInMeasure P Y atTop (0 : Ω → ℝ) := by
    rw [tendstoInMeasure_iff_norm]; intro ε hε; by_cases hu : u = 0
    · simp [Y, hu, hε.not_ge]
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendstoInMeasure_iff_norm.mp hX) (ε / ‖u‖) (div_pos hε (norm_pos_iff.mpr hu)))
        (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ (div_le_iff₀ (norm_pos_iff.mpr hu)).mpr
          ((by simpa [Real.norm_eq_abs] using hω : ε ≤ |Y n ω|).trans (abs_real_inner_le_norm _ _))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_integral_norm_cexp_sub_one_of_tendstoInMeasure hYm hY 1)
  have hint (Z : Ω → Euc d) (hZm : Measurable Z) :
      Integrable (fun ω ↦ Complex.exp ((⟪Z ω, u⟫ : ℝ) * Complex.I)) P :=
    Integrable.of_bound ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_inner.comp (.prodMk continuous_id continuous_const))).mul
        continuous_const)).measurable.comp hZm).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  rw [charFun_apply, charFun_apply, integral_map (hXm n).aemeasurable (by fun_prop),
    integral_map hX₀m.aemeasurable (by fun_prop),
    ← integral_sub (hint (X n) (hXm n)) (hint X₀ hX₀m)]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
  dsimp only
  have hfac : Complex.exp ((⟪X n ω, u⟫ : ℝ) * Complex.I) -
        Complex.exp ((⟪X₀ ω, u⟫ : ℝ) * Complex.I) =
      Complex.exp ((⟪X₀ ω, u⟫ : ℝ) * Complex.I) *
        (Complex.exp ((1 * Y n ω : ℝ) * Complex.I) - 1) := by
    rw [one_mul, mul_sub, mul_one, ← Complex.exp_add]; congr 2
    simp only [Y, inner_sub_left, Complex.ofReal_sub]; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- An infinitely divisible probability measure on $\mathbb{R}^d$ whose one-dimensional coordinate
marginals are all pure-jump infinitely divisible is itself pure-jump infinitely divisible. -/
theorem isPureJumpInfDiv_of_coord_marginals {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsInfinitelyDivisible μ)
    (hcoord : ∀ j : Fin d,
      IsPureJumpInfDiv (μ.map (fun z ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ z j)))) :
    IsPureJumpInfDiv μ := by
  rw [isPureJumpInfDiv_iff_cov_eq_zero hμ]; let τ := LevyTriplet.ofInfinitelyDivisible hμ
  have hdiag (j : Fin d) : τ.cov j j = 0 := by
    let L : Euc d →ₗ[ℝ] Euc 1 :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toLinearMap.comp
        ((LinearMap.pi fun _ : Fin 1 ↦ LinearMap.proj (R := ℝ) j).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toLinearMap)
    have hτ := triplet_map_linearMap_unique hμ (hcoord j).isInfinitelyDivisible L rfl
    have hcov0 := (isPureJumpInfDiv_iff_cov_eq_zero (hcoord j).isInfinitelyDivisible).mp (hcoord j)
    simpa [L, Matrix.mul_apply, EuclideanSpace.single, Pi.single_apply] using
      congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0)
        ((congrArg LevyTriplet.cov hτ).trans hcov0)
  ext i j; change τ.cov i j = 0
  have hsym : τ.cov j i = τ.cov i j := by
    simpa using congrFun (congrFun τ.cov_posSemidef.isHermitian i) j
  let v : Fin d → ℝ := Pi.single i (1 : ℝ) + Pi.single j (-τ.cov i j)
  have hnn : 0 ≤ star v ⬝ᵥ τ.cov.mulVec v := τ.cov_posSemidef.dotProduct_mulVec_nonneg v
  have hexp : star v ⬝ᵥ τ.cov.mulVec v = -2 * τ.cov i j ^ 2 := by
    simp [v, dotProduct, Matrix.mulVec, Pi.single_apply, Finset.sum_add_distrib, add_mul, mul_add,
      hdiag i, hdiag j, hsym]; ring
  nlinarith

/-- An infinitely divisible path law on `G → ℝ` whose one-dimensional coordinate marginals are all
pure-jump infinitely divisible is a pure-jump path law. -/
theorem IsInfinitelyDivisibleLaw.isPureJumpLaw_of_eval {G : Type*} {μ : Measure (G → ℝ)}
    (hμ : IsInfinitelyDivisibleLaw μ)
    (heval : ∀ g : G,
      IsPureJumpInfDiv (μ.map (fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x g)))) :
    IsPureJumpLaw μ := by
  refine ⟨hμ.1, fun d gs ↦ isPureJumpInfDiv_of_coord_marginals (hμ.2 d gs) fun j ↦ ?_⟩
  have hm : Measurable (fun z : Euc d ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ z j)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.measurable.comp
      (Measurable.of_eval fun _ ↦ (PiLp.continuous_apply 2 _ j).measurable)
  rw [Measure.map_map hm (measurable_toLp gs)]; exact heval (gs j)

private lemma tendstoInMeasure_zero_of_tendsto_charFun_one {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hYm : ∀ n, Measurable (Y n))
    (hchar : ∀ t : ℝ, Tendsto (fun n ↦ charFun (P.map (Y n)) t) atTop (𝓝 1)) :
    TendstoInMeasure P Y atTop (0 : Ω → ℝ) := by
  have (n : ℕ) : IsProbabilityMeasure (P.map (Y n)) := isProbMap (hYm n)
  let μn : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨P.map (Y n), inferInstance⟩
  let μ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  have hweak : Tendsto μn atTop (𝓝 μ₀) := ProbabilityMeasure.tendsto_of_tendsto_charFun
    fun t ↦ by simpa [μn, μ₀, charFun_dirac] using hchar t
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  let f : BoundedContinuousFunction ℝ ℝ :=
    ⟨⟨fun y ↦ min 1 (|y| / ε), continuous_const.min (continuous_abs.div_const ε)⟩, 1,
      fun x y ↦ by
        have hnn (z : ℝ) : 0 ≤ min 1 (|z| / ε) :=
          le_min zero_le_one (div_nonneg (abs_nonneg _) hε.le)
        rw [Real.dist_eq, abs_sub_le_iff]
        exact ⟨by linarith [min_le_left (1 : ℝ) (|x| / ε), hnn y],
          by linarith [min_le_left (1 : ℝ) (|y| / ε), hnn x]⟩⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa [μ₀, f] using (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) f)
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  have hs : MeasurableSet {y : ℝ | ε ≤ |y|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  rw [show P.real {x | ε ≤ ‖Y n x - (0 : Ω → ℝ) x‖} = (P.map (Y n)).real {y : ℝ | ε ≤ |y|} from by
    simp [measureReal_def, Measure.map_apply (hYm n) hs]]
  calc (P.map (Y n)).real {y : ℝ | ε ≤ |y|}
      = ∫ y in {y : ℝ | ε ≤ |y|}, (1 : ℝ) ∂(P.map (Y n)) := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ y in {y : ℝ | ε ≤ |y|}, f y ∂(P.map (Y n)) :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
            (f.integrable _).integrableOn hs fun y h ↦ le_min le_rfl ((one_le_div hε).mpr h)
    _ ≤ ∫ y, f y ∂(P.map (Y n)) := setIntegral_le_integral (f.integrable _)
          (ae_of_all _ fun y ↦ le_min zero_le_one (div_nonneg (abs_nonneg _) hε.le))

private lemma measurable_add_pi {G : Type*} :
    Measurable (fun p : (G → ℝ) × (G → ℝ) ↦ fun g : G ↦ p.1 g + p.2 g) :=
  Measurable.of_eval fun g ↦
    ((measurable_pi_apply g).comp measurable_fst).add ((measurable_pi_apply g).comp measurable_snd)

private lemma separability_transfer {G : Type*} {μ μZ μP : Measure (G → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μP] (hZ_gauss : IsCenteredGaussianLaw μZ)
    (hconv : (μZ.prod μP).map (fun p g ↦ p.1 g + p.2 g) = μ) (s : ℕ → G) (g : G)
    (hsep : TendstoInMeasure μ (fun n x ↦ x (s n)) atTop (fun x ↦ x g)) :
    TendstoInMeasure μZ (fun n x ↦ x (s n)) atTop (fun x ↦ x g) ∧
      TendstoInMeasure μP (fun n x ↦ x (s n)) atTop (fun x ↦ x g) := by
  classical
  have := hZ_gauss.isProbabilityMeasure
  let Y : ℕ → (G → ℝ) → ℝ := fun n x ↦ x (s n) - x g
  have hYm (n : ℕ) : Measurable (Y n) := (measurable_pi_apply (s n)).sub (measurable_pi_apply g)
  have hμ_char : ∀ t : ℝ, Tendsto (fun n ↦ charFun (μ.map (Y n)) t) atTop (𝓝 1) :=
    tendsto_charFun_one_of_tendstoInMeasure hYm (by simpa [tendstoInMeasure_iff_norm, Y] using hsep)
  have hmul_char (n : ℕ) (t : ℝ) :
      charFun (μ.map (Y n)) t = charFun (μZ.map (Y n)) t * charFun (μP.map (Y n)) t := by
    have := isProbMap (μ := μZ) (hYm n); have := isProbMap (μ := μP) (hYm n)
    have hmap_conv : μ.map (Y n) = (μZ.map (Y n)) ∗ (μP.map (Y n)) := by
      conv_lhs => rw [← hconv]
      rw [Measure.map_map (hYm n) measurable_add_pi,
        show (Y n ∘ fun p : (G → ℝ) × (G → ℝ) ↦ fun h : G ↦ p.1 h + p.2 h) =
          (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map (Y n) (Y n) from by ext p; simp [Y]; ring,
        ← Measure.map_map measurable_add ((hYm n).prodMap (hYm n)),
        ← Measure.map_prod_map _ _ (hYm n) (hYm n)]; rfl
    rw [hmap_conv, charFun_conv]
  have hZ_gauss_Y (n : ℕ) : HasGaussianLaw (Y n) μZ := by
    let F : Finset G := {s n, g}
    let L : (F → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) ⟨s n, by simp [F]⟩ -
      ContinuousLinearMap.proj (R := ℝ) ⟨g, by simp [F]⟩
    exact (show Y n = L ∘ fun (x : G → ℝ) (h : F) ↦ x h from by ext x; simp [L, Y]) ▸
      (hZ_gauss.hasGaussianLaw F).map L
  let v : ℕ → ℝ≥0 := fun n ↦ Var[Y n; μZ].toNNReal
  have hZ_char (n : ℕ) (t : ℝ) :
      charFun (μZ.map (Y n)) t = Complex.exp (-(v n : ℂ) * (t : ℂ) ^ 2 / 2) := by
    have hint : ∫ x, Y n x ∂μZ = 0 := by
      rw [integral_sub (hZ_gauss.hasGaussianLaw {s n} |>.eval ⟨s n, by simp⟩).integrable
        (hZ_gauss.hasGaussianLaw {g} |>.eval ⟨g, by simp⟩).integrable,
        hZ_gauss.integral_eval (s n), hZ_gauss.integral_eval g, sub_zero]
    rw [(hZ_gauss_Y n).map_eq_gaussianReal, hint, charFun_gaussianReal]
    simp only [v, Complex.ofReal_zero, Real.coe_toNNReal', sup_of_le_left (variance_nonneg _ _)]
    congr 1; ring
  have hv_tend : Tendsto (fun n ↦ (v n : ℝ)) atTop (𝓝 0) := by
    have hexp_tend : Tendsto (fun n ↦ Real.exp (-(v n : ℝ) / 2)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using (hμ_char 1).norm)
        tendsto_const_nhds (fun n ↦ ?_)
        (fun n ↦ Real.exp_le_one_iff.mpr (by linarith [(v n).coe_nonneg]))
      have hnormZ : ‖charFun (μZ.map (Y n)) 1‖ = Real.exp (-(v n : ℝ) / 2) := by
        rw [hZ_char n 1, show -(v n : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2 =
          ((-(v n : ℝ) / 2 : ℝ) : ℂ) from by push_cast; ring, Complex.norm_exp_ofReal]
      have := isProbMap (μ := μP) (hYm n); rw [hmul_char n 1, norm_mul, hnormZ]
      exact mul_le_of_le_one_right (Real.exp_pos _).le
        (by simpa [probReal_univ] using norm_charFun_le (μ := μP.map (Y n)) 1)
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hexp_tend
    simp only [Function.comp_def, Real.log_exp, Real.log_one] at hlog
    rw [show (fun n ↦ (v n : ℝ)) = fun n ↦ -(2 * (-(v n : ℝ) / 2)) from by ext; ring]
    simpa using (hlog.const_mul 2).neg
  have hZ_char_tend (t : ℝ) : Tendsto (fun n ↦ charFun (μZ.map (Y n)) t) atTop (𝓝 1) := by
    simp_rw [hZ_char]; simpa [Function.comp_def] using ((by fun_prop : Continuous fun r : ℝ ↦
      Complex.exp (-(r : ℂ) * (t : ℂ) ^ 2 / 2)).tendsto 0).comp hv_tend
  have hP_char_tend (t : ℝ) : Tendsto (fun n ↦ charFun (μP.map (Y n)) t) atTop (𝓝 1) := by
    rw [show (fun n ↦ charFun (μP.map (Y n)) t) = fun n ↦ charFun (μ.map (Y n)) t /
        charFun (μZ.map (Y n)) t from by
      ext n; rw [hmul_char n t, mul_div_cancel_left₀ _ (hZ_char n t ▸ Complex.exp_ne_zero _)]]
    convert (hμ_char t).div (hZ_char_tend t) one_ne_zero using 1; simp
  exact ⟨by simpa [tendstoInMeasure_iff_norm, Y] using
      tendstoInMeasure_zero_of_tendsto_charFun_one hYm hZ_char_tend,
    by simpa [tendstoInMeasure_iff_norm, Y] using
      tendstoInMeasure_zero_of_tendsto_charFun_one hYm hP_char_tend⟩

/-- **Process-level Lévy–Khintchine decomposition**: for any group `G` and any stationary
infinitely divisible path law `μ` on `G → ℝ`, there exist stationary laws `μZ` (centered
Gaussian) and `μP` (pure-jump infinitely divisible) on `G → ℝ` such that `μ` is the
independent sum of `μZ` and `μP`, and any sequence converging in measure under `μ` also
converges in measure under both `μZ` and `μP`. -/
theorem exists_gaussian_conv_pureJump_law {G : Type*} [Group G]
    {μ : Measure (G → ℝ)} (hμ : IsInfinitelyDivisibleLaw μ)
    (hstat : ∀ g : G, MeasurePreserving (fun (x : G → ℝ) h ↦ x (g⁻¹ * h)) μ μ) :
    ∃ μZ μP : Measure (G → ℝ), IsCenteredGaussianLaw μZ ∧
      (∀ g : G, MeasurePreserving (fun (x : G → ℝ) h ↦ x (g⁻¹ * h)) μZ μZ) ∧
      IsPureJumpLaw μP ∧
      (∀ g : G, MeasurePreserving (fun (x : G → ℝ) h ↦ x (g⁻¹ * h)) μP μP) ∧
      (μZ.prod μP).map (fun p g ↦ p.1 g + p.2 g) = μ ∧
      ∀ (s : ℕ → G) (g : G),
        TendstoInMeasure μ (fun n x ↦ x (s n)) Filter.atTop (fun x ↦ x g) →
        TendstoInMeasure μZ (fun n x ↦ x (s n)) Filter.atTop (fun x ↦ x g) ∧
        TendstoInMeasure μP (fun n x ↦ x (s n)) Filter.atTop (fun x ↦ x g) := by
  classical
  have := hμ.isProbabilityMeasure; have := isProbabilityMeasure_gaussFamily hμ
  have := isProbabilityMeasure_pureJumpFamily hμ
  obtain ⟨hPF_Z, hPF_P⟩ := isProjectiveMeasureFamily_gauss_pureJump hμ
  let μZ : Measure (G → ℝ) := projectiveLimitExtension (gaussFamily hμ) hPF_Z
  let μP : Measure (G → ℝ) := projectiveLimitExtension (pureJumpFamily hμ) hPF_P
  have : IsProbabilityMeasure μZ := instIsProbabilityMeasureProjectiveLimit _ _
  have : IsProbabilityMeasure μP := instIsProbabilityMeasureProjectiveLimit _ _
  have hZ_gauss : IsCenteredGaussianLaw μZ := by
    refine ⟨inferInstance, fun F ↦ ⟨(Finset.measurable_restrict F).aemeasurable,
        (map_restrict_projectiveLimit _ hPF_Z F).symm ▸
          isGaussian_map (toEucCLE F).symm.toContinuousLinearMap⟩, fun g ↦ ?_⟩
    let F : Finset G := {g}; let g₀ : F := ⟨g, Finset.mem_singleton_self g⟩
    let L : Euc F.card →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) g₀).comp (toEucCLE F).symm.toContinuousLinearMap
    rw [show (fun x : G → ℝ ↦ x g) = fun x ↦ (fun y : F → ℝ ↦ y g₀) (F.restrict x) from rfl,
      ← integral_map (μ := μZ) (Finset.measurable_restrict F).aemeasurable
        (measurable_pi_apply g₀).aestronglyMeasurable,
      map_restrict_projectiveLimit, gaussFamily, integral_map
        (toEucCLE F).symm.continuous.measurable.aemeasurable
        (measurable_pi_apply g₀).aestronglyMeasurable]
    change ∫ z, L z ∂multivariateGaussian 0 (eucTriplet hμ F).cov = 0
    rw [L.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian, map_zero]
  have hP_pj : IsPureJumpLaw μP := by
    refine ⟨inferInstance, fun d gs ↦ ?_⟩; let F : Finset G := Finset.univ.image gs
    let L : Euc F.card →L[ℝ] Euc d :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.pi fun i : Fin d ↦ ContinuousLinearMap.proj (R := ℝ)
          ⟨gs i, Finset.mem_image_of_mem gs (Finset.mem_univ i)⟩).comp
          (toEucCLE F).symm.toContinuousLinearMap)
    have hmL : Measurable (L ∘ toEucCLE F) :=
      L.continuous.measurable.comp (toEucCLE F).continuous.measurable
    rw [show (fun (x : G → ℝ) ↦ WithLp.toLp 2 (fun i ↦ x (gs i))) =
          (L ∘ (toEucCLE F)) ∘ F.restrict from by ext x i; simp [L],
      ← Measure.map_map hmL (Finset.measurable_restrict F), map_restrict_projectiveLimit,
      pureJumpFamily, Measure.map_map hmL (toEucCLE F).symm.continuous.measurable,
      show ((L ∘ (toEucCLE F)) ∘ (toEucCLE F).symm) = (L : Euc F.card → Euc d) from by
        ext z i; simp]
    exact IsPureJumpInfDiv.map_linearMap ⟨pureJumpTriplet hμ F, rfl, rfl⟩ L.toLinearMap
  have hstat_ZP :
      (∀ g : G, MeasurePreserving (fun (x : G → ℝ) h ↦ x (g⁻¹ * h)) μZ μZ) ∧
      (∀ g : G, MeasurePreserving (fun (x : G → ℝ) h ↦ x (g⁻¹ * h)) μP μP) := by
    refine ⟨fun g ↦ ⟨measurable_leftShift g, projectiveLimit_eq_of_isProjectiveLimit hPF_Z
        fun F ↦ ?_⟩, fun g ↦ ⟨measurable_leftShift g, projectiveLimit_eq_of_isProjectiveLimit hPF_P
        fun F ↦ ?_⟩⟩ <;>
      have hμ_s : (μ.map (F.image (fun h ↦ g⁻¹ * h)).restrict).map (shiftCLM g F) =
          μ.map F.restrict := by rw [← map_restrict_leftShift, (hstat g).map_eq]
    · rw [map_restrict_leftShift, map_restrict_projectiveLimit]
      exact (decompFamily_map_clm hμ (shiftCLM g F) hμ_s).1
    · rw [map_restrict_leftShift, map_restrict_projectiveLimit]
      exact (decompFamily_map_clm hμ (shiftCLM g F) hμ_s).2
  have hconv : (μZ.prod μP).map (fun p g ↦ p.1 g + p.2 g) = μ := by
    refine IsProjectiveLimit.unique (P := fun F ↦ μ.map F.restrict) (fun F ↦ ?_) (fun _ ↦ rfl)
    rw [Measure.map_map (Finset.measurable_restrict F) measurable_add_pi,
      show F.restrict ∘ (fun p : (G → ℝ) × (G → ℝ) ↦ fun g : G ↦ p.1 g + p.2 g) =
          (fun q : (F → ℝ) × (F → ℝ) ↦ q.1 + q.2) ∘ Prod.map F.restrict F.restrict from rfl,
      ← Measure.map_map (g := fun q : (F → ℝ) × (F → ℝ) ↦ q.1 + q.2)
        (measurable_fst.add measurable_snd)
        ((Finset.measurable_restrict F).prodMap (Finset.measurable_restrict F)),
      ← Measure.map_prod_map _ _ (Finset.measurable_restrict F) (Finset.measurable_restrict F),
      map_restrict_projectiveLimit, map_restrict_projectiveLimit]
    exact gaussFamily_conv_pureJumpFamily hμ F
  exact ⟨μZ, μP, hZ_gauss, hstat_ZP.1, hP_pj, hstat_ZP.2, hconv,
    fun s g hsep ↦ separability_transfer hZ_gauss hconv s g hsep⟩

end ProcessDecomp

/-! ### Countable-group Maruyama Lévy measure construction -/

section MaruyamaMeasure

variable {G : Type*}

private lemma measurableSet_abs_gt {α : Type*} [MeasurableSpace α] (f : α → ℝ)
    (hf : Measurable f) (c : ℝ) : MeasurableSet {x : α | c < |f x|} :=
  (isOpen_lt continuous_const continuous_abs).measurableSet.preimage hf

private lemma measurableSet_disjointed {α : Type*} [MeasurableSpace α] {S : ℕ → Set α}
    (hS : ∀ n, MeasurableSet (S n)) (n : ℕ) : MeasurableSet (disjointed S n) := by
  rw [disjointed_eq_inter_compl]
  exact (hS n).inter (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ (hS m).compl)

private def pjLevyMeasure {μ : Measure (G → ℝ)} (hμ : IsPureJumpLaw μ) (F : Finset G) :
    Measure (F → ℝ) :=
  (eucTriplet hμ.isInfinitelyDivisibleLaw F).levyMeasure.map (toEucCLE F).symm

private lemma pjLevyMeasure_singleton_zero {μ : Measure (G → ℝ)} (hμ : IsPureJumpLaw μ)
    (F : Finset G) : pjLevyMeasure hμ F {0} = 0 := by
  rw [pjLevyMeasure, Measure.map_apply (toEucCLE F).symm.continuous.measurable
    (measurableSet_singleton 0),
    show (toEucCLE F).symm ⁻¹' {(0 : F → ℝ)} = {(0 : Euc F.card)} from by ext z; simp]
  exact (eucTriplet hμ.isInfinitelyDivisibleLaw F).isLevyMeasure.measure_singleton_zero

private lemma isFiniteMeasure_pjLevyMeasure_restrict {μ : Measure (G → ℝ)}
    (hμ : IsPureJumpLaw μ) (F : Finset G) (g : F) {ε : ℝ} (hε : 0 < ε) :
    IsFiniteMeasure ((pjLevyMeasure hμ F).restrict {y : F → ℝ | ε < |y g|}) := by
  refine ⟨?_⟩; rw [Measure.restrict_apply_univ, pjLevyMeasure,
    Measure.map_apply (toEucCLE F).symm.continuous.measurable
      (measurableSet_abs_gt _ (measurable_pi_apply g) ε)]
  refine (measure_mono fun z hz ↦ ?_).trans_lt
    ((eucTriplet hμ.isInfinitelyDivisibleLaw F).isLevyMeasure.measure_norm_ge_lt_top hε)
  have h1 : |z (equivFin F g)| ≤ ‖z‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (equivFin F g)
  exact (lt_of_lt_of_le (by simpa using hz) h1).le

private lemma pjLevyMeasure_map_clm {μ : Measure (G → ℝ)} (hμ : IsPureJumpLaw μ)
    {I J : Finset G} (L : (I → ℝ) →L[ℝ] (J → ℝ))
    (hL : (μ.map I.restrict).map L = μ.map J.restrict) :
    ((pjLevyMeasure hμ I).map L).restrict {(0 : J → ℝ)}ᶜ = pjLevyMeasure hμ J := by
  let Lc : Euc I.card →L[ℝ] Euc J.card :=
    (toEucCLE J).toContinuousLinearMap.comp (L.comp (toEucCLE I).symm.toContinuousLinearMap)
  have hτ := congrArg LevyTriplet.levyMeasure
    (eucTriplet_map_clm hμ.isInfinitelyDivisibleLaw L hL)
  simp only [LevyTriplet.mapLinear_levyMeasure] at hτ
  have hm := congrArg (Measure.map (toEucCLE J).symm) hτ
  change Measure.map (⇑(toEucCLE J).symm)
      ((Measure.map (⇑Lc) _).restrict {(0 : Euc J.card)}ᶜ) = _ at hm
  rw [← show (toEucCLE J).symm ⁻¹' {(0 : J → ℝ)}ᶜ = {(0 : Euc J.card)}ᶜ from by
      ext z; simp,
    ← Measure.restrict_map (toEucCLE J).symm.continuous.measurable
      (measurableSet_singleton _).compl,
    Measure.map_map (toEucCLE J).symm.continuous.measurable Lc.continuous.measurable,
    ← show L ∘ (toEucCLE I).symm =
        (toEucCLE J).symm ∘ (Lc : Euc I.card → Euc J.card) from by ext z j; simp [Lc],
    ← Measure.map_map L.continuous.measurable (toEucCLE I).symm.continuous.measurable] at hm
  exact hm

private lemma pjLevyMeasure_restrict_map_clm {μ : Measure (G → ℝ)} (hμ : IsPureJumpLaw μ)
    {I J : Finset G} (L : (I → ℝ) →L[ℝ] (J → ℝ))
    (hL : (μ.map I.restrict).map L = μ.map J.restrict)
    {S : Set (J → ℝ)} (hS : MeasurableSet S) (h0 : (0 : J → ℝ) ∉ S) :
    ((pjLevyMeasure hμ I).map L).restrict S = (pjLevyMeasure hμ J).restrict S := by
  have hsub : S ⊆ {(0 : J → ℝ)}ᶜ := fun y hy h ↦ h0 (h ▸ hy)
  rw [← pjLevyMeasure_map_clm hμ L hL, Measure.restrict_restrict hS, Set.inter_eq_left.mpr hsub]

private def truncCyl (g : G) (k : ℕ) : Set (G → ℝ) :=
  {x : G → ℝ | 1 / ((k : ℝ) + 1) < |x g|}

private lemma measurableSet_truncCyl (g : G) (k : ℕ) : MeasurableSet (truncCyl g k) :=
  measurableSet_abs_gt _ (measurable_pi_apply g) _

private lemma measurableSet_singleton_zero_pi [Countable G] :
    MeasurableSet ({(0 : G → ℝ)}) := by
  rw [show ({(0 : G → ℝ)}) = ⋂ g : G, (fun x : G → ℝ ↦ x g) ⁻¹' {0} from by
    ext x; simp [funext_iff]]
  exact MeasurableSet.iInter fun g ↦ (measurable_pi_apply g) (measurableSet_singleton 0)

private lemma iUnion_disjointed_truncCyl (e : ℕ → G × ℕ) (he : Function.Surjective e) :
    (⋃ n, disjointed (fun m ↦ truncCyl (e m).1 (e m).2) n) = {(0 : G → ℝ)}ᶜ := by
  rw [iUnion_disjointed]; ext x
  simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff, truncCyl, Set.mem_ofPred_eq]
  refine ⟨fun ⟨m, hm⟩ hx ↦ ?_, fun hx ↦ ?_⟩
  · subst hx; simp at hm; linarith [show (0 : ℝ) < 1 / (((e m).2 : ℝ) + 1) by positivity]
  · obtain ⟨g, hg⟩ : ∃ g : G, x g ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.mpr hg)
    obtain ⟨n, hn⟩ := he (g, k); exact ⟨n, by simpa [hn] using hk⟩

private def truncLevyFamily [DecidableEq G] {μ : Measure (G → ℝ)} (hμ : IsPureJumpLaw μ)
    (g : G) (k : ℕ) (F : Finset G) : Measure (F → ℝ) :=
  let Fp := insert g F
  ((pjLevyMeasure hμ Fp).restrict
    {y : Fp → ℝ | 1 / ((k : ℝ) + 1) < |y ⟨g, Finset.mem_insert_self g F⟩|}).map
    (restrictCLM (Finset.subset_insert g F))

private lemma isFiniteMeasure_truncLevyFamily [DecidableEq G] {μ : Measure (G → ℝ)}
    (hμ : IsPureJumpLaw μ) (g : G) (k : ℕ) (F : Finset G) :
    IsFiniteMeasure (truncLevyFamily hμ g k F) :=
  have := isFiniteMeasure_pjLevyMeasure_restrict hμ (insert g F)
    ⟨g, Finset.mem_insert_self g F⟩ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
  Measure.isFiniteMeasure_map _ _

private lemma truncLevyFamily_of_mem [DecidableEq G] {μ : Measure (G → ℝ)}
    (hμ : IsPureJumpLaw μ) {g : G} {F : Finset G} (hg : g ∈ F) (k : ℕ) :
    truncLevyFamily hμ g k F =
      (pjLevyMeasure hμ F).restrict {y : F → ℝ | 1 / ((k : ℝ) + 1) < |y ⟨g, hg⟩|} := by
  have := hμ.isProbabilityMeasure; let Fp := insert g F
  let L := restrictCLM (Finset.subset_insert g F)
  let S : Set (F → ℝ) := {y : F → ℝ | 1 / ((k : ℝ) + 1) < |y ⟨g, hg⟩|}
  have hS : MeasurableSet S := measurableSet_abs_gt _ (measurable_pi_apply (⟨g, hg⟩ : F)) _
  have h0 : (0 : F → ℝ) ∉ S := by
    simp only [S, Set.mem_ofPred_eq, Pi.zero_apply, abs_zero, not_lt]; positivity
  change ((pjLevyMeasure hμ Fp).restrict (L ⁻¹' S)).map L = _
  rw [← Measure.restrict_map L.continuous.measurable hS,
    pjLevyMeasure_restrict_map_clm hμ L (map_restrict_clm μ _) hS h0]

private lemma isProjectiveMeasureFamily_truncLevyFamily [DecidableEq G] {μ : Measure (G → ℝ)}
    (hμ : IsPureJumpLaw μ) (g : G) (k : ℕ) :
    IsProjectiveMeasureFamily (α := fun _ ↦ ℝ) (truncLevyFamily hμ g k) := by
  have := hμ.isProbabilityMeasure; intro I J hJI
  let Ip := insert g I; let Jp := insert g J
  let L := restrictCLM (Finset.insert_subset_insert g hJI)
  let SI : Set (Ip → ℝ) := {y | 1 / ((k : ℝ) + 1) < |y ⟨g, Finset.mem_insert_self g I⟩|}
  let SJ : Set (Jp → ℝ) := {y | 1 / ((k : ℝ) + 1) < |y ⟨g, Finset.mem_insert_self g J⟩|}
  have hSJ : MeasurableSet SJ :=
    measurableSet_abs_gt _ (measurable_pi_apply (⟨g, Finset.mem_insert_self g J⟩ : Jp)) _
  have h0 : (0 : Jp → ℝ) ∉ SJ := by
    simp only [SJ, Set.mem_ofPred_eq, Pi.zero_apply, abs_zero, not_lt]; positivity
  let rI := restrictCLM (Finset.subset_insert g I); let rJ := restrictCLM (Finset.subset_insert g J)
  rw [truncLevyFamily, truncLevyFamily]
  change ((pjLevyMeasure hμ Jp).restrict SJ).map rJ =
    (((pjLevyMeasure hμ Ip).restrict SI).map rI).map (Finset.restrict₂ (π := fun _ ↦ ℝ) hJI)
  dsimp only [Ip, Jp] at *
  rw [Measure.map_map (Finset.measurable_restrict₂ (X := fun _ ↦ ℝ) hJI)
      rI.continuous.measurable,
    show (Finset.restrict₂ (π := fun _ ↦ ℝ) hJI) ∘ rI = rJ ∘ L from rfl,
    ← Measure.map_map rJ.continuous.measurable L.continuous.measurable,
    show SI = L ⁻¹' SJ from rfl, ← Measure.restrict_map L.continuous.measurable hSJ,
    pjLevyMeasure_restrict_map_clm hμ L (map_restrict_clm μ _) hSJ h0]

private def truncMeasure [DecidableEq G] {μ : Measure (G → ℝ)} (hμ : IsPureJumpLaw μ)
    (g : G) (k : ℕ) : Measure (G → ℝ) :=
  have := isFiniteMeasure_truncLevyFamily hμ g k
  projectiveLimitExtension (truncLevyFamily hμ g k)
    (isProjectiveMeasureFamily_truncLevyFamily hμ g k)

private def maruyamaPiece [DecidableEq G] {μ : Measure (G → ℝ)} (hμ : IsPureJumpLaw μ)
    (e : ℕ → G × ℕ) (n : ℕ) : Measure (G → ℝ) :=
  (truncMeasure hμ (e n).1 (e n).2).restrict (disjointed (fun m ↦ truncCyl (e m).1 (e m).2) n)

private def maruyamaMeasure [DecidableEq G] {μ : Measure (G → ℝ)} (hμ : IsPureJumpLaw μ)
    (e : ℕ → G × ℕ) : Measure (G → ℝ) := Measure.sum (maruyamaPiece hμ e)

private lemma maruyamaMeasure_singleton_zero [DecidableEq G] [Countable G]
    {μ : Measure (G → ℝ)} (hμ : IsPureJumpLaw μ) (e : ℕ → G × ℕ) :
    maruyamaMeasure hμ e {0} = 0 := by
  rw [maruyamaMeasure, Measure.sum_apply _ measurableSet_singleton_zero_pi, tsum_eq_zero_iff]
  intro n
  have h0n : (0 : G → ℝ) ∉ disjointed (fun m ↦ truncCyl (e m).1 (e m).2) n := fun h ↦ by
    have hV := disjointed_subset (fun m ↦ truncCyl (e m).1 (e m).2) n h
    simp [truncCyl] at hV; linarith [show (0 : ℝ) < 1 / (((e n).2 : ℝ) + 1) by positivity]
  rw [maruyamaPiece, Measure.restrict_apply measurableSet_singleton_zero_pi,
    show {(0 : G → ℝ)} ∩ disjointed (fun m ↦ truncCyl (e m).1 (e m).2) n = ∅ from by
      ext x; simp [h0n], measure_empty]

private lemma sigmaFinite_maruyamaMeasure [DecidableEq G] [Countable G]
    {μ : Measure (G → ℝ)} (hμ : IsPureJumpLaw μ) (e : ℕ → G × ℕ)
    (he : Function.Surjective e) : SigmaFinite (maruyamaMeasure hμ e) := by
  let D := disjointed (fun m ↦ truncCyl (e m).1 (e m).2)
  refine Measure.sigmaFinite_of_countable (S := insert {0} (Set.range D))
    ((Set.countable_range D).insert _) (fun s hs ↦ ?_) ?_
  · rcases hs with rfl | ⟨n, rfl⟩
    · simp [maruyamaMeasure_singleton_zero hμ e]
    · have hDn := measurableSet_disjointed (fun m ↦ measurableSet_truncCyl (e m).1 (e m).2) n
      rw [maruyamaMeasure, Measure.sum_apply _ hDn, tsum_eq_single n fun m hmn ↦ by
          rw [maruyamaPiece, Measure.restrict_apply hDn, (disjoint_disjointed _ hmn.symm).inter_eq,
            measure_empty], maruyamaPiece, Measure.restrict_apply hDn, Set.inter_self]
      have := isFiniteMeasure_truncLevyFamily hμ (e n).1 (e n).2
      have : IsFiniteMeasure (truncMeasure hμ (e n).1 (e n).2) :=
        instIsFiniteMeasureProjectiveLimit _ _
      exact measure_lt_top _ _
  · ext x; simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_range, Set.mem_univ, iff_true]
    by_cases hx : x = 0
    · exact ⟨{0}, Or.inl rfl, hx⟩
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (by rwa [iUnion_disjointed_truncCyl e he])
      exact ⟨D m, Or.inr ⟨m, rfl⟩, hm⟩

private lemma maruyamaMeasure_map_restrict_cyl [DecidableEq G] {μ : Measure (G → ℝ)}
    (hμ : IsPureJumpLaw μ) (e : ℕ → G × ℕ) (he : Function.Surjective e)
    (F : Finset G) (g₀ : F) (k₀ : ℕ) {A : Set (F → ℝ)} (hA : MeasurableSet A)
    (hA_sub : A ⊆ {y : F → ℝ | 1 / ((k₀ : ℝ) + 1) < |y g₀|}) :
    maruyamaMeasure hμ e (F.restrict ⁻¹' A) = pjLevyMeasure hμ F A := by
  classical
  let V : ℕ → Set (G → ℝ) := fun m ↦ truncCyl (e m).1 (e m).2; let D := disjointed V
  obtain ⟨n₀, hn₀⟩ := he (g₀.1, k₀)
  let Fbig : Finset G := F ∪ (Finset.range (n₀ + 1)).image (fun m ↦ (e m).1)
  have hmem (m : ℕ) (hm : m ≤ n₀) : (e m).1 ∈ Fbig := Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
  let VF : ℕ → Set (Fbig → ℝ) := fun m ↦ if h : (e m).1 ∈ Fbig then
    {y : Fbig → ℝ | 1 / (((e m).2 : ℝ) + 1) < |y ⟨(e m).1, h⟩|} else ∅
  let DF := disjointed VF
  have hDF_meas : ∀ n, MeasurableSet (DF n) := measurableSet_disjointed fun m ↦ by
    dsimp only [VF]; split_ifs with h
    · exact measurableSet_abs_gt _ (measurable_pi_apply (⟨(e m).1, h⟩ : Fbig)) _
    · exact MeasurableSet.empty
  have hVF_pre (m : ℕ) (hm : m ≤ n₀) : Fbig.restrict ⁻¹' (VF m) = V m := by
    ext x; simp only [VF, hmem m hm, ↓reduceDIte, Set.mem_preimage, Set.mem_ofPred_eq, V,
      truncCyl]; rfl
  have hDF_pre (n : ℕ) (hn : n ≤ n₀) : Fbig.restrict ⁻¹' (DF n) = D n := by
    ext x; simp only [DF, D, disjointed_eq_inter_compl, Set.mem_preimage, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff]
    rw [← Set.mem_preimage, hVF_pre n hn]
    exact and_congr Iff.rfl (forall₂_congr fun m hm ↦ by
      rw [← Set.mem_preimage, hVF_pre m (hm.le.trans hn)])
  rw [maruyamaMeasure, Measure.sum_apply _ ((Finset.measurable_restrict F) hA),
    tsum_eq_sum fun n hn ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff] at hn
      rw [maruyamaPiece, Measure.restrict_apply ((Finset.measurable_restrict F) hA),
        show F.restrict ⁻¹' A ∩ D n = ∅ from by
          ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hxA hxD; dsimp only [D] at hxD; rw [disjointed_eq_inter_compl] at hxD
          exact Set.mem_iInter.mp (Set.mem_iInter.mp hxD.2 n₀) (Nat.lt_of_not_le hn)
            (by simpa [V, truncCyl, hn₀] using hA_sub hxA), measure_empty]]
  let A_big : Set (Fbig → ℝ) := restrictCLM Finset.subset_union_left ⁻¹' A
  have hA_big : MeasurableSet A_big :=
    (restrictCLM Finset.subset_union_left).continuous.measurable hA
  have hterm (n : ℕ) (hn : n ∈ Finset.range (n₀ + 1)) :
      maruyamaPiece hμ e n (F.restrict ⁻¹' A) = pjLevyMeasure hμ Fbig (A_big ∩ DF n) := by
    have hle : n ≤ n₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have := isFiniteMeasure_truncLevyFamily hμ (e n).1 (e n).2
    rw [maruyamaPiece, Measure.restrict_apply ((Finset.measurable_restrict F) hA),
      show F.restrict ⁻¹' A ∩ D n = Fbig.restrict ⁻¹' (A_big ∩ DF n) from by
        rw [← hDF_pre n hle]; rfl,
      ← Measure.map_apply (Finset.measurable_restrict Fbig) (hA_big.inter (hDF_meas n))]
    change (projectiveLimitExtension (α := fun _ ↦ ℝ) (truncLevyFamily hμ (e n).1 (e n).2) _).map
        Fbig.restrict _ = _
    rw [map_restrict_projectiveLimit, truncLevyFamily_of_mem hμ (hmem n hle) (e n).2,
      Measure.restrict_apply (hA_big.inter (hDF_meas n)), Set.inter_eq_left.mpr
        (Set.inter_subset_right.trans ((disjointed_subset VF n).trans (by simp [VF, hmem n hle])))]
  rw [Finset.sum_congr rfl hterm, ← measure_biUnion_finset (fun _ _ _ _ hij ↦
      (disjoint_disjointed VF hij).mono Set.inter_subset_right Set.inter_subset_right)
    fun n _ ↦ hA_big.inter (hDF_meas n)]
  have hcover : (⋃ n ∈ Finset.range (n₀ + 1), A_big ∩ DF n) = A_big := by
    ext y; refine ⟨fun hy ↦ by
      simp only [Set.mem_iUnion, Set.mem_inter_iff] at hy; exact hy.choose_spec.choose_spec.1,
      fun hy ↦ ?_⟩
    let s := (Finset.range (n₀ + 1)).filter fun m ↦ y ∈ VF m
    have hs_ne : s.Nonempty := ⟨n₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_self n₀), by
        simp only [VF, hmem n₀ le_rfl, ↓reduceDIte]; simpa [hn₀, A_big, restrictCLM] using
          hA_sub hy⟩⟩
    let m₀ := s.min' hs_ne; have hm₀ := Finset.mem_filter.mp (s.min'_mem hs_ne)
    have hm₀_le : m₀ ≤ n₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₀.1)
    refine Set.mem_iUnion₂.mpr ⟨m₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hm₀_le), hy, ?_⟩
    dsimp only [DF]; rw [disjointed_eq_inter_compl]
    exact ⟨hm₀.2, Set.mem_iInter₂.mpr fun m hm hnot ↦ absurd (s.min'_le m (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hm.le.trans hm₀_le)), hnot⟩)) (not_le.mpr hm)⟩
  have h0A : (0 : F → ℝ) ∉ A := fun h0 ↦ by
    have := hA_sub h0; simp at this; linarith [show (0 : ℝ) < 1 / ((k₀ : ℝ) + 1) by positivity]
  have := hμ.isProbabilityMeasure; rw [hcover]
  simpa [A_big, Measure.restrict_apply hA, Set.inter_self,
    Measure.map_apply (restrictCLM Finset.subset_union_left).continuous.measurable hA] using
    congrArg (fun m : Measure (F → ℝ) ↦ m A) (pjLevyMeasure_restrict_map_clm hμ
      (restrictCLM Finset.subset_union_left) (map_restrict_clm μ _) hA h0A)

private lemma maruyamaMeasure_map_restrict [DecidableEq G] {μ : Measure (G → ℝ)}
    (hμ : IsPureJumpLaw μ) (e : ℕ → G × ℕ) (he : Function.Surjective e) (F : Finset G) :
    ((maruyamaMeasure hμ e).map F.restrict).restrict {(0 : F → ℝ)}ᶜ = pjLevyMeasure hμ F := by
  by_cases hF : F.Nonempty
  · have : Nonempty F := ⟨hF.choose, hF.choose_spec⟩
    obtain ⟨f, hf⟩ := exists_surjective_nat (F × ℕ)
    let W : ℕ → Set (F → ℝ) := fun m ↦ {y : F → ℝ | 1 / (((f m).2 : ℝ) + 1) < |y (f m).1|}
    let E := disjointed W
    have hE_meas (m : ℕ) : MeasurableSet (E m) :=
      measurableSet_disjointed (fun k ↦ measurableSet_abs_gt _ (measurable_pi_apply (f k).1) _) m
    have hE_union : (⋃ m, E m) = {(0 : F → ℝ)}ᶜ := by
      dsimp only [E]; rw [iUnion_disjointed]
      ext y; simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff, W]
      refine ⟨fun ⟨m, hm⟩ hy0 ↦ ?_, fun hy ↦ ?_⟩
      · subst hy0; simp at hm; linarith [show (0 : ℝ) < 1 / (((f m).2 : ℝ) + 1) by positivity]
      · obtain ⟨g, hg⟩ : ∃ g : F, y g ≠ 0 := by by_contra h; push Not at h; exact hy (funext h)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.mpr hg)
        obtain ⟨m, hm⟩ := hf (g, k); exact ⟨m, by simpa [hm] using hk⟩
    ext S hS
    have hS_eq : S ∩ {(0 : F → ℝ)}ᶜ = ⋃ m, (S ∩ E m) := by rw [← Set.inter_iUnion, hE_union]
    rw [Measure.restrict_apply hS,
      Measure.map_apply (Finset.measurable_restrict F) (hS.inter (measurableSet_singleton _).compl),
      hS_eq, Set.preimage_iUnion, measure_iUnion (fun i j hij ↦ ((disjoint_disjointed W hij).mono
        Set.inter_subset_right Set.inter_subset_right).preimage _)
        (fun m ↦ (Finset.measurable_restrict F) (hS.inter (hE_meas m))),
      tsum_congr fun m ↦ maruyamaMeasure_map_restrict_cyl hμ e he F (f m).1 (f m).2
        (hS.inter (hE_meas m)) (Set.inter_subset_right.trans (disjointed_subset W m)),
      ← measure_iUnion (fun i j hij ↦ (disjoint_disjointed W hij).mono
        Set.inter_subset_right Set.inter_subset_right) (fun m ↦ hS.inter (hE_meas m)), ← hS_eq]
    have hcompl0 := measure_inter_add_sdiff (μ := pjLevyMeasure hμ F) S (measurableSet_singleton 0)
    rw [measure_mono_null Set.inter_subset_right (pjLevyMeasure_singleton_zero hμ F),
      zero_add] at hcompl0; rw [← hcompl0, Set.sdiff_eq]
  · rw [Finset.not_nonempty_iff_eq_empty] at hF; subst hF
    rw [show ({(0 : (∅ : Finset G) → ℝ)}ᶜ : Set ((∅ : Finset G) → ℝ)) = ∅ from by
      ext y; simp [Subsingleton.elim y 0], Measure.restrict_empty]
    symm; refine Measure.measure_univ_eq_zero.mp ?_
    rw [show (Set.univ : Set ((∅ : Finset G) → ℝ)) = {0} from by
      ext y; simp [Subsingleton.elim y 0]]
    exact pjLevyMeasure_singleton_zero hμ ∅

private lemma maruyamaMeasure_leftShift [Group G] [Countable G] [DecidableEq G]
    {μ : Measure (G → ℝ)} (hμ : IsPureJumpLaw μ)
    (hstat : ∀ g : G, MeasurePreserving (fun (x : G → ℝ) h ↦ x (g⁻¹ * h)) μ μ)
    (e : ℕ → G × ℕ) (he : Function.Surjective e) (g : G) :
    MeasurePreserving (fun (x : G → ℝ) h ↦ x (g⁻¹ * h))
      (maruyamaMeasure hμ e) (maruyamaMeasure hμ e) := by
  let ℓ := maruyamaMeasure hμ e; have := sigmaFinite_maruyamaMeasure hμ e he
  let D := disjointed fun m ↦ truncCyl (e m).1 (e m).2
  have hD_meas (n : ℕ) : MeasurableSet (D n) :=
    measurableSet_disjointed (fun m ↦ measurableSet_truncCyl (e m).1 (e m).2) n
  have hres_eq (h : G) (k : ℕ) : ℓ.restrict (truncCyl h k) =
      (ℓ.map (fun (x : G → ℝ) a ↦ x (g⁻¹ * a))).restrict (truncCyl h k) := by
    let m₁ := ℓ.restrict (truncCyl h k)
    let m₂ := (ℓ.map (fun (x : G → ℝ) a ↦ x (g⁻¹ * a))).restrict (truncCyl h k)
    have hm₁_fin : IsFiniteMeasure m₁ := ⟨by
      let S0 : Set (({h} : Finset G) → ℝ) :=
        {y | 1 / ((k : ℝ) + 1) < |y ⟨h, Finset.mem_singleton_self h⟩|}
      have hS0 : MeasurableSet S0 := measurableSet_abs_gt _
        (measurable_pi_apply (⟨h, Finset.mem_singleton_self h⟩ : ({h} : Finset G))) _
      rw [Measure.restrict_apply_univ,
        show truncCyl h k = ({h} : Finset G).restrict ⁻¹' S0 from rfl,
        maruyamaMeasure_map_restrict_cyl hμ e he {h} ⟨h, Finset.mem_singleton_self h⟩ k hS0
          Subset.rfl, ← Measure.restrict_apply_univ]
      exact (isFiniteMeasure_pjLevyMeasure_restrict hμ {h} ⟨h, Finset.mem_singleton_self h⟩
        (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))).measure_univ_lt_top⟩
    refine IsProjectiveLimit.unique (P := fun F ↦ m₁.map F.restrict)
      (fun _ ↦ rfl) fun F ↦ ?_
    symm; dsimp only; let Fp := insert h F
    let S : Set (Fp → ℝ) :=
      {y : Fp → ℝ | 1 / ((k : ℝ) + 1) < |y ⟨h, Finset.mem_insert_self h F⟩|}
    have hS : MeasurableSet S :=
      measurableSet_abs_gt _ (measurable_pi_apply (⟨h, Finset.mem_insert_self h F⟩ : Fp)) _
    have h0 : (0 : Fp → ℝ) ∉ S := by
      simp only [S, Set.mem_ofPred_eq, Pi.zero_apply, abs_zero, not_lt]; positivity
    have hS0 : S ⊆ {(0 : Fp → ℝ)}ᶜ :=
      fun y hy hy0 ↦ h0 ((Set.mem_singleton_iff.mp hy0) ▸ hy)
    have h1 : m₁.map Fp.restrict = (pjLevyMeasure hμ Fp).restrict S := by
      dsimp only [m₁]; rw [show truncCyl h k = Fp.restrict ⁻¹' S from rfl,
        ← Measure.restrict_map (Finset.measurable_restrict Fp) hS,
        ← maruyamaMeasure_map_restrict hμ e he Fp, Measure.restrict_restrict hS,
        Set.inter_eq_left.mpr hS0]
    have h2 : m₂.map Fp.restrict = (pjLevyMeasure hμ Fp).restrict S := by
      let Fp' := Fp.image (fun a ↦ g⁻¹ * a)
      have hL_shift : (μ.map Fp'.restrict).map (shiftCLM g Fp) = μ.map Fp.restrict := by
        rw [← map_restrict_leftShift, (hstat g).map_eq]
      have hpre0 : shiftCLM g Fp ⁻¹' S ⊆ {(0 : Fp' → ℝ)}ᶜ := fun y hy hy0 ↦
        h0 ((by rw [hy0, map_zero] : shiftCLM g Fp y = 0) ▸ hy)
      dsimp only [m₂]; rw [show truncCyl h k = Fp.restrict ⁻¹' S from rfl,
        ← Measure.restrict_map (Finset.measurable_restrict Fp) hS, map_restrict_leftShift,
        Measure.restrict_map (shiftCLM g Fp).continuous.measurable hS,
        ← Set.inter_eq_left.mpr hpre0,
        ← Measure.restrict_restrict ((shiftCLM g Fp).continuous.measurable hS),
        maruyamaMeasure_map_restrict hμ e he Fp',
        ← Measure.restrict_map (shiftCLM g Fp).continuous.measurable hS,
        pjLevyMeasure_restrict_map_clm hμ (shiftCLM g Fp) hL_shift hS h0]
    rw [show F.restrict = (Finset.restrict₂ (π := fun _ ↦ ℝ) (Finset.subset_insert h F)) ∘
        Fp.restrict from rfl, ← Measure.map_map (Finset.measurable_restrict₂ _)
        (Finset.measurable_restrict Fp), ← Measure.map_map (Finset.measurable_restrict₂ _)
        (Finset.measurable_restrict Fp), h1, h2]
  refine ⟨measurable_leftShift g, ?_⟩; ext A hA
  have hsplit (m : Measure (G → ℝ)) : m A = m (A ∩ {0}) + ∑' n, m (A ∩ D n) := by
    rw [← measure_inter_add_sdiff A measurableSet_singleton_zero_pi,
      show A \ {0} = ⋃ n, (A ∩ D n) from by
        rw [← Set.inter_iUnion, iUnion_disjointed_truncCyl e he, Set.sdiff_eq],
      measure_iUnion (fun i j hij ↦ (disjoint_disjointed _ hij).mono Set.inter_subset_right
        Set.inter_subset_right) (fun n ↦ hA.inter (hD_meas n))]
  have h0L : (ℓ.map (fun (x : G → ℝ) a ↦ x (g⁻¹ * a))) {0} = 0 := by
    rw [Measure.map_apply (measurable_leftShift g) measurableSet_singleton_zero_pi,
      show (fun (x : G → ℝ) a ↦ x (g⁻¹ * a)) ⁻¹' {(0 : G → ℝ)} = {0} from by
        ext x; exact ⟨fun h ↦ funext fun a ↦ by simpa using congrFun h (g * a),
          fun h ↦ by subst h; rfl⟩]
    exact maruyamaMeasure_singleton_zero hμ e
  have h0_eq :
      (ℓ.map (fun (x : G → ℝ) a ↦ x (g⁻¹ * a))) (A ∩ {0}) = ℓ (A ∩ {0}) := by
    rw [measure_mono_null Set.inter_subset_right h0L,
      measure_mono_null Set.inter_subset_right (maruyamaMeasure_singleton_zero hμ e)]
  have hD_eq (n : ℕ) :
      (ℓ.map (fun (x : G → ℝ) a ↦ x (g⁻¹ * a))) (A ∩ D n) = ℓ (A ∩ D n) := by
    have hV := congrArg (fun m : Measure (G → ℝ) ↦ m (A ∩ D n)) (hres_eq (e n).1 (e n).2)
    rw [Measure.restrict_apply (hA.inter (hD_meas n)),
      Measure.restrict_apply (hA.inter (hD_meas n)),
      Set.inter_eq_left.mpr (Set.inter_subset_right.trans (disjointed_subset _ n))] at hV
    exact hV.symm
  rw [hsplit (ℓ.map _), hsplit ℓ]; simp_rw [h0_eq, hD_eq]

private lemma maruyamaMeasure_map_U [DecidableEq G] {μ : Measure (G → ℝ)}
    (hμ : IsPureJumpLaw μ) (e : ℕ → G × ℕ) (he : Function.Surjective e) (F : Finset G) :
    ((maruyamaMeasure hμ e).restrict (F.restrict ⁻¹' {(0 : F → ℝ)}ᶜ)).map F.restrict =
      pjLevyMeasure hμ F := by
  rw [← Measure.restrict_map (Finset.measurable_restrict F) (measurableSet_singleton _).compl,
    maruyamaMeasure_map_restrict hμ e he F]

private lemma maruyamaMeasure_integral_comp [DecidableEq G] {μ : Measure (G → ℝ)}
    (hμ : IsPureJumpLaw μ) (e : ℕ → G × ℕ) (he : Function.Surjective e) (F : Finset G)
    {φ : (F → ℝ) → ℂ} (hφ0 : φ 0 = 0) (hφ_int : Integrable φ (pjLevyMeasure hμ F)) :
    Integrable (fun x : G → ℝ ↦ φ (F.restrict x)) (maruyamaMeasure hμ e) ∧
      ∫ x, φ (F.restrict x) ∂(maruyamaMeasure hμ e) =
        ∫ y, φ y ∂(pjLevyMeasure hμ F) := by
  let ℓ := maruyamaMeasure hμ e
  let U : Set (G → ℝ) := F.restrict ⁻¹' {(0 : F → ℝ)}ᶜ
  have hU : MeasurableSet U := (Finset.measurable_restrict F) (measurableSet_singleton _).compl
  have hmap_U := maruyamaMeasure_map_U hμ e he F
  have hφ_aem : AEStronglyMeasurable φ ((ℓ.restrict U).map F.restrict) :=
    hmap_U ▸ hφ_int.aestronglyMeasurable
  have hUc0 : ∀ x ∈ Uᶜ, φ (F.restrict x) = 0 := fun x hx ↦ by
    simp [show F.restrict x = 0 from by simpa [U] using hx, hφ0]
  have hint : Integrable (fun x : G → ℝ ↦ φ (F.restrict x)) ℓ := by
    rw [← integrableOn_univ, ← Set.union_compl_self U]
    refine IntegrableOn.union ?_ ((integrable_zero _ _ _).congr
      (ae_restrict_of_forall_mem hU.compl fun x hx ↦ (hUc0 x hx).symm))
    rw [IntegrableOn, show (fun x : G → ℝ ↦ φ (F.restrict x)) = φ ∘ F.restrict from rfl,
      integrable_map_measure hφ_aem (Finset.measurable_restrict F).aemeasurable |>.symm, hmap_U]
    exact hφ_int
  exact ⟨hint, by
    rw [← integral_add_compl hU hint, setIntegral_eq_zero_of_forall_eq_zero hUc0, add_zero,
      ← hmap_U, integral_map (Finset.measurable_restrict F).aemeasurable hφ_aem]⟩

private lemma maruyamaMeasure_lintegral_min_sq_lt_top [DecidableEq G] {μ : Measure (G → ℝ)}
    (hμ : IsPureJumpLaw μ) (e : ℕ → G × ℕ) (he : Function.Surjective e) (g : G) :
    ∫⁻ x, ENNReal.ofReal (min (|x g| ^ 2) 1) ∂(maruyamaMeasure hμ e) < ⊤ := by
  let F : Finset G := {g}; let g₀ : F := ⟨g, Finset.mem_singleton_self g⟩
  let U : Set (G → ℝ) := F.restrict ⁻¹' {(0 : F → ℝ)}ᶜ
  have hU : MeasurableSet U := (Finset.measurable_restrict F) (measurableSet_singleton _).compl
  have h0 :
      ∫⁻ x in Uᶜ, ENNReal.ofReal (min (|x g| ^ 2) 1) ∂(maruyamaMeasure hμ e) = 0 := by
    rw [setLIntegral_congr_fun (g := fun _ ↦ (0 : ℝ≥0∞)) hU.compl fun x hx ↦ by
      have hx0 : x g = 0 := congrFun (by simpa [U] using hx : F.restrict x = 0) g₀
      simp [hx0], lintegral_zero]
  have hlm := lintegral_map (μ := (maruyamaMeasure hμ e).restrict U)
    (by fun_prop : Measurable fun y : F → ℝ ↦ ENNReal.ofReal (min (|y g₀| ^ 2) 1))
    (Finset.measurable_restrict F)
  rw [← lintegral_add_compl _ hU, h0, add_zero,
    show (fun x : G → ℝ ↦ ENNReal.ofReal (min (|x g| ^ 2) 1)) = fun x ↦
      (fun y : F → ℝ ↦ ENNReal.ofReal (min (|y g₀| ^ 2) 1)) (F.restrict x) from rfl,
    ← hlm, maruyamaMeasure_map_U hμ e he F, pjLevyMeasure,
    lintegral_map (by fun_prop) (toEucCLE F).symm.continuous.measurable]
  refine (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (min_le_min (pow_le_pow_left₀
    (abs_nonneg _) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (equivFin F g₀)) 2)
    le_rfl)).trans_lt (eucTriplet hμ.isInfinitelyDivisibleLaw F).isLevyMeasure.2

private def truncCoord {α : Type*} (h : α) (y : α → ℝ) : ℝ :=
  {z : α → ℝ | |z h| ≤ 1}.indicator (fun z ↦ z h) y

private def coordDrift {μ : Measure (G → ℝ)} (hμ : IsPureJumpLaw μ) (F : Finset G) (h : F) :
    ℝ :=
  ((toEucCLE F).symm (eucTriplet hμ.isInfinitelyDivisibleLaw F).drift) h +
    ∫ y : F → ℝ, (truncCoord h y - y h / (1 + ‖toEucCLE F y‖ ^ 2)) ∂pjLevyMeasure hμ F

private lemma integrable_truncDiff {μ : Measure (G → ℝ)} (hμ : IsPureJumpLaw μ)
    (F : Finset G) (h : F) :
    Integrable (fun y : F → ℝ ↦ truncCoord h y - y h / (1 + ‖toEucCLE F y‖ ^ 2))
      (pjLevyMeasure hμ F) := by
  have hm_ind : Measurable (truncCoord h) := (measurable_pi_apply h).indicator
    (isClosed_le (continuous_abs.comp (continuous_apply h)) continuous_const).measurableSet
  have hint_min : Integrable (fun y : F → ℝ ↦ min (1 : ℝ) (‖toEucCLE F y‖ ^ 2))
      (pjLevyMeasure hμ F) := by
    rw [pjLevyMeasure, integrable_map_measure (by fun_prop)
      (toEucCLE F).symm.continuous.measurable.aemeasurable]
    simpa [Function.comp_def] using
      (eucTriplet hμ.isInfinitelyDivisibleLaw F).isLevyMeasure.integrable_min_one_norm_sq
  refine hint_min.mono' (hm_ind.sub (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  set r : ℝ := ‖toEucCLE F y‖; have hden : 0 < 1 + r ^ 2 := by positivity
  have hyr : |y h| ≤ r := by
    simpa [r, Real.norm_eq_abs] using PiLp.norm_apply_le (toEucCLE F y) (equivFin F h)
  rw [Real.norm_eq_abs]; dsimp only [truncCoord]; by_cases hyh : |y h| ≤ 1
  · rw [Set.indicator_of_mem hyh, show y h - y h / (1 + r ^ 2) = y h * r ^ 2 / (1 + r ^ 2) by
      field_simp [hden.ne']; ring, abs_div, abs_mul, abs_of_pos hden, abs_of_nonneg (sq_nonneg r)]
    by_cases hr : r ≤ 1
    · rw [min_eq_right (by nlinarith [norm_nonneg (toEucCLE F y)])]
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hyh (sq_nonneg r))
        zero_lt_one (by linarith [sq_nonneg r])).trans_eq (by ring)
    · rw [min_eq_left (by nlinarith [not_le.mp hr])]
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos (lt_trans zero_lt_one (not_le.mp hr))
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hyh (sq_nonneg r)) hr2
        (by linarith)).trans_eq (by rw [one_mul, div_self hr2.ne'])
  · rw [Set.indicator_of_notMem hyh, zero_sub, abs_neg, abs_div, abs_of_pos hden]
    have hr1 : 1 < r := lt_of_lt_of_le (not_le.mp hyh) hyr
    rw [min_eq_left (by nlinarith)]
    exact (div_le_div_of_nonneg_right hyr hden.le).trans ((div_le_one hden).mpr (by nlinarith))

private lemma maruyamaMeasure_charFun_finset [DecidableEq G] {μ : Measure (G → ℝ)}
    (hμ : IsPureJumpLaw μ) (e : ℕ → G × ℕ) (he : Function.Surjective e)
    (F : Finset G) (w : F → ℝ) :
    ∫ x, Complex.exp (Complex.I * ∑ h : F, w h * x h.1) ∂μ =
      Complex.exp (Complex.I * ∑ h : F, w h * coordDrift hμ F h +
        ∫ x, (Complex.exp (Complex.I * ∑ h : F, w h * x h.1) - 1 -
          Complex.I * ∑ h : F, w h * truncCoord h.1 x) ∂(maruyamaMeasure hμ e)) := by
  let u : Euc F.card := ∑ h : F, (w h) • EuclideanSpace.single (equivFin F h) (1 : ℝ)
  have hu_inner (y : F → ℝ) : ⟪toEucCLE F y, u⟫ = ∑ h : F, w h * y h := by
    simp only [u, inner_sum, inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
      toEucCLE_apply, Equiv.symm_apply_apply, conj_trivial]
  have hchar_μ : charFun (μ.map (fun x ↦ WithLp.toLp 2 (fun i ↦ x (coordTuple F i)))) u =
      ∫ x, Complex.exp (Complex.I * ∑ h : F, w h * x h.1) ∂μ := by
    rw [charFun_apply, integral_map (measurable_toLp (coordTuple F)).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change Complex.exp ((⟪toEucCLE F (F.restrict x), u⟫ : ℝ) * Complex.I) = _
    rw [hu_inner (F.restrict x), mul_comm]; rfl
  let τ := eucTriplet hμ.isInfinitelyDivisibleLaw F
  have hlk := charFun_eq_exp_ofInfinitelyDivisible
    (hμ.isInfinitelyDivisibleLaw.isInfinitelyDivisible_map F.card (coordTuple F)) u
  rw [hchar_μ, levyKhintchineExponent_def,
    show (LevyTriplet.ofInfinitelyDivisible _).cov = 0 from
      (isPureJumpInfDiv_iff_cov_eq_zero _).mp (hμ.isPureJumpInfDiv_map F.card (coordTuple F)),
    Matrix.zero_mulVec, dotProduct_zero, mul_zero, Complex.ofReal_zero, sub_zero] at hlk
  let φ : (F → ℝ) → ℂ := fun y ↦ Complex.exp (Complex.I * ∑ h : F, w h * y h) - 1 -
    Complex.I * ∑ h : F, w h * truncCoord h y
  let δ : (F → ℝ) → ℂ := fun y ↦ Complex.I * ∑ h : F, (w h : ℂ) *
    ((truncCoord h y - y h / (1 + ‖toEucCLE F y‖ ^ 2) : ℝ) : ℂ)
  have hδ_int : Integrable δ (pjLevyMeasure hμ F) := (integrable_finsetSum _ fun h _ ↦
    (integrable_truncDiff hμ F h).ofReal.const_mul (w h : ℂ)).const_mul Complex.I
  have hcont_K : Continuous (levyKhintchineKernel u) := by
    rw [show levyKhintchineKernel u = fun z ↦ Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1 -
        (((⟪z, u⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I) from funext (levyKhintchineKernel_def u)]
    fun_prop (disch := intro z; exact (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne')
  have hK_aem : AEStronglyMeasurable (fun y : F → ℝ ↦ levyKhintchineKernel u (toEucCLE F y))
      ((eucTriplet hμ.isInfinitelyDivisibleLaw F).levyMeasure.map (toEucCLE F).symm) :=
    (hcont_K.comp (toEucCLE F).continuous).aestronglyMeasurable
  have hK_int : Integrable (fun y : F → ℝ ↦ levyKhintchineKernel u (toEucCLE F y))
      (pjLevyMeasure hμ F) := by
    rw [pjLevyMeasure,
      integrable_map_measure hK_aem (toEucCLE F).symm.continuous.measurable.aemeasurable]
    simpa [Function.comp_def] using integrable_levyKhintchineKernel τ.isLevyMeasure u
  have hφ_eq : φ = fun y ↦ levyKhintchineKernel u (toEucCLE F y) - δ y := by
    ext y; dsimp only [φ, δ]; rw [levyKhintchineKernel_def, hu_inner y, mul_comm _ Complex.I]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, div_eq_mul_inv,
      Complex.ofReal_inv, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ (by ring : (w i : ℂ) * (y i : ℂ) *
      ((1 + ‖toEucCLE F y‖ ^ 2 : ℝ) : ℂ)⁻¹ * Complex.I =
      Complex.I * ((w i : ℂ) * ((y i : ℂ) * ((1 + ‖toEucCLE F y‖ ^ 2 : ℝ) : ℂ)⁻¹)))]; ring
  obtain ⟨_, hℓ_eq⟩ := maruyamaMeasure_integral_comp hμ e he F (φ := φ)
    (by simp [φ, truncCoord]) (hφ_eq ▸ hK_int.sub hδ_int)
  have hK_τ : ∫ y : F → ℝ, levyKhintchineKernel u (toEucCLE F y) ∂(pjLevyMeasure hμ F) =
      ∫ z, levyKhintchineKernel u z ∂τ.levyMeasure := by
    rw [pjLevyMeasure, integral_map (toEucCLE F).symm.continuous.measurable.aemeasurable hK_aem]
    simp only [ContinuousLinearEquiv.apply_symm_apply]; rfl
  have hδ_eq : ∫ y : F → ℝ, δ y ∂(pjLevyMeasure hμ F) = Complex.I * ∑ h : F, (w h : ℂ) *
      ((∫ y : F → ℝ, (truncCoord h y - y h / (1 + ‖toEucCLE F y‖ ^ 2))
        ∂(pjLevyMeasure hμ F) : ℝ) : ℂ) := by
    dsimp only [δ]; rw [integral_const_mul, integral_finsetSum Finset.univ fun h _ ↦
      (integrable_truncDiff hμ F h).ofReal.const_mul _]
    exact congrArg (Complex.I * ·) (Finset.sum_congr rfl fun h _ ↦ by
      rw [integral_const_mul, integral_complex_ofReal])
  have hdrift_eq : (⟪τ.drift, u⟫ : ℝ) = ∑ h : F, w h * ((toEucCLE F).symm τ.drift h) := by
    simpa using hu_inner ((toEucCLE F).symm τ.drift)
  have hI (a b : ℂ) : a * b * Complex.I = Complex.I * a * b := by ring
  rw [hlk, show (fun x : G → ℝ ↦ Complex.exp (Complex.I * ∑ h : F, w h * x h.1) - 1 -
        Complex.I * ∑ h : F, w h * truncCoord h.1 x) = fun x ↦ φ (F.restrict x) from rfl,
    hℓ_eq, hφ_eq, integral_sub hK_int hδ_int, hK_τ, hδ_eq]; congr 1
  change ((⟪(eucTriplet hμ.isInfinitelyDivisibleLaw F).drift, u⟫ : ℝ) : ℂ) * Complex.I +
    ∫ z, levyKhintchineKernel u z ∂(eucTriplet hμ.isInfinitelyDivisibleLaw F).levyMeasure = _
  dsimp only [τ] at hdrift_eq ⊢
  rw [hdrift_eq]; simp only [coordDrift, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_add, Finset.mul_sum, mul_add, Finset.sum_add_distrib, Finset.sum_mul, hI]
  ring_nf

/-- **Countable-group Maruyama Lévy measure**: for any countable group `G` and stationary
pure-jump infinitely divisible path law `μ` on `G → ℝ`, there exist a $\sigma$-finite
left-shift-invariant Borel Lévy measure `ℓ` on `G → ℝ` with `ℓ {0} = 0` and finite
coordinatewise truncated second moments, together with a constant drift `b : ℝ`, representing
every finite-dimensional characteristic function of `μ`. -/
theorem exists_shiftInvariant_levyMeasure_of_isPureJumpLaw
    {G : Type*} [Group G] [Countable G] {μ : Measure (G → ℝ)} (hμ : IsPureJumpLaw μ)
    (hstat : ∀ g : G, MeasurePreserving (fun (x : G → ℝ) h ↦ x (g⁻¹ * h)) μ μ) :
    ∃ (ℓ : Measure (G → ℝ)) (b : ℝ),
      SigmaFinite ℓ ∧ ℓ {0} = 0 ∧
      (∀ g : G, MeasurePreserving (fun (x : G → ℝ) h ↦ x (g⁻¹ * h)) ℓ ℓ) ∧
      (∀ g : G, ∫⁻ x, ENNReal.ofReal (min (|x g| ^ 2) 1) ∂ℓ < ⊤) ∧
      ∀ (d : ℕ) (gs : Fin d → G) (t : Fin d → ℝ),
        ∫ x, Complex.exp (Complex.I * ∑ i, t i * x (gs i)) ∂μ =
          Complex.exp (Complex.I * (b * ∑ i, t i) +
            ∫ x, (Complex.exp (Complex.I * ∑ i, t i * x (gs i)) - 1 - Complex.I * ∑ i, t i *
              ({y : G → ℝ | |y (gs i)| ≤ 1}.indicator (fun y ↦ y (gs i)) x)) ∂ℓ) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (G × ℕ); let ℓ := maruyamaMeasure hμ e
  let F₁ : Finset G := {1}; let g₁ : F₁ := ⟨1, Finset.mem_singleton_self 1⟩
  let b : ℝ := coordDrift hμ F₁ g₁; have hshift := maruyamaMeasure_leftShift hμ hstat e he
  have hdrift_const (F : Finset G) (h : F) : coordDrift hμ F h = b := by
    have hexp_eq (s : ℝ) : Complex.exp (Complex.I * ((coordDrift hμ F h - b) * s)) = 1 := by
      have hF := maruyamaMeasure_charFun_finset hμ e he F (Pi.single h s)
      have h1 := maruyamaMeasure_charFun_finset hμ e he F₁ (Pi.single g₁ s)
      have hm1 : Measurable (fun x : G → ℝ ↦ Complex.exp (Complex.I * ((s * x 1 : ℝ) : ℂ))) := by
        fun_prop
      have hm_int : Measurable (fun x : G → ℝ ↦ Complex.exp (Complex.I * ((s * x 1 : ℝ) : ℂ)) - 1 -
          Complex.I * ((s * truncCoord 1 x : ℝ) : ℂ)) :=
        (hm1.sub measurable_const).sub (measurable_const.mul (Complex.measurable_ofReal.comp
          (measurable_const.mul ((measurable_pi_apply 1).indicator
            ((isClosed_le continuous_abs continuous_const).measurableSet.preimage
              (measurable_pi_apply 1))))))
      simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hF h1
      have hLHS : ∫ x, Complex.exp (Complex.I * ↑(s * x h.1)) ∂μ =
          ∫ x, Complex.exp (Complex.I * ↑(s * x g₁.1)) ∂μ := by
        rw [show g₁.1 = (1 : G) from rfl]; conv_rhs => rw [← (hstat h.1⁻¹).map_eq]
        rw [integral_map (measurable_leftShift h.1⁻¹).aemeasurable hm1.aestronglyMeasurable]; simp
      have hJ : ∫ x, (Complex.exp (Complex.I * ↑(s * x h.1)) - 1 -
            Complex.I * ↑(s * truncCoord h.1 x)) ∂ℓ =
          ∫ x, (Complex.exp (Complex.I * ↑(s * x g₁.1)) - 1 -
            Complex.I * ↑(s * truncCoord g₁.1 x)) ∂ℓ := by
        dsimp only [ℓ]; rw [show g₁.1 = (1 : G) from rfl]
        conv_rhs => rw [← (hshift h.1⁻¹).map_eq]
        rw [integral_map (measurable_leftShift h.1⁻¹).aemeasurable hm_int.aestronglyMeasurable]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only [truncCoord]; by_cases hx : |x h.1| ≤ 1 <;> simp [hx])
      rw [hLHS, h1, hJ, Complex.exp_add, Complex.exp_add] at hF
      have hdiv := div_eq_one_iff_eq (Complex.exp_ne_zero (Complex.I * ↑(s * b))) |>.mpr
        (mul_right_cancel₀ (Complex.exp_ne_zero _) hF).symm
      rw [← Complex.exp_sub] at hdiv; convert hdiv using 2; push_cast; ring
    by_contra hne
    have hdiffC : (coordDrift hμ F h : ℂ) - (b : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    have hpi := hexp_eq (Real.pi / (coordDrift hμ F h - b))
    rw [show Complex.I * (((coordDrift hμ F h : ℂ) - (b : ℂ)) *
        ((Real.pi / (coordDrift hμ F h - b) : ℝ) : ℂ)) = (Real.pi : ℂ) * Complex.I from by
      push_cast; rw [mul_div_cancel₀ _ hdiffC, mul_comm], Complex.exp_pi_mul_I] at hpi
    norm_num at hpi
  refine ⟨ℓ, b, sigmaFinite_maruyamaMeasure hμ e he, maruyamaMeasure_singleton_zero hμ e,
    hshift, maruyamaMeasure_lintegral_min_sq_lt_top hμ e he, fun d gs t ↦ ?_⟩
  let F : Finset G := Finset.univ.image gs
  let w : F → ℝ := fun h ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ gs i = h.1), t i
  have hsum_gen (v : G → ℝ) : ∑ h : F, w h * v h.1 = ∑ i, t i * v (gs i) := by
    simp only [w, Finset.sum_mul, Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [ite_mul, zero_mul]
    exact (Finset.sum_eq_single ⟨gs i, Finset.mem_image_of_mem gs (Finset.mem_univ i)⟩
      (fun h _ hne ↦ by split_ifs with heq <;> [exact absurd (Subtype.ext heq.symm) hne; rfl])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
  have hsum_b : ∑ h : F, w h * coordDrift hμ F h = b * ∑ i, t i := by
    simp_rw [hdrift_const, ← Finset.sum_mul, mul_comm _ b]
    simpa [mul_comm] using congrArg (b * ·) (hsum_gen fun _ ↦ 1)
  have hsum_tr (x : G → ℝ) : ∑ h : F, w h * truncCoord h.1 x = ∑ i, t i * truncCoord (gs i) x :=
    hsum_gen (fun g ↦ truncCoord g x)
  have hmf := maruyamaMeasure_charFun_finset hμ e he F w; dsimp only [ℓ]
  simp_rw [hsum_gen, hsum_tr, hsum_b] at hmf; simpa [truncCoord, Complex.ofReal_mul] using hmf

end MaruyamaMeasure

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Every Dirac law at zero on `G → ℝ` is a centered Gaussian path law. -/
theorem isCenteredGaussianLaw_dirac_zero {G : Type*} :
    IsCenteredGaussianLaw (Measure.dirac (0 : G → ℝ)) := by
  refine ⟨inferInstance, fun F ↦ ⟨(Finset.measurable_restrict F).aemeasurable, ?_⟩, fun g ↦ ?_⟩
  · change IsGaussian ((Measure.dirac (0 : G → ℝ)).map F.restrict)
    rw [Measure.map_dirac' (Finset.measurable_restrict F)]; exact inferInstance
  · rw [integral_dirac' (fun x : G → ℝ ↦ x g) 0 (measurable_pi_apply g).stronglyMeasurable]; rfl

/-- Every Dirac law at zero on `G → ℝ` is a pure-jump infinitely divisible path law. -/
theorem isPureJumpLaw_dirac_zero {G : Type*} : IsPureJumpLaw (Measure.dirac (0 : G → ℝ)) := by
  refine ⟨inferInstance, fun d gs ↦ ?_⟩; rw [Measure.map_dirac' (measurable_toLp gs)]
  let τ0 : LevyTriplet d := ⟨0, 0, Matrix.PosSemidef.zero, 0, isLevyMeasure_zero⟩
  exact ⟨τ0, rfl, levyKhintchineSemigroup_eq_of_charFun (τ := τ0) (t := 1)
    (μ := Measure.dirac (0 : Euc d)) fun u ↦ by simp [τ0, levyKhintchineExponent_def]⟩

/-- Every Dirac law at zero on `G → ℝ` is an infinitely divisible path law. -/
theorem isInfinitelyDivisibleLaw_dirac_zero {G : Type*} :
    IsInfinitelyDivisibleLaw (Measure.dirac (0 : G → ℝ)) :=
  isPureJumpLaw_dirac_zero.isInfinitelyDivisibleLaw

/-- Non-degenerate witness: the constant-path standard Gaussian law on `ℤ → ℝ` is a stationary
centered Gaussian path law with unit coordinate variance. -/
theorem isCenteredGaussianLaw_const_stdGaussian :
    IsCenteredGaussianLaw ((gaussianReal 0 1).map (fun (r : ℝ) (_ : ℤ) ↦ r)) ∧
      (∀ g : ℤ, MeasurePreserving (fun (x : ℤ → ℝ) h ↦ x (-g + h))
        ((gaussianReal 0 1).map (fun (r : ℝ) (_ : ℤ) ↦ r))
        ((gaussianReal 0 1).map (fun (r : ℝ) (_ : ℤ) ↦ r))) ∧
      Var[fun x : ℤ → ℝ ↦ x 0; (gaussianReal 0 1).map (fun (r : ℝ) (_ : ℤ) ↦ r)] = 1 := by
  have hm : Measurable (fun (r : ℝ) (_ : ℤ) ↦ r) := Measurable.of_eval fun _ ↦ measurable_id
  refine ⟨⟨isProbMap hm, fun F ↦ ?_, fun g ↦ by
      rw [integral_map hm.aemeasurable (measurable_pi_apply g).aestronglyMeasurable]
      simp [integral_id_gaussianReal]⟩,
    fun g ↦ ⟨Measurable.of_eval fun h ↦ measurable_pi_apply (-g + h),
      by rw [Measure.map_map (Measurable.of_eval fun h ↦ measurable_pi_apply (-g + h)) hm]; rfl⟩,
    by rw [← variance_id_map (measurable_pi_apply (0 : ℤ)).aemeasurable,
        Measure.map_map (measurable_pi_apply 0) hm,
        show (fun x : ℤ → ℝ ↦ x 0) ∘ (fun (r : ℝ) (_ : ℤ) ↦ r) = id from rfl,
        Measure.map_id]; simp⟩
  let L : ℝ →L[ℝ] (F → ℝ) := ContinuousLinearMap.pi fun _ ↦ .id ℝ ℝ
  have hmap : ((gaussianReal 0 1).map (fun (r : ℝ) (_ : ℤ) ↦ r)).map
      (fun (x : ℤ → ℝ) (g : F) ↦ x g) = (gaussianReal 0 1).map L := by
    change Measure.map F.restrict _ = _
    rw [Measure.map_map (Finset.measurable_restrict F) hm]; rfl
  exact ⟨(Finset.measurable_restrict F).aemeasurable,
    hmap ▸ (IsGaussian.hasGaussianLaw_id.map L).isGaussian_map⟩

/-- Non-degenerate witness: pushing forward the unit-rate compound Poisson law at $e_0$ to
constant paths on `ℤ → ℝ` produces a stationary pure-jump infinitely divisible path law. -/
theorem isPureJumpLaw_const_compoundPoisson :
    let μ0 : Measure (EuclideanSpace ℝ (Fin 1)) :=
      compoundPoissonSemigroup (Measure.dirac (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 1
    let μ := μ0.map (fun (z : EuclideanSpace ℝ (Fin 1)) (_ : ℤ) ↦ z 0)
    IsPureJumpLaw μ ∧ (∀ g : ℤ, MeasurePreserving (fun (x : ℤ → ℝ) h ↦ x (-g + h)) μ μ) := by
  intro μ0 μ
  have hm : Measurable (fun (z : EuclideanSpace ℝ (Fin 1)) (_ : ℤ) ↦ z 0) :=
    Measurable.of_eval fun _ ↦ (PiLp.continuous_apply 2 _ 0).measurable
  refine ⟨⟨isProbMap hm, fun d gs ↦ ?_⟩, fun g ↦ ⟨Measurable.of_eval fun h ↦
    measurable_pi_apply (-g + h), by
      dsimp only [μ]
      rw [Measure.map_map (Measurable.of_eval fun h ↦ measurable_pi_apply (-g + h)) hm]; rfl⟩⟩
  let L : Euc 1 →ₗ[ℝ] Euc d :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toLinearMap.comp
      ((LinearMap.pi fun _ ↦ LinearMap.proj (R := ℝ) (0 : Fin 1)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toLinearMap)
  dsimp only [μ]; rw [Measure.map_map (measurable_toLp gs) hm,
    show (fun (x : ℤ → ℝ) ↦ WithLp.toLp 2 (fun i ↦ x (gs i))) ∘
      (fun (z : EuclideanSpace ℝ (Fin 1)) (_ : ℤ) ↦ z 0) = L from by ext z i; rfl]
  exact isPureJumpInfDiv_compoundPoisson_unit.map_linearMap L

/-- Negative witness: the symmetric Bernoulli path law on `ℤ → ℝ` supported on the constant
$0$ and constant $1$ paths is not infinitely divisible. -/
theorem not_isInfinitelyDivisibleLaw_symmBernoulli :
    ¬ IsInfinitelyDivisibleLaw
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℤ → ℝ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ : ℤ ↦ 1)) := by
  intro h; have h1 := h.isInfinitelyDivisible_map 1 (fun _ ↦ 0)
  have hm := measurable_toLp (fun _ : Fin 1 ↦ (0 : ℤ))
  have h0 : WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℤ → ℝ) 0) = 0 := by ext i; simp
  have he : WithLp.toLp 2 (fun _ : Fin 1 ↦ (fun _ : ℤ ↦ (1 : ℝ)) 0) =
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by ext i; fin_cases i; simp
  rw [Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hm, Measure.map_dirac' hm, h0, he] at h1 <;>
    first | exact hm.aemeasurable | exact not_isInfinitelyDivisible_symmBernoulli h1

end Witnesses

end ProbabilityTheory
