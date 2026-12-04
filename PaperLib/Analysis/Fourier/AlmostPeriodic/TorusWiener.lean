module

public import PaperLib.Analysis.Fourier.MultidimWienerAlgebra
public import Mathlib.Analysis.Fourier.AddCircleMulti

import PaperLib.Analysis.BanachAlgebra.ExponentialSurjectivity
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Torus Wiener Logarithm Theorem and Covering Projection

Develops the Euclidean-to-unit-torus covering projection `unitTorusOfEuclid` from
`EuclideanSpace ℝ (Fin d)` onto `UnitAddTorus (Fin d)`, continuous-map Fourier synthesis
`mFourierSynth` from `AddLpOneAlgebra (Fin d → ℤ)` to `C(UnitAddTorus (Fin d), ℂ)`, the
Berger–Lindner (2022, Proposition 3.1) multidimensional torus Wiener logarithm theorems, and
separating witnesses on `Fin 2 → ℤ`.

## Main declarations

* `DiscreteConvolution.unitTorusOfEuclid`, `DiscreteConvolution.unitTorusOfEuclid_def`,
  `DiscreteConvolution.unitTorusOfEuclid_apply`, `DiscreteConvolution.continuous_unitTorusOfEuclid`,
  `DiscreteConvolution.unitTorusOfEuclid_surjective`,
  `DiscreteConvolution.unitTorusOfEuclid_two_pi_mul_intVec`,
  `DiscreteConvolution.unitTorusOfEuclid_add_two_pi_smul_intVec`,
  `DiscreteConvolution.periodic_two_pi_intVec_of_periodic_single`,
  `DiscreteConvolution.mFourier_unitTorusOfEuclid`,
  `DiscreteConvolution.existsUnique_continuousMap_comp_unitTorusOfEuclid`: covering projection
  from `EuclideanSpace ℝ (Fin d)` to `UnitAddTorus (Fin d)` and descent of `2πℤ^d`-periodic
  continuous functions.
* `DiscreteConvolution.mFourierSynth`, `DiscreteConvolution.mFourierSynth_def`,
  `DiscreteConvolution.mFourierSynth_apply`, `DiscreteConvolution.hasSum_mFourierSynth`,
  `DiscreteConvolution.hasSum_mFourierSynth_apply`,
  `DiscreteConvolution.norm_mFourierSynth_le`, `DiscreteConvolution.mFourierSynthStarAlgHom`,
  `DiscreteConvolution.continuous_mFourierSynth`,
  `DiscreteConvolution.mFourierSynth_unitTorusOfEuclid`,
  `DiscreteConvolution.mFourierCoeff_mFourierSynth`, `DiscreteConvolution.mFourierSynth_injective`,
  `DiscreteConvolution.isUnit_iff_forall_mFourierSynth_ne_zero`,
  `DiscreteConvolution.spectrum_eq_range_mFourierSynth`: continuous torus Fourier synthesis and its
  unital $\star$-algebra homomorphism and spectral API.
* `DiscreteConvolution.exists_mFourierSynth_eq_of_exp_eq`,
  `DiscreteConvolution.exists_torusFourierEval_eq_of_exp_eq_of_periodic`,
  `DiscreteConvolution.exists_intVec_log_eq_of_torusFourierEval_ne_zero`,
  `DiscreteConvolution.exists_intVec_log_eq_subtype_of_torusFourierEval_ne_zero`,
  `DiscreteConvolution.exists_log_intVec_eq_of_torusFourierEval_ne_zero`: Berger–Lindner torus
  Wiener logarithm theorems on `UnitAddTorus (Fin d)` and `EuclideanSpace ℝ (Fin d)`.
* `DiscreteConvolution.exists_log_rep_two_add_single_finTwo`,
  `DiscreteConvolution.not_exists_continuous_log_one_sub_single_finTwo`,
  `DiscreteConvolution.not_exists_mFourierSynth_exp_one_sub_single_finTwo`: explicit positive and
  negative witnesses on `Fin 2 → ℤ`.
-/

@[expose] public section
noncomputable section

open Complex Metric Set Topology
open scoped InnerProductSpace Real

namespace DiscreteConvolution

/-! ### 1. Euclidean-to-unit-torus covering projection -/

section CoveringProjection

variable {d : ℕ}

/-- Covering projection from `EuclideanSpace ℝ (Fin d)` onto `UnitAddTorus (Fin d)` sending
coordinate `ξ j` to `((ξ j / (2 * π) : ℝ) : UnitAddCircle)`. -/
def unitTorusOfEuclid (ξ : EuclideanSpace ℝ (Fin d)) : UnitAddTorus (Fin d) :=
  fun j ↦ ((ξ j / (2 * Real.pi) : ℝ) : UnitAddCircle)

/-- Definitional equation for `unitTorusOfEuclid`. -/
theorem unitTorusOfEuclid_def (ξ : EuclideanSpace ℝ (Fin d)) :
    unitTorusOfEuclid ξ = fun j ↦ ((ξ j / (2 * Real.pi) : ℝ) : UnitAddCircle) := rfl

/-- Coordinate evaluation of `unitTorusOfEuclid ξ` at `j : Fin d`. -/
@[simp, grind =]
theorem unitTorusOfEuclid_apply (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    unitTorusOfEuclid ξ j = ((ξ j / (2 * Real.pi) : ℝ) : UnitAddCircle) := rfl

/-- The covering projection `unitTorusOfEuclid` is continuous. -/
theorem continuous_unitTorusOfEuclid :
    Continuous (unitTorusOfEuclid (d := d)) :=
  continuous_pi fun j ↦ continuous_quotient_mk'.comp
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_id).div_const _)

/-- Every point of `UnitAddTorus (Fin d)` lifts along `unitTorusOfEuclid`. -/
theorem unitTorusOfEuclid_surjective :
    Function.Surjective (unitTorusOfEuclid (d := d)) := by
  intro x
  obtain ⟨y, hy⟩ := TauCeti.UnitAddTorus.surjective_coe x
  refine ⟨WithLp.toLp 2 (fun j : Fin d ↦ 2 * Real.pi * y j), ?_⟩
  ext j
  simp [unitTorusOfEuclid_apply, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero),
    ← hy]

/-- `unitTorusOfEuclid` sends `0` to `0`. -/
@[simp]
theorem unitTorusOfEuclid_zero :
    unitTorusOfEuclid (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext j; simp [unitTorusOfEuclid_apply]

/-- `unitTorusOfEuclid` preserves addition. -/
@[simp]
theorem unitTorusOfEuclid_add (ξ η : EuclideanSpace ℝ (Fin d)) :
    unitTorusOfEuclid (ξ + η) = unitTorusOfEuclid ξ + unitTorusOfEuclid η := by
  ext j; simp [unitTorusOfEuclid_apply, add_div]

/-- `unitTorusOfEuclid` preserves negation. -/
@[simp]
theorem unitTorusOfEuclid_neg (ξ : EuclideanSpace ℝ (Fin d)) :
    unitTorusOfEuclid (-ξ) = -unitTorusOfEuclid ξ := by
  ext j; simp [unitTorusOfEuclid_apply, neg_div]

/-- `unitTorusOfEuclid` preserves subtraction. -/
@[simp]
theorem unitTorusOfEuclid_sub (ξ η : EuclideanSpace ℝ (Fin d)) :
    unitTorusOfEuclid (ξ - η) = unitTorusOfEuclid ξ - unitTorusOfEuclid η := by
  ext j; simp [unitTorusOfEuclid_apply, sub_div]

/-- `unitTorusOfEuclid` annihilates `2π`-scaled integer lattice vectors `(2 * π) • intVec m`. -/
@[simp]
theorem unitTorusOfEuclid_two_pi_mul_intVec (m : Fin d → ℤ) :
    unitTorusOfEuclid ((2 * Real.pi) • intVec m) = 0 := by
  ext j
  simp only [unitTorusOfEuclid_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply,
    mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero), Pi.zero_apply]
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨m j, by simp⟩

/-- Shifting by `(2 * π) • intVec m` does not change `unitTorusOfEuclid`. -/
theorem unitTorusOfEuclid_add_two_pi_smul_intVec (ξ : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    unitTorusOfEuclid (ξ + (2 * Real.pi) • intVec m) = unitTorusOfEuclid ξ := by
  rw [unitTorusOfEuclid_add, unitTorusOfEuclid_two_pi_mul_intVec, add_zero]

private lemma intVec_single_one (j : Fin d) :
    intVec (Pi.single j (1 : ℤ)) = EuclideanSpace.single j (1 : ℝ) := by
  ext l
  simp [intVec_apply, PiLp.single_apply, Pi.single_apply]

private lemma intVec_eq_sum_smul_single (m : Fin d → ℤ) :
    intVec m = ∑ j : Fin d, (m j : ℝ) • EuclideanSpace.single j (1 : ℝ) := by
  ext l
  change intVec m l = (∑ j : Fin d, (m j : ℝ) • EuclideanSpace.single j (1 : ℝ)).ofLp l
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single l]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro h; exact (h (Finset.mem_univ l)).elim

/-- Coordinatewise `2π`-periodicity implies `2πℤ^d`-periodicity. -/
theorem periodic_two_pi_intVec_of_periodic_single {α : Type*}
    {f : EuclideanSpace ℝ (Fin d) → α}
    (hper : ∀ (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      f (ξ + (2 * Real.pi) • EuclideanSpace.single j (1 : ℝ)) = f ξ)
    (ξ : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    f (ξ + (2 * Real.pi) • intVec m) = f ξ := by
  have hcoord : ∀ (j : Fin d) (z : ℤ) (η : EuclideanSpace ℝ (Fin d)),
      f (η + (2 * Real.pi * (z : ℝ)) • EuclideanSpace.single j (1 : ℝ)) = f η := by
    intro j z
    induction z using Int.induction_on with
    | zero => intro η; simp
    | succ n ih =>
      intro η
      have hvec : η + (2 * Real.pi * (((n : ℤ) + 1 : ℤ) : ℝ)) •
            EuclideanSpace.single j (1 : ℝ) =
          (η + (2 * Real.pi * ((n : ℤ) : ℝ)) • EuclideanSpace.single j (1 : ℝ)) +
            (2 * Real.pi) • EuclideanSpace.single j (1 : ℝ) := by
        rw [Int.cast_add, Int.cast_one, mul_add, mul_one, add_smul, add_assoc]
      rw [hvec, hper, ih]
    | pred n ih =>
      intro η
      have hback : ∀ ζ : EuclideanSpace ℝ (Fin d),
          f (ζ - (2 * Real.pi) • EuclideanSpace.single j (1 : ℝ)) = f ζ := fun ζ ↦ by
        have h := hper (ζ - (2 * Real.pi) • EuclideanSpace.single j (1 : ℝ)) j
        rw [sub_add_cancel] at h
        exact h.symm
      have hvec : η + (2 * Real.pi * ((-(n : ℤ) - 1 : ℤ) : ℝ)) •
            EuclideanSpace.single j (1 : ℝ) =
          (η + (2 * Real.pi * ((-(n : ℤ) : ℤ) : ℝ)) • EuclideanSpace.single j (1 : ℝ)) -
            (2 * Real.pi) • EuclideanSpace.single j (1 : ℝ) := by
        rw [Int.cast_sub, Int.cast_one, mul_sub, mul_one, sub_smul, add_sub_assoc]
      rw [hvec, hback, ih]
  have hfin : ∀ (s : Finset (Fin d)) (η : EuclideanSpace ℝ (Fin d)),
      f (η + ∑ j ∈ s, (2 * Real.pi * (m j : ℝ)) • EuclideanSpace.single j (1 : ℝ)) = f η := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro η; simp
    | cons j s hj ih =>
      intro η
      rw [Finset.sum_cons, ← add_assoc, ih, hcoord]
  have hsum : (2 * Real.pi) • intVec m =
      ∑ j : Fin d, (2 * Real.pi * (m j : ℝ)) • EuclideanSpace.single j (1 : ℝ) := by
    rw [intVec_eq_sum_smul_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
  rw [hsum]
  exact hfin Finset.univ ξ

/-- Evaluating the torus Fourier character `UnitAddTorus.mFourier k` along `unitTorusOfEuclid ξ`
yields the Euclidean character `exp (i ⟪intVec k, ξ⟫)`. -/
@[simp]
theorem mFourier_unitTorusOfEuclid (k : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus.mFourier k (unitTorusOfEuclid ξ) =
      Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) := by
  have hcoe : (unitTorusOfEuclid ξ : UnitAddTorus (Fin d)) =
      fun j ↦ ((ξ j / (2 * Real.pi) : ℝ) : UnitAddCircle) :=
    unitTorusOfEuclid_def ξ
  rw [hcoe, TauCeti.UnitAddTorus.mFourier_coe_apply, inner_intVec]
  congr 1
  have hpi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp

/-- Any continuous function `f : EuclideanSpace ℝ (Fin d) → ℂ` that is `2π`-periodic in every
coordinate direction `EuclideanSpace.single j (1 : ℝ)` factors uniquely through
`unitTorusOfEuclid` as `g ∘ unitTorusOfEuclid` for a continuous map
`g : C(UnitAddTorus (Fin d), ℂ)`. -/
theorem existsUnique_continuousMap_comp_unitTorusOfEuclid
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Continuous f)
    (hper : ∀ (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      f (ξ + (2 * Real.pi) • EuclideanSpace.single j (1 : ℝ)) = f ξ) :
    ∃! g : C(UnitAddTorus (Fin d), ℂ), ∀ ξ : EuclideanSpace ℝ (Fin d),
      g (unitTorusOfEuclid ξ) = f ξ := by
  let scale : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ WithLp.toLp 2 (fun j ↦ (2 * Real.pi) * x j)
  have hscale_cont : Continuous scale :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun j ↦ continuous_const.mul (continuous_apply j))
  have hG_per : ∀ m : Fin d → ℤ,
      Function.Periodic (f ∘ scale) (fun j : Fin d ↦ (m j : ℝ)) := by
    intro m x
    have hadd : scale (x + fun j ↦ (m j : ℝ)) = scale x + (2 * Real.pi) • intVec m := by
      ext j
      simp only [scale, Pi.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply]
      ring
    simpa [Function.comp_apply, hadd] using
      periodic_two_pi_intVec_of_periodic_single hper (scale x) m
  obtain ⟨g₀, hg₀_cont, hg₀_eq⟩ :=
    TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq (hf.comp hscale_cont) hG_per
  refine ⟨⟨g₀, hg₀_cont⟩, fun ξ ↦ ?_, fun g' hg' ↦ ?_⟩
  · have hscale_div : scale (fun j ↦ ξ j / (2 * Real.pi)) = ξ := by
      ext j
      simp [scale, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    simpa [ContinuousMap.coe_mk, unitTorusOfEuclid_def, Function.comp_apply, hscale_div] using
      hg₀_eq (fun j ↦ ξ j / (2 * Real.pi))
  · ext x
    obtain ⟨ξ, rfl⟩ := unitTorusOfEuclid_surjective x
    rw [hg' ξ]
    have hscale_div : scale (fun j ↦ ξ j / (2 * Real.pi)) = ξ := by
      ext j
      simp [scale, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    simpa [ContinuousMap.coe_mk, unitTorusOfEuclid_def, Function.comp_apply, hscale_div] using
      (hg₀_eq (fun j ↦ ξ j / (2 * Real.pi))).symm

end CoveringProjection

/-! ### 2. Torus Fourier synthesis on `AddLpOneAlgebra (Fin d → ℤ)` -/

section TorusSynthesis

variable {d : ℕ}

/-- Torus Fourier synthesis of `a : AddLpOneAlgebra (Fin d → ℤ)` as the uniformly convergent
continuous function `∑' k : Fin d → ℤ, a.ofConv k • UnitAddTorus.mFourier k` in
`C(UnitAddTorus (Fin d), ℂ)`. -/
def mFourierSynth (a : AddLpOneAlgebra (Fin d → ℤ)) : C(UnitAddTorus (Fin d), ℂ) :=
  ∑' k : Fin d → ℤ, a.ofConv k • UnitAddTorus.mFourier k

/-- Definitional equation for `mFourierSynth`. -/
theorem mFourierSynth_def (a : AddLpOneAlgebra (Fin d → ℤ)) :
    mFourierSynth a = ∑' k : Fin d → ℤ, a.ofConv k • UnitAddTorus.mFourier k := rfl

private lemma summable_norm_mFourierSynth_term (a : AddLpOneAlgebra (Fin d → ℤ)) :
    Summable fun k : Fin d → ℤ ↦ ‖a.ofConv k • UnitAddTorus.mFourier k‖ := by
  simpa only [norm_smul, UnitAddTorus.mFourier_norm, mul_one] using a.summable_norm_ofConv

/-- Uniform unconditional convergence of the Fourier synthesis series of `a`. -/
theorem hasSum_mFourierSynth (a : AddLpOneAlgebra (Fin d → ℤ)) :
    HasSum (fun k : Fin d → ℤ ↦ a.ofConv k • UnitAddTorus.mFourier k) (mFourierSynth a) :=
  (summable_norm_mFourierSynth_term a).of_norm.hasSum

/-- Pointwise unconditional convergence of `mFourierSynth a` at `x : UnitAddTorus (Fin d)`. -/
theorem hasSum_mFourierSynth_apply (a : AddLpOneAlgebra (Fin d → ℤ)) (x : UnitAddTorus (Fin d)) :
    HasSum (fun k : Fin d → ℤ ↦ a.ofConv k * UnitAddTorus.mFourier k x) (mFourierSynth a x) := by
  simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    using (hasSum_mFourierSynth a).mapL (ContinuousMap.evalCLM ℂ x)

/-- Pointwise evaluation formula `mFourierSynth a x = ∑' k, a.ofConv k * mFourier k x`. -/
@[simp, grind =]
theorem mFourierSynth_apply (a : AddLpOneAlgebra (Fin d → ℤ)) (x : UnitAddTorus (Fin d)) :
    mFourierSynth a x = ∑' k : Fin d → ℤ, a.ofConv k * UnitAddTorus.mFourier k x :=
  (hasSum_mFourierSynth_apply a x).tsum_eq.symm

/-- Contractivity of torus Fourier synthesis: `‖mFourierSynth a‖ ≤ ‖a‖`. -/
theorem norm_mFourierSynth_le (a : AddLpOneAlgebra (Fin d → ℤ)) : ‖mFourierSynth a‖ ≤ ‖a‖ :=
  (norm_tsum_le_tsum_norm (summable_norm_mFourierSynth_term a)).trans_eq <| by
    simp only [norm_smul, UnitAddTorus.mFourier_norm, mul_one, AddLpOneAlgebra.tsum_norm_ofConv]

/-- Fourier synthesis sends a point mass `single k c` to `c • UnitAddTorus.mFourier k`. -/
@[simp]
theorem mFourierSynth_single (k : Fin d → ℤ) (c : ℂ) :
    mFourierSynth (AddLpOneAlgebra.single k c) = c • UnitAddTorus.mFourier k := by
  rw [mFourierSynth_def, tsum_eq_single k, AddLpOneAlgebra.ofConv_single_self]
  intro l hl
  rw [AddLpOneAlgebra.ofConv_single_of_ne c hl, zero_smul]

/-- Fourier synthesis sends `1` to the constant function `1`. -/
@[simp]
theorem mFourierSynth_one : mFourierSynth (1 : AddLpOneAlgebra (Fin d → ℤ)) = 1 := by
  rw [AddLpOneAlgebra.one_def, mFourierSynth_single, one_smul, UnitAddTorus.mFourier_zero]

/-- Fourier synthesis sends `0` to `0`. -/
@[simp]
theorem mFourierSynth_zero : mFourierSynth (0 : AddLpOneAlgebra (Fin d → ℤ)) = 0 := by
  rw [mFourierSynth_def]
  simp_rw [AddLpOneAlgebra.ofConv_zero_apply, zero_smul, tsum_zero]

/-- Fourier synthesis preserves addition. -/
@[simp]
theorem mFourierSynth_add (a b : AddLpOneAlgebra (Fin d → ℤ)) :
    mFourierSynth (a + b) = mFourierSynth a + mFourierSynth b := by
  refine (hasSum_mFourierSynth (a + b)).unique ?_
  convert (hasSum_mFourierSynth a).add (hasSum_mFourierSynth b) using 1
  ext k
  simp [add_smul]

/-- Fourier synthesis preserves complex scalar multiplication. -/
@[simp]
theorem mFourierSynth_smul (c : ℂ) (a : AddLpOneAlgebra (Fin d → ℤ)) :
    mFourierSynth (c • a) = c • mFourierSynth a := by
  refine (hasSum_mFourierSynth (c • a)).unique ?_
  convert (hasSum_mFourierSynth a).const_smul c using 1
  ext k
  simp [mul_smul]

/-- Fourier synthesis preserves negation. -/
@[simp]
theorem mFourierSynth_neg (a : AddLpOneAlgebra (Fin d → ℤ)) :
    mFourierSynth (-a) = -mFourierSynth a := by
  simpa only [neg_one_smul] using mFourierSynth_smul (-1 : ℂ) a

/-- Fourier synthesis turns discrete convolution into pointwise multiplication. -/
@[simp]
theorem mFourierSynth_mul (a b : AddLpOneAlgebra (Fin d → ℤ)) :
    mFourierSynth (a * b) = mFourierSynth a * mFourierSynth b := by
  ext x
  rw [ContinuousMap.mul_apply, mFourierSynth_apply, mFourierSynth_apply, mFourierSynth_apply]
  have ha : Summable fun m : Fin d → ℤ ↦ ‖a.ofConv m * UnitAddTorus.mFourier m x‖ := by
    simpa [norm_mul, UnitAddTorus.norm_mFourier_apply] using a.summable_norm_ofConv
  have hb : Summable fun l : Fin d → ℤ ↦ ‖b.ofConv l * UnitAddTorus.mFourier l x‖ := by
    simpa [norm_mul, UnitAddTorus.norm_mFourier_apply] using b.summable_norm_ofConv
  refine Eq.trans (tsum_congr fun k ↦ ?_) (DiscreteConvolution.hasSum_tsum_mul_sub ha hb).tsum_eq
  rw [AddLpOneAlgebra.ofConv_mul_apply]
  refine ((a.summable_ofConv_mul_sub b k).tsum_mul_right _).symm.trans (tsum_congr fun m ↦ ?_)
  have hf : UnitAddTorus.mFourier m x * UnitAddTorus.mFourier (k - m) x =
      UnitAddTorus.mFourier k x := by
    rw [← UnitAddTorus.mFourier_add, add_sub_cancel]
  rw [← hf]
  ring

/-- Fourier synthesis intertwines the group involution with complex conjugation. -/
@[simp]
theorem mFourierSynth_star (a : AddLpOneAlgebra (Fin d → ℤ)) :
    mFourierSynth (star a) = star (mFourierSynth a) := by
  ext x
  rw [ContinuousMap.star_apply, mFourierSynth_apply, mFourierSynth_apply]
  change (∑' k : Fin d → ℤ, star (a.ofConv (-k)) * UnitAddTorus.mFourier k x) =
    starRingEnd ℂ (∑' k : Fin d → ℤ, a.ofConv k * UnitAddTorus.mFourier k x)
  refine Eq.symm <| (Complex.conj_tsum _).trans <|
    ((Equiv.neg (Fin d → ℤ)).tsum_eq _).symm.trans (tsum_congr fun k ↦ ?_)
  simp only [Equiv.neg_apply, map_mul, ← UnitAddTorus.mFourier_neg, neg_neg, RCLike.star_def]

/-- Torus Fourier synthesis bundled as a unital $\star$-algebra homomorphism
`AddLpOneAlgebra (Fin d → ℤ) →⋆ₐ[ℂ] C(UnitAddTorus (Fin d), ℂ)`. -/
def mFourierSynthStarAlgHom :
    AddLpOneAlgebra (Fin d → ℤ) →⋆ₐ[ℂ] C(UnitAddTorus (Fin d), ℂ) where
  toFun := mFourierSynth
  map_one' := mFourierSynth_one
  map_mul' := mFourierSynth_mul
  map_zero' := mFourierSynth_zero
  map_add' := mFourierSynth_add
  commutes' c := by
    rw [AddLpOneAlgebra.algebraMap_eq_single, mFourierSynth_single,
      Algebra.algebraMap_eq_smul_one, ← mFourierSynth_one, AddLpOneAlgebra.one_def,
      mFourierSynth_single, one_smul]
  map_star' := mFourierSynth_star

/-- Application of `mFourierSynthStarAlgHom` agrees with `mFourierSynth`. -/
@[simp]
theorem mFourierSynthStarAlgHom_apply (a : AddLpOneAlgebra (Fin d → ℤ)) :
    (mFourierSynthStarAlgHom : AddLpOneAlgebra (Fin d → ℤ) →⋆ₐ[ℂ] C(UnitAddTorus (Fin d), ℂ)) a =
      mFourierSynth a := rfl

/-- Torus Fourier synthesis `mFourierSynth` is continuous. -/
theorem continuous_mFourierSynth :
    Continuous (mFourierSynth (d := d)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← mFourierSynthStarAlgHom_apply,
      ← mFourierSynthStarAlgHom_apply, ← map_sub, mFourierSynthStarAlgHom_apply]
    exact norm_mFourierSynth_le (a - b)).continuous

/-- Precomposing `mFourierSynth a` with `unitTorusOfEuclid` recovers `torusFourierEval a`. -/
theorem mFourierSynth_unitTorusOfEuclid (a : AddLpOneAlgebra (Fin d → ℤ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    mFourierSynth a (unitTorusOfEuclid ξ) = torusFourierEval a ξ := by
  rw [mFourierSynth_apply, torusFourierEval_def]
  exact tsum_congr fun k ↦ by rw [mFourier_unitTorusOfEuclid]

/-- The `k`-th Fourier coefficient of `mFourierSynth a` recovers `a.ofConv k`. -/
@[simp]
theorem mFourierCoeff_mFourierSynth (a : AddLpOneAlgebra (Fin d → ℤ)) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (mFourierSynth a : UnitAddTorus (Fin d) → ℂ) k = a.ofConv k := by
  have hfun : (mFourierSynth a : UnitAddTorus (Fin d) → ℂ) =
      fun x ↦ ∑' m : Fin d → ℤ, a.ofConv m • UnitAddTorus.mFourier m x :=
    funext fun x ↦ by simp only [mFourierSynth_apply, smul_eq_mul]
  rw [hfun]
  exact TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier a.summable_norm_ofConv k

/-- Torus Fourier synthesis `mFourierSynth` is injective. -/
theorem mFourierSynth_injective :
    Function.Injective (mFourierSynth (d := d)) := fun a b hab ↦ by
  ext k
  rw [← mFourierCoeff_mFourierSynth a k, ← mFourierCoeff_mFourierSynth b k, hab]

/-- An element `a : AddLpOneAlgebra (Fin d → ℤ)` is a unit iff `mFourierSynth a` vanishes nowhere.
-/
theorem isUnit_iff_forall_mFourierSynth_ne_zero {a : AddLpOneAlgebra (Fin d → ℤ)} :
    IsUnit a ↔ ∀ x : UnitAddTorus (Fin d), mFourierSynth a x ≠ 0 := by
  rw [isUnit_addLpOneAlgebra_fin_iff]
  constructor
  · intro hne x
    obtain ⟨ξ, rfl⟩ := unitTorusOfEuclid_surjective x
    rw [mFourierSynth_unitTorusOfEuclid]
    exact hne ξ
  · intro hne ξ
    rw [← mFourierSynth_unitTorusOfEuclid]
    exact hne (unitTorusOfEuclid ξ)

/-- The complex spectrum of `a : AddLpOneAlgebra (Fin d → ℤ)` equals `Set.range (mFourierSynth a)`.
-/
theorem spectrum_eq_range_mFourierSynth (a : AddLpOneAlgebra (Fin d → ℤ)) :
    spectrum ℂ a = Set.range (mFourierSynth a) := by
  rw [spectrum_addLpOneAlgebra_fin_eq_range]
  ext z
  simp only [Set.mem_range]
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨unitTorusOfEuclid ξ, mFourierSynth_unitTorusOfEuclid a ξ⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨ξ, rfl⟩ := unitTorusOfEuclid_surjective x
    exact ⟨ξ, (mFourierSynth_unitTorusOfEuclid a ξ).symm⟩

end TorusSynthesis

/-! ### 3. Berger–Lindner (2022, Prop. 3.1) torus Wiener logarithm theorems -/

section TorusWienerLog

variable {d : ℕ}

private lemma exists_mFourierSynth_eq_of_mem_span {p : C(UnitAddTorus (Fin d), ℂ)}
    (hp : p ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d)))) :
    ∃ a : AddLpOneAlgebra (Fin d → ℤ), mFourierSynth a = p := by
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨k, rfl⟩ := hq
    exact ⟨AddLpOneAlgebra.single k 1, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add q₁ q₂ _ _ h₁ h₂ =>
    obtain ⟨a₁, rfl⟩ := h₁
    obtain ⟨a₂, rfl⟩ := h₂
    exact ⟨a₁ + a₂, by simp⟩
  | smul c q _ h =>
    obtain ⟨a, rfl⟩ := h
    exact ⟨c • a, by simp⟩

private lemma mFourierSynth_exp (a : AddLpOneAlgebra (Fin d → ℤ)) (x : UnitAddTorus (Fin d)) :
    mFourierSynth (NormedSpace.exp a) x = Complex.exp (mFourierSynth a x) := by
  let +nondep : NormedAlgebra ℚ (AddLpOneAlgebra (Fin d → ℤ)) := .restrictScalars ℚ ℂ _
  let ev : AddLpOneAlgebra (Fin d → ℤ) →ₐ[ℂ] ℂ :=
    (ContinuousMap.evalStarAlgHom ℂ ℂ x).toAlgHom.comp mFourierSynthStarAlgHom.toAlgHom
  have hev_cont : Continuous ev :=
    (ContinuousMap.evalCLM ℂ x).continuous.comp continuous_mFourierSynth
  have hmap := NormedSpace.map_exp ev hev_cont a
  simpa [ev, Complex.exp_eq_exp_ℂ] using hmap

private lemma notMem_filledHull_zero_of_subset_closedBall {K : Set ℂ}
    (hK : K ⊆ Metric.closedBall (1 : ℂ) (1 / 2)) :
    (0 : ℂ) ∉ TauCeti.filledHull K := by
  let R : Set ℂ := (fun t : ℝ ↦ -(t : ℂ)) '' Set.Ici (0 : ℝ)
  have hR_pre : IsPreconnected R :=
    (convex_Ici (0 : ℝ)).isPreconnected.image _ continuous_ofReal.neg.continuousOn
  have hR_disj : Disjoint R K := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hzK
    have hnorm : ‖-(t : ℂ) - 1‖ = t + 1 := by
      rw [show -(t : ℂ) - 1 = -((t + 1 : ℝ) : ℂ) by push_cast; ring, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg (by linarith [Set.mem_Ici.mp ht])]
    have hle := mem_closedBall_iff_norm.mp (hK hzK)
    linarith [Set.mem_Ici.mp ht]
  have hR_sub : R ⊆ connectedComponentIn Kᶜ 0 :=
    hR_pre.subset_connectedComponentIn ⟨0, Set.mem_Ici.mpr le_rfl, by simp⟩
      (Set.disjoint_left.mp hR_disj)
  have hR_unbdd : ¬ Bornology.IsBounded R := by
    intro hbdd
    obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : ℂ)
    let t : ℝ := max C 0 + 1
    have ht0 : 0 ≤ t := by positivity
    have hmem : -(t : ℂ) ∈ R := ⟨t, ht0, rfl⟩
    have hle := mem_closedBall_zero_iff.mp (hC hmem)
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0] at hle
    linarith [le_max_left C 0]
  intro hmem
  exact hR_unbdd ((TauCeti.mem_filledHull_iff.mp hmem).subset hR_sub)

/-- **Berger–Lindner (2022, Proposition 3.1) torus Wiener logarithm theorem**: if
`g ∈ C(UnitAddTorus (Fin d), ℂ)` satisfies `exp (g x) = mFourierSynth a x` for all `x`, then `g`
has an absolutely summable Fourier series
(`∃ b : AddLpOneAlgebra (Fin d → ℤ), mFourierSynth b = g`). -/
theorem exists_mFourierSynth_eq_of_exp_eq {a : AddLpOneAlgebra (Fin d → ℤ)}
    {g : C(UnitAddTorus (Fin d), ℂ)}
    (hg : ∀ x : UnitAddTorus (Fin d), Complex.exp (g x) = mFourierSynth a x) :
    ∃ b : AddLpOneAlgebra (Fin d → ℤ), mFourierSynth b = g := by
  have hg_clos : g ∈ (Submodule.span ℂ
      (Set.range (UnitAddTorus.mFourier (d := Fin d)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  obtain ⟨p, hp_span, hgp⟩ := Metric.mem_closure_iff.mp hg_clos (1 / 4) (by norm_num)
  obtain ⟨p_alg, rfl⟩ := exists_mFourierSynth_eq_of_mem_span hp_span
  have hdist : ‖g - mFourierSynth p_alg‖ < 1 / 4 := by
    simpa [dist_eq_norm] using hgp
  let w : AddLpOneAlgebra (Fin d → ℤ) := a * NormedSpace.exp (-p_alg)
  have hw_spec : spectrum ℂ w ⊆ Metric.closedBall (1 : ℂ) (1 / 2) := by
    intro z hz
    rw [spectrum_eq_range_mFourierSynth] at hz
    obtain ⟨x, rfl⟩ := hz
    have heval : mFourierSynth w x = Complex.exp (g x - mFourierSynth p_alg x) := by
      simp only [w, mFourierSynth_mul, ContinuousMap.mul_apply, mFourierSynth_exp,
        mFourierSynth_neg, ContinuousMap.neg_apply, ← hg x, Complex.exp_sub, div_eq_mul_inv,
        Complex.exp_neg]
    have hpt : ‖g x - mFourierSynth p_alg x‖ ≤ 1 / 4 :=
      ((g - mFourierSynth p_alg).norm_coe_le_norm x).trans hdist.le
    have hexp_le := Complex.norm_exp_sub_one_le (hpt.trans (by norm_num))
    rw [mem_closedBall_iff_norm, heval]
    linarith
  have hw_hull : (0 : ℂ) ∉ TauCeti.filledHull (spectrum ℂ w) :=
    notMem_filledHull_zero_of_subset_closedBall hw_spec
  obtain ⟨c, hc⟩ := NormedSpace.mem_range_exp_of_notMem_filledHull_spectrum hw_hull
  have hpc_exp : NormedSpace.exp (p_alg + c) = a := by
    let +nondep : NormedAlgebra ℚ (AddLpOneAlgebra (Fin d → ℤ)) := .restrictScalars ℚ ℂ _
    rw [NormedSpace.exp_add, hc, mul_left_comm, ← NormedSpace.exp_add, add_neg_cancel,
      NormedSpace.exp_zero, mul_one]
  have hexp_eq : ∀ x : UnitAddTorus (Fin d),
      Complex.exp (mFourierSynth (p_alg + c) x) = Complex.exp (g x) := by
    intro x
    rw [← mFourierSynth_exp, hpc_exp, hg x]
  obtain ⟨m, hm⟩ := TauCeti.exists_int_forall_eq_add_of_exp_eq
    (mFourierSynth (p_alg + c)).continuous g.continuous hexp_eq
  refine ⟨p_alg + c + AddLpOneAlgebra.single (0 : Fin d → ℤ) ((m : ℂ) * (2 * Real.pi * Complex.I)),
    ?_⟩
  ext x
  simp only [mFourierSynth_add, mFourierSynth_single, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, smul_eq_mul,
    mul_one, hm x]

/-- Euclidean $2\pi\mathbb{Z}^d$-periodic version of the Berger–Lindner torus Wiener logarithm
theorem: any continuous $2\pi\mathbb{Z}^d$-periodic logarithm `g` of `torusFourierEval a` with
`g 0 = 0` is realized as `torusFourierEval b` for some `b : AddLpOneAlgebra (Fin d → ℤ)` with
`∑' k, b.ofConv k = 0`. -/
theorem exists_torusFourierEval_eq_of_exp_eq_of_periodic
    {a : AddLpOneAlgebra (Fin d → ℤ)} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg_cont : Continuous g)
    (hg_per : ∀ (ξ : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ),
      g (ξ + (2 * Real.pi) • intVec m) = g ξ)
    (hg_exp : ∀ ξ : EuclideanSpace ℝ (Fin d), Complex.exp (g ξ) = torusFourierEval a ξ)
    (hg0 : g 0 = 0) :
    ∃ b : AddLpOneAlgebra (Fin d → ℤ),
      (∀ ξ : EuclideanSpace ℝ (Fin d), g ξ = torusFourierEval b ξ) ∧
      ∑' k : Fin d → ℤ, b.ofConv k = 0 := by
  have hsingle : ∀ (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      g (ξ + (2 * Real.pi) • EuclideanSpace.single j (1 : ℝ)) = g ξ := fun ξ j ↦ by
    rw [← intVec_single_one]
    exact hg_per ξ (Pi.single j 1)
  obtain ⟨G, hG, -⟩ := existsUnique_continuousMap_comp_unitTorusOfEuclid hg_cont hsingle
  have hG_exp : ∀ x : UnitAddTorus (Fin d), Complex.exp (G x) = mFourierSynth a x := by
    intro x
    obtain ⟨ξ, rfl⟩ := unitTorusOfEuclid_surjective x
    rw [hG ξ, hg_exp ξ, mFourierSynth_unitTorusOfEuclid]
  obtain ⟨b, hb⟩ := exists_mFourierSynth_eq_of_exp_eq hG_exp
  refine ⟨b, fun ξ ↦ ?_, ?_⟩
  · rw [← hG ξ, ← hb, mFourierSynth_unitTorusOfEuclid]
  · have hzero : torusFourierEval b 0 = 0 := by
      rw [← hG 0, ← hb, mFourierSynth_unitTorusOfEuclid] at hg0
      exact hg0
    simpa [torusFourierEval_def] using hzero

private lemma torusFourierEval_sub_single_zero (b : AddLpOneAlgebra (Fin d → ℤ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (∑' k : Fin d → ℤ, b.ofConv k * (Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) - 1)) =
      torusFourierEval b ξ - ∑' k : Fin d → ℤ, b.ofConv k := by
  have h1 : Summable fun k : Fin d → ℤ ↦
      b.ofConv k * Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) :=
    summable_torusFourierEval_term b ξ
  have h2 : Summable fun k : Fin d → ℤ ↦ b.ofConv k := b.summable_norm_ofConv.of_norm
  simp_rw [mul_sub, mul_one]
  rw [h1.tsum_sub h2, torusFourierEval_def]

/-- **Berger–Lindner (2022, Proposition 3.1) normalized logarithm decomposition**: any continuous
logarithm `ψ : EuclideanSpace ℝ (Fin d) → ℂ` of `torusFourierEval a` with `ψ 0 = 0` decomposes as
`ψ ξ = i ⟪intVec γ, ξ⟫ + ∑' k, b.ofConv k * (exp (i ⟪intVec k, ξ⟫) - 1)` for some `γ : Fin d → ℤ`
and `b : AddLpOneAlgebra (Fin d → ℤ)` with `b.ofConv 0 = 0`.
Note that `ψ 0 = 0` and `∀ ξ, exp (ψ ξ) = torusFourierEval a ξ` already entail
`torusFourierEval a 0 = 1` and `∀ ξ, torusFourierEval a ξ ≠ 0`. -/
theorem exists_intVec_log_eq_of_torusFourierEval_ne_zero
    {a : AddLpOneAlgebra (Fin d → ℤ)} {ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hψ_cont : Continuous ψ) (hψ0 : ψ 0 = 0)
    (hψ_exp : ∀ ξ : EuclideanSpace ℝ (Fin d), Complex.exp (ψ ξ) = torusFourierEval a ξ) :
    ∃ (γ : Fin d → ℤ) (b : AddLpOneAlgebra (Fin d → ℤ)), b.ofConv 0 = 0 ∧
      ∀ ξ : EuclideanSpace ℝ (Fin d),
        ψ ξ = Complex.I * (⟪intVec γ, ξ⟫_ℝ : ℂ) +
          ∑' k : Fin d → ℤ,
            b.ofConv k * (Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) - 1) := by
  have hcoord : ∀ j : Fin d, ∃ m : ℤ, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ψ (ξ + (2 * Real.pi) • EuclideanSpace.single j (1 : ℝ)) =
        ψ ξ + (m : ℂ) * (2 * Real.pi * Complex.I) := by
    intro j
    refine TauCeti.exists_int_forall_eq_add_of_exp_eq hψ_cont
      (hψ_cont.comp (continuous_id.add continuous_const)) fun ξ ↦ ?_
    rw [hψ_exp, hψ_exp, ← intVec_single_one, torusFourierEval_periodic]
  let γ : Fin d → ℤ := fun j ↦ (hcoord j).choose
  have hγ : ∀ (j : Fin d) (ξ : EuclideanSpace ℝ (Fin d)),
      ψ (ξ + (2 * Real.pi) • EuclideanSpace.single j (1 : ℝ)) =
        ψ ξ + (γ j : ℂ) * (2 * Real.pi * Complex.I) := fun j ↦ (hcoord j).choose_spec
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ ψ ξ - Complex.I * (⟪intVec γ, ξ⟫_ℝ : ℂ)
  have hg_cont : Continuous g :=
    hψ_cont.sub (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)))
  have hg0 : g 0 = 0 := by simp [g, hψ0]
  have hg_single : ∀ (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      g (ξ + (2 * Real.pi) • EuclideanSpace.single j (1 : ℝ)) = g ξ := by
    intro ξ j
    have hinner : ⟪intVec γ, ξ + (2 * Real.pi) • EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
        ⟪intVec γ, ξ⟫_ℝ + 2 * Real.pi * (γ j : ℝ) := by
      rw [inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp
    simp only [g, hγ j ξ, hinner, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast]
    push_cast
    ring
  have hg_per : ∀ (ξ : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ),
      g (ξ + (2 * Real.pi) • intVec m) = g ξ :=
    periodic_two_pi_intVec_of_periodic_single hg_single
  let a' : AddLpOneAlgebra (Fin d → ℤ) := a * AddLpOneAlgebra.single (-γ) 1
  have hg_exp : ∀ ξ : EuclideanSpace ℝ (Fin d), Complex.exp (g ξ) = torusFourierEval a' ξ := by
    intro ξ
    simp only [a', torusFourierEval_mul, torusFourierEval_single, one_mul, intVec_neg,
      inner_neg_left, Complex.ofReal_neg, mul_neg, g, Complex.exp_sub, Complex.exp_neg,
      hψ_exp ξ, div_eq_mul_inv]
  obtain ⟨b₀, hb₀_eq, hb₀_sum⟩ :=
    exists_torusFourierEval_eq_of_exp_eq_of_periodic hg_cont hg_per hg_exp hg0
  let b : AddLpOneAlgebra (Fin d → ℤ) := b₀ - AddLpOneAlgebra.single 0 (b₀.ofConv 0)
  refine ⟨γ, b, by simp [b], fun ξ ↦ ?_⟩
  have hterm_eq : ∀ k : Fin d → ℤ,
      b.ofConv k * (Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) - 1) =
        b₀.ofConv k * (Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) - 1) := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp
    · rw [AddLpOneAlgebra.ofConv_sub_apply, AddLpOneAlgebra.ofConv_single_of_ne _ hk, sub_zero]
  have htsum : (∑' k : Fin d → ℤ,
      b.ofConv k * (Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) - 1)) = g ξ := by
    rw [tsum_congr hterm_eq, torusFourierEval_sub_single_zero, hb₀_sum, sub_zero, ← hb₀_eq ξ]
  rw [htsum]
  simp only [g]
  ring

/-- Subtype-sum version over `{k : Fin d → ℤ // k ≠ 0}` of
`exists_intVec_log_eq_of_torusFourierEval_ne_zero`. -/
theorem exists_intVec_log_eq_subtype_of_torusFourierEval_ne_zero
    {a : AddLpOneAlgebra (Fin d → ℤ)} {ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hψ_cont : Continuous ψ) (hψ0 : ψ 0 = 0)
    (hψ_exp : ∀ ξ : EuclideanSpace ℝ (Fin d), Complex.exp (ψ ξ) = torusFourierEval a ξ) :
    ∃ (γ : Fin d → ℤ) (b : AddLpOneAlgebra (Fin d → ℤ)), b.ofConv 0 = 0 ∧
      ∀ ξ : EuclideanSpace ℝ (Fin d),
        ψ ξ = Complex.I * (⟪intVec γ, ξ⟫_ℝ : ℂ) +
          ∑' k : {k : Fin d → ℤ // k ≠ 0},
            b.ofConv k.1 * (Complex.exp (Complex.I * (⟪intVec k.1, ξ⟫_ℝ : ℂ)) - 1) := by
  obtain ⟨γ, b, hb0, hrep⟩ := exists_intVec_log_eq_of_torusFourierEval_ne_zero hψ_cont hψ0 hψ_exp
  refine ⟨γ, b, hb0, fun ξ ↦ ?_⟩
  rw [hrep ξ]
  congr 1
  refine (tsum_subtype_eq_of_support_subset
    (f := fun k : Fin d → ℤ ↦
      b.ofConv k * (Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) - 1))
    (s := {k : Fin d → ℤ | k ≠ 0}) ?_).symm
  intro k hk
  simp only [Function.mem_support, ne_eq] at hk ⊢
  rintro rfl
  simp at hk

/-- Existence of a normalized continuous logarithm with the Berger–Lindner representation directly
from `torusFourierEval a 0 = 1` and `∀ ξ, torusFourierEval a ξ ≠ 0`. -/
theorem exists_log_intVec_eq_of_torusFourierEval_ne_zero
    {a : AddLpOneAlgebra (Fin d → ℤ)} (ha0 : torusFourierEval a 0 = 1)
    (hane : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0) :
    ∃ (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (γ : Fin d → ℤ) (b : AddLpOneAlgebra (Fin d → ℤ)),
      Continuous ψ ∧ ψ 0 = 0 ∧
      (∀ ξ : EuclideanSpace ℝ (Fin d), Complex.exp (ψ ξ) = torusFourierEval a ξ) ∧
      b.ofConv 0 = 0 ∧
      (∀ ξ : EuclideanSpace ℝ (Fin d),
        ψ ξ = Complex.I * (⟪intVec γ, ξ⟫_ℝ : ℂ) +
          ∑' k : Fin d → ℤ,
            b.ofConv k * (Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) - 1)) := by
  have hsc : IsSimplyConnected (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
    (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin d))).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨ψ₀, hψ₀_cont, hψ₀_exp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    (continuous_torusFourierEval a).continuousOn (by rintro ⟨ξ, -, hξ⟩; exact hane ξ hξ)
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ ψ₀ ξ - ψ₀ 0
  have hψ_cont : Continuous ψ := (continuousOn_univ.mp hψ₀_cont).sub continuous_const
  have hψ0 : ψ 0 = 0 := sub_self (ψ₀ 0)
  have hψ_exp : ∀ ξ : EuclideanSpace ℝ (Fin d), Complex.exp (ψ ξ) = torusFourierEval a ξ := by
    intro ξ
    have h0 : Complex.exp (ψ₀ 0) = 1 := by
      simpa [ha0] using hψ₀_exp (Set.mem_univ (0 : EuclideanSpace ℝ (Fin d)))
    rw [Complex.exp_sub, h0, div_one]
    exact hψ₀_exp (Set.mem_univ ξ)
  obtain ⟨γ, b, hb0, hrep⟩ := exists_intVec_log_eq_of_torusFourierEval_ne_zero hψ_cont hψ0 hψ_exp
  exact ⟨ψ, γ, b, hψ_cont, hψ0, hψ_exp, hb0, hrep⟩

end TorusWienerLog

/-! ### 4. Explicit positive and negative witnesses on `Fin 2 → ℤ` -/

section WitnessesFinTwo

/-- Positive witness on `Fin 2 → ℤ`: `2 + single (Pi.single 0 1) 1` admits a continuous logarithm
representation obtained via `Complex.exists_continuousOn_eqOn_exp_comp` on contractible
`EuclideanSpace ℝ (Fin 2)` and `exists_intVec_log_eq_of_torusFourierEval_ne_zero`. -/
theorem exists_log_rep_two_add_single_finTwo :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ) (γ : Fin 2 → ℤ) (b : AddLpOneAlgebra (Fin 2 → ℤ)),
      Continuous ψ ∧
      (∀ ξ : EuclideanSpace ℝ (Fin 2),
        Complex.exp (ψ ξ) = torusFourierEval ((2 : AddLpOneAlgebra (Fin 2 → ℤ)) +
          AddLpOneAlgebra.single (Pi.single (0 : Fin 2) (1 : ℤ)) 1) ξ) ∧
      b.ofConv 0 = 0 ∧
      (∀ ξ : EuclideanSpace ℝ (Fin 2),
        ψ ξ = Complex.log 3 + Complex.I * (⟪intVec γ, ξ⟫_ℝ : ℂ) +
          ∑' k : Fin 2 → ℤ,
            b.ofConv k * (Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) - 1)) := by
  let a : AddLpOneAlgebra (Fin 2 → ℤ) :=
    (2 : AddLpOneAlgebra (Fin 2 → ℤ)) + AddLpOneAlgebra.single (Pi.single (0 : Fin 2) (1 : ℤ)) 1
  have heval (ξ : EuclideanSpace ℝ (Fin 2)) :
      torusFourierEval a ξ =
        2 + Complex.exp (Complex.I * (⟪intVec (Pi.single (0 : Fin 2) (1 : ℤ)), ξ⟫_ℝ : ℂ)) := by
    dsimp only [a]
    rw [torusFourierEval_add, show (2 : AddLpOneAlgebra (Fin 2 → ℤ)) = 1 + 1 from
      one_add_one_eq_two.symm, torusFourierEval_add, torusFourierEval_one, torusFourierEval_single,
      one_mul, one_add_one_eq_two]
  have hane : ∀ ξ : EuclideanSpace ℝ (Fin 2), torusFourierEval a ξ ≠ 0 := by
    intro ξ h0
    rw [heval] at h0
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left h0)
    rw [norm_neg, norm_exp_I_inner_intVec] at hnorm
    norm_num at hnorm
  let a₁ : AddLpOneAlgebra (Fin 2 → ℤ) := (3 : ℂ)⁻¹ • a
  have ha₁_ne : ∀ ξ : EuclideanSpace ℝ (Fin 2), torusFourierEval a₁ ξ ≠ 0 := fun ξ ↦ by
    rw [torusFourierEval_smul]
    exact mul_ne_zero (inv_ne_zero (by norm_num)) (hane ξ)
  have ha₁_0 : torusFourierEval a₁ 0 = 1 := by
    rw [torusFourierEval_smul, heval 0, inner_zero_right, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
    norm_num
  have hsc : IsSimplyConnected (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin 2))).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨ψ₀, hψ₀_cont, hψ₀_exp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    (continuous_torusFourierEval a₁).continuousOn (by rintro ⟨ξ, -, hξ⟩; exact ha₁_ne ξ hξ)
  let ψ₁ : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦ ψ₀ ξ - ψ₀ 0
  have hψ₁_cont : Continuous ψ₁ := (continuousOn_univ.mp hψ₀_cont).sub continuous_const
  have hψ₁_0 : ψ₁ 0 = 0 := sub_self (ψ₀ 0)
  have hψ₁_exp : ∀ ξ : EuclideanSpace ℝ (Fin 2), Complex.exp (ψ₁ ξ) = torusFourierEval a₁ ξ := by
    intro ξ
    have h0 : Complex.exp (ψ₀ 0) = 1 := by
      simpa [ha₁_0] using hψ₀_exp (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
    rw [Complex.exp_sub, h0, div_one]
    exact hψ₀_exp (Set.mem_univ ξ)
  obtain ⟨γ, b, hb0, hrep⟩ :=
    exists_intVec_log_eq_of_torusFourierEval_ne_zero hψ₁_cont hψ₁_0 hψ₁_exp
  refine ⟨fun ξ ↦ Complex.log 3 + ψ₁ ξ, γ, b, continuous_const.add hψ₁_cont, fun ξ ↦ ?_, hb0,
    fun ξ ↦ ?_⟩
  · rw [Complex.exp_add, Complex.exp_log (by norm_num), hψ₁_exp ξ, torusFourierEval_smul]
    ring
  · dsimp only
    rw [hrep ξ]
    ring

/-- Negative/sharpness witness on `Fin 2 → ℤ`: `1 - single (Pi.single 0 1) 1` admits no continuous
logarithm because its torus Fourier evaluation vanishes at `0`. -/
theorem not_exists_continuous_log_one_sub_single_finTwo :
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 2) → ℂ, Continuous ψ ∧
      ∀ ξ : EuclideanSpace ℝ (Fin 2),
        Complex.exp (ψ ξ) = torusFourierEval ((1 : AddLpOneAlgebra (Fin 2 → ℤ)) -
          AddLpOneAlgebra.single (Pi.single (0 : Fin 2) (1 : ℤ)) 1) ξ := by
  rintro ⟨ψ, -, hψ⟩
  have h0 : torusFourierEval ((1 : AddLpOneAlgebra (Fin 2 → ℤ)) -
      AddLpOneAlgebra.single (Pi.single (0 : Fin 2) (1 : ℤ)) 1) 0 = 0 := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ, torusFourierEval_add, torusFourierEval_one,
      torusFourierEval_smul, torusFourierEval_single, inner_zero_right, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero]
    ring
  exact Complex.exp_ne_zero (ψ 0) (by rw [hψ 0, h0])

/-- Negative/sharpness witness on `UnitAddTorus (Fin 2)`: `1 - single (Pi.single 0 1) 1` admits
no continuous logarithm `g : C(UnitAddTorus (Fin 2), ℂ)` because `mFourierSynth` vanishes at `0`. -/
theorem not_exists_mFourierSynth_exp_one_sub_single_finTwo :
    ¬ ∃ g : C(UnitAddTorus (Fin 2), ℂ),
      ∀ x : UnitAddTorus (Fin 2),
        Complex.exp (g x) = mFourierSynth ((1 : AddLpOneAlgebra (Fin 2 → ℤ)) -
          AddLpOneAlgebra.single (Pi.single (0 : Fin 2) (1 : ℤ)) 1) x := by
  rintro ⟨g, hg⟩
  refine not_exists_continuous_log_one_sub_single_finTwo
    ⟨fun ξ ↦ g (unitTorusOfEuclid ξ), g.continuous.comp continuous_unitTorusOfEuclid, fun ξ ↦ ?_⟩
  rw [hg (unitTorusOfEuclid ξ), mFourierSynth_unitTorusOfEuclid]

end WitnessesFinTwo

end DiscreteConvolution
