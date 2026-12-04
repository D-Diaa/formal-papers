/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DistinguishedLog
public import PaperLib.Analysis.Fourier.MultidimWienerAlgebra

import PaperLib.Analysis.BanachAlgebra.ExponentialSurjectivity
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Torus Winding, Exponential Factorization, and Real Berger–Lindner Representation

This module develops the coordinate winding vector, the complex exponential factorization theorem,
and the real-coefficient Berger–Lindner characteristic-function representation on the
multidimensional discrete convolution Banach algebra
`DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)`, together with uniqueness, agreement with
`PaperLib.Complex.continuousLog` along rays, and separating witnesses on `Fin 2 → ℤ`.

## Main definitions

* `PaperLib.DiscreteConvolution.torusWinding`: coordinate winding vector on
  `AddLpOneAlgebra (Fin d → ℤ)`.

## Main results

* **Coordinate winding vector**: `PaperLib.DiscreteConvolution.torusWinding_def`,
  `PaperLib.DiscreteConvolution.exists_continuous_exp_eq_torusFourierEval`,
  `PaperLib.DiscreteConvolution.continuous_log_add_period_single`,
  `PaperLib.DiscreteConvolution.continuous_log_add_period`,
  `PaperLib.DiscreteConvolution.distinguishedLog_slice_two_pi`,
  `PaperLib.DiscreteConvolution.torusWinding_single`,
  `PaperLib.DiscreteConvolution.torusWinding_mul`,
  `PaperLib.DiscreteConvolution.torusWinding_exp`.
* **Complex torus exponential factorization**:
  `PaperLib.DiscreteConvolution.torusFourierEval_exp`,
  `PaperLib.DiscreteConvolution.torusFourierEval_injective`,
  `PaperLib.DiscreteConvolution.exists_eq_single_mul_exp_of_forall_torusFourierEval_ne_zero`,
  `PaperLib.DiscreteConvolution.isUnit_iff_exists_single_mul_exp`,
  `PaperLib.DiscreteConvolution.eq_of_single_mul_exp_eq`,
  `PaperLib.DiscreteConvolution.existsUnique_eq_single_mul_exp_of_torusFourierEval_zero_eq_one`,
  `PaperLib.DiscreteConvolution.existsUnique_eq_single_mul_exp_of_im_ofConv_zero_mem_Ioc`.
* **Real-coefficient Berger–Lindner factorization and distinguished logarithm**:
  `PaperLib.DiscreteConvolution.im_ofConv_eq_zero_of_eq_single_mul_exp`,
  `PaperLib.DiscreteConvolution.exists_real_torus_factorization_addLpOneAlgebra`,
  `PaperLib.DiscreteConvolution.existsUnique_real_torus_factorization`,
  `PaperLib.DiscreteConvolution.distinguishedLog_torusFourierEval_ray`,
  `PaperLib.DiscreteConvolution.tendsto_distinguishedLog_torusFourierEval_ray_div_atTop`.

## References

* D. Berger and A. Lindner, *A Cramér–Wold device for infinite divisibility of $\mathbb{Z}^d$-valued
  distributions*, Bernoulli 28 (2022), 1276–1283, DOI `10.3150/21-bej1386`.
* N. Wiener, *Tauberian Theorems*, Annals of Mathematics 33 (1932), 1–100,
  DOI `10.2307/1968102`.
* H. R. Pitt, *A Theorem on Absolutely Convergent Trigonometrical Series*, Studies in Applied
  Mathematics 16 (1937), 191–195, DOI `10.1002/sapm1937161191`.
* E. Kaniuth, *A Course in Commutative Banach Algebras*, Springer, 2008,
  DOI `10.1007/978-0-387-72476-8`.
* W. Rudin, *Fourier Analysis on Groups*, Wiley, 1990, DOI `10.1002/9781118165621`.
-/

public section

noncomputable section

open DiscreteConvolution Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace

namespace PaperLib.DiscreteConvolution

/-! ### Private torus-lifting and conjugation helpers -/

section Helpers

private lemma two_pi_I_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma isUnit_single_one {d : ℕ} (γ : Fin d → ℤ) :
    IsUnit (AddLpOneAlgebra.single γ (1 : ℂ)) :=
  ⟨⟨AddLpOneAlgebra.single γ 1, AddLpOneAlgebra.single (-γ) 1,
    by simp [← AddLpOneAlgebra.one_def], by simp [← AddLpOneAlgebra.one_def]⟩, rfl⟩

private lemma single_zero_zero {d : ℕ} :
    AddLpOneAlgebra.single (0 : Fin d → ℤ) (0 : ℂ) = 0 := by
  ext k
  by_cases hk : k = 0
  · subst hk; simp
  · rw [AddLpOneAlgebra.ofConv_single_of_ne _ hk, AddLpOneAlgebra.ofConv_zero_apply]

private lemma tsum_ite_eq_zero {d : ℕ} (c : ℂ) :
    (∑' k : Fin d → ℤ, if k = 0 then c else (0 : ℂ)) = c := by
  classical
  rw [tsum_eq_single (0 : Fin d → ℤ)]
  · simp
  · intro k hk; simp [hk]

private lemma torusFourierEval_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → AddLpOneAlgebra (Fin d → ℤ)) (ξ : EuclideanSpace ℝ (Fin d)) :
    torusFourierEval (∑ i ∈ s, f i) ξ = ∑ i ∈ s, torusFourierEval (f i) ξ := by
  simpa only [torusFourierEvalStarAlgHom_apply] using map_sum (torusFourierEvalStarAlgHom ξ) f s

private def toUnitAddTorusScaled {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus (Fin d) :=
  fun i ↦ (((2 * Real.pi)⁻¹ * ξ i : ℝ) : UnitAddCircle)

private def fromUnitTorusCoord {d : ℕ} (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (2 * Real.pi) • WithLp.toLp 2 x

private lemma toUnitAddTorusScaled_fromUnitTorusCoord {d : ℕ} (x : Fin d → ℝ) :
    toUnitAddTorusScaled (fromUnitTorusCoord x) = fun i ↦ (x i : UnitAddCircle) := by
  ext i
  change (((2 * Real.pi)⁻¹ * (2 * Real.pi * x i) : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
  rw [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

private lemma fromUnitTorusCoord_inv {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    fromUnitTorusCoord (fun i ↦ (2 * Real.pi)⁻¹ * ξ i) = ξ := by
  ext i
  change 2 * Real.pi * ((2 * Real.pi)⁻¹ * ξ i) = ξ i
  rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]

private lemma mFourier_toUnitAddTorusScaled {d : ℕ} (k : Fin d → ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus.mFourier k (toUnitAddTorusScaled ξ) =
      Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) := by
  change UnitAddTorus.mFourier k (fun i ↦ (((2 * Real.pi)⁻¹ * ξ i : ℝ) : UnitAddCircle)) = _
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply, inner_intVec, Complex.ofReal_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine congrArg Complex.exp (Finset.sum_congr rfl fun i _ ↦ ?_)
  push_cast
  field_simp

private def conjCoeffs {d : ℕ} (a : AddLpOneAlgebra (Fin d → ℤ)) :
    AddLpOneAlgebra (Fin d → ℤ) :=
  AddLpOneAlgebra.toConv ⟨fun k ↦ starRingEnd ℂ (a.ofConv k), by
    refine memℓp_gen ?_
    simpa only [ENNReal.toReal_one, Real.rpow_one, RCLike.norm_conj] using a.summable_norm_ofConv⟩

private lemma ofConv_conjCoeffs_apply {d : ℕ} (a : AddLpOneAlgebra (Fin d → ℤ))
    (k : Fin d → ℤ) : (conjCoeffs a).ofConv k = starRingEnd ℂ (a.ofConv k) := rfl

private lemma torusFourierEval_conjCoeffs {d : ℕ} (a : AddLpOneAlgebra (Fin d → ℤ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    torusFourierEval (conjCoeffs a) ξ = starRingEnd ℂ (torusFourierEval a (-ξ)) := by
  rw [torusFourierEval_def, torusFourierEval_def, Complex.conj_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [ofConv_conjCoeffs_apply, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, inner_neg_right, Complex.ofReal_neg]
  congr 1
  ring_nf

private lemma algebraMap_neg_two_pi_I_exp {d : ℕ} (m : ℤ) :
    NormedSpace.exp
        (-AddLpOneAlgebra.single (0 : Fin d → ℤ) ((m : ℂ) * (2 * Real.pi * Complex.I))) = 1 := by
  let +nondep : NormedAlgebra ℚ (AddLpOneAlgebra (Fin d → ℤ)) := .restrictScalars ℚ ℂ _
  rw [← AddLpOneAlgebra.algebraMap_eq_single, ← map_neg, ← NormedSpace.algebraMap_exp_comm,
    ← Complex.exp_eq_exp_ℂ, Complex.exp_neg, Complex.exp_int_mul_two_pi_mul_I, inv_one, map_one]

end Helpers

/-! ### Exponential commutation and Fourier injectivity on `AddLpOneAlgebra (Fin d → ℤ)` -/

section FourierAlgebra

variable {d : ℕ}

/-- For every frequency `ξ : EuclideanSpace ℝ (Fin d)`, the character `torusFourierEvalStarAlgHom ξ`
is continuous on `AddLpOneAlgebra (Fin d → ℤ)`. -/
theorem continuous_torusFourierEvalStarAlgHom (ξ : EuclideanSpace ℝ (Fin d)) :
    Continuous (torusFourierEvalStarAlgHom ξ) :=
  AddMonoidHomClass.continuous_of_bound (torusFourierEvalStarAlgHom ξ) 1 fun a ↦ by
    simpa only [torusFourierEvalStarAlgHom_apply, one_mul] using norm_torusFourierEval_le a ξ

/-- The multidimensional torus Fourier transform turns the Banach-algebra exponential into the
pointwise complex exponential:
`torusFourierEval (NormedSpace.exp b) ξ = Complex.exp (torusFourierEval b ξ)`. -/
@[simp]
theorem torusFourierEval_exp (b : AddLpOneAlgebra (Fin d → ℤ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    torusFourierEval (NormedSpace.exp b) ξ = Complex.exp (torusFourierEval b ξ) := by
  let +nondep : NormedAlgebra ℚ (AddLpOneAlgebra (Fin d → ℤ)) := .restrictScalars ℚ ℂ _
  rw [← torusFourierEvalStarAlgHom_apply,
    NormedSpace.map_exp (torusFourierEvalStarAlgHom ξ)
      (continuous_torusFourierEvalStarAlgHom ξ) b,
    ← Complex.exp_eq_exp_ℂ, torusFourierEvalStarAlgHom_apply]

/-- **Multidimensional Fourier uniqueness on `AddLpOneAlgebra (Fin d → ℤ)`**: `torusFourierEval`
is injective. -/
theorem torusFourierEval_injective : Function.Injective (torusFourierEval (d := d)) := by
  intro a b hab
  let f : AddLpOneAlgebra (Fin d → ℤ) → UnitAddTorus (Fin d) → ℂ :=
    fun x z ↦ ∑' k : Fin d → ℤ, x.ofConv k • UnitAddTorus.mFourier k z
  have hf_val (x : AddLpOneAlgebra (Fin d → ℤ)) (y : Fin d → ℝ) :
      f x (fun i ↦ (y i : UnitAddCircle)) = torusFourierEval x (fromUnitTorusCoord y) := by
    simp only [f, torusFourierEval_def]
    refine tsum_congr fun k ↦ ?_
    rw [← toUnitAddTorusScaled_fromUnitTorusCoord, mFourier_toUnitAddTorusScaled, smul_eq_mul]
  have hf_eq : f a = f b := by
    ext z
    obtain ⟨y, hy⟩ := TauCeti.UnitAddTorus.surjective_coe z
    rw [← hy, hf_val, hf_val, hab]
  ext k
  have ha_coeff := TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier a.summable_norm_ofConv k
  have hb_coeff := TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier b.summable_norm_ofConv k
  change UnitAddTorus.mFourierCoeff (f a) k = a.ofConv k at ha_coeff
  change UnitAddTorus.mFourierCoeff (f b) k = b.ofConv k at hb_coeff
  rw [← ha_coeff, ← hb_coeff, hf_eq]

/-- Two elements of `AddLpOneAlgebra (Fin d → ℤ)` are equal if and only if their torus Fourier
transforms agree everywhere on `EuclideanSpace ℝ (Fin d)`. -/
theorem torusFourierEval_eq_iff {a b : AddLpOneAlgebra (Fin d → ℤ)} :
    a = b ↔ ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ = torusFourierEval b ξ :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ torusFourierEval_injective (funext h)⟩

/-- An element of `AddLpOneAlgebra (Fin d → ℤ)` is zero if and only if its torus Fourier transform
vanishes identically. -/
theorem torusFourierEval_eq_zero_iff {a : AddLpOneAlgebra (Fin d → ℤ)} :
    a = 0 ↔ ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ = 0 := by
  simpa only [torusFourierEval_zero] using torusFourierEval_eq_iff (a := a) (b := 0)

/-- Any normalized coordinate slice `t ↦ torusFourierEval a (ξ + t • e_j) / torusFourierEval a ξ`
of a nowhere-vanishing element admits a distinguished logarithm. -/
theorem hasDistinguishedLog_slice {a : AddLpOneAlgebra (Fin d → ℤ)}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    PaperLib.Complex.HasDistinguishedLog
      (fun t : ℝ ↦ torusFourierEval a (ξ + t • intVec (Pi.single j 1)) / torusFourierEval a ξ) :=
  PaperLib.Complex.hasDistinguishedLog_iff.mpr
    ⟨((continuous_torusFourierEval a).comp
        (continuous_const.add (continuous_id.smul continuous_const))).div_const _,
      fun _ ↦ div_ne_zero (ha _) (ha ξ),
      by simp [div_self (ha ξ)]⟩

/-- Along any ray `t ↦ t • ξ`, a normalized nowhere-vanishing element with
`torusFourierEval a 0 = 1` admits a distinguished logarithm. -/
theorem hasDistinguishedLog_ray {a : AddLpOneAlgebra (Fin d → ℤ)}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0)
    (ha0 : torusFourierEval a 0 = 1) (ξ : EuclideanSpace ℝ (Fin d)) :
    PaperLib.Complex.HasDistinguishedLog (fun t : ℝ ↦ torusFourierEval a (t • ξ)) :=
  PaperLib.Complex.hasDistinguishedLog_iff.mpr
    ⟨(continuous_torusFourierEval a).comp (continuous_id.smul continuous_const),
      fun _ ↦ ha _,
      by simpa only [zero_smul] using ha0⟩

end FourierAlgebra

/-! ### Coordinate winding vector and global covering logarithms -/

section Winding

variable {d : ℕ}

/-- The `j`-th coordinate winding number of `a : AddLpOneAlgebra (Fin d → ℤ)`, extracted as the
rounded integer period of `PaperLib.Complex.continuousArg` along the `j`-th coordinate circle from
`0` to `2 * π`. -/
def torusWinding (a : AddLpOneAlgebra (Fin d → ℤ)) (j : Fin d) : ℤ :=
  round (PaperLib.Complex.continuousArg
    (fun t : ℝ ↦ torusFourierEval a (t • intVec (Pi.single j 1)) / torusFourierEval a 0)
    (2 * Real.pi) / (2 * Real.pi))

/-- Definitional equation for `torusWinding`. -/
theorem torusWinding_def (a : AddLpOneAlgebra (Fin d → ℤ)) (j : Fin d) :
    torusWinding a j = round (PaperLib.Complex.continuousArg
      (fun t : ℝ ↦ torusFourierEval a (t • intVec (Pi.single j 1)) / torusFourierEval a 0)
      (2 * Real.pi) / (2 * Real.pi)) := by rfl

/-- **Global covering logarithm**: every nowhere-vanishing `torusFourierEval a` lifts to a
continuous logarithm `L : EuclideanSpace ℝ (Fin d) → ℂ` normalized by
`L 0 = Complex.log (torusFourierEval a 0)`. -/
theorem exists_continuous_exp_eq_torusFourierEval {a : AddLpOneAlgebra (Fin d → ℤ)}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0) :
    ∃ L : EuclideanSpace ℝ (Fin d) → ℂ,
      Continuous L ∧ L 0 = Complex.log (torusFourierEval a 0) ∧
        ∀ ξ : EuclideanSpace ℝ (Fin d), Complex.exp (L ξ) = torusFourierEval a ξ := by
  have hcontract : ContractibleSpace (EuclideanSpace ℝ (Fin d)) :=
    RealTopologicalVectorSpace.contractibleSpace
  have hsc : SimplyConnectedSpace (EuclideanSpace ℝ (Fin d)) :=
    SimplyConnectedSpace.ofContractible _
  have hlpc : LocallyPathConnectedSpace (EuclideanSpace ℝ (Fin d)) :=
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm.locallyPathConnectedSpace
  let p : ℂ → {z : ℂ // z ≠ 0} := fun z ↦ ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  have hcov : IsCoveringMap p := Complex.isCoveringMap_exp
  let F : C(EuclideanSpace ℝ (Fin d), {z : ℂ // z ≠ 0}) :=
    ⟨fun ξ ↦ ⟨torusFourierEval a ξ, ha ξ⟩, (continuous_torusFourierEval a).subtype_mk _⟩
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := hcov.existsUnique_continuousMap_lifts F 0
    (Complex.log (torusFourierEval a 0))
    (Subtype.ext (by simp [p, F, Complex.exp_log (ha 0)]))
  exact ⟨L, L.continuous, hL0, fun ξ ↦ congrArg Subtype.val (congrFun hL ξ)⟩

private lemma continuous_log_add_period_base {a : AddLpOneAlgebra (Fin d → ℤ)}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0) (j : Fin d) :
    PaperLib.Complex.continuousLog
        (fun t : ℝ ↦ torusFourierEval a (t • intVec (Pi.single j 1)) / torusFourierEval a 0)
        (2 * Real.pi) =
      (torusWinding a j : ℂ) * (2 * Real.pi * Complex.I) := by
  let φ : ℝ → ℂ := fun t ↦ torusFourierEval a (t • intVec (Pi.single j 1)) / torusFourierEval a 0
  have hφ : PaperLib.Complex.HasDistinguishedLog φ := by
    simpa only [φ, zero_add] using hasDistinguishedLog_slice ha 0 j
  have hper : φ (2 * Real.pi) = 1 := by
    have hp := torusFourierEval_periodic a 0 (Pi.single j 1)
    rw [zero_add] at hp
    simp only [φ, hp, div_self (ha 0)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp
    (hφ.isDistinguishedLog_continuousLog.exp_eq (2 * Real.pi) ▸ hper)
  have harg : PaperLib.Complex.continuousArg φ (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) := by
    rw [PaperLib.Complex.continuousArg_apply, hn]
    simp [mul_assoc]
  have hwind : torusWinding a j = n := by
    rw [torusWinding_def]
    change round (PaperLib.Complex.continuousArg φ (2 * Real.pi) / (2 * Real.pi)) = n
    rw [harg, mul_div_cancel_right₀ _ Real.two_pi_pos.ne', round_intCast]
  rw [hwind, hn]

/-- Every continuous global logarithm `L` of `torusFourierEval a` shifts by
`torusWinding a j * (2 * π * I)` under translation by `(2 * π) • intVec (Pi.single j 1)`. -/
theorem continuous_log_add_period_single {a : AddLpOneAlgebra (Fin d → ℤ)}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0)
    {L : EuclideanSpace ℝ (Fin d) → ℂ} (hL : Continuous L)
    (hL_exp : ∀ ξ : EuclideanSpace ℝ (Fin d), Complex.exp (L ξ) = torusFourierEval a ξ)
    (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    L (ξ + (2 * Real.pi) • intVec (Pi.single j 1)) =
      L ξ + (torusWinding a j : ℂ) * (2 * Real.pi * Complex.I) := by
  have hper : ∀ η : EuclideanSpace ℝ (Fin d),
      Complex.exp (L η) = Complex.exp (L (η + (2 * Real.pi) • intVec (Pi.single j 1))) := by
    intro η
    rw [hL_exp, hL_exp, torusFourierEval_periodic]
  obtain ⟨m, hm⟩ := TauCeti.exists_int_forall_eq_add_of_exp_eq
    (u := L) (v := fun η ↦ L (η + (2 * Real.pi) • intVec (Pi.single j 1)))
    hL (hL.comp (continuous_id.add continuous_const)) hper
  let φ : ℝ → ℂ := fun t ↦ torusFourierEval a (t • intVec (Pi.single j 1)) / torusFourierEval a 0
  have hslice_eq := PaperLib.Complex.continuousLog_eq_of_continuous_of_exp_eq
    (f := φ) (L := fun t : ℝ ↦ L (t • intVec (Pi.single j 1)) - L 0)
    ((hL.comp (continuous_id.smul continuous_const)).sub continuous_const) (by simp)
    (fun s ↦ by rw [Complex.exp_sub, hL_exp, hL_exp])
  have hm_eq : (m : ℂ) * (2 * Real.pi * Complex.I) =
      (torusWinding a j : ℂ) * (2 * Real.pi * Complex.I) := by
    have h0 := hm 0
    rw [zero_add] at h0
    have hval := congrFun hslice_eq (2 * Real.pi)
    rw [continuous_log_add_period_base ha j, h0] at hval
    linear_combination -hval
  rw [hm ξ, hm_eq]

/-- Under an arbitrary integer lattice shift `(2 * π) • intVec m`, every continuous logarithm `L` of
`torusFourierEval a` increases by `(∑ j, torusWinding a j * m j) * (2 * π * I)`. -/
theorem continuous_log_add_period {a : AddLpOneAlgebra (Fin d → ℤ)}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0)
    {L : EuclideanSpace ℝ (Fin d) → ℂ} (hL : Continuous L)
    (hL_exp : ∀ ξ : EuclideanSpace ℝ (Fin d), Complex.exp (L ξ) = torusFourierEval a ξ)
    (ξ : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    L (ξ + (2 * Real.pi) • intVec m) =
      L ξ + ((∑ j : Fin d, torusWinding a j * m j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
  have hstep (j : Fin d) (k : ℤ) (η : EuclideanSpace ℝ (Fin d)) :
      L (η + (2 * Real.pi) • intVec (Pi.single j k)) =
        L η + ((torusWinding a j * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    induction k using Int.induction_on generalizing η with
    | zero => simp
    | succ n ih =>
      have hvec : intVec (Pi.single j ((n : ℤ) + 1)) =
          intVec (Pi.single j (n : ℤ)) + intVec (Pi.single j 1) := by
        rw [← intVec_add, Pi.single_add]
      rw [hvec, smul_add, ← add_assoc, continuous_log_add_period_single ha hL hL_exp, ih η]
      push_cast; ring
    | pred n ih =>
      have hvec : intVec (Pi.single j (-(n : ℤ))) =
          intVec (Pi.single j (-(n : ℤ) - 1)) + intVec (Pi.single j 1) := by
        rw [← intVec_add, ← Pi.single_add, sub_add_cancel]
      have hneg := ih η
      have hshift := continuous_log_add_period_single ha hL hL_exp
        (η + (2 * Real.pi) • intVec (Pi.single j (-(n : ℤ) - 1))) j
      rw [add_assoc, ← smul_add, ← hvec, hneg] at hshift
      push_cast at hshift ⊢
      linear_combination -hshift
  have hsum : ∀ s : Finset (Fin d), ∀ η : EuclideanSpace ℝ (Fin d),
      L (η + (2 * Real.pi) • intVec (∑ j ∈ s, Pi.single j (m j))) =
        L η + ((∑ j ∈ s, torusWinding a j * m j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      intro η
      rw [Finset.sum_insert hj, intVec_add, smul_add, ← add_assoc, ih, hstep, Finset.sum_insert hj]
      push_cast; ring
  have hm_decomp : (∑ j : Fin d, Pi.single j (m j)) = m := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  simpa only [hm_decomp] using hsum Finset.univ ξ

/-- Along every `j`-coordinate circle starting at any basepoint `ξ`,
`PaperLib.Complex.continuousLog` increases by `torusWinding a j * (2 * π * I)`. -/
theorem distinguishedLog_slice_two_pi {a : AddLpOneAlgebra (Fin d → ℤ)}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    PaperLib.Complex.continuousLog
        (fun t : ℝ ↦ torusFourierEval a (ξ + t • intVec (Pi.single j 1)) / torusFourierEval a ξ)
        (2 * Real.pi) =
      (torusWinding a j : ℂ) * (2 * Real.pi * Complex.I) := by
  obtain ⟨L, hL, -, hL_exp⟩ := exists_continuous_exp_eq_torusFourierEval ha
  have hslice_eq := PaperLib.Complex.continuousLog_eq_of_continuous_of_exp_eq
    (f := fun t : ℝ ↦ torusFourierEval a (ξ + t • intVec (Pi.single j 1)) / torusFourierEval a ξ)
    (L := fun t : ℝ ↦ L (ξ + t • intVec (Pi.single j 1)) - L ξ)
    ((hL.comp (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const)
    (by simp) (fun s ↦ by rw [Complex.exp_sub, hL_exp, hL_exp])
  have hval := congrFun hslice_eq (2 * Real.pi)
  rw [hval, continuous_log_add_period_single ha hL hL_exp]
  ring

/-- Along every `j`-coordinate circle starting at any basepoint `ξ`,
`PaperLib.Complex.continuousArg` increases by `torusWinding a j * (2 * π)`. -/
theorem distinguishedArg_slice_two_pi {a : AddLpOneAlgebra (Fin d → ℤ)}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    PaperLib.Complex.continuousArg
        (fun t : ℝ ↦ torusFourierEval a (ξ + t • intVec (Pi.single j 1)) / torusFourierEval a ξ)
        (2 * Real.pi) =
      (torusWinding a j : ℝ) * (2 * Real.pi) := by
  rw [PaperLib.Complex.continuousArg_apply, distinguishedLog_slice_two_pi ha ξ j]
  simp [mul_assoc]

/-- The winding vector of a nonzero point mass `AddLpOneAlgebra.single γ c` is `γ`. -/
@[simp]
theorem torusWinding_single (γ : Fin d → ℤ) {c : ℂ} (hc : c ≠ 0) :
    torusWinding (AddLpOneAlgebra.single γ c) = γ := by
  ext j
  let φ : ℝ → ℂ := fun t ↦
    torusFourierEval (AddLpOneAlgebra.single γ c) (t • intVec (Pi.single j 1)) /
      torusFourierEval (AddLpOneAlgebra.single γ c) 0
  have hlog := PaperLib.Complex.continuousLog_eq_of_continuous_of_exp_eq
    (f := φ) (L := fun t : ℝ ↦ Complex.I * ((t : ℂ) * (γ j : ℂ))) (by fun_prop) (by simp)
    fun s ↦ by
      simp only [φ, torusFourierEval_single, inner_zero_right, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one, mul_div_cancel_left₀ _ hc, real_inner_smul_right]
      have hinner : ⟪intVec γ, intVec (Pi.single j 1)⟫_ℝ = (γ j : ℝ) := by
        rw [real_inner_comm, inner_intVec_single, intVec_apply]
        simp
      rw [hinner]
      push_cast
      ring_nf
  have harg : PaperLib.Complex.continuousArg φ (2 * Real.pi) = 2 * Real.pi * (γ j : ℝ) := by
    rw [PaperLib.Complex.continuousArg_apply, congrFun hlog (2 * Real.pi)]
    simp [mul_assoc]
  rw [torusWinding_def]
  change round (PaperLib.Complex.continuousArg φ (2 * Real.pi) / (2 * Real.pi)) = γ j
  rw [harg, mul_div_cancel_left₀ _ Real.two_pi_pos.ne', round_intCast]

/-- The identity `1 : AddLpOneAlgebra (Fin d → ℤ)` has zero winding vector. -/
@[simp]
theorem torusWinding_one : torusWinding (1 : AddLpOneAlgebra (Fin d → ℤ)) = 0 := by
  rw [AddLpOneAlgebra.one_def, torusWinding_single 0 one_ne_zero]

/-- Scaling by a nonzero complex constant leaves the winding vector unchanged. -/
theorem torusWinding_smul (a : AddLpOneAlgebra (Fin d → ℤ)) {c : ℂ} (hc : c ≠ 0) :
    torusWinding (c • a) = torusWinding a := by
  ext j
  simp only [torusWinding_def, torusFourierEval_smul, mul_div_mul_left _ _ hc]

/-- The winding vector turns convolution products of units into sums of winding vectors. -/
theorem torusWinding_mul {a b : AddLpOneAlgebra (Fin d → ℤ)}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0)
    (hb : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval b ξ ≠ 0) :
    torusWinding (a * b) = torusWinding a + torusWinding b := by
  have hab : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval (a * b) ξ ≠ 0 := fun ξ ↦ by
    rw [torusFourierEval_mul]; exact mul_ne_zero (ha ξ) (hb ξ)
  obtain ⟨La, hLa, -, hLa_exp⟩ := exists_continuous_exp_eq_torusFourierEval ha
  obtain ⟨Lb, hLb, -, hLb_exp⟩ := exists_continuous_exp_eq_torusFourierEval hb
  have hLab : ∀ ξ : EuclideanSpace ℝ (Fin d),
      Complex.exp (La ξ + Lb ξ) = torusFourierEval (a * b) ξ := fun ξ ↦ by
    rw [Complex.exp_add, hLa_exp, hLb_exp, torusFourierEval_mul]
  ext j
  have hshift := continuous_log_add_period_single hab (hLa.add hLb) hLab 0 j
  simp only [Pi.add_apply, continuous_log_add_period_single ha hLa hLa_exp 0 j,
    continuous_log_add_period_single hb hLb hLb_exp 0 j] at hshift
  have hmul : ((torusWinding (a * b) j : ℂ) -
      ((torusWinding a j : ℂ) + (torusWinding b j : ℂ))) * (2 * Real.pi * Complex.I) = 0 := by
    linear_combination -hshift
  have hsub := sub_eq_zero.mp (mul_eq_zero.mp hmul |>.resolve_right two_pi_I_ne_zero)
  have hcast : ((torusWinding (a * b) j : ℤ) : ℂ) =
      (((torusWinding a + torusWinding b) j : ℤ) : ℂ) := by
    simpa [Pi.add_apply] using hsub
  exact Int.cast_injective hcast

/-- The winding vector of the multiplicative inverse of a unit is the negation of its winding
vector. -/
theorem torusWinding_inv (u : (AddLpOneAlgebra (Fin d → ℤ))ˣ) :
    torusWinding ((↑u⁻¹ : AddLpOneAlgebra (Fin d → ℤ))) =
      -torusWinding (u : AddLpOneAlgebra (Fin d → ℤ)) := by
  have hu : ∀ ξ : EuclideanSpace ℝ (Fin d),
      torusFourierEval (u : AddLpOneAlgebra (Fin d → ℤ)) ξ ≠ 0 :=
    isUnit_addLpOneAlgebra_fin_iff.mp u.isUnit
  have huinv : ∀ ξ : EuclideanSpace ℝ (Fin d),
      torusFourierEval ((↑u⁻¹ : AddLpOneAlgebra (Fin d → ℤ))) ξ ≠ 0 :=
    isUnit_addLpOneAlgebra_fin_iff.mp (u⁻¹).isUnit
  have hmul := torusWinding_mul huinv hu
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, torusWinding_one] at hmul
  exact eq_neg_of_add_eq_zero_left hmul.symm

/-- Taking the group involution `star` negates the winding vector of a unit. -/
theorem torusWinding_star {a : AddLpOneAlgebra (Fin d → ℤ)}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0) :
    torusWinding (star a) = -torusWinding a := by
  have hstar : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval (star a) ξ ≠ 0 := fun ξ ↦ by
    rw [torusFourierEval_star]; exact star_ne_zero.mpr (ha ξ)
  obtain ⟨L, hL, -, hL_exp⟩ := exists_continuous_exp_eq_torusFourierEval ha
  have hLstar_exp : ∀ ξ : EuclideanSpace ℝ (Fin d),
      Complex.exp (starRingEnd ℂ (L ξ)) = torusFourierEval (star a) ξ := fun ξ ↦ by
    rw [Complex.exp_conj, hL_exp, torusFourierEval_star, RCLike.star_def]
  ext j
  have hshift := continuous_log_add_period_single hstar (Complex.continuous_conj.comp hL)
    hLstar_exp 0 j
  dsimp only [Function.comp_apply] at hshift
  have hshift' := congrArg (starRingEnd ℂ) (continuous_log_add_period_single ha hL hL_exp 0 j)
  rw [map_add, map_mul, map_mul, map_mul, map_intCast, Complex.conj_ofNat, Complex.conj_ofReal,
    Complex.conj_I] at hshift'
  have hmul : ((torusWinding (star a) j : ℂ) + (torusWinding a j : ℂ)) *
      (2 * Real.pi * Complex.I) = 0 := by
    linear_combination hshift' - hshift
  have hadd := eq_neg_of_add_eq_zero_left (mul_eq_zero.mp hmul |>.resolve_right two_pi_I_ne_zero)
  have hcast : ((torusWinding (star a) j : ℤ) : ℂ) = (((-torusWinding a) j : ℤ) : ℂ) := by
    simpa [Pi.neg_apply] using hadd
  exact Int.cast_injective hcast

/-- Every exponential `NormedSpace.exp b` in `AddLpOneAlgebra (Fin d → ℤ)` has zero winding vector.
-/
@[simp]
theorem torusWinding_exp (b : AddLpOneAlgebra (Fin d → ℤ)) :
    torusWinding (NormedSpace.exp b) = 0 := by
  have hexp_ne : ∀ ξ : EuclideanSpace ℝ (Fin d),
      torusFourierEval (NormedSpace.exp b) ξ ≠ 0 := fun ξ ↦ by
    rw [torusFourierEval_exp]; exact Complex.exp_ne_zero _
  ext j
  have hshift := continuous_log_add_period_single hexp_ne (continuous_torusFourierEval b)
    (fun ξ ↦ (torusFourierEval_exp b ξ).symm) 0 j
  have hper := torusFourierEval_periodic b 0 (Pi.single j 1)
  have hmul : (torusWinding (NormedSpace.exp b) j : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
    linear_combination hper - hshift
  exact by simpa using mul_eq_zero.mp hmul |>.resolve_right two_pi_I_ne_zero

/-- Any element factorized as `AddLpOneAlgebra.single γ 1 * NormedSpace.exp b` has winding vector
`γ`. -/
theorem torusWinding_eq_of_eq_single_mul_exp {a b : AddLpOneAlgebra (Fin d → ℤ)} {γ : Fin d → ℤ}
    (h : a = AddLpOneAlgebra.single γ 1 * NormedSpace.exp b) : torusWinding a = γ := by
  subst h
  have h1 : ∀ ξ : EuclideanSpace ℝ (Fin d),
      torusFourierEval (AddLpOneAlgebra.single γ 1) ξ ≠ 0 := fun ξ ↦ by
    rw [torusFourierEval_single, one_mul]; exact Complex.exp_ne_zero _
  have h2 : ∀ ξ : EuclideanSpace ℝ (Fin d),
      torusFourierEval (NormedSpace.exp b) ξ ≠ 0 := fun ξ ↦ by
    rw [torusFourierEval_exp]; exact Complex.exp_ne_zero _
  rw [torusWinding_mul h1 h2, torusWinding_single γ one_ne_zero, torusWinding_exp, add_zero]

end Winding

/-! ### Zero-winding periodic logarithm and complex torus exponential factorization -/

section ComplexFactorization

variable {d : ℕ}

/-- Dividing out the winding character `AddLpOneAlgebra.single (torusWinding a) 1` leaves an element
whose torus Fourier transform admits a continuous $2\pi\mathbb{Z}^d$-periodic logarithm `L` on
`EuclideanSpace ℝ (Fin d)` with `L 0 = Complex.log (torusFourierEval a 0)`. -/
theorem exists_continuous_periodic_log_single_neg_mul {a : AddLpOneAlgebra (Fin d → ℤ)}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0) :
    ∃ L : EuclideanSpace ℝ (Fin d) → ℂ,
      Continuous L ∧ L 0 = Complex.log (torusFourierEval a 0) ∧
        (∀ (ξ : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ),
          L (ξ + (2 * Real.pi) • intVec m) = L ξ) ∧
        (∀ ξ : EuclideanSpace ℝ (Fin d),
          Complex.exp (L ξ) =
            torusFourierEval (AddLpOneAlgebra.single (-torusWinding a) 1 * a) ξ) := by
  let u₀ := AddLpOneAlgebra.single (-torusWinding a) 1 * a
  have hu₀ : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval u₀ ξ ≠ 0 := fun ξ ↦ by
    rw [torusFourierEval_mul, torusFourierEval_single, one_mul]
    exact mul_ne_zero (Complex.exp_ne_zero _) (ha ξ)
  have hu₀_wind : torusWinding u₀ = 0 := by
    have hs : ∀ ξ : EuclideanSpace ℝ (Fin d),
        torusFourierEval (AddLpOneAlgebra.single (-torusWinding a) 1) ξ ≠ 0 := fun ξ ↦ by
      rw [torusFourierEval_single, one_mul]; exact Complex.exp_ne_zero _
    rw [torusWinding_mul hs ha, torusWinding_single (-torusWinding a) one_ne_zero, neg_add_cancel]
  obtain ⟨L, hL, hL0, hL_exp⟩ := exists_continuous_exp_eq_torusFourierEval hu₀
  refine ⟨L, hL, by rw [hL0]; simp [u₀], fun ξ m ↦ ?_, hL_exp⟩
  have hper := continuous_log_add_period hu₀ hL hL_exp ξ m
  simp only [hu₀_wind, Pi.zero_apply, zero_mul, Finset.sum_const_zero, Int.cast_zero,
    zero_mul, add_zero] at hper
  exact hper

/-- **Complex torus exponential factorization**: every `a : AddLpOneAlgebra (Fin d → ℤ)` whose
torus Fourier transform vanishes nowhere admits `b : AddLpOneAlgebra (Fin d → ℤ)` with
`a = AddLpOneAlgebra.single (torusWinding a) 1 * NormedSpace.exp b` and
`torusFourierEval b 0 = Complex.log (torusFourierEval a 0)`. -/
theorem exists_eq_single_mul_exp_of_forall_torusFourierEval_ne_zero
    {a : AddLpOneAlgebra (Fin d → ℤ)}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0) :
    ∃ b : AddLpOneAlgebra (Fin d → ℤ),
      a = AddLpOneAlgebra.single (torusWinding a) 1 * NormedSpace.exp b ∧
        torusFourierEval b 0 = Complex.log (torusFourierEval a 0) := by
  let +nondep : NormedAlgebra ℚ (AddLpOneAlgebra (Fin d → ℤ)) := .restrictScalars ℚ ℂ _
  let u₀ := AddLpOneAlgebra.single (-torusWinding a) 1 * a
  obtain ⟨L, hL, _, hL_per, hL_exp⟩ := exists_continuous_periodic_log_single_neg_mul ha
  have hL_scaled_cont : Continuous fun x : Fin d → ℝ ↦ L (fromUnitTorusCoord x) := by
    change Continuous fun x : Fin d → ℝ ↦ L ((2 * Real.pi) • WithLp.toLp 2 x)
    fun_prop
  have hL_scaled_per : ∀ m : Fin d → ℤ,
      Function.Periodic (fun x : Fin d → ℝ ↦ L (fromUnitTorusCoord x)) fun i ↦ (m i : ℝ) := by
    intro m x
    have hcoord : fromUnitTorusCoord (x + fun i ↦ (m i : ℝ)) =
        fromUnitTorusCoord x + (2 * Real.pi) • intVec m := by
      apply PiLp.ext
      intro i
      simp only [fromUnitTorusCoord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply]
      change 2 * Real.pi * (x i + (m i : ℝ)) = 2 * Real.pi * x i + 2 * Real.pi * (m i : ℝ)
      ring
    dsimp only
    rw [hcoord]
    exact hL_per (fromUnitTorusCoord x) m
  obtain ⟨g_fun, hg_cont, hg_eq⟩ :=
    TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hL_scaled_cont hL_scaled_per
  let g : C(UnitAddTorus (Fin d), ℂ) := ⟨g_fun, hg_cont⟩
  have hg_mem : g ∈
      (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]; trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hg_mem
  obtain ⟨P, hP_mem, hP_dist⟩ := hg_mem (1 / 4) (by norm_num)
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hP_mem
  obtain ⟨c, rfl⟩ := hP_mem
  let p : AddLpOneAlgebra (Fin d → ℤ) := ∑ k ∈ c.support, AddLpOneAlgebra.single k (c k)
  have hp_eval (ξ : EuclideanSpace ℝ (Fin d)) :
      torusFourierEval p ξ =
        (c.sum fun k r ↦ r • UnitAddTorus.mFourier k) (toUnitAddTorusScaled ξ) := by
    rw [torusFourierEval_sum, Finsupp.sum]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [torusFourierEval_single, mFourier_toUnitAddTorusScaled]
  have hnorm_diff (ξ : EuclideanSpace ℝ (Fin d)) : ‖L ξ - torusFourierEval p ξ‖ < 1 / 4 := by
    have hL_eq : L ξ = g (toUnitAddTorusScaled ξ) := by
      let x : Fin d → ℝ := fun i ↦ (2 * Real.pi)⁻¹ * ξ i
      have hx1 : fromUnitTorusCoord x = ξ := fromUnitTorusCoord_inv ξ
      have hx2 : toUnitAddTorusScaled ξ = fun i ↦ (x i : UnitAddCircle) := by
        rw [← hx1, toUnitAddTorusScaled_fromUnitTorusCoord]
      rw [hx2, ← hx1]
      exact (hg_eq x).symm
    rw [hL_eq, hp_eval]
    have hpt : ‖g (toUnitAddTorusScaled ξ) -
        (c.sum fun k r ↦ r • UnitAddTorus.mFourier k) (toUnitAddTorusScaled ξ)‖ ≤
        ‖g - c.sum fun k r ↦ r • UnitAddTorus.mFourier k‖ :=
      ContinuousMap.norm_coe_le_norm (g - c.sum fun k r ↦ r • UnitAddTorus.mFourier k)
        (toUnitAddTorusScaled ξ)
    rw [dist_eq_norm] at hP_dist
    exact hpt.trans_lt hP_dist
  let u : AddLpOneAlgebra (Fin d → ℤ) := u₀ * NormedSpace.exp (-p)
  have hu_close (ξ : EuclideanSpace ℝ (Fin d)) : ‖torusFourierEval u ξ - 1‖ < 1 := by
    have hneg : torusFourierEval (-p) ξ = -torusFourierEval p ξ := by
      simpa only [torusFourierEvalStarAlgHom_apply] using map_neg (torusFourierEvalStarAlgHom ξ) p
    have hu_eval : torusFourierEval u ξ = Complex.exp (L ξ - torusFourierEval p ξ) := by
      rw [torusFourierEval_mul, ← hL_exp ξ, torusFourierEval_exp, hneg, Complex.exp_sub,
        div_eq_mul_inv, Complex.exp_neg]
    rw [hu_eval]
    have hbound := Complex.norm_exp_sub_one_le ((hnorm_diff ξ).le.trans (by norm_num))
    linarith [hnorm_diff ξ]
  let Φ : ℝ → AddLpOneAlgebra (Fin d → ℤ) :=
    fun t ↦ (1 - (t : ℂ)) • (1 : AddLpOneAlgebra (Fin d → ℤ)) + (t : ℂ) • u
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) :=
    (((continuous_const.sub Complex.continuous_ofReal).smul continuous_const).add
      (Complex.continuous_ofReal.smul continuous_const)).continuousOn
  have hΦ_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (Φ t) := by
    intro t ht
    rw [isUnit_addLpOneAlgebra_fin_iff]
    intro ξ h0
    have hev : torusFourierEval (Φ t) ξ = 1 + (t : ℂ) * (torusFourierEval u ξ - 1) := by
      simp only [Φ, torusFourierEval_add, torusFourierEval_smul, torusFourierEval_one]; ring
    rw [hev] at h0
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_right h0)
    rw [norm_mul, norm_neg, norm_one, Complex.norm_real, Real.norm_of_nonneg ht.1] at hnorm
    have hlt : t * ‖torusFourierEval u ξ - 1‖ < 1 :=
      (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa using hu_close ξ)
    linarith
  have hΦ0 : Φ 0 ∈ Set.range (NormedSpace.exp : AddLpOneAlgebra (Fin d → ℤ) → _) :=
    ⟨0, by simp [Φ]⟩
  have hu_range : u ∈ Set.range (NormedSpace.exp : AddLpOneAlgebra (Fin d → ℤ) → _) := by
    simpa only [Φ, Complex.ofReal_zero, sub_zero, one_smul, zero_smul, add_zero, Complex.ofReal_one,
      sub_self, zero_smul, zero_add] using
      NormedSpace.mem_range_exp_of_isPreconnected isPreconnected_Icc hΦ_cont hΦ_unit
        ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ hΦ0
  obtain ⟨q, hq⟩ := hu_range
  let b₀ := q + p
  have hb₀_exp : NormedSpace.exp b₀ = u₀ := by
    calc
      NormedSpace.exp b₀ = NormedSpace.exp q * NormedSpace.exp p := NormedSpace.exp_add
      _ = u * NormedSpace.exp p := by rw [hq]
      _ = u₀ * (NormedSpace.exp (-p) * NormedSpace.exp p) := by simp [u, mul_assoc]
      _ = u₀ * NormedSpace.exp (-p + p) := by rw [← NormedSpace.exp_add]
      _ = u₀ := by simp
  have hexp_b₀_0 : Complex.exp (torusFourierEval b₀ 0) = torusFourierEval a 0 := by
    rw [← torusFourierEval_exp, hb₀_exp]; simp [u₀]
  obtain ⟨m, hm⟩ :=
    Complex.exp_eq_exp_iff_exists_int.mp (hexp_b₀_0.trans (Complex.exp_log (ha 0)).symm)
  let b := b₀ - AddLpOneAlgebra.single 0 ((m : ℂ) * (2 * Real.pi * Complex.I))
  refine ⟨b, ?_, ?_⟩
  · have hb_def : b = b₀ + -AddLpOneAlgebra.single 0 ((m : ℂ) * (2 * Real.pi * Complex.I)) :=
      sub_eq_add_neg _ _
    have hshift_exp : NormedSpace.exp b = NormedSpace.exp b₀ := by
      rw [hb_def, NormedSpace.exp_add, algebraMap_neg_two_pi_I_exp m, mul_one]
    rw [hshift_exp, hb₀_exp]
    simp only [u₀, ← mul_assoc, AddLpOneAlgebra.single_mul_single, add_neg_cancel, mul_one,
      ← AddLpOneAlgebra.one_def, one_mul]
  · have hsub_eval : torusFourierEval b 0 =
        torusFourierEval b₀ 0 - (m : ℂ) * (2 * Real.pi * Complex.I) := by
      have hb_sub : b = b₀ - AddLpOneAlgebra.single 0 ((m : ℂ) * (2 * Real.pi * Complex.I)) := rfl
      rw [hb_sub]
      simpa [torusFourierEval_single] using
        map_sub (torusFourierEvalStarAlgHom 0) b₀
          (AddLpOneAlgebra.single 0 ((m : ℂ) * (2 * Real.pi * Complex.I)))
    rw [hsub_eval, hm]
    ring

/-- **Complex torus exponential factorization for units**: every unit
`a : AddLpOneAlgebra (Fin d → ℤ)` factors as `AddLpOneAlgebra.single γ 1 * NormedSpace.exp b`
with `torusFourierEval b 0 = Complex.log (torusFourierEval a 0)`. -/
theorem exists_eq_single_mul_exp_of_isUnit {a : AddLpOneAlgebra (Fin d → ℤ)} (ha : IsUnit a) :
    ∃ (γ : Fin d → ℤ) (b : AddLpOneAlgebra (Fin d → ℤ)),
      a = AddLpOneAlgebra.single γ 1 * NormedSpace.exp b ∧
        torusFourierEval b 0 = Complex.log (torusFourierEval a 0) :=
  let ⟨b, hb, hb0⟩ := exists_eq_single_mul_exp_of_forall_torusFourierEval_ne_zero
    (isUnit_addLpOneAlgebra_fin_iff.mp ha)
  ⟨torusWinding a, b, hb, hb0⟩

/-- **Characterization of units in `AddLpOneAlgebra (Fin d → ℤ)`**: an element is invertible if
and only if it factors as `AddLpOneAlgebra.single γ 1 * NormedSpace.exp b`. -/
theorem isUnit_iff_exists_single_mul_exp (a : AddLpOneAlgebra (Fin d → ℤ)) :
    IsUnit a ↔ ∃ (γ : Fin d → ℤ) (b : AddLpOneAlgebra (Fin d → ℤ)),
      a = AddLpOneAlgebra.single γ 1 * NormedSpace.exp b := by
  let +nondep : NormedAlgebra ℚ (AddLpOneAlgebra (Fin d → ℤ)) := .restrictScalars ℚ ℂ _
  refine ⟨fun ha ↦ ?_, ?_⟩
  · obtain ⟨γ, b, hb, -⟩ := exists_eq_single_mul_exp_of_isUnit ha
    exact ⟨γ, b, hb⟩
  · rintro ⟨γ, b, rfl⟩
    exact (isUnit_single_one γ).mul (NormedSpace.isUnit_exp b)

/-- **General uniqueness up to `2πim` shift**: if
`single γ₁ 1 * NormedSpace.exp b₁ = single γ₂ 1 * NormedSpace.exp b₂`,
then `γ₁ = γ₂` and `b₁ - b₂ = AddLpOneAlgebra.single 0 (m * (2 * π * i))` for some `m : ℤ`. -/
theorem eq_of_single_mul_exp_eq {γ₁ γ₂ : Fin d → ℤ} {b₁ b₂ : AddLpOneAlgebra (Fin d → ℤ)}
    (h : AddLpOneAlgebra.single γ₁ 1 * NormedSpace.exp b₁ =
      AddLpOneAlgebra.single γ₂ 1 * NormedSpace.exp b₂) :
    γ₁ = γ₂ ∧ ∃ m : ℤ,
      b₁ - b₂ = AddLpOneAlgebra.single 0 ((m : ℂ) * (2 * Real.pi * Complex.I)) := by
  have hγ : γ₁ = γ₂ := by
    rw [← torusWinding_eq_of_eq_single_mul_exp
      (a := AddLpOneAlgebra.single γ₁ 1 * NormedSpace.exp b₁) rfl, h,
      torusWinding_eq_of_eq_single_mul_exp rfl]
  refine ⟨hγ, ?_⟩
  subst hγ
  have hcancel : NormedSpace.exp b₁ = NormedSpace.exp b₂ := by
    have hmul := congrArg (AddLpOneAlgebra.single (-γ₁) 1 * ·) h
    simpa only [← mul_assoc, AddLpOneAlgebra.single_mul_single, neg_add_cancel, mul_one,
      ← AddLpOneAlgebra.one_def, one_mul] using hmul
  have hexp_eq : ∀ ξ : EuclideanSpace ℝ (Fin d),
      Complex.exp (torusFourierEval b₂ ξ) = Complex.exp (torusFourierEval b₁ ξ) := fun ξ ↦ by
    rw [← torusFourierEval_exp, ← torusFourierEval_exp, hcancel]
  obtain ⟨m, hm⟩ := TauCeti.exists_int_forall_eq_add_of_exp_eq
    (continuous_torusFourierEval b₂) (continuous_torusFourierEval b₁) hexp_eq
  refine ⟨m, torusFourierEval_injective (funext fun ξ ↦ ?_)⟩
  have hsub : torusFourierEval (b₁ - b₂) ξ = torusFourierEval b₁ ξ - torusFourierEval b₂ ξ := by
    simpa only [torusFourierEvalStarAlgHom_apply] using map_sub (torusFourierEvalStarAlgHom ξ) b₁ b₂
  rw [hsub, hm ξ, torusFourierEval_single, intVec_zero, inner_zero_left, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, mul_one]
  ring

/-- Normalization uniqueness via `torusFourierEval b 0`: if two factorizations have the same zero
evaluation `torusFourierEval b₁ 0 = torusFourierEval b₂ 0`, then both `γ₁ = γ₂` and `b₁ = b₂`. -/
theorem eq_of_single_mul_exp_eq_of_torusFourierEval_zero_eq {γ₁ γ₂ : Fin d → ℤ}
    {b₁ b₂ : AddLpOneAlgebra (Fin d → ℤ)}
    (h : AddLpOneAlgebra.single γ₁ 1 * NormedSpace.exp b₁ =
      AddLpOneAlgebra.single γ₂ 1 * NormedSpace.exp b₂)
    (h0 : torusFourierEval b₁ 0 = torusFourierEval b₂ 0) : γ₁ = γ₂ ∧ b₁ = b₂ := by
  obtain ⟨hγ, m, hm⟩ := eq_of_single_mul_exp_eq h
  refine ⟨hγ, ?_⟩
  have hm0 := congrArg (fun x : AddLpOneAlgebra (Fin d → ℤ) ↦ torusFourierEval x 0) hm
  have hsub0 : torusFourierEval (b₁ - b₂) 0 = torusFourierEval b₁ 0 - torusFourierEval b₂ 0 := by
    simpa only [torusFourierEvalStarAlgHom_apply] using map_sub (torusFourierEvalStarAlgHom 0) b₁ b₂
  rw [hsub0, h0, sub_self, torusFourierEval_single, inner_zero_right, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, mul_one] at hm0
  have hm_int : m = 0 := by
    simpa using (mul_eq_zero.mp hm0.symm |>.resolve_right two_pi_I_ne_zero)
  rw [hm_int, Int.cast_zero, zero_mul, single_zero_zero] at hm
  exact sub_eq_zero.mp hm

/-- Normalization uniqueness via the principal imaginary strip `(b.ofConv 0).im ∈ (-π, π]`. -/
theorem eq_of_single_mul_exp_eq_of_im_ofConv_zero_mem_Ioc {γ₁ γ₂ : Fin d → ℤ}
    {b₁ b₂ : AddLpOneAlgebra (Fin d → ℤ)}
    (h : AddLpOneAlgebra.single γ₁ 1 * NormedSpace.exp b₁ =
      AddLpOneAlgebra.single γ₂ 1 * NormedSpace.exp b₂)
    (h1 : (b₁.ofConv 0).im ∈ Set.Ioc (-Real.pi) Real.pi)
    (h2 : (b₂.ofConv 0).im ∈ Set.Ioc (-Real.pi) Real.pi) : γ₁ = γ₂ ∧ b₁ = b₂ := by
  obtain ⟨hγ, m, hm⟩ := eq_of_single_mul_exp_eq h
  refine ⟨hγ, ?_⟩
  have hm_eval := congrArg (fun x : AddLpOneAlgebra (Fin d → ℤ) ↦ (x.ofConv 0).im) hm
  rw [AddLpOneAlgebra.ofConv_sub_apply, AddLpOneAlgebra.ofConv_single_self,
    Complex.sub_im] at hm_eval
  have him_eq : (b₁.ofConv 0).im - (b₂.ofConv 0).im = (m : ℝ) * (2 * Real.pi) := by
    simpa [mul_assoc] using hm_eval
  have hlt1 : -(2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by linarith [h1.1, h2.2]
  have hlt2 : (m : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [h1.2, h2.1]
  have hm_gt : (-1 : ℤ) < m := by exact_mod_cast (by nlinarith [Real.two_pi_pos] : (-1 : ℝ) < m)
  have hm_lt : m < 1 := by exact_mod_cast (by nlinarith [Real.two_pi_pos] : (m : ℝ) < 1)
  have hm_zero : m = 0 := by omega
  rw [hm_zero, Int.cast_zero, zero_mul, single_zero_zero] at hm
  exact sub_eq_zero.mp hm

/-- **Normalized unique complex factorization when `torusFourierEval a 0 = 1`**: there exists a
unique pair `(γ, b)` with `a = AddLpOneAlgebra.single γ 1 * NormedSpace.exp b` and
`torusFourierEval b 0 = 0`. -/
theorem existsUnique_eq_single_mul_exp_of_torusFourierEval_zero_eq_one
    {a : AddLpOneAlgebra (Fin d → ℤ)}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0)
    (ha0 : torusFourierEval a 0 = 1) :
    ∃! p : (Fin d → ℤ) × AddLpOneAlgebra (Fin d → ℤ),
      a = AddLpOneAlgebra.single p.1 1 * NormedSpace.exp p.2 ∧ torusFourierEval p.2 0 = 0 := by
  obtain ⟨b, hb, hb0⟩ := exists_eq_single_mul_exp_of_forall_torusFourierEval_ne_zero ha
  rw [ha0, Complex.log_one] at hb0
  refine ⟨(torusWinding a, b), ⟨hb, hb0⟩, ?_⟩
  rintro ⟨γ', b'⟩ ⟨hb', hb0'⟩
  obtain ⟨hγ, hb_eq⟩ :=
    eq_of_single_mul_exp_eq_of_torusFourierEval_zero_eq (hb'.symm.trans hb) (hb0'.trans hb0.symm)
  exact Prod.ext hγ hb_eq

/-- **Unique complex factorization normalized by `(b.ofConv 0).im ∈ (-π, π]`**: every
nowhere-vanishing `a : AddLpOneAlgebra (Fin d → ℤ)` admits a unique pair `(γ, b)` with
`a = AddLpOneAlgebra.single γ 1 * NormedSpace.exp b` and `(b.ofConv 0).im ∈ (-π, π]`. -/
theorem existsUnique_eq_single_mul_exp_of_im_ofConv_zero_mem_Ioc
    {a : AddLpOneAlgebra (Fin d → ℤ)}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0) :
    ∃! p : (Fin d → ℤ) × AddLpOneAlgebra (Fin d → ℤ),
      a = AddLpOneAlgebra.single p.1 1 * NormedSpace.exp p.2 ∧
        (p.2.ofConv 0).im ∈ Set.Ioc (-Real.pi) Real.pi := by
  let +nondep : NormedAlgebra ℚ (AddLpOneAlgebra (Fin d → ℤ)) := .restrictScalars ℚ ℂ _
  obtain ⟨b₀, hb₀, -⟩ := exists_eq_single_mul_exp_of_forall_torusFourierEval_ne_zero ha
  let m : ℤ := ⌈(b₀.ofConv 0).im / (2 * Real.pi) - 1 / 2⌉
  let b := b₀ - AddLpOneAlgebra.single 0 ((m : ℂ) * (2 * Real.pi * Complex.I))
  have hb_exp : NormedSpace.exp b = NormedSpace.exp b₀ := by
    have hb_def : b = b₀ + -AddLpOneAlgebra.single 0 ((m : ℂ) * (2 * Real.pi * Complex.I)) :=
      sub_eq_add_neg _ _
    rw [hb_def, NormedSpace.exp_add, algebraMap_neg_two_pi_I_exp m, mul_one]
  have him : (b.ofConv 0).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hb_im : (b.ofConv 0).im = (b₀.ofConv 0).im - (m : ℝ) * (2 * Real.pi) := by
      rw [AddLpOneAlgebra.ofConv_sub_apply, AddLpOneAlgebra.ofConv_single_self, Complex.sub_im]
      simp [mul_assoc]
    have hm_le : (b₀.ofConv 0).im / (2 * Real.pi) - 1 / 2 ≤ (m : ℝ) := Int.le_ceil _
    have hm_lt : (m : ℝ) < (b₀.ofConv 0).im / (2 * Real.pi) - 1 / 2 + 1 := Int.ceil_lt_add_one _
    have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
    rw [hb_im]
    exact ⟨by nlinarith [div_mul_cancel₀ (b₀.ofConv 0).im hpi.ne'],
      by nlinarith [div_mul_cancel₀ (b₀.ofConv 0).im hpi.ne']⟩
  refine ⟨(torusWinding a, b), ⟨by rw [hb_exp]; exact hb₀, him⟩, ?_⟩
  rintro ⟨γ', b'⟩ ⟨hb', hb'im⟩
  obtain ⟨hγ, hb_eq⟩ := eq_of_single_mul_exp_eq_of_im_ofConv_zero_mem_Ioc
    (hb'.symm.trans (by rw [hb_exp]; exact hb₀)) hb'im him
  exact Prod.ext hγ hb_eq

/-- If `torusFourierEval b 0 = 0`, then `b.ofConv 0` equals the negated sum of all nonzero
coefficients. -/
theorem ofConv_zero_eq_neg_tsum_of_torusFourierEval_zero_eq_zero
    {b : AddLpOneAlgebra (Fin d → ℤ)} (hb : torusFourierEval b 0 = 0) :
    b.ofConv 0 = -(∑' k : Fin d → ℤ, if k = 0 then (0 : ℂ) else b.ofConv k) := by
  classical
  have hsum : Summable (fun k : Fin d → ℤ ↦ b.ofConv k) :=
    Summable.of_norm b.summable_norm_ofConv
  have hsingle : Summable (fun k : Fin d → ℤ ↦ if k = 0 then b.ofConv 0 else (0 : ℂ)) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [Finset.mem_singleton.not.mp hk]
  have htsum_sub :
      (∑' k : Fin d → ℤ, if k = 0 then (0 : ℂ) else b.ofConv k) =
        (∑' k : Fin d → ℤ, b.ofConv k) - b.ofConv 0 := by
    have hsplit : (fun k : Fin d → ℤ ↦ if k = 0 then (0 : ℂ) else b.ofConv k) =
        fun k ↦ b.ofConv k - if k = 0 then b.ofConv 0 else 0 := by
      ext k; by_cases hk : k = 0 <;> simp [hk]
    rw [hsplit, hsum.tsum_sub hsingle, tsum_ite_eq_zero (b.ofConv 0)]
  have hb0 : (∑' k : Fin d → ℤ, b.ofConv k) = 0 := by
    simpa [torusFourierEval_def] using hb
  rw [htsum_sub, hb0, zero_sub, neg_neg]

/-- If `torusFourierEval b 0 = 0`, then `torusFourierEval b ξ` has the centered Berger–Lindner
expansion
`∑' k, (if k = 0 then 0 else b.ofConv k) * (Complex.exp (Complex.I * ⟪intVec k, ξ⟫_ℝ) - 1)`. -/
theorem torusFourierEval_eq_tsum_sub_one_of_torusFourierEval_zero_eq_zero
    {b : AddLpOneAlgebra (Fin d → ℤ)} (hb : torusFourierEval b 0 = 0)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    torusFourierEval b ξ =
      ∑' k : Fin d → ℤ,
        (if k = 0 then (0 : ℂ) else b.ofConv k) *
          (Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) - 1) := by
  classical
  have hsum1 : Summable fun k : Fin d → ℤ ↦
      (if k = 0 then (0 : ℂ) else b.ofConv k) * Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [norm_mul, norm_exp_I_inner_intVec, mul_one]; split_ifs <;> simp) b.summable_norm_ofConv
  have hsum2 : Summable fun k : Fin d → ℤ ↦ if k = 0 then (0 : ℂ) else b.ofConv k :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by split_ifs <;> simp) b.summable_norm_ofConv
  have hsplit : (fun k : Fin d → ℤ ↦ (if k = 0 then (0 : ℂ) else b.ofConv k) *
      (Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) - 1)) =
      fun k ↦ (if k = 0 then (0 : ℂ) else b.ofConv k) *
        Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) -
        (if k = 0 then (0 : ℂ) else b.ofConv k) := by
    ext k; ring
  rw [hsplit, hsum1.tsum_sub hsum2]
  have hdiff : (∑' k : Fin d → ℤ, (if k = 0 then (0 : ℂ) else b.ofConv k) *
      Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ))) =
      torusFourierEval b ξ - b.ofConv 0 := by
    have hsingle : Summable fun k : Fin d → ℤ ↦ if k = 0 then b.ofConv 0 else (0 : ℂ) :=
      summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [Finset.mem_singleton.not.mp hk]
    have hcongr : (fun k : Fin d → ℤ ↦ (if k = 0 then (0 : ℂ) else b.ofConv k) *
        Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ))) =
        fun k ↦ b.ofConv k * Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) -
          if k = 0 then b.ofConv 0 else 0 := by
      ext k; by_cases hk : k = 0 <;> simp [hk]
    rw [hcongr, (summable_torusFourierEval_term b ξ).tsum_sub hsingle,
      tsum_ite_eq_zero (b.ofConv 0), torusFourierEval_def]
  rw [hdiff, ofConv_zero_eq_neg_tsum_of_torusFourierEval_zero_eq_zero hb]
  ring

end ComplexFactorization

/-! ### Real-coefficient Berger–Lindner specialization and distinguished logarithm along rays -/

section RealFactorization

variable {d : ℕ}

/-- **Reality propagation to the exponent**: if `a` has real coefficients
(`∀ k, (a.ofConv k).im = 0`), positive real sum `torusFourierEval a 0 > 0`, and
`a = single γ 1 * NormedSpace.exp b` normalized by
`torusFourierEval b 0 = Complex.log (torusFourierEval a 0)`, then every coefficient `b.ofConv k` is
real (`(b.ofConv k).im = 0`). -/
theorem im_ofConv_eq_zero_of_eq_single_mul_exp {a b : AddLpOneAlgebra (Fin d → ℤ)}
    {γ : Fin d → ℤ} (hreal : ∀ k : Fin d → ℤ, (a.ofConv k).im = 0)
    (ha0_im : (torusFourierEval a 0).im = 0) (ha0_pos : 0 < (torusFourierEval a 0).re)
    (h : a = AddLpOneAlgebra.single γ 1 * NormedSpace.exp b)
    (hb0 : torusFourierEval b 0 = Complex.log (torusFourierEval a 0)) (k : Fin d → ℤ) :
    (b.ofConv k).im = 0 := by
  let G : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun ξ ↦ Complex.I * (⟪intVec γ, ξ⟫_ℝ : ℂ) + torusFourierEval b ξ
  let G' : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ starRingEnd ℂ (G (-ξ))
  have hG_cont : Continuous G :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id))).add (continuous_torusFourierEval b)
  have hG'_cont : Continuous G' := Complex.continuous_conj.comp (hG_cont.comp continuous_neg)
  have hG_exp (ξ : EuclideanSpace ℝ (Fin d)) : Complex.exp (G ξ) = torusFourierEval a ξ := by
    rw [h, torusFourierEval_mul, torusFourierEval_single, one_mul, torusFourierEval_exp,
      ← Complex.exp_add]
  have ha_conj (ξ : EuclideanSpace ℝ (Fin d)) :
      starRingEnd ℂ (torusFourierEval a (-ξ)) = torusFourierEval a ξ := by
    rw [← torusFourierEval_conjCoeffs]
    refine congrArg (fun x ↦ torusFourierEval x ξ) ?_
    ext m
    rw [ofConv_conjCoeffs_apply, Complex.conj_eq_iff_im.mpr (hreal m)]
  have hG'_exp (ξ : EuclideanSpace ℝ (Fin d)) : Complex.exp (G ξ) = Complex.exp (G' ξ) := by
    rw [Complex.exp_conj, hG_exp (-ξ), ha_conj, hG_exp ξ]
  have hG0 : G 0 = ((Real.log (torusFourierEval a 0).re : ℝ) : ℂ) := by
    have ha0_eq : torusFourierEval a 0 = ((torusFourierEval a 0).re : ℂ) :=
      Complex.ext rfl (by simpa using ha0_im)
    have hlog_eq : Complex.log (torusFourierEval a 0) =
        ((Real.log (torusFourierEval a 0).re : ℝ) : ℂ) := by
      conv_lhs => rw [ha0_eq, ← Complex.ofReal_log ha0_pos.le]
    simp only [G, inner_zero_right, Complex.ofReal_zero, mul_zero, zero_add, hb0, hlog_eq]
  have hG'0 : G' 0 = G 0 := by simp only [G', neg_zero, hG0, Complex.conj_ofReal]
  obtain ⟨m, hm⟩ := TauCeti.exists_int_forall_eq_add_of_exp_eq hG_cont hG'_cont hG'_exp
  have hm0 : m = 0 := by
    have h0 := hm 0
    rw [hG'0] at h0
    have hmul : (m : ℂ) * (2 * Real.pi * Complex.I) = 0 := by linear_combination -h0
    exact by simpa using mul_eq_zero.mp hmul |>.resolve_right two_pi_I_ne_zero
  have hb_conj : conjCoeffs b = b := by
    refine torusFourierEval_injective (funext fun ξ ↦ ?_)
    rw [torusFourierEval_conjCoeffs]
    have hξ := hm ξ
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hξ
    have hG_neg : G' ξ =
        Complex.I * (⟪intVec γ, ξ⟫_ℝ : ℂ) + starRingEnd ℂ (torusFourierEval b (-ξ)) := by
      simp only [G', G, inner_neg_right, Complex.ofReal_neg, map_add, map_mul, Complex.conj_I,
        map_neg, Complex.conj_ofReal]
      ring
    rw [hG_neg] at hξ
    exact add_left_cancel hξ
  have hbk := congrArg (fun x : AddLpOneAlgebra (Fin d → ℤ) ↦ x.ofConv k) hb_conj
  rw [ofConv_conjCoeffs_apply, Complex.conj_eq_iff_im] at hbk
  exact hbk

/-- Given any real sequence `c : (Fin d → ℤ) → ℝ` with `c 0 = 0` and `Summable (fun k ↦ |c k|)`,
constructs `b : AddLpOneAlgebra (Fin d → ℤ)` with `torusFourierEval b 0 = 0`,
`b.ofConv 0 = -∑' k, (c k : ℂ)`, and `b.ofConv k = (c k : ℂ)` for `k ≠ 0`. -/
theorem exists_addLpOneAlgebra_of_summable_abs_real {c : (Fin d → ℤ) → ℝ}
    (hc0 : c 0 = 0) (hc_sum : Summable fun k : Fin d → ℤ ↦ |c k|) :
    ∃ b : AddLpOneAlgebra (Fin d → ℤ),
      b.ofConv 0 = -∑' k : Fin d → ℤ, (c k : ℂ) ∧
        (∀ k : Fin d → ℤ, k ≠ 0 → b.ofConv k = (c k : ℂ)) ∧
        torusFourierEval b 0 = 0 ∧
        ∀ ξ : EuclideanSpace ℝ (Fin d),
          torusFourierEval b ξ =
            ∑' k : Fin d → ℤ,
              (c k : ℂ) * (Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) - 1) := by
  classical
  let f : (Fin d → ℤ) → ℂ := fun k ↦ if k = 0 then -∑' l : Fin d → ℤ, (c l : ℂ) else (c k : ℂ)
  have hf_mem : Memℓp f 1 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have hmaj : Summable fun k : Fin d → ℤ ↦
        |c k| + if k = 0 then ‖∑' l : Fin d → ℤ, (c l : ℂ)‖ else 0 :=
      hc_sum.add (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        simp [Finset.mem_singleton.not.mp hk])
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hmaj
    by_cases hk : k = 0
    · subst hk; simp [f, hc0]
    · simp [f, hk, Complex.norm_real, Real.norm_eq_abs]
  let b : AddLpOneAlgebra (Fin d → ℤ) := AddLpOneAlgebra.toConv ⟨f, hf_mem⟩
  have hb_at_0 : b.ofConv 0 = -∑' l : Fin d → ℤ, (c l : ℂ) := by simp [b, f]
  have hb_ne_0 : ∀ k : Fin d → ℤ, k ≠ 0 → b.ofConv k = (c k : ℂ) := fun k hk ↦ by simp [b, f, hk]
  have hb_eval_0 : torusFourierEval b 0 = 0 := by
    have hsum_c : Summable fun k : Fin d → ℤ ↦ (c k : ℂ) :=
      Summable.of_norm <| by simpa only [Complex.norm_real, Real.norm_eq_abs] using hc_sum
    have hsplit : (fun k : Fin d → ℤ ↦ b.ofConv k) =
        fun k ↦ (c k : ℂ) + if k = 0 then -∑' l : Fin d → ℤ, (c l : ℂ) else 0 := by
      ext k; by_cases hk : k = 0 <;> simp [b, f, hk, hc0]
    have hsingle : Summable fun k : Fin d → ℤ ↦ if k = 0 then -∑' l : Fin d → ℤ, (c l : ℂ) else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [Finset.mem_singleton.not.mp hk]
    rw [torusFourierEval_def]
    simp_rw [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hsplit]
    rw [hsum_c.tsum_add hsingle, tsum_ite_eq_zero (-∑' l : Fin d → ℤ, (c l : ℂ)), add_neg_cancel]
  refine ⟨b, hb_at_0, hb_ne_0, hb_eval_0, fun ξ ↦ ?_⟩
  rw [torusFourierEval_eq_tsum_sub_one_of_torusFourierEval_zero_eq_zero hb_eval_0 ξ]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : k = 0 <;> simp [hk, hc0, hb_ne_0]

/-- **Real-coefficient Berger–Lindner factorization in `AddLpOneAlgebra (Fin d → ℤ)`**: if `a` has
real coefficients, `torusFourierEval a 0 = 1`, and `torusFourierEval a` vanishes nowhere, then there
exist `γ`, `b`, and real `c` satisfying both `a = AddLpOneAlgebra.single γ 1 * NormedSpace.exp b`
and the Berger–Lindner series representation. -/
theorem exists_real_torus_factorization_addLpOneAlgebra {a : AddLpOneAlgebra (Fin d → ℤ)}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0)
    (ha0 : torusFourierEval a 0 = 1) (hreal : ∀ k : Fin d → ℤ, (a.ofConv k).im = 0) :
    ∃ (γ : Fin d → ℤ) (b : AddLpOneAlgebra (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ),
      a = AddLpOneAlgebra.single γ 1 * NormedSpace.exp b ∧
        torusFourierEval b 0 = 0 ∧
        c 0 = 0 ∧ Summable (fun k : Fin d → ℤ ↦ |c k|) ∧
        b.ofConv 0 = -∑' k : Fin d → ℤ, (c k : ℂ) ∧
        (∀ k : Fin d → ℤ, k ≠ 0 → b.ofConv k = (c k : ℂ)) ∧
        ∀ ξ : EuclideanSpace ℝ (Fin d),
          torusFourierEval a ξ =
            Complex.exp (Complex.I * (⟪intVec γ, ξ⟫_ℝ : ℂ) +
              ∑' k : Fin d → ℤ,
                (c k : ℂ) * (Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) - 1)) := by
  classical
  obtain ⟨b, hb, hb0⟩ := exists_eq_single_mul_exp_of_forall_torusFourierEval_ne_zero ha
  have hb0_zero : torusFourierEval b 0 = 0 := by rw [hb0, ha0, Complex.log_one]
  have hb_real := im_ofConv_eq_zero_of_eq_single_mul_exp hreal
    (by simp [ha0]) (by simp [ha0]) hb hb0
  let c : (Fin d → ℤ) → ℝ := fun k ↦ if k = 0 then 0 else (b.ofConv k).re
  have hc0 : c 0 = 0 := by simp [c]
  have hc_sum : Summable fun k : Fin d → ℤ ↦ |c k| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) b.summable_norm_ofConv
    by_cases hk : k = 0
    · simp [c, hk]
    · have hbk_eq : b.ofConv k = ((b.ofConv k).re : ℂ) := Complex.ext rfl (hb_real k)
      simp only [c, hk, ite_false]
      rw [hbk_eq, Complex.norm_real, Real.norm_eq_abs]
      simp
  have hbc : ∀ k : Fin d → ℤ, k ≠ 0 → b.ofConv k = (c k : ℂ) := fun k hk ↦ by
    simp only [c, hk, ite_false]
    exact Complex.ext rfl (hb_real k)
  have hb_at_0 : b.ofConv 0 = -∑' k : Fin d → ℤ, (c k : ℂ) := by
    rw [ofConv_zero_eq_neg_tsum_of_torusFourierEval_zero_eq_zero hb0_zero]
    congr 1
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k = 0 <;> simp [hk, hc0, hbc]
  refine ⟨torusWinding a, b, c, hb, hb0_zero, hc0, hc_sum, hb_at_0, hbc, fun ξ ↦ ?_⟩
  have h_eval := congrArg (fun x : AddLpOneAlgebra (Fin d → ℤ) ↦ torusFourierEval x ξ) hb
  rw [torusFourierEval_mul, torusFourierEval_single, one_mul, torusFourierEval_exp,
    ← Complex.exp_add, torusFourierEval_eq_tsum_sub_one_of_torusFourierEval_zero_eq_zero hb0_zero]
    at h_eval
  have htsum : (∑' k : Fin d → ℤ, (if k = 0 then (0 : ℂ) else b.ofConv k) *
      (Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) - 1)) =
      ∑' k : Fin d → ℤ, (c k : ℂ) * (Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) - 1) :=
    tsum_congr fun k ↦ by by_cases hk : k = 0 <;> simp [hk, hc0, hbc]
  rwa [htsum] at h_eval

/-- **Berger–Lindner multidimensional torus factorization theorem (existence and uniqueness)**: if
`a` has real coefficients, `torusFourierEval a 0 = 1`, and `torusFourierEval a` vanishes nowhere,
then there exists a unique pair `(γ, λ)` with `γ : Fin d → ℤ`, `λ : (Fin d → ℤ) → ℝ`, `λ 0 = 0`,
and `Summable (fun k ↦ |λ k|)` such that
`torusFourierEval a ξ = exp (i ⟪intVec γ, ξ⟫ + ∑' k, λ k * (exp (i ⟪intVec k, ξ⟫) - 1))` for all
`ξ : EuclideanSpace ℝ (Fin d)`. -/
theorem existsUnique_real_torus_factorization {a : AddLpOneAlgebra (Fin d → ℤ)}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0)
    (ha0 : torusFourierEval a 0 = 1) (hreal : ∀ k : Fin d → ℤ, (a.ofConv k).im = 0) :
    ∃! p : (Fin d → ℤ) × ((Fin d → ℤ) → ℝ),
      p.2 0 = 0 ∧ Summable (fun k : Fin d → ℤ ↦ |p.2 k|) ∧
        ∀ ξ : EuclideanSpace ℝ (Fin d),
          torusFourierEval a ξ =
            Complex.exp (Complex.I * (⟪intVec p.1, ξ⟫_ℝ : ℂ) +
              ∑' k : Fin d → ℤ,
                (p.2 k : ℂ) * (Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) - 1)) := by
  obtain ⟨γ, b, c, hb, hb0_zero, hc0, hc_sum, -, hbc, hfac⟩ :=
    exists_real_torus_factorization_addLpOneAlgebra ha ha0 hreal
  refine ⟨(γ, c), ⟨hc0, hc_sum, hfac⟩, ?_⟩
  rintro ⟨γ', c'⟩ ⟨hc'0, hc'_sum, hfac'⟩
  obtain ⟨b', -, hb'c, hb'0_zero, hb'_eval⟩ :=
    exists_addLpOneAlgebra_of_summable_abs_real hc'0 hc'_sum
  have ha_eq' : a = AddLpOneAlgebra.single γ' 1 * NormedSpace.exp b' := by
    refine torusFourierEval_injective (funext fun ξ ↦ ?_)
    rw [torusFourierEval_mul, torusFourierEval_single, one_mul, torusFourierEval_exp,
      ← Complex.exp_add, hb'_eval ξ]
    exact hfac' ξ
  obtain ⟨hγ, hb_eq⟩ := eq_of_single_mul_exp_eq_of_torusFourierEval_zero_eq
    (ha_eq'.symm.trans hb) (hb'0_zero.trans hb0_zero.symm)
  refine Prod.ext hγ (funext fun k ↦ ?_)
  by_cases hk : k = 0
  · change c' k = c k
    change c' 0 = 0 at hc'0
    rw [hk, hc'0, hc0]
  · have hcoeff := congrArg (fun x : AddLpOneAlgebra (Fin d → ℤ) ↦ (x.ofConv k).re) hb_eq
    rw [hb'c k hk, hbc k hk] at hcoeff
    simpa using hcoeff

/-- Along every ray `t ↦ t • ξ`, the `PaperLib.Complex.continuousLog` of
`torusFourierEval a (t • ξ)` agrees with `I * ⟪intVec γ, t • ξ⟫ + torusFourierEval b (t • ξ)`. -/
theorem distinguishedLog_torusFourierEval_ray {a b : AddLpOneAlgebra (Fin d → ℤ)} {γ : Fin d → ℤ}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0)
    (ha0 : torusFourierEval a 0 = 1)
    (h : a = AddLpOneAlgebra.single γ 1 * NormedSpace.exp b) (hb0 : torusFourierEval b 0 = 0)
    (ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    PaperLib.Complex.continuousLog (fun s : ℝ ↦ torusFourierEval a (s • ξ)) t =
      Complex.I * (⟪intVec γ, t • ξ⟫_ℝ : ℂ) + torusFourierEval b (t • ξ) := by
  let ψ : ℝ → ℂ := fun s ↦ Complex.I * (⟪intVec γ, s • ξ⟫_ℝ : ℂ) + torusFourierEval b (s • ξ)
  have hψ_cont : Continuous ψ :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner (continuous_id.smul continuous_const)))).add
      ((continuous_torusFourierEval b).comp (continuous_id.smul continuous_const))
  have hψ0 : ψ 0 = 0 := by simp [ψ, hb0]
  have hf_eq : (fun s : ℝ ↦ torusFourierEval a (s • ξ)) = fun s : ℝ ↦ Complex.exp (ψ s) := by
    ext s
    rw [h, torusFourierEval_mul, torusFourierEval_single, one_mul, torusFourierEval_exp,
      ← Complex.exp_add]
  have hlog_exp :
      PaperLib.Complex.IsDistinguishedLog (fun s : ℝ ↦ torusFourierEval a (s • ξ)) ψ := by
    rw [hf_eq]
    exact PaperLib.Complex.isDistinguishedLog_exp hψ_cont hψ0
  exact congrFun
    ((hasDistinguishedLog_ray ha ha0 ξ).isDistinguishedLog_continuousLog.eq hlog_exp) t

/-- Along every ray `t ↦ t • ξ`, `PaperLib.Complex.continuousLog` agrees with the Berger–Lindner
real-series exponent `I * t * ⟪intVec γ, ξ⟫ + ∑' k, c k * (exp (I * ⟪intVec k, t • ξ⟫) - 1)`. -/
theorem distinguishedLog_torusFourierEval_ray_of_real_factorization
    {a : AddLpOneAlgebra (Fin d → ℤ)} {γ : Fin d → ℤ} {c : (Fin d → ℤ) → ℝ}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0)
    (ha0 : torusFourierEval a 0 = 1) (hc0 : c 0 = 0)
    (hc_sum : Summable fun k : Fin d → ℤ ↦ |c k|)
    (hfac : ∀ ξ : EuclideanSpace ℝ (Fin d),
      torusFourierEval a ξ = Complex.exp (Complex.I * (⟪intVec γ, ξ⟫_ℝ : ℂ) +
        ∑' k : Fin d → ℤ, (c k : ℂ) * (Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) - 1)))
    (ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    PaperLib.Complex.continuousLog (fun s : ℝ ↦ torusFourierEval a (s • ξ)) t =
      Complex.I * (t : ℂ) * (⟪intVec γ, ξ⟫_ℝ : ℂ) +
        ∑' k : Fin d → ℤ,
          (c k : ℂ) * (Complex.exp (Complex.I * (⟪intVec k, t • ξ⟫_ℝ : ℂ)) - 1) := by
  obtain ⟨b, -, -, hb0, hb_eval⟩ := exists_addLpOneAlgebra_of_summable_abs_real hc0 hc_sum
  have ha_eq : a = AddLpOneAlgebra.single γ 1 * NormedSpace.exp b := by
    refine torusFourierEval_injective (funext fun η ↦ ?_)
    rw [torusFourierEval_mul, torusFourierEval_single, one_mul, torusFourierEval_exp,
      ← Complex.exp_add, hb_eval η]
    exact hfac η
  rw [distinguishedLog_torusFourierEval_ray ha ha0 ha_eq hb0 ξ t, hb_eval (t • ξ),
    real_inner_smul_right, Complex.ofReal_mul]
  ring_nf

/-- Mean motion of `torusFourierEval a` along the ray `t ↦ t • ξ`:
`PaperLib.Complex.continuousLog (fun t ↦ torusFourierEval a (t • ξ)) T / (I * T)` tends to
`⟪intVec (torusWinding a), ξ⟫_ℝ` as `T → ∞`. -/
theorem tendsto_distinguishedLog_torusFourierEval_ray_div_atTop
    {a : AddLpOneAlgebra (Fin d → ℤ)}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0)
    (ha0 : torusFourierEval a 0 = 1) (ξ : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun T : ℝ ↦
        PaperLib.Complex.continuousLog (fun t : ℝ ↦ torusFourierEval a (t • ξ)) T /
          (Complex.I * (T : ℂ)))
      atTop (𝓝 (⟪intVec (torusWinding a), ξ⟫_ℝ : ℂ)) := by
  obtain ⟨b, hb, -⟩ := exists_eq_single_mul_exp_of_forall_torusFourierEval_ne_zero ha
  have hpsi_cont : Continuous fun t : ℝ ↦ torusFourierEval b (t • ξ) :=
    (continuous_torusFourierEval b).comp (continuous_id.smul continuous_const)
  have hpsi_bdd : ∃ M : ℝ, ∀ t : ℝ, ‖torusFourierEval b (t • ξ)‖ ≤ M :=
    ⟨‖b‖, fun t ↦ norm_torusFourierEval_le b (t • ξ)⟩
  have hexp : ∀ t : ℝ, torusFourierEval a (t • ξ) =
      Complex.exp (Complex.I * (t : ℂ) * (⟪intVec (torusWinding a), ξ⟫_ℝ : ℂ) +
        torusFourierEval b (t • ξ)) := fun t ↦ by
    nth_rw 1 [hb]
    rw [torusFourierEval_mul, torusFourierEval_single, one_mul, torusFourierEval_exp,
      ← Complex.exp_add, real_inner_smul_right, Complex.ofReal_mul]
    congr 2; ring
  exact PaperLib.Complex.tendsto_continuousLog_div_I_mul_atTop_of_exp_eq
    (by simpa only [zero_smul] using ha0) hpsi_cont hpsi_bdd hexp

/-- Real angular mean motion along the ray `t ↦ t • ξ`:
`PaperLib.Complex.continuousArg (fun t ↦ torusFourierEval a (t • ξ)) T / T` tends to
`⟪intVec (torusWinding a), ξ⟫_ℝ` as `T → ∞`. -/
theorem tendsto_distinguishedArg_torusFourierEval_ray_div_atTop
    {a : AddLpOneAlgebra (Fin d → ℤ)}
    (ha : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0)
    (ha0 : torusFourierEval a 0 = 1) (ξ : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun T : ℝ ↦
        PaperLib.Complex.continuousArg (fun t : ℝ ↦ torusFourierEval a (t • ξ)) T / T)
      atTop (𝓝 ⟪intVec (torusWinding a), ξ⟫_ℝ) := by
  have hre := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_distinguishedLog_torusFourierEval_ray_div_atTop ha ha0 ξ)
  have hev : (fun T : ℝ ↦
      (PaperLib.Complex.continuousLog (fun t : ℝ ↦ torusFourierEval a (t • ξ)) T /
        (Complex.I * (T : ℂ))).re) =ᶠ[atTop]
      fun T : ℝ ↦
        PaperLib.Complex.continuousArg (fun t : ℝ ↦ torusFourierEval a (t • ξ)) T / T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have hdiv : PaperLib.Complex.continuousLog (fun t : ℝ ↦ torusFourierEval a (t • ξ)) T /
        (Complex.I * (T : ℂ)) =
        -(Complex.I *
          (PaperLib.Complex.continuousLog (fun t : ℝ ↦ torusFourierEval a (t • ξ)) T /
            (T : ℂ))) := by
      field_simp [hT0, Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    rw [hdiv, Complex.neg_re, Complex.I_mul_re, Complex.div_ofReal_im,
      PaperLib.Complex.continuousArg_apply]
    ring
  simpa only [Function.comp_def, Complex.ofReal_re] using hre.congr' hev

end RealFactorization

/-! ### Explicit separating witnesses on `Fin 2 → ℤ` -/

section Witnesses

private lemma torusWinding_eq_zero_of_slitPlane {a : AddLpOneAlgebra (Fin 2 → ℤ)}
    (h : ∀ ξ : EuclideanSpace ℝ (Fin 2), torusFourierEval a ξ ∈ Complex.slitPlane) :
    torusWinding a = 0 := by
  have ha_ne : ∀ ξ : EuclideanSpace ℝ (Fin 2), torusFourierEval a ξ ≠ 0 :=
    fun ξ ↦ Complex.slitPlane_ne_zero (h ξ)
  let L : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦ Complex.log (torusFourierEval a ξ)
  have hL_cont : Continuous L := (continuous_torusFourierEval a).clog fun ξ ↦ h ξ
  have hL_exp : ∀ ξ, Complex.exp (L ξ) = torusFourierEval a ξ := fun ξ ↦ Complex.exp_log (ha_ne ξ)
  ext j
  have hshift := continuous_log_add_period_single ha_ne hL_cont hL_exp 0 j
  have hper : L (0 + (2 * Real.pi) • intVec (Pi.single j 1)) = L 0 := by
    dsimp only [L]; rw [torusFourierEval_periodic]
  have hmul : (torusWinding a j : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
    linear_combination hper - hshift
  exact by simpa using mul_eq_zero.mp hmul |>.resolve_right two_pi_I_ne_zero

private lemma ofReal_add_ofReal_mul_mem_slitPlane {p q : ℝ} (hq : 0 ≤ q) (hqp : q < p)
    (k : Fin 2 → ℤ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (p : ℂ) + (q : ℂ) * Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  let z := (q : ℂ) * Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ))
  have hnorm : ‖z‖ = q := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq, norm_exp_I_inner_intVec,
      mul_one]
  have hre : -q ≤ z.re := by
    have h1 := neg_le_abs z.re
    have h2 : |z.re| ≤ q := hnorm ▸ Complex.abs_re_le_norm z
    linarith
  change 0 < ((p : ℂ) + z).re
  rw [Complex.add_re, Complex.ofReal_re]
  linarith

private lemma im_ofConv_real_comb (p q : ℝ) (k₁ k₂ k : Fin 2 → ℤ) :
    (((p : ℂ) • AddLpOneAlgebra.single k₁ 1 +
      (q : ℂ) • AddLpOneAlgebra.single k₂ 1).ofConv k).im = 0 := by
  rw [AddLpOneAlgebra.ofConv_add_apply, AddLpOneAlgebra.ofConv_smul_apply,
    AddLpOneAlgebra.ofConv_smul_apply, Complex.add_im]
  have hterm (r : ℝ) (m : Fin 2 → ℤ) :
      ((r : ℂ) * (AddLpOneAlgebra.single m (1 : ℂ)).ofConv k).im = 0 := by
    by_cases hkm : k = m
    · subst hkm; simp
    · rw [AddLpOneAlgebra.ofConv_single_of_ne _ hkm, mul_zero, Complex.zero_im]
  rw [hterm p k₁, hterm q k₂, add_zero]

/-- **Nontrivial winding witness**: `AddLpOneAlgebra.single ![1, -2] 1` is a unit in
`AddLpOneAlgebra (Fin 2 → ℤ)` with winding vector `![1, -2] ≠ 0`, and therefore does not lie in
`Set.range NormedSpace.exp`. -/
private theorem witness_single_winding_notMem_range_exp :
    let u : AddLpOneAlgebra (Fin 2 → ℤ) := AddLpOneAlgebra.single ![1, -2] 1
    IsUnit u ∧ torusWinding u = ![1, -2] ∧
      u ∉ Set.range (NormedSpace.exp : AddLpOneAlgebra (Fin 2 → ℤ) → _) := by
  intro u
  have hwind : torusWinding u = ![1, -2] := torusWinding_single ![1, -2] one_ne_zero
  refine ⟨isUnit_single_one ![1, -2], hwind, ?_⟩
  rintro ⟨b, hb⟩
  have h0 : torusWinding u = 0 := by rw [← hb, torusWinding_exp]
  rw [hwind] at h0
  have hcoord := congrFun h0 0
  norm_num at hcoord

/-- **Zero-winding unit witness**: `(2 : AddLpOneAlgebra (Fin 2 → ℤ)) + single (Pi.single 0 1) 1`
has zero winding vector and therefore lies in `Set.range NormedSpace.exp`. -/
private theorem witness_two_add_single_mem_range_exp :
    let a : AddLpOneAlgebra (Fin 2 → ℤ) :=
      (2 : AddLpOneAlgebra (Fin 2 → ℤ)) + AddLpOneAlgebra.single (Pi.single 0 1) 1
    torusWinding a = 0 ∧
      a ∈ Set.range (NormedSpace.exp : AddLpOneAlgebra (Fin 2 → ℤ) → _) := by
  intro a
  have ha_slit (ξ : EuclideanSpace ℝ (Fin 2)) : torusFourierEval a ξ ∈ Complex.slitPlane := by
    have ha_eval : torusFourierEval a ξ = (2 : ℝ) +
        (1 : ℝ) * Complex.exp (Complex.I * (⟪intVec (Pi.single (0 : Fin 2) 1), ξ⟫_ℝ : ℂ)) := by
      have h2 : (2 : AddLpOneAlgebra (Fin 2 → ℤ)) = 1 + 1 := one_add_one_eq_two.symm
      dsimp only [a]
      rw [h2, torusFourierEval_add, torusFourierEval_add, torusFourierEval_one,
        torusFourierEval_single, one_mul, Complex.ofReal_ofNat, Complex.ofReal_one, one_mul]
      ring
    rw [ha_eval]
    exact ofReal_add_ofReal_mul_mem_slitPlane zero_le_one one_lt_two _ ξ
  have ha_ne : ∀ ξ, torusFourierEval a ξ ≠ 0 := fun ξ ↦ Complex.slitPlane_ne_zero (ha_slit ξ)
  have hwind : torusWinding a = 0 := torusWinding_eq_zero_of_slitPlane ha_slit
  refine ⟨hwind, ?_⟩
  obtain ⟨b, hb, -⟩ := exists_eq_single_mul_exp_of_forall_torusFourierEval_ne_zero ha_ne
  rw [hwind, ← AddLpOneAlgebra.one_def, one_mul] at hb
  exact ⟨b, hb.symm⟩

/-- **Active positive real-coefficient witness with zero winding**: the probability law
`(2 / 3) δ_0 + (1 / 3) δ_{(1, 0)}` on `Fin 2 → ℤ` satisfies all hypotheses of the real
Berger–Lindner factorization theorem and has `torusWinding = 0`. -/
private theorem witness_real_prob_zero_winding_factorization :
    let a : AddLpOneAlgebra (Fin 2 → ℤ) :=
      (2 / 3 : ℂ) • (1 : AddLpOneAlgebra (Fin 2 → ℤ)) +
        (1 / 3 : ℂ) • AddLpOneAlgebra.single ![1, 0] 1
    (∀ ξ : EuclideanSpace ℝ (Fin 2), torusFourierEval a ξ ≠ 0) ∧
      torusFourierEval a 0 = 1 ∧
      (∀ k : Fin 2 → ℤ, (a.ofConv k).im = 0) ∧
      torusWinding a = 0 ∧
      ∃ c : (Fin 2 → ℤ) → ℝ, c 0 = 0 ∧ Summable (fun k : Fin 2 → ℤ ↦ |c k|) ∧
        ∀ ξ : EuclideanSpace ℝ (Fin 2),
          torusFourierEval a ξ =
            Complex.exp (∑' k : Fin 2 → ℤ,
              (c k : ℂ) * (Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) - 1)) := by
  intro a
  have ha_eval (ξ : EuclideanSpace ℝ (Fin 2)) :
      torusFourierEval a ξ = ((2 / 3 : ℝ) : ℂ) +
        ((1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪intVec ![1, 0], ξ⟫_ℝ : ℂ)) := by
    simp [a, torusFourierEval_add, torusFourierEval_smul, torusFourierEval_one,
      torusFourierEval_single]
  have ha_slit (ξ : EuclideanSpace ℝ (Fin 2)) : torusFourierEval a ξ ∈ Complex.slitPlane := by
    rw [ha_eval]
    exact ofReal_add_ofReal_mul_mem_slitPlane (by norm_num) (by norm_num) ![1, 0] ξ
  have ha_ne : ∀ ξ, torusFourierEval a ξ ≠ 0 := fun ξ ↦ Complex.slitPlane_ne_zero (ha_slit ξ)
  have ha0 : torusFourierEval a 0 = 1 := by rw [ha_eval]; norm_num
  have hreal (k : Fin 2 → ℤ) : (a.ofConv k).im = 0 := by
    simpa only [a, AddLpOneAlgebra.one_def, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using im_ofConv_real_comb (2 / 3) (1 / 3) 0 ![1, 0] k
  have hwind : torusWinding a = 0 := torusWinding_eq_zero_of_slitPlane ha_slit
  refine ⟨ha_ne, ha0, hreal, hwind, ?_⟩
  obtain ⟨γ, b, c, hb, -, hc0, hc_sum, -, -, hfac⟩ :=
    exists_real_torus_factorization_addLpOneAlgebra ha_ne ha0 hreal
  have hγ : γ = 0 := by rw [← torusWinding_eq_of_eq_single_mul_exp hb, hwind]
  subst hγ
  refine ⟨c, hc0, hc_sum, fun ξ ↦ ?_⟩
  simpa using hfac ξ

/-- **Active positive real-coefficient witness with nonzero winding**: the probability law
`(1 / 4) δ_0 + (3 / 4) δ_{(1, -2)}` on `Fin 2 → ℤ` satisfies all hypotheses of the real
Berger–Lindner factorization theorem yet has nonzero winding vector `![1, -2]` and is not in
`Set.range NormedSpace.exp`. -/
private theorem witness_real_prob_nonzero_winding :
    let a : AddLpOneAlgebra (Fin 2 → ℤ) :=
      (1 / 4 : ℂ) • (1 : AddLpOneAlgebra (Fin 2 → ℤ)) +
        (3 / 4 : ℂ) • AddLpOneAlgebra.single ![1, -2] 1
    (∀ ξ : EuclideanSpace ℝ (Fin 2), torusFourierEval a ξ ≠ 0) ∧
      torusFourierEval a 0 = 1 ∧
      (∀ k : Fin 2 → ℤ, (a.ofConv k).im = 0) ∧
      torusWinding a = ![1, -2] ∧
      a ∉ Set.range (NormedSpace.exp : AddLpOneAlgebra (Fin 2 → ℤ) → _) := by
  intro a
  let w : AddLpOneAlgebra (Fin 2 → ℤ) :=
    (3 / 4 : ℂ) • (1 : AddLpOneAlgebra (Fin 2 → ℤ)) +
      (1 / 4 : ℂ) • AddLpOneAlgebra.single ![-1, 2] 1
  have ha_decomp : a = AddLpOneAlgebra.single ![1, -2] 1 * w := by
    simp only [a, w, mul_add, mul_smul_comm, mul_one, AddLpOneAlgebra.single_mul_single]
    have hadd : (![1, -2] : Fin 2 → ℤ) + ![-1, 2] = 0 := by ext i; fin_cases i <;> decide
    rw [hadd, ← AddLpOneAlgebra.one_def, add_comm]
  have hw_slit (ξ : EuclideanSpace ℝ (Fin 2)) : torusFourierEval w ξ ∈ Complex.slitPlane := by
    have hw_eval : torusFourierEval w ξ = ((3 / 4 : ℝ) : ℂ) +
        ((1 / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪intVec ![-1, 2], ξ⟫_ℝ : ℂ)) := by
      simp [w, torusFourierEval_add, torusFourierEval_smul, torusFourierEval_one,
        torusFourierEval_single]
    rw [hw_eval]
    exact ofReal_add_ofReal_mul_mem_slitPlane (by norm_num) (by norm_num) ![-1, 2] ξ
  have hw_ne : ∀ ξ, torusFourierEval w ξ ≠ 0 := fun ξ ↦ Complex.slitPlane_ne_zero (hw_slit ξ)
  have hs_ne (ξ : EuclideanSpace ℝ (Fin 2)) :
      torusFourierEval (AddLpOneAlgebra.single ![1, -2] (1 : ℂ)) ξ ≠ 0 := by
    rw [torusFourierEval_single, one_mul]; exact Complex.exp_ne_zero _
  have ha_ne (ξ : EuclideanSpace ℝ (Fin 2)) : torusFourierEval a ξ ≠ 0 := by
    rw [ha_decomp, torusFourierEval_mul]; exact mul_ne_zero (hs_ne ξ) (hw_ne ξ)
  have ha0 : torusFourierEval a 0 = 1 := by
    simp only [a, torusFourierEval_add, torusFourierEval_smul, torusFourierEval_one,
      torusFourierEval_single, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one]
    norm_num
  have hreal (k : Fin 2 → ℤ) : (a.ofConv k).im = 0 := by
    simpa only [a, AddLpOneAlgebra.one_def, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using im_ofConv_real_comb (1 / 4) (3 / 4) 0 ![1, -2] k
  have ha_wind : torusWinding a = ![1, -2] := by
    rw [ha_decomp, torusWinding_mul hs_ne hw_ne, torusWinding_single ![1, -2] one_ne_zero,
      torusWinding_eq_zero_of_slitPlane hw_slit, add_zero]
  refine ⟨ha_ne, ha0, hreal, ha_wind, ?_⟩
  rintro ⟨b, hb⟩
  have h0 : torusWinding a = 0 := by rw [← hb, torusWinding_exp]
  rw [ha_wind] at h0
  have hcoord := congrFun h0 0
  norm_num at hcoord

/-- **Sharpness witness for the nonvanishing hypothesis**: the symmetric coin-flip probability law
`(1 / 2) δ_0 + (1 / 2) δ_{(1, 0)}` on `Fin 2 → ℤ` has real coefficients and
`torusFourierEval a 0 = 1`, yet vanishes at `(π, 0)` and therefore is neither a unit nor
factorizable as `AddLpOneAlgebra.single γ 1 * NormedSpace.exp b`. -/
private theorem witness_real_prob_vanishing_not_factorizable :
    let a : AddLpOneAlgebra (Fin 2 → ℤ) :=
      (1 / 2 : ℂ) • (1 : AddLpOneAlgebra (Fin 2 → ℤ)) +
        (1 / 2 : ℂ) • AddLpOneAlgebra.single ![1, 0] 1
    torusFourierEval a 0 = 1 ∧
      (∀ k : Fin 2 → ℤ, (a.ofConv k).im = 0) ∧
      torusFourierEval a (WithLp.toLp 2 ![Real.pi, 0]) = 0 ∧
      ¬ IsUnit a ∧
      ¬ ∃ (γ : Fin 2 → ℤ) (b : AddLpOneAlgebra (Fin 2 → ℤ)),
        a = AddLpOneAlgebra.single γ 1 * NormedSpace.exp b := by
  intro a
  have ha_eval (ξ : EuclideanSpace ℝ (Fin 2)) :
      torusFourierEval a ξ =
        (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.exp (Complex.I * (⟪intVec ![1, 0], ξ⟫_ℝ : ℂ)) := by
    simp [a, torusFourierEval_add, torusFourierEval_smul, torusFourierEval_one,
      torusFourierEval_single]
  have ha0 : torusFourierEval a 0 = 1 := by rw [ha_eval]; norm_num
  have hreal (k : Fin 2 → ℤ) : (a.ofConv k).im = 0 := by
    simpa only [a, AddLpOneAlgebra.one_def, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using im_ofConv_real_comb (1 / 2) (1 / 2) 0 ![1, 0] k
  have hvanish : torusFourierEval a (WithLp.toLp 2 ![Real.pi, 0]) = 0 := by
    rw [ha_eval, inner_intVec]
    have hsum : ∑ j : Fin 2, ((![1, 0] : Fin 2 → ℤ) j : ℝ) * (WithLp.toLp 2 ![Real.pi, 0]) j =
        Real.pi := by
      simp [Fin.sum_univ_two]
    rw [hsum, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    norm_num
  have hnot_unit : ¬ IsUnit a := by
    rw [isUnit_addLpOneAlgebra_fin_iff]
    push Not
    exact ⟨WithLp.toLp 2 ![Real.pi, 0], hvanish⟩
  refine ⟨ha0, hreal, hvanish, hnot_unit, ?_⟩
  rw [← isUnit_iff_exists_single_mul_exp]
  exact hnot_unit

end Witnesses

end PaperLib.DiscreteConvolution

end
