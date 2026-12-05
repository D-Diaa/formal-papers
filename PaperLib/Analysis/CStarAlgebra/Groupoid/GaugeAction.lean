module

public import PaperLib.Analysis.CStarAlgebra.FullHereditary
public import PaperLib.Analysis.CStarAlgebra.Groupoid.Restriction
public import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.TensorKernel
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.Analysis.CStarAlgebra.Action.Basic
public import TauCeti.Analysis.CStarAlgebra.Action.Ideal

import PaperLib.Analysis.CStarAlgebra.IdealLattice
import PaperLib.Analysis.CStarAlgebra.PureState
import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.Approximation
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Compact Torus Gauge Actions, Spectral Projections, and Groupoid Cocycle Actions

This module develops strongly continuous compact torus actions on non-unital C⋆-algebras — Fourier
spectral projections `CStarAlgebra.torusSpectralCLM`, Bartlett–Fejér Cesàro convergence, and the
faithful positive expectation `CStarAlgebra.torusFixedPointCLM` — together with continuous groupoid
`ℤ^ι`-cocycle grade projections `CStarAlgebra.GroupoidConvolution.cocycleGradeProj`, convolution
twists `CStarAlgebra.GroupoidConvolution.cocycleTwistEquiv`, and the full C⋆-algebra gauge action
`CStarAlgebra.GroupoidFullCStar.cocycleGaugeAction` under standard Lean axioms.

## Main declarations

* `CStarAlgebra.torusSpectralCLM`, `CStarAlgebra.tendsto_sum_mBartlettWeight_torusSpectralCLM`,
  `CStarAlgebra.torusFixedPointCLM`, `CStarAlgebra.torusFixedPointCLM_star_mul_self_eq_zero_iff`.
* `CStarAlgebra.GroupoidConvolution.cocycleGradeProj`,
  `CStarAlgebra.GroupoidConvolution.sum_cocycleGradeProj`,
  `CStarAlgebra.GroupoidConvolution.cocycleTwistEquiv`.
* `CStarAlgebra.GroupoidFullCStar.cocycleGaugeAction`,
  `CStarAlgebra.GroupoidFullCStar.torusSpectralCLM_cocycleGaugeAction_toFullCStar`,
  `CStarAlgebra.GroupoidFullCStar.torusFixedPointCLM_cocycleGaugeAction_toFullCStar`,
  `CStarAlgebra.GroupoidFullCStar.cocycleGaugeAction_diagFullHom`.
-/

public section

open CategoryTheory Filter MeasureTheory Set Topology
open scoped CompactlySupported ZeroAtInfty ComplexOrder InnerProductSpace

open TauCeti TopologicalGroupoid

namespace CStarAlgebra

/-! ### Part 1: Compact torus actions, spectral projections, and faithful expectation -/

section TorusFourierHelpers

local instance instIsProbabilityMeasureVolumeGaugeTorus {ι : Type*} [Fintype ι] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus ι)) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  infer_instance

private theorem continuous_orbit_ofAdd {G A : Type*} [AddCommGroup G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A]
    (α : CStarAction (Multiplicative G) A) (a : A) :
    Continuous fun z : G ↦ α (Multiplicative.ofAdd z) a :=
  (α.continuous_orbit a).comp continuous_ofAdd

private theorem norm_mFourier_apply {ι : Type*} [Fintype ι] (n : ι → ℤ) (z : UnitAddTorus ι) :
    ‖UnitAddTorus.mFourier n z‖ = 1 := by
  simp [UnitAddTorus.mFourier]

private theorem mFourier_eval_zero {ι : Type*} [Fintype ι] (n : ι → ℤ) :
    UnitAddTorus.mFourier n 0 = 1 := by
  simp [UnitAddTorus.mFourier]

private theorem mFourier_eval_add {ι : Type*} [Fintype ι] (n : ι → ℤ)
    (x y : UnitAddTorus ι) :
    UnitAddTorus.mFourier n (x + y) =
      UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n y := by
  simp [UnitAddTorus.mFourier, fourier_apply, AddCircle.toCircle_add, Finset.prod_mul_distrib]

private theorem mFourier_eval_neg {ι : Type*} [Fintype ι] (n : ι → ℤ) (x : UnitAddTorus ι) :
    UnitAddTorus.mFourier n (-x) = UnitAddTorus.mFourier (-n) x := by
  have h1 := mFourier_eval_add n x (-x)
  rw [add_neg_cancel, mFourier_eval_zero] at h1
  have h2 := UnitAddTorus.mFourier_add (m := n) (n := -n) (x := x)
  rw [add_neg_cancel, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply] at h2
  exact mul_left_cancel₀ (by
    intro h0
    have hn := norm_mFourier_apply n x
    simp [h0] at hn) (h1.symm.trans h2)

private theorem mFourier_eval_sub {ι : Type*} [Fintype ι] (n : ι → ℤ)
    (x y : UnitAddTorus ι) :
    UnitAddTorus.mFourier n (x - y) =
      UnitAddTorus.mFourier n x * UnitAddTorus.mFourier (-n) y := by
  rw [sub_eq_add_neg, mFourier_eval_add, mFourier_eval_neg]

private theorem integral_mFourier_eq_ite {ι : Type*} [Fintype ι] (n : ι → ℤ) :
    (∫ z : UnitAddTorus ι, UnitAddTorus.mFourier n z) =
      by classical exact if n = 0 then 1 else 0 := by
  classical
  by_cases hn : n = 0
  · subst hn
    simp [UnitAddTorus.mFourier_zero, probReal_univ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hn
    let w : UnitAddTorus ι := Function.update 0 i₀ ((1 / (2 * (n i₀ : ℝ)) : ℝ) : UnitAddCircle)
    have hshift :
        (∫ z : UnitAddTorus ι, UnitAddTorus.mFourier n z) =
          UnitAddTorus.mFourier n w * ∫ z : UnitAddTorus ι, UnitAddTorus.mFourier n z := by
      calc
        (∫ z : UnitAddTorus ι, UnitAddTorus.mFourier n z)
            = ∫ z : UnitAddTorus ι, UnitAddTorus.mFourier n (w + z) :=
              (integral_add_left_eq_self
                (fun z : UnitAddTorus ι ↦ UnitAddTorus.mFourier n z) w).symm
        _ = ∫ z : UnitAddTorus ι, UnitAddTorus.mFourier n w * UnitAddTorus.mFourier n z := by
              simp_rw [mFourier_eval_add]
        _ = UnitAddTorus.mFourier n w * ∫ z : UnitAddTorus ι, UnitAddTorus.mFourier n z :=
              integral_const_mul _ _
    have hw_ne : UnitAddTorus.mFourier n w ≠ 1 := by
      have hw_val : UnitAddTorus.mFourier n w =
          fourier (n i₀) ((1 / (2 * (n i₀ : ℝ)) : ℝ) : UnitAddCircle) := by
        simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
        rw [Finset.prod_eq_single i₀]
        · simp [w]
        · intro j _ hj
          simp [w, Function.update_of_ne hj]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      rw [hw_val, fourier_coe_apply]
      have hexp :
          2 * ↑Real.pi * Complex.I * ↑(n i₀) * ↑(1 / (2 * (n i₀ : ℝ))) / ↑(1 : ℝ) =
            ↑Real.pi * Complex.I := by
        have hni : (n i₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hi₀
        push_cast
        field_simp [hni]
      rw [hexp, Complex.exp_pi_mul_I]
      norm_num
    have hsub : (1 - UnitAddTorus.mFourier n w) *
        (∫ z : UnitAddTorus ι, UnitAddTorus.mFourier n z) = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hw_ne.symm)

private noncomputable def contractiveCLMOfStarHom {A B : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) : A →L[ℂ] B :=
  LinearMap.mkContinuous
    { toFun := φ
      map_add' := map_add φ
      map_smul' := fun c a ↦ by simp only [map_smul, RingHom.id_apply] }
    1 fun a ↦ by simpa [one_mul] using NonUnitalStarAlgHom.norm_apply_le φ a

@[simp] private theorem contractiveCLMOfStarHom_apply {A B : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) (a : A) :
    contractiveCLMOfStarHom φ a = φ a := rfl

end TorusFourierHelpers

section TorusAction

local instance instIsProbabilityMeasureVolumeTorusAction {ι : Type*} [Fintype ι] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus ι)) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  infer_instance

variable {ι : Type*} [Fintype ι] {A : Type*} [NonUnitalCStarAlgebra A]

private theorem integrable_spectralIntegrand
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (n : ι → ℤ) (a : A) :
    Integrable (fun z : UnitAddTorus ι ↦
      UnitAddTorus.mFourier (-n) z • α (Multiplicative.ofAdd z) a) :=
  ((UnitAddTorus.mFourier (-n)).continuous.smul
    (continuous_orbit_ofAdd α a)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem norm_spectralIntegral_le
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (n : ι → ℤ) (a : A) :
    ‖∫ z : UnitAddTorus ι, UnitAddTorus.mFourier (-n) z • α (Multiplicative.ofAdd z) a‖ ≤
      1 * ‖a‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const ‖a‖)
    (.of_forall fun z ↦ ?_)).trans_eq (by simp [probReal_univ])
  dsimp only
  rw [norm_smul, norm_mFourier_apply, one_mul, StarAlgEquiv.norm_map]

/-- The `n`-th Fourier spectral continuous linear operator `A →L[ℂ] A` of a strongly continuous
`Multiplicative (UnitAddTorus ι)`-action `α` on a non-unital C⋆-algebra `A`, defined by Haar
integration against `UnitAddTorus.mFourier (-n)`. -/
noncomputable def torusSpectralCLM
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (n : ι → ℤ) : A →L[ℂ] A :=
  LinearMap.mkContinuous
    { toFun := fun a ↦
        ∫ z : UnitAddTorus ι, UnitAddTorus.mFourier (-n) z • α (Multiplicative.ofAdd z) a
      map_add' := fun a b ↦ by
        simp_rw [map_add, smul_add]
        exact integral_add (integrable_spectralIntegrand α n a) (integrable_spectralIntegrand α n b)
      map_smul' := fun c a ↦ by
        simp only [map_smul, smul_comm (UnitAddTorus.mFourier (-n) _) c, RingHom.id_apply]
        exact integral_smul c _ }
    1 (norm_spectralIntegral_le α n)

/-- Unfolded definition of `torusSpectralCLM`. -/
theorem torusSpectralCLM_def
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (n : ι → ℤ) :
    (torusSpectralCLM α n : A → A) = fun a ↦
      ∫ z : UnitAddTorus ι, UnitAddTorus.mFourier (-n) z • α (Multiplicative.ofAdd z) a := by
  rfl

@[grind =] theorem torusSpectralCLM_apply
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (n : ι → ℤ) (a : A) :
    torusSpectralCLM α n a =
      ∫ z : UnitAddTorus ι, UnitAddTorus.mFourier (-n) z • α (Multiplicative.ofAdd z) a := by
  rfl

/-- Operator-norm contractivity of `torusSpectralCLM α n`. -/
theorem norm_torusSpectralCLM_le
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (n : ι → ℤ) :
    ‖torusSpectralCLM α n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (norm_spectralIntegral_le α n)

/-- Each Fourier spectral operator `torusSpectralCLM α n` is contractive. -/
theorem norm_torusSpectralCLM_apply_le
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (n : ι → ℤ) (a : A) :
    ‖torusSpectralCLM α n a‖ ≤ ‖a‖ := by
  simpa [one_mul] using (torusSpectralCLM α n).le_opNorm a |>.trans
    (mul_le_mul_of_nonneg_right (norm_torusSpectralCLM_le α n) (norm_nonneg a))

/-- `torusSpectralCLM α n a` transforms with weight `n` under the torus action `α`. -/
theorem alpha_torusSpectralCLM
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (n : ι → ℤ)
    (z : Multiplicative (UnitAddTorus ι)) (a : A) :
    α z (torusSpectralCLM α n a) =
      UnitAddTorus.mFourier n (Multiplicative.toAdd z) • torusSpectralCLM α n a := by
  rw [torusSpectralCLM_apply, ← α.integral_comp_comm]
  have hchg := integral_add_left_eq_self
    (μ := (volume : Measure (UnitAddTorus ι)))
    (fun w : UnitAddTorus ι ↦
      UnitAddTorus.mFourier (-n) (w - Multiplicative.toAdd z) • α (Multiplicative.ofAdd w) a)
    (Multiplicative.toAdd z)
  have h1 :
      (∫ w : UnitAddTorus ι,
          α z (UnitAddTorus.mFourier (-n) w • α (Multiplicative.ofAdd w) a)) =
        ∫ w : UnitAddTorus ι,
          UnitAddTorus.mFourier (-n) (Multiplicative.toAdd z + w - Multiplicative.toAdd z) •
            α (Multiplicative.ofAdd (Multiplicative.toAdd z + w)) a := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [map_smul, add_sub_cancel_left, ofAdd_add, ofAdd_toAdd, α.mul_apply]
  rw [h1, hchg]
  simp_rw [mFourier_eval_sub (-n), neg_neg, mul_comm (UnitAddTorus.mFourier (-n) _),
    mul_smul]
  exact integral_smul (UnitAddTorus.mFourier n (Multiplicative.toAdd z)) _

/-- Any `n`-homogeneous element is reproduced by `torusSpectralCLM α n`. -/
theorem torusSpectralCLM_eq_self_of_eigen
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (n : ι → ℤ) {a : A}
    (ha : ∀ z : Multiplicative (UnitAddTorus ι),
      α z a = UnitAddTorus.mFourier n (Multiplicative.toAdd z) • a) :
    torusSpectralCLM α n a = a := by
  rw [torusSpectralCLM_apply]
  have hcongr :
      (fun z : UnitAddTorus ι ↦ UnitAddTorus.mFourier (-n) z • α (Multiplicative.ofAdd z) a) =
        fun _ : UnitAddTorus ι ↦ a := by
    ext z
    rw [ha, toAdd_ofAdd, ← mul_smul, ← UnitAddTorus.mFourier_add, neg_add_cancel,
      UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul]
  rw [hcongr, integral_const, probReal_univ, one_smul]

/-- Orthogonality and idempotence of the Fourier spectral projections `torusSpectralCLM α`. -/
theorem torusSpectralCLM_torusSpectralCLM
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (m n : ι → ℤ) (a : A) :
    torusSpectralCLM α m (torusSpectralCLM α n a) =
      by classical exact if m = n then torusSpectralCLM α n a else 0 := by
  classical
  calc
    torusSpectralCLM α m (torusSpectralCLM α n a)
        = ∫ z : UnitAddTorus ι,
            (UnitAddTorus.mFourier (n - m) z) • torusSpectralCLM α n a := by
          rw [torusSpectralCLM_apply]
          refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [alpha_torusSpectralCLM, toAdd_ofAdd, ← mul_smul, ← UnitAddTorus.mFourier_add,
            sub_eq_neg_add]
    _ = (∫ z : UnitAddTorus ι, UnitAddTorus.mFourier (n - m) z) • torusSpectralCLM α n a :=
          integral_smul_const _ _
    _ = if m = n then torusSpectralCLM α n a else 0 := by
          rw [integral_mFourier_eq_ite (n - m)]
          by_cases hmn : m = n
          · subst hmn; simp
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd (sub_eq_zero.mp h).symm hmn,
              ite_eq_right_iff.mpr fun h ↦ absurd h hmn, zero_smul]

@[simp, grind =] theorem torusSpectralCLM_idem
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (n : ι → ℤ) (a : A) :
    torusSpectralCLM α n (torusSpectralCLM α n a) = torusSpectralCLM α n a := by
  rw [torusSpectralCLM_torusSpectralCLM]
  simp

/-- Compatibility of `torusSpectralCLM` with the C⋆-involution: star reverses weights. -/
theorem torusSpectralCLM_star
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (n : ι → ℤ) (a : A) :
    torusSpectralCLM α n (star a) = star (torusSpectralCLM α (-n) a) := by
  rw [torusSpectralCLM_apply, torusSpectralCLM_apply]
  have hstar :
      star (∫ z : UnitAddTorus ι, UnitAddTorus.mFourier (- -n) z • α (Multiplicative.ofAdd z) a) =
        ∫ z : UnitAddTorus ι,
          star (UnitAddTorus.mFourier (- -n) z • α (Multiplicative.ofAdd z) a) :=
    ((starL' ℝ (A := A)).toContinuousLinearMap.integral_comp_comm
      (integrable_spectralIntegrand α (-n) a)).symm
  rw [hstar]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [star_smul, neg_neg, RCLike.star_def, ← UnitAddTorus.mFourier_neg, StarHomClass.map_star]

/-- Equivariant non-unital ⋆-homomorphisms intertwine `torusSpectralCLM`. -/
theorem map_torusSpectralCLM_of_isEquivariant {B : Type*} [NonUnitalCStarAlgebra B]
    {α : CStarAction (Multiplicative (UnitAddTorus ι)) A}
    {β : CStarAction (Multiplicative (UnitAddTorus ι)) B}
    {φ : A →⋆ₙₐ[ℂ] B} (hφ : α.IsEquivariant β φ) (n : ι → ℤ) (a : A) :
    φ (torusSpectralCLM α n a) = torusSpectralCLM β n (φ a) := by
  rw [← contractiveCLMOfStarHom_apply φ, torusSpectralCLM_apply, torusSpectralCLM_apply,
    ← (contractiveCLMOfStarHom φ).integral_comp_comm (integrable_spectralIntegrand α n a)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [contractiveCLMOfStarHom_apply, map_smul, hφ.apply]

/-- Closed `α`-invariant two-sided ideals are preserved by every `torusSpectralCLM α n`. -/
theorem torusSpectralCLM_mem_of_isInvariant
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A)
    {I : TwoSidedIdeal A} [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun z x ↦ α z x) (I : Set A))
    (n : ι → ℤ) {a : A} (ha : a ∈ I) :
    torusSpectralCLM α n a ∈ I := by
  rw [← TwoSidedIdeal.Quotient.ker_mkStarAlgHom I, TwoSidedIdeal.mem_ker]
  refine (map_torusSpectralCLM_of_isEquivariant
    (α.isEquivariant_quotientMk I hI) n a).trans ?_
  have ha0 : TwoSidedIdeal.Quotient.mkStarAlgHom I a = 0 := by
    rwa [← TwoSidedIdeal.mem_ker, TwoSidedIdeal.Quotient.ker_mkStarAlgHom]
  exact (congrArg (torusSpectralCLM (α.quotient I hI) n) ha0).trans (map_zero _)

/-- **Multidimensional Fejér–Cesàro convergence of spectral projections**: for every `a : A`,
the Bartlett-weighted finite Fourier sums of `torusSpectralCLM α k a` converge in norm to `a`
along `Filter.pi fun _ ↦ atTop`. -/
theorem tendsto_sum_mBartlettWeight_torusSpectralCLM [DecidableEq ι]
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (a : A) :
    Tendsto
      (fun N : ι → ℕ ↦
        ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (-(N i : ℤ)) (N i)),
          PaperLib.UnitAddTorus.mBartlettWeight N k • torusSpectralCLM α k a)
      (Filter.pi fun _ ↦ atTop) (nhds a) := by
  let orb : C(UnitAddTorus ι, A) :=
    ⟨fun z ↦ α (Multiplicative.ofAdd z) a, continuous_orbit_ofAdd α a⟩
  have hfejer :
      ∀ N : ι → ℕ,
        PaperLib.UnitAddTorus.mFejerConv N orb 0 =
          ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (-(N i : ℤ)) (N i)),
            PaperLib.UnitAddTorus.mBartlettWeight N k • torusSpectralCLM α k a := fun N ↦ by
    let S := Fintype.piFinset (fun i ↦ Finset.Icc (-(N i : ℤ)) (N i))
    rw [PaperLib.UnitAddTorus.mFejerConv_eq_integral_sub]
    have hpt :
        (fun y : UnitAddTorus ι ↦
            PaperLib.UnitAddTorus.mFejerKernel N (0 - y) • orb y) =
          fun y : UnitAddTorus ι ↦
            ∑ k ∈ S,
              (PaperLib.UnitAddTorus.mBartlettWeight N k : ℂ) •
                (UnitAddTorus.mFourier (-k) y • α (Multiplicative.ofAdd y) a) := by
      ext y
      rw [zero_sub, PaperLib.UnitAddTorus.mFejerKernel_neg, ← Complex.coe_smul,
        PaperLib.UnitAddTorus.ofReal_mFejerKernel_eq_sum_mBartlettWeight (d := ι) N y,
        Finset.sum_smul]
      refine (Finset.sum_equiv (Equiv.neg (ι → ℤ)) (fun k ↦ ?_) (fun k _ ↦ ?_)).symm
      · simp [S, Fintype.mem_piFinset, neg_le, and_comm]
      · simp [orb, Equiv.neg_apply, PaperLib.UnitAddTorus.mBartlettWeight_neg, mul_smul]
    have hsum := integral_finsetSum S
      (f := fun k (y : UnitAddTorus ι) ↦
        (PaperLib.UnitAddTorus.mBartlettWeight N k : ℂ) •
          (UnitAddTorus.mFourier (-k) y • α (Multiplicative.ofAdd y) a))
      (fun k _ ↦ (integrable_spectralIntegrand α k a).smul
        (PaperLib.UnitAddTorus.mBartlettWeight N k : ℂ))
    rw [hpt, hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul, Complex.coe_smul, torusSpectralCLM_apply]
  have htend := (PaperLib.UnitAddTorus.tendstoUniformly_mFejerConv orb).tendsto_at 0
  have horb0 : orb 0 = a := by simp [orb, ofAdd_zero, α.one_apply]
  simpa only [hfejer, horb0] using htend

/-- Completeness of the Fourier spectral subspaces: an element vanishes iff all of its spectral
projections vanish. -/
theorem forall_torusSpectralCLM_eq_zero_iff
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (a : A) :
    (∀ n : ι → ℤ, torusSpectralCLM α n a = 0) ↔ a = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun ha n ↦ by rw [ha, map_zero]⟩
  have htend := tendsto_sum_mBartlettWeight_torusSpectralCLM α a
  simp only [h, smul_zero, Finset.sum_const_zero] at htend
  exact (tendsto_nhds_unique tendsto_const_nhds htend).symm

/-! ### Zero-mode conditional expectation `torusFixedPointCLM` -/

/-- The zero-mode Haar conditional expectation `A →L[ℂ] A` onto the fixed-point subalgebra of a
strongly continuous `Multiplicative (UnitAddTorus ι)`-action `α` on `A`. -/
noncomputable def torusFixedPointCLM
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) : A →L[ℂ] A :=
  torusSpectralCLM α 0

/-- Unfolded definition of `torusFixedPointCLM` as `torusSpectralCLM α 0`. -/
theorem torusFixedPointCLM_def
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) :
    torusFixedPointCLM α = torusSpectralCLM α 0 := by
  rfl

@[grind =] theorem torusFixedPointCLM_apply
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (a : A) :
    torusFixedPointCLM α a = ∫ z : UnitAddTorus ι, α (Multiplicative.ofAdd z) a := by
  simp [torusFixedPointCLM_def, torusSpectralCLM_apply, UnitAddTorus.mFourier_zero]

/-- `torusFixedPointCLM α` is norm-contractive on every element of `A`. -/
theorem norm_torusFixedPointCLM_apply_le
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (a : A) :
    ‖torusFixedPointCLM α a‖ ≤ ‖a‖ :=
  norm_torusSpectralCLM_apply_le α 0 a

/-- Operator-norm contractivity of `torusFixedPointCLM α`. -/
theorem norm_torusFixedPointCLM_le
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) :
    ‖torusFixedPointCLM α‖ ≤ 1 :=
  norm_torusSpectralCLM_le α 0

/-- Elements fixed by `α` are reproduced by `torusFixedPointCLM α`. -/
theorem torusFixedPointCLM_eq_self_of_fixed
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) {a : A}
    (ha : ∀ z : Multiplicative (UnitAddTorus ι), α z a = a) :
    torusFixedPointCLM α a = a := by
  refine torusSpectralCLM_eq_self_of_eigen α 0 fun z ↦ ?_
  simp [ha z, UnitAddTorus.mFourier_zero]

/-- Every output of `torusFixedPointCLM α` is fixed by the torus action `α`. -/
@[simp, grind =] theorem alpha_torusFixedPointCLM
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A)
    (z : Multiplicative (UnitAddTorus ι)) (a : A) :
    α z (torusFixedPointCLM α a) = torusFixedPointCLM α a := by
  simpa [torusFixedPointCLM_def, UnitAddTorus.mFourier_zero] using alpha_torusSpectralCLM α 0 z a

/-- `torusFixedPointCLM α a = a` iff `a` is fixed by every element of the torus. -/
theorem torusFixedPointCLM_eq_self_iff
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (a : A) :
    torusFixedPointCLM α a = a ↔ ∀ z : Multiplicative (UnitAddTorus ι), α z a = a :=
  ⟨fun h z ↦ by rw [← h, alpha_torusFixedPointCLM], torusFixedPointCLM_eq_self_of_fixed α⟩

/-- Idempotence of `torusFixedPointCLM α`. -/
@[simp, grind =] theorem torusFixedPointCLM_idem
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (a : A) :
    torusFixedPointCLM α (torusFixedPointCLM α a) = torusFixedPointCLM α a :=
  torusSpectralCLM_idem α 0 a

/-- Compatibility of `torusFixedPointCLM α` with the C⋆-involution. -/
@[simp, grind =] theorem torusFixedPointCLM_star
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (a : A) :
    torusFixedPointCLM α (star a) = star (torusFixedPointCLM α a) := by
  simpa [torusFixedPointCLM_def] using torusSpectralCLM_star α 0 a

/-- Left fixed-point bimodule property of `torusFixedPointCLM α`. -/
theorem torusFixedPointCLM_mul_left_of_fixed
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) {b : A}
    (hb : ∀ z : Multiplicative (UnitAddTorus ι), α z b = b) (a : A) :
    torusFixedPointCLM α (b * a) = b * torusFixedPointCLM α a := by
  have hint : Integrable (fun z : UnitAddTorus ι ↦ α (Multiplicative.ofAdd z) a) :=
    (continuous_orbit_ofAdd α a).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmul : b * torusFixedPointCLM α a =
      ∫ z : UnitAddTorus ι, b * α (Multiplicative.ofAdd z) a := by
    rw [torusFixedPointCLM_apply]
    exact (ContinuousLinearMap.mul ℂ A b).integral_comp_comm hint |>.symm
  rw [hmul, torusFixedPointCLM_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [map_mul, hb]

/-- Right fixed-point bimodule property of `torusFixedPointCLM α`. -/
theorem torusFixedPointCLM_mul_right_of_fixed
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (a : A) {b : A}
    (hb : ∀ z : Multiplicative (UnitAddTorus ι), α z b = b) :
    torusFixedPointCLM α (a * b) = torusFixedPointCLM α a * b := by
  apply star_injective
  rw [← torusFixedPointCLM_star, star_mul, star_mul, ← torusFixedPointCLM_star,
    torusFixedPointCLM_mul_left_of_fixed α]
  intro z
  rw [map_star, hb]

/-- Closed `α`-invariant two-sided ideals are preserved by `torusFixedPointCLM α`. -/
theorem torusFixedPointCLM_mem_of_isInvariant
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A)
    {I : TwoSidedIdeal A} [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun z x ↦ α z x) (I : Set A))
    {a : A} (ha : a ∈ I) :
    torusFixedPointCLM α a ∈ I :=
  torusSpectralCLM_mem_of_isInvariant α hI 0 ha

/-- Equivariant non-unital ⋆-homomorphisms intertwine `torusFixedPointCLM`. -/
theorem map_torusFixedPointCLM_of_isEquivariant {B : Type*} [NonUnitalCStarAlgebra B]
    {α : CStarAction (Multiplicative (UnitAddTorus ι)) A}
    {β : CStarAction (Multiplicative (UnitAddTorus ι)) B}
    {φ : A →⋆ₙₐ[ℂ] B} (hφ : α.IsEquivariant β φ) (a : A) :
    φ (torusFixedPointCLM α a) = torusFixedPointCLM β (φ a) :=
  map_torusSpectralCLM_of_isEquivariant hφ 0 a

private theorem starHom_nonneg {R S F : Type*}
    [NonUnitalSemiring R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [NonUnitalSemiring S] [PartialOrder S] [StarRing S] [StarOrderedRing S]
    [FunLike F R S] [NonUnitalRingHomClass F R S] [StarHomClass F R S]
    (φ : F) {a : R} (ha : 0 ≤ a) : 0 ≤ φ a := by
  rw [StarOrderedRing.nonneg_iff] at ha ⊢
  refine AddSubmonoid.closure_induction (fun x hx ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact AddSubmonoid.add_mem _ hx hy) ha
  obtain ⟨s, rfl⟩ := hx
  rw [map_mul, StarHomClass.map_star]
  exact AddSubmonoid.subset_closure ⟨φ s, rfl⟩

/-- Positivity of `torusFixedPointCLM α`: nonnegative elements have nonnegative Haar average. -/
theorem torusFixedPointCLM_nonneg [PartialOrder A] [StarOrderedRing A]
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) {a : A} (ha : 0 ≤ a) :
    0 ≤ torusFixedPointCLM α a := by
  rw [← (Unitization.inr_nonneg_iff (a := torusFixedPointCLM α a) :
    0 ≤ (torusFixedPointCLM α a : Unitization ℂ A) ↔ _),
    TauCeti.nonneg_iff_forall_stateSpace_nonneg]
  intro φ hφ
  let inrCLM : A →L[ℂ] Unitization ℂ A :=
    contractiveCLMOfStarHom (Unitization.inrNonUnitalStarAlgHom ℂ A)
  let L : A →L[ℂ] ℂ := (WeakDual.toStrongDual φ).comp inrCLM
  have hint : Integrable (fun z : UnitAddTorus ι ↦ α (Multiplicative.ofAdd z) a) :=
    (continuous_orbit_ofAdd α a).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hval : φ (torusFixedPointCLM α a : Unitization ℂ A) =
      ∫ z : UnitAddTorus ι, L (α (Multiplicative.ofAdd z) a) := by
    change L (torusFixedPointCLM α a) = _
    rw [torusFixedPointCLM_apply, ← L.integral_comp_comm hint]
  have hpt : ∀ z : UnitAddTorus ι, 0 ≤ L (α (Multiplicative.ofAdd z) a) := fun z ↦ by
    have hz : 0 ≤ (α (Multiplicative.ofAdd z) a : Unitization ℂ A) :=
      Unitization.inr_nonneg_iff.mpr (starHom_nonneg (α (Multiplicative.ofAdd z)) ha)
    exact (TauCeti.nonneg_iff_forall_stateSpace_nonneg.mp hz) φ hφ
  rw [hval, Complex.nonneg_iff]
  have hintL : Integrable (fun z : UnitAddTorus ι ↦ L (α (Multiplicative.ofAdd z) a)) :=
    L.integrable_comp hint
  refine ⟨?_, ?_⟩
  · change 0 ≤ Complex.reCLM (∫ z : UnitAddTorus ι, L (α (Multiplicative.ofAdd z) a))
    rw [← Complex.reCLM.integral_comp_comm hintL]
    exact integral_nonneg fun z ↦ (Complex.nonneg_iff.mp (hpt z)).1
  · change 0 = Complex.imCLM (∫ z : UnitAddTorus ι, L (α (Multiplicative.ofAdd z) a))
    rw [← Complex.imCLM.integral_comp_comm hintL]
    have him :
        (fun z : UnitAddTorus ι ↦ Complex.imCLM (L (α (Multiplicative.ofAdd z) a))) =
          fun _ ↦ 0 := by
      ext z; exact ((Complex.nonneg_iff.mp (hpt z)).2).symm
    rw [him, integral_zero]

/-- **Faithfulness of `torusFixedPointCLM α`**: `torusFixedPointCLM α (star a * a) = 0 ↔ a = 0`. -/
@[simp, grind =] theorem torusFixedPointCLM_star_mul_self_eq_zero_iff
    (α : CStarAction (Multiplicative (UnitAddTorus ι)) A) (a : A) :
    torusFixedPointCLM α (star a * a) = 0 ↔ a = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ha ↦ by rw [ha, star_zero, zero_mul, map_zero]⟩
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  apply CStarAlgebra.injective_gelfandNaimarkRep A
  rw [map_zero]
  ext ξ : 1
  rw [zero_apply, ← norm_eq_zero]
  let H := UniversalGNSSpace A
  let πCLM : A →L[ℂ] (H →L[ℂ] H) := contractiveCLMOfStarHom (gelfandNaimarkRep A)
  let evξ : (H →L[ℂ] H) →L[ℂ] H := ContinuousLinearMap.apply ℂ H ξ
  let L : A →L[ℂ] ℂ := (innerSL ℂ ξ).comp (evξ.comp πCLM)
  have hint : Integrable (fun z : UnitAddTorus ι ↦ α (Multiplicative.ofAdd z) (star a * a)) :=
    (continuous_orbit_ofAdd α (star a * a)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hL_int :
      (∫ z : UnitAddTorus ι, (L (α (Multiplicative.ofAdd z) (star a * a))).re) = 0 := by
    change (∫ z : UnitAddTorus ι, Complex.reCLM (L (α (Multiplicative.ofAdd z) (star a * a)))) = 0
    rw [Complex.reCLM.integral_comp_comm (L.integrable_comp hint),
      L.integral_comp_comm hint, ← torusFixedPointCLM_apply, h0, map_zero, map_zero]
  have hpt :
      (fun z : UnitAddTorus ι ↦ (L (α (Multiplicative.ofAdd z) (star a * a))).re) =
        fun z : UnitAddTorus ι ↦ ‖evξ (πCLM (α (Multiplicative.ofAdd z) a))‖ ^ 2 := by
    ext z
    let T : H →L[ℂ] H := gelfandNaimarkRep A (α (Multiplicative.ofAdd z) a)
    have hmul : gelfandNaimarkRep A (α (Multiplicative.ofAdd z) (star a * a)) =
        T.adjoint.comp T := by
      change gelfandNaimarkRep A (α (Multiplicative.ofAdd z) (star a * a)) = star T * T
      rw [map_mul, StarHomClass.map_star, map_mul, StarHomClass.map_star]
    change (⟪ξ, gelfandNaimarkRep A (α (Multiplicative.ofAdd z) (star a * a)) ξ⟫_ℂ).re =
      ‖T ξ‖ ^ 2
    rw [hmul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    have hre (r : ℝ) : ((r : ℂ) ^ 2).re = r ^ 2 := by simp [sq]
    exact hre ‖T ξ‖
  rw [hpt] at hL_int
  have hg_cont : Continuous
      (fun z : UnitAddTorus ι ↦ ‖evξ (πCLM (α (Multiplicative.ofAdd z) a))‖ ^ 2) :=
    ((continuous_norm.comp ((evξ.comp πCLM).continuous.comp (continuous_orbit_ofAdd α a)))).pow 2
  have hg_int : Integrable
      (fun z : UnitAddTorus ι ↦ ‖evξ (πCLM (α (Multiplicative.ofAdd z) a))‖ ^ 2) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg_int).mp hL_int
  have hfn := (Continuous.ae_eq_iff_eq volume hg_cont continuous_zero).mp hae
  have hz0 : ‖evξ (πCLM (α (Multiplicative.ofAdd (0 : UnitAddTorus ι)) a))‖ ^ 2 = 0 :=
    congrFun hfn 0
  rw [ofAdd_zero, α.one_apply, sq_eq_zero_iff] at hz0
  exact hz0

end TorusAction

/-! ### Part 2: Continuous groupoid `ℤ^ι`-cocycle gauge actions -/
section CocycleHelpers
private theorem cocycle_unit {C G : Type*} [Category C] [AddCommGroup G] (c : Quiver.Total C → G)
    (hc : ∀ (a b : Quiver.Total C) (h : a.right = b.left), c (a.comp b h) = c a + c b) (x : C) :
    c ⟨x, x, 𝟙 x⟩ = 0 := by
  let u : Quiver.Total C := ⟨x, x, 𝟙 x⟩; have h := congrArg (· - c u) (hc u u rfl).symm
  rwa [show u.comp u rfl = u by simp [u, Quiver.Total.mk_comp_mk], add_sub_cancel_right, sub_self]
    at h

private theorem cocycle_inv {C G : Type*} [Category C] [IsGroupoid C] [AddCommGroup G]
    (c : Quiver.Total C → G)
    (hc : ∀ (a b : Quiver.Total C) (h : a.right = b.left), c (a.comp b h) = c a + c b)
    (a : Quiver.Total C) : c ⟨a.right, a.left, inv a.hom⟩ = -c a := by
  rcases a with ⟨x, y, f⟩; have h := hc ⟨x, y, f⟩ ⟨y, x, inv f⟩ rfl
  rw [show (⟨x, y, f⟩ : Quiver.Total C).comp ⟨y, x, inv f⟩ rfl = ⟨x, x, 𝟙 x⟩ by
    simp [Quiver.Total.mk_comp_mk], cocycle_unit c hc x] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private theorem star_mFourier_neg {ι : Type*} [Fintype ι] (n : ι → ℤ) (z : UnitAddTorus ι) :
    star (UnitAddTorus.mFourier (-n) z) = UnitAddTorus.mFourier n z := by
  have h1 : star (UnitAddTorus.mFourier (-n) z) * UnitAddTorus.mFourier (-n) z = 1 := by
    change (starRingEnd ℂ) _ * _ = 1; rw [RCLike.conj_mul, norm_mFourier_apply]; simp
  have h2 := (UnitAddTorus.mFourier_add (m := n) (n := -n) (x := z)).symm
  rw [add_neg_cancel, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply] at h2
  exact mul_right_cancel₀ (fun h0 ↦ by have hn := norm_mFourier_apply (-n) z; simp [h0] at hn)
    (h1.trans h2.symm)
end CocycleHelpers

namespace GroupoidConvolution
section CocycleGrade
variable {C ι : Type*} [Quiver C] [TopologicalSpace (Quiver.Total C)] [Fintype ι]
/-- Homogeneous grade-`n` projection of `f : GroupoidConvolution C` along a continuous cocycle. -/
noncomputable def cocycleGradeProj (c : Quiver.Total C → ι → ℤ) (hc : Continuous c) (n : ι → ℤ)
    (f : GroupoidConvolution C) : GroupoidConvolution C :=
  ⟨⟨⟨fun γ ↦ if c γ = n then f γ else (0 : ℂ), continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx : c x = n
    · exact f.continuous.continuousAt.congr (Filter.eventuallyEq_of_mem
        ((isOpen_discrete ({n} : Set (ι → ℤ))).preimage hc |>.mem_nhds hx)
        fun y (hy : c y = n) ↦ (ite_eq_left_iff.mpr fun hne ↦ absurd hy hne).symm)
    · exact continuousAt_const.congr (Filter.eventuallyEq_of_mem
        (((isClosed_discrete ({n} : Set (ι → ℤ))).preimage hc).isOpen_compl.mem_nhds hx)
        fun y (hy : c y ≠ n) ↦ (ite_eq_right_iff.mpr fun heq ↦ absurd heq hy).symm)⟩,
    f.hasCompactSupport.mono fun _ hγ hf0 ↦ hγ (by simp [hf0])⟩⟩

@[simp, grind =] theorem cocycleGradeProj_apply_of_eq (c : Quiver.Total C → ι → ℤ)
    (hc : Continuous c) (n : ι → ℤ) (f : GroupoidConvolution C) {γ : Quiver.Total C}
    (h : c γ = n) : cocycleGradeProj c hc n f γ = f γ := by
  change (if c γ = n then f γ else (0 : ℂ)) = f γ; exact ite_eq_left_iff.mpr (absurd h)

@[simp, grind =] theorem cocycleGradeProj_apply_of_ne (c : Quiver.Total C → ι → ℤ)
    (hc : Continuous c) (n : ι → ℤ) (f : GroupoidConvolution C) {γ : Quiver.Total C}
    (h : c γ ≠ n) : cocycleGradeProj c hc n f γ = 0 := by
  change (if c γ = n then f γ else (0 : ℂ)) = 0; exact ite_eq_right_iff.mpr (absurd · h)

private theorem sum_cocycleGradeProj_of_subset (c : Quiver.Total C → ι → ℤ) (hc : Continuous c)
    (f : GroupoidConvolution C) {F : Finset (ι → ℤ)}
    (hF : c '' tsupport (f : Quiver.Total C → ℂ) ⊆ (F : Set (ι → ℤ))) :
    ∑ n ∈ F, cocycleGradeProj c hc n f = f := by
  ext γ; rw [sum_apply]; by_cases hf0 : f γ = 0
  · refine (Finset.sum_eq_zero fun n _ ↦ ?_).trans hf0.symm
    by_cases hn : c γ = n <;> simp [hn, hf0]
  · exact (Finset.sum_eq_single (c γ) (fun n _ hne ↦ cocycleGradeProj_apply_of_ne c hc n f hne.symm)
      (fun hnot ↦ absurd (hF ⟨γ, subset_tsupport _ hf0, rfl⟩) hnot)).trans
      (cocycleGradeProj_apply_of_eq c hc (c γ) f rfl)

/-- Finite homogeneous grade decomposition of `f : GroupoidConvolution C` along `c`. -/
theorem sum_cocycleGradeProj (c : Quiver.Total C → ι → ℤ) (hc : Continuous c)
    (f : GroupoidConvolution C) : ∃ F : Finset (ι → ℤ), ∑ n ∈ F, cocycleGradeProj c hc n f = f := by
  obtain ⟨F, hF⟩ := (f.hasCompactSupport.image hc).elim_finite_subcover
    (fun n : ι → ℤ ↦ ({n} : Set (ι → ℤ))) (fun _ ↦ isOpen_discrete _)
    (fun n _ ↦ Set.mem_iUnion.mpr ⟨n, rfl⟩)
  exact ⟨F, sum_cocycleGradeProj_of_subset c hc f fun n hn ↦ by simpa using hF hn⟩
end CocycleGrade

section CocycleTwist
variable {C ι : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)] [Fintype ι] (c : Quiver.Total C → ι → ℤ)
  (hc_cont : Continuous c)
  (hc_comp : ∀ (a b : Quiver.Total C) (h : a.right = b.left), c (a.comp b h) = c a + c b)
private noncomputable def cocycleTwistHom (z : UnitAddTorus ι) :
    GroupoidConvolution C →⋆ₙₐ[ℂ] GroupoidConvolution C where
  toFun f := ⟨⟨⟨fun γ ↦ UnitAddTorus.mFourier (c γ) z * f γ,
    ((continuous_of_discreteTopology (f := fun m : ι → ℤ ↦ UnitAddTorus.mFourier m z)).comp
      hc_cont).mul f.continuous⟩, f.hasCompactSupport.mono fun _ hγ hf0 ↦ hγ (by simp [hf0])⟩⟩
  map_smul' r f := ext fun γ ↦ by change _ * (r * f γ) = r * (_ * f γ); ring
  map_zero' := ext fun _ ↦ mul_zero _
  map_add' f g := ext fun γ ↦ mul_add _ (f γ) (g γ)
  map_mul' f g := ext fun γ ↦ by
    change UnitAddTorus.mFourier (c γ) z * (f * g) γ = _
    rw [mul_apply, mul_apply, mul_finsum]; refine finsum_congr fun α ↦ ?_
    have hcγ : c α.1 + c (γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm) = c γ := by
      rw [hc_comp, cocycle_inv c hc_comp α.1]; abel
    have hch := UnitAddTorus.mFourier_add (m := c α.1)
      (n := c (γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm)) (x := z)
    rw [hcγ] at hch
    change UnitAddTorus.mFourier (c γ) z * (f α.1 * g _) =
      (UnitAddTorus.mFourier (c α.1) z * f α.1) *
        (UnitAddTorus.mFourier (c (γ.comp ⟨α.1.right, α.1.left, inv α.1.hom⟩ α.2.symm)) z * g _)
    rw [hch]; ring
  map_star' f := ext fun γ ↦ by
    change UnitAddTorus.mFourier (c γ) z * star (f ⟨γ.right, γ.left, inv γ.hom⟩) =
      star (UnitAddTorus.mFourier (c ⟨γ.right, γ.left, inv γ.hom⟩) z *
        f ⟨γ.right, γ.left, inv γ.hom⟩)
    rw [star_mul', cocycle_inv c hc_comp γ, star_mFourier_neg]

/-- Convolution-algebra ⋆-automorphism twisting `f` by `mFourier (c γ) (Multiplicative.toAdd z)`. -/
noncomputable def cocycleTwistEquiv (z : Multiplicative (UnitAddTorus ι)) :
    GroupoidConvolution C ≃⋆ₐ[ℂ] GroupoidConvolution C :=
  { cocycleTwistHom c hc_cont hc_comp (Multiplicative.toAdd z) with
    invFun := cocycleTwistHom c hc_cont hc_comp (-Multiplicative.toAdd z)
    left_inv := fun f ↦ ext fun γ ↦ by
      change UnitAddTorus.mFourier (c γ) (-Multiplicative.toAdd z) *
        (UnitAddTorus.mFourier (c γ) (Multiplicative.toAdd z) * f γ) = f γ
      rw [← mul_assoc, ← mFourier_eval_add, neg_add_cancel, mFourier_eval_zero, one_mul]
    right_inv := fun f ↦ ext fun γ ↦ by
      change UnitAddTorus.mFourier (c γ) (Multiplicative.toAdd z) *
        (UnitAddTorus.mFourier (c γ) (-Multiplicative.toAdd z) * f γ) = f γ
      rw [← mul_assoc, ← mFourier_eval_add, add_neg_cancel, mFourier_eval_zero, one_mul] }

@[simp, grind =] theorem cocycleTwistEquiv_apply (z : Multiplicative (UnitAddTorus ι))
    (f : GroupoidConvolution C) (γ : Quiver.Total C) :
    cocycleTwistEquiv c hc_cont hc_comp z f γ =
      UnitAddTorus.mFourier (c γ) (Multiplicative.toAdd z) * f γ := by rfl
end CocycleTwist
end GroupoidConvolution

namespace GroupoidFullCStar
section CocycleGauge
variable {C ι : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)] [Fintype ι] (c : Quiver.Total C → ι → ℤ)
  (hc_cont : Continuous c)
  (hc_comp : ∀ (a b : Quiver.Total C) (h : a.right = b.left), c (a.comp b h) = c a + c b)
private noncomputable def cocycleGaugeHom (z : Multiplicative (UnitAddTorus ι)) :
    GroupoidFullCStar C →⋆ₙₐ[ℂ] GroupoidFullCStar C :=
  fullCStarLiftEquiv.symm ((toFullCStar C).comp
    (GroupoidConvolution.cocycleTwistEquiv c hc_cont hc_comp z).toNonUnitalStarAlgHom)

private theorem cocycleGaugeHom_toFullCStar (z : Multiplicative (UnitAddTorus ι))
    (f : GroupoidConvolution C) : cocycleGaugeHom c hc_cont hc_comp z (toFullCStar C f) =
      toFullCStar C (GroupoidConvolution.cocycleTwistEquiv c hc_cont hc_comp z f) :=
  fullCStarLiftEquiv_symm_apply _ f

private theorem cocycleGaugeHom_one : cocycleGaugeHom c hc_cont hc_comp 1 = .id ℂ _ :=
  hom_ext (NonUnitalStarAlgHom.ext fun f ↦ by
    change cocycleGaugeHom c hc_cont hc_comp 1 (toFullCStar C f) = toFullCStar C f
    rw [cocycleGaugeHom_toFullCStar]; congr 1; ext γ; simp [mFourier_eval_zero])

private theorem cocycleGaugeHom_mul (z₁ z₂ : Multiplicative (UnitAddTorus ι)) :
    (cocycleGaugeHom c hc_cont hc_comp z₁).comp (cocycleGaugeHom c hc_cont hc_comp z₂) =
      cocycleGaugeHom c hc_cont hc_comp (z₁ * z₂) :=
  hom_ext (NonUnitalStarAlgHom.ext fun f ↦ by
    change cocycleGaugeHom c hc_cont hc_comp z₁
        (cocycleGaugeHom c hc_cont hc_comp z₂ (toFullCStar C f)) =
      cocycleGaugeHom c hc_cont hc_comp (z₁ * z₂) (toFullCStar C f)
    simp only [cocycleGaugeHom_toFullCStar]; congr 1; ext γ
    simp [toAdd_mul, mFourier_eval_add, mul_assoc])

private noncomputable def cocycleGaugeEquiv (z : Multiplicative (UnitAddTorus ι)) :
    GroupoidFullCStar C ≃⋆ₐ[ℂ] GroupoidFullCStar C :=
  { cocycleGaugeHom c hc_cont hc_comp z with
    invFun := cocycleGaugeHom c hc_cont hc_comp z⁻¹
    left_inv := fun a ↦ by
      change ((cocycleGaugeHom c hc_cont hc_comp z⁻¹).comp
        (cocycleGaugeHom c hc_cont hc_comp z)) a = NonUnitalStarAlgHom.id ℂ _ a
      rw [cocycleGaugeHom_mul, inv_mul_cancel, cocycleGaugeHom_one]
    right_inv := fun a ↦ by
      change ((cocycleGaugeHom c hc_cont hc_comp z).comp
        (cocycleGaugeHom c hc_cont hc_comp z⁻¹)) a = NonUnitalStarAlgHom.id ℂ _ a
      rw [cocycleGaugeHom_mul, mul_inv_cancel, cocycleGaugeHom_one] }

/-- Strongly continuous `Multiplicative (UnitAddTorus ι)` gauge action on `GroupoidFullCStar C`
induced by a continuous groupoid `1`-cocycle `c : Quiver.Total C → ι → ℤ`. -/
noncomputable def cocycleGaugeAction :
    CStarAction (Multiplicative (UnitAddTorus ι)) (GroupoidFullCStar C) where
  toMonoidHom :=
    { toFun := cocycleGaugeEquiv c hc_cont hc_comp
      map_one' := StarAlgEquiv.ext fun a ↦ by
        change cocycleGaugeHom c hc_cont hc_comp 1 a = NonUnitalStarAlgHom.id ℂ _ a
        rw [cocycleGaugeHom_one]
      map_mul' := fun z₁ z₂ ↦ StarAlgEquiv.ext fun a ↦ by
        change cocycleGaugeHom c hc_cont hc_comp (z₁ * z₂) a =
          ((cocycleGaugeHom c hc_cont hc_comp z₁).comp (cocycleGaugeHom c hc_cont hc_comp z₂)) a
        rw [cocycleGaugeHom_mul] }
  continuous_orbit a := by
    have hconv (f : GroupoidConvolution C) : Continuous fun z : Multiplicative (UnitAddTorus ι) ↦
        cocycleGaugeEquiv c hc_cont hc_comp z (toFullCStar C f) := by
      obtain ⟨F, hF⟩ := GroupoidConvolution.sum_cocycleGradeProj c hc_cont f
      have heq : (fun z : Multiplicative (UnitAddTorus ι) ↦
            cocycleGaugeEquiv c hc_cont hc_comp z (toFullCStar C f)) =
          fun z ↦ ∑ n ∈ F, UnitAddTorus.mFourier n (Multiplicative.toAdd z) •
            toFullCStar C (GroupoidConvolution.cocycleGradeProj c hc_cont n f) := by
        ext z; conv_lhs =>
          change cocycleGaugeHom c hc_cont hc_comp z (toFullCStar C f)
          rw [cocycleGaugeHom_toFullCStar, ← hF, map_sum, map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← map_smul]; congr 1; ext γ; by_cases hn : c γ = n <;> simp [hn]
      rw [heq]; refine Finset.induction_on F continuous_const fun n s hns ih ↦ ?_
      simp only [Finset.sum_insert hns]
      exact (((UnitAddTorus.mFourier n).continuous.comp continuous_toAdd).smul
        continuous_const).add ih
    refine continuous_iff_continuousAt.mpr fun z₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    obtain ⟨_, ⟨f, rfl⟩, hfy⟩ :=
      Metric.mem_closure_iff.mp (denseRange_toFullCStar a) (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hV⟩ :=
      Metric.continuousAt_iff.mp (hconv f).continuousAt (ε / 3) (by positivity)
    have hiso (w : Multiplicative (UnitAddTorus ι)) :
        dist (cocycleGaugeEquiv c hc_cont hc_comp w a)
          (cocycleGaugeEquiv c hc_cont hc_comp w (toFullCStar C f)) =
          dist a (toFullCStar C f) := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, StarAlgEquiv.norm_map]
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    change dist (cocycleGaugeEquiv c hc_cont hc_comp z a)
      (cocycleGaugeEquiv c hc_cont hc_comp z₀ a) < ε
    refine (dist_triangle4 _ (cocycleGaugeEquiv c hc_cont hc_comp z (toFullCStar C f))
      (cocycleGaugeEquiv c hc_cont hc_comp z₀ (toFullCStar C f)) _).trans_lt ?_
    rw [hiso z, dist_comm (cocycleGaugeEquiv _ _ _ z₀ _), hiso z₀]; linarith [hV hz]

@[simp, grind =] theorem cocycleGaugeAction_toFullCStar (z : Multiplicative (UnitAddTorus ι))
    (f : GroupoidConvolution C) : cocycleGaugeAction c hc_cont hc_comp z (toFullCStar C f) =
      toFullCStar C (GroupoidConvolution.cocycleTwistEquiv c hc_cont hc_comp z f) := by
  exact cocycleGaugeHom_toFullCStar c hc_cont hc_comp z f

/-- Spectral projection of `cocycleGaugeAction` on `toFullCStar C f` equals `cocycleGradeProj`. -/
@[simp] theorem torusSpectralCLM_cocycleGaugeAction_toFullCStar (n : ι → ℤ)
    (f : GroupoidConvolution C) :
    torusSpectralCLM (cocycleGaugeAction c hc_cont hc_comp) n (toFullCStar C f) =
      toFullCStar C (GroupoidConvolution.cocycleGradeProj c hc_cont n f) := by
  obtain ⟨F, hF⟩ := (f.hasCompactSupport.image hc_cont).elim_finite_subcover
    (fun m : ι → ℤ ↦ ({m} : Set (ι → ℤ))) (fun _ ↦ isOpen_discrete _)
    (fun m _ ↦ Set.mem_iUnion.mpr ⟨m, rfl⟩)
  have hsum : ∑ m ∈ insert n F, GroupoidConvolution.cocycleGradeProj c hc_cont m f = f :=
    GroupoidConvolution.sum_cocycleGradeProj_of_subset c hc_cont f fun m hm ↦
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (by simpa using hF hm))
  have heigen (m : ι → ℤ) : torusSpectralCLM (cocycleGaugeAction c hc_cont hc_comp) m
      (toFullCStar C (GroupoidConvolution.cocycleGradeProj c hc_cont m f)) =
      toFullCStar C (GroupoidConvolution.cocycleGradeProj c hc_cont m f) :=
    torusSpectralCLM_eq_self_of_eigen _ m fun z ↦ by
      rw [cocycleGaugeAction_toFullCStar, ← map_smul]; congr 1; ext γ
      by_cases hm : c γ = m <;> simp [hm]
  conv_lhs => rw [← hsum, map_sum, map_sum]
  refine Finset.sum_eq_single n (fun m _ hmn ↦ ?_)
    (fun hn ↦ absurd (Finset.mem_insert_self n F) hn) |>.trans (heigen n)
  rw [← heigen m, torusSpectralCLM_torusSpectralCLM]
  classical exact ite_eq_right_iff.mpr fun hnm ↦ absurd hnm.symm hmn

/-- Fixed-point expectation of `cocycleGaugeAction` on `toFullCStar C f` projects onto grade `0`. -/
@[simp] theorem torusFixedPointCLM_cocycleGaugeAction_toFullCStar (f : GroupoidConvolution C) :
    torusFixedPointCLM (cocycleGaugeAction c hc_cont hc_comp) (toFullCStar C f) =
      toFullCStar C (GroupoidConvolution.cocycleGradeProj c hc_cont 0 f) := by
  rw [torusFixedPointCLM_def, torusSpectralCLM_cocycleGaugeAction_toFullCStar]

/-- The cocycle gauge action fixes the diagonal subalgebra `diagFullHom C h` pointwise. -/
@[simp] theorem cocycleGaugeAction_diagFullHom (z : Multiplicative (UnitAddTorus ι))
    (h : C₀(C, ℂ)) :
    cocycleGaugeAction c hc_cont hc_comp z (diagFullHom C h) = diagFullHom C h := by
  have := t2Space_of_isTopologicalGroupoid (C := C)
  have := locallyCompactSpace_of_isEtaleGroupoid (C := C)
  have hc1 : Continuous fun x : C₀(C, ℂ) ↦
      cocycleGaugeAction c hc_cont hc_comp z (diagFullHom C x) :=
    (Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hxy ↦ by
      rwa [dist_eq_norm, ← map_sub, StarAlgEquiv.norm_map, ← dist_eq_norm]⟩).comp
      continuous_diagFullHom
  refine (CompactlySupportedContinuousMap.denseRange_toZeroAtInfty (X := C) (E := ℂ)).induction_on
    h (isClosed_eq hc1 continuous_diagFullHom) fun g ↦ ?_
  change cocycleGaugeAction c hc_cont hc_comp z (diagFullHom C g.toZeroAtInfty) =
    diagFullHom C g.toZeroAtInfty
  rw [diagFullHom_toZeroAtInfty, cocycleGaugeAction_toFullCStar]
  congr 1; ext γ; rw [GroupoidConvolution.cocycleTwistEquiv_apply]
  by_cases hγ : γ ∈ unitSet C
  · rw [unitSet_def] at hγ; obtain ⟨x, rfl⟩ := hγ
    rw [cocycle_unit c hc_comp x, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_mul]
  · rw [GroupoidConvolution.diagConvHom_apply_of_notMem_unitSet g hγ, mul_zero]
end CocycleGauge
end GroupoidFullCStar
end CStarAlgebra
