module

public import PaperLib.AlgebraicGeometry.Rigid.OverconvergentLaurent
public import TauCeti.RingTheory.Dagger.IntegralWashnitzer.Basic
public import TauCeti.RingTheory.Huber.Restricted.TwoSidedSeries.Ring

import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Two-Sided Restricted Embeddings, Unit-Circle Evaluation, and Univariate Dagger Bridges

Foundational analytic and univariate algebraic bridges for `OverconvergentLaurent R` (`R⟨T^{±1}⟩†`):
`toTwoSidedRestricted` embeds `R⟨T^{±1}⟩†` injectively (and strictly over complete nontrivially
normed fields) into `twoSidedRestrictedSubmodule R R`, `unitCircleEval` evaluates contractively at
unit-circle units compatibly with `involutionAlgEquiv`, `washnitzerToNonnegAlgEquiv` identifies
`W_1(R) ≃ₐ[R] nonnegSubalgebra R` isometrically (restricting injectively on integral subrings), and
`openDiscRescale` rescales `T_1(R) →ₐ[R] R⟨T^{±1}⟩†` for `‖c‖ < 1`.

## Main declarations

* `OverconvergentLaurent.toTwoSidedRestricted`,
  `OverconvergentLaurent.toTwoSidedRestricted_injective`,
  `OverconvergentLaurent.not_surjective_toTwoSidedRestricted`,
  `OverconvergentLaurent.unitCircleEval`
* `TauCeti.Dagger.washnitzerToOverconvergentLaurent`, `TauCeti.Dagger.washnitzerToNonnegAlgEquiv`,
  `TauCeti.Dagger.intWashnitzerToIntegralOverconvergentLaurent`, `TauCeti.Dagger.openDiscRescale`
-/

public section

open Filter Topology PaperLib.AlgebraicGeometry
open scoped DiscreteConvolution nonZeroDivisors

/-! ### 1. Two-sided restricted embedding and bilateral unit-circle evaluation -/

namespace AlgebraicGeometry.OverconvergentLaurent
open PaperLib.AlgebraicGeometry.OverconvergentLaurent
section TwoSidedRestricted
private noncomputable def toTwoSidedRestrictedFun {R : Type*} [NormedCommRing R]
    [IsUltrametricDist R] (f : OverconvergentLaurent R) :
    TauCeti.Huber.twoSidedRestrictedSubmodule R R :=
  ⟨f.coeff, TauCeti.Huber.mem_twoSidedRestrictedSubmodule.mpr f.tendsto_coeff_cofinite⟩

private theorem coe_toTwoSidedRestrictedFun {R : Type*} [NormedCommRing R]
    [IsUltrametricDist R] (f : OverconvergentLaurent R) :
    (toTwoSidedRestrictedFun f : ℤ → R) = f.coeff := rfl

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

/-- Canonical `R`-algebra inclusion `ι_± : R⟨T^{±1}⟩† →ₐ[R] R⟨T, T⁻¹⟩`. -/
noncomputable def toTwoSidedRestricted :
    OverconvergentLaurent R →ₐ[R] TauCeti.Huber.twoSidedRestrictedSubmodule R R where
  toFun := toTwoSidedRestrictedFun
  map_one' := Subtype.ext <| funext fun n ↦ by rw [coe_toTwoSidedRestrictedFun]; simp
  map_mul' f g := Subtype.ext <| funext fun m ↦ by
    rw [coe_toTwoSidedRestrictedFun, coeff_mul, TauCeti.Huber.coe_mul_twoSidedRestrictedSubmodule,
      coe_toTwoSidedRestrictedFun, coe_toTwoSidedRestrictedFun,
      DiscreteConvolution.addRingConvolution_eq_tsum_neg_add]
    exact tsum_congr fun n ↦ by rw [sub_eq_neg_add, add_comm]
  map_zero' := rfl; map_add' _ _ := rfl
  commutes' c := Subtype.ext <| funext fun n ↦ by
    rw [coe_toTwoSidedRestrictedFun, algebraMap_eq_C, coeff_C,
      TauCeti.Huber.coe_algebraMap_twoSidedRestrictedSubmodule]

/-- Explicit coefficient characterization of `OverconvergentLaurent.toTwoSidedRestricted`. -/
theorem toTwoSidedRestricted_def (f : OverconvergentLaurent R) :
    (toTwoSidedRestricted f : ℤ → R) = f.coeff := (rfl)

/-- Pointwise coefficient evaluation of `OverconvergentLaurent.toTwoSidedRestricted`. -/
@[simp, grind =] theorem coe_toTwoSidedRestricted_apply (f : OverconvergentLaurent R) (n : ℤ) :
    (toTwoSidedRestricted f : ℤ → R) n = f.coeff n := (rfl)

/-- `toTwoSidedRestricted` is injective on `OverconvergentLaurent R`. -/
theorem toTwoSidedRestricted_injective : Function.Injective (toTwoSidedRestricted (R := R)) :=
  fun _ _ h ↦ ext fun n ↦ congr_fun (congrArg Subtype.val h) n

/-- `toTwoSidedRestricted` sends `monomial k c` to `twoSidedMonomial k c`. -/
@[simp, grind =] theorem toTwoSidedRestricted_monomial (k : ℤ) (c : R) :
    toTwoSidedRestricted (monomial k c) = TauCeti.Huber.twoSidedMonomial k c :=
  Subtype.ext <| funext fun n ↦ by
    rw [coe_toTwoSidedRestricted_apply, coeff_monomial, TauCeti.Huber.coe_twoSidedMonomial]

/-- `toTwoSidedRestricted` sends constant series `C c` to `algebraMap R _ c`. -/
@[simp, grind =] theorem toTwoSidedRestricted_C (c : R) :
    toTwoSidedRestricted (C c) =
      algebraMap R (TauCeti.Huber.twoSidedRestrictedSubmodule R R) c :=
  toTwoSidedRestricted.commutes c

/-- `toTwoSidedRestricted` sends `varT R` to the degree-`1` two-sided monomial. -/
@[simp, grind =] theorem toTwoSidedRestricted_varT :
    toTwoSidedRestricted (varT R) = TauCeti.Huber.twoSidedMonomial 1 (1 : R) := by
  simp [varT_def]

/-- `toTwoSidedRestricted` sends `varTInv R` to the degree-`-1` two-sided monomial. -/
@[simp, grind =] theorem toTwoSidedRestricted_varTInv :
    toTwoSidedRestricted (varTInv R) = TauCeti.Huber.twoSidedMonomial (-1) (1 : R) := by
  simp [varTInv_def]
end TwoSidedRestricted

section StrictTwoSided

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Over a nontrivially normed ultrametric field `K`, for `0 < ‖c‖ < 1`, `n ↦ c ^ ⌊√|n|⌋` lies in
`twoSidedRestrictedSubmodule K K` yet is not overconvergent. -/
theorem exists_mem_twoSidedRestricted_not_isOverconvergent :
    ∃ a : ℤ → K, a ∈ TauCeti.Huber.twoSidedRestrictedSubmodule K K ∧
      ¬ IsOverconvergentLaurent a := by
  obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt_one K
  let a : ℤ → K := fun n ↦ c ^ Nat.sqrt n.natAbs
  refine ⟨a, TauCeti.Huber.mem_twoSidedRestrictedSubmodule.mpr ?_, ?_⟩
  · refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).eventually (gt_mem_nhds hε)).exists
    rw [eventually_cofinite]
    refine (Finset.Icc (-((N ^ 2 : ℕ) : ℤ)) ((N ^ 2 : ℕ) : ℤ)).finite_toSet.subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, not_lt, a, norm_pow] at hn
    have hlt : n.natAbs < N ^ 2 := by
      by_contra hge
      exact (pow_le_pow_of_le_one hc0.le hc1.le (Nat.le_sqrt'.mpr (not_lt.mp hge))).not_gt
        (hN.trans_le hn)
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · rintro ⟨r, hr, hlim⟩
    have hinj : Function.Injective (fun m : ℕ ↦ ((m ^ 2 : ℕ) : ℤ)) :=
      Nat.cast_injective.comp (Nat.pow_left_injective two_ne_zero)
    have hsub := (isOverconvergentLaurentRadius_iff.mp hlim).comp hinj.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at hsub
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ‖c‖⁻¹ hr
    obtain ⟨m, hm_lt, hm_ge⟩ :=
      ((hsub.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop M)).exists
    have hcm : 1 ≤ ‖c‖ * r ^ m := by
      rw [← inv_mul_le_iff₀ hc0, mul_one]; exact hM.le.trans (pow_le_pow_right₀ hr.le hm_ge)
    have hge : 1 ≤ ‖a ((m ^ 2 : ℕ) : ℤ)‖ * r ^ (((m ^ 2 : ℕ) : ℤ)).natAbs := by
      simp only [a, Int.natAbs_natCast, Nat.sqrt_eq', norm_pow]
      rw [sq, pow_mul, ← mul_pow]; exact one_le_pow₀ hcm
    exact hge.not_gt hm_lt

/-- Over a complete nontrivially normed ultrametric field `K`, `toTwoSidedRestricted` is strictly
non-surjective. -/
theorem not_surjective_toTwoSidedRestricted [CompleteSpace K] :
    ¬ Function.Surjective (toTwoSidedRestricted (R := K)) := fun hsurj ↦ by
  obtain ⟨a, ha_mem, ha_not⟩ := exists_mem_twoSidedRestricted_not_isOverconvergent (K := K)
  obtain ⟨f, hf⟩ := hsurj ⟨a, ha_mem⟩
  exact ha_not ((funext fun n ↦ congr_fun (congrArg Subtype.val hf) n : f.coeff = a) ▸
    f.isOverconvergent)

end StrictTwoSided

section UnitCircleEval

private theorem norm_zpow_units_le_one {A : Type*} [NormedRing A] [NormOneClass A]
    {u : Aˣ} (hu : ‖(u : A)‖ ≤ 1) (hu_inv : ‖((u⁻¹ : Aˣ) : A)‖ ≤ 1) (n : ℤ) :
    ‖((u ^ n : Aˣ) : A)‖ ≤ 1 := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    exact (norm_pow_le (u : A) k).trans (pow_le_one₀ (norm_nonneg _) hu)
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    exact (norm_pow_le ((u⁻¹ : Aˣ) : A) (k + 1)).trans (pow_le_one₀ (norm_nonneg _) hu_inv)

private theorem summable_norm_unitCircleEval_term {R A : Type*} [SeminormedRing R]
    [NormedRing A] [NormOneClass A] (ι : R →+* A) (hι : ∀ r, ‖ι r‖ ≤ ‖r‖)
    {u : Aˣ} (hu : ‖(u : A)‖ ≤ 1) (hu_inv : ‖((u⁻¹ : Aˣ) : A)‖ ≤ 1) (f : OverconvergentLaurent R) :
    Summable (fun n : ℤ ↦ ‖ι (f.coeff n) * ((u ^ n : Aˣ) : A)‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ (norm_mul_le _ _).trans <|
      (mul_le_of_le_one_right (norm_nonneg _) (norm_zpow_units_le_one hu hu_inv n)).trans
        (hι (f.coeff n)))
    f.isOverconvergent.summable_norm

variable {R A : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [NormOneClass A]

/-- **Bilateral unit-circle evaluation** `ev_u : R⟨T^{±1}⟩† →+* A` along `ι : R →+* A`
(`‖ι r‖ ≤ ‖r‖`) at `u ∈ Aˣ` with `‖u‖ ≤ 1` and `‖u⁻¹‖ ≤ 1`. -/
noncomputable def unitCircleEval (ι : R →+* A) (hι : ∀ r, ‖ι r‖ ≤ ‖r‖)
    (u : Aˣ) (hu : ‖(u : A)‖ ≤ 1) (hu_inv : ‖((u⁻¹ : Aˣ) : A)‖ ≤ 1) :
    OverconvergentLaurent R →+* A where
  toFun f := ∑' n : ℤ, ι (f.coeff n) * ((u ^ n : Aˣ) : A)
  map_zero' := by simp
  map_one' := by
    rw [tsum_eq_single 0]; · simp
    intro n hn; simp [Pi.single_eq_of_ne hn]
  map_add' f g := by
    have hf := (summable_norm_unitCircleEval_term ι hι hu hu_inv f).of_norm
    have hg := (summable_norm_unitCircleEval_term ι hι hu hu_inv g).of_norm
    simpa only [coeff_add, map_add, right_distrib] using hf.tsum_add hg
  map_mul' f g := by
    have hF := summable_norm_unitCircleEval_term ι hι hu hu_inv f
    have hG := summable_norm_unitCircleEval_term ι hι hu hu_inv g
    refine Eq.trans (tsum_congr fun m ↦ ?_) (DiscreteConvolution.hasSum_tsum_mul_sub hF hG).tsum_eq
    have hfg := f.isOverconvergent.summable_mul_sub g.isOverconvergent m
    have hιc : Continuous ι := (AddMonoidHomClass.lipschitz_of_bound ι 1 fun r ↦ by
      simpa only [one_mul] using hι r).continuous
    let addHom : R →+ A :=
      { toFun := fun r ↦ ι r * ((u ^ m : Aˣ) : A), map_zero' := by simp,
        map_add' := fun x y ↦ by rw [map_add, add_mul] }
    have hhas : HasSum (fun n : ℤ ↦ ι (f.coeff n * g.coeff (m - n)) * ((u ^ m : Aˣ) : A))
        (ι ((f * g).coeff m) * ((u ^ m : Aˣ) : A)) := by
      rw [coeff_mul]; exact hfg.hasSum.map addHom (hιc.mul continuous_const)
    rw [← hhas.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hum : ((u ^ m : Aˣ) : A) = ((u ^ n : Aˣ) : A) * ((u ^ (m - n) : Aˣ) : A) := by
      rw [← Units.val_mul, ← zpow_add, add_sub_cancel]
    rw [map_mul, hum]; ring

/-- Explicit series formula for `OverconvergentLaurent.unitCircleEval`. -/
theorem unitCircleEval_def (ι : R →+* A) (hι : ∀ r, ‖ι r‖ ≤ ‖r‖)
    (u : Aˣ) (hu : ‖(u : A)‖ ≤ 1) (hu_inv : ‖((u⁻¹ : Aˣ) : A)‖ ≤ 1) (f : OverconvergentLaurent R) :
    unitCircleEval ι hι u hu hu_inv f = ∑' n : ℤ, ι (f.coeff n) * ((u ^ n : Aˣ) : A) := (rfl)

/-- `unitCircleEval` contracts the unit-circle Gauss norm: `‖ev_u(f)‖ ≤ ‖f‖`. -/
theorem norm_unitCircleEval_le (ι : R →+* A) (hι : ∀ r, ‖ι r‖ ≤ ‖r‖)
    (u : Aˣ) (hu : ‖(u : A)‖ ≤ 1) (hu_inv : ‖((u⁻¹ : Aˣ) : A)‖ ≤ 1) (f : OverconvergentLaurent R) :
    ‖unitCircleEval ι hι u hu hu_inv f‖ ≤ ‖f‖ := by
  rw [unitCircleEval_def]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg f) fun n ↦
    (norm_mul_le _ _).trans <|
      (mul_le_of_le_one_right (norm_nonneg _) (norm_zpow_units_le_one hu hu_inv n)).trans <|
        (hι (f.coeff n)).trans (norm_coeff_le_norm f n)

/-- `unitCircleEval` evaluates `monomial k c` to `ι c * u ^ k`. -/
@[simp, grind =] theorem unitCircleEval_monomial (ι : R →+* A) (hι : ∀ r, ‖ι r‖ ≤ ‖r‖)
    (u : Aˣ) (hu : ‖(u : A)‖ ≤ 1) (hu_inv : ‖((u⁻¹ : Aˣ) : A)‖ ≤ 1) (k : ℤ) (c : R) :
    unitCircleEval ι hι u hu hu_inv (monomial k c) = ι c * ((u ^ k : Aˣ) : A) := by
  rw [unitCircleEval_def, tsum_eq_single k]; · simp
  intro n hn; simp [Pi.single_eq_of_ne hn]

/-- `unitCircleEval` evaluates constant series `C c` to `ι c`. -/
@[simp, grind =] theorem unitCircleEval_C (ι : R →+* A) (hι : ∀ r, ‖ι r‖ ≤ ‖r‖)
    (u : Aˣ) (hu : ‖(u : A)‖ ≤ 1) (hu_inv : ‖((u⁻¹ : Aˣ) : A)‖ ≤ 1) (c : R) :
    unitCircleEval ι hι u hu hu_inv (C c) = ι c := by
  rw [C_def, unitCircleEval_monomial, zpow_zero, Units.val_one, mul_one]

/-- `unitCircleEval` evaluates `varT R` to `u`. -/
@[simp, grind =] theorem unitCircleEval_varT (ι : R →+* A) (hι : ∀ r, ‖ι r‖ ≤ ‖r‖)
    (u : Aˣ) (hu : ‖(u : A)‖ ≤ 1) (hu_inv : ‖((u⁻¹ : Aˣ) : A)‖ ≤ 1) :
    unitCircleEval ι hι u hu hu_inv (varT R) = (u : A) := by
  rw [varT_def, unitCircleEval_monomial, map_one, zpow_one, one_mul]

/-- `unitCircleEval` evaluates `varTInv R` to `u⁻¹`. -/
@[simp, grind =] theorem unitCircleEval_varTInv (ι : R →+* A) (hι : ∀ r, ‖ι r‖ ≤ ‖r‖)
    (u : Aˣ) (hu : ‖(u : A)‖ ≤ 1) (hu_inv : ‖((u⁻¹ : Aˣ) : A)‖ ≤ 1) :
    unitCircleEval ι hι u hu hu_inv (varTInv R) = ((u⁻¹ : Aˣ) : A) := by
  rw [varTInv_def, unitCircleEval_monomial, map_one, zpow_neg_one, one_mul]

/-- Compatibility of `unitCircleEval` with `involutionAlgEquiv`: `ev_u(f(T⁻¹)) = ev_{u⁻¹}(f)`. -/
@[simp, grind =] theorem unitCircleEval_involutionAlgEquiv (ι : R →+* A) (hι : ∀ r, ‖ι r‖ ≤ ‖r‖)
    (u : Aˣ) (hu : ‖(u : A)‖ ≤ 1) (hu_inv : ‖((u⁻¹ : Aˣ) : A)‖ ≤ 1) (f : OverconvergentLaurent R) :
    unitCircleEval ι hι u hu hu_inv (involutionAlgEquiv R f) =
      unitCircleEval ι hι u⁻¹ hu_inv (by simpa using hu) f := by
  rw [unitCircleEval_def, unitCircleEval_def, ← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun n ↦ by
    simp only [Equiv.neg_apply, coeff_involutionAlgEquiv, neg_neg, inv_zpow', zpow_neg]
end UnitCircleEval
end AlgebraicGeometry.OverconvergentLaurent

/-! ### 2. Univariate Monsky–Washnitzer bridge and open-disc rescaling -/

namespace TauCeti.Dagger
section UnivariateBridge
open _root_.MvPowerSeries
private theorem eq_single_zero_of_fin1 (d : Fin 1 →₀ ℕ) : d = Finsupp.single 0 (d 0) :=
  Finsupp.ext fun i ↦ by fin_cases i; simp

private theorem degree_fin1 (d : Fin 1 →₀ ℕ) : d.degree = d 0 := by
  conv_lhs => rw [eq_single_zero_of_fin1 d]
  exact Finsupp.degree_single 0 (d 0)

private noncomputable def univariateRescaleFun {R : Type*} [NormedCommRing R] (c : R)
    (g : MvPowerSeries (Fin 1) R) (hg : IsOverconvergentLaurent (fun n : ℤ ↦
      if 0 ≤ n then coeff (Finsupp.single 0 n.natAbs) g * c ^ n.natAbs else 0)) :
    OverconvergentLaurent R :=
  ⟨fun n : ℤ ↦ if 0 ≤ n then coeff (Finsupp.single 0 n.natAbs) g * c ^ n.natAbs else 0, hg⟩

private theorem coeff_univariateRescaleFun {R : Type*} [NormedCommRing R] (c : R)
    (g : MvPowerSeries (Fin 1) R) (hg : IsOverconvergentLaurent (fun n : ℤ ↦
      if 0 ≤ n then coeff (Finsupp.single 0 n.natAbs) g * c ^ n.natAbs else 0)) (n : ℤ) :
    (univariateRescaleFun c g hg).coeff n =
      if 0 ≤ n then coeff (Finsupp.single 0 n.natAbs) g * c ^ n.natAbs else 0 := rfl

private theorem isOverconvergent_of_washnitzerFin1 {R : Type*} [NormedCommRing R]
    [IsUltrametricDist R] (f : washnitzerAlgebra (Fin 1) R) :
    IsOverconvergentLaurent (fun n : ℤ ↦
      if 0 ≤ n then coeff (Finsupp.single 0 n.natAbs) (f : MvPowerSeries (Fin 1) R) * 1 ^ n.natAbs
      else 0) := by
  obtain ⟨ρ, hρ, hf⟩ := mem_washnitzerAlgebra.mp f.2
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ.le
  have hlim : Tendsto (fun k : ℕ ↦
      ‖coeff (Finsupp.single 0 k) (f : MvPowerSeries (Fin 1) R)‖ * ρ ^ k) cofinite (𝓝 0) :=
    ((isRestricted_const_iff.mp hf).comp (Finsupp.single_injective 0).tendsto_cofinite).congr
      fun k ↦ by simp [Finsupp.degree_single]
  refine ⟨ρ, hρ, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hfin := eventually_cofinite.mp (hlim.eventually (gt_mem_nhds hε))
  rw [eventually_cofinite]
  refine (hfin.image (fun k : ℕ ↦ (k : ℤ))).subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, one_pow, mul_one, Real.dist_0_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ0 _)), not_lt] at hn
  split_ifs at hn with hn0
  · exact ⟨n.natAbs, not_lt.mpr hn, Int.natAbs_of_nonneg hn0⟩
  · rw [norm_zero, zero_mul] at hn; exact absurd hn hε.not_ge

private noncomputable def tateSubtypeAlgHom {S : Type*} [NormedCommRing S] [IsUltrametricDist S] :
    IsRestricted.subring (R := S) (fun _ : Fin 1 ↦ (1 : ℝ)) →ₐ[S] MvPowerSeries (Fin 1) S where
  toRingHom := (IsRestricted.subring (R := S) (fun _ : Fin 1 ↦ (1 : ℝ))).subtype
  commutes' r := MvPowerSeries.coe_algebraMap_isRestrictedSubring (c := fun _ : Fin 1 ↦ (1 : ℝ)) r

private theorem tateSubtypeAlgHom_apply {S : Type*} [NormedCommRing S] [IsUltrametricDist S]
    (g : IsRestricted.subring (R := S) (fun _ : Fin 1 ↦ (1 : ℝ))) :
    tateSubtypeAlgHom g = (g : MvPowerSeries (Fin 1) S) := rfl

private theorem isOverconvergent_openDiscRescale {S : Type*} [NormedCommRing S]
    [IsUltrametricDist S] {c : S} (hc : ‖c‖ < 1)
    (g : IsRestricted.subring (R := S) (fun _ : Fin 1 ↦ (1 : ℝ))) :
    IsOverconvergentLaurent (fun n : ℤ ↦
      if 0 ≤ n then coeff (Finsupp.single 0 n.natAbs) (tateSubtypeAlgHom g) * c ^ n.natAbs
      else 0) := by
  let r : ℝ := 2 / (1 + ‖c‖)
  have hc0 : 0 ≤ ‖c‖ := norm_nonneg c
  have hr1 : 1 < r := by dsimp [r]; rw [one_lt_div (by linarith)]; linarith
  have hr0 : 0 ≤ r := zero_le_one.trans hr1.le
  have hcr : ‖c‖ * r ≤ 1 := by dsimp [r]; rw [mul_div_assoc', div_le_one (by linarith)]; nlinarith
  have hlim_sub := (isRestricted_one_iff.mp g.2).comp (Finsupp.single_injective 0).tendsto_cofinite
  refine ⟨r, hr1, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hfin := eventually_cofinite.mp (hlim_sub.eventually (gt_mem_nhds hε))
  rw [eventually_cofinite]
  refine (hfin.image (fun k : ℕ ↦ (k : ℤ))).subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_0_eq_abs, tateSubtypeAlgHom_apply,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)), not_lt] at hn
  split_ifs at hn with hn0
  · refine ⟨n.natAbs, fun hlt ↦ hn.not_gt ?_, Int.natAbs_of_nonneg hn0⟩
    calc ‖coeff (Finsupp.single 0 n.natAbs) (g : MvPowerSeries (Fin 1) S) * c ^ n.natAbs‖ *
          r ^ n.natAbs
        ≤ ‖coeff (Finsupp.single 0 n.natAbs) (g : MvPowerSeries (Fin 1) S)‖ *
            (‖c‖ * r) ^ n.natAbs := by
          rw [mul_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (TauCeti.norm_mul_pow_le _ _ _) (pow_nonneg hr0 _)
      _ ≤ ‖coeff (Finsupp.single 0 n.natAbs) (g : MvPowerSeries (Fin 1) S)‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (mul_nonneg hc0 hr0) hcr) (norm_nonneg _)
      _ < ε := by simpa using hlt
  · rw [norm_zero, zero_mul] at hn; exact absurd hn hε.not_ge

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
private noncomputable def mkUnivariateLaurentAlgHom {S : Type*} [CommRing S] [Algebra R S]
    (val : S →ₐ[R] MvPowerSeries (Fin 1) R) (c : R)
    (hmem : ∀ g : S, IsOverconvergentLaurent (fun n : ℤ ↦
      if 0 ≤ n then coeff (Finsupp.single 0 n.natAbs) (val g) * c ^ n.natAbs else 0)) :
    S →ₐ[R] OverconvergentLaurent R where
  toFun g := univariateRescaleFun c (val g) (hmem g)
  map_one' := by
    ext n; rw [coeff_univariateRescaleFun, OverconvergentLaurent.coeff_one, map_one]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [Pi.single_eq_of_ne hn]; split_ifs
      · simp [coeff_one, show Finsupp.single (0 : Fin 1) n.natAbs ≠ 0 from fun h ↦ by
          have := congrArg (fun x ↦ x 0) h; simp at this; omega]
      · rfl
  map_mul' g₁ g₂ := by
    ext m; rw [coeff_univariateRescaleFun, OverconvergentLaurent.coeff_mul, map_mul]
    simp_rw [coeff_univariateRescaleFun]
    by_cases hm : 0 ≤ m
    · rw [ite_eq_left hm]
      let k := m.natAbs
      rw [MvPowerSeries.coeff_mul, Finset.sum_mul, tsum_eq_sum (s := Finset.Icc 0 (k : ℤ))]
      · refine Finset.sum_bij (fun p _ ↦ (p.1 0 : ℤ))
          (fun p hp ↦ by
            have had := congrArg (fun x ↦ x 0) (Finset.mem_antidiagonal.mp hp)
            simp at had; exact Finset.mem_Icc.mpr ⟨Nat.cast_nonneg _, by omega⟩)
          (fun p₁ hp₁ p₂ hp₂ h12 ↦ by
            have a1 := congrArg (fun x ↦ x 0) (Finset.mem_antidiagonal.mp hp₁)
            have a2 := congrArg (fun x ↦ x 0) (Finset.mem_antidiagonal.mp hp₂)
            have h0 : p₁.1 0 = p₂.1 0 := Int.ofNat.inj h12
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at a1 a2
            have h1 : p₁.2 0 = p₂.2 0 := by omega
            exact Prod.ext (Finsupp.ext fun i ↦ by fin_cases i; exact h0)
              (Finsupp.ext fun i ↦ by fin_cases i; exact h1))
          (fun n hn ↦ by
            obtain ⟨hn0, hnk⟩ := Finset.mem_Icc.mp hn
            exact ⟨(Finsupp.single 0 n.natAbs, Finsupp.single 0 (k - n.natAbs)),
              Finset.mem_antidiagonal.mpr (Finsupp.ext fun i ↦ by fin_cases i; simp; omega),
              by simp; omega⟩)
          (fun p hp ↦ by
            have had0 := congrArg (fun x ↦ x 0) (Finset.mem_antidiagonal.mp hp)
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at had0
            have hn0 : (0 : ℤ) ≤ (p.1 0 : ℤ) := Nat.cast_nonneg _
            have hmn0 : (0 : ℤ) ≤ m - (p.1 0 : ℤ) := by omega
            simp only [hn0, hmn0, ↓reduceIte, Int.natAbs_natCast]
            rw [(by omega : (m - (p.1 0 : ℤ)).natAbs = p.2 0),
              ← eq_single_zero_of_fin1 p.1, ← eq_single_zero_of_fin1 p.2, ← had0, pow_add]; ring)
      · intro n hn
        rcases not_and_or.mp (Finset.mem_Icc.not.mp hn) with hn1 | hn2
        · rw [ite_eq_right hn1, zero_mul]
        · rw [ite_eq_right (by omega : ¬ (0 ≤ m - n)), mul_zero]
    · rw [ite_eq_right hm]
      exact ((tsum_congr fun n ↦ by
        by_cases hn : 0 ≤ n
        · rw [ite_eq_right (by omega : ¬ (0 ≤ m - n)), mul_zero]
        · rw [ite_eq_right hn, zero_mul]).trans tsum_zero).symm
  map_zero' := by ext n; rw [coeff_univariateRescaleFun, map_zero]; simp
  map_add' g₁ g₂ := by
    ext n; rw [coeff_univariateRescaleFun, OverconvergentLaurent.coeff_add,
      coeff_univariateRescaleFun, coeff_univariateRescaleFun, map_add, map_add]; split_ifs <;> ring
  commutes' r := by
    ext n; rw [coeff_univariateRescaleFun, OverconvergentLaurent.algebraMap_eq_C,
      OverconvergentLaurent.coeff_C, val.commutes, MvPowerSeries.algebraMap_apply]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [Pi.single_eq_of_ne hn]; split_ifs
      · rw [MvPowerSeries.coeff_C_of_ne_zero (fun h ↦ by
          have := congrArg (fun x ↦ x 0) h; simp at this; omega), zero_mul]
      · rfl

/-- **Monsky–Washnitzer extension** `j† : W_1(R) →ₐ[R] R⟨T^{±1}⟩†`. -/
noncomputable def washnitzerToOverconvergentLaurent :
    washnitzerAlgebra (Fin 1) R →ₐ[R] OverconvergentLaurent R :=
  mkUnivariateLaurentAlgHom (washnitzerAlgebra (Fin 1) R).val 1 isOverconvergent_of_washnitzerFin1

/-- Coefficient formula for `washnitzerToOverconvergentLaurent`. -/
@[simp, grind =]
theorem coeff_washnitzerToOverconvergentLaurent (f : washnitzerAlgebra (Fin 1) R) (n : ℤ) :
    (washnitzerToOverconvergentLaurent f).coeff n =
      if 0 ≤ n then coeff (Finsupp.single 0 n.natAbs) (f : MvPowerSeries (Fin 1) R) else 0 := by
  change (if 0 ≤ n then coeff (Finsupp.single 0 n.natAbs) (f : MvPowerSeries (Fin 1) R) *
    (1 : R) ^ n.natAbs else 0) = _; simp

/-- `washnitzerToOverconvergentLaurent` sends the coordinate `X 0` to `varT R`. -/
@[simp, grind =] theorem washnitzerToOverconvergentLaurent_X :
    washnitzerToOverconvergentLaurent (washnitzerAlgebra.X (Fin 1) R 0) =
      OverconvergentLaurent.varT R := by
  ext n; rw [coeff_washnitzerToOverconvergentLaurent, OverconvergentLaurent.coeff_varT,
    washnitzerAlgebra.coe_X]
  by_cases hn : n = 1
  · subst hn; simp
  · rw [Pi.single_eq_of_ne hn]; split_ifs
    · simp [coeff_X, show Finsupp.single (0 : Fin 1) n.natAbs ≠ Finsupp.single 0 1 from fun h ↦ by
        have := congrArg (fun x ↦ x 0) h; simp at this; omega]
    · rfl

/-- `washnitzerToOverconvergentLaurent` preserves the Gauss norm isometrically. -/
@[simp, grind =] theorem norm_washnitzerToOverconvergentLaurent (f : washnitzerAlgebra (Fin 1) R) :
    ‖washnitzerToOverconvergentLaurent f‖ = ‖f‖ := by
  refine le_antisymm
    ((OverconvergentLaurent.norm_le_iff (norm_nonneg f)).mpr fun n ↦ ?_)
    (washnitzerAlgebra.norm_le_iff.mpr fun d ↦ ?_)
  · rw [coeff_washnitzerToOverconvergentLaurent]; split_ifs
    · exact washnitzerAlgebra.norm_coeff_le f _
    · rw [norm_zero]; exact norm_nonneg f
  · have hcoeff : coeff d (f : MvPowerSeries (Fin 1) R) =
        (washnitzerToOverconvergentLaurent f).coeff (d 0 : ℤ) := by
      rw [coeff_washnitzerToOverconvergentLaurent, ite_eq_left (Nat.cast_nonneg _),
        Int.natAbs_natCast, ← eq_single_zero_of_fin1 d]
    rw [hcoeff]; exact OverconvergentLaurent.norm_coeff_le_norm _ _

/-- `washnitzerToOverconvergentLaurent` is an isometry for the Gauss norms. -/
theorem isometry_washnitzerToOverconvergentLaurent :
    Isometry (washnitzerToOverconvergentLaurent (R := R)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_washnitzerToOverconvergentLaurent

/-- `washnitzerToOverconvergentLaurent` is injective. -/
theorem washnitzerToOverconvergentLaurent_injective :
    Function.Injective (washnitzerToOverconvergentLaurent (R := R)) :=
  isometry_washnitzerToOverconvergentLaurent.injective

private noncomputable def nonnegToSeries (g : OverconvergentLaurent.nonnegSubalgebra R) :
    MvPowerSeries (Fin 1) R := fun d ↦ g.1.coeff (d 0 : ℤ)

private theorem coeff_nonnegToSeries (g : OverconvergentLaurent.nonnegSubalgebra R)
    (d : Fin 1 →₀ ℕ) : coeff d (nonnegToSeries g) = g.1.coeff (d 0 : ℤ) := rfl

private theorem nonnegToSeries_mem (g : OverconvergentLaurent.nonnegSubalgebra R) :
    nonnegToSeries g ∈ washnitzerAlgebra (Fin 1) R := by
  obtain ⟨r, hr, hg⟩ := g.1.isOverconvergent
  refine mem_washnitzerAlgebra.mpr ⟨r, hr, isRestricted_const_iff.mpr ?_⟩
  have hinj : Function.Injective (fun d : Fin 1 →₀ ℕ ↦ (d 0 : ℤ)) := fun d₁ d₂ h ↦
    Finsupp.ext fun i ↦ by fin_cases i; exact Int.ofNat.inj h
  refine ((isOverconvergentLaurentRadius_iff.mp hg).comp hinj.tendsto_cofinite).congr fun d ↦ ?_
  change ‖g.1.coeff (d 0 : ℤ)‖ * r ^ (d 0 : ℤ).natAbs =
    ‖coeff d (nonnegToSeries g)‖ * r ^ d.degree
  rw [coeff_nonnegToSeries, Int.natAbs_natCast, ← degree_fin1 d]

variable (R) in
/-- **Isometric Monsky–Washnitzer non-negative bridge**: `W_1(R) ≃ₐ[R] nonnegSubalgebra R`. -/
noncomputable def washnitzerToNonnegAlgEquiv :
    washnitzerAlgebra (Fin 1) R ≃ₐ[R] OverconvergentLaurent.nonnegSubalgebra R :=
  AlgEquiv.ofBijective
    (washnitzerToOverconvergentLaurent.codRestrict (OverconvergentLaurent.nonnegSubalgebra R)
      fun f ↦ OverconvergentLaurent.mem_nonnegSubalgebra_iff.mpr fun n hn ↦ by
        rw [coeff_washnitzerToOverconvergentLaurent, ite_eq_right (not_le.mpr hn)])
    ⟨fun _ _ h ↦ washnitzerToOverconvergentLaurent_injective (congrArg Subtype.val h),
      fun g ↦ ⟨⟨nonnegToSeries g, nonnegToSeries_mem g⟩, Subtype.ext <|
        OverconvergentLaurent.ext fun n ↦ by
          change (washnitzerToOverconvergentLaurent
            ⟨nonnegToSeries g, nonnegToSeries_mem g⟩).coeff n = g.1.coeff n
          rw [coeff_washnitzerToOverconvergentLaurent]; split_ifs with hn
          · change coeff (Finsupp.single 0 n.natAbs) (nonnegToSeries g) = g.1.coeff n
            rw [coeff_nonnegToSeries, Finsupp.single_eq_same, Int.natAbs_of_nonneg hn]
          · exact (OverconvergentLaurent.mem_nonnegSubalgebra_iff.mp g.2 n (not_le.mp hn)).symm⟩⟩

/-- Underlying `OverconvergentLaurent R` value of `washnitzerToNonnegAlgEquiv`. -/
@[simp, grind =] theorem coe_washnitzerToNonnegAlgEquiv (f : washnitzerAlgebra (Fin 1) R) :
    ((washnitzerToNonnegAlgEquiv R f : OverconvergentLaurent.nonnegSubalgebra R) :
      OverconvergentLaurent R) = washnitzerToOverconvergentLaurent f := (rfl)

/-- Coefficient formula for `(washnitzerToNonnegAlgEquiv R).symm`. -/
@[simp, grind =] theorem coeff_coe_washnitzerToNonnegAlgEquiv_symm
    (g : OverconvergentLaurent.nonnegSubalgebra R) (d : Fin 1 →₀ ℕ) :
    coeff d ((washnitzerToNonnegAlgEquiv R).symm g : MvPowerSeries (Fin 1) R) =
      g.1.coeff (d 0 : ℤ) := by
  have hc := congrArg (fun x : OverconvergentLaurent.nonnegSubalgebra R ↦
    (x : OverconvergentLaurent R).coeff (d 0 : ℤ))
    ((washnitzerToNonnegAlgEquiv R).apply_symm_apply g)
  rwa [coe_washnitzerToNonnegAlgEquiv, coeff_washnitzerToOverconvergentLaurent,
    ite_eq_left (Nat.cast_nonneg _), Int.natAbs_natCast, ← eq_single_zero_of_fin1 d] at hc

section IntegralRestriction
variable [NormOneClass R]
variable (R) in
/-- Integral restriction `R°⟨X⟩† →+* R°⟨T^{±1}⟩†` into `IntegralOverconvergentLaurent R`. -/
noncomputable def intWashnitzerToIntegralOverconvergentLaurent :
    intWashnitzerAlgebra (Fin 1) R →+* IntegralOverconvergentLaurent R :=
  (washnitzerToOverconvergentLaurent.toRingHom.comp
    (intWashnitzerAlgebra.toWashnitzerAlgebra (Fin 1) R)).codRestrict
    (Subring.unitClosedBall (OverconvergentLaurent R)) fun f ↦ by
      rw [Subring.mem_unitClosedBall]
      change ‖washnitzerToOverconvergentLaurent
        (intWashnitzerAlgebra.toWashnitzerAlgebra (Fin 1) R f)‖ ≤ 1
      rw [norm_washnitzerToOverconvergentLaurent]
      exact intWashnitzerAlgebra.norm_toWashnitzerAlgebra_le_one f

/-- Underlying `OverconvergentLaurent R` value of
`intWashnitzerToIntegralOverconvergentLaurent`. -/
@[simp, grind =] theorem coe_intWashnitzerToIntegralOverconvergentLaurent
    (f : intWashnitzerAlgebra (Fin 1) R) :
    ((intWashnitzerToIntegralOverconvergentLaurent R f : IntegralOverconvergentLaurent R) :
      OverconvergentLaurent R) =
      washnitzerToOverconvergentLaurent (intWashnitzerAlgebra.toWashnitzerAlgebra (Fin 1) R f) :=
  (rfl)

/-- `intWashnitzerToIntegralOverconvergentLaurent R` is injective. -/
theorem intWashnitzerToIntegralOverconvergentLaurent_injective :
    Function.Injective (intWashnitzerToIntegralOverconvergentLaurent R) := fun _ _ h ↦
  intWashnitzerAlgebra.toWashnitzerAlgebra_injective <|
    washnitzerToOverconvergentLaurent_injective (congrArg Subtype.val h)
end IntegralRestriction

/-- **Open-disc rescaling** `ρ_c : T_1(R) →ₐ[R] R⟨T^{±1}⟩†` for `c ∈ R` with `‖c‖ < 1`. -/
noncomputable def openDiscRescale {c : R} (hc : ‖c‖ < 1) :
    IsRestricted.subring (R := R) (fun _ : Fin 1 ↦ (1 : ℝ)) →ₐ[R] OverconvergentLaurent R :=
  mkUnivariateLaurentAlgHom tateSubtypeAlgHom c (isOverconvergent_openDiscRescale hc)

/-- Coefficient formula for `openDiscRescale`. -/
@[simp, grind =] theorem coeff_openDiscRescale {c : R} (hc : ‖c‖ < 1)
    (g : IsRestricted.subring (R := R) (fun _ : Fin 1 ↦ (1 : ℝ))) (n : ℤ) :
    (openDiscRescale hc g).coeff n =
      if 0 ≤ n then coeff (Finsupp.single 0 n.natAbs) (g : MvPowerSeries (Fin 1) R) * c ^ n.natAbs
      else 0 := by
  change (univariateRescaleFun c (tateSubtypeAlgHom g)
    (isOverconvergent_openDiscRescale hc g)).coeff n = _
  rw [coeff_univariateRescaleFun, tateSubtypeAlgHom_apply]

/-- `openDiscRescale hc` sends the coordinate `X 0` to `C c * varT R`. -/
@[simp, grind =] theorem openDiscRescale_X {c : R} (hc : ‖c‖ < 1) :
    openDiscRescale hc ⟨MvPowerSeries.X 0, isRestricted_X _ 0⟩ =
      OverconvergentLaurent.C c * OverconvergentLaurent.varT R := by
  ext n; rw [coeff_openDiscRescale, OverconvergentLaurent.varT_def,
    ← OverconvergentLaurent.monomial_eq_C_mul_monomial_one, OverconvergentLaurent.coeff_monomial]
  by_cases hn : n = 1
  · subst hn; simp
  · rw [Pi.single_eq_of_ne hn]; split_ifs
    · simp [coeff_X, show Finsupp.single (0 : Fin 1) n.natAbs ≠ Finsupp.single 0 1 from fun h ↦ by
        have := congrArg (fun x ↦ x 0) h; simp at this; omega]
    · rfl

/-- `openDiscRescale hc` contracts the Gauss norm. -/
theorem norm_openDiscRescale_le {c : R} (hc : ‖c‖ < 1)
    (g : IsRestricted.subring (R := R) (fun _ : Fin 1 ↦ (1 : ℝ))) :
    ‖openDiscRescale hc g‖ ≤ ‖g‖ :=
  (OverconvergentLaurent.norm_le_iff (norm_nonneg g)).mpr fun n ↦ by
    rw [coeff_openDiscRescale]; split_ifs
    · exact (TauCeti.norm_mul_pow_le _ c n.natAbs).trans <|
        (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg c) hc.le)).trans <| by
        simpa [Finsupp.prod_pow_eq_pow_degree] using
          MvPowerSeries.norm_coeff_mul_prod_le g (Finsupp.single 0 n.natAbs)
    · rw [norm_zero]; exact norm_nonneg g

/-- When `c ∈ R⁰` is a non-zero-divisor of `R`, `openDiscRescale hc` is injective. -/
theorem openDiscRescale_injective {c : R} (hc : ‖c‖ < 1) (hreg : c ∈ R⁰) :
    Function.Injective (openDiscRescale hc) := fun g₁ g₂ h ↦ Subtype.ext <| MvPowerSeries.ext
  fun d ↦ by
    rw [eq_single_zero_of_fin1 d]
    have hk := congrArg (fun f : OverconvergentLaurent R ↦ f.coeff (d 0 : ℤ)) h
    simp only [coeff_openDiscRescale, Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast] at hk
    exact sub_eq_zero.mp
      ((mem_nonZeroDivisors_iff.mp (pow_mem hreg (d 0))).2 _ (by rw [sub_mul, hk, sub_self]))
end UnivariateBridge
end TauCeti.Dagger
