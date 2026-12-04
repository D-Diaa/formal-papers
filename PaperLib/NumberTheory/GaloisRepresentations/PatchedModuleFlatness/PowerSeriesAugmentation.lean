module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Ideal
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.ZMod.LocalRing

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Diamond–Taylor–Wiles Power Series Envelopes, Augmentation Ideals, and Regular Sequences

Foundational formalization of the multivariable power series envelope
$S_\infty = \mathcal{O}[\![y_1, \dots, y_r]\!]$ (`MvPowerSeries (Fin r) O`) for the
Taylor–Wiles–Diamond patching method:
1. `augAlgHom`, `augIdeal`, `quotientAugIdealAlgEquiv`, `augIdeal_eq_span_X`,
   and `mem_pow_augIdeal_iff`.
2. `augIdeal_le_jacobson`, `X_mem_jacobson`, `maximalIdeal_eq_span_uniformizer_union_X`,
   `maximalIdealQuotientAlgEquiv`, and `residueFieldAlgEquiv`.
3. `isSMulRegular_X`, `killVar`, `killLastVar`, `ker_killLastVar`, `isRegular_X_list`, and
   `isRegular_uniformizer_cons_X`.
4. `inertiaLevelIdeal`, `evalNilpotentAlgHom`, `inertiaPowerSeriesEval`, and
   `quotientInertiaLevelIdealAlgEquiv`.
5. `polynomial_X_not_mem_jacobson` and concrete witnesses over `ℤ` and `ZMod 9`.

## References
- R. Taylor and A. Wiles (1995), *Ring-theoretic properties of certain Hecke algebras*,
  Ann. of Math. 141, 553–572 (§2–§3).
- F. Diamond (1997), *The Taylor-Wiles method for modules*, Invent. Math. 128, 379–391 (§2).
- H. Matsumura (1986), *Commutative Ring Theory*, Cambridge Univ. Press (§16).
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.PatchedModuleFlatness.PowerSeriesAugmentation

noncomputable section

open Finset Finsupp
open scoped Pointwise

/-! ### 1. Power Series Envelope, Augmentation Ideal, and Coordinate Generation -/

/-- Envelope `MvPowerSeries (Fin r) O` (`\label{def:psa-diamond-envelope}`). -/
abbrev DiamondEnvelope (O : Type*) (r : ℕ) : Type _ := MvPowerSeries (Fin r) O

/-- Augmentation `O`-algebra map extracting constant terms (`\label{def:psa-diamond-envelope}`). -/
def augAlgHom (O : Type*) [CommRing O] (r : ℕ) : MvPowerSeries (Fin r) O →ₐ[O] O :=
  { MvPowerSeries.constantCoeff with commutes' := MvPowerSeries.constantCoeff_C }

/-- `augAlgHom` agrees with `MvPowerSeries.constantCoeff` (`\label{def:psa-diamond-envelope}`). -/
theorem augAlgHom_apply {O : Type*} [CommRing O] {r : ℕ} (f : MvPowerSeries (Fin r) O) :
    augAlgHom O r f = MvPowerSeries.constantCoeff f := rfl

/-- `augAlgHom` fixes constants `MvPowerSeries.C c` (`\label{def:psa-diamond-envelope}`). -/
@[scoped simp] theorem augAlgHom_C (O : Type*) [CommRing O] (r : ℕ) (c : O) :
    augAlgHom O r (MvPowerSeries.C c) = c := MvPowerSeries.constantCoeff_C c

/-- `augAlgHom` sends `MvPowerSeries.X i` to `0` (`\label{def:psa-diamond-envelope}`). -/
@[scoped simp] theorem augAlgHom_X (O : Type*) [CommRing O] (r : ℕ) (i : Fin r) :
    augAlgHom O r (MvPowerSeries.X i) = 0 := MvPowerSeries.constantCoeff_X i

/-- Augmentation ideal $\ker(\mathrm{augAlgHom})$ (`\label{def:psa-diamond-envelope}`). -/
def augIdeal (O : Type*) [CommRing O] (r : ℕ) : Ideal (MvPowerSeries (Fin r) O) :=
  RingHom.ker (augAlgHom O r)

/-- `f ∈ augIdeal O r` iff `constantCoeff f = 0` (`\label{def:psa-diamond-envelope}`). -/
@[scoped simp]
theorem mem_augIdeal_iff {O : Type*} [CommRing O] {r : ℕ} {f : MvPowerSeries (Fin r) O} :
    f ∈ augIdeal O r ↔ MvPowerSeries.constantCoeff f = 0 := Iff.rfl

/-- Every `MvPowerSeries.X i` lies in `augIdeal O r` (`\label{def:psa-diamond-envelope}`). -/
theorem X_mem_augIdeal (O : Type*) [CommRing O] {r : ℕ} (i : Fin r) :
    (MvPowerSeries.X i : MvPowerSeries (Fin r) O) ∈ augIdeal O r := MvPowerSeries.constantCoeff_X i

/-- `MvPowerSeries.C c ∈ augIdeal O r` iff `c = 0` (`\label{def:psa-diamond-envelope}`). -/
theorem C_mem_augIdeal_iff {O : Type*} [CommRing O] {r : ℕ} {c : O} :
    (MvPowerSeries.C c : MvPowerSeries (Fin r) O) ∈ augIdeal O r ↔ c = 0 := by
  rw [mem_augIdeal_iff, MvPowerSeries.constantCoeff_C]

/-- `augAlgHom O r` is surjective (`\label{prop:psa-quotient-aug-equiv}`). -/
theorem augAlgHom_surjective (O : Type*) [CommRing O] (r : ℕ) :
    Function.Surjective (augAlgHom O r) := fun c ↦ ⟨MvPowerSeries.C c, augAlgHom_C O r c⟩

/-- `augAlgHom O r` splits `Algebra.ofId` (`\label{prop:psa-quotient-aug-equiv}`). -/
theorem augAlgHom_comp_algebraMap (O : Type*) [CommRing O] (r : ℕ) :
    (augAlgHom O r).comp (Algebra.ofId O (MvPowerSeries (Fin r) O)) = AlgHom.id O O :=
  AlgHom.ext fun c ↦ augAlgHom_C O r c

/-- Quotient isomorphism `(S_∞ ⧸ augIdeal O r) ≃ₐ[O] O` (`\label{prop:psa-quotient-aug-equiv}`). -/
def quotientAugIdealAlgEquiv (O : Type*) [CommRing O] (r : ℕ) :
    (MvPowerSeries (Fin r) O ⧸ augIdeal O r) ≃ₐ[O] O :=
  Ideal.quotientKerAlgEquivOfSurjective (augAlgHom_surjective O r)

/-- Evaluation of `quotientAugIdealAlgEquiv` on `mk f` (`\label{prop:psa-quotient-aug-equiv}`). -/
@[scoped simp] theorem quotientAugIdealAlgEquiv_mk (O : Type*) [CommRing O] (r : ℕ)
    (f : MvPowerSeries (Fin r) O) :
    quotientAugIdealAlgEquiv O r (Ideal.Quotient.mk (augIdeal O r) f) =
      MvPowerSeries.constantCoeff f := rfl

/-- Inverse of `quotientAugIdealAlgEquiv` embeds `c` (`\label{prop:psa-quotient-aug-equiv}`). -/
theorem quotientAugIdealAlgEquiv_symm_apply (O : Type*) [CommRing O] (r : ℕ) (c : O) :
    (quotientAugIdealAlgEquiv O r).symm c = Ideal.Quotient.mk (augIdeal O r) (MvPowerSeries.C c) :=
  (quotientAugIdealAlgEquiv O r).injective (by simp)

private def firstVarShift {O : Type*} [CommRing O] {r : ℕ}
    (f : MvPowerSeries (Fin r) O) (i : Fin r) : MvPowerSeries (Fin r) O :=
  fun n ↦ if ∀ j < i, n j = 0 then MvPowerSeries.coeff (n + Finsupp.single i 1) f else 0

private lemma coeff_firstVarShift {O : Type*} [CommRing O] {r : ℕ}
    (f : MvPowerSeries (Fin r) O) (i : Fin r) (n : Fin r →₀ ℕ) :
    MvPowerSeries.coeff n (firstVarShift f i) =
      if ∀ j < i, n j = 0 then MvPowerSeries.coeff (n + Finsupp.single i 1) f else 0 := rfl

private lemma coeff_X_mul_eq_ite {O : Type*} [CommRing O] {r : ℕ}
    (i : Fin r) (g : MvPowerSeries (Fin r) O) (m : Fin r →₀ ℕ) :
    MvPowerSeries.coeff m (MvPowerSeries.X i * g) =
      if Finsupp.single i 1 ≤ m then MvPowerSeries.coeff (m - Finsupp.single i 1) g else 0 := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  split_ifs with h
  · exact one_mul _
  · rfl

private lemma single_one_le_iff {r : ℕ} (i : Fin r) (m : Fin r →₀ ℕ) :
    Finsupp.single i 1 ≤ m ↔ m i ≠ 0 := by
  rw [Finsupp.le_def]
  refine ⟨fun h ↦ ?_, fun hmi j ↦ ?_⟩
  · have hi := h i
    rw [Finsupp.single_eq_same] at hi
    exact Nat.one_le_iff_ne_zero.mp hi
  · rw [Finsupp.single_apply]
    split_ifs with hij
    · subst hij
      exact Nat.one_le_iff_ne_zero.mpr hmi
    · exact Nat.zero_le _

private lemma eq_sum_X_mul_firstVarShift {O : Type*} [CommRing O] {r : ℕ}
    {f : MvPowerSeries (Fin r) O} (hf : MvPowerSeries.constantCoeff f = 0) :
    f = ∑ i : Fin r, MvPowerSeries.X i * firstVarShift f i := by
  ext m
  rw [map_sum]
  by_cases hm : m = 0
  · subst hm
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
    exact (Finset.sum_eq_zero fun i _ ↦ MvPowerSeries.coeff_zero_X_mul (firstVarShift f i) i).symm
  · have hex : ∃ j : Fin r, m j ≠ 0 := by
      by_contra h_all
      push Not at h_all
      exact hm (Finsupp.ext h_all)
    let S : Finset (Fin r) := Finset.univ.filter (fun j : Fin r ↦ m j ≠ 0)
    have hS : S.Nonempty := ⟨hex.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec⟩⟩
    let i₀ : Fin r := S.min' hS
    have hi₀_ne : m i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hi₀_min : ∀ j < i₀, m j = 0 := fun j hj ↦ by
      by_contra hmj
      exact not_le_of_gt hj (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmj⟩))
    symm
    rw [Finset.sum_eq_single i₀]
    · have hle : Finsupp.single i₀ 1 ≤ m := (single_one_le_iff i₀ m).mpr hi₀_ne
      have hsub_zero : ∀ j < i₀, (m - Finsupp.single i₀ (1 : ℕ)) j = 0 := fun j hj ↦ by
        rw [Finsupp.tsub_apply, hi₀_min j hj, Nat.zero_sub]
      rw [coeff_X_mul_eq_ite, ite_eq_left hle, coeff_firstVarShift, ite_eq_left hsub_zero,
        tsub_add_cancel_of_le hle]
    · intro i _ hi_ne
      rw [coeff_X_mul_eq_ite]
      rcases lt_or_gt_of_ne hi_ne with hi_lt | hi_gt
      · have hnot : ¬ Finsupp.single i 1 ≤ m := by
          rw [single_one_le_iff, not_not]
          exact hi₀_min i hi_lt
        rw [ite_eq_right hnot]
      · split_ifs with hle
        · rw [coeff_firstVarShift]
          have hnot_all : ¬ ∀ j < i, (m - Finsupp.single i (1 : ℕ)) j = 0 := fun hall ↦ by
            have h0 := hall i₀ hi_gt
            rw [Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_right (ne_of_gt hi_gt),
              Nat.sub_zero] at h0
            exact hi₀_ne h0
          rw [ite_eq_right hnot_all]
        · rfl
    · exact fun h ↦ absurd (Finset.mem_univ i₀) h

/-- Coordinate span lies in `augIdeal O r` (`\label{thm:psa-aug-ideal-span-x}`). -/
theorem span_range_X_le_augIdeal (O : Type*) [CommRing O] (r : ℕ) :
    Ideal.span (Set.range (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)) ≤ augIdeal O r := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact X_mem_augIdeal O i

/-- Unconditional coordinate generation of `augIdeal O r` (`\label{thm:psa-aug-ideal-span-x}`). -/
theorem augIdeal_eq_span_X (O : Type*) [CommRing O] (r : ℕ) :
    augIdeal O r = Ideal.span (Set.range (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)) := by
  refine le_antisymm ?_ (span_range_X_le_augIdeal O r)
  intro f hf
  rw [eq_sum_X_mul_firstVarShift (mem_augIdeal_iff.mp hf)]
  exact Ideal.sum_mem _ fun i _ ↦
    Ideal.mul_mem_right (firstVarShift f i) _ (Ideal.subset_span (Set.mem_range_self i))

/-- `Ideal.ofList (List.ofFn X) = augIdeal O r` (`\label{thm:psa-aug-ideal-span-x}`). -/
theorem ofList_X_eq_augIdeal (O : Type*) [CommRing O] (r : ℕ) :
    Ideal.ofList (List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)) =
      augIdeal O r := by
  rw [augIdeal_eq_span_X]
  exact congr_arg Ideal.span (Set.ext fun _ ↦ List.mem_ofFn)

/-- `augIdeal O r` is finitely generated (`\label{thm:psa-aug-ideal-span-x}`). -/
theorem augIdeal_fg (O : Type*) [CommRing O] (r : ℕ) : (augIdeal O r).FG := by
  classical
  rw [augIdeal_eq_span_X]
  refine ⟨Finset.univ.image (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]

private lemma degree_add_single_one {r : ℕ} (n : Fin r →₀ ℕ) (i : Fin r) :
    (n + Finsupp.single i 1).degree = n.degree + 1 := by
  rw [map_add, Finsupp.degree_single]

/-- Exact multi-index filtration of powers of `augIdeal O r`: `f ∈ augIdeal O r ^ K` iff all
coefficients of total degree `< K` vanish (`\label{thm:psa-aug-ideal-span-x}`). -/
theorem mem_pow_augIdeal_iff {O : Type*} [CommRing O] {r : ℕ}
    {f : MvPowerSeries (Fin r) O} {K : ℕ} :
    f ∈ augIdeal O r ^ K ↔
      ∀ m : Fin r →₀ ℕ, m.degree < K → MvPowerSeries.coeff m f = 0 := by
  induction K generalizing f with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact ⟨fun _ _ hm ↦ absurd hm (Nat.not_lt_zero _), fun _ ↦ Submodule.mem_top⟩
  | succ K ih =>
    refine ⟨fun hf ↦ ?_, fun hcoeff ↦ ?_⟩
    · rw [pow_succ'] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb m hm ↦ ?_) (fun x y hx hy m hm ↦ ?_)
      · rw [augIdeal_eq_span_X] at ha
        refine Submodule.span_induction
          (p := fun a _ ↦ ∀ m : Fin r →₀ ℕ, m.degree < K + 1 → MvPowerSeries.coeff m (a * b) = 0)
          ?_ (fun d _ ↦ by rw [zero_mul, map_zero])
          (fun x y _ _ hx hy d hd ↦ by rw [add_mul, map_add, hx d hd, hy d hd, add_zero])
          ?_ ha m hm
        · rintro _ ⟨i, rfl⟩ d hd
          rw [coeff_X_mul_eq_ite]
          split_ifs with hle
          · refine (ih.mp hb) (d - Finsupp.single i 1) ?_
            have hdeg := degree_add_single_one (d - Finsupp.single i 1) i
            rw [tsub_add_cancel_of_le hle] at hdeg
            omega
          · rfl
        · intro c x _ hx d hd
          rw [smul_mul_assoc, smul_eq_mul, MvPowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun uv huv ↦ ?_
          rw [Finset.mem_antidiagonal] at huv
          have hdeg_le : uv.2.degree ≤ d.degree := by
            rw [← huv, map_add]
            exact Nat.le_add_left _ _
          rw [hx uv.2 (lt_of_le_of_lt hdeg_le hd), mul_zero]
      · rw [map_add, hx m hm, hy m hm, add_zero]
    · have hf0 : MvPowerSeries.constantCoeff f = 0 := by
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact hcoeff 0 (Nat.zero_lt_succ K)
      rw [eq_sum_X_mul_firstVarShift hf0, pow_succ']
      refine Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_mul (X_mem_augIdeal O i) (ih.mpr fun n hn ↦ ?_)
      rw [coeff_firstVarShift]
      split_ifs with hmin
      · refine hcoeff (n + Finsupp.single i 1) ?_
        rw [degree_add_single_one]
        exact Nat.add_lt_add_right hn 1
      · rfl

/-! ### 2. Jacobson Radical Inclusion, Local Ring Maximal Ideal, and Residue Field -/

/-- For `φ ∈ augIdeal O r`, `1 + ψ * φ` is a unit (`\label{thm:psa-jacobson-inclusion}`). -/
theorem isUnit_one_add_mul_of_mem_augIdeal {O : Type*} [CommRing O] {r : ℕ}
    {φ : MvPowerSeries (Fin r) O} (hφ : φ ∈ augIdeal O r) (ψ : MvPowerSeries (Fin r) O) :
    IsUnit (1 + ψ * φ) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_one, map_mul,
    mem_augIdeal_iff.mp hφ, mul_zero, add_zero]
  exact isUnit_one

/-- For `φ ∈ augIdeal O r`, `1 - φ * ψ` is a unit (`\label{thm:psa-jacobson-inclusion}`). -/
theorem isUnit_one_sub_mul_of_mem_augIdeal {O : Type*} [CommRing O] {r : ℕ}
    {φ : MvPowerSeries (Fin r) O} (hφ : φ ∈ augIdeal O r) (ψ : MvPowerSeries (Fin r) O) :
    IsUnit (1 - φ * ψ) := by
  rw [sub_eq_add_neg, ← neg_mul, mul_comm (-φ) ψ]
  exact isUnit_one_add_mul_of_mem_augIdeal ((augIdeal O r).neg_mem hφ) ψ

/-- `augIdeal O r ≤ Ring.jacobson` (`\label{thm:psa-jacobson-inclusion}`). -/
theorem augIdeal_le_jacobson (O : Type*) [CommRing O] (r : ℕ) :
    augIdeal O r ≤ Ring.jacobson (MvPowerSeries (Fin r) O) := by
  rw [← Ideal.jacobson_bot]
  intro φ hφ
  rw [Ideal.mem_jacobson_iff]
  intro ψ
  rcases isUnit_one_add_mul_of_mem_augIdeal hφ ψ with ⟨u, hu⟩
  refine ⟨↑u⁻¹, Ideal.mem_bot.mpr ?_⟩
  have hmul : (↑u⁻¹ : MvPowerSeries (Fin r) O) * (1 + ψ * φ) = 1 := by rw [← hu, Units.inv_mul]
  linear_combination hmul

/-- Every `X i` lies in `Ring.jacobson` (`\label{thm:psa-jacobson-inclusion}`). -/
theorem X_mem_jacobson (O : Type*) [CommRing O] {r : ℕ} (i : Fin r) :
    (MvPowerSeries.X i : MvPowerSeries (Fin r) O) ∈ Ring.jacobson (MvPowerSeries (Fin r) O) :=
  augIdeal_le_jacobson O r (X_mem_augIdeal O i)

/-- `φ ∈ Ring.jacobson` iff `constantCoeff φ ∈ Ring.jacobson O`
(`\label{thm:psa-jacobson-inclusion}`). -/
theorem mem_jacobson_mvPowerSeries_iff {O : Type*} [CommRing O] {r : ℕ}
    {φ : MvPowerSeries (Fin r) O} :
    φ ∈ Ring.jacobson (MvPowerSeries (Fin r) O) ↔
      MvPowerSeries.constantCoeff φ ∈ Ring.jacobson O := by
  simp only [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff, Ideal.mem_bot]
  refine ⟨fun h b ↦ ?_, fun h ψ ↦ ?_⟩
  · rcases h (MvPowerSeries.C b) with ⟨z, hz⟩
    exact ⟨MvPowerSeries.constantCoeff z, by
      simpa only [map_sub, map_add, map_mul, map_one, MvPowerSeries.constantCoeff_C,
        map_zero] using congr_arg (MvPowerSeries.constantCoeff (σ := Fin r) (R := O)) hz⟩
  · rcases h (MvPowerSeries.constantCoeff ψ) with ⟨c, hc⟩
    have hunit : IsUnit (1 + ψ * φ) := MvPowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [map_add, map_one, map_mul]
      exact IsUnit.of_mul_eq_one c (by linear_combination hc))
    rcases hunit with ⟨u, hu⟩
    refine ⟨↑u⁻¹, ?_⟩
    have hmul : (↑u⁻¹ : MvPowerSeries (Fin r) O) * (1 + ψ * φ) = 1 := by rw [← hu, Units.inv_mul]
    linear_combination hmul

/-- Over a local ring `O`, `φ ∈ maximalIdeal` iff `constantCoeff φ ∈ maximalIdeal O`
(`\label{thm:psa-local-maximal-ideal}`). -/
theorem mem_maximalIdeal_mvPowerSeries_iff {O : Type*} [CommRing O] [IsLocalRing O] {r : ℕ}
    {φ : MvPowerSeries (Fin r) O} :
    φ ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) O) ↔
      MvPowerSeries.constantCoeff φ ∈ IsLocalRing.maximalIdeal O := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]

/-- Maximal ideal of `MvPowerSeries (Fin r) O` as preimage along `augAlgHom`
(`\label{thm:psa-local-maximal-ideal}`). -/
theorem maximalIdeal_mvPowerSeries_eq_comap (O : Type*) [CommRing O] [IsLocalRing O] (r : ℕ) :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) O) =
      Ideal.comap (augAlgHom O r).toRingHom (IsLocalRing.maximalIdeal O) :=
  Ideal.ext fun _ ↦ mem_maximalIdeal_mvPowerSeries_iff

/-- Explicit generators `{C ϖ} ∪ Set.range X` of the maximal ideal of `MvPowerSeries (Fin r) O`
(`\label{thm:psa-local-maximal-ideal}`). -/
theorem maximalIdeal_eq_span_uniformizer_union_X {O : Type*} [CommRing O] [IsLocalRing O]
    (r : ℕ) {ϖ : O} (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O) :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) O) =
      Ideal.span ({MvPowerSeries.C ϖ} ∪
        Set.range (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)) := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [mem_maximalIdeal_mvPowerSeries_iff, ← hϖ, Ideal.mem_span_singleton] at hf
    rcases hf with ⟨a, ha⟩
    rw [Ideal.span_union, ← augIdeal_eq_span_X]
    have hsplit : f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) +
        (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) := by abel
    rw [hsplit]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [ha, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · rw [mem_augIdeal_iff, map_sub, MvPowerSeries.constantCoeff_C, sub_self]
  · rintro g (rfl | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, mem_maximalIdeal_mvPowerSeries_iff, MvPowerSeries.constantCoeff_C, ← hϖ]
      exact Ideal.subset_span rfl
    · rw [SetLike.mem_coe, mem_maximalIdeal_mvPowerSeries_iff, MvPowerSeries.constantCoeff_X]
      exact Ideal.zero_mem _

/-- List-generator form `Ideal.ofList (C ϖ :: List.ofFn X)` of the maximal ideal
(`\label{thm:psa-local-maximal-ideal}`). -/
theorem maximalIdeal_eq_ofList_uniformizer_cons_X {O : Type*} [CommRing O] [IsLocalRing O]
    (r : ℕ) {ϖ : O} (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O) :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) O) =
      Ideal.ofList (MvPowerSeries.C ϖ ::
        List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)) := by
  rw [Ideal.ofList_cons, ofList_X_eq_augIdeal, augIdeal_eq_span_X, ← Ideal.span_union]
  exact maximalIdeal_eq_span_uniformizer_union_X r hϖ

/-- Quotient isomorphism `(MvPowerSeries (Fin r) O ⧸ maximalIdeal) ≃ₐ[O] (O ⧸ Ideal.span {ϖ})`
(`\label{prop:psa-residue-field-equiv}`). -/
def maximalIdealQuotientAlgEquiv {O : Type*} [CommRing O] [IsLocalRing O]
    (r : ℕ) {ϖ : O} (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O) :
    (MvPowerSeries (Fin r) O ⧸ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) O)) ≃ₐ[O]
      (O ⧸ Ideal.span {ϖ}) :=
  (Ideal.quotientEquivAlgOfEq O (by
    ext f
    rw [mem_maximalIdeal_mvPowerSeries_iff, ← hϖ, RingHom.mem_ker]
    change _ ↔ Ideal.Quotient.mk (Ideal.span {ϖ}) (MvPowerSeries.constantCoeff f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem] :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) O) =
      RingHom.ker ((Ideal.Quotient.mkₐ O (Ideal.span {ϖ})).comp (augAlgHom O r)))).trans
    (Ideal.quotientKerAlgEquivOfSurjective fun q ↦ by
      rcases Ideal.Quotient.mk_surjective q with ⟨c, rfl⟩
      exact ⟨MvPowerSeries.C c, by simp only [AlgHom.comp_apply, augAlgHom_C,
        Ideal.Quotient.mkₐ_eq_mk]⟩)

/-- `maximalIdealQuotientAlgEquiv` sends `mk f` to `mk (constantCoeff f)`
(`\label{prop:psa-residue-field-equiv}`). -/
@[scoped simp] theorem maximalIdealQuotientAlgEquiv_mk {O : Type*} [CommRing O] [IsLocalRing O]
    (r : ℕ) {ϖ : O} (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O)
    (f : MvPowerSeries (Fin r) O) :
    maximalIdealQuotientAlgEquiv r hϖ
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) O)) f) =
      Ideal.Quotient.mk (Ideal.span {ϖ}) (MvPowerSeries.constantCoeff f) := rfl

/-- Isomorphism `ResidueField (MvPowerSeries (Fin r) O) ≃ₐ[O] (O ⧸ Ideal.span {ϖ})`
(`\label{prop:psa-residue-field-equiv}`). -/
def residueFieldAlgEquiv {O : Type*} [CommRing O] [IsLocalRing O]
    (r : ℕ) {ϖ : O} (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O) :
    IsLocalRing.ResidueField (MvPowerSeries (Fin r) O) ≃ₐ[O] (O ⧸ Ideal.span {ϖ}) :=
  maximalIdealQuotientAlgEquiv r hϖ

/-- For prime `p` and `k ≠ 0`, `(p : ZMod (p ^ k))` generates `IsLocalRing.maximalIdeal
(ZMod (p ^ k))` (`\label{prop:psa-residue-field-equiv}`). -/
theorem span_prime_eq_maximalIdeal_zmod_pow (p k : ℕ) [Fact p.Prime] [NeZero k] :
    Ideal.span {(p : ZMod (p ^ k))} = IsLocalRing.maximalIdeal (ZMod (p ^ k)) := by
  have hp : p.Prime := Fact.out
  have hk : k ≠ 0 := NeZero.ne k
  ext x
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [Ideal.mem_span_singleton, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hk),
    Nat.coprime_comm, hp.coprime_iff_not_dvd, not_not]
  refine ⟨?_, fun ⟨c, hc⟩ ↦ ⟨(c : ZMod (p ^ k)), by rw [hc, Nat.cast_mul]⟩⟩
  rintro ⟨y, hy⟩
  have hcast : ((p * y.val : ℕ) : ZMod (p ^ k)) = (n : ZMod (p ^ k)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← hy]
  have hdvd_sub := (ZMod.natCast_eq_natCast_iff' (p * y.val) n (p ^ k)).mp hcast
  have hp_mod : p ∣ n % p ^ k := by
    rw [← hdvd_sub]
    exact (Nat.dvd_mod_iff (dvd_pow_self p hk)).mpr (dvd_mul_right p y.val)
  exact (Nat.dvd_mod_iff (dvd_pow_self p hk)).mp hp_mod

/-! ### 3. Variable Elimination and Coordinate Regular Sequences -/

private lemma coeff_add_single_X_mul {O : Type*} [CommRing O] {r : ℕ}
    (i : Fin r) (f : MvPowerSeries (Fin r) O) (n : Fin r →₀ ℕ) :
    MvPowerSeries.coeff (n + Finsupp.single i 1) (MvPowerSeries.X i * f) =
      MvPowerSeries.coeff n f := by
  rw [coeff_X_mul_eq_ite, ite_eq_left le_add_self, add_tsub_cancel_right]

/-- Multiplication by `X i` is injective (`\label{lem:psa-x-smul-regular}`). -/
theorem isSMulRegular_X (O : Type*) [CommRing O] {r : ℕ} (i : Fin r) :
    IsSMulRegular (MvPowerSeries (Fin r) O) (MvPowerSeries.X i : MvPowerSeries (Fin r) O) :=
  fun f g hfg ↦ MvPowerSeries.ext fun n ↦ by
    change MvPowerSeries.X i * f = MvPowerSeries.X i * g at hfg
    rw [← coeff_add_single_X_mul i f n, hfg, coeff_add_single_X_mul i g n]

/-- Regular `ϖ : O` induces `IsSMulRegular` for `C ϖ` (`\label{lem:psa-x-smul-regular}`). -/
theorem isSMulRegular_C_of_isSMulRegular {O : Type*} [CommRing O] (r : ℕ) {ϖ : O}
    (hϖ : IsSMulRegular O ϖ) :
    IsSMulRegular (MvPowerSeries (Fin r) O) (MvPowerSeries.C ϖ : MvPowerSeries (Fin r) O) :=
  fun f g hfg ↦ MvPowerSeries.ext fun n ↦ hϖ (by
    change MvPowerSeries.C ϖ * f = MvPowerSeries.C ϖ * g at hfg
    change ϖ * MvPowerSeries.coeff n f = ϖ * MvPowerSeries.coeff n g
    rw [← MvPowerSeries.coeff_C_mul, hfg, MvPowerSeries.coeff_C_mul])

private lemma embDomain_succAbove_apply_self {r : ℕ} (i : Fin (r + 1)) (m : Fin r →₀ ℕ) :
    (Finsupp.embDomain ⟨Fin.succAbove i, Fin.succAbove_right_injective⟩ m) i = 0 :=
  Finsupp.embDomain_of_notMem_range ⟨Fin.succAbove i, Fin.succAbove_right_injective⟩ m i
    fun ⟨j, hj⟩ ↦ Fin.succAbove_ne i j hj

private lemma eq_embDomain_succAbove_of_apply_eq_zero {r : ℕ} (i : Fin (r + 1))
    {d : Fin (r + 1) →₀ ℕ} (hd : d i = 0) :
    ∃ m : Fin r →₀ ℕ,
      Finsupp.embDomain ⟨Fin.succAbove i, Fin.succAbove_right_injective⟩ m = d := by
  refine ⟨Finsupp.comapDomain (Fin.succAbove i) d Fin.succAbove_right_injective.injOn, ?_⟩
  ext k
  by_cases hki : k = i
  · subst hki
    rw [embDomain_succAbove_apply_self, hd]
  · rcases Fin.exists_succAbove_eq hki with ⟨j, rfl⟩
    let emb : Fin r ↪ Fin (r + 1) := ⟨Fin.succAbove i, Fin.succAbove_right_injective⟩
    change (Finsupp.embDomain emb
      (Finsupp.comapDomain (Fin.succAbove i) d Fin.succAbove_right_injective.injOn)) (emb j) =
      d (i.succAbove j)
    rw [Finsupp.embDomain_apply_self, Finsupp.comapDomain_apply]

/-- General coordinate-killing `O`-algebra homomorphism evaluating `MvPowerSeries.X i` to `0` and
reindexing the remaining `r` variables along `Fin.succAbove i` (`\label{def:psa-kill-last-var}`). -/
def killVar (O : Type*) [CommRing O] (r : ℕ) (i : Fin (r + 1)) :
    MvPowerSeries (Fin (r + 1)) O →ₐ[O] MvPowerSeries (Fin r) O where
  toFun f := (fun m ↦ MvPowerSeries.coeff
    (Finsupp.embDomain ⟨Fin.succAbove i, Fin.succAbove_right_injective⟩ m) f :
    MvPowerSeries (Fin r) O)
  map_one' := by
    ext m
    let emb : Fin r ↪ Fin (r + 1) := ⟨Fin.succAbove i, Fin.succAbove_right_injective⟩
    change MvPowerSeries.coeff (Finsupp.embDomain emb m) 1 = MvPowerSeries.coeff m 1
    simp only [MvPowerSeries.coeff_one, Finsupp.embDomain_eq_zero]
  map_mul' f g := by
    ext m
    let emb : Fin r ↪ Fin (r + 1) := ⟨Fin.succAbove i, Fin.succAbove_right_injective⟩
    let kf : MvPowerSeries (Fin r) O := fun n ↦ MvPowerSeries.coeff (Finsupp.embDomain emb n) f
    let kg : MvPowerSeries (Fin r) O := fun n ↦ MvPowerSeries.coeff (Finsupp.embDomain emb n) g
    change MvPowerSeries.coeff (Finsupp.embDomain emb m) (f * g) = MvPowerSeries.coeff m (kf * kg)
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    symm
    refine Finset.sum_bij (fun uv _ ↦ (Finsupp.embDomain emb uv.1, Finsupp.embDomain emb uv.2))
      ?_ ?_ ?_ ?_
    · intro uv huv
      rw [Finset.mem_antidiagonal] at huv ⊢
      rw [← Finsupp.embDomain_add, huv]
    · intro uv₁ _ uv₂ _ hEq
      rw [Prod.mk.injEq] at hEq
      exact Prod.ext (Finsupp.embDomain_injective emb hEq.1)
        (Finsupp.embDomain_injective emb hEq.2)
    · intro wz hwz
      rw [Finset.mem_antidiagonal] at hwz
      have hsum_i : wz.1 i + wz.2 i = 0 := by
        rw [← Finsupp.add_apply, hwz, embDomain_succAbove_apply_self]
      rcases eq_embDomain_succAbove_of_apply_eq_zero i
        (Nat.eq_zero_of_add_eq_zero_right hsum_i) with ⟨u, hu⟩
      rcases eq_embDomain_succAbove_of_apply_eq_zero i
        (Nat.eq_zero_of_add_eq_zero_left hsum_i) with ⟨v, hv⟩
      refine ⟨(u, v), Finset.mem_antidiagonal.mpr
        (Finsupp.embDomain_injective emb (by rw [Finsupp.embDomain_add, hu, hv, hwz])),
        Prod.ext hu hv⟩
    · exact fun _ _ ↦ rfl
  map_zero' := MvPowerSeries.ext fun _ ↦ MvPowerSeries.coeff_zero _
  map_add' f g := MvPowerSeries.ext fun m ↦ map_add (MvPowerSeries.coeff
    (Finsupp.embDomain ⟨Fin.succAbove i, Fin.succAbove_right_injective⟩ m)) f g
  commutes' c := MvPowerSeries.ext fun m ↦ by
    let emb : Fin r ↪ Fin (r + 1) := ⟨Fin.succAbove i, Fin.succAbove_right_injective⟩
    change MvPowerSeries.coeff (Finsupp.embDomain emb m) (MvPowerSeries.C c) =
      MvPowerSeries.coeff m (MvPowerSeries.C c)
    simp only [MvPowerSeries.coeff_C, Finsupp.embDomain_eq_zero]

/-- Coefficient formula for `killVar O r i` (`\label{def:psa-kill-last-var}`). -/
theorem killVar_coeff {O : Type*} [CommRing O] {r : ℕ} (i : Fin (r + 1))
    (f : MvPowerSeries (Fin (r + 1)) O) (m : Fin r →₀ ℕ) :
    MvPowerSeries.coeff m (killVar O r i f) = MvPowerSeries.coeff
      (Finsupp.embDomain ⟨Fin.succAbove i, Fin.succAbove_right_injective⟩ m) f := rfl

/-- `killVar` preserves constants `MvPowerSeries.C c` (`\label{def:psa-kill-last-var}`). -/
@[scoped simp] theorem killVar_C (O : Type*) [CommRing O] (r : ℕ) (i : Fin (r + 1)) (c : O) :
    killVar O r i (MvPowerSeries.C c) = MvPowerSeries.C c := (killVar O r i).commutes c

/-- `killVar O r i` sends `MvPowerSeries.X i` to `0` (`\label{def:psa-kill-last-var}`). -/
@[scoped simp] theorem killVar_X_self (O : Type*) [CommRing O] (r : ℕ) (i : Fin (r + 1)) :
    killVar O r i (MvPowerSeries.X i) = 0 := by
  ext m
  rw [killVar_coeff, MvPowerSeries.coeff_zero, MvPowerSeries.coeff_X, ite_eq_right]
  intro hEq
  have hi := congr_arg (fun d : Fin (r + 1) →₀ ℕ ↦ d i) hEq
  rw [embDomain_succAbove_apply_self, Finsupp.single_eq_same] at hi
  exact zero_ne_one hi

/-- `killVar O r i` maps `X (i.succAbove j)` to `X j` (`\label{def:psa-kill-last-var}`). -/
@[scoped simp]
theorem killVar_X_succAbove (O : Type*) [CommRing O] (r : ℕ) (i : Fin (r + 1)) (j : Fin r) :
    killVar O r i (MvPowerSeries.X (i.succAbove j)) = MvPowerSeries.X j := by
  ext m
  let emb : Fin r ↪ Fin (r + 1) := ⟨Fin.succAbove i, Fin.succAbove_right_injective⟩
  rw [killVar_coeff, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
  by_cases hm : m = Finsupp.single j 1
  · subst hm
    have h1 : Finsupp.embDomain emb (Finsupp.single j 1) = Finsupp.single (i.succAbove j) 1 :=
      Finsupp.embDomain_single emb j 1
    rw [ite_eq_left h1, ite_eq_left rfl]
  · have h2 : Finsupp.embDomain emb m ≠ Finsupp.single (i.succAbove j) 1 := fun hEq ↦
      hm (Finsupp.embDomain_injective emb (hEq.trans (Finsupp.embDomain_single emb j 1).symm))
    rw [ite_eq_right h2, ite_eq_right hm]

/-- Last-variable elimination setting `X (Fin.last r)` to `0` (`\label{def:psa-kill-last-var}`). -/
def killLastVar (O : Type*) [CommRing O] (r : ℕ) :
    MvPowerSeries (Fin (r + 1)) O →ₐ[O] MvPowerSeries (Fin r) O := killVar O r (Fin.last r)

/-- `killLastVar` preserves constants `MvPowerSeries.C c` (`\label{def:psa-kill-last-var}`). -/
@[scoped simp] theorem killLastVar_C (O : Type*) [CommRing O] (r : ℕ) (c : O) :
    killLastVar O r (MvPowerSeries.C c) = MvPowerSeries.C c := killVar_C O r (Fin.last r) c

/-- `killLastVar` annihilates `MvPowerSeries.X (Fin.last r)` (`\label{def:psa-kill-last-var}`). -/
@[scoped simp] theorem killLastVar_X_last (O : Type*) [CommRing O] (r : ℕ) :
    killLastVar O r (MvPowerSeries.X (Fin.last r)) = 0 := killVar_X_self O r (Fin.last r)

/-- `killLastVar` maps `X j.castSucc` to `X j` (`\label{def:psa-kill-last-var}`). -/
@[scoped simp] theorem killLastVar_X_castSucc (O : Type*) [CommRing O] (r : ℕ) (j : Fin r) :
    killLastVar O r (MvPowerSeries.X j.castSucc) = MvPowerSeries.X j := by
  change killVar O r (Fin.last r) (MvPowerSeries.X j.castSucc) = MvPowerSeries.X j
  rw [← congr_fun Fin.succAbove_last j]
  exact killVar_X_succAbove O r (Fin.last r) j

/-- Every `killVar O r i` is surjective (`\label{prop:psa-ker-kill-last-var}`). -/
theorem killVar_surjective (O : Type*) [CommRing O] (r : ℕ) (i : Fin (r + 1)) :
    Function.Surjective (killVar O r i) := fun g ↦
  let emb : Fin r ↪ Fin (r + 1) := ⟨Fin.succAbove i, Fin.succAbove_right_injective⟩
  let liftG : MvPowerSeries (Fin (r + 1)) O := fun d ↦ if d i = 0 then
    MvPowerSeries.coeff (Finsupp.comapDomain emb d emb.injective.injOn) g else 0
  ⟨liftG, MvPowerSeries.ext fun m ↦ by
    rw [killVar_coeff]
    change (if (Finsupp.embDomain emb m) i = 0 then _ else 0) = _
    rw [ite_eq_left (embDomain_succAbove_apply_self i m), Finsupp.comapDomain_embDomain emb m]⟩

/-- Kernel of `killVar O r i` is `Ideal.span {X i}` (`\label{prop:psa-ker-kill-last-var}`). -/
theorem ker_killVar (O : Type*) [CommRing O] (r : ℕ) (i : Fin (r + 1)) :
    RingHom.ker (killVar O r i) =
      Ideal.span {(MvPowerSeries.X i : MvPowerSeries (Fin (r + 1)) O)} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, MvPowerSeries.X_dvd_iff]
  refine ⟨fun hf d hd ↦ ?_, fun hf ↦ MvPowerSeries.ext fun m ↦ ?_⟩
  · rcases eq_embDomain_succAbove_of_apply_eq_zero i hd with ⟨m, rfl⟩
    rw [← killVar_coeff, hf, MvPowerSeries.coeff_zero]
  · rw [killVar_coeff, MvPowerSeries.coeff_zero]
    exact hf _ (embDomain_succAbove_apply_self i m)

/-- `killLastVar O r` is surjective (`\label{prop:psa-ker-kill-last-var}`). -/
theorem killLastVar_surjective (O : Type*) [CommRing O] (r : ℕ) :
    Function.Surjective (killLastVar O r) := killVar_surjective O r (Fin.last r)

/-- Kernel of `killLastVar O r` is `(X (Fin.last r))` (`\label{prop:psa-ker-kill-last-var}`). -/
theorem ker_killLastVar (O : Type*) [CommRing O] (r : ℕ) :
    RingHom.ker (killLastVar O r) =
      Ideal.span {(MvPowerSeries.X (Fin.last r) : MvPowerSeries (Fin (r + 1)) O)} :=
  ker_killVar O r (Fin.last r)

/-- Quotient modulo `X (Fin.last r)` is `MvPowerSeries (Fin r) O`
(`\label{prop:psa-ker-kill-last-var}`). -/
def quotientSpanXLastAlgEquiv (O : Type*) [CommRing O] (r : ℕ) :
    (MvPowerSeries (Fin (r + 1)) O ⧸
      Ideal.span {(MvPowerSeries.X (Fin.last r) : MvPowerSeries (Fin (r + 1)) O)}) ≃ₐ[O]
      MvPowerSeries (Fin r) O :=
  (Ideal.quotientEquivAlgOfEq O (ker_killLastVar O r).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (killLastVar_surjective O r))

private lemma isWeaklyRegular_cons_of_surjective_ker_eq_span {R S : Type*}
    [CommRing R] [CommRing S] {f : R →+* S} (hf : Function.Surjective f) {x : R}
    (hker : RingHom.ker f = Ideal.span {x}) {rs : List R}
    (hx : IsSMulRegular R x) (hrs : RingTheory.Sequence.IsWeaklyRegular S (rs.map f)) :
    RingTheory.Sequence.IsWeaklyRegular R (x :: rs) := by
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
  refine ⟨hx, ?_⟩
  have hsub : x • (⊤ : Submodule R R) = RingHom.ker f := by
    rw [hker, ← Submodule.ideal_span_singleton_smul]
    exact Ideal.mul_top (Ideal.span {x})
  let e : QuotSMulTop x R ≃+ S :=
    (Submodule.quotEquivOfEq (x • (⊤ : Submodule R R)) (RingHom.ker f) hsub).toAddEquiv.trans
      (RingHom.quotientKerEquivOfSurjective hf).toAddEquiv
  have he_mk : ∀ y : R, e (Submodule.Quotient.mk y) = f y := fun _ ↦ rfl
  have hrel : List.Forall₂ (fun (a : R) (b : S) ↦ ∀ m : QuotSMulTop x R, e (a • m) = b • e m)
      rs (rs.map f) := by
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro a _ m
    refine Submodule.Quotient.induction_on _ m fun y ↦ ?_
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, he_mk, he_mk, smul_eq_mul, map_mul]
  exact (e.isWeaklyRegular_congr hrel).mpr hrs

/-- `List.ofFn X` is weakly regular on `MvPowerSeries (Fin r) O`
(`\label{thm:psa-coordinate-regular-sequence}`). -/
theorem isWeaklyRegular_X_list (O : Type*) [CommRing O] (r : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin r) O)
      (List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)) := by
  induction r with
  | zero =>
    rw [List.ofFn_zero]
    exact RingTheory.Sequence.IsWeaklyRegular.nil _ _
  | succ r ih =>
    rw [List.ofFn_succ]
    refine isWeaklyRegular_cons_of_surjective_ker_eq_span (f := (killVar O r 0).toRingHom)
      (killVar_surjective O r 0) (ker_killVar O r 0) (isSMulRegular_X O 0) ?_
    have hmap : (List.ofFn fun j : Fin r ↦
        (MvPowerSeries.X j.succ : MvPowerSeries (Fin (r + 1)) O)).map (killVar O r 0).toRingHom =
        List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O) := by
      rw [List.map_ofFn]
      refine congr_arg List.ofFn (funext fun j ↦ ?_)
      change killVar O r 0 (MvPowerSeries.X (Fin.succ j)) = MvPowerSeries.X j
      rw [← Fin.succAbove_zero]
      exact killVar_X_succAbove O r 0 j
    rwa [hmap]

/-- `List.ofFn X` is regular (`\label{thm:psa-coordinate-regular-sequence}`). -/
theorem isRegular_X_list (O : Type*) [CommRing O] [Nontrivial O] (r : ℕ) :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin r) O)
      (List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)) where
  toIsWeaklyRegular := isWeaklyRegular_X_list O r
  top_ne_smul htop := by
    rw [ofList_X_eq_augIdeal, Ideal.smul_eq_mul, Ideal.mul_top] at htop
    have hone : (1 : MvPowerSeries (Fin r) O) ∈ augIdeal O r := htop ▸ Submodule.mem_top
    rw [mem_augIdeal_iff, MvPowerSeries.constantCoeff_one] at hone
    exact one_ne_zero hone

/-- `List.ofFn X` is regular iff `Nontrivial O` (`\label{thm:psa-coordinate-regular-sequence}`). -/
theorem isRegular_X_list_iff (O : Type*) [CommRing O] (r : ℕ) :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin r) O)
      (List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)) ↔ Nontrivial O := by
  refine ⟨fun hreg ↦ ⟨⟨0, 1, fun h01 ↦ hreg.top_ne_smul ?_⟩⟩, fun _ ↦ isRegular_X_list O r⟩
  rw [ofList_X_eq_augIdeal, Ideal.smul_eq_mul, Ideal.mul_top, eq_comm, Ideal.eq_top_iff_one,
    mem_augIdeal_iff, MvPowerSeries.constantCoeff_one]
  exact h01.symm

private lemma map_surjective_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    (r : ℕ) {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (MvPowerSeries.map (σ := Fin r) f) := by
  intro g
  let pre : MvPowerSeries (Fin r) R := fun m ↦ Classical.choose (hf (MvPowerSeries.coeff m g))
  refine ⟨pre, MvPowerSeries.ext fun m ↦ ?_⟩
  rw [MvPowerSeries.coeff_map]
  exact Classical.choose_spec (hf (MvPowerSeries.coeff m g))

private lemma ker_map_quotient_span_singleton {O : Type*} [CommRing O] (r : ℕ) (ϖ : O) :
    RingHom.ker (MvPowerSeries.map (σ := Fin r) (Ideal.Quotient.mk (Ideal.span {ϖ}))) =
      Ideal.span {(MvPowerSeries.C ϖ : MvPowerSeries (Fin r) O)} := by
  have hfg : (RingHom.ker (Ideal.Quotient.mk (Ideal.span {ϖ}))).FG := by
    rw [Ideal.mk_ker]
    exact ⟨{ϖ}, by rw [Finset.coe_singleton]⟩
  rw [MvPowerSeries.ker_map_of_fg _ hfg, Ideal.mk_ker, Ideal.map_span, Set.image_singleton]

/-- `C ϖ :: List.ofFn X` is weakly regular (`\label{thm:psa-coordinate-regular-sequence}`). -/
theorem isWeaklyRegular_uniformizer_cons_X {O : Type*} [CommRing O] (r : ℕ) {ϖ : O}
    (hϖ : IsSMulRegular O ϖ) :
    RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin r) O)
      (MvPowerSeries.C ϖ :: List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)) := by
  let π : O →+* O ⧸ Ideal.span {ϖ} := Ideal.Quotient.mk (Ideal.span {ϖ})
  refine isWeaklyRegular_cons_of_surjective_ker_eq_span (f := MvPowerSeries.map (σ := Fin r) π)
    (map_surjective_of_surjective r Ideal.Quotient.mk_surjective)
    (ker_map_quotient_span_singleton r ϖ) (isSMulRegular_C_of_isSMulRegular r hϖ) ?_
  have hmap : (List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)).map
      (MvPowerSeries.map (σ := Fin r) π) =
      List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) (O ⧸ Ideal.span {ϖ})) := by
    rw [List.map_ofFn]
    exact congr_arg List.ofFn (funext fun i ↦ MvPowerSeries.map_X π i)
  rw [hmap]
  exact isWeaklyRegular_X_list (O ⧸ Ideal.span {ϖ}) r

/-- `C ϖ :: List.ofFn X` is regular (`\label{thm:psa-coordinate-regular-sequence}`). -/
theorem isRegular_uniformizer_cons_X {O : Type*} [CommRing O] (r : ℕ) {ϖ : O}
    (hϖ : IsSMulRegular O ϖ) (hunit : ¬ IsUnit ϖ) :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin r) O)
      (MvPowerSeries.C ϖ :: List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)) where
  toIsWeaklyRegular := isWeaklyRegular_uniformizer_cons_X r hϖ
  top_ne_smul htop := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top] at htop
    have hle : Ideal.ofList (MvPowerSeries.C ϖ ::
        List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)) ≤
        Ideal.comap MvPowerSeries.constantCoeff (Ideal.span {ϖ}) := by
      rw [Ideal.ofList_cons, ofList_X_eq_augIdeal]
      refine sup_le ?_ fun f hf ↦ ?_
      · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
          MvPowerSeries.constantCoeff_C]
        exact Ideal.subset_span rfl
      · rw [Ideal.mem_comap, mem_augIdeal_iff.mp hf]
        exact Ideal.zero_mem _
    have hone := hle (htop ▸ Submodule.mem_top : (1 : MvPowerSeries (Fin r) O) ∈ _)
    rw [Ideal.mem_comap, MvPowerSeries.constantCoeff_one, Ideal.mem_span_singleton,
      isUnit_iff_dvd_one.symm] at hone
    exact hunit hone

/-- Regular `ϖ ∈ maximalIdeal O` gives regular `C ϖ :: List.ofFn X`
(`\label{thm:psa-coordinate-regular-sequence}`). -/
theorem isRegular_uniformizer_cons_X_of_mem_maximalIdeal {O : Type*} [CommRing O] [IsLocalRing O]
    (r : ℕ) {ϖ : O} (hϖ : IsSMulRegular O ϖ) (hmem : ϖ ∈ IsLocalRing.maximalIdeal O) :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin r) O)
      (MvPowerSeries.C ϖ :: List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)) :=
  isRegular_uniformizer_cons_X r hϖ
    (by rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem)

/-! ### 4. Inertia Group-Ring Truncation Relations and Finite $p$-Group Quotients -/

/-- Level-$N$ inertia relator $(1 + X_i)^{p^N} - 1$ (`\label{def:psa-inertia-level-ideal}`). -/
def inertiaRelator (O : Type*) [CommRing O] {r : ℕ} (p N : ℕ) (i : Fin r) :
    MvPowerSeries (Fin r) O := (1 + MvPowerSeries.X i) ^ (p ^ N) - 1

/-- Every inertia relator has zero constant coefficient (`\label{def:psa-inertia-level-ideal}`). -/
@[scoped simp] theorem constantCoeff_inertiaRelator (O : Type*) [CommRing O] {r : ℕ}
    (p N : ℕ) (i : Fin r) : MvPowerSeries.constantCoeff (inertiaRelator O p N i) = 0 := by
  simp only [inertiaRelator, map_sub, map_pow, map_add, map_one,
    MvPowerSeries.constantCoeff_X, add_zero, one_pow, sub_self]

/-- At level `N = 0`, `inertiaRelator O p 0 i = X i` (`\label{def:psa-inertia-level-ideal}`). -/
@[scoped simp] theorem inertiaRelator_zero (O : Type*) [CommRing O] {r : ℕ} (p : ℕ) (i : Fin r) :
    inertiaRelator O p 0 i = MvPowerSeries.X i := by
  simp only [inertiaRelator, pow_zero, pow_one, add_sub_cancel_left]

/-- Level-$N$ inertia ideal (`\label{def:psa-inertia-level-ideal}`). -/
def inertiaLevelIdeal (O : Type*) [CommRing O] (r p N : ℕ) : Ideal (MvPowerSeries (Fin r) O) :=
  Ideal.span (Set.range (inertiaRelator O p N : Fin r → MvPowerSeries (Fin r) O))

/-- Each `inertiaRelator` belongs to `inertiaLevelIdeal` (`\label{def:psa-inertia-level-ideal}`). -/
theorem inertiaRelator_mem_inertiaLevelIdeal (O : Type*) [CommRing O] {r : ℕ}
    (p N : ℕ) (i : Fin r) : inertiaRelator O p N i ∈ inertiaLevelIdeal O r p N :=
  Ideal.subset_span (Set.mem_range_self i)

/-- Every inertia relator lies in `augIdeal O r` (`\label{prop:psa-inertia-ideal-hierarchy}`). -/
theorem inertiaRelator_mem_augIdeal (O : Type*) [CommRing O] {r : ℕ} (p N : ℕ) (i : Fin r) :
    inertiaRelator O p N i ∈ augIdeal O r := constantCoeff_inertiaRelator O p N i

/-- `inertiaLevelIdeal O r p N ≤ augIdeal O r` (`\label{prop:psa-inertia-ideal-hierarchy}`). -/
theorem inertiaLevelIdeal_le_augIdeal (O : Type*) [CommRing O] (r p N : ℕ) :
    inertiaLevelIdeal O r p N ≤ augIdeal O r := by
  rw [inertiaLevelIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact inertiaRelator_mem_augIdeal O p N i

/-- `inertiaLevelIdeal O r p 0 = augIdeal O r` (`\label{prop:psa-inertia-ideal-hierarchy}`). -/
theorem inertiaLevelIdeal_zero (O : Type*) [CommRing O] (r p : ℕ) :
    inertiaLevelIdeal O r p 0 = augIdeal O r := by
  rw [inertiaLevelIdeal, augIdeal_eq_span_X]
  exact congr_arg Ideal.span (Set.ext fun _ ↦ by simp only [Set.mem_range, inertiaRelator_zero])

private lemma sub_one_dvd_pow_sub_one {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    a - 1 ∣ a ^ k - 1 := by
  induction k with
  | zero => exact ⟨0, by rw [pow_zero, sub_self, mul_zero]⟩
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨a * q + 1, ?_⟩
    rw [pow_succ']
    linear_combination a * hq

/-- Decreasing inclusion `inertiaLevelIdeal O r p N ≤ inertiaLevelIdeal O r p M` for `M ≤ N`
(`\label{prop:psa-inertia-ideal-hierarchy}`). -/
theorem inertiaLevelIdeal_le_of_le (O : Type*) [CommRing O] (r p : ℕ) {M N : ℕ} (hMN : M ≤ N) :
    inertiaLevelIdeal O r p N ≤ inertiaLevelIdeal O r p M := by
  rw [inertiaLevelIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have hdvd : inertiaRelator O p M i ∣ inertiaRelator O p N i := by
    simp only [inertiaRelator]
    rw [← Nat.add_sub_of_le hMN, pow_add, pow_mul]
    exact sub_one_dvd_pow_sub_one ((1 + MvPowerSeries.X i) ^ (p ^ M)) (p ^ (N - M))
  rcases hdvd with ⟨q, hq⟩
  rw [hq]
  exact Ideal.mul_mem_right q _ (inertiaRelator_mem_inertiaLevelIdeal O p M i)

/-- `N ↦ inertiaLevelIdeal O r p N` is `Antitone` (`\label{prop:psa-inertia-ideal-hierarchy}`). -/
theorem inertiaLevelIdeal_antitone (O : Type*) [CommRing O] (r p : ℕ) :
    Antitone (inertiaLevelIdeal O r p) := fun _ _ hMN ↦ inertiaLevelIdeal_le_of_le O r p hMN

/-- `inertiaLevelIdeal O r p N ≤ Ring.jacobson` (`\label{prop:psa-inertia-ideal-hierarchy}`). -/
theorem inertiaLevelIdeal_le_jacobson (O : Type*) [CommRing O] (r p N : ℕ) :
    inertiaLevelIdeal O r p N ≤ Ring.jacobson (MvPowerSeries (Fin r) O) :=
  (inertiaLevelIdeal_le_augIdeal O r p N).trans (augIdeal_le_jacobson O r)

/-- Finite $p$-group $(\mathbb{Z}/p^N\mathbb{Z})^r$ (`\label{def:psa-inertia-group-algebra}`). -/
abbrev InertiaGroup (r p N : ℕ) : Type := Fin r → ZMod (p ^ N)

/-- Finite abelian group algebra (`\label{def:psa-inertia-group-algebra}`). -/
abbrev InertiaGroupAlgebra (O : Type*) [CommRing O] (r p N : ℕ) : Type _ :=
  AddMonoidAlgebra O (InertiaGroup r p N)

/-- Augmentation generator $[e_i] - 1$ (`\label{def:psa-inertia-group-algebra}`). -/
def inertiaGroupGen (O : Type*) [CommRing O] {r : ℕ} (p N : ℕ) (i : Fin r) :
    InertiaGroupAlgebra O r p N :=
  AddMonoidAlgebra.single (Pi.single i (1 : ZMod (p ^ N))) (1 : O) - 1

private lemma single_nsmul_one {O : Type*} [CommRing O] {G : Type*} [AddCommGroup G]
    (g : G) (k : ℕ) :
    (AddMonoidAlgebra.single g (1 : O)) ^ k = AddMonoidAlgebra.single (k • g) (1 : O) := by
  induction k with
  | zero => rw [pow_zero, zero_nsmul, AddMonoidAlgebra.one_def]
  | succ k ih => rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]

/-- `(1 + inertiaGroupGen O p N i) ^ (p ^ N) = 1` (`\label{def:psa-inertia-group-algebra}`). -/
theorem one_add_inertiaGroupGen_pow_eq_one (O : Type*) [CommRing O] {r : ℕ}
    (p N : ℕ) (i : Fin r) : (1 + inertiaGroupGen O p N i) ^ (p ^ N) = 1 := by
  have hadd : 1 + inertiaGroupGen O p N i =
      AddMonoidAlgebra.single (Pi.single i (1 : ZMod (p ^ N))) (1 : O) := by
    simp only [inertiaGroupGen, add_sub_cancel]
  rw [hadd, single_nsmul_one]
  have hzero : (p ^ N) • (Pi.single i (1 : ZMod (p ^ N)) : InertiaGroup r p N) = 0 := by
    ext j
    rw [Pi.smul_apply, Pi.zero_apply]
    by_cases hij : j = i
    · subst hij
      rw [Pi.single_eq_same, nsmul_one, ZMod.natCast_self]
    · rw [Pi.single_eq_of_ne hij, smul_zero]
  rw [hzero, AddMonoidAlgebra.one_def]

/-- `(1 + inertiaGroupGen O p N i) ^ (p ^ N) - 1 = 0` (`\label{def:psa-inertia-group-algebra}`). -/
@[scoped simp]
theorem inertiaGroupRelator_eq_zero (O : Type*) [CommRing O] {r : ℕ} (p N : ℕ) (i : Fin r) :
    (1 + inertiaGroupGen O p N i) ^ (p ^ N) - 1 = 0 := by
  rw [one_add_inertiaGroupGen_pow_eq_one, sub_self]

private lemma unit_pow_zmod_val_add {A : Type*} [CommRing A] {n : ℕ} [NeZero n]
    {u : A} (hu : u ^ n = 1) (a b : ZMod n) :
    u ^ (a + b).val = u ^ a.val * u ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  have hdiv := Nat.div_add_mod (a.val + b.val) n
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hu, one_pow, one_mul]

/-- Canonical `O`-algebra morphism `InertiaGroupAlgebra O r p N →ₐ[O]
(MvPowerSeries (Fin r) O ⧸ inertiaLevelIdeal O r p N)` (`\label{def:psa-inertia-group-algebra}`). -/
def groupAlgebraToInertiaQuotient (O : Type*) [CommRing O] (r p N : ℕ) [NeZero (p ^ N)] :
    InertiaGroupAlgebra O r p N →ₐ[O] (MvPowerSeries (Fin r) O ⧸ inertiaLevelIdeal O r p N) :=
  AddMonoidAlgebra.lift O (MvPowerSeries (Fin r) O ⧸ inertiaLevelIdeal O r p N)
    (InertiaGroup r p N)
    { toFun := fun g ↦ ∏ i : Fin r,
        (Ideal.Quotient.mk (inertiaLevelIdeal O r p N) (1 + MvPowerSeries.X i)) ^
          (Multiplicative.toAdd g i).val
      map_one' := Finset.prod_eq_one fun i _ ↦ by
        change _ ^ ((0 : InertiaGroup r p N) i).val = 1
        rw [Pi.zero_apply, ZMod.val_zero, pow_zero]
      map_mul' := fun g h ↦ by
        change (∏ i : Fin r, _ ^ ((Multiplicative.toAdd g + Multiplicative.toAdd h) i).val) =
          (∏ i : Fin r, _ ^ (Multiplicative.toAdd g i).val) *
            (∏ i : Fin r, _ ^ (Multiplicative.toAdd h i).val)
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ unit_pow_zmod_val_add ?_ _ _
        have hmem := inertiaRelator_mem_inertiaLevelIdeal O p N i
        rw [← Ideal.Quotient.eq_zero_iff_mem, inertiaRelator, map_sub, map_pow, map_one] at hmem
        exact sub_eq_zero.mp hmem }

private lemma idealOfVars_pow_le_ker_aeval_of_pow_eq_zero {O A : Type*} [CommRing O]
    [CommRing A] [Algebra O A] {r L : ℕ} (hL : 0 < L) {t : Fin r → A}
    (ht : ∀ i : Fin r, t i ^ L = 0) :
    ∀ p ∈ MvPolynomial.idealOfVars (Fin r) O ^ (r * L + 1), MvPolynomial.aeval t p = 0 := by
  intro p hp
  rw [MvPolynomial.mem_pow_idealOfVars_iff'] at hp
  rw [p.as_sum, map_sum]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  by_cases hdeg : d.degree < r * L + 1
  · rw [hp d hdeg, MvPolynomial.monomial_zero, map_zero]
  · have hex : ∃ i : Fin r, L ≤ d i := by
      by_contra hall
      push Not at hall
      have hsum : d.degree ≤ ∑ _i : Fin r, (L - 1) := by
        rw [Finsupp.degree_eq_sum]
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ Nat.zero_le _)
          (Finset.sum_le_sum fun i _ ↦ Nat.le_sub_one_of_lt (hall i))
      rw [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum
      rcases L with _ | L'
      · exact absurd hL (lt_irrefl 0)
      · rw [Nat.add_sub_cancel] at hsum
        have hmul : r * (L' + 1) = r * L' + r := Nat.mul_succ r L'
        rw [hmul] at hdeg
        omega
    rcases hex with ⟨i, hi⟩
    rw [MvPolynomial.aeval_monomial]
    have himem : i ∈ d.support := Finsupp.mem_support_iff.mpr (lt_of_lt_of_le hL hi).ne'
    have hprod_zero : (d.prod fun j k ↦ t j ^ k) = 0 := by
      rw [Finsupp.prod, ← Finset.mul_prod_erase d.support _ himem,
        ← Nat.add_sub_of_le hi, pow_add, ht i, zero_mul, zero_mul]
    rw [hprod_zero, mul_zero]

private def nilpotentExp {A : Type*} [MonoidWithZero A] {x : A} (hx : IsNilpotent x) : ℕ :=
  Classical.choose hx

private lemma pow_nilpotentExp {A : Type*} [MonoidWithZero A] {x : A} (hx : IsNilpotent x) :
    x ^ nilpotentExp hx = 0 := Classical.choose_spec hx

private lemma liftₐ_mk_apply {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (I : Ideal A) (f : A →ₐ[R] B) (hI : ∀ a ∈ I, f a = 0) (a : A) :
    Ideal.Quotient.liftₐ I f hI (Ideal.Quotient.mk I a) = f a := by
  rw [← Ideal.Quotient.mkₐ_eq_mk R, ← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]

/-- Algebraic formal power series evaluation along any nilpotent tuple `t : Fin r → A`
(`\label{thm:psa-inertia-group-eval}`). -/
@[no_expose]
def evalNilpotentAlgHom {O A : Type*} [CommRing O] [CommRing A] [Algebra O A]
    {r : ℕ} {t : Fin r → A} (ht : ∀ i : Fin r, IsNilpotent (t i)) :
    MvPowerSeries (Fin r) O →ₐ[O] A :=
  let fExp : Fin r → ℕ := fun i ↦ nilpotentExp (ht i)
  let L : ℕ := ∑ i : Fin r, fExp i + 1
  have hpow : ∀ i : Fin r, t i ^ L = 0 := fun i ↦ by
    have hle : fExp i ≤ L :=
      le_trans (Finset.single_le_sum (f := fExp) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
        (Nat.le_succ _)
    rw [← Nat.add_sub_of_le hle, pow_add, pow_nilpotentExp (ht i), zero_mul]
  (Ideal.Quotient.liftₐ (MvPolynomial.idealOfVars (Fin r) O ^ (r * L + 1))
    (MvPolynomial.aeval t)
    (idealOfVars_pow_le_ker_aeval_of_pow_eq_zero (Nat.succ_pos _) hpow)).comp
    ((MvPowerSeries.truncTotalAlgHom (Fin r) O (r * L + 1)).restrictScalars O)

/-- `evalNilpotentAlgHom` commutes with `MvPowerSeries.C` (`\label{thm:psa-inertia-group-eval}`). -/
@[scoped simp] theorem evalNilpotentAlgHom_C {O A : Type*} [CommRing O] [CommRing A] [Algebra O A]
    {r : ℕ} {t : Fin r → A} (ht : ∀ i : Fin r, IsNilpotent (t i)) (c : O) :
    evalNilpotentAlgHom ht (MvPowerSeries.C c) = algebraMap O A c :=
  (evalNilpotentAlgHom ht).commutes c

/-- `evalNilpotentAlgHom` evaluates `X i` to `t i` (`\label{thm:psa-inertia-group-eval}`). -/
@[scoped simp] theorem evalNilpotentAlgHom_X {O A : Type*} [CommRing O] [CommRing A] [Algebra O A]
    {r : ℕ} {t : Fin r → A} (ht : ∀ i : Fin r, IsNilpotent (t i)) (i : Fin r) :
    evalNilpotentAlgHom ht (MvPowerSeries.X i : MvPowerSeries (Fin r) O) = t i := by
  have halg : algebraMap (MvPolynomial (Fin r) O) (MvPowerSeries (Fin r) O)
      (MvPolynomial.X i) = MvPowerSeries.X i := by
    rw [MvPowerSeries.algebraMap_apply', MvPolynomial.coe_X, MvPowerSeries.map_X]
  rw [← halg]
  unfold evalNilpotentAlgHom
  rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.commutes,
    Ideal.Quotient.algebraMap_eq, liftₐ_mk_apply, MvPolynomial.aeval_X]

private lemma exists_add_one_pow_prime_sub {A : Type*} [CommRing A] {p : ℕ}
    (hp : p.Prime) (x : A) : ∃ y : A, (x + 1) ^ p - 1 = x ^ p + (p : A) * y := by
  have hexp := add_pow x (1 : A) p
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, one_pow, mul_one] at hexp
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [hm, Finset.sum_range_succ', pow_zero, Nat.choose_zero_right, Nat.cast_one,
    one_pow, one_mul, one_mul, ← hm] at hexp
  let c : ℕ → ℕ := fun k ↦ p.choose (k + 1) / p
  refine ⟨∑ k ∈ Finset.range m, (c k : A) * x ^ (k + 1), ?_⟩
  have hmid : ∑ k ∈ Finset.range m, x ^ (k + 1) * 1 ^ (p - (k + 1)) * (p.choose (k + 1) : A) =
      (p : A) * ∑ k ∈ Finset.range m, (c k : A) * x ^ (k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hc : p.choose (k + 1) = p * c k :=
      (Nat.mul_div_cancel' (hp.dvd_choose_self (Nat.succ_ne_zero k) (by omega))).symm
    rw [one_pow, mul_one, hc, Nat.cast_mul]
    ring
  rw [← hmid]
  linear_combination hexp

/-- When `p` is prime and `(p : A)` is nilpotent, `u ^ (p ^ N) = 1` implies `IsNilpotent (u - 1)`
(`\label{thm:psa-inertia-group-eval}`). -/
theorem isNilpotent_sub_one_of_pow_prime_pow_eq_one {A : Type*} [CommRing A] {p : ℕ}
    (hp : p.Prime) (hnil : IsNilpotent (p : A)) (N : ℕ) {u : A} (hu : u ^ (p ^ N) = 1) :
    IsNilpotent (u - 1) := by
  induction N generalizing u with
  | zero => exact ⟨1, by simpa only [pow_one, sub_eq_zero, pow_zero] using hu⟩
  | succ N ih =>
    have hnil' : IsNilpotent (u ^ p - 1) := ih (by rw [← pow_mul, ← pow_succ', hu])
    rcases exists_add_one_pow_prime_sub hp (u - 1) with ⟨y, hy⟩
    rw [sub_add_cancel] at hy
    have hxp : (u - 1) ^ p = (u ^ p - 1) - (p : A) * y := by linear_combination -hy
    have hpy : IsNilpotent ((p : A) * y) := by
      rcases hnil with ⟨k, hk⟩
      exact ⟨k, by rw [mul_pow, hk, zero_mul]⟩
    have hpow_nil : IsNilpotent ((u - 1) ^ p) := by
      rw [hxp, sub_eq_add_neg]
      exact Commute.isNilpotent_add (Commute.all _ _) hnil' hpy.neg
    rcases hpow_nil with ⟨m, hm⟩
    exact ⟨p * m, by rw [pow_mul, hm]⟩

/-- When `p` is prime and nilpotent in `O`, every `inertiaGroupGen O p N i` is nilpotent
(`\label{thm:psa-inertia-group-eval}`). -/
theorem isNilpotent_inertiaGroupGen {O : Type*} [CommRing O] {r : ℕ} (p N : ℕ)
    (hp : p.Prime) (hnil : IsNilpotent (p : O)) (i : Fin r) :
    IsNilpotent (inertiaGroupGen O p N i) := by
  have hnilA : IsNilpotent (p : InertiaGroupAlgebra O r p N) := by
    have hcast : (p : InertiaGroupAlgebra O r p N) =
        algebraMap O (InertiaGroupAlgebra O r p N) (p : O) := by rw [map_natCast]
    rw [hcast]
    exact hnil.map (algebraMap O (InertiaGroupAlgebra O r p N))
  simpa only [add_sub_cancel_left] using
    isNilpotent_sub_one_of_pow_prime_pow_eq_one hp hnilA N
      (one_add_inertiaGroupGen_pow_eq_one O p N i)

/-- Canonical `O`-algebra evaluation `MvPowerSeries (Fin r) O →ₐ[O] InertiaGroupAlgebra O r p N`
when `p` is prime and nilpotent in `O` (`\label{thm:psa-inertia-group-eval}`). -/
def inertiaPowerSeriesEval (O : Type*) [CommRing O] (r p N : ℕ)
    (hp : p.Prime) (hnil : IsNilpotent (p : O)) :
    MvPowerSeries (Fin r) O →ₐ[O] InertiaGroupAlgebra O r p N :=
  evalNilpotentAlgHom (fun i : Fin r ↦ isNilpotent_inertiaGroupGen p N hp hnil i)

/-- `inertiaPowerSeriesEval` maps `X i` to `t_i` (`\label{thm:psa-inertia-group-eval}`). -/
@[scoped simp] theorem inertiaPowerSeriesEval_X (O : Type*) [CommRing O] (r p N : ℕ)
    (hp : p.Prime) (hnil : IsNilpotent (p : O)) (i : Fin r) :
    inertiaPowerSeriesEval O r p N hp hnil (MvPowerSeries.X i) = inertiaGroupGen O p N i :=
  evalNilpotentAlgHom_X _ i

/-- `inertiaPowerSeriesEval` commutes with `C` (`\label{thm:psa-inertia-group-eval}`). -/
@[scoped simp] theorem inertiaPowerSeriesEval_C (O : Type*) [CommRing O] (r p N : ℕ)
    (hp : p.Prime) (hnil : IsNilpotent (p : O)) (c : O) :
    inertiaPowerSeriesEval O r p N hp hnil (MvPowerSeries.C c) =
      algebraMap O (InertiaGroupAlgebra O r p N) c := evalNilpotentAlgHom_C _ c

/-- `inertiaLevelIdeal O r p N` lies in the kernel of `inertiaPowerSeriesEval`
(`\label{thm:psa-inertia-group-eval}`). -/
theorem inertiaLevelIdeal_le_ker_inertiaPowerSeriesEval (O : Type*) [CommRing O] (r p N : ℕ)
    (hp : p.Prime) (hnil : IsNilpotent (p : O)) :
    inertiaLevelIdeal O r p N ≤ RingHom.ker (inertiaPowerSeriesEval O r p N hp hnil) := by
  rw [inertiaLevelIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  change inertiaPowerSeriesEval O r p N hp hnil ((1 + MvPowerSeries.X i) ^ (p ^ N) - 1) = 0
  rw [map_sub, map_pow, map_add, map_one, inertiaPowerSeriesEval_X]
  exact inertiaGroupRelator_eq_zero O p N i

private lemma single_eq_prod_one_add_inertiaGroupGen {O : Type*} [CommRing O]
    {r p N : ℕ} [NeZero (p ^ N)] (g : InertiaGroup r p N) :
    AddMonoidAlgebra.single g (1 : O) =
      ∏ i : Fin r, (1 + inertiaGroupGen O p N i) ^ (g i).val := by
  have hg_sum : g = ∑ i : Fin r, (g i).val • Pi.single i (1 : ZMod (p ^ N)) := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_one, ZMod.natCast_zmod_val]
    · intro i _ hij
      rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hij), smul_zero]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  have hprod_single : ∀ s : Finset (Fin r),
      (∏ i ∈ s, AddMonoidAlgebra.single ((g i).val • Pi.single i (1 : ZMod (p ^ N))) (1 : O)) =
        AddMonoidAlgebra.single (∑ i ∈ s, (g i).val • Pi.single i (1 : ZMod (p ^ N))) (1 : O) := by
    intro s
    classical
    refine Finset.induction_on s ?_ fun i t hit ih ↦ ?_
    · rw [Finset.prod_empty, Finset.sum_empty, AddMonoidAlgebra.one_def]
    · rw [Finset.prod_insert hit, ih, AddMonoidAlgebra.single_mul_single, one_mul,
        Finset.sum_insert hit]
  conv_lhs => rw [hg_sum]
  rw [← hprod_single Finset.univ]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← single_nsmul_one]
  congr 1
  simp only [inertiaGroupGen, add_sub_cancel]

private lemma comp_groupAlgebraToInertiaQuotient {O : Type*} [CommRing O] (r p N : ℕ)
    (hp : p.Prime) (hnil : IsNilpotent (p : O)) :
    let _hne : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
    (Ideal.Quotient.liftₐ (inertiaLevelIdeal O r p N)
      (inertiaPowerSeriesEval O r p N hp hnil)
      (fun _ ha ↦ RingHom.mem_ker.mp
        (inertiaLevelIdeal_le_ker_inertiaPowerSeriesEval O r p N hp hnil ha))).comp
      (groupAlgebraToInertiaQuotient O r p N) = AlgHom.id O (InertiaGroupAlgebra O r p N) := by
  let _hne : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  refine (AddMonoidAlgebra.lift O (InertiaGroupAlgebra O r p N)
    (InertiaGroup r p N)).symm.injective (MonoidHom.ext fun x ↦ ?_)
  rw [AddMonoidAlgebra.lift_symm_apply, AddMonoidAlgebra.lift_symm_apply, AlgHom.comp_apply,
    AlgHom.id_apply, groupAlgebraToInertiaQuotient, AddMonoidAlgebra.lift_single, one_smul]
  change Ideal.Quotient.liftₐ _ _ _
      (∏ i : Fin r,
        (Ideal.Quotient.mk (inertiaLevelIdeal O r p N) (1 + MvPowerSeries.X i)) ^
          (x.toAdd i).val) =
    AddMonoidAlgebra.single x.toAdd (1 : O)
  simp only [← map_pow, ← map_prod]
  rw [liftₐ_mk_apply, map_prod, single_eq_prod_one_add_inertiaGroupGen (O := O) x.toAdd]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [map_pow, map_add, map_one, inertiaPowerSeriesEval_X]

/-- `inertiaPowerSeriesEval` is surjective onto `InertiaGroupAlgebra O r p N`
(`\label{thm:psa-inertia-group-eval}`). -/
theorem inertiaPowerSeriesEval_surjective (O : Type*) [CommRing O] (r p N : ℕ)
    (hp : p.Prime) (hnil : IsNilpotent (p : O)) :
    Function.Surjective (inertiaPowerSeriesEval O r p N hp hnil) := fun x ↦ by
  let _hne : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  have hcomp := DFunLike.congr_fun (comp_groupAlgebraToInertiaQuotient r p N hp hnil) x
  rcases Ideal.Quotient.mk_surjective (groupAlgebraToInertiaQuotient O r p N x) with ⟨f, hf⟩
  exact ⟨f, by rwa [AlgHom.comp_apply, ← hf] at hcomp⟩

private lemma pow_augIdeal_le_inertiaLevelIdeal_of_nilpotent {O : Type*} [CommRing O]
    (r p N : ℕ) (hp : p.Prime) (hnil : IsNilpotent (p : O)) :
    ∃ K : ℕ, augIdeal O r ^ K ≤ inertiaLevelIdeal O r p N := by
  let Q := MvPowerSeries (Fin r) O ⧸ inertiaLevelIdeal O r p N
  let qmk : MvPowerSeries (Fin r) O →+* Q := Ideal.Quotient.mk (inertiaLevelIdeal O r p N)
  have hnilQ : IsNilpotent (p : Q) := by
    have hcast : (p : Q) = qmk (MvPowerSeries.C (p : O)) := by rw [map_natCast, map_natCast]
    rw [hcast]
    exact (hnil.map MvPowerSeries.C).map qmk
  have hx_nil : ∀ i : Fin r, IsNilpotent (qmk (MvPowerSeries.X i)) := fun i ↦ by
    have hpow : (qmk (1 + MvPowerSeries.X i)) ^ (p ^ N) = 1 := by
      have hmem := inertiaRelator_mem_inertiaLevelIdeal O p N i
      rw [← Ideal.Quotient.eq_zero_iff_mem, inertiaRelator, map_sub, map_pow, map_one] at hmem
      exact sub_eq_zero.mp hmem
    simpa only [map_add, map_one, add_sub_cancel_left] using
      isNilpotent_sub_one_of_pow_prime_pow_eq_one hp hnilQ N hpow
  let fExp : Fin r → ℕ := fun i ↦ Classical.choose (hx_nil i)
  let L : ℕ := ∑ i : Fin r, fExp i + 1
  have hpowL : ∀ i : Fin r, (qmk (MvPowerSeries.X i)) ^ L = 0 := fun i ↦ by
    have hle : fExp i ≤ L :=
      le_trans (Finset.single_le_sum (f := fExp) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
        (Nat.le_succ _)
    rw [← Nat.add_sub_of_le hle, pow_add, Classical.choose_spec (hx_nil i), zero_mul]
  refine ⟨r * L + 1, ?_⟩
  rw [augIdeal_eq_span_X]
  intro f hf
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hker_map : Ideal.map qmk
      (Ideal.span (Set.range (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)) ^
        (r * L + 1)) = ⊥ := by
    rw [Ideal.map_pow, Ideal.map_span, ← le_bot_iff]
    have hspan_eq : Ideal.span (qmk '' Set.range
        (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)) =
        Ideal.map (MvPolynomial.aeval (R := O) (fun i : Fin r ↦ qmk (MvPowerSeries.X i))).toRingHom
          (MvPolynomial.idealOfVars (Fin r) O) := by
      rw [MvPolynomial.idealOfVars, Ideal.map_span]
      exact congr_arg Ideal.span (Set.ext fun _ ↦ by
        simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X])
    rw [hspan_eq, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap, Ideal.mem_bot]
    exact idealOfVars_pow_le_ker_aeval_of_pow_eq_zero (Nat.succ_pos _) hpowL P hP
  have hmem_map := Ideal.mem_map_of_mem qmk hf
  rwa [hker_map, Ideal.mem_bot] at hmem_map

/-- Fundamental Taylor–Wiles–Diamond finite-level `O`-algebra isomorphism between
`MvPowerSeries (Fin r) O ⧸ inertiaLevelIdeal O r p N` and `InertiaGroupAlgebra O r p N`
when `p` is prime and nilpotent in `O` (`\label{thm:psa-inertia-group-eval}`). -/
@[no_expose]
def quotientInertiaLevelIdealAlgEquiv (O : Type*) [CommRing O] (r p N : ℕ)
    (hp : p.Prime) (hnil : IsNilpotent (p : O)) :
    (MvPowerSeries (Fin r) O ⧸ inertiaLevelIdeal O r p N) ≃ₐ[O] InertiaGroupAlgebra O r p N := by
  let _hne : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  let evQ : (MvPowerSeries (Fin r) O ⧸ inertiaLevelIdeal O r p N) →ₐ[O]
      InertiaGroupAlgebra O r p N :=
    Ideal.Quotient.liftₐ (inertiaLevelIdeal O r p N) (inertiaPowerSeriesEval O r p N hp hnil)
      (fun _ ha ↦ RingHom.mem_ker.mp
        (inertiaLevelIdeal_le_ker_inertiaPowerSeriesEval O r p N hp hnil ha))
  let invQ := groupAlgebraToInertiaQuotient O r p N
  have hright : ∀ g : InertiaGroupAlgebra O r p N, evQ (invQ g) = g :=
    fun g ↦ DFunLike.congr_fun (comp_groupAlgebraToInertiaQuotient r p N hp hnil) g
  have hleft : ∀ q : MvPowerSeries (Fin r) O ⧸ inertiaLevelIdeal O r p N, invQ (evQ q) = q := by
    have hX_inv : ∀ i : Fin r, invQ (inertiaGroupGen O p N i) =
        Ideal.Quotient.mk (inertiaLevelIdeal O r p N) (MvPowerSeries.X i) := fun i ↦ by
      simp only [inertiaGroupGen, map_sub, map_one]
      have hu_pow : (Ideal.Quotient.mk (inertiaLevelIdeal O r p N)
          (1 + MvPowerSeries.X i)) ^ (p ^ N) = 1 := by
        have hm := inertiaRelator_mem_inertiaLevelIdeal O p N i
        rw [← Ideal.Quotient.eq_zero_iff_mem, inertiaRelator, map_sub, map_pow, map_one] at hm
        exact sub_eq_zero.mp hm
      have hsingle : invQ (AddMonoidAlgebra.single (Pi.single i (1 : ZMod (p ^ N))) (1 : O)) =
          Ideal.Quotient.mk (inertiaLevelIdeal O r p N) (1 + MvPowerSeries.X i) := by
        change groupAlgebraToInertiaQuotient O r p N
          (AddMonoidAlgebra.single (Pi.single i (1 : ZMod (p ^ N))) (1 : O)) = _
        rw [groupAlgebraToInertiaQuotient, AddMonoidAlgebra.lift_single, one_smul]
        change (∏ j : Fin r,
          (Ideal.Quotient.mk (inertiaLevelIdeal O r p N) (1 + MvPowerSeries.X j)) ^
            ((Pi.single i (1 : ZMod (p ^ N)) : InertiaGroup r p N) j).val) = _
        rw [Finset.prod_eq_single i]
        · rw [Pi.single_eq_same, ZMod.val_one_eq_one_mod]
          have hdiv := Nat.div_add_mod 1 (p ^ N)
          conv_rhs => rw [← pow_one (Ideal.Quotient.mk _ _), ← hdiv, pow_add, pow_mul,
            hu_pow, one_pow, one_mul]
        · intro j _ hji
          rw [Pi.single_eq_of_ne hji, ZMod.val_zero, pow_zero]
        · exact fun hi ↦ absurd (Finset.mem_univ i) hi
      rw [hsingle, map_add, map_one, add_sub_cancel_left]
    intro q
    rcases Ideal.Quotient.mk_surjective q with ⟨f, rfl⟩
    rcases pow_augIdeal_le_inertiaLevelIdeal_of_nilpotent r p N hp hnil with ⟨K, hK⟩
    have hrem : f - ↑(MvPowerSeries.truncTotal K f) ∈ augIdeal O r ^ K :=
      mem_pow_augIdeal_iff.mpr fun m hm ↦ by
        rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hm, sub_self]
    rw [Ideal.Quotient.eq.mpr (hK hrem)]
    have hpoly_hom : (invQ.comp evQ).comp
        ((Ideal.Quotient.mkₐ O (inertiaLevelIdeal O r p N)).comp
          (MvPolynomial.coeToMvPowerSeries.algHom O)) =
        (Ideal.Quotient.mkₐ O (inertiaLevelIdeal O r p N)).comp
          (MvPolynomial.coeToMvPowerSeries.algHom O) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, MvPolynomial.coeToMvPowerSeries.algHom_apply,
        MvPolynomial.coe_X, Ideal.Quotient.mkₐ_eq_mk]
      change invQ (inertiaPowerSeriesEval O r p N hp hnil _) = _
      rw [MvPowerSeries.map_X, inertiaPowerSeriesEval_X, hX_inv]
    exact DFunLike.congr_fun hpoly_hom (MvPowerSeries.truncTotal K f)
  exact AlgEquiv.ofAlgHom evQ invQ (AlgHom.ext hright) (AlgHom.ext hleft)

/-! ### 5. Sharpness Counterexample in $\mathbb{Z}[X]$ and Concrete Producer Witnesses -/

/-- In `Polynomial ℤ`, `1 - 2 * Polynomial.X` is not a unit
(`\label{thm:psa-polynomial-counterexample}`). -/
theorem not_isUnit_one_sub_two_mul_X : ¬ IsUnit (1 - 2 * Polynomial.X : Polynomial ℤ) := by
  intro hunit
  have heval : IsUnit (Polynomial.eval (-1 : ℤ) (1 - 2 * Polynomial.X)) :=
    hunit.map (Polynomial.evalRingHom (-1 : ℤ))
  have hval : Polynomial.eval (-1 : ℤ) (1 - 2 * Polynomial.X) = (3 : ℤ) := by
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    norm_num
  rw [hval, Int.isUnit_iff] at heval
  omega

/-- Sharpness counterexample: `Polynomial.X ∉ Ring.jacobson (Polynomial ℤ)`
(`\label{thm:psa-polynomial-counterexample}`). -/
theorem polynomial_X_not_mem_jacobson :
    (Polynomial.X : Polynomial ℤ) ∉ Ring.jacobson (Polynomial ℤ) := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro hjac
  rcases hjac (-2 : Polynomial ℤ) with ⟨z, hz⟩
  rw [Ideal.mem_bot] at hz
  exact not_isUnit_one_sub_two_mul_X (IsUnit.of_mul_eq_one z (by linear_combination hz))

/-- Producer witness over `O = ℤ` in `r = 1` variable (`\label{prop:psa-concrete-witnesses}`). -/
theorem witness_int_one_var :
    (augAlgHom ℤ 1 (1 + MvPowerSeries.X 0 : DiamondEnvelope ℤ 1) = 1) ∧
    ((MvPowerSeries.X 0 : DiamondEnvelope ℤ 1) ∈ augIdeal ℤ 1) ∧
    (quotientAugIdealAlgEquiv ℤ 1
      (Ideal.Quotient.mk (augIdeal ℤ 1) (MvPowerSeries.C (7 : ℤ) + MvPowerSeries.X 0)) = 7) ∧
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin 1) ℤ)
      (MvPowerSeries.C (5 : ℤ) :: List.ofFn (MvPowerSeries.X : Fin 1 → MvPowerSeries (Fin 1) ℤ)) ∧
    (inertiaRelator ℤ 5 1 (0 : Fin 1) ∈ inertiaLevelIdeal ℤ 1 5 1) ∧
    (groupAlgebraToInertiaQuotient ℤ 1 5 1 (1 : InertiaGroupAlgebra ℤ 1 5 1) = 1) := by
  refine ⟨?_, X_mem_augIdeal ℤ 0, ?_, ?_, inertiaRelator_mem_inertiaLevelIdeal ℤ 5 1 0, map_one _⟩
  · rw [map_add, map_one, augAlgHom_X, add_zero]
  · rw [quotientAugIdealAlgEquiv_mk, map_add, MvPowerSeries.constantCoeff_C,
      MvPowerSeries.constantCoeff_X, add_zero]
  · refine isRegular_uniformizer_cons_X 1
      (fun a b hab ↦ mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0) hab) ?_
    rw [Int.isUnit_iff]
    omega

/-- Producer witness over `O = ℤ` in `r = 2` variables (`\label{prop:psa-concrete-witnesses}`). -/
theorem witness_int_two_vars :
    (killLastVar ℤ 1 (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2)) =
      MvPowerSeries.X (0 : Fin 1)) ∧
    (killVar ℤ 1 0 (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2)) =
      MvPowerSeries.X (0 : Fin 1)) ∧
    (quotientSpanXLastAlgEquiv ℤ 1
      (Ideal.Quotient.mk _ (MvPowerSeries.C (11 : ℤ) : DiamondEnvelope ℤ 2)) =
      MvPowerSeries.C (11 : ℤ)) ∧
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin 2) ℤ)
      (List.ofFn (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) ℤ)) ∧
    (inertiaLevelIdeal ℤ 2 3 2 ≤ inertiaLevelIdeal ℤ 2 3 1) ∧
    (groupAlgebraToInertiaQuotient ℤ 2 3 1 (0 : InertiaGroupAlgebra ℤ 2 3 1) = 0) := by
  refine ⟨?_, ?_, (quotientSpanXLastAlgEquiv ℤ 1).commutes (11 : ℤ), isRegular_X_list ℤ 2,
    inertiaLevelIdeal_le_of_le ℤ 2 3 (by norm_num : 1 ≤ 2), map_zero _⟩
  · change killLastVar ℤ 1 (MvPowerSeries.X (0 : Fin 1).castSucc +
      MvPowerSeries.X (Fin.last 1)) = _
    rw [map_add, killLastVar_X_castSucc, killLastVar_X_last, add_zero]
  · change killVar ℤ 1 0 (MvPowerSeries.X 0 +
      MvPowerSeries.X ((0 : Fin 2).succAbove (0 : Fin 1))) = _
    rw [map_add, killVar_X_self, killVar_X_succAbove, zero_add]

/-- Producer witness over `O = ZMod (3 ^ 2)` (`r = 1`) (`\label{prop:psa-concrete-witnesses}`). -/
theorem witness_zmod_nine_one_var :
    have _hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    let hmax := span_prime_eq_maximalIdeal_zmod_pow 3 2
    let hnil : IsNilpotent ((3 : ℕ) : ZMod (3 ^ 2)) := ⟨2, by decide⟩
    (maximalIdealQuotientAlgEquiv 1 hmax 1 = 1) ∧ (residueFieldAlgEquiv 1 hmax 1 = 1) ∧
    (evalNilpotentAlgHom (O := ZMod (3 ^ 2)) (r := 1) (t := fun _ : Fin 1 ↦ (3 : ZMod (3 ^ 2)))
      (fun _ ↦ hnil) (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) (ZMod (3 ^ 2))) = 3) ∧
    (inertiaPowerSeriesEval (ZMod (3 ^ 2)) 1 3 1 (by decide) hnil (MvPowerSeries.X 0) =
      inertiaGroupGen (ZMod (3 ^ 2)) 3 1 0) ∧
    ((quotientInertiaLevelIdealAlgEquiv (ZMod (3 ^ 2)) 1 3 1 (by decide) hnil) 1 = 1) := by
  have _hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  let hnil : IsNilpotent ((3 : ℕ) : ZMod (3 ^ 2)) := ⟨2, by decide⟩
  exact ⟨map_one _, map_one _, evalNilpotentAlgHom_X _ 0,
    inertiaPowerSeriesEval_X _ 1 3 1 _ hnil 0, map_one _⟩

/-- Producer witness over `O = ZMod (3 ^ 2)` (`r = 2`) (`\label{prop:psa-concrete-witnesses}`). -/
theorem witness_zmod_nine_two_vars :
    have _hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    let hmax := span_prime_eq_maximalIdeal_zmod_pow 3 2
    let hnil : IsNilpotent ((3 : ℕ) : ZMod (3 ^ 2)) := ⟨2, by decide⟩
    (augAlgHom (ZMod (3 ^ 2)) 2 (MvPowerSeries.C (4 : ZMod (3 ^ 2))) = 4) ∧
    ((MvPowerSeries.X 1 : DiamondEnvelope (ZMod (3 ^ 2)) 2) ∈ augIdeal (ZMod (3 ^ 2)) 2) ∧
    (killLastVar (ZMod (3 ^ 2)) 1 (MvPowerSeries.X (Fin.last 1)) = 0) ∧
    (quotientSpanXLastAlgEquiv (ZMod (3 ^ 2)) 1 1 = 1) ∧
    (residueFieldAlgEquiv 2 hmax 0 = 0) ∧
    Function.Surjective
      (quotientInertiaLevelIdealAlgEquiv (ZMod (3 ^ 2)) 2 3 1 (by decide) hnil) := by
  have _hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  let hnil : IsNilpotent ((3 : ℕ) : ZMod (3 ^ 2)) := ⟨2, by decide⟩
  exact ⟨augAlgHom_C _ 2 4, X_mem_augIdeal _ 1, killLastVar_X_last _ 1, map_one _, map_zero _,
    (quotientInertiaLevelIdealAlgEquiv _ 2 3 1 _ hnil).surjective⟩

end

end NumberTheory.GaloisRepresentations.PatchedModuleFlatness.PowerSeriesAugmentation
