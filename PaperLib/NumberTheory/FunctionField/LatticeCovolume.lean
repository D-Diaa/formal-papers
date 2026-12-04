/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldLocal
public import PaperLib.NumberTheory.LocalField.TateIntegral
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Holomorphy Lattices, Riemann–Roch Cocompactness, and Covolume Formulas

For an algebraic function field `K / k` of genus `g` over a finite field `k` of cardinality `q`
and a place `ν` of `K / k`, the affine holomorphy ring
`R_ν = TauCeti.holomorphyRing ({ν}ᶜ : Set (TauCeti.Place k K))` embeds into `K_ν = ν.Completion`
as a discrete additive subgroup `holomorphyLattice ν`, and its `s`-fold product embeds into
`Fin s → ν.Completion` as `holomorphyProductLattice ν s`.

Using `Divisor.degree_principal` to show `R_ν ∩ valuationBall K_ν 1 = {0}` and the asymptotic
Riemann–Roch theorem over an exact constant field (`IsIntegrallyClosedIn k K`) to prove single-step
quotient saturation and cocompact splitting `K_ν = R_ν + valuationBall K_ν (-M)`, this module
constructs an explicit compact-open strict additive fundamental domain for `R_ν^s` in `K_ν^s`,
evaluates its normalized Haar covolume as `q ^ ((g - 1) * s)`, proves `SL_s(K_ν)`-invariance, and
instantiates the formula on `RatFunc (ZMod 2)` at `Place.infty (ZMod 2)`.

## Main declarations

* `PaperLib.FunctionFieldLattice.holomorphyEmbedding`,
  `PaperLib.FunctionFieldLattice.holomorphyLattice`,
  `PaperLib.FunctionFieldLattice.holomorphyProductLattice`: embedding of `R_ν` into
  `ν.Completion` and its rank-`1` and rank-`s` additive lattices.
* `PaperLib.FunctionFieldLattice.valuationBall_completion_eq_filtration`,
  `PaperLib.FunctionFieldLattice.holomorphyLattice_inter_valuationBall_one`,
  `PaperLib.FunctionFieldLattice.one_le_normalizedAbsoluteValue_of_mem_holomorphyLattice`,
  `PaperLib.FunctionFieldLattice.discreteTopology_holomorphyLattice`,
  `PaperLib.FunctionFieldLattice.discreteTopology_holomorphyProductLattice`,
  `PaperLib.FunctionFieldLattice.countable_holomorphyLattice`,
  `PaperLib.FunctionFieldLattice.countable_holomorphyProductLattice`: filtration bridge, norm lower
  bound, discreteness, and countability.
* `PaperLib.FunctionFieldLattice.holomorphyLattice_inter_valuationBall_neg`,
  `PaperLib.FunctionFieldLattice.natCard_holomorphyLattice_inter_valuationBall_neg`,
  `PaperLib.FunctionFieldLattice.riemannRochThreshold`,
  `PaperLib.FunctionFieldLattice.valuationBall_neg_succ_subset_holomorphyLattice_add`,
  `PaperLib.FunctionFieldLattice.exists_mem_holomorphyLattice_sub_mem_valuationBall`: Riemann–Roch
  intersections and cocompact splitting.
* `PaperLib.FunctionFieldLattice.holomorphyFundamentalDomainOne`,
  `PaperLib.FunctionFieldLattice.holomorphyFundamentalDomain`,
  `PaperLib.FunctionFieldLattice.isAddFundamentalDomain_holomorphyFundamentalDomainOne`,
  `PaperLib.FunctionFieldLattice.localAddHaar_holomorphyFundamentalDomainOne`,
  `PaperLib.FunctionFieldLattice.covolume_holomorphyLattice`,
  `PaperLib.FunctionFieldLattice.isAddFundamentalDomain_holomorphyFundamentalDomain`,
  `PaperLib.FunctionFieldLattice.covolume_holomorphyProductLattice`,
  `PaperLib.FunctionFieldLattice.covolume_holomorphyProductLattice_of_measure_integerBox_eq_one`:
  compact-open strict fundamental domains and covolume `q ^ ((g - 1) * s)`.
* `PaperLib.MeasureTheory.addHaar_image_specialLinearGroup`,
  `PaperLib.MeasureTheory.measurePreserving_specialLinearGroup`,
  `PaperLib.MeasureTheory.isAddFundamentalDomain_image_specialLinearGroup`,
  `PaperLib.MeasureTheory.addCovolume_map_specialLinearGroup`,
  `PaperLib.FunctionFieldLattice.covolume_map_specialLinearGroup_holomorphyProductLattice`:
  `SL_s`-invariance of Haar measure, fundamental domains, and covolume.
* `PaperLib.FunctionFieldLattice.covolume_holomorphyProductLattice_ratFunc_zmod_two_one`,
  `PaperLib.FunctionFieldLattice.covolume_holomorphyProductLattice_ratFunc_zmod_two`:
  `RatFunc (ZMod 2)` witnesses.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel TauCeti TauCeti.AlgebraicGeometry
  TauCeti.FunctionField
open scoped ENNReal NNRat NNReal Pointwise WithZero

namespace PaperLib.FunctionFieldLattice

/-! ### 1. Holomorphy embedding, lattice, and filtration quotients -/

section EmbeddingAndLattice

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Canonical ring embedding of `R_ν = holomorphyRing ({ν}ᶜ : Set (Place k K))` into
`ν.Completion`. -/
@[expose] noncomputable def holomorphyEmbedding (ν : Place k K) :
    ↥(holomorphyRing ({ν}ᶜ : Set (Place k K))) →+* ν.Completion :=
  ν.completionEmbedding.toRingHom.comp (holomorphyRing ({ν}ᶜ : Set (Place k K))).val.toRingHom

/-- Defining formula for `holomorphyEmbedding`. -/
theorem holomorphyEmbedding_def (ν : Place k K) :
    holomorphyEmbedding ν =
      ν.completionEmbedding.toRingHom.comp
        (holomorphyRing ({ν}ᶜ : Set (Place k K))).val.toRingHom := rfl

/-- Evaluation of `holomorphyEmbedding ν` on an element of `R_ν`. -/
@[simp, grind =]
theorem holomorphyEmbedding_apply (ν : Place k K)
    (r : ↥(holomorphyRing ({ν}ᶜ : Set (Place k K)))) :
    holomorphyEmbedding ν r = ν.completionEmbedding (r : K) := rfl

/-- The holomorphy embedding `R_ν →+* ν.Completion` is injective. -/
theorem holomorphyEmbedding_injective (ν : Place k K) :
    Function.Injective (holomorphyEmbedding ν) := fun _ _ h ↦
  Subtype.ext (ν.completionEmbedding.injective h)

/-- Image of the affine holomorphy ring `R_ν` in `ν.Completion` as an additive subgroup. -/
@[expose] noncomputable def holomorphyLattice (ν : Place k K) : AddSubgroup ν.Completion :=
  (holomorphyEmbedding ν).range.toAddSubgroup

/-- Defining formula for `holomorphyLattice`. -/
theorem holomorphyLattice_def (ν : Place k K) :
    holomorphyLattice ν = (holomorphyEmbedding ν).range.toAddSubgroup := rfl

/-- Membership characterization for `holomorphyLattice ν`. -/
@[grind =]
theorem mem_holomorphyLattice_iff {ν : Place k K} {x : ν.Completion} :
    x ∈ holomorphyLattice ν ↔
      ∃ r : ↥(holomorphyRing ({ν}ᶜ : Set (Place k K))), holomorphyEmbedding ν r = x := Iff.rfl

/-- Membership in `holomorphyLattice ν` in terms of elements of `K`. -/
theorem mem_holomorphyLattice_iff_exists_mem {ν : Place k K} {x : ν.Completion} :
    x ∈ holomorphyLattice ν ↔
      ∃ r ∈ holomorphyRing ({ν}ᶜ : Set (Place k K)), ν.completionEmbedding r = x :=
  ⟨fun ⟨r, hr⟩ ↦ ⟨r.1, r.2, hr⟩, fun ⟨r, hr, hx⟩ ↦ ⟨⟨r, hr⟩, hx⟩⟩

/-- The `s`-fold product holomorphy lattice `R_ν^s` inside `Fin s → ν.Completion`. -/
@[expose] noncomputable def holomorphyProductLattice (ν : Place k K) (s : ℕ) :
    AddSubgroup (Fin s → ν.Completion) :=
  ((holomorphyEmbedding ν).toAddMonoidHom.compLeft (Fin s)).range

/-- Defining formula for `holomorphyProductLattice`. -/
theorem holomorphyProductLattice_def (ν : Place k K) (s : ℕ) :
    holomorphyProductLattice ν s =
      ((holomorphyEmbedding ν).toAddMonoidHom.compLeft (Fin s)).range := rfl

/-- Coordinatewise membership characterization for `holomorphyProductLattice ν s`. -/
@[grind =]
theorem mem_holomorphyProductLattice_iff {ν : Place k K} {s : ℕ} {x : Fin s → ν.Completion} :
    x ∈ holomorphyProductLattice ν s ↔ ∀ i : Fin s, x i ∈ holomorphyLattice ν := by
  rw [holomorphyProductLattice_def, AddMonoidHom.mem_range]
  refine ⟨fun ⟨f, hf⟩ i ↦ ⟨f i, congrFun hf i⟩, fun hx ↦ ?_⟩
  choose f hf using fun i ↦ mem_holomorphyLattice_iff.mp (hx i)
  exact ⟨f, funext hf⟩

/-- `holomorphyProductLattice ν s` equals the `AddSubgroup.pi` product of `holomorphyLattice ν`. -/
theorem holomorphyProductLattice_eq_pi (ν : Place k K) (s : ℕ) :
    holomorphyProductLattice ν s = AddSubgroup.pi Set.univ fun _ : Fin s ↦ holomorphyLattice ν := by
  ext x; simp [mem_holomorphyProductLattice_iff, AddSubgroup.mem_pi]

/-- As a set, `holomorphyProductLattice ν s` is the image of `Fin s → R_ν` in
`Fin s → ν.Completion`. -/
theorem coe_holomorphyProductLattice_eq_range (ν : Place k K) (s : ℕ) :
    (holomorphyProductLattice ν s : Set (Fin s → ν.Completion)) =
      Set.range fun (f : Fin s → ↥(holomorphyRing ({ν}ᶜ : Set (Place k K)))) (i : Fin s) ↦
        holomorphyEmbedding ν (f i) := by
  ext x; rw [SetLike.mem_coe, holomorphyProductLattice_def, AddMonoidHom.mem_range]; rfl

private noncomputable def holomorphySubmodule (ν : Place k K) : Submodule k ν.Completion :=
  (holomorphyRing ({ν}ᶜ : Set (Place k K))).toSubmodule.map ν.completionEmbedding.toLinearMap

private lemma mem_holomorphySubmodule_iff {ν : Place k K} {x : ν.Completion} :
    x ∈ holomorphySubmodule ν ↔ x ∈ holomorphyLattice ν := by
  rw [holomorphySubmodule, Submodule.mem_map, mem_holomorphyLattice_iff_exists_mem]; rfl

/-- For `a ≤ b`, the completed filtration quotient `𝔪_ν^a / 𝔪_ν^b` has `k`-dimension
`(b - a).toNat * ν.degree`. -/
theorem finrank_quotient_completionPlace_filtration (ν : Place k K) {a b : ℤ} (hab : a ≤ b) :
    Module.finrank k
        (↥(ν.completionPlace.filtration a) ⧸
          (ν.completionPlace.filtration b).submoduleOf (ν.completionPlace.filtration a)) =
      (b - a).toNat * ν.degree := by
  rw [(ν.completionFiltrationQuotientEquiv a b).symm.finrank_eq]
  have h := ν.finrank_quotient_filtration hab
  have hsub : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
  have h' : (Module.finrank k (↥(ν.filtration a) ⧸
      (ν.filtration b).submoduleOf (ν.filtration a)) : ℤ) =
      (((b - a).toNat * ν.degree : ℕ) : ℤ) := by rw [h, Nat.cast_mul, hsub]
  exact_mod_cast h'

private lemma finiteDimensional_quotient_completionPlace_filtration (hK : IsFunctionField k K)
    (ν : Place k K) (a b : ℤ) :
    FiniteDimensional k
      (↥(ν.completionPlace.filtration a) ⧸
        (ν.completionPlace.filtration b).submoduleOf (ν.completionPlace.filtration a)) := by
  have _ := ν.finiteDimensional_residueField hK
  have _ := ν.finiteDimensional_quotient_filtration a b
  exact Module.Finite.equiv (ν.completionFiltrationQuotientEquiv a b)

/-- For `a ≤ b`, the completed filtration quotient `𝔪_ν^a / 𝔪_ν^b` has cardinality
`Nat.card k ^ ((b - a).toNat * ν.degree)`. -/
theorem natCard_quotient_completionPlace_filtration (hK : IsFunctionField k K) (ν : Place k K)
    {a b : ℤ} (hab : a ≤ b) :
    Nat.card
        (↥(ν.completionPlace.filtration a) ⧸
          (ν.completionPlace.filtration b).submoduleOf (ν.completionPlace.filtration a)) =
      Nat.card k ^ ((b - a).toNat * ν.degree) := by
  have _ := finiteDimensional_quotient_completionPlace_filtration hK ν a b
  rw [Module.natCard_eq_pow_finrank (K := k), finrank_quotient_completionPlace_filtration ν hab]

/-- Image of the Riemann–Roch space `L(m · ν)` in `ν.Completion` as a `k`-submodule. -/
@[expose] noncomputable def riemannRochCompletionSubmodule (ν : Place k K) (m : ℤ) :
    Submodule k ν.Completion :=
  (riemannRochSpace (m • WeilDivisor.ofPoint ν)).map ν.completionEmbedding.toLinearMap

/-- Defining formula for `riemannRochCompletionSubmodule`. -/
theorem riemannRochCompletionSubmodule_def (ν : Place k K) (m : ℤ) :
    riemannRochCompletionSubmodule ν m =
      (riemannRochSpace (m • WeilDivisor.ofPoint ν)).map ν.completionEmbedding.toLinearMap := rfl

/-- Membership in `riemannRochCompletionSubmodule ν m`. -/
@[grind =]
theorem mem_riemannRochCompletionSubmodule_iff {ν : Place k K} {m : ℤ} {x : ν.Completion} :
    x ∈ riemannRochCompletionSubmodule ν m ↔
      ∃ f ∈ riemannRochSpace (m • WeilDivisor.ofPoint ν), ν.completionEmbedding f = x := by
  rw [riemannRochCompletionSubmodule_def, Submodule.mem_map]; rfl

private noncomputable def riemannRochSpaceEquivCompletionSubmodule (ν : Place k K) (m : ℤ) :
    riemannRochSpace (m • WeilDivisor.ofPoint ν) ≃ₗ[k] riemannRochCompletionSubmodule ν m :=
  Submodule.equivMapOfInjective ν.completionEmbedding.toLinearMap
    ν.completionEmbedding.injective (riemannRochSpace (m • WeilDivisor.ofPoint ν))

private lemma finrank_riemannRochCompletionSubmodule (ν : Place k K) (m : ℤ) :
    Module.finrank k (riemannRochCompletionSubmodule ν m) =
      Divisor.dim (m • WeilDivisor.ofPoint ν) := by
  rw [(riemannRochSpaceEquivCompletionSubmodule ν m).symm.finrank_eq, Divisor.dim_def]

private lemma finiteDimensional_riemannRochCompletionSubmodule (hK : IsFunctionField k K)
    (ν : Place k K) (m : ℤ) :
    FiniteDimensional k (riemannRochCompletionSubmodule ν m) := by
  have _ := finiteDimensional_riemannRochSpace hK (m • WeilDivisor.ofPoint ν)
  exact Module.Finite.equiv (riemannRochSpaceEquivCompletionSubmodule ν m)

/-- Asymptotic Riemann–Roch threshold `M : ℕ` over an exact constant field such that for every
place `ν` and every `n ≥ M`, `genus k K ≤ n * ν.degree` and
`Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint ν) = n * ν.degree + 1 - genus k K`. -/
@[expose] noncomputable def riemannRochThreshold (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) : ℕ :=
  max (exists_forall_dim_eq_degree_add_one_sub_genus hK hex).choose.toNat (genus k K)

/-- Defining formula for `riemannRochThreshold`. -/
theorem riemannRochThreshold_def (hK : IsFunctionField k K) (hex : IsIntegrallyClosedIn k K) :
    riemannRochThreshold hK hex =
      max (exists_forall_dim_eq_degree_add_one_sub_genus hK hex).choose.toNat (genus k K) := rfl

/-- Above `riemannRochThreshold hK hex`, `genus k K ≤ n * ν.degree`. -/
theorem genus_le_mul_degree_of_riemannRochThreshold_le (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) {n : ℕ}
    (hn : riemannRochThreshold hK hex ≤ n) : genus k K ≤ n * ν.degree :=
  ((le_max_right _ _).trans hn).trans
    (Nat.le_mul_of_pos_right n (ν.one_le_degree_of_isFunctionField hK))

/-- Above `riemannRochThreshold hK hex`, `Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint ν)` equals
`n * ν.degree + 1 - genus k K` in `ℤ`. -/
theorem dim_zsmul_ofPoint_eq_of_riemannRochThreshold_le_int (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) {n : ℕ}
    (hn : riemannRochThreshold hK hex ≤ n) :
    (Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint ν) : ℤ) =
      (n : ℤ) * ν.degree + 1 - genus k K := by
  have hspec := (exists_forall_dim_eq_degree_add_one_sub_genus hK hex).choose_spec
  have hc : (exists_forall_dim_eq_degree_add_one_sub_genus hK hex).choose ≤
      Divisor.degree ((n : ℤ) • WeilDivisor.ofPoint ν) := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint]
    have hdeg : (1 : ℤ) ≤ ν.degree := by exact_mod_cast ν.one_le_degree_of_isFunctionField hK
    have h1 : (exists_forall_dim_eq_degree_add_one_sub_genus hK hex).choose.toNat ≤ n :=
      (le_max_left _ _).trans hn
    exact ((Int.self_le_toNat _).trans (by exact_mod_cast h1)).trans
      (le_mul_of_one_le_right (Int.natCast_nonneg n) hdeg)
  simpa [Divisor.degree_zsmul, Divisor.degree_ofPoint] using
    hspec ((n : ℤ) • WeilDivisor.ofPoint ν) hc

/-- Above `riemannRochThreshold hK hex`, `Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint ν)` equals
`n * ν.degree + 1 - genus k K` in `ℕ` and is at least `1`. -/
theorem dim_zsmul_ofPoint_eq_of_riemannRochThreshold_le (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) {n : ℕ}
    (hn : riemannRochThreshold hK hex ≤ n) :
    Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint ν) = n * ν.degree + 1 - genus k K ∧
      1 ≤ Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint ν) := by
  have hint := dim_zsmul_ofPoint_eq_of_riemannRochThreshold_le_int hK hex ν hn
  have hg := genus_le_mul_degree_of_riemannRochThreshold_le hK hex ν hn
  omega

end EmbeddingAndLattice

/-! ### 2. Valuation-ball filtration bridge, discreteness, and countability -/

section Discreteness

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

/-- On `ν.Completion`, `valuationBall ν.Completion n` coincides with the completed order filtration
`ν.completionPlace.filtration n`. -/
theorem valuationBall_completion_eq_filtration (hK : IsFunctionField k K) (ν : Place k K) (n : ℤ) :
    let _ := isNonarchimedeanLocalField_completion hK ν
    valuationBall ν.Completion n = (ν.completionPlace.filtration n : Set ν.Completion) := by
  let _ := isNonarchimedeanLocalField_completion hK ν; dsimp only; ext x
  rw [mem_valuationBall_iff_inv_normalizedValuationWithZero_le,
    normalizedValuationWithZero_completion, inv_inv, SetLike.mem_coe,
    Place.mem_filtration_iff, Place.completionPlace_valuation]

/-- Every fractional valuation ball `valuationBall ν.Completion n` is open in `ν.Completion`. -/
theorem isOpen_valuationBall_completion (hK : IsFunctionField k K) (ν : Place k K) (n : ℤ) :
    let _ := isNonarchimedeanLocalField_completion hK ν
    IsOpen (valuationBall ν.Completion n) := by
  let _ := isNonarchimedeanLocalField_completion hK ν; dsimp only
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := ν.Completion) (.ofAdd 1)
  rw [valuationBall_eq_smul_integer hϖ n]
  exact Valuation.isOpen_integer.smul₀ ((ϖ ^ n : ν.Completionˣ).ne_zero)

/-- Every fractional valuation ball `valuationBall ν.Completion n` is compact in `ν.Completion`. -/
theorem isCompact_valuationBall_completion (hK : IsFunctionField k K) (ν : Place k K) (n : ℤ) :
    let _ := isNonarchimedeanLocalField_completion hK ν
    IsCompact (valuationBall ν.Completion n) := by
  let _ := isNonarchimedeanLocalField_completion hK ν; dsimp only
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := ν.Completion) (.ofAdd 1)
  rw [valuationBall_eq_smul_integer hϖ n]
  exact (IsNonarchimedeanLocalField.isCompact_closedBall ν.Completion 1).image
    (continuous_const_smul _)

/-- **Trivial maximal-ideal intersection**: the holomorphy lattice `R_ν` intersects
`valuationBall ν.Completion 1` only at `0`, by the divisor product formula. -/
theorem holomorphyLattice_inter_valuationBall_one (hK : IsFunctionField k K) (ν : Place k K) :
    let _ := isNonarchimedeanLocalField_completion hK ν
    (holomorphyLattice ν : Set ν.Completion) ∩ valuationBall ν.Completion 1 = {0} := by
  let _ := isNonarchimedeanLocalField_completion hK ν; dsimp only; ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun ⟨hxL, hxB⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨zero_mem _, zero_mem_valuationBall 1⟩⟩
  by_contra hx0
  obtain ⟨r, hrR, rfl⟩ := mem_holomorphyLattice_iff_exists_mem.mp hxL
  have hr0 : r ≠ 0 := fun h ↦ hx0 (by simp [h])
  rw [valuationBall_completion_eq_filtration hK ν 1, SetLike.mem_coe,
    ν.completionEmbedding_mem_filtration_iff, ν.mem_filtration_iff_le_ord hr0] at hxB
  have hdiv : WeilDivisor.ofPoint ν ≤ Divisor.principal hK (Units.mk0 r hr0) := by
    refine WeilDivisor.le_iff.mpr fun P ↦ ?_
    rw [Divisor.coeff_principal, Units.val_mk0]
    rcases eq_or_ne P ν with rfl | hP
    · simpa [WeilDivisor.coeff_ofPoint_self] using hxB
    · rw [WeilDivisor.coeff_ofPoint_of_ne hP]
      exact mem_holomorphyRing_iff_forall_ord_nonneg.mp hrR P hP
  have hdeg := Divisor.degree_le_of_le hdiv
  rw [Divisor.degree_ofPoint, Divisor.degree_principal] at hdeg
  have hνpos : 1 ≤ ν.degree := ν.one_le_degree_of_isFunctionField hK
  omega

/-- Every nonzero element `x ∈ holomorphyLattice ν` satisfies
`1 ≤ normalizedAbsoluteValue ν.Completion x`. -/
theorem one_le_normalizedAbsoluteValue_of_mem_holomorphyLattice (hK : IsFunctionField k K)
    (ν : Place k K) {x : ν.Completion} (hx : x ∈ holomorphyLattice ν) (hx0 : x ≠ 0) :
    let _ := isNonarchimedeanLocalField_completion hK ν
    (1 : ℚ≥0) ≤ normalizedAbsoluteValue ν.Completion x := by
  let _ := isNonarchimedeanLocalField_completion hK ν; dsimp only
  by_contra hlt; push Not at hlt
  have hq : (1 : ℚ≥0) < Nat.card 𝓀[ν.Completion] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[ν.Completion])
  rw [normalizedAbsoluteValue_apply_ne_zero x hx0] at hlt
  have hvpos : 1 ≤ (normalizedValuation ν.Completion (Units.mk0 x hx0)).toAdd := by
    have hneg : -(normalizedValuation ν.Completion (Units.mk0 x hx0)).toAdd < 0 := by
      rw [← zpow_zero (Nat.card 𝓀[ν.Completion] : ℚ≥0)] at hlt
      exact (zpow_lt_zpow_iff_right₀ hq).mp hlt
    omega
  have hxB : x ∈ valuationBall ν.Completion 1 := by
    refine Or.inr ?_
    have hcoe := normalizedValuationWithZero_coe (Units.mk0 x hx0)
    rw [Units.val_mk0] at hcoe
    rw [hcoe, WithZero.exp_eq_coe_ofAdd]
    exact WithZero.coe_le_coe.mpr (by simpa [← Multiplicative.ofAdd_le] using hvpos)
  have hxzero : x ∈ ({0} : Set ν.Completion) := by
    rw [← holomorphyLattice_inter_valuationBall_one hK ν]; exact ⟨hx, hxB⟩
  exact hx0 (Set.mem_singleton_iff.mp hxzero)

/-- The holomorphy lattice `holomorphyLattice ν` is discrete in `ν.Completion`. -/
theorem discreteTopology_holomorphyLattice (hK : IsFunctionField k K) (ν : Place k K) :
    DiscreteTopology (holomorphyLattice ν) := by
  let _ := isNonarchimedeanLocalField_completion hK ν
  refine discreteTopology_iff_isOpen_singleton_zero.mpr ?_
  have hpre : ((↑) : holomorphyLattice ν → ν.Completion) ⁻¹' valuationBall ν.Completion 1 =
      ({0} : Set (holomorphyLattice ν)) := by
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, ZeroMemClass.coe_zero]
    refine ⟨fun hxB ↦ Set.mem_singleton_iff.mp ?_, fun hx0 ↦ hx0 ▸ zero_mem_valuationBall 1⟩
    rw [← holomorphyLattice_inter_valuationBall_one hK ν]; exact ⟨hx, hxB⟩
  rw [← hpre]; exact (isOpen_valuationBall_completion hK ν 1).preimage continuous_subtype_val

/-- The product holomorphy lattice `holomorphyProductLattice ν s` is discrete in
`Fin s → ν.Completion`. -/
theorem discreteTopology_holomorphyProductLattice (hK : IsFunctionField k K) (ν : Place k K)
    (s : ℕ) : DiscreteTopology (holomorphyProductLattice ν s) := by
  let _ := isNonarchimedeanLocalField_completion hK ν
  refine discreteTopology_iff_isOpen_singleton_zero.mpr ?_
  let U : Set (Fin s → ν.Completion) := Set.univ.pi fun _ : Fin s ↦ valuationBall ν.Completion 1
  have hU : IsOpen U :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_valuationBall_completion hK ν 1
  have hpre : ((↑) : holomorphyProductLattice ν s → (Fin s → ν.Completion)) ⁻¹' U =
      ({0} : Set (holomorphyProductLattice ν s)) := by
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, ZeroMemClass.coe_zero,
      U, Set.mem_univ_pi]
    refine ⟨fun hxU ↦ funext fun i ↦ ?_, fun hx0 i ↦ hx0 ▸ zero_mem_valuationBall 1⟩
    have h0 : x i ∈ ({0} : Set ν.Completion) := by
      rw [← holomorphyLattice_inter_valuationBall_one hK ν]
      exact ⟨(mem_holomorphyProductLattice_iff.mp hx) i, hxU i⟩
    exact Set.mem_singleton_iff.mp h0
  rw [← hpre]; exact hU.preimage continuous_subtype_val

/-- The holomorphy lattice `holomorphyLattice ν` is countable. -/
theorem countable_holomorphyLattice (hK : IsFunctionField k K) (ν : Place k K) :
    Countable (holomorphyLattice ν) := by
  let _ := isNonarchimedeanLocalField_completion hK ν
  have _ := discreteTopology_holomorphyLattice hK ν
  have _ : SecondCountableTopology (holomorphyLattice ν) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance

/-- The product holomorphy lattice `holomorphyProductLattice ν s` is countable. -/
theorem countable_holomorphyProductLattice (hK : IsFunctionField k K) (ν : Place k K) (s : ℕ) :
    Countable (holomorphyProductLattice ν s) := by
  let _ := isNonarchimedeanLocalField_completion hK ν
  have _ := discreteTopology_holomorphyProductLattice hK ν s
  have _ : SecondCountableTopology (holomorphyProductLattice ν s) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance

end Discreteness

/-! ### 3. Riemann–Roch spaces and cocompact splitting -/

section CocompactSplitting

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

/-- Identification of `holomorphyLattice ν ∩ valuationBall ν.Completion (-m)` with the image of
`riemannRochSpace (m • WeilDivisor.ofPoint ν)` in `ν.Completion`. -/
theorem holomorphyLattice_inter_valuationBall_neg (hK : IsFunctionField k K) (ν : Place k K)
    (m : ℤ) :
    let _ := isNonarchimedeanLocalField_completion hK ν
    (holomorphyLattice ν : Set ν.Completion) ∩ valuationBall ν.Completion (-m) =
      ν.completionEmbedding '' (riemannRochSpace (m • WeilDivisor.ofPoint ν) : Set K) := by
  let _ := isNonarchimedeanLocalField_completion hK ν; dsimp only; ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_image]
  rw [mem_holomorphyLattice_iff_exists_mem, valuationBall_completion_eq_filtration hK ν (-m),
    SetLike.mem_coe]
  constructor
  · rintro ⟨⟨r, hrR, rfl⟩, hrF⟩
    refine ⟨r, mem_riemannRochSpace_iff.mpr fun P ↦ ?_, rfl⟩
    rw [ν.completionEmbedding_mem_filtration_iff, Place.mem_filtration_iff, neg_neg] at hrF
    rcases eq_or_ne P ν with rfl | hP
    · simpa [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self] using hrF
    · have hreg := mem_holomorphyRing_iff.mp hrR P hP
      rw [Place.mem_integers_iff] at hreg
      simpa [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hP] using hreg
  · rintro ⟨r, hrL, rfl⟩
    refine ⟨⟨r, mem_holomorphyRing_iff.mpr fun P hP ↦ ?_, rfl⟩, ?_⟩
    · rw [Place.mem_integers_iff]
      simpa [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hP] using
        mem_riemannRochSpace_iff.mp hrL P
    · rw [ν.completionEmbedding_mem_filtration_iff, Place.mem_filtration_iff, neg_neg]
      simpa [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self] using
        mem_riemannRochSpace_iff.mp hrL ν

private lemma riemannRochCompletionSubmodule_eq_inf (hK : IsFunctionField k K) (ν : Place k K)
    (m : ℤ) :
    riemannRochCompletionSubmodule ν m =
      holomorphySubmodule ν ⊓ ν.completionPlace.filtration (-m) := by
  let _ := isNonarchimedeanLocalField_completion hK ν; ext x
  rw [Submodule.mem_inf, mem_holomorphySubmodule_iff,
    ← SetLike.mem_coe (p := ν.completionPlace.filtration (-m)),
    ← valuationBall_completion_eq_filtration hK ν (-m)]
  have h := congrFun (congrArg Membership.mem (holomorphyLattice_inter_valuationBall_neg hK ν m)) x
  simpa [mem_riemannRochCompletionSubmodule_iff, Set.mem_inter_iff, Set.mem_image] using h.symm

/-- Cardinality of `holomorphyLattice ν ∩ valuationBall ν.Completion (-m)` equals
`Nat.card k ^ Divisor.dim (m • WeilDivisor.ofPoint ν)`. -/
theorem natCard_holomorphyLattice_inter_valuationBall_neg (hK : IsFunctionField k K)
    (ν : Place k K) (m : ℤ) :
    let _ := isNonarchimedeanLocalField_completion hK ν
    Nat.card ↥((holomorphyLattice ν : Set ν.Completion) ∩ valuationBall ν.Completion (-m)) =
      Nat.card k ^ Divisor.dim (m • WeilDivisor.ofPoint ν) := by
  let _ := isNonarchimedeanLocalField_completion hK ν; dsimp only
  have _ := finiteDimensional_riemannRochSpace hK (m • WeilDivisor.ofPoint ν)
  rw [holomorphyLattice_inter_valuationBall_neg hK ν m]
  let e : ↥(riemannRochSpace (m • WeilDivisor.ofPoint ν)) ≃
      ↥(ν.completionEmbedding '' (riemannRochSpace (m • WeilDivisor.ofPoint ν) : Set K)) :=
    Equiv.Set.imageOfInjOn ν.completionEmbedding _ ν.completionEmbedding.injective.injOn
  rw [← Nat.card_congr e, Module.natCard_eq_pow_finrank (K := k), Divisor.dim_def]

/-- **Single-step valuation-ball splitting**: for every `n ≥ riemannRochThreshold hK hex`,
`valuationBall ν.Completion (-(n + 1)) ⊆ holomorphyLattice ν + valuationBall ν.Completion (-n)`. -/
theorem valuationBall_neg_succ_subset_holomorphyLattice_add (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) {n : ℕ}
    (hn : riemannRochThreshold hK hex ≤ n) :
    let _ := isNonarchimedeanLocalField_completion hK ν
    valuationBall ν.Completion (-((n + 1 : ℕ) : ℤ)) ⊆
      (holomorphyLattice ν : Set ν.Completion) + valuationBall ν.Completion (-(n : ℤ)) := by
  let _ := isNonarchimedeanLocalField_completion hK ν; dsimp only
  let Bnext := ν.completionPlace.filtration (-((n + 1 : ℕ) : ℤ))
  let Bcurr := ν.completionPlace.filtration (-(n : ℤ))
  let Lnext := riemannRochCompletionSubmodule ν ((n + 1 : ℕ) : ℤ)
  let Lcurr := riemannRochCompletionSubmodule ν (n : ℤ)
  have hLnext_eq : Lnext = holomorphySubmodule ν ⊓ Bnext :=
    riemannRochCompletionSubmodule_eq_inf hK ν ((n + 1 : ℕ) : ℤ)
  have hLcurr_eq : Lcurr = holomorphySubmodule ν ⊓ Bcurr :=
    riemannRochCompletionSubmodule_eq_inf hK ν (n : ℤ)
  have hLnext_le : Lnext ≤ Bnext := hLnext_eq ▸ inf_le_right
  have hLcurr_le : Lcurr ≤ Lnext := by
    rw [hLcurr_eq, hLnext_eq]
    exact inf_le_inf_left _ (ν.completionPlace.filtration_antitone (by omega))
  let φ : Lnext →ₗ[k] (↥Bnext ⧸ Bcurr.submoduleOf Bnext) :=
    (Bcurr.submoduleOf Bnext).mkQ.comp (Submodule.inclusion hLnext_le)
  have hker : LinearMap.ker φ = Lcurr.submoduleOf Lnext := by
    ext ⟨x, hx⟩
    have hxH : x ∈ holomorphySubmodule ν := (hLnext_eq ▸ hx).1
    have hL : (⟨x, hx⟩ : Lnext) ∈ LinearMap.ker φ ↔ x ∈ Bcurr := by
      rw [LinearMap.mem_ker]; exact Submodule.Quotient.mk_eq_zero _
    have hR : (⟨x, hx⟩ : Lnext) ∈ Lcurr.submoduleOf Lnext ↔
        x ∈ holomorphySubmodule ν ∧ x ∈ Bcurr := by
      change x ∈ Lcurr ↔ _; rw [hLcurr_eq, Submodule.mem_inf]
    rw [hL, hR]; exact ⟨fun hxB ↦ ⟨hxH, hxB⟩, fun h ↦ h.2⟩
  have _ := finiteDimensional_riemannRochCompletionSubmodule hK ν ((n + 1 : ℕ) : ℤ)
  have _ := finiteDimensional_quotient_completionPlace_filtration hK ν
    (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))
  have hquot_rank : Module.finrank k (↥Bnext ⧸ Bcurr.submoduleOf Bnext) = ν.degree := by
    have h := finrank_quotient_completionPlace_filtration ν
      (a := -((n + 1 : ℕ) : ℤ)) (b := -(n : ℤ)) (by omega)
    have h1 : (-(n : ℤ) - -((n + 1 : ℕ) : ℤ)).toNat = 1 := by omega
    rw [h1, one_mul] at h; exact h
  have hrange_rank : Module.finrank k (LinearMap.range φ) = ν.degree := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [finrank_riemannRochCompletionSubmodule, hker,
      (Submodule.submoduleOfEquivOfLe hLcurr_le).finrank_eq,
      finrank_riemannRochCompletionSubmodule,
      (dim_zsmul_ofPoint_eq_of_riemannRochThreshold_le hK hex ν hn).1,
      (dim_zsmul_ofPoint_eq_of_riemannRochThreshold_le hK hex ν
        (hn.trans (Nat.le_succ n))).1] at hrn
    have hg := genus_le_mul_degree_of_riemannRochThreshold_le hK hex ν hn
    have hmul : (n + 1) * ν.degree = n * ν.degree + ν.degree := by ring
    rw [hmul] at hrn; omega
  have hsurj : Function.Surjective φ :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (hrange_rank.trans hquot_rank.symm))
  intro x hx
  rw [valuationBall_completion_eq_filtration hK ν (-((n + 1 : ℕ) : ℤ))] at hx
  obtain ⟨⟨r, hrL⟩, hrEq⟩ := hsurj (Submodule.Quotient.mk ⟨x, hx⟩)
  have hrH : r ∈ holomorphyLattice ν := mem_holomorphySubmodule_iff.mp (hLnext_eq ▸ hrL).1
  have hdiff : x - r ∈ valuationBall ν.Completion (-(n : ℤ)) := by
    rw [valuationBall_completion_eq_filtration hK ν (-(n : ℤ)), SetLike.mem_coe]
    have hmk : Submodule.Quotient.mk (p := Bcurr.submoduleOf Bnext) ⟨r, hLnext_le hrL⟩ =
        Submodule.Quotient.mk ⟨x, hx⟩ := hrEq
    rw [Submodule.Quotient.eq] at hmk
    have hrx : r - x ∈ Bcurr := hmk
    have hneg := Bcurr.neg_mem hrx; rwa [neg_sub] at hneg
  exact ⟨r, hrH, x - r, hdiff, add_sub_cancel r x⟩

/-- Valuation balls `valuationBall ν.Completion (-n)` (`n ≥ M`) exhaust `ν.Completion`. -/
theorem iUnion_ge_valuationBall_neg (hK : IsFunctionField k K) (ν : Place k K) (M : ℕ) :
    let _ := isNonarchimedeanLocalField_completion hK ν
    (⋃ (n : ℕ) (_ : M ≤ n), valuationBall ν.Completion (-(n : ℤ))) = Set.univ := by
  let _ := isNonarchimedeanLocalField_completion hK ν; dsimp only; ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨M, le_rfl, zero_mem_valuationBall _⟩
  · let v : ℤ := (normalizedValuation ν.Completion (Units.mk0 x hx0)).toAdd
    refine ⟨M + (-v).toNat, Nat.le_add_right M _, Or.inr ?_⟩
    have hcoe := normalizedValuationWithZero_coe (Units.mk0 x hx0)
    rw [Units.val_mk0] at hcoe; rw [hcoe, WithZero.exp_eq_coe_ofAdd]
    have hle : -((M + (-v).toNat : ℕ) : ℤ) ≤ v := by omega
    exact WithZero.coe_le_coe.mpr (by simpa [← Multiplicative.ofAdd_le, v] using hle)

/-- **Riemann–Roch cocompact splitting**: every `x ∈ ν.Completion` differs from an element of
`holomorphyLattice ν` by an element of `valuationBall ν.Completion (-M)`. -/
theorem exists_mem_holomorphyLattice_sub_mem_valuationBall (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) (x : ν.Completion) :
    let _ := isNonarchimedeanLocalField_completion hK ν
    ∃ r ∈ holomorphyLattice ν,
      x - r ∈ valuationBall ν.Completion (-(riemannRochThreshold hK hex : ℤ)) := by
  let _ := isNonarchimedeanLocalField_completion hK ν; dsimp only
  set M := riemannRochThreshold hK hex
  have hind : ∀ m : ℕ, valuationBall ν.Completion (-((M + m : ℕ) : ℤ)) ⊆
      (holomorphyLattice ν : Set ν.Completion) + valuationBall ν.Completion (-(M : ℤ)) := by
    intro m; induction m with
    | zero => intro z hz; exact ⟨0, zero_mem _, z, by simpa using hz, zero_add z⟩
    | succ m ih =>
      intro z hz
      obtain ⟨r₁, hr₁, y, hy, rfl⟩ := valuationBall_neg_succ_subset_holomorphyLattice_add hK hex ν
        (n := M + m) (Nat.le_add_right M m) hz
      obtain ⟨r₂, hr₂, w, hw, rfl⟩ := ih hy
      exact ⟨r₁ + r₂, add_mem hr₁ hr₂, w, hw, add_assoc r₁ r₂ w⟩
  have hxU : x ∈ ⋃ (n : ℕ) (_ : M ≤ n), valuationBall ν.Completion (-(n : ℤ)) := by
    rw [iUnion_ge_valuationBall_neg hK ν M]; trivial
  obtain ⟨n, hn, hxn⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hxU
  obtain ⟨r, hr, w, hw, hsum⟩ := hind (n - M) (by rwa [Nat.add_sub_of_le hn])
  exact ⟨r, hr, by rw [← hsum, add_sub_cancel_left]; exact hw⟩

end CocompactSplitting

/-! ### 4. Explicit compact-open fundamental domain and `[BPP, Lem 14.4]` covolume -/

section FundamentalDomainAndCovolume

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

section FdAux

variable (hK : IsFunctionField k K) (hex : IsIntegrallyClosedIn k K) (ν : Place k K)

private abbrev fdQuot :=
  ↥(ν.completionPlace.filtration (-(riemannRochThreshold hK hex : ℤ))) ⧸
    (ν.completionPlace.filtration 1).submoduleOf
      (ν.completionPlace.filtration (-(riemannRochThreshold hK hex : ℤ)))

private lemma fdLattice_le_filtration :
    riemannRochCompletionSubmodule ν (riemannRochThreshold hK hex : ℤ) ≤
      ν.completionPlace.filtration (-(riemannRochThreshold hK hex : ℤ)) := by
  rw [riemannRochCompletionSubmodule_eq_inf hK ν (riemannRochThreshold hK hex : ℤ)]
  exact inf_le_right

private noncomputable def fdLatticeMap :
    riemannRochCompletionSubmodule ν (riemannRochThreshold hK hex : ℤ) →ₗ[k] fdQuot hK hex ν :=
  ((ν.completionPlace.filtration 1).submoduleOf
      (ν.completionPlace.filtration (-(riemannRochThreshold hK hex : ℤ)))).mkQ.comp
    (Submodule.inclusion (fdLattice_le_filtration hK hex ν))

private lemma fdLatticeMap_injective : Function.Injective (fdLatticeMap hK hex ν) := by
  let _ := isNonarchimedeanLocalField_completion hK ν
  rw [injective_iff_map_eq_zero]; rintro ⟨x, hx⟩ h0; apply Subtype.ext
  have hxH : x ∈ holomorphyLattice ν := by
    rw [riemannRochCompletionSubmodule_eq_inf hK ν (riemannRochThreshold hK hex : ℤ)] at hx
    exact mem_holomorphySubmodule_iff.mp hx.1
  have hxB1 : x ∈ valuationBall ν.Completion 1 := by
    rw [valuationBall_completion_eq_filtration hK ν 1, SetLike.mem_coe]
    have hsub : (Submodule.inclusion (fdLattice_le_filtration hK hex ν)) ⟨x, hx⟩ ∈
        (ν.completionPlace.filtration 1).submoduleOf
          (ν.completionPlace.filtration (-(riemannRochThreshold hK hex : ℤ))) :=
      (Submodule.Quotient.mk_eq_zero _).mp h0
    exact hsub
  have h0' : x ∈ ({0} : Set ν.Completion) := by
    rw [← holomorphyLattice_inter_valuationBall_one hK ν]; exact ⟨hxH, hxB1⟩
  exact Set.mem_singleton_iff.mp h0'

private abbrev fdIndex := fdQuot hK hex ν ⧸ LinearMap.range (fdLatticeMap hK hex ν)

private lemma finiteDimensional_fdIndex : FiniteDimensional k (fdIndex hK hex ν) := by
  have _ := finiteDimensional_quotient_completionPlace_filtration hK ν
    (-(riemannRochThreshold hK hex : ℤ)) 1
  infer_instance

private lemma finite_fdIndex : Finite (fdIndex hK hex ν) := by
  have _ := finiteDimensional_fdIndex hK hex ν; exact Module.finite_of_finite k

private lemma finrank_fdIndex :
    Module.finrank k (fdIndex hK hex ν) = ν.degree + genus k K - 1 := by
  have _ := finiteDimensional_quotient_completionPlace_filtration hK ν
    (-(riemannRochThreshold hK hex : ℤ)) 1
  have _ := finiteDimensional_riemannRochCompletionSubmodule hK ν (riemannRochThreshold hK hex : ℤ)
  have hQ : Module.finrank k (fdQuot hK hex ν) = (riemannRochThreshold hK hex + 1) * ν.degree := by
    have h := finrank_quotient_completionPlace_filtration ν
      (a := -(riemannRochThreshold hK hex : ℤ)) (b := 1) (by omega)
    have h1 : (1 - -(riemannRochThreshold hK hex : ℤ)).toNat = riemannRochThreshold hK hex + 1 := by
      omega
    rw [h1] at h; exact h
  have hW : Module.finrank k (LinearMap.range (fdLatticeMap hK hex ν)) =
      riemannRochThreshold hK hex * ν.degree + 1 - genus k K := by
    rw [LinearMap.finrank_range_of_inj (fdLatticeMap_injective hK hex ν),
      finrank_riemannRochCompletionSubmodule]
    exact (dim_zsmul_ofPoint_eq_of_riemannRochThreshold_le hK hex ν le_rfl).1
  have hadd := Submodule.finrank_quotient_add_finrank (LinearMap.range (fdLatticeMap hK hex ν))
  rw [hQ, hW] at hadd
  have hg := genus_le_mul_degree_of_riemannRochThreshold_le hK hex ν le_rfl
  have hdeg : 1 ≤ ν.degree := ν.one_le_degree_of_isFunctionField hK
  have hmul : (riemannRochThreshold hK hex + 1) * ν.degree =
      riemannRochThreshold hK hex * ν.degree + ν.degree := by ring
  rw [hmul] at hadd
  have hadd' : Module.finrank k (fdIndex hK hex ν) +
      (riemannRochThreshold hK hex * ν.degree + 1 - genus k K) =
      riemannRochThreshold hK hex * ν.degree + ν.degree := hadd
  omega

private lemma natCard_fdIndex :
    Nat.card (fdIndex hK hex ν) = Nat.card k ^ (ν.degree + genus k K - 1) := by
  have _ := finiteDimensional_fdIndex hK hex ν
  rw [Module.natCard_eq_pow_finrank (K := k), finrank_fdIndex hK hex ν]

private noncomputable def fdProj :
    ↥(ν.completionPlace.filtration (-(riemannRochThreshold hK hex : ℤ))) →ₗ[k] fdIndex hK hex ν :=
  (LinearMap.range (fdLatticeMap hK hex ν)).mkQ.comp
    ((ν.completionPlace.filtration 1).submoduleOf
      (ν.completionPlace.filtration (-(riemannRochThreshold hK hex : ℤ)))).mkQ

private lemma fdProj_surjective : Function.Surjective (fdProj hK hex ν) :=
  (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)

private noncomputable def fdRep (c : fdIndex hK hex ν) :
    ↥(ν.completionPlace.filtration (-(riemannRochThreshold hK hex : ℤ))) :=
  (fdProj_surjective hK hex ν c).choose

private lemma fdProj_fdRep (c : fdIndex hK hex ν) : fdProj hK hex ν (fdRep hK hex ν c) = c :=
  (fdProj_surjective hK hex ν c).choose_spec

private lemma ennreal_covolume_exponent_cancel (hK : IsFunctionField k K) (ν : Place k K) (s : ℕ) :
    (Nat.card k : ℝ≥0∞) ^ ((ν.degree + genus k K - 1) * s) *
        (Nat.card k : ℝ≥0∞) ^ (-(ν.degree : ℤ) * s) =
      (Nat.card k : ℝ≥0∞) ^ (((genus k K : ℤ) - 1) * s) := by
  have hq0 : (Nat.card k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hqtop : (Nat.card k : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hdeg : 1 ≤ ν.degree := ν.one_le_degree_of_isFunctionField hK
  have hcast : ((ν.degree + genus k K - 1 : ℕ) : ℤ) = (ν.degree : ℤ) + (genus k K : ℤ) - 1 := by
    omega
  rw [← zpow_natCast, Nat.cast_mul, hcast, ← ENNReal.zpow_add hq0 hqtop]
  congr 1; ring

end FdAux

/-- Explicit compact-open strict additive fundamental domain `F_1 ⊆ ν.Completion` for
`holomorphyLattice ν`, built as a finite disjoint union of `B(1)`-cosets in `B(-M)`. -/
noncomputable def holomorphyFundamentalDomainOne (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) : Set ν.Completion :=
  let _ := isNonarchimedeanLocalField_completion hK ν
  ⋃ c : fdIndex hK hex ν, ((fdRep hK hex ν c : ν.Completion) +ᵥ valuationBall ν.Completion 1)

/-- The `s`-fold product fundamental domain `F_s = Set.univ.pi (fun _ : Fin s ↦ F_1)` inside
`Fin s → ν.Completion`. -/
@[expose] noncomputable def holomorphyFundamentalDomain (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) (s : ℕ) : Set (Fin s → ν.Completion) :=
  Set.univ.pi fun _ : Fin s ↦ holomorphyFundamentalDomainOne hK hex ν

/-- Defining formula for `holomorphyFundamentalDomain`. -/
theorem holomorphyFundamentalDomain_def (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) (s : ℕ) :
    holomorphyFundamentalDomain hK hex ν s =
      Set.univ.pi fun _ : Fin s ↦ holomorphyFundamentalDomainOne hK hex ν := rfl

/-- Membership characterization for `holomorphyFundamentalDomain`. -/
@[grind =]
theorem mem_holomorphyFundamentalDomain_iff (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) (s : ℕ) {x : Fin s → ν.Completion} :
    x ∈ holomorphyFundamentalDomain hK hex ν s ↔
      ∀ i : Fin s, x i ∈ holomorphyFundamentalDomainOne hK hex ν := Set.mem_univ_pi

private lemma pairwise_disjoint_fdCosets (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) :
    let _ := isNonarchimedeanLocalField_completion hK ν
    Pairwise (Function.onFun Disjoint fun c : fdIndex hK hex ν ↦
      (fdRep hK hex ν c : ν.Completion) +ᵥ valuationBall ν.Completion 1) := by
  let _ := isNonarchimedeanLocalField_completion hK ν; dsimp only
  intro c₁ c₂ hne
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
  obtain ⟨b₁, hb₁, rfl⟩ := Set.mem_vadd_set.mp hz₁
  obtain ⟨b₂, hb₂, hEq⟩ := Set.mem_vadd_set.mp hz₂
  rw [valuationBall_completion_eq_filtration hK ν 1, SetLike.mem_coe] at hb₁ hb₂
  have hsub : (fdRep hK hex ν c₁ : ν.Completion) - (fdRep hK hex ν c₂ : ν.Completion) ∈
      ν.completionPlace.filtration 1 := by
    have h : (fdRep hK hex ν c₂ : ν.Completion) + b₂ =
        (fdRep hK hex ν c₁ : ν.Completion) + b₁ := hEq
    rw [show (fdRep hK hex ν c₁ : ν.Completion) - (fdRep hK hex ν c₂ : ν.Completion) = b₂ - b₁ by
      linear_combination -h]
    exact sub_mem hb₂ hb₁
  have hmkQ := (Submodule.Quotient.eq
    ((ν.completionPlace.filtration 1).submoduleOf
      (ν.completionPlace.filtration (-(riemannRochThreshold hK hex : ℤ))))).mpr hsub
  have hc : fdProj hK hex ν (fdRep hK hex ν c₁) = fdProj hK hex ν (fdRep hK hex ν c₂) :=
    congrArg (LinearMap.range (fdLatticeMap hK hex ν)).mkQ hmkQ
  simpa only [fdProj_fdRep] using hc

/-- The rank-one fundamental domain `holomorphyFundamentalDomainOne hK hex ν` is open. -/
theorem isOpen_holomorphyFundamentalDomainOne (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) :
    IsOpen (holomorphyFundamentalDomainOne hK hex ν) := by
  let _ := isNonarchimedeanLocalField_completion hK ν
  exact isOpen_iUnion fun c ↦
    (isOpen_valuationBall_completion hK ν 1).vadd (fdRep hK hex ν c : ν.Completion)

/-- The rank-one fundamental domain `holomorphyFundamentalDomainOne hK hex ν` is compact. -/
theorem isCompact_holomorphyFundamentalDomainOne (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) :
    IsCompact (holomorphyFundamentalDomainOne hK hex ν) := by
  let _ := isNonarchimedeanLocalField_completion hK ν
  have _ := finite_fdIndex hK hex ν
  exact isCompact_iUnion fun c ↦
    (isCompact_valuationBall_completion hK ν 1).image (continuous_const_vadd _)

/-- **Strict rank-one tiling**: every `x ∈ ν.Completion` has a unique `g ∈ holomorphyLattice ν`
such that `g +ᵥ x ∈ holomorphyFundamentalDomainOne hK hex ν`. -/
theorem existsUnique_vadd_mem_holomorphyFundamentalDomainOne (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) (x : ν.Completion) :
    ∃! g : holomorphyLattice ν, g +ᵥ x ∈ holomorphyFundamentalDomainOne hK hex ν := by
  let _ := isNonarchimedeanLocalField_completion hK ν
  set M := riemannRochThreshold hK hex
  let BnegM := ν.completionPlace.filtration (-(M : ℤ))
  let B1 := ν.completionPlace.filtration 1
  have hB1_le : B1 ≤ BnegM := ν.completionPlace.filtration_antitone (by omega)
  obtain ⟨r₁, hr₁, hyB⟩ := exists_mem_holomorphyLattice_sub_mem_valuationBall hK hex ν x
  let y : BnegM := ⟨x - r₁, by rwa [valuationBall_completion_eq_filtration hK ν (-(M : ℤ))] at hyB⟩
  let c : fdIndex hK hex ν := fdProj hK hex ν y
  have hkerW : (B1.submoduleOf BnegM).mkQ (y - fdRep hK hex ν c) ∈
      LinearMap.range (fdLatticeMap hK hex ν) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change fdProj hK hex ν (y - fdRep hK hex ν c) = 0
    rw [map_sub, fdProj_fdRep, sub_self]
  obtain ⟨⟨r₂, hr₂L⟩, hr₂Eq⟩ := hkerW
  have hr₂H : r₂ ∈ holomorphyLattice ν := by
    rw [riemannRochCompletionSubmodule_eq_inf hK ν (M : ℤ)] at hr₂L
    exact mem_holomorphySubmodule_iff.mp hr₂L.1
  have hdiffB1 : (x - r₁ - r₂) - (fdRep hK hex ν c : ν.Completion) ∈ B1 := by
    have hq : Submodule.Quotient.mk (p := B1.submoduleOf BnegM)
        ⟨r₂, fdLattice_le_filtration hK hex ν hr₂L⟩ =
        Submodule.Quotient.mk (y - fdRep hK hex ν c) := hr₂Eq
    rw [Submodule.Quotient.eq] at hq
    have hmem : r₂ - ((x - r₁) - (fdRep hK hex ν c : ν.Completion)) ∈ B1 := hq
    have hneg := B1.neg_mem hmem
    rwa [show -(r₂ - ((x - r₁) - (fdRep hK hex ν c : ν.Completion))) =
      (x - r₁ - r₂) - (fdRep hK hex ν c : ν.Completion) by ring] at hneg
  let g₀ : holomorphyLattice ν := ⟨-r₁ - r₂, sub_mem (neg_mem hr₁) hr₂H⟩
  have hg₀_mem : g₀ +ᵥ x ∈ holomorphyFundamentalDomainOne hK hex ν := by
    refine Set.mem_iUnion.mpr ⟨c, Set.mem_vadd_set.mpr
      ⟨(x - r₁ - r₂) - (fdRep hK hex ν c : ν.Completion),
        by rwa [valuationBall_completion_eq_filtration hK ν 1], ?_⟩⟩
    change (fdRep hK hex ν c : ν.Completion) +
      ((x - r₁ - r₂) - (fdRep hK hex ν c : ν.Completion)) = (-r₁ - r₂) + x; ring
  refine ⟨g₀, hg₀_mem, fun g₁ hg₁ ↦ ?_⟩
  obtain ⟨c₁, b₁, hb₁, hEq₁⟩ := by
    simpa only [holomorphyFundamentalDomainOne, Set.mem_iUnion, Set.mem_vadd_set] using hg₁
  obtain ⟨c₀, b₀, hb₀, hEq₀⟩ := by
    simpa only [holomorphyFundamentalDomainOne, Set.mem_iUnion, Set.mem_vadd_set] using hg₀_mem
  rw [valuationBall_completion_eq_filtration hK ν 1, SetLike.mem_coe] at hb₁ hb₀
  have h1 : (fdRep hK hex ν c₁ : ν.Completion) + b₁ = (g₁ : ν.Completion) + x := hEq₁
  have h0 : (fdRep hK hex ν c₀ : ν.Completion) + b₀ = (g₀ : ν.Completion) + x := hEq₀
  have hδM : (g₁ : ν.Completion) - (g₀ : ν.Completion) ∈ BnegM := by
    rw [show (g₁ : ν.Completion) - (g₀ : ν.Completion) =
      ((fdRep hK hex ν c₁ : ν.Completion) + b₁) - ((fdRep hK hex ν c₀ : ν.Completion) + b₀) by
      linear_combination h0 - h1]
    exact sub_mem (add_mem (fdRep hK hex ν c₁).2 (hB1_le hb₁))
      (add_mem (fdRep hK hex ν c₀).2 (hB1_le hb₀))
  have hδH : (g₁ : ν.Completion) - (g₀ : ν.Completion) ∈ holomorphyLattice ν := sub_mem g₁.2 g₀.2
  have hδL : (g₁ : ν.Completion) - (g₀ : ν.Completion) ∈
      riemannRochCompletionSubmodule ν (M : ℤ) := by
    rw [riemannRochCompletionSubmodule_eq_inf hK ν (M : ℤ)]
    exact ⟨mem_holomorphySubmodule_iff.mpr hδH, hδM⟩
  have hδB1 : ((g₁ : ν.Completion) - (g₀ : ν.Completion)) -
      ((fdRep hK hex ν c₁ : ν.Completion) - (fdRep hK hex ν c₀ : ν.Completion)) ∈ B1 := by
    rw [show ((g₁ : ν.Completion) - (g₀ : ν.Completion)) -
      ((fdRep hK hex ν c₁ : ν.Completion) - (fdRep hK hex ν c₀ : ν.Completion)) =
      b₁ - b₀ by linear_combination h0 - h1]
    exact sub_mem hb₁ hb₀
  have hψ : fdLatticeMap hK hex ν ⟨(g₁ : ν.Completion) - (g₀ : ν.Completion), hδL⟩ =
      (B1.submoduleOf BnegM).mkQ (fdRep hK hex ν c₁ - fdRep hK hex ν c₀) :=
    (Submodule.Quotient.eq _).mpr hδB1
  have hcEq : c₁ = c₀ := by
    have hzero : (LinearMap.range (fdLatticeMap hK hex ν)).mkQ
        (fdLatticeMap hK hex ν ⟨(g₁ : ν.Completion) - (g₀ : ν.Completion), hδL⟩) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨_, rfl⟩
    rw [hψ] at hzero
    have hsub0 : fdProj hK hex ν (fdRep hK hex ν c₁) - fdProj hK hex ν (fdRep hK hex ν c₀) = 0 := by
      rw [← map_sub]; exact hzero
    rw [fdProj_fdRep, fdProj_fdRep, sub_eq_zero] at hsub0; exact hsub0
  subst hcEq; simp only [sub_self, sub_zero] at hδB1
  have hδ0 : (g₁ : ν.Completion) - (g₀ : ν.Completion) ∈ ({0} : Set ν.Completion) := by
    rw [← holomorphyLattice_inter_valuationBall_one hK ν]
    exact ⟨hδH, by rwa [valuationBall_completion_eq_filtration hK ν 1]⟩
  exact Subtype.ext (sub_eq_zero.mp (Set.mem_singleton_iff.mp hδ0))

/-- `holomorphyFundamentalDomainOne hK hex ν` is an additive fundamental domain for
`holomorphyLattice ν` with respect to `localAddHaar ν.Completion`. -/
theorem isAddFundamentalDomain_holomorphyFundamentalDomainOne (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K)
    [MeasurableSpace ν.Completion] [BorelSpace ν.Completion] :
    let _ := isNonarchimedeanLocalField_completion hK ν
    IsAddFundamentalDomain (holomorphyLattice ν) (holomorphyFundamentalDomainOne hK hex ν)
      (localAddHaar ν.Completion) := by
  let _ := isNonarchimedeanLocalField_completion hK ν; dsimp only
  exact IsAddFundamentalDomain.mk'
    (isOpen_holomorphyFundamentalDomainOne hK hex ν).measurableSet.nullMeasurableSet
    (existsUnique_vadd_mem_holomorphyFundamentalDomainOne hK hex ν)

/-- Exact Haar volume of `holomorphyFundamentalDomainOne hK hex ν`:
`localAddHaar ν.Completion F_1 = (Nat.card k : ℝ≥0∞) ^ ((genus k K : ℤ) - 1)`. -/
theorem localAddHaar_holomorphyFundamentalDomainOne (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K)
    [MeasurableSpace ν.Completion] [BorelSpace ν.Completion] :
    let _ := isNonarchimedeanLocalField_completion hK ν
    localAddHaar ν.Completion (holomorphyFundamentalDomainOne hK hex ν) =
      (Nat.card k : ℝ≥0∞) ^ ((genus k K : ℤ) - 1) := by
  let _ := isNonarchimedeanLocalField_completion hK ν; dsimp only
  have _ := finite_fdIndex hK hex ν
  let _ : Fintype (fdIndex hK hex ν) := Fintype.ofFinite (fdIndex hK hex ν)
  have hmeas : ∀ c : fdIndex hK hex ν,
      MeasurableSet ((fdRep hK hex ν c : ν.Completion) +ᵥ valuationBall ν.Completion 1) :=
    fun _ ↦ ((isOpen_valuationBall_completion hK ν 1).vadd _).measurableSet
  rw [holomorphyFundamentalDomainOne, measure_iUnion (pairwise_disjoint_fdCosets hK hex ν) hmeas,
    tsum_fintype]
  simp_rw [measure_vadd, localAddHaar_valuationBall, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card, natCard_fdIndex hK hex ν,
    natCard_residueField_completion hK ν, Nat.cast_pow, ENNReal.zpow_neg, zpow_one,
    ← zpow_natCast, ← ENNReal.zpow_neg]
  simpa using ennreal_covolume_exponent_cancel hK ν 1

/-- **Rank-one holomorphy lattice covolume**:
`addCovolume (holomorphyLattice ν) ν.Completion (localAddHaar ν.Completion) = |k| ^ (g - 1)`. -/
theorem covolume_holomorphyLattice (hK : IsFunctionField k K) (hex : IsIntegrallyClosedIn k K)
    (ν : Place k K) [MeasurableSpace ν.Completion] [BorelSpace ν.Completion] :
    let _ := isNonarchimedeanLocalField_completion hK ν
    MeasureTheory.addCovolume (holomorphyLattice ν) ν.Completion (localAddHaar ν.Completion) =
      (Nat.card k : ℝ≥0∞) ^ ((genus k K : ℤ) - 1) := by
  let _ := isNonarchimedeanLocalField_completion hK ν; dsimp only
  have _ := countable_holomorphyLattice hK ν
  have hfd := isAddFundamentalDomain_holomorphyFundamentalDomainOne hK hex ν
  dsimp only at hfd
  rw [hfd.covolume_eq_volume (localAddHaar ν.Completion),
    localAddHaar_holomorphyFundamentalDomainOne hK hex ν]

/-- The rank-`s` fundamental domain `holomorphyFundamentalDomain hK hex ν s` is open. -/
theorem isOpen_holomorphyFundamentalDomain (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) (s : ℕ) :
    IsOpen (holomorphyFundamentalDomain hK hex ν s) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_holomorphyFundamentalDomainOne hK hex ν

/-- The rank-`s` fundamental domain `holomorphyFundamentalDomain hK hex ν s` is compact. -/
theorem isCompact_holomorphyFundamentalDomain (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) (s : ℕ) :
    IsCompact (holomorphyFundamentalDomain hK hex ν s) :=
  isCompact_univ_pi fun _ ↦ isCompact_holomorphyFundamentalDomainOne hK hex ν

/-- **Strict rank-`s` tiling**: every `x : Fin s → ν.Completion` has a unique
`g ∈ holomorphyProductLattice ν s` with `g +ᵥ x ∈ holomorphyFundamentalDomain hK hex ν s`. -/
theorem existsUnique_vadd_mem_holomorphyFundamentalDomain (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) (s : ℕ) (x : Fin s → ν.Completion) :
    ∃! g : holomorphyProductLattice ν s,
      g +ᵥ x ∈ holomorphyFundamentalDomain hK hex ν s := by
  have hex_i := fun i : Fin s ↦ existsUnique_vadd_mem_holomorphyFundamentalDomainOne hK hex ν (x i)
  let g₀ : holomorphyProductLattice ν s :=
    ⟨fun i ↦ ((hex_i i).exists.choose : ν.Completion),
      mem_holomorphyProductLattice_iff.mpr fun i ↦ (hex_i i).exists.choose.2⟩
  refine ⟨g₀, fun i _ ↦ (hex_i i).exists.choose_spec, fun g hg ↦ Subtype.ext <| funext fun i ↦ ?_⟩
  let gi : holomorphyLattice ν := ⟨g.1 i, (mem_holomorphyProductLattice_iff.mp g.2) i⟩
  have hgi : gi +ᵥ x i ∈ holomorphyFundamentalDomainOne hK hex ν := hg i (Set.mem_univ i)
  exact congrArg Subtype.val ((hex_i i).unique hgi (hex_i i).exists.choose_spec)

/-- `holomorphyFundamentalDomain hK hex ν s` is an additive fundamental domain for
`holomorphyProductLattice ν s` with respect to `Measure.pi fun _ ↦ localAddHaar ν.Completion`. -/
theorem isAddFundamentalDomain_holomorphyFundamentalDomain (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) (s : ℕ)
    [MeasurableSpace ν.Completion] [BorelSpace ν.Completion] :
    let _ := isNonarchimedeanLocalField_completion hK ν
    IsAddFundamentalDomain (holomorphyProductLattice ν s)
      (holomorphyFundamentalDomain hK hex ν s)
      (Measure.pi fun _ : Fin s ↦ localAddHaar ν.Completion) := by
  let _ := isNonarchimedeanLocalField_completion hK ν; dsimp only
  exact IsAddFundamentalDomain.mk'
    (isOpen_holomorphyFundamentalDomain hK hex ν s).measurableSet.nullMeasurableSet
    (existsUnique_vadd_mem_holomorphyFundamentalDomain hK hex ν s)

/-- **Covolume of the product holomorphy lattice (`[BPP, Lemma 14.4]`)**:
`addCovolume (holomorphyProductLattice ν s) (Fin s → ν.Completion)` with respect to
`Measure.pi fun _ ↦ localAddHaar ν.Completion` equals `|k| ^ ((g - 1) * s)`. -/
theorem covolume_holomorphyProductLattice (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) (s : ℕ)
    [MeasurableSpace ν.Completion] [BorelSpace ν.Completion] :
    let _ := isNonarchimedeanLocalField_completion hK ν
    MeasureTheory.addCovolume (holomorphyProductLattice ν s) (Fin s → ν.Completion)
        (Measure.pi fun _ : Fin s ↦ localAddHaar ν.Completion) =
      (Nat.card k : ℝ≥0∞) ^ (((genus k K : ℤ) - 1) * s) := by
  let _ := isNonarchimedeanLocalField_completion hK ν; dsimp only
  have _ := countable_holomorphyProductLattice hK ν s
  have hfd := isAddFundamentalDomain_holomorphyFundamentalDomain hK hex ν s; dsimp only at hfd
  rw [hfd.covolume_eq_volume (Measure.pi fun _ : Fin s ↦ localAddHaar ν.Completion),
    holomorphyFundamentalDomain_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, localAddHaar_holomorphyFundamentalDomainOne hK hex ν]
  have hq0 : (Nat.card k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [show (Nat.card k : ℝ≥0∞) = ((Nat.card k : ℝ≥0) : ℝ≥0∞) from rfl,
    ← ENNReal.coe_zpow hq0, ← ENNReal.coe_pow, ← zpow_natCast, ← zpow_mul,
    ENNReal.coe_zpow hq0]

/-- **Covolume for any Borel Haar measure normalized on `integerBox ν.Completion (Fin s)`**:
for any Borel additive Haar measure `μ` on `Fin s → ν.Completion` with
`μ (integerBox ν.Completion (Fin s)) = 1`, `addCovolume (holomorphyProductLattice ν s)` equals
`|k| ^ ((g - 1) * s)`. -/
theorem covolume_holomorphyProductLattice_of_measure_integerBox_eq_one (hK : IsFunctionField k K)
    (hex : IsIntegrallyClosedIn k K) (ν : Place k K) (s : ℕ)
    [MeasurableSpace (Fin s → ν.Completion)] [BorelSpace (Fin s → ν.Completion)]
    (μ : Measure (Fin s → ν.Completion)) [μ.IsAddHaarMeasure]
    (hμ : μ (integerBox ν.Completion (Fin s)) = 1) :
    let _ := isNonarchimedeanLocalField_completion hK ν
    MeasureTheory.addCovolume (holomorphyProductLattice ν s) (Fin s → ν.Completion) μ =
      (Nat.card k : ℝ≥0∞) ^ (((genus k K : ℤ) - 1) * s) := by
  let _ := isNonarchimedeanLocalField_completion hK ν; dsimp only
  have _ := countable_holomorphyProductLattice hK ν s
  have hfd : IsAddFundamentalDomain (holomorphyProductLattice ν s)
      (holomorphyFundamentalDomain hK hex ν s) μ :=
    IsAddFundamentalDomain.mk'
      (isOpen_holomorphyFundamentalDomain hK hex ν s).measurableSet.nullMeasurableSet
      (existsUnique_vadd_mem_holomorphyFundamentalDomain hK hex ν s)
  rw [hfd.covolume_eq_volume μ]
  have _ := finite_fdIndex hK hex ν
  let _ : Fintype (fdIndex hK hex ν) := Fintype.ofFinite (fdIndex hK hex ν)
  let B1s : Set (Fin s → ν.Completion) := Set.univ.pi fun _ : Fin s ↦ valuationBall ν.Completion 1
  have hdecomp : holomorphyFundamentalDomain hK hex ν s =
      ⋃ f : (Fin s → fdIndex hK hex ν),
        ((fun i ↦ (fdRep hK hex ν (f i) : ν.Completion)) +ᵥ B1s) := by
    ext x
    simp only [mem_holomorphyFundamentalDomain_iff, holomorphyFundamentalDomainOne, Set.mem_iUnion,
      Set.mem_vadd_set, B1s, Set.mem_univ_pi]
    refine ⟨fun hx ↦ ?_, fun ⟨f, b, hb, hEq⟩ i ↦ ⟨f i, b i, hb i, congrFun hEq i⟩⟩
    choose f b hb hEq using hx; exact ⟨f, b, hb, funext hEq⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun f : Fin s → fdIndex hK hex ν ↦
      (fun i ↦ (fdRep hK hex ν (f i) : ν.Completion)) +ᵥ B1s) := by
    intro f₁ f₂ hne
    obtain ⟨i, hi⟩ : ∃ i : Fin s, f₁ i ≠ f₂ i := Function.ne_iff.mp hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨b₁, hb₁, rfl⟩ := Set.mem_vadd_set.mp hz₁
    obtain ⟨b₂, hb₂, hEq⟩ := Set.mem_vadd_set.mp hz₂
    exact Set.disjoint_left.mp (pairwise_disjoint_fdCosets hK hex ν hi)
      (Set.mem_vadd_set.mpr ⟨b₁ i, hb₁ i (Set.mem_univ i), rfl⟩)
      (Set.mem_vadd_set.mpr ⟨b₂ i, hb₂ i (Set.mem_univ i), congrFun hEq i⟩)
  have hB1s_open : IsOpen B1s :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_valuationBall_completion hK ν 1
  have hB1s_vol : μ B1s = (Nat.card k : ℝ≥0∞) ^ (-(ν.degree : ℤ) * s) := by
    have hB1s_eq : B1s = Set.univ.pi fun _ : Fin s ↦
        ((↑) : 𝒪[ν.Completion] → ν.Completion) '' ↑(𝓂[ν.Completion] ^ 1) := by
      simp only [B1s, image_maximalIdeal_pow_eq_valuationBall, Nat.cast_one]
    rw [hB1s_eq, Measure.measure_univ_pi_image_maximalIdeal_pow μ (fun _ : Fin s ↦ 1), hμ,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      natCard_residueField_completion hK ν, Nat.cast_pow, ← pow_mul, one_div,
      ← zpow_natCast, ← ENNReal.zpow_neg]
    congr 1; push_cast; ring
  rw [hdecomp, measure_iUnion hdisj (fun _ ↦ (hB1s_open.vadd _).measurableSet), tsum_fintype]
  simp_rw [measure_vadd, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card, natCard_fdIndex hK hex ν, hB1s_vol, ← pow_mul,
    Nat.cast_pow]
  exact ennreal_covolume_exponent_cancel hK ν s

end FundamentalDomainAndCovolume

/-! ### 5. Special linear Haar preservation and unimodular lattice covolume -/

end PaperLib.FunctionFieldLattice

namespace PaperLib.MeasureTheory

section GeneralLocalField

private lemma sl_mulVec_inv_left {E : Type*} [Field E] {s : ℕ}
    (A : Matrix.SpecialLinearGroup (Fin s) E) (v : Fin s → E) :
    (A⁻¹).1.mulVec (A.1.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

private lemma sl_mulVec_inv_right {E : Type*} [Field E] {s : ℕ}
    (A : Matrix.SpecialLinearGroup (Fin s) E) (v : Fin s → E) :
    A.1.mulVec ((A⁻¹).1.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- **Special linear Haar invariance over a nonarchimedean local field**: for any additive Haar
measure `μ` on `Fin s → E` and `A ∈ SL_s(E)`, `μ (A.1.mulVec '' S) = μ S`. -/
theorem addHaar_image_specialLinearGroup {s : ℕ}
    [MeasurableSpace (Fin s → E)] [BorelSpace (Fin s → E)]
    (μ : Measure (Fin s → E)) [μ.IsAddHaarMeasure]
    (A : Matrix.SpecialLinearGroup (Fin s) E) (S : Set (Fin s → E)) :
    μ (A.1.mulVec '' S) = μ S := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  obtain ⟨m, hm⟩ := exists_mem_scaledIntegerBox hϖ (fun p : Fin s × Fin s ↦ A.1 p.1 p.2)
  let B : Matrix (Fin s) (Fin s) 𝒪[E] :=
    Matrix.of fun i j ↦ ⟨(ϖ : E) ^ m * A.1 i j, (mem_scaledIntegerBox.mp hm) (i, j)⟩
  have hBmap : B.map (algebraMap 𝒪[E] E) = ((ϖ : E) ^ m) • A.1 := by
    ext i j; simp [B, Algebra.algebraMap_ofSubsemiring_apply]
  have hBdet : Associated B.det (ϖ ^ (m * s)) := by
    have hdetE : algebraMap 𝒪[E] E B.det = algebraMap 𝒪[E] E (ϖ ^ (m * s)) := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hBmap, Matrix.det_smul, Fintype.card_fin,
        A.2, mul_one, map_pow, pow_mul]; rfl
    rw [FaithfulSMul.algebraMap_injective 𝒪[E] E hdetE]
  let D : Matrix (Fin s) (Fin s) 𝒪[E] := Matrix.diagonal fun _ : Fin s ↦ ϖ ^ m
  have hDdet : Associated D.det (ϖ ^ (m * s)) := by
    rw [show D.det = ϖ ^ (m * s) by
      rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]]
  have hBimg : (B.map (algebraMap 𝒪[E] E)).mulVec '' S =
      (D.map (algebraMap 𝒪[E] E)).mulVec '' (A.1.mulVec '' S) := by
    rw [← Set.image_comp]; congr 1; funext v; ext i
    simp only [Function.comp_apply, hBmap, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      D, Matrix.diagonal_map (map_zero _), Matrix.mulVec_diagonal,
      Algebra.algebraMap_ofSubsemiring_apply, SubmonoidClass.coe_pow]
  have h1 := Measure.addHaar_image_mulVec μ hϖ hBdet S
  rw [hBimg, Measure.addHaar_image_mulVec μ hϖ hDdet (A.1.mulVec '' S)] at h1
  have hc0 : (1 : ℝ≥0∞) / (Nat.card 𝓀[E] : ℝ≥0∞) ^ (m * s) ≠ 0 := by
    rw [one_div]; exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  have hctop : (1 : ℝ≥0∞) / (Nat.card 𝓀[E] : ℝ≥0∞) ^ (m * s) ≠ ∞ := by
    rw [one_div]
    exact ENNReal.inv_ne_top.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  exact (ENNReal.mul_right_inj hc0 hctop).mp h1

/-- Left multiplication by `A ∈ SL_s(E)` is measure-preserving for any additive Haar measure on
`Fin s → E`. -/
theorem measurePreserving_specialLinearGroup {s : ℕ}
    [MeasurableSpace (Fin s → E)] [BorelSpace (Fin s → E)]
    (μ : Measure (Fin s → E)) [μ.IsAddHaarMeasure]
    (A : Matrix.SpecialLinearGroup (Fin s) E) :
    MeasurePreserving A.1.mulVec μ μ where
  measurable := (continuous_const.matrix_mulVec continuous_id).measurable
  map_eq := by
    ext S hS
    have hmeas : Measurable A.1.mulVec := (continuous_const.matrix_mulVec continuous_id).measurable
    rw [Measure.map_apply hmeas hS]
    have hpre : A.1.mulVec ⁻¹' S = (A⁻¹).1.mulVec '' S := by
      ext v; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hv ↦ ⟨A.1.mulVec v, hv, sl_mulVec_inv_left A v⟩,
        fun ⟨w, hw, hEq⟩ ↦ by rw [← hEq, sl_mulVec_inv_right A w]; exact hw⟩
    rw [hpre, addHaar_image_specialLinearGroup μ A⁻¹ S]

/-- For `A ∈ SL_s(E)`, the image `A.1.mulVec '' F` of an additive fundamental domain `F` for
`Λ ≤ Fin s → E` is an additive fundamental domain for `Λ.map A.1.mulVecLin.toAddMonoidHom`. -/
theorem isAddFundamentalDomain_image_specialLinearGroup {s : ℕ}
    [MeasurableSpace (Fin s → E)] [BorelSpace (Fin s → E)]
    (μ : Measure (Fin s → E)) [μ.IsAddHaarMeasure]
    (A : Matrix.SpecialLinearGroup (Fin s) E)
    {Λ : AddSubgroup (Fin s → E)} {F : Set (Fin s → E)}
    (hF : IsAddFundamentalDomain Λ F μ) :
    IsAddFundamentalDomain (Λ.map A.1.mulVecLin.toAddMonoidHom) (A.1.mulVec '' F) μ := by
  let f : (Fin s → E) ≃ (Fin s → E) :=
    { toFun := A.1.mulVec, invFun := (A⁻¹).1.mulVec
      left_inv := sl_mulVec_inv_left A, right_inv := sl_mulVec_inv_right A }
  let e : ↥(Λ.map A.1.mulVecLin.toAddMonoidHom) ≃ ↥Λ :=
    { toFun := fun g ↦ ⟨(A⁻¹).1.mulVec g.1, by
        obtain ⟨x, hx, hgx⟩ := AddSubgroup.mem_map.mp g.2
        rwa [show (A⁻¹).1.mulVec g.1 = x by rw [← hgx]; exact sl_mulVec_inv_left A x]⟩
      invFun := fun g ↦ ⟨A.1.mulVec g.1, AddSubgroup.mem_map.mpr ⟨g.1, g.2, rfl⟩⟩
      left_inv g := Subtype.ext (sl_mulVec_inv_right A g.1)
      right_inv g := Subtype.ext (sl_mulVec_inv_left A g.1) }
  refine hF.image_of_equiv f (measurePreserving_specialLinearGroup μ A⁻¹).quasiMeasurePreserving
    e fun g x ↦ ?_
  change A.1.mulVec ((A⁻¹).1.mulVec g.1 + x) = g.1 + A.1.mulVec x
  rw [Matrix.mulVec_add, sl_mulVec_inv_right A g.1]

/-- **Unimodular covolume invariance**: for `A ∈ SL_s(E)` and any countable subgroup
`Λ ≤ Fin s → E` admitting an additive fundamental domain, `A · Λ` has the same covolume as `Λ`. -/
theorem addCovolume_map_specialLinearGroup {s : ℕ}
    [MeasurableSpace (Fin s → E)] [BorelSpace (Fin s → E)]
    (μ : Measure (Fin s → E)) [μ.IsAddHaarMeasure]
    (A : Matrix.SpecialLinearGroup (Fin s) E)
    {Λ : AddSubgroup (Fin s → E)} [Countable Λ] {F : Set (Fin s → E)}
    (hF : IsAddFundamentalDomain Λ F μ) :
    _root_.MeasureTheory.addCovolume (Λ.map A.1.mulVecLin.toAddMonoidHom) (Fin s → E) μ =
      _root_.MeasureTheory.addCovolume Λ (Fin s → E) μ := by
  have hF' := isAddFundamentalDomain_image_specialLinearGroup μ A hF
  have _ : Countable (Λ.map A.1.mulVecLin.toAddMonoidHom) :=
    (show Function.Surjective
      (fun g : ↥Λ ↦ (⟨A.1.mulVec g.1, AddSubgroup.mem_map.mpr ⟨g.1, g.2, rfl⟩⟩ :
        ↥(Λ.map A.1.mulVecLin.toAddMonoidHom))) from fun ⟨_, hy⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.mp hy; exact ⟨⟨x, hx⟩, rfl⟩).countable
  rw [hF'.covolume_eq_volume μ, hF.covolume_eq_volume μ, addHaar_image_specialLinearGroup μ A F]

end GeneralLocalField

end PaperLib.MeasureTheory

namespace PaperLib.FunctionFieldLattice

section HolomorphySLInvariance

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

/-- For every `A ∈ SL_s(ν.Completion)`, `A.1.mulVec '' F_s` is an additive fundamental domain for
`A · R_ν^s`. -/
theorem isAddFundamentalDomain_image_specialLinearGroup_holomorphyProductLattice
    (hK : IsFunctionField k K) (hex : IsIntegrallyClosedIn k K) (ν : Place k K) (s : ℕ)
    [MeasurableSpace ν.Completion] [BorelSpace ν.Completion]
    (A : Matrix.SpecialLinearGroup (Fin s) ν.Completion) :
    let _ := isNonarchimedeanLocalField_completion hK ν
    IsAddFundamentalDomain
      ((holomorphyProductLattice ν s).map A.1.mulVecLin.toAddMonoidHom)
      (A.1.mulVec '' holomorphyFundamentalDomain hK hex ν s)
      (Measure.pi fun _ : Fin s ↦ localAddHaar ν.Completion) := by
  let _ := isNonarchimedeanLocalField_completion hK ν; dsimp only
  have hfd := isAddFundamentalDomain_holomorphyFundamentalDomain hK hex ν s; dsimp only at hfd
  exact PaperLib.MeasureTheory.isAddFundamentalDomain_image_specialLinearGroup
    (Measure.pi fun _ : Fin s ↦ localAddHaar ν.Completion) A hfd

/-- Every unimodular translate `A · R_ν^s` (`A ∈ SL_s(ν.Completion)`) has exact covolume
`Nat.card k ^ ((genus k K - 1) * s)`. -/
theorem covolume_map_specialLinearGroup_holomorphyProductLattice
    (hK : IsFunctionField k K) (hex : IsIntegrallyClosedIn k K) (ν : Place k K) (s : ℕ)
    [MeasurableSpace ν.Completion] [BorelSpace ν.Completion]
    (A : Matrix.SpecialLinearGroup (Fin s) ν.Completion) :
    let _ := isNonarchimedeanLocalField_completion hK ν
    MeasureTheory.addCovolume
        ((holomorphyProductLattice ν s).map A.1.mulVecLin.toAddMonoidHom)
        (Fin s → ν.Completion)
        (Measure.pi fun _ : Fin s ↦ localAddHaar ν.Completion) =
      (Nat.card k : ℝ≥0∞) ^ (((genus k K : ℤ) - 1) * s) := by
  let _ := isNonarchimedeanLocalField_completion hK ν; dsimp only
  have _ := countable_holomorphyProductLattice hK ν s
  have hfd := isAddFundamentalDomain_holomorphyFundamentalDomain hK hex ν s; dsimp only at hfd
  have hcov := covolume_holomorphyProductLattice hK hex ν s; dsimp only at hcov
  exact (PaperLib.MeasureTheory.addCovolume_map_specialLinearGroup
    (Measure.pi fun _ : Fin s ↦ localAddHaar ν.Completion) A hfd).trans hcov

end HolomorphySLInvariance

/-! ### 6. Concrete witness on `RatFunc (ZMod 2)` at `Place.infty (ZMod 2)` -/

section ConcreteWitness

/-- Concrete covolume witness for `k = ZMod 2`, `K = RatFunc (ZMod 2)`, `ν = Place.infty (ZMod 2)`,
and arbitrary rank `s : ℕ`: `cov(R_∞^s) = 2 ^ (-s)`. -/
theorem covolume_holomorphyProductLattice_ratFunc_zmod_two (s : ℕ) :
    let _ := isNonarchimedeanLocalField_completion
      (IsFunctionField.ratFunc (ZMod 2)) (Place.infty (ZMod 2))
    let _ : MeasurableSpace (Place.infty (ZMod 2)).Completion :=
      borel (Place.infty (ZMod 2)).Completion
    have _ : BorelSpace (Place.infty (ZMod 2)).Completion := ⟨rfl⟩
    MeasureTheory.addCovolume
        (holomorphyProductLattice (Place.infty (ZMod 2)) s)
        (Fin s → (Place.infty (ZMod 2)).Completion)
        (Measure.pi fun _ : Fin s ↦ localAddHaar (Place.infty (ZMod 2)).Completion) =
      (2 : ℝ≥0∞) ^ (-(s : ℤ)) := by
  let _ := isNonarchimedeanLocalField_completion
    (IsFunctionField.ratFunc (ZMod 2)) (Place.infty (ZMod 2))
  let _ : MeasurableSpace (Place.infty (ZMod 2)).Completion :=
    borel (Place.infty (ZMod 2)).Completion
  have _ : BorelSpace (Place.infty (ZMod 2)).Completion := ⟨rfl⟩
  dsimp only
  have h := covolume_holomorphyProductLattice (IsFunctionField.ratFunc (ZMod 2))
    inferInstance (Place.infty (ZMod 2)) s
  dsimp only at h
  rw [h, genus_ratFunc, Nat.card_zmod]; norm_num

/-- Concrete rank-one covolume witness for `k = ZMod 2`, `K = RatFunc (ZMod 2)`,
`ν = Place.infty (ZMod 2)`: `cov(R_∞^1) = 2 ^ (-1)`. -/
theorem covolume_holomorphyProductLattice_ratFunc_zmod_two_one :
    let _ := isNonarchimedeanLocalField_completion
      (IsFunctionField.ratFunc (ZMod 2)) (Place.infty (ZMod 2))
    let _ : MeasurableSpace (Place.infty (ZMod 2)).Completion :=
      borel (Place.infty (ZMod 2)).Completion
    have _ : BorelSpace (Place.infty (ZMod 2)).Completion := ⟨rfl⟩
    MeasureTheory.addCovolume
        (holomorphyProductLattice (Place.infty (ZMod 2)) 1)
        (Fin 1 → (Place.infty (ZMod 2)).Completion)
        (Measure.pi fun _ : Fin 1 ↦ localAddHaar (Place.infty (ZMod 2)).Completion) =
      (2 : ℝ≥0∞) ^ (-1 : ℤ) := by
  simpa using covolume_holomorphyProductLattice_ratFunc_zmod_two 1

end ConcreteWitness

end PaperLib.FunctionFieldLattice
