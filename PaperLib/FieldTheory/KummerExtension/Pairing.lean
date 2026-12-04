module

public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import TauCeti.FieldTheory.Kummer.Character
public import TauCeti.FieldTheory.Kummer.Degree

import PaperLib.FieldTheory.KummerExtension.Capelli
import Mathlib.Tactic.NormNum.IsSquare

/-!
# The Base-Valued Kummer Pairing and Pontryagin Character Duality

Let `K` be a field containing `n` distinct `n`-th roots of unity (`HasEnoughRootsOfUnity K n`) for
`n ≠ 0`, let `E / K` be a field extension, and let `Δ ≤ Kˣ` be a subgroup whose elements admit
`n`-th roots in `E`. Building on `TauCeti.kummerField` and `CommGroup` Pontryagin duality, this
module constructs the canonical base-valued Kummer pairing on `K(Δ^{1/n}) / K`, proves its Galois
action characterization and two-sided nondegeneracy at arbitrary rank without finiteness hypotheses
on `Δ`, and upgrades both pairings to group isomorphisms when `[Δ : Δ ∩ (Kˣ)ⁿ] < ∞`.

## Main declarations

* `PaperLib.Algebra.rootsOfUnityMapEquiv`, `PaperLib.Algebra.rootsOfUnityMapEquiv_def`,
  `PaperLib.Algebra.coe_rootsOfUnityMapEquiv_apply`,
  `PaperLib.Algebra.algebraMap_rootsOfUnityMapEquiv_symm_apply`:
  canonical isomorphism `rootsOfUnity n K ≃* rootsOfUnity n F` for any faithful domain `K`-algebra
  `F` when `HasEnoughRootsOfUnity K n`.
* `PaperLib.CommGroup.monoidHomRootsOfUnityEquiv`,
  `PaperLib.CommGroup.monoidHomRootsOfUnityEquiv_def`,
  `PaperLib.CommGroup.monoidHomRootsOfUnityEquiv_apply`,
  `PaperLib.CommGroup.monoidHomRootsOfUnityEquiv_symm_apply`:
  codomain-restriction isomorphism `(G →* rootsOfUnity n M) ≃* (G →* Mˣ)` when
  `Monoid.exponent G ∣ n`, together with
  `PaperLib.CommGroup.monoidHom_rootsOfUnity_mulEquiv_of_hasEnoughRootsOfUnity` and
  `PaperLib.CommGroup.card_monoidHom_rootsOfUnity_eq_card`.
* `PaperLib.KummerExtension.kummerUnitPairing`, `PaperLib.KummerExtension.kummerPairing`,
  `PaperLib.KummerExtension.kummerDualPairing`:
  the unit Kummer pairing `Gal(K(Δ^{1/n}) / K) →* (Δ →* rootsOfUnity n K)`, its descent
  `Gal(K(Δ^{1/n}) / K) →* (Δ ⧸ P_n(Δ) →* rootsOfUnity n K)` modulo `n`-th powers, and the dual
  evaluation homomorphism `Δ ⧸ P_n(Δ) →* (Gal(K(Δ^{1/n}) / K) →* rootsOfUnity n K)`.
* `PaperLib.KummerExtension.algebraMap_kummerUnitPairing_apply`,
  `PaperLib.KummerExtension.algebraMap_kummerUnitPairing_apply_of_pow_eq`,
  `PaperLib.KummerExtension.smul_eq_of_pow_eq_kummerUnitPairing`,
  `PaperLib.KummerExtension.eq_kummerUnitPairing_iff`:
  root-independent ratio formula and unique Galois-action characterization `σ y = ζ • y`.
* `PaperLib.KummerExtension.kummerPairing_injective`,
  `PaperLib.KummerExtension.kummerDualPairing_injective`,
  `PaperLib.KummerExtension.forall_kummerUnitPairing_eq_one_iff`: left and right nondegeneracy of
  the Kummer pairing without any finiteness assumption on `Δ`.
* `PaperLib.KummerExtension.kummerGalEquivMonoidHom`,
  `PaperLib.KummerExtension.kummerQuotientEquivMonoidHom`,
  `PaperLib.KummerExtension.nonempty_gal_mulEquiv_quotient`: Pontryagin character group
  isomorphisms (`≃*`) when `Δ ∩ (Kˣ)ⁿ` has finite index in `Δ`.
* `PaperLib.KummerExtension.exists_kummerPairing_zpowers_two_rat_ne_one`,
  `PaperLib.KummerExtension.natCard_gal_kummerField_zpowers_two_rat`: non-vacuity witnesses for
  `ℚ(√2) / ℚ` inside `AlgebraicClosure ℚ`.
-/

public section

namespace PaperLib

namespace Algebra

section RootsOfUnityDescent

variable (K F : Type*) [CommRing K] [IsDomain K] [CommRing F] [IsDomain F]
  [Algebra K F] [FaithfulSMul K F] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]

/-- In a domain `K`-algebra `F` with `FaithfulSMul K F`, when `K` has enough `n`-th roots of unity
(`n ≠ 0`), restricting `algebraMap K F` induces a canonical group isomorphism
`rootsOfUnity n K ≃* rootsOfUnity n F`. -/
noncomputable def rootsOfUnityMapEquiv : rootsOfUnity n K ≃* rootsOfUnity n F :=
  rootsOfUnityEquivOfPrimitiveRoots (FaithfulSMul.algebraMap_injective K F) <|
    let ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
    ⟨ζ, (mem_primitiveRoots (NeZero.pos n)).mpr hζ⟩

/-- Definitional unfolding of `PaperLib.Algebra.rootsOfUnityMapEquiv`. -/
theorem rootsOfUnityMapEquiv_def :
    rootsOfUnityMapEquiv K F n =
      rootsOfUnityEquivOfPrimitiveRoots (FaithfulSMul.algebraMap_injective K F)
        (let ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
         ⟨ζ, (mem_primitiveRoots (NeZero.pos n)).mpr hζ⟩) :=
  (rfl)

/-- Ambient coercion of `PaperLib.Algebra.rootsOfUnityMapEquiv` agrees with `algebraMap K F`. -/
@[simp, grind =]
theorem coe_rootsOfUnityMapEquiv_apply (ζ : rootsOfUnity n K) :
    ((rootsOfUnityMapEquiv K F n ζ : Fˣ) : F) = algebraMap K F ((ζ : Kˣ) : K) := by
  simp [rootsOfUnityMapEquiv_def, val_rootsOfUnityEquivOfPrimitiveRoots_apply_coe]

/-- Applying `algebraMap K F` to `(PaperLib.Algebra.rootsOfUnityMapEquiv K F n).symm η` recovers
`η` in `F`. -/
@[simp, grind =]
theorem algebraMap_rootsOfUnityMapEquiv_symm_apply (η : rootsOfUnity n F) :
    algebraMap K F (((rootsOfUnityMapEquiv K F n).symm η : Kˣ) : K) = ((η : Fˣ) : F) := by
  rw [← coe_rootsOfUnityMapEquiv_apply, MulEquiv.apply_symm_apply]

/-- Composing `restrictRootsOfUnity (algebraMap K F) n` with `(rootsOfUnityMapEquiv K F n).symm`
is the identity on `rootsOfUnity n F`. -/
@[simp, grind =]
theorem restrictRootsOfUnity_rootsOfUnityMapEquiv_symm_apply (η : rootsOfUnity n F) :
    restrictRootsOfUnity (algebraMap K F) n ((rootsOfUnityMapEquiv K F n).symm η) = η := by
  apply rootsOfUnity.coe_injective
  simp

/-- Composing `(rootsOfUnityMapEquiv K F n).symm` with `restrictRootsOfUnity (algebraMap K F) n`
is the identity on `rootsOfUnity n K`. -/
@[simp, grind =]
theorem rootsOfUnityMapEquiv_symm_restrictRootsOfUnity_apply (ζ : rootsOfUnity n K) :
    (rootsOfUnityMapEquiv K F n).symm (restrictRootsOfUnity (algebraMap K F) n ζ) = ζ := by
  apply (rootsOfUnityMapEquiv K F n).injective
  apply rootsOfUnity.coe_injective
  simp

end RootsOfUnityDescent

end Algebra

namespace CommGroup

section CodomainRestriction

/-- When `Monoid.exponent G ∣ n` (`n ≠ 0`), post-composing with the subgroup inclusion
`rootsOfUnity n M ↪ Mˣ` gives a canonical group isomorphism
`(G →* rootsOfUnity n M) ≃* (G →* Mˣ)`. -/
def monoidHomRootsOfUnityEquiv {G M : Type*} [Group G] [CommMonoid M] {n : ℕ} [NeZero n]
    (hG : Monoid.exponent G ∣ n) :
    (G →* rootsOfUnity n M) ≃* (G →* Mˣ) where
  toFun χ := (rootsOfUnity n M).subtype.comp χ
  invFun φ := φ.codRestrict (rootsOfUnity n M) fun g ↦ by
    have hn : n ≠ 0 := NeZero.ne n
    rcases hG with ⟨k, hk⟩
    have hpow : (φ g) ^ (Monoid.exponent G * k) = 1 := by
      rw [pow_mul, ← map_pow, Monoid.pow_exponent_eq_one, map_one, one_pow]
    exact (mem_rootsOfUnity n _).mpr (hk ▸ if h0 : n = 0 then (hn h0).elim else hpow)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `PaperLib.CommGroup.monoidHomRootsOfUnityEquiv`. -/
theorem monoidHomRootsOfUnityEquiv_def {G M : Type*} [Group G] [CommMonoid M] {n : ℕ} [NeZero n]
    (hG : Monoid.exponent G ∣ n) :
    monoidHomRootsOfUnityEquiv (M := M) hG =
      { toFun := fun χ ↦ (rootsOfUnity n M).subtype.comp χ
        invFun := fun φ ↦ φ.codRestrict (rootsOfUnity n M) fun g ↦ by
          have hn : n ≠ 0 := NeZero.ne n
          rcases hG with ⟨k, hk⟩
          have hpow : (φ g) ^ (Monoid.exponent G * k) = 1 := by
            rw [pow_mul, ← map_pow, Monoid.pow_exponent_eq_one, map_one, one_pow]
          exact (mem_rootsOfUnity n _).mpr (hk ▸ if h0 : n = 0 then (hn h0).elim else hpow)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl } :=
  (rfl)

/-- Forward evaluation of `PaperLib.CommGroup.monoidHomRootsOfUnityEquiv`: coerces `χ g` to
`Mˣ`. -/
@[simp, grind =]
theorem monoidHomRootsOfUnityEquiv_apply {G M : Type*} [Group G] [CommMonoid M] {n : ℕ}
    [NeZero n] (hG : Monoid.exponent G ∣ n) (χ : G →* rootsOfUnity n M) (g : G) :
    monoidHomRootsOfUnityEquiv hG χ g = (χ g : Mˣ) :=
  (rfl)

/-- Coercing `(PaperLib.CommGroup.monoidHomRootsOfUnityEquiv hG).symm φ g` to `Mˣ` recovers
`φ g`. -/
@[simp, grind =]
theorem monoidHomRootsOfUnityEquiv_symm_apply {G M : Type*} [Group G] [CommMonoid M] {n : ℕ}
    [NeZero n] (hG : Monoid.exponent G ∣ n) (φ : G →* Mˣ) (g : G) :
    ((monoidHomRootsOfUnityEquiv hG).symm φ g : Mˣ) = φ g :=
  (rfl)

/-- A finite commutative group `G` whose exponent divides `n ≠ 0` is noncanonically isomorphic to
`G →* rootsOfUnity n M` whenever `M` has enough `n`-th roots of unity. -/
theorem monoidHom_rootsOfUnity_mulEquiv_of_hasEnoughRootsOfUnity {G M : Type*} [CommGroup G]
    [Finite G] [CommMonoid M] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity M n]
    (hG : Monoid.exponent G ∣ n) :
    Nonempty ((G →* rootsOfUnity n M) ≃* G) := by
  have : HasEnoughRootsOfUnity M (Monoid.exponent G) := HasEnoughRootsOfUnity.of_dvd M hG
  obtain ⟨e⟩ := _root_.CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G M
  exact ⟨(monoidHomRootsOfUnityEquiv hG).trans e⟩

/-- For a finite commutative group `G` whose exponent divides `n ≠ 0` and a commutative monoid `M`
with enough `n`-th roots of unity, `Nat.card (G →* rootsOfUnity n M) = Nat.card G`. -/
theorem card_monoidHom_rootsOfUnity_eq_card {G M : Type*} [CommGroup G] [Finite G]
    [CommMonoid M] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity M n]
    (hG : Monoid.exponent G ∣ n) :
    Nat.card (G →* rootsOfUnity n M) = Nat.card G :=
  let ⟨e⟩ := monoidHom_rootsOfUnity_mulEquiv_of_hasEnoughRootsOfUnity (M := M) hG
  Nat.card_congr e.toEquiv

end CodomainRestriction

end CommGroup

namespace KummerExtension

open _root_.Algebra _root_.IntermediateField

section ChosenRootHelpers

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ} {Δ : Subgroup Kˣ}

private noncomputable def kummerChosenRoot
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) (a : Δ) :
    TauCeti.kummerField E n Δ :=
  (TauCeti.exists_pow_eq_kummerField hroots a a.2).choose

private theorem kummerChosenRoot_pow
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) (a : Δ) :
    kummerChosenRoot hroots a ^ n = algebraMap K (TauCeti.kummerField E n Δ) (a : Kˣ) :=
  (TauCeti.exists_pow_eq_kummerField hroots a a.2).choose_spec

private theorem kummerChosenRoot_ne_zero [NeZero n]
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) (a : Δ) :
    kummerChosenRoot hroots a ≠ 0 :=
  TauCeti.ne_zero_of_pow_eq_algebraMap (kummerChosenRoot_pow hroots a)

private theorem exponent_quotient_pow_subgroupOf_dvd :
    Monoid.exponent (Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) ∣ n := by
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun d ↦ ?_
  induction d using QuotientGroup.induction_on with | H a => ?_
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact ⟨(a : Kˣ), by simp⟩

end ChosenRootHelpers

section KummerPairing

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ} [NeZero n]
  [HasEnoughRootsOfUnity K n] {Δ : Subgroup Kˣ}

private noncomputable def kummerRatioRoot
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (σ : Gal(TauCeti.kummerField E n Δ/K)) (a : Δ) :
    rootsOfUnity n K :=
  (PaperLib.Algebra.rootsOfUnityMapEquiv K (TauCeti.kummerField E n Δ) n).symm
    (rootsOfUnity.mkOfPowEq (σ (kummerChosenRoot hroots a) / kummerChosenRoot hroots a)
      (TauCeti.apply_div_pow_eq_one (kummerChosenRoot_ne_zero hroots a)
        (by rw [kummerChosenRoot_pow, AlgEquiv.commutes])))

private theorem algebraMap_kummerRatioRoot
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (σ : Gal(TauCeti.kummerField E n Δ/K)) (a : Δ) :
    algebraMap K (TauCeti.kummerField E n Δ) ((kummerRatioRoot hroots σ a : Kˣ) : K) =
      σ (kummerChosenRoot hroots a) / kummerChosenRoot hroots a := by
  rw [kummerRatioRoot, PaperLib.Algebra.algebraMap_rootsOfUnityMapEquiv_symm_apply,
    rootsOfUnity.coe_mkOfPowEq]

/-- The **unit Kummer pairing** `Gal(K(Δ^{1/n}) / K) →* (Δ →* rootsOfUnity n K)` sending an
automorphism `σ` and a radicand `a ∈ Δ` to the unique `n`-th root of unity `ζ ∈ μ_n(K)` satisfying
`σ y = ζ • y` for every `n`-th root `y ∈ K(Δ^{1/n})` of `a`. -/
noncomputable def kummerUnitPairing
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Gal(TauCeti.kummerField E n Δ/K) →* (Δ →* rootsOfUnity n K) where
  toFun σ :=
    { toFun a := kummerRatioRoot hroots σ a
      map_one' := Subtype.ext <| Units.ext <|
        (algebraMap K (TauCeti.kummerField E n Δ)).injective <| by
          rw [algebraMap_kummerRatioRoot, OneMemClass.coe_one, Units.val_one, map_one]
          exact σ.apply_div_self_eq_one_of_pow_eq (K := K) (n := n) (c := 1)
            (by rw [kummerChosenRoot_pow]; simp)
      map_mul' a b := Subtype.ext <| Units.ext <|
        (algebraMap K (TauCeti.kummerField E n Δ)).injective <| by
          rw [Subgroup.coe_mul, Units.val_mul, map_mul, algebraMap_kummerRatioRoot,
            algebraMap_kummerRatioRoot, algebraMap_kummerRatioRoot]
          exact σ.apply_div_self_eq_mul_of_pow_eq (K := K) (n := n)
            (by rw [mul_pow, kummerChosenRoot_pow, kummerChosenRoot_pow, kummerChosenRoot_pow]
                simp) }
  map_one' := MonoidHom.ext fun a ↦ Subtype.ext <| Units.ext <|
    (algebraMap K (TauCeti.kummerField E n Δ)).injective <| by
      change algebraMap K (TauCeti.kummerField E n Δ) ((kummerRatioRoot hroots 1 a : Kˣ) : K) =
        algebraMap K (TauCeti.kummerField E n Δ) (((1 : rootsOfUnity n K) : Kˣ) : K)
      rw [algebraMap_kummerRatioRoot, OneMemClass.coe_one, Units.val_one, map_one,
        AlgEquiv.one_apply, div_self (kummerChosenRoot_ne_zero hroots a)]
  map_mul' σ τ := MonoidHom.ext fun a ↦ Subtype.ext <| Units.ext <|
    (algebraMap K (TauCeti.kummerField E n Δ)).injective <| by
      change algebraMap K (TauCeti.kummerField E n Δ)
          ((kummerRatioRoot hroots (σ * τ) a : Kˣ) : K) =
        algebraMap K (TauCeti.kummerField E n Δ)
          (((kummerRatioRoot hroots σ a * kummerRatioRoot hroots τ a : rootsOfUnity n K) : Kˣ) : K)
      rw [Subgroup.coe_mul, Units.val_mul, map_mul, algebraMap_kummerRatioRoot,
        algebraMap_kummerRatioRoot, algebraMap_kummerRatioRoot]
      exact σ.mul_apply_div_self_of_pow_eq τ (kummerChosenRoot_pow hroots a)

/-- Definitional unfolding of `PaperLib.KummerExtension.kummerUnitPairing`. -/
theorem kummerUnitPairing_def
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (σ : Gal(TauCeti.kummerField E n Δ/K)) (a : Δ) :
    kummerUnitPairing hroots σ a =
      (PaperLib.Algebra.rootsOfUnityMapEquiv K (TauCeti.kummerField E n Δ) n).symm
        (rootsOfUnity.mkOfPowEq
          (σ ((TauCeti.exists_pow_eq_kummerField hroots a a.2).choose) /
            (TauCeti.exists_pow_eq_kummerField hroots a a.2).choose)
          (TauCeti.apply_div_pow_eq_one
            (TauCeti.ne_zero_of_pow_eq_algebraMap
              (TauCeti.exists_pow_eq_kummerField hroots a a.2).choose_spec)
            (by
              rw [(TauCeti.exists_pow_eq_kummerField hroots a a.2).choose_spec,
                AlgEquiv.commutes]))) :=
  (rfl)

/-- Root-independence of `kummerUnitPairing`: for any `y ∈ K(Δ^{1/n})` with `y ^ n = a`, the image
of `kummerUnitPairing hroots σ a` in `K(Δ^{1/n})` equals the Kummer ratio `σ y / y`. -/
theorem algebraMap_kummerUnitPairing_apply_of_pow_eq
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (σ : Gal(TauCeti.kummerField E n Δ/K)) {a : Δ} {y : TauCeti.kummerField E n Δ}
    (hy : y ^ n = algebraMap K (TauCeti.kummerField E n Δ) (a : Kˣ)) :
    algebraMap K (TauCeti.kummerField E n Δ) ((kummerUnitPairing hroots σ a : Kˣ) : K) =
      σ y / y := by
  have hpow : kummerChosenRoot hroots a ^ n = y ^ n :=
    (kummerChosenRoot_pow hroots a).trans hy.symm
  change algebraMap K (TauCeti.kummerField E n Δ) ((kummerRatioRoot hroots σ a : Kˣ) : K) =
    σ y / y
  rw [algebraMap_kummerRatioRoot]
  exact σ.apply_div_self_eq_of_pow_eq (K := K) hpow

/-- The image of `PaperLib.KummerExtension.kummerUnitPairing hroots σ a` in `K(Δ^{1/n})` equals the
Kummer ratio on the chosen `n`-th root of `a`. -/
@[simp, grind =]
theorem algebraMap_kummerUnitPairing_apply
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (σ : Gal(TauCeti.kummerField E n Δ/K)) (a : Δ) :
    algebraMap K (TauCeti.kummerField E n Δ) ((kummerUnitPairing hroots σ a : Kˣ) : K) =
      σ ((TauCeti.exists_pow_eq_kummerField hroots a a.2).choose) /
        (TauCeti.exists_pow_eq_kummerField hroots a a.2).choose :=
  algebraMap_kummerUnitPairing_apply_of_pow_eq hroots σ
    (TauCeti.exists_pow_eq_kummerField hroots a a.2).choose_spec

/-- Every `K`-automorphism `σ` of `K(Δ^{1/n})` acts on any `n`-th root `y ∈ K(Δ^{1/n})` of `a ∈ Δ`
by scalar multiplication with `kummerUnitPairing hroots σ a`. -/
theorem smul_eq_of_pow_eq_kummerUnitPairing
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (σ : Gal(TauCeti.kummerField E n Δ/K)) {a : Δ} {y : TauCeti.kummerField E n Δ}
    (hy : y ^ n = algebraMap K (TauCeti.kummerField E n Δ) (a : Kˣ)) :
    σ y = ((kummerUnitPairing hroots σ a : Kˣ) : K) • y := by
  rw [_root_.Algebra.smul_def, algebraMap_kummerUnitPairing_apply_of_pow_eq hroots σ hy,
    div_mul_cancel₀ _ (TauCeti.ne_zero_of_pow_eq_algebraMap hy)]

/-- Unique Galois-action characterization of `kummerUnitPairing`: for any `n`-th root
`y ∈ K(Δ^{1/n})` of `a ∈ Δ`, an `n`-th root of unity `ζ ∈ rootsOfUnity n K` equals
`kummerUnitPairing hroots σ a` if and only if `σ y = ((ζ : Kˣ) : K) • y`. -/
theorem eq_kummerUnitPairing_iff
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (σ : Gal(TauCeti.kummerField E n Δ/K)) {a : Δ} {y : TauCeti.kummerField E n Δ}
    (hy : y ^ n = algebraMap K (TauCeti.kummerField E n Δ) (a : Kˣ)) (ζ : rootsOfUnity n K) :
    ζ = kummerUnitPairing hroots σ a ↔ σ y = ((ζ : Kˣ) : K) • y := by
  refine ⟨fun h ↦ h ▸ smul_eq_of_pow_eq_kummerUnitPairing hroots σ hy, fun h ↦ ?_⟩
  apply Subtype.ext <| Units.ext <| (algebraMap K (TauCeti.kummerField E n Δ)).injective <| ?_
  rw [algebraMap_kummerUnitPairing_apply_of_pow_eq hroots σ hy, h, _root_.Algebra.smul_def,
    mul_div_cancel_right₀ _ (TauCeti.ne_zero_of_pow_eq_algebraMap hy)]

/-- The unit Kummer pairing vanishes on `n`-th powers of base units in `Δ ∩ (Kˣ)ⁿ`. -/
theorem kummerUnitPairing_eq_one_of_mem_pow_range
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (σ : Gal(TauCeti.kummerField E n Δ/K)) {a : Δ}
    (ha : a ∈ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) :
    kummerUnitPairing hroots σ a = 1 := by
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp ha
  apply Subtype.ext <| Units.ext <| (algebraMap K (TauCeti.kummerField E n Δ)).injective <| ?_
  rw [algebraMap_kummerUnitPairing_apply_of_pow_eq hroots σ (kummerChosenRoot_pow hroots a),
    OneMemClass.coe_one, Units.val_one, map_one]
  exact σ.apply_div_self_eq_one_of_pow_eq (K := K) (n := n) (c := c)
    (by rw [kummerChosenRoot_pow, ← hc]; simp)

/-- The **base-valued Kummer pairing**
`Gal(K(Δ^{1/n}) / K) →* (Δ ⧸ (Δ ∩ (Kˣ)ⁿ) →* rootsOfUnity n K)` obtained by descending
`kummerUnitPairing` modulo `n`-th powers in `Kˣ`. -/
noncomputable def kummerPairing
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Gal(TauCeti.kummerField E n Δ/K) →*
      (Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) →* rootsOfUnity n K) where
  toFun σ := QuotientGroup.lift ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)
    (kummerUnitPairing hroots σ) fun _ ha ↦
      MonoidHom.mem_ker.mpr (kummerUnitPairing_eq_one_of_mem_pow_range hroots σ ha)
  map_one' := MonoidHom.ext fun d ↦ by
    induction d using QuotientGroup.induction_on with | H a => ?_
    change kummerUnitPairing hroots 1 a = 1
    rw [map_one, MonoidHom.one_apply]
  map_mul' σ τ := MonoidHom.ext fun d ↦ by
    induction d using QuotientGroup.induction_on with | H a => ?_
    change kummerUnitPairing hroots (σ * τ) a =
      kummerUnitPairing hroots σ a * kummerUnitPairing hroots τ a
    rw [map_mul, MonoidHom.mul_apply]

/-- Definitional unfolding of `PaperLib.KummerExtension.kummerPairing`. -/
theorem kummerPairing_def
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (σ : Gal(TauCeti.kummerField E n Δ/K)) :
    kummerPairing hroots σ =
      QuotientGroup.lift ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)
        (kummerUnitPairing hroots σ) fun _ ha ↦
          MonoidHom.mem_ker.mpr (kummerUnitPairing_eq_one_of_mem_pow_range hroots σ ha) :=
  (rfl)

/-- Evaluating `PaperLib.KummerExtension.kummerPairing` on a coset `QuotientGroup.mk a` recovers
`PaperLib.KummerExtension.kummerUnitPairing`. -/
@[simp, grind =]
theorem kummerPairing_mk_apply
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (σ : Gal(TauCeti.kummerField E n Δ/K)) (a : Δ) :
    kummerPairing hroots σ (QuotientGroup.mk a) = kummerUnitPairing hroots σ a :=
  (rfl)

/-- The **dual Kummer pairing**
`Δ ⧸ (Δ ∩ (Kˣ)ⁿ) →* (Gal(K(Δ^{1/n}) / K) →* rootsOfUnity n K)` obtained by flipping
`kummerPairing`. -/
noncomputable def kummerDualPairing
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) →*
      (Gal(TauCeti.kummerField E n Δ/K) →* rootsOfUnity n K) :=
  (kummerPairing hroots).flip

/-- Definitional unfolding of `PaperLib.KummerExtension.kummerDualPairing`. -/
theorem kummerDualPairing_def
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    kummerDualPairing hroots = (kummerPairing hroots).flip :=
  (rfl)

/-- Evaluating `PaperLib.KummerExtension.kummerDualPairing hroots d σ` agrees with
`PaperLib.KummerExtension.kummerPairing hroots σ d`. -/
@[simp, grind =]
theorem kummerDualPairing_apply_apply
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (d : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ))
    (σ : Gal(TauCeti.kummerField E n Δ/K)) :
    kummerDualPairing hroots d σ = kummerPairing hroots σ d :=
  (rfl)

/-- **Left nondegeneracy of the Kummer pairing (arbitrary rank).** Without any finiteness
hypothesis on `Δ`, `kummerPairing hroots` is injective: an automorphism pairing trivially with
every element of `Δ` fixes every `n`-th-root generator of `K(Δ^{1/n})`. -/
theorem kummerPairing_injective
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Function.Injective (kummerPairing hroots) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  apply AlgEquiv.coe_toAlgHom_injective
  refine algHom_ext_of_eq_adjoin K TauCeti.kummerField_def fun x ⟨a, ha, hx⟩ ↦ ?_
  let y : TauCeti.kummerField E n Δ := ⟨x, TauCeti.mem_kummerField_of_pow_eq ha hx⟩
  have hy : y ^ n = algebraMap K (TauCeti.kummerField E n Δ) a := Subtype.ext (by simpa using hx)
  have h1 : kummerUnitPairing hroots σ ⟨a, ha⟩ = 1 := by
    simpa using DFunLike.congr_fun hσ (QuotientGroup.mk ⟨a, ha⟩)
  have hsmul := smul_eq_of_pow_eq_kummerUnitPairing hroots σ (a := ⟨a, ha⟩) hy
  rw [h1, OneMemClass.coe_one, Units.val_one, one_smul] at hsmul
  simpa using congrArg Subtype.val hsmul

/-- An element `a ∈ Δ` pairs trivially with every `σ ∈ Gal(K(Δ^{1/n}) / K)` if and only if `a` is
already an `n`-th power in `Kˣ` (without any finiteness assumption on `Δ`). -/
theorem forall_kummerUnitPairing_eq_one_iff
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) (a : Δ) :
    (∀ σ : Gal(TauCeti.kummerField E n Δ/K), kummerUnitPairing hroots σ a = 1) ↔
      (a : Kˣ) ∈ (powMonoidHom n : Kˣ →* Kˣ).range := by
  refine ⟨fun h ↦ ?_, fun ha σ ↦ kummerUnitPairing_eq_one_of_mem_pow_range hroots σ ha⟩
  have hfix : ∀ σ : Gal(TauCeti.kummerField E n Δ/K),
      σ (kummerChosenRoot hroots a) = kummerChosenRoot hroots a := fun σ ↦ by
    have hsmul := smul_eq_of_pow_eq_kummerUnitPairing hroots σ (kummerChosenRoot_pow hroots a)
    rwa [h σ, OneMemClass.coe_one, Units.val_one, one_smul] at hsmul
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact kummerChosenRoot_ne_zero hroots a (by rw [← hc, map_zero])
  refine ⟨Units.mk0 c hc0, Units.ext ((algebraMap K (TauCeti.kummerField E n Δ)).injective ?_)⟩
  rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, hc,
    kummerChosenRoot_pow]

/-- **Right nondegeneracy of the Kummer pairing (arbitrary rank).** Without any finiteness
hypothesis on `Δ`, `kummerDualPairing hroots` is injective: any coset in `Δ ⧸ (Δ ∩ (Kˣ)ⁿ)` pairing
trivially with all of `Gal(K(Δ^{1/n}) / K)` is trivial. -/
theorem kummerDualPairing_injective
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Function.Injective (kummerDualPairing hroots) := by
  rw [injective_iff_map_eq_one]
  intro d hd
  induction d using QuotientGroup.induction_on with | H a => ?_
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
    ← forall_kummerUnitPairing_eq_one_iff hroots]
  intro σ
  simpa using DFunLike.congr_fun hd σ

section FiniteRelIndex

variable [(powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ]

/-- When `[Δ : Δ ∩ (Kˣ)ⁿ] < ∞`, the Kummer pairing `kummerPairing hroots` is bijective. -/
theorem kummerPairing_bijective
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Function.Bijective (kummerPairing hroots) := by
  set P := (powMonoidHom n : Kˣ →* Kˣ).range
  have : (P.subgroupOf Δ).FiniteIndex := ⟨Subgroup.relIndex_ne_zero⟩
  have : Finite (Δ ⧸ P.subgroupOf Δ →* rootsOfUnity n K) :=
    Finite.of_injective _ DFunLike.coe_injective
  let _ : CommGroup (Δ ⧸ P.subgroupOf Δ) := QuotientGroup.Quotient.commGroup (P.subgroupOf Δ)
  have hcard : Nat.card Gal(TauCeti.kummerField E n Δ/K) =
      Nat.card (Δ ⧸ P.subgroupOf Δ →* rootsOfUnity n K) := by
    rw [PaperLib.CommGroup.card_monoidHom_rootsOfUnity_eq_card
        (G := Δ ⧸ P.subgroupOf Δ) (M := K) exponent_quotient_pow_subgroupOf_dvd,
      IsGalois.card_aut_eq_finrank, TauCeti.finrank_kummerField hroots, Subgroup.relIndex,
      Subgroup.index]
  exact (Nat.bijective_iff_injective_and_card (kummerPairing hroots)).mpr
    ⟨kummerPairing_injective hroots, hcard⟩

/-- When `[Δ : Δ ∩ (Kˣ)ⁿ] < ∞`, the dual Kummer pairing `kummerDualPairing hroots` is bijective. -/
theorem kummerDualPairing_bijective
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Function.Bijective (kummerDualPairing hroots) := by
  set P := (powMonoidHom n : Kˣ →* Kˣ).range
  have : (P.subgroupOf Δ).FiniteIndex := ⟨Subgroup.relIndex_ne_zero⟩
  have : Finite (Gal(TauCeti.kummerField E n Δ/K) →* rootsOfUnity n K) :=
    Finite.of_injective _ DFunLike.coe_injective
  let hG : Group Gal(TauCeti.kummerField E n Δ/K) := inferInstance
  let _ : CommGroup Gal(TauCeti.kummerField E n Δ/K) :=
    { hG with mul_comm := IsMulCommutative.is_comm.comm }
  have hcard : Nat.card (Δ ⧸ P.subgroupOf Δ) =
      Nat.card (Gal(TauCeti.kummerField E n Δ/K) →* rootsOfUnity n K) := by
    rw [PaperLib.CommGroup.card_monoidHom_rootsOfUnity_eq_card
        (G := Gal(TauCeti.kummerField E n Δ/K)) (M := K) TauCeti.exponent_algEquiv_kummerField_dvd,
      IsGalois.card_aut_eq_finrank, TauCeti.finrank_kummerField hroots, Subgroup.relIndex,
      Subgroup.index]
  exact (Nat.bijective_iff_injective_and_card (kummerDualPairing hroots)).mpr
    ⟨kummerDualPairing_injective hroots, hcard⟩

/-- **Pontryagin character isomorphism for `Gal(K(Δ^{1/n}) / K)`.** When `[Δ : Δ ∩ (Kˣ)ⁿ] < ∞`,
the Kummer pairing identifies `Gal(K(Δ^{1/n}) / K)` with the character group
`Δ ⧸ (Δ ∩ (Kˣ)ⁿ) →* rootsOfUnity n K`. -/
noncomputable def kummerGalEquivMonoidHom
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Gal(TauCeti.kummerField E n Δ/K) ≃*
      (Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) →* rootsOfUnity n K) :=
  MulEquiv.ofBijective (kummerPairing hroots) (kummerPairing_bijective hroots)

/-- Definitional unfolding of `PaperLib.KummerExtension.kummerGalEquivMonoidHom`. -/
theorem kummerGalEquivMonoidHom_def
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    kummerGalEquivMonoidHom hroots =
      MulEquiv.ofBijective (kummerPairing hroots) (kummerPairing_bijective hroots) :=
  (rfl)

/-- Forward evaluation of `PaperLib.KummerExtension.kummerGalEquivMonoidHom` agrees with
`PaperLib.KummerExtension.kummerPairing`. -/
@[simp, grind =]
theorem kummerGalEquivMonoidHom_apply
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (σ : Gal(TauCeti.kummerField E n Δ/K)) :
    kummerGalEquivMonoidHom hroots σ = kummerPairing hroots σ :=
  (rfl)

/-- Applying `PaperLib.KummerExtension.kummerPairing` to
`(PaperLib.KummerExtension.kummerGalEquivMonoidHom hroots).symm χ` recovers the character `χ`. -/
@[simp, grind =]
theorem kummerPairing_kummerGalEquivMonoidHom_symm_apply
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (χ : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) →* rootsOfUnity n K) :
    kummerPairing hroots ((kummerGalEquivMonoidHom hroots).symm χ) = χ :=
  (kummerGalEquivMonoidHom hroots).apply_symm_apply χ

/-- Characterization of `(PaperLib.KummerExtension.kummerGalEquivMonoidHom hroots).symm χ = σ` in
terms of `PaperLib.KummerExtension.kummerPairing`. -/
theorem kummerGalEquivMonoidHom_symm_apply_eq_iff
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (χ : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) →* rootsOfUnity n K)
    (σ : Gal(TauCeti.kummerField E n Δ/K)) :
    (kummerGalEquivMonoidHom hroots).symm χ = σ ↔ kummerPairing hroots σ = χ := by
  rw [(kummerGalEquivMonoidHom hroots).symm_apply_eq, kummerGalEquivMonoidHom_apply, eq_comm]

/-- **Pontryagin character isomorphism for `Δ ⧸ (Δ ∩ (Kˣ)ⁿ)`.** When `[Δ : Δ ∩ (Kˣ)ⁿ] < ∞`, the
dual Kummer pairing identifies `Δ ⧸ (Δ ∩ (Kˣ)ⁿ)` with the character group
`Gal(K(Δ^{1/n}) / K) →* rootsOfUnity n K`. -/
noncomputable def kummerQuotientEquivMonoidHom
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    (Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) ≃*
      (Gal(TauCeti.kummerField E n Δ/K) →* rootsOfUnity n K) :=
  MulEquiv.ofBijective (kummerDualPairing hroots) (kummerDualPairing_bijective hroots)

/-- Definitional unfolding of `PaperLib.KummerExtension.kummerQuotientEquivMonoidHom`. -/
theorem kummerQuotientEquivMonoidHom_def
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    kummerQuotientEquivMonoidHom hroots =
      MulEquiv.ofBijective (kummerDualPairing hroots) (kummerDualPairing_bijective hroots) :=
  (rfl)

/-- Forward evaluation of `PaperLib.KummerExtension.kummerQuotientEquivMonoidHom` agrees with
`PaperLib.KummerExtension.kummerDualPairing`. -/
@[simp, grind =]
theorem kummerQuotientEquivMonoidHom_apply
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (d : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) :
    kummerQuotientEquivMonoidHom hroots d = kummerDualPairing hroots d :=
  (rfl)

/-- Applying `PaperLib.KummerExtension.kummerDualPairing` to
`(PaperLib.KummerExtension.kummerQuotientEquivMonoidHom hroots).symm ψ` recovers the character
`ψ`. -/
@[simp, grind =]
theorem kummerDualPairing_kummerQuotientEquivMonoidHom_symm_apply
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (ψ : Gal(TauCeti.kummerField E n Δ/K) →* rootsOfUnity n K) :
    kummerDualPairing hroots ((kummerQuotientEquivMonoidHom hroots).symm ψ) = ψ :=
  (kummerQuotientEquivMonoidHom hroots).apply_symm_apply ψ

/-- Characterization of `(PaperLib.KummerExtension.kummerQuotientEquivMonoidHom hroots).symm ψ = d`
in terms of `PaperLib.KummerExtension.kummerDualPairing`. -/
theorem kummerQuotientEquivMonoidHom_symm_apply_eq_iff
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a)
    (ψ : Gal(TauCeti.kummerField E n Δ/K) →* rootsOfUnity n K)
    (d : Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)) :
    (kummerQuotientEquivMonoidHom hroots).symm ψ = d ↔ kummerDualPairing hroots d = ψ := by
  rw [(kummerQuotientEquivMonoidHom hroots).symm_apply_eq, kummerQuotientEquivMonoidHom_apply,
    eq_comm]

/-- When `[Δ : Δ ∩ (Kˣ)ⁿ] < ∞`, the Galois group `Gal(K(Δ^{1/n}) / K)` is (noncanonically)
isomorphic as a multiplicative group to the power-class quotient `Δ ⧸ (Δ ∩ (Kˣ)ⁿ)`. -/
theorem nonempty_gal_mulEquiv_quotient
    (hroots : ∀ a ∈ Δ, ∃ x : E, x ^ n = algebraMap K E a) :
    Nonempty (Gal(TauCeti.kummerField E n Δ/K) ≃*
      (Δ ⧸ ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ))) := by
  set P := (powMonoidHom n : Kˣ →* Kˣ).range
  have : (P.subgroupOf Δ).FiniteIndex := ⟨Subgroup.relIndex_ne_zero⟩
  let _ : CommGroup (Δ ⧸ P.subgroupOf Δ) := QuotientGroup.Quotient.commGroup (P.subgroupOf Δ)
  obtain ⟨e⟩ := PaperLib.CommGroup.monoidHom_rootsOfUnity_mulEquiv_of_hasEnoughRootsOfUnity
    (G := Δ ⧸ P.subgroupOf Δ) (M := K) (exponent_quotient_pow_subgroupOf_dvd (Δ := Δ))
  exact ⟨(kummerGalEquivMonoidHom hroots).trans e⟩

end FiniteRelIndex

end KummerPairing

section NonVacuityWitnesses

open scoped PaperLib.HasEnoughRootsOfUnity

private theorem relIndex_zpowers_two_rat :
    (powMonoidHom 2 : ℚˣ →* ℚˣ).range.relIndex
      (Subgroup.zpowers (Units.mk0 (2 : ℚ) (by norm_num))) = 2 := by
  let u₂ : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  set P := (powMonoidHom 2 : ℚˣ →* ℚˣ).range
  have hu₂_not : u₂ ∉ P := by
    rintro ⟨v, hv⟩
    refine (by norm_num : ¬ IsSquare (2 : ℚ)) ⟨(v : ℚ), ?_⟩
    have hval : (v : ℚ) ^ 2 = 2 := by simpa [u₂] using congrArg Units.val hv
    linarith [sq (v : ℚ)]
  refine Subgroup.relIndex_eq_two_iff.mpr ⟨u₂, Subgroup.mem_zpowers u₂, fun b hb ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmem : u₂ ^ (k + k) ∈ P := ⟨u₂ ^ k, by rw [powMonoidHom_apply, sq, ← zpow_add]⟩
    have hnot : u₂ ^ (k + k) * u₂ ∉ P := fun h ↦
      hu₂_not (by simpa using P.mul_mem (P.inv_mem hmem) h)
    exact Or.inr ⟨hmem, hnot⟩
  · have hmem : u₂ ^ (2 * k + 1) * u₂ ∈ P := by
      refine ⟨u₂ ^ (k + 1), ?_⟩
      rw [powMonoidHom_apply, sq, ← zpow_add, ← zpow_add_one]
      congr 1
      ring
    have hnot : u₂ ^ (2 * k + 1) ∉ P := fun h ↦
      hu₂_not (by simpa [mul_assoc] using P.mul_mem (P.inv_mem h) hmem)
    exact Or.inl ⟨hmem, hnot⟩

/-- Non-vacuity witness: over `ℚ` inside `AlgebraicClosure ℚ` at `n = 2` with
`Δ = Subgroup.zpowers (Units.mk0 2 _)`, there exist `σ` and `d` on which `kummerPairing` is
nontrivial (`≠ 1`). -/
theorem exists_kummerPairing_zpowers_two_rat_ne_one :
    let Δ : Subgroup ℚˣ := Subgroup.zpowers (Units.mk0 (2 : ℚ) (by norm_num))
    ∃ (_ : HasEnoughRootsOfUnity ℚ 2)
      (σ : Gal(TauCeti.kummerField (AlgebraicClosure ℚ) 2 Δ/ℚ))
      (d : Δ ⧸ ((powMonoidHom 2 : ℚˣ →* ℚˣ).range.subgroupOf Δ)),
      kummerPairing (fun a _ ↦
        IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) a) (by norm_num))
        σ d ≠ 1 := by
  intro Δ
  let u₂ : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  let a₂ : Δ := ⟨u₂, Subgroup.mem_zpowers u₂⟩
  have hroots : ∀ a ∈ Δ, ∃ x : AlgebraicClosure ℚ,
      x ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) a :=
    fun a _ ↦ IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) a) (by norm_num)
  have hnot : (a₂ : ℚˣ) ∉ (powMonoidHom 2 : ℚˣ →* ℚˣ).range := by
    rintro ⟨v, hv⟩
    refine (by norm_num : ¬ IsSquare (2 : ℚ)) ⟨(v : ℚ), ?_⟩
    have hval : (v : ℚ) ^ 2 = 2 := by simpa [a₂, u₂] using congrArg Units.val hv
    linarith [sq (v : ℚ)]
  rw [← forall_kummerUnitPairing_eq_one_iff hroots] at hnot
  push Not at hnot
  obtain ⟨σ, hσ⟩ := hnot
  exact ⟨inferInstance, σ, QuotientGroup.mk a₂, hσ⟩

/-- Non-vacuity witness: over `ℚ` inside `AlgebraicClosure ℚ` at `n = 2` with
`Δ = Subgroup.zpowers (Units.mk0 2 _)`, the Kummer Galois group has cardinality `2`. -/
theorem natCard_gal_kummerField_zpowers_two_rat :
    let Δ : Subgroup ℚˣ := Subgroup.zpowers (Units.mk0 (2 : ℚ) (by norm_num))
    Nat.card Gal(TauCeti.kummerField (AlgebraicClosure ℚ) 2 Δ/ℚ) = 2 := by
  intro Δ
  have hidx : (powMonoidHom 2 : ℚˣ →* ℚˣ).range.relIndex Δ = 2 := relIndex_zpowers_two_rat
  have : (powMonoidHom 2 : ℚˣ →* ℚˣ).range.IsFiniteRelIndex Δ := ⟨by omega⟩
  rw [IsGalois.card_aut_eq_finrank,
    TauCeti.finrank_kummerField (fun a _ ↦
      IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) a) (by norm_num)),
    hidx]

end NonVacuityWitnesses

end KummerExtension

end PaperLib

end
