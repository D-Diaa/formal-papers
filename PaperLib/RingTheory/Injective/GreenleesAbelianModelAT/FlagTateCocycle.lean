module

public import PaperLib.RingTheory.Injective.GreenleesAbelianModelAT.DimFlagBorel
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Ring.Submonoid.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Flag Euler Submonoids, Localized Flag Tate Rings, and Component-Slice Cocycle

This module constructs Greenlees–Shipley flag representation Euler classes `flagEulerElem`,
multiplicative Euler submonoids `flagEulerSubmonoid`, and localized flag Tate rings
`FlagTateRing r S` for arbitrary torus rank `r : ℕ`, proves non-zero-divisor properties,
injectivity of localization, functoriality and flatness of `FlagTateRing r S` over
`DimBorelProduct r d`, the multiplicative splitting `e(S; d_a, d_b; χ) = e(S; d_a, m; χ) ·
e(S; m, d_b; χ)`, and the Greenlees–Shipley component-slice cocycle isomorphism
`T_{d₁,d₂} ⊗[𝒪_{d₂}] (T_{d₂,d₃} ⊗[𝒪_{d₃}] W) ≃ₗ[𝒪_{d₁}] T_{d₁,d₂,d₃} ⊗[𝒪_{d₃}] W`.

## Main definitions

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.flagEulerElem` and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.flagEulerSubmonoid`: flag representation Euler
  classes and multiplicative submonoids `ℰ_S ⊆ FlagBorelRing r S`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.FlagTateRing`,
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.flagTateMap`, and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.dimToFlagTate`: localized flag Tate rings
  `T_S = ℰ_S⁻¹ 𝒪_S` and functorial maps.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.flagTateCocycleHom` and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.flagTateComponentSliceEquiv`: the cocycle
  algebra homomorphism and the component-slice linear equivalence.

## Main results

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.flagEulerElem_split`: multiplicative splitting
  of flag Euler classes across intermediate dimensions `d_a ≤ m ≤ d_b`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.flagTate_flat`: `FlagTateRing r S` is flat over
  `DimBorelProduct r d` for every `d ∈ S`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.flagTateComponentSliceEquiv`: linear
  equivalence `T_{d₁,d₂} ⊗[𝒪_{d₂}] (T_{d₂,d₃} ⊗[𝒪_{d₃}] W) ≃ₗ[𝒪_{d₁}] T_{d₁,d₂,d₃} ⊗[𝒪_{d₃}] W`.

## References

- J. P. C. Greenlees, *Rational torus-equivariant stable homotopy II: the algebra of the standard
  model*, J. Pure Appl. Algebra 216 (2012), 2541–2582.
- J. P. C. Greenlees and B. Shipley, *An algebraic model for rational torus-equivariant spectra*,
  J. Topol. 11 (2018), 666–719.
-/

namespace PaperLib.AlgebraicTopology.GreenleesRationalTorus

open scoped TensorProduct

public section

/-! ### 1. Flag Euler Submonoids, `FlagTateRing`, Functoriality, and Flatness -/

section FlagEuler
variable {r : ℕ}

private theorem borelInflation_congr_flag' {S : NonemptyDimFlag r}
    {K : ClosedTorusSubgroup r} {f₁ f₂ : DimFlagChain r S} (hEq : f₁ = f₂)
    (h₁ : K ≤ f₁.base.1) (h₂ : K ≤ f₂.base.1) (g : FlagBorelRing r S) :
    borelInflation h₁ (g.1 f₁) = borelInflation h₂ (g.1 f₂) := by
  subst hEq; rfl

/-- Flag representation Euler class `e(S; d_a, d_b; χ) ∈ FlagBorelRing r S`. -/
noncomputable def flagEulerElem (S : NonemptyDimFlag r) {d_a d_b : Fin (r + 1)}
    (ha : d_a ∈ S.1) (hb : d_b ∈ S.1) (χ : CharacterLattice r) : FlagBorelRing r S :=
  ⟨fun f ↦ @dite _ (χ ∈ characterAnnihilator r f.base.1.subgroup ∧
        χ ∈ characterAnnihilator r (f.chain d_a ha).1.1.subgroup ∧
        χ ∉ characterAnnihilator r (f.chain d_b hb).1.1.subgroup)
      (Classical.propDecidable _) (fun hK ↦ borelEulerClass f.base.1 χ hK.1) (fun _ ↦ 1),
    mem_flagBorelSubalgebra_iff.mpr ⟨1, fun f ↦ by
      classical
      split_ifs with hK
      · exact borelEulerClass_mem_borelDegreeLe f.base.1 χ hK.1 le_rfl
      · exact one_mem_borelDegreeLe f.base.1 1⟩⟩

theorem flagEulerElem_apply (S : NonemptyDimFlag r) {d_a d_b : Fin (r + 1)}
    (ha : d_a ∈ S.1) (hb : d_b ∈ S.1) (χ : CharacterLattice r) (f : DimFlagChain r S) :
    (flagEulerElem S ha hb χ).val f =
      @dite _ (χ ∈ characterAnnihilator r f.base.1.subgroup ∧
        χ ∈ characterAnnihilator r (f.chain d_a ha).1.1.subgroup ∧
        χ ∉ characterAnnihilator r (f.chain d_b hb).1.1.subgroup)
      (Classical.propDecidable _) (fun hK ↦ borelEulerClass f.base.1 χ hK.1) (fun _ ↦ 1) := by
  rfl

theorem flagEulerElem_eval_of_cond (S : NonemptyDimFlag r) {d_a d_b : Fin (r + 1)}
    (ha : d_a ∈ S.1) (hb : d_b ∈ S.1) (χ : CharacterLattice r) (f : DimFlagChain r S)
    (hK : χ ∈ characterAnnihilator r f.base.1.subgroup ∧
      χ ∈ characterAnnihilator r (f.chain d_a ha).1.1.subgroup ∧
      χ ∉ characterAnnihilator r (f.chain d_b hb).1.1.subgroup) :
    (flagEulerElem S ha hb χ).val f = borelEulerClass f.base.1 χ hK.1 := by
  rw [flagEulerElem_apply]; split_ifs; rfl

theorem flagEulerElem_eval_of_not_cond (S : NonemptyDimFlag r) {d_a d_b : Fin (r + 1)}
    (ha : d_a ∈ S.1) (hb : d_b ∈ S.1) (χ : CharacterLattice r) (f : DimFlagChain r S)
    (hK : ¬ (χ ∈ characterAnnihilator r f.base.1.subgroup ∧
      χ ∈ characterAnnihilator r (f.chain d_a ha).1.1.subgroup ∧
      χ ∉ characterAnnihilator r (f.chain d_b hb).1.1.subgroup)) :
    (flagEulerElem S ha hb χ).val f = 1 := by
  rw [flagEulerElem_apply]; simp only [hK, ↓reduceDIte]

/-- The flag Euler multiplicative submonoid `ℰ_S ⊆ FlagBorelRing r S`. -/
noncomputable def flagEulerSubmonoid (r : ℕ) (S : NonemptyDimFlag r) :
    Submonoid (FlagBorelRing r S) :=
  Submonoid.closure { g | ∃ (d_a d_b : Fin (r + 1)) (ha : d_a ∈ S.1) (hb : d_b ∈ S.1)
    (_ : d_a ≤ d_b) (χ : CharacterLattice r), g = flagEulerElem S ha hb χ }

theorem flagEulerSubmonoid_def (r : ℕ) (S : NonemptyDimFlag r) :
    flagEulerSubmonoid r S =
      Submonoid.closure { g | ∃ (d_a d_b : Fin (r + 1)) (ha : d_a ∈ S.1) (hb : d_b ∈ S.1)
        (_ : d_a ≤ d_b) (χ : CharacterLattice r), g = flagEulerElem S ha hb χ } := by rfl

theorem flagEulerElem_mem_flagEulerSubmonoid (S : NonemptyDimFlag r) {d_a d_b : Fin (r + 1)}
    (ha : d_a ∈ S.1) (hb : d_b ∈ S.1) (hle : d_a ≤ d_b) (χ : CharacterLattice r) :
    flagEulerElem S ha hb χ ∈ flagEulerSubmonoid r S :=
  Submonoid.subset_closure ⟨d_a, d_b, ha, hb, hle, χ, rfl⟩

theorem flagEulerSubmonoid_eval_ne_zero (S : NonemptyDimFlag r) {s : FlagBorelRing r S}
    (hs : s ∈ flagEulerSubmonoid r S) (f : DimFlagChain r S) : s.val f ≠ 0 := by
  have := (rationalBorelRing_quotientTorus_polyRing f.base.1).2.1
  induction hs using Submonoid.closure_induction with
  | mem _ hg =>
    obtain ⟨d_a, d_b, ha, hb, _, χ, rfl⟩ := hg
    by_cases hK : χ ∈ characterAnnihilator r f.base.1.subgroup ∧
        χ ∈ characterAnnihilator r (f.chain d_a ha).1.1.subgroup ∧
        χ ∉ characterAnnihilator r (f.chain d_b hb).1.1.subgroup
    · rw [flagEulerElem_eval_of_cond S ha hb χ f hK]
      exact borelEulerClass_ne_zero f.base.1 hK.1
        (isEssentialCharacter_ne_zero ((isEssentialCharacter_def _ _).mpr hK.2.2))
    · rw [flagEulerElem_eval_of_not_cond S ha hb χ f hK]; exact one_ne_zero
  | one => exact one_ne_zero
  | mul _ _ _ _ ha hb => exact mul_ne_zero ha hb

/-- Every element of `flagEulerSubmonoid r S` is a non-zero-divisor in `FlagBorelRing r S`. -/
theorem flagEulerSubmonoid_le_nonZeroDivisors (r : ℕ) (S : NonemptyDimFlag r) :
    flagEulerSubmonoid r S ≤ nonZeroDivisors (FlagBorelRing r S) :=
  fun s hs ↦ mem_nonZeroDivisors_iff.mpr ⟨fun _ hsg ↦ by
    ext f; have := (rationalBorelRing_quotientTorus_polyRing f.base.1).2.1
    have h0 := congrArg (flagBorelEval f) hsg
    rw [map_mul, map_zero, flagBorelEval_apply, flagBorelEval_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_left (flagEulerSubmonoid_eval_ne_zero S hs f), fun _ hgs ↦ by
    ext f; have := (rationalBorelRing_quotientTorus_polyRing f.base.1).2.1
    have h0 := congrArg (flagBorelEval f) hgs
    rw [map_mul, map_zero, flagBorelEval_apply, flagBorelEval_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_right (flagEulerSubmonoid_eval_ne_zero S hs f)⟩

@[simp] theorem flagEulerSubmonoid_single_eq_bot (r : ℕ) (d : Fin (r + 1)) :
    flagEulerSubmonoid r (dimFlagSingle d) = ⊥ :=
  eq_bot_iff.mpr (Submonoid.closure_le.mpr fun _ ⟨d_a, d_b, ha, hb, _, χ, hg⟩ ↦ by
    subst hg; change flagEulerElem (dimFlagSingle d) ha hb χ = 1
    have hda : d_a = d := by rw [dimFlagSingle_val, Finset.mem_singleton] at ha; exact ha
    have hdb : d_b = d := by rw [dimFlagSingle_val, Finset.mem_singleton] at hb; exact hb
    subst hda; subst hdb; ext f
    exact flagEulerElem_eval_of_not_cond _ ha hb χ f fun hK ↦ hK.2.2 hK.2.1)

/-- Flag Borel inflation preserves flag representation Euler classes identically. -/
theorem flagBorelInflation_flagEulerElem {S₁ S₂ : NonemptyDimFlag r} (hsub : S₁.1 ⊆ S₂.1)
    {d_a d_b : Fin (r + 1)} (ha : d_a ∈ S₁.1) (hb : d_b ∈ S₁.1) (χ : CharacterLattice r) :
    flagBorelInflation hsub (flagEulerElem S₁ ha hb χ) =
      flagEulerElem S₂ (hsub ha) (hsub hb) χ := by
  ext f; rw [← flagBorelEval_apply, flagBorelInflation_eval, flagBorelEval_apply]
  have hmin_le : (f.chain (S₁.1.min' S₁.2) (hsub (S₁.1.min'_mem S₁.2))).1.1 ≤
      (f.chain d_a (hsub ha)).1.1 := f.chain_mono _ _ (S₁.1.min'_le d_a ha)
  have hiff : (χ ∈ characterAnnihilator r (projFlag hsub f).base.1.subgroup ∧
      χ ∈ characterAnnihilator r ((projFlag hsub f).chain d_a ha).1.1.subgroup ∧
      χ ∉ characterAnnihilator r ((projFlag hsub f).chain d_b hb).1.1.subgroup) ↔
      (χ ∈ characterAnnihilator r f.base.1.subgroup ∧
      χ ∈ characterAnnihilator r (f.chain d_a (hsub ha)).1.1.subgroup ∧
      χ ∉ characterAnnihilator r (f.chain d_b (hsub hb)).1.1.subgroup) := by
    rw [projFlag_base_val, projFlag_chain, projFlag_chain,
      ClosedTorusSubgroup.characterAnnihilator_sup]
    exact ⟨fun ⟨⟨h1, _⟩, h2, h3⟩ ↦ ⟨h1, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, characterAnnihilator_anti hmin_le h2⟩, h2, h3⟩⟩
  by_cases hK : χ ∈ characterAnnihilator r f.base.1.subgroup ∧
      χ ∈ characterAnnihilator r (f.chain d_a (hsub ha)).1.1.subgroup ∧
      χ ∉ characterAnnihilator r (f.chain d_b (hsub hb)).1.1.subgroup
  · rw [flagEulerElem_eval_of_cond S₁ ha hb χ (projFlag hsub f) (hiff.mpr hK),
      borelInflation_eulerClass, flagEulerElem_eval_of_cond S₂ (hsub ha) (hsub hb) χ f hK]
  · rw [flagEulerElem_eval_of_not_cond S₁ ha hb χ (projFlag hsub f) (mt hiff.mp hK), map_one,
      flagEulerElem_eval_of_not_cond S₂ (hsub ha) (hsub hb) χ f hK]

theorem flagBorelInflation_maps_flagEulerSubmonoid {S₁ S₂ : NonemptyDimFlag r}
    (hsub : S₁.1 ⊆ S₂.1) {s : FlagBorelRing r S₁} (hs : s ∈ flagEulerSubmonoid r S₁) :
    flagBorelInflation hsub s ∈ flagEulerSubmonoid r S₂ := by
  induction hs using Submonoid.closure_induction with
  | mem _ hg =>
    obtain ⟨d_a, d_b, ha, hb, hle, χ, rfl⟩ := hg
    rw [flagBorelInflation_flagEulerElem]
    exact flagEulerElem_mem_flagEulerSubmonoid S₂ (hsub ha) (hsub hb) hle χ
  | one => rw [map_one]; exact one_mem _
  | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

/-- **Multiplicative splitting of flag Euler classes**: for `d_a ≤ m ≤ d_b` in `S`,
`e(S; d_a, d_b; χ) = e(S; d_a, m; χ) · e(S; m, d_b; χ)`. -/
theorem flagEulerElem_split (S : NonemptyDimFlag r) {d_a m d_b : Fin (r + 1)}
    (ha : d_a ∈ S.1) (hm : m ∈ S.1) (hb : d_b ∈ S.1) (h₁ : d_a ≤ m) (h₂ : m ≤ d_b)
    (χ : CharacterLattice r) :
    flagEulerElem S ha hb χ = flagEulerElem S ha hm χ * flagEulerElem S hm hb χ := by
  ext f; change (flagEulerElem S ha hb χ).val f =
    (flagEulerElem S ha hm χ).val f * (flagEulerElem S hm hb χ).val f
  have hle₁ := characterAnnihilator_anti (f.chain_mono ha hm h₁)
  have hle₂ := characterAnnihilator_anti (f.chain_mono hm hb h₂)
  by_cases hχm : χ ∈ characterAnnihilator r (f.chain m hm).1.1.subgroup
  · rw [flagEulerElem_eval_of_not_cond S ha hm χ f (fun h ↦ h.2.2 hχm), one_mul]
    by_cases hcond : χ ∈ characterAnnihilator r f.base.1.subgroup ∧
        χ ∉ characterAnnihilator r (f.chain d_b hb).1.1.subgroup
    · rw [flagEulerElem_eval_of_cond S ha hb χ f ⟨hcond.1, hle₁ hχm, hcond.2⟩,
        flagEulerElem_eval_of_cond S hm hb χ f ⟨hcond.1, hχm, hcond.2⟩]
    · rw [flagEulerElem_eval_of_not_cond S ha hb χ f (fun h ↦ hcond ⟨h.1, h.2.2⟩),
        flagEulerElem_eval_of_not_cond S hm hb χ f (fun h ↦ hcond ⟨h.1, h.2.2⟩)]
  · rw [flagEulerElem_eval_of_not_cond S hm hb χ f (fun h ↦ hχm h.2.1), mul_one]
    have hnb : χ ∉ characterAnnihilator r (f.chain d_b hb).1.1.subgroup := fun h ↦ hχm (hle₂ h)
    by_cases hcond : χ ∈ characterAnnihilator r f.base.1.subgroup ∧
        χ ∈ characterAnnihilator r (f.chain d_a ha).1.1.subgroup
    · rw [flagEulerElem_eval_of_cond S ha hb χ f ⟨hcond.1, hcond.2, hnb⟩,
        flagEulerElem_eval_of_cond S ha hm χ f ⟨hcond.1, hcond.2, hχm⟩]
    · rw [flagEulerElem_eval_of_not_cond S ha hb χ f (fun h ↦ hcond ⟨h.1, h.2.1⟩),
        flagEulerElem_eval_of_not_cond S ha hm χ f (fun h ↦ hcond ⟨h.1, h.2.1⟩)]

/-- The Greenlees–Shipley flag-localized rational Tate ring `FlagTateRing r S`. -/
abbrev FlagTateRing (r : ℕ) (S : NonemptyDimFlag r) : Type := Localization (flagEulerSubmonoid r S)

theorem flagTate_algebraMap_injective (r : ℕ) (S : NonemptyDimFlag r) :
    Function.Injective (algebraMap (FlagBorelRing r S) (FlagTateRing r S)) :=
  IsLocalization.injective (FlagTateRing r S) (flagEulerSubmonoid_le_nonZeroDivisors r S)

private noncomputable def borelToTateAlgHom (r : ℕ) (S : NonemptyDimFlag r) :
    FlagBorelRing r S →ₐ[ℚ] FlagTateRing r S where
  toRingHom := algebraMap (FlagBorelRing r S) (FlagTateRing r S)
  commutes' q := (IsScalarTower.algebraMap_apply ℚ (FlagBorelRing r S) (FlagTateRing r S) q).symm

/-- Functorial `ℚ`-algebra homomorphism `FlagTateRing r S₁ →ₐ[ℚ] FlagTateRing r S₂`. -/
noncomputable def flagTateMap {S₁ S₂ : NonemptyDimFlag r} (hsub : S₁.1 ⊆ S₂.1) :
    FlagTateRing r S₁ →ₐ[ℚ] FlagTateRing r S₂ :=
  IsLocalization.liftAlgHom (M := flagEulerSubmonoid r S₁)
    (f := (borelToTateAlgHom r S₂).comp (flagBorelInflation hsub))
    fun y ↦ IsLocalization.map_units (FlagTateRing r S₂)
      ⟨flagBorelInflation hsub y.1, flagBorelInflation_maps_flagEulerSubmonoid hsub y.2⟩

theorem flagTateMap_algebraMap {S₁ S₂ : NonemptyDimFlag r} (hsub : S₁.1 ⊆ S₂.1)
    (g : FlagBorelRing r S₁) :
    flagTateMap hsub (algebraMap (FlagBorelRing r S₁) (FlagTateRing r S₁) g) =
      algebraMap (FlagBorelRing r S₂) (FlagTateRing r S₂) (flagBorelInflation hsub g) :=
  IsLocalization.lift_eq _ g

@[simp] theorem flagTateMap_refl (S : NonemptyDimFlag r) :
    flagTateMap (Finset.Subset.refl S.1) = AlgHom.id ℚ (FlagTateRing r S) := by
  refine IsLocalization.algHom_ext (flagEulerSubmonoid r S) (AlgHom.ext fun g ↦ ?_)
  change flagTateMap (Finset.Subset.refl S.1)
      (algebraMap (FlagBorelRing r S) (FlagTateRing r S) g) =
    algebraMap (FlagBorelRing r S) (FlagTateRing r S) g
  rw [flagTateMap_algebraMap, flagBorelInflation_refl, AlgHom.id_apply]

theorem flagTateMap_comp {S₁ S₂ S₃ : NonemptyDimFlag r}
    (h₁₂ : S₁.1 ⊆ S₂.1) (h₂₃ : S₂.1 ⊆ S₃.1) :
    (flagTateMap h₂₃).comp (flagTateMap h₁₂) = flagTateMap (h₁₂.trans h₂₃) := by
  refine IsLocalization.algHom_ext (flagEulerSubmonoid r S₁) (AlgHom.ext fun g ↦ ?_)
  change flagTateMap h₂₃ (flagTateMap h₁₂
      (algebraMap (FlagBorelRing r S₁) (FlagTateRing r S₁) g)) =
    flagTateMap (h₁₂.trans h₂₃) (algebraMap (FlagBorelRing r S₁) (FlagTateRing r S₁) g)
  rw [flagTateMap_algebraMap, flagTateMap_algebraMap, flagTateMap_algebraMap,
    ← AlgHom.comp_apply, flagBorelInflation_comp]

/-- Canonical `ℚ`-algebra homomorphism `DimBorelProduct r d →ₐ[ℚ] FlagTateRing r S` for `d ∈ S`. -/
noncomputable def dimToFlagTate {d : Fin (r + 1)} {S : NonemptyDimFlag r} (hd : d ∈ S.1) :
    DimBorelProduct r d →ₐ[ℚ] FlagTateRing r S :=
  (borelToTateAlgHom r S).comp (dimToFlagBorel hd)

@[simp] theorem dimToFlagTate_apply {d : Fin (r + 1)} {S : NonemptyDimFlag r} (hd : d ∈ S.1)
    (a : DimBorelProduct r d) :
    dimToFlagTate hd a =
      algebraMap (FlagBorelRing r S) (FlagTateRing r S) (dimToFlagBorel hd a) := by
  rfl

theorem dimToFlagTate_comp {d : Fin (r + 1)} {S₁ S₂ : NonemptyDimFlag r}
    (hd : d ∈ S₁.1) (hsub : S₁.1 ⊆ S₂.1) :
    (flagTateMap hsub).comp (dimToFlagTate hd) = dimToFlagTate (hsub hd) := by
  ext a; change flagTateMap hsub (algebraMap (FlagBorelRing r S₁) (FlagTateRing r S₁)
    (dimToFlagBorel hd a)) = _
  rw [flagTateMap_algebraMap, ← AlgHom.comp_apply, dimToFlagBorel_comp]; rfl

/-- **Flatness of flag-localized Tate rings**: `FlagTateRing r S` is flat over
`DimBorelProduct r d` via `dimToFlagBorel hd` / `dimToFlagTate hd` for every `d ∈ S`. -/
theorem flagTate_flat {d : Fin (r + 1)} {S : NonemptyDimFlag r} (hd : d ∈ S.1) :
    let _ : Algebra (DimBorelProduct r d) (FlagBorelRing r S) := (dimToFlagBorel hd).toAlgebra
    Module.Flat (DimBorelProduct r d) (FlagTateRing r S) := by
  let _ : Algebra (DimBorelProduct r d) (FlagBorelRing r S) := (dimToFlagBorel hd).toAlgebra
  have : Module.Flat (DimBorelProduct r d) (FlagBorelRing r S) := dimToFlagBorel_flat hd
  exact Localization.flat (FlagBorelRing r S) (flagEulerSubmonoid r S)

/-- Canonical identification `FlagTateRing r {d} ≃ₐ[ℚ] DimBorelProduct r d` for a singleton flag. -/
noncomputable def flagTateSingleEquiv (r : ℕ) (d : Fin (r + 1)) :
    FlagTateRing r (dimFlagSingle d) ≃ₐ[ℚ] DimBorelProduct r d :=
  let hd : d ∈ (dimFlagSingle d).1 := by rw [dimFlagSingle_val]; exact Finset.mem_singleton_self d
  let fwd : FlagTateRing r (dimFlagSingle d) →ₐ[ℚ] DimBorelProduct r d :=
    IsLocalization.liftAlgHom (M := flagEulerSubmonoid r (dimFlagSingle d))
      (f := (flagBorelSingleEquiv r d).toAlgHom) fun y ↦ by
        have hy : y.1 = 1 := Submonoid.mem_bot.mp (flagEulerSubmonoid_single_eq_bot r d ▸ y.2)
        rw [hy, map_one]; exact isUnit_one
  AlgEquiv.ofAlgHom fwd (dimToFlagTate hd)
    (AlgHom.ext fun a ↦ by
      change fwd (dimToFlagTate hd a) = a
      rw [dimToFlagTate_apply]; dsimp only [fwd]
      rw [dimToFlagBorel_single, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
      exact (flagBorelSingleEquiv r d).apply_symm_apply a)
    (IsLocalization.algHom_ext (flagEulerSubmonoid r (dimFlagSingle d)) (AlgHom.ext fun g ↦ by
      change dimToFlagTate hd (fwd (algebraMap (FlagBorelRing r (dimFlagSingle d))
        (FlagTateRing r (dimFlagSingle d)) g)) =
        algebraMap (FlagBorelRing r (dimFlagSingle d)) (FlagTateRing r (dimFlagSingle d)) g
      dsimp only [fwd]; rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq,
        dimToFlagTate_apply, dimToFlagBorel_single]; simp))

@[simp] theorem flagTateSingleEquiv_symm_apply (r : ℕ) (d : Fin (r + 1))
    (a : DimBorelProduct r d) :
    (flagTateSingleEquiv r d).symm a =
      dimToFlagTate (by rw [dimFlagSingle_val]; exact Finset.mem_singleton_self d) a := by
  rfl

/-! ### 2. Flag Cocycle and Component-Slice Isomorphism -/

private noncomputable def localizationCocycleHom
    {R B₁ B₂ B₃ : Type*} [CommRing R] [CommRing B₁] [CommRing B₂] [CommRing B₃]
    [Algebra ℚ R] [Algebra ℚ B₁] [Algebra ℚ B₂] [Algebra ℚ B₃]
    (M₁ : Submonoid B₁) (M₂ : Submonoid B₂) (M₃ : Submonoid B₃)
    (i₁ : R →ₐ[ℚ] B₁) (i₂ : R →ₐ[ℚ] B₂) (i₃ : R →ₐ[ℚ] B₃)
    (f₁ : B₁ →ₐ[ℚ] B₃) (f₂ : B₂ →ₐ[ℚ] B₃)
    (h₁ : f₁.comp i₁ = i₃) (h₂ : f₂.comp i₂ = i₃)
    (hM₁ : ∀ s ∈ M₁, f₁ s ∈ M₃) (hM₂ : ∀ s ∈ M₂, f₂ s ∈ M₃) :
    let _ : Algebra R B₁ := i₁.toAlgebra
    let _ : Algebra R B₂ := i₂.toAlgebra
    let _ : IsScalarTower ℚ R (Localization M₁) := IsScalarTower.of_algebraMap_eq fun q ↦ by
      change algebraMap ℚ (Localization M₁) q =
        algebraMap B₁ (Localization M₁) (i₁ (algebraMap ℚ R q))
      rw [i₁.commutes, IsScalarTower.algebraMap_apply ℚ B₁ (Localization M₁)]
    (Localization M₁ ⊗[R] Localization M₂) →ₐ[ℚ] Localization M₃ :=
  let _ : Algebra R B₁ := i₁.toAlgebra
  let _ : Algebra R B₂ := i₂.toAlgebra
  let _ : Algebra R B₃ := i₃.toAlgebra
  let _ : IsScalarTower ℚ R (Localization M₁) := IsScalarTower.of_algebraMap_eq fun q ↦ by
    change algebraMap ℚ (Localization M₁) q =
      algebraMap B₁ (Localization M₁) (i₁ (algebraMap ℚ R q))
    rw [i₁.commutes, IsScalarTower.algebraMap_apply ℚ B₁ (Localization M₁)]
  let _ : IsScalarTower ℚ R (Localization M₃) := IsScalarTower.of_algebraMap_eq fun q ↦ by
    change algebraMap ℚ (Localization M₃) q =
      algebraMap B₃ (Localization M₃) (i₃ (algebraMap ℚ R q))
    rw [i₃.commutes, IsScalarTower.algebraMap_apply ℚ B₃ (Localization M₃)]
  let g₁ : Localization M₁ →ₐ[R] Localization M₃ := IsLocalization.liftAlgHom (M := M₁)
    (f := { toRingHom := ((IsScalarTower.toAlgHom ℚ B₃ (Localization M₃)).comp f₁).toRingHom
            commutes' := fun a ↦ by
              change algebraMap B₃ (Localization M₃) (f₁ (i₁ a)) =
                algebraMap B₃ (Localization M₃) (i₃ a)
              rw [← AlgHom.comp_apply, h₁] })
    fun y ↦ IsLocalization.map_units (Localization M₃) ⟨f₁ y.1, hM₁ y.1 y.2⟩
  let g₂ : Localization M₂ →ₐ[R] Localization M₃ := IsLocalization.liftAlgHom (M := M₂)
    (f := { toRingHom := ((IsScalarTower.toAlgHom ℚ B₃ (Localization M₃)).comp f₂).toRingHom
            commutes' := fun a ↦ by
              change algebraMap B₃ (Localization M₃) (f₂ (i₂ a)) =
                algebraMap B₃ (Localization M₃) (i₃ a)
              rw [← AlgHom.comp_apply, h₂] })
    fun y ↦ IsLocalization.map_units (Localization M₃) ⟨f₂ y.1, hM₂ y.1 y.2⟩
  (Algebra.TensorProduct.lift g₁ g₂ fun _ _ ↦ Commute.all _ _).restrictScalars ℚ

private noncomputable def sliceCocycleQuot
    {O₂ O₃ B₁₂ B₂₃ B₁₂₃ : Type*}
    [CommRing O₂] [CommRing O₃] [CommRing B₁₂] [CommRing B₂₃] [CommRing B₁₂₃]
    [Algebra O₂ B₁₂] [Algebra O₂ B₂₃] [Algebra O₃ B₂₃] [Algebra O₂ B₁₂₃] [Algebra O₃ B₁₂₃]
    (M₁₂ : Submonoid B₁₂) (M₂₃ : Submonoid B₂₃) (M₁₂₃ : Submonoid B₁₂₃)
    (infl₁₂ : B₁₂ →+* B₁₂₃) (infl₂₃ : B₂₃ →+* B₁₂₃)
    (f₁₂ : Localization M₁₂ →+* Localization M₁₂₃)
    (f₂₃ : Localization M₂₃ →+* Localization M₁₂₃)
    (hf₁₂_alg : ∀ a, f₁₂ (algebraMap B₁₂ _ a) = algebraMap B₁₂₃ _ (infl₁₂ a))
    (hf₂₃_alg : ∀ b, f₂₃ (algebraMap B₂₃ _ b) = algebraMap B₁₂₃ _ (infl₂₃ b))
    (h323 : ∀ z : O₃, infl₂₃ (algebraMap O₃ B₂₃ z) = algebraMap O₃ B₁₂₃ z)
    (hMfac : ∀ s ∈ M₁₂₃, ∃ s₁ ∈ M₁₂, ∃ s₂ ∈ M₂₃, s = infl₁₂ s₁ * infl₂₃ s₂)
    (eK : O₃) (heK_idem : eK * eK = eK) (ρ_A : B₂₃ → O₂) (ρ_C : B₁₂₃ → B₁₂)
    (hA_slice : ∀ b, algebraMap O₂ B₂₃ (ρ_A b) * algebraMap O₃ B₂₃ eK =
      b * algebraMap O₃ B₂₃ eK)
    (hC_1 : ρ_C 1 = algebraMap O₂ B₁₂ (ρ_A 1)) (hC_0 : ρ_C 0 = 0)
    (hC_add : ∀ c₁ c₂, ρ_C (c₁ + c₂) = ρ_C c₁ + ρ_C c₂)
    (hC_mul : ∀ c₁ c₂, ρ_C (c₁ * c₂) = ρ_C c₁ * ρ_C c₂)
    (hC_infl₁₂ : ∀ a, ρ_C (infl₁₂ a) = ρ_C 1 * a)
    (hC_infl₂₃ : ∀ b, ρ_C (infl₂₃ b) = algebraMap O₂ B₁₂ (ρ_A b))
    (hC_slice : ∀ c, infl₁₂ (ρ_C c) * algebraMap O₃ B₁₂₃ eK = c * algebraMap O₃ B₁₂₃ eK)
    (hf212 : ∀ y : O₂, f₁₂ (algebraMap O₂ (Localization M₁₂) y) =
      algebraMap O₂ (Localization M₁₂₃) y)
    (hf223 : ∀ y : O₂, f₂₃ (algebraMap O₂ (Localization M₂₃) y) =
      algebraMap O₂ (Localization M₁₂₃) y) :
    let eT : Localization M₁₂ ⊗[O₂] Localization M₂₃ :=
      (1 : Localization M₁₂) ⊗ₜ[O₂] algebraMap O₃ (Localization M₂₃) eK
    let IA : Ideal (Localization M₁₂ ⊗[O₂] Localization M₂₃) := Ideal.span {1 - eT}
    let IC : Ideal (Localization M₁₂₃) :=
      Ideal.span {1 - algebraMap O₃ (Localization M₁₂₃) eK}
    { ψ : Localization M₁₂₃ →+* ((Localization M₁₂ ⊗[O₂] Localization M₂₃) ⧸ IA) //
      (∀ a, ψ (f₁₂ a) = Ideal.Quotient.mk IA (a ⊗ₜ[O₂] 1)) ∧
      (∀ b, ψ (f₂₃ b) = Ideal.Quotient.mk IA (1 ⊗ₜ[O₂] b)) ∧
      (∀ t u, Ideal.Quotient.mk IA u = ψ t →
        Algebra.TensorProduct.lift { toRingHom := f₁₂, commutes' := hf212 }
          { toRingHom := f₂₃, commutes' := hf223 } (fun _ _ ↦ Commute.all _ _) u - t ∈ IC) } := by
  let T₁₂ := Localization M₁₂; let T₂₃ := Localization M₂₃; let T₁₂₃ := Localization M₁₂₃
  let eK_A := algebraMap O₃ B₂₃ eK; let eK_C := algebraMap O₃ B₁₂₃ eK
  have heK_A_idem : eK_A * eK_A = eK_A := by rw [← map_mul, heK_idem]
  have heK_C_eq : infl₂₃ eK_A = eK_C := h323 eK
  let eT : T₁₂ ⊗[O₂] T₂₃ := (1 : T₁₂) ⊗ₜ[O₂] algebraMap O₃ T₂₃ eK
  let IA : Ideal (T₁₂ ⊗[O₂] T₂₃) := Ideal.span {1 - eT}
  let IC : Ideal T₁₂₃ := Ideal.span {1 - algebraMap O₃ T₁₂₃ eK}
  let Q := (T₁₂ ⊗[O₂] T₂₃) ⧸ IA
  have hmk_eT : Ideal.Quotient.mk IA eT = 1 := by
    have h0 : Ideal.Quotient.mk IA (1 - eT) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub, map_one, sub_eq_zero] at h0; exact h0.symm
  have hmk_eC : Ideal.Quotient.mk IC (algebraMap O₃ T₁₂₃ eK) = 1 := by
    have h0 : Ideal.Quotient.mk IC (1 - algebraMap O₃ T₁₂₃ eK) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub, map_one, sub_eq_zero] at h0; exact h0.symm
  have htmul_rho : ∀ b : B₂₃, algebraMap B₁₂ T₁₂ (algebraMap O₂ B₁₂ (ρ_A b)) ⊗ₜ[O₂]
      algebraMap B₂₃ T₂₃ eK_A = ((1 : T₁₂) ⊗ₜ[O₂] algebraMap B₂₃ T₂₃ b) * eT := fun b ↦ by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have h1 : algebraMap B₁₂ T₁₂ (algebraMap O₂ B₁₂ (ρ_A b)) = ρ_A b • (1 : T₁₂) := by
      rw [← IsScalarTower.algebraMap_apply O₂ B₁₂ T₁₂, Algebra.smul_def, mul_one]
    rw [h1, TensorProduct.smul_tmul]; congr 1
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply O₂ B₂₃ T₂₃, ← map_mul, hA_slice b,
      map_mul, ← IsScalarTower.algebraMap_apply O₃ B₂₃ T₂₃]
  let ψ₀ : B₁₂₃ →+* Q :=
    { toFun := fun c ↦
        Ideal.Quotient.mk IA (algebraMap B₁₂ T₁₂ (ρ_C c) ⊗ₜ[O₂] algebraMap B₂₃ T₂₃ eK_A)
      map_one' := by rw [hC_1, htmul_rho 1, map_one, map_mul, hmk_eT, mul_one]; rfl
      map_mul' := fun c₁ c₂ ↦ by
        rw [← map_mul, hC_mul, map_mul (algebraMap B₁₂ T₁₂), Algebra.TensorProduct.tmul_mul_tmul,
          ← map_mul (algebraMap B₂₃ T₂₃), heK_A_idem]
      map_zero' := by rw [hC_0, map_zero, TensorProduct.zero_tmul, map_zero]
      map_add' := fun c₁ c₂ ↦ by rw [← map_add, hC_add, map_add, TensorProduct.add_tmul] }
  have hψ₀_12 : ∀ a : B₁₂, ψ₀ (infl₁₂ a) = Ideal.Quotient.mk IA (algebraMap B₁₂ T₁₂ a ⊗ₜ[O₂] 1) :=
      fun a ↦ by
    change Ideal.Quotient.mk IA
      (algebraMap B₁₂ T₁₂ (ρ_C (infl₁₂ a)) ⊗ₜ[O₂] algebraMap B₂₃ T₂₃ eK_A) = _
    rw [hC_infl₁₂, hC_1, map_mul]
    have hEq : (algebraMap B₁₂ T₁₂ (algebraMap O₂ B₁₂ (ρ_A 1)) * algebraMap B₁₂ T₁₂ a) ⊗ₜ[O₂]
        algebraMap B₂₃ T₂₃ eK_A = (algebraMap B₁₂ T₁₂ a ⊗ₜ[O₂] (1 : T₂₃)) * eT := by
      have h1 : algebraMap B₁₂ T₁₂ (algebraMap O₂ B₁₂ (ρ_A 1)) * algebraMap B₁₂ T₁₂ a =
          ρ_A 1 • algebraMap B₁₂ T₁₂ a := by
        rw [← IsScalarTower.algebraMap_apply O₂ B₁₂ T₁₂, Algebra.smul_def]
      rw [h1, TensorProduct.smul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      congr 1
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply O₂ B₂₃ T₂₃, ← map_mul, hA_slice 1,
        one_mul, ← IsScalarTower.algebraMap_apply O₃ B₂₃ T₂₃]
    rw [hEq, map_mul, hmk_eT, mul_one]
  have hψ₀_23 : ∀ b : B₂₃, ψ₀ (infl₂₃ b) = Ideal.Quotient.mk IA (1 ⊗ₜ[O₂] algebraMap B₂₃ T₂₃ b) :=
      fun b ↦ by
    change Ideal.Quotient.mk IA
      (algebraMap B₁₂ T₁₂ (ρ_C (infl₂₃ b)) ⊗ₜ[O₂] algebraMap B₂₃ T₂₃ eK_A) = _
    rw [hC_infl₂₃, htmul_rho b, map_mul, hmk_eT, mul_one]
  let incL : T₁₂ →+* Q := (Ideal.Quotient.mk IA).comp Algebra.TensorProduct.includeLeftRingHom
  let incR : T₂₃ →+* Q := (Ideal.Quotient.mk IA).comp
    (Algebra.TensorProduct.includeRight (R := O₂) (A := T₁₂) (B := T₂₃)).toRingHom
  let ψ : T₁₂₃ →+* Q := IsLocalization.lift (M := M₁₂₃) (g := ψ₀) fun y ↦ by
    obtain ⟨s₁, hs₁, s₂, hs₂, hEq⟩ := hMfac y.1 y.2
    rw [hEq, map_mul, hψ₀_12, hψ₀_23]
    exact ((IsLocalization.map_units T₁₂ ⟨s₁, hs₁⟩).map incL).mul
      ((IsLocalization.map_units T₂₃ ⟨s₂, hs₂⟩).map incR)
  have hψ_alg : ∀ c, ψ (algebraMap B₁₂₃ T₁₂₃ c) = ψ₀ c := fun c ↦ IsLocalization.lift_eq _ c
  let φ : (T₁₂ ⊗[O₂] T₂₃) →ₐ[O₂] T₁₂₃ := Algebra.TensorProduct.lift
    { toRingHom := f₁₂, commutes' := hf212 } { toRingHom := f₂₃, commutes' := hf223 }
    (fun _ _ ↦ Commute.all _ _)
  have hφ_ker : ∀ z ∈ IA, Ideal.Quotient.mk IC (φ z) = 0 := fun z hz ↦ by
    rw [Ideal.mem_span_singleton] at hz; obtain ⟨u, rfl⟩ := hz
    rw [map_mul, map_sub, map_one, map_mul, map_sub, map_one]
    have hφe : φ eT = algebraMap O₃ T₁₂₃ eK := by
      change f₁₂ 1 * f₂₃ (algebraMap O₃ T₂₃ eK) = _
      rw [map_one, one_mul, IsScalarTower.algebraMap_apply O₃ B₂₃ T₂₃, hf₂₃_alg, heK_C_eq,
        ← IsScalarTower.algebraMap_apply O₃ B₁₂₃ T₁₂₃]
    rw [hφe, hmk_eC, sub_self, zero_mul]
  let φBar : Q →+* (T₁₂₃ ⧸ IC) :=
    Ideal.Quotient.lift IA ((Ideal.Quotient.mk IC).comp φ.toRingHom) hφ_ker
  have hφBar_ψ : φBar.comp ψ = Ideal.Quotient.mk IC :=
    IsLocalization.ringHom_ext M₁₂₃ (RingHom.ext fun c ↦ by
      change φBar (ψ (algebraMap B₁₂₃ T₁₂₃ c)) = Ideal.Quotient.mk IC (algebraMap B₁₂₃ T₁₂₃ c)
      rw [hψ_alg]
      change Ideal.Quotient.mk IC (f₁₂ (algebraMap B₁₂ T₁₂ (ρ_C c)) *
        f₂₃ (algebraMap B₂₃ T₂₃ eK_A)) = _
      rw [hf₁₂_alg, hf₂₃_alg, heK_C_eq, ← map_mul, hC_slice c, map_mul, map_mul,
        ← IsScalarTower.algebraMap_apply O₃ B₁₂₃ T₁₂₃, hmk_eC, mul_one])
  refine ⟨ψ, ?_, ?_, fun t u hu ↦ Ideal.Quotient.eq.mp (by
      have h1 := RingHom.congr_fun hφBar_ψ t; change φBar (ψ t) = Ideal.Quotient.mk IC t at h1
      rwa [← hu] at h1)⟩
  · have hEq : ψ.comp f₁₂ = incL :=
      IsLocalization.ringHom_ext M₁₂ (RingHom.ext fun x ↦ by
        change ψ (f₁₂ (algebraMap B₁₂ T₁₂ x)) = incL (algebraMap B₁₂ T₁₂ x)
        rw [hf₁₂_alg, hψ_alg, hψ₀_12]; rfl)
    exact fun a ↦ RingHom.congr_fun hEq a
  · have hEq : ψ.comp f₂₃ = incR :=
      IsLocalization.ringHom_ext M₂₃ (RingHom.ext fun x ↦ by
        change ψ (f₂₃ (algebraMap B₂₃ T₂₃ x)) = incR (algebraMap B₂₃ T₂₃ x)
        rw [hf₂₃_alg, hψ_alg, hψ₀_23]; rfl)
    exact fun b ↦ RingHom.congr_fun hEq b

@[instance_reducible]
private noncomputable def tensorRightO3Module
    {O₂ O₃ T₁₂ T₂₃ W : Type*} [CommRing O₂] [CommRing O₃] [CommRing T₁₂] [CommRing T₂₃]
    [Algebra O₂ T₁₂] [Algebra O₂ T₂₃] [Algebra O₃ T₂₃] [SMulCommClass O₂ O₃ T₂₃]
    [AddCommGroup W] [Module O₃ W] : Module O₃ (T₁₂ ⊗[O₂] (T₂₃ ⊗[O₃] W)) :=
  have _ : SMulCommClass O₂ O₃ (T₂₃ ⊗[O₃] W) := ⟨fun y z u ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul b w => change (y • (z • b)) ⊗ₜ[O₃] w = (z • (y • b)) ⊗ₜ[O₃] w; rw [smul_comm]
    | add _ _ ih₁ ih₂ => simp only [smul_add, ih₁, ih₂]⟩
  let smulR (z : O₃) : (T₂₃ ⊗[O₃] W) →ₗ[O₂] (T₂₃ ⊗[O₃] W) :=
    { toFun := fun u ↦ z • u, map_add' := smul_add z
      map_smul' := fun y u ↦ (smul_comm y z u).symm }
  Module.compHom _
    { toFun := fun z ↦ (LinearMap.lTensor T₁₂ (smulR z)).restrictScalars ℤ
      map_one' := LinearMap.ext fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul a u => change a ⊗ₜ[O₂] ((1 : O₃) • u) = a ⊗ₜ[O₂] u; rw [one_smul]
        | add _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂]; rfl
      map_mul' := fun z₁ z₂ ↦ LinearMap.ext fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul a u => change a ⊗ₜ[O₂] ((z₁ * z₂) • u) = a ⊗ₜ[O₂] (z₁ • (z₂ • u)); rw [mul_smul]
        | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
      map_zero' := LinearMap.ext fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul a u => change a ⊗ₜ[O₂] ((0 : O₃) • u) = 0; rw [zero_smul, TensorProduct.tmul_zero]
        | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, LinearMap.zero_apply, add_zero]
      map_add' := fun z₁ z₂ ↦ LinearMap.ext fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul a u =>
          change a ⊗ₜ[O₂] ((z₁ + z₂) • u) = a ⊗ₜ[O₂] (z₁ • u) + a ⊗ₜ[O₂] (z₂ • u)
          rw [add_smul, TensorProduct.tmul_add]
        | add x y ih₁ ih₂ =>
          rw [map_add, ih₁, ih₂]
          change ((LinearMap.lTensor T₁₂ (smulR z₁)) x + (LinearMap.lTensor T₁₂ (smulR z₂)) x) +
            ((LinearMap.lTensor T₁₂ (smulR z₁)) y + (LinearMap.lTensor T₁₂ (smulR z₂)) y) =
            (LinearMap.lTensor T₁₂ (smulR z₁)) (x + y) + (LinearMap.lTensor T₁₂ (smulR z₂)) (x + y)
          rw [map_add, map_add]; abel }

private theorem tensorRightO3Module_smul_tmul
    {O₂ O₃ T₁₂ T₂₃ W : Type*} [CommRing O₂] [CommRing O₃] [CommRing T₁₂] [CommRing T₂₃]
    [Algebra O₂ T₁₂] [Algebra O₂ T₂₃] [Algebra O₃ T₂₃] [SMulCommClass O₂ O₃ T₂₃]
    [AddCommGroup W] [Module O₃ W] (z : O₃) (a : T₁₂) (u : T₂₃ ⊗[O₃] W) :
    let _ : Module O₃ (T₁₂ ⊗[O₂] (T₂₃ ⊗[O₃] W)) := tensorRightO3Module
    z • (a ⊗ₜ[O₂] u) = a ⊗ₜ[O₂] (z • u) := rfl

private noncomputable def sliceCocycleAbstractEquiv
    {O₁ O₂ O₃ T₁₂ T₂₃ T₁₂₃ W : Type*}
    [CommRing O₁] [CommRing O₂] [CommRing O₃] [CommRing T₁₂] [CommRing T₂₃] [CommRing T₁₂₃]
    [Algebra O₁ T₁₂] [Algebra O₂ T₁₂] [Algebra O₂ T₂₃] [Algebra O₃ T₂₃]
    [Algebra O₁ T₁₂₃] [Algebra O₂ T₁₂₃] [Algebra O₃ T₁₂₃]
    [SMulCommClass O₂ O₃ T₂₃]
    [AddCommGroup W] [Module O₃ W]
    (f₁₂ : T₁₂ →+* T₁₂₃) (f₂₃ : T₂₃ →+* T₁₂₃)
    (hf112 : ∀ x, f₁₂ (algebraMap O₁ T₁₂ x) = algebraMap O₁ T₁₂₃ x)
    (hf212 : ∀ y, f₁₂ (algebraMap O₂ T₁₂ y) = algebraMap O₂ T₁₂₃ y)
    (hf223 : ∀ y, f₂₃ (algebraMap O₂ T₂₃ y) = algebraMap O₂ T₁₂₃ y)
    (hf323 : ∀ z, f₂₃ (algebraMap O₃ T₂₃ z) = algebraMap O₃ T₁₂₃ z)
    (eK : O₃) (heK_w : ∀ w : W, eK • w = w)
    (ψ : T₁₂₃ →+* ((T₁₂ ⊗[O₂] T₂₃) ⧸
      Ideal.span {(1 : T₁₂ ⊗[O₂] T₂₃) - (1 : T₁₂) ⊗ₜ[O₂] algebraMap O₃ T₂₃ eK}))
    (hψ_f₁₂ : ∀ a, ψ (f₁₂ a) = Ideal.Quotient.mk _ (a ⊗ₜ[O₂] 1))
    (hψ_f₂₃ : ∀ b, ψ (f₂₃ b) = Ideal.Quotient.mk _ (1 ⊗ₜ[O₂] b))
    (hφ_diff : ∀ t u, Ideal.Quotient.mk _ u = ψ t →
      (Algebra.TensorProduct.lift (R := O₂)
        { toRingHom := f₁₂, commutes' := hf212 } { toRingHom := f₂₃, commutes' := hf223 }
        (fun _ _ ↦ Commute.all _ _)) u - t ∈ Ideal.span {1 - algebraMap O₃ T₁₂₃ eK}) :
    (T₁₂ ⊗[O₂] (T₂₃ ⊗[O₃] W)) ≃ₗ[O₁] (T₁₂₃ ⊗[O₃] W) := by
  let IA : Ideal (T₁₂ ⊗[O₂] T₂₃) :=
    Ideal.span {(1 : T₁₂ ⊗[O₂] T₂₃) - (1 : T₁₂) ⊗ₜ[O₂] algebraMap O₃ T₂₃ eK}
  let φ : (T₁₂ ⊗[O₂] T₂₃) →ₐ[O₂] T₁₂₃ := Algebra.TensorProduct.lift
    { toRingHom := f₁₂, commutes' := hf212 } { toRingHom := f₂₃, commutes' := hf223 }
    (fun _ _ ↦ Commute.all _ _)
  let fwdRaw (a : T₁₂) : (T₂₃ ⊗[O₃] W) →ₗ[O₃] (T₁₂₃ ⊗[O₃] W) := TensorProduct.lift
    { toFun := fun b ↦
        { toFun := fun w ↦ (f₁₂ a * f₂₃ b) ⊗ₜ[O₃] w
          map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
          map_smul' := fun z w ↦ by
            change (f₁₂ a * f₂₃ b) ⊗ₜ[O₃] (z • w) = z • ((f₁₂ a * f₂₃ b) ⊗ₜ[O₃] w)
            rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul'] }
      map_add' := fun _ _ ↦ by ext w; simp [map_add, mul_add, TensorProduct.add_tmul]
      map_smul' := fun z b ↦ by
        ext w; change (f₁₂ a * f₂₃ (z • b)) ⊗ₜ[O₃] w = (z • (f₁₂ a * f₂₃ b)) ⊗ₜ[O₃] w
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, hf323, mul_left_comm] }
  let fwd : (T₁₂ ⊗[O₂] (T₂₃ ⊗[O₃] W)) →ₗ[O₁] (T₁₂₃ ⊗[O₃] W) :=
    let g : T₁₂ →ₗ[O₂] ((T₂₃ ⊗[O₃] W) →ₗ[O₂] (T₁₂₃ ⊗[O₃] W)) :=
      { toFun := fun a ↦
          { toFun := fwdRaw a, map_add' := (fwdRaw a).map_add'
            map_smul' := fun y u ↦ by
              induction u using TensorProduct.inductionOn with
              | tmul b w =>
                change (f₁₂ a * f₂₃ (y • b)) ⊗ₜ[O₃] w = (y • (f₁₂ a * f₂₃ b)) ⊗ₜ[O₃] w
                rw [Algebra.smul_def, Algebra.smul_def, map_mul, hf223, mul_left_comm]
              | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂] }
        map_add' := fun _ _ ↦ by
          ext u; induction u using TensorProduct.inductionOn with
          | tmul b w => simp [fwdRaw, map_add, add_mul, TensorProduct.add_tmul]
          | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        map_smul' := fun y a ↦ by
          ext u; induction u using TensorProduct.inductionOn with
          | tmul b w =>
            change (f₁₂ (y • a) * f₂₃ b) ⊗ₜ[O₃] w = (y • (f₁₂ a * f₂₃ b)) ⊗ₜ[O₃] w
            rw [Algebra.smul_def, Algebra.smul_def, map_mul, hf212, mul_assoc]
          | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂] }
    { toFun := TensorProduct.lift g, map_add' := map_add _
      map_smul' := fun x t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul a u =>
          induction u using TensorProduct.inductionOn with
          | tmul b w =>
            change (f₁₂ (x • a) * f₂₃ b) ⊗ₜ[O₃] w = (x • (f₁₂ a * f₂₃ b)) ⊗ₜ[O₃] w
            rw [Algebra.smul_def, Algebra.smul_def, map_mul, hf112, mul_assoc]
          | add _ _ ih₁ ih₂ =>
            rw [TensorProduct.tmul_add, smul_add, map_add, map_add, smul_add, ih₁, ih₂]
        | add _ _ ih₁ ih₂ => simp [map_add, smul_add, ih₁, ih₂] }
  let evRaw (w : W) : (T₁₂ ⊗[O₂] T₂₃) →ₗ[ℤ] (T₁₂ ⊗[O₂] (T₂₃ ⊗[O₃] W)) :=
    (TensorProduct.lift (R := O₂)
      { toFun := fun a ↦
          { toFun := fun b ↦ a ⊗ₜ[O₂] (b ⊗ₜ[O₃] w)
            map_add' := fun _ _ ↦ by rw [TensorProduct.add_tmul, TensorProduct.tmul_add]
            map_smul' := fun y b ↦ by
              change a ⊗ₜ[O₂] ((y • b) ⊗ₜ[O₃] w) = y • (a ⊗ₜ[O₂] (b ⊗ₜ[O₃] w))
              rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul] }
        map_add' := fun _ _ ↦ by ext b; exact TensorProduct.add_tmul _ _ _
        map_smul' := fun y a ↦ by
          ext b; change (y • a) ⊗ₜ[O₂] (b ⊗ₜ[O₃] w) = y • (a ⊗ₜ[O₂] (b ⊗ₜ[O₃] w))
          rw [TensorProduct.smul_tmul'] }).restrictScalars ℤ
  have hevRaw_ker : ∀ w : W, IA.restrictScalars ℤ ≤ LinearMap.ker (evRaw w) := fun w z hz ↦ by
    have hmem : z ∈ IA := hz; clear hz; rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨u, rfl⟩ := hmem
    change evRaw w ((1 - (1 : T₁₂) ⊗ₜ[O₂] algebraMap O₃ T₂₃ eK) * u) = 0
    induction u using TensorProduct.inductionOn with
    | tmul a b =>
      have hmul : (1 - (1 : T₁₂) ⊗ₜ[O₂] algebraMap O₃ T₂₃ eK) * (a ⊗ₜ[O₂] b) =
          a ⊗ₜ[O₂] b - a ⊗ₜ[O₂] (algebraMap O₃ T₂₃ eK * b) := by
        rw [sub_mul, one_mul]; congr 1
        simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hmul, map_sub]
      change a ⊗ₜ[O₂] (b ⊗ₜ[O₃] w) - a ⊗ₜ[O₂] ((algebraMap O₃ T₂₃ eK * b) ⊗ₜ[O₃] w) = 0
      rw [← Algebra.smul_def, TensorProduct.smul_tmul, heK_w, sub_self]
    | add _ _ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, add_zero]
  let evW (w : W) : ((T₁₂ ⊗[O₂] T₂₃) ⧸ IA) →ₗ[ℤ] (T₁₂ ⊗[O₂] (T₂₃ ⊗[O₃] W)) :=
    Submodule.liftQ (IA.restrictScalars ℤ) (evRaw w) (hevRaw_ker w)
  have hevW_mk : ∀ (w : W) (a : T₁₂) (b : T₂₃),
      evW w (Ideal.Quotient.mk IA (a ⊗ₜ[O₂] b)) = a ⊗ₜ[O₂] (b ⊗ₜ[O₃] w) := fun _ _ _ ↦ rfl
  let _ : Module O₃ (T₁₂ ⊗[O₂] (T₂₃ ⊗[O₃] W)) := tensorRightO3Module
  let bwdBil : T₁₂₃ →ₗ[O₃] (W →ₗ[O₃] (T₁₂ ⊗[O₂] (T₂₃ ⊗[O₃] W))) :=
    { toFun := fun t ↦
        { toFun := fun w ↦ evW w (ψ t)
          map_add' := fun w₁ w₂ ↦ by
            obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (ψ t); rw [← hz]; clear hz
            induction z using TensorProduct.inductionOn with
            | tmul a b =>
              rw [hevW_mk, hevW_mk, hevW_mk, TensorProduct.tmul_add, TensorProduct.tmul_add]
            | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]; abel
          map_smul' := fun z w ↦ by
            obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (ψ t); rw [← hu]; clear hu
            induction u using TensorProduct.inductionOn with
            | tmul a b =>
              rw [hevW_mk, hevW_mk, tensorRightO3Module_smul_tmul, TensorProduct.smul_tmul']
              change a ⊗ₜ[O₂] (b ⊗ₜ[O₃] (z • w)) = a ⊗ₜ[O₂] ((z • b) ⊗ₜ[O₃] w)
              rw [TensorProduct.smul_tmul]
            | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂, smul_add] }
      map_add' := fun _ _ ↦ by ext w; simp [map_add]
      map_smul' := fun z t ↦ by
        ext w; change evW w (ψ (z • t)) = z • evW w (ψ t)
        rw [Algebra.smul_def, ← hf323 z, map_mul, hψ_f₂₃]
        obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (ψ t); rw [← hu]; clear hu
        induction u using TensorProduct.inductionOn with
        | tmul a b =>
          rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hevW_mk, hevW_mk,
            tensorRightO3Module_smul_tmul, ← Algebra.smul_def, TensorProduct.smul_tmul']
        | add _ _ ih₁ ih₂ => rw [map_add, mul_add, map_add, map_add, ih₁, ih₂, smul_add] }
  let bwd : (T₁₂₃ ⊗[O₃] W) →ₗ[O₁] (T₁₂ ⊗[O₂] (T₂₃ ⊗[O₃] W)) :=
    { toFun := TensorProduct.lift bwdBil, map_add' := map_add _
      map_smul' := fun x v ↦ by
        induction v using TensorProduct.inductionOn with
        | tmul t w =>
          rw [TensorProduct.smul_tmul', TensorProduct.lift.tmul, TensorProduct.lift.tmul]
          change evW w (ψ (x • t)) = x • evW w (ψ t)
          rw [Algebra.smul_def, ← hf112 x, map_mul, hψ_f₁₂]
          obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (ψ t); rw [← hu]; clear hu
          induction u using TensorProduct.inductionOn with
          | tmul a b =>
            rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hevW_mk, hevW_mk,
              ← Algebra.smul_def, TensorProduct.smul_tmul']
          | add _ _ ih₁ ih₂ => rw [map_add, mul_add, map_add, map_add, smul_add, ih₁, ih₂]
        | add _ _ ih₁ ih₂ => rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂] }
  have hfwd_evW : ∀ (w : W) (u : T₁₂ ⊗[O₂] T₂₃),
      fwd (evW w (Ideal.Quotient.mk IA u)) = φ u ⊗ₜ[O₃] w := fun w u ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul a b => rw [hevW_mk]; rfl
    | add _ _ ih₁ ih₂ => simp only [map_add, TensorProduct.add_tmul, ih₁, ih₂]
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun v ↦ ?_) (LinearMap.ext fun t ↦ ?_)
  · induction v using TensorProduct.inductionOn with
    | tmul t w =>
      change fwd (evW w (ψ t)) = t ⊗ₜ[O₃] w
      obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (ψ t); rw [← hu, hfwd_evW]
      have hdiff := hφ_diff t u hu
      rw [Ideal.mem_span_singleton] at hdiff; obtain ⟨v₀, hv₀⟩ := hdiff
      rw [← sub_eq_zero, ← TensorProduct.sub_tmul, hv₀, sub_mul, one_mul, TensorProduct.sub_tmul,
        ← Algebra.smul_def, TensorProduct.smul_tmul, heK_w, sub_self]
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  · induction t using TensorProduct.inductionOn with
    | tmul a u =>
      induction u using TensorProduct.inductionOn with
      | tmul b w =>
        change evW w (ψ (f₁₂ a * f₂₃ b)) = a ⊗ₜ[O₂] (b ⊗ₜ[O₃] w)
        rw [map_mul, hψ_f₁₂, hψ_f₂₃, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul, hevW_mk]
      | add _ _ ih₁ ih₂ => rw [TensorProduct.tmul_add, map_add, map_add, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]

private theorem eq_rec_dimConn_val {d₁ d₂ : Fin (r + 1)} (h : d₁ = d₂)
    (H : DimConnectedSubgroup r d₁) : ((h ▸ H : DimConnectedSubgroup r d₂).1.1) = H.1.1 := by
  subst h; rfl

private theorem flagProj_chain_eq_id {d : Fin (r + 1)} {S : NonemptyDimFlag r}
    (hd : d ∈ S.1) {f : DimFlagChain r S} {K : DimSubgroup r d}
    (hK : flagProjDimSubgroup hd f = K) : (f.chain d hd).1.1 = K.1.identityComponent := by
  have h := congrArg (fun X : DimSubgroup r d ↦ X.1.identityComponent) hK
  rw [flagProjDimSubgroup_val, ClosedTorusSubgroup.identityComponent_sup,
    (ClosedTorusSubgroup.isConnected_def _).mp (f.chain d hd).1.2,
    sup_eq_right.mpr (by rw [← f.chain_min]; exact f.chain_mono _ _ (S.1.min'_le d hd))] at h
  exact h

private def extPairOfSup {d₂ d₃ : Fin (r + 1)} (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (L : DimSubgroup r d₂) (hL : L.1 ⊔ K.1.identityComponent = K.1) :
    DimFlagChain r (dimFlagPair h₂₃) :=
  have hid_le : L.1.identityComponent ≤ K.1.identityComponent := by
    have h := congrArg ClosedTorusSubgroup.identityComponent hL
    rw [ClosedTorusSubgroup.identityComponent_sup, ClosedTorusSubgroup.identityComponent_idem] at h
    exact sup_eq_right.mp h
  let H₂ : DimConnectedSubgroup r d₂ :=
    ⟨⟨L.1.identityComponent, L.1.isConnected_identityComponent⟩,
      by rw [L.1.dim_identityComponent, L.2]⟩
  let H₃ : DimConnectedSubgroup r d₃ :=
    ⟨⟨K.1.identityComponent, K.1.isConnected_identityComponent⟩,
      by rw [K.1.dim_identityComponent, K.2]⟩
  { base := ⟨L.1, by simp only [dimFlagPair_min, L.2]⟩
    chain := fun d hd ↦
      if h2 : d = d₂ then h2 ▸ H₂
      else (show d = d₃ by simp only [dimFlagPair_val, Finset.mem_insert,
               Finset.mem_singleton] at hd; exact hd.resolve_left h2) ▸ H₃
    chain_min := by
      have hm : (dimFlagPair h₂₃).1.min' (dimFlagPair h₂₃).2 = d₂ := dimFlagPair_min h₂₃
      simp only [hm, ↓reduceDIte]; exact eq_rec_dimConn_val _ H₂
    chain_mono := fun {da db} ha hb hle ↦ by
      simp only [dimFlagPair_val, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact le_rfl
      · by_cases hEq : da = db
        · subst hEq; exact le_rfl
        · simp only [↓reduceDIte, Ne.symm hEq]; exact hid_le
      · have hEq : da = db := le_antisymm hle h₂₃; subst hEq; exact le_rfl
      · exact le_rfl }

private def extTripleOfSup {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (f : DimFlagChain r (dimFlagPair h₁₂))
    (hL : (flagProjDimSubgroup (by simp : d₂ ∈ (dimFlagPair h₁₂).1) f).1 ⊔
      K.1.identityComponent = K.1) :
    DimFlagChain r (dimFlagTriple h₁₂ h₂₃) :=
  have hd₂₁₂ : d₂ ∈ (dimFlagPair h₁₂).1 := by simp
  have hchain2_le : (f.chain d₂ hd₂₁₂).1.1 ≤ K.1.identityComponent := by
    have h := congrArg ClosedTorusSubgroup.identityComponent hL
    rw [flagProjDimSubgroup_val, ClosedTorusSubgroup.identityComponent_sup,
      ClosedTorusSubgroup.identityComponent_sup, ClosedTorusSubgroup.identityComponent_idem,
      (ClosedTorusSubgroup.isConnected_def _).mp (f.chain d₂ hd₂₁₂).1.2] at h
    exact le_trans le_sup_right (le_trans le_sup_left (le_of_eq h))
  let H₃ : DimConnectedSubgroup r d₃ :=
    ⟨⟨K.1.identityComponent, K.1.isConnected_identityComponent⟩,
      by rw [K.1.dim_identityComponent, K.2]⟩
  { base := ⟨f.base.1, by
      simp only [dimFlagTriple_min]; simpa only [dimFlagPair_min] using f.base.2⟩
    chain := fun d hd ↦
      if h12 : d ∈ (dimFlagPair h₁₂).1 then f.chain d h12
      else (show d = d₃ by simp only [dimFlagTriple_val, dimFlagPair_val, Finset.mem_insert,
                 Finset.mem_singleton] at hd h12; tauto) ▸ H₃
    chain_min := by
      have hm12 :
          (dimFlagTriple h₁₂ h₂₃).1.min' (dimFlagTriple h₁₂ h₂₃).2 ∈ (dimFlagPair h₁₂).1 := by
        rw [dimFlagTriple_min]; simp
      simp only [hm12, ↓reduceDIte]
      have hEq : (dimFlagTriple h₁₂ h₂₃).1.min' (dimFlagTriple h₁₂ h₂₃).2 =
          (dimFlagPair h₁₂).1.min' (dimFlagPair h₁₂).2 := by
        rw [dimFlagTriple_min, dimFlagPair_min]
      have hc := f.chain_min
      revert hm12; rw [hEq]; intro _; exact hc
    chain_mono := fun {da db} ha hb hle ↦ by
      by_cases ha12 : da ∈ (dimFlagPair h₁₂).1 <;> by_cases hb12 : db ∈ (dimFlagPair h₁₂).1
      · simp only [ha12, hb12, ↓reduceDIte]; exact f.chain_mono ha12 hb12 hle
      · have hdb3 : db = d₃ := by
          simp only [dimFlagTriple_val, dimFlagPair_val, Finset.mem_insert,
            Finset.mem_singleton] at hb hb12; tauto
        subst hdb3; simp only [ha12, hb12, ↓reduceDIte]
        have hda_le : da ≤ d₂ := by
          simp only [dimFlagPair_val, Finset.mem_insert, Finset.mem_singleton] at ha12
          rcases ha12 with rfl | rfl
          · exact h₁₂
          · exact le_rfl
        exact le_trans (f.chain_mono ha12 hd₂₁₂ hda_le) hchain2_le
      · have hda3 : da = d₃ := by
          simp only [dimFlagTriple_val, dimFlagPair_val, Finset.mem_insert,
            Finset.mem_singleton] at ha ha12; tauto
        have hdb_le : db ≤ d₂ := by
          simp only [dimFlagPair_val, Finset.mem_insert, Finset.mem_singleton] at hb12
          rcases hb12 with rfl | rfl
          · exact h₁₂
          · exact le_rfl
        exact absurd (hda3 ▸ (le_antisymm (hda3 ▸ le_trans hle hdb_le) h₂₃) ▸ hd₂₁₂) ha12
      · have hda3 : da = d₃ := by
          simp only [dimFlagTriple_val, dimFlagPair_val, Finset.mem_insert,
            Finset.mem_singleton] at ha ha12; tauto
        have hdb3 : db = d₃ := by
          simp only [dimFlagTriple_val, dimFlagPair_val, Finset.mem_insert,
            Finset.mem_singleton] at hb hb12; tauto
        subst hda3; subst hdb3; exact le_rfl }

section FlagTateCocycle
attribute [local irreducible] flagEulerSubmonoid

/-- Canonical `ℚ`-algebra cocycle homomorphism
`FlagTateRing r {d₁, d₂} ⊗[𝒪_{d₂}] FlagTateRing r {d₂, d₃} →ₐ[ℚ] FlagTateRing r {d₁, d₂, d₃}`. -/
noncomputable def flagTateCocycleHom {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃) :
    let _ : Algebra (DimBorelProduct r d₂) (FlagBorelRing r (dimFlagPair h₁₂)) :=
      (dimToFlagBorel (by simp : d₂ ∈ (dimFlagPair h₁₂).1)).toAlgebra
    let _ : Algebra (DimBorelProduct r d₂) (FlagBorelRing r (dimFlagPair h₂₃)) :=
      (dimToFlagBorel (by simp : d₂ ∈ (dimFlagPair h₂₃).1)).toAlgebra
    let _ : IsScalarTower ℚ (DimBorelProduct r d₂) (FlagTateRing r (dimFlagPair h₁₂)) :=
      IsScalarTower.of_algebraMap_eq fun q ↦ by
        change algebraMap ℚ (FlagTateRing r (dimFlagPair h₁₂)) q =
          algebraMap (FlagBorelRing r (dimFlagPair h₁₂)) _
            (dimToFlagBorel _ (algebraMap ℚ _ q))
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ (FlagBorelRing r (dimFlagPair h₁₂))]
    (FlagTateRing r (dimFlagPair h₁₂) ⊗[DimBorelProduct r d₂]
        FlagTateRing r (dimFlagPair h₂₃)) →ₐ[ℚ]
      FlagTateRing r (dimFlagTriple h₁₂ h₂₃) :=
  localizationCocycleHom
    (flagEulerSubmonoid r (dimFlagPair h₁₂)) (flagEulerSubmonoid r (dimFlagPair h₂₃))
    (flagEulerSubmonoid r (dimFlagTriple h₁₂ h₂₃))
    (dimToFlagBorel (by simp : d₂ ∈ (dimFlagPair h₁₂).1))
    (dimToFlagBorel (by simp : d₂ ∈ (dimFlagPair h₂₃).1))
    (dimToFlagBorel (by simp : d₂ ∈ (dimFlagTriple h₁₂ h₂₃).1))
    (flagBorelInflation (pairLeft_subset_triple h₁₂ h₂₃))
    (flagBorelInflation (pairRight_subset_triple h₁₂ h₂₃))
    (dimToFlagBorel_comp _ _) (dimToFlagBorel_comp _ _)
    (fun _ hs ↦ flagBorelInflation_maps_flagEulerSubmonoid _ hs)
    (fun _ hs ↦ flagBorelInflation_maps_flagEulerSubmonoid _ hs)

theorem flagTateCocycleHom_tmul {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃)
    (a : FlagTateRing r (dimFlagPair h₁₂)) (b : FlagTateRing r (dimFlagPair h₂₃)) :
    let _ : Algebra (DimBorelProduct r d₂) (FlagBorelRing r (dimFlagPair h₁₂)) :=
      (dimToFlagBorel (by simp : d₂ ∈ (dimFlagPair h₁₂).1)).toAlgebra
    let _ : Algebra (DimBorelProduct r d₂) (FlagBorelRing r (dimFlagPair h₂₃)) :=
      (dimToFlagBorel (by simp : d₂ ∈ (dimFlagPair h₂₃).1)).toAlgebra
    let _ : IsScalarTower ℚ (DimBorelProduct r d₂) (FlagTateRing r (dimFlagPair h₁₂)) :=
      IsScalarTower.of_algebraMap_eq fun q ↦ by
        change algebraMap ℚ (FlagTateRing r (dimFlagPair h₁₂)) q =
          algebraMap (FlagBorelRing r (dimFlagPair h₁₂)) _
            (dimToFlagBorel _ (algebraMap ℚ _ q))
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ (FlagBorelRing r (dimFlagPair h₁₂))]
    flagTateCocycleHom h₁₂ h₂₃ (a ⊗ₜ[DimBorelProduct r d₂] b) =
      flagTateMap (pairLeft_subset_triple h₁₂ h₂₃) a *
        flagTateMap (pairRight_subset_triple h₁₂ h₂₃) b := by rfl

private theorem borelInflation_idempotent_of_eq {d : Fin (r + 1)}
    {K₀ : ClosedTorusSubgroup r} {L K : DimSubgroup r d} (hEq : L = K) (hle : K₀ ≤ L.1) :
    borelInflation hle ((dimBorelIdempotent K).val L) = 1 := by
  subst hEq; rw [dimBorelIdempotent_self, map_one]

private theorem borelInflation_idempotent_of_ne {d : Fin (r + 1)}
    {K₀ : ClosedTorusSubgroup r} {L K : DimSubgroup r d} (hne : L ≠ K) (hle : K₀ ≤ L.1) :
    borelInflation hle ((dimBorelIdempotent K).val L) = 0 := by
  rw [dimBorelIdempotent_ne hne, map_zero]

private theorem chain_eq_of_eq {S : NonemptyDimFlag r} (f : DimFlagChain r S)
    {d₁ d₂ : Fin (r + 1)} (h : d₁ = d₂) (h₁ : d₁ ∈ S.1) (h₂ : d₂ ∈ S.1) :
    (f.chain d₁ h₁).1.1 = (f.chain d₂ h₂).1.1 := by
  subst h; rfl

private noncomputable def evalExtPair {d₂ d₃ : Fin (r + 1)} (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (b : FlagBorelRing r (dimFlagPair h₂₃))
    (L : DimSubgroup r d₂) (hL : L.1 ⊔ K.1.identityComponent = K.1) :
    RationalBorelRing L.1 :=
  b.val (extPairOfSup h₂₃ K L hL)

private theorem evalExtPair_mem {d₂ d₃ : Fin (r + 1)} (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (b : FlagBorelRing r (dimFlagPair h₂₃)) (D : ℕ)
    (hD : ∀ f, b.val f ∈ borelDegreeLe f.base.1 D)
    (L : DimSubgroup r d₂) (hL : L.1 ⊔ K.1.identityComponent = K.1) :
    evalExtPair h₂₃ K b L hL ∈ borelDegreeLe L.1 D :=
  hD (extPairOfSup h₂₃ K L hL)

private noncomputable def sliceRhoA {d₂ d₃ : Fin (r + 1)} (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (b : FlagBorelRing r (dimFlagPair h₂₃)) : DimBorelProduct r d₂ :=
  ⟨fun L ↦ @dite _ (L.1 ⊔ K.1.identityComponent = K.1) (Classical.propDecidable _)
      (fun hL ↦ evalExtPair h₂₃ K b L hL) (fun _ ↦ 0),
    mem_dimBorelSubalgebra_iff.mpr <| let ⟨D, hD⟩ := mem_flagBorelSubalgebra_iff.mp b.mem
      ⟨D, fun L ↦ by
        classical
        split_ifs with hL
        · exact evalExtPair_mem h₂₃ K b D hD L hL
        · exact zero_mem _⟩⟩

private theorem sliceRhoA_apply {d₂ d₃ : Fin (r + 1)} (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (b : FlagBorelRing r (dimFlagPair h₂₃)) (L : DimSubgroup r d₂) :
    (sliceRhoA h₂₃ K b).val L =
      @dite _ (L.1 ⊔ K.1.identityComponent = K.1) (Classical.propDecidable _)
        (fun hL ↦ evalExtPair h₂₃ K b L hL) (fun _ ↦ 0) := rfl

private theorem sliceRhoA_pos {d₂ d₃ : Fin (r + 1)} (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (b : FlagBorelRing r (dimFlagPair h₂₃)) (L : DimSubgroup r d₂)
    (hL : L.1 ⊔ K.1.identityComponent = K.1) :
    (sliceRhoA h₂₃ K b).val L = b.val (extPairOfSup h₂₃ K L hL) := by
  rw [sliceRhoA_apply]; simp only [hL, ↓reduceDIte]; rfl

private theorem sliceRhoA_neg {d₂ d₃ : Fin (r + 1)} (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (b : FlagBorelRing r (dimFlagPair h₂₃)) (L : DimSubgroup r d₂)
    (hL : L.1 ⊔ K.1.identityComponent ≠ K.1) :
    (sliceRhoA h₂₃ K b).val L = 0 := by
  rw [sliceRhoA_apply]; simp only [hL, ↓reduceDIte]

private noncomputable def evalExtTriple {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (c : FlagBorelRing r (dimFlagTriple h₁₂ h₂₃))
    (f : DimFlagChain r (dimFlagPair h₁₂))
    (hL : (flagProjDimSubgroup (by simp : d₂ ∈ (dimFlagPair h₁₂).1) f).1 ⊔
      K.1.identityComponent = K.1) :
    RationalBorelRing f.base.1 :=
  c.val (extTripleOfSup h₁₂ h₂₃ K f hL)

private theorem evalExtTriple_mem {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (c : FlagBorelRing r (dimFlagTriple h₁₂ h₂₃)) (D : ℕ)
    (hD : ∀ g, c.val g ∈ borelDegreeLe g.base.1 D)
    (f : DimFlagChain r (dimFlagPair h₁₂))
    (hL : (flagProjDimSubgroup (by simp : d₂ ∈ (dimFlagPair h₁₂).1) f).1 ⊔
      K.1.identityComponent = K.1) :
    evalExtTriple h₁₂ h₂₃ K c f hL ∈ borelDegreeLe f.base.1 D :=
  hD (extTripleOfSup h₁₂ h₂₃ K f hL)

private noncomputable def sliceRhoC {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (c : FlagBorelRing r (dimFlagTriple h₁₂ h₂₃)) :
    FlagBorelRing r (dimFlagPair h₁₂) :=
  ⟨fun f ↦ @dite _ ((flagProjDimSubgroup (by simp : d₂ ∈ (dimFlagPair h₁₂).1) f).1 ⊔
        K.1.identityComponent = K.1) (Classical.propDecidable _)
      (fun hL ↦ evalExtTriple h₁₂ h₂₃ K c f hL) (fun _ ↦ 0),
    mem_flagBorelSubalgebra_iff.mpr <| let ⟨D, hD⟩ := mem_flagBorelSubalgebra_iff.mp c.mem
      ⟨D, fun f ↦ by
        classical
        split_ifs with hL
        · exact evalExtTriple_mem h₁₂ h₂₃ K c D hD f hL
        · exact zero_mem _⟩⟩

private theorem sliceRhoC_apply {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (c : FlagBorelRing r (dimFlagTriple h₁₂ h₂₃))
    (f : DimFlagChain r (dimFlagPair h₁₂)) :
    (sliceRhoC h₁₂ h₂₃ K c).val f =
      @dite _ ((flagProjDimSubgroup (by simp : d₂ ∈ (dimFlagPair h₁₂).1) f).1 ⊔
          K.1.identityComponent = K.1) (Classical.propDecidable _)
        (fun hL ↦ evalExtTriple h₁₂ h₂₃ K c f hL) (fun _ ↦ 0) := rfl

private theorem sliceRhoC_pos {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (c : FlagBorelRing r (dimFlagTriple h₁₂ h₂₃))
    (f : DimFlagChain r (dimFlagPair h₁₂))
    (hL : (flagProjDimSubgroup (by simp : d₂ ∈ (dimFlagPair h₁₂).1) f).1 ⊔
      K.1.identityComponent = K.1) :
    (sliceRhoC h₁₂ h₂₃ K c).val f = c.val (extTripleOfSup h₁₂ h₂₃ K f hL) := by
  rw [sliceRhoC_apply]; simp only [hL, ↓reduceDIte]; rfl

private theorem sliceRhoC_one_pos {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (f : DimFlagChain r (dimFlagPair h₁₂))
    (hL : (flagProjDimSubgroup (by simp : d₂ ∈ (dimFlagPair h₁₂).1) f).1 ⊔
      K.1.identityComponent = K.1) :
    (sliceRhoC h₁₂ h₂₃ K 1).val f = 1 := by
  rw [sliceRhoC_pos _ _ _ _ _ hL, FlagBorelRing.val_one, Pi.one_apply]; rfl

private theorem sliceRhoC_neg {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (c : FlagBorelRing r (dimFlagTriple h₁₂ h₂₃))
    (f : DimFlagChain r (dimFlagPair h₁₂))
    (hL : (flagProjDimSubgroup (by simp : d₂ ∈ (dimFlagPair h₁₂).1) f).1 ⊔
      K.1.identityComponent ≠ K.1) :
    (sliceRhoC h₁₂ h₂₃ K c).val f = 0 := by
  rw [sliceRhoC_apply]; simp only [hL, ↓reduceDIte]

private theorem sliceRhoC_zero {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) : sliceRhoC h₁₂ h₂₃ K 0 = 0 := by
  ext f; rw [FlagBorelRing.val_zero, Pi.zero_apply]
  by_cases hL : (flagProjDimSubgroup (by simp : d₂ ∈ (dimFlagPair h₁₂).1) f).1 ⊔
      K.1.identityComponent = K.1
  · rw [sliceRhoC_pos _ _ _ _ _ hL, FlagBorelRing.val_zero, Pi.zero_apply]; rfl
  · rw [sliceRhoC_neg _ _ _ _ _ hL]

private theorem sliceRhoC_add {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (c₁ c₂ : FlagBorelRing r (dimFlagTriple h₁₂ h₂₃)) :
    sliceRhoC h₁₂ h₂₃ K (c₁ + c₂) = sliceRhoC h₁₂ h₂₃ K c₁ + sliceRhoC h₁₂ h₂₃ K c₂ := by
  ext f; rw [FlagBorelRing.val_add, Pi.add_apply]
  by_cases hL : (flagProjDimSubgroup (by simp : d₂ ∈ (dimFlagPair h₁₂).1) f).1 ⊔
      K.1.identityComponent = K.1
  · rw [sliceRhoC_pos _ _ _ _ _ hL, sliceRhoC_pos _ _ _ _ _ hL, sliceRhoC_pos _ _ _ _ _ hL,
      FlagBorelRing.val_add, Pi.add_apply]; rfl
  · rw [sliceRhoC_neg _ _ _ _ _ hL, sliceRhoC_neg _ _ _ _ _ hL, sliceRhoC_neg _ _ _ _ _ hL,
      add_zero]

private theorem sliceRhoC_mul {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (c₁ c₂ : FlagBorelRing r (dimFlagTriple h₁₂ h₂₃)) :
    sliceRhoC h₁₂ h₂₃ K (c₁ * c₂) = sliceRhoC h₁₂ h₂₃ K c₁ * sliceRhoC h₁₂ h₂₃ K c₂ := by
  ext f; rw [FlagBorelRing.val_mul, Pi.mul_apply]
  by_cases hL : (flagProjDimSubgroup (by simp : d₂ ∈ (dimFlagPair h₁₂).1) f).1 ⊔
      K.1.identityComponent = K.1
  · rw [sliceRhoC_pos _ _ _ _ _ hL, sliceRhoC_pos _ _ _ _ _ hL, sliceRhoC_pos _ _ _ _ _ hL,
      FlagBorelRing.val_mul, Pi.mul_apply]; rfl
  · rw [sliceRhoC_neg _ _ _ _ _ hL, sliceRhoC_neg _ _ _ _ _ hL, sliceRhoC_neg _ _ _ _ _ hL,
      mul_zero]

private theorem flagEulerSubmonoid_triple_factor {d₁ d₂ d₃ : Fin (r + 1)}
    (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃) :
    let S₁₂ := dimFlagPair h₁₂; let S₂₃ := dimFlagPair h₂₃; let S₁₂₃ := dimFlagTriple h₁₂ h₂₃
    ∀ s ∈ flagEulerSubmonoid r S₁₂₃, ∃ s₁ ∈ flagEulerSubmonoid r S₁₂,
      ∃ s₂ ∈ flagEulerSubmonoid r S₂₃,
        s = flagBorelInflation (pairLeft_subset_triple h₁₂ h₂₃) s₁ *
          flagBorelInflation (pairRight_subset_triple h₁₂ h₂₃) s₂ := by
  intro S₁₂ S₂₃ S₁₂₃ s hs
  have hd₁₁₂ : d₁ ∈ S₁₂.1 := by simp [S₁₂]
  have hd₂₁₂ : d₂ ∈ S₁₂.1 := by simp [S₁₂]
  have hd₂₂₃ : d₂ ∈ S₂₃.1 := by simp [S₂₃]
  have hd₃₂₃ : d₃ ∈ S₂₃.1 := by simp [S₂₃]
  have hd₁₁₂₃ : d₁ ∈ S₁₂₃.1 := by simp [S₁₂₃]
  have hd₂₁₂₃ : d₂ ∈ S₁₂₃.1 := by simp [S₁₂₃]
  have hd₃₁₂₃ : d₃ ∈ S₁₂₃.1 := by simp [S₁₂₃]
  rw [flagEulerSubmonoid_def] at hs
  induction hs using Submonoid.closure_induction with
  | mem _ hg =>
    obtain ⟨da, db, ha, hb, hle, χ, rfl⟩ := hg
    simp only [S₁₂₃, dimFlagTriple_val, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with hda | hda | hda <;> rcases hb with hdb | hdb | hdb <;> subst da <;> subst db
    · exact ⟨flagEulerElem S₁₂ hd₁₁₂ hd₁₁₂ χ, flagEulerElem_mem_flagEulerSubmonoid _ _ _ le_rfl _,
        1, one_mem _, by rw [map_one, mul_one, flagBorelInflation_flagEulerElem]⟩
    · exact ⟨flagEulerElem S₁₂ hd₁₁₂ hd₂₁₂ χ, flagEulerElem_mem_flagEulerSubmonoid _ _ _ h₁₂ _,
        1, one_mem _, by rw [map_one, mul_one, flagBorelInflation_flagEulerElem]⟩
    · exact ⟨flagEulerElem S₁₂ hd₁₁₂ hd₂₁₂ χ, flagEulerElem_mem_flagEulerSubmonoid _ _ _ h₁₂ _,
        flagEulerElem S₂₃ hd₂₂₃ hd₃₂₃ χ, flagEulerElem_mem_flagEulerSubmonoid _ _ _ h₂₃ _,
        by rw [flagBorelInflation_flagEulerElem, flagBorelInflation_flagEulerElem,
          flagEulerElem_split S₁₂₃ hd₁₁₂₃ hd₂₁₂₃ hd₃₁₂₃ h₁₂ h₂₃ χ]⟩
    · have hEq : d₁ = d₂ := le_antisymm h₁₂ hle; subst d₁
      exact ⟨flagEulerElem S₁₂ hd₁₁₂ hd₁₁₂ χ, flagEulerElem_mem_flagEulerSubmonoid _ _ _ le_rfl _,
        1, one_mem _, by rw [map_one, mul_one, flagBorelInflation_flagEulerElem]⟩
    · exact ⟨1, one_mem _, flagEulerElem S₂₃ hd₂₂₃ hd₂₂₃ χ,
        flagEulerElem_mem_flagEulerSubmonoid _ _ _ le_rfl _,
        by rw [map_one, one_mul, flagBorelInflation_flagEulerElem]⟩
    · exact ⟨1, one_mem _, flagEulerElem S₂₃ hd₂₂₃ hd₃₂₃ χ,
        flagEulerElem_mem_flagEulerSubmonoid _ _ _ h₂₃ _,
        by rw [map_one, one_mul, flagBorelInflation_flagEulerElem]⟩
    · have hEq₁ : d₁ = d₂ := le_antisymm h₁₂ (le_trans h₂₃ hle)
      have hEq₂ : d₂ = d₃ := le_antisymm h₂₃ (le_trans hle h₁₂)
      subst d₁; subst d₂
      exact ⟨flagEulerElem S₁₂ hd₁₁₂ hd₁₁₂ χ, flagEulerElem_mem_flagEulerSubmonoid _ _ _ le_rfl _,
        1, one_mem _, by rw [map_one, mul_one, flagBorelInflation_flagEulerElem]⟩
    · have hEq : d₂ = d₃ := le_antisymm h₂₃ hle; subst d₂
      exact ⟨1, one_mem _, flagEulerElem S₂₃ hd₂₂₃ hd₂₂₃ χ,
        flagEulerElem_mem_flagEulerSubmonoid _ _ _ le_rfl _,
        by rw [map_one, one_mul, flagBorelInflation_flagEulerElem]⟩
    · exact ⟨1, one_mem _, flagEulerElem S₂₃ hd₃₂₃ hd₃₂₃ χ,
        flagEulerElem_mem_flagEulerSubmonoid _ _ _ le_rfl _,
        by rw [map_one, one_mul, flagBorelInflation_flagEulerElem]⟩
  | one => exact ⟨1, one_mem _, 1, one_mem _, by simp⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := ha; obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hb
    exact ⟨a₁ * b₁, mul_mem ha₁ hb₁, a₂ * b₂, mul_mem ha₂ hb₂, by rw [map_mul, map_mul]; ring⟩

private theorem sliceRhoA_slice {d₂ d₃ : Fin (r + 1)} (h₂₃ : d₂ ≤ d₃) (K : DimSubgroup r d₃)
    (b : FlagBorelRing r (dimFlagPair h₂₃)) :
    dimToFlagBorel (by simp : d₂ ∈ (dimFlagPair h₂₃).1) (sliceRhoA h₂₃ K b) *
        dimToFlagBorel (by simp : d₃ ∈ (dimFlagPair h₂₃).1) (dimBorelIdempotent K) =
      b * dimToFlagBorel (by simp : d₃ ∈ (dimFlagPair h₂₃).1) (dimBorelIdempotent K) := by
  let S₂₃ := dimFlagPair h₂₃
  have hd₂₂₃ : d₂ ∈ S₂₃.1 := by simp [S₂₃]
  have hd₃₂₃ : d₃ ∈ S₂₃.1 := by simp [S₂₃]
  ext f; change (dimToFlagBorel hd₂₂₃ (sliceRhoA h₂₃ K b)).val f *
    (dimToFlagBorel hd₃₂₃ (dimBorelIdempotent K)).val f =
    b.val f * (dimToFlagBorel hd₃₂₃ (dimBorelIdempotent K)).val f
  rw [dimToFlagBorel_eval hd₂₂₃, dimToFlagBorel_eval hd₃₂₃]
  by_cases hK : flagProjDimSubgroup hd₃₂₃ f = K
  · rw [borelInflation_idempotent_of_eq hK _, mul_one, mul_one]
    have hH₃ := flagProj_chain_eq_id hd₃₂₃ hK
    have hLbase : (flagProjDimSubgroup hd₂₂₃ f).1 = f.base.1 := by
      rw [flagProjDimSubgroup_val]
      have h2 := (chain_eq_of_eq f (dimFlagPair_min h₂₃).symm hd₂₂₃ _).trans f.chain_min
      rw [h2, sup_eq_left.mpr f.base.1.identityComponent_le]
    have hLsup : (flagProjDimSubgroup hd₂₂₃ f).1 ⊔ K.1.identityComponent = K.1 := by
      rw [hLbase, ← hH₃, ← flagProjDimSubgroup_val hd₃₂₃ f]; exact congrArg Subtype.val hK
    have hfEq : extPairOfSup h₂₃ K (flagProjDimSubgroup hd₂₂₃ f) hLsup = f := by
      refine dimFlagChain_ext (Subtype.ext hLbase) fun d hd ↦ ?_
      have hd' := hd
      simp only [dimFlagPair_val, Finset.mem_insert, Finset.mem_singleton] at hd'
      rcases hd' with hdd | hdd
      · subst d
        refine Subtype.ext (Subtype.ext ?_)
        simp only [extPairOfSup, ↓reduceDIte, hLbase]
        exact ((chain_eq_of_eq f (dimFlagPair_min h₂₃).symm hd _).trans f.chain_min).symm
      · subst d
        refine Subtype.ext (Subtype.ext ?_)
        by_cases hEq : d₃ = d₂
        · simp only [extPairOfSup, hEq, ↓reduceDIte, eq_rec_dimConn_val, hLbase]
          have h23 : (f.chain d₂ hd₂₂₃).1.1 = (f.chain d₃ hd).1.1 :=
            chain_eq_of_eq f hEq.symm hd₂₂₃ hd
          rw [← h23]
          exact ((chain_eq_of_eq f (dimFlagPair_min h₂₃).symm hd₂₂₃ _).trans f.chain_min).symm
        · simp only [extPairOfSup, hEq, ↓reduceDIte]; exact hH₃.symm
    rw [sliceRhoA_pos h₂₃ K b _ hLsup]
    exact (borelInflation_congr_flag' hfEq _ (le_refl f.base.1) b).trans
      (by rw [borelInflation_refl]; rfl)
  · rw [borelInflation_idempotent_of_ne hK _, mul_zero, mul_zero]

private theorem sliceRhoC_infl₂₃ {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (b : FlagBorelRing r (dimFlagPair h₂₃)) :
    sliceRhoC h₁₂ h₂₃ K (flagBorelInflation (pairRight_subset_triple h₁₂ h₂₃) b) =
      dimToFlagBorel (by simp : d₂ ∈ (dimFlagPair h₁₂).1) (sliceRhoA h₂₃ K b) := by
  have hd₂₁₂ : d₂ ∈ (dimFlagPair h₁₂).1 := by simp
  ext f; rw [dimToFlagBorel_eval hd₂₁₂]
  by_cases hL : (flagProjDimSubgroup hd₂₁₂ f).1 ⊔ K.1.identityComponent = K.1
  · rw [sliceRhoC_pos h₁₂ h₂₃ K _ f hL, sliceRhoA_pos h₂₃ K b _ hL]
    rw [← flagBorelEval_apply, flagBorelInflation_eval, flagBorelEval_apply]
    have hpf : projFlag (pairRight_subset_triple h₁₂ h₂₃) (extTripleOfSup h₁₂ h₂₃ K f hL) =
        extPairOfSup h₂₃ K (flagProjDimSubgroup hd₂₁₂ f) hL := by
      refine dimFlagChain_ext (Subtype.ext ?_) fun d hd ↦ ?_
      · rw [projFlag_base_val, chain_eq_of_eq _ (dimFlagPair_min h₂₃) _
          (pairRight_subset_triple h₁₂ h₂₃ (by simp))]
        simp only [extTripleOfSup, extPairOfSup, hd₂₁₂, ↓reduceDIte, flagProjDimSubgroup_val]
      · have hd' := hd
        simp only [dimFlagPair_val, Finset.mem_insert, Finset.mem_singleton] at hd'
        rcases hd' with hdd | hdd
        · subst d
          refine Subtype.ext (Subtype.ext ?_)
          simp only [projFlag_chain, extTripleOfSup, extPairOfSup, hd₂₁₂, ↓reduceDIte,
            flagProjDimSubgroup_val, ClosedTorusSubgroup.identityComponent_sup]
          rw [(ClosedTorusSubgroup.isConnected_def _).mp (f.chain d₂ hd₂₁₂).1.2]
          exact (sup_eq_right.mpr
            (by rw [← f.chain_min]; exact f.chain_mono _ _ (Finset.min'_le _ d₂ hd₂₁₂))).symm
        · subst d
          refine Subtype.ext (Subtype.ext ?_)
          by_cases hEq : d₃ = d₂
          · have h3in : d₃ ∈ (dimFlagPair h₁₂).1 := hEq ▸ hd₂₁₂
            simp only [projFlag_chain, extTripleOfSup, h3in, ↓reduceDIte]
            simp only [extPairOfSup, hEq, ↓reduceDIte, eq_rec_dimConn_val,
              flagProjDimSubgroup_val, ClosedTorusSubgroup.identityComponent_sup]
            rw [chain_eq_of_eq f hEq _ hd₂₁₂,
              (ClosedTorusSubgroup.isConnected_def _).mp (f.chain d₂ hd₂₁₂).1.2]
            exact (sup_eq_right.mpr
              (by rw [← f.chain_min]; exact f.chain_mono _ _ (Finset.min'_le _ d₂ hd₂₁₂))).symm
          · have hnd : d₃ ∉ (dimFlagPair h₁₂).1 := by
              simp only [dimFlagPair_val, Finset.mem_insert, Finset.mem_singleton]; push Not
              exact ⟨fun h13 ↦ hEq (le_antisymm (h13 ▸ h₁₂) h₂₃), hEq⟩
            simp only [projFlag_chain, extTripleOfSup, extPairOfSup, hnd, hEq, ↓reduceDIte]
    exact borelInflation_congr_flag' hpf _ _ b
  · rw [sliceRhoC_neg h₁₂ h₂₃ K _ f hL, sliceRhoA_neg h₂₃ K b _ hL, map_zero]

private theorem sliceRhoC_infl₁₂ {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (a : FlagBorelRing r (dimFlagPair h₁₂)) :
    sliceRhoC h₁₂ h₂₃ K (flagBorelInflation (pairLeft_subset_triple h₁₂ h₂₃) a) =
      sliceRhoC h₁₂ h₂₃ K 1 * a := by
  have hd₁₁₂ : d₁ ∈ (dimFlagPair h₁₂).1 := by simp
  have hd₂₁₂ : d₂ ∈ (dimFlagPair h₁₂).1 := by simp
  ext f; rw [FlagBorelRing.val_mul, Pi.mul_apply]
  by_cases hL : (flagProjDimSubgroup hd₂₁₂ f).1 ⊔ K.1.identityComponent = K.1
  · rw [sliceRhoC_pos h₁₂ h₂₃ K _ f hL, sliceRhoC_one_pos h₁₂ h₂₃ K f hL, one_mul]
    rw [← flagBorelEval_apply, flagBorelInflation_eval, flagBorelEval_apply]
    have hpf : projFlag (pairLeft_subset_triple h₁₂ h₂₃) (extTripleOfSup h₁₂ h₂₃ K f hL) = f := by
      refine dimFlagChain_ext (Subtype.ext ?_) fun d hd ↦ by
        simp only [projFlag_chain, extTripleOfSup, hd, ↓reduceDIte]
      rw [projFlag_base_val]
      have h1 := (chain_eq_of_eq f (dimFlagPair_min h₁₂).symm hd₁₁₂ _).trans f.chain_min
      have h2 := chain_eq_of_eq (extTripleOfSup h₁₂ h₂₃ K f hL) (dimFlagPair_min h₁₂)
        (pairLeft_subset_triple h₁₂ h₂₃ (Finset.min'_mem _ _))
        (pairLeft_subset_triple h₁₂ h₂₃ hd₁₁₂)
      rw [h2]
      simp only [extTripleOfSup, hd₁₁₂, ↓reduceDIte]
      rw [h1, sup_eq_left.mpr f.base.1.identityComponent_le]
    exact (borelInflation_congr_flag' hpf _ (le_refl f.base.1) a).trans
      (by rw [borelInflation_refl]; rfl)
  · rw [sliceRhoC_neg h₁₂ h₂₃ K _ f hL, sliceRhoC_neg h₁₂ h₂₃ K 1 f hL, zero_mul]

private theorem sliceRhoC_slice {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (c : FlagBorelRing r (dimFlagTriple h₁₂ h₂₃)) :
    flagBorelInflation (pairLeft_subset_triple h₁₂ h₂₃) (sliceRhoC h₁₂ h₂₃ K c) *
        dimToFlagBorel (by simp : d₃ ∈ (dimFlagTriple h₁₂ h₂₃).1) (dimBorelIdempotent K) =
      c * dimToFlagBorel (by simp : d₃ ∈ (dimFlagTriple h₁₂ h₂₃).1) (dimBorelIdempotent K) := by
  have hd₂₁₂ : d₂ ∈ (dimFlagPair h₁₂).1 := by simp
  have hd₁₁₂₃ : d₁ ∈ (dimFlagTriple h₁₂ h₂₃).1 := by simp
  have hd₃₁₂₃ : d₃ ∈ (dimFlagTriple h₁₂ h₂₃).1 := by simp
  ext f; change (flagBorelInflation (pairLeft_subset_triple h₁₂ h₂₃)
      (sliceRhoC h₁₂ h₂₃ K c)).val f *
      (dimToFlagBorel hd₃₁₂₃ (dimBorelIdempotent K)).val f =
    c.val f * (dimToFlagBorel hd₃₁₂₃ (dimBorelIdempotent K)).val f
  rw [dimToFlagBorel_eval hd₃₁₂₃]
  by_cases hK : flagProjDimSubgroup hd₃₁₂₃ f = K
  · rw [borelInflation_idempotent_of_eq hK _, mul_one, mul_one]
    have hH₃ := flagProj_chain_eq_id hd₃₁₂₃ hK
    let f₁₂ := projFlag (pairLeft_subset_triple h₁₂ h₂₃) f
    have hf12_base : f₁₂.base.1 = f.base.1 := by
      rw [projFlag_base_val]
      have h1 := (chain_eq_of_eq f (dimFlagPair_min h₁₂)
          (pairLeft_subset_triple h₁₂ h₂₃ (Finset.min'_mem _ _)) hd₁₁₂₃).trans
        ((chain_eq_of_eq f (dimFlagTriple_min h₁₂ h₂₃).symm hd₁₁₂₃ _).trans f.chain_min)
      rw [h1, sup_eq_left.mpr f.base.1.identityComponent_le]
    have hLsup : (flagProjDimSubgroup hd₂₁₂ f₁₂).1 ⊔ K.1.identityComponent = K.1 := by
      rw [flagProjDimSubgroup_val, hf12_base, projFlag_chain]
      have h2le : (f.chain d₂ (pairLeft_subset_triple h₁₂ h₂₃ hd₂₁₂)).1.1 ≤
          K.1.identityComponent :=
        hH₃ ▸ f.chain_mono (pairLeft_subset_triple h₁₂ h₂₃ hd₂₁₂) hd₃₁₂₃ h₂₃
      rw [sup_assoc, sup_eq_right.mpr h2le, ← hH₃, ← flagProjDimSubgroup_val hd₃₁₂₃ f]
      exact congrArg Subtype.val hK
    have hfEq : extTripleOfSup h₁₂ h₂₃ K f₁₂ hLsup = f := by
      refine dimFlagChain_ext (Subtype.ext hf12_base) fun d hd ↦ ?_
      by_cases h12 : d ∈ (dimFlagPair h₁₂).1
      · simp only [extTripleOfSup, h12, ↓reduceDIte]
        exact projFlag_chain (pairLeft_subset_triple h₁₂ h₂₃) f d h12
      · have hd3 : d = d₃ := by
          simp only [dimFlagTriple_val, dimFlagPair_val, Finset.mem_insert,
            Finset.mem_singleton] at hd h12; tauto
        subst d; refine Subtype.ext (Subtype.ext ?_)
        simp only [extTripleOfSup, h12, ↓reduceDIte]; exact hH₃.symm
    rw [← flagBorelEval_apply, flagBorelInflation_eval, flagBorelEval_apply]
    rw [sliceRhoC_pos h₁₂ h₂₃ K c f₁₂ hLsup]
    exact (borelInflation_congr_flag' hfEq _ (le_refl f.base.1) c).trans
      (by rw [borelInflation_refl]; rfl)
  · rw [borelInflation_idempotent_of_ne hK _, mul_zero, mul_zero]

/-- **Component-slice cocycle isomorphism**: for `d₁ ≤ d₂ ≤ d₃`, a single subgroup
`K : DimSubgroup r d₃`, and any `R_K`-module `W` (viewed over `𝒪_{d₃}` via `dimBorelEval K`),
the canonical cocycle map
`T_{d₁,d₂} ⊗[𝒪_{d₂}] (T_{d₂,d₃} ⊗[𝒪_{d₃}] W) →ₗ[𝒪_{d₁}] T_{d₁,d₂,d₃} ⊗[𝒪_{d₃}] W`
is a linear equivalence. -/
noncomputable def flagTateComponentSliceEquiv
    {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃)
    (K : DimSubgroup r d₃) (W : Type*) [AddCommGroup W] [Module (RationalBorelRing K.1) W] :
    let _ : Algebra (DimBorelProduct r d₁) (FlagBorelRing r (dimFlagPair h₁₂)) :=
      (dimToFlagBorel (by simp : d₁ ∈ (dimFlagPair h₁₂).1)).toAlgebra
    let _ : Algebra (DimBorelProduct r d₂) (FlagBorelRing r (dimFlagPair h₁₂)) :=
      (dimToFlagBorel (by simp : d₂ ∈ (dimFlagPair h₁₂).1)).toAlgebra
    let _ : Algebra (DimBorelProduct r d₂) (FlagBorelRing r (dimFlagPair h₂₃)) :=
      (dimToFlagBorel (by simp : d₂ ∈ (dimFlagPair h₂₃).1)).toAlgebra
    let _ : Algebra (DimBorelProduct r d₃) (FlagBorelRing r (dimFlagPair h₂₃)) :=
      (dimToFlagBorel (by simp : d₃ ∈ (dimFlagPair h₂₃).1)).toAlgebra
    let _ : Algebra (DimBorelProduct r d₁) (FlagBorelRing r (dimFlagTriple h₁₂ h₂₃)) :=
      (dimToFlagBorel (by simp : d₁ ∈ (dimFlagTriple h₁₂ h₂₃).1)).toAlgebra
    let _ : Algebra (DimBorelProduct r d₃) (FlagBorelRing r (dimFlagTriple h₁₂ h₂₃)) :=
      (dimToFlagBorel (by simp : d₃ ∈ (dimFlagTriple h₁₂ h₂₃).1)).toAlgebra
    let _ : SMulCommClass (DimBorelProduct r d₁) (DimBorelProduct r d₂)
        (FlagTateRing r (dimFlagPair h₁₂)) :=
      ⟨fun _ _ _ ↦ by simp only [Algebra.smul_def, mul_left_comm]⟩
    let _ : SMulCommClass (DimBorelProduct r d₂) (DimBorelProduct r d₃)
        (FlagTateRing r (dimFlagPair h₂₃)) :=
      ⟨fun _ _ _ ↦ by simp only [Algebra.smul_def, mul_left_comm]⟩
    let _ : SMulCommClass (DimBorelProduct r d₁) (DimBorelProduct r d₃)
        (FlagTateRing r (dimFlagTriple h₁₂ h₂₃)) :=
      ⟨fun _ _ _ ↦ by simp only [Algebra.smul_def, mul_left_comm]⟩
    let _ : Module (DimBorelProduct r d₃) W := Module.compHom W (dimBorelEval K).toRingHom
    (FlagTateRing r (dimFlagPair h₁₂) ⊗[DimBorelProduct r d₂]
        (FlagTateRing r (dimFlagPair h₂₃) ⊗[DimBorelProduct r d₃] W)) ≃ₗ[DimBorelProduct r d₁]
      (FlagTateRing r (dimFlagTriple h₁₂ h₂₃) ⊗[DimBorelProduct r d₃] W) := by
  intro _ _ _ _ _ _ _ _ _ _
  let _ : Algebra (DimBorelProduct r d₂) (FlagBorelRing r (dimFlagTriple h₁₂ h₂₃)) :=
    (dimToFlagBorel (by simp : d₂ ∈ (dimFlagTriple h₁₂ h₂₃).1)).toAlgebra
  let _ : SMulCommClass (DimBorelProduct r d₂) (DimBorelProduct r d₃)
      (FlagTateRing r (dimFlagTriple h₁₂ h₂₃)) :=
    ⟨fun _ _ _ ↦ by simp only [Algebra.smul_def, mul_left_comm]⟩
  have hf212 : ∀ y : DimBorelProduct r d₂,
      (flagTateMap (pairLeft_subset_triple h₁₂ h₂₃)).toRingHom
          (algebraMap (DimBorelProduct r d₂) (FlagTateRing r (dimFlagPair h₁₂)) y) =
        algebraMap (DimBorelProduct r d₂) (FlagTateRing r (dimFlagTriple h₁₂ h₂₃)) y :=
    fun y ↦ AlgHom.congr_fun (dimToFlagTate_comp (by simp : d₂ ∈ (dimFlagPair h₁₂).1) _) y
  have hf223 : ∀ y : DimBorelProduct r d₂,
      (flagTateMap (pairRight_subset_triple h₁₂ h₂₃)).toRingHom
          (algebraMap (DimBorelProduct r d₂) (FlagTateRing r (dimFlagPair h₂₃)) y) =
        algebraMap (DimBorelProduct r d₂) (FlagTateRing r (dimFlagTriple h₁₂ h₂₃)) y :=
    fun y ↦ AlgHom.congr_fun (dimToFlagTate_comp (by simp : d₂ ∈ (dimFlagPair h₂₃).1) _) y
  let hq := sliceCocycleQuot
    (flagEulerSubmonoid r (dimFlagPair h₁₂))
    (flagEulerSubmonoid r (dimFlagPair h₂₃))
    (flagEulerSubmonoid r (dimFlagTriple h₁₂ h₂₃))
    (flagBorelInflation (pairLeft_subset_triple h₁₂ h₂₃)).toRingHom
    (flagBorelInflation (pairRight_subset_triple h₁₂ h₂₃)).toRingHom
    (flagTateMap (pairLeft_subset_triple h₁₂ h₂₃)).toRingHom
    (flagTateMap (pairRight_subset_triple h₁₂ h₂₃)).toRingHom
    (flagTateMap_algebraMap (pairLeft_subset_triple h₁₂ h₂₃))
    (flagTateMap_algebraMap (pairRight_subset_triple h₁₂ h₂₃))
    (fun z ↦ AlgHom.congr_fun (dimToFlagBorel_comp (by simp : d₃ ∈ (dimFlagPair h₂₃).1) _) z)
    (flagEulerSubmonoid_triple_factor h₁₂ h₂₃)
    (dimBorelIdempotent K) (dimBorelIdempotent_mul_self K)
    (sliceRhoA h₂₃ K) (sliceRhoC h₁₂ h₂₃ K)
    (sliceRhoA_slice h₂₃ K)
    (by
      have h := sliceRhoC_infl₂₃ h₁₂ h₂₃ K 1
      rw [map_one] at h
      exact h)
    (sliceRhoC_zero h₁₂ h₂₃ K)
    (sliceRhoC_add h₁₂ h₂₃ K)
    (sliceRhoC_mul h₁₂ h₂₃ K)
    (sliceRhoC_infl₁₂ h₁₂ h₂₃ K)
    (sliceRhoC_infl₂₃ h₁₂ h₂₃ K)
    (sliceRhoC_slice h₁₂ h₂₃ K)
    hf212 hf223
  exact sliceCocycleAbstractEquiv
    (flagTateMap (pairLeft_subset_triple h₁₂ h₂₃)).toRingHom
    (flagTateMap (pairRight_subset_triple h₁₂ h₂₃)).toRingHom
    (fun x ↦ AlgHom.congr_fun (dimToFlagTate_comp (by simp : d₁ ∈ (dimFlagPair h₁₂).1) _) x)
    hf212 hf223
    (fun z ↦ AlgHom.congr_fun (dimToFlagTate_comp (by simp : d₃ ∈ (dimFlagPair h₂₃).1) _) z)
    (dimBorelIdempotent K)
    (fun w ↦ by change (dimBorelEval K (dimBorelIdempotent K)) • w = w
                rw [dimBorelEval_apply, dimBorelIdempotent_self, one_smul])
    hq.1 hq.2.1 hq.2.2.1 hq.2.2.2

end FlagTateCocycle

/-! ### 3. Concrete Non-Vacuity Witness -/

private theorem flagTateCocycle_rankTwo_witness :
    let d₀ : Fin 3 := ⟨0, by omega⟩
    let d₁ : Fin 3 := ⟨1, by omega⟩
    let d₂ : Fin 3 := ⟨2, by omega⟩
    let h₀₁ : d₀ ≤ d₁ := by decide
    let h₁₂ : d₁ ≤ d₂ := by decide
    let S := dimFlagTriple h₀₁ h₁₂
    let K : DimSubgroup 2 d₂ := ⟨⊤, ClosedTorusSubgroup.dim_top 2⟩
    Function.Injective (algebraMap (FlagBorelRing 2 S) (FlagTateRing 2 S)) ∧
    (let _ : Algebra (DimBorelProduct 2 d₁) (FlagBorelRing 2 S) :=
      (dimToFlagBorel (by simp [S, d₀, d₁, d₂])).toAlgebra
    Module.Flat (DimBorelProduct 2 d₁) (FlagTateRing 2 S)) ∧
    Nonempty (let _ : Algebra (DimBorelProduct 2 d₀) (FlagBorelRing 2 (dimFlagPair h₀₁)) :=
        (dimToFlagBorel (by simp)).toAlgebra
      let _ : Algebra (DimBorelProduct 2 d₁) (FlagBorelRing 2 (dimFlagPair h₀₁)) :=
        (dimToFlagBorel (by simp)).toAlgebra
      let _ : Algebra (DimBorelProduct 2 d₁) (FlagBorelRing 2 (dimFlagPair h₁₂)) :=
        (dimToFlagBorel (by simp)).toAlgebra
      let _ : Algebra (DimBorelProduct 2 d₂) (FlagBorelRing 2 (dimFlagPair h₁₂)) :=
        (dimToFlagBorel (by simp)).toAlgebra
      let _ : Algebra (DimBorelProduct 2 d₀) (FlagBorelRing 2 S) :=
        (dimToFlagBorel (by simp [S])).toAlgebra
      let _ : Algebra (DimBorelProduct 2 d₂) (FlagBorelRing 2 S) :=
        (dimToFlagBorel (by simp [S])).toAlgebra
      let _ : SMulCommClass (DimBorelProduct 2 d₀) (DimBorelProduct 2 d₁)
          (FlagTateRing 2 (dimFlagPair h₀₁)) :=
        ⟨fun _ _ _ ↦ by rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
          mul_left_comm]⟩
      let _ : SMulCommClass (DimBorelProduct 2 d₁) (DimBorelProduct 2 d₂)
          (FlagTateRing 2 (dimFlagPair h₁₂)) :=
        ⟨fun _ _ _ ↦ by rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
          mul_left_comm]⟩
      let _ : SMulCommClass (DimBorelProduct 2 d₀) (DimBorelProduct 2 d₂)
          (FlagTateRing 2 S) :=
        ⟨fun _ _ _ ↦ by rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
          mul_left_comm]⟩
      let _ : Module (DimBorelProduct 2 d₂) (RationalBorelRing K.1) :=
        Module.compHom (RationalBorelRing K.1) (dimBorelEval K).toRingHom
      (FlagTateRing 2 (dimFlagPair h₀₁) ⊗[DimBorelProduct 2 d₁]
          (FlagTateRing 2 (dimFlagPair h₁₂) ⊗[DimBorelProduct 2 d₂] RationalBorelRing K.1))
        ≃ₗ[DimBorelProduct 2 d₀]
        (FlagTateRing 2 S ⊗[DimBorelProduct 2 d₂] RationalBorelRing K.1)) := by
  intro d₀ d₁ d₂ h₀₁ h₁₂ S K
  exact ⟨flagTate_algebraMap_injective 2 S,
    flagTate_flat (by simp [S, d₀, d₁, d₂]),
    ⟨flagTateComponentSliceEquiv h₀₁ h₁₂ K (RationalBorelRing K.1)⟩⟩

end FlagEuler

end

end PaperLib.AlgebraicTopology.GreenleesRationalTorus
