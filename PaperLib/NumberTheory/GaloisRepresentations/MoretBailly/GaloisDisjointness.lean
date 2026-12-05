module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.FieldTheory.Galois.Basic
public import TauCeti.FieldTheory.Galois.FiberProduct
public import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
public import TauCeti.RepresentationTheory.Subrepresentation

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.GroupTheory.Exponent
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.NumberTheory.Multiquadratic.Prime.Radicands

/-!
# Galois Disjointness, Composita, and Disjoint Base Change of Representations

For intermediate fields `E, K : IntermediateField F Ω` inside `Ω/F`, this module develops linear
disjointness, Galois compositum product decompositions, tower transitivity, minimal-subfield
avoidance, and preservation of Galois representation images and irreducibility under base change
(S. Lang, *Algebra*, Ch. VI, §1, L. Moret-Bailly, 1989, §1, and M. Harris, N. Shepherd-Barron,
and R. Taylor, 2010, §1):

1. **Natural irrationalities and Galois composita**: `baseChangeRestrictHom E K` is injective for
   normal `K/F`, and for finite Galois `K/F` (with `E/F` arbitrary), `E.LinearDisjoint K`,
   `E ⊓ K = ⊥`, bijectivity of `baseChangeRestrictHom E K` (`baseChangeRestrictEquiv`), and
   `IntermediateField.relfinrank E (E ⊔ K) = Module.finrank F K` are equivalent. For finite Galois
   `E/F` and `K/F`, these are also equivalent to `[E ⊔ K : F] = [E : F][K : F]`,
   `[E ⊔ K : K] = [E : F]`, and surjectivity of joint restriction (`compositumGalEquiv`).
2. **Coprime degrees, towers, and minimal subextensions**: coprime-degree disjointness, prime-degree
   dichotomy, tower transitivity, iterated composita, and `IsMinimalSubextension` avoidance.
3. **Disjoint base change of Galois representations**: `baseChangeHom` and `baseChangeRep` preserve
   `MonoidHom.range`, `Function.Surjective`, `Representation.IsIrreducible`, and `IsTrivial`.
4. **Classical witnesses and cubic sharpness over `ℚ`**: multiquadratic witnesses in `ℝ` and
   non-normal cubic fields `ℚ(∛2)`, `ℚ(ω∛2)` in `ℂ` with `E₁ ⊓ E₂ = ⊥` yet `¬ E₁.LinearDisjoint E₂`.

## Main declarations

* `baseChangeRestrictHom`, `baseChangeRestrictEquiv`, `compositumGalEquiv`,
  `linearDisjoint_iff_inf_eq_bot_right`, `galois_compositum_linearDisjoint_tfae`.
* `linearDisjoint_tower_iff`, `linearDisjoint_sup_of_linearDisjoint_sup`, `IsMinimalSubextension`,
  `inf_eq_bot_iff_avoids_isMinimalSubextension`, `linearDisjoint_iff_avoids_isMinimalSubextension`.
* `baseChangeHom`, `range_baseChangeHom_eq`, `baseChangeRep`, `isIrreducible_baseChangeRep_iff`.
* `compositumGalEquiv_sqrt_two_three`, `isIrreducible_baseChangeRep_sign_sqrt_two_three`,
  `exists_separable_cubic_inf_eq_bot_not_linearDisjoint`.
-/

@[expose] public section

open IntermediateField Polynomial
open scoped IntermediateField

namespace NumberTheory.GaloisRepresentations.GaloisDisjointness

/-! ### 1. Base-Change Galois Restriction and Natural Irrationalities -/

section BaseChangeStructure

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

/-- Canonical `E`-algebra structure on the compositum `↥(E ⊔ K)` induced by `E ≤ E ⊔ K`. -/
noncomputable scoped instance instAlgebraSupLeft (E K : IntermediateField F Ω) :
    Algebra E ↥(E ⊔ K) :=
  (IntermediateField.inclusion (le_sup_left : E ≤ E ⊔ K)).toAlgebra

/-- Canonical scalar tower `F → E → ↥(E ⊔ K)` on a compositum of intermediate fields. -/
scoped instance instIsScalarTowerSupLeft (E K : IntermediateField F Ω) :
    IsScalarTower F E ↥(E ⊔ K) :=
  IsScalarTower.of_algebraMap_eq' rfl

private lemma mem_sup_left' {E K : IntermediateField F Ω} {x : Ω} (hx : x ∈ E) : x ∈ E ⊔ K :=
  (le_sup_left : E ≤ E ⊔ K) hx

private lemma mem_sup_right' {E K : IntermediateField F Ω} {x : Ω} (hx : x ∈ K) : x ∈ E ⊔ K :=
  (le_sup_right : K ≤ E ⊔ K) hx

private def extendScalarsCarrierRingEquiv {E L : IntermediateField F Ω} (h : E ≤ L) :
    ↥L ≃+* ↥(IntermediateField.extendScalars h) where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private noncomputable def supExtendScalarsAlgEquiv (E K : IntermediateField F Ω) :
    ↥(E ⊔ K) ≃ₐ[E] ↥(IntermediateField.extendScalars (le_sup_left : E ≤ E ⊔ K)) :=
  { extendScalarsCarrierRingEquiv (le_sup_left : E ≤ E ⊔ K) with commutes' := fun _ ↦ rfl }

private def supValLinearMap (E K : IntermediateField F Ω) : ↥(E ⊔ K) →ₗ[E] Ω where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coe_sup_eq_span_of_isAlgebraic_right (E K : IntermediateField F Ω)
    [Algebra.IsAlgebraic F K] :
    ((E ⊔ K : IntermediateField F Ω) : Set Ω) = Submodule.span E (K : Set Ω) := by
  have hclosure : (Submonoid.closure (K : Set Ω) : Set Ω) ⊆ Submodule.span E (K : Set Ω) :=
    fun _ hy ↦ Submodule.subset_span
      ((Submonoid.closure_le (S := K.toSubalgebra.toSubmonoid)).mpr subset_rfl hy)
  have hext : E ⊔ K = (IntermediateField.adjoin E (K : Set Ω)).restrictScalars F := by
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.adjoin_self]
  rw [hext, IntermediateField.coe_restrictScalars, ← IntermediateField.coe_toSubalgebra,
    IntermediateField.adjoin_intermediateField_toSubalgebra_of_isAlgebraic E K (.inr inferInstance),
    ← Subalgebra.coe_toSubmodule, Algebra.adjoin_eq_span_of_subset E hclosure]

private theorem mem_span_basis_sup_right {E K : IntermediateField F Ω} [Algebra.IsAlgebraic F K]
    {ι : Type*} (b : Module.Basis ι F K) (z : ↥(E ⊔ K)) :
    z ∈ Submodule.span E
      (Set.range fun i : ι ↦ (⟨(b i : Ω), mem_sup_right' (b i).2⟩ : ↥(E ⊔ K))) := by
  have hz : (z : Ω) ∈ Submodule.span E (K : Set Ω) := by
    rw [← SetLike.mem_coe, ← coe_sup_eq_span_of_isAlgebraic_right E K]
    exact z.2
  let v : ι → ↥(E ⊔ K) := fun i ↦ ⟨(b i : Ω), mem_sup_right' (b i).2⟩
  have hKspan : (K : Set Ω) ⊆ (Submodule.map (supValLinearMap E K)
      (Submodule.span E (Set.range v)) : Set Ω) := fun x hx ↦ by
    have hmap := Submodule.mem_map_of_mem (f := K.val.toLinearMap) (b.mem_span (⟨x, hx⟩ : K))
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    have hsub : Submodule.span F (Set.range (K.val ∘ b)) ≤
        (Submodule.map (supValLinearMap E K)
          (Submodule.span E (Set.range v))).restrictScalars F := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨v i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
    exact hsub hmap
  obtain ⟨w, hw, hwz⟩ := Submodule.span_le.mpr hKspan hz
  exact Subtype.ext hwz ▸ hw

/-- When `K/F` is finite-dimensional, `↥(E ⊔ K)` is module-finite over `E` for every `E/F`. -/
scoped instance instModuleFiniteSupRight (E K : IntermediateField F Ω)
    [FiniteDimensional F K] : Module.Finite E ↥(E ⊔ K) := by
  have _ : FiniteDimensional E ↥(IntermediateField.adjoin E (K : Set Ω)) :=
    Module.rank_lt_aleph0_iff.mp
      ((IntermediateField.adjoin_rank_le_of_isAlgebraic_right E K).trans_lt
        (Module.rank_lt_aleph0 F K))
  have heq : IntermediateField.extendScalars (le_sup_left : E ≤ E ⊔ K) =
      IntermediateField.adjoin E (K : Set Ω) :=
    IntermediateField.restrictScalars_injective F (by
      rw [IntermediateField.extendScalars_restrictScalars,
        IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.adjoin_self])
  exact ((supExtendScalarsAlgEquiv E K).trans
    (IntermediateField.equivOfEq heq)).symm.toLinearEquiv.finiteDimensional

/-- When `K/F` is finite Galois, `↥(E ⊔ K)` is Galois over `E` for every `E/F`. -/
scoped instance instIsGaloisSupRight (E K : IntermediateField F Ω)
    [IsGalois F K] [FiniteDimensional F K] : IsGalois E ↥(E ⊔ K) := by
  let K' : IntermediateField F ↥(E ⊔ K) := K.restrict (le_sup_right : K ≤ E ⊔ K)
  let E' : IntermediateField F ↥(E ⊔ K) := E.restrict (le_sup_left : E ≤ E ⊔ K)
  let eK : K ≃ₐ[F] ↥K' := IntermediateField.restrictAlgEquiv (le_sup_right : K ≤ E ⊔ K)
  have _ : IsGalois F K' := IsGalois.of_algEquiv eK
  have _ : FiniteDimensional F K' := eK.toLinearEquiv.finiteDimensional
  have htop : K' ⊔ E' = ⊤ := by
    rw [← IntermediateField.lift_inj, IntermediateField.lift_top, IntermediateField.lift_sup,
      IntermediateField.lift_restrict, IntermediateField.lift_restrict, sup_comm]
  have _ : IsGalois E' ↥(E ⊔ K) := IsGalois.sup_right K' E' htop
  apply IsGalois.of_fixedField_eq_bot E ↥(E ⊔ K)
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  rw [IntermediateField.mem_fixedField_iff] at hx
  have hfixed' : ∀ τ : Gal(↥(E ⊔ K)/E'), τ x = x := fun τ ↦ by
    let σ : Gal(↥(E ⊔ K)/E) := AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) fun y ↦
      τ.commutes ⟨⟨y.1, mem_sup_left' y.2⟩, (IntermediateField.mem_restrict _ _).mpr y.2⟩
    exact hx σ (Subgroup.mem_top σ)
  obtain ⟨y', hy'⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E') x).mpr hfixed'
  exact IntermediateField.mem_bot.mpr
    ⟨⟨y'.1.1, (IntermediateField.mem_restrict _ _).mp y'.2⟩, hy'⟩

/-- Canonical base-change restriction homomorphism `Gal(↥(E ⊔ K)/E) →* Gal(K/F)`. -/
noncomputable def baseChangeRestrictHom (E K : IntermediateField F Ω) [Normal F K] :
    Gal(↥(E ⊔ K)/E) →* Gal(K/F) :=
  ((IntermediateField.inclusion (le_sup_right : K ≤ E ⊔ K)).restrictNormalHom).comp
    (AlgEquiv.restrictScalarsHom F)

theorem baseChangeRestrictHom_def (E K : IntermediateField F Ω) [Normal F K] :
    baseChangeRestrictHom E K =
      ((IntermediateField.inclusion (le_sup_right : K ≤ E ⊔ K)).restrictNormalHom).comp
        (AlgEquiv.restrictScalarsHom F) := rfl

@[scoped simp]
theorem coe_baseChangeRestrictHom_apply (E K : IntermediateField F Ω) [Normal F K]
    (σ : Gal(↥(E ⊔ K)/E)) (x : K) :
    ((baseChangeRestrictHom E K σ x : K) : Ω) =
      ((σ (IntermediateField.inclusion (le_sup_right : K ≤ E ⊔ K) x) : ↥(E ⊔ K)) : Ω) :=
  congrArg Subtype.val
    ((IntermediateField.inclusion (le_sup_right : K ≤ E ⊔ K)).restrictNormalHom_commutes
      (AlgEquiv.restrictScalarsHom F σ) x)

/-- Base-change restriction `Gal(↥(E ⊔ K)/E) →* Gal(K/F)` is always injective. -/
theorem baseChangeRestrictHom_injective (E K : IntermediateField F Ω) [Normal F K] :
    Function.Injective (baseChangeRestrictHom E K) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have hfix : AlgEquiv.restrictScalars F σ ∈
      (E.restrict (le_sup_left : E ≤ E ⊔ K) ⊔
        K.restrict (le_sup_right : K ≤ E ⊔ K)).fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf,
      IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun z hz ↦ σ.commutes ⟨z.1, (IntermediateField.mem_restrict _ _).mp hz⟩, fun z hz ↦ ?_⟩
    have hcomm := coe_baseChangeRestrictHom_apply E K σ
      ⟨z.1, (IntermediateField.mem_restrict _ _).mp hz⟩
    rw [hσ, AlgEquiv.one_apply] at hcomm
    exact Subtype.ext hcomm.symm
  have htop : E.restrict (le_sup_left : E ≤ E ⊔ K) ⊔ K.restrict (le_sup_right : K ≤ E ⊔ K) = ⊤ := by
    rw [← IntermediateField.lift_inj, IntermediateField.lift_top, IntermediateField.lift_sup,
      IntermediateField.lift_restrict, IntermediateField.lift_restrict]
  rw [htop, IntermediateField.fixingSubgroup_top, Subgroup.mem_bot] at hfix
  exact AlgEquiv.restrictScalars_injective F hfix

/-- If `K/F` is finite Galois and `E ⊓ K = ⊥`, then `baseChangeRestrictHom E K` is surjective
without any finiteness or normality assumption on `E/F`. -/
theorem surjective_baseChangeRestrictHom_of_inf_eq_bot {E K : IntermediateField F Ω}
    [IsGalois F K] [FiniteDimensional F K] (h : E ⊓ K = ⊥) :
    Function.Surjective (baseChangeRestrictHom E K) := by
  rw [← MonoidHom.range_eq_top]
  suffices hbot : IntermediateField.fixedField (baseChangeRestrictHom E K).range = ⊥ by
    rw [← IntermediateField.fixingSubgroup_fixedField (baseChangeRestrictHom E K).range,
      hbot, IntermediateField.fixingSubgroup_bot]
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  rw [IntermediateField.mem_fixedField_iff] at hx
  let x' : ↥(E ⊔ K) := IntermediateField.inclusion (le_sup_right : K ≤ E ⊔ K) x
  have hfix : ∀ φ : Gal(↥(E ⊔ K)/E), φ x' = x' := fun φ ↦ Subtype.ext
    ((coe_baseChangeRestrictHom_apply E K φ x).symm.trans
      (congrArg Subtype.val (hx (baseChangeRestrictHom E K φ) ⟨φ, rfl⟩)))
  obtain ⟨y, hy⟩ := (IsGalois.mem_range_algebraMap_iff_fixed x').mpr hfix
  have hmem : (x : Ω) ∈ (⊥ : IntermediateField F Ω) :=
    h ▸ IntermediateField.mem_inf.mpr ⟨congrArg Subtype.val hy ▸ y.2, x.2⟩
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
  exact IntermediateField.mem_bot.mpr ⟨c, Subtype.ext hc⟩

/-- **Theorem on Natural Irrationalities**: if `K/F` is finite Galois and `E/F` is an arbitrary
intermediate extension with `E ⊓ K = ⊥`, then `E` and `K` are linearly disjoint over `F`. -/
theorem linearDisjoint_of_inf_eq_bot_right {E K : IntermediateField F Ω}
    [IsGalois F K] [FiniteDimensional F K] (h : E ⊓ K = ⊥) : E.LinearDisjoint K := by
  have hbij : Function.Bijective (baseChangeRestrictHom E K) :=
    ⟨baseChangeRestrictHom_injective E K, surjective_baseChangeRestrictHom_of_inf_eq_bot h⟩
  have hfinrank : Module.finrank E ↥(E ⊔ K) = Module.finrank F K := by
    rw [← IsGalois.card_aut_eq_finrank E ↥(E ⊔ K), ← IsGalois.card_aut_eq_finrank F K]
    exact Nat.card_congr (Equiv.ofBijective (baseChangeRestrictHom E K) hbij)
  let b : Module.Basis (Fin (Module.finrank F K)) F K := Module.finBasis F K
  let v : Fin (Module.finrank F K) → ↥(E ⊔ K) := fun i ↦ ⟨(b i : Ω), mem_sup_right' (b i).2⟩
  have htop : (⊤ : Submodule E ↥(E ⊔ K)) ≤ Submodule.span E (Set.range v) :=
    fun z _ ↦ mem_span_basis_sup_right b z
  have hcard : Fintype.card (Fin (Module.finrank F K)) = Module.finrank E ↥(E ⊔ K) :=
    (Fintype.card_fin _).trans hfinrank.symm
  have hli_v : LinearIndependent E v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop hcard
  exact IntermediateField.LinearDisjoint.of_basis_right b
    (hli_v.map' (supValLinearMap E K) (LinearMap.ker_eq_bot.mpr fun _ _ hxy ↦ Subtype.ext hxy))

/-- When `K/F` is finite Galois, `E.LinearDisjoint K ↔ E ⊓ K = ⊥` for any `E/F`. -/
theorem linearDisjoint_iff_inf_eq_bot_right {E K : IntermediateField F Ω}
    [IsGalois F K] [FiniteDimensional F K] : E.LinearDisjoint K ↔ E ⊓ K = ⊥ :=
  ⟨IntermediateField.LinearDisjoint.inf_eq_bot, linearDisjoint_of_inf_eq_bot_right⟩

/-- When `K/F` is finite Galois, `baseChangeRestrictHom E K` is surjective iff `E ⊓ K = ⊥`. -/
theorem surjective_baseChangeRestrictHom_iff_inf_eq_bot {E K : IntermediateField F Ω}
    [IsGalois F K] [FiniteDimensional F K] :
    Function.Surjective (baseChangeRestrictHom E K) ↔ E ⊓ K = ⊥ := by
  refine ⟨fun hsurj ↦ eq_bot_iff.mpr fun x hx ↦ ?_, surjective_baseChangeRestrictHom_of_inf_eq_bot⟩
  rw [IntermediateField.mem_inf] at hx
  have hfixK : ∀ τ : Gal(K/F), τ ⟨x, hx.2⟩ = ⟨x, hx.2⟩ := fun τ ↦ by
    obtain ⟨σ, rfl⟩ := hsurj τ
    exact Subtype.ext ((coe_baseChangeRestrictHom_apply E K σ ⟨x, hx.2⟩).trans
      (congrArg Subtype.val (σ.commutes ⟨x, hx.1⟩)))
  obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (⟨x, hx.2⟩ : K)).mpr hfixK
  exact IntermediateField.mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩

/-- For finite Galois `K/F`, `baseChangeRestrictHom E K` is surjective iff `E.LinearDisjoint K`. -/
theorem surjective_baseChangeRestrictHom_iff_linearDisjoint {E K : IntermediateField F Ω}
    [IsGalois F K] [FiniteDimensional F K] :
    Function.Surjective (baseChangeRestrictHom E K) ↔ E.LinearDisjoint K := by
  rw [surjective_baseChangeRestrictHom_iff_inf_eq_bot, linearDisjoint_iff_inf_eq_bot_right]

/-- For finite Galois `K/F`, `baseChangeRestrictHom E K` is bijective iff `E.LinearDisjoint K`. -/
theorem bijective_baseChangeRestrictHom_iff_linearDisjoint {E K : IntermediateField F Ω}
    [IsGalois F K] [FiniteDimensional F K] :
    Function.Bijective (baseChangeRestrictHom E K) ↔ E.LinearDisjoint K := by
  rw [Function.Bijective, and_iff_right (baseChangeRestrictHom_injective E K),
    surjective_baseChangeRestrictHom_iff_linearDisjoint]

/-- When `K/F` is finite Galois, `[E ⊔ K : E] = [K : F]` iff `E.LinearDisjoint K`. -/
theorem relfinrank_sup_left_eq_finrank_iff_linearDisjoint {E K : IntermediateField F Ω}
    [IsGalois F K] [FiniteDimensional F K] :
    IntermediateField.relfinrank E (E ⊔ K) = Module.finrank F K ↔ E.LinearDisjoint K := by
  have hrel : IntermediateField.relfinrank E (E ⊔ K) = Module.finrank E ↥(E ⊔ K) :=
    (IntermediateField.relfinrank_eq_finrank_of_le (le_sup_left : E ≤ E ⊔ K)).trans
      (supExtendScalarsAlgEquiv E K).symm.toLinearEquiv.finrank_eq
  rw [hrel]
  refine ⟨fun hdeg ↦ ?_, fun hdisj ↦ ?_⟩
  · rw [← bijective_baseChangeRestrictHom_iff_linearDisjoint]
    have hcard : Nat.card Gal(↥(E ⊔ K)/E) = Nat.card Gal(K/F) := by
      rw [IsGalois.card_aut_eq_finrank E ↥(E ⊔ K), IsGalois.card_aut_eq_finrank F K, hdeg]
    have _ : Fintype Gal(↥(E ⊔ K)/E) := Fintype.ofFinite Gal(↥(E ⊔ K)/E)
    have _ : Fintype Gal(K/F) := Fintype.ofFinite Gal(K/F)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
    exact (Fintype.bijective_iff_injective_and_card (baseChangeRestrictHom E K)).mpr
      ⟨baseChangeRestrictHom_injective E K, hcard⟩
  · rw [← IsGalois.card_aut_eq_finrank E ↥(E ⊔ K), ← IsGalois.card_aut_eq_finrank F K]
    exact Nat.card_congr
      (Equiv.ofBijective _ (bijective_baseChangeRestrictHom_iff_linearDisjoint.mpr hdisj))

/-- **Natural Irrationalities Isomorphism**: when `K/F` is finite Galois and `E.LinearDisjoint K`,
restriction induces a group isomorphism `Gal(↥(E ⊔ K)/E) ≃* Gal(K/F)`. -/
noncomputable def baseChangeRestrictEquiv (E K : IntermediateField F Ω)
    [IsGalois F K] [FiniteDimensional F K] (h : E.LinearDisjoint K) :
    Gal(↥(E ⊔ K)/E) ≃* Gal(K/F) :=
  MulEquiv.ofBijective (baseChangeRestrictHom E K)
    ((bijective_baseChangeRestrictHom_iff_linearDisjoint).mpr h)

@[scoped simp]
theorem baseChangeRestrictEquiv_apply (E K : IntermediateField F Ω)
    [IsGalois F K] [FiniteDimensional F K] (h : E.LinearDisjoint K) (σ : Gal(↥(E ⊔ K)/E)) :
    baseChangeRestrictEquiv E K h σ = baseChangeRestrictHom E K σ := rfl

theorem baseChangeRestrictEquiv_symm_comp_apply (E K : IntermediateField F Ω)
    [IsGalois F K] [FiniteDimensional F K] (h : E.LinearDisjoint K) (τ : Gal(K/F)) :
    baseChangeRestrictHom E K ((baseChangeRestrictEquiv E K h).symm τ) = τ :=
  (baseChangeRestrictEquiv E K h).apply_symm_apply τ

end BaseChangeStructure

/-! ### 2. Galois Compositum Degree and Product Equivalences -/

section CompositumEquivalences

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

/-- Finite extensions `E/F` and `K/F` are linearly disjoint iff `[E ⊔ K : F] = [E : F][K : F]`. -/
theorem linearDisjoint_iff_finrank_sup_eq_mul (E K : IntermediateField F Ω)
    [FiniteDimensional F E] [FiniteDimensional F K] :
    E.LinearDisjoint K ↔ Module.finrank F ↥(E ⊔ K) = Module.finrank F E * Module.finrank F K :=
  ⟨IntermediateField.LinearDisjoint.finrank_sup, IntermediateField.LinearDisjoint.of_finrank_sup⟩

/-- Two finite extensions `E/F` and `K/F` are linearly disjoint iff `[E ⊔ K : K] = [E : F]`. -/
theorem linearDisjoint_iff_relfinrank_sup_right_eq (E K : IntermediateField F Ω)
    [FiniteDimensional F E] [FiniteDimensional F K] :
    E.LinearDisjoint K ↔ IntermediateField.relfinrank K (E ⊔ K) = Module.finrank F E := by
  rw [linearDisjoint_iff_finrank_sup_eq_mul]
  have hmul := IntermediateField.finrank_bot_mul_relfinrank (le_sup_right : K ≤ E ⊔ K)
  refine ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left Module.finrank_pos (by rw [hmul, h, mul_comm]),
    fun h ↦ by rw [← hmul, h, mul_comm]⟩

/-- Two finite extensions `E/F` and `K/F` are linearly disjoint iff `[E ⊔ K : E] = [K : F]`. -/
theorem linearDisjoint_iff_relfinrank_sup_left_eq (E K : IntermediateField F Ω)
    [FiniteDimensional F E] [FiniteDimensional F K] :
    E.LinearDisjoint K ↔ IntermediateField.relfinrank E (E ⊔ K) = Module.finrank F K := by
  rw [IntermediateField.linearDisjoint_comm, sup_comm]
  exact linearDisjoint_iff_relfinrank_sup_right_eq K E

/-- Equivalent characterizations of linear disjointness for finite Galois `E/F` and finite `K/F`. -/
theorem galois_left_linearDisjoint_tfae (E K : IntermediateField F Ω)
    [IsGalois F E] [FiniteDimensional F E] [FiniteDimensional F K] :
    List.TFAE [E.LinearDisjoint K, E ⊓ K = ⊥,
      Module.finrank F ↥(E ⊔ K) = Module.finrank F E * Module.finrank F K,
      IntermediateField.relfinrank K (E ⊔ K) = Module.finrank F E,
      IntermediateField.relfinrank E (E ⊔ K) = Module.finrank F K,
      Function.Bijective (baseChangeRestrictHom K E)] := by
  tfae_have 1 ↔ 2 := IntermediateField.LinearDisjoint.iff_inf_eq_bot
  tfae_have 1 ↔ 3 := linearDisjoint_iff_finrank_sup_eq_mul E K
  tfae_have 1 ↔ 4 := linearDisjoint_iff_relfinrank_sup_right_eq E K
  tfae_have 1 ↔ 5 := linearDisjoint_iff_relfinrank_sup_left_eq E K
  tfae_have 6 ↔ 1 := by
    rw [bijective_baseChangeRestrictHom_iff_linearDisjoint, IntermediateField.linearDisjoint_comm]
  tfae_finish

/-- For finite Galois `E/F` and `K/F`, joint restriction `restrictNormalHomSupProd E K` is
surjective if and only if `E ⊓ K = ⊥`. -/
theorem surjective_restrictNormalHomSupProd_iff_inf_eq_bot (E K : IntermediateField F Ω)
    [IsGalois F E] [IsGalois F K] [FiniteDimensional F E] [FiniteDimensional F K] :
    Function.Surjective (IntermediateField.restrictNormalHomSupProd E K) ↔ E ⊓ K = ⊥ := by
  let _ : Algebra E ↥(E ⊔ K) := (IntermediateField.inclusion le_sup_left).toAlgebra
  let _ : Algebra K ↥(E ⊔ K) := (IntermediateField.inclusion le_sup_right).toAlgebra
  have _ : IsGalois F ↥(E ⊔ K) := ⟨⟩
  have hsurj := AlgEquiv.restrictNormalHom_prod_restrictNormalHom_surjective_iff
    (F := F) (E := ↥(E ⊔ K)) (K₁ := E) (K₂ := K)
  have hprod : ((AlgEquiv.restrictNormalHom (F := F) (K₁ := ↥(E ⊔ K)) E).prod
      (AlgEquiv.restrictNormalHom (F := F) (K₁ := ↥(E ⊔ K)) K)) =
      IntermediateField.restrictNormalHomSupProd E K := MonoidHom.ext fun _ ↦ Prod.ext rfl rfl
  rw [hprod] at hsurj
  refine hsurj.trans ?_
  change E.restrict (le_sup_left : E ≤ E ⊔ K) ⊓ K.restrict (le_sup_right : K ≤ E ⊔ K) = ⊥ ↔
    E ⊓ K = ⊥
  rw [← IntermediateField.lift_inj, IntermediateField.lift_inf, IntermediateField.lift_bot,
    IntermediateField.lift_restrict, IntermediateField.lift_restrict]

/-- For finite Galois `E/F` and `K/F`, joint restriction is surjective iff `E.LinearDisjoint K`. -/
theorem surjective_restrictNormalHomSupProd_iff_linearDisjoint (E K : IntermediateField F Ω)
    [IsGalois F E] [IsGalois F K] [FiniteDimensional F E] [FiniteDimensional F K] :
    Function.Surjective (IntermediateField.restrictNormalHomSupProd E K) ↔ E.LinearDisjoint K := by
  rw [surjective_restrictNormalHomSupProd_iff_inf_eq_bot,
    IntermediateField.LinearDisjoint.iff_inf_eq_bot]

/-- For finite Galois `E/F` and `K/F`, joint restriction is bijective iff `E.LinearDisjoint K`. -/
theorem bijective_restrictNormalHomSupProd_iff_linearDisjoint (E K : IntermediateField F Ω)
    [IsGalois F E] [IsGalois F K] [FiniteDimensional F E] [FiniteDimensional F K] :
    Function.Bijective (IntermediateField.restrictNormalHomSupProd E K) ↔ E.LinearDisjoint K := by
  rw [Function.Bijective, and_iff_right (IntermediateField.restrictNormalHomSupProd_injective E K),
    surjective_restrictNormalHomSupProd_iff_linearDisjoint]

/-- **Galois Compositum Product Isomorphism**: for linearly disjoint finite Galois extensions `E/F`
and `K/F`, joint restriction gives `Gal(↥(E ⊔ K)/F) ≃* Gal(E/F) × Gal(K/F)`. -/
noncomputable def compositumGalEquiv (E K : IntermediateField F Ω)
    [IsGalois F E] [IsGalois F K] [FiniteDimensional F E] [FiniteDimensional F K]
    (h : E.LinearDisjoint K) : Gal(↥(E ⊔ K)/F) ≃* Gal(E/F) × Gal(K/F) :=
  MulEquiv.ofBijective (IntermediateField.restrictNormalHomSupProd E K)
    ((bijective_restrictNormalHomSupProd_iff_linearDisjoint E K).mpr h)

@[scoped simp]
theorem compositumGalEquiv_apply (E K : IntermediateField F Ω)
    [IsGalois F E] [IsGalois F K] [FiniteDimensional F E] [FiniteDimensional F K]
    (h : E.LinearDisjoint K) (σ : Gal(↥(E ⊔ K)/F)) :
    compositumGalEquiv E K h σ = IntermediateField.restrictNormalHomSupProd E K σ := rfl

/-- Viewing `σ ∈ Gal(↥(E ⊔ K)/E)` inside `Gal(↥(E ⊔ K)/F)` maps under `compositumGalEquiv` to
`(1, baseChangeRestrictHom E K σ)`. -/
theorem compositumGalEquiv_restrictScalarsHom_apply (E K : IntermediateField F Ω)
    [IsGalois F E] [IsGalois F K] [FiniteDimensional F E] [FiniteDimensional F K]
    (h : E.LinearDisjoint K) (σ : Gal(↥(E ⊔ K)/E)) :
    compositumGalEquiv E K h (AlgEquiv.restrictScalarsHom F σ) =
      (1, baseChangeRestrictHom E K σ) := by
  let _ : Algebra K ↥(E ⊔ K) := (IntermediateField.inclusion (le_sup_right : K ≤ E ⊔ K)).toAlgebra
  have _ : IsScalarTower F K ↥(E ⊔ K) := IsScalarTower.of_algebraMap_eq' rfl
  refine Prod.ext (AlgEquiv.ext fun x ↦ Subtype.ext ?_) (AlgEquiv.ext fun x ↦ Subtype.ext ?_)
  · exact (congrArg Subtype.val (AlgEquiv.restrictNormal_commutes
      (AlgEquiv.restrictScalarsHom F σ) E x)).trans (congrArg Subtype.val (σ.commutes x))
  · exact (congrArg Subtype.val (AlgEquiv.restrictNormal_commutes (K₁ := ↥(E ⊔ K))
      (AlgEquiv.restrictScalarsHom F σ) K x)).trans (coe_baseChangeRestrictHom_apply E K σ x).symm

/-- **Full Galois Compositum Disjointness Equivalence** for finite Galois `E/F` and `K/F`. -/
theorem galois_compositum_linearDisjoint_tfae (E K : IntermediateField F Ω)
    [IsGalois F E] [IsGalois F K] [FiniteDimensional F E] [FiniteDimensional F K] :
    List.TFAE [E.LinearDisjoint K, E ⊓ K = ⊥,
      Module.finrank F ↥(E ⊔ K) = Module.finrank F E * Module.finrank F K,
      IntermediateField.relfinrank K (E ⊔ K) = Module.finrank F E,
      IntermediateField.relfinrank E (E ⊔ K) = Module.finrank F K,
      Function.Surjective (IntermediateField.restrictNormalHomSupProd E K),
      Function.Bijective (baseChangeRestrictHom E K)] := by
  tfae_have 1 ↔ 2 := IntermediateField.LinearDisjoint.iff_inf_eq_bot
  tfae_have 1 ↔ 3 := linearDisjoint_iff_finrank_sup_eq_mul E K
  tfae_have 1 ↔ 4 := linearDisjoint_iff_relfinrank_sup_right_eq E K
  tfae_have 1 ↔ 5 := linearDisjoint_iff_relfinrank_sup_left_eq E K
  tfae_have 6 ↔ 1 := surjective_restrictNormalHomSupProd_iff_linearDisjoint E K
  tfae_have 7 ↔ 1 := bijective_baseChangeRestrictHom_iff_linearDisjoint
  tfae_finish

end CompositumEquivalences

/-! ### 3. Coprime Degrees, Tower Transitivity, Composita, and Minimal-Subfield Avoidance -/

section TowersCoprimeAndMinimalSubfields

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

/-- **Automatic linear disjointness for coprime degrees**: finite extensions of coprime degrees are
linearly disjoint, meet trivially in `F`, and multiply degrees in their compositum. -/
theorem linearDisjoint_and_finrank_of_coprime (E K : IntermediateField F Ω)
    [FiniteDimensional F E] [FiniteDimensional F K]
    (hcop : Nat.Coprime (Module.finrank F E) (Module.finrank F K)) :
    E.LinearDisjoint K ∧ E ⊓ K = ⊥ ∧
      Module.finrank F ↥(E ⊔ K) = Module.finrank F E * Module.finrank F K ∧
      IntermediateField.relfinrank K (E ⊔ K) = Module.finrank F E := by
  have hdisj : E.LinearDisjoint K := IntermediateField.LinearDisjoint.of_finrank_coprime hcop
  exact ⟨hdisj, hdisj.inf_eq_bot, hdisj.finrank_sup,
    (linearDisjoint_iff_relfinrank_sup_right_eq E K).mp hdisj⟩

/-- For finite Galois `K/F` and `E/F` of coprime `finrank`, `baseChangeRestrictHom E K` is
bijective without requiring `E/F` to be normal. -/
theorem bijective_baseChangeRestrictHom_of_coprime (E K : IntermediateField F Ω)
    [IsGalois F K] [FiniteDimensional F K]
    (hcop : Nat.Coprime (Module.finrank F E) (Module.finrank F K)) :
    Function.Bijective (baseChangeRestrictHom E K) :=
  (bijective_baseChangeRestrictHom_iff_linearDisjoint).mpr
    (IntermediateField.LinearDisjoint.of_finrank_coprime hcop)

/-- **Prime-degree dichotomy**: if `K/F` is finite Galois of prime degree and `E/F` is any
intermediate extension, then either `K ≤ E` or `E.LinearDisjoint K`. -/
theorem le_or_linearDisjoint_of_finrank_prime (E K : IntermediateField F Ω)
    [IsGalois F K] [FiniteDimensional F K] (hp : (Module.finrank F K).Prime) :
    K ≤ E ∨ E.LinearDisjoint K := by
  rcases hp.eq_one_or_self_of_dvd _ (IntermediateField.finrank_dvd_of_le_right inf_le_right) with
    h1 | hself
  · exact .inr (linearDisjoint_iff_inf_eq_bot_right.mpr
      (IntermediateField.finrank_eq_one_iff.mp h1))
  · exact .inl (IntermediateField.eq_of_le_of_finrank_eq inf_le_right hself ▸ inf_le_left)

/-- Reverse tower transitivity of linear disjointness (requiring no algebraicity hypothesis). -/
theorem linearDisjoint_of_tower {E₁ E₂ K : IntermediateField F Ω} (h₁₂ : E₁ ≤ E₂)
    (h₁ : E₁.LinearDisjoint K)
    (h₂ : (IntermediateField.extendScalars h₁₂).LinearDisjoint
      (IntermediateField.extendScalars (le_sup_left : E₁ ≤ E₁ ⊔ K))) :
    E₂.LinearDisjoint K := by
  let γ := Module.Basis.ofVectorSpace F K
  let γ' : Module.Basis.ofVectorSpaceIndex F K →
      ↥(IntermediateField.extendScalars (le_sup_left : E₁ ≤ E₁ ⊔ K)) :=
    fun i ↦ extendScalarsCarrierRingEquiv (le_sup_left : E₁ ≤ E₁ ⊔ K)
      ⟨(γ i : Ω), mem_sup_right' (γ i).2⟩
  let valMap : ↥(IntermediateField.extendScalars (le_sup_left : E₁ ≤ E₁ ⊔ K)) →ₗ[E₁] Ω :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hli_sub : LinearIndependent E₁ γ' :=
    LinearIndependent.of_comp valMap (h₁.linearIndependent_right γ.linearIndependent)
  let e := (extendScalarsCarrierRingEquiv h₁₂).symm
  exact IntermediateField.LinearDisjoint.of_basis_right γ
    ((h₂.linearIndependent_right hli_sub).map_of_surjective_injective e.toRingHom
      (AddMonoidHom.id Ω) e.surjective (fun _ hm ↦ hm) (fun _ _ ↦ rfl))

/-- **Tower Transitivity of Linear Disjointness**: for `E₁ ≤ E₂` and `K/F` algebraic,
`E₂.LinearDisjoint K` iff `E₁.LinearDisjoint K` and `E₂` is linearly disjoint from `E₁ ⊔ K` over
`E₁`. -/
theorem linearDisjoint_tower_iff {E₁ E₂ K : IntermediateField F Ω} (h₁₂ : E₁ ≤ E₂)
    [Algebra.IsAlgebraic F K] :
    E₂.LinearDisjoint K ↔
      E₁.LinearDisjoint K ∧
        (IntermediateField.extendScalars h₁₂).LinearDisjoint
          (IntermediateField.extendScalars (le_sup_left : E₁ ≤ E₁ ⊔ K)) := by
  refine ⟨fun h ↦ ⟨h.of_le_left h₁₂, ?_⟩, fun ⟨h₁, h₂⟩ ↦ linearDisjoint_of_tower h₁₂ h₁ h₂⟩
  let β₀ := Module.Basis.ofVectorSpace E₁ (IntermediateField.extendScalars h₁₂)
  let valMap : ↥(IntermediateField.extendScalars h₁₂) →ₗ[E₁] Ω :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hβ : LinearIndependent E₁ (fun i ↦ (β₀ i : Ω)) :=
    β₀.linearIndependent.map' valMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hβ' : LinearIndependent ↥(K ⊔ E₁) (fun i ↦ (β₀ i : Ω)) :=
    h.symm.linearIndependent_sup_of_isAlgebraic_left h₁₂
      (fun i ↦ ((extendScalarsCarrierRingEquiv h₁₂).symm (β₀ i)).2) hβ
  let e : ↥(K ⊔ E₁) ≃+* ↥(IntermediateField.extendScalars (le_sup_left : E₁ ≤ E₁ ⊔ K)) :=
    (IntermediateField.equivOfEq (sup_comm K E₁)).toRingEquiv.trans
      (supExtendScalarsAlgEquiv E₁ K).toRingEquiv
  exact IntermediateField.LinearDisjoint.of_basis_left β₀
    (hβ'.map_of_surjective_injective e (AddMonoidHom.id Ω) e.surjective (fun _ hm ↦ hm)
      (fun _ _ ↦ rfl))

/-- Tower characterization of linear disjointness of a compositum `E₁ ⊔ E₂` with algebraic `K/F`. -/
theorem linearDisjoint_sup_left_iff (E₁ E₂ K : IntermediateField F Ω) [Algebra.IsAlgebraic F K] :
    (E₁ ⊔ E₂).LinearDisjoint K ↔
      E₁.LinearDisjoint K ∧
        (IntermediateField.extendScalars (le_sup_left : E₁ ≤ E₁ ⊔ E₂)).LinearDisjoint
          (IntermediateField.extendScalars (le_sup_left : E₁ ≤ E₁ ⊔ K)) :=
  linearDisjoint_tower_iff (le_sup_left : E₁ ≤ E₁ ⊔ E₂)

/-- **Stability under Iterated Composita**: if `E₁.LinearDisjoint K` and
`E₂.LinearDisjoint ↥(E₁ ⊔ K)` with `E₂/F` algebraic, then `(E₁ ⊔ E₂).LinearDisjoint K` and
`E₁.LinearDisjoint E₂`. -/
theorem linearDisjoint_sup_of_linearDisjoint_sup {E₁ E₂ K : IntermediateField F Ω}
    [Algebra.IsAlgebraic F E₂] (h₁ : E₁.LinearDisjoint K) (h₂ : E₂.LinearDisjoint ↥(E₁ ⊔ K)) :
    (E₁ ⊔ E₂).LinearDisjoint K ∧ E₁.LinearDisjoint E₂ := by
  have hE₁₂ : E₁.LinearDisjoint E₂ := (h₂.of_le_right (le_sup_left : E₁ ≤ E₁ ⊔ K)).symm
  refine ⟨?_, hE₁₂⟩
  apply linearDisjoint_of_tower (le_sup_left : E₁ ≤ E₁ ⊔ E₂) h₁
  let β := Module.Basis.ofVectorSpace F E₂
  let e₁₂ := supExtendScalarsAlgEquiv E₁ E₂
  let w : Module.Basis.ofVectorSpaceIndex F E₂ →
      ↥(IntermediateField.extendScalars (le_sup_left : E₁ ≤ E₁ ⊔ E₂)) :=
    fun i ↦ e₁₂ ⟨(β i : Ω), mem_sup_right' (β i).2⟩
  let valMap : ↥(IntermediateField.extendScalars (le_sup_left : E₁ ≤ E₁ ⊔ E₂)) →ₗ[E₁] Ω :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hspan : (⊤ : Submodule E₁ ↥(IntermediateField.extendScalars (le_sup_left : E₁ ≤ E₁ ⊔ E₂))) ≤
      Submodule.span E₁ (Set.range w) := fun z _ ↦ by
    let f := e₁₂.toLinearEquiv.toLinearMap
    have hmap := Submodule.mem_map_of_mem (f := f)
      (mem_span_basis_sup_right (E := E₁) β (e₁₂.symm z))
    have hfz : f (e₁₂.symm z) = z := e₁₂.apply_symm_apply z
    have hfw : (f ∘ fun i ↦ (⟨(β i : Ω), mem_sup_right' (β i).2⟩ : ↥(E₁ ⊔ E₂))) = w := rfl
    rw [hfz, Submodule.map_span, ← Set.range_comp, hfw] at hmap
    exact hmap
  have hli_E₁ : LinearIndependent E₁ w :=
    LinearIndependent.of_comp valMap (hE₁₂.linearIndependent_right β.linearIndependent)
  let bE₁ := Module.Basis.mk hli_E₁ hspan
  have hfun : ((IntermediateField.extendScalars (le_sup_left : E₁ ≤ E₁ ⊔ E₂)).val ∘ bE₁) =
      E₂.val ∘ β := by
    ext i
    simp [bE₁, w, e₁₂, supExtendScalarsAlgEquiv, extendScalarsCarrierRingEquiv]
  let e := (supExtendScalarsAlgEquiv E₁ K).toRingEquiv
  refine IntermediateField.LinearDisjoint.of_basis_left bE₁ ?_
  rw [hfun]
  exact (h₂.linearIndependent_left β.linearIndependent).map_of_surjective_injective e
    (AddMonoidHom.id Ω) e.surjective (fun _ hm ↦ hm) (fun _ _ ↦ rfl)

/-- An intermediate field `M` of `Ω/F` is a **minimal nontrivial subextension** if `⊥ < M` and no
intermediate field lies strictly between `⊥` and `M`. -/
def IsMinimalSubextension (M : IntermediateField F Ω) : Prop :=
  ⊥ < M ∧ ∀ N : IntermediateField F Ω, ⊥ < N → N ≤ M → N = M

theorem isMinimalSubextension_def (M : IntermediateField F Ω) :
    IsMinimalSubextension M ↔ ⊥ < M ∧ ∀ N : IntermediateField F Ω, ⊥ < N → N ≤ M → N = M :=
  Iff.rfl

@[scoped simp]
theorem not_isMinimalSubextension_bot : ¬ IsMinimalSubextension (⊥ : IntermediateField F Ω) :=
  fun h ↦ lt_irrefl ⊥ h.1

/-- Every intermediate field `M` of prime degree over `F` is a minimal nontrivial subextension. -/
theorem isMinimalSubextension_of_finrank_prime {M : IntermediateField F Ω}
    (hp : (Module.finrank F M).Prime) : IsMinimalSubextension M := by
  have _ : FiniteDimensional F M := FiniteDimensional.of_finrank_pos hp.pos
  refine ⟨bot_le.lt_of_ne fun hbot ↦ Nat.not_prime_one
    (by rwa [← hbot, IntermediateField.finrank_bot] at hp), fun N hNbot hNM ↦ ?_⟩
  rcases hp.eq_one_or_self_of_dvd _ (IntermediateField.finrank_dvd_of_le_right hNM) with h1 | hself
  · exact False.elim (hNbot.ne' (IntermediateField.finrank_eq_one_iff.mp h1))
  · exact IntermediateField.eq_of_le_of_finrank_eq hNM hself

/-- Every nontrivial finite-dimensional intermediate field `N` (`⊥ < N`) contains a minimal
nontrivial subextension `M ≤ N`. -/
theorem exists_isMinimalSubextension_le {N : IntermediateField F Ω} [FiniteDimensional F N]
    (hN : ⊥ < N) : ∃ M : IntermediateField F Ω, M ≤ N ∧ IsMinimalSubextension M := by
  classical
  have hex : ∃ d : ℕ, ∃ M : IntermediateField F Ω, ⊥ < M ∧ M ≤ N ∧ Module.finrank F M = d :=
    ⟨Module.finrank F N, N, hN, le_rfl, rfl⟩
  obtain ⟨M, hMbot, hMN, hMd₀⟩ := Nat.find_spec hex
  refine ⟨M, hMN, hMbot, fun L hLbot hLM ↦ ?_⟩
  have _ : FiniteDimensional F M :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hMN).toLinearMap
      (IntermediateField.inclusion hMN).injective
  have hle₁ : Module.finrank F M ≤ Module.finrank F L :=
    hMd₀ ▸ Nat.find_min' hex ⟨L, hLbot, hLM.trans hMN, rfl⟩
  exact IntermediateField.eq_of_le_of_finrank_eq hLM
    (le_antisymm (IntermediateField.finrank_le_of_le_right hLM) hle₁)

/-- **Minimal-Subfield Avoidance Criterion (intersection form)**: for finite `K/F` and any `E/F`,
`E ⊓ K = ⊥` iff `E` contains no minimal nontrivial subextension `M ≤ K`. -/
theorem inf_eq_bot_iff_avoids_isMinimalSubextension (E K : IntermediateField F Ω)
    [FiniteDimensional F K] :
    E ⊓ K = ⊥ ↔ ∀ M : IntermediateField F Ω, IsMinimalSubextension M → M ≤ K → ¬ M ≤ E := by
  refine ⟨fun h M hM hMK hME ↦ hM.1.ne' (le_bot_iff.mp (h ▸ le_inf hME hMK)), fun havoid ↦ ?_⟩
  by_contra hne
  have _ : FiniteDimensional F ↥(E ⊓ K) :=
    FiniteDimensional.of_injective
      (IntermediateField.inclusion (inf_le_right : E ⊓ K ≤ K)).toLinearMap
      (IntermediateField.inclusion (inf_le_right : E ⊓ K ≤ K)).injective
  obtain ⟨M, hMle, hMmin⟩ := exists_isMinimalSubextension_le (bot_le.lt_of_ne (Ne.symm hne))
  exact havoid M hMmin (hMle.trans inf_le_right) (hMle.trans inf_le_left)

/-- **Minimal-Subfield Avoidance Criterion (Galois linear disjointness form)**: for finite Galois
`E/F` and finite `K/F`, `E.LinearDisjoint K` iff `E` contains no minimal nontrivial subextension
`M ≤ K`. -/
theorem linearDisjoint_iff_avoids_isMinimalSubextension (E K : IntermediateField F Ω)
    [IsGalois F E] [FiniteDimensional F E] [FiniteDimensional F K] :
    E.LinearDisjoint K ↔
      ∀ M : IntermediateField F Ω, IsMinimalSubextension M → M ≤ K → ¬ M ≤ E := by
  rw [IntermediateField.LinearDisjoint.iff_inf_eq_bot,
    inf_eq_bot_iff_avoids_isMinimalSubextension]

/-- Dual minimal-subfield avoidance criterion when `K/F` is finite Galois and `E/F` is arbitrary. -/
theorem linearDisjoint_iff_avoids_isMinimalSubextension_right (E K : IntermediateField F Ω)
    [IsGalois F K] [FiniteDimensional F K] :
    E.LinearDisjoint K ↔
      ∀ M : IntermediateField F Ω, IsMinimalSubextension M → M ≤ K → ¬ M ≤ E := by
  rw [linearDisjoint_iff_inf_eq_bot_right, inf_eq_bot_iff_avoids_isMinimalSubextension]

end TowersCoprimeAndMinimalSubfields

/-! ### 4. Disjoint Base Change of Residual Galois Images and Representations -/

section RepresentationBaseChange

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

/-- Base change of a Galois group homomorphism `ρ : Gal(K/F) →* G` along `E/F` inside `Ω`. -/
noncomputable def baseChangeHom (E : IntermediateField F Ω) {K : IntermediateField F Ω}
    [Normal F K] {G : Type*} [Monoid G] (ρ : Gal(K/F) →* G) : Gal(↥(E ⊔ K)/E) →* G :=
  ρ.comp (baseChangeRestrictHom E K)

theorem baseChangeHom_def (E : IntermediateField F Ω) {K : IntermediateField F Ω}
    [Normal F K] {G : Type*} [Monoid G] (ρ : Gal(K/F) →* G) :
    baseChangeHom E ρ = ρ.comp (baseChangeRestrictHom E K) := rfl

@[scoped simp]
theorem baseChangeHom_apply (E : IntermediateField F Ω) {K : IntermediateField F Ω}
    [Normal F K] {G : Type*} [Monoid G] (ρ : Gal(K/F) →* G) (σ : Gal(↥(E ⊔ K)/E)) :
    baseChangeHom E ρ σ = ρ (baseChangeRestrictHom E K σ) := rfl

@[simp]
theorem baseChangeHom_one (E K : IntermediateField F Ω) [Normal F K] (G : Type*) [Monoid G] :
    baseChangeHom E (1 : Gal(K/F) →* G) = 1 := MonoidHom.ext fun _ ↦ rfl

@[simp]
theorem baseChangeHom_comp (E : IntermediateField F Ω) {K : IntermediateField F Ω}
    [Normal F K] {G H : Type*} [Monoid G] [Monoid H] (ψ : G →* H) (ρ : Gal(K/F) →* G) :
    baseChangeHom E (ψ.comp ρ) = ψ.comp (baseChangeHom E ρ) := rfl

/-- Base change can only shrink the image subgroup of a Galois homomorphism. -/
theorem range_baseChangeHom_le (E : IntermediateField F Ω) {K : IntermediateField F Ω}
    [Normal F K] {G : Type*} [Group G] (ρ : Gal(K/F) →* G) :
    (baseChangeHom E ρ).range ≤ ρ.range := by
  rintro _ ⟨σ, rfl⟩
  exact ⟨baseChangeRestrictHom E K σ, rfl⟩

/-- **Exact Preservation of Galois Image Under Linearly Disjoint Base Change**: if `K/F` is finite
Galois and `E.LinearDisjoint K`, then `(baseChangeHom E ρ).range = ρ.range`. -/
theorem range_baseChangeHom_eq {E K : IntermediateField F Ω}
    [IsGalois F K] [FiniteDimensional F K] {G : Type*} [Group G]
    (ρ : Gal(K/F) →* G) (h : E.LinearDisjoint K) : (baseChangeHom E ρ).range = ρ.range := by
  refine le_antisymm (range_baseChangeHom_le E ρ) ?_
  rintro _ ⟨τ, rfl⟩
  obtain ⟨σ, rfl⟩ := (surjective_baseChangeRestrictHom_iff_linearDisjoint).mpr h τ
  exact ⟨σ, rfl⟩

/-- For injective `ρ`, `(baseChangeHom E ρ).range = ρ.range ↔ E.LinearDisjoint K`. -/
theorem range_baseChangeHom_eq_iff_linearDisjoint_of_injective {E K : IntermediateField F Ω}
    [IsGalois F K] [FiniteDimensional F K] {G : Type*} [Group G]
    {ρ : Gal(K/F) →* G} (hρ : Function.Injective ρ) :
    (baseChangeHom E ρ).range = ρ.range ↔ E.LinearDisjoint K := by
  refine ⟨fun hrange ↦ surjective_baseChangeRestrictHom_iff_linearDisjoint.mp fun τ ↦ ?_,
    range_baseChangeHom_eq ρ⟩
  obtain ⟨σ, hσ⟩ : ρ τ ∈ (baseChangeHom E ρ).range := hrange ▸ ⟨τ, rfl⟩
  exact ⟨σ, hρ hσ⟩

/-- Under `E.LinearDisjoint K`, `baseChangeHom E ρ` is surjective iff `ρ` is surjective. -/
theorem surjective_baseChangeHom_iff {E K : IntermediateField F Ω}
    [IsGalois F K] [FiniteDimensional F K] {G : Type*} [Monoid G]
    (ρ : Gal(K/F) →* G) (h : E.LinearDisjoint K) :
    Function.Surjective (baseChangeHom E ρ) ↔ Function.Surjective ρ := by
  refine ⟨fun hcomp g ↦ ?_,
    fun hρ ↦ hρ.comp ((surjective_baseChangeRestrictHom_iff_linearDisjoint).mpr h)⟩
  obtain ⟨σ, hσ⟩ := hcomp g
  exact ⟨baseChangeRestrictHom E K σ, hσ⟩

/-- Base change of a linear Galois representation `ρ : Representation k Gal(K/F) V` along `E/F`. -/
noncomputable def baseChangeRep (E : IntermediateField F Ω) {K : IntermediateField F Ω}
    [Normal F K] {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (ρ : Representation k Gal(K/F) V) : Representation k Gal(↥(E ⊔ K)/E) V :=
  ρ.comp (baseChangeRestrictHom E K)

theorem baseChangeRep_def (E : IntermediateField F Ω) {K : IntermediateField F Ω}
    [Normal F K] {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (ρ : Representation k Gal(K/F) V) :
    baseChangeRep E ρ = ρ.comp (baseChangeRestrictHom E K) := rfl

@[scoped simp]
theorem baseChangeRep_apply (E : IntermediateField F Ω) {K : IntermediateField F Ω}
    [Normal F K] {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (ρ : Representation k Gal(K/F) V) (σ : Gal(↥(E ⊔ K)/E)) (v : V) :
    baseChangeRep E ρ σ v = ρ (baseChangeRestrictHom E K σ) v := rfl

@[simp]
theorem baseChangeRep_trivial (E K : IntermediateField F Ω) [Normal F K]
    (k V : Type*) [CommSemiring k] [AddCommMonoid V] [Module k V] :
    baseChangeRep E (Representation.trivial k Gal(K/F) V) =
      Representation.trivial k Gal(↥(E ⊔ K)/E) V :=
  MonoidHom.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

@[simp]
theorem baseChangeRep_prod (E : IntermediateField F Ω) {K : IntermediateField F Ω}
    [Normal F K] {k V W : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    [AddCommMonoid W] [Module k W]
    (ρ₁ : Representation k Gal(K/F) V) (ρ₂ : Representation k Gal(K/F) W) :
    baseChangeRep E (ρ₁.prod ρ₂) = (baseChangeRep E ρ₁).prod (baseChangeRep E ρ₂) :=
  MonoidHom.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

/-- **Preservation of Irreducibility Under Linearly Disjoint Base Change**: under
`E.LinearDisjoint K`, `baseChangeRep E ρ` is irreducible over `k` iff `ρ` is irreducible. -/
theorem isIrreducible_baseChangeRep_iff {E K : IntermediateField F Ω}
    [IsGalois F K] [FiniteDimensional F K] {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (ρ : Representation k Gal(K/F) V) (h : E.LinearDisjoint K) :
    Representation.IsIrreducible (baseChangeRep E ρ) ↔ Representation.IsIrreducible ρ :=
  MonoidHom.isIrreducible_comp_surjective_iff (baseChangeRestrictHom E K)
    ((surjective_baseChangeRestrictHom_iff_linearDisjoint).mpr h) ρ

/-- Preservation of irreducibility under base change by an extension of coprime `finrank`. -/
theorem isIrreducible_baseChangeRep_iff_of_coprime {E K : IntermediateField F Ω}
    [IsGalois F K] [FiniteDimensional F K]
    {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (ρ : Representation k Gal(K/F) V)
    (hcop : Nat.Coprime (Module.finrank F E) (Module.finrank F K)) :
    Representation.IsIrreducible (baseChangeRep E ρ) ↔ Representation.IsIrreducible ρ :=
  isIrreducible_baseChangeRep_iff ρ (IntermediateField.LinearDisjoint.of_finrank_coprime hcop)

/-- Under `E.LinearDisjoint K`, `baseChangeRep E ρ` is trivial iff `ρ` is trivial. -/
theorem isTrivial_baseChangeRep_iff {E K : IntermediateField F Ω}
    [IsGalois F K] [FiniteDimensional F K] {k V : Type*} [CommSemiring k] [AddCommMonoid V]
    [Module k V] (ρ : Representation k Gal(K/F) V) (h : E.LinearDisjoint K) :
    (baseChangeRep E ρ).IsTrivial ↔ ρ.IsTrivial := by
  have hsurj := (surjective_baseChangeRestrictHom_iff_linearDisjoint).mpr h
  refine ⟨fun htriv ↦ ⟨fun τ ↦ ?_⟩, fun htriv ↦ ⟨fun σ ↦ htriv.out (baseChangeRestrictHom E K σ)⟩⟩
  obtain ⟨σ, rfl⟩ := hsurj τ
  exact htriv.out σ

end RepresentationBaseChange

/-! ### 5. Classical Witnesses Over `ℚ` and Cubic Sharpness Counterexample -/

section ConcreteWitnessesAndSharpness

private theorem finrank_adjoin_sqrt_prime_nat {p : ℕ} (hp : p.Prime) :
    Module.finrank ℚ (ℚ⟮Real.sqrt (p : ℝ)⟯ : IntermediateField ℚ ℝ) = 2 := by
  have h := TauCeti.Multiquadratic.finrank_adjoin_sqrt_primes
    (fun _ : Unit ↦ p) (fun _ ↦ hp) (Function.injective_of_subsingleton _)
  have hset : (Set.range fun _ : Unit ↦ (Real.sqrt (p : ℝ) : ℝ)) = {Real.sqrt (p : ℝ)} := by
    ext x
    simp
  rw [hset] at h
  simpa using h

private theorem finrank_adjoin_sqrt_two :
    Module.finrank ℚ (ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) = 2 := by
  simpa using finrank_adjoin_sqrt_prime_nat Nat.prime_two

private theorem finrank_adjoin_sqrt_three :
    Module.finrank ℚ (ℚ⟮Real.sqrt 3⟯ : IntermediateField ℚ ℝ) = 2 := by
  simpa using finrank_adjoin_sqrt_prime_nat Nat.prime_three

private theorem finrank_adjoin_sqrt_five :
    Module.finrank ℚ (ℚ⟮Real.sqrt 5⟯ : IntermediateField ℚ ℝ) = 2 := by
  simpa using finrank_adjoin_sqrt_prime_nat Nat.prime_five

private theorem isGalois_of_finrank_eq_two {E : IntermediateField ℚ ℝ}
    (h : Module.finrank ℚ E = 2) : IsGalois ℚ E := by
  have _ : Algebra.IsQuadraticExtension ℚ E := ⟨h⟩
  exact Algebra.IsQuadraticExtension.isGalois ℚ E

private theorem sup_adjoin_sqrt_eq_pair (a b : ℝ) :
    (ℚ⟮a⟯ : IntermediateField ℚ ℝ) ⊔ ℚ⟮b⟯ = IntermediateField.adjoin ℚ {a, b} := by
  rw [← IntermediateField.adjoin_union, Set.singleton_union]

private theorem finrank_sup_sqrt_two_three :
    Module.finrank ℚ ↥((ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) ⊔ ℚ⟮Real.sqrt 3⟯) = 4 := by
  rw [sup_adjoin_sqrt_eq_pair]
  exact TauCeti.Multiquadratic.finrank_adjoin_sqrt_two_three

private theorem finrank_sup_sqrt_two_five :
    Module.finrank ℚ ↥((ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) ⊔ ℚ⟮Real.sqrt 5⟯) = 4 := by
  have h := TauCeti.Multiquadratic.finrank_adjoin_sqrt_primes ![2, 5] (by decide) (by decide)
  have hset : (Set.range fun i : Fin 2 ↦ Real.sqrt (((![2, 5] : Fin 2 → ℕ) i : ℝ))) =
      {Real.sqrt 2, Real.sqrt 5} := by
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  rw [sup_adjoin_sqrt_eq_pair, ← hset, h]
  simp

/-- `ℚ(√2)` inside `ℝ` is a minimal nontrivial subextension over `ℚ`. -/
theorem isMinimalSubextension_adjoin_sqrt_two :
    IsMinimalSubextension (ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) :=
  isMinimalSubextension_of_finrank_prime (finrank_adjoin_sqrt_two.symm ▸ Nat.prime_two)

/-- `ℚ(√3)` inside `ℝ` is a minimal nontrivial subextension over `ℚ`. -/
theorem isMinimalSubextension_adjoin_sqrt_three :
    IsMinimalSubextension (ℚ⟮Real.sqrt 3⟯ : IntermediateField ℚ ℝ) :=
  isMinimalSubextension_of_finrank_prime (finrank_adjoin_sqrt_three.symm ▸ Nat.prime_two)

/-- The biquadratic field `ℚ(√2, √3)` inside `ℝ` is not a minimal subextension over `ℚ`. -/
theorem not_isMinimalSubextension_sup_sqrt_two_three :
    ¬ IsMinimalSubextension
      ((ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) ⊔ ℚ⟮Real.sqrt 3⟯) := by
  intro hmin
  have heq := hmin.2 ℚ⟮Real.sqrt 2⟯ isMinimalSubextension_adjoin_sqrt_two.1 le_sup_left
  have hdeg := congrArg (fun L : IntermediateField ℚ ℝ ↦ Module.finrank ℚ L) heq
  rw [finrank_adjoin_sqrt_two, finrank_sup_sqrt_two_three] at hdeg
  omega

/-- Concrete biquadratic disjointness witness for `ℚ(√2)` and `ℚ(√3)` inside `ℝ`. -/
theorem linearDisjoint_adjoin_sqrt_two_three :
    (ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ).LinearDisjoint
        (ℚ⟮Real.sqrt 3⟯ : IntermediateField ℚ ℝ) ∧
      (ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) ⊓ ℚ⟮Real.sqrt 3⟯ = ⊥ ∧
      Module.finrank ℚ ↥((ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) ⊔ ℚ⟮Real.sqrt 3⟯) = 4 ∧
      IntermediateField.relfinrank (ℚ⟮Real.sqrt 3⟯ : IntermediateField ℚ ℝ)
        (ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯) = 2 := by
  have _ := FiniteDimensional.of_finrank_eq_succ finrank_adjoin_sqrt_two
  have _ := FiniteDimensional.of_finrank_eq_succ finrank_adjoin_sqrt_three
  have hdisj : (ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ).LinearDisjoint
      (ℚ⟮Real.sqrt 3⟯ : IntermediateField ℚ ℝ) := by
    apply IntermediateField.LinearDisjoint.of_finrank_sup
    rw [finrank_sup_sqrt_two_three, finrank_adjoin_sqrt_two, finrank_adjoin_sqrt_three]
  refine ⟨hdisj, hdisj.inf_eq_bot, finrank_sup_sqrt_two_three, ?_⟩
  rw [(linearDisjoint_iff_relfinrank_sup_right_eq _ _).mp hdisj, finrank_adjoin_sqrt_two]

/-- Second concrete biquadratic disjointness witness for `ℚ(√2)` and `ℚ(√5)` inside `ℝ`. -/
theorem linearDisjoint_adjoin_sqrt_two_five :
    (ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ).LinearDisjoint
        (ℚ⟮Real.sqrt 5⟯ : IntermediateField ℚ ℝ) ∧
      (ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) ⊓ ℚ⟮Real.sqrt 5⟯ = ⊥ ∧
      Module.finrank ℚ ↥((ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) ⊔ ℚ⟮Real.sqrt 5⟯) = 4 := by
  have _ := FiniteDimensional.of_finrank_eq_succ finrank_adjoin_sqrt_two
  have _ := FiniteDimensional.of_finrank_eq_succ finrank_adjoin_sqrt_five
  have hdisj : (ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ).LinearDisjoint
      (ℚ⟮Real.sqrt 5⟯ : IntermediateField ℚ ℝ) := by
    apply IntermediateField.LinearDisjoint.of_finrank_sup
    rw [finrank_sup_sqrt_two_five, finrank_adjoin_sqrt_two, finrank_adjoin_sqrt_five]
  exact ⟨hdisj, hdisj.inf_eq_bot, finrank_sup_sqrt_two_five⟩

/-- Concrete triquadratic tower witness: `ℚ(√2) ⊔ ℚ(√3)` and `ℚ(√5)` are linearly disjoint over `ℚ`
with compositum degree `8`. -/
theorem linearDisjoint_triquadratic_two_three_five :
    ((ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) ⊔ ℚ⟮Real.sqrt 3⟯).LinearDisjoint
      (ℚ⟮Real.sqrt 5⟯ : IntermediateField ℚ ℝ) ∧
      Module.finrank ℚ
        ↥(((ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) ⊔ ℚ⟮Real.sqrt 3⟯) ⊔ ℚ⟮Real.sqrt 5⟯) = 8 := by
  have _ := FiniteDimensional.of_finrank_eq_succ finrank_sup_sqrt_two_three
  have _ := FiniteDimensional.of_finrank_eq_succ finrank_adjoin_sqrt_five
  have h8 : Module.finrank ℚ
      ↥(((ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) ⊔ ℚ⟮Real.sqrt 3⟯) ⊔ ℚ⟮Real.sqrt 5⟯) = 8 := by
    have hset : ((ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) ⊔ ℚ⟮Real.sqrt 3⟯) ⊔ ℚ⟮Real.sqrt 5⟯ =
        IntermediateField.adjoin ℚ
          (Set.range fun i : Fin 3 ↦ Real.sqrt (((![2, 3, 5] : Fin 3 → ℕ) i : ℝ))) := by
      rw [sup_adjoin_sqrt_eq_pair, ← IntermediateField.adjoin_union]
      congr 1
      ext x
      simp [Fin.exists_fin_succ, eq_comm, or_assoc, or_comm]
    rw [hset, TauCeti.Multiquadratic.finrank_adjoin_sqrt_primes ![2, 3, 5] (by decide) (by decide)]
    simp
  refine ⟨IntermediateField.LinearDisjoint.of_finrank_sup ?_, h8⟩
  rw [h8, finrank_sup_sqrt_two_three, finrank_adjoin_sqrt_five]

/-- Every real quadratic subfield `ℚ(√2)`, `ℚ(√3)`, `ℚ(√5)` is Galois over `ℚ`. -/
theorem normal_adjoin_sqrt_two_three_five :
    IsGalois ℚ (ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) ∧
      IsGalois ℚ (ℚ⟮Real.sqrt 3⟯ : IntermediateField ℚ ℝ) ∧
      IsGalois ℚ (ℚ⟮Real.sqrt 5⟯ : IntermediateField ℚ ℝ) :=
  ⟨isGalois_of_finrank_eq_two finrank_adjoin_sqrt_two,
    isGalois_of_finrank_eq_two finrank_adjoin_sqrt_three,
    isGalois_of_finrank_eq_two finrank_adjoin_sqrt_five⟩

private theorem compositum_biquadratic_gal_aux {E K : IntermediateField ℚ ℝ}
    (hE2 : Module.finrank ℚ E = 2) (hK2 : Module.finrank ℚ K = 2)
    (hdisj : E.LinearDisjoint K) :
    have _ : Normal ℚ K := (isGalois_of_finrank_eq_two hK2).to_normal
    Nonempty (Gal(↥(E ⊔ K)/ℚ) ≃* Gal(E/ℚ) × Gal(K/ℚ)) ∧
      IsKleinFour Gal(↥(E ⊔ K)/ℚ) ∧
      Nat.card Gal(↥(E ⊔ K)/E) = 2 ∧
      Function.Bijective (baseChangeRestrictHom E K) := by
  have _ : IsGalois ℚ E := isGalois_of_finrank_eq_two hE2
  have _ : IsGalois ℚ K := isGalois_of_finrank_eq_two hK2
  have _ : FiniteDimensional ℚ E := FiniteDimensional.of_finrank_eq_succ hE2
  have _ : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_eq_succ hK2
  have _ : Algebra.IsQuadraticExtension ℚ E := ⟨hE2⟩
  have _ : Algebra.IsQuadraticExtension ℚ K := ⟨hK2⟩
  let e := compositumGalEquiv E K hdisj
  let eBase := baseChangeRestrictEquiv E K hdisj
  have hcardE : Nat.card Gal(E/ℚ) = 2 := Algebra.IsQuadraticExtension.card_algEquiv_eq_two ℚ E
  have hcardK : Nat.card Gal(K/ℚ) = 2 := Algebra.IsQuadraticExtension.card_algEquiv_eq_two ℚ K
  refine ⟨⟨e⟩, ?_, ?_, (bijective_baseChangeRestrictHom_iff_linearDisjoint).mpr hdisj⟩
  · refine { card_four := ?_, exponent_two := ?_ }
    · rw [Nat.card_congr e.toEquiv, Nat.card_prod, hcardE, hcardK]
    · apply Nat.dvd_antisymm
      · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ e.injective ?_
        rw [map_pow, map_one, sq]
        exact Prod.ext (Algebra.IsQuadraticExtension.algEquiv_mul_self ℚ E (e g).1)
          (Algebra.IsQuadraticExtension.algEquiv_mul_self ℚ K (e g).2)
      · obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one ℚ E
        have hsq : (e.symm (σ, 1)) ^ 2 = 1 := e.injective (by
          rw [map_pow, map_one, MulEquiv.apply_symm_apply, sq]
          exact Prod.ext (Algebra.IsQuadraticExtension.algEquiv_mul_self ℚ E σ) (one_mul 1))
        have hne1 : e.symm (σ, 1) ≠ 1 := fun h1 ↦
          hσ (congrArg Prod.fst (by simpa using congrArg e h1 : (σ, (1 : Gal(K/ℚ))) = 1))
        have hord_eq : orderOf (e.symm (σ, 1)) = 2 :=
          (Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hsq)).resolve_left
            fun h1 ↦ hne1 (orderOf_eq_one_iff.mp h1)
        exact hord_eq ▸ Monoid.order_dvd_exponent (e.symm (σ, 1))
  · rw [Nat.card_congr eBase.toEquiv, hcardK]

/-- Producer 1 for `compositumGalEquiv` and `baseChangeRestrictEquiv` on `(ℚ(√2), ℚ(√3))`. -/
theorem compositumGalEquiv_sqrt_two_three :
    let E : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt 2⟯
    let K : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt 3⟯
    have _ : Normal ℚ K := normal_adjoin_sqrt_two_three_five.2.1.to_normal
    Nonempty (Gal(↥(E ⊔ K)/ℚ) ≃* Gal(E/ℚ) × Gal(K/ℚ)) ∧ IsKleinFour Gal(↥(E ⊔ K)/ℚ) ∧
      Nat.card Gal(↥(E ⊔ K)/E) = 2 ∧ Function.Bijective (baseChangeRestrictHom E K) :=
  compositum_biquadratic_gal_aux finrank_adjoin_sqrt_two finrank_adjoin_sqrt_three
    linearDisjoint_adjoin_sqrt_two_three.1

/-- Producer 2 for `compositumGalEquiv` and `baseChangeRestrictEquiv` on `(ℚ(√2), ℚ(√5))`. -/
theorem compositumGalEquiv_sqrt_two_five :
    let E : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt 2⟯
    let K : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt 5⟯
    have _ : Normal ℚ K := normal_adjoin_sqrt_two_three_five.2.2.to_normal
    Nonempty (Gal(↥(E ⊔ K)/ℚ) ≃* Gal(E/ℚ) × Gal(K/ℚ)) ∧ IsKleinFour Gal(↥(E ⊔ K)/ℚ) ∧
      Nat.card Gal(↥(E ⊔ K)/E) = 2 ∧ Function.Bijective (baseChangeRestrictHom E K) :=
  compositum_biquadratic_gal_aux finrank_adjoin_sqrt_two finrank_adjoin_sqrt_five
    linearDisjoint_adjoin_sqrt_two_five.1

/-- Self-base-change on `ℚ(√2)` is not surjective (`baseChangeRestrictHom` negative witness). -/
theorem not_surjective_baseChangeRestrictHom_self_sqrt_two :
    have _ : Normal ℚ (ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) :=
      normal_adjoin_sqrt_two_three_five.1.to_normal
    ¬ Function.Surjective
      (baseChangeRestrictHom (ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) ℚ⟮Real.sqrt 2⟯) := by
  intro _ hsurj
  have _ : IsGalois ℚ (ℚ⟮Real.sqrt 2⟯ : IntermediateField ℚ ℝ) :=
    normal_adjoin_sqrt_two_three_five.1
  have _ := FiniteDimensional.of_finrank_eq_succ finrank_adjoin_sqrt_two
  have hbot := (surjective_baseChangeRestrictHom_iff_inf_eq_bot).mp hsurj
  rw [inf_idem] at hbot
  exact isMinimalSubextension_adjoin_sqrt_two.1.ne' hbot

private def signRepOfUnitsHom {G : Type*} [Monoid G] (χ : G →* ℤˣ) : Representation ℚ G ℚ where
  toFun g := ((χ g : ℤ) : ℚ) • (1 : ℚ →ₗ[ℚ] ℚ)
  map_one' := by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ by simp [mul_assoc, mul_comm]

private theorem isIrreducible_signRepOfUnitsHom {G : Type*} [Group G] (χ : G →* ℤˣ) :
    Representation.IsIrreducible (signRepOfUnitsHom χ) :=
  { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
    eq_bot_or_eq_top := fun W ↦ (eq_bot_or_eq_top W.toSubmodule).imp
      (fun h ↦ Subrepresentation.toSubmodule_injective h)
      (fun h ↦ Subrepresentation.toSubmodule_injective h) }

private theorem baseChange_signRep_aux {E K : IntermediateField ℚ ℝ}
    (hK2 : Module.finrank ℚ K = 2) (hdisj : E.LinearDisjoint K) :
    have _ : Normal ℚ K := (isGalois_of_finrank_eq_two hK2).to_normal
    ∃ (χ : Gal(K/ℚ) →* ℤˣ) (ρ : Representation ℚ Gal(K/ℚ) ℚ),
      (baseChangeHom E χ).range = ⊤ ∧ Function.Surjective (baseChangeHom E χ) ∧
        Representation.IsIrreducible ρ ∧ Representation.IsIrreducible (baseChangeRep E ρ) ∧
        ¬ (baseChangeRep E ρ).IsTrivial := by
  have _ : IsGalois ℚ K := isGalois_of_finrank_eq_two hK2
  have _ := FiniteDimensional.of_finrank_eq_succ hK2
  have _ : Algebra.IsQuadraticExtension ℚ K := ⟨hK2⟩
  let χ := Algebra.IsQuadraticExtension.quadraticCharacter ℚ K
  have hχsurj : Function.Surjective χ := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one χ⟩
    · obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one ℚ K
      exact ⟨σ, (Algebra.IsQuadraticExtension.quadraticCharacter_eq_neg_one_iff ℚ K).mpr hσ⟩
  have hsurj := (surjective_baseChangeHom_iff χ hdisj).mpr hχsurj
  have hirr := isIrreducible_signRepOfUnitsHom χ
  refine ⟨χ, signRepOfUnitsHom χ, MonoidHom.range_eq_top.mpr hsurj, hsurj, hirr,
    (isIrreducible_baseChangeRep_iff (signRepOfUnitsHom χ) hdisj).mpr hirr, ?_⟩
  rw [isTrivial_baseChangeRep_iff _ hdisj]
  intro htriv
  obtain ⟨σ, hσ⟩ := hχsurj (-1)
  have hact := LinearMap.congr_fun (htriv.out σ) (1 : ℚ)
  simp [signRepOfUnitsHom, hσ] at hact
  norm_num at hact

/-- Concrete producer 1 for `baseChangeHom` and `baseChangeRep` on `(ℚ(√2), ℚ(√3))`. -/
theorem isIrreducible_baseChangeRep_sign_sqrt_two_three :
    let E : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt 2⟯
    let K : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt 3⟯
    have _ : Normal ℚ K := normal_adjoin_sqrt_two_three_five.2.1.to_normal
    ∃ (χ : Gal(K/ℚ) →* ℤˣ) (ρ : Representation ℚ Gal(K/ℚ) ℚ),
      (baseChangeHom E χ).range = ⊤ ∧ Function.Surjective (baseChangeHom E χ) ∧
        Representation.IsIrreducible ρ ∧ Representation.IsIrreducible (baseChangeRep E ρ) ∧
        ¬ (baseChangeRep E ρ).IsTrivial :=
  baseChange_signRep_aux finrank_adjoin_sqrt_three linearDisjoint_adjoin_sqrt_two_three.1

/-- Concrete producer 2 for `baseChangeHom` and `baseChangeRep` on `(ℚ(√2), ℚ(√5))`. -/
theorem isIrreducible_baseChangeRep_sign_sqrt_two_five :
    let E : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt 2⟯
    let K : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt 5⟯
    have _ : Normal ℚ K := normal_adjoin_sqrt_two_three_five.2.2.to_normal
    ∃ (χ : Gal(K/ℚ) →* ℤˣ) (ρ : Representation ℚ Gal(K/ℚ) ℚ),
      (baseChangeHom E χ).range = ⊤ ∧ Function.Surjective (baseChangeHom E χ) ∧
        Representation.IsIrreducible ρ ∧ Representation.IsIrreducible (baseChangeRep E ρ) ∧
        ¬ (baseChangeRep E ρ).IsTrivial :=
  baseChange_signRep_aux finrank_adjoin_sqrt_five linearDisjoint_adjoin_sqrt_two_five.1

/-! #### Sharpness Counterexample: Distinct Roots of `X^3 - 2` in `ℂ` -/

private noncomputable def realCbrtTwo : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)

private noncomputable def primitiveCubeRoot : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private theorem primitiveCubeRoot_cyclotomic :
    primitiveCubeRoot ^ 2 + primitiveCubeRoot + 1 = 0 := by
  apply Complex.ext
  · simp only [primitiveCubeRoot, sq, Complex.add_re, Complex.mul_re, Complex.one_re,
      Complex.zero_re]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [primitiveCubeRoot, sq, Complex.add_im, Complex.mul_im, Complex.one_im,
      Complex.zero_im]
    ring

private theorem finrank_adjoin_root_X_pow_three_sub_two {z : ℂ} (hz : z ^ 3 = 2) :
    Module.finrank ℚ (ℚ⟮z⟯ : IntermediateField ℚ ℂ) = 3 := by
  have haeval : Polynomial.aeval z (X ^ 3 - 2 : ℚ[X]) = 0 := by simp [map_ofNat, hz]
  have hmonic : (X ^ 3 - 2 : ℚ[X]).Monic := by monicity!
  have hmin : minpoly ℚ z = X ^ 3 - 2 :=
    (minpoly.eq_of_irreducible_of_monic TauCeti.irreducible_X_pow_three_sub_two haeval hmonic).symm
  rw [IntermediateField.adjoin.finrank ⟨X ^ 3 - 2, hmonic, haeval⟩, hmin]
  compute_degree!

private theorem im_eq_zero_of_mem_adjoin_realCbrtTwo {w : ℂ}
    (hw : w ∈ (ℚ⟮(realCbrtTwo : ℂ)⟯ : IntermediateField ℚ ℂ)) : w.im = 0 := by
  obtain ⟨r, rfl⟩ := (IntermediateField.adjoin_simple_le_iff.mpr ⟨realCbrtTwo, rfl⟩ :
    (ℚ⟮(realCbrtTwo : ℂ)⟯ : IntermediateField ℚ ℂ) ≤
      (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange) hw
  exact Complex.ofReal_im r

/-- **Sharpness of the Normality Hypothesis in Linear Disjointness**: the two separable cubic
intermediate fields `E₁ = ℚ(∛2)` and `E₂ = ℚ(ω∛2)` inside `ℂ` have prime degree `3`, satisfy
`E₁ ≠ E₂` and `E₁ ⊓ E₂ = ⊥`, yet have compositum degree `6 < 9 = 3 * 3`, so `¬ E₁.LinearDisjoint E₂`
and neither extension is normal over `ℚ`. -/
theorem exists_separable_cubic_inf_eq_bot_not_linearDisjoint :
    ∃ E₁ E₂ : IntermediateField ℚ ℂ,
      Module.finrank ℚ E₁ = 3 ∧ Module.finrank ℚ E₂ = 3 ∧
      E₁ ⊓ E₂ = ⊥ ∧
      Module.finrank ℚ ↥(E₁ ⊔ E₂) = 6 ∧ ¬ E₁.LinearDisjoint E₂ ∧
      ¬ Normal ℚ E₁ ∧ ¬ Normal ℚ E₂ := by
  have hr_pos : 0 < realCbrtTwo := Real.rpow_pos_of_pos zero_lt_two ((1 : ℝ) / 3)
  have hr3 : realCbrtTwo ^ 3 = 2 := by
    rw [realCbrtTwo, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hα3 : ((realCbrtTwo : ℂ)) ^ 3 = 2 := by norm_cast
  have hω3 : primitiveCubeRoot ^ 3 = 1 := sub_eq_zero.mp (by
    calc primitiveCubeRoot ^ 3 - 1
        = (primitiveCubeRoot - 1) * (primitiveCubeRoot ^ 2 + primitiveCubeRoot + 1) := by ring
      _ = 0 := by rw [primitiveCubeRoot_cyclotomic, mul_zero])
  have hβ3 : (primitiveCubeRoot * (realCbrtTwo : ℂ)) ^ 3 = 2 := by rw [mul_pow, hω3, one_mul, hα3]
  let E₁ : IntermediateField ℚ ℂ := ℚ⟮(realCbrtTwo : ℂ)⟯
  let E₂ : IntermediateField ℚ ℂ := ℚ⟮primitiveCubeRoot * (realCbrtTwo : ℂ)⟯
  have hdeg₁ : Module.finrank ℚ E₁ = 3 := finrank_adjoin_root_X_pow_three_sub_two hα3
  have hdeg₂ : Module.finrank ℚ E₂ = 3 := finrank_adjoin_root_X_pow_three_sub_two hβ3
  have _ := FiniteDimensional.of_finrank_eq_succ hdeg₁
  have _ := FiniteDimensional.of_finrank_eq_succ hdeg₂
  have hmin₁ : IsMinimalSubextension E₁ :=
    isMinimalSubextension_of_finrank_prime (hdeg₁ ▸ Nat.prime_three)
  have hmin₂ : IsMinimalSubextension E₂ :=
    isMinimalSubextension_of_finrank_prime (hdeg₂ ▸ Nat.prime_three)
  have hsqrt3_pos : 0 < Real.sqrt 3 / 2 := div_pos (Real.sqrt_pos.mpr (by norm_num)) zero_lt_two
  have hω_notMem : primitiveCubeRoot ∉ E₁ := fun hmem ↦ by
    have him := im_eq_zero_of_mem_adjoin_realCbrtTwo hmem
    simp only [primitiveCubeRoot] at him
    linarith
  have hβ_notMem : primitiveCubeRoot * (realCbrtTwo : ℂ) ∉ E₁ := fun hmem ↦ by
    have him := im_eq_zero_of_mem_adjoin_realCbrtTwo hmem
    have hpos : 0 < (primitiveCubeRoot * (realCbrtTwo : ℂ)).im := by
      simp only [primitiveCubeRoot, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add]
      exact mul_pos hsqrt3_pos hr_pos
    linarith
  have hne : E₁ ≠ E₂ := fun heq ↦ hβ_notMem
    (heq ▸ IntermediateField.mem_adjoin_simple_self ℚ (primitiveCubeRoot * (realCbrtTwo : ℂ)))
  have hinf : E₁ ⊓ E₂ = ⊥ :=
    (inf_eq_bot_iff_avoids_isMinimalSubextension E₁ E₂).mpr fun M hMmin hME₂ hME₁ ↦
      hne ((hmin₁.2 M hMmin.1 hME₁).symm.trans (hmin₂.2 M hMmin.1 hME₂))
  have hsup_eq : E₁ ⊔ E₂ = E₁ ⊔ ℚ⟮primitiveCubeRoot⟯ := by
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact mul_mem (mem_sup_right' (IntermediateField.mem_adjoin_simple_self ℚ primitiveCubeRoot))
        (mem_sup_left' (IntermediateField.mem_adjoin_simple_self ℚ (realCbrtTwo : ℂ)))
    · rw [IntermediateField.adjoin_simple_le_iff]
      have hαne : (realCbrtTwo : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      rw [← mul_div_cancel_right₀ primitiveCubeRoot hαne]
      exact div_mem (mem_sup_right'
          (IntermediateField.mem_adjoin_simple_self ℚ (primitiveCubeRoot * (realCbrtTwo : ℂ))))
        (mem_sup_left' (IntermediateField.mem_adjoin_simple_self ℚ (realCbrtTwo : ℂ)))
  have hsup_deg : Module.finrank ℚ ↥(E₁ ⊔ E₂) = 6 := by
    rw [hsup_eq, ← IntermediateField.restrictScalars_adjoin_eq_sup ℚ E₁ {primitiveCubeRoot}]
    have hp_monic : (X ^ 2 + X + 1 : E₁[X]).Monic := by
      rw [add_assoc]
      exact Polynomial.monic_X_pow_add (by compute_degree!)
    have hp_aeval : Polynomial.aeval primitiveCubeRoot (X ^ 2 + X + 1 : E₁[X]) = 0 := by
      simpa using primitiveCubeRoot_cyclotomic
    have hint_ω : IsIntegral E₁ primitiveCubeRoot := ⟨X ^ 2 + X + 1, hp_monic, hp_aeval⟩
    have hdeg_le : (minpoly E₁ primitiveCubeRoot).natDegree ≤ 2 := by
      have hle := Polynomial.natDegree_le_of_dvd
        (minpoly.dvd E₁ primitiveCubeRoot hp_aeval) hp_monic.ne_zero
      have hp_deg : (X ^ 2 + X + 1 : E₁[X]).natDegree = 2 := by compute_degree!
      omega
    have hdeg_ge : 2 ≤ (minpoly E₁ primitiveCubeRoot).natDegree :=
      (minpoly.two_le_natDegree_iff hint_ω).mpr fun ⟨y, hy⟩ ↦ hω_notMem (hy ▸ y.2)
    have hrel_deg : Module.finrank E₁ ↥(IntermediateField.adjoin E₁ {primitiveCubeRoot}) = 2 := by
      rw [IntermediateField.adjoin.finrank hint_ω]
      omega
    change Module.finrank ℚ ↥(IntermediateField.adjoin E₁ {primitiveCubeRoot}) = 6
    rw [← Module.finrank_mul_finrank ℚ E₁, hdeg₁, hrel_deg]
  have hnot_disj : ¬ E₁.LinearDisjoint E₂ := fun hdisj ↦ by
    have h9 := hdisj.finrank_sup
    rw [hsup_deg, hdeg₁, hdeg₂] at h9
    omega
  have hnot_norm₁ : ¬ Normal ℚ E₁ := fun hnorm ↦ by
    have _ : IsGalois ℚ E₁ := { to_isSeparable := inferInstance, to_normal := hnorm }
    exact hnot_disj (IntermediateField.LinearDisjoint.of_inf_eq_bot hinf)
  have hnot_norm₂ : ¬ Normal ℚ E₂ := fun hnorm ↦ by
    have _ : IsGalois ℚ E₂ := { to_isSeparable := inferInstance, to_normal := hnorm }
    have hinf' : E₂ ⊓ E₁ = ⊥ := by rw [inf_comm, hinf]
    exact hnot_disj (IntermediateField.LinearDisjoint.of_inf_eq_bot hinf').symm
  exact ⟨E₁, E₂, hdeg₁, hdeg₂, hinf, hsup_deg, hnot_disj, hnot_norm₁, hnot_norm₂⟩

end ConcreteWitnessesAndSharpness

end NumberTheory.GaloisRepresentations.GaloisDisjointness
