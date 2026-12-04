module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Units.SUnit.Basic
public import TauCeti.NumberTheory.NumberField.Units.SUnit.FundamentalSystem
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit

import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units

/-!
# `S`-Units, the `S`-Picard Group, and Idelic Uniformization

Let $K$ be a number field with ring of integers $\mathcal{O}_K$ and let $S$ be a finite set of
finite places (`IsDedekindDomain.HeightOneSpectrum (𝓞 K)`). Viewing $S_\infty \cup S$ as the
enlarged set of places containing all Archimedean places, the ring of $S$-integers is
$\mathcal{O}_{K,S} = (S : \mathrm{Set}\, \cdot).\mathrm{integer}\, K$, its unit group is
$\mathcal{O}_{K,S}^\times \simeq (S : \mathrm{Set}\, \cdot).\mathrm{unit}\, K$, and its Picard
group is $\mathrm{Pic}(\mathcal{O}_{K,S}) = \mathrm{ClassGroup}(\mathcal{O}_{K,S})$.

This file establishes:
1. Finite generation and free-quotient rank $|S_\infty \cup S| - 1$ for the $S$-units
   (`group_fg_sUnits`, `group_fg_units_sIntegers`, `module_free_sUnits_mod_torsion`,
   `finrank_sUnits_mod_torsion`, `finrank_units_sIntegers_mod_torsion`).
2. Finiteness of $\mathrm{Pic}(\mathcal{O}_{K,S})$ (`finite_sClassGroup`).
3. Classical idelic descriptions of $\mathrm{Pic}(\mathcal{O}_{K,S})$ as a quotient of the finite
   ideles (`toSClassGroup`, `ker_toSClassGroup`, `finiteIdeleQuotientEquivSClassGroup`) and of the
   restricted product of local units away from $S$ (`FiniteIdelesOffS`, `unitEmbeddingOffS`,
   `integralUnitsOffS`, `finiteIdelesOffSQuotientEquivSClassGroup`).
4. The exact sequence relating $\mathrm{Pic}(\mathcal{O}_{K,S})$ and
   $\mathrm{Pic}(\mathcal{O}_{K,S'})$ for $S \subseteq S'$ via local value groups
   (`LocalValueGroup`, `localValueGroupEquivInt`, `sUnitDiffValueMap`, `DiffValueQuotient`,
   `diffValueQuotientToSClassGroup`, `sClassGroupTransition`, and exactness).
5. Uniformization of $\mathrm{Pic}(\mathcal{O}_{K,S})$ and $\mathrm{ClassGroup}(\mathcal{O}_K)$
   for sufficiently large $S$, compatibility with enlargement of $S$, and compatibility with the
   norm-one idele quotient description of $\mathrm{ClassGroup}(\mathcal{O}_K)$
   (`exists_superset_subsingleton_sClassGroup`, `diffValueQuotientEquivSClassGroup`,
   `sUnitValueMap`, `SValueQuotient`, `sValueQuotientToClassGroup`,
   `sValueQuotientEquivClassGroup`, `sValueQuotientTransition`,
   `sValueQuotientToClassGroup_comp_transition`, `integralNormOneIdeles`,
   `principalNormOneIdeles`, `normOneIdeleQuotientEquivClassGroup`,
   `sValueQuotientToNormOneIdeleQuotient`,
   `normOneIdeleQuotientEquivClassGroup_comp_sValueQuotient`).

## Main declarations

- `NumberField.group_fg_sUnits`, `NumberField.group_fg_units_sIntegers`
- `NumberField.module_free_sUnits_mod_torsion`, `NumberField.finrank_sUnits_mod_torsion`,
  `NumberField.finrank_units_sIntegers_mod_torsion`
- `NumberField.finite_sClassGroup`
- `NumberField.toSClassGroup`, `NumberField.finiteIdeleQuotientEquivSClassGroup`
- `NumberField.FiniteIdelesOffS`, `NumberField.unitEmbeddingOffS`,
  `NumberField.integralUnitsOffS`, `NumberField.finiteIdelesOffSQuotientEquivSClassGroup`
- `NumberField.LocalValueGroup`, `NumberField.localValueGroupEquivInt`
- `NumberField.sUnitDiffValueMap`, `NumberField.DiffValueQuotient`,
  `NumberField.diffValueQuotientToSClassGroup`, `NumberField.sClassGroupTransition`
- `NumberField.exists_superset_subsingleton_sClassGroup`,
  `NumberField.diffValueQuotientEquivSClassGroup`
- `NumberField.sUnitValueMap`, `NumberField.SValueQuotient`,
  `NumberField.sValueQuotientToClassGroup`, `NumberField.sValueQuotientEquivClassGroup`,
  `NumberField.sValueQuotientTransition`
- `NumberField.integralNormOneIdeles`, `NumberField.principalNormOneIdeles`,
  `NumberField.normOneIdeleQuotientEquivClassGroup`,
  `NumberField.sValueQuotientToNormOneIdeleQuotient`,
  `NumberField.normOneIdeleQuotientEquivClassGroup_comp_sValueQuotient`
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField RestrictedProduct nonZeroDivisors

namespace NumberField

/-! ### Part 1: Structure of the `S`-units -/

section SUnits

variable (K : Type*) [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The group of `S`-units of a number field is finitely generated. -/
theorem group_fg_sUnits : Group.FG ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) :=
  inferInstance

/-- The unit group of the ring of `S`-integers of a number field is finitely generated. -/
theorem group_fg_units_sIntegers :
    Group.FG (((S : Set (HeightOneSpectrum (𝓞 K))).integer K)ˣ) :=
  Group.fg_of_surjective
    (f := (Set.unitEquivUnitsInteger (S : Set (HeightOneSpectrum (𝓞 K))) K).toMonoidHom)
    (Set.unitEquivUnitsInteger (S : Set (HeightOneSpectrum (𝓞 K))) K).surjective

/-- The quotient of the `S`-units (written additively) by its torsion submodule is a free
`ℤ`-module. -/
theorem module_free_sUnits_mod_torsion :
    Module.Free ℤ (Additive ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) ⧸
      Submodule.torsion ℤ (Additive ((S : Set (HeightOneSpectrum (𝓞 K))).unit K))) :=
  Module.Free.of_basis
    (TauCeti.NumberField.SUnit.basisModTorsion (K := K)
      (S : Set (HeightOneSpectrum (𝓞 K))))

/-- The `ℤ`-rank of the `S`-units modulo torsion is `|S∞| + |S| - 1`. -/
theorem finrank_sUnits_mod_torsion :
    Module.finrank ℤ (Additive ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) ⧸
      Submodule.torsion ℤ (Additive ((S : Set (HeightOneSpectrum (𝓞 K))).unit K))) =
      Fintype.card (InfinitePlace K) + S.card - 1 := by
  have hcard : Nat.card (S : Set (HeightOneSpectrum (𝓞 K))) = S.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hpos : 1 ≤ Fintype.card (InfinitePlace K) := Fintype.card_pos
  have hbasis :=
    Module.finrank_eq_card_basis
      (TauCeti.NumberField.SUnit.basisModTorsion (K := K)
        (S : Set (HeightOneSpectrum (𝓞 K))))
  rw [Fintype.card_fin, hcard, NumberField.Units.rank] at hbasis
  omega

/-- The `ℤ`-rank of the unit group of the ring of `S`-integers modulo torsion is
`|S∞| + |S| - 1`. -/
theorem finrank_units_sIntegers_mod_torsion :
    Module.finrank ℤ (Additive (((S : Set (HeightOneSpectrum (𝓞 K))).integer K)ˣ) ⧸
      Submodule.torsion ℤ (Additive (((S : Set (HeightOneSpectrum (𝓞 K))).integer K)ˣ))) =
      Fintype.card (InfinitePlace K) + S.card - 1 := by
  let e : Additive ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) ≃ₗ[ℤ]
      Additive (((S : Set (HeightOneSpectrum (𝓞 K))).integer K)ˣ) :=
    (Set.unitEquivUnitsInteger (S : Set (HeightOneSpectrum (𝓞 K))) K).toAdditive.toIntLinearEquiv
  have hmap :
      Submodule.map e.toLinearMap
        (Submodule.torsion ℤ (Additive ((S : Set (HeightOneSpectrum (𝓞 K))).unit K))) =
        Submodule.torsion ℤ (Additive (((S : Set (HeightOneSpectrum (𝓞 K))).integer K)ˣ)) := by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_torsion_iff]
    constructor
    · rintro ⟨x, ⟨a, ha⟩, rfl⟩
      exact ⟨a, by
        change (a : ℤ) • e x = 0
        rw [← map_smul, show (a : ℤ) • x = 0 from ha, map_zero]⟩
    · rintro ⟨a, ha⟩
      refine ⟨e.symm y, ⟨a, ?_⟩, e.apply_symm_apply y⟩
      change (a : ℤ) • e.symm y = 0
      apply e.injective
      rw [map_smul, map_zero, e.apply_symm_apply]
      exact ha
  let eqQuot := Submodule.Quotient.equiv _ _ e hmap
  rw [← eqQuot.finrank_eq]
  exact finrank_sUnits_mod_torsion K S

end SUnits

/-! ### Part 2: Finiteness of the `S`-Picard group -/

section SPicardFinite

variable (K : Type*) [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The Picard group (class group) of the ring of `S`-integers of a number field is finite. -/
theorem finite_sClassGroup :
    Finite (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)) :=
  inferInstance

end SPicardFinite

/-! ### Part 3: Classical idelic descriptions of `Pic(𝒪_{K,S})` -/

section IdelicSPicard

variable (K : Type*) [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The canonical homomorphism from the finite ideles of `K` to the `S`-class group
`ClassGroup (S.integer K)`, obtained by composing `FiniteAdeleRing.toClassGroup` with extension
of ideals from `𝓞 K` to `𝒪_{K,S}`. -/
noncomputable def toSClassGroup :
    (FiniteAdeleRing (𝓞 K) K)ˣ →*
      ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) :=
  (ClassGroup.extendedHom (𝓞 K) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)).comp
    (FiniteAdeleRing.toClassGroup (𝓞 K) K)

@[simp]
theorem toSClassGroup_apply (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    toSClassGroup K S x =
      ClassGroup.extendedHom (𝓞 K) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)
        (FiniteAdeleRing.toClassGroup (𝓞 K) K x) := by
  simp only [toSClassGroup, MonoidHom.coe_comp, Function.comp_apply]

/-- The homomorphism `toSClassGroup K S` from finite ideles to `ClassGroup (𝒪_{K,S})` is
surjective. -/
theorem toSClassGroup_surjective : Function.Surjective (toSClassGroup K S) := by
  intro c
  obtain ⟨c₀, rfl⟩ :=
    IsDedekindDomain.integer_extendedHom_surjective K (S : Set (HeightOneSpectrum (𝓞 K))) c
  obtain ⟨x, rfl⟩ := FiniteAdeleRing.toClassGroup_surjective (R := 𝓞 K) (K := K) c₀
  exact ⟨x, toSClassGroup_apply K S x⟩

/-- The kernel of `toSClassGroup K S` is generated by the `S`-integral finite ideles and the
principal finite ideles. -/
theorem ker_toSClassGroup :
    (toSClassGroup K S).ker =
      FiniteAdeleRing.sIntegralUnits (𝓞 K) K (S : Set (HeightOneSpectrum (𝓞 K))) ⊔
        (FiniteAdeleRing.unitEmbedding (𝓞 K) K).range := by
  ext x
  rw [MonoidHom.mem_ker, toSClassGroup_apply, ← MonoidHom.mem_ker,
    IsDedekindDomain.ker_integer_extendedHom, FiniteAdeleRing.toClassGroup_mem_closure_iff]
  constructor
  · rintro ⟨a, ha⟩
    have hx : x * FiniteAdeleRing.unitEmbedding (𝓞 K) K a *
        FiniteAdeleRing.unitEmbedding (𝓞 K) K a⁻¹ ∈
        FiniteAdeleRing.sIntegralUnits (𝓞 K) K (S : Set (HeightOneSpectrum (𝓞 K))) ⊔
          (FiniteAdeleRing.unitEmbedding (𝓞 K) K).range :=
      Subgroup.mul_mem_sup (FiniteAdeleRing.mem_sIntegralUnits_iff.mpr ha) ⟨a⁻¹, rfl⟩
    simpa [map_inv] using hx
  · intro hx
    obtain ⟨u, hu, _, ⟨a, rfl⟩, hux⟩ := Subgroup.mem_sup.mp hx
    refine ⟨a⁻¹, fun v hv ↦ ?_⟩
    have hmul : x * FiniteAdeleRing.unitEmbedding (𝓞 K) K a⁻¹ = u := by
      rw [← hux, map_inv, mul_inv_cancel_right]
    rw [hmul]
    exact FiniteAdeleRing.mem_sIntegralUnits_iff.mp hu v hv

/-- The classical finite-idele isomorphism
`𝔸ᶠˣ / (U_S · Kˣ) ≃* ClassGroup (𝒪_{K,S})`. -/
noncomputable def finiteIdeleQuotientEquivSClassGroup :
    (FiniteAdeleRing (𝓞 K) K)ˣ ⧸
        (FiniteAdeleRing.sIntegralUnits (𝓞 K) K (S : Set (HeightOneSpectrum (𝓞 K))) ⊔
          (FiniteAdeleRing.unitEmbedding (𝓞 K) K).range) ≃*
      ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_toSClassGroup K S).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (toSClassGroup K S)
      (toSClassGroup_surjective K S))

@[simp]
theorem finiteIdeleQuotientEquivSClassGroup_mk (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    finiteIdeleQuotientEquivSClassGroup K S (QuotientGroup.mk x) = toSClassGroup K S x := by
  simp only [finiteIdeleQuotientEquivSClassGroup, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk, QuotientGroup.quotientKerEquivOfSurjective,
    QuotientGroup.quotientKerEquivOfRightInverse_apply, QuotientGroup.kerLift_mk]

end IdelicSPicard

section OffS

variable (K : Type*) [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The restricted product of local unit groups `K_vˣ` over all finite places `v ∉ S`, with
respect to the local integral units `𝒪_vˣ`. -/
abbrev FiniteIdelesOffS :=
  Πʳ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
    [(v.1.adicCompletion K)ˣ, (Submonoid.ofClass (v.1.adicCompletionIntegers K)).units]

/-- Restriction of a finite idele to the places outside `S`. -/
private noncomputable def restrictOffS :
    (FiniteAdeleRing (𝓞 K) K)ˣ →* FiniteIdelesOffS K S where
  toFun x :=
    ⟨fun v ↦ FiniteAdeleRing.unitsProj K v.1 x, by
      have h := FiniteAdeleRing.eventually_valued_coe_units_apply_eq_one x
      rw [Filter.eventually_cofinite] at h ⊢
      refine (h.preimage Subtype.val_injective.injOn).subset ?_
      intro v hv
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hv ⊢
      intro hval
      exact hv (adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr
        (by rwa [FiniteAdeleRing.coe_unitsProj_apply]))⟩
  map_one' := RestrictedProduct.ext _ _ fun v ↦ by
    change FiniteAdeleRing.unitsProj K v.1 1 = 1
    exact map_one _
  map_mul' x y := RestrictedProduct.ext _ _ fun v ↦ by
    change FiniteAdeleRing.unitsProj K v.1 (x * y) =
      FiniteAdeleRing.unitsProj K v.1 x * FiniteAdeleRing.unitsProj K v.1 y
    exact map_mul _ _ _

private lemma restrictOffS_apply (x : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) :
    restrictOffS K S x v = FiniteAdeleRing.unitsProj K v.1 x :=
  rfl

/-- Extension of an off-`S` restricted family of local units by `1` on `S`, as a homomorphism into
the restricted product of all local unit groups. -/
private noncomputable def extendOffSMap :
    FiniteIdelesOffS K S →*
      Πʳ v : HeightOneSpectrum (𝓞 K),
        [(v.adicCompletion K)ˣ, (Submonoid.ofClass (v.adicCompletionIntegers K)).units] :=
  let _ : DecidableEq (HeightOneSpectrum (𝓞 K)) := Classical.decEq _
  { toFun := fun y ↦
      ⟨fun v ↦ if hv : v ∈ S then 1 else y ⟨v, hv⟩, by
        have hy := y.2
        rw [Filter.eventually_cofinite] at hy ⊢
        have hsub :
            {v : HeightOneSpectrum (𝓞 K) |
              (if hv : v ∈ S then (1 : (v.adicCompletion K)ˣ) else y ⟨v, hv⟩) ∉
                (Submonoid.ofClass (v.adicCompletionIntegers K)).units} ⊆
              Subtype.val '' {v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} |
                y v ∉ (Submonoid.ofClass (v.1.adicCompletionIntegers K)).units} := by
          intro v hv
          simp only [Set.mem_ofPred_eq] at hv
          by_cases hvs : v ∈ S
          · exfalso
            apply hv
            simp only [hvs, ↓reduceDIte]
            exact one_mem _
          · simp only [hvs, ↓reduceDIte] at hv
            exact ⟨⟨v, hvs⟩, hv, rfl⟩
        exact (hy.image Subtype.val).subset hsub⟩
    map_one' := RestrictedProduct.ext _ _ fun v ↦ by
      change (if hv : v ∈ S then (1 : (v.adicCompletion K)ˣ)
        else (1 : FiniteIdelesOffS K S) ⟨v, hv⟩) = 1
      by_cases hv : v ∈ S
      · rw [dite_eq_left hv]
      · rw [dite_eq_right hv]; rfl
    map_mul' := fun x y ↦ RestrictedProduct.ext _ _ fun v ↦ by
      change (if hv : v ∈ S then (1 : (v.adicCompletion K)ˣ) else (x * y) ⟨v, hv⟩) =
        (if hv : v ∈ S then (1 : (v.adicCompletion K)ˣ) else x ⟨v, hv⟩) *
        (if hv : v ∈ S then (1 : (v.adicCompletion K)ˣ) else y ⟨v, hv⟩)
      by_cases hv : v ∈ S
      · rw [dite_eq_left hv, dite_eq_left hv, dite_eq_left hv, one_mul]
      · rw [dite_eq_right hv, dite_eq_right hv, dite_eq_right hv]; rfl }

/-- Extension of an off-`S` finite idele by `1` on `S`. -/
private noncomputable def extendOffS :
    FiniteIdelesOffS K S →* (FiniteAdeleRing (𝓞 K) K)ˣ :=
  (FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K).symm.toMonoidHom.comp (extendOffSMap K S)

private lemma extendOffSMap_apply_of_notMem (y : FiniteIdelesOffS K S)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    extendOffSMap K S y v = y ⟨v, hv⟩ := by
  let _ : DecidableEq (HeightOneSpectrum (𝓞 K)) := Classical.decEq _
  change (if hv' : v ∈ S then (1 : (v.adicCompletion K)ˣ) else y ⟨v, hv'⟩) = y ⟨v, hv⟩
  rw [dite_eq_right hv]

private lemma unitsProj_extendOffS_of_notMem (y : FiniteIdelesOffS K S)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    FiniteAdeleRing.unitsProj K v (extendOffS K S y) = y ⟨v, hv⟩ := by
  apply Units.ext
  rw [FiniteAdeleRing.coe_unitsProj_apply]
  change (((FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K).symm (extendOffSMap K S y) :
    (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v = (y ⟨v, hv⟩ : v.adicCompletion K)
  rw [FiniteAdeleRing.unitsContinuousMulEquiv_symm_apply_apply,
    extendOffSMap_apply_of_notMem K S y hv]

private lemma restrictOffS_extendOffS (y : FiniteIdelesOffS K S) :
    restrictOffS K S (extendOffS K S y) = y :=
  RestrictedProduct.ext _ _ fun v ↦ unitsProj_extendOffS_of_notMem K S y v.2

/-- The diagonal embedding of `Kˣ` into the restricted product of local units away from `S`. -/
noncomputable def unitEmbeddingOffS : Kˣ →* FiniteIdelesOffS K S :=
  (restrictOffS K S).comp (FiniteAdeleRing.unitEmbedding (𝓞 K) K)

@[simp]
theorem unitEmbeddingOffS_apply (x : Kˣ) (v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) :
    unitEmbeddingOffS K S x v =
      Units.map (algebraMap K (v.1.adicCompletion K)).toMonoidHom x := by
  simp only [unitEmbeddingOffS, MonoidHom.comp_apply, restrictOffS_apply,
    FiniteAdeleRing.unitsProj_unitEmbedding]

/-- The subgroup of everywhere-integral local units in `FiniteIdelesOffS K S`. -/
def integralUnitsOffS : Subgroup (FiniteIdelesOffS K S) where
  carrier := {x | ∀ v, Valued.v ((x v : (v.1.adicCompletion K)ˣ) : v.1.adicCompletion K) = 1}
  one_mem' v := by
    change Valued.v (((1 : (v.1.adicCompletion K)ˣ) : v.1.adicCompletion K)) = 1
    simp
  mul_mem' {x y} hx hy v := by
    change Valued.v (((x v * y v : (v.1.adicCompletion K)ˣ) : v.1.adicCompletion K)) = 1
    rw [Units.val_mul, map_mul, hx v, hy v, one_mul]
  inv_mem' {x} hx v := by
    change Valued.v ((((x v)⁻¹ : (v.1.adicCompletion K)ˣ) : v.1.adicCompletion K)) = 1
    have hmul :
        Valued.v ((((x v)⁻¹ : (v.1.adicCompletion K)ˣ) : v.1.adicCompletion K)) *
          Valued.v ((x v : (v.1.adicCompletion K)ˣ) : v.1.adicCompletion K) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    rw [hx v, mul_one] at hmul
    exact hmul

@[simp]
theorem mem_integralUnitsOffS_iff {x : FiniteIdelesOffS K S} :
    x ∈ integralUnitsOffS K S ↔
      ∀ v, Valued.v ((x v : (v.1.adicCompletion K)ˣ) : v.1.adicCompletion K) = 1 :=
  Iff.rfl

private lemma comap_restrictOffS_integralUnitsOffS :
    (integralUnitsOffS K S).comap (restrictOffS K S) =
      FiniteAdeleRing.sIntegralUnits (𝓞 K) K (S : Set (HeightOneSpectrum (𝓞 K))) := by
  ext x
  simp only [Subgroup.mem_comap, mem_integralUnitsOffS_iff, restrictOffS_apply,
    FiniteAdeleRing.coe_unitsProj_apply, FiniteAdeleRing.mem_sIntegralUnits_iff,
    Finset.mem_coe, Subtype.forall]

private lemma toSClassGroup_extendOffS_restrictOffS (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    toSClassGroup K S (extendOffS K S (restrictOffS K S x)) = toSClassGroup K S x := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, ker_toSClassGroup]
  refine Subgroup.mem_sup_left ?_
  rw [FiniteAdeleRing.mem_sIntegralUnits_iff]
  intro v hv
  rw [Finset.mem_coe] at hv
  rw [← FiniteAdeleRing.coe_unitsProj_apply, map_mul, map_inv,
    unitsProj_extendOffS_of_notMem K S _ hv, restrictOffS_apply, mul_inv_cancel,
    Units.val_one, map_one]

/-- The `S`-class group as a quotient of the restricted product of local unit groups away from
`S` by the integral units away from `S` and principal elements. -/
noncomputable def finiteIdelesOffSQuotientEquivSClassGroup :
    FiniteIdelesOffS K S ⧸ (integralUnitsOffS K S ⊔ (unitEmbeddingOffS K S).range) ≃*
      ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) := by
  let f : FiniteIdelesOffS K S →*
      ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) :=
    (toSClassGroup K S).comp (extendOffS K S)
  have hcomp : ∀ x, f (restrictOffS K S x) = toSClassGroup K S x :=
    toSClassGroup_extendOffS_restrictOffS K S
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨x, rfl⟩ := toSClassGroup_surjective K S c
    exact ⟨restrictOffS K S x, hcomp x⟩
  have hker : f.ker = integralUnitsOffS K S ⊔ (unitEmbeddingOffS K S).range := by
    ext y
    rw [← restrictOffS_extendOffS K S y]
    have hmem : extendOffS K S y ∈ (toSClassGroup K S).ker ↔
        restrictOffS K S (extendOffS K S y) ∈ f.ker := by
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hcomp]
    rw [← hmem, ker_toSClassGroup]
    constructor
    · intro hx
      obtain ⟨u, hu, _, ⟨a, rfl⟩, hux⟩ := Subgroup.mem_sup.mp hx
      have hru : restrictOffS K S u ∈ integralUnitsOffS K S := by
        rw [← Subgroup.mem_comap, comap_restrictOffS_integralUnitsOffS]
        exact hu
      rw [← hux, map_mul]
      exact Subgroup.mul_mem_sup hru ⟨a, rfl⟩
    · intro hy
      obtain ⟨u, hu, _, ⟨a, rfl⟩, huy⟩ := Subgroup.mem_sup.mp hy
      have hdiff : extendOffS K S (restrictOffS K S (extendOffS K S y)) *
          (FiniteAdeleRing.unitEmbedding (𝓞 K) K a)⁻¹ ∈
          FiniteAdeleRing.sIntegralUnits (𝓞 K) K (S : Set (HeightOneSpectrum (𝓞 K))) := by
        rw [← comap_restrictOffS_integralUnitsOffS, Subgroup.mem_comap, map_mul, map_inv]
        have h1 : restrictOffS K S (extendOffS K S (restrictOffS K S (extendOffS K S y))) *
            (restrictOffS K S (FiniteAdeleRing.unitEmbedding (𝓞 K) K a))⁻¹ = u := by
          change restrictOffS K S (extendOffS K S (restrictOffS K S (extendOffS K S y))) *
            (unitEmbeddingOffS K S a)⁻¹ = u
          rw [restrictOffS_extendOffS, ← huy, mul_inv_cancel_right]
        rw [h1]
        exact hu
      have hmul := Subgroup.mul_mem_sup hdiff
        (MonoidHom.mem_range.mpr ⟨a, rfl⟩ :
          FiniteAdeleRing.unitEmbedding (𝓞 K) K a ∈
            (FiniteAdeleRing.unitEmbedding (𝓞 K) K).range)
      simpa [restrictOffS_extendOffS] using hmul
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj)

/-- On the restriction of a finite idele `x` to places outside `S`, the isomorphism
`finiteIdelesOffSQuotientEquivSClassGroup` agrees with `toSClassGroup K S x`. -/
@[simp]
theorem finiteIdelesOffSQuotientEquivSClassGroup_mk_restrict (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    finiteIdelesOffSQuotientEquivSClassGroup K S
        (QuotientGroup.mk
          ⟨fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} ↦
              Units.map (RestrictedProduct.evalMonoidHom _ v.1) x, by
            have h := FiniteAdeleRing.eventually_valued_coe_units_apply_eq_one x
            rw [Filter.eventually_cofinite] at h ⊢
            refine (h.preimage Subtype.val_injective.injOn).subset ?_
            intro v hv
            simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hv ⊢
            intro hval
            exact hv (adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr hval)⟩) =
      toSClassGroup K S x := by
  have hr :
      (⟨fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} ↦
          Units.map (RestrictedProduct.evalMonoidHom _ v.1) x, by
        have h := FiniteAdeleRing.eventually_valued_coe_units_apply_eq_one x
        rw [Filter.eventually_cofinite] at h ⊢
        refine (h.preimage Subtype.val_injective.injOn).subset ?_
        intro v hv
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hv ⊢
        intro hval
        exact hv (adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr hval)⟩ :
        FiniteIdelesOffS K S) =
        restrictOffS K S x :=
    RestrictedProduct.ext _ _ fun v ↦ Units.ext <| by
      rw [restrictOffS_apply, FiniteAdeleRing.coe_unitsProj_apply]
      rfl
  rw [hr]
  simp only [finiteIdelesOffSQuotientEquivSClassGroup, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk, QuotientGroup.quotientKerEquivOfSurjective,
    QuotientGroup.quotientKerEquivOfRightInverse_apply, QuotientGroup.kerLift_mk,
    MonoidHom.comp_apply]
  exact toSClassGroup_extendOffS_restrictOffS K S x

end OffS

/-! ### Part 4: Local value groups and the exact sequence for `S ⊆ S'` -/

section ExactSequence

variable (K : Type*) [Field K] [NumberField K]

/-- The local value group `K_vˣ / 𝒪_vˣ` at a finite place `v` of `K`. -/
abbrev LocalValueGroup (v : HeightOneSpectrum (𝓞 K)) :=
  (v.adicCompletion K)ˣ ⧸ (Submonoid.ofClass (v.adicCompletionIntegers K)).units

/-- The local `v`-adic order homomorphism `K_vˣ →* Multiplicative ℤ`, normalized so that a
uniformizer maps to `1`. -/
private noncomputable def localOrderHom (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (-WithZero.log (Valued.v (u : v.adicCompletion K)))
  map_one' := by simp
  map_mul' u₁ u₂ := by
    have h₁ : Valued.v (u₁ : v.adicCompletion K) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]
      exact u₁.ne_zero
    have h₂ : Valued.v (u₂ : v.adicCompletion K) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]
      exact u₂.ne_zero
    rw [Units.val_mul, map_mul, WithZero.log_mul h₁ h₂, neg_add, ofAdd_add]

private lemma ker_localOrderHom (v : HeightOneSpectrum (𝓞 K)) :
    (localOrderHom K v).ker = (Submonoid.ofClass (v.adicCompletionIntegers K)).units := by
  ext u
  rw [MonoidHom.mem_ker]
  change Multiplicative.ofAdd (-WithZero.log (Valued.v (u : v.adicCompletion K))) = 1 ↔ _
  rw [← ofAdd_zero, Equiv.apply_eq_iff_eq, neg_eq_zero]
  change WithZero.log (Valued.v (u : v.adicCompletion K)) = 0 ↔
    u ∈ (v.adicCompletionIntegers K).units
  rw [adicCompletionIntegers.mem_units_iff_valued_eq_one]
  constructor
  · intro h
    have hne : Valued.v (u : v.adicCompletion K) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]
      exact u.ne_zero
    have hexp := WithZero.exp_log hne
    rwa [h, WithZero.exp_zero, eq_comm] at hexp
  · intro h
    rw [h, WithZero.log_one]

private lemma localOrderHom_surjective (v : HeightOneSpectrum (𝓞 K)) :
    Function.Surjective (localOrderHom K v) := by
  intro z
  obtain ⟨a, ha⟩ := v.valuation_surjective K (WithZero.exp (-Multiplicative.toAdd z))
  have ha0 : (a : v.adicCompletion K) ≠ 0 := by
    intro h0
    have hv : Valued.v (a : v.adicCompletion K) = 0 := by rw [h0, map_zero]
    rw [valuedAdicCompletion_eq_valuation', ha] at hv
    exact WithZero.exp_ne_zero hv
  refine ⟨Units.mk0 (a : v.adicCompletion K) ha0, ?_⟩
  change Multiplicative.ofAdd (-WithZero.log (Valued.v (a : v.adicCompletion K))) = z
  rw [valuedAdicCompletion_eq_valuation', ha, WithZero.log_exp, neg_neg, ofAdd_toAdd]

/-- The canonical isomorphism `K_vˣ / 𝒪_vˣ ≃* Multiplicative ℤ` induced by the normalized local
order `u ↦ -log(v(u))`. -/
noncomputable def localValueGroupEquivInt (v : HeightOneSpectrum (𝓞 K)) :
    LocalValueGroup K v ≃* Multiplicative ℤ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_localOrderHom K v).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (localOrderHom K v)
      (localOrderHom_surjective K v))

@[simp]
theorem localValueGroupEquivInt_mk (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) :
    localValueGroupEquivInt K v (QuotientGroup.mk u) =
      Multiplicative.ofAdd (-WithZero.log (Valued.v (u : v.adicCompletion K))) := by
  simp only [localValueGroupEquivInt, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk, QuotientGroup.quotientKerEquivOfSurjective,
    QuotientGroup.quotientKerEquivOfRightInverse_apply, QuotientGroup.kerLift_mk]
  rfl

/-- Helper lemma: the local value of a global unit `a : Kˣ` in `LocalValueGroup K v` corresponds
under `localValueGroupEquivInt` to `-log(v(a))`. -/
private lemma toAdd_localValueGroupEquivInt_algebraMap (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    Multiplicative.toAdd
        (localValueGroupEquivInt K v
          (QuotientGroup.mk (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a))) =
      -WithZero.log (v.valuation K (a : K)) := by
  rw [localValueGroupEquivInt_mk, toAdd_ofAdd, Units.coe_map]
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
    Algebra.algebraMap_self_apply, valuedAdicCompletion_eq_valuation']

/-- For finite sets of finite places `S, S'`, the natural homomorphism from `S'`-units to the
product of local value groups over `S' \ S`. -/
noncomputable def sUnitDiffValueMap [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (S S' : Finset (HeightOneSpectrum (𝓞 K))) :
    ((S' : Set (HeightOneSpectrum (𝓞 K))).unit K) →*
      ((v : (S' \ S : Finset (HeightOneSpectrum (𝓞 K)))) → LocalValueGroup K v.1) :=
  MonoidHom.pi fun v ↦
    (QuotientGroup.mk' (Submonoid.ofClass (v.1.adicCompletionIntegers K)).units).comp <|
      (Units.map (algebraMap K (v.1.adicCompletion K)).toMonoidHom).comp
        ((S' : Set (HeightOneSpectrum (𝓞 K))).unit K).subtype

@[simp]
theorem sUnitDiffValueMap_apply [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (S S' : Finset (HeightOneSpectrum (𝓞 K)))
    (u : (S' : Set (HeightOneSpectrum (𝓞 K))).unit K)
    (v : (S' \ S : Finset (HeightOneSpectrum (𝓞 K)))) :
    sUnitDiffValueMap K S S' u v =
      QuotientGroup.mk (Units.map (algebraMap K (v.1.adicCompletion K)).toMonoidHom (u : Kˣ)) := by
  simp only [sUnitDiffValueMap, MonoidHom.pi_apply, MonoidHom.comp_apply,
    QuotientGroup.mk'_apply, Subgroup.coe_subtype]

/-- The quotient `(∏_{v ∈ S' \ S} K_vˣ / 𝒪_vˣ) / 𝒪_{K,S'}ˣ`. -/
abbrev DiffValueQuotient [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (S S' : Finset (HeightOneSpectrum (𝓞 K))) :=
  ((v : (S' \ S : Finset (HeightOneSpectrum (𝓞 K)))) → LocalValueGroup K v.1) ⧸
    (sUnitDiffValueMap K S S').range

/-- Unbundled homomorphism `(∏_{v ∈ S' \ S} K_vˣ / 𝒪_vˣ) →* ClassGroup (𝓞 K)` sending a tuple `f`
to `∏_{v ∈ S' \ S} [v]^{ord_v(f_v)}`. -/
private noncomputable def diffValueToClassGroup [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S S' : Finset (HeightOneSpectrum (𝓞 K))} :
    ((v : (S' \ S : Finset (HeightOneSpectrum (𝓞 K)))) → LocalValueGroup K v.1) →*
      ClassGroup (𝓞 K) where
  toFun f :=
    ∏ v : (S' \ S : Finset (HeightOneSpectrum (𝓞 K))),
      v.1.classGroupMk ^ Multiplicative.toAdd (localValueGroupEquivInt K v.1 (f v))
  map_one' := by
    simp
  map_mul' f g := by
    simp only [Pi.mul_apply, map_mul, toAdd_mul, zpow_add, Finset.prod_mul_distrib]

/-- Unbundled homomorphism `(∏_{v ∈ S' \ S} K_vˣ / 𝒪_vˣ) →* ClassGroup (𝒪_{K,S})`. -/
private noncomputable def diffValueToSClassGroup [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S S' : Finset (HeightOneSpectrum (𝓞 K))} :
    ((v : (S' \ S : Finset (HeightOneSpectrum (𝓞 K)))) → LocalValueGroup K v.1) →*
      ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) :=
  (ClassGroup.extendedHom (𝓞 K) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)).comp
    (diffValueToClassGroup K (S := S) (S' := S'))

/-- The fractional ideal associated to a tuple in `∏_{v ∈ S' \ S} K_vˣ / 𝒪_vˣ`. -/
private noncomputable def diffValueToFractionalIdeal [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S S' : Finset (HeightOneSpectrum (𝓞 K))}
    (f : (v : (S' \ S : Finset (HeightOneSpectrum (𝓞 K)))) → LocalValueGroup K v.1) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  ∏ v : (S' \ S : Finset (HeightOneSpectrum (𝓞 K))),
    v.1.unitOfPrime K ^ Multiplicative.toAdd (localValueGroupEquivInt K v.1 (f v))

private lemma classGroup_mk_diffValueToFractionalIdeal [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S S' : Finset (HeightOneSpectrum (𝓞 K))}
    (f : (v : (S' \ S : Finset (HeightOneSpectrum (𝓞 K)))) → LocalValueGroup K v.1) :
    ClassGroup.mk K (diffValueToFractionalIdeal K f) = diffValueToClassGroup K f := by
  simp only [diffValueToFractionalIdeal, diffValueToClassGroup, MonoidHom.coe_mk, OneHom.coe_mk,
    map_prod, map_zpow]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [v.1.classGroupMk_eq_mk K]
  congr 2
  exact Units.ext (v.1.coe_unitOfPrime K)

private lemma count_diffValueToFractionalIdeal [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S S' : Finset (HeightOneSpectrum (𝓞 K))}
    (f : (v : (S' \ S : Finset (HeightOneSpectrum (𝓞 K)))) → LocalValueGroup K v.1)
    (w : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K w (diffValueToFractionalIdeal K f : FractionalIdeal (𝓞 K)⁰ K) =
      if hw : w ∈ S' \ S then
        Multiplicative.toAdd (localValueGroupEquivInt K w (f ⟨w, hw⟩))
      else 0 := by
  simp only [diffValueToFractionalIdeal, Units.coe_prod, Units.val_zpow_eq_zpow_val,
    HeightOneSpectrum.coe_unitOfPrime]
  rw [FractionalIdeal.count_prod]
  · simp only [FractionalIdeal.count_zpow, FractionalIdeal.count_maximal]
    by_cases hw : w ∈ S' \ S
    · rw [Finset.sum_eq_single (⟨w, hw⟩ : (S' \ S : Finset _))]
      · simp [hw]
      · intro v _ hv
        have hvw : v.1 ≠ w := fun h ↦ hv (Subtype.ext h)
        simp [hvw]
      · simp
    · have hne : ∀ v : (S' \ S : Finset _), v.1 ≠ w := fun v h ↦ hw (h ▸ v.2)
      simp [hw, hne]
  · intro v _
    exact zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.1.ne_bot)

private lemma ker_diffValueToSClassGroup [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S S' : Finset (HeightOneSpectrum (𝓞 K))} (hSS' : S ⊆ S') :
    (diffValueToSClassGroup K (S := S) (S' := S')).ker = (sUnitDiffValueMap K S S').range := by
  ext f
  rw [MonoidHom.mem_ker, diffValueToSClassGroup, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
    IsDedekindDomain.ker_integer_extendedHom]
  constructor
  · intro hf
    rw [← classGroup_mk_diffValueToFractionalIdeal] at hf
    obtain ⟨x, hx⟩ := FiniteAdeleRing.toFractionalIdeal_surjective (diffValueToFractionalIdeal K f)
    have hxc : FiniteAdeleRing.toClassGroup (𝓞 K) K x ∈
        Subgroup.closure (HeightOneSpectrum.classGroupMk '' (S : Set _)) := by
      rwa [FiniteAdeleRing.toClassGroup_apply, hx]
    obtain ⟨a, ha⟩ := (FiniteAdeleRing.toClassGroup_mem_closure_iff x).mp hxc
    have hord_x (w : HeightOneSpectrum (𝓞 K)) :
        FiniteAdeleRing.adicOrd x w =
          if hw : w ∈ S' \ S then
            Multiplicative.toAdd (localValueGroupEquivInt K w (f ⟨w, hw⟩))
          else 0 := by
      rw [← FiniteAdeleRing.count_coe_toFractionalIdeal, hx]
      exact count_diffValueToFractionalIdeal K f w
    have hval_off (w : HeightOneSpectrum (𝓞 K)) (hw : w ∉ S) :
        -WithZero.log (w.valuation K ((a⁻¹ : Kˣ) : K)) =
          if hw' : w ∈ S' \ S then
            Multiplicative.toAdd (localValueGroupEquivInt K w (f ⟨w, hw'⟩))
          else 0 := by
      have h1 : FiniteAdeleRing.adicOrd (x * FiniteAdeleRing.unitEmbedding (𝓞 K) K a) w = 0 :=
        FiniteAdeleRing.adicOrd_eq_zero_iff.mpr (ha w hw)
      rw [FiniteAdeleRing.adicOrd_mul, hord_x] at h1
      have h2 : FiniteAdeleRing.adicOrd (FiniteAdeleRing.unitEmbedding (𝓞 K) K a) w =
          -WithZero.log (w.valuation K (a : K)) := by
        rw [FiniteAdeleRing.adicOrd_def, FiniteAdeleRing.unitEmbedding_apply,
          FiniteAdeleRing.algebraMap_apply, valuedAdicCompletion_eq_valuation']
      have h3 : -WithZero.log (w.valuation K ((a⁻¹ : Kˣ) : K)) =
          WithZero.log (w.valuation K (a : K)) := by
        rw [Units.val_inv_eq_inv_val, map_inv₀, WithZero.log_inv, neg_neg]
      rw [h2] at h1
      omega
    have haS' : a⁻¹ ∈ (S' : Set (HeightOneSpectrum (𝓞 K))).unit K := by
      rw [Set.mem_unit_iff]
      intro w hwS'
      have hwS : w ∉ S := fun h ↦ hwS' (hSS' h)
      have hwdiff : w ∉ S' \ S := fun h ↦ hwS' (Finset.mem_sdiff.mp h).1
      have hlog : -WithZero.log (w.valuation K ((a⁻¹ : Kˣ) : K)) = 0 := by
        simpa [hwdiff] using hval_off w hwS
      rw [neg_eq_zero] at hlog
      have hne : w.valuation K ((a⁻¹ : Kˣ) : K) ≠ 0 := by
        rw [ne_eq, Valuation.zero_iff]
        exact (a⁻¹ : Kˣ).ne_zero
      have hexp := WithZero.exp_log hne
      rwa [hlog, WithZero.exp_zero, eq_comm] at hexp
    refine ⟨⟨a⁻¹, haS'⟩, ?_⟩
    ext v
    apply (localValueGroupEquivInt K v.1).injective
    apply Multiplicative.toAdd.injective
    rw [sUnitDiffValueMap_apply, toAdd_localValueGroupEquivInt_algebraMap]
    have hvS : v.1 ∉ S := (Finset.mem_sdiff.mp v.2).2
    simpa [v.2] using hval_off v.1 hvS
  · rintro ⟨u, rfl⟩
    rw [← classGroup_mk_diffValueToFractionalIdeal]
    have hcount_eq : ∀ w ∉ (S : Set (HeightOneSpectrum (𝓞 K))),
        FractionalIdeal.count K w
          (diffValueToFractionalIdeal K (sUnitDiffValueMap K S S' u) :
            FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.count K w (FractionalIdeal.spanSingleton (𝓞 K)⁰ ((u : Kˣ) : K)) := by
      intro w hwS
      rw [count_diffValueToFractionalIdeal, ← coe_toPrincipalIdeal,
        FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation]
      by_cases hwS' : w ∈ S'
      · have hwdiff : w ∈ S' \ S := Finset.mem_sdiff.mpr ⟨hwS', hwS⟩
        rw [dite_eq_left hwdiff, sUnitDiffValueMap_apply,
          toAdd_localValueGroupEquivInt_algebraMap]
      · have hwdiff : w ∉ S' \ S := fun h ↦ hwS' (Finset.mem_sdiff.mp h).1
        rw [dite_eq_right hwdiff]
        have hv1 : w.valuation K ((u : Kˣ) : K) = 1 := Set.unit_valuation_eq_one _ K u hwS'
        rw [hv1, WithZero.log_one, neg_zero]
    exact ClassGroup.mk_mem_closure_of_count_eq K (u : Kˣ) hcount_eq

/-- The homomorphism `(∏_{v ∈ S' \ S} K_vˣ / 𝒪_vˣ) / 𝒪_{K,S'}ˣ →* ClassGroup (𝒪_{K,S})`,
forming the left nontrivial arrow of the exact sequence for `S ⊆ S'`. -/
noncomputable def diffValueQuotientToSClassGroup [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S S' : Finset (HeightOneSpectrum (𝓞 K))} (hSS' : S ⊆ S') :
    DiffValueQuotient K S S' →* ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) :=
  QuotientGroup.lift (sUnitDiffValueMap K S S').range
    (diffValueToSClassGroup K (S := S) (S' := S'))
    (by rw [← ker_diffValueToSClassGroup K hSS'])

@[simp]
theorem diffValueQuotientToSClassGroup_mk [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S S' : Finset (HeightOneSpectrum (𝓞 K))} (hSS' : S ⊆ S')
    (f : (v : (S' \ S : Finset (HeightOneSpectrum (𝓞 K)))) → LocalValueGroup K v.1) :
    diffValueQuotientToSClassGroup K hSS' (QuotientGroup.mk f) =
      ClassGroup.extendedHom (𝓞 K) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)
        (∏ v : (S' \ S : Finset (HeightOneSpectrum (𝓞 K))),
          v.1.classGroupMk ^ Multiplicative.toAdd (localValueGroupEquivInt K v.1 (f v))) := by
  simp only [diffValueQuotientToSClassGroup, QuotientGroup.lift_mk, diffValueToSClassGroup,
    MonoidHom.comp_apply, diffValueToClassGroup, MonoidHom.coe_mk, OneHom.coe_mk]

/-- The natural transition homomorphism `ClassGroup (𝒪_{K,S}) →* ClassGroup (𝒪_{K,S'})` for
`S ⊆ S'`, induced by ideal extension along `𝒪_{K,S} ↪ 𝒪_{K,S'}`. -/
noncomputable def sClassGroupTransition
    {S S' : Finset (HeightOneSpectrum (𝓞 K))} (hSS' : S ⊆ S') :
    ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) →*
      ClassGroup ((S' : Set (HeightOneSpectrum (𝓞 K))).integer K) :=
  let hle :
      Subgroup.closure
          (HeightOneSpectrum.classGroupMk '' (S : Set (HeightOneSpectrum (𝓞 K)))) ≤
        Subgroup.closure
          (HeightOneSpectrum.classGroupMk '' (S' : Set (HeightOneSpectrum (𝓞 K)))) :=
    Subgroup.closure_mono (Set.image_mono (Finset.coe_subset.mpr hSS'))
  let qmap :=
    QuotientGroup.map
      (Subgroup.closure
        (HeightOneSpectrum.classGroupMk '' (S : Set (HeightOneSpectrum (𝓞 K)))))
      (Subgroup.closure
        (HeightOneSpectrum.classGroupMk '' (S' : Set (HeightOneSpectrum (𝓞 K)))))
      (MonoidHom.id (ClassGroup (𝓞 K)))
      (by simpa only [Subgroup.comap_id] using hle)
  ((IsDedekindDomain.integerClassGroupEquiv K
      (S' : Set (HeightOneSpectrum (𝓞 K)))).symm.toMonoidHom.comp qmap).comp
    (IsDedekindDomain.integerClassGroupEquiv K
      (S : Set (HeightOneSpectrum (𝓞 K)))).toMonoidHom

@[simp]
theorem sClassGroupTransition_extendedHom
    {S S' : Finset (HeightOneSpectrum (𝓞 K))} (hSS' : S ⊆ S') (c : ClassGroup (𝓞 K)) :
    sClassGroupTransition K hSS'
        (ClassGroup.extendedHom (𝓞 K) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) c) =
      ClassGroup.extendedHom (𝓞 K) ((S' : Set (HeightOneSpectrum (𝓞 K))).integer K) c := by
  simp only [sClassGroupTransition, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    IsDedekindDomain.integerClassGroupEquiv_extendedHom, QuotientGroup.map_mk, MonoidHom.id_apply,
    IsDedekindDomain.integerClassGroupEquiv_symm_mk]

/-- The map `(∏_{v ∈ S' \ S} K_vˣ / 𝒪_vˣ) / 𝒪_{K,S'}ˣ →* ClassGroup (𝒪_{K,S})` is injective. -/
theorem diffValueQuotientToSClassGroup_injective [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S S' : Finset (HeightOneSpectrum (𝓞 K))} (hSS' : S ⊆ S') :
    Function.Injective (diffValueQuotientToSClassGroup K hSS') := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MonoidHom.mem_ker] at hq
  have hf : f ∈ (diffValueToSClassGroup K (S := S) (S' := S')).ker := hq
  rw [ker_diffValueToSClassGroup K hSS'] at hf
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
  exact hf

/-- Exactness in the middle of the `S`-Picard exact sequence: the image of
`diffValueQuotientToSClassGroup K hSS'` equals the kernel of `sClassGroupTransition K hSS'`. -/
theorem range_diffValueQuotientToSClassGroup_eq_ker [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S S' : Finset (HeightOneSpectrum (𝓞 K))} (hSS' : S ⊆ S') :
    (diffValueQuotientToSClassGroup K hSS').range = (sClassGroupTransition K hSS').ker := by
  ext c
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective q
    rw [MonoidHom.mem_ker, diffValueQuotientToSClassGroup_mk, sClassGroupTransition_extendedHom,
      ← MonoidHom.mem_ker, IsDedekindDomain.ker_integer_extendedHom]
    refine Subgroup.prod_mem _ fun v _ ↦ Subgroup.zpow_mem _ ?_ _
    exact Subgroup.subset_closure ⟨v.1, (Finset.mem_sdiff.mp v.2).1, rfl⟩
  · intro hc
    obtain ⟨c₀, rfl⟩ :=
      IsDedekindDomain.integer_extendedHom_surjective K (S : Set (HeightOneSpectrum (𝓞 K))) c
    rw [MonoidHom.mem_ker, sClassGroupTransition_extendedHom, ← MonoidHom.mem_ker,
      IsDedekindDomain.ker_integer_extendedHom] at hc
    have hmem : ∀ d ∈ Subgroup.closure
        (HeightOneSpectrum.classGroupMk '' (S' : Set (HeightOneSpectrum (𝓞 K)))),
        ClassGroup.extendedHom (𝓞 K) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) d ∈
          (diffValueQuotientToSClassGroup K hSS').range := by
      intro d hd
      induction hd using Subgroup.closure_induction with
      | mem d hd =>
        obtain ⟨v, hvS', rfl⟩ := hd
        by_cases hvS : v ∈ S
        · have h1 : ClassGroup.extendedHom (𝓞 K)
              ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) v.classGroupMk = 1 := by
            rw [← MonoidHom.mem_ker, IsDedekindDomain.ker_integer_extendedHom]
            exact Subgroup.subset_closure ⟨v, hvS, rfl⟩
          rw [h1]
          exact one_mem _
        · have hvdiff : v ∈ S' \ S := Finset.mem_sdiff.mpr ⟨hvS', hvS⟩
          obtain ⟨u, hu⟩ := (localValueGroupEquivInt K v).surjective (Multiplicative.ofAdd 1)
          let f : (w : (S' \ S : Finset _)) → LocalValueGroup K w.1 :=
            fun w ↦ if h : w.1 = v then h ▸ u else 1
          refine ⟨QuotientGroup.mk f, ?_⟩
          rw [diffValueQuotientToSClassGroup_mk]
          congr 1
          rw [Finset.prod_eq_single (⟨v, hvdiff⟩ : (S' \ S : Finset _))]
          · simp [f, hu]
          · intro w _ hw
            have hne : w.1 ≠ v := fun h ↦ hw (Subtype.ext h)
            simp [f, hne]
          · simp
      | one =>
        rw [map_one]
        exact one_mem _
      | mul d₁ d₂ _ _ h₁ h₂ =>
        rw [map_mul]
        exact mul_mem h₁ h₂
      | inv d _ h =>
        rw [map_inv]
        exact inv_mem h
    exact hmem c₀ hc

/-- The transition map `ClassGroup (𝒪_{K,S}) →* ClassGroup (𝒪_{K,S'})` is surjective. -/
theorem sClassGroupTransition_surjective
    {S S' : Finset (HeightOneSpectrum (𝓞 K))} (hSS' : S ⊆ S') :
    Function.Surjective (sClassGroupTransition K hSS') := by
  intro c'
  obtain ⟨c, rfl⟩ :=
    IsDedekindDomain.integer_extendedHom_surjective K (S' : Set (HeightOneSpectrum (𝓞 K))) c'
  exact ⟨ClassGroup.extendedHom (𝓞 K) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) c,
    sClassGroupTransition_extendedHom K hSS' c⟩

end ExactSequence

/-! ### Part 5: Uniformization, enlargement compatibility, and norm-one ideles -/

section Uniformization

variable (K : Type*) [Field K] [NumberField K]

/-- Every finite set `S` of finite places of a number field is contained in a finite set `S'` for
which `ClassGroup (𝒪_{K,S'})` is trivial (`Subsingleton`). -/
theorem exists_superset_subsingleton_sClassGroup
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ S' : Finset (HeightOneSpectrum (𝓞 K)), S ⊆ S' ∧
      Subsingleton (ClassGroup ((S' : Set (HeightOneSpectrum (𝓞 K))).integer K)) := by
  obtain ⟨S', hSS', hpid⟩ :=
    IsDedekindDomain.exists_finset_superset_isPrincipalIdealRing_integer (R := 𝓞 K) K S
  exact ⟨S', hSS', (TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup).mp hpid⟩

/-- When `ClassGroup (𝒪_{K,S'})` is trivial, the left arrow of the exact sequence for `S ⊆ S'`
yields an isomorphism `(∏_{v ∈ S' \ S} K_vˣ / 𝒪_vˣ) / 𝒪_{K,S'}ˣ ≃* ClassGroup (𝒪_{K,S})`. -/
noncomputable def diffValueQuotientEquivSClassGroup [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S S' : Finset (HeightOneSpectrum (𝓞 K))} (hSS' : S ⊆ S')
    (hS' : Subsingleton (ClassGroup ((S' : Set (HeightOneSpectrum (𝓞 K))).integer K))) :
    DiffValueQuotient K S S' ≃* ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) :=
  MulEquiv.ofBijective (diffValueQuotientToSClassGroup K hSS')
    (show Function.Bijective (diffValueQuotientToSClassGroup K hSS') from
      ⟨diffValueQuotientToSClassGroup_injective K hSS', by
        rw [← MonoidHom.range_eq_top, range_diffValueQuotientToSClassGroup_eq_ker K hSS']
        ext c
        simp [Subsingleton.elim (sClassGroupTransition K hSS' c) 1]⟩)

@[simp]
theorem diffValueQuotientEquivSClassGroup_apply [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S S' : Finset (HeightOneSpectrum (𝓞 K))} (hSS' : S ⊆ S')
    (hS' : Subsingleton (ClassGroup ((S' : Set (HeightOneSpectrum (𝓞 K))).integer K)))
    (x : DiffValueQuotient K S S') :
    diffValueQuotientEquivSClassGroup K hSS' hS' x = diffValueQuotientToSClassGroup K hSS' x := by
  rw [diffValueQuotientEquivSClassGroup, MulEquiv.ofBijective_apply]

/-- The natural homomorphism from `S`-units to the product of local value groups over `S`. -/
noncomputable def sUnitValueMap (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) →* ((v : S) → LocalValueGroup K v.1) :=
  MonoidHom.pi fun v ↦
    (QuotientGroup.mk' (Submonoid.ofClass (v.1.adicCompletionIntegers K)).units).comp <|
      (Units.map (algebraMap K (v.1.adicCompletion K)).toMonoidHom).comp
        ((S : Set (HeightOneSpectrum (𝓞 K))).unit K).subtype

@[simp]
theorem sUnitValueMap_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) (v : S) :
    sUnitValueMap K S u v =
      QuotientGroup.mk (Units.map (algebraMap K (v.1.adicCompletion K)).toMonoidHom (u : Kˣ)) := by
  simp only [sUnitValueMap, MonoidHom.pi_apply, MonoidHom.comp_apply,
    QuotientGroup.mk'_apply, Subgroup.coe_subtype]

/-- The quotient `(∏_{v ∈ S} K_vˣ / 𝒪_vˣ) / 𝒪_{K,S}ˣ`. -/
abbrev SValueQuotient (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  ((v : S) → LocalValueGroup K v.1) ⧸ (sUnitValueMap K S).range

/-- Unbundled map `(∏_{v ∈ S} K_vˣ / 𝒪_vˣ) →* ClassGroup (𝓞 K)`. -/
private noncomputable def sValueToClassGroup
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ((v : S) → LocalValueGroup K v.1) →* ClassGroup (𝓞 K) where
  toFun f := ∏ v : S, v.1.classGroupMk ^ Multiplicative.toAdd (localValueGroupEquivInt K v.1 (f v))
  map_one' := by simp
  map_mul' f g := by
    simp only [Pi.mul_apply, map_mul, toAdd_mul, zpow_add, Finset.prod_mul_distrib]

/-- The fractional ideal associated to a tuple in `∏_{v ∈ S} K_vˣ / 𝒪_vˣ`. -/
private noncomputable def sValueToFractionalIdeal
    {S : Finset (HeightOneSpectrum (𝓞 K))} (f : (v : S) → LocalValueGroup K v.1) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  ∏ v : S, v.1.unitOfPrime K ^ Multiplicative.toAdd (localValueGroupEquivInt K v.1 (f v))

private lemma classGroup_mk_sValueToFractionalIdeal
    {S : Finset (HeightOneSpectrum (𝓞 K))} (f : (v : S) → LocalValueGroup K v.1) :
    ClassGroup.mk K (sValueToFractionalIdeal K f) = sValueToClassGroup K S f := by
  simp only [sValueToFractionalIdeal, sValueToClassGroup, MonoidHom.coe_mk, OneHom.coe_mk,
    map_prod, map_zpow]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [v.1.classGroupMk_eq_mk K]
  congr 2
  exact Units.ext (v.1.coe_unitOfPrime K)

private lemma count_sValueToFractionalIdeal [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S : Finset (HeightOneSpectrum (𝓞 K))} (f : (v : S) → LocalValueGroup K v.1)
    (w : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K w (sValueToFractionalIdeal K f : FractionalIdeal (𝓞 K)⁰ K) =
      if hw : w ∈ S then
        Multiplicative.toAdd (localValueGroupEquivInt K w (f ⟨w, hw⟩))
      else 0 := by
  simp only [sValueToFractionalIdeal, Units.coe_prod, Units.val_zpow_eq_zpow_val,
    HeightOneSpectrum.coe_unitOfPrime]
  rw [FractionalIdeal.count_prod]
  · simp only [FractionalIdeal.count_zpow, FractionalIdeal.count_maximal]
    by_cases hw : w ∈ S
    · rw [Finset.sum_eq_single (⟨w, hw⟩ : S)]
      · simp [hw]
      · intro v _ hv
        have hvw : v.1 ≠ w := fun h ↦ hv (Subtype.ext h)
        simp [hvw]
      · simp
    · have hne : ∀ v : S, v.1 ≠ w := fun v h ↦ hw (h ▸ v.2)
      simp [hw, hne]
  · intro v _
    exact zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.1.ne_bot)

private lemma ker_sValueToClassGroup (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (sValueToClassGroup K S).ker = (sUnitValueMap K S).range := by
  let _ : DecidableEq (HeightOneSpectrum (𝓞 K)) := Classical.decEq _
  ext f
  rw [MonoidHom.mem_ker, ← classGroup_mk_sValueToFractionalIdeal, ClassGroup.mk_eq_one_iff_exists]
  constructor
  · rintro ⟨a, ha⟩
    have hcount (w : HeightOneSpectrum (𝓞 K)) :
        -WithZero.log (w.valuation K (a : K)) =
          if hw : w ∈ S then
            Multiplicative.toAdd (localValueGroupEquivInt K w (f ⟨w, hw⟩))
          else 0 := by
      have h := congrArg (fun I : (FractionalIdeal (𝓞 K)⁰ K)ˣ ↦
        FractionalIdeal.count K w (I : FractionalIdeal (𝓞 K)⁰ K)) ha
      rw [FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation,
        count_sValueToFractionalIdeal] at h
      exact h
    have haS : a ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K := by
      rw [Set.mem_unit_iff]
      intro w hwS
      have hlog : -WithZero.log (w.valuation K (a : K)) = 0 := by
        have hw' : w ∉ S := hwS
        simpa [hw'] using hcount w
      rw [neg_eq_zero] at hlog
      have hne : w.valuation K (a : K) ≠ 0 := by
        rw [ne_eq, Valuation.zero_iff]
        exact a.ne_zero
      have hexp := WithZero.exp_log hne
      rwa [hlog, WithZero.exp_zero, eq_comm] at hexp
    refine ⟨⟨a, haS⟩, ?_⟩
    ext v
    apply (localValueGroupEquivInt K v.1).injective
    apply Multiplicative.toAdd.injective
    rw [sUnitValueMap_apply, toAdd_localValueGroupEquivInt_algebraMap]
    simpa [v.2] using hcount v.1
  · rintro ⟨u, rfl⟩
    refine ⟨(u : Kˣ), ?_⟩
    rw [FractionalIdeal.finprod_unitOfPrime_zpow_count (toPrincipalIdeal (𝓞 K) K (u : Kˣ)),
      FractionalIdeal.finprod_unitOfPrime_zpow_count
        (sValueToFractionalIdeal K (sUnitValueMap K S u))]
    refine finprod_congr fun w ↦ ?_
    congr 1
    rw [FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation,
      count_sValueToFractionalIdeal]
    by_cases hw : w ∈ S
    · rw [dite_eq_left hw, sUnitValueMap_apply, toAdd_localValueGroupEquivInt_algebraMap]
    · rw [dite_eq_right hw]
      have hv1 : w.valuation K ((u : Kˣ) : K) = 1 := Set.unit_valuation_eq_one _ K u hw
      rw [hv1, WithZero.log_one, neg_zero]

/-- The canonical injective homomorphism `(∏_{v ∈ S} K_vˣ / 𝒪_vˣ) / 𝒪_{K,S}ˣ →* ClassGroup (𝓞 K)`
defined for every finite set `S` of finite places. -/
noncomputable def sValueQuotientToClassGroup
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SValueQuotient K S →* ClassGroup (𝓞 K) :=
  QuotientGroup.lift (sUnitValueMap K S).range (sValueToClassGroup K S)
    (by rw [← ker_sValueToClassGroup K S])

@[simp]
theorem sValueQuotientToClassGroup_mk (S : Finset (HeightOneSpectrum (𝓞 K)))
    (f : (v : S) → LocalValueGroup K v.1) :
    sValueQuotientToClassGroup K S (QuotientGroup.mk f) =
      ∏ v : S, v.1.classGroupMk ^ Multiplicative.toAdd (localValueGroupEquivInt K v.1 (f v)) := by
  simp only [sValueQuotientToClassGroup, QuotientGroup.lift_mk, sValueToClassGroup,
    MonoidHom.coe_mk, OneHom.coe_mk]

/-- The homomorphism `sValueQuotientToClassGroup K S` is injective for every finite set `S`. -/
theorem sValueQuotientToClassGroup_injective
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Injective (sValueQuotientToClassGroup K S) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MonoidHom.mem_ker] at hq
  have hf : f ∈ (sValueToClassGroup K S).ker := hq
  rw [ker_sValueToClassGroup K S] at hf
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
  exact hf

/-- The range of `sValueQuotientToClassGroup K S` is the subgroup generated by `{[v] | v ∈ S}`. -/
theorem range_sValueQuotientToClassGroup (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (sValueQuotientToClassGroup K S).range =
      Subgroup.closure (HeightOneSpectrum.classGroupMk '' (S : Set (HeightOneSpectrum (𝓞 K)))) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨q, rfl⟩
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective q
    rw [sValueQuotientToClassGroup_mk]
    refine Subgroup.prod_mem _ fun v _ ↦ Subgroup.zpow_mem _ ?_ _
    exact Subgroup.subset_closure ⟨v.1, v.2, rfl⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu⟩ := (localValueGroupEquivInt K v).surjective (Multiplicative.ofAdd 1)
    classical
    let f : (w : S) → LocalValueGroup K w.1 := fun w ↦ if h : w.1 = v then h ▸ u else 1
    refine ⟨QuotientGroup.mk f, ?_⟩
    rw [sValueQuotientToClassGroup_mk, Finset.prod_eq_single (⟨v, hv⟩ : S)]
    · simp [f, hu]
    · intro w _ hw
      have hne : w.1 ≠ v := fun h ↦ hw (Subtype.ext h)
      simp [f, hne]
    · simp

/-- When `ClassGroup (𝒪_{K,S})` is trivial, `sValueQuotientToClassGroup K S` is surjective. -/
theorem sValueQuotientToClassGroup_surjective
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K))) :
    Function.Surjective (sValueQuotientToClassGroup K S) := by
  rw [← MonoidHom.range_eq_top, range_sValueQuotientToClassGroup K S]
  exact (IsDedekindDomain.subsingleton_integer_classGroup_iff K
    (S : Set (HeightOneSpectrum (𝓞 K)))).mp hS

/-- When `ClassGroup (𝒪_{K,S})` is trivial, `SValueQuotient K S` is canonically isomorphic to
`ClassGroup (𝓞 K)`. -/
noncomputable def sValueQuotientEquivClassGroup
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K))) :
    SValueQuotient K S ≃* ClassGroup (𝓞 K) :=
  MulEquiv.ofBijective (sValueQuotientToClassGroup K S)
    (show Function.Bijective (sValueQuotientToClassGroup K S) from
      ⟨sValueQuotientToClassGroup_injective K S, sValueQuotientToClassGroup_surjective K hS⟩)

@[simp]
theorem sValueQuotientEquivClassGroup_apply
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)))
    (x : SValueQuotient K S) :
    sValueQuotientEquivClassGroup K hS x = sValueQuotientToClassGroup K S x := by
  rw [sValueQuotientEquivClassGroup, MulEquiv.ofBijective_apply]

/-- Extension by `1` on `S' \ S` for tuples of local values, as a homomorphism
`(∏_{v ∈ S} K_vˣ / 𝒪_vˣ) →* (∏_{v ∈ S'} K_vˣ / 𝒪_vˣ)`. -/
private noncomputable def extendLocalValues {S S' : Finset (HeightOneSpectrum (𝓞 K))} :
    ((v : S) → LocalValueGroup K v.1) →* ((v : S') → LocalValueGroup K v.1) :=
  let _ : DecidableEq (HeightOneSpectrum (𝓞 K)) := Classical.decEq _
  { toFun := fun f v ↦ if hv : v.1 ∈ S then f ⟨v.1, hv⟩ else 1
    map_one' := by
      ext v
      split_ifs <;> rfl
    map_mul' := fun f g ↦ by
      ext v
      by_cases hv : v.1 ∈ S
      · simp [hv]
      · simp [hv] }

/-- The transition homomorphism `SValueQuotient K S →* SValueQuotient K S'` for `S ⊆ S'`,
induced by extending tuples by `1` on `S' \ S`. -/
noncomputable def sValueQuotientTransition {S S' : Finset (HeightOneSpectrum (𝓞 K))}
    (hSS' : S ⊆ S') :
    SValueQuotient K S →* SValueQuotient K S' :=
  QuotientGroup.map (sUnitValueMap K S).range (sUnitValueMap K S').range
    (extendLocalValues K (S := S) (S' := S'))
    (by
      let _ : DecidableEq (HeightOneSpectrum (𝓞 K)) := Classical.decEq _
      rintro _ ⟨u, rfl⟩
      refine ⟨⟨(u : Kˣ), Set.unit_mono K (Finset.coe_subset.mpr hSS') u.2⟩, ?_⟩
      ext v
      simp only [sUnitValueMap_apply, extendLocalValues, MonoidHom.coe_mk, OneHom.coe_mk]
      by_cases hv : v.1 ∈ S
      · rw [dite_eq_left hv]
      · rw [dite_eq_right hv]
        change QuotientGroup.mk
            (Units.map (algebraMap K (v.1.adicCompletion K)).toMonoidHom (u : Kˣ)) =
          (1 : LocalValueGroup K v.1)
        rw [QuotientGroup.eq_one_iff]
        change Units.map (algebraMap K (v.1.adicCompletion K)).toMonoidHom (u : Kˣ) ∈
          (v.1.adicCompletionIntegers K).units
        rw [adicCompletionIntegers.mem_units_iff_valued_eq_one, Units.coe_map]
        simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
          HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
          Algebra.algebraMap_self_apply, valuedAdicCompletion_eq_valuation']
        exact Set.unit_valuation_eq_one _ K u hv)

@[simp]
theorem sValueQuotientTransition_mk [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S S' : Finset (HeightOneSpectrum (𝓞 K))} (hSS' : S ⊆ S')
    (f : (v : S) → LocalValueGroup K v.1) :
    sValueQuotientTransition K hSS' (QuotientGroup.mk f) =
      QuotientGroup.mk (fun v : S' ↦ if hv : v.1 ∈ S then f ⟨v.1, hv⟩ else 1) := by
  simp only [sValueQuotientTransition, QuotientGroup.map_mk]
  congr 1
  ext v
  simp only [extendLocalValues, MonoidHom.coe_mk, OneHom.coe_mk]
  by_cases hv : v.1 ∈ S
  · simp [hv]
  · simp [hv]

/-- Compatibility of `sValueQuotientToClassGroup` with enlargement `S ⊆ S'`. -/
theorem sValueQuotientToClassGroup_comp_transition
    {S S' : Finset (HeightOneSpectrum (𝓞 K))} (hSS' : S ⊆ S') (x : SValueQuotient K S) :
    sValueQuotientToClassGroup K S' (sValueQuotientTransition K hSS' x) =
      sValueQuotientToClassGroup K S x := by
  let _ : DecidableEq (HeightOneSpectrum (𝓞 K)) := Classical.decEq _
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
  rw [sValueQuotientTransition_mk, sValueQuotientToClassGroup_mk, sValueQuotientToClassGroup_mk]
  let g : HeightOneSpectrum (𝓞 K) → ClassGroup (𝓞 K) :=
    fun v ↦ if hv : v ∈ S then
      v.classGroupMk ^ Multiplicative.toAdd (localValueGroupEquivInt K v (f ⟨v, hv⟩))
    else 1
  have h1 :
      ∏ v : S', v.1.classGroupMk ^
          Multiplicative.toAdd
            (localValueGroupEquivInt K v.1 (if hv : v.1 ∈ S then f ⟨v.1, hv⟩ else 1)) =
        ∏ v ∈ S', g v := by
    rw [← Finset.prod_coe_sort S' g]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : v.1 ∈ S
    · simp [g, hv]
    · simp [g, hv]
  have h2 :
      ∏ v : S, v.1.classGroupMk ^
          Multiplicative.toAdd (localValueGroupEquivInt K v.1 (f v)) =
        ∏ v ∈ S, g v := by
    rw [← Finset.prod_coe_sort S g]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp [g, v.2]
  rw [h1, h2]
  exact (Finset.prod_subset hSS' fun v _ hv ↦ by simp [g, hv]).symm

/-- Compatibility of `sValueQuotientEquivClassGroup` with enlargement `S ⊆ S'`. -/
theorem sValueQuotientEquivClassGroup_comp_transition
    {S S' : Finset (HeightOneSpectrum (𝓞 K))} (hSS' : S ⊆ S')
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)))
    (hS' : Subsingleton (ClassGroup ((S' : Set (HeightOneSpectrum (𝓞 K))).integer K)))
    (x : SValueQuotient K S) :
    sValueQuotientEquivClassGroup K hS' (sValueQuotientTransition K hSS' x) =
      sValueQuotientEquivClassGroup K hS x :=
  sValueQuotientToClassGroup_comp_transition K hSS' x

/-! ### Compatibility with the norm-one idele quotient description of `ClassGroup (𝓞 K)` -/

section NormOneIdeles

/-- The subgroup of norm-one ideles whose finite part is an everywhere-integral finite idele
(`GL₁(𝔸_{K,S∞})¹ × 𝒪̂_Kˣ`). -/
noncomputable def integralNormOneIdeles :
    Subgroup (TauCeti.GlobalNumberFields.ideleNorm (K := K)).ker :=
  (FiniteAdeleRing.integralUnits (𝓞 K) K).comap
    ((IdeleGroup.toFiniteIdele (𝓞 K) K).comp
      (TauCeti.GlobalNumberFields.ideleNorm (K := K)).ker.subtype)

@[simp]
theorem mem_integralNormOneIdeles_iff
    {x : (TauCeti.GlobalNumberFields.ideleNorm (K := K)).ker} :
    x ∈ integralNormOneIdeles K ↔
      IdeleGroup.toFiniteIdele (𝓞 K) K (x : IdeleGroup (𝓞 K) K) ∈
        FiniteAdeleRing.integralUnits (𝓞 K) K :=
  Iff.rfl

/-- The subgroup of principal norm-one ideles (`Kˣ ⊆ GL₁(𝔸_K)¹`). -/
noncomputable def principalNormOneIdeles :
    Subgroup (TauCeti.GlobalNumberFields.ideleNorm (K := K)).ker :=
  (IdeleGroup.principalSubgroup (𝓞 K) K).subgroupOf
    (TauCeti.GlobalNumberFields.ideleNorm (K := K)).ker

@[simp]
theorem mem_principalNormOneIdeles_iff
    {x : (TauCeti.GlobalNumberFields.ideleNorm (K := K)).ker} :
    x ∈ principalNormOneIdeles K ↔
      (x : IdeleGroup (𝓞 K) K) ∈ IdeleGroup.principalSubgroup (𝓞 K) K :=
  Iff.rfl

/-- The homomorphism from norm-one ideles to `ClassGroup (𝓞 K)` reading off the finite part. -/
private noncomputable def normOneIdeleToClassGroup :
    (TauCeti.GlobalNumberFields.ideleNorm (K := K)).ker →* ClassGroup (𝓞 K) :=
  (FiniteAdeleRing.toClassGroup (𝓞 K) K).comp <|
    (IdeleGroup.toFiniteIdele (𝓞 K) K).comp
      (TauCeti.GlobalNumberFields.ideleNorm (K := K)).ker.subtype

private lemma normOneIdeleToClassGroup_surjective :
    Function.Surjective (normOneIdeleToClassGroup K) := by
  intro c
  obtain ⟨b, hb, hbc⟩ := ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq c
  exact ⟨⟨b, hb⟩, hbc⟩

private lemma ker_normOneIdeleToClassGroup :
    (normOneIdeleToClassGroup K).ker =
      principalNormOneIdeles K ⊔ integralNormOneIdeles K := by
  ext x
  rw [MonoidHom.mem_ker]
  change FiniteAdeleRing.toClassGroup (𝓞 K) K
    (IdeleGroup.toFiniteIdele (𝓞 K) K (x : IdeleGroup (𝓞 K) K)) = 1 ↔ _
  rw [← MonoidHom.mem_ker, FiniteAdeleRing.ker_toClassGroup]
  constructor
  · intro hx
    obtain ⟨u, hu, _, ⟨a, rfl⟩, hux⟩ := Subgroup.mem_sup.mp hx
    let aIdele : (TauCeti.GlobalNumberFields.ideleNorm (K := K)).ker :=
      ⟨IdeleGroup.unitEmbedding (𝓞 K) K a,
        TauCeti.GlobalNumberFields.ideleNorm_unitEmbedding a⟩
    have ha_mem : aIdele ∈ principalNormOneIdeles K := ⟨a, rfl⟩
    have hrem : aIdele⁻¹ * x ∈ integralNormOneIdeles K := by
      rw [mem_integralNormOneIdeles_iff]
      change IdeleGroup.toFiniteIdele (𝓞 K) K
        ((IdeleGroup.unitEmbedding (𝓞 K) K a)⁻¹ * (x : IdeleGroup (𝓞 K) K)) ∈
          FiniteAdeleRing.integralUnits (𝓞 K) K
      rw [map_mul, map_inv, IdeleGroup.toFiniteIdele_unitEmbedding, ← hux, mul_comm u,
        inv_mul_cancel_left]
      exact hu
    have hmul : aIdele * (aIdele⁻¹ * x) ∈
        principalNormOneIdeles K ⊔ integralNormOneIdeles K :=
      Subgroup.mul_mem_sup ha_mem hrem
    simpa using hmul
  · intro hx
    obtain ⟨p, hp, q, hq, rfl⟩ := Subgroup.mem_sup.mp hx
    obtain ⟨a, ha⟩ := hp
    have hpa : (p : IdeleGroup (𝓞 K) K) = IdeleGroup.unitEmbedding (𝓞 K) K a := ha.symm
    rw [Subgroup.coe_mul, map_mul, hpa, IdeleGroup.toFiniteIdele_unitEmbedding, mul_comm]
    exact Subgroup.mul_mem_sup hq ⟨a, rfl⟩

/-- The canonical isomorphism
`GL₁(𝔸_K)¹ / (Kˣ · (GL₁(𝔸_{K,S∞})¹ × 𝒪̂_Kˣ)) ≃* ClassGroup (𝓞 K)`. -/
noncomputable def normOneIdeleQuotientEquivClassGroup :
    ((TauCeti.GlobalNumberFields.ideleNorm (K := K)).ker ⧸
        (principalNormOneIdeles K ⊔ integralNormOneIdeles K)) ≃*
      ClassGroup (𝓞 K) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_normOneIdeleToClassGroup K).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (normOneIdeleToClassGroup K)
      (normOneIdeleToClassGroup_surjective K))

@[simp]
theorem normOneIdeleQuotientEquivClassGroup_mk
    (x : (TauCeti.GlobalNumberFields.ideleNorm (K := K)).ker) :
    normOneIdeleQuotientEquivClassGroup K (QuotientGroup.mk x) =
      FiniteAdeleRing.toClassGroup (𝓞 K) K
        (IdeleGroup.toFiniteIdele (𝓞 K) K (x : IdeleGroup (𝓞 K) K)) := by
  simp only [normOneIdeleQuotientEquivClassGroup, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk, QuotientGroup.quotientKerEquivOfSurjective,
    QuotientGroup.quotientKerEquivOfRightInverse_apply, QuotientGroup.kerLift_mk]
  rfl

/-- Adjusting an idele at a chosen infinite place `w₀` to give it idele norm `1`, without altering
its finite part. -/
private noncomputable def normalizeToNormOne (x : IdeleGroup (𝓞 K) K) :
    (TauCeti.GlobalNumberFields.ideleNorm (K := K)).ker :=
  let w₀ : InfinitePlace K := Classical.arbitrary (InfinitePlace K)
  ⟨x * TauCeti.GlobalNumberFields.ideleNormSection K w₀
      (TauCeti.GlobalNumberFields.ideleNorm x)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, TauCeti.GlobalNumberFields.ideleNorm_ideleNormSection,
      mul_inv_cancel]⟩

private lemma toFiniteIdele_normalizeToNormOne (x : IdeleGroup (𝓞 K) K) :
    IdeleGroup.toFiniteIdele (𝓞 K) K (normalizeToNormOne K x : IdeleGroup (𝓞 K) K) =
      IdeleGroup.toFiniteIdele (𝓞 K) K x := by
  simp only [normalizeToNormOne, map_mul, TauCeti.GlobalNumberFields.ideleNormSection_apply,
    IdeleGroup.toFiniteIdele_ofCompletion, mul_one]

private lemma normalizeToNormOne_mul (x y : IdeleGroup (𝓞 K) K) :
    normalizeToNormOne K (x * y) = normalizeToNormOne K x * normalizeToNormOne K y := by
  apply Subtype.ext
  simp only [normalizeToNormOne, Subgroup.coe_mul, map_mul, mul_inv]
  ac_rfl

private lemma normalizeToNormOne_one : normalizeToNormOne K 1 = 1 := by
  apply Subtype.ext
  simp [normalizeToNormOne]

/-- The bundled normalization homomorphism `IdeleGroup (𝓞 K) K →* ideleNorm.ker`. -/
private noncomputable def normalizeToNormOneHom :
    IdeleGroup (𝓞 K) K →* (TauCeti.GlobalNumberFields.ideleNorm (K := K)).ker where
  toFun := normalizeToNormOne K
  map_one' := normalizeToNormOne_one K
  map_mul' := normalizeToNormOne_mul K

/-- Local embedding `K_vˣ / 𝒪_vˣ →* normOneIdeleQuotient` at a single finite place `v`. -/
private noncomputable def localValueToNormOneIdeleQuotient (v : HeightOneSpectrum (𝓞 K)) :
    LocalValueGroup K v →*
      ((TauCeti.GlobalNumberFields.ideleNorm (K := K)).ker ⧸
        (principalNormOneIdeles K ⊔ integralNormOneIdeles K)) :=
  QuotientGroup.lift (Submonoid.ofClass (v.adicCompletionIntegers K)).units
    ((QuotientGroup.mk' (principalNormOneIdeles K ⊔ integralNormOneIdeles K)).comp <|
      (normalizeToNormOneHom K).comp (IdeleGroup.ofAdicCompletion (𝓞 K) K v))
    (by
      intro u hu
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      refine Subgroup.mem_sup_right ?_
      rw [mem_integralNormOneIdeles_iff]
      change IdeleGroup.toFiniteIdele (𝓞 K) K
        (normalizeToNormOne K (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) : IdeleGroup (𝓞 K) K) ∈
          FiniteAdeleRing.integralUnits (𝓞 K) K
      rw [toFiniteIdele_normalizeToNormOne, FiniteAdeleRing.mem_integralUnits_iff]
      intro w
      rw [IdeleGroup.coe_toFiniteIdele, ← HeightOneSpectrum.coe_ideleFiniteCoord]
      by_cases hwv : w = v
      · subst hwv
        rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self]
        exact adicCompletionIntegers.mem_units_iff_valued_eq_one.mp hu
      · rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w hwv, Units.val_one,
          map_one])

private lemma normOneIdeleQuotientEquivClassGroup_localValue (v : HeightOneSpectrum (𝓞 K))
    (q : LocalValueGroup K v) :
    normOneIdeleQuotientEquivClassGroup K (localValueToNormOneIdeleQuotient K v q) =
      v.classGroupMk ^ Multiplicative.toAdd (localValueGroupEquivInt K v q) := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  change normOneIdeleQuotientEquivClassGroup K
    (QuotientGroup.mk (normalizeToNormOne K (IdeleGroup.ofAdicCompletion (𝓞 K) K v u))) = _
  rw [normOneIdeleQuotientEquivClassGroup_mk, toFiniteIdele_normalizeToNormOne,
    FiniteAdeleRing.toClassGroup_apply,
    HeightOneSpectrum.toFractionalIdeal_toFiniteIdele_ofAdicCompletion,
    map_zpow, localValueGroupEquivInt_mk, toAdd_ofAdd, v.classGroupMk_eq_mk K]
  congr 2
  exact Units.ext (v.coe_unitOfPrime K)

/-- Unbundled homomorphism from `∏_{v ∈ S} K_vˣ / 𝒪_vˣ` to the norm-one idele quotient. -/
private noncomputable def sValueToNormOneIdeleQuotient (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ((v : S) → LocalValueGroup K v.1) →*
      ((TauCeti.GlobalNumberFields.ideleNorm (K := K)).ker ⧸
        (principalNormOneIdeles K ⊔ integralNormOneIdeles K)) where
  toFun f := ∏ v : S, localValueToNormOneIdeleQuotient K v.1 (f v)
  map_one' := by simp
  map_mul' f g := by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

/-- The canonical comparison homomorphism from `SValueQuotient K S` to the norm-one idele
quotient `GL₁(𝔸_K)¹ / (Kˣ · (GL₁(𝔸_{K,S∞})¹ × 𝒪̂_Kˣ))`. -/
noncomputable def sValueQuotientToNormOneIdeleQuotient
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SValueQuotient K S →*
      ((TauCeti.GlobalNumberFields.ideleNorm (K := K)).ker ⧸
        (principalNormOneIdeles K ⊔ integralNormOneIdeles K)) :=
  QuotientGroup.lift (sUnitValueMap K S).range (sValueToNormOneIdeleQuotient K S)
    (by
      intro f hf
      rw [MonoidHom.mem_ker]
      apply (normOneIdeleQuotientEquivClassGroup K).injective
      rw [map_one]
      have heval :
          normOneIdeleQuotientEquivClassGroup K (sValueToNormOneIdeleQuotient K S f) =
            sValueToClassGroup K S f := by
        simp only [sValueToNormOneIdeleQuotient, sValueToClassGroup, MonoidHom.coe_mk,
          OneHom.coe_mk, map_prod, normOneIdeleQuotientEquivClassGroup_localValue]
      rw [heval, ← MonoidHom.mem_ker, ker_sValueToClassGroup K S]
      exact hf)

@[simp]
theorem normOneIdeleQuotientEquivClassGroup_comp_sValueQuotient
    (S : Finset (HeightOneSpectrum (𝓞 K))) (x : SValueQuotient K S) :
    normOneIdeleQuotientEquivClassGroup K (sValueQuotientToNormOneIdeleQuotient K S x) =
      sValueQuotientToClassGroup K S x := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
  change normOneIdeleQuotientEquivClassGroup K (sValueToNormOneIdeleQuotient K S f) = _
  simp only [sValueToNormOneIdeleQuotient, sValueQuotientToClassGroup_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, map_prod, normOneIdeleQuotientEquivClassGroup_localValue]

/-- When `ClassGroup (𝒪_{K,S})` is trivial, the comparison homomorphism from `SValueQuotient K S`
to the norm-one idele quotient is bijective (hence an isomorphism commuting with the class group
identifications). -/
theorem sValueQuotientToNormOneIdeleQuotient_bijective
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K))) :
    Function.Bijective (sValueQuotientToNormOneIdeleQuotient K S) := by
  have hcomp :
      ((normOneIdeleQuotientEquivClassGroup K : _ → _) ∘
        sValueQuotientToNormOneIdeleQuotient K S) =
        sValueQuotientToClassGroup K S := by
    funext x
    exact normOneIdeleQuotientEquivClassGroup_comp_sValueQuotient K S x
  have hbij : Function.Bijective (sValueQuotientToClassGroup K S) :=
    ⟨sValueQuotientToClassGroup_injective K S, sValueQuotientToClassGroup_surjective K hS⟩
  rw [← hcomp] at hbij
  exact (Function.Bijective.of_comp_iff' (normOneIdeleQuotientEquivClassGroup K).bijective _).mp
    hbij

/-- The comparison isomorphism
`(∏_{v ∈ S} K_vˣ / 𝒪_vˣ) / 𝒪_{K,S}ˣ ≃* GL₁(𝔸_K)¹ / (Kˣ · (GL₁(𝔸_{K,S∞})¹ × 𝒪̂_Kˣ))`
when `ClassGroup (𝒪_{K,S})` is trivial. -/
noncomputable def sValueQuotientEquivNormOneIdeleQuotient
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K))) :
    SValueQuotient K S ≃*
      ((TauCeti.GlobalNumberFields.ideleNorm (K := K)).ker ⧸
        (principalNormOneIdeles K ⊔ integralNormOneIdeles K)) :=
  MulEquiv.ofBijective (sValueQuotientToNormOneIdeleQuotient K S)
    (sValueQuotientToNormOneIdeleQuotient_bijective K hS)

@[simp]
theorem sValueQuotientEquivNormOneIdeleQuotient_apply
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)))
    (x : SValueQuotient K S) :
    sValueQuotientEquivNormOneIdeleQuotient K hS x =
      sValueQuotientToNormOneIdeleQuotient K S x := by
  rw [sValueQuotientEquivNormOneIdeleQuotient, MulEquiv.ofBijective_apply]

end NormOneIdeles

end Uniformization

end NumberField
