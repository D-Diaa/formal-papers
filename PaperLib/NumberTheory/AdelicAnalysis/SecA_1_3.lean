/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.Group.Extension
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Extension
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
import Mathlib.Topology.Maps.Strict.Group
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.NumberField.Global.Adeles.Extension
import TauCeti.NumberTheory.NumberField.Global.Places.Rat
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import TauCeti.Topology.Algebra.RestrictedProduct.Sum

/-!
# The Idele Group and Its Idelic Topology

This module develops the foundational topological and functorial properties of the idele group
`GL₁(𝔸_F) = NumberField.IdeleGroup (𝓞 F) F`, the idele norm `|·|_F`, the norm-one idele subgroup
`GL₁(𝔸_F)¹`, and the idele class group `GL₁(𝔸_F) / Fˣ` for a number field `F`.

It complements and bridges the existing `Mathlib` and `TauCeti` infrastructure for adeles and
ideles by recording:

1. **Failure of the subspace topology from `𝔸_F`**: for every number field `F`, the unit group
   `𝔸_Fˣ` is not open in `𝔸_F` (`NumberField.IdeleGroup.not_isOpen_range_val`), and inversion
   is discontinuous in the subspace topology induced by `Units.val : 𝔸_Fˣ → 𝔸_F`
   (`NumberField.IdeleGroup.not_continuous_inv_subspace`,
   `NumberField.IdeleGroup.not_isInducing_val`).
2. **The idelic topology via the anti-diagonal embedding**: the canonical `Units` topology on
   `IdeleGroup (𝓞 F) F` is induced by the anti-diagonal map `x ↦ (x, x⁻¹) : 𝔸_Fˣ → 𝔸_F × 𝔸_F`
   (`NumberField.IdeleGroup.antiDiagMap`, `NumberField.IdeleGroup.isClosedEmbedding_antiDiagMap`),
   which makes `IdeleGroup (𝓞 F) F` a Hausdorff, locally compact, second countable abelian
   topological group (`NumberField.IdeleGroup.instSecondCountableTopology`, alongside the `Mathlib`
   and `TauCeti` `T2Space` and `LocallyCompactSpace` instances).
3. **Restricted product over all places**: `NumberField.IdeleGroup.restrictedProductAllPlacesEquiv`
   identifies `IdeleGroup (𝓞 F) F` topologically and algebraically with the restricted product
   `Πʳ v : Place F, [localUnitGroup F v, localIntegralUnits F v]` over all places (finite and
   infinite) of `F`.
4. **The idele norm and norm-one subgroup**: the bundled continuous homomorphism
   `TauCeti.GlobalNumberFields.ideleNormHom : IdeleGroup (𝓞 F) F →ₜ* ℝ≥0ˣ`, its product formula
   over all places (`TauCeti.GlobalNumberFields.coe_ideleNorm_eq_finprod_places`), and the closed
   norm-one idele subgroup `TauCeti.GlobalNumberFields.IdeleGroup.normOne F`
   (`TauCeti.GlobalNumberFields.IdeleGroup.isClosed_normOne`).
5. **Discreteness of `Fˣ`, orbits, and topological exactness**: `Fˣ` embeds discretely as a closed
   subgroup of `IdeleGroup (𝓞 F) F` (`NumberField.IdeleGroup.discreteTopology_principalSubgroup`,
   `NumberField.IdeleGroup.isClosedEmbedding_unitEmbedding`), acts continuously and properly
   discontinuously by left translation on `IdeleGroup (𝓞 F) F` with closed discrete orbits
   (`NumberField.IdeleGroup.isClosed_orbit_principalSubgroup`,
   `NumberField.IdeleGroup.discreteTopology_orbit_principalSubgroup`), yields a strictly
   topologically exact short exact sequence `1 → Fˣ → GL₁(𝔸_F) → GL₁(𝔸_F)/Fˣ → 1`
   (`NumberField.IdeleGroup.isSES_principalSubgroup`,
   `NumberField.IdeleGroup.isStrictMap_unitEmbedding`), and is functorial under finite extensions
   `F'/F` (`TauCeti.GlobalNumberFields.ideleShortExact_functorial`,
   `TauCeti.GlobalNumberFields.ideleShortExact_comp`,
   `TauCeti.GlobalNumberFields.ideleShortExact_self`).
6. **Idele class group and continuous norm splitting**: the idele class group
   `IdeleClassGroup (𝓞 F) F` is a Hausdorff, locally compact, second countable abelian topological
   group (`NumberField.IdeleClassGroup.instSecondCountableTopology`), and the descended idele class
   norm `ideleClassNormHom : IdeleClassGroup (𝓞 F) F →ₜ* ℝ≥0ˣ` is a continuous, surjective, proper
   homomorphism admitting a continuous homomorphic section
   (`TauCeti.GlobalNumberFields.isProperMap_ideleClassNorm`,
   `TauCeti.GlobalNumberFields.exists_continuous_section_ideleClassNorm`).

## Main declarations

* `NumberField.IdeleGroup.antiDiagMap`, `NumberField.IdeleGroup.isClosedEmbedding_antiDiagMap`:
  the anti-diagonal embedding `x ↦ (x, x⁻¹)` inducing the idelic topology.
* `NumberField.IdeleGroup.not_isOpen_range_val`, `NumberField.IdeleGroup.not_isInducing_val`,
  `NumberField.IdeleGroup.not_continuous_inv_subspace`: the subspace topology from `𝔸_F` neither
  makes `𝔸_Fˣ` open nor makes inversion continuous.
* `NumberField.IdeleGroup.instSecondCountableTopology`,
  `NumberField.IdeleClassGroup.instSecondCountableTopology`: second countability of the idele and
  idele class groups.
* `NumberField.IdeleGroup.restrictedProductAllPlacesEquiv`: topological group isomorphism between
  `IdeleGroup (𝓞 F) F` and the restricted product of local unit groups over all places.
* `TauCeti.GlobalNumberFields.ideleNormHom`, `TauCeti.GlobalNumberFields.IdeleGroup.normOne`,
  `TauCeti.GlobalNumberFields.IdeleGroup.isClosed_normOne`,
  `TauCeti.GlobalNumberFields.coe_ideleNorm_eq_finprod_places`: the continuous idele norm and its
  closed kernel `GL₁(𝔸_F)¹`.
* `NumberField.IdeleGroup.discreteTopology_principalSubgroup`,
  `NumberField.IdeleGroup.isClosed_orbit_principalSubgroup`,
  `NumberField.IdeleGroup.discreteTopology_orbit_principalSubgroup`,
  `NumberField.IdeleGroup.isClosedEmbedding_unitEmbedding`,
  `NumberField.IdeleGroup.isStrictMap_unitEmbedding`,
  `NumberField.IdeleGroup.isSES_principalSubgroup`: discreteness of `Fˣ` and its orbits, and strict
  topological exactness of `1 → Fˣ → GL₁(𝔸_F) → GL₁(𝔸_F)/Fˣ → 1`.
* `TauCeti.GlobalNumberFields.ideleClassNormHom`,
  `TauCeti.GlobalNumberFields.isProperMap_ideleClassNorm`,
  `TauCeti.GlobalNumberFields.exists_continuous_section_ideleClassNorm`: descent of the idele norm,
  properness, and existence of a continuous homomorphic section.
* `TauCeti.GlobalNumberFields.ideleShortExact_functorial`: functoriality of the idele short exact
  sequence along field extensions `F'/F`.
-/

public section
noncomputable section

open Filter IsDedekindDomain NumberField NumberField.InfinitePlace Topology
open scoped Filter NNReal NumberField.AdeleRing RestrictedProduct

/-! ### Auxiliary cardinality lemmas for height-one primes -/

section Auxiliary

variable (K : Type*) [Field K] [NumberField K]

private instance instCountableHeightOneSpectrum : Countable (HeightOneSpectrum (𝓞 K)) := by
  have _ : Countable (HeightOneSpectrum ℤ) :=
    Rat.HeightOneSpectrum.primesEquiv.countable_iff.mpr inferInstance
  have hfin : ∀ p : HeightOneSpectrum ℤ,
      Finite {v : HeightOneSpectrum (𝓞 K) // v.under ℤ = p} := fun p ↦ by
    let e : {v : HeightOneSpectrum (𝓞 K) // v.under ℤ = p} ≃
        {v : HeightOneSpectrum (𝓞 K) // v.asIdeal.LiesOver p.asIdeal} :=
      Equiv.subtypeEquivRight fun v ↦
        ⟨fun hv ↦ hv ▸ ⟨(v.under_asIdeal ℤ).symm⟩,
          fun hv ↦ HeightOneSpectrum.asIdeal_injective hv.over.symm⟩
    exact e.finite_iff.mpr inferInstance
  have _ : ∀ p : HeightOneSpectrum ℤ,
      Countable {v : HeightOneSpectrum (𝓞 K) // v.under ℤ = p} :=
    fun p ↦ @Finite.to_countable _ (hfin p)
  exact (Equiv.sigmaFiberEquiv (HeightOneSpectrum.under ℤ :
    HeightOneSpectrum (𝓞 K) → HeightOneSpectrum ℤ)).symm.countable_iff.mpr inferInstance

private instance instInfiniteHeightOneSpectrum : Infinite (HeightOneSpectrum (𝓞 K)) := by
  have _ : Infinite (HeightOneSpectrum ℤ) :=
    Infinite.of_surjective Rat.HeightOneSpectrum.primesEquiv
      Rat.HeightOneSpectrum.primesEquiv.surjective
  exact Infinite.of_surjective (HeightOneSpectrum.under ℤ)
    (HeightOneSpectrum.under_surjective ℤ (𝓞 K))

end Auxiliary

/-! ### Anti-diagonal topology, failure of the subspace topology, and second countability -/

namespace NumberField.IdeleGroup

section AntiDiagonal

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The anti-diagonal embedding `x ↦ (x, x⁻¹)` of `IdeleGroup R K` into `𝔸[R, K] × 𝔸[R, K]`. -/
def antiDiagMap (x : IdeleGroup R K) : AdeleRing R K × AdeleRing R K :=
  ((x : AdeleRing R K), ((x⁻¹ : IdeleGroup R K) : AdeleRing R K))

@[simp]
theorem antiDiagMap_fst (x : IdeleGroup R K) :
    (antiDiagMap R K x).1 = (x : AdeleRing R K) :=
  (rfl)

@[simp]
theorem antiDiagMap_snd (x : IdeleGroup R K) :
    (antiDiagMap R K x).2 = ((x⁻¹ : IdeleGroup R K) : AdeleRing R K) :=
  (rfl)

/-- The idelic topology on `IdeleGroup R K` is induced by the anti-diagonal map
`x ↦ (x, x⁻¹) : 𝔸[R, K]ˣ → 𝔸[R, K] × 𝔸[R, K]`. -/
theorem topology_eq_induced_antiDiagMap :
    (inferInstance : TopologicalSpace (IdeleGroup R K)) =
      TopologicalSpace.induced (antiDiagMap R K) inferInstance := by
  let e : AdeleRing R K × (AdeleRing R K)ᵐᵒᵖ ≃ₜ AdeleRing R K × AdeleRing R K :=
    (Homeomorph.refl (AdeleRing R K)).prodCongr MulOpposite.opHomeomorph.symm
  have h1 : antiDiagMap R K = e ∘ Units.embedProduct (AdeleRing R K) := rfl
  rw [h1, ← induced_compose, ← e.isInducing.eq_induced]
  exact Units.isInducing_embedProduct.eq_induced

/-- The anti-diagonal map `x ↦ (x, x⁻¹)` is a closed embedding of `IdeleGroup R K` into
`𝔸[R, K] × 𝔸[R, K]`. -/
theorem isClosedEmbedding_antiDiagMap :
    IsClosedEmbedding (antiDiagMap R K) := by
  let e : AdeleRing R K × (AdeleRing R K)ᵐᵒᵖ ≃ₜ AdeleRing R K × AdeleRing R K :=
    (Homeomorph.refl (AdeleRing R K)).prodCongr MulOpposite.opHomeomorph.symm
  have h1 : antiDiagMap R K = e ∘ Units.embedProduct (AdeleRing R K) := rfl
  rw [h1]
  exact e.isClosedEmbedding.comp Units.isClosedEmbedding_embedProduct

end AntiDiagonal

section SubspacePathology

variable (K : Type*) [Field K] [NumberField K]

/-- Every neighbourhood of `1` in the adele ring `𝔸[K]` contains an element whose coordinate at
some finite place vanishes while all other coordinates are `1`. -/
private lemma exists_mem_nhds_one_not_isUnit (U : Set (AdeleRing (𝓞 K) K))
    (hU : U ∈ nhds (1 : AdeleRing (𝓞 K) K)) :
    ∃ a ∈ U, ¬ IsUnit a := by
  have hU' : U ∈ nhds ((1 : InfiniteAdeleRing K), (1 : FiniteAdeleRing (𝓞 K) K)) := hU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU'
  obtain ⟨U₁, hU₁, U₂, hU₂, hUsub⟩ := hU'
  let j : Πʳ v : HeightOneSpectrum (𝓞 K),
        [v.adicCompletion K,
          (v.adicCompletionIntegers K : Set (v.adicCompletion K))]_[𝓟 Set.univ] →
      FiniteAdeleRing (𝓞 K) K :=
    RestrictedProduct.inclusion _ _ (Filter.le_principal_iff.mpr Filter.univ_mem)
  have hj_cont : Continuous j := RestrictedProduct.continuous_inclusion _
  let one₀ : Πʳ v : HeightOneSpectrum (𝓞 K),
        [v.adicCompletion K,
          (v.adicCompletionIntegers K : Set (v.adicCompletion K))]_[𝓟 Set.univ] :=
    ⟨fun _ ↦ 1, Filter.eventually_principal.mpr fun _ _ ↦ one_mem _⟩
  have hj_one : j one₀ = (1 : FiniteAdeleRing (𝓞 K) K) := by
    ext v; rfl
  have hpre : j ⁻¹' U₂ ∈ nhds one₀ :=
    hj_cont.continuousAt.preimage_mem_nhds (hj_one.symm ▸ hU₂)
  rw [RestrictedProduct.isEmbedding_coe_of_principal.nhds_eq_comap, Filter.mem_comap] at hpre
  obtain ⟨W, hW, hWsub⟩ := hpre
  rw [nhds_pi, Filter.mem_pi] at hW
  obtain ⟨S, hSfin, t, ht, htW⟩ := hW
  have _ : Infinite (HeightOneSpectrum (𝓞 K)) := instInfiniteHeightOneSpectrum K
  obtain ⟨v₀, hv₀⟩ := Infinite.exists_notMem_finset hSfin.toFinset
  have hv₀S : v₀ ∉ S := by simpa using hv₀
  classical
  let b₀ : Πʳ v : HeightOneSpectrum (𝓞 K),
        [v.adicCompletion K,
          (v.adicCompletionIntegers K : Set (v.adicCompletion K))]_[𝓟 Set.univ] :=
    ⟨fun v ↦ if v = v₀ then 0 else 1,
      Filter.eventually_principal.mpr fun v _ ↦ by
        dsimp only
        split_ifs
        · exact zero_mem _
        · exact one_mem _⟩
  have hb₀W : (b₀ : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K) ∈ W := by
    apply htW
    intro v hv
    have hne : v ≠ v₀ := fun h ↦ hv₀S (h ▸ hv)
    have : (b₀ : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K) v = 1 := by
      change (if v = v₀ then (0 : v.adicCompletion K) else 1) = 1
      simp [hne]
    rw [this]
    exact mem_of_mem_nhds (ht v)
  have hb₂ : j b₀ ∈ U₂ := hWsub hb₀W
  refine ⟨((1 : InfiniteAdeleRing K), j b₀), hUsub ⟨mem_of_mem_nhds hU₁, hb₂⟩, ?_⟩
  rw [AdeleRing.isUnit_iff]
  rintro ⟨_, hfin, _⟩
  have hzero : (j b₀) v₀ = 0 := by
    change (if v₀ = v₀ then (0 : v₀.adicCompletion K) else 1) = 0
    simp
  exact hfin v₀ hzero

/-- **The unit group `𝔸_Fˣ` is not open in `𝔸_F`** for any number field `F`: every neighbourhood of
`1` in `𝔸_F` contains non-units (elements vanishing at a finite place outside a finite set). -/
theorem not_isOpen_range_val :
    ¬ IsOpen (Set.range (Units.val : IdeleGroup (𝓞 K) K → AdeleRing (𝓞 K) K)) := by
  intro hopen
  have h1 : (1 : AdeleRing (𝓞 K) K) ∈
      Set.range (Units.val : IdeleGroup (𝓞 K) K → AdeleRing (𝓞 K) K) := ⟨1, rfl⟩
  obtain ⟨a, haU, haNotUnit⟩ := exists_mem_nhds_one_not_isUnit K _ (hopen.mem_nhds h1)
  obtain ⟨u, rfl⟩ := haU
  exact haNotUnit u.isUnit

/-- Every neighbourhood of `1` in `𝔸_F` contains a unit `u` whose inverse fails to be integral at
some finite place `v₀` (constructed using a uniformizer at a place outside a finite set). -/
private lemma exists_unit_mem_nhds_one_inv_not_integral (U : Set (AdeleRing (𝓞 K) K))
    (hU : U ∈ nhds (1 : AdeleRing (𝓞 K) K)) :
    ∃ u : IdeleGroup (𝓞 K) K, (u : AdeleRing (𝓞 K) K) ∈ U ∧
      ((u⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).2 ∉
        FiniteAdeleRing.integralAdeles (𝓞 K) K := by
  have hU' : U ∈ nhds ((1 : InfiniteAdeleRing K), (1 : FiniteAdeleRing (𝓞 K) K)) := hU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU'
  obtain ⟨U₁, hU₁, U₂, hU₂, hUsub⟩ := hU'
  let j : Πʳ v : HeightOneSpectrum (𝓞 K),
        [v.adicCompletion K,
          (v.adicCompletionIntegers K : Set (v.adicCompletion K))]_[𝓟 Set.univ] →
      FiniteAdeleRing (𝓞 K) K :=
    RestrictedProduct.inclusion _ _ (Filter.le_principal_iff.mpr Filter.univ_mem)
  have hj_cont : Continuous j := RestrictedProduct.continuous_inclusion _
  let one₀ : Πʳ v : HeightOneSpectrum (𝓞 K),
        [v.adicCompletion K,
          (v.adicCompletionIntegers K : Set (v.adicCompletion K))]_[𝓟 Set.univ] :=
    ⟨fun _ ↦ 1, Filter.eventually_principal.mpr fun _ _ ↦ one_mem _⟩
  have hj_one : j one₀ = (1 : FiniteAdeleRing (𝓞 K) K) := by
    ext v; rfl
  have hpre : j ⁻¹' U₂ ∈ nhds one₀ :=
    hj_cont.continuousAt.preimage_mem_nhds (hj_one.symm ▸ hU₂)
  rw [RestrictedProduct.isEmbedding_coe_of_principal.nhds_eq_comap, Filter.mem_comap] at hpre
  obtain ⟨W, hW, hWsub⟩ := hpre
  rw [nhds_pi, Filter.mem_pi] at hW
  obtain ⟨S, hSfin, t, ht, htW⟩ := hW
  have _ : Infinite (HeightOneSpectrum (𝓞 K)) := instInfiniteHeightOneSpectrum K
  obtain ⟨v₀, hv₀⟩ := Infinite.exists_notMem_finset hSfin.toFinset
  have hv₀S : v₀ ∉ S := by simpa using hv₀
  obtain ⟨π, hπ⟩ := v₀.intValuation_exists_uniformizer
  have hπ0 : (π : K) ≠ 0 := by
    intro h0
    have : v₀.valuation K (π : K) = 0 := by rw [h0, map_zero]
    rw [HeightOneSpectrum.valuation_of_algebraMap, hπ] at this
    exact WithZero.exp_ne_zero this
  let πc : (v₀.adicCompletion K)ˣ :=
    Units.mk0 (algebraMap K (v₀.adicCompletion K) (π : K)) ((map_ne_zero _).mpr hπ0)
  have hπval : Valued.v (πc : v₀.adicCompletion K) = WithZero.exp (-1) := by
    change Valued.v (algebraMap K (v₀.adicCompletion K) (π : K)) = WithZero.exp (-1)
    rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap, hπ]
  have hπint : (πc : v₀.adicCompletion K) ∈ v₀.adicCompletionIntegers K := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hπval]
    exact WithZero.exp_le_exp.mpr (by decide)
  have hπinv_not_int : ((πc⁻¹ : (v₀.adicCompletion K)ˣ) : v₀.adicCompletion K) ∉
      v₀.adicCompletionIntegers K := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    have hmul : Valued.v (πc : v₀.adicCompletion K) *
        Valued.v ((πc⁻¹ : (v₀.adicCompletion K)ˣ) : v₀.adicCompletion K) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hπval] at hmul
    intro hle
    have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1) := by
      calc (1 : WithZero (Multiplicative ℤ))
          = WithZero.exp (-1) *
              Valued.v ((πc⁻¹ : (v₀.adicCompletion K)ˣ) : v₀.adicCompletion K) := hmul.symm
        _ ≤ WithZero.exp (-1) * 1 := mul_le_mul_of_nonneg_left hle zero_le
        _ = WithZero.exp (-1) := mul_one _
    have hlt : WithZero.exp (-1 : ℤ) < (1 : WithZero (Multiplicative ℤ)) := by
      rw [← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.mpr (by decide)
    exact not_lt_of_ge h1 hlt
  classical
  let u : IdeleGroup (𝓞 K) K := IdeleGroup.ofAdicCompletion (𝓞 K) K v₀ πc
  have hu_mem_U₂ : (u : AdeleRing (𝓞 K) K).2 ∈ U₂ := by
    let b₀ : Πʳ v : HeightOneSpectrum (𝓞 K),
          [v.adicCompletion K,
            (v.adicCompletionIntegers K : Set (v.adicCompletion K))]_[𝓟 Set.univ] :=
      ⟨fun v ↦ (u : AdeleRing (𝓞 K) K).2 v,
        Filter.eventually_principal.mpr fun v _ ↦ by
          by_cases hv : v = v₀
          · subst hv
            have hval := congrArg Units.val
              (v.ideleFiniteCoord_ofAdicCompletion_self (R := 𝓞 K) (K := K) πc)
            rw [HeightOneSpectrum.coe_ideleFiniteCoord] at hval
            change (u : AdeleRing (𝓞 K) K).2 v ∈ v.adicCompletionIntegers K
            rw [hval]
            exact hπint
          · have hval := congrArg Units.val
              (v.ideleFiniteCoord_ofAdicCompletion_of_ne (R := 𝓞 K) (K := K) hv πc)
            rw [HeightOneSpectrum.coe_ideleFiniteCoord] at hval
            change (u : AdeleRing (𝓞 K) K).2 v ∈ v.adicCompletionIntegers K
            rw [hval]
            exact (v.adicCompletionIntegers K).one_mem⟩
    have hb₀W : (b₀ : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K) ∈ W := by
      apply htW
      intro v hv
      have hne : v ≠ v₀ := fun h ↦ hv₀S (h ▸ hv)
      have hval := congrArg Units.val
        (v.ideleFiniteCoord_ofAdicCompletion_of_ne (R := 𝓞 K) (K := K) hne πc)
      rw [HeightOneSpectrum.coe_ideleFiniteCoord] at hval
      have : (b₀ : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K) v = 1 := by
        simpa [b₀, u] using hval
      rw [this]
      exact mem_of_mem_nhds (ht v)
    have hj_eq : j b₀ = (u : AdeleRing (𝓞 K) K).2 := by
      ext v
      rfl
    rw [← hj_eq]
    exact hWsub hb₀W
  refine ⟨u, hUsub ⟨?_, hu_mem_U₂⟩, ?_⟩
  · have hu1 : (u : AdeleRing (𝓞 K) K).1 = 1 := by
      change (fun w : InfinitePlace K ↦ (u : AdeleRing (𝓞 K) K).1 w) = (fun _ ↦ 1)
      funext w
      have hval := congrArg Units.val
        (w.ideleInfiniteCoord_ofAdicCompletion (R := 𝓞 K) (K := K) v₀ πc)
      rw [InfinitePlace.coe_ideleInfiniteCoord] at hval
      exact hval
    rw [hu1]
    exact mem_of_mem_nhds hU₁
  · intro hint
    have hv₀_mem := FiniteAdeleRing.mem_integralAdeles.mp hint v₀
    have hcoord_u : v₀.ideleFiniteCoord (u⁻¹) = πc⁻¹ := by
      rw [map_inv, v₀.ideleFiniteCoord_ofAdicCompletion_self (R := 𝓞 K) (K := K) πc]
    have hcoord : (((u⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).2) v₀ =
        ((πc⁻¹ : (v₀.adicCompletion K)ˣ) : v₀.adicCompletion K) := by
      have := congrArg Units.val hcoord_u
      rwa [HeightOneSpectrum.coe_ideleFiniteCoord] at this
    rw [hcoord] at hv₀_mem
    exact hπinv_not_int hv₀_mem

/-- **Inversion on `𝔸_Fˣ` is not continuous in the subspace topology inherited from `𝔸_F`**:
under the topology induced by `Units.val : 𝔸_Fˣ → 𝔸_F`, there exist units arbitrarily close to `1`
whose inverses lie outside the open neighbourhood `{a ∈ 𝔸_F | a_fin ∈ ∏_v 𝒪_v}` of `1`. -/
theorem not_continuous_inv_subspace :
    ¬ @Continuous (IdeleGroup (𝓞 K) K) (IdeleGroup (𝓞 K) K)
      (TopologicalSpace.induced (Units.val : IdeleGroup (𝓞 K) K → AdeleRing (𝓞 K) K) inferInstance)
      (TopologicalSpace.induced (Units.val : IdeleGroup (𝓞 K) K → AdeleRing (𝓞 K) K) inferInstance)
      Inv.inv := by
  intro hcont
  let τ : TopologicalSpace (IdeleGroup (𝓞 K) K) :=
    TopologicalSpace.induced (Units.val : IdeleGroup (𝓞 K) K → AdeleRing (𝓞 K) K) inferInstance
  let W : Set (AdeleRing (𝓞 K) K) := {a | a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K}
  have hWopen : IsOpen W :=
    (FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).preimage continuous_snd
  have hpre_open : @IsOpen (IdeleGroup (𝓞 K) K) τ
      (Inv.inv ⁻¹' ((Units.val : IdeleGroup (𝓞 K) K → AdeleRing (𝓞 K) K) ⁻¹' W)) :=
    hcont.isOpen_preimage _ (isOpen_induced hWopen)
  have h1_mem : (1 : IdeleGroup (𝓞 K) K) ∈
      Inv.inv ⁻¹' ((Units.val : IdeleGroup (𝓞 K) K → AdeleRing (𝓞 K) K) ⁻¹' W) := by
    simp [W]
  rw [isOpen_induced_iff] at hpre_open
  obtain ⟨U, hUopen, hUeq⟩ := hpre_open
  have h1U : (1 : AdeleRing (𝓞 K) K) ∈ U := by
    have : (1 : IdeleGroup (𝓞 K) K) ∈ Units.val ⁻¹' U := hUeq.symm ▸ h1_mem
    exact this
  obtain ⟨u, huU, huNotInt⟩ :=
    exists_unit_mem_nhds_one_inv_not_integral K U (hUopen.mem_nhds h1U)
  have huInv : u ∈ Inv.inv ⁻¹' ((Units.val : IdeleGroup (𝓞 K) K → AdeleRing (𝓞 K) K) ⁻¹' W) :=
    hUeq ▸ huU
  exact huNotInt huInv

/-- **The idelic topology is strictly finer than the subspace topology from `𝔸_F`**: the coercion
`Units.val : IdeleGroup (𝓞 K) K → 𝔸[K]` is continuous and injective, but not an embedding. -/
theorem not_isInducing_val :
    ¬ IsInducing (Units.val : IdeleGroup (𝓞 K) K → AdeleRing (𝓞 K) K) := by
  intro hind
  have hsub := not_continuous_inv_subspace K
  rw [← hind.eq_induced] at hsub
  exact hsub continuous_inv

end SubspacePathology

/-! ### Second countability of the adele ring, idele group, and idele class group -/

section SecondCountable

variable (K : Type*) [Field K] [NumberField K]

/-- The finite adele ring of a number field is second countable. -/
instance _root_.IsDedekindDomain.FiniteAdeleRing.instSecondCountableTopology :
    SecondCountableTopology (FiniteAdeleRing (𝓞 K) K) := by
  have _ : Countable (HeightOneSpectrum (𝓞 K)) := instCountableHeightOneSpectrum K
  have hopen : ∀ v : HeightOneSpectrum (𝓞 K),
      IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    fun _ ↦ Valued.isOpen_valuationSubring _
  have _ : ∀ v : HeightOneSpectrum (𝓞 K), SecondCountableTopology (v.adicCompletion K) :=
    fun _ ↦ inferInstance
  let stage (S : Finset (HeightOneSpectrum (𝓞 K))) : Set (FiniteAdeleRing (𝓞 K) K) :=
    Set.range (RestrictedProduct.inclusion (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
      (fun v ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
      (Filter.le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite))
  have hstage_open (S : Finset (HeightOneSpectrum (𝓞 K))) : IsOpen (stage S) :=
    (RestrictedProduct.isOpenEmbedding_inclusion_principal hopen
      (Filter.le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite)).isOpen_range
  have hstage_cover : ⋃ S : Finset (HeightOneSpectrum (𝓞 K)), stage S = Set.univ := by
    refine Set.eq_univ_of_forall fun a ↦ Set.mem_iUnion.mpr ?_
    have hfin : {v : HeightOneSpectrum (𝓞 K) | a v ∉ v.adicCompletionIntegers K}.Finite :=
      Filter.eventually_cofinite.mp a.2
    refine ⟨hfin.toFinset, ⟨a, Filter.eventually_principal.mpr fun v hv ↦ ?_⟩, ?_⟩
    · by_contra hnot
      exact hv (hfin.mem_toFinset.mpr hnot)
    · ext v; rfl
  have hstage_sc (S : Finset (HeightOneSpectrum (𝓞 K))) : SecondCountableTopology (stage S) := by
    let e := RestrictedProduct.isOpenEmbedding_inclusion_principal hopen
      (Filter.le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite)
    have _ : SecondCountableTopology
        (Πʳ v : HeightOneSpectrum (𝓞 K),
          [v.adicCompletion K,
            (v.adicCompletionIntegers K : Set (v.adicCompletion K))]_[𝓟 (↑S)ᶜ]) :=
      RestrictedProduct.isEmbedding_coe_of_principal.secondCountableTopology
    exact (e.isEmbedding.toHomeomorph).symm.secondCountableTopology
  exact @TopologicalSpace.secondCountableTopology_of_countable_cover _ _ _ _ stage hstage_sc
    hstage_open hstage_cover

/-- The infinite adele ring of a number field is second countable. -/
instance _root_.NumberField.InfiniteAdeleRing.instSecondCountableTopology :
    SecondCountableTopology (InfiniteAdeleRing K) :=
  (InfiniteAdeleRing.homeomorphMixedSpace K).secondCountableTopology

/-- The adele ring of a number field is second countable. -/
instance _root_.NumberField.AdeleRing.instSecondCountableTopology :
    SecondCountableTopology (AdeleRing (𝓞 K) K) :=
  inferInstanceAs <| SecondCountableTopology (InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K)

/-- The idele group of a number field is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology (IdeleGroup (𝓞 K) K) :=
  (isClosedEmbedding_antiDiagMap (𝓞 K) K).isEmbedding.secondCountableTopology

/-- The idele class group of a number field is second countable. -/
instance _root_.NumberField.IdeleClassGroup.instSecondCountableTopology :
    SecondCountableTopology (IdeleClassGroup (𝓞 K) K) :=
  (QuotientGroup.isOpenQuotientMap_mk (N := principalSubgroup (𝓞 K) K)).secondCountableTopology

end SecondCountable

/-! ### Restricted product over all places `Σ_F` -/

section AllPlacesRestrictedProduct

variable (K : Type*) [Field K] [NumberField K]

/-- The local unit group `F_vˣ` at a place `v : Place K` (finite or infinite). -/
abbrev localUnitGroup : TauCeti.GlobalNumberFields.Place K → Type _
  | .inl v => (v.adicCompletion K)ˣ
  | .inr w => w.Completionˣ

/-- Group structure on `localUnitGroup K v` for every place `v : Place K`. -/
instance instCommGroupLocalUnitGroup (v : TauCeti.GlobalNumberFields.Place K) :
    CommGroup (localUnitGroup K v) := by
  cases v <;> infer_instance

/-- Topological space structure on `localUnitGroup K v` for every place `v : Place K`. -/
instance instTopologicalSpaceLocalUnitGroup (v : TauCeti.GlobalNumberFields.Place K) :
    TopologicalSpace (localUnitGroup K v) := by
  cases v <;> infer_instance

/-- Topological group structure on `localUnitGroup K v` for every place `v : Place K`. -/
instance instIsTopologicalGroupLocalUnitGroup (v : TauCeti.GlobalNumberFields.Place K) :
    IsTopologicalGroup (localUnitGroup K v) := by
  cases v <;> infer_instance

/-- The open subgroup of local integral units at a place `v : Place K`: `𝒪_vˣ` at a finite place
and the whole group `F_wˣ` at an infinite place. -/
def localIntegralUnits : (v : TauCeti.GlobalNumberFields.Place K) → Subgroup (localUnitGroup K v)
  | .inl v =>
      { carrier := ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
            Set (v.adicCompletion K)ˣ)
        mul_mem' := fun ha hb ↦ Submonoid.mul_mem _ ha hb
        one_mem' := Submonoid.one_mem _
        inv_mem' := fun ha ↦ ⟨ha.2, ha.1⟩ }
  | .inr _ => ⊤

/-- The local integral unit subgroup is open in `localUnitGroup K v` at every place `v`. -/
theorem isOpen_localIntegralUnits (v : TauCeti.GlobalNumberFields.Place K) :
    IsOpen (localIntegralUnits K v : Set (localUnitGroup K v)) := by
  cases v with
  | inl v =>
      exact Submonoid.isOpen_units (U := Submonoid.ofClass (v.adicCompletionIntegers K))
        (Valued.isOpen_valuationSubring _)
  | inr w =>
      simp [localIntegralUnits]

/-- The idele group `GL₁(𝔸_F)` is isomorphic as a topological group to the restricted product
`Πʳ v : Place F, [F_vˣ, 𝒪_vˣ]` over all places (finite and infinite) of `F`. -/
def restrictedProductAllPlacesEquiv :
    IdeleGroup (𝓞 K) K ≃ₜ*
      Πʳ v : TauCeti.GlobalNumberFields.Place K,
        [localUnitGroup K v, (localIntegralUnits K v : Set (localUnitGroup K v))] := by
  let eSplit := TauCeti.restrictedProductSum
    (G := localUnitGroup K) (U := localIntegralUnits K)
    (𝓕 := Filter.cofinite) (𝓕₁ := Filter.cofinite) (𝓕₂ := Filter.cofinite)
    Sum.inl_injective.comap_cofinite_eq Sum.inr_injective.comap_cofinite_eq
  let eSplitTop :
      (Πʳ v : TauCeti.GlobalNumberFields.Place K,
        [localUnitGroup K v, (localIntegralUnits K v : Set (localUnitGroup K v))]) ≃ₜ*
      (Πʳ v : HeightOneSpectrum (𝓞 K),
        [(v.adicCompletion K)ˣ, (localIntegralUnits K (.inl v) : Set (v.adicCompletion K)ˣ)]) ×
      (Πʳ w : InfinitePlace K,
        [w.Completionˣ, (localIntegralUnits K (.inr w) : Set w.Completionˣ)]) :=
    { toMulEquiv := eSplit
      continuous_toFun := TauCeti.continuous_restrictedProductSum _ _ _
      continuous_invFun :=
        TauCeti.continuous_restrictedProductSum_symm (localIntegralUnits K)
          (isOpen_localIntegralUnits K) }
  let eInf :
      (∀ w : InfinitePlace K, w.Completionˣ) ≃ₜ*
      (Πʳ w : InfinitePlace K,
        [w.Completionˣ, (localIntegralUnits K (.inr w) : Set w.Completionˣ)]) :=
    { toFun := fun f ↦ ⟨f, Filter.Eventually.of_forall fun _ ↦ trivial⟩
      invFun := fun x w ↦ x w
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by ext w; rfl
      map_mul' := fun _ _ ↦ by ext w; rfl
      continuous_toFun := by
        have htop : (Filter.cofinite : Filter (InfinitePlace K)) ≤ 𝓟 Set.univ := by simp
        let g : (∀ w : InfinitePlace K, w.Completionˣ) →
            Πʳ w : InfinitePlace K,
              [w.Completionˣ, (localIntegralUnits K (.inr w) : Set w.Completionˣ)]_[𝓟 Set.univ] :=
          fun f ↦ ⟨f, Filter.eventually_principal.mpr fun _ _ ↦ trivial⟩
        have hg : Continuous g := RestrictedProduct.continuous_rng_of_principal.mpr continuous_id
        exact (RestrictedProduct.continuous_inclusion htop).comp hg
      continuous_invFun := continuous_pi fun w ↦ RestrictedProduct.continuous_eval w }
  let eProd :
      ((∀ w : InfinitePlace K, w.Completionˣ) ×
        Πʳ v : HeightOneSpectrum (𝓞 K),
          [(v.adicCompletion K)ˣ, (Submonoid.ofClass (v.adicCompletionIntegers K)).units]) ≃ₜ*
      (Πʳ v : HeightOneSpectrum (𝓞 K),
        [(v.adicCompletion K)ˣ, (localIntegralUnits K (.inl v) : Set (v.adicCompletion K)ˣ)]) ×
      (Πʳ w : InfinitePlace K,
        [w.Completionˣ, (localIntegralUnits K (.inr w) : Set w.Completionˣ)]) :=
    { toFun := fun p ↦ (⟨p.2, p.2.2⟩, eInf p.1)
      invFun := fun q ↦ (eInf.symm q.2, ⟨q.1, q.1.2⟩)
      left_inv := fun p ↦ Prod.ext (eInf.left_inv p.1) rfl
      right_inv := fun q ↦ Prod.ext rfl (eInf.right_inv q.2)
      map_mul' := fun p₁ p₂ ↦ Prod.ext rfl (map_mul eInf p₁.1 p₂.1)
      continuous_toFun := continuous_snd.prodMk (eInf.continuous.comp continuous_fst)
      continuous_invFun := (eInf.symm.continuous.comp continuous_snd).prodMk continuous_fst }
  exact (localUnitsEquiv (𝓞 K) K).trans (eProd.trans eSplitTop.symm)

@[simp]
theorem restrictedProductAllPlacesEquiv_apply_inl (x : IdeleGroup (𝓞 K) K)
    (v : HeightOneSpectrum (𝓞 K)) :
    restrictedProductAllPlacesEquiv K x (Sum.inl v) = v.ideleFiniteCoord x := by
  rw [restrictedProductAllPlacesEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.trans_apply]
  exact (TauCeti.restrictedProductSum_symm_apply_inl (localIntegralUnits K) _ _ _ v).trans
    (localUnitsEquiv_apply_snd x v)

@[simp]
theorem restrictedProductAllPlacesEquiv_apply_inr (x : IdeleGroup (𝓞 K) K)
    (w : InfinitePlace K) :
    restrictedProductAllPlacesEquiv K x (Sum.inr w) = w.ideleInfiniteCoord x := by
  rw [restrictedProductAllPlacesEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.trans_apply]
  exact (TauCeti.restrictedProductSum_symm_apply_inr (localIntegralUnits K) _ _ _ w).trans
    (localUnitsEquiv_apply_fst x w)

@[simp]
theorem ideleFiniteCoord_restrictedProductAllPlacesEquiv_symm
    (y : Πʳ v : TauCeti.GlobalNumberFields.Place K,
      [localUnitGroup K v, (localIntegralUnits K v : Set (localUnitGroup K v))])
    (v : HeightOneSpectrum (𝓞 K)) :
    v.ideleFiniteCoord ((restrictedProductAllPlacesEquiv K).symm y) = y (Sum.inl v) := by
  rw [← restrictedProductAllPlacesEquiv_apply_inl, ContinuousMulEquiv.apply_symm_apply]

@[simp]
theorem ideleInfiniteCoord_restrictedProductAllPlacesEquiv_symm
    (y : Πʳ v : TauCeti.GlobalNumberFields.Place K,
      [localUnitGroup K v, (localIntegralUnits K v : Set (localUnitGroup K v))])
    (w : InfinitePlace K) :
    w.ideleInfiniteCoord ((restrictedProductAllPlacesEquiv K).symm y) = y (Sum.inr w) := by
  rw [← restrictedProductAllPlacesEquiv_apply_inr, ContinuousMulEquiv.apply_symm_apply]

end AllPlacesRestrictedProduct

/-! ### Discreteness of `Fˣ` and strict topological exactness -/

section DiscretenessAndExactness

variable (K : Type*) [Field K] [NumberField K]

/-- The subgroup of principal ideles `Kˣ ⊂ GL₁(𝔸_K)` is discrete in the idelic topology. -/
instance discreteTopology_principalSubgroup :
    DiscreteTopology (principalSubgroup (𝓞 K) K) := by
  let f : principalSubgroup (𝓞 K) K → AdeleRing.principalSubgroup (𝓞 K) K :=
    fun x ↦ ⟨(x.1 : AdeleRing (𝓞 K) K), (mem_principalSubgroup_iff (𝓞 K) K x.1).mp x.2⟩
  have hf_cont : Continuous f :=
    (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (Units.ext (congrArg Subtype.val hxy))
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

/-- The diagonal embedding `unitEmbedding (𝓞 K) K : Kˣ →* IdeleGroup (𝓞 K) K` is injective. -/
theorem unitEmbedding_injective :
    Function.Injective (unitEmbedding (𝓞 K) K) := fun x y hxy ↦
  Units.ext <| (AdeleRing.algebraMap_injective (𝓞 K) K) <| by
    have h := congrArg Units.val hxy
    simpa only [val_unitEmbedding_apply] using h

/-- Equipping `Kˣ` with the discrete topology, the diagonal embedding `ι : Kˣ → GL₁(𝔸_K)` is a
closed embedding. -/
theorem isClosedEmbedding_unitEmbedding [TopologicalSpace Kˣ] [DiscreteTopology Kˣ] :
    IsClosedEmbedding (unitEmbedding (𝓞 K) K) := by
  refine ⟨⟨?_, unitEmbedding_injective K⟩, ?_⟩
  · have hdisc : DiscreteTopology (Set.range (unitEmbedding (𝓞 K) K)) :=
      discreteTopology_principalSubgroup K
    let e : Kˣ ≃ₜ Set.range (unitEmbedding (𝓞 K) K) :=
      { toEquiv := Equiv.ofBijective (Set.rangeFactorization (unitEmbedding (𝓞 K) K))
          ⟨fun a b hab ↦ unitEmbedding_injective K (congrArg Subtype.val hab),
            Set.rangeFactorization_surjective⟩
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
    exact IsInducing.subtypeVal.comp e.isInducing
  · exact isClosed_principalSubgroup K

/-- Equipping `Kˣ` with the discrete topology, the diagonal embedding `ι : Kˣ → GL₁(𝔸_K)` is a
strict homomorphism of topological groups (Bourbaki strict map). -/
theorem isStrictMap_unitEmbedding [TopologicalSpace Kˣ] [DiscreteTopology Kˣ] :
    IsStrictMap (unitEmbedding (𝓞 K) K) :=
  (isClosedEmbedding_unitEmbedding K).isClosedMap.isStrictMap
    (isClosedEmbedding_unitEmbedding K).continuous

/-- Equipping `Kˣ` with the discrete topology, `1 → Kˣ → GL₁(𝔸_K) → GL₁(𝔸_K)/Kˣ → 1` is a
strictly exact short exact sequence of topological groups (`TopologicalGroup.IsSES`). -/
theorem isSES_principalSubgroup [TopologicalSpace Kˣ] [DiscreteTopology Kˣ] :
    TopologicalGroup.IsSES (unitEmbedding (𝓞 K) K)
      (QuotientGroup.mk' (principalSubgroup (𝓞 K) K)) where
  isClosedEmbedding := isClosedEmbedding_unitEmbedding K
  isOpenQuotientMap := MulAction.isOpenQuotientMap_quotientMk
  mulExact := by
    intro x
    simp [principalSubgroup]

/-- The left-translation action of the discrete subgroup `Kˣ` (`principalSubgroup (𝓞 K) K`) on
`GL₁(𝔸_K)` is properly discontinuous. -/
instance instProperlyDiscontinuousSMulPrincipalSubgroup :
    ProperlyDiscontinuousSMul (principalSubgroup (𝓞 K) K) (IdeleGroup (𝓞 K) K) :=
  Subgroup.properlyDiscontinuousSMul_of_discreteTopology (principalSubgroup (𝓞 K) K)

/-- Every orbit of the left-translation action of `Kˣ` (`principalSubgroup (𝓞 K) K`) on
`GL₁(𝔸_K)` is closed in the idelic topology. -/
theorem isClosed_orbit_principalSubgroup (x : IdeleGroup (𝓞 K) K) :
    IsClosed (MulAction.orbit (principalSubgroup (𝓞 K) K) x) := by
  have horb : MulAction.orbit (principalSubgroup (𝓞 K) K) x =
      (Homeomorph.mulRight x) '' (principalSubgroup (𝓞 K) K : Set (IdeleGroup (𝓞 K) K)) := by
    ext y
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  rw [horb]
  exact (Homeomorph.mulRight x).isClosed_image.mpr (isClosed_principalSubgroup K)

/-- Every orbit of the left-translation action of `Kˣ` (`principalSubgroup (𝓞 K) K`) on
`GL₁(𝔸_K)` is discrete in the subspace topology inherited from `GL₁(𝔸_K)`. -/
theorem discreteTopology_orbit_principalSubgroup (x : IdeleGroup (𝓞 K) K) :
    DiscreteTopology (MulAction.orbit (principalSubgroup (𝓞 K) K) x) := by
  let f : MulAction.orbit (principalSubgroup (𝓞 K) K) x → principalSubgroup (𝓞 K) K :=
    fun y ↦ ⟨y.1 * x⁻¹, by
      obtain ⟨⟨a, ha⟩, hy⟩ := y.2
      have hmul : y.1 * x⁻¹ = a := by
        rw [← hy]
        exact mul_inv_cancel_right a x
      rwa [hmul]⟩
  have hf_cont : Continuous f :=
    ((continuous_subtype_val.mul continuous_const)).subtype_mk _
  have hf_inj : Function.Injective f := fun y z hyz ↦
    Subtype.ext (mul_right_cancel (congrArg Subtype.val hyz))
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

end DiscretenessAndExactness

end NumberField.IdeleGroup

/-! ### The idele norm, norm-one idele subgroup, properness, section, and functoriality -/

namespace TauCeti.GlobalNumberFields

section IdeleNormAndNormOne

variable (K : Type*) [Field K] [NumberField K]

/-- The idele norm bundled as a continuous group homomorphism `|·|_K : GL₁(𝔸_K) →ₜ* ℝ≥0ˣ`. -/
def ideleNormHom : IdeleGroup (𝓞 K) K →ₜ* ℝ≥0ˣ where
  toMonoidHom := ideleNorm (K := K)
  continuous_toFun := continuous_ideleNorm

@[simp]
theorem ideleNormHom_apply (x : IdeleGroup (𝓞 K) K) :
    ideleNormHom K x = ideleNorm x :=
  (rfl)

/-- The normalized local absolute value of an idele coordinate at any place `v : Place K`. -/
def idelePlaceNorm (v : Place K) (x : IdeleGroup (𝓞 K) K) : ℝ :=
  match v with
  | .inl p => ‖(p.ideleFiniteCoord x : p.adicCompletion K)‖
  | .inr w => completionNormalizedAbsValue w (w.ideleInfiniteCoord x)

@[simp]
theorem idelePlaceNorm_inl (p : HeightOneSpectrum (𝓞 K)) (x : IdeleGroup (𝓞 K) K) :
    idelePlaceNorm K (.inl p) x = ‖(p.ideleFiniteCoord x : p.adicCompletion K)‖ :=
  (rfl)

@[simp]
theorem idelePlaceNorm_inr (w : InfinitePlace K) (x : IdeleGroup (𝓞 K) K) :
    idelePlaceNorm K (.inr w) x = completionNormalizedAbsValue w (w.ideleInfiniteCoord x) :=
  (rfl)

/-- The local norms of an idele have finite multiplicative support across all places `Σ_K`. -/
theorem hasFiniteMulSupport_idelePlaceNorm (x : IdeleGroup (𝓞 K) K) :
    Function.HasFiniteMulSupport fun v : Place K ↦ idelePlaceNorm K v x :=
  hasFiniteMulSupport_sum_type (hasFiniteMulSupport_norm_ideleFiniteCoord x) (Set.toFinite _)

/-- The idele norm equals the product over all places `v : Place K` of the normalized local
absolute values `|x_v|_v`. -/
theorem coe_ideleNorm_eq_finprod_places (x : IdeleGroup (𝓞 K) K) :
    ((ideleNorm x : ℝ≥0) : ℝ) = ∏ᶠ v : Place K, idelePlaceNorm K v x := by
  rw [finprod_sum_type _ (hasFiniteMulSupport_norm_ideleFiniteCoord x) (Set.toFinite _),
    finprod_eq_prod_of_fintype (f := fun w : InfinitePlace K ↦ idelePlaceNorm K (.inr w) x),
    coe_ideleNorm, mul_comm]
  rfl

namespace IdeleGroup

/-- The subgroup `GL₁(𝔸_K)¹ := ker(|·|_K)` of ideles of norm `1`. -/
def normOne : Subgroup (IdeleGroup (𝓞 K) K) :=
  (ideleNorm (K := K)).ker

/-- An idele lies in `GL₁(𝔸_K)¹` iff its idele norm is `1`. -/
@[simp]
theorem mem_normOne_iff {x : IdeleGroup (𝓞 K) K} :
    x ∈ normOne K ↔ ideleNorm x = 1 :=
  MonoidHom.mem_ker

/-- The norm-one idele subgroup `GL₁(𝔸_K)¹` is a closed subgroup of `GL₁(𝔸_K)`. -/
theorem isClosed_normOne : IsClosed (normOne K : Set (IdeleGroup (𝓞 K) K)) :=
  isClosed_singleton.preimage continuous_ideleNorm

/-- The principal ideles lie inside the norm-one idele subgroup `GL₁(𝔸_K)¹`. -/
theorem principalSubgroup_le_normOne :
    NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ≤ normOne K :=
  principalSubgroup_le_ker_ideleNorm

/-- The norm-one idele subgroup is locally compact. -/
instance instLocallyCompactSpaceNormOne : LocallyCompactSpace (normOne K) :=
  (isClosed_normOne K).locallyCompactSpace

/-- The norm-one idele subgroup is second countable. -/
instance instSecondCountableTopologyNormOne : SecondCountableTopology (normOne K) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

end IdeleGroup

/-- The descended idele class norm bundled as a continuous group homomorphism
`|·|_K : GL₁(𝔸_K)/Kˣ →ₜ* ℝ≥0ˣ`. -/
def ideleClassNormHom : IdeleClassGroup (𝓞 K) K →ₜ* ℝ≥0ˣ where
  toMonoidHom := ideleClassNorm (K := K)
  continuous_toFun := continuous_ideleClassNorm

@[simp]
theorem ideleClassNormHom_apply (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassNormHom K c = ideleClassNorm c :=
  (rfl)

/-- The descended idele class norm `|·|_K : GL₁(𝔸_K)/Kˣ → ℝ>0` admits a continuous homomorphic
section. -/
theorem exists_continuous_section_ideleClassNorm :
    ∃ s : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 K) K,
      Function.RightInverse s (ideleClassNorm (K := K)) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact ⟨ideleClassNormSection K w, ideleClassNorm_ideleClassNormSection w⟩

/-- The descended idele class norm `|·|_K : GL₁(𝔸_K)/Kˣ → ℝ>0` is a proper map (its kernel
`C_K¹` is compact and `C_K ≃ₜ* C_K¹ × ℝ>0`). This equips `C_K = GL₁(𝔸_K)/Kˣ` with the canonical
modulated LCA group structure. -/
theorem isProperMap_ideleClassNorm :
    IsProperMap (ideleClassNorm (K := K)) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hcomp : (ideleClassNorm (K := K)) = Prod.snd ∘ (normOneProdEquiv (K := K) w) := by
    ext c
    simp
  rw [hcomp]
  exact isProperMap_snd_of_compactSpace.comp (normOneProdEquiv (K := K) w).toHomeomorph.isProperMap

end IdeleNormAndNormOne

/-! ### Functoriality of the idele short exact sequence -/

section Functoriality

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- For a field extension `L/K` of number fields, the vertical homomorphisms
`(Units.map (algebraMap K L), ideleExtension K L, ideleClassExtension K L)` form a commutative
morphism of short exact sequences `1 → Kˣ → GL₁(𝔸_K) → GL₁(𝔸_K)/Kˣ → 1` to
`1 → Lˣ → GL₁(𝔸_L) → GL₁(𝔸_L)/Lˣ → 1`, with continuous middle and right vertical maps. -/
theorem ideleShortExact_functorial :
    (ideleExtension K L).comp (IdeleGroup.unitEmbedding (𝓞 K) K) =
      (IdeleGroup.unitEmbedding (𝓞 L) L).comp
        (Units.map (algebraMap K L).toMonoidHom) ∧
    (ideleClassExtension K L).comp
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)) =
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 L) L)).comp
        (ideleExtension K L) ∧
    Continuous (ideleExtension K L) ∧
    Continuous (ideleClassExtension K L) := by
  refine ⟨?_, ?_, continuous_ideleExtension K L, continuous_ideleClassExtension K L⟩
  · apply MonoidHom.ext
    intro x
    exact ideleExtension_unitEmbedding K L x
  · apply MonoidHom.ext
    intro x
    exact ideleClassExtension_mk K L x

/-- Functoriality of the idele short exact sequence is compatible with composition in a tower
`K ⊆ L ⊆ M` of number fields. -/
theorem ideleShortExact_comp (M : Type*) [Field M] [NumberField M]
    [Algebra L M] [Algebra K M] [IsScalarTower K L M] :
    (Units.map (algebraMap L M).toMonoidHom).comp
        (Units.map (algebraMap K L).toMonoidHom) =
      Units.map (algebraMap K M).toMonoidHom ∧
    (ideleExtension L M).comp (ideleExtension K L) = ideleExtension K M ∧
    (ideleClassExtension L M).comp (ideleClassExtension K L) = ideleClassExtension K M := by
  refine ⟨?_, ideleExtension_comp K L M, ideleClassExtension_comp K L M⟩
  ext x
  simp [IsScalarTower.algebraMap_apply K L M]

/-- Functoriality of the idele short exact sequence preserves identity extensions. -/
theorem ideleShortExact_self :
    Units.map (algebraMap K K).toMonoidHom = MonoidHom.id Kˣ ∧
    ideleExtension K K = MonoidHom.id (IdeleGroup (𝓞 K) K) ∧
    ideleClassExtension K K = MonoidHom.id (IdeleClassGroup (𝓞 K) K) := by
  refine ⟨?_, ideleExtension_self K, ideleClassExtension_self K⟩
  ext x
  simp

end Functoriality

end TauCeti.GlobalNumberFields

/-! ### Non-vacuity witness on `ℚ` -/

namespace NumberField.IdeleGroup

/-- Non-vacuity witness: for `F = ℚ`, `GL₁(𝔸_ℚ)` is Hausdorff, locally compact, and second
countable; `ℚˣ` embeds as a closed discrete subgroup; `GL₁(𝔸_ℚ)/ℚˣ` is Hausdorff, locally compact,
and second countable; and the idele class norm `|·|_ℚ : GL₁(𝔸_ℚ)/ℚˣ → ℝ>0` is continuous, proper,
surjective, and admits a continuous homomorphic section. -/
theorem rat_idele_foundations_witness :
    Nonempty (IdeleGroup (𝓞 ℚ) ℚ) ∧
    IsClosed (TauCeti.GlobalNumberFields.IdeleGroup.normOne ℚ : Set (IdeleGroup (𝓞 ℚ) ℚ)) ∧
    IsProperMap (TauCeti.GlobalNumberFields.ideleClassNorm (K := ℚ)) ∧
    (∃ s : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 ℚ) ℚ,
      Function.RightInverse s (TauCeti.GlobalNumberFields.ideleClassNorm (K := ℚ))) ∧
    ¬ IsOpen (Set.range (Units.val : IdeleGroup (𝓞 ℚ) ℚ → AdeleRing (𝓞 ℚ) ℚ)) := by
  have _ : T2Space (IdeleGroup (𝓞 ℚ) ℚ) := inferInstance
  have _ : LocallyCompactSpace (IdeleGroup (𝓞 ℚ) ℚ) := inferInstance
  have _ : SecondCountableTopology (IdeleGroup (𝓞 ℚ) ℚ) := inferInstance
  have _ : T2Space (IdeleClassGroup (𝓞 ℚ) ℚ) := inferInstance
  have _ : LocallyCompactSpace (IdeleClassGroup (𝓞 ℚ) ℚ) := inferInstance
  have _ : SecondCountableTopology (IdeleClassGroup (𝓞 ℚ) ℚ) := inferInstance
  exact ⟨⟨1⟩,
    TauCeti.GlobalNumberFields.IdeleGroup.isClosed_normOne ℚ,
    TauCeti.GlobalNumberFields.isProperMap_ideleClassNorm ℚ,
    TauCeti.GlobalNumberFields.exists_continuous_section_ideleClassNorm ℚ,
    NumberField.IdeleGroup.not_isOpen_range_val ℚ⟩

end NumberField.IdeleGroup

end
end
