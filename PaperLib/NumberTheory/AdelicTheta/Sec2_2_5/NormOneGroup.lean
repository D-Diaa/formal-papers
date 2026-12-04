/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.UnitAction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The Norm-One Idele Group and Explicit Class-Group Fundamental Domain

For a number field `K`, this module establishes the topological structure of the norm-one idele
group `GL₁(𝔸_K)¹ = ker (ideleNorm : 𝕀_K → ℝ>0)`, its canonical topological isomorphism
`GL₁(𝔸_K)¹ / Kˣ ≃ₜ* C_K¹`, second-countability of the adelic and idelic groups, and an explicit
relatively compact Borel strict fundamental domain `E_K¹ = ⋃_{c ∈ Cl(K)} g_c · (E₀ × 𝒪̂_Kˣ)` for
`Kˣ` acting on `GL₁(𝔸_K)¹`.

## Main declarations

* `NumberField.AdelicTheta.exists_strict_compact_fundamentalDomain`: any discrete subgroup with
  compact quotient in a locally compact Hausdorff commutative topological group admits a
  relatively compact Borel strict fundamental domain.
* `NumberField.AdelicTheta.ideleNormOne`: the closed subgroup `GL₁(𝔸_K)¹` of norm-one ideles.
* `NumberField.AdelicTheta.unitEmbeddingNormOne`,
  `NumberField.AdelicTheta.principalNormOneSubgroup`: the discrete diagonal embedding of `Kˣ` into
  `GL₁(𝔸_K)¹`.
* `NumberField.AdelicTheta.normOneQuotientHom`, `NumberField.AdelicTheta.normOneQuotientEquiv`:
  the topological group isomorphism `GL₁(𝔸_K)¹ / Kˣ ≃ₜ* C_K¹`.
* `NumberField.AdelicTheta.ideleNormOneFundamentalDomain`: an explicit relatively compact Borel
  strict fundamental domain `E_K¹ = ⋃_{c ∈ Cl(K)} g_c · (E₀ × 𝒪̂_Kˣ)` with `g₁ = 1` and `|g_c| = 1`.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open TauCeti.GlobalNumberFields MeasureTheory Filter Topology Set
open scoped NNReal ENNReal Pointwise nonZeroDivisors

namespace NumberField.AdelicTheta

/-! ### General Borel strict relatively compact fundamental domain -/

/-- Any discrete subgroup `Γ` with compact quotient `G ⧸ Γ` in a locally compact Hausdorff
commutative topological group `G` admits a relatively compact Borel strict fundamental domain for
left multiplication by `Γ`. -/
theorem exists_strict_compact_fundamentalDomain {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)] :
    ∃ E : Set G, MeasurableSet E ∧ IsCompact (closure E) ∧
      ∀ x : G, ∃! γ : Γ, (γ : G) * x ∈ E := by
  classical
  have h1_open : IsOpen ({(1 : Γ)} : Set Γ) := isOpen_discrete _
  rw [isOpen_induced_iff] at h1_open
  obtain ⟨W, hW_open, hW_eq⟩ := h1_open
  have h1W : (1 : G) ∈ W := by
    have hmem : (1 : Γ) ∈ ((↑) : Γ → G) ⁻¹' W := by
      rw [hW_eq]
      exact Set.mem_singleton 1
    exact hmem
  have hW_inter : ∀ γ : Γ, (γ : G) ∈ W → γ = 1 := by
    intro γ hγ
    have hmem : γ ∈ ((↑) : Γ → G) ⁻¹' W := hγ
    rw [hW_eq] at hmem
    exact Set.mem_singleton_iff.mp hmem
  have hdiv_cont : Continuous (fun p : G × G ↦ p.1 * p.2⁻¹) :=
    continuous_fst.mul continuous_snd.inv
  have hpre_nhds : (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' W ∈ 𝓝 ((1 : G), (1 : G)) :=
    (hW_open.preimage hdiv_cont).mem_nhds (by simpa using h1W)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre_nhds
  obtain ⟨S₁, hS₁, S₂, hS₂, hS₁₂⟩ := hpre_nhds
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let V : Set G := interior S₁ ∩ interior S₂ ∩ interior K
  have hV_open : IsOpen V := (isOpen_interior.inter isOpen_interior).inter isOpen_interior
  have h1V : (1 : G) ∈ V :=
    ⟨⟨mem_interior_iff_mem_nhds.mpr hS₁, mem_interior_iff_mem_nhds.mpr hS₂⟩,
      mem_interior_iff_mem_nhds.mpr hK_nhds⟩
  have hV_comp : IsCompact (closure V) :=
    hK_comp.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.inter_subset_right.trans interior_subset) hK_comp.isClosed)
  have hV_disj : ∀ a ∈ V, ∀ b ∈ V, ∀ γ : Γ, a * b⁻¹ = (γ : G) → γ = 1 := by
    intro a ha b hb γ hγ
    have hab : a * b⁻¹ ∈ W :=
      hS₁₂ (Set.mk_mem_prod (interior_subset ha.1.1) (interior_subset hb.1.2))
    exact hW_inter γ (hγ ▸ hab)
  let q : G → G ⧸ Γ := QuotientGroup.mk
  have hq_open : IsOpenMap q := QuotientGroup.isOpenMap_coe
  have hcover : (Set.univ : Set (G ⧸ Γ)) ⊆ ⋃ g : G, q '' ((· * g) '' V) := by
    intro c _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    exact Set.mem_iUnion.mpr ⟨g, g, ⟨1, h1V, one_mul g⟩, rfl⟩
  obtain ⟨s, hs_cover⟩ := isCompact_univ.elim_finite_subcover
    (fun g : G ↦ q '' ((· * g) '' V))
    (fun g ↦ hq_open _ ((Homeomorph.mulRight g).isOpenMap _ hV_open)) hcover
  let n : ℕ := Fintype.card s
  let e : Fin n ≃ s := (Fintype.equivFin s).symm
  let U : Fin n → Set G := fun i ↦ (· * (e i : G)) '' V
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ (Homeomorph.mulRight (e i : G)).isOpenMap _ hV_open
  have hU_comp : ∀ i, IsCompact (closure (U i)) := by
    intro i
    change IsCompact (closure ((Homeomorph.mulRight (e i : G)) '' V))
    rw [((Homeomorph.mulRight (e i : G)).image_closure V).symm]
    exact hV_comp.image (Homeomorph.mulRight (e i : G)).continuous
  have hU_disj : ∀ i, ∀ a ∈ U i, ∀ b ∈ U i, ∀ γ : Γ, (γ : G) * a = b → γ = 1 := by
    intro i a ⟨v₁, hv₁, ha⟩ b ⟨v₂, hv₂, hb⟩ γ hγ
    dsimp only at ha hb
    apply hV_disj v₂ hv₂ v₁ hv₁ γ
    have hmul : (γ : G) * v₁ * (e i : G) = v₂ * (e i : G) := by
      rw [mul_assoc, ha, hb, hγ]
    have hv : (γ : G) * v₁ = v₂ := mul_right_cancel hmul
    rw [← hv, mul_inv_cancel_right]
  have hU_cover : ∀ x : G, ∃ i : Fin n, ∃ γ : Γ, (γ : G) * x ∈ U i := by
    intro x
    have hx : q x ∈ ⋃ g ∈ s, q '' ((· * g) '' V) := hs_cover (Set.mem_univ (q x))
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨g, hg, y, hy, hyx⟩ := hx
    have hquot : (QuotientGroup.mk y : G ⧸ Γ) = QuotientGroup.mk x := hyx
    rw [QuotientGroup.eq] at hquot
    have hγmem : y * x⁻¹ ∈ Γ := by
      have : x⁻¹ * y ∈ Γ := by simpa [mul_inv_rev] using Γ.inv_mem hquot
      rwa [mul_comm] at this
    refine ⟨e.symm ⟨g, hg⟩, ⟨y * x⁻¹, hγmem⟩, ?_⟩
    simpa [U, mul_assoc] using hy
  let sat : Fin n → Set G := fun j ↦ ⋃ γ : Γ, ((γ : G) * ·) '' U j
  have hsat_open : ∀ j, IsOpen (sat j) := fun j ↦
    isOpen_iUnion fun γ ↦ (Homeomorph.mulLeft (γ : G)).isOpenMap _ (hU_open j)
  let piece : Fin n → Set G := fun i ↦ U i \ ⋃ (j : Fin n) (_ : j < i), sat j
  have hpiece_meas : ∀ i, MeasurableSet (piece i) := fun i ↦
    (hU_open i).measurableSet.diff
      (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hsat_open j).measurableSet
  let E : Set G := ⋃ i : Fin n, piece i
  refine ⟨E, MeasurableSet.iUnion hpiece_meas, ?_, ?_⟩
  · have hsub : E ⊆ ⋃ i : Fin n, closure (U i) := by
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨i, subset_closure hi.1⟩
    have hcomp : IsCompact (⋃ i : Fin n, closure (U i)) := isCompact_iUnion hU_comp
    exact hcomp.of_isClosed_subset isClosed_closure (closure_minimal hsub hcomp.isClosed)
  · intro x
    let P : ℕ → Prop := fun k ↦ ∃ hk : k < n, ∃ γ : Γ, (γ : G) * x ∈ U ⟨k, hk⟩
    have hP_ex : ∃ k, P k := by
      obtain ⟨i, γ, hγ⟩ := hU_cover x
      exact ⟨i.1, i.2, γ, hγ⟩
    let k₀ := Nat.find hP_ex
    obtain ⟨hk₀_lt, γ₀, hγ₀⟩ := Nat.find_spec hP_ex
    let i₀ : Fin n := ⟨k₀, hk₀_lt⟩
    have hmem : (γ₀ : G) * x ∈ E := by
      refine Set.mem_iUnion.mpr ⟨i₀, hγ₀, ?_⟩
      intro hbad
      rw [Set.mem_iUnion₂] at hbad
      obtain ⟨j, hj_lt, hjsat⟩ := hbad
      rw [Set.mem_iUnion] at hjsat
      obtain ⟨δ, y, hy, hδy⟩ := hjsat
      refine Nat.find_min hP_ex hj_lt ⟨j.2, δ⁻¹ * γ₀, ?_⟩
      have heq : ((δ⁻¹ * γ₀ : Γ) : G) * x = y := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, ← hδy, inv_mul_cancel_left]
      rwa [heq]
    refine ⟨γ₀, hmem, ?_⟩
    intro γ hγ
    obtain ⟨i, hiU, hi_not⟩ := Set.mem_iUnion.mp hγ
    have hi_eq : i = i₀ := by
      rcases lt_trichotomy i i₀ with hlt | rfl | hgt
      · exact False.elim (Nat.find_min hP_ex hlt ⟨i.2, γ, hiU⟩)
      · rfl
      · exact False.elim <| hi_not <|
          Set.mem_iUnion₂.mpr ⟨i₀, hgt, Set.mem_iUnion.mpr ⟨γ * γ₀⁻¹, (γ₀ : G) * x, hγ₀, by
            simp [mul_assoc]⟩⟩
    subst hi_eq
    exact mul_inv_eq_one.mp <|
      hU_disj i₀ _ hγ₀ _ hiU (γ * γ₀⁻¹) (by simp [mul_assoc])

/-! ### Countability and second-countability of adeles and ideles -/

variable (K : Type*) [Field K] [NumberField K]

/-- The ring of integers of a number field is countable. -/
theorem countable_ringOfIntegers : Countable (𝓞 K) := by
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  have _ : Finite (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) := inferInstance
  exact Function.Injective.countable b.equivFun.injective

/-- A number field `K` is countable. -/
theorem countable_numberField : Countable K := by
  let b := Module.finBasis ℚ K
  exact Function.Injective.countable b.equivFun.injective

/-- The group of nonzero elements `Kˣ` of a number field is countable. -/
instance instCountableUnitsNumberField : Countable Kˣ := by
  have _ : Countable K := countable_numberField K
  exact Function.Injective.countable (f := Units.val) (fun _ _ h ↦ Units.ext h)

/-- The set of nonzero prime ideals of `𝓞 K` is countable. -/
private theorem countable_heightOneSpectrum : Countable (HeightOneSpectrum (𝓞 K)) := by
  have _ : Countable (𝓞 K) := countable_ringOfIntegers K
  have hsurj : Function.Surjective (fun s : Finset (𝓞 K) ↦ Ideal.span (s : Set (𝓞 K))) := by
    intro I
    obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg (𝓞 K)).mp inferInstance I
    exact ⟨s, hs⟩
  have _ : Countable (Ideal (𝓞 K)) := hsurj.countable
  exact Function.Injective.countable (fun _ _ h ↦ HeightOneSpectrum.ext h)

/-- The infinite adele ring of a number field is second-countable. -/
instance instSecondCountableTopologyInfiniteAdeleRing :
    SecondCountableTopology (InfiniteAdeleRing K) :=
  (InfiniteAdeleRing.homeomorphMixedSpace K).secondCountableTopology

/-- The finite adele ring of a number field is second-countable. -/
instance instSecondCountableTopologyFiniteAdeleRing :
    SecondCountableTopology (FiniteAdeleRing (𝓞 K) K) := by
  classical
  have _ : Countable (HeightOneSpectrum (𝓞 K)) := countable_heightOneSpectrum K
  have _ : Countable (𝓞 K) := countable_ringOfIntegers K
  have _ : ∀ v : HeightOneSpectrum (𝓞 K),
      IsNonarchimedeanLocalField (v.adicCompletion K) := fun _ ↦ inferInstance
  have _ : ∀ v : HeightOneSpectrum (𝓞 K),
      SecondCountableTopology (v.adicCompletion K) := fun _ ↦ inferInstance
  have _ : ∀ v : HeightOneSpectrum (𝓞 K),
      SecondCountableTopology (v.adicCompletionIntegers K) := fun _ ↦ inferInstance
  have h_int_sc : SecondCountableTopology (FiniteAdeleRing.integralAdeles (𝓞 K) K) := by
    have hemb := FiniteAdeleRing.isEmbedding_integralEmbedding (R := 𝓞 K) (K := K)
    let e : (∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletionIntegers K) ≃ₜ
        FiniteAdeleRing.integralAdeles (𝓞 K) K :=
      hemb.toHomeomorph.trans
        (Homeomorph.setCongr (FiniteAdeleRing.range_integralEmbedding (R := 𝓞 K) (K := K)))
    exact e.symm.secondCountableTopology
  let mulHomeo (b : (𝓞 K)⁰) : FiniteAdeleRing (𝓞 K) K ≃ₜ FiniteAdeleRing (𝓞 K) K :=
    let hb0 : algebraMap (𝓞 K) K b.1 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    let c : FiniteAdeleRing (𝓞 K) K :=
      algebraMap K (FiniteAdeleRing (𝓞 K) K) (algebraMap (𝓞 K) K b.1)⁻¹
    let cinv : FiniteAdeleRing (𝓞 K) K :=
      algebraMap K (FiniteAdeleRing (𝓞 K) K) (algebraMap (𝓞 K) K b.1)
    { toFun := (· * c)
      invFun := (· * cinv)
      left_inv := fun a ↦ by
        simp only [c, cinv, mul_assoc, ← map_mul, inv_mul_cancel₀ hb0, map_one, mul_one]
      right_inv := fun a ↦ by
        simp only [c, cinv, mul_assoc, ← map_mul, mul_inv_cancel₀ hb0, map_one, mul_one]
      continuous_toFun := continuous_id.mul continuous_const
      continuous_invFun := continuous_id.mul continuous_const }
  let U : (𝓞 K)⁰ → Set (FiniteAdeleRing (𝓞 K) K) := fun b ↦
    mulHomeo b '' (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K))
  have hU_open : ∀ b : (𝓞 K)⁰, IsOpen (U b) := fun b ↦
    (mulHomeo b).isOpenMap _ (FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K)
  have hU_sc : ∀ b : (𝓞 K)⁰, SecondCountableTopology (U b) := fun b ↦
    ((mulHomeo b).image (FiniteAdeleRing.integralAdeles (𝓞 K) K :
      Set (FiniteAdeleRing (𝓞 K) K))).symm.secondCountableTopology
  have hU_cover : ⋃ b : (𝓞 K)⁰, U b = Set.univ := by
    refine Set.eq_univ_of_forall fun a ↦ Set.mem_iUnion.mpr ?_
    obtain ⟨b, hb0, hb⟩ := FiniteAdeleRing.mul_nonZeroDivisor_mem_integralAdeles a
    have hb' : algebraMap (𝓞 K) K b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb0
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K] at hb
    refine ⟨⟨b, hb0⟩, _, hb, ?_⟩
    change a * algebraMap K (FiniteAdeleRing (𝓞 K) K) (algebraMap (𝓞 K) K b) *
        algebraMap K (FiniteAdeleRing (𝓞 K) K) (algebraMap (𝓞 K) K b)⁻¹ = a
    rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hb', map_one, mul_one]
  exact TopologicalSpace.secondCountableTopology_of_countable_cover hU_open hU_cover

/-- The full adele ring of a number field is second-countable. -/
instance instSecondCountableTopologyAdeleRing :
    SecondCountableTopology (AdeleRing (𝓞 K) K) :=
  inferInstanceAs <| SecondCountableTopology (InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K)

/-- The idele group of a number field is second-countable. -/
instance instSecondCountableTopologyIdeleGroup :
    SecondCountableTopology (IdeleGroup (𝓞 K) K) := by
  have _ : SecondCountableTopology (AdeleRing (𝓞 K) K)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

/-- The idele class group of a number field is second-countable. -/
instance instSecondCountableTopologyIdeleClassGroup :
    SecondCountableTopology (IdeleClassGroup (𝓞 K) K) :=
  QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology

/-! ### The norm-one idele group and isomorphism `GL₁(𝔸_K)¹ / Kˣ ≃ₜ* C_K¹` -/

/-- The **norm-one idele group** `GL₁(𝔸_K)¹`: the kernel of the idele norm `ideleNorm : 𝕀_K → ℝ>0`.
-/
def ideleNormOne : Subgroup (IdeleGroup (𝓞 K) K) :=
  (ideleNorm (K := K)).ker

variable {K} in
/-- An idele lies in `ideleNormOne K` if and only if its idele norm equals `1`. -/
@[simp]
theorem mem_ideleNormOne_iff {x : IdeleGroup (𝓞 K) K} :
    x ∈ ideleNormOne K ↔ ideleNorm x = 1 :=
  MonoidHom.mem_ker

/-- The norm-one idele group is closed in the idele group. -/
theorem isClosed_ideleNormOne :
    IsClosed (ideleNormOne K : Set (IdeleGroup (𝓞 K) K)) :=
  isClosed_singleton.preimage (continuous_ideleNorm (K := K))

/-- The norm-one idele group is locally compact. -/
instance instLocallyCompactSpaceIdeleNormOne : LocallyCompactSpace (ideleNormOne K) :=
  (isClosed_ideleNormOne K).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The norm-one idele group is second-countable. -/
instance instSecondCountableTopologyIdeleNormOne : SecondCountableTopology (ideleNormOne K) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

/-- The diagonal embedding of `Kˣ` into the norm-one idele group `GL₁(𝔸_K)¹`, well-defined by the
product formula. -/
def unitEmbeddingNormOne : Kˣ →* ideleNormOne K :=
  (IdeleGroup.unitEmbedding (𝓞 K) K).codRestrict (ideleNormOne K)
    (fun x ↦ mem_ideleNormOne_iff.mpr (ideleNorm_unitEmbedding x))

variable {K} in
/-- Coercing `unitEmbeddingNormOne K x` to `IdeleGroup (𝓞 K) K` gives `unitEmbedding (𝓞 K) K x`. -/
@[simp]
theorem coe_unitEmbeddingNormOne (x : Kˣ) :
    (unitEmbeddingNormOne K x : IdeleGroup (𝓞 K) K) = IdeleGroup.unitEmbedding (𝓞 K) K x := by
  rw [unitEmbeddingNormOne, MonoidHom.codRestrict_apply]

/-- The diagonal embedding `Kˣ →* GL₁(𝔸_K)¹` is injective. -/
theorem unitEmbeddingNormOne_injective : Function.Injective (unitEmbeddingNormOne K) := by
  intro x y h
  have hval : (IdeleGroup.unitEmbedding (𝓞 K) K x : AdeleRing (𝓞 K) K) =
      (IdeleGroup.unitEmbedding (𝓞 K) K y : AdeleRing (𝓞 K) K) :=
    congrArg (fun z : ideleNormOne K ↦ ((z : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) h
  rw [IdeleGroup.val_unitEmbedding_apply, IdeleGroup.val_unitEmbedding_apply] at hval
  exact Units.ext (AdeleRing.algebraMap_injective (𝓞 K) K hval)

/-- The **principal norm-one subgroup**: the diagonal copy of `Kˣ` inside `GL₁(𝔸_K)¹`. -/
def principalNormOneSubgroup : Subgroup (ideleNormOne K) :=
  (unitEmbeddingNormOne K).range

variable {K} in
/-- A norm-one idele is principal if and only if its underlying idele is principal. -/
theorem mem_principalNormOneSubgroup_iff {h : ideleNormOne K} :
    h ∈ principalNormOneSubgroup K ↔
      (h : IdeleGroup (𝓞 K) K) ∈ IdeleGroup.principalSubgroup (𝓞 K) K := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩

/-- The principal norm-one subgroup is discrete in `GL₁(𝔸_K)¹`. -/
instance discreteTopology_principalNormOneSubgroup :
    DiscreteTopology (principalNormOneSubgroup K) := by
  let f : principalNormOneSubgroup K → AdeleRing.principalSubgroup (𝓞 K) K := fun h ↦
    ⟨((h.1 : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K),
      (IdeleGroup.mem_principalSubgroup_iff (𝓞 K) K h.1.1).mp
        (mem_principalNormOneSubgroup_iff.mp h.2)⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk
      (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)) _
  have hf_inj : Function.Injective f := fun _ _ hab ↦
    Subtype.ext (Subtype.ext (Units.ext (congrArg Subtype.val hab)))
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

/-- The principal norm-one subgroup is closed in `GL₁(𝔸_K)¹`. -/
theorem isClosed_principalNormOneSubgroup :
    IsClosed (principalNormOneSubgroup K : Set (ideleNormOne K)) :=
  Subgroup.isClosed_of_discreteTopology

/-- The canonical continuous quotient homomorphism `GL₁(𝔸_K)¹ →ₜ* C_K¹`. -/
def normOneQuotientHom : ideleNormOne K →ₜ* IdeleClassGroup.normOne K where
  toMonoidHom :=
    ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
      (ideleNormOne K).subtype).codRestrict (IdeleClassGroup.normOne K)
      (fun h ↦ IdeleClassGroup.mk_mem_normOne_iff.mpr (mem_ideleNormOne_iff.mp h.2))
  continuous_toFun :=
    Continuous.subtype_mk (continuous_quot_mk.comp continuous_subtype_val) _

variable {K} in
/-- The underlying idele class of `normOneQuotientHom K h` is `QuotientGroup.mk h.1`. -/
@[simp]
theorem coe_normOneQuotientHom (h : ideleNormOne K) :
    (normOneQuotientHom K h : IdeleClassGroup (𝓞 K) K) =
      (QuotientGroup.mk (h : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K) := by
  rw [normOneQuotientHom]
  rfl

/-- The quotient homomorphism `GL₁(𝔸_K)¹ →ₜ* C_K¹` is surjective. -/
theorem normOneQuotientHom_surjective : Function.Surjective (normOneQuotientHom K) := by
  rintro ⟨c, hc⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  exact ⟨⟨x, mem_ideleNormOne_iff.mpr (IdeleClassGroup.mk_mem_normOne_iff.mp hc)⟩,
    Subtype.ext rfl⟩

/-- The kernel of `GL₁(𝔸_K)¹ →ₜ* C_K¹` is the principal norm-one subgroup `Kˣ`. -/
theorem ker_normOneQuotientHom :
    (normOneQuotientHom K).toMonoidHom.ker = principalNormOneSubgroup K := by
  ext h
  rw [MonoidHom.mem_ker, Subtype.ext_iff]
  change (normOneQuotientHom K h : IdeleClassGroup (𝓞 K) K) = 1 ↔ _
  rw [coe_normOneQuotientHom, QuotientGroup.eq_one_iff, mem_principalNormOneSubgroup_iff]

/-- The quotient homomorphism `GL₁(𝔸_K)¹ →ₜ* C_K¹` is an open quotient map. -/
theorem isOpenQuotientMap_normOneQuotientHom : IsOpenQuotientMap (normOneQuotientHom K) := by
  refine ⟨normOneQuotientHom_surjective K, (normOneQuotientHom K).continuous, ?_⟩
  intro U hU
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV_open, rfl⟩ := hU
  have hqV : IsOpen ((QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K) '' V) :=
    QuotientGroup.isOpenMap_coe V hV_open
  rw [isOpen_induced_iff]
  refine ⟨QuotientGroup.mk '' V, hqV, ?_⟩
  ext c
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨x, hxV, hxc⟩
    have hx1 : ideleNorm x = 1 := by
      have hc1 : ideleClassNorm (c : IdeleClassGroup (𝓞 K) K) = 1 :=
        IdeleClassGroup.mem_normOne_iff.mp c.2
      rw [← hxc, ideleClassNorm_mk] at hc1
      exact hc1
    exact ⟨⟨x, mem_ideleNormOne_iff.mpr hx1⟩, hxV, Subtype.ext hxc⟩
  · rintro ⟨h, hhV, rfl⟩
    exact ⟨h.1, hhV, rfl⟩

/-- **Topological isomorphism `GL₁(𝔸_K)¹ / Kˣ ≃ₜ* C_K¹`**: the norm-one idele class group is
canonically isomorphic as a topological group to the quotient of the norm-one ideles by `Kˣ`. -/
def normOneQuotientEquiv :
    ideleNormOne K ⧸ principalNormOneSubgroup K ≃ₜ* IdeleClassGroup.normOne K :=
  ((ContinuousMulEquiv.refl _).quotientCongr (principalNormOneSubgroup K)
      (normOneQuotientHom K).toMonoidHom.ker
      (by
        rw [ker_normOneQuotientHom]
        ext h
        simp)).trans <|
    ContinuousMulEquiv.quotientKerEquivOfSurjective (normOneQuotientHom K).toMonoidHom
      ((isOpenQuotientMap_normOneQuotientHom K).isOpenMap.isStrictMap
        (normOneQuotientHom K).continuous)
      (normOneQuotientHom_surjective K)

variable {K} in
/-- Evaluating `normOneQuotientEquiv K` on a coset gives `normOneQuotientHom K`. -/
@[simp]
theorem normOneQuotientEquiv_mk (h : ideleNormOne K) :
    normOneQuotientEquiv K (QuotientGroup.mk h) = normOneQuotientHom K h := by
  rw [normOneQuotientEquiv, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.quotientCongr_mk,
    ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk, ContinuousMulEquiv.refl_apply]
  rfl

/-- The quotient `GL₁(𝔸_K)¹ / Kˣ` is compact. -/
instance compactSpace_ideleNormOne_quotient :
    CompactSpace (ideleNormOne K ⧸ principalNormOneSubgroup K) :=
  (normOneQuotientEquiv K).symm.compactSpace

/-! ### Explicit class-group fundamental domain `E_K¹` for `Kˣ` on `GL₁(𝔸_K)¹` -/

/-- The finite component of a product of adeles is the product of the finite components. -/
private theorem adele_snd_mul (a b : AdeleRing (𝓞 K) K) : (a * b).2 = a.2 * b.2 :=
  rfl

/-- Any everywhere-integral finite idele has idele norm `1`. -/
private theorem ideleNorm_ofFiniteIdele_of_mem_integralUnits {u : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hu : u ∈ FiniteAdeleRing.integralUnits (𝓞 K) K) :
    ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 K) K u) = 1 := by
  ext
  rw [coe_ideleNorm]
  have hfin1 : ∀ v : HeightOneSpectrum (𝓞 K),
      ‖(v.ideleFiniteCoord (IdeleGroup.ofFiniteIdele (𝓞 K) K u) : v.adicCompletion K)‖ = 1 := by
    intro v
    have hv :=
      FiniteAdeleRing.mem_integralUnits_iff_forall_mem_adicCompletionIntegers.mp hu v
    have h₁ : ‖(v.ideleFiniteCoord (IdeleGroup.ofFiniteIdele (𝓞 K) K u) :
        v.adicCompletion K)‖ ≤ 1 :=
      Valued.toNormedField.norm_le_one_iff.mpr <| by
        simpa only [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele,
          HeightOneSpectrum.mem_adicCompletionIntegers] using hv.1
    have h₂ : ‖(v.ideleFiniteCoord (IdeleGroup.ofFiniteIdele (𝓞 K) K u)⁻¹ :
        v.adicCompletion K)‖ ≤ 1 :=
      Valued.toNormedField.norm_le_one_iff.mpr <| by
        simpa only [HeightOneSpectrum.coe_ideleFiniteCoord, ← map_inv,
          IdeleGroup.coe_ofFiniteIdele, HeightOneSpectrum.mem_adicCompletionIntegers] using hv.2
    have hmul : ‖(v.ideleFiniteCoord (IdeleGroup.ofFiniteIdele (𝓞 K) K u) :
        v.adicCompletion K)‖ *
        ‖(v.ideleFiniteCoord (IdeleGroup.ofFiniteIdele (𝓞 K) K u)⁻¹ :
        v.adicCompletion K)‖ = 1 := by
      rw [← norm_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, norm_one]
    nlinarith [norm_nonneg (v.ideleFiniteCoord (IdeleGroup.ofFiniteIdele (𝓞 K) K u) :
        v.adicCompletion K),
      norm_nonneg (v.ideleFiniteCoord (IdeleGroup.ofFiniteIdele (𝓞 K) K u)⁻¹ :
        v.adicCompletion K)]
  have hprod : ∏ᶠ v : HeightOneSpectrum (𝓞 K),
      ‖(v.ideleFiniteCoord (IdeleGroup.ofFiniteIdele (𝓞 K) K u) : v.adicCompletion K)‖ = 1 := by
    simp_rw [hfin1]
    exact finprod_one
  rw [hprod, mul_one]
  simp

/-- The closed subgroup of norm-one infinite ideles `GL₁(K_∞)¹`. -/
def infiniteIdeleNormOne : Subgroup (InfiniteAdeleRing K)ˣ :=
  (ideleNorm.comp (IdeleGroup.ofInfiniteIdele (𝓞 K) K)).ker

variable {K} in
/-- An infinite idele has norm one iff `ofInfiniteIdele` has idele norm `1`. -/
@[simp]
theorem mem_infiniteIdeleNormOne_iff {x : (InfiniteAdeleRing K)ˣ} :
    x ∈ infiniteIdeleNormOne K ↔ ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 K) K x) = 1 :=
  MonoidHom.mem_ker

/-- `IdeleGroup.ofInfiniteIdele` is continuous. -/
private theorem continuous_ofInfiniteIdele :
    Continuous (IdeleGroup.ofInfiniteIdele (𝓞 K) K) := by
  have h_eq : (IdeleGroup.ofInfiniteIdele (𝓞 K) K : (InfiniteAdeleRing K)ˣ → IdeleGroup (𝓞 K) K) =
      Units.map (MonoidHom.inl (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) := by
    funext a
    exact Units.ext (IdeleGroup.coe_ofInfiniteIdele (𝓞 K) K a)
  rw [h_eq]
  exact Continuous.units_map
    (f := MonoidHom.inl (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))
    (continuous_id.prodMk continuous_const)

/-- `IdeleGroup.ofFiniteIdele` is continuous. -/
private theorem continuous_ofFiniteIdele :
    Continuous (IdeleGroup.ofFiniteIdele (𝓞 K) K) := by
  have h_eq : (IdeleGroup.ofFiniteIdele (𝓞 K) K :
        (FiniteAdeleRing (𝓞 K) K)ˣ → IdeleGroup (𝓞 K) K) =
      Units.map (MonoidHom.inr (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) := by
    funext a
    exact Units.ext (IdeleGroup.coe_ofFiniteIdele (𝓞 K) K a)
  rw [h_eq]
  exact Continuous.units_map
    (f := MonoidHom.inr (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))
    (continuous_const.prodMk continuous_id)

/-- `IdeleGroup.toFiniteIdele` is continuous. -/
private theorem continuous_toFiniteIdele :
    Continuous (IdeleGroup.toFiniteIdele (𝓞 K) K) := by
  have h_eq : (IdeleGroup.toFiniteIdele (𝓞 K) K :
        IdeleGroup (𝓞 K) K → (FiniteAdeleRing (𝓞 K) K)ˣ) =
      Units.map (MonoidHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) := by
    funext x
    exact Units.ext (IdeleGroup.coe_toFiniteIdele (𝓞 K) K x)
  rw [h_eq]
  exact Continuous.units_map
    (f := MonoidHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) continuous_snd

/-- `GL₁(K_∞)¹` is closed in `(InfiniteAdeleRing K)ˣ`. -/
theorem isClosed_infiniteIdeleNormOne :
    IsClosed (infiniteIdeleNormOne K : Set (InfiniteAdeleRing K)ˣ) :=
  isClosed_singleton.preimage <|
    (continuous_ideleNorm (K := K)).comp (continuous_ofInfiniteIdele K)

/-- `GL₁(K_∞)¹` is locally compact. -/
instance instLocallyCompactSpaceInfiniteIdeleNormOne :
    LocallyCompactSpace (infiniteIdeleNormOne K) := by
  have _ : LocallyCompactSpace (InfiniteAdeleRing K) :=
    (InfiniteAdeleRing.homeomorphMixedSpace K).isClosedEmbedding.locallyCompactSpace
  exact (isClosed_infiniteIdeleNormOne K).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- An idele decomposes as the product of its infinite and finite parts. -/
private theorem idele_eq_ofInfiniteIdele_mul_ofFiniteIdele (z : IdeleGroup (𝓞 K) K) :
    IdeleGroup.ofInfiniteIdele (𝓞 K) K
        (Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) z) *
      IdeleGroup.ofFiniteIdele (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K z) = z := by
  apply Units.ext
  apply Prod.ext
  · simp [AdeleRing.fst_mul]
  · simp [adele_snd_mul]

/-- The embedding of global units `(𝓞 K)ˣ` into `GL₁(K_∞)¹`. -/
def unitEmbeddingInfiniteNormOne : (𝓞 K)ˣ →* infiniteIdeleNormOne K where
  toFun u :=
    let x := IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K) u)
    ⟨Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) x, by
      rw [mem_infiniteIdeleNormOne_iff]
      have hfin : IdeleGroup.toFiniteIdele (𝓞 K) K x ∈ FiniteAdeleRing.integralUnits (𝓞 K) K := by
        simp [x]
      have htot := congrArg ideleNorm (idele_eq_ofInfiniteIdele_mul_ofFiniteIdele K x)
      rw [map_mul, ideleNorm_ofFiniteIdele_of_mem_integralUnits K hfin, mul_one,
        ideleNorm_unitEmbedding] at htot
      exact htot⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

/-- The image of `(𝓞 K)ˣ` inside `GL₁(K_∞)¹`. -/
def globalUnitsInfiniteSubgroup : Subgroup (infiniteIdeleNormOne K) :=
  (unitEmbeddingInfiniteNormOne K).range

/-- Embedding of `GL₁(K_∞)¹ × 𝒪̂_Kˣ` into `GL₁(𝔸_K)¹`. -/
def normOneOfInfiniteIntegral :
    infiniteIdeleNormOne K × FiniteAdeleRing.integralUnits (𝓞 K) K →* ideleNormOne K where
  toFun p :=
    ⟨IdeleGroup.ofInfiniteIdele (𝓞 K) K p.1.1 * IdeleGroup.ofFiniteIdele (𝓞 K) K p.2.1, by
      rw [mem_ideleNormOne_iff, map_mul, mem_infiniteIdeleNormOne_iff.mp p.1.2,
        ideleNorm_ofFiniteIdele_of_mem_integralUnits K p.2.2, one_mul]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext <| by
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul]
    ac_rfl

/-- Continuity of `normOneOfInfiniteIntegral`. -/
theorem continuous_normOneOfInfiniteIntegral :
    Continuous (normOneOfInfiniteIntegral K) :=
  Continuous.subtype_mk
    (((continuous_ofInfiniteIdele K).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_ofFiniteIdele K).comp (continuous_subtype_val.comp continuous_snd))) _

/-- `normOneOfInfiniteIntegral` is an open embedding onto the open subgroup of norm-one ideles
whose finite component lies in `𝒪̂_Kˣ`. -/
theorem isOpenEmbedding_normOneOfInfiniteIntegral :
    Topology.IsOpenEmbedding (normOneOfInfiniteIntegral K) := by
  let U : Set (ideleNormOne K) :=
    {h | IdeleGroup.toFiniteIdele (𝓞 K) K h.1 ∈ FiniteAdeleRing.integralUnits (𝓞 K) K}
  have hU_open : IsOpen U :=
    (TauCeti.isOpen_integralUnits (𝓞 K) K).preimage
      ((continuous_toFiniteIdele K).comp continuous_subtype_val)
  let invFun : U → infiniteIdeleNormOne K × FiniteAdeleRing.integralUnits (𝓞 K) K := fun h ↦
    (⟨Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) h.1.1, by
      rw [mem_infiniteIdeleNormOne_iff]
      have htot := congrArg ideleNorm (idele_eq_ofInfiniteIdele_mul_ofFiniteIdele K h.1.1)
      rw [map_mul, ideleNorm_ofFiniteIdele_of_mem_integralUnits K h.2, mul_one,
        mem_ideleNormOne_iff.mp h.1.2] at htot
      exact htot⟩,
      ⟨IdeleGroup.toFiniteIdele (𝓞 K) K h.1.1, h.2⟩)
  have hinv_cont : Continuous invFun :=
    ((Continuous.units_map
      (f := MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) continuous_fst).comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ |>.prodMk
      (((continuous_toFiniteIdele K).comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
  have hmemU : ∀ p, normOneOfInfiniteIntegral K p ∈ U := fun p ↦ by
    change IdeleGroup.toFiniteIdele (𝓞 K) K (normOneOfInfiniteIntegral K p).1 ∈
      FiniteAdeleRing.integralUnits (𝓞 K) K
    simp [normOneOfInfiniteIntegral, p.2.2]
  let e : (infiniteIdeleNormOne K × FiniteAdeleRing.integralUnits (𝓞 K) K) ≃ₜ U :=
    { toFun := fun p ↦ ⟨normOneOfInfiniteIntegral K p, hmemU p⟩
      invFun := invFun
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by
        refine Prod.ext (Subtype.ext (Units.ext ?_)) (Subtype.ext (Units.ext ?_))
        · simp [invFun, normOneOfInfiniteIntegral]
        · simp [invFun, normOneOfInfiniteIntegral]
      right_inv := fun ⟨⟨h, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (by
        apply Units.ext
        apply Prod.ext
        · simp [invFun, normOneOfInfiniteIntegral, AdeleRing.fst_mul]
        · simp [invFun, normOneOfInfiniteIntegral, adele_snd_mul]))
      continuous_toFun := Continuous.subtype_mk (continuous_normOneOfInfiniteIntegral K) _
      continuous_invFun := hinv_cont }
  exact hU_open.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- The subgroup `(𝓞 K)ˣ` is discrete in `GL₁(K_∞)¹`. -/
instance discreteTopology_globalUnitsInfiniteSubgroup :
    DiscreteTopology (globalUnitsInfiniteSubgroup K) := by
  let U : Set (infiniteIdeleNormOne K) :=
    ⋂ w : InfinitePlace K, {x | ‖(x.1 : InfiniteAdeleRing K) w - 1‖ < 1}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun w ↦ isOpen_lt
      (((continuous_apply w).comp (Units.continuous_val.comp continuous_subtype_val)).sub
        continuous_const).norm continuous_const
  rw [discreteTopology_iff_isOpen_singleton_one]
  convert hU_open.preimage continuous_subtype_val
  ext ⟨_, u, rfl⟩
  simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq, U]
  constructor
  · intro h
    have h1 : (unitEmbeddingInfiniteNormOne K u).1 = 1 :=
      congrArg (fun z : globalUnitsInfiniteSubgroup K ↦ z.1.1) h
    intro w
    rw [h1]
    have h1w : ((1 : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) w = 1 := rfl
    rw [h1w, sub_self, norm_zero]
    exact zero_lt_one
  · intro h
    have hzero : algebraMap (𝓞 K) K ((u : 𝓞 K) - 1) = 0 := by
      refine eq_zero_of_forall_norm_lt_one_of_mem_integralAdeles (K := K) (fun w ↦ ?_) ?_
      · have hw := h w
        have hval : ((unitEmbeddingInfiniteNormOne K u).1 : InfiniteAdeleRing K) w - 1 =
            (algebraMap K (AdeleRing (𝓞 K) K) (algebraMap (𝓞 K) K ((u : 𝓞 K) - 1))).1 w := by
          simp only [map_sub, map_one, unitEmbeddingInfiniteNormOne]
          rfl
        rwa [← hval]
      · exact (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 K) _).mpr ⟨_, rfl⟩
    have hu1 : u = 1 := Units.ext <| sub_eq_zero.mp <|
      (IsFractionRing.injective (𝓞 K) K) (by simpa using hzero)
    subst hu1
    simp

/-- The quotient `GL₁(K_∞)¹ / (𝓞 K)ˣ` is compact (Dirichlet's unit theorem). -/
instance compactSpace_infiniteIdeleNormOne_quotient :
    CompactSpace (infiniteIdeleNormOne K ⧸ globalUnitsInfiniteSubgroup K) := by
  classical
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  let F : Set (mixedSpace K) :=
    closure (fundamentalCone.normLeOne K) ∩ {x | mixedEmbedding.norm x = 1}
  have hF : IsCompact F := (fundamentalCone.isBounded_normLeOne K).isCompact_closure.inter_right
    (isClosed_eq (mixedEmbedding.continuous_norm K) continuous_const)
  have hFunit (x : mixedSpace K) (hx : x ∈ F) : IsUnit x :=
    TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mpr (hx.2 ▸ one_ne_zero)
  let G : Set (mixedSpace K) := Ring.inverse '' F
  have hG : IsCompact G := hF.image_of_continuousOn fun x hx ↦
    (NormedRing.inverse_continuousAt (hFunit x hx).unit).continuousWithinAt
  have hC : IsCompact (e.symm '' F) :=
    hF.image (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm K)
  have hD : IsCompact (e.symm '' G) :=
    hG.image (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm K)
  let W : Set (InfiniteAdeleRing K)ˣ :=
    {z | (z : InfiniteAdeleRing K) ∈ e.symm '' F ∧
      ((z⁻¹ : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) ∈ e.symm '' G}
  have hW : IsCompact W := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hC.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hD))
  let W₁ : Set (infiniteIdeleNormOne K) :=
    ((↑) : infiniteIdeleNormOne K → (InfiniteAdeleRing K)ˣ) ⁻¹' W
  have hW₁ : IsCompact W₁ :=
    (isClosed_infiniteIdeleNormOne K).isClosedEmbedding_subtypeVal.isCompact_preimage hW
  have hsurj : (QuotientGroup.mk '' W₁ : Set (infiniteIdeleNormOne K ⧸
      globalUnitsInfiniteSubgroup K)) = Set.univ := by
    refine Set.eq_univ_of_forall fun c ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    let z : IdeleGroup (𝓞 K) K := IdeleGroup.ofInfiniteIdele (𝓞 K) K x.1
    have hzf : IdeleGroup.toFiniteIdele (𝓞 K) K z ∈ FiniteAdeleRing.integralUnits (𝓞 K) K := by
      simp [z]
    have hz1 : ideleNorm z = 1 := mem_infiniteIdeleNormOne_iff.mp x.2
    have hnorm : mixedEmbedding.norm (e (x.1 : InfiniteAdeleRing K)) = 1 := by
      simpa [z, e, hz1] using mixedEmbedding_norm_eq_ideleNorm (K := K) hzf
    obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem (hnorm ▸ one_ne_zero)
    let x' : infiniteIdeleNormOne K := x * unitEmbeddingInfiniteNormOne K u
    have hx'e : e (x'.1 : InfiniteAdeleRing K) = u • e (x.1 : InfiniteAdeleRing K) := by
      have h1 : (x'.1 : InfiniteAdeleRing K) =
          (x.1 : InfiniteAdeleRing K) * (unitEmbeddingInfiniteNormOne K u).1 := rfl
      rw [h1, map_mul, mul_comm, unitSMul_smul, InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
      congr 1
    have hF' : e (x'.1 : InfiniteAdeleRing K) ∈ F := by
      rw [hx'e]
      exact ⟨subset_closure ⟨hu, by simp [hnorm]⟩, by simp [hnorm]⟩
    refine ⟨x', ⟨⟨e (x'.1 : InfiniteAdeleRing K), hF', e.symm_apply_apply _⟩,
      ⟨Ring.inverse (e (x'.1 : InfiniteAdeleRing K)), ⟨_, hF', rfl⟩, ?_⟩⟩, ?_⟩
    · rw [e.symm_apply_eq]
      exact Ring.inverse_unit (Units.map (e : InfiniteAdeleRing K →* mixedSpace K) x'.1)
    · rw [QuotientGroup.eq]
      exact ⟨u⁻¹, by simp [x']⟩
  rw [← isCompact_univ_iff, ← hsurj]
  exact hW₁.image continuous_quot_mk

/-- Existence of the relatively compact Borel strict fundamental domain `E₀` for `(𝓞 K)ˣ` on
`GL₁(K_∞)¹` under the Borel measurable structure. -/
private theorem exists_infiniteNormOneFundamentalDomain :
    @Exists (Set (infiniteIdeleNormOne K)) fun E ↦
      @MeasurableSet _ (borel (infiniteIdeleNormOne K)) E ∧
      IsCompact (closure E) ∧
      ∀ x : infiniteIdeleNormOne K,
        ∃! γ : globalUnitsInfiniteSubgroup K, (γ : infiniteIdeleNormOne K) * x ∈ E := by
  let _ : MeasurableSpace (infiniteIdeleNormOne K) := borel (infiniteIdeleNormOne K)
  have _ : BorelSpace (infiniteIdeleNormOne K) := ⟨rfl⟩
  exact exists_strict_compact_fundamentalDomain (globalUnitsInfiniteSubgroup K)

/-- A relatively compact Borel strict fundamental domain `E₀` for `(𝓞 K)ˣ` acting on
`GL₁(K_∞)¹`. -/
def infiniteNormOneFundamentalDomain : Set (infiniteIdeleNormOne K) :=
  Classical.choose (exists_infiniteNormOneFundamentalDomain K)

/-- The infinite fundamental domain `E₀` is Borel measurable. -/
theorem measurableSet_infiniteNormOneFundamentalDomain
    [MeasurableSpace (infiniteIdeleNormOne K)] [BorelSpace (infiniteIdeleNormOne K)] :
    MeasurableSet (infiniteNormOneFundamentalDomain K) := by
  have hmeas := (Classical.choose_spec (exists_infiniteNormOneFundamentalDomain K)).1
  rwa [BorelSpace.measurable_eq (α := infiniteIdeleNormOne K)]

/-- The closure of `E₀` is compact in `GL₁(K_∞)¹`. -/
theorem isCompact_closure_infiniteNormOneFundamentalDomain :
    IsCompact (closure (infiniteNormOneFundamentalDomain K)) :=
  (Classical.choose_spec (exists_infiniteNormOneFundamentalDomain K)).2.1

/-- Every element of `GL₁(K_∞)¹` has a unique `(𝓞 K)ˣ`-translate in `E₀`. -/
theorem existsUnique_unit_mul_mem_infiniteNormOneFundamentalDomain
    (x : infiniteIdeleNormOne K) :
    ∃! u : (𝓞 K)ˣ, unitEmbeddingInfiniteNormOne K u * x ∈ infiniteNormOneFundamentalDomain K := by
  obtain ⟨⟨_, u, rfl⟩, hu, huniq⟩ :=
    (Classical.choose_spec (exists_infiniteNormOneFundamentalDomain K)).2.2 x
  refine ⟨u, hu, fun v hv ↦ ?_⟩
  have heq : (⟨unitEmbeddingInfiniteNormOne K v, ⟨v, rfl⟩⟩ : globalUnitsInfiniteSubgroup K) =
      ⟨unitEmbeddingInfiniteNormOne K u, ⟨u, rfl⟩⟩ := huniq _ hv
  have h1 : (unitEmbeddingInfiniteNormOne K v).1 = (unitEmbeddingInfiniteNormOne K u).1 :=
    congrArg (fun z : globalUnitsInfiniteSubgroup K ↦ z.1.1) heq
  have hval : algebraMap K (InfiniteAdeleRing K) (algebraMap (𝓞 K) K v) =
      algebraMap K (InfiniteAdeleRing K) (algebraMap (𝓞 K) K u) := by
    have h2 := congrArg Units.val h1
    funext w
    simpa [unitEmbeddingInfiniteNormOne, AdeleRing.algebraMap_fst_apply,
      InfiniteAdeleRing.algebraMap_apply] using congrFun h2 w
  have hmixed : mixedEmbedding K (algebraMap (𝓞 K) K v) =
      mixedEmbedding K (algebraMap (𝓞 K) K u) := by
    rw [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp,
      InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    exact congrArg (InfiniteAdeleRing.ringEquiv_mixedSpace K) hval
  exact Units.ext (IsFractionRing.injective (𝓞 K) K (mixedEmbedding_injective K hmixed))

/-- A family of norm-one idele representatives `g_c ∈ GL₁(𝔸_K)¹` for the ideal class group
`ClassGroup (𝓞 K)`, normalized so that `g_1 = 1`. -/
def classGroupNormOneRep (c : ClassGroup (𝓞 K)) : ideleNormOne K := by
  classical
  exact if hc : c = 1 then 1
  else
    let h := ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq c
    ⟨Classical.choose h, mem_ideleNormOne_iff.mpr (Classical.choose_spec h).1⟩

/-- The trivial ideal class is represented by `1`. -/
@[simp]
theorem classGroupNormOneRep_one : classGroupNormOneRep K 1 = 1 := by
  classical
  simp [classGroupNormOneRep]

/-- The finite component of `classGroupNormOneRep K c` represents the ideal class `c`. -/
theorem toClassGroup_classGroupNormOneRep (c : ClassGroup (𝓞 K)) :
    FiniteAdeleRing.toClassGroup (𝓞 K) K
      (IdeleGroup.toFiniteIdele (𝓞 K) K (classGroupNormOneRep K c).1) = c := by
  classical
  by_cases hc : c = 1
  · subst hc
    simp [classGroupNormOneRep_one]
  · simp only [classGroupNormOneRep, hc, ↓reduceDIte]
    exact (Classical.choose_spec (ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq c)).2

/-- The **explicit idelic fundamental domain** `E_K¹ ⊂ GL₁(𝔸_K)¹` for `Kˣ`, constructed as the
finite union over ideal classes `c ∈ Cl(K)` of the translates `g_c · (E₀ × 𝒪̂_Kˣ)`, where
`g₁ = 1` and `|g_c|_K = 1`. -/
def ideleNormOneFundamentalDomain : Set (ideleNormOne K) :=
  ⋃ c : ClassGroup (𝓞 K),
    ((classGroupNormOneRep K c) * ·) ''
      (normOneOfInfiniteIntegral K ''
        (infiniteNormOneFundamentalDomain K ×ˢ
          (Set.univ : Set (FiniteAdeleRing.integralUnits (𝓞 K) K))))

/-- The base tile `E₀ × 𝒪̂_Kˣ` inside `GL₁(𝔸_K)¹` is Borel measurable. -/
private theorem measurableSet_baseTile
    [MeasurableSpace (ideleNormOne K)] [BorelSpace (ideleNormOne K)] :
    MeasurableSet (normOneOfInfiniteIntegral K ''
      (infiniteNormOneFundamentalDomain K ×ˢ
        (Set.univ : Set (FiniteAdeleRing.integralUnits (𝓞 K) K)))) := by
  let _ : MeasurableSpace (infiniteIdeleNormOne K) := borel _
  have _ : BorelSpace (infiniteIdeleNormOne K) := ⟨rfl⟩
  let _ : MeasurableSpace (FiniteAdeleRing.integralUnits (𝓞 K) K) := borel _
  have _ : BorelSpace (FiniteAdeleRing.integralUnits (𝓞 K) K) := ⟨rfl⟩
  have _ : SecondCountableTopology (InfiniteAdeleRing K)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  have _ : SecondCountableTopology (InfiniteAdeleRing K)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  have _ : SecondCountableTopology (infiniteIdeleNormOne K) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : SecondCountableTopology (FiniteAdeleRing (𝓞 K) K)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  have _ : SecondCountableTopology (FiniteAdeleRing (𝓞 K) K)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  have _ : SecondCountableTopology (FiniteAdeleRing.integralUnits (𝓞 K) K) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : BorelSpace (infiniteIdeleNormOne K × FiniteAdeleRing.integralUnits (𝓞 K) K) :=
    Prod.borelSpace
  have hprod : MeasurableSet (infiniteNormOneFundamentalDomain K ×ˢ
      (Set.univ : Set (FiniteAdeleRing.integralUnits (𝓞 K) K))) :=
    (measurableSet_infiniteNormOneFundamentalDomain K).prod MeasurableSet.univ
  exact (isOpenEmbedding_normOneOfInfiniteIntegral K).measurableEmbedding.measurableSet_image.mpr
    hprod

/-- The explicit idelic fundamental domain `E_K¹` is Borel measurable in `GL₁(𝔸_K)¹`. -/
theorem measurableSet_ideleNormOneFundamentalDomain
    [MeasurableSpace (ideleNormOne K)] [BorelSpace (ideleNormOne K)] :
    MeasurableSet (ideleNormOneFundamentalDomain K) :=
  MeasurableSet.iUnion fun c ↦
    (Homeomorph.mulLeft (classGroupNormOneRep K c)).measurableEmbedding.measurableSet_image.mpr
      (measurableSet_baseTile K)

/-- The explicit idelic fundamental domain `E_K¹` is relatively compact in `GL₁(𝔸_K)¹`. -/
theorem isCompact_closure_ideleNormOneFundamentalDomain :
    IsCompact (closure (ideleNormOneFundamentalDomain K)) := by
  have _ : CompactSpace (FiniteAdeleRing.integralUnits (𝓞 K) K) :=
    isCompact_iff_compactSpace.mp (TauCeti.isCompact_integralUnits (𝓞 K) K)
  have hbase_comp : IsCompact (closure (normOneOfInfiniteIntegral K ''
      (infiniteNormOneFundamentalDomain K ×ˢ
        (Set.univ : Set (FiniteAdeleRing.integralUnits (𝓞 K) K))))) := by
    have hprod : IsCompact (closure (infiniteNormOneFundamentalDomain K) ×ˢ
        (Set.univ : Set (FiniteAdeleRing.integralUnits (𝓞 K) K))) :=
      (isCompact_closure_infiniteNormOneFundamentalDomain K).prod isCompact_univ
    have himg : IsCompact (normOneOfInfiniteIntegral K ''
        (closure (infiniteNormOneFundamentalDomain K) ×ˢ
          (Set.univ : Set (FiniteAdeleRing.integralUnits (𝓞 K) K)))) :=
      hprod.image (continuous_normOneOfInfiniteIntegral K)
    exact himg.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.image_mono (Set.prod_mono subset_closure subset_rfl)) himg.isClosed)
  have hfinite : IsCompact (⋃ c : ClassGroup (𝓞 K),
      closure (((classGroupNormOneRep K c) * ·) ''
        (normOneOfInfiniteIntegral K ''
          (infiniteNormOneFundamentalDomain K ×ˢ
            (Set.univ : Set (FiniteAdeleRing.integralUnits (𝓞 K) K)))))) := by
    refine isCompact_iUnion fun c ↦ ?_
    change IsCompact (closure ((Homeomorph.mulLeft (classGroupNormOneRep K c)) '' _))
    rw [((Homeomorph.mulLeft (classGroupNormOneRep K c)).image_closure _).symm]
    exact hbase_comp.image (Homeomorph.mulLeft (classGroupNormOneRep K c)).continuous
  refine hfinite.of_isClosed_subset isClosed_closure (closure_minimal ?_ hfinite.isClosed)
  intro x hx
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨c, subset_closure hc⟩

/-- **Strict fundamental domain property of `E_K¹`**: every norm-one idele `h ∈ GL₁(𝔸_K)¹` admits a
unique `ξ ∈ Kˣ` such that `ξ · h ∈ E_K¹`. -/
theorem existsUnique_unitEmbeddingNormOne_mul_mem_fundamentalDomain (h : ideleNormOne K) :
    ∃! ξ : Kˣ, unitEmbeddingNormOne K ξ * h ∈ ideleNormOneFundamentalDomain K := by
  let c : ClassGroup (𝓞 K) :=
    FiniteAdeleRing.toClassGroup (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K h.1)
  have hker : IdeleGroup.toFiniteIdele (𝓞 K) K ((classGroupNormOneRep K c)⁻¹ * h).1 ∈
      FiniteAdeleRing.integralUnits (𝓞 K) K ⊔ (FiniteAdeleRing.unitEmbedding (𝓞 K) K).range := by
    rw [← FiniteAdeleRing.ker_toClassGroup, MonoidHom.mem_ker, Subgroup.coe_mul,
      Subgroup.coe_inv, map_mul, map_inv, map_mul, map_inv, toClassGroup_classGroupNormOneRep]
    exact inv_mul_cancel c
  obtain ⟨f, hf, _, ⟨y, rfl⟩, hfy⟩ := Subgroup.mem_sup.mp hker
  let z : ideleNormOne K := (classGroupNormOneRep K c)⁻¹ * (unitEmbeddingNormOne K y⁻¹ * h)
  have hzf : IdeleGroup.toFiniteIdele (𝓞 K) K z.1 ∈ FiniteAdeleRing.integralUnits (𝓞 K) K := by
    have hz_eq : IdeleGroup.toFiniteIdele (𝓞 K) K z.1 = f := by
      have hcomm : IdeleGroup.toFiniteIdele (𝓞 K) K z.1 =
          IdeleGroup.toFiniteIdele (𝓞 K) K ((classGroupNormOneRep K c)⁻¹ * h).1 *
            (FiniteAdeleRing.unitEmbedding (𝓞 K) K y)⁻¹ := by
        simp only [z, Subgroup.coe_mul, Subgroup.coe_inv, coe_unitEmbeddingNormOne, map_mul,
          map_inv, IdeleGroup.toFiniteIdele_unitEmbedding]
        rw [mul_left_comm, mul_comm ((FiniteAdeleRing.unitEmbedding (𝓞 K) K y)⁻¹)]
      rw [hcomm, ← hfy, mul_inv_cancel_right]
    rwa [hz_eq]
  let z_inf : infiniteIdeleNormOne K :=
    ⟨Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) z.1, by
      rw [mem_infiniteIdeleNormOne_iff]
      have htot := congrArg ideleNorm (idele_eq_ofInfiniteIdele_mul_ofFiniteIdele K z.1)
      rw [map_mul, ideleNorm_ofFiniteIdele_of_mem_integralUnits K hzf, mul_one,
        mem_ideleNormOne_iff.mp z.2] at htot
      exact htot⟩
  obtain ⟨u, huE₀, hu_uniq⟩ :=
    existsUnique_unit_mul_mem_infiniteNormOneFundamentalDomain K z_inf
  let ξ₀ : Kˣ := Units.map (algebraMap (𝓞 K) K) u * y⁻¹
  have hmem : unitEmbeddingNormOne K ξ₀ * h ∈ ideleNormOneFundamentalDomain K := by
    refine Set.mem_iUnion.mpr ⟨c, ?_⟩
    let fin_part : FiniteAdeleRing.integralUnits (𝓞 K) K :=
      ⟨FiniteAdeleRing.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K) u) *
        IdeleGroup.toFiniteIdele (𝓞 K) K z.1,
        mul_mem (FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits u) hzf⟩
    refine ⟨normOneOfInfiniteIntegral K (unitEmbeddingInfiniteNormOne K u * z_inf, fin_part),
      ⟨(unitEmbeddingInfiniteNormOne K u * z_inf, fin_part), ⟨huE₀, trivial⟩, rfl⟩, ?_⟩
    have hprod_eq :
        normOneOfInfiniteIntegral K (unitEmbeddingInfiniteNormOne K u * z_inf, fin_part) =
          unitEmbeddingNormOne K (Units.map (algebraMap (𝓞 K) K) u) * z := by
      apply Subtype.ext
      have hinf_eq : IdeleGroup.ofInfiniteIdele (𝓞 K) K
          (unitEmbeddingInfiniteNormOne K u * z_inf).1 =
          IdeleGroup.ofInfiniteIdele (𝓞 K) K
            (Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))
              (unitEmbeddingNormOne K (Units.map (algebraMap (𝓞 K) K) u) * z).1) := by
        congr 1
      have hfin_eq : IdeleGroup.ofFiniteIdele (𝓞 K) K fin_part.1 =
          IdeleGroup.ofFiniteIdele (𝓞 K) K
            (IdeleGroup.toFiniteIdele (𝓞 K) K
              (unitEmbeddingNormOne K (Units.map (algebraMap (𝓞 K) K) u) * z).1) := by
        congr 1
        simp only [fin_part, Subgroup.coe_mul, coe_unitEmbeddingNormOne, map_mul,
          IdeleGroup.toFiniteIdele_unitEmbedding]
      calc (normOneOfInfiniteIntegral K (unitEmbeddingInfiniteNormOne K u * z_inf, fin_part) :
              IdeleGroup (𝓞 K) K)
          = IdeleGroup.ofInfiniteIdele (𝓞 K) K (unitEmbeddingInfiniteNormOne K u * z_inf).1 *
              IdeleGroup.ofFiniteIdele (𝓞 K) K fin_part.1 := rfl
        _ = IdeleGroup.ofInfiniteIdele (𝓞 K) K
              (Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))
                (unitEmbeddingNormOne K (Units.map (algebraMap (𝓞 K) K) u) * z).1) *
              IdeleGroup.ofFiniteIdele (𝓞 K) K
                (IdeleGroup.toFiniteIdele (𝓞 K) K
                  (unitEmbeddingNormOne K (Units.map (algebraMap (𝓞 K) K) u) * z).1) := by
            rw [hinf_eq, hfin_eq]
        _ = (unitEmbeddingNormOne K (Units.map (algebraMap (𝓞 K) K) u) * z :
              IdeleGroup (𝓞 K) K) :=
            idele_eq_ofInfiniteIdele_mul_ofFiniteIdele K _
    rw [hprod_eq]
    simp only [z, ξ₀, map_mul, map_inv]
    rw [mul_left_comm (classGroupNormOneRep K c), mul_inv_cancel_left, mul_assoc]
  refine ⟨ξ₀, hmem, ?_⟩
  intro ξ hξ
  obtain ⟨c', hc'mem⟩ := Set.mem_iUnion.mp hξ
  obtain ⟨_, ⟨p, ⟨hpE₀, _⟩, rfl⟩, hξ_eq⟩ := hc'mem
  have hc' : c' = c := by
    have hcl := congrArg (fun a : ideleNormOne K ↦
      FiniteAdeleRing.toClassGroup (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K a.1)) hξ_eq
    have hfin_int : FiniteAdeleRing.toClassGroup (𝓞 K) K
        (IdeleGroup.toFiniteIdele (𝓞 K) K (normOneOfInfiniteIntegral K p).1) = 1 := by
      have hp2 : IdeleGroup.toFiniteIdele (𝓞 K) K (normOneOfInfiniteIntegral K p).1 = p.2.1 := by
        simp [normOneOfInfiniteIntegral]
      rw [hp2, ← MonoidHom.mem_ker, FiniteAdeleRing.ker_toClassGroup]
      exact Subgroup.mem_sup_left p.2.2
    have hfin_prin : FiniteAdeleRing.toClassGroup (𝓞 K) K
        (IdeleGroup.toFiniteIdele (𝓞 K) K (unitEmbeddingNormOne K ξ).1) = 1 := by
      rw [coe_unitEmbeddingNormOne, IdeleGroup.toFiniteIdele_unitEmbedding,
        ← MonoidHom.mem_ker, FiniteAdeleRing.ker_toClassGroup]
      exact Subgroup.mem_sup_right ⟨ξ, rfl⟩
    simpa only [Subgroup.coe_mul, map_mul, toClassGroup_classGroupNormOneRep, hfin_int, mul_one,
      hfin_prin, one_mul, c] using hcl
  subst hc'
  have hrel : unitEmbeddingNormOne K (ξ * y) * z = normOneOfInfiniteIntegral K p := by
    have h2 : normOneOfInfiniteIntegral K p =
        (classGroupNormOneRep K c)⁻¹ * (unitEmbeddingNormOne K ξ * h) :=
      eq_inv_mul_of_mul_eq hξ_eq
    rw [h2]
    simp only [z, map_mul, map_inv]
    calc unitEmbeddingNormOne K ξ * unitEmbeddingNormOne K y *
          ((classGroupNormOneRep K c)⁻¹ * ((unitEmbeddingNormOne K y)⁻¹ * h))
        = (classGroupNormOneRep K c)⁻¹ *
            (unitEmbeddingNormOne K ξ *
              ((unitEmbeddingNormOne K y * (unitEmbeddingNormOne K y)⁻¹) * h)) := by ac_rfl
      _ = (classGroupNormOneRep K c)⁻¹ * (unitEmbeddingNormOne K ξ * h) := by
          rw [mul_inv_cancel, one_mul]
  have hξy_fin : FiniteAdeleRing.unitEmbedding (𝓞 K) K (ξ * y) ∈
      FiniteAdeleRing.integralUnits (𝓞 K) K := by
    have hfin := congrArg (fun a : ideleNormOne K ↦ IdeleGroup.toFiniteIdele (𝓞 K) K a.1) hrel
    have hfin_lhs : IdeleGroup.toFiniteIdele (𝓞 K) K
        (unitEmbeddingNormOne K (ξ * y) * z).1 =
        FiniteAdeleRing.unitEmbedding (𝓞 K) K (ξ * y) *
          IdeleGroup.toFiniteIdele (𝓞 K) K z.1 := by
      rw [Subgroup.coe_mul, map_mul, coe_unitEmbeddingNormOne,
        IdeleGroup.toFiniteIdele_unitEmbedding]
    have hfin_rhs : IdeleGroup.toFiniteIdele (𝓞 K) K (normOneOfInfiniteIntegral K p).1 = p.2.1 := by
      simp [normOneOfInfiniteIntegral]
    rw [hfin_lhs, hfin_rhs] at hfin
    rw [eq_mul_inv_of_mul_eq hfin]
    exact mul_mem p.2.2 (inv_mem hzf)
  have hv_mem : ((ξ * y : Kˣ) : K) ∈ (algebraMap (𝓞 K) K).range := by
    rw [← FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 K)]
    exact FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦
      (FiniteAdeleRing.mem_integralUnits_iff_forall_mem_adicCompletionIntegers.mp hξy_fin v).1
  have hvinv_mem : (((ξ * y)⁻¹ : Kˣ) : K) ∈ (algebraMap (𝓞 K) K).range := by
    rw [← FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 K)]
    exact FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦
      (FiniteAdeleRing.mem_integralUnits_iff_forall_mem_adicCompletionIntegers.mp
        (inv_mem hξy_fin) v).1
  obtain ⟨r, hr⟩ := hv_mem
  obtain ⟨r', hr'⟩ := hvinv_mem
  have hrr' : r * r' = 1 := IsFractionRing.injective (𝓞 K) K <| by
    rw [map_mul, map_one, hr, hr', ← Units.val_mul, mul_inv_cancel, Units.val_one]
  let v : (𝓞 K)ˣ := ⟨r, r', hrr', mul_comm r r' ▸ hrr'⟩
  have hv_eq : Units.map (algebraMap (𝓞 K) K) v = ξ * y := Units.ext hr
  have hinf : unitEmbeddingInfiniteNormOne K v * z_inf = p.1 := by
    have h1 := congrArg (fun a : ideleNormOne K ↦
      Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) a.1) hrel
    refine Subtype.ext (Units.ext ?_)
    simpa [unitEmbeddingInfiniteNormOne, hv_eq, z_inf, normOneOfInfiniteIntegral,
      AdeleRing.fst_mul] using congrArg Units.val h1
  have hvE₀ : unitEmbeddingInfiniteNormOne K v * z_inf ∈ infiniteNormOneFundamentalDomain K := by
    rw [hinf]
    exact hpE₀
  have hvu : v = u := hu_uniq v hvE₀
  subst hvu
  exact eq_mul_inv_of_mul_eq hv_eq.symm

/-- Explicit union decomposition of `E_K¹` into ideal-class translates of `E₀ × 𝒪̂_Kˣ` with
`g₁ = 1` and `|g_c|_K = 1`. -/
theorem ideleNormOneFundamentalDomain_eq_iUnion :
    ideleNormOneFundamentalDomain K =
      ⋃ c : ClassGroup (𝓞 K),
        ((classGroupNormOneRep K c) * ·) ''
          (normOneOfInfiniteIntegral K ''
            (infiniteNormOneFundamentalDomain K ×ˢ
              (Set.univ : Set (FiniteAdeleRing.integralUnits (𝓞 K) K)))) := by
  rw [ideleNormOneFundamentalDomain]

/-- The left multiplicative action of `Kˣ` on `GL₁(𝔸_K)¹` via `unitEmbeddingNormOne K`, packaged as
a `MulAction` for measure-theoretic fundamental-domain APIs. -/
@[instance_reducible]
def mulActionUnitsIdeleNormOne : MulAction Kˣ (ideleNormOne K) where
  smul ξ h := unitEmbeddingNormOne K ξ * h
  one_smul h := by
    change unitEmbeddingNormOne K 1 * h = h
    simp
  mul_smul ξ η h := by
    change unitEmbeddingNormOne K (ξ * η) * h =
      unitEmbeddingNormOne K ξ * (unitEmbeddingNormOne K η * h)
    simp [mul_assoc]

/-- Evaluation of the `Kˣ`-action on `GL₁(𝔸_K)¹`. -/
@[simp]
theorem mulActionUnitsIdeleNormOne_smul (ξ : Kˣ) (h : ideleNormOne K) :
    let _ : MulAction Kˣ (ideleNormOne K) := mulActionUnitsIdeleNormOne K
    ξ • h = unitEmbeddingNormOne K ξ * h := by
  change unitEmbeddingNormOne K ξ * h = _
  rfl

/-- The restriction of `normOneQuotientHom K` to `E_K¹` is a bijection onto `C_K¹`. -/
theorem bijOn_normOneQuotientHom_fundamentalDomain :
    Set.BijOn (normOneQuotientHom K) (ideleNormOneFundamentalDomain K) Set.univ := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · intro x hx y hy hxy
    have hker : x * y⁻¹ ∈ principalNormOneSubgroup K := by
      rw [← ker_normOneQuotientHom, MonoidHom.mem_ker, map_mul, map_inv]
      change normOneQuotientHom K x * (normOneQuotientHom K y)⁻¹ = 1
      rw [hxy, mul_inv_cancel]
    obtain ⟨ξ, hξ⟩ := hker
    have hmul : unitEmbeddingNormOne K ξ * y = x := by
      rw [hξ, mul_assoc, inv_mul_cancel, mul_one]
    have hξ1 : ξ = 1 :=
      (existsUnique_unitEmbeddingNormOne_mul_mem_fundamentalDomain K y).unique
        (hmul ▸ hx) (by simpa using hy)
    subst hξ1
    simpa using hmul.symm
  · intro c _
    obtain ⟨h, rfl⟩ := normOneQuotientHom_surjective K c
    obtain ⟨ξ, hξ, _⟩ := existsUnique_unitEmbeddingNormOne_mul_mem_fundamentalDomain K h
    refine ⟨unitEmbeddingNormOne K ξ * h, hξ, ?_⟩
    have h1 : normOneQuotientHom K (unitEmbeddingNormOne K ξ) = 1 := by
      change (normOneQuotientHom K).toMonoidHom (unitEmbeddingNormOne K ξ) = 1
      rw [← MonoidHom.mem_ker, ker_normOneQuotientHom K]
      exact ⟨ξ, rfl⟩
    rw [map_mul, h1, one_mul]

end NumberField.AdelicTheta
