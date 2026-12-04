module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_1_2.GlobalQuasiCharacter
public import PaperLib.NumberTheory.IdelicZeta.Sec3_1_2.LocalQuasiCharacter
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteSIdeles
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.NumberTheory.NumberField.SUnits.Rat.Basic
public import TauCeti.NumberTheory.NumberField.Units.SUnit.FundamentalSystem
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit

import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Group.Separation
import TauCeti.Topology.Algebra.RestrictedProduct.Basic
import TauCeti.Topology.Algebra.RestrictedProduct.ContinuousRng

/-!
# `S`-Ideles, `S`-Units, and the Riemann Surface `Ω(J_{F,S})`

Let `F` be a number field and let `S` be a finite set of finite places of `F` (forming, together
with all Archimedean places of `F`, the finite set of places `Σ_∞ ∪ S`). This module establishes
Dirichlet's `S`-unit theorem and rank identity, compactness of `K_S` and `K̄_S`, the `S`-adele
units `GL_1(𝔸_{F,S})` and closed embedding `j_{F,S}`, the locally compact Hausdorff `S`-idele
class group `J_{F,S} = GL_1(𝔸_{F,S}) / 𝒪_{F,S}ˣ`, the splitting `I_{F,S} ≃ₜ* GL_1(𝔸_{F,S}) × K_S`
and full `S`-idele class group `C_{F,S}`, the open/closed embedding `J_{F,S} →ₜ* C_F / K̄_S`, the
canonical `ℝ>0`-modulation and biholomorphism `Ω(J_{F,S}) ≃ₘ^ω ℂ × PontryaginDual J_{F,S}¹`, and
the local tensor product decomposition on `J_{F,S}`.

## Main declarations

* `NumberField.IdelicZeta.QuasiCharSurface.sUnits_fg`,
  `NumberField.IdelicZeta.QuasiCharSurface.sUnit_rank_identity`: finite generation and rank
  identity `(|Σ_∞| + |S|) = (Units.rank F + |S|) + 1`.
* `NumberField.IdelicZeta.QuasiCharSurface.isCompact_integralUnitsOutsideS`,
  `NumberField.IdelicZeta.QuasiCharSurface.isCompact_integralUnitsOutsideSClassSubgroup`:
  compactness of `K_S` and `K̄_S`.
* `NumberField.IdelicZeta.QuasiCharSurface.SAdeleUnits`,
  `NumberField.IdelicZeta.QuasiCharSurface.sUnitsEmbedding`,
  `NumberField.IdelicZeta.QuasiCharSurface.sPrincipalSubgroup`,
  `NumberField.IdelicZeta.QuasiCharSurface.SIdeleClassGroup`: `GL_1(𝔸_{F,S})`, the diagonal
  embedding of `𝒪_{F,S}ˣ`, and `J_{F,S} = GL_1(𝔸_{F,S}) / 𝒪_{F,S}ˣ`.
* `NumberField.IdelicZeta.QuasiCharSurface.sAdeleUnitsToIdeleGroup`,
  `NumberField.IdelicZeta.QuasiCharSurface.ideleGroupToSAdeleUnits`,
  `NumberField.IdelicZeta.QuasiCharSurface.isClosedEmbedding_sAdeleUnitsToIdeleGroup`: the closed
  embedding `j_{F,S}`.
* `NumberField.IdelicZeta.QuasiCharSurface.sIdelesSplitEquiv`,
  `NumberField.IdelicZeta.QuasiCharSurface.FullSIdeleClassGroup`,
  `NumberField.IdelicZeta.QuasiCharSurface.fullSIdeleClassToIdeleClass`,
  `NumberField.IdelicZeta.QuasiCharSurface.fullSIdeleClassToSIdeleClass`,
  `NumberField.IdelicZeta.QuasiCharSurface.fullSIdeleClassModulation`: splitting
  `I_{F,S} ≃ₜ* GL_1(𝔸_{F,S}) × K_S`, open embedding `C_{F,S} ↪ C_F`, projection `C_{F,S} → J_{F,S}`,
  and `ℝ>0`-modulation on `C_{F,S}`.
* `NumberField.IdelicZeta.QuasiCharSurface.sIdeleClassToUnramifiedQuotient`,
  `NumberField.IdelicZeta.QuasiCharSurface.isOpenEmbedding_sIdeleClassToUnramifiedQuotient`,
  `NumberField.IdelicZeta.QuasiCharSurface.isClosedEmbedding_sIdeleClassToUnramifiedQuotient`:
  open and closed embedding `J_{F,S} →ₜ* C_F / K̄_S`.
* `NumberField.IdelicZeta.QuasiCharSurface.sIdeleClassNorm`,
  `NumberField.IdelicZeta.QuasiCharSurface.sIdeleClassModulation`,
  `NumberField.IdelicZeta.QuasiCharSurface.sIdeleClassQuasiCharBiholomorphOfSection`,
  `NumberField.IdelicZeta.QuasiCharSurface.sIdeleClassQuasiChar_eq_prod_localComponents`,
  `NumberField.IdelicZeta.QuasiCharSurface.sIdeleClassQuasiChar_ext_localComponents`: canonical
  `ℝ>0`-modulation on `J_{F,S}`, biholomorphism onto `ℂ × PontryaginDual J_{F,S}¹`, and local
  tensor decomposition.
-/

public section
noncomputable section

open IsDedekindDomain NumberField Set Topology Filter TauCeti.GlobalNumberFields
open scoped Manifold ContDiff NNReal NumberField RestrictedProduct

namespace NumberField.IdelicZeta.QuasiCharSurface

/-! ### Part 1: Dirichlet's `S`-unit theorem and rank formula -/

section SUnits

variable (F : Type*) [Field F] [NumberField F]
  (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))

/-- The `S`-unit group `𝒪_{F,S}ˣ` of a number field is finitely generated. -/
theorem sUnits_fg : Group.FG ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) :=
  inferInstance

/-- The rank identity `(NumberField.Units.rank F + S.card) + 1 = |Σ_∞(F)| + |S|` relating the
torsion-free rank of `𝒪_{F,S}ˣ` to the total number of places in `Σ_∞ ∪ S`. -/
theorem sUnit_rank_identity :
    (NumberField.Units.rank F + S.card) + 1 =
      Fintype.card (NumberField.InfinitePlace F) + S.card := by
  have hpos : 0 < Fintype.card (NumberField.InfinitePlace F) := Fintype.card_pos
  rw [NumberField.Units.rank]
  omega

/-- Every `S`-unit of a number field has a unique representation as a torsion unit times a product
of integral powers of the chosen fundamental system of size `NumberField.Units.rank F + S.card`. -/
theorem sUnits_exist_unique_eq_mul_prod
    (x : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    ∃! ζe : CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) ×
        (Fin (NumberField.Units.rank F +
          Nat.card (S : Set (HeightOneSpectrum (𝓞 F)))) → ℤ),
      x = ζe.1 * ∏ i,
        TauCeti.NumberField.SUnit.fundSystem (S : Set (HeightOneSpectrum (𝓞 F))) i ^ ζe.2 i :=
  TauCeti.NumberField.SUnit.exist_unique_eq_mul_prod
    (S : Set (HeightOneSpectrum (𝓞 F))) x

/-- The chosen fundamental system of `S`-units satisfies `TauCeti.NumberField.SUnit.IsFundSystem`
with cardinality `NumberField.Units.rank F + S.card`. -/
theorem isFundSystem_sUnits :
    TauCeti.NumberField.SUnit.IsFundSystem (S : Set (HeightOneSpectrum (𝓞 F)))
      (TauCeti.NumberField.SUnit.fundSystem (S : Set (HeightOneSpectrum (𝓞 F)))) :=
  TauCeti.NumberField.SUnit.isFundSystem_fundSystem (S : Set (HeightOneSpectrum (𝓞 F)))

/-- For a rational prime set `S`, the rational primes in `S` form a fundamental system of
`S`-units of `ℚ` of cardinality `S.card`. -/
theorem isFundSystem_rat_sUnits (Sℚ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))) :
    TauCeti.NumberField.SUnit.IsFundSystem (Sℚ : Set (HeightOneSpectrum (𝓞 ℚ)))
      (TauCeti.NumberField.SUnit.primeUnit Sℚ) :=
  TauCeti.NumberField.SUnit.isFundSystem_primeUnit Sℚ

end SUnits

/-! ### Part 2: Compactness of `K_S` and `K̄_S`, and topology of `C_F / K̄_S` -/

section CompactSubgroups

variable (F : Type*) [Field F] [NumberField F]
  (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))

omit [NumberField F] in
private theorem under_self_eq (v : HeightOneSpectrum (𝓞 F)) : v.under (𝓞 F) = v :=
  HeightOneSpectrum.ext (Ideal.comap_id _)

/-- The finite-idele projection `toFiniteIdele : 𝕀_F → (FiniteAdeleRing (𝓞 F) F)ˣ` is
continuous. -/
theorem continuous_toFiniteIdele :
    Continuous (NumberField.IdeleGroup.toFiniteIdele (𝓞 F) F) := by
  have himg : (NumberField.IdeleGroup.toFiniteIdele (𝓞 F) F :
      IdeleGroup (𝓞 F) F → (FiniteAdeleRing (𝓞 F) F)ˣ) =
      (FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 F) F).symm ∘
        Prod.snd ∘ (NumberField.IdeleGroup.localUnitsEquiv (𝓞 F) F) := by
    funext x
    apply Units.ext
    refine Subtype.ext (funext fun v ↦ ?_)
    have h1 := FiniteAdeleRing.unitsContinuousMulEquiv_symm_apply_apply
      ((NumberField.IdeleGroup.localUnitsEquiv (𝓞 F) F x).2) v
    have h2 : ((NumberField.IdeleGroup.localUnitsEquiv (𝓞 F) F x).2 v : v.adicCompletion F) =
        (v.ideleFiniteCoord x : v.adicCompletion F) :=
      congrArg Units.val (IdeleGroup.localUnitsEquiv_apply_snd x v)
    change ((NumberField.IdeleGroup.toFiniteIdele (𝓞 F) F x : FiniteAdeleRing (𝓞 F) F) v) =
      ((FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 F) F).symm
        ((NumberField.IdeleGroup.localUnitsEquiv (𝓞 F) F x).2) : FiniteAdeleRing (𝓞 F) F) v
    rw [IdeleGroup.coe_toFiniteIdele, ← HeightOneSpectrum.coe_ideleFiniteCoord]
    exact (h1.trans h2).symm
  rw [himg]
  exact (FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 F) F).symm.continuous.comp
    (continuous_snd.comp (NumberField.IdeleGroup.localUnitsEquiv (𝓞 F) F).continuous)

private theorem isCompact_adicCompletionIntegers_units_subgroup
    (v : HeightOneSpectrum (𝓞 F)) :
    IsCompact ((Submonoid.ofClass (v.adicCompletionIntegers F)).units :
      Set (v.adicCompletion F)ˣ) := by
  let _ : CompactSpace (v.adicCompletionIntegers F)ˣ := compactSpace_adicCompletionIntegers_units v
  have himg : ((Submonoid.ofClass (v.adicCompletionIntegers F)).units :
      Set (v.adicCompletion F)ˣ) =
      Set.range (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom) := by
    ext u
    simp only [SetLike.mem_coe, Submonoid.mem_units_iff, Set.mem_range]
    constructor
    · rintro ⟨hu1, hu2⟩
      refine ⟨⟨⟨u, hu1⟩, ⟨(u⁻¹ : (v.adicCompletion F)ˣ), hu2⟩,
        Subtype.ext (Units.mul_inv u), Subtype.ext (Units.inv_mul u)⟩, Units.ext rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(a : v.adicCompletionIntegers F).2,
        ((a⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F).2⟩
  rw [himg]
  exact isCompact_range (Continuous.units_map _ continuous_subtype_val)

/-- The compact subgroup `K_S ≤ 𝕀_F` of integral units outside `S` is compact. -/
theorem isCompact_integralUnitsOutsideS :
    IsCompact (integralUnitsOutsideS F S : Set (NumberField.IdeleGroup (𝓞 F) F)) := by
  classical
  let U (v : HeightOneSpectrum (𝓞 F)) : Subgroup (v.adicCompletion F)ˣ :=
    (Submonoid.ofClass (v.adicCompletionIntegers F)).units
  let V (v : HeightOneSpectrum (𝓞 F)) : Subgroup (v.adicCompletion F)ˣ :=
    if v ∈ S then ⊥ else U v
  have hV_compact (v : HeightOneSpectrum (𝓞 F)) : IsCompact (V v : Set (v.adicCompletion F)ˣ) := by
    dsimp only [V]
    split_ifs with hv
    · simpa only [Subgroup.coe_bot] using isCompact_singleton
    · exact isCompact_adicCompletionIntegers_units_subgroup F v
  have hVU : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, V v ≤ U v :=
    Filter.Eventually.of_forall fun v ↦ by
      dsimp only [V]
      split_ifs
      · exact bot_le
      · exact le_rfl
  have hfin_compact : IsCompact (TauCeti.integralSubgroupOf U V :
      Set (Πʳ v : HeightOneSpectrum (𝓞 F),
        [(v.adicCompletion F)ˣ, ((U v : Subgroup _) : Set _)])) :=
    TauCeti.isCompact_integralSubgroupOf_of_eventually_le U V hV_compact hVU
  have hprod_compact : IsCompact (({(1 : ∀ w : InfinitePlace F, w.Completionˣ)} : Set _) ×ˢ
      (TauCeti.integralSubgroupOf U V :
        Set (Πʳ v : HeightOneSpectrum (𝓞 F),
          [(v.adicCompletion F)ˣ, ((U v : Subgroup _) : Set _)]))) :=
    isCompact_singleton.prod hfin_compact
  have hpre : (integralUnitsOutsideS F S : Set (IdeleGroup (𝓞 F) F)) =
      (IdeleGroup.localUnitsEquiv (𝓞 F) F) ⁻¹'
        (({(1 : ∀ w : InfinitePlace F, w.Completionˣ)} : Set _) ×ˢ
          (TauCeti.integralSubgroupOf U V :
            Set (Πʳ v : HeightOneSpectrum (𝓞 F),
              [(v.adicCompletion F)ˣ, ((U v : Subgroup _) : Set _)]))) := by
    ext x
    simp only [SetLike.mem_coe, mem_integralUnitsOutsideS_iff, Set.mem_preimage, Set.mem_prod,
      Set.mem_singleton_iff, TauCeti.mem_integralSubgroupOf]
    constructor
    · rintro ⟨hinf, hS, hout⟩
      refine ⟨funext fun w ↦ by rw [IdeleGroup.localUnitsEquiv_apply_fst, hinf w]; rfl,
        fun v ↦ ?_⟩
      rw [IdeleGroup.localUnitsEquiv_apply_snd]
      dsimp only [V]
      split_ifs with hv
      · exact Subgroup.mem_bot.mpr (hS v hv)
      · exact HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr (hout v hv)
    · rintro ⟨hinf, hfin⟩
      refine ⟨fun w ↦ by
          have hw := congrFun hinf w
          rwa [IdeleGroup.localUnitsEquiv_apply_fst] at hw,
        fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · have hfv := hfin v
        rw [IdeleGroup.localUnitsEquiv_apply_snd] at hfv
        dsimp only [V] at hfv
        rw [ite_eq_left hv] at hfv
        exact Subgroup.mem_bot.mp hfv
      · have hfv := hfin v
        rw [IdeleGroup.localUnitsEquiv_apply_snd] at hfv
        dsimp only [V] at hfv
        rw [ite_eq_right hv] at hfv
        exact HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp hfv
  rw [hpre]
  exact (IdeleGroup.localUnitsEquiv (𝓞 F) F).toHomeomorph.isCompact_preimage.mpr hprod_compact

/-- The subgroup `K_S ≤ 𝕀_F` of integral units outside `S` is closed in `𝕀_F`. -/
theorem isClosed_integralUnitsOutsideS :
    IsClosed (integralUnitsOutsideS F S : Set (NumberField.IdeleGroup (𝓞 F) F)) :=
  (isCompact_integralUnitsOutsideS F S).isClosed

/-- The image `K̄_S ≤ C_F` of `K_S` in the idele class group is compact. -/
theorem isCompact_integralUnitsOutsideSClassSubgroup :
    IsCompact (integralUnitsOutsideSClassSubgroup F S :
      Set (NumberField.IdeleClassGroup (𝓞 F) F)) := by
  have himg : (integralUnitsOutsideSClassSubgroup F S :
      Set (NumberField.IdeleClassGroup (𝓞 F) F)) =
      (QuotientGroup.mk : NumberField.IdeleGroup (𝓞 F) F → NumberField.IdeleClassGroup (𝓞 F) F) ''
        (integralUnitsOutsideS F S : Set (NumberField.IdeleGroup (𝓞 F) F)) := by
    ext x
    simp
  rw [himg]
  exact (isCompact_integralUnitsOutsideS F S).image QuotientGroup.continuous_mk

/-- The image `K̄_S ≤ C_F` of `K_S` in the idele class group is closed. -/
theorem isClosed_integralUnitsOutsideSClassSubgroup :
    IsClosed (integralUnitsOutsideSClassSubgroup F S :
      Set (NumberField.IdeleClassGroup (𝓞 F) F)) :=
  (isCompact_integralUnitsOutsideSClassSubgroup F S).isClosed

/-- The unramified idele class quotient `C_F / K̄_S` is Hausdorff and regular (`T3Space`). -/
theorem t3Space_unramifiedIdeleClassQuotient :
    T3Space (UnramifiedIdeleClassQuotient F S) := by
  let _ : IsClosed (integralUnitsOutsideSClassSubgroup F S :
      Set (NumberField.IdeleClassGroup (𝓞 F) F)) :=
    isClosed_integralUnitsOutsideSClassSubgroup F S
  infer_instance

/-- The unramified idele class quotient `C_F / K̄_S` is locally compact. -/
theorem locallyCompactSpace_unramifiedIdeleClassQuotient :
    LocallyCompactSpace (UnramifiedIdeleClassQuotient F S) :=
  inferInstance

/-- The unramified idele class quotient `C_F / K̄_S` is second countable. -/
theorem secondCountableTopology_unramifiedIdeleClassQuotient :
    SecondCountableTopology (UnramifiedIdeleClassQuotient F S) := by
  have : SecondCountableTopology (NumberField.IdeleClassGroup (𝓞 F) F) :=
    secondCountableTopology_ideleClassGroup F
  exact (QuotientGroup.isOpenQuotientMap_mk
    (N := integralUnitsOutsideSClassSubgroup F S)).secondCountableTopology

end CompactSubgroups

/-! ### Part 3: `S`-adele units `GL_1(𝔸_{F,S})`, `j_{F,S}`, and `J_{F,S}` -/

section SIdeleClassGroup

variable (F : Type*) [Field F] [NumberField F]
  (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))

/-- The group `GL_1(𝔸_{F,S})` of `S`-adele units: the finite product of local unit groups over all
Archimedean places and all finite places in `S`. -/
abbrev SAdeleUnits :=
  (∀ w : NumberField.InfinitePlace F, w.Completionˣ) ×
    (∀ v : S, (v.1.adicCompletion F)ˣ)

/-- The unit group of a locally compact T1 topological field is locally compact. -/
private theorem locallyCompactSpace_field_units {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [T1Space K] [LocallyCompactSpace K] :
    LocallyCompactSpace Kˣ := by
  have hopen : IsOpen (Set.range ((Units.val : Kˣ → K))) := by
    have hrange : Set.range (Units.val : Kˣ → K) = {(0 : K)}ᶜ := by
      ext x
      simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.ne_zero, fun hx ↦ ⟨Units.mk0 x hx, Units.val_mk0 hx⟩⟩
    rw [hrange]
    exact isClosed_singleton.isOpen_compl
  have hemb : Topology.IsOpenEmbedding (Units.val : Kˣ → K) :=
    ⟨Units.isEmbedding_val₀, hopen⟩
  exact hemb.locallyCompactSpace

/-- `GL_1(𝔸_{F,S})` is locally compact. -/
theorem locallyCompactSpace_sAdeleUnits : LocallyCompactSpace (SAdeleUnits F S) := by
  have (w : InfinitePlace F) : LocallyCompactSpace w.Completionˣ :=
    locallyCompactSpace_field_units
  have (v : S) : LocallyCompactSpace (v.1.adicCompletion F)ˣ :=
    locallyCompactSpace_field_units
  infer_instance

/-- `GL_1(𝔸_{F,S})` is Hausdorff. -/
theorem t2Space_sAdeleUnits : T2Space (SAdeleUnits F S) :=
  inferInstance

/-- `GL_1(𝔸_{F,S})` is second countable. -/
theorem secondCountableTopology_sAdeleUnits : SecondCountableTopology (SAdeleUnits F S) := by
  have (w : InfinitePlace F) : SecondCountableTopology w.Completionˣ :=
    secondCountableTopology_infinitePlace_completion_units w
  have (v : S) : SecondCountableTopology (v.1.adicCompletion F)ˣ :=
    secondCountableTopology_adicCompletion_units v.1
  infer_instance

private def sAdeleFiniteFactorToRestrictedProduct :
    (∀ v : S, (v.1.adicCompletion F)ˣ) →ₜ*
      Πʳ v : HeightOneSpectrum (𝓞 F),
        [(v.adicCompletion F)ˣ, (Submonoid.ofClass (v.adicCompletionIntegers F)).units] := by
  classical
  let fFin : (∀ v : S, (v.1.adicCompletion F)ˣ) →*
      Πʳ v : HeightOneSpectrum (𝓞 F),
        [(v.adicCompletion F)ˣ, (Submonoid.ofClass (v.adicCompletionIntegers F)).units] :=
    { toFun := fun p ↦
        RestrictedProduct.mk (fun v ↦ if hv : v ∈ S then p ⟨v, hv⟩ else 1)
          (S.eventually_cofinite_notMem.mono fun v hv ↦ by
            by_cases hvS : v ∈ S
            · exact (hv hvS).elim
            · change (if hv' : v ∈ S then p ⟨v, hv'⟩ else 1) ∈
                ((Submonoid.ofClass (v.adicCompletionIntegers F)).units : Set (v.adicCompletion F)ˣ)
              rw [dite_eq_right_of_eq_false (eq_false hvS)]
              exact Subgroup.one_mem _)
      map_one' := by
        ext v
        simp only [RestrictedProduct.mk_apply, RestrictedProduct.one_apply]
        by_cases hv : v ∈ S <;> simp [hv]
      map_mul' := fun p q ↦ by
        ext v
        simp only [RestrictedProduct.mk_apply, RestrictedProduct.mul_apply, Pi.mul_apply]
        by_cases hv : v ∈ S <;> simp [hv] }
  have hfFin_cont : Continuous fFin := by
    rw [TauCeti.continuous_restrictedProduct_iff_of_forall_mem
      (T := (S : Set (HeightOneSpectrum (𝓞 F)))ᶜ)
      (Filter.le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite)]
    · refine continuous_pi fun v ↦ ?_
      by_cases hv : v ∈ S
      · exact (continuous_apply (⟨v, hv⟩ : S)).congr fun p ↦ by
          change p ⟨v, hv⟩ = fFin p v
          dsimp only [fFin]
          simp only [MonoidHom.coe_mk, OneHom.coe_mk, RestrictedProduct.mk_apply,
            dite_eq_left_of_eq_true (eq_true hv)]
      · exact continuous_const.congr fun p ↦ by
          change (1 : (v.adicCompletion F)ˣ) = fFin p v
          dsimp only [fFin]
          simp only [MonoidHom.coe_mk, OneHom.coe_mk, RestrictedProduct.mk_apply,
            dite_eq_right_of_eq_false (eq_false hv)]
    · intro p v hv
      have hvS : v ∉ S := hv
      change (if hv' : v ∈ S then p ⟨v, hv'⟩ else 1) ∈
        ((Submonoid.ofClass (v.adicCompletionIntegers F)).units : Set (v.adicCompletion F)ˣ)
      rw [dite_eq_right_of_eq_false (eq_false hvS)]
      exact Subgroup.one_mem _
  exact ⟨fFin, hfFin_cont⟩

private theorem sAdeleFiniteFactorToRestrictedProduct_apply_mem
    (p : ∀ v : S, (v.1.adicCompletion F)ˣ) {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ S) :
    sAdeleFiniteFactorToRestrictedProduct F S p v = p ⟨v, hv⟩ := by
  classical
  dsimp only [sAdeleFiniteFactorToRestrictedProduct]
  simp only [ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    RestrictedProduct.mk_apply, dite_eq_left_of_eq_true (eq_true hv)]

private theorem sAdeleFiniteFactorToRestrictedProduct_apply_notMem
    (p : ∀ v : S, (v.1.adicCompletion F)ˣ) {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) :
    sAdeleFiniteFactorToRestrictedProduct F S p v = 1 := by
  classical
  dsimp only [sAdeleFiniteFactorToRestrictedProduct]
  simp only [ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    RestrictedProduct.mk_apply, dite_eq_right_of_eq_false (eq_false hv)]

/-- The continuous embedding `j_{F,S} : GL_1(𝔸_{F,S}) →ₜ* 𝕀_F`, placing an `S`-adele unit in
the coordinates `Σ_∞ ∪ S` and `1` at every finite place outside `S`. -/
def sAdeleUnitsToIdeleGroup : SAdeleUnits F S →ₜ* NumberField.IdeleGroup (𝓞 F) F :=
  (ContinuousMonoidHom.toContinuousMonoidHom
    (IdeleGroup.localUnitsEquiv (𝓞 F) F).symm).comp
      (ContinuousMonoidHom.prod (ContinuousMonoidHom.fst _ _)
        ((sAdeleFiniteFactorToRestrictedProduct F S).comp (ContinuousMonoidHom.snd _ _)))

/-- The infinite coordinate of `j_{F,S}(p)` at `w` is `p.1 w`. -/
@[simp]
theorem ideleInfiniteCoord_sAdeleUnitsToIdeleGroup (p : SAdeleUnits F S)
    (w : NumberField.InfinitePlace F) :
    w.ideleInfiniteCoord (sAdeleUnitsToIdeleGroup F S p) = p.1 w := by
  rw [← IdeleGroup.localUnitsEquiv_apply_fst]
  change ((IdeleGroup.localUnitsEquiv (𝓞 F) F)
    ((IdeleGroup.localUnitsEquiv (𝓞 F) F).symm
      (p.1, sAdeleFiniteFactorToRestrictedProduct F S p.2))).1 w = p.1 w
  rw [ContinuousMulEquiv.apply_symm_apply]

/-- The finite coordinate of `j_{F,S}(p)` at `v ∈ S` is `p.2 ⟨v, hv⟩`. -/
@[simp]
theorem ideleFiniteCoord_sAdeleUnitsToIdeleGroup_of_mem (p : SAdeleUnits F S)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ S) :
    v.ideleFiniteCoord (sAdeleUnitsToIdeleGroup F S p) = p.2 ⟨v, hv⟩ := by
  rw [← IdeleGroup.localUnitsEquiv_apply_snd]
  change ((IdeleGroup.localUnitsEquiv (𝓞 F) F)
    ((IdeleGroup.localUnitsEquiv (𝓞 F) F).symm
      (p.1, sAdeleFiniteFactorToRestrictedProduct F S p.2))).2 v = p.2 ⟨v, hv⟩
  rw [ContinuousMulEquiv.apply_symm_apply]
  exact sAdeleFiniteFactorToRestrictedProduct_apply_mem F S p.2 hv

/-- The finite coordinate of `j_{F,S}(p)` at `v ∉ S` is `1`. -/
@[simp]
theorem ideleFiniteCoord_sAdeleUnitsToIdeleGroup_of_notMem (p : SAdeleUnits F S)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) :
    v.ideleFiniteCoord (sAdeleUnitsToIdeleGroup F S p) = 1 := by
  rw [← IdeleGroup.localUnitsEquiv_apply_snd]
  change ((IdeleGroup.localUnitsEquiv (𝓞 F) F)
    ((IdeleGroup.localUnitsEquiv (𝓞 F) F).symm
      (p.1, sAdeleFiniteFactorToRestrictedProduct F S p.2))).2 v = 1
  rw [ContinuousMulEquiv.apply_symm_apply]
  exact sAdeleFiniteFactorToRestrictedProduct_apply_notMem F S p.2 hv

/-- The continuous projection `𝕀_F →ₜ* GL_1(𝔸_{F,S})` reading off the coordinates at `Σ_∞ ∪ S`. -/
def ideleGroupToSAdeleUnits : NumberField.IdeleGroup (𝓞 F) F →ₜ* SAdeleUnits F S where
  toFun x := (fun w ↦ w.ideleInfiniteCoord x, fun v ↦ v.1.ideleFiniteCoord x)
  map_one' := Prod.ext (funext fun _ ↦ map_one _) (funext fun _ ↦ map_one _)
  map_mul' x y := Prod.ext (funext fun _ ↦ map_mul _ _ _) (funext fun _ ↦ map_mul _ _ _)
  continuous_toFun := by
    have hfst : Continuous fun x : IdeleGroup (𝓞 F) F ↦ fun w : InfinitePlace F ↦
        w.ideleInfiniteCoord x := by
      have heq : (fun x : IdeleGroup (𝓞 F) F ↦ fun w : InfinitePlace F ↦ w.ideleInfiniteCoord x) =
          Prod.fst ∘ (IdeleGroup.localUnitsEquiv (𝓞 F) F) := by
        funext x w
        exact (IdeleGroup.localUnitsEquiv_apply_fst x w).symm
      rw [heq]
      exact continuous_fst.comp (IdeleGroup.localUnitsEquiv (𝓞 F) F).continuous
    have hsnd : Continuous fun x : IdeleGroup (𝓞 F) F ↦ fun v : S ↦
        v.1.ideleFiniteCoord x := by
      refine continuous_pi fun v ↦ ?_
      have heq : (fun x : IdeleGroup (𝓞 F) F ↦ v.1.ideleFiniteCoord x) =
          (fun y ↦ y v.1) ∘ Prod.snd ∘ (IdeleGroup.localUnitsEquiv (𝓞 F) F) := by
        funext x
        exact (IdeleGroup.localUnitsEquiv_apply_snd x v.1).symm
      rw [heq]
      exact (RestrictedProduct.continuous_eval v.1).comp
        (continuous_snd.comp (IdeleGroup.localUnitsEquiv (𝓞 F) F).continuous)
    exact hfst.prodMk hsnd

/-- The infinite coordinate of `ideleGroupToSAdeleUnits F S x` is `w.ideleInfiniteCoord x`. -/
@[simp]
theorem ideleGroupToSAdeleUnits_apply_fst (x : NumberField.IdeleGroup (𝓞 F) F)
    (w : NumberField.InfinitePlace F) :
    (ideleGroupToSAdeleUnits F S x).1 w = w.ideleInfiniteCoord x := by
  rfl

/-- The finite coordinate of `ideleGroupToSAdeleUnits F S x` at `v ∈ S` is
`v.ideleFiniteCoord x`. -/
@[simp]
theorem ideleGroupToSAdeleUnits_apply_snd (x : NumberField.IdeleGroup (𝓞 F) F) (v : S) :
    (ideleGroupToSAdeleUnits F S x).2 v = v.1.ideleFiniteCoord x := by
  rfl

/-- `ideleGroupToSAdeleUnits F S` is a left inverse to `j_{F,S}`. -/
@[simp]
theorem ideleGroupToSAdeleUnits_sAdeleUnitsToIdeleGroup (p : SAdeleUnits F S) :
    ideleGroupToSAdeleUnits F S (sAdeleUnitsToIdeleGroup F S p) = p :=
  Prod.ext
    (funext fun w ↦ ideleInfiniteCoord_sAdeleUnitsToIdeleGroup F S p w)
    (funext fun v ↦ ideleFiniteCoord_sAdeleUnitsToIdeleGroup_of_mem F S p v.2)

/-- `j_{F,S} : GL_1(𝔸_{F,S}) →ₜ* 𝕀_F` is a closed embedding. -/
theorem isClosedEmbedding_sAdeleUnitsToIdeleGroup :
    Topology.IsClosedEmbedding (sAdeleUnitsToIdeleGroup F S) :=
  Function.LeftInverse.isClosedEmbedding
    (ideleGroupToSAdeleUnits_sAdeleUnitsToIdeleGroup F S)
    (ideleGroupToSAdeleUnits F S).continuous
    (sAdeleUnitsToIdeleGroup F S).continuous

/-- The diagonal embedding `𝒪_{F,S}ˣ →* GL_1(𝔸_{F,S})`. -/
def sUnitsEmbedding :
    (S : Set (HeightOneSpectrum (𝓞 F))).unit F →* SAdeleUnits F S :=
  (ideleGroupToSAdeleUnits F S).toMonoidHom.comp
    ((IdeleGroup.unitEmbedding (𝓞 F) F).comp
      ((S : Set (HeightOneSpectrum (𝓞 F))).unit F).subtype)

/-- The infinite coordinate of `sUnitsEmbedding F S a` at `w` is the image of `a` in
`w.Completionˣ`. -/
@[simp]
theorem sUnitsEmbedding_apply_fst (a : (S : Set (HeightOneSpectrum (𝓞 F))).unit F)
    (w : NumberField.InfinitePlace F) :
    (sUnitsEmbedding F S a).1 w = Units.map (algebraMap F w.Completion).toMonoidHom a.1 :=
  InfinitePlace.ideleInfiniteCoord_unitEmbedding w a.1

/-- The finite coordinate of `sUnitsEmbedding F S a` at `v ∈ S` is the image of `a` in
`(v.1.adicCompletion F)ˣ`. -/
@[simp]
theorem sUnitsEmbedding_apply_snd (a : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) (v : S) :
    (sUnitsEmbedding F S a).2 v = Units.map (algebraMap F (v.1.adicCompletion F)).toMonoidHom a.1 :=
  HeightOneSpectrum.ideleFiniteCoord_unitEmbedding v.1 a.1

/-- The diagonal embedding `𝒪_{F,S}ˣ →* GL_1(𝔸_{F,S})` is injective. -/
theorem sUnitsEmbedding_injective : Function.Injective (sUnitsEmbedding F S) := by
  intro a b hab
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hw := congrFun (congrArg Prod.fst hab) w
  rw [sUnitsEmbedding_apply_fst, sUnitsEmbedding_apply_fst] at hw
  have hval := congrArg Units.val hw
  simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe] at hval
  exact Subtype.ext (Units.ext ((algebraMap F w.Completion).injective hval))

/-- The principal `S`-unit subgroup `𝒪_{F,S}ˣ ≤ GL_1(𝔸_{F,S})`. -/
def sPrincipalSubgroup : Subgroup (SAdeleUnits F S) :=
  (sUnitsEmbedding F S).range

/-- Membership characterization for `sPrincipalSubgroup`. -/
@[simp]
theorem mem_sPrincipalSubgroup_iff {u : SAdeleUnits F S} :
    u ∈ sPrincipalSubgroup F S ↔
      ∃ a : (S : Set (HeightOneSpectrum (𝓞 F))).unit F, sUnitsEmbedding F S a = u := by
  rfl

/-- The `S`-idele class group `J_{F,S} = GL_1(𝔸_{F,S}) / 𝒪_{F,S}ˣ`. -/
abbrev SIdeleClassGroup :=
  SAdeleUnits F S ⧸ sPrincipalSubgroup F S

/-- The composite continuous homomorphism `GL_1(𝔸_{F,S}) →ₜ* 𝕀_F →ₜ* C_F →ₜ* C_F / K̄_S`. -/
def sAdeleUnitsToUnramifiedQuotient :
    SAdeleUnits F S →ₜ* UnramifiedIdeleClassQuotient F S where
  toMonoidHom :=
    (QuotientGroup.mk' (integralUnitsOutsideSClassSubgroup F S)).comp
      ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)).comp
        (sAdeleUnitsToIdeleGroup F S).toMonoidHom)
  continuous_toFun :=
    QuotientGroup.continuous_mk.comp
      (QuotientGroup.continuous_mk.comp (sAdeleUnitsToIdeleGroup F S).continuous)

/-- Evaluating `sAdeleUnitsToUnramifiedQuotient F S` applies the double quotient projection to
`j_{F,S}(u)`. -/
@[simp]
theorem sAdeleUnitsToUnramifiedQuotient_apply (u : SAdeleUnits F S) :
    sAdeleUnitsToUnramifiedQuotient F S u =
      QuotientGroup.mk (QuotientGroup.mk (sAdeleUnitsToIdeleGroup F S u)) := by
  rfl

/-- The kernel of `GL_1(𝔸_{F,S}) →ₜ* C_F / K̄_S` is precisely `sPrincipalSubgroup F S`. -/
theorem ker_sAdeleUnitsToUnramifiedQuotient :
    (sAdeleUnitsToUnramifiedQuotient F S).ker = sPrincipalSubgroup F S := by
  ext u
  rw [MonoidHom.mem_ker, mem_sPrincipalSubgroup_iff]
  change QuotientGroup.mk (QuotientGroup.mk (sAdeleUnitsToIdeleGroup F S u) :
      NumberField.IdeleClassGroup (𝓞 F) F) = (1 : UnramifiedIdeleClassQuotient F S) ↔ _
  rw [QuotientGroup.eq_one_iff, mem_integralUnitsOutsideSClassSubgroup_iff]
  constructor
  · rintro ⟨k, hk, hkq⟩
    have hdiff : k⁻¹ * sAdeleUnitsToIdeleGroup F S u ∈ IdeleGroup.principalSubgroup (𝓞 F) F :=
      QuotientGroup.eq.mp hkq
    obtain ⟨a, ha⟩ := hdiff
    have hju : sAdeleUnitsToIdeleGroup F S u = IdeleGroup.unitEmbedding (𝓞 F) F a * k := by
      rw [ha, mul_comm k⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    have haS : a ∈ (S : Set (HeightOneSpectrum (𝓞 F))).unit F := by
      rw [← IdeleGroup.forall_valued_ideleFiniteCoord_unitEmbedding_eq_one_iff (R := 𝓞 F)]
      intro v hv
      have hv_notS : v ∉ S := hv
      have hk_out : Valued.v (v.ideleFiniteCoord k : v.adicCompletion F) = 1 :=
        (mem_integralUnitsOutsideS_iff.mp hk).2.2 v hv_notS
      have hju_v : v.ideleFiniteCoord (sAdeleUnitsToIdeleGroup F S u) = 1 :=
        ideleFiniteCoord_sAdeleUnitsToIdeleGroup_of_notMem F S u hv_notS
      have hmul : Valued.v (v.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 F) F a) :
          v.adicCompletion F) * Valued.v (v.ideleFiniteCoord k : v.adicCompletion F) = 1 := by
        rw [← map_mul, ← Units.val_mul, ← map_mul, ← hju, hju_v, Units.val_one, map_one]
      rwa [hk_out, mul_one] at hmul
    refine ⟨⟨a, haS⟩, ?_⟩
    have hk_proj : ideleGroupToSAdeleUnits F S k = 1 := by
      obtain ⟨hkinf, hkS, _⟩ := mem_integralUnitsOutsideS_iff.mp hk
      exact Prod.ext (funext fun w ↦ hkinf w) (funext fun v ↦ hkS v.1 v.2)
    have hproj := congrArg (ideleGroupToSAdeleUnits F S) hju
    rw [ideleGroupToSAdeleUnits_sAdeleUnitsToIdeleGroup, map_mul, hk_proj, mul_one] at hproj
    exact hproj.symm
  · rintro ⟨a, rfl⟩
    let k : IdeleGroup (𝓞 F) F :=
      (IdeleGroup.unitEmbedding (𝓞 F) F a.1)⁻¹ *
        sAdeleUnitsToIdeleGroup F S (sUnitsEmbedding F S a)
    have hk : k ∈ integralUnitsOutsideS F S := by
      refine mem_integralUnitsOutsideS_iff.mpr ⟨fun w ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · simp only [k, map_mul, map_inv, ideleInfiniteCoord_sAdeleUnitsToIdeleGroup,
          sUnitsEmbedding_apply_fst, InfinitePlace.ideleInfiniteCoord_unitEmbedding, inv_mul_cancel]
      · simp only [k, map_mul, map_inv, ideleFiniteCoord_sAdeleUnitsToIdeleGroup_of_mem F S _ hv,
          sUnitsEmbedding_apply_snd, HeightOneSpectrum.ideleFiniteCoord_unitEmbedding,
          inv_mul_cancel]
      · have hva : Valued.v (v.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 F) F a.1) :
            v.adicCompletion F) = 1 :=
          (IdeleGroup.forall_valued_ideleFiniteCoord_unitEmbedding_eq_one_iff (R := 𝓞 F) a.1).mpr
            a.2 v hv
        simp only [k, map_mul, map_inv,
          ideleFiniteCoord_sAdeleUnitsToIdeleGroup_of_notMem F S _ hv,
          mul_one, Units.val_inv_eq_inv_val, map_inv₀, hva, inv_one]
    refine ⟨k, hk, ?_⟩
    have hprinc : (QuotientGroup.mk (IdeleGroup.unitEmbedding (𝓞 F) F a.1) :
        NumberField.IdeleClassGroup (𝓞 F) F) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨a.1, rfl⟩
    change (QuotientGroup.mk k : NumberField.IdeleClassGroup (𝓞 F) F) =
      QuotientGroup.mk (sAdeleUnitsToIdeleGroup F S (sUnitsEmbedding F S a))
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hprinc, inv_one, one_mul]

/-- The principal `S`-unit subgroup `𝒪_{F,S}ˣ` is closed in `GL_1(𝔸_{F,S})`. -/
theorem isClosed_sPrincipalSubgroup :
    IsClosed (sPrincipalSubgroup F S : Set (SAdeleUnits F S)) := by
  let _ : T3Space (UnramifiedIdeleClassQuotient F S) := t3Space_unramifiedIdeleClassQuotient F S
  rw [← ker_sAdeleUnitsToUnramifiedQuotient]
  exact (sAdeleUnitsToUnramifiedQuotient F S).isClosed_ker

/-- `J_{F,S}` is Hausdorff and regular (`T3Space`). -/
theorem t3Space_sIdeleClassGroup : T3Space (SIdeleClassGroup F S) := by
  let _ : IsClosed (sPrincipalSubgroup F S : Set (SAdeleUnits F S)) :=
    isClosed_sPrincipalSubgroup F S
  infer_instance

/-- `J_{F,S}` is locally compact. -/
theorem locallyCompactSpace_sIdeleClassGroup : LocallyCompactSpace (SIdeleClassGroup F S) := by
  let _ : LocallyCompactSpace (SAdeleUnits F S) := locallyCompactSpace_sAdeleUnits F S
  infer_instance

/-- `J_{F,S}` is second countable. -/
theorem secondCountableTopology_sIdeleClassGroup :
    SecondCountableTopology (SIdeleClassGroup F S) := by
  have : SecondCountableTopology (SAdeleUnits F S) := secondCountableTopology_sAdeleUnits F S
  exact (QuotientGroup.isOpenQuotientMap_mk (N := sPrincipalSubgroup F S)).secondCountableTopology

/-- The canonical continuous homomorphism `J_{F,S} →ₜ* C_F / K̄_S` induced by `j_{F,S}`. -/
def sIdeleClassToUnramifiedQuotient :
    SIdeleClassGroup F S →ₜ* UnramifiedIdeleClassQuotient F S where
  toMonoidHom :=
    QuotientGroup.lift (sPrincipalSubgroup F S)
      (sAdeleUnitsToUnramifiedQuotient F S).toMonoidHom fun u hu ↦ by
        rw [← ker_sAdeleUnitsToUnramifiedQuotient] at hu
        exact hu
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk (sPrincipalSubgroup F S)).continuous_iff.mpr
      (sAdeleUnitsToUnramifiedQuotient F S).continuous

/-- Evaluating `sIdeleClassToUnramifiedQuotient F S` on a coset `QuotientGroup.mk u` gives the
double coset of `j_{F,S}(u)`. -/
@[simp]
theorem sIdeleClassToUnramifiedQuotient_mk (u : SAdeleUnits F S) :
    sIdeleClassToUnramifiedQuotient F S (QuotientGroup.mk u) =
      QuotientGroup.mk (QuotientGroup.mk (sAdeleUnitsToIdeleGroup F S u)) := by
  rfl

/-- `J_{F,S} →ₜ* C_F / K̄_S` is injective. -/
theorem sIdeleClassToUnramifiedQuotient_injective :
    Function.Injective (sIdeleClassToUnramifiedQuotient F S) := by
  refine (MonoidHom.ker_eq_bot_iff _).mp (eq_bot_iff.mpr fun q hq ↦ ?_)
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  have hu : u ∈ (sAdeleUnitsToUnramifiedQuotient F S).ker := hq
  rw [ker_sAdeleUnitsToUnramifiedQuotient] at hu
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff u).mpr hu)

end SIdeleClassGroup

/-! ### Part 4: Full `S`-ideles `I_{F,S}`, splitting `I_{F,S} ≃ₜ* GL_1(𝔸_{F,S}) × K_S` -/

section FullSIdeles

variable (F : Type*) [Field F] [NumberField F]
  (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))

/-- An idele of `F` lies in `I_{F,S} = sIdeles F (S : Set _)` iff its finite coordinate at every
`v ∉ S` has valuation `1`. -/
theorem mem_sIdeles_self_iff {x : NumberField.IdeleGroup (𝓞 F) F} :
    x ∈ TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))) ↔
      ∀ v ∉ S, Valued.v (v.ideleFiniteCoord x : v.adicCompletion F) = 1 := by
  rw [TauCeti.GlobalNumberFields.mem_sIdeles_iff]
  refine forall_congr' fun v ↦ ?_
  have hv : v.under (𝓞 F) = v := under_self_eq F v
  refine imp_congr_left (not_congr ?_)
  exact (iff_of_eq (congrArg (· ∈ (S : Set (HeightOneSpectrum (𝓞 F)))) hv)).trans
    Finset.mem_coe

/-- The full `S`-idele subgroup `I_{F,S}` is open in `𝕀_F`. -/
theorem isOpen_sIdeles :
    IsOpen (TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))) :
      Set (NumberField.IdeleGroup (𝓞 F) F)) := by
  have hpre : (TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))) :
      Set (IdeleGroup (𝓞 F) F)) =
      IdeleGroup.toFiniteIdele (𝓞 F) F ⁻¹'
        (FiniteAdeleRing.sIntegralUnits (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F))) :
          Set (FiniteAdeleRing (𝓞 F) F)ˣ) := by
    ext x
    simp only [SetLike.mem_coe, mem_sIdeles_self_iff, Set.mem_preimage,
      FiniteAdeleRing.mem_sIntegralUnits_iff, IdeleGroup.coe_toFiniteIdele,
      HeightOneSpectrum.coe_ideleFiniteCoord]
  rw [hpre]
  exact (TauCeti.isOpen_sIntegralUnits (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F)))).preimage
    (continuous_toFiniteIdele F)

/-- The full `S`-idele subgroup `I_{F,S}` is closed in `𝕀_F`. -/
theorem isClosed_sIdeles :
    IsClosed (TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))) :
      Set (NumberField.IdeleGroup (𝓞 F) F)) :=
  Subgroup.isClosed_of_isOpen _ (isOpen_sIdeles F S)

/-- The topological group splitting `I_{F,S} ≃ₜ* GL_1(𝔸_{F,S}) × K_S`. -/
def sIdelesSplitEquiv :
    TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))) ≃ₜ*
      SAdeleUnits F S × integralUnitsOutsideS F S := by
  have hmem_K (x : TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F)))) :
      x.1 * (sAdeleUnitsToIdeleGroup F S (ideleGroupToSAdeleUnits F S x.1))⁻¹ ∈
        integralUnitsOutsideS F S := by
    refine mem_integralUnitsOutsideS_iff.mpr ⟨fun w ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · simp only [map_mul, map_inv, ideleInfiniteCoord_sAdeleUnitsToIdeleGroup,
        ideleGroupToSAdeleUnits_apply_fst, mul_inv_cancel]
    · simp only [map_mul, map_inv, ideleFiniteCoord_sAdeleUnitsToIdeleGroup_of_mem F S _ hv,
        ideleGroupToSAdeleUnits_apply_snd, mul_inv_cancel]
    · have hxv : Valued.v (v.ideleFiniteCoord x.1 : v.adicCompletion F) = 1 :=
        (mem_sIdeles_self_iff F S).mp x.2 v hv
      simp only [map_mul, map_inv, ideleFiniteCoord_sAdeleUnitsToIdeleGroup_of_notMem F S _ hv,
        inv_one, mul_one, hxv]
  have hmem_I (p : SAdeleUnits F S × integralUnitsOutsideS F S) :
      sAdeleUnitsToIdeleGroup F S p.1 * p.2.1 ∈
        TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))) := by
    refine (mem_sIdeles_self_iff F S).mpr fun v hv ↦ ?_
    have hkv : Valued.v (v.ideleFiniteCoord p.2.1 : v.adicCompletion F) = 1 :=
      (mem_integralUnitsOutsideS_iff.mp p.2.2).2.2 v hv
    simp only [map_mul, ideleFiniteCoord_sAdeleUnitsToIdeleGroup_of_notMem F S _ hv, one_mul, hkv]
  exact
    { toFun := fun x ↦
        (ideleGroupToSAdeleUnits F S x.1,
          ⟨x.1 * (sAdeleUnitsToIdeleGroup F S (ideleGroupToSAdeleUnits F S x.1))⁻¹, hmem_K x⟩)
      invFun := fun p ↦ ⟨sAdeleUnitsToIdeleGroup F S p.1 * p.2.1, hmem_I p⟩
      left_inv := fun x ↦ Subtype.ext <| by
        change sAdeleUnitsToIdeleGroup F S (ideleGroupToSAdeleUnits F S x.1) *
          (x.1 * (sAdeleUnitsToIdeleGroup F S (ideleGroupToSAdeleUnits F S x.1))⁻¹) = x.1
        rw [mul_comm (sAdeleUnitsToIdeleGroup F S _), inv_mul_cancel_right]
      right_inv := fun p ↦ by
        have hk_proj : ideleGroupToSAdeleUnits F S p.2.1 = 1 := by
          obtain ⟨hkinf, hkS, _⟩ := mem_integralUnitsOutsideS_iff.mp p.2.2
          exact Prod.ext (funext fun w ↦ hkinf w) (funext fun v ↦ hkS v.1 v.2)
        have hproj :
            ideleGroupToSAdeleUnits F S (sAdeleUnitsToIdeleGroup F S p.1 * p.2.1) = p.1 := by
          rw [map_mul, ideleGroupToSAdeleUnits_sAdeleUnitsToIdeleGroup, hk_proj, mul_one]
        refine Prod.ext hproj (Subtype.ext ?_)
        change (sAdeleUnitsToIdeleGroup F S p.1 * p.2.1) *
          (sAdeleUnitsToIdeleGroup F S
            (ideleGroupToSAdeleUnits F S (sAdeleUnitsToIdeleGroup F S p.1 * p.2.1)))⁻¹ = p.2.1
        rw [hproj, mul_comm (sAdeleUnitsToIdeleGroup F S p.1), mul_inv_cancel_right]
      map_mul' := fun x y ↦ Prod.ext
        (map_mul (ideleGroupToSAdeleUnits F S) x.1 y.1)
        (Subtype.ext <| by
          change (x.1 * y.1) *
            (sAdeleUnitsToIdeleGroup F S (ideleGroupToSAdeleUnits F S (x.1 * y.1)))⁻¹ =
            (x.1 * (sAdeleUnitsToIdeleGroup F S (ideleGroupToSAdeleUnits F S x.1))⁻¹) *
              (y.1 * (sAdeleUnitsToIdeleGroup F S (ideleGroupToSAdeleUnits F S y.1))⁻¹)
          rw [map_mul, map_mul, mul_inv]
          ac_rfl)
      continuous_toFun :=
        ((ideleGroupToSAdeleUnits F S).continuous.comp continuous_subtype_val).prodMk
          ((continuous_subtype_val.mul
            ((sAdeleUnitsToIdeleGroup F S).continuous.comp
              ((ideleGroupToSAdeleUnits F S).continuous.comp
                continuous_subtype_val)).inv).subtype_mk hmem_K)
      continuous_invFun :=
        (((sAdeleUnitsToIdeleGroup F S).continuous.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd)).subtype_mk hmem_I }

/-- The first component of `sIdelesSplitEquiv F S x` is `ideleGroupToSAdeleUnits F S x.1`. -/
@[simp]
theorem sIdelesSplitEquiv_apply_fst
    (x : TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F)))) :
    (sIdelesSplitEquiv F S x).1 = ideleGroupToSAdeleUnits F S x.1 := by
  rfl

/-- The inverse of `sIdelesSplitEquiv F S` multiplies `j_{F,S}(u)` by `k`. -/
@[simp]
theorem coe_sIdelesSplitEquiv_symm_apply (u : SAdeleUnits F S)
    (k : integralUnitsOutsideS F S) :
    ((sIdelesSplitEquiv F S).symm (u, k) : NumberField.IdeleGroup (𝓞 F) F) =
      sAdeleUnitsToIdeleGroup F S u * k.1 := by
  rfl

/-- `J_{F,S} →ₜ* C_F / K̄_S` is an open map. -/
theorem isOpenMap_sIdeleClassToUnramifiedQuotient :
    IsOpenMap (sIdeleClassToUnramifiedQuotient F S) := by
  intro U hU
  let V : Set (SAdeleUnits F S) := QuotientGroup.mk ⁻¹' U
  have hV : IsOpen V := hU.preimage QuotientGroup.continuous_mk
  let W_sub : Set (TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F)))) :=
    (sIdelesSplitEquiv F S).symm '' (V ×ˢ Set.univ)
  have hW_sub : IsOpen W_sub :=
    (sIdelesSplitEquiv F S).symm.toHomeomorph.isOpenMap _ (hV.prod isOpen_univ)
  let W : Set (IdeleGroup (𝓞 F) F) := Subtype.val '' W_sub
  have hW : IsOpen W := (isOpen_sIdeles F S).isOpenMap_subtype_val _ hW_sub
  let q : IdeleGroup (𝓞 F) F → UnramifiedIdeleClassQuotient F S :=
    fun g ↦ QuotientGroup.mk (QuotientGroup.mk g)
  have hq_open : IsOpenMap q :=
    (QuotientGroup.isOpenQuotientMap_mk
      (N := integralUnitsOutsideSClassSubgroup F S)).isOpenMap.comp
      (QuotientGroup.isOpenQuotientMap_mk (N := IdeleGroup.principalSubgroup (𝓞 F) F)).isOpenMap
  have himg : q '' W = sIdeleClassToUnramifiedQuotient F S '' U := by
    ext y
    constructor
    · rintro ⟨g, ⟨x, ⟨⟨u, k⟩, ⟨huV, -⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨QuotientGroup.mk u, huV, ?_⟩
      rw [sIdeleClassToUnramifiedQuotient_mk, coe_sIdelesSplitEquiv_symm_apply]
      change QuotientGroup.mk (QuotientGroup.mk (sAdeleUnitsToIdeleGroup F S u)) =
        QuotientGroup.mk (QuotientGroup.mk (sAdeleUnitsToIdeleGroup F S u * k.1))
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff (QuotientGroup.mk k.1)).mpr
          (mem_integralUnitsOutsideSClassSubgroup_iff.mpr ⟨k.1, k.2, rfl⟩), mul_one]
    · rintro ⟨c, hcU, rfl⟩
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
      refine ⟨sAdeleUnitsToIdeleGroup F S u,
        ⟨(sIdelesSplitEquiv F S).symm (u, 1),
          ⟨(u, 1), ⟨hcU, trivial⟩, rfl⟩, by simp⟩, ?_⟩
      rfl
  rw [← himg]
  exact hq_open W hW

/-- `J_{F,S} →ₜ* C_F / K̄_S` is an open embedding. -/
theorem isOpenEmbedding_sIdeleClassToUnramifiedQuotient :
    Topology.IsOpenEmbedding (sIdeleClassToUnramifiedQuotient F S) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (sIdeleClassToUnramifiedQuotient F S).continuous
    (sIdeleClassToUnramifiedQuotient_injective F S)
    (isOpenMap_sIdeleClassToUnramifiedQuotient F S)

/-- `J_{F,S} →ₜ* C_F / K̄_S` is a closed embedding. -/
theorem isClosedEmbedding_sIdeleClassToUnramifiedQuotient :
    Topology.IsClosedEmbedding (sIdeleClassToUnramifiedQuotient F S) := by
  have hopen := isOpenEmbedding_sIdeleClassToUnramifiedQuotient F S
  have hclosed_range : IsClosed (Set.range (sIdeleClassToUnramifiedQuotient F S)) := by
    have hr : Set.range (sIdeleClassToUnramifiedQuotient F S) =
        ((sIdeleClassToUnramifiedQuotient F S).toMonoidHom.range :
          Set (UnramifiedIdeleClassQuotient F S)) := rfl
    rw [hr]
    exact Subgroup.isClosed_of_isOpen _ (hr ▸ hopen.isOpen_range)
  exact ⟨hopen.isEmbedding, hclosed_range⟩

/-- The subgroup of principal ideles inside the full `S`-idele group `I_{F,S}`. -/
def sPrincipalSubgroupInSIdeles :
    Subgroup (TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F)))) :=
  (IdeleGroup.principalSubgroup (𝓞 F) F).subgroupOf
    (TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))))

/-- An `S`-idele lies in `sPrincipalSubgroupInSIdeles F S` iff it is the principal idele of an
`S`-unit in `𝒪_{F,S}ˣ`. -/
theorem mem_sPrincipalSubgroupInSIdeles_iff
    {x : TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F)))} :
    x ∈ sPrincipalSubgroupInSIdeles F S ↔
      ∃ a ∈ (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
        IdeleGroup.unitEmbedding (𝓞 F) F a = x.1 := by
  change x.1 ∈ IdeleGroup.principalSubgroup (𝓞 F) F ↔ _
  exact IdeleGroup.mem_principalSubgroup_iff_exists_mem_unit ((mem_sIdeles_self_iff F S).mp x.2)

/-- The full `S`-idele class group `C_{F,S} = I_{F,S} / 𝒪_{F,S}ˣ`. -/
abbrev FullSIdeleClassGroup :=
  TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))) ⧸
    sPrincipalSubgroupInSIdeles F S

/-- The canonical continuous homomorphism `C_{F,S} →ₜ* C_F`. -/
def fullSIdeleClassToIdeleClass :
    FullSIdeleClassGroup F S →ₜ* NumberField.IdeleClassGroup (𝓞 F) F where
  toMonoidHom :=
    QuotientGroup.lift (sPrincipalSubgroupInSIdeles F S)
      ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)).comp
        (TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F)))).subtype)
      fun x hx ↦ (QuotientGroup.eq_one_iff x.1).mpr hx
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk (sPrincipalSubgroupInSIdeles F S)).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp continuous_subtype_val)

/-- Evaluating `fullSIdeleClassToIdeleClass F S` on a coset `QuotientGroup.mk x` gives the idele
class of `x.1`. -/
@[simp]
theorem fullSIdeleClassToIdeleClass_mk
    (x : TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F)))) :
    fullSIdeleClassToIdeleClass F S (QuotientGroup.mk x) = QuotientGroup.mk x.1 := by
  rfl

/-- `C_{F,S} →ₜ* C_F` is injective. -/
theorem fullSIdeleClassToIdeleClass_injective :
    Function.Injective (fullSIdeleClassToIdeleClass F S) := by
  refine (MonoidHom.ker_eq_bot_iff _).mp (eq_bot_iff.mpr fun q hq ↦ ?_)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have hx : x.1 ∈ IdeleGroup.principalSubgroup (𝓞 F) F :=
    (QuotientGroup.eq_one_iff x.1).mp hq
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hx)

/-- `C_{F,S} →ₜ* C_F` is an open embedding. -/
theorem isOpenEmbedding_fullSIdeleClassToIdeleClass :
    Topology.IsOpenEmbedding (fullSIdeleClassToIdeleClass F S) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (fullSIdeleClassToIdeleClass F S).continuous
    (fullSIdeleClassToIdeleClass_injective F S) fun U hU ↦ ?_
  have hpre : IsOpen ((QuotientGroup.mk :
      TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))) →
        FullSIdeleClassGroup F S) ⁻¹' U) :=
    hU.preimage QuotientGroup.continuous_mk
  have hW : IsOpen (Subtype.val '' ((QuotientGroup.mk :
      TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))) →
        FullSIdeleClassGroup F S) ⁻¹' U)) :=
    (isOpen_sIdeles F S).isOpenMap_subtype_val _ hpre
  have himg : (QuotientGroup.mk : IdeleGroup (𝓞 F) F → IdeleClassGroup (𝓞 F) F) ''
      (Subtype.val '' ((QuotientGroup.mk :
        TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))) →
          FullSIdeleClassGroup F S) ⁻¹' U)) = fullSIdeleClassToIdeleClass F S '' U := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hxU, rfl⟩, rfl⟩
      exact ⟨QuotientGroup.mk x, hxU, rfl⟩
    · rintro ⟨c, hcU, rfl⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
      exact ⟨x.1, ⟨x, hcU, rfl⟩, rfl⟩
  rw [← himg]
  exact (QuotientGroup.isOpenQuotientMap_mk
    (N := IdeleGroup.principalSubgroup (𝓞 F) F)).isOpenMap _ hW

/-- `C_{F,S} →ₜ* C_F` is a closed embedding. -/
theorem isClosedEmbedding_fullSIdeleClassToIdeleClass :
    Topology.IsClosedEmbedding (fullSIdeleClassToIdeleClass F S) := by
  have hopen := isOpenEmbedding_fullSIdeleClassToIdeleClass F S
  have hclosed_range : IsClosed (Set.range (fullSIdeleClassToIdeleClass F S)) := by
    have hr : Set.range (fullSIdeleClassToIdeleClass F S) =
        ((fullSIdeleClassToIdeleClass F S).toMonoidHom.range :
          Set (NumberField.IdeleClassGroup (𝓞 F) F)) := rfl
    rw [hr]
    exact Subgroup.isClosed_of_isOpen _ (hr ▸ hopen.isOpen_range)
  exact ⟨hopen.isEmbedding, hclosed_range⟩

/-- The idelic norm on `C_{F,S}`, obtained by restricting `ideleClassNormHom F` along
`C_{F,S} →ₜ* C_F`. -/
def fullSIdeleClassNorm : FullSIdeleClassGroup F S →ₜ* ℝ≥0ˣ :=
  (ideleClassNormHom F).comp (fullSIdeleClassToIdeleClass F S)

/-- Evaluating `fullSIdeleClassNorm F S` on `QuotientGroup.mk x` gives `ideleNorm x.1`. -/
@[simp]
theorem fullSIdeleClassNorm_mk
    (x : TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F)))) :
    fullSIdeleClassNorm F S (QuotientGroup.mk x) = TauCeti.GlobalNumberFields.ideleNorm x.1 := by
  change ideleClassNormHom F (QuotientGroup.mk x.1) = ideleNorm x.1
  rw [ideleClassNormHom_apply, ideleClassNorm_mk]

/-- The canonical `ℝ>0`-modulation on `C_{F,S}`. -/
def fullSIdeleClassModulation : RealModulation (FullSIdeleClassGroup F S) where
  norm := fullSIdeleClassNorm F S
  compact_ker := by
    have hpre : ((fullSIdeleClassNorm F S).ker : Set (FullSIdeleClassGroup F S)) =
        fullSIdeleClassToIdeleClass F S ⁻¹'
          (((ideleClassModulation F).norm : IdeleClassGroup (𝓞 F) F →* ℝ≥0ˣ).ker :
            Set (IdeleClassGroup (𝓞 F) F)) := by
      ext c
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom,
        Set.mem_preimage, ideleClassModulation_norm]
      rfl
    have hcomp_cod : IsCompact (((ideleClassModulation F).norm :
        IdeleClassGroup (𝓞 F) F →* ℝ≥0ˣ).ker : Set (IdeleClassGroup (𝓞 F) F)) :=
      isCompact_iff_compactSpace.mpr (ideleClassModulation F).compact_ker
    exact isCompact_iff_compactSpace.mp <| by
      rw [hpre]
      exact (isClosedEmbedding_fullSIdeleClassToIdeleClass F S).isCompact_preimage hcomp_cod
  exists_section := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hmem (t : ℝ≥0ˣ) : ideleNormSection F w t ∈
        TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))) := by
      refine (mem_sIdeles_self_iff F S).mpr fun v _ ↦ ?_
      rw [ideleNormSection_apply, HeightOneSpectrum.ideleFiniteCoord_ofCompletion, Units.val_one,
        map_one]
    let τI : ℝ≥0ˣ →ₜ* TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))) :=
      { toFun := fun t ↦ ⟨ideleNormSection F w t, hmem t⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        continuous_toFun := (ideleNormSection F w).continuous.subtype_mk hmem }
    let τ : ℝ≥0ˣ →ₜ* FullSIdeleClassGroup F S :=
      { toMonoidHom := (QuotientGroup.mk' (sPrincipalSubgroupInSIdeles F S)).comp τI.toMonoidHom
        continuous_toFun := QuotientGroup.continuous_mk.comp τI.continuous }
    refine ⟨τ, fun t ↦ ?_⟩
    change fullSIdeleClassNorm F S (QuotientGroup.mk ⟨ideleNormSection F w t, hmem t⟩) = t
    rw [fullSIdeleClassNorm_mk, ideleNorm_ideleNormSection]

/-- The norm of `fullSIdeleClassModulation F S` is `fullSIdeleClassNorm F S`. -/
@[simp]
theorem fullSIdeleClassModulation_norm :
    (fullSIdeleClassModulation F S).norm = fullSIdeleClassNorm F S := by
  rfl

/-- The canonical continuous surjection `C_{F,S} →ₜ* J_{F,S}` forgetting the integral unit
coordinates outside `S`. -/
def fullSIdeleClassToSIdeleClass : FullSIdeleClassGroup F S →ₜ* SIdeleClassGroup F S where
  toMonoidHom :=
    QuotientGroup.lift (sPrincipalSubgroupInSIdeles F S)
      ((QuotientGroup.mk' (sPrincipalSubgroup F S)).comp
        ((ideleGroupToSAdeleUnits F S).toMonoidHom.comp
          (TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F)))).subtype))
      fun x hx ↦ by
        obtain ⟨a, haS, ha⟩ := (mem_sPrincipalSubgroupInSIdeles_iff F S).mp hx
        refine (QuotientGroup.eq_one_iff (ideleGroupToSAdeleUnits F S x.1)).mpr ?_
        rw [mem_sPrincipalSubgroup_iff]
        refine ⟨⟨a, haS⟩, ?_⟩
        change ideleGroupToSAdeleUnits F S (IdeleGroup.unitEmbedding (𝓞 F) F a) =
          ideleGroupToSAdeleUnits F S x.1
        rw [ha]
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk (sPrincipalSubgroupInSIdeles F S)).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp
        ((ideleGroupToSAdeleUnits F S).continuous.comp continuous_subtype_val))

/-- Evaluating `fullSIdeleClassToSIdeleClass F S` on `QuotientGroup.mk x` projects `x.1` to
`GL_1(𝔸_{F,S})` and takes its class in `J_{F,S}`. -/
@[simp]
theorem fullSIdeleClassToSIdeleClass_mk
    (x : TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F)))) :
    fullSIdeleClassToSIdeleClass F S (QuotientGroup.mk x) =
      QuotientGroup.mk (ideleGroupToSAdeleUnits F S x.1) := by
  rfl

/-- The projection `C_{F,S} →ₜ* J_{F,S}` is surjective. -/
theorem fullSIdeleClassToSIdeleClass_surjective :
    Function.Surjective (fullSIdeleClassToSIdeleClass F S) := by
  intro q
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨QuotientGroup.mk ((sIdelesSplitEquiv F S).symm (u, 1)), ?_⟩
  rw [fullSIdeleClassToSIdeleClass_mk, coe_sIdelesSplitEquiv_symm_apply]
  simp only [OneMemClass.coe_one, mul_one, ideleGroupToSAdeleUnits_sAdeleUnitsToIdeleGroup]

end FullSIdeles

/-! ### Part 5: `S`-idelic norm, `ℝ>0`-modulation on `J_{F,S}`, and tensor decomposition -/

section SIdeleModulation

variable (F : Type*) [Field F] [NumberField F]
  (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))

/-- The `S`-idelic norm `|·|_{F,S} : GL_1(𝔸_{F,S}) →ₜ* ℝ>0`, the product of normalized local
absolute values over all places in `Σ_∞ ∪ S`. -/
def sAdeleUnitsNorm : SAdeleUnits F S →ₜ* ℝ≥0ˣ where
  toFun p :=
    (∏ w : NumberField.InfinitePlace F, infinitePlaceNorm w (p.1 w)) *
      (∏ v : S, finitePlaceNorm v.1 (p.2 v))
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
    ac_rfl
  continuous_toFun :=
    (continuous_finsetProd Finset.univ fun w _ ↦
      (infinitePlaceNorm w).continuous.comp ((continuous_apply w).comp continuous_fst)).mul
      (continuous_finsetProd Finset.univ fun v _ ↦
        (finitePlaceNorm v.1).continuous.comp ((continuous_apply v).comp continuous_snd))

/-- Evaluating `sAdeleUnitsNorm F S` gives the product of local norms over `Σ_∞ ∪ S`. -/
@[simp]
theorem sAdeleUnitsNorm_apply (p : SAdeleUnits F S) :
    sAdeleUnitsNorm F S p =
      (∏ w : NumberField.InfinitePlace F, infinitePlaceNorm w (p.1 w)) *
        (∏ v : S, finitePlaceNorm v.1 (p.2 v)) := by
  rfl

/-- The global idele norm restricted along `j_{F,S}` coincides with `sAdeleUnitsNorm F S`. -/
theorem ideleNorm_sAdeleUnitsToIdeleGroup (p : SAdeleUnits F S) :
    TauCeti.GlobalNumberFields.ideleNorm (sAdeleUnitsToIdeleGroup F S p) =
      sAdeleUnitsNorm F S p := by
  classical
  apply Units.ext
  apply NNReal.eq
  rw [coe_ideleNorm, sAdeleUnitsNorm_apply, Units.val_mul, NNReal.coe_mul]
  have hcoeInf :
      (((∏ w : InfinitePlace F, infinitePlaceNorm w (p.1 w) : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
        ∏ w : InfinitePlace F, ((infinitePlaceNorm w (p.1 w) : ℝ≥0) : ℝ) := by
    change ((Units.coeHom ℝ≥0 (∏ w : InfinitePlace F, infinitePlaceNorm w (p.1 w)) : ℝ≥0) : ℝ) = _
    rw [map_prod, NNReal.coe_prod]
    rfl
  have hcoeFin :
      (((∏ v : S, finitePlaceNorm v.1 (p.2 v) : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
        ∏ v : S, ((finitePlaceNorm v.1 (p.2 v) : ℝ≥0) : ℝ) := by
    change ((Units.coeHom ℝ≥0 (∏ v : S, finitePlaceNorm v.1 (p.2 v)) : ℝ≥0) : ℝ) = _
    rw [map_prod, NNReal.coe_prod]
    rfl
  rw [hcoeInf, hcoeFin]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [ideleInfiniteCoord_sAdeleUnitsToIdeleGroup, coe_infinitePlaceNorm_apply]
  · have hsupp : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 F) ↦
        ‖(v.ideleFiniteCoord (sAdeleUnitsToIdeleGroup F S p) : v.adicCompletion F)‖) ⊆ S := by
      intro v hv
      by_contra hvS
      apply hv
      dsimp only
      rw [ideleFiniteCoord_sAdeleUnitsToIdeleGroup_of_notMem F S p hvS, Units.val_one, norm_one]
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [ideleFiniteCoord_sAdeleUnitsToIdeleGroup_of_mem F S p v.2, coe_finitePlaceNorm_apply]

/-- The `S`-idelic norm is trivial on `sPrincipalSubgroup F S`
(the product formula for `S`-units). -/
theorem sPrincipalSubgroup_le_ker_sAdeleUnitsNorm :
    sPrincipalSubgroup F S ≤ (sAdeleUnitsNorm F S).ker := by
  intro u hu
  rw [← ker_sAdeleUnitsToUnramifiedQuotient] at hu
  have hnorm1 : (unramifiedQuotientModulation F S).norm
      (sAdeleUnitsToUnramifiedQuotient F S u) = 1 := by
    have h1 : sAdeleUnitsToUnramifiedQuotient F S u = 1 := hu
    rw [h1, map_one]
  rw [sAdeleUnitsToUnramifiedQuotient_apply, unramifiedQuotientModulation_norm_mk,
    ideleClassNormHom_apply, ideleClassNorm_mk, ideleNorm_sAdeleUnitsToIdeleGroup] at hnorm1
  exact hnorm1

/-- The `S`-idelic norm `|·|_{F,S} : J_{F,S} →ₜ* ℝ>0`. -/
def sIdeleClassNorm : SIdeleClassGroup F S →ₜ* ℝ≥0ˣ where
  toMonoidHom :=
    QuotientGroup.lift (sPrincipalSubgroup F S) (sAdeleUnitsNorm F S).toMonoidHom
      (sPrincipalSubgroup_le_ker_sAdeleUnitsNorm F S)
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk (sPrincipalSubgroup F S)).continuous_iff.mpr
      (sAdeleUnitsNorm F S).continuous

/-- Evaluating `sIdeleClassNorm F S` on `QuotientGroup.mk u` gives `sAdeleUnitsNorm F S u`. -/
@[simp]
theorem sIdeleClassNorm_mk (u : SAdeleUnits F S) :
    sIdeleClassNorm F S (QuotientGroup.mk u) = sAdeleUnitsNorm F S u := by
  rfl

/-- The embedding `J_{F,S} →ₜ* C_F / K̄_S` preserves the `ℝ>0`-modulations. -/
@[simp]
theorem unramifiedQuotientModulation_norm_sIdeleClassToUnramifiedQuotient
    (x : SIdeleClassGroup F S) :
    (unramifiedQuotientModulation F S).norm (sIdeleClassToUnramifiedQuotient F S x) =
      sIdeleClassNorm F S x := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  rw [sIdeleClassToUnramifiedQuotient_mk, unramifiedQuotientModulation_norm_mk,
    ideleClassNormHom_apply, ideleClassNorm_mk, ideleNorm_sAdeleUnitsToIdeleGroup,
    sIdeleClassNorm_mk]

/-- The `S`-idelic norm on `J_{F,S}` is descended from the idelic norm on `C_{F,S}`. -/
theorem sIdeleClassNorm_fullSIdeleClassToSIdeleClass (x : FullSIdeleClassGroup F S) :
    sIdeleClassNorm F S (fullSIdeleClassToSIdeleClass F S x) = fullSIdeleClassNorm F S x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨⟨u, k⟩, hgk⟩ := (sIdelesSplitEquiv F S).symm.surjective g
  subst hgk
  have hproj : ideleGroupToSAdeleUnits F S ((sIdelesSplitEquiv F S).symm (u, k)).1 = u := by
    rw [← sIdelesSplitEquiv_apply_fst, ContinuousMulEquiv.apply_symm_apply]
  have hk_norm : ideleNorm k.1 = 1 := by
    have hle := integralUnitsOutsideSClassSubgroup_le_ker F S
      (mem_integralUnitsOutsideSClassSubgroup_iff.mpr ⟨k.1, k.2, rfl⟩)
    rw [MonoidHom.mem_ker, ideleClassModulation_norm] at hle
    change ideleClassNormHom F (QuotientGroup.mk k.1) = 1 at hle
    rwa [ideleClassNormHom_apply, ideleClassNorm_mk] at hle
  rw [fullSIdeleClassToSIdeleClass_mk, hproj, sIdeleClassNorm_mk, fullSIdeleClassNorm_mk,
    coe_sIdelesSplitEquiv_symm_apply, map_mul, ideleNorm_sAdeleUnitsToIdeleGroup, hk_norm, mul_one]

/-- The norm-one subgroup `J_{F,S}¹ = ker(|·|_{F,S})` is compact. -/
theorem compactSpace_ker_sIdeleClassNorm : CompactSpace (sIdeleClassNorm F S).ker := by
  have hpre : ((sIdeleClassNorm F S).ker : Set (SIdeleClassGroup F S)) =
      sIdeleClassToUnramifiedQuotient F S ⁻¹'
        (((unramifiedQuotientModulation F S).norm :
          UnramifiedIdeleClassQuotient F S →* ℝ≥0ˣ).ker :
          Set (UnramifiedIdeleClassQuotient F S)) := by
    ext x
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom,
      Set.mem_preimage]
    change sIdeleClassNorm F S x = 1 ↔
      (unramifiedQuotientModulation F S).norm (sIdeleClassToUnramifiedQuotient F S x) = 1
    rw [unramifiedQuotientModulation_norm_sIdeleClassToUnramifiedQuotient]
  have hcomp_cod : IsCompact (((unramifiedQuotientModulation F S).norm :
      UnramifiedIdeleClassQuotient F S →* ℝ≥0ˣ).ker : Set (UnramifiedIdeleClassQuotient F S)) :=
    isCompact_iff_compactSpace.mpr (unramifiedQuotientModulation F S).compact_ker
  exact isCompact_iff_compactSpace.mp <| by
    rw [hpre]
    exact (isClosedEmbedding_sIdeleClassToUnramifiedQuotient F S).isCompact_preimage hcomp_cod

/-- The continuous homomorphic section of `sIdeleClassNorm F S` at an infinite place `w`. -/
def sIdeleClassNormSection (w : NumberField.InfinitePlace F) :
    ℝ≥0ˣ →ₜ* SIdeleClassGroup F S where
  toMonoidHom :=
    (QuotientGroup.mk' (sPrincipalSubgroup F S)).comp
      ((ideleGroupToSAdeleUnits F S).toMonoidHom.comp (ideleNormSection F w).toMonoidHom)
  continuous_toFun :=
    QuotientGroup.continuous_mk.comp
      ((ideleGroupToSAdeleUnits F S).continuous.comp (ideleNormSection F w).continuous)

/-- The section `sIdeleClassNormSection F S w` is right inverse to `sIdeleClassNorm F S`. -/
@[simp]
theorem sIdeleClassNorm_sIdeleClassNormSection (w : NumberField.InfinitePlace F) (t : ℝ≥0ˣ) :
    sIdeleClassNorm F S (sIdeleClassNormSection F S w t) = t := by
  classical
  change sIdeleClassNorm F S (QuotientGroup.mk (ideleGroupToSAdeleUnits F S
    (ideleNormSection F w t))) = t
  rw [sIdeleClassNorm_mk, sAdeleUnitsNorm_apply]
  have hinf : (∏ w' : InfinitePlace F, infinitePlaceNorm w'
      ((ideleGroupToSAdeleUnits F S (ideleNormSection F w t)).1 w')) = t := by
    rw [Finset.prod_eq_single w
      (fun w' _ hw' ↦ by
        rw [ideleGroupToSAdeleUnits_apply_fst, ideleNormSection_apply,
          w'.ideleInfiniteCoord_ofCompletion_of_ne hw', map_one])
      (fun h ↦ (h (Finset.mem_univ w)).elim)]
    rw [ideleGroupToSAdeleUnits_apply_fst, ideleNormSection_apply,
      w.ideleInfiniteCoord_ofCompletion_self, infinitePlaceNorm_completionNormSection]
  have hfin : (∏ v : S, finitePlaceNorm v.1
      ((ideleGroupToSAdeleUnits F S (ideleNormSection F w t)).2 v)) = 1 :=
    Finset.prod_eq_one fun v _ ↦ by
      rw [ideleGroupToSAdeleUnits_apply_snd, ideleNormSection_apply,
        v.1.ideleFiniteCoord_ofCompletion, map_one]
  rw [hinf, hfin, mul_one]

/-- The canonical `ℝ>0`-modulation on `J_{F,S} = SIdeleClassGroup F S`. -/
def sIdeleClassModulation : RealModulation (SIdeleClassGroup F S) where
  norm := sIdeleClassNorm F S
  compact_ker := compactSpace_ker_sIdeleClassNorm F S
  exists_section := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    exact ⟨sIdeleClassNormSection F S w, sIdeleClassNorm_sIdeleClassNormSection F S w⟩

/-- The norm of `sIdeleClassModulation F S` is `sIdeleClassNorm F S`. -/
@[simp]
theorem sIdeleClassModulation_norm :
    (sIdeleClassModulation F S).norm = sIdeleClassNorm F S := by
  rfl

/-- The norm-one subgroup `J_{F,S}¹` is second countable. -/
theorem secondCountableTopology_sIdeleClassNormOne :
    SecondCountableTopology (sIdeleClassModulation F S).norm.ker := by
  have : SecondCountableTopology (SIdeleClassGroup F S) :=
    secondCountableTopology_sIdeleClassGroup F S
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- The Pontryagin dual of `J_{F,S}¹` (the space of connected components of `Ω(J_{F,S})`) is
countable. -/
theorem countable_pontryaginDual_sIdeleClassNormOne :
    Countable (PontryaginDual (sIdeleClassModulation F S).norm.ker) := by
  have : CompactSpace (sIdeleClassModulation F S).norm.ker :=
    (sIdeleClassModulation F S).compact_ker
  have : T2Space (SIdeleClassGroup F S) :=
    @T25Space.t2Space _ _ (@T3Space.t25Space _ _ (t3Space_sIdeleClassGroup F S))
  have : T2Space (sIdeleClassModulation F S).norm.ker :=
    Topology.IsEmbedding.subtypeVal.t2Space
  have : SecondCountableTopology (sIdeleClassModulation F S).norm.ker :=
    secondCountableTopology_sIdeleClassNormOne F S
  exact countable_pontryaginDual

/-- Fixing any continuous homomorphic section `τ : ℝ>0 →ₜ* J_{F,S}` of the `S`-idelic norm gives
a biholomorphism `Ω(J_{F,S}) ≃ₘ^ω ℂ × PontryaginDual J_{F,S}¹`. -/
def sIdeleClassQuasiCharBiholomorphOfSection
    (τ : ℝ≥0ˣ →ₜ* SIdeleClassGroup F S)
    (hτ : Function.RightInverse τ (sIdeleClassNorm F S)) :
    let _ := (sIdeleClassModulation F S).compact_ker
    let _ := (sIdeleClassModulation F S).chartedSpace
    (QuasiCharacter (SIdeleClassGroup F S)) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      (ℂ × PontryaginDual (sIdeleClassModulation F S).norm.ker) :=
  (sIdeleClassModulation F S).biholomorphOfSection τ hτ

/-- Evaluating `sIdeleClassQuasiCharBiholomorphOfSection` gives the exponent along `τ` and
restriction to `J_{F,S}¹`. -/
theorem sIdeleClassQuasiCharBiholomorphOfSection_apply
    (τ : ℝ≥0ˣ →ₜ* SIdeleClassGroup F S) (hτ : Function.RightInverse τ (sIdeleClassNorm F S))
    (χ : QuasiCharacter (SIdeleClassGroup F S)) :
    let _ := (sIdeleClassModulation F S).compact_ker
    let _ := (sIdeleClassModulation F S).chartedSpace
    sIdeleClassQuasiCharBiholomorphOfSection F S τ hτ χ =
      ((nnrealUnitsQuasiCharEquiv (χ.comp τ)).toAdd,
        (sIdeleClassModulation F S).restrictKer χ) :=
  (sIdeleClassModulation F S).biholomorphOfSection_apply τ hτ χ

/-- Evaluating `(sIdeleClassQuasiCharBiholomorphOfSection F S τ hτ).symm` at `(s, 1)` gives the
`S`-idelic norm-power quasi-character `|·|_{F,S}^s`. -/
theorem sIdeleClassQuasiCharBiholomorphOfSection_symm_apply_one
    (τ : ℝ≥0ˣ →ₜ* SIdeleClassGroup F S) (hτ : Function.RightInverse τ (sIdeleClassNorm F S))
    (s : ℂ) :
    let _ := (sIdeleClassModulation F S).compact_ker
    let _ := (sIdeleClassModulation F S).chartedSpace
    (sIdeleClassQuasiCharBiholomorphOfSection F S τ hτ).symm (s, 1) =
      (sIdeleClassModulation F S).normPow s :=
  (sIdeleClassModulation F S).biholomorphOfSection_symm_apply_one τ hτ s

/-- The canonical norm section at an infinite place `w` identifies `Ω(J_{F,S})` biholomorphically
with `ℂ × PontryaginDual J_{F,S}¹`. -/
def sIdeleClassQuasiCharBiholomorphOfInfinitePlace (w : NumberField.InfinitePlace F) :
    let _ := (sIdeleClassModulation F S).compact_ker
    let _ := (sIdeleClassModulation F S).chartedSpace
    (QuasiCharacter (SIdeleClassGroup F S)) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      (ℂ × PontryaginDual (sIdeleClassModulation F S).norm.ker) :=
  sIdeleClassQuasiCharBiholomorphOfSection F S
    (sIdeleClassNormSection F S w) (sIdeleClassNorm_sIdeleClassNormSection F S w)

/-- Evaluating `sIdeleClassQuasiCharBiholomorphOfInfinitePlace F S w` gives the exponent along
`sIdeleClassNormSection F S w` and restriction to `J_{F,S}¹`. -/
theorem sIdeleClassQuasiCharBiholomorphOfInfinitePlace_apply (w : NumberField.InfinitePlace F)
    (χ : QuasiCharacter (SIdeleClassGroup F S)) :
    let _ := (sIdeleClassModulation F S).compact_ker
    let _ := (sIdeleClassModulation F S).chartedSpace
    sIdeleClassQuasiCharBiholomorphOfInfinitePlace F S w χ =
      ((nnrealUnitsQuasiCharEquiv (χ.comp (sIdeleClassNormSection F S w))).toAdd,
        (sIdeleClassModulation F S).restrictKer χ) :=
  sIdeleClassQuasiCharBiholomorphOfSection_apply F S
    (sIdeleClassNormSection F S w) (sIdeleClassNorm_sIdeleClassNormSection F S w) χ

/-- Evaluating `(sIdeleClassQuasiCharBiholomorphOfInfinitePlace F S w).symm` at `(s, 1)` gives
`|·|_{F,S}^s`. -/
theorem sIdeleClassQuasiCharBiholomorphOfInfinitePlace_symm_apply_one
    (w : NumberField.InfinitePlace F) (s : ℂ) :
    let _ := (sIdeleClassModulation F S).compact_ker
    let _ := (sIdeleClassModulation F S).chartedSpace
    (sIdeleClassQuasiCharBiholomorphOfInfinitePlace F S w).symm (s, 1) =
      (sIdeleClassModulation F S).normPow s :=
  sIdeleClassQuasiCharBiholomorphOfSection_symm_apply_one F S
    (sIdeleClassNormSection F S w) (sIdeleClassNorm_sIdeleClassNormSection F S w) s

/-- The canonical continuous homomorphism `F_wˣ →ₜ* J_{F,S}` at an Archimedean place `w`. -/
def sIdeleClassInfiniteEmbedding (w : NumberField.InfinitePlace F) :
    w.Completionˣ →ₜ* SIdeleClassGroup F S where
  toMonoidHom :=
    (QuotientGroup.mk' (sPrincipalSubgroup F S)).comp
      ((ideleGroupToSAdeleUnits F S).toMonoidHom.comp (IdeleGroup.ofCompletion (𝓞 F) F w))
  continuous_toFun :=
    QuotientGroup.continuous_mk.comp
      ((ideleGroupToSAdeleUnits F S).continuous.comp (IdeleGroup.continuous_ofCompletion (𝓞 F) F w))

/-- Evaluating `sIdeleClassInfiniteEmbedding F S w` gives the coset of the `w`-component idele. -/
@[simp]
theorem sIdeleClassInfiniteEmbedding_apply (w : NumberField.InfinitePlace F)
    (u : w.Completionˣ) :
    sIdeleClassInfiniteEmbedding F S w u =
      QuotientGroup.mk (ideleGroupToSAdeleUnits F S (IdeleGroup.ofCompletion (𝓞 F) F w u)) := by
  rfl

/-- The canonical continuous homomorphism `F_vˣ →ₜ* J_{F,S}` at a finite place `v ∈ S`. -/
def sIdeleClassFiniteEmbedding (v : S) :
    (v.1.adicCompletion F)ˣ →ₜ* SIdeleClassGroup F S where
  toMonoidHom :=
    (QuotientGroup.mk' (sPrincipalSubgroup F S)).comp
      ((ideleGroupToSAdeleUnits F S).toMonoidHom.comp (IdeleGroup.ofAdicCompletion (𝓞 F) F v.1))
  continuous_toFun :=
    QuotientGroup.continuous_mk.comp
      ((ideleGroupToSAdeleUnits F S).continuous.comp
        (IdeleGroup.continuous_ofAdicCompletion (𝓞 F) F v.1))

/-- Evaluating `sIdeleClassFiniteEmbedding F S v` gives the coset of the `v`-component idele. -/
@[simp]
theorem sIdeleClassFiniteEmbedding_apply (v : S) (u : (v.1.adicCompletion F)ˣ) :
    sIdeleClassFiniteEmbedding F S v u =
      QuotientGroup.mk
        (ideleGroupToSAdeleUnits F S (IdeleGroup.ofAdicCompletion (𝓞 F) F v.1 u)) := by
  rfl

/-- The local component at an infinite place `w` of a quasi-character of `J_{F,S}`. -/
def sIdeleClassInfiniteComponent (c : QuasiCharacter (SIdeleClassGroup F S))
    (w : NumberField.InfinitePlace F) : QuasiCharacter w.Completionˣ :=
  pullback (sIdeleClassInfiniteEmbedding F S w) c

/-- Evaluating `sIdeleClassInfiniteComponent F S c w` evaluates `c` on the `w`-embedding. -/
@[simp]
theorem sIdeleClassInfiniteComponent_apply (c : QuasiCharacter (SIdeleClassGroup F S))
    (w : NumberField.InfinitePlace F) (u : w.Completionˣ) :
    sIdeleClassInfiniteComponent F S c w u = c (sIdeleClassInfiniteEmbedding F S w u) := by
  rw [sIdeleClassInfiniteComponent, pullback_apply]

/-- The local component at a finite place `v ∈ S` of a quasi-character of `J_{F,S}`. -/
def sIdeleClassFiniteComponent (c : QuasiCharacter (SIdeleClassGroup F S)) (v : S) :
    QuasiCharacter (v.1.adicCompletion F)ˣ :=
  pullback (sIdeleClassFiniteEmbedding F S v) c

/-- Evaluating `sIdeleClassFiniteComponent F S c v` evaluates `c` on the `v`-embedding. -/
@[simp]
theorem sIdeleClassFiniteComponent_apply (c : QuasiCharacter (SIdeleClassGroup F S)) (v : S)
    (u : (v.1.adicCompletion F)ˣ) :
    sIdeleClassFiniteComponent F S c v u = c (sIdeleClassFiniteEmbedding F S v u) := by
  rw [sIdeleClassFiniteComponent, pullback_apply]

/-- **Tensor product decomposition of `S`-idelic quasi-characters**: every `c ∈ Ω(J_{F,S})`
evaluates on the class of `u ∈ GL_1(𝔸_{F,S})` as the finite product of its local components over
all places in `Σ_∞ ∪ S`. -/
theorem sIdeleClassQuasiChar_eq_prod_localComponents
    (c : QuasiCharacter (SIdeleClassGroup F S)) (u : SAdeleUnits F S) :
    c (QuotientGroup.mk u) =
      (∏ w : NumberField.InfinitePlace F, sIdeleClassInfiniteComponent F S c w (u.1 w)) *
        (∏ v : S, sIdeleClassFiniteComponent F S c v (u.2 v)) := by
  classical
  have hu : u =
      (∏ w : InfinitePlace F,
        ideleGroupToSAdeleUnits F S (IdeleGroup.ofCompletion (𝓞 F) F w (u.1 w))) *
      (∏ v : S,
        ideleGroupToSAdeleUnits F S (IdeleGroup.ofAdicCompletion (𝓞 F) F v.1 (u.2 v))) := by
    apply Prod.ext
    · funext w'
      rw [Prod.fst_mul, Pi.mul_apply, Prod.fst_prod, Prod.fst_prod, Finset.prod_apply,
        Finset.prod_apply]
      have h1 : (∏ w : InfinitePlace F,
          (ideleGroupToSAdeleUnits F S (IdeleGroup.ofCompletion (𝓞 F) F w (u.1 w))).1 w') =
          u.1 w' := by
        rw [Finset.prod_eq_single w'
          (fun w _ hw ↦ by
            rw [ideleGroupToSAdeleUnits_apply_fst,
              w'.ideleInfiniteCoord_ofCompletion_of_ne hw.symm])
          (fun h ↦ (h (Finset.mem_univ w')).elim)]
        rw [ideleGroupToSAdeleUnits_apply_fst, w'.ideleInfiniteCoord_ofCompletion_self]
      have h2 : (∏ v : S,
          (ideleGroupToSAdeleUnits F S (IdeleGroup.ofAdicCompletion (𝓞 F) F v.1 (u.2 v))).1 w') =
          1 :=
        Finset.prod_eq_one fun v _ ↦ by
          rw [ideleGroupToSAdeleUnits_apply_fst, w'.ideleInfiniteCoord_ofAdicCompletion]
      rw [h1, h2, mul_one]
    · funext v'
      rw [Prod.snd_mul, Pi.mul_apply, Prod.snd_prod, Prod.snd_prod, Finset.prod_apply,
        Finset.prod_apply]
      have h1 : (∏ w : InfinitePlace F,
          (ideleGroupToSAdeleUnits F S (IdeleGroup.ofCompletion (𝓞 F) F w (u.1 w))).2 v') =
          1 :=
        Finset.prod_eq_one fun w _ ↦ by
          rw [ideleGroupToSAdeleUnits_apply_snd, v'.1.ideleFiniteCoord_ofCompletion]
      have h2 : (∏ v : S,
          (ideleGroupToSAdeleUnits F S (IdeleGroup.ofAdicCompletion (𝓞 F) F v.1 (u.2 v))).2 v') =
          u.2 v' := by
        rw [Finset.prod_eq_single v'
          (fun v _ hv ↦ by
            rw [ideleGroupToSAdeleUnits_apply_snd,
              v'.1.ideleFiniteCoord_ofAdicCompletion_of_ne (Subtype.coe_injective.ne hv.symm)])
          (fun h ↦ (h (Finset.mem_univ v')).elim)]
        rw [ideleGroupToSAdeleUnits_apply_snd, v'.1.ideleFiniteCoord_ofAdicCompletion_self]
      rw [h1, h2, one_mul]
  conv_lhs => rw [hu]
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_prod, QuotientGroup.mk_prod, map_mul, map_prod,
    map_prod]
  simp only [sIdeleClassInfiniteComponent_apply, sIdeleClassInfiniteEmbedding_apply,
    sIdeleClassFiniteComponent_apply, sIdeleClassFiniteEmbedding_apply]

/-- Two quasi-characters of `J_{F,S}` with the same local components at every place in `Σ_∞ ∪ S`
are equal. -/
theorem sIdeleClassQuasiChar_ext_localComponents
    {c₁ c₂ : QuasiCharacter (SIdeleClassGroup F S)}
    (hinf : ∀ w : NumberField.InfinitePlace F,
      sIdeleClassInfiniteComponent F S c₁ w = sIdeleClassInfiniteComponent F S c₂ w)
    (hfin : ∀ v : S,
      sIdeleClassFiniteComponent F S c₁ v = sIdeleClassFiniteComponent F S c₂ v) :
    c₁ = c₂ := by
  ext x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  rw [sIdeleClassQuasiChar_eq_prod_localComponents F S c₁ u,
    sIdeleClassQuasiChar_eq_prod_localComponents F S c₂ u]
  simp only [hinf, hfin]

end SIdeleModulation

end NumberField.IdelicZeta.QuasiCharSurface
