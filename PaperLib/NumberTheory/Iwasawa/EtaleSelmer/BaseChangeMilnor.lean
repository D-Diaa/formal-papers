module

public import PaperLib.NumberTheory.Iwasawa.EtaleSelmer.KummerSelmerSequence
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CohomologySynthesis
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.TateTwistTower


import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.Tactic.Abel
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# Base-Change $S$-Ramified Galois Equivalence, Mod-$\ell^n$ $H^1$ Finiteness, and Milnor $H^2$ Limit

Building on `KummerSelmerSequence`, `TateTwistTower`, and `CohomologySynthesis`, this module
establishes the finite-extension $S$-ramified Galois base-change equivalence, levelwise finiteness
of mod-$\ell^n$ degree-one cohomology across all weights, and the non-discrete Milnor inverse-limit
comparison in degree two:

1. **Finite-extension $S$-ramified field and Galois equivalences**:
   `primesAboveFinsetOver`, `baseChangeAlgClosureEquiv`, `baseChangeMaximalFieldEquiv`,
   `unramifiedOutsideBaseChangeEquiv`, and `unramifiedOutsideBaseChangeEquiv_cyclotomicChar`
   identify `E.fixingSubgroup ≤ sRamifiedGaloisGroup F S` topologically and cyclotomically
   with `sRamifiedGaloisGroup E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S)`.
2. **All-weight mod-$\ell^n$ $H^1$ finiteness, non-discrete $H^2$ comparison, and Milnor limit**:
   `finite_h1_modPowTateTwist_unramifiedOutside` proves finiteness of
   `H1 (sRamifiedGaloisGroup F S) (ModPowTateTwist χ i n)` for all $i \in \mathbb{Z}$ and
   $n \in \mathbb{N}$, and `padicTateTwistH2Equiv` plus `h2PadicTateTwistEquivTowerLim` identify
   `H2 (sRamifiedGaloisGroup F S) (PadicTateTwist χ i)` with
   `(tateCohomologyTower χ i 2).lim`, yielding `finite_h2_padicTateTwist_of_natCard_modPow_le` and
   Bockstein mod-$\ell$ vanishing lifting
   `subsingleton_h2_padicTateTwist_of_subsingleton_modPow_one`.

## Main declarations

* `Iwasawa.EtaleSelmer.primesAboveFinsetOver`,
  `Iwasawa.EtaleSelmer.baseChangeAlgClosureEquiv`,
  `Iwasawa.EtaleSelmer.baseChangeMaximalFieldEquiv`,
  `Iwasawa.EtaleSelmer.unramifiedOutsideBaseChangeEquiv`,
  `Iwasawa.EtaleSelmer.unramifiedOutsideBaseChangeEquiv_cyclotomicChar`.
* `Iwasawa.EtaleSelmer.finite_h1_modPowTateTwist_unramifiedOutside`,
  `Iwasawa.EtaleSelmer.padicTateTwistH2Equiv`,
  `Iwasawa.EtaleSelmer.h2PadicTateTwistEquivTowerLim`,
  `Iwasawa.EtaleSelmer.finite_h2_padicTateTwist_of_natCard_modPow_le`,
  `Iwasawa.EtaleSelmer.subsingleton_h2_padicTateTwist_of_subsingleton_modPow_one`.

## Source correspondence

Companion TeX outline: `BaseChangeMilnor.tex` (`\label{sec:es_base_change_milnor}`).

## References

* J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. **36** (1976), 257–274,
  §2.
* C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*, Invent.
  Math. **55** (1979), 251–295, §II.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
  Chapter II, §7, and Chapter VIII, §3.
-/

public section

noncomputable section

open CategoryTheory Opposite
open IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ValuativeRel
open TauCeti TauCeti.ContCohomology
open PaperLib.NumberTheory.Iwasawa PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
  PaperLib.Iwasawa.TateTwistTower PaperLib.Iwasawa.CohomologySynthesis
open scoped NumberField Topology TensorProduct AdicCompletionExtension

namespace PaperLib.NumberTheory.Iwasawa.EtaleSelmer

section PadicTateLineInstances
variable {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*} [Group G] [TopologicalSpace G]
  (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
/-- Scoped additive group instance on `PadicTateLine χ r`. -/
scoped instance instAddCommGroupPadicTateLine : AddCommGroup (PadicTateLine χ r) :=
  PadicTateLine.instAddCommGroup χ r

/-- Scoped `ℤ_[ℓ]`-scalar action on `PadicTateLine χ r`. -/
scoped instance instSMulPadicIntPadicTateLine : SMul ℤ_[ℓ] (PadicTateLine χ r) :=
  PadicTateLine.instSMulPadicInt χ r

/-- Scoped `ℤ_[ℓ]`-module structure on `PadicTateLine χ r`. -/
scoped instance instModulePadicIntPadicTateLine : Module ℤ_[ℓ] (PadicTateLine χ r) :=
  PadicTateLine.instModulePadicInt χ r

/-- Scoped `ℓ`-adic topology on `PadicTateLine χ r`. -/
scoped instance instTopologicalSpacePadicTateLine : TopologicalSpace (PadicTateLine χ r) :=
  PadicTateLine.instTopologicalSpace χ r

/-- Scoped Hausdorff instance on `PadicTateLine χ r`. -/
scoped instance instT2SpacePadicTateLine : T2Space (PadicTateLine χ r) :=
  PadicTateLine.instT2Space χ r

/-- Scoped compactness instance on `PadicTateLine χ r`. -/
scoped instance instCompactSpacePadicTateLine : CompactSpace (PadicTateLine χ r) :=
  PadicTateLine.instCompactSpace χ r

/-- Scoped topological additive group instance on `PadicTateLine χ r`. -/
scoped instance instIsTopologicalAddGroupPadicTateLine :
    IsTopologicalAddGroup (PadicTateLine χ r) :=
  PadicTateLine.instIsTopologicalAddGroup χ r

/-- Scoped continuity of `ℤ_[ℓ]`-scalar multiplication on `PadicTateLine χ r`. -/
scoped instance instContinuousSMulPadicIntPadicTateLine :
    ContinuousSMul ℤ_[ℓ] (PadicTateLine χ r) :=
  PadicTateLine.instContinuousSMulPadicInt χ r

/-- Scoped twisted `G`-action on `PadicTateLine χ r`. -/
scoped instance instSMulGPadicTateLine : SMul G (PadicTateLine χ r) :=
  PadicTateLine.instSMulG χ r

/-- Scoped distributive `G`-action on `PadicTateLine χ r`. -/
scoped instance instDistribMulActionGPadicTateLine : DistribMulAction G (PadicTateLine χ r) :=
  PadicTateLine.instDistribMulActionG χ r

/-- Scoped commutativity of the `G`- and `ℤ_[ℓ]`-actions on `PadicTateLine χ r`. -/
scoped instance instSMulCommClassGPadicIntPadicTateLine :
    SMulCommClass G ℤ_[ℓ] (PadicTateLine χ r) :=
  PadicTateLine.instSMulCommClassGPadicInt χ r

/-- Scoped continuity of the twisted `G`-action on `PadicTateLine χ r`. -/
scoped instance instContinuousSMulGPadicTateLine : ContinuousSMul G (PadicTateLine χ r) :=
  PadicTateLine.instContinuousSMulG χ r
end PadicTateLineInstances
universe u

/-! ### 1. Base-Change Galois Equivalence, Mod-$\ell^n$ $H^1$ Finiteness, and Milnor $H^2$ Limit -/

section BaseChangeAndMilnorLimit

private theorem fixingSubgroup_fieldRange_normal_open_finiteIndex
    {F A E : Type*} [Field F] [Field A] [Algebra F A] [IsGalois F A]
    [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (ι : E →ₐ[F] A) :
    ι.fieldRange.fixingSubgroup.Normal ∧
      IsOpen (ι.fieldRange.fixingSubgroup : Set (A ≃ₐ[F] A)) ∧
      ι.fieldRange.fixingSubgroup.FiniteIndex := by
  let U : Subgroup (A ≃ₐ[F] A) := ι.fieldRange.fixingSubgroup
  have hInst1 : FiniteDimensional F ι.fieldRange :=
    Module.Finite.equiv ι.equivFieldRange.toLinearEquiv
  have hInst2 : IsGalois F ι.fieldRange := IsGalois.of_algEquiv ι.equivFieldRange
  have hInst3 : Normal F ι.fieldRange := IsGalois.to_normal
  have hnorm : U.Normal := (InfiniteGalois.normal_iff_isGalois ι.fieldRange).mpr inferInstance
  have hopen : IsOpen (U : Set (A ≃ₐ[F] A)) := ι.fieldRange.fixingSubgroup_isOpen
  have hInst4 : DiscreteTopology ((A ≃ₐ[F] A) ⧸ U) := QuotientGroup.discreteTopology hopen
  have hfin_quot : Finite ((A ≃ₐ[F] A) ⧸ U) := by
    have hcomp : IsCompact (Set.univ : Set ((A ≃ₐ[F] A) ⧸ U)) := by
      rw [← Set.range_eq_univ.mpr (QuotientGroup.mk_surjective (s := U))]
      exact isCompact_range QuotientGroup.continuous_mk
    exact Set.finite_univ_iff.mp hcomp.finite_of_discrete
  exact ⟨hnorm, hopen, Subgroup.finiteIndex_iff_finite_quotient.mpr hfin_quot⟩

private lemma zmod_pow_zero_eq {ℓ : ℕ} (a b : ZMod (ℓ ^ 0)) : a = b := by
  have hInst1 : NeZero (ℓ ^ 0) := ⟨by simp⟩
  exact ZMod.val_injective (ℓ ^ 0)
    ((Nat.lt_one_iff.mp (pow_zero ℓ ▸ ZMod.val_lt a)).trans
      (Nat.lt_one_iff.mp (pow_zero ℓ ▸ ZMod.val_lt b)).symm)

private lemma exists_algLift_map {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    ∃ g : AlgebraicClosure K →+* AlgebraicClosure L,
      g.comp (algebraMap K (AlgebraicClosure K)) = (algebraMap L (AlgebraicClosure L)).comp f ∧
      ∀ (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
        DFunLike.coe (F := Gal(AlgebraicClosure L/L)) σ (g x) =
          g (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
            (Field.absoluteGaloisGroup.map f σ) x) := by
  let instLocal1 : Algebra K L := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let instLocal2 : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := g.toAlgebra
  have hInst1 : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (g.commutes x).symm
  refine ⟨g.toRingHom, RingHom.ext fun c ↦ g.commutes c, fun σ x ↦ ?_⟩
  have hmap : Field.absoluteGaloisGroup.map f = Field.absoluteGaloisGroup.mapOfAlgebra K L := rfl
  rw [hmap]
  let σL : Gal(AlgebraicClosure L/L) := σ
  exact ((σL.restrictScalarsHom K).restrictNormal_commutes (AlgebraicClosure K) x).symm

private theorem local_inertia_le_fixingSubgroup_of_isUnramifiedIn
    {F : Type u} [Field F] [NumberField F]
    (K : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F K]
    {v : HeightOneSpectrum (𝓞 F)} (hur : Algebra.IsUnramifiedIn (𝓞 K) v.asIdeal) :
    ∀ σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion F),
      (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ :
        Gal(AlgebraicClosure F/F)) ∈ K.fixingSubgroup := by
  let instLocal1 : NumberField K := NumberField.of_module_finite F K
  let Kv := v.adicCompletion F
  obtain ⟨gRing, hg_comm, hg_gal⟩ := exists_algLift_map (algebraMap F Kv)
  let algLift : AlgebraicClosure F →ₐ[F] AlgebraicClosure Kv :=
    { gRing with
      commutes' := fun c ↦
        (RingHom.congr_fun hg_comm c).trans
          (IsScalarTower.algebraMap_apply F Kv (AlgebraicClosure Kv) c).symm }
  intro σ hσ ⟨x, hxK⟩
  let φ : K →ₐ[F] AlgebraicClosure Kv := algLift.comp K.val
  obtain ⟨w, hw_lies, ψ, hψ_eq⟩ := TauCeti.exists_algHom_adicCompletion_eq K v φ
  let instLocal2 : w.asIdeal.LiesOver v.asIdeal := hw_lies
  let Kw := w.adicCompletion K
  let Lloc : IntermediateField Kv (AlgebraicClosure Kv) := ψ.fieldRange
  have hInst1 : Module.Finite Kv Lloc := Module.Finite.equiv ψ.equivFieldRange.toLinearEquiv
  let instLocal3 : NormedField Lloc :=
    TauCeti.finiteIntermediateFieldNormedField Kv (AlgebraicClosure Kv) Lloc
  let instLocal4 : ValuativeRel Lloc :=
    TauCeti.finiteIntermediateFieldValuativeRel Kv (AlgebraicClosure Kv) Lloc
  let instLocal5 : TopologicalSpace Lloc :=
    TauCeti.finiteIntermediateFieldTopology Kv (AlgebraicClosure Kv) Lloc
  have hInst2 : IsNonarchimedeanLocalField Lloc :=
    TauCeti.finiteIntermediateField_isNonarchimedeanLocalField Kv (AlgebraicClosure Kv) Lloc
  have hInst3 : ValuativeExtension Kv Lloc :=
    TauCeti.finiteIntermediateField_valuativeExtension Kv (AlgebraicClosure Kv) Lloc
  have hInst4 : CharZero Kv :=
    ⟨fun a b h ↦ Nat.cast_injective (R := F) ((algebraMap F Kv).injective <| by
      rw [map_natCast, map_natCast]
      exact h)⟩
  have hInst5 : Algebra.IsSeparable Kv Lloc := inferInstance
  have hInst6 : Module.Finite (𝓞 F) (𝓞 K) := IsIntegralClosure.finite (𝓞 F) F K (𝓞 K)
  have hram : w.asIdeal.ramificationIdx (𝓞 F) = 1 := hur.ramificationIdx_eq_one hw_lies
  have hur_Kw : IsUnramified Kv Kw := by
    rw [TauCeti.isUnramified_iff_ramificationIndex_eq_one, ramificationIndex_adicCompletion v w]
    exact hram
  let eqvL : Kw ≃ₐ[Kv] Lloc := ψ.equivFieldRange
  have hur_Lloc : IsUnramified Kv Lloc := by
    rw [TauCeti.isUnramified_iff_inertiaDegree_eq_finrank,
      ← TauCeti.inertiaDegree_eq_of_algEquiv Kv Kw Lloc eqvL,
      ← eqvL.toLinearEquiv.finrank_eq,
      ← TauCeti.isUnramified_iff_inertiaDegree_eq_finrank]
    exact hur_Kw
  have hσL : σ ∈ Lloc.fixingSubgroup :=
    (TauCeti.inertiaSubgroup_le_fixingSubgroup_iff Lloc).mpr hur_Lloc hσ
  let σK : Gal(AlgebraicClosure Kv/Kv) := σ
  have hψx : ψ (algebraMap K Kw ⟨x, hxK⟩) = algLift x := (hψ_eq ⟨x, hxK⟩).symm
  have hfix_ψ : σK (ψ (algebraMap K Kw ⟨x, hxK⟩)) = ψ (algebraMap K Kw ⟨x, hxK⟩) :=
    hσL ⟨ψ (algebraMap K Kw ⟨x, hxK⟩), ⟨algebraMap K Kw ⟨x, hxK⟩, rfl⟩⟩
  rw [hψx] at hfix_ψ
  exact algLift.injective ((hg_gal σ x).symm.trans hfix_ψ)

private theorem isUnramifiedOutside_of_le_maximalField
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    {E : Type u} [Field E] [NumberField E] [Algebra F E]
    (ι : E →ₐ[F] maximalUnramifiedField F S)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) :
    Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal := by
  have hInst1 : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hInst2 : FiniteDimensional F E := FiniteDimensional.right ℚ F E
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := F) (M := E)
  have hmem_all : ∀ b : s,
      ((ι b.1 : maximalUnramifiedField F S) : AlgebraicClosure F) ∈
        maximalUnramifiedField F S := fun b ↦ (ι b.1).2
  have hex : ∀ b : s, ∃ K : IntermediateField F (AlgebraicClosure F),
      FiniteDimensional F K ∧ IsGalois F K ∧
      (∀ w ∉ S, Algebra.IsUnramifiedIn (𝓞 K) w.asIdeal) ∧
      ((ι b.1 : maximalUnramifiedField F S) : AlgebraicClosure F) ∈ K :=
    fun b ↦ exists_finiteGalois_unramified_of_mem_maximalField (hmem_all b)
  choose Kf hKf_fin hKf_gal hKf_ur hKf_mem using hex
  classical
  have hsup : ∀ T : Finset s, ∃ K : IntermediateField F (AlgebraicClosure F),
      FiniteDimensional F K ∧ IsGalois F K ∧
      (∀ w ∉ S, Algebra.IsUnramifiedIn (𝓞 K) w.asIdeal) ∧
      ∀ b ∈ T, ((ι b.1 : maximalUnramifiedField F S) : AlgebraicClosure F) ∈ K := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      let B : IntermediateField F (AlgebraicClosure F) := ⊥
      let eB : F ≃ₐ[F] B := (IntermediateField.botEquiv F (AlgebraicClosure F)).symm
      have hInst3 : FiniteDimensional F B := Module.Finite.equiv eB.toLinearEquiv
      have hInst4 : IsGalois F B := IsGalois.of_algEquiv eB
      let instLocal1 : NumberField B := NumberField.of_module_finite F B
      refine ⟨B, inferInstance, inferInstance, fun w _ ↦ ?_, fun _ hb ↦ absurd hb (by simp)⟩
      have hInst5 : Module.Finite (𝓞 F) (𝓞 B) := IsIntegralClosure.finite (𝓞 F) F B (𝓞 B)
      have hInst6 : Algebra.IsIntegral (𝓞 F) (𝓞 B) := Algebra.IsIntegral.tower_top ℤ
      rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
      intro P _ _
      let eOB : 𝓞 F ≃ₐ[𝓞 F] 𝓞 B := RingOfIntegers.mapAlgEquiv eB
      have hfin1 : Module.finrank (𝓞 F) (𝓞 B) = 1 := by
        rw [← eOB.toLinearEquiv.finrank_eq]
        exact Module.finrank_self (𝓞 F)
      have hle : P.ramificationIdx (𝓞 F) ≤ 1 :=
        hfin1 ▸ TauCeti.RamificationInertia.ramificationIdx_le_finrank (𝓞 F) P
      exact Nat.le_antisymm hle (P.ramificationIdx_pos (𝓞 F))
    | insert b₀ T' _ ih =>
      obtain ⟨K', hK'_fin, hK'_gal, hK'_ur, hK'_mem⟩ := ih
      let instLocal2 := hK'_fin
      let instLocal3 := hK'_gal
      let instLocal4 := hKf_fin b₀
      let instLocal5 := hKf_gal b₀
      obtain ⟨hfinM, hgalM, hurM, _⟩ := sup_le_unramifiedOutsideMaximalField (hKf_ur b₀) hK'_ur
      refine ⟨Kf b₀ ⊔ K', hfinM, hgalM, hurM, fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (le_sup_left : Kf b ≤ Kf b ⊔ K') (hKf_mem b)
      · exact (le_sup_right : K' ≤ Kf b₀ ⊔ K') (hK'_mem b hb')
  obtain ⟨K, hK_fin, _, hK_ur, hK_mem⟩ := hsup Finset.univ
  let instLocal6 := hK_fin
  let instLocal7 : NumberField K := NumberField.of_module_finite F K
  let embAlg : E →ₐ[F] AlgebraicClosure F := (maximalUnramifiedField F S).val.comp ι
  have hE_le_K : ∀ x : E, embAlg x ∈ K := by
    intro x
    have hx_span : x ∈ Submodule.span F (s : Set E) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun y hy ↦ hK_mem ⟨y, hy⟩ (Finset.mem_univ _))
      (show embAlg 0 ∈ K from (map_zero embAlg).symm ▸ zero_mem K)
      (fun a b _ _ ha hb ↦ show embAlg (a + b) ∈ K from (map_add embAlg a b).symm ▸ add_mem ha hb)
      (fun c y _ ha ↦ by
        change embAlg (c • y) ∈ K
        rw [Algebra.smul_def, map_mul, embAlg.commutes c]
        exact mul_mem (K.algebraMap_mem c) ha) hx_span
  let embEK : E →ₐ[F] K :=
    { toFun := fun x ↦ ⟨embAlg x, hE_le_K x⟩
      map_one' := Subtype.ext (map_one embAlg)
      map_mul' := fun x y ↦ Subtype.ext (map_mul embAlg x y)
      map_zero' := Subtype.ext (map_zero embAlg)
      map_add' := fun x y ↦ Subtype.ext (map_add embAlg x y)
      commutes' := fun c ↦ Subtype.ext (embAlg.commutes c) }
  let instLocal8 : Algebra E K := embEK.toRingHom.toAlgebra
  have hInst7 : IsScalarTower F E K :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (embEK.commutes c).symm
  have hInst8 : IsScalarTower (𝓞 E) (𝓞 K) K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hInst9 : IsScalarTower (𝓞 E) E K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hInst10 : Module.Finite (𝓞 F) (𝓞 E) := IsIntegralClosure.finite (𝓞 F) F E (𝓞 E)
  have hInst11 : Module.Finite (𝓞 E) (𝓞 K) := IsIntegralClosure.finite (𝓞 E) E K (𝓞 K)
  have hInst12 : FaithfulSMul (𝓞 E) (𝓞 K) := FaithfulSMul.of_field_isFractionRing (𝓞 E) (𝓞 K) E K
  have hInst13 : Algebra.IsIntegral (𝓞 F) (𝓞 E) := Algebra.IsIntegral.tower_top ℤ
  have hInst14 : Algebra.IsIntegral (𝓞 E) (𝓞 K) := Algebra.IsIntegral.tower_top ℤ
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro Q hQp hQl
  have hInst15 : Q.IsPrime := hQp
  have hInst16 : Q.LiesOver v.asIdeal := hQl
  have hQ_ne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
  let wE : HeightOneSpectrum (𝓞 E) := ⟨Q, hQp, hQ_ne⟩
  obtain ⟨wK, hwK_under⟩ := HeightOneSpectrum.under_surjective (𝓞 E) (B := 𝓞 K) wE
  have hInst17 : wK.asIdeal.LiesOver Q := HeightOneSpectrum.under_eq_iff_liesOver.mp hwK_under
  have hwK_v : wK.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans wK.asIdeal Q v.asIdeal
  have hInst18 : wK.asIdeal.LiesOver v.asIdeal := hwK_v
  have hramK : wK.asIdeal.ramificationIdx (𝓞 F) = 1 :=
    (hK_ur v hv).ramificationIdx_eq_one hwK_v
  have htower := Ideal.ramificationIdx_tower (R := 𝓞 F) Q wK.asIdeal
  exact (mul_eq_one.mp (htower.symm.trans hramK)).1

private theorem isUnramifiedIn_normalClosure_of_isUnramifiedIn
    {F : Type u} [Field F] [NumberField F]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L]
    {v : HeightOneSpectrum (𝓞 F)} (hur : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    FiniteDimensional F (normalClosure F L (AlgebraicClosure F)) ∧
      IsGalois F (normalClosure F L (AlgebraicClosure F)) ∧
      Algebra.IsUnramifiedIn (𝓞 (normalClosure F L (AlgebraicClosure F))) v.asIdeal := by
  let N := normalClosure F L (AlgebraicClosure F)
  have hnormN : Normal F N := normalClosure.normal F L (AlgebraicClosure F)
  have hfinN : FiniteDimensional F N := normalClosure.is_finiteDimensional F L (AlgebraicClosure F)
  let instLocal1 := hfinN
  have hgalN : IsGalois F N :=
    { to_isSeparable := Algebra.IsSeparable.of_integral F _
      to_normal := hnormN }
  let instLocal2 := hgalN
  let instLocal3 : NumberField L := NumberField.of_module_finite F L
  refine ⟨hfinN, hgalN, ?_⟩
  rw [isUnramifiedIn_iff_local_inertia_le_fixingSubgroup]
  intro σ hσ ⟨y, hy⟩
  have hnc_eq : normalClosure F L (AlgebraicClosure F) =
      ⨆ f : L →ₐ[F] AlgebraicClosure F, f.fieldRange :=
    normalClosure_def F L (AlgebraicClosure F)
  rw [hnc_eq] at hy
  let σF : Gal(AlgebraicClosure F/F) :=
    Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ
  have hle : (⨆ f : L →ₐ[F] AlgebraicClosure F, f.fieldRange) ≤
      IntermediateField.fixedField (Subgroup.zpowers σF) := by
    refine iSup_le fun f ↦ ?_
    let eqvF : L ≃ₐ[F] f.fieldRange := f.equivFieldRange
    have hInst1 : FiniteDimensional F f.fieldRange := Module.Finite.equiv eqvF.toLinearEquiv
    let instLocal4 : NumberField f.fieldRange := NumberField.of_module_finite F f.fieldRange
    let eOF : 𝓞 L ≃ₐ[𝓞 F] 𝓞 f.fieldRange := RingOfIntegers.mapAlgEquiv eqvF
    have hurF : Algebra.IsUnramifiedIn (𝓞 f.fieldRange) v.asIdeal := by
      intro Q hQp hQl
      have hInst2 : Q.IsPrime := hQp
      have hInst3 : Q.LiesOver v.asIdeal := hQl
      let P : Ideal (𝓞 L) := Q.comap eOF.toRingHom
      have hInst4 : P.IsPrime := Ideal.IsPrime.comap eOF.toRingHom
      have hPl : P.LiesOver v.asIdeal :=
        ⟨by
          rw [hQl.over, Ideal.under_def, Ideal.under_def, Ideal.comap_comap]
          exact congrArg (Ideal.comap · Q) (RingHom.ext fun x ↦ (eOF.commutes x).symm)⟩
      exact (eOF.isUnramifiedAt_iff_of_eq_comap rfl).mp (hur P inferInstance hPl)
    intro a ha ⟨m, hm⟩
    change m a = a
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hm
    have hfix1 : σF a = a :=
      local_inertia_le_fixingSubgroup_of_isUnramifiedIn f.fieldRange hurF σ hσ ⟨a, ha⟩
    have hnat : ∀ k : ℕ, (σF ^ k) a = a := fun k ↦ by
      induction k with
      | zero => rfl
      | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hfix1]
    rcases Int.eq_nat_or_neg j with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast]
      exact hnat k
    · rw [zpow_neg, zpow_natCast]
      exact (σF ^ k).injective
        (by rw [show (σF ^ k)⁻¹ = (σF ^ k).symm from rfl, AlgEquiv.apply_symm_apply, hnat k])
  exact hle hy ⟨σF, Subgroup.mem_zpowers σF⟩

/-- Canonical finite `Finset` of height-one primes of `𝓞 E` lying above a `Finset` `S` of
height-one primes of `𝓞 F` for a finite number-field extension `E / F`. -/
@[expose]
def primesAboveFinsetOver {F : Type u} [Field F] [NumberField F]
    (E : Type u) [Field E] [NumberField E] [Algebra F E]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Finset (HeightOneSpectrum (𝓞 E)) := by
  have : Algebra.IsIntegral (𝓞 F) (𝓞 E) := Algebra.IsIntegral.tower_top ℤ
  have : IsScalarTower (𝓞 F) (𝓞 E) E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (𝓞 F) F E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FaithfulSMul (𝓞 F) (𝓞 E) := FaithfulSMul.of_field_isFractionRing (𝓞 F) (𝓞 E) F E
  exact (HeightOneSpectrum.primesAbove_finite (𝓞 F) (𝓞 E) S.finite_toSet).toFinset

/-- Coercing `primesAboveFinsetOver E S` to `Set` recovers
`HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S`. -/
@[scoped simp]
theorem coe_primesAboveFinsetOver {F : Type u} [Field F] [NumberField F]
    (E : Type u) [Field E] [NumberField E] [Algebra F E] [Algebra.IsIntegral (𝓞 F) (𝓞 E)]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ((primesAboveFinsetOver E S : Finset (HeightOneSpectrum (𝓞 E))) :
      Set (HeightOneSpectrum (𝓞 E))) =
    HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) (S : Set (HeightOneSpectrum (𝓞 F))) :=
  Set.Finite.coe_toFinset _

/-- For `S = primesAboveSet F ℓ`, `HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S` equals
`primesAboveSet E ℓ`. -/
theorem primesAbove_primesAboveSet {F : Type u} [Field F]
    (E : Type u) [Field E] [Algebra F E] [Algebra.IsIntegral (𝓞 F) (𝓞 E)]
    (ℓ : ℕ) :
    HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) (primesAboveSet F ℓ) = primesAboveSet E ℓ := by
  ext w
  rw [HeightOneSpectrum.mem_primesAbove_iff, mem_primesAboveSet_iff, mem_primesAboveSet_iff,
    HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_natCast]

/-- Chosen ring isomorphism `AlgebraicClosure E ≃+* AlgebraicClosure F` extending an `F`-embedding
`ι : E →ₐ[F] maximalUnramifiedField F S`. -/
@[expose]
def baseChangeAlgClosureEquiv {F : Type u} [Field F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {E : Type u} [Field E] [Algebra F E]
    (ι : E →ₐ[F] maximalUnramifiedField F S) :
    AlgebraicClosure E ≃+* AlgebraicClosure F := by
  let emb : E →ₐ[F] AlgebraicClosure F := (maximalUnramifiedField F S).val.comp ι
  let instLocal1 : Algebra E (AlgebraicClosure F) := emb.toRingHom.toAlgebra
  have : IsScalarTower F E (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (emb.commutes x).symm
  have : Algebra.IsAlgebraic E (AlgebraicClosure F) :=
    Algebra.IsAlgebraic.tower_top (K := F) (L := E) (A := AlgebraicClosure F)
  have : IsAlgClosure E (AlgebraicClosure F) :=
    { isAlgClosed := inferInstance, isAlgebraic := inferInstance }
  exact (IsAlgClosure.equiv E (AlgebraicClosure E) (AlgebraicClosure F)).toRingEquiv

/-- `baseChangeAlgClosureEquiv ι` restricts on `E` to `ι`. -/
@[scoped simp]
theorem baseChangeAlgClosureEquiv_algebraMap {F : Type u} [Field F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {E : Type u} [Field E] [Algebra F E]
    (ι : E →ₐ[F] maximalUnramifiedField F S) (e : E) :
    baseChangeAlgClosureEquiv ι (algebraMap E (AlgebraicClosure E) e) =
      ((ι e : maximalUnramifiedField F S) : AlgebraicClosure F) := by
  let emb : E →ₐ[F] AlgebraicClosure F := (maximalUnramifiedField F S).val.comp ι
  let instLocal1 : Algebra E (AlgebraicClosure F) := emb.toRingHom.toAlgebra
  have hInst1 : IsScalarTower F E (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (emb.commutes x).symm
  have hInst2 : Algebra.IsAlgebraic E (AlgebraicClosure F) :=
    Algebra.IsAlgebraic.tower_top (K := F) (L := E) (A := AlgebraicClosure F)
  have hInst3 : IsAlgClosure E (AlgebraicClosure F) :=
    { isAlgClosed := inferInstance, isAlgebraic := inferInstance }
  exact (IsAlgClosure.equiv E (AlgebraicClosure E) (AlgebraicClosure F)).commutes e

/-- Inverse `baseChangeAlgClosureEquiv ι` maps `maximalUnramifiedField F S` into `E_{S_E}`. -/
theorem baseChange_symm_mem_maximalField {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {E : Type u} [Field E] [NumberField E] [Algebra F E] [Algebra.IsIntegral (𝓞 F) (𝓞 E)]
    (ι : E →ₐ[F] maximalUnramifiedField F S)
    {x : AlgebraicClosure F} (hx : x ∈ maximalUnramifiedField F S) :
    (baseChangeAlgClosureEquiv ι).symm x ∈
      maximalUnramifiedField E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S) := by
  have hInst1 : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hInst2 : FiniteDimensional F E := FiniteDimensional.right ℚ F E
  let M_F := maximalUnramifiedField F S
  have hInst3 : IsScalarTower (𝓞 F) (𝓞 E) E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hInst4 : IsScalarTower (𝓞 F) F E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let S_E := HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S
  let M_E := maximalUnramifiedField E S_E
  let embEAlg : E →ₐ[F] AlgebraicClosure F := M_F.val.comp ι
  let eAlg : AlgebraicClosure E ≃+* AlgebraicClosure F := baseChangeAlgClosureEquiv ι
  obtain ⟨K, hK_fin, hK_gal, hK_ur, hxK⟩ := exists_finiteGalois_unramified_of_mem_maximalField hx
  let instLocal1 := hK_fin
  let instLocal2 := hK_gal
  let Ealg : IntermediateField F (AlgebraicClosure F) := embEAlg.fieldRange
  let eqvEalg : E ≃ₐ[F] Ealg := embEAlg.equivFieldRange
  have hInst5 : FiniteDimensional F Ealg := Module.Finite.equiv eqvEalg.toLinearEquiv
  let instLocal3 : NumberField Ealg := NumberField.of_module_finite F Ealg
  have hurEalg : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 Ealg) v.asIdeal := by
    intro v hv
    have hurE := isUnramifiedOutside_of_le_maximalField ι hv
    let eOE : 𝓞 E ≃ₐ[𝓞 F] 𝓞 Ealg := RingOfIntegers.mapAlgEquiv eqvEalg
    intro Q hQp hQl
    have hInst6 : Q.IsPrime := hQp
    have hInst7 : Q.LiesOver v.asIdeal := hQl
    let P : Ideal (𝓞 E) := Q.comap eOE.toRingHom
    have hInst8 : P.IsPrime := Ideal.IsPrime.comap eOE.toRingHom
    have hPl : P.LiesOver v.asIdeal :=
      ⟨by
        rw [hQl.over, Ideal.under_def, Ideal.under_def, Ideal.comap_comap]
        exact congrArg (Ideal.comap · Q) (RingHom.ext fun y ↦ (eOE.commutes y).symm)⟩
    exact (eOE.isUnramifiedAt_iff_of_eq_comap rfl).mp (hurE P inferInstance hPl)
  have hnc_fin : FiniteDimensional F (normalClosure F Ealg (AlgebraicClosure F)) :=
    normalClosure.is_finiteDimensional F Ealg (AlgebraicClosure F)
  have hnc_gal : IsGalois F (normalClosure F Ealg (AlgebraicClosure F)) :=
    { to_isSeparable := Algebra.IsSeparable.of_integral F _,
      to_normal := normalClosure.normal F Ealg (AlgebraicClosure F) }
  let instLocal4 := hnc_fin
  let instLocal5 := hnc_gal
  have hur_nc : ∀ v ∉ S,
      Algebra.IsUnramifiedIn (𝓞 ↥(normalClosure F Ealg (AlgebraicClosure F))) v.asIdeal :=
    fun v hv ↦ (isUnramifiedIn_normalClosure_of_isUnramifiedIn Ealg (hurEalg v hv)).2.2
  obtain ⟨hfinL, hgalL, hurL, _⟩ := sup_le_unramifiedOutsideMaximalField hK_ur hur_nc
  let L : IntermediateField F (AlgebraicClosure F) :=
    K ⊔ normalClosure F Ealg (AlgebraicClosure F)
  let instLocal6 := hfinL
  let instLocal7 := hgalL
  let instLocal8 : NumberField L := NumberField.of_module_finite F L
  have hE_le_L : ∀ e : E, embEAlg e ∈ L := fun e ↦
    (le_sup_right : normalClosure F Ealg _ ≤ L) (le_normalClosure Ealg ⟨e, rfl⟩)
  let LE : IntermediateField E (AlgebraicClosure E) :=
    { carrier := eAlg ⁻¹' (L : Set (AlgebraicClosure F)),
      add_mem' := fun {a b} ha hb ↦ show eAlg (a + b) ∈ L from
        (map_add eAlg a b).symm ▸ add_mem ha hb,
      zero_mem' := show eAlg 0 ∈ L from (map_zero eAlg).symm ▸ zero_mem L,
      mul_mem' := fun {a b} ha hb ↦ show eAlg (a * b) ∈ L from
        (map_mul eAlg a b).symm ▸ mul_mem ha hb,
      one_mem' := show eAlg 1 ∈ L from (map_one eAlg).symm ▸ one_mem L,
      inv_mem' := fun {a} ha ↦ show eAlg a⁻¹ ∈ L from (map_inv₀ eAlg a).symm ▸ inv_mem ha,
      algebraMap_mem' := fun e ↦ show eAlg (algebraMap E _ e) ∈ L from
        (baseChangeAlgClosureEquiv_algebraMap ι e).symm ▸ hE_le_L e }
  let embEL : E →ₐ[F] L :=
    { toFun := fun e ↦ ⟨embEAlg e, hE_le_L e⟩,
      map_one' := Subtype.ext (map_one embEAlg),
      map_mul' := fun x y ↦ Subtype.ext (map_mul embEAlg x y),
      map_zero' := Subtype.ext (map_zero embEAlg),
      map_add' := fun x y ↦ Subtype.ext (map_add embEAlg x y),
      commutes' := fun c ↦ Subtype.ext (embEAlg.commutes c) }
  let instLocal9 : Algebra E L := embEL.toRingHom.toAlgebra
  have hInst9 : IsScalarTower F E L :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (embEL.commutes c).symm
  have hInst10 : IsScalarTower (𝓞 E) E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hInst11 : IsScalarTower (𝓞 E) (𝓞 L) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hInst12 : FiniteDimensional E L := FiniteDimensional.right F E L
  have hInst13 : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  let eqvLE : LE ≃ₐ[E] L :=
    { toFun := fun z ↦ ⟨eAlg z.1, z.2⟩,
      invFun := fun y ↦ ⟨eAlg.symm y.1,
        show eAlg (eAlg.symm y.1) ∈ L from (eAlg.apply_symm_apply y.1).symm ▸ y.2⟩,
      left_inv := fun z ↦ Subtype.ext (eAlg.symm_apply_apply z.1),
      right_inv := fun y ↦ Subtype.ext (eAlg.apply_symm_apply y.1),
      map_mul' := fun z₁ z₂ ↦ Subtype.ext (map_mul eAlg z₁.1 z₂.1),
      map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add eAlg z₁.1 z₂.1),
      commutes' := fun e ↦ Subtype.ext (baseChangeAlgClosureEquiv_algebraMap ι e) }
  have hInst14 : FiniteDimensional E LE := Module.Finite.equiv eqvLE.symm.toLinearEquiv
  have hInst15 : IsGalois E LE := IsGalois.of_algEquiv eqvLE.symm
  let instLocal10 : NumberField LE := NumberField.of_module_finite E LE
  let eOLE : 𝓞 LE ≃ₐ[𝓞 E] 𝓞 L := RingOfIntegers.mapAlgEquiv eqvLE
  have hurLE :
      ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S_E → Algebra.IsUnramifiedIn (𝓞 LE) w.asIdeal := by
    intro w hw
    have hv : w.under (𝓞 F) ∉ S :=
      mt (HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 E) S w).mpr hw
    have hInst16 : Module.Finite (𝓞 E) (𝓞 L) := IsIntegralClosure.finite (𝓞 E) E L (𝓞 L)
    have hInst17 : Algebra.IsIntegral (𝓞 E) (𝓞 L) := Algebra.IsIntegral.tower_top ℤ
    have hurL_E : Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal := by
      rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
      intro R hRp hRl
      have hInst18 : R.IsPrime := hRp
      have hInst19 : R.LiesOver w.asIdeal := hRl
      have hRl_F : R.LiesOver (w.under (𝓞 F)).asIdeal :=
        Ideal.LiesOver.trans R w.asIdeal (w.under (𝓞 F)).asIdeal
      have hInst20 : R.LiesOver (w.under (𝓞 F)).asIdeal := hRl_F
      have hramF : R.ramificationIdx (𝓞 F) = 1 := (hurL _ hv).ramificationIdx_eq_one hRl_F
      have htow := Ideal.ramificationIdx_tower (R := 𝓞 F) w.asIdeal R
      exact (mul_eq_one.mp (htow.symm.trans hramF)).2
    intro Q hQp hQl
    have hInst21 : Q.IsPrime := hQp
    have hInst22 : Q.LiesOver w.asIdeal := hQl
    let R : Ideal (𝓞 L) := Q.comap eOLE.symm.toRingHom
    have hInst23 : R.IsPrime := Ideal.IsPrime.comap eOLE.symm.toRingHom
    have hRl : R.LiesOver w.asIdeal :=
      ⟨by
        rw [hQl.over, Ideal.under_def, Ideal.under_def, Ideal.comap_comap]
        exact congrArg (Ideal.comap · Q) (RingHom.ext fun y ↦ (eOLE.symm.commutes y).symm)⟩
    exact (eOLE.isUnramifiedAt_iff_of_eq_comap
      (by
        ext z
        change z ∈ Q ↔ eOLE z ∈ Q.comap eOLE.symm.toRingHom
        simp [Ideal.mem_comap])).mpr (hurL_E R inferInstance hRl)
  have hLE_le : LE ≤ maximalUnramifiedField E S_E := by
    rw [unramifiedOutsideMaximalField_eq_sSup]
    exact le_sSup ⟨inferInstance, inferInstance, hurLE⟩
  exact hLE_le (show eAlg (eAlg.symm x) ∈ L from
    (eAlg.apply_symm_apply x).symm ▸ (le_sup_left : K ≤ L) hxK)

/-- `baseChangeAlgClosureEquiv ι` maps `E_{S_E}` into `maximalUnramifiedField F S`. -/
theorem baseChange_mem_maximalField {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {E : Type u} [Field E] [NumberField E] [Algebra F E] [Algebra.IsIntegral (𝓞 F) (𝓞 E)]
    (ι : E →ₐ[F] maximalUnramifiedField F S)
    {z : AlgebraicClosure E}
    (hz : z ∈ maximalUnramifiedField E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S)) :
    baseChangeAlgClosureEquiv ι z ∈ maximalUnramifiedField F S := by
  have hInst1 : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hInst2 : FiniteDimensional F E := FiniteDimensional.right ℚ F E
  let M_F := maximalUnramifiedField F S
  let S_E := HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S
  let embEAlg : E →ₐ[F] AlgebraicClosure F := M_F.val.comp ι
  let eAlg : AlgebraicClosure E ≃+* AlgebraicClosure F := baseChangeAlgClosureEquiv ι
  obtain ⟨L, hL_fin, hL_gal, hL_ur, hzL⟩ := exists_finiteGalois_unramified_of_mem_maximalField hz
  let instLocal1 := hL_fin
  let instLocal2 := hL_gal
  let instLocal3 : NumberField L := NumberField.of_module_finite E L
  let LF : IntermediateField F (AlgebraicClosure F) :=
    { carrier := eAlg '' (L : Set (AlgebraicClosure E)),
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, add_mem ha hb, map_add eAlg a b⟩,
      zero_mem' := ⟨0, zero_mem L, map_zero eAlg⟩,
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_mem ha hb, map_mul eAlg a b⟩,
      one_mem' := ⟨1, one_mem L, map_one eAlg⟩,
      inv_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, inv_mem ha, map_inv₀ eAlg a⟩,
      algebraMap_mem' := fun c ↦
        ⟨algebraMap E _ (algebraMap F E c), L.algebraMap_mem _,
          (baseChangeAlgClosureEquiv_algebraMap ι (algebraMap F E c)).trans
            (congrArg Subtype.val (ι.commutes c))⟩ }
  let embELF : E →ₐ[F] LF :=
    { toFun := fun e ↦ ⟨embEAlg e,
        ⟨algebraMap E (AlgebraicClosure E) e, L.algebraMap_mem e,
          baseChangeAlgClosureEquiv_algebraMap ι e⟩⟩,
      map_one' := Subtype.ext (map_one embEAlg),
      map_mul' := fun x y ↦ Subtype.ext (map_mul embEAlg x y),
      map_zero' := Subtype.ext (map_zero embEAlg),
      map_add' := fun x y ↦ Subtype.ext (map_add embEAlg x y),
      commutes' := fun c ↦ Subtype.ext (embEAlg.commutes c) }
  let instLocal4 : Algebra E LF := embELF.toRingHom.toAlgebra
  have hInst3 : IsScalarTower F E LF :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (embELF.commutes c).symm
  have hInst4 : IsScalarTower (𝓞 F) F LF := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hInst5 : IsScalarTower (𝓞 E) E LF := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hInst6 : IsScalarTower (𝓞 E) (𝓞 LF) LF := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eqvLF : L ≃ₐ[E] LF :=
    { toFun := fun a ↦ ⟨eAlg a.1, ⟨a.1, a.2, rfl⟩⟩,
      invFun := fun b ↦ ⟨eAlg.symm b.1, by
        obtain ⟨a, ha, hab⟩ := b.2
        exact (hab ▸ eAlg.symm_apply_apply a).symm ▸ ha⟩,
      left_inv := fun a ↦ Subtype.ext (eAlg.symm_apply_apply a.1),
      right_inv := fun b ↦ Subtype.ext (eAlg.apply_symm_apply b.1),
      map_mul' := fun a₁ a₂ ↦ Subtype.ext (map_mul eAlg a₁.1 a₂.1),
      map_add' := fun a₁ a₂ ↦ Subtype.ext (map_add eAlg a₁.1 a₂.1),
      commutes' := fun e ↦ Subtype.ext (baseChangeAlgClosureEquiv_algebraMap ι e) }
  have hInst7 : FiniteDimensional E LF := Module.Finite.equiv eqvLF.toLinearEquiv
  have hInst8 : FiniteDimensional F LF := Module.Finite.trans E LF
  let instLocal5 : NumberField LF := NumberField.of_module_finite F LF
  let eOLF : 𝓞 L ≃ₐ[𝓞 E] 𝓞 LF := RingOfIntegers.mapAlgEquiv eqvLF
  have hurLF_F :
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 LF) v.asIdeal := by
    intro v hv
    have hurE_v := isUnramifiedOutside_of_le_maximalField ι hv
    have hInst9 : Module.Finite (𝓞 F) (𝓞 LF) := IsIntegralClosure.finite (𝓞 F) F LF (𝓞 LF)
    have hInst10 : Algebra.IsIntegral (𝓞 F) (𝓞 LF) := Algebra.IsIntegral.tower_top ℤ
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
    intro Q hQp hQl
    have hInst11 : Q.IsPrime := hQp
    have hInst12 : Q.LiesOver v.asIdeal := hQl
    let wE : HeightOneSpectrum (𝓞 E) :=
      ⟨Q.under (𝓞 E), hQp.under (𝓞 E),
        Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot (Q.under (𝓞 E))⟩
    have hwE_lies : wE.asIdeal.LiesOver v.asIdeal :=
      ⟨by
        rw [hQl.over, Ideal.under_def, Ideal.under_def,
          IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 E) (𝓞 LF), Ideal.comap_comap]⟩
    have hInst13 : wE.asIdeal.LiesOver v.asIdeal := hwE_lies
    have hwE_not_S : wE ∉ S_E := fun hmem ↦
      hv ((HeightOneSpectrum.under_eq_iff_liesOver.mpr hwE_lies) ▸
        (HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 E) S wE).mp hmem)
    have hramE : wE.asIdeal.ramificationIdx (𝓞 F) = 1 := hurE_v.ramificationIdx_eq_one hwE_lies
    let P : Ideal (𝓞 L) := Q.comap eOLF.toRingHom
    have hInst14 : P.IsPrime := Ideal.IsPrime.comap eOLF.toRingHom
    have hPl_wE : P.LiesOver wE.asIdeal :=
      ⟨by
        change wE.asIdeal = Ideal.comap (algebraMap (𝓞 E) (𝓞 L)) (Q.comap eOLF.toRingHom)
        rw [Ideal.comap_comap]
        change Q.comap (algebraMap (𝓞 E) (𝓞 LF)) = _
        exact congrArg (Ideal.comap · Q) (RingHom.ext fun x ↦ (eOLF.commutes x).symm)⟩
    have hurLF_wE : Algebra.IsUnramifiedAt (𝓞 E) Q :=
      (eOLF.isUnramifiedAt_iff_of_eq_comap rfl).mp (hL_ur wE hwE_not_S P inferInstance hPl_wE)
    have hInst15 : Module.Finite (𝓞 E) (𝓞 LF) := IsIntegralClosure.finite (𝓞 E) E LF (𝓞 LF)
    have hInst16 : Algebra.EssFiniteType (𝓞 E) (𝓞 LF) := inferInstance
    have hInst17 : Q.LiesOver wE.asIdeal := ⟨rfl⟩
    have hramLF_E : Q.ramificationIdx (𝓞 E) = 1 :=
      have hInst18 : Algebra.IsUnramifiedAt (𝓞 E) Q := hurLF_wE
      Ideal.ramificationIdx_eq_one Q (𝓞 E)
    rw [Ideal.ramificationIdx_tower (R := 𝓞 F) wE.asIdeal Q, hramE, hramLF_E, mul_one]
  let N := normalClosure F LF (AlgebraicClosure F)
  have hfinN : FiniteDimensional F N := normalClosure.is_finiteDimensional F LF _
  have hgalN : IsGalois F N :=
    { to_isSeparable := Algebra.IsSeparable.of_integral F _,
      to_normal := normalClosure.normal F LF _ }
  let instLocal6 := hfinN
  let instLocal7 := hgalN
  have hN_le : N ≤ maximalUnramifiedField F S := by
    rw [unramifiedOutsideMaximalField_eq_sSup]
    exact le_sSup ⟨hfinN, hgalN, fun v hv ↦
      (isUnramifiedIn_normalClosure_of_isUnramifiedIn LF (hurLF_F v hv)).2.2⟩
  exact hN_le (le_normalClosure LF ⟨z, hzL, rfl⟩)

/-- Ring isomorphism identifying `maximalUnramifiedField E (primesAbove (𝓞 F) (𝓞 E) S)`
with `maximalUnramifiedField F S` along `baseChangeAlgClosureEquiv ι`. -/
@[expose]
def baseChangeMaximalFieldEquiv {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {E : Type u} [Field E] [NumberField E] [Algebra F E] [Algebra.IsIntegral (𝓞 F) (𝓞 E)]
    (ι : E →ₐ[F] maximalUnramifiedField F S) :
    maximalUnramifiedField E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S) ≃+*
      maximalUnramifiedField F S :=
  let eAlg : AlgebraicClosure E ≃+* AlgebraicClosure F := baseChangeAlgClosureEquiv ι
  { toFun := fun z ↦ ⟨eAlg z.1, baseChange_mem_maximalField ι z.2⟩,
    invFun := fun x ↦ ⟨eAlg.symm x.1, baseChange_symm_mem_maximalField ι x.2⟩,
    left_inv := fun z ↦ Subtype.ext (eAlg.symm_apply_apply z.1),
    right_inv := fun x ↦ Subtype.ext (eAlg.apply_symm_apply x.1),
    map_mul' := fun z₁ z₂ ↦ Subtype.ext (map_mul eAlg z₁.1 z₂.1),
    map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add eAlg z₁.1 z₂.1) }

/-- Underlying value of `baseChangeMaximalFieldEquiv ι` in `AlgebraicClosure F`. -/
@[scoped simp]
theorem baseChangeMaximalFieldEquiv_coe {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {E : Type u} [Field E] [NumberField E] [Algebra F E] [Algebra.IsIntegral (𝓞 F) (𝓞 E)]
    (ι : E →ₐ[F] maximalUnramifiedField F S)
    (z : maximalUnramifiedField E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S)) :
    ((baseChangeMaximalFieldEquiv ι z : maximalUnramifiedField F S) :
      AlgebraicClosure F) = baseChangeAlgClosureEquiv ι z.1 := by
  rfl

/-- **Base-Change Topological Galois Equivalence for $S$-Ramified Extensions**:
for every finite number-field extension `E / F` equipped with `ι : E →ₐ[F] F_S`, the open subgroup
`ι.fieldRange.fixingSubgroup ≤ sRamifiedGaloisGroup F S` is canonically topologically
isomorphic to `sRamifiedGaloisGroup E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S)`. -/
@[expose]
def unramifiedOutsideBaseChangeEquiv {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    {E : Type u} [Field E] [NumberField E] [Algebra F E] [Algebra.IsIntegral (𝓞 F) (𝓞 E)]
    (ι : E →ₐ[F] maximalUnramifiedField F S) :
    ι.fieldRange.fixingSubgroup ≃ₜ*
      sRamifiedGaloisGroup E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S) := by
  have hInst1 : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hInst2 : FiniteDimensional F E := FiniteDimensional.right ℚ F E
  let M_F := maximalUnramifiedField F S
  let S_E := HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S
  let M_E := maximalUnramifiedField E S_E
  let eMax := baseChangeMaximalFieldEquiv ι
  have heMax_E : ∀ e : E, eMax (algebraMap E M_E e) = ι e := fun e ↦
    Subtype.ext (baseChangeAlgClosureEquiv_algebraMap ι e)
  let mulEqv : ι.fieldRange.fixingSubgroup ≃* sRamifiedGaloisGroup E S_E :=
    { toFun := fun u ↦ AlgEquiv.ofRingEquiv (f := eMax.trans (u.1.toRingEquiv.trans eMax.symm))
        fun e ↦ by
          change eMax.symm (u.1 (eMax (algebraMap E M_E e))) = algebraMap E M_E e
          have hu : u.1 (ι e) = ι e := u.2 ⟨ι e, ⟨e, rfl⟩⟩
          rw [heMax_E e, hu, ← heMax_E e, eMax.symm_apply_apply]
      invFun := fun g ↦
        ⟨AlgEquiv.ofRingEquiv (f := eMax.symm.trans (g.toRingEquiv.trans eMax)) fun c ↦ by
          change eMax (g (eMax.symm (algebraMap F M_F c))) = algebraMap F M_F c
          rw [← ι.commutes c, ← heMax_E (algebraMap F E c), eMax.symm_apply_apply,
            g.commutes, heMax_E],
        fun ⟨_, ⟨e, rfl⟩⟩ ↦ by
          change eMax (g (eMax.symm (ι e))) = ι e
          rw [← heMax_E e, eMax.symm_apply_apply, g.commutes, heMax_E]⟩
      left_inv := fun u ↦ Subtype.ext (AlgEquiv.ext fun x ↦ by
        change eMax (eMax.symm (u.1 (eMax (eMax.symm x)))) = u.1 x
        rw [eMax.apply_symm_apply, eMax.apply_symm_apply])
      right_inv := fun g ↦ AlgEquiv.ext fun z ↦ by
        change eMax.symm (eMax (g (eMax.symm (eMax z)))) = g z
        rw [eMax.symm_apply_apply, eMax.symm_apply_apply]
      map_mul' := fun u₁ u₂ ↦ AlgEquiv.ext fun z ↦ by
        change eMax.symm ((u₁.1 * u₂.1) (eMax z)) =
          eMax.symm (u₁.1 (eMax (eMax.symm (u₂.1 (eMax z)))))
        rw [eMax.apply_symm_apply, AlgEquiv.mul_apply] }
  have hcont_inv : Continuous mulEqv.symm := by
    let invHom : sRamifiedGaloisGroup E S_E →* sRamifiedGaloisGroup F S :=
      ι.fieldRange.fixingSubgroup.subtype.comp mulEqv.symm.toMonoidHom
    have hcont_sub : Continuous invHom :=
      continuous_of_continuousAt_one invHom (continuousAt_def.mpr fun V hV ↦ by
        rw [map_one, krullTopology_mem_nhds_one_iff] at hV
        obtain ⟨K, hK_fin, hK_le⟩ := hV
        let instLocal1 := hK_fin
        obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := F) (M := K)
        let Sgen : Set M_E := (fun b : s ↦ eMax.symm (b.1 : M_F)) '' Set.univ
        have hInst3 : Finite Sgen := Set.finite_univ.image _
        let KE : IntermediateField E M_E := IntermediateField.adjoin E Sgen
        have hInst4 : FiniteDimensional E KE :=
          IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
        refine Filter.mem_of_superset
          (KE.fixingSubgroup_isOpen.mem_nhds (one_mem KE.fixingSubgroup)) fun g hg ↦
            hK_le fun y ↦ ?_
        have hgen : ∀ b ∈ s, invHom g (b : M_F) = (b : M_F) := fun b hb ↦ by
          have hmem : eMax.symm (b : M_F) ∈ KE :=
            IntermediateField.subset_adjoin E Sgen ⟨⟨b, hb⟩, Set.mem_univ _, rfl⟩
          have hfix : g (eMax.symm (b : M_F)) = eMax.symm (b : M_F) := hg ⟨_, hmem⟩
          change eMax (g (eMax.symm (b : M_F))) = (b : M_F)
          rw [hfix, eMax.apply_symm_apply]
        have hy : y ∈ Submodule.span F (s : Set K) := hs.symm ▸ Submodule.mem_top
        exact Submodule.span_induction (fun b hb ↦ hgen b hb) (map_zero (invHom g))
          (fun a b _ _ ha hb ↦ by
            change invHom g ((a : M_F) + (b : M_F)) = (a : M_F) + (b : M_F)
            rw [map_add, show invHom g (a : M_F) = (a : M_F) from ha,
              show invHom g (b : M_F) = (b : M_F) from hb])
          (fun c a _ ha ↦ by
            change invHom g (c • (a : M_F)) = c • (a : M_F)
            rw [Algebra.smul_def, map_mul, (invHom g).commutes c,
              show invHom g (a : M_F) = (a : M_F) from ha]) hy)
    exact continuous_induced_rng.mpr hcont_sub
  let homeo := hcont_inv.homeoOfEquivCompactToT2 (f := mulEqv.symm.toEquiv)
  exact
    { mulEqv with
      continuous_toFun := homeo.continuous_symm
      continuous_invFun := hcont_inv }

/-- Compatibility of `unramifiedOutsideBaseChangeEquiv` with the $\ell$-adic cyclotomic characters
on `sRamifiedGaloisGroup E S_E` and `sRamifiedGaloisGroup F S`. -/
theorem unramifiedOutsideBaseChangeEquiv_cyclotomicChar {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)]
    {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S)
    {E : Type u} [Field E] [NumberField E] [Algebra F E] [Algebra.IsIntegral (𝓞 F) (𝓞 E)]
    (ι : E →ₐ[F] maximalUnramifiedField F S)
    (hSEℓ : primesAboveSet E ℓ ⊆ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S)
    (u : ι.fieldRange.fixingSubgroup) :
    sRamifiedCyclotomicChar ℓ E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S) hSEℓ
      (unramifiedOutsideBaseChangeEquiv ι u) =
    sRamifiedCyclotomicChar ℓ F S hSℓ u.1 := by
  apply Units.ext
  refine PadicInt.ext_of_toZModPow.mp fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · exact zmod_pow_zero_eq _ _
  · have hlk_ne : ℓ ^ k ≠ 0 := pow_ne_zero k hℓ.out.ne_zero
    have hInst1 : NeZero (ℓ ^ k) := ⟨hlk_ne⟩
    let S_E := HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) S
    let M_E := maximalUnramifiedField E S_E
    let M_F := maximalUnramifiedField F S
    let eAlg := baseChangeAlgClosureEquiv ι
    let eMax := baseChangeMaximalFieldEquiv ι
    obtain ⟨ζE, hζE⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure E) (ℓ ^ k)
    have hζE_mem : ζE ∈ M_E :=
      selmer_root_mem_unramifiedOutsideMaximalField hSEℓ k (a := 1) (fun _ _ ↦ by simp)
        (by simpa using hζE.pow_eq_one)
    let ζME : M_E := ⟨ζE, hζE_mem⟩
    let ζMF : M_F := eMax ζME
    have hζF : IsPrimitiveRoot (ζMF : AlgebraicClosure F) (ℓ ^ k) := by
      change IsPrimitiveRoot (eAlg ζE) (ℓ ^ k)
      exact hζE.map_of_injective eAlg.injective
    obtain ⟨σE, hσE⟩ := surjective_sRamifiedMk E S_E (unramifiedOutsideBaseChangeEquiv ι u)
    obtain ⟨σF, hσF⟩ := surjective_sRamifiedMk F S u.1
    let σEg : Gal(AlgebraicClosure E/E) := σE
    let σFg : Gal(AlgebraicClosure F/F) := σF
    have hact_E : ((unramifiedOutsideBaseChangeEquiv ι u ζME : M_E) : AlgebraicClosure E) =
        σEg ζE := by
      have hmkE : AlgEquiv.restrictNormal σEg M_E = unramifiedOutsideBaseChangeEquiv ι u := hσE
      rw [← hmkE]
      exact AlgEquiv.restrictNormal_commutes σEg M_E ζME
    have hact_F : ((u.1 ζMF : M_F) : AlgebraicClosure F) = σFg (ζMF : AlgebraicClosure F) := by
      have hmkF : AlgEquiv.restrictNormal σFg M_F = u.1 := hσF
      rw [← hmkF]
      exact AlgEquiv.restrictNormal_commutes σFg M_F ζMF
    have hconj : eAlg ((unramifiedOutsideBaseChangeEquiv ι u ζME : M_E) : AlgebraicClosure E) =
        ((u.1 ζMF : M_F) : AlgebraicClosure F) := by
      change eAlg (eMax.symm (u.1 (eMax ζME))).1 = (u.1 ζMF).1
      have hm : eMax (eMax.symm (u.1 (eMax ζME))) = u.1 ζMF := eMax.apply_symm_apply _
      exact congrArg Subtype.val hm
    let cE : ZMod (ℓ ^ k) :=
      PadicInt.toZModPow k
        (sRamifiedCyclotomicChar ℓ E S_E hSEℓ (unramifiedOutsideBaseChangeEquiv ι u) :
          ℤ_[ℓ])
    let cF : ZMod (ℓ ^ k) :=
      PadicInt.toZModPow k (sRamifiedCyclotomicChar ℓ F S hSℓ u.1 : ℤ_[ℓ])
    have hspecE : DFunLike.coe (F := Gal(AlgebraicClosure E/E)) σE ζE = ζE ^ cE.val := by
      let σEg : Gal(AlgebraicClosure E/E) := σE
      have hp := cyclotomicCharacter.spec ℓ σEg.toRingEquiv ζE hζE.pow_eq_one
      rw [← localCyclotomicCharacter_apply] at hp
      have hcE : cE = PadicInt.toZModPow k (localCyclotomicCharacter ℓ E σE : ℤ_[ℓ]) := by
        dsimp [cE]
        rw [← hσE, sRamifiedCyclotomicChar_mk]
      simpa [hcE] using hp
    have hspecF : DFunLike.coe (F := Gal(AlgebraicClosure F/F)) σF (ζMF : AlgebraicClosure F) =
        (ζMF : AlgebraicClosure F) ^ cF.val := by
      let σFg : Gal(AlgebraicClosure F/F) := σF
      have hp := cyclotomicCharacter.spec ℓ σFg.toRingEquiv
        (ζMF : AlgebraicClosure F) hζF.pow_eq_one
      rw [← localCyclotomicCharacter_apply] at hp
      have hcF : cF = PadicInt.toZModPow k (localCyclotomicCharacter ℓ F σF : ℤ_[ℓ]) := by
        dsimp [cF]
        rw [← hσF, sRamifiedCyclotomicChar_mk]
      simpa [hcF] using hp
    have hpow_eq : (ζMF : AlgebraicClosure F) ^ cE.val = (ζMF : AlgebraicClosure F) ^ cF.val := by
      calc (ζMF : AlgebraicClosure F) ^ cE.val
          = eAlg (ζE ^ cE.val) := (map_pow eAlg ζE cE.val).symm
        _ = eAlg (DFunLike.coe (F := Gal(AlgebraicClosure E/E)) σE ζE) := by rw [← hspecE]
        _ = DFunLike.coe (F := Gal(AlgebraicClosure F/F)) σF (ζMF : AlgebraicClosure F) := by
              rw [← hact_E, hconj, hact_F]
        _ = (ζMF : AlgebraicClosure F) ^ cF.val := hspecF
    exact ZMod.val_injective (ℓ ^ k) (hζF.pow_inj (ZMod.val_lt cE) (ZMod.val_lt cF) hpow_eq)

/-- **Unconditional Levelwise Finiteness of Mod-`ℓ^n` $H^1$ at All Weights**:
for every prime `ℓ`, number field `F`, finite set `S` containing `primesAboveSet F ℓ`, integer
weight `i : ℤ`, and level `n : ℕ`, continuous cohomology
`H1 (sRamifiedGaloisGroup F S) (ModPowTateTwist χ i n)` is finite. -/
theorem finite_h1_modPowTateTwist_unramifiedOutside (ℓ : ℕ) [hℓ : Fact (Nat.Prime ℓ)]
    (F : Type u) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ (S : Set (HeightOneSpectrum (𝓞 F)))) (i : ℤ) (n : ℕ) :
    Finite (H1 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) i n)) := by
  have hln_pos : 0 < ℓ ^ n := pow_pos hℓ.out.pos n
  have hln_ne : ℓ ^ n ≠ 0 := hln_pos.ne'
  have hInst1 : NeZero (ℓ ^ n) := ⟨hln_ne⟩
  let Sset : Set (HeightOneSpectrum (𝓞 F)) := (S : Set (HeightOneSpectrum (𝓞 F)))
  let M_F := maximalUnramifiedField F Sset
  let G_F := sRamifiedGaloisGroup F Sset
  let χ_F := sRamifiedCyclotomicChar ℓ F Sset hSℓ
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) (ℓ ^ n)
  have hζ_mem : ζ ∈ M_F :=
    selmer_root_mem_unramifiedOutsideMaximalField hSℓ n (a := 1) (fun _ _ ↦ by simp)
      (by simpa using hζ.pow_eq_one)
  let E : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {ζ}
  have hInst2 : FiniteDimensional F E :=
    IntermediateField.adjoin.finiteDimensional ((hζ.isIntegral hln_pos).tower_top)
  have hcyc : IsCyclotomicExtension {ℓ ^ n} F E :=
    hζ.intermediateField_adjoin_isCyclotomicExtension F
  have hInst3 : IsCyclotomicExtension {ℓ ^ n} F E := hcyc
  have hgalE : IsGalois F E := IsCyclotomicExtension.isGalois {ℓ ^ n} F E
  have hInst4 : IsGalois F E := hgalE
  have hE_le : E ≤ M_F := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hζ_mem)
  let ι : E →ₐ[F] M_F := IntermediateField.inclusion hE_le
  let U : Subgroup G_F := ι.fieldRange.fixingSubgroup
  obtain ⟨hU_norm, hU_open, hU_finIdx⟩ := fixingSubgroup_fieldRange_normal_open_finiteIndex ι
  let instLocal1 : U.Normal := hU_norm
  let instLocal2 : U.FiniteIndex := hU_finIdx
  have hker_fin : Finite (explicitRes1 G_F (ModPowTateTwist χ_F i n) U).ker :=
    finite_ker_explicitRes1 G_F (ModPowTateTwist χ_F i n) U
  let instLocal3 : NumberField E := NumberField.of_module_finite F E
  have hInst5 : Algebra.IsIntegral (𝓞 F) (𝓞 E) := Algebra.IsIntegral.tower_top ℤ
  let S_E : Finset (HeightOneSpectrum (𝓞 E)) := primesAboveFinsetOver E S
  have hcoe_SE : (S_E : Set (HeightOneSpectrum (𝓞 E))) =
      HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) Sset := coe_primesAboveFinsetOver E S
  have hSEℓ_set : primesAboveSet E ℓ ⊆ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) Sset := by
    rw [← primesAbove_primesAboveSet (F := F) E ℓ]
    exact HeightOneSpectrum.primesAbove_mono (𝓞 F) (𝓞 E) hSℓ
  have hSEℓ : primesAboveSet E ℓ ⊆ (S_E : Set (HeightOneSpectrum (𝓞 E))) :=
    hcoe_SE.symm ▸ hSEℓ_set
  have hχU_mod : ∀ u : U, PadicInt.toZModPow n (χ_F u.1 : ℤ_[ℓ]) = 1 := by
    intro u
    obtain ⟨σ, hσ⟩ := surjective_sRamifiedMk F Sset u.1
    let σF : Gal(AlgebraicClosure F/F) := σ
    have hfix_ζ : σF ζ = ζ := by
      let ζE : E := ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩
      have hm : u.1 (ι ζE) = ι ζE := u.2 ⟨ι ζE, ⟨ζE, rfl⟩⟩
      have hcomm := AlgEquiv.restrictNormal_commutes σF M_F (ι ζE)
      have hmk : AlgEquiv.restrictNormal σF M_F = u.1 := hσ
      rw [hmk, hm] at hcomm
      exact hcomm.symm
    have hspec := cyclotomicCharacter.spec ℓ σF.toRingEquiv ζ hζ.pow_eq_one
    rw [← localCyclotomicCharacter_apply] at hspec
    change σF ζ = _ at hspec
    rw [hfix_ζ] at hspec
    have hpow1 : ζ ^ (PadicInt.toZModPow n (χ_F u.1 : ℤ_[ℓ])).val = ζ ^ 1 := by
      have hc : χ_F u.1 = localCyclotomicCharacter ℓ F σ := by
        rw [← hσ, sRamifiedCyclotomicChar_mk]
      rw [hc, ← hspec, pow_one]
    rcases eq_or_ne n 0 with rfl | hn0
    · exact zmod_pow_zero_eq _ _
    · have h1_lt : 1 < ℓ ^ n := one_lt_pow₀ hℓ.out.one_lt hn0
      have hval1 : (PadicInt.toZModPow n (χ_F u.1 : ℤ_[ℓ])).val = (1 : ZMod (ℓ ^ n)).val := by
        rw [ZMod.val_one'' h1_lt.ne']
        exact hζ.pow_inj (ZMod.val_lt _) h1_lt hpow1
      exact ZMod.val_injective (ℓ ^ n) hval1
  let eGroup := unramifiedOutsideBaseChangeEquiv ι
  let χ_E := sRamifiedCyclotomicChar ℓ E
    (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) Sset) hSEℓ_set
  let eCoeff : ModPowTateTwist χ_E 1 n ≃+ ModPowTateTwist χ_F i n :=
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ ModPowTateTwist.ext rfl
      right_inv := fun _ ↦ ModPowTateTwist.ext rfl
      map_add' := fun _ _ ↦ rfl }
  have hequiv : ∀ (u : U) (x : ModPowTateTwist χ_E 1 n),
      eCoeff (eGroup u • x) = u • eCoeff x := by
    intro u x
    apply ModPowTateTwist.ext
    have hχ_eq := unramifiedOutsideBaseChangeEquiv_cyclotomicChar hSℓ ι hSEℓ_set u
    have h1 : (eGroup u • x).val = x.val := by
      rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_one, hχ_eq, hχU_mod u, one_mul]
    have hi : (u • eCoeff x).val = x.val := by
      change (u.1 • (⟨x.val⟩ : ModPowTateTwist χ_F i n)).val = x.val
      rw [ModPowTateTwist.val_smul, charScalar_apply]
      have hpow_mod : PadicInt.toZModPow n ((charPow χ_F i u.1 : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 := by
        rw [charPow_apply]
        rcases Int.eq_nat_or_neg i with ⟨k, rfl | rfl⟩
        · rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow, hχU_mod u, one_pow]
        · rw [zpow_neg, zpow_natCast]
          have hmul : PadicInt.toZModPow n ((χ_F u.1 ^ k : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
              PadicInt.toZModPow n (((χ_F u.1 ^ k)⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 := by
            rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
          rw [Units.val_pow_eq_pow_val, map_pow, hχU_mod u, one_pow, one_mul] at hmul
          exact hmul
      rw [hpow_mod, one_mul]
    exact h1.trans hi.symm
  let eH1U :=
    explicitMap1Equiv
      (sRamifiedGaloisGroup E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) Sset))
      (ModPowTateTwist χ_E 1 n) U (ModPowTateTwist χ_F i n)
      eGroup eCoeff continuous_of_discreteTopology continuous_of_discreteTopology hequiv
  have hfin_GE :
      Finite (H1 (sRamifiedGaloisGroup E (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 E) Sset))
        (ModPowTateTwist χ_E 1 n)) := by
    have hcongr : ∀ (T : Set (HeightOneSpectrum (𝓞 E))) (hT : primesAboveSet E ℓ ⊆ T)
        (_ : T = (S_E : Set (HeightOneSpectrum (𝓞 E)))),
        Finite (H1 (sRamifiedGaloisGroup E T)
          (ModPowTateTwist (sRamifiedCyclotomicChar ℓ E T hT) 1 n)) ↔
        Finite (H1 (sRamifiedGaloisGroup E (S_E : Set (HeightOneSpectrum (𝓞 E))))
          (ModPowTateTwist (sRamifiedCyclotomicChar ℓ E _ hSEℓ) 1 n)) := by
      rintro T hT rfl
      exact Iff.rfl
    rw [(hcongr _ hSEℓ_set hcoe_SE.symm)]
    obtain ⟨ζS, hζS⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure E) (ℓ ^ n)
    let ζSu : (SeparableClosure E)ˣ := (hζS.isUnit hln_ne).unit
    have hζSu : IsPrimitiveRoot ζSu (ℓ ^ n) :=
      IsPrimitiveRoot.coe_units_iff.mp (by simpa [ζSu] using hζS)
    exact Finite.of_equiv _ (h1ModPowOneEquivSelmerGroup S_E hSEℓ n hζSu).symm.toEquiv
  have hInst6 : Finite (H1 U (ModPowTateTwist χ_F i n)) :=
    @Finite.of_equiv _ _ hfin_GE eH1U.toEquiv
  have hInst7 : Finite (explicitRes1 G_F (ModPowTateTwist χ_F i n) U).ker := hker_fin
  classical
  let res := explicitRes1 G_F (ModPowTateTwist χ_F i n) U
  let sec : res.range → H1 G_F (ModPowTateTwist χ_F i n) := fun r ↦ Classical.choose r.2
  have hsec : ∀ r : res.range, res (sec r) = r.1 := fun r ↦ Classical.choose_spec r.2
  let embed : H1 G_F (ModPowTateTwist χ_F i n) → H1 U (ModPowTateTwist χ_F i n) × res.ker :=
    fun x ↦
      let r : res.range := ⟨res x, ⟨x, rfl⟩⟩
      (res x, ⟨x - sec r, by rw [AddMonoidHom.mem_ker, map_sub, hsec r, sub_self]⟩)
  refine Finite.of_injective embed fun x₁ x₂ h ↦ ?_
  have hf_eq : res x₁ = res x₂ := congrArg Prod.fst h
  have hr_eq : (⟨res x₁, ⟨x₁, rfl⟩⟩ : res.range) = ⟨res x₂, ⟨x₂, rfl⟩⟩ := Subtype.ext hf_eq
  have hdiff : x₁ - sec ⟨res x₁, ⟨x₁, rfl⟩⟩ = x₂ - sec ⟨res x₂, ⟨x₂, rfl⟩⟩ :=
    congrArg (fun p ↦ (p.2 : H1 G_F (ModPowTateTwist χ_F i n))) h
  rw [hr_eq] at hdiff
  exact sub_left_injective hdiff

section PadicLineH2Comparison

variable {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)

/-- Homogeneous continuous cochain complex of `padicTopRep χ r`. -/
abbrev padicCochains := TopRep.homogeneousCochains.{0, u, u} (padicTopRep χ r)

private theorem smul_padicHomogeneousCochain1
    (c : (padicTopRep χ r).ρ.coind₁.coind₁.invariants) (g h : G) :
    (SMul.smul g : PadicTateLine χ r → PadicTateLine χ r) (c.val 1 (g⁻¹ * h)) = c.val g h := by
  have e := congrArg (fun f : C(G, C(G, PadicTateLine χ r)) ↦ f g h) (c.property g)
  change (SMul.smul g : PadicTateLine χ r → PadicTateLine χ r)
      (c.val (g⁻¹ * g) (g⁻¹ * h)) = c.val g h at e
  simpa using e

private def padicCochainEquiv1 :
    C1 G (PadicTateLine χ r) ≃+ (padicTopRep χ r).ρ.coind₁.coind₁.invariants where
  toFun c := ⟨ContinuousMap.curry (⟨fun p ↦ homogeneous1 c.val p.1 p.2,
      continuous_homogeneous1 (mem_C1_iff.mp c.property) continuous_fst continuous_snd⟩ :
        C(G × G, PadicTateLine χ r)), by
    intro g
    ext h k
    change g • homogeneous1 c.val (g⁻¹ * h) (g⁻¹ * k) = homogeneous1 c.val h k
    simp [← mul_smul, mul_assoc]⟩
  invFun c := ⟨c.val 1, mem_C1_iff.mpr (c.val 1).continuous⟩
  left_inv c := Subtype.ext (funext fun g ↦ homogeneous1_one_left c.val g)
  right_inv c := Subtype.ext <| ContinuousMap.ext fun g ↦ ContinuousMap.ext fun h ↦
    (homogeneous1_apply (M := PadicTateLine χ r) (c.val 1) g h).trans
      (smul_padicHomogeneousCochain1 χ r c g h)
  map_add' c d := Subtype.ext <| ContinuousMap.ext fun g ↦ ContinuousMap.ext fun h ↦ by
    change homogeneous1 (c + d).val g h = homogeneous1 c.val g h + homogeneous1 d.val g h
    simp [homogeneous1_apply, smul_add]

private theorem padicCochainEquiv1_apply (c : C1 G (PadicTateLine χ r)) (g h : G) :
    (padicCochainEquiv1 χ r c).val g h = homogeneous1 c.val g h := rfl

private theorem d_padicCochainEquiv1_apply (c : C1 G (PadicTateLine χ r)) (g h k : G) :
    (((padicCochains χ r).d 1 2).hom (padicCochainEquiv1 χ r c)).val g h k =
      g • d1 G (PadicTateLine χ r) c.val (g⁻¹ * h, h⁻¹ * k) := by
  rw [TopRep.homogeneousCochains.d_apply]
  simp only [TopRep.hom_d_succ, TopRep.d_zero, TopRep.hom_ofHom, ContIntertwiningMap.sub_apply,
    ContRepresentation.coind₁ι_toFun, ContRepresentation.coind₁Map_toFun, ContinuousMap.sub_apply,
    ContinuousMap.const_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    padicCochainEquiv1_apply]
  have hi (m : PadicTateLine χ r) : ((padicTopRep χ r).ρ.coind₁ι m) k = m := rfl
  rw [hi, ← homogeneous2_apply, homogeneous2_d1]
  exact (sub_sub_eq_add_sub _ _ _).trans (add_sub_right_comm _ _ _)

section DegreeTwo

variable [LocallyCompactSpace G]

/-- Additive equivalence between inhomogeneous and homogeneous continuous `2`-cochains. -/
@[expose]
def padicCochainEquiv2 :
    C2 G (PadicTateLine χ r) ≃+ (padicTopRep χ r).ρ.coind₁.coind₁.coind₁.invariants where
  toFun c := ⟨⟨fun g ↦ ContinuousMap.curry (⟨fun p ↦ homogeneous2 c.val g p.1 p.2,
      continuous_homogeneous2 (mem_C2_iff.mp c.property) continuous_const
        continuous_fst continuous_snd⟩ : C(G × G, PadicTateLine χ r)),
    ContinuousMap.continuous_of_continuous_uncurry _ <|
      ContinuousMap.continuous_of_continuous_uncurry _ <|
        continuous_homogeneous2 (mem_C2_iff.mp c.property)
          (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
          continuous_snd⟩, by
    intro g
    ext h k l
    change g • homogeneous2 c.val (g⁻¹ * h) (g⁻¹ * k) (g⁻¹ * l) = homogeneous2 c.val h k l
    simp [← mul_smul, mul_assoc]⟩
  invFun c := ⟨fun p ↦ c.val 1 p.1 (p.1 * p.2), mem_C2_iff.mpr <|
    (c.val 1).uncurry.continuous.comp (continuous_fst.prodMk (continuous_fst.mul continuous_snd))⟩
  left_inv c := Subtype.ext (funext fun p ↦ (homogeneous2_apply c.val 1 p.1 (p.1 * p.2)).trans
    (by simp))
  right_inv c := Subtype.ext <| ContinuousMap.ext fun g ↦ ContinuousMap.ext fun h ↦
    ContinuousMap.ext fun k ↦ by
      have e := homogeneous2_apply (M := PadicTateLine χ r)
        (fun p : G × G ↦ c.val 1 p.1 (p.1 * p.2)) g h k
      simp only [mul_assoc, mul_inv_cancel_left] at e
      have e2 : (SMul.smul g : PadicTateLine χ r → PadicTateLine χ r)
          (c.val 1 (g⁻¹ * h) (g⁻¹ * k)) = c.val g h k := by
        have hp := congrArg (fun f : C(G, C(G, C(G, PadicTateLine χ r))) ↦ f g h k) (c.property g)
        change (SMul.smul g : PadicTateLine χ r → PadicTateLine χ r)
            (c.val (g⁻¹ * g) (g⁻¹ * h) (g⁻¹ * k)) = c.val g h k at hp
        simpa using hp
      exact e.trans e2
  map_add' c d := Subtype.ext <| ContinuousMap.ext fun g ↦ ContinuousMap.ext fun h ↦
    ContinuousMap.ext fun k ↦ by
      change homogeneous2 (c + d).val g h k = homogeneous2 c.val g h k + homogeneous2 d.val g h k
      simp [homogeneous2_apply, smul_add]

/-- Pointwise evaluation of `padicCochainEquiv2`. -/
@[scoped simp]
theorem padicCochainEquiv2_apply (c : C2 G (PadicTateLine χ r)) (g h k : G) :
    (padicCochainEquiv2 χ r c).val g h k = homogeneous2 c.val g h k := rfl

private theorem d_padicCochainEquiv1 (c : C1 G (PadicTateLine χ r)) :
    ((padicCochains χ r).d 1 2).hom (padicCochainEquiv1 (G := G) χ r c) =
      padicCochainEquiv2 χ r ⟨d1 G (PadicTateLine χ r) c.val,
        mem_C2_iff.mpr (continuous_d1_apply (mem_C1_iff.mp c.property))⟩ := by
  apply Subtype.ext
  ext g h k
  rw [d_padicCochainEquiv1_apply, padicCochainEquiv2_apply, homogeneous2_apply]

private theorem d_padicCochainEquiv2_apply (c : C2 G (PadicTateLine χ r)) (g h k l : G) :
    (((padicCochains χ r).d 2 3).hom (padicCochainEquiv2 (G := G) χ r c)).val g h k l =
      g • d2 G (PadicTateLine χ r) c.val (g⁻¹ * h, h⁻¹ * k, k⁻¹ * l) := by
  rw [TopRep.homogeneousCochains.d_apply]
  simp only [TopRep.hom_d_succ, TopRep.d_zero, TopRep.hom_ofHom, ContIntertwiningMap.sub_apply,
    ContRepresentation.coind₁ι_toFun, ContRepresentation.coind₁Map_toFun, ContinuousMap.sub_apply,
    ContinuousMap.const_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    padicCochainEquiv2_apply, homogeneous2_apply, d2_apply, smul_sub, smul_add, ← mul_smul]
  simp only [mul_assoc, mul_inv_cancel_left]
  have hi (m : PadicTateLine χ r) : ((padicTopRep χ r).ρ.coind₁ι m) l = m := rfl
  rw [hi]
  change (h • c.val (h⁻¹ * k, k⁻¹ * l) : PadicTateLine χ r) -
      (g • c.val (g⁻¹ * k, k⁻¹ * l) -
        (g • c.val (g⁻¹ * h, h⁻¹ * l) - g • c.val (g⁻¹ * h, h⁻¹ * k))) =
    h • c.val (h⁻¹ * k, k⁻¹ * l) - g • c.val (g⁻¹ * k, k⁻¹ * l) +
      g • c.val (g⁻¹ * h, h⁻¹ * l) - g • c.val (g⁻¹ * h, h⁻¹ * k)
  abel

/-- Vanishing of the homogeneous `2`-coboundary differential iff
`c.val ∈ Z2 G (PadicTateLine χ r)`. -/
theorem d_padicCochainEquiv2_eq_zero_iff (c : C2 G (PadicTateLine χ r)) :
    ((padicCochains χ r).d 2 3).hom (padicCochainEquiv2 (G := G) χ r c) = 0 ↔
      c.val ∈ Z2 G (PadicTateLine χ r) := by
  rw [mem_Z2_iff, and_iff_right (mem_C2_iff.mp c.property), ← d2_apply_eq_zero_iff]
  refine ⟨fun hc ↦ funext fun ⟨g, h, k⟩ ↦ ?_, fun hc ↦ ?_⟩
  · have e := congrArg (fun z ↦ z.val 1 g (g * h) (g * h * k)) hc
    rw [d_padicCochainEquiv2_apply] at e
    change (1 : G) • d2 G (PadicTateLine χ r) c.val (1⁻¹ * g, g⁻¹ * (g * h),
      (g * h)⁻¹ * (g * h * k)) = (0 : PadicTateLine χ r) at e
    simpa only [inv_one, one_mul, inv_mul_cancel_left, one_smul, Pi.zero_apply] using e
  · apply Subtype.ext
    ext g h k l
    rw [d_padicCochainEquiv2_apply]
    change g • d2 G (PadicTateLine χ r) c.val (g⁻¹ * h, h⁻¹ * k, k⁻¹ * l) =
      (0 : PadicTateLine χ r)
    rw [hc, Pi.zero_apply, smul_zero]

/-- Additive equivalence between inhomogeneous `2`-cocycles and homogeneous `2`-cycles. -/
@[expose]
def padicCocycleEquiv2 : Z2 G (PadicTateLine χ r) ≃+ (padicCochains χ r).cycles 2 :=
  ({ toFun c := ⟨(padicCochainEquiv2 (G := G) χ r
          ⟨c.val, Z2_le_C2 G (PadicTateLine χ r) c.property⟩ :),
        (d_padicCochainEquiv2_eq_zero_iff (G := G) χ r _).mpr c.property⟩
     invFun c := ⟨((padicCochainEquiv2 (G := G) χ r).symm c.val).val,
        (d_padicCochainEquiv2_eq_zero_iff (G := G) χ r _).mp (by
          rw [AddEquiv.apply_symm_apply]
          exact c.property)⟩
     left_inv c := by
       apply Subtype.ext
       exact congrArg (fun b : C2 G (PadicTateLine χ r) ↦ b.val)
         ((padicCochainEquiv2 (G := G) χ r).symm_apply_apply
           ⟨c.val, Z2_le_C2 G (PadicTateLine χ r) c.property⟩)
     right_inv c := Subtype.ext ((padicCochainEquiv2 (G := G) χ r).apply_symm_apply c.val)
     map_add' c d := Subtype.ext ((padicCochainEquiv2 (G := G) χ r).map_add
       ⟨c.val, Z2_le_C2 G (PadicTateLine χ r) c.property⟩
       ⟨d.val, Z2_le_C2 G (PadicTateLine χ r) d.property⟩) } :
      Z2 G (PadicTateLine χ r) ≃+ TopModuleCat.ker ((padicCochains χ r).d 2 3)).trans
    ((Limits.IsLimit.conePointUniqueUpToIso (TopModuleCat.isLimitKer _)
      ((padicCochains χ r).cyclesIsKernel 2 3 (by simp))).toContinuousLinearEquiv.toAddEquiv :)

private theorem iCycles_padicCocycleEquiv2 (c : Z2 G (PadicTateLine χ r)) :
    ((padicCochains χ r).sc 2).iCycles.hom (padicCocycleEquiv2 χ r c) =
      padicCochainEquiv2 χ r ⟨c.val, Z2_le_C2 G (PadicTateLine χ r) c.property⟩ :=
  ConcreteCategory.congr_hom (Limits.IsLimit.conePointUniqueUpToIso_hom_comp
    (TopModuleCat.isLimitKer _) ((padicCochains χ r).cyclesIsKernel 2 3 (by simp))
    Limits.WalkingParallelPair.zero) _

private theorem padicCocycleEquiv2_symm_apply (c : (padicCochains χ r).cycles 2) (g h : G) :
    ((padicCocycleEquiv2 χ r).symm c).val (g, h) =
      ((padicCochains χ r).iCycles 2 c).val 1 g (g * h) := by
  obtain ⟨c, rfl⟩ := (padicCocycleEquiv2 χ r).surjective c
  have e : (padicCochains χ r).iCycles 2 (padicCocycleEquiv2 χ r c) =
      padicCochainEquiv2 χ r ⟨c.val, Z2_le_C2 G (PadicTateLine χ r) c.property⟩ :=
    iCycles_padicCocycleEquiv2 χ r c
  rw [AddEquiv.symm_apply_apply, e, padicCochainEquiv2_apply]
  simp

private theorem padicCocycleEquiv2_d1 (c : C1 G (PadicTateLine χ r)) :
    padicCocycleEquiv2 χ r ⟨d1 G (PadicTateLine χ r) c.val, B2_le_Z2 G (PadicTateLine χ r)
        (mem_B2_iff.mpr ⟨c.val, mem_C1_iff.mp c.property, rfl⟩)⟩ =
      (padicCochains χ r).toCycles 1 2 (padicCochainEquiv1 (G := G) χ r c :) := by
  apply (padicCocycleEquiv2 χ r).symm.injective
  apply Subtype.ext
  funext ⟨g, h⟩
  rw [AddEquiv.symm_apply_apply, padicCocycleEquiv2_symm_apply]
  have e := ConcreteCategory.congr_hom ((padicCochains χ r).toCycles_i 1 2)
    (padicCochainEquiv1 (G := G) χ r c)
  simp only [ConcreteCategory.comp_apply] at e
  rw [e, d_padicCochainEquiv1]
  simp

private theorem mem_B2_iff_padicCocycleEquiv2_mem_range (c : Z2 G (PadicTateLine χ r)) :
    c.val ∈ B2 G (PadicTateLine χ r) ↔
      padicCocycleEquiv2 χ r c ∈ Set.range ((padicCochains χ r).toCycles 1 2) := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · obtain ⟨b, hb, he⟩ := mem_B2_iff.mp hc
    refine ⟨padicCochainEquiv1 χ r ⟨b, mem_C1_iff.mpr hb⟩, ?_⟩
    rw [← padicCocycleEquiv2_d1]
    exact congrArg (padicCocycleEquiv2 χ r) (Subtype.ext he)
  · rintro ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := (padicCochainEquiv1 χ r).surjective b
    rw [← padicCocycleEquiv2_d1] at hb
    have hd : d1 G (PadicTateLine χ r) b.val = c.val :=
      congrArg Subtype.val ((padicCocycleEquiv2 χ r).injective hb)
    exact mem_B2_iff.mpr ⟨b.val, mem_C1_iff.mp b.property, hd⟩

/-- Projection from inhomogeneous `2`-cocycles to `continuousCohomology 2 (padicTopRep χ r)`. -/
@[expose]
def padicCohomologyClass2 :
    Z2 G (PadicTateLine χ r) →+ continuousCohomology.{0, u, u} 2 (padicTopRep χ r) :=
  ((padicCochains χ r).homologyπ 2).hom.toLinearMap.toAddMonoidHom.comp
    (padicCocycleEquiv2 χ r).toAddMonoidHom

/-- Surjectivity of `padicCohomologyClass2`. -/
theorem padicCohomologyClass2_surjective :
    Function.Surjective (padicCohomologyClass2 χ r) := fun y ↦ by
  obtain ⟨x, hx⟩ := HomologicalComplex.homologyπ_surjective _ 2 y
  exact ⟨(padicCocycleEquiv2 χ r).symm x, by simpa [padicCohomologyClass2] using hx⟩

/-- Kernel of `padicCohomologyClass2` equals `B2 G (PadicTateLine χ r)`. -/
theorem padicCohomologyClass2_ker :
    (B2 G (PadicTateLine χ r)).addSubgroupOf (Z2 G (PadicTateLine χ r)) =
      (padicCohomologyClass2 χ r).ker := by
  ext c
  rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, padicCohomologyClass2,
    AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, AddEquiv.coe_toAddMonoidHom,
    mem_B2_iff_padicCocycleEquiv2_mem_range]
  exact (HomologicalComplex.homologyπ_eq_zero_iff (padicCochains χ r) 2 (by simp)).symm

end DegreeTwo

end PadicLineH2Comparison

/-- Degree-$2$ inhomogeneous-to-homogeneous continuous cohomology comparison
`H2 G (PadicTateTwist χ i) ≃+ continuousCohomology 2 (padicTopRep χ i)`. -/
@[expose]
def padicTateTwistH2Equiv {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) :
    H2 G (PadicTateTwist χ i) ≃+ continuousCohomology.{0, u, u} 2 (padicTopRep χ i) :=
  let eAdd : PadicTateTwist χ i ≃+ PadicTateLine χ i :=
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun a b ↦ PadicTateLine.ext (PadicTateTwist.val_add χ i a b) }
  have hcont : Continuous eAdd :=
    (PadicTateLine.isInducing_val χ i).continuous_iff.mpr
      (PadicTateTwist.isInducing_val χ i).continuous
  have hcont_symm : Continuous eAdd.symm :=
    (PadicTateTwist.isInducing_val χ i).continuous_iff.mpr
      (PadicTateLine.isInducing_val χ i).continuous
  have hsmul : ∀ (g : G) (x : PadicTateTwist χ i), eAdd (g • x) = g • eAdd x := fun g x ↦ by
    apply PadicTateLine.ext
    simp [eAdd]
  (explicitCoeff2Equiv G (PadicTateTwist χ i) eAdd hcont hcont_symm hsmul).trans
    (QuotientAddGroup.liftEquiv _ (padicCohomologyClass2_surjective χ i)
      (padicCohomologyClass2_ker χ i))

private def h2ModPowEquivTowerObj {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (n : ℕ) :
    H2 G (ModPowTateTwist χ i n) ≃+ ((tateCohomologyTower χ i 2).obj (op n)) :=
  (explicitH2AddEquivContinuousCohomology G (ModPowTateTwist χ i n)).trans
    (@ofDiscreteModuleRestrictScalarsIntEquiv.{0, u, u} ℤ_[ℓ] _ _ G _ _ _
      (modPowTopRep χ i n) (ModPowTateTwist.instDiscreteTopology χ i n) 2)

/-- **Unconditional Milnor Projective-Limit Isomorphism on `SouleEtaleChern` $H^2$**:
for every prime `ℓ`, number field `F`, finite set `S` containing `primesAboveSet F ℓ`, and integer
weight `i : ℤ`, ${\varprojlim_n}^1 H^1 = 0$ and
`H2 (sRamifiedGaloisGroup F S) (PadicTateTwist χ i)` is canonically isomorphic to
`(tateCohomologyTower χ i 2).lim`. -/
@[expose]
def h2PadicTateTwistEquivTowerLim (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (F : Type u) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ (S : Set (HeightOneSpectrum (𝓞 F)))) (i : ℤ) :
    H2 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (PadicTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) i) ≃+
    (tateCohomologyTower
      (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) i 2).lim := by
  let G := sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F)))
  let χ := sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ
  have hLC : ∀ (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H],
      LocallyCompactSpace H := fun _ _ _ _ _ ↦ inferInstance
  have : LocallyCompactSpace G := hLC G
  exact (padicTateTwistH2Equiv χ i).trans
    (padicCohomologySuccLimEquivOfFinite χ i 1 fun n ↦
      @Finite.of_equiv _ _ (finite_h1_modPowTateTwist_unramifiedOutside ℓ F S hSℓ i n)
        (explicitH1AddEquivContinuousCohomology G (ModPowTateTwist χ i n)).toEquiv).toAddEquiv

/-- **Uniform Mod-`ℓ^n` Bound Implies Finiteness of $\ell$-Adic Étale $H^2$**:
if every finite-level group `H2 (sRamifiedGaloisGroup F S) (ModPowTateTwist χ i n)` is
finite of cardinality at most `C`, then `H2 (sRamifiedGaloisGroup F S) (PadicTateTwist χ i)`
is finite of cardinality at most `C`. -/
theorem finite_h2_padicTateTwist_of_natCard_modPow_le (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    {F : Type u} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ (S : Set (HeightOneSpectrum (𝓞 F)))) (i : ℤ) (C : ℕ)
    (hfin : ∀ n : ℕ, Finite (H2 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) i n)))
    (hbdd : ∀ n : ℕ,
      Nat.card (H2 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
        (ModPowTateTwist
          (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) i n)) ≤
        C) :
    Finite (H2 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (PadicTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) i)) ∧
    Nat.card (H2 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (PadicTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) i)) ≤ C := by
  let χ := sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ
  have hTFin : ∀ n : ℕ, Finite ((tateCohomologyTower χ i 2).obj (op n)) := fun n ↦
    @Finite.of_equiv _ _ (hfin n) (h2ModPowEquivTowerObj χ i n).toEquiv
  have hTBdd : ∀ n : ℕ, Nat.card ((tateCohomologyTower χ i 2).obj (op n)) ≤ C := fun n ↦ by
    rw [← Nat.card_congr (h2ModPowEquivTowerObj χ i n).toEquiv]
    exact hbdd n
  obtain ⟨hLimFin, hLimCard⟩ :=
    finite_and_natCard_lim_le_of_bdd (tateCohomologyTower χ i 2) C hTFin hTBdd
  let eLim := h2PadicTateTwistEquivTowerLim ℓ F S hSℓ i
  refine ⟨@Finite.of_equiv _ _ hLimFin eLim.symm.toEquiv, ?_⟩
  rwa [Nat.card_congr eLim.toEquiv]

/-- **Bockstein Mod-`ℓ` Vanishing Criterion for $\ell$-Adic Étale $H^2$**:
if `H2 (sRamifiedGaloisGroup F S) (ModPowTateTwist χ i 1)` is a subsingleton, then
`H2 (sRamifiedGaloisGroup F S) (ModPowTateTwist χ i n)` is a subsingleton for every `n : ℕ`,
and `H2 (sRamifiedGaloisGroup F S) (PadicTateTwist χ i)` is both a subsingleton and finite.
-/
theorem subsingleton_h2_padicTateTwist_of_subsingleton_modPow_one (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    {F : Type u} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ (S : Set (HeightOneSpectrum (𝓞 F)))) (i : ℤ)
    (h1 : Subsingleton (H2 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) i 1))) :
    (∀ n : ℕ, Subsingleton (H2 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (ModPowTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) i n))) ∧
    Subsingleton (H2 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (PadicTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) i)) ∧
    Finite (H2 (sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F))))
      (PadicTateTwist
        (sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ) i)) := by
  let G := sRamifiedGaloisGroup F (S : Set (HeightOneSpectrum (𝓞 F)))
  let χ := sRamifiedCyclotomicChar ℓ F (S : Set (HeightOneSpectrum (𝓞 F))) hSℓ
  have hLC : ∀ (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H],
      LocallyCompactSpace H := fun _ _ _ _ _ ↦ inferInstance
  have : LocallyCompactSpace G := hLC G
  have hsub_cont : ∀ n : ℕ,
      Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ G (ModPowTateTwist χ i n))) := by
    intro n
    induction n with
    | zero =>
      have hInst2 : Subsingleton (H2 G (ModPowTateTwist χ i 0)) := by
        refine ⟨fun a b ↦ ?_⟩
        obtain ⟨ca, rfl⟩ := QuotientAddGroup.mk_surjective a
        obtain ⟨cb, rfl⟩ := QuotientAddGroup.mk_surjective b
        exact congrArg (H2pi G _) (Subtype.ext (funext fun p ↦ Subsingleton.elim _ _))
      exact (explicitH2AddEquivContinuousCohomology G
        (ModPowTateTwist χ i 0)).symm.toEquiv.subsingleton
    | succ m ih =>
      have hsub1 : Subsingleton
          (continuousCohomology 2 (ofDiscreteModule ℤ G (ModPowTateTwist χ i 1))) :=
        (explicitH2AddEquivContinuousCohomology G (ModPowTateTwist χ i 1)).symm.toEquiv.subsingleton
      refine ⟨fun x y ↦ sub_eq_zero.mp ?_⟩
      let z := x - y
      have hproj0 : TauCeti.ContinuousCohomology.coeffMap
          (ofDiscreteModuleMap (bocksteinShortExact χ i 1 m).proj.toIntLinearMap
            (bocksteinShortExact χ i 1 m).proj_equivariant) 2 z = 0 :=
        ih.elim _ 0
      obtain ⟨w, hw⟩ := (bockstein_longExact₂ χ i 1 m 2 z).mp hproj0
      change z = 0
      rw [← hw, hsub1.elim w 0, map_zero]
  have hsub_all : ∀ n : ℕ, Subsingleton (H2 G (ModPowTateTwist χ i n)) := fun n ↦
    have hInst3 := hsub_cont n
    (explicitH2AddEquivContinuousCohomology G (ModPowTateTwist χ i n)).toEquiv.subsingleton
  have hfin_bdd := finite_h2_padicTateTwist_of_natCard_modPow_le ℓ S hSℓ i 1
    (fun n ↦ by
      have hInst4 := hsub_all n
      exact Finite.of_subsingleton)
    (fun n ↦ by
      have hInst5 := hsub_all n
      rw [Nat.card_unique])
  have hInst6 : Finite (H2 G (PadicTateTwist χ i)) := hfin_bdd.1
  let instLocal1 : Fintype (H2 G (PadicTateTwist χ i)) := Fintype.ofFinite _
  have hcard1 : Fintype.card (H2 G (PadicTateTwist χ i)) ≤ 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact hfin_bdd.2
  exact ⟨hsub_all, Fintype.card_le_one_iff_subsingleton.mp hcard1, hfin_bdd.1⟩

end BaseChangeAndMilnorLimit

end PaperLib.NumberTheory.Iwasawa.EtaleSelmer
