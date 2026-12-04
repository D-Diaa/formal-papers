module

public import PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.BrauerTorsionKernel
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.UnramifiedBrauerSandwich
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.Tactic.Abel
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.Unramified.Kummer
import TauCeti.NumberTheory.LocalField.Unramified.ZHat
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RepresentationTheory.Homological.ContCohomology.DeltaNaturality
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression
import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import TauCeti.RingTheory.DedekindDomain.ValuationOfNeZero
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Extension

/-!
# The Unramified Kummer–Class–Brauer Sandwich and Twist-One Étale $H^2$ Finiteness

Building on `Iwasawa.UnramifiedBrauerSandwich`, this module proves under standard Lean axioms alone
(`propext`, `Classical.choice`, `Quot.sound`) the unconditional finiteness of continuous Galois
cohomology $H^2(G_{F, S}, (\mathbb{Z}/\ell^n\mathbb{Z})(1))$ for every prime $\ell$, algebraic
number field $F : \mathrm{Type}\ u$, finite set $S \supseteq S_\ell$, and level $n \in \mathbb{N}$:

1. **Local inertia vanishing and Brauer-torsion image finiteness**: local inertia at $v \notin T$
   maps into `sepSSupKer E T`, and $H^2(\widehat{\mathbb{Z}}, M) = 0$ lands degree-two inflation
   inside `unramifiedOutsideH2Kummer E T (ℓ ^ n)` (`finite_range_explicitInfl2_sepSSupKer`).
2. **Ideal-class transgression injection and twist-one mod-$\ell^n$ $H^2$ finiteness**: five-term
   exactness, Hilbert 90, and prime-ideal factorization inject the transgression image into
   `ClassGroup (𝓞 E)` (`finite_h2_modPowTateTwist_one_sSup`).
-/

public section

noncomputable section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ValuativeRel
open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology
open PaperLib.NumberTheory.Iwasawa.CyclotomicTwist PaperLib.Iwasawa.TateTwistTower
  PaperLib.Iwasawa.TateTwistCohomology
open PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport
  PaperLib.NumberTheory.Iwasawa.UnramifiedBrauerSandwich
open PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity
open scoped AdicCompletionExtension PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport
  PaperLib.NumberTheory.Iwasawa.UnramifiedBrauerSandwich NumberField Topology nonZeroDivisors

namespace PaperLib.NumberTheory.Iwasawa.KummerBrauerFiniteness

attribute [local instance]
  ModPowTateTwist.instAddCommGroup
  ModPowTateTwist.instTopologicalSpace
  ModPowTateTwist.instDiscreteTopology
  ModPowTateTwist.instIsTopologicalAddGroup
  ModPowTateTwist.instFinite
  ModPowTateTwist.instSubsingletonZero
  ModPowTateTwist.instSMulPadicInt
  ModPowTateTwist.instModulePadicInt
  ModPowTateTwist.instContinuousSMulPadicInt
  ModPowTateTwist.instSMulG
  ModPowTateTwist.instDistribMulActionG
  ModPowTateTwist.instSMulCommClassGPadicInt
  ModPowTateTwist.instContinuousSMulG

universe u

/-! ### 1. Local Inertia Vanishing and Brauer-Torsion Image Finiteness -/

section KummerBrauerRange

private lemma exists_algLift_map_kbf {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    ∃ g : AlgebraicClosure K →+* AlgebraicClosure L,
      g.comp (algebraMap K (AlgebraicClosure K)) = (algebraMap L (AlgebraicClosure L)).comp f ∧
      ∀ (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
        DFunLike.coe (F := Gal(AlgebraicClosure L/L)) σ (g x) =
          g (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
            (Field.absoluteGaloisGroup.map f σ) x) := by
  let _ : Algebra K L := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := g.toAlgebra
  have _ : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (g.commutes x).symm
  refine ⟨g.toRingHom, RingHom.ext fun c ↦ g.commutes c, fun σ x ↦ ?_⟩
  have hmap : Field.absoluteGaloisGroup.map f = Field.absoluteGaloisGroup.mapOfAlgebra K L := rfl
  rw [hmap]
  let σL : Gal(AlgebraicClosure L/L) := σ
  exact ((σL.restrictScalarsHom K).restrictNormal_commutes (AlgebraicClosure K) x).symm

private theorem local_inertia_le_fixingSubgroup_of_isUnramifiedIn_kbf
    {E : Type u} [Field E] [NumberField E]
    (K : IntermediateField E (AlgebraicClosure E)) [FiniteDimensional E K]
    {v : HeightOneSpectrum (𝓞 E)} (hur : Algebra.IsUnramifiedIn (𝓞 K) v.asIdeal) :
    ∀ σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion E),
      (Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)) σ :
        Gal(AlgebraicClosure E/E)) ∈ K.fixingSubgroup := by
  have _ : NumberField K := NumberField.of_module_finite E K
  let Kv := v.adicCompletion E
  obtain ⟨gRing, hg_comm, hg_gal⟩ := exists_algLift_map_kbf (algebraMap E Kv)
  let algLift : AlgebraicClosure E →ₐ[E] AlgebraicClosure Kv :=
    { gRing with
      commutes' := fun c ↦
        (RingHom.congr_fun hg_comm c).trans
          (IsScalarTower.algebraMap_apply E Kv (AlgebraicClosure Kv) c).symm }
  intro σ hσ ⟨x, hxK⟩
  let φ : K →ₐ[E] AlgebraicClosure Kv := algLift.comp K.val
  obtain ⟨w, hw_lies, ψ, hψ_eq⟩ := TauCeti.exists_algHom_adicCompletion_eq K v φ
  have _ : w.asIdeal.LiesOver v.asIdeal := hw_lies
  let Kw := w.adicCompletion K
  let Lloc : IntermediateField Kv (AlgebraicClosure Kv) := ψ.fieldRange
  have _ : Module.Finite Kv Lloc := Module.Finite.equiv ψ.equivFieldRange.toLinearEquiv
  let _ : NormedField Lloc :=
    TauCeti.finiteIntermediateFieldNormedField Kv (AlgebraicClosure Kv) Lloc
  let _ : ValuativeRel Lloc :=
    TauCeti.finiteIntermediateFieldValuativeRel Kv (AlgebraicClosure Kv) Lloc
  let _ : TopologicalSpace Lloc :=
    TauCeti.finiteIntermediateFieldTopology Kv (AlgebraicClosure Kv) Lloc
  have _ : IsNonarchimedeanLocalField Lloc :=
    TauCeti.finiteIntermediateField_isNonarchimedeanLocalField Kv (AlgebraicClosure Kv) Lloc
  have _ : ValuativeExtension Kv Lloc :=
    TauCeti.finiteIntermediateField_valuativeExtension Kv (AlgebraicClosure Kv) Lloc
  have _ : CharZero Kv :=
    ⟨fun a b h ↦ Nat.cast_injective (R := E) ((algebraMap E Kv).injective <| by
      rw [map_natCast, map_natCast]
      exact h)⟩
  have _ : Algebra.IsSeparable Kv Lloc := inferInstance
  have _ : Module.Finite (𝓞 E) (𝓞 K) := IsIntegralClosure.finite (𝓞 E) E K (𝓞 K)
  have hram : w.asIdeal.ramificationIdx (𝓞 E) = 1 := hur.ramificationIdx_eq_one hw_lies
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

/-- Local inertia at any prime `v ∉ T` maps into `sepSSupKer E T`. -/
theorem absoluteGaloisGroupMap_inertia_mem_sepSSupKer
    {E : Type u} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))} {v : HeightOneSpectrum (𝓞 E)} (hv : v ∉ T)
    (τ : SeparableClosure E →ₐ[E] SeparableClosure (v.adicCompletion E))
    {σ : Field.absoluteGaloisGroup (v.adicCompletion E)}
    (hσ : σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion E)) :
    absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv (v.adicCompletion E) σ) ∈
      sepSSupKer E T := by
  let Kv := v.adicCompletion E
  rw [mem_sepSSupKer_iff, sepToSSupHom_apply]
  ext ⟨x, hx⟩
  obtain ⟨M, hM_gen, hxM⟩ := exists_mem_unramifiedGenSet_of_mem_sSup hx
  rcases mem_unramifiedGenSet_iff.mp hM_gen with ⟨hfM, hgM, huM⟩
  have _ : FiniteDimensional E M := hfM
  have _ : IsGalois E M := hgM
  let g_sep := absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv Kv σ)
  let g_alg : Gal(AlgebraicClosure E/E) := (absoluteGaloisGroupRestrictEquiv E).symm g_sep
  let σ_std : Gal(AlgebraicClosure E/E) := Field.absoluteGaloisGroup.map (algebraMap E Kv) σ
  have _ : Algebra.IsSeparable E (AlgebraicClosure E) :=
    Algebra.IsSeparable.of_integral E (AlgebraicClosure E)
  let incM : M →ₐ[E] SeparableClosure E :=
    { toFun := fun z ↦ ⟨z.1, Algebra.IsSeparable.isSeparable E z.1⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  let j₁ : M →ₐ[E] AlgebraicClosure Kv :=
    (((separableClosure Kv (AlgebraicClosure Kv)).val.restrictScalars E).comp τ).comp incM
  obtain ⟨gRing, hg_comm, hg_gal⟩ := exists_algLift_map_kbf (algebraMap E Kv)
  let algLift : AlgebraicClosure E →ₐ[E] AlgebraicClosure Kv :=
    { gRing with
      commutes' := fun c ↦
        (RingHom.congr_fun hg_comm c).trans
          (IsScalarTower.algebraMap_apply E Kv (AlgebraicClosure Kv) c).symm }
  let j₂ : M →ₐ[E] AlgebraicClosure Kv := algLift.comp M.val
  obtain ⟨ρ, hρ⟩ := j₂.exists_comp_eq_of_normal j₁
  let σK : Gal(AlgebraicClosure Kv/Kv) := σ
  have hσ_fix : ∀ y : M, σK (j₂ y) = j₂ y := fun y ↦ by
    have h1 : σ_std ∈ M.fixingSubgroup :=
      local_inertia_le_fixingSubgroup_of_isUnramifiedIn_kbf M (huM v hv) σ hσ
    exact (hg_gal σ y.1).trans (congrArg algLift (h1 y))
  have hj₁_fix : ∀ y : M, σK (j₁ y) = j₁ y := fun y ↦ hρ ▸ hσ_fix (ρ y)
  have hg_mem : g_alg x ∈ M := by
    have hcomm : ((AlgEquiv.restrictNormalHom M g_alg ⟨x, hxM⟩ : ↥M) : AlgebraicClosure E) =
        g_alg x :=
      g_alg.restrictNormal_commutes M ⟨x, hxM⟩
    rw [← hcomm]
    exact (AlgEquiv.restrictNormalHom M g_alg ⟨x, hxM⟩).2
  have hg_y : j₁ ⟨g_alg x, hg_mem⟩ = j₁ ⟨x, hxM⟩ := by
    have hcoe : g_alg x = (g_sep ⟨x, Algebra.IsSeparable.isSeparable E x⟩ : AlgebraicClosure E) :=
      absoluteGaloisGroupRestrictEquiv_symm_apply_coe E g_sep
        ⟨x, Algebra.IsSeparable.isSeparable E x⟩
    have hinc : incM ⟨g_alg x, hg_mem⟩ = g_sep (incM ⟨x, hxM⟩) := Subtype.ext hcoe
    change ((τ (incM ⟨g_alg x, hg_mem⟩) : SeparableClosure Kv) : AlgebraicClosure Kv) = _
    rw [hinc, absoluteGaloisGroupMap_commutes]
    exact (coe_absoluteGaloisGroupRestrictEquiv_apply Kv σ (τ (incM ⟨x, hxM⟩))).trans
      (hj₁_fix ⟨x, hxM⟩)
  change ((AlgEquiv.restrictNormalHom ↥(sSup (unramifiedGenSet E T)) g_alg ⟨x, hx⟩ :
    ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) = x
  exact (g_alg.restrictNormal_commutes ↥(sSup (unramifiedGenSet E T)) ⟨x, hx⟩).trans
    (congrArg Subtype.val (j₁.injective hg_y))

private lemma explicitMap2_unitsCoeff_explicitCoeff2_kummer {E Kv : Type*}
    [Field E] [Field Kv] [Algebra E Kv] (m : ℕ)
    (τ : SeparableClosure E →ₐ[E] SeparableClosure Kv)
    (y : H2 (AbsoluteGaloisGroup E) (KummerCoeff E m)) :
    explicitMap2 (AbsoluteGaloisGroup E) (UnitsCoeff E)
      (AbsoluteGaloisGroup Kv) (UnitsCoeff Kv)
      (absoluteGaloisGroupMap τ) (unitsCoeffBaseChange τ)
      continuous_of_discreteTopology (unitsCoeffBaseChange_smul τ)
      (explicitCoeff2 (AbsoluteGaloisGroup E) (KummerCoeff E m)
        (kummerCoeffInclHom E m) continuous_of_discreteTopology y) =
    explicitCoeff2 (AbsoluteGaloisGroup Kv) (KummerCoeff Kv m)
      (kummerCoeffInclHom Kv m) continuous_of_discreteTopology
      (explicitMap2 (AbsoluteGaloisGroup E) (KummerCoeff E m)
        (AbsoluteGaloisGroup Kv) (KummerCoeff Kv m)
        (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange m τ)
        continuous_of_discreteTopology (kummerCoeffBaseChange_smul m τ) y) :=
  QuotientAddGroup.induction_on y fun c ↦ by
    let c₁ := cocyclesMap2 (AbsoluteGaloisGroup E) (KummerCoeff E m)
      (AbsoluteGaloisGroup E) (UnitsCoeff E) (ContinuousMonoidHom.id _)
      (kummerCoeffInclHom E m) continuous_of_discreteTopology
      (fun g x ↦ (kummerCoeffInclHom E m).map_smul g x) c
    let c₂ := cocyclesMap2 (AbsoluteGaloisGroup E) (KummerCoeff E m)
      (AbsoluteGaloisGroup Kv) (KummerCoeff Kv m) (absoluteGaloisGroupMap τ)
      (kummerCoeffBaseChange m τ) continuous_of_discreteTopology
      (kummerCoeffBaseChange_smul m τ) c
    have hL1 := congrArg
      (explicitMap2 (AbsoluteGaloisGroup E) (UnitsCoeff E)
        (AbsoluteGaloisGroup Kv) (UnitsCoeff Kv)
        (absoluteGaloisGroupMap τ) (unitsCoeffBaseChange τ)
        continuous_of_discreteTopology (unitsCoeffBaseChange_smul τ))
      (explicitCoeff2_mk (AbsoluteGaloisGroup E) (KummerCoeff E m)
        (kummerCoeffInclHom E m) continuous_of_discreteTopology c)
    have hL2 := explicitMap2_mk (AbsoluteGaloisGroup E) (UnitsCoeff E)
      (AbsoluteGaloisGroup Kv) (UnitsCoeff Kv)
      (absoluteGaloisGroupMap τ) (unitsCoeffBaseChange τ)
      continuous_of_discreteTopology (unitsCoeffBaseChange_smul τ) c₁
    have hR1 := congrArg
      (explicitCoeff2 (AbsoluteGaloisGroup Kv) (KummerCoeff Kv m)
        (kummerCoeffInclHom Kv m) continuous_of_discreteTopology)
      (explicitMap2_mk (AbsoluteGaloisGroup E) (KummerCoeff E m)
        (AbsoluteGaloisGroup Kv) (KummerCoeff Kv m)
        (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange m τ)
        continuous_of_discreteTopology (kummerCoeffBaseChange_smul m τ) c)
    have hR2 := explicitCoeff2_mk (AbsoluteGaloisGroup Kv) (KummerCoeff Kv m)
      (kummerCoeffInclHom Kv m) continuous_of_discreteTopology c₂
    refine (hL1.trans hL2).trans (Eq.trans ?_ (hR1.trans hR2).symm)
    refine congrArg (fun w : Z2 (AbsoluteGaloisGroup Kv) (UnitsCoeff Kv) ↦
      (w : H2 (AbsoluteGaloisGroup Kv) (UnitsCoeff Kv))) (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
    have hcL1 := cocyclesMap2_apply (AbsoluteGaloisGroup E) (UnitsCoeff E)
      (AbsoluteGaloisGroup Kv) (UnitsCoeff Kv)
      (absoluteGaloisGroupMap τ) (unitsCoeffBaseChange τ)
      continuous_of_discreteTopology (unitsCoeffBaseChange_smul τ) c₁ g₁ g₂
    have hcL2 := congrArg (unitsCoeffBaseChange τ)
      (cocyclesMap2_apply (AbsoluteGaloisGroup E) (KummerCoeff E m)
        (AbsoluteGaloisGroup E) (UnitsCoeff E)
        (ContinuousMonoidHom.id _) (kummerCoeffInclHom E m)
        continuous_of_discreteTopology (fun g x ↦ (kummerCoeffInclHom E m).map_smul g x) c
        (absoluteGaloisGroupMap τ g₁) (absoluteGaloisGroupMap τ g₂))
    have hcR1 := cocyclesMap2_apply (AbsoluteGaloisGroup Kv) (KummerCoeff Kv m)
      (AbsoluteGaloisGroup Kv) (UnitsCoeff Kv)
      (ContinuousMonoidHom.id _) (kummerCoeffInclHom Kv m)
      continuous_of_discreteTopology (fun g x ↦ (kummerCoeffInclHom Kv m).map_smul g x) c₂ g₁ g₂
    have hcR2 := congrArg (kummerCoeffInclHom Kv m : KummerCoeff Kv m →+ UnitsCoeff Kv)
      (cocyclesMap2_apply (AbsoluteGaloisGroup E) (KummerCoeff E m)
        (AbsoluteGaloisGroup Kv) (KummerCoeff Kv m)
        (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange m τ)
        continuous_of_discreteTopology (kummerCoeffBaseChange_smul m τ) c g₁ g₂)
    refine (hcL1.trans hcL2).trans (Eq.trans ?_ (hcR1.trans hcR2).symm)
    simp only [ContinuousMonoidHom.coe_id, id_eq]
    have hInclE : ∀ x : KummerCoeff E m,
        (kummerCoeffInclHom E m : KummerCoeff E m →+ UnitsCoeff E) x = kummerCoeffIncl E m x :=
      DFunLike.congr_fun (kummerCoeffInclHom_toAddMonoidHom E m)
    have hInclKv : ∀ x : KummerCoeff Kv m,
        (kummerCoeffInclHom Kv m : KummerCoeff Kv m →+ UnitsCoeff Kv) x = kummerCoeffIncl Kv m x :=
      DFunLike.congr_fun (kummerCoeffInclHom_toAddMonoidHom Kv m)
    rw [hInclE, hInclKv]
    refine Additive.toMul.injective ?_
    rw [toMul_unitsCoeffBaseChange, toMul_kummerCoeffIncl, toMul_kummerCoeffIncl,
      toMul_kummerCoeffBaseChange]

private lemma explicitMap2_explicitInfl2_eq_kbf {G H : Type*}
    [Group G] [TopologicalSpace G] [ContinuousMul G]
    [Group H] [TopologicalSpace H] [ContinuousMul H]
    {M N : Type*} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction H N] [ContinuousSMul H N]
    (K : Subgroup G) [K.Normal] (I : Subgroup H) [I.Normal]
    (φ : H →ₜ* G) (f : M →+ N) (hequiv : ∀ (h : H) (x : M), f (φ h • x) = h • f x)
    (ψ : (H ⧸ I) →ₜ* (G ⧸ K))
    (hψ : ∀ h : H, ψ (h : H ⧸ I) = (φ h : G ⧸ K))
    (fI : FixedPoints.addSubgroup K M →+ FixedPoints.addSubgroup I N)
    (hfI : ∀ x : FixedPoints.addSubgroup K M, (fI x : N) = f x.1)
    (hequivI : ∀ (q : H ⧸ I) (x : FixedPoints.addSubgroup K M), fI (ψ q • x) = q • fI x)
    (z : H2 (G ⧸ K) (FixedPoints.addSubgroup K M)) :
    explicitMap2 G M H N φ f continuous_of_discreteTopology hequiv
        (explicitInfl2 G M K z) =
      explicitInfl2 H N I
        (explicitMap2 (G ⧸ K) (FixedPoints.addSubgroup K M)
          (H ⧸ I) (FixedPoints.addSubgroup I N)
          ψ fI continuous_of_discreteTopology hequivI z) :=
  QuotientAddGroup.induction_on z fun c ↦ by
    let c₁ := cocyclesMap2 (G ⧸ K) (FixedPoints.addSubgroup K M) G M
      (Subgroup.quotientMkContinuousMonoidHom K) (FixedPoints.addSubgroup K M).subtype
      (continuous_fixedPoints_addSubgroup_subtype G M K) K.fixedPoints_subtype_quotientMk_smul c
    let c₂ := cocyclesMap2 (G ⧸ K) (FixedPoints.addSubgroup K M)
      (H ⧸ I) (FixedPoints.addSubgroup I N)
      ψ fI continuous_of_discreteTopology hequivI c
    have hL1 := congrArg (explicitMap2 G M H N φ f continuous_of_discreteTopology hequiv)
      (explicitInfl2_mk G M K c)
    have hL2 := explicitMap2_mk G M H N φ f continuous_of_discreteTopology hequiv c₁
    have hR1 := congrArg (explicitInfl2 H N I)
      (explicitMap2_mk (G ⧸ K) (FixedPoints.addSubgroup K M)
        (H ⧸ I) (FixedPoints.addSubgroup I N)
        ψ fI continuous_of_discreteTopology hequivI c)
    have hR2 := explicitInfl2_mk H N I c₂
    refine (hL1.trans hL2).trans (Eq.trans ?_ (hR1.trans hR2).symm)
    refine congrArg (fun w : Z2 H N ↦ (w : H2 H N)) (Subtype.ext (funext fun ⟨h₁, h₂⟩ ↦ ?_))
    have hcL1 := cocyclesMap2_apply G M H N φ f continuous_of_discreteTopology hequiv c₁ h₁ h₂
    have hcL2 := congrArg f
      (cocyclesMap2_apply (G ⧸ K) (FixedPoints.addSubgroup K M) G M
        (Subgroup.quotientMkContinuousMonoidHom K) (FixedPoints.addSubgroup K M).subtype
        (continuous_fixedPoints_addSubgroup_subtype G M K) K.fixedPoints_subtype_quotientMk_smul c
        (φ h₁) (φ h₂))
    have hcR1 := cocyclesMap2_apply (H ⧸ I) (FixedPoints.addSubgroup I N) H N
      (Subgroup.quotientMkContinuousMonoidHom I) (FixedPoints.addSubgroup I N).subtype
      (continuous_fixedPoints_addSubgroup_subtype H N I) I.fixedPoints_subtype_quotientMk_smul c₂
      h₁ h₂
    have hcR2 := congrArg (FixedPoints.addSubgroup I N).subtype
      (cocyclesMap2_apply (G ⧸ K) (FixedPoints.addSubgroup K M)
        (H ⧸ I) (FixedPoints.addSubgroup I N)
        ψ fI continuous_of_discreteTopology hequivI c
        (Subgroup.quotientMkContinuousMonoidHom I h₁)
        (Subgroup.quotientMkContinuousMonoidHom I h₂))
    refine (hcL1.trans hcL2).trans (Eq.trans ?_ (hcR1.trans hcR2).symm)
    simp only [AddSubgroup.coe_subtype, Subgroup.quotientMkContinuousMonoidHom_apply]
    rw [hfI, ← hψ h₁, ← hψ h₂]

/-- Image of the local inertia subgroup `TauCeti.inertiaSubgroup Kv` in `AbsoluteGaloisGroup Kv`. -/
@[expose]
def sepLocalInertia (Kv : Type*) [Field Kv] [ValuativeRel Kv] [TopologicalSpace Kv]
    [IsNonarchimedeanLocalField Kv] : Subgroup (AbsoluteGaloisGroup Kv) :=
  (TauCeti.inertiaSubgroup Kv).map (absoluteGaloisGroupRestrictEquiv Kv).toMonoidHom

/-- Membership characterization for `sepLocalInertia Kv`. -/
@[scoped simp]
theorem mem_sepLocalInertia_iff {Kv : Type*} [Field Kv] [ValuativeRel Kv]
    [TopologicalSpace Kv] [IsNonarchimedeanLocalField Kv] (σ : AbsoluteGaloisGroup Kv) :
    σ ∈ sepLocalInertia Kv ↔
      (absoluteGaloisGroupRestrictEquiv Kv).symm σ ∈ TauCeti.inertiaSubgroup Kv := by
  rw [sepLocalInertia, Subgroup.mem_map]
  refine ⟨?_, fun h ↦ ⟨_, h, (absoluteGaloisGroupRestrictEquiv Kv).apply_symm_apply σ⟩⟩
  rintro ⟨τ, hτ, rfl⟩
  simpa using hτ

/-- Scoped normality instance for `sepLocalInertia Kv` inside `AbsoluteGaloisGroup Kv`. -/
scoped instance instNormalSepLocalInertia (Kv : Type*) [Field Kv] [ValuativeRel Kv]
    [TopologicalSpace Kv] [IsNonarchimedeanLocalField Kv] :
    (sepLocalInertia Kv).Normal :=
  Subgroup.Normal.map inferInstance _ (absoluteGaloisGroupRestrictEquiv Kv).surjective

private lemma subsingleton_H2_sepLocalInertia_quotient {Kv : Type*} [Field Kv] [CharZero Kv]
    [ValuativeRel Kv] [TopologicalSpace Kv] [IsNonarchimedeanLocalField Kv]
    (m : ℕ) [NeZero m] :
    Subsingleton (H2 (AbsoluteGaloisGroup Kv ⧸ sepLocalInertia Kv)
      (FixedPoints.addSubgroup (sepLocalInertia Kv) (KummerCoeff Kv m))) := by
  let I_v := sepLocalInertia Kv
  let Mz := FixedPoints.addSubgroup I_v (KummerCoeff Kv m)
  let eZHat : (AbsoluteGaloisGroup Kv ⧸ I_v) ≃ₜ* zHat :=
    (((absoluteGaloisGroupRestrictEquiv Kv).symm.quotientCongr I_v
      (TauCeti.inertiaSubgroup Kv)
      (by
        ext σ
        simp [I_v, sepLocalInertia])).trans (quotientInertiaSubgroupEquiv Kv)).trans
      (maximalUnramifiedGaloisGroupEquivZHat Kv (AlgebraicClosure Kv))
  let _ : DistribMulAction zHat Mz :=
    DistribMulAction.compHom Mz eZHat.symm.toMonoidHom
  have _ : ContinuousSMul zHat Mz :=
    { continuous_smul := by
        let actQ : (AbsoluteGaloisGroup Kv ⧸ I_v) × Mz → Mz := fun p ↦ p.1 • p.2
        have hcontQ : Continuous actQ := continuous_smul
        exact hcontQ.comp (eZHat.symm.continuous.prodMap continuous_id) }
  have hfin_K : Finite (KummerCoeff Kv m) :=
    Nat.finite_of_card_ne_zero <| by
      rw [natCard_kummerCoeff (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (NeZero.ne m)))]
      exact NeZero.ne m
  have _ : Finite (KummerCoeff Kv m) := hfin_K
  have _ : Finite Mz := Subtype.finite
  have _ : CompactSpace Mz := Finite.compactSpace
  let eH2ZHat :=
    explicitMap2Equiv zHat Mz (AbsoluteGaloisGroup Kv ⧸ I_v) Mz
      eZHat (AddEquiv.refl Mz) continuous_of_discreteTopology continuous_of_discreteTopology
      (fun q x ↦ by
        simp only [AddEquiv.refl_apply]
        change eZHat.symm (eZHat q) • x = q • x
        rw [eZHat.symm_apply_apply])
  have _ : Subsingleton (H2 zHat Mz) := inferInstance
  exact eH2ZHat.symm.toEquiv.subsingleton

private lemma addEquiv_zero_of_addGroup {A B : Type*} (gA : AddGroup A) (gB : AddGroup B)
    (e : @AddEquiv A B gA.toAdd gB.toAdd) : e 0 = 0 := by
  let _ : AddGroup A := gA
  let _ : AddGroup B := gB
  have h0 := congrArg (· - e 0) ((e.map_add 0 0).symm.trans (congrArg e (zero_add 0)))
  rwa [add_sub_cancel_right, sub_self] at h0

/-- Degree-two inflation from `AbsoluteGaloisGroup E ⧸ sepSSupKer E T` into `H²(G_E, μ_{ℓ^n})`
lands inside the finite `T`-unramified Kummer subgroup `unramifiedOutsideH2Kummer E T (ℓ ^ n)`. -/
theorem explicitInfl2_mem_unramifiedOutsideH2Kummer_sSup {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E]
    (T : Finset (HeightOneSpectrum (𝓞 E)))
    (hTℓ : primeDivisorsSet E ℓ ⊆ (T : Set (HeightOneSpectrum (𝓞 E)))) (n : ℕ)
    (z : H2 (AbsoluteGaloisGroup E ⧸ sepSSupKer E (T : Set (HeightOneSpectrum (𝓞 E))))
        (FixedPoints.addSubgroup (sepSSupKer E (T : Set (HeightOneSpectrum (𝓞 E))))
          (KummerCoeff E (ℓ ^ n)))) :
    explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ n))
      (sepSSupKer E (T : Set (HeightOneSpectrum (𝓞 E)))) z ∈
        unramifiedOutsideH2Kummer E T (ℓ ^ n) := by
  rw [mem_unramifiedOutsideH2Kummer_iff, mem_unramifiedOutsideBrauer_iff_brBaseChange_eq_zero]
  intro v hvT
  have hv_not_ℓ : (ℓ : 𝓞 E) ∉ v.asIdeal := fun hmem ↦
    hvT (Finset.mem_coe.mp (hTℓ (mem_primeDivisorsSet_iff.mpr hmem)))
  have hv_not_pow : ((ℓ ^ n : ℕ) : 𝓞 E) ∉ v.asIdeal := by
    rw [Nat.cast_pow]
    exact fun hp ↦ hv_not_ℓ (v.isPrime.mem_of_pow_mem n hp)
  have hp_ndvd : ¬ ringChar 𝓀[v.adicCompletion E] ∣ ℓ ^ n :=
    mt v.ringChar_residueField_adicCompletion_dvd_iff.mp hv_not_pow
  let τ : SeparableClosure E →ₐ[E] SeparableClosure (v.adicCompletion E) := IsSepClosed.lift
  rw [sBrauerKummerToBr_eq_h2MuToBr, h2MuToBr_muNRepH2Equiv_eq_explicitCoeff2,
    brBaseChange_apply E (v.adicCompletion E) τ, AddEquiv.symm_apply_apply,
    explicitMap2_unitsCoeff_explicitCoeff2_kummer (ℓ ^ n) τ]
  suffices hy_v :
      explicitMap2 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ n))
        (AbsoluteGaloisGroup (v.adicCompletion E)) (KummerCoeff (v.adicCompletion E) (ℓ ^ n))
        (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange (ℓ ^ n) τ)
        continuous_of_discreteTopology (kummerCoeffBaseChange_smul (ℓ ^ n) τ)
        (explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ n))
          (sepSSupKer E (T : Set (HeightOneSpectrum (𝓞 E)))) z) = 0 by
    rw [hy_v, AddMonoidHom.map_zero _]
    exact addEquiv_zero_of_addGroup (QuotientAddGroup.Quotient.addCommGroup _).toAddGroup
      (continuousCohomology 2 (unitsRep (v.adicCompletion E))).isAddCommGroup.toAddGroup
      (unitsRepH2Equiv (v.adicCompletion E))
  have hIv_triv : ∀ (γ : AbsoluteGaloisGroup (v.adicCompletion E)),
      γ ∈ sepLocalInertia (v.adicCompletion E) →
      ∀ x : KummerCoeff (v.adicCompletion E) (ℓ ^ n), γ • x = x := by
    rintro _ ⟨σ, hσ, rfl⟩ x
    have hm_cop : (ℓ ^ n).Coprime (ringChar 𝓀[v.adicCompletion E]) :=
      ((CharP.prime_ringChar 𝓀[v.adicCompletion E]).coprime_iff_not_dvd.mpr hp_ndvd).symm
    refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
    have hx_pow : (((x.toMul : (SeparableClosure (v.adicCompletion E))ˣ) :
        SeparableClosure (v.adicCompletion E)) : AlgebraicClosure (v.adicCompletion E)) ^ (ℓ ^ n) =
        1 := by
      have hp := congrArg (fun u : (SeparableClosure (v.adicCompletion E))ˣ ↦
        ((u : SeparableClosure (v.adicCompletion E)) : AlgebraicClosure (v.adicCompletion E)))
        ((mem_rootsOfUnity (ℓ ^ n) _).mp x.toMul.2)
      simpa using hp
    have hfix := apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one hσ hm_cop hx_pow
    simp only [Additive.toMul_smul, rootsOfUnity.coe_smul, AlgEquiv.smul_units_def,
      Units.coe_map, MonoidHom.coe_ofClass, MulEquiv.coe_toMonoidHom]
    exact Subtype.ext
      ((coe_absoluteGaloisGroupRestrictEquiv_apply (v.adicCompletion E) σ _).trans hfix)
  let φ_v : AbsoluteGaloisGroup (v.adicCompletion E) →ₜ*
      (AbsoluteGaloisGroup E ⧸ sepSSupKer E (T : Set (HeightOneSpectrum (𝓞 E)))) :=
    (Subgroup.quotientMkContinuousMonoidHom
      (sepSSupKer E (T : Set (HeightOneSpectrum (𝓞 E))))).comp (absoluteGaloisGroupMap τ)
  have hIv_ker : sepLocalInertia (v.adicCompletion E) ≤ φ_v.toMonoidHom.ker := by
    rintro _ ⟨σ, hσ, rfl⟩
    rw [MonoidHom.mem_ker]
    change Subgroup.quotientMkContinuousMonoidHom _
      (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv (v.adicCompletion E) σ)) = 1
    rw [Subgroup.quotientMkContinuousMonoidHom_apply]
    exact (QuotientGroup.eq_one_iff _).mpr
      (absoluteGaloisGroupMap_inertia_mem_sepSSupKer (Finset.mem_coe.not.mpr hvT) τ hσ)
  let ψ_v : (AbsoluteGaloisGroup (v.adicCompletion E) ⧸ sepLocalInertia (v.adicCompletion E)) →ₜ*
      (AbsoluteGaloisGroup E ⧸ sepSSupKer E (T : Set (HeightOneSpectrum (𝓞 E)))) :=
    { toMonoidHom := QuotientGroup.lift (sepLocalInertia (v.adicCompletion E)) φ_v.toMonoidHom
        hIv_ker
      continuous_toFun :=
        (QuotientGroup.isQuotientMap_mk
          (sepLocalInertia (v.adicCompletion E))).continuous_iff.mpr φ_v.continuous }
  have hψg : ∀ g : AbsoluteGaloisGroup (v.adicCompletion E),
      ψ_v (g : AbsoluteGaloisGroup (v.adicCompletion E) ⧸ sepLocalInertia (v.adicCompletion E)) =
        ((absoluteGaloisGroupMap τ g : AbsoluteGaloisGroup E) :
          AbsoluteGaloisGroup E ⧸ sepSSupKer E (T : Set (HeightOneSpectrum (𝓞 E)))) := fun g ↦ by
    change QuotientGroup.lift _ φ_v.toMonoidHom hIv_ker (g : _) = _
    rw [QuotientGroup.lift_mk]
    exact Subgroup.quotientMkContinuousMonoidHom_apply _ (absoluteGaloisGroupMap τ g)
  let f_v : FixedPoints.addSubgroup (sepSSupKer E (T : Set (HeightOneSpectrum (𝓞 E))))
      (KummerCoeff E (ℓ ^ n)) →+
      FixedPoints.addSubgroup (sepLocalInertia (v.adicCompletion E))
        (KummerCoeff (v.adicCompletion E) (ℓ ^ n)) :=
    { toFun := fun x ↦ ⟨kummerCoeffBaseChange (ℓ ^ n) τ x.1, fun ⟨γ, hγ⟩ ↦ hIv_triv γ hγ _⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add _ x₁.1 x₂.1) }
  have hψf_smul :
      ∀ (q : AbsoluteGaloisGroup (v.adicCompletion E) ⧸ sepLocalInertia (v.adicCompletion E))
        (x : FixedPoints.addSubgroup (sepSSupKer E (T : Set (HeightOneSpectrum (𝓞 E))))
          (KummerCoeff E (ℓ ^ n))),
        f_v (ψ_v q • x) = q • f_v x := by
    intro q x
    induction q using QuotientGroup.induction_on with
    | H g =>
      apply Subtype.ext
      rw [coe_quotient_smul_fixedPoints_addSubgroup]
      change kummerCoeffBaseChange (ℓ ^ n) τ (((ψ_v (g : _) • x : _) : KummerCoeff E (ℓ ^ n))) =
        g • kummerCoeffBaseChange (ℓ ^ n) τ x.1
      rw [hψg g, coe_quotient_smul_fixedPoints_addSubgroup]
      exact kummerCoeffBaseChange_smul (ℓ ^ n) τ g x.1
  let w_v : H2 (AbsoluteGaloisGroup (v.adicCompletion E) ⧸ sepLocalInertia (v.adicCompletion E))
      (FixedPoints.addSubgroup (sepLocalInertia (v.adicCompletion E))
        (KummerCoeff (v.adicCompletion E) (ℓ ^ n))) :=
    explicitMap2
      (AbsoluteGaloisGroup E ⧸ sepSSupKer E (T : Set (HeightOneSpectrum (𝓞 E))))
      (FixedPoints.addSubgroup (sepSSupKer E (T : Set (HeightOneSpectrum (𝓞 E))))
        (KummerCoeff E (ℓ ^ n)))
      (AbsoluteGaloisGroup (v.adicCompletion E) ⧸ sepLocalInertia (v.adicCompletion E))
      (FixedPoints.addSubgroup (sepLocalInertia (v.adicCompletion E))
        (KummerCoeff (v.adicCompletion E) (ℓ ^ n)))
      ψ_v f_v continuous_of_discreteTopology hψf_smul z
  rw [explicitMap2_explicitInfl2_eq_kbf
    (sepSSupKer E (T : Set (HeightOneSpectrum (𝓞 E))))
    (sepLocalInertia (v.adicCompletion E))
    (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange (ℓ ^ n) τ)
    (kummerCoeffBaseChange_smul (ℓ ^ n) τ) ψ_v hψg f_v (fun _ ↦ rfl) hψf_smul z]
  have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  have hsub := subsingleton_H2_sepLocalInertia_quotient (Kv := v.adicCompletion E) (ℓ ^ n)
  have hw0 : w_v = 0 := hsub.elim w_v 0
  change explicitInfl2 (AbsoluteGaloisGroup (v.adicCompletion E))
    (KummerCoeff (v.adicCompletion E) (ℓ ^ n))
    (sepLocalInertia (v.adicCompletion E)) w_v = 0
  rw [hw0, AddMonoidHom.map_zero _]

/-- Finiteness of the image of `explicitInfl2` from `AbsoluteGaloisGroup E ⧸ sepSSupKer E T` via
`finite_unramifiedOutsideH2Kummer`. -/
theorem finite_range_explicitInfl2_sepSSupKer {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))} (hTfin : T.Finite)
    (hTℓ : primeDivisorsSet E ℓ ⊆ T) (n : ℕ) :
    Finite (explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ n))
      (sepSSupKer E T)).range := by
  obtain ⟨Tfin, rfl⟩ := hTfin.exists_finset_coe
  have _ : Finite (unramifiedOutsideH2Kummer E Tfin (ℓ ^ n)) :=
    finite_unramifiedOutsideH2Kummer E Tfin (pow_ne_zero n hℓ.out.ne_zero)
  let incl : (explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ n))
      (sepSSupKer E (Tfin : Set (HeightOneSpectrum (𝓞 E))))).range →
      unramifiedOutsideH2Kummer E Tfin (ℓ ^ n) := fun y ↦
    ⟨y.1, by
      obtain ⟨z, hz⟩ := y.2
      rw [← hz]
      exact explicitInfl2_mem_unramifiedOutsideH2Kummer_sSup Tfin hTℓ n z⟩
  exact Finite.of_injective incl fun a b h ↦
    Subtype.ext (congrArg (Subtype.val : unramifiedOutsideH2Kummer E Tfin (ℓ ^ n) → _) h)

end KummerBrauerRange

/-! ### 2. Ideal-Class Transgression Injection and Twist-One Étale `H²` Finiteness -/

section KummerTwistOne

/-- Scoped `SMul` shortcut of `AbsoluteGaloisGroup E` on `(SeparableClosure E)ˣ`. -/
scoped instance instSMulAbsGalUnits (E : Type*) [Field E] :
    SMul (AbsoluteGaloisGroup E) (SeparableClosure E)ˣ :=
  AlgEquiv.instMulDistribMulActionUnits.toMulAction.toSMul

/-- Characterization of `sepSSupKer E T`-fixed units of `SeparableClosure E` as elements of
`sSup (unramifiedGenSet E T)`. -/
theorem mem_fixedPoints_sepSSupKer_iff {E : Type u} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))} (b : (SeparableClosure E)ˣ) :
    (∀ g ∈ sepSSupKer E T, g • b = b) ↔
      ((b : SeparableClosure E) : AlgebraicClosure E) ∈ sSup (unramifiedGenSet E T) := by
  let ET := sSup (unramifiedGenSet E T)
  have _ : Algebra.IsSeparable E (AlgebraicClosure E) :=
    Algebra.IsSeparable.of_integral E (AlgebraicClosure E)
  constructor
  · intro hfix
    let ET_sep : IntermediateField E (SeparableClosure E) :=
      ET.comap ((separableClosure E (AlgebraicClosure E)).val.restrictScalars E)
    have hle_ker : ET_sep.fixingSubgroup ≤ sepSSupKer E T := fun g hg ↦ by
      rw [mem_sepSSupKer_iff, sepToSSupHom_apply]
      ext ⟨y, hy⟩
      let y_sep : SeparableClosure E := ⟨y, Algebra.IsSeparable.isSeparable E y⟩
      have hy_mem : y_sep ∈ ET_sep := hy
      have hg_y : g y_sep = y_sep := hg ⟨y_sep, hy_mem⟩
      let g_alg : Gal(AlgebraicClosure E/E) := (absoluteGaloisGroupRestrictEquiv E).symm g
      change ((AlgEquiv.restrictNormalHom ↥ET g_alg ⟨y, hy⟩ : ↥ET) : AlgebraicClosure E) = y
      exact (g_alg.restrictNormal_commutes ↥ET ⟨y, hy⟩).trans
        ((absoluteGaloisGroupRestrictEquiv_symm_apply_coe E g y_sep).trans
          (congrArg Subtype.val hg_y))
    have hb_fixed : (b : SeparableClosure E) ∈ IntermediateField.fixedField ET_sep.fixingSubgroup :=
      fun ⟨g, hg⟩ ↦ congrArg Units.val (hfix g (hle_ker hg))
    rwa [InfiniteGalois.fixedField_fixingSubgroup ET_sep] at hb_fixed
  · intro hb g hg
    rw [mem_sepSSupKer_iff, sepToSSupHom_apply] at hg
    let g_alg : Gal(AlgebraicClosure E/E) := (absoluteGaloisGroupRestrictEquiv E).symm g
    have hg_restrict : AlgEquiv.restrictNormalHom ↥ET g_alg ⟨_, hb⟩ = ⟨_, hb⟩ := by
      rw [hg]
      rfl
    have hg_alg : g_alg ((b : SeparableClosure E) : AlgebraicClosure E) =
        ((b : SeparableClosure E) : AlgebraicClosure E) :=
      (g_alg.restrictNormal_commutes ↥ET ⟨_, hb⟩).symm.trans (congrArg Subtype.val hg_restrict)
    have hg_sep : (g (b : SeparableClosure E) : AlgebraicClosure E) =
        ((b : SeparableClosure E) : AlgebraicClosure E) :=
      (absoluteGaloisGroupRestrictEquiv_symm_apply_coe E g (b : SeparableClosure E)).symm.trans
        hg_alg
    exact Units.ext (Subtype.ext hg_sep)

private lemma finite_primes_valuation_ne_one {M : Type*} [Field M] [NumberField M] (x : Mˣ) :
    {w : HeightOneSpectrum (𝓞 M) | Multiplicative.toAdd (w.valuationOfNeZero x) ≠ 0}.Finite := by
  obtain ⟨r, s, hs, hx_div⟩ := IsFractionRing.div_surjective (A := 𝓞 M) (x : M)
  have hr_ne : r ≠ 0 := fun hr0 ↦ x.ne_zero (by rw [← hx_div, hr0, map_zero, zero_div])
  have hs_ne : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hfin_r : {w : HeightOneSpectrum (𝓞 M) | r ∈ w.asIdeal}.Finite :=
    (Ideal.finite_factors (I := Ideal.span {r})
      (mt Ideal.span_singleton_eq_bot.mp hr_ne)).subset fun w hw ↦
        Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem w.asIdeal).mpr hw)
  have hfin_s : {w : HeightOneSpectrum (𝓞 M) | s ∈ w.asIdeal}.Finite :=
    (Ideal.finite_factors (I := Ideal.span {s})
      (mt Ideal.span_singleton_eq_bot.mp hs_ne)).subset fun w hw ↦
        Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem w.asIdeal).mpr hw)
  refine (hfin_r.union hfin_s).subset fun w hw ↦ ?_
  by_contra hnot
  rcases not_or.mp hnot with ⟨hr_not, hs_not⟩
  apply hw
  have hval1 : w.valuation M (x : M) = 1 := by
    rw [← hx_div, map_div₀, w.valuation_of_algebraMap, w.valuation_of_algebraMap,
      w.intValuation_eq_one_iff.mpr hr_not, w.intValuation_eq_one_iff.mpr hs_not, div_one]
  have hu1 : w.valuationOfNeZero x = 1 := (w.valuationOfNeZero_eq_one_iff x).mpr hval1
  rw [hu1, toAdd_one]

private lemma smul_pow_units {G M : Type*} [Monoid G] [Monoid M] [MulDistribMulAction G M]
    (g : G) (x : M) (k : ℕ) : g • (x ^ k) = (g • x) ^ k := by
  induction k with
  | zero => rw [pow_zero, smul_one, pow_zero]
  | succ n ih => rw [pow_succ, smul_mul', ih, pow_succ]

private lemma sepSSupKer_triv_kummerCoeff_one {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))} (hTℓ : primeDivisorsSet E ℓ ⊆ T)
    (u : sepSSupKer E T) (x : KummerCoeff E (ℓ ^ 1)) :
    u • x = x := by
  let m := ℓ ^ 1
  have hm_ne : m ≠ 0 := pow_ne_zero 1 hℓ.out.ne_zero
  have _ : NeZero m := ⟨hm_ne⟩
  obtain ⟨ζS, hζS⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure E) m
  let ζ : (SeparableClosure E)ˣ := (hζS.isUnit hm_ne).unit
  have hζ : IsPrimitiveRoot ζ m := IsPrimitiveRoot.coe_units_iff.mp (by simpa [ζ] using hζS)
  have hζ_mem : (((ζ : (SeparableClosure E)ˣ) : SeparableClosure E) : AlgebraicClosure E) ∈
      sSup (unramifiedGenSet E T) := by
    refine kummer_unit_mem_sSup_unramifiedGenSet hTℓ 1 1 ?_
    have hp := congrArg (fun v : (SeparableClosure E)ˣ ↦
      ((v : SeparableClosure E) : AlgebraicClosure E)) hζ.pow_eq_one
    simpa [m] using hp
  have hu_ζ : u.1 • ζ = ζ := (mem_fixedPoints_sepSSupKer_iff ζ).mpr hζ_mem u.1 u.2
  obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_mem_rootsOfUnity x.toMul.2
  apply Additive.toMul.injective
  apply Subtype.ext
  change u.1 • (x.toMul : (SeparableClosure E)ˣ) = x.toMul
  rw [← hk, smul_pow_units, hu_ζ]

private def sSupUnitOfFixedUnitsCoeff {E : Type} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))}
    (b : FixedPoints.addSubgroup (sepSSupKer E T) (UnitsCoeff E)) :
    (↥(sSup (unramifiedGenSet E T)))ˣ :=
  Units.mk0
    ⟨((b.1.toMul : SeparableClosure E) : AlgebraicClosure E),
      (mem_fixedPoints_sepSSupKer_iff b.1.toMul).mp fun g hg ↦
        Additive.toMul.injective (b.2 ⟨g, hg⟩)⟩
    fun h0 ↦
      b.1.toMul.ne_zero
        (Subtype.ext
          (congrArg
            (Subtype.val : ↥(sSup (unramifiedGenSet E T)) → AlgebraicClosure E) h0))

private lemma galois_pow_of_mem_H1ConjInvariants {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))} (hTℓ : primeDivisorsSet E ℓ ⊆ T)
    (hmU : IsUnit ((ℓ ^ 1 : ℕ) : E))
    (b : FixedPoints.addSubgroup (sepSSupKer E T) (UnitsCoeff E))
    (hconj_mem :
      ((kummerShortExact E (ℓ ^ 1) hmU).restrict (sepSSupKer E T)).explicitDelta0 b ∈
        H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T))
    (τ : Gal(AlgebraicClosure E/E)) :
    ∃ u : (↥(sSup (unramifiedGenSet E T)))ˣ,
      τ ((sSupUnitOfFixedUnitsCoeff b : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) =
        ((sSupUnitOfFixedUnitsCoeff b : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) *
          ((u : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) ^ ℓ := by
  let GE := AbsoluteGaloisGroup E
  let NT := sepSSupKer E T
  have _ : NT.Normal := normal_sepSSupKer E T
  let m := ℓ ^ 1
  let KS := kummerShortExact E m hmU
  let g : GE := absoluteGaloisGroupRestrictEquiv E τ
  obtain ⟨β_add, hβ_proj⟩ := unitsCoeffPow_surjective E m hmU b.1
  let β : (SeparableClosure E)ˣ := β_add.toMul
  have hβ_pow : β ^ m = b.1.toMul := by
    have hp := congrArg Additive.toMul hβ_proj
    rwa [toMul_unitsCoeffPow] at hp
  have hb_fix : ∀ g' ∈ NT, g' • b.1.toMul = b.1.toMul := fun g' hg' ↦
    Additive.toMul.injective (b.2 ⟨g', hg'⟩)
  have ha_roots : ∀ u : NT, u.1 • β * β⁻¹ ∈ rootsOfUnity m (SeparableClosure E) := fun u ↦ by
    rw [mem_rootsOfUnity, mul_pow, inv_pow, ← smul_pow_units, hβ_pow,
      hb_fix u.1 u.2, mul_inv_cancel]
  let a_coc : NT → KummerCoeff E m := fun u ↦ Additive.ofMul ⟨u.1 • β * β⁻¹, ha_roots u⟩
  have ha_incl₀ : ∀ u : NT, kummerCoeffIncl E m (a_coc u) = u • β_add - β_add := fun u ↦ by
    apply Additive.toMul.injective
    rw [toMul_kummerCoeffIncl, toMul_sub, div_eq_mul_inv, Subgroup.mk_smul, Additive.toMul_smul]
    rfl
  have ha_incl : ∀ u : NT, (KS.restrict NT).incl (a_coc u) = u • β_add - β_add := fun u ↦ by
    rw [DiscreteShortExact.restrict_incl, kummerShortExact_incl]
    exact ha_incl₀ u
  have hβ_proj' : (KS.restrict NT).proj β_add = b := by
    rw [DiscreteShortExact.restrict_proj, kummerShortExact_proj]
    exact hβ_proj
  have ha_Z1 : a_coc ∈ Z1 NT (KummerCoeff E m) :=
    mem_Z1_of_injective_comp_eq_d0 (KS.restrict NT).incl_injective
      (KS.restrict NT).incl_equivariant ha_incl
  have hc_inv : H1pi NT (KummerCoeff E m) ⟨a_coc, ha_Z1⟩ ∈
      H1ConjInvariants GE (KummerCoeff E m) NT := by
    rw [← (KS.restrict NT).explicitDelta0_apply b hβ_proj' ha_incl]
    exact hconj_mem
  obtain ⟨μ_g, hμ_g⟩ := exists_smul_conj_sub_eq_d0_of_mem_H1ConjInvariants hc_inv g
  let δ_add : UnitsCoeff E := g • β_add - β_add
  have hδ_fix : ∀ u : NT, u.1 • δ_add = δ_add := fun u ↦ by
    have hu0 : d0 NT (KummerCoeff E m) μ_g u = 0 := by
      rw [d0_apply, sepSSupKer_triv_kummerCoeff_one hTℓ u μ_g, sub_self]
    have hconj := congrArg (kummerCoeffIncl E m) ((hμ_g u).trans hu0)
    have hinv_conj : (NT.inverseConjugationHom g u : GE) = g⁻¹ * u.1 * g := by simp
    rw [map_zero, map_sub, kummerCoeffIncl_equivariant, ha_incl₀ (NT.inverseConjugationHom g u),
      ha_incl₀ u, Subgroup.mk_smul, Subgroup.mk_smul, hinv_conj,
      smul_sub, smul_smul, mul_assoc g⁻¹ u.1 g, mul_inv_cancel_left, mul_smul,
      sub_sub_sub_comm] at hconj
    dsimp only [δ_add]
    rw [smul_sub, sub_eq_zero.mp hconj]
  let δ : (SeparableClosure E)ˣ := δ_add.toMul
  have hδ_ET : ((δ : SeparableClosure E) : AlgebraicClosure E) ∈ sSup (unramifiedGenSet E T) :=
    (mem_fixedPoints_sepSSupKer_iff δ).mp fun u hu ↦
      Additive.toMul.injective (hδ_fix ⟨u, hu⟩)
  have hδ_pow : δ ^ ℓ = g • b.1.toMul * (b.1.toMul)⁻¹ := by
    have hp : (unitsCoeffPow E m δ_add).toMul = g • b.1.toMul * (b.1.toMul)⁻¹ := by
      dsimp only [δ_add]
      rw [map_sub, unitsCoeffPow_equivariant, hβ_proj, toMul_sub, div_eq_mul_inv,
        Additive.toMul_smul]
    rw [toMul_unitsCoeffPow] at hp
    simpa [m, δ] using hp
  let uET : (↥(sSup (unramifiedGenSet E T)))ˣ := Units.mk0 ⟨_, hδ_ET⟩ fun h0 ↦
    δ.ne_zero
      (Subtype.ext
        (congrArg (Subtype.val : ↥(sSup (unramifiedGenSet E T)) → AlgebraicClosure E) h0))
  refine ⟨uET, ?_⟩
  have hg_b : ((g (b.1.toMul : SeparableClosure E) : SeparableClosure E) :
      AlgebraicClosure E) = τ ((b.1.toMul : SeparableClosure E) : AlgebraicClosure E) :=
    coe_absoluteGaloisGroupRestrictEquiv_apply E τ (b.1.toMul : SeparableClosure E)
  have hmul : g • b.1.toMul = b.1.toMul * δ ^ ℓ := by
    rw [hδ_pow, mul_comm b.1.toMul, inv_mul_cancel_right]
  have hcoe := congrArg (fun w : (SeparableClosure E)ˣ ↦
    ((w : SeparableClosure E) : AlgebraicClosure E)) hmul
  rw [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass, hg_b,
    Units.val_mul, IntermediateField.coe_mul, Units.val_pow_eq_pow_val,
    IntermediateField.coe_pow] at hcoe
  change τ ((b.1.toMul : SeparableClosure E) : AlgebraicClosure E) =
    ((b.1.toMul : SeparableClosure E) : AlgebraicClosure E) *
      ((δ : SeparableClosure E) : AlgebraicClosure E) ^ ℓ
  exact hcoe

private def unramifiedModEllIdeal {ℓ : ℕ} {E : Type} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))}
    (x : (↥(sSup (unramifiedGenSet E T)))ˣ)
    {M : IntermediateField E (AlgebraicClosure E)} (hM : M ∈ unramifiedGenSet E T)
    (hxM : ((x : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) ∈ M) :
    (Ideal (𝓞 E))⁰ := by
  classical
  have _ : FiniteDimensional E M := (mem_unramifiedGenSet_iff.mp hM).1
  have _ : NumberField M := NumberField.of_module_finite E M
  have _ : Algebra.IsIntegral (𝓞 E) (𝓞 M) := Algebra.IsIntegral.of_finite (𝓞 E) (𝓞 M)
  have _ : FaithfulSMul (𝓞 E) (𝓞 M) := FaithfulSMul.of_field_isFractionRing (𝓞 E) (𝓞 M) E M
  let xM : Mˣ := Units.mk0 ⟨_, hxM⟩ fun h0 ↦
    x.ne_zero (Subtype.ext (congrArg (Subtype.val : M → AlgebraicClosure E) h0))
  have hfin_supp :
      {v : HeightOneSpectrum (𝓞 E) | v ∉ T ∧
        ∃ w : HeightOneSpectrum (𝓞 M), w.under (𝓞 E) = v ∧
          ((-Multiplicative.toAdd (w.valuationOfNeZero xM)) % (ℓ : ℤ)) ≠ 0}.Finite := by
    refine ((finite_primes_valuation_ne_one xM).image (HeightOneSpectrum.under (𝓞 E))).subset ?_
    rintro v ⟨_, w, rfl, hmod⟩
    exact ⟨w, fun h0 ↦ hmod (by rw [h0, neg_zero, Int.zero_emod]), rfl⟩
  let cVal : HeightOneSpectrum (𝓞 E) → ℕ := fun v ↦
    if v ∉ T then
      let w := (HeightOneSpectrum.under_surjective (𝓞 E) (B := 𝓞 M) v).choose
      ((-Multiplicative.toAdd (w.valuationOfNeZero xM)) % (ℓ : ℤ)).toNat
    else 0
  exact
    ⟨∏ u ∈ hfin_supp.toFinset, u.asIdeal ^ cVal u,
      mem_nonZeroDivisors_of_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun u _ ↦ pow_ne_zero (cVal u) u.ne_bot)⟩

private lemma count_unramifiedModEllIdeal {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))}
    (x : (↥(sSup (unramifiedGenSet E T)))ˣ)
    {M : IntermediateField E (AlgebraicClosure E)} (hM : M ∈ unramifiedGenSet E T)
    (hxM : ((x : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) ∈ M)
    (hgal_pow : ∀ τ : Gal(AlgebraicClosure E/E), ∃ u : (↥(sSup (unramifiedGenSet E T)))ˣ,
      τ ((x : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) =
        ((x : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) *
          ((u : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) ^ ℓ)
    {v : HeightOneSpectrum (𝓞 E)} (hv : v ∉ T)
    {M' : IntermediateField E (AlgebraicClosure E)} [NumberField M']
    (hM' : M' ∈ unramifiedGenSet E T) (hle : M ≤ M')
    (Q : HeightOneSpectrum (𝓞 M')) (hQ : Q.under (𝓞 E) = v) :
    (((Associates.mk v.asIdeal).count
      (Associates.mk (unramifiedModEllIdeal (ℓ := ℓ) x hM hxM).1).factors : ℕ) : ℤ) =
      (-Multiplicative.toAdd (Q.valuationOfNeZero (sSupUnitRestrict x (hle hxM)))) % (ℓ : ℤ) := by
  let xM' : M'ˣ := sSupUnitRestrict x (hle hxM)
  classical
  have _ : FiniteDimensional E M := (mem_unramifiedGenSet_iff.mp hM).1
  have _ : NumberField M := NumberField.of_module_finite E M
  have _ : Algebra.IsIntegral (𝓞 E) (𝓞 M) := Algebra.IsIntegral.of_finite (𝓞 E) (𝓞 M)
  have _ : FaithfulSMul (𝓞 E) (𝓞 M) := FaithfulSMul.of_field_isFractionRing (𝓞 E) (𝓞 M) E M
  let xM : Mˣ := Units.mk0 ⟨_, hxM⟩ fun h0 ↦
    x.ne_zero (Subtype.ext (congrArg (Subtype.val : M → AlgebraicClosure E) h0))
  have hfin_supp :
      {v : HeightOneSpectrum (𝓞 E) | v ∉ T ∧
        ∃ w : HeightOneSpectrum (𝓞 M), w.under (𝓞 E) = v ∧
          ((-Multiplicative.toAdd (w.valuationOfNeZero xM)) % (ℓ : ℤ)) ≠ 0}.Finite := by
    refine ((finite_primes_valuation_ne_one xM).image (HeightOneSpectrum.under (𝓞 E))).subset ?_
    rintro u ⟨_, w, rfl, hmod⟩
    exact ⟨w, fun h0 ↦ hmod (by rw [h0, neg_zero, Int.zero_emod]), rfl⟩
  let cVal : HeightOneSpectrum (𝓞 E) → ℕ := fun u ↦
    if u ∉ T then
      let w := (HeightOneSpectrum.under_surjective (𝓞 E) (B := 𝓞 M) u).choose
      ((-Multiplicative.toAdd (w.valuationOfNeZero xM)) % (ℓ : ℤ)).toNat
    else 0
  have hid_eq : (unramifiedModEllIdeal (ℓ := ℓ) x hM hxM).1 =
      ∏ u ∈ hfin_supp.toFinset, u.asIdeal ^ cVal u := rfl
  rw [hid_eq, associates_count_finset_prod]
  let w := (HeightOneSpectrum.under_surjective (𝓞 E) (B := 𝓞 M) v).choose
  have hw : w.under (𝓞 E) = v :=
    (HeightOneSpectrum.under_surjective (𝓞 E) (B := 𝓞 M) v).choose_spec
  have hcVal_v : cVal v = ((-Multiplicative.toAdd (w.valuationOfNeZero xM)) % (ℓ : ℤ)).toNat := by
    dsimp only [cVal]
    simp only [hv, not_false_eq_true, ↓reduceIte]
    rfl
  have hif : (if v ∈ hfin_supp.toFinset then cVal v else 0) = cVal v := by
    by_cases hm : v ∈ hfin_supp.toFinset
    · simp only [hm, ↓reduceIte]
    · simp only [hm, ↓reduceIte, hcVal_v]
      have hmod0 : (-Multiplicative.toAdd (w.valuationOfNeZero xM)) % (ℓ : ℤ) = 0 := by
        by_contra hne
        exact hm (hfin_supp.mem_toFinset.mpr ⟨hv, w, hw, hne⟩)
      rw [hmod0, Int.toNat_zero]
  rw [hif, hcVal_v]
  have hnonneg : 0 ≤ (-Multiplicative.toAdd (w.valuationOfNeZero xM)) % (ℓ : ℤ) :=
    Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
  rw [Int.toNat_of_nonneg hnonneg]
  exact (modEll_ord_eq_across_primes hM hxM hgal_pow hv hM' hle w Q hw hQ).symm

private lemma dvd_valuation_comb_of_span_eq {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))}
    (x₁ x₂ : (↥(sSup (unramifiedGenSet E T)))ˣ)
    {M₁ M₂ : IntermediateField E (AlgebraicClosure E)}
    (hM₁ : M₁ ∈ unramifiedGenSet E T) (hM₂ : M₂ ∈ unramifiedGenSet E T)
    (hx₁ : ((x₁ : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) ∈ M₁)
    (hx₂ : ((x₂ : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) ∈ M₂)
    (hgal₁ : ∀ τ : Gal(AlgebraicClosure E/E), ∃ u : (↥(sSup (unramifiedGenSet E T)))ˣ,
      τ ((x₁ : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) =
        ((x₁ : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) *
          ((u : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) ^ ℓ)
    (hgal₂ : ∀ τ : Gal(AlgebraicClosure E/E), ∃ u : (↥(sSup (unramifiedGenSet E T)))ˣ,
      τ ((x₂ : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) =
        ((x₂ : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) *
          ((u : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) ^ ℓ)
    {a₁ a₂ : 𝓞 E} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hspan_eq : Ideal.span {a₁} * (unramifiedModEllIdeal (ℓ := ℓ) x₁ hM₁ hx₁).1 =
      Ideal.span {a₂} * (unramifiedModEllIdeal (ℓ := ℓ) x₂ hM₂ hx₂).1)
    {M₁₂ : IntermediateField E (AlgebraicClosure E)} [NumberField M₁₂]
    (hM₁₂ : M₁₂ ∈ unramifiedGenSet E T) (hle₁ : M₁ ≤ M₁₂) (hle₂ : M₂ ≤ M₁₂)
    (b₁M b₂M : M₁₂ˣ)
    (hb₁M : (b₁M : M₁₂).1 = ((x₁ : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E))
    (hb₂M : (b₂M : M₁₂).1 = ((x₂ : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E))
    (Q : HeightOneSpectrum (𝓞 M₁₂)) (hQ_not_T : Q.under (𝓞 E) ∉ T) :
    (ℓ : ℤ) ∣ Multiplicative.toAdd (Q.valuationOfNeZero
      (b₁M * b₂M⁻¹ * Units.map (algebraMap E M₁₂).toMonoidHom
        (Units.mk0 (algebraMap (𝓞 E) E a₁)
            ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr ha₁) *
          (Units.mk0 (algebraMap (𝓞 E) E a₂)
            ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr ha₂))⁻¹))) := by
  let u₁ : Eˣ := Units.mk0 (algebraMap (𝓞 E) E a₁)
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr ha₁)
  let u₂ : Eˣ := Units.mk0 (algebraMap (𝓞 E) E a₂)
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr ha₂)
  let v := Q.under (𝓞 E)
  let I₁ := unramifiedModEllIdeal (ℓ := ℓ) x₁ hM₁ hx₁
  let I₂ := unramifiedModEllIdeal (ℓ := ℓ) x₂ hM₂ hx₂
  have hcnt_eq : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a₁} * I₁.1)).factors =
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a₂} * I₂.1)).factors := by
    rw [hspan_eq]
  have hne_s1 : Associates.mk (Ideal.span {a₁}) ≠ 0 := by
    rw [Associates.mk_ne_zero, Ideal.zero_eq_bot]
    exact mt Ideal.span_singleton_eq_bot.mp ha₁
  have hne_s2 : Associates.mk (Ideal.span {a₂}) ≠ 0 := by
    rw [Associates.mk_ne_zero, Ideal.zero_eq_bot]
    exact mt Ideal.span_singleton_eq_bot.mp ha₂
  have hne_i1 : Associates.mk I₁.1 ≠ 0 := by
    rw [Associates.mk_ne_zero, Ideal.zero_eq_bot]
    exact nonZeroDivisors.ne_zero I₁.2
  have hne_i2 : Associates.mk I₂.1 ≠ 0 := by
    rw [Associates.mk_ne_zero, Ideal.zero_eq_bot]
    exact nonZeroDivisors.ne_zero I₂.2
  rw [← Associates.mk_mul_mk, ← Associates.mk_mul_mk,
    Associates.count_mul hne_s1 hne_i1 v.associates_irreducible,
    Associates.count_mul hne_s2 hne_i2 v.associates_irreducible] at hcnt_eq
  have hZ_eq : (((Associates.mk v.asIdeal).count
      (Associates.mk (Ideal.span {a₁})).factors : ℕ) : ℤ) +
      (((Associates.mk v.asIdeal).count (Associates.mk I₁.1).factors : ℕ) : ℤ) =
    (((Associates.mk v.asIdeal).count
      (Associates.mk (Ideal.span {a₂})).factors : ℕ) : ℤ) +
      (((Associates.mk v.asIdeal).count (Associates.mk I₂.1).factors : ℕ) : ℤ) := by
    exact_mod_cast hcnt_eq
  have hb₁_eq : b₁M = Units.mk0 ⟨_, hle₁ hx₁⟩ fun h0 ↦
      x₁.ne_zero (Subtype.ext (congrArg (Subtype.val : M₁₂ → AlgebraicClosure E) h0)) :=
    Units.ext (Subtype.ext hb₁M)
  have hb₂_eq : b₂M = Units.mk0 ⟨_, hle₂ hx₂⟩ fun h0 ↦
      x₂.ne_zero (Subtype.ext (congrArg (Subtype.val : M₁₂ → AlgebraicClosure E) h0)) :=
    Units.ext (Subtype.ext hb₂M)
  have hc₁ : (((Associates.mk v.asIdeal).count (Associates.mk I₁.1).factors : ℕ) : ℤ) =
      (-Multiplicative.toAdd (Q.valuationOfNeZero b₁M)) % (ℓ : ℤ) := by
    rw [hb₁_eq]
    exact count_unramifiedModEllIdeal (ℓ := ℓ) x₁ hM₁ hx₁ hgal₁ hQ_not_T hM₁₂ hle₁ Q rfl
  have hc₂ : (((Associates.mk v.asIdeal).count (Associates.mk I₂.1).factors : ℕ) : ℤ) =
      (-Multiplicative.toAdd (Q.valuationOfNeZero b₂M)) % (ℓ : ℤ) := by
    rw [hb₂_eq]
    exact count_unramifiedModEllIdeal (ℓ := ℓ) x₂ hM₂ hx₂ hgal₂ hQ_not_T hM₁₂ hle₂ Q rfl
  have _ : FiniteDimensional E M₁₂ := (mem_unramifiedGenSet_iff.mp hM₁₂).1
  have _ : Algebra.IsIntegral (𝓞 E) (𝓞 M₁₂) := Algebra.IsIntegral.of_finite (𝓞 E) (𝓞 M₁₂)
  have _ : FaithfulSMul (𝓞 E) (𝓞 M₁₂) :=
    FaithfulSMul.of_field_isFractionRing (𝓞 E) (𝓞 M₁₂) E M₁₂
  have _ : Q.asIdeal.LiesOver v.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp rfl
  have hram : Q.asIdeal.ramificationIdx (𝓞 E) = 1 :=
    ((mem_unramifiedGenSet_iff.mp hM₁₂).2.2 v hQ_not_T).ramificationIdx_eq_one ‹_›
  have hv_lies : Q.valuationOfNeZero (Units.map (algebraMap E M₁₂).toMonoidHom (u₁ * u₂⁻¹)) =
      v.valuationOfNeZero (u₁ * u₂⁻¹) := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq_iff, HeightOneSpectrum.valuationOfNeZero_eq]
    have hl := HeightOneSpectrum.valuation_liesOver M₁₂ v Q ((u₁ * u₂⁻¹ : Eˣ) : E)
    rw [hram, pow_one] at hl
    exact hl.symm
  have huE_val : Multiplicative.toAdd (Q.valuationOfNeZero
      (Units.map (algebraMap E M₁₂).toMonoidHom (u₁ * u₂⁻¹))) =
      (-Multiplicative.toAdd (Q.valuationOfNeZero b₁M)) % (ℓ : ℤ) -
        (-Multiplicative.toAdd (Q.valuationOfNeZero b₂M)) % (ℓ : ℤ) := by
    rw [hv_lies, (v.valuationOfNeZero).map_mul, (v.valuationOfNeZero).map_inv,
      toAdd_mul, toAdd_inv, toAdd_valuation_algebraMap_ne_zero v ha₁,
      toAdd_valuation_algebraMap_ne_zero v ha₂]
    linarith
  let o₁ := Multiplicative.toAdd (Q.valuationOfNeZero b₁M)
  let o₂ := Multiplicative.toAdd (Q.valuationOfNeZero b₂M)
  have htot : Multiplicative.toAdd (Q.valuationOfNeZero
      (b₁M * b₂M⁻¹ * Units.map (algebraMap E M₁₂).toMonoidHom (u₁ * u₂⁻¹))) =
      o₁ - o₂ + ((-o₁) % (ℓ : ℤ)) - ((-o₂) % (ℓ : ℤ)) := by
    rw [(Q.valuationOfNeZero).map_mul, (Q.valuationOfNeZero).map_mul,
      (Q.valuationOfNeZero).map_inv, toAdd_mul, toAdd_mul, toAdd_inv, huE_val]
    ring
  rw [htot]
  have hd1 := Int.mul_ediv_add_emod (-o₁) (ℓ : ℤ)
  have hd2 := Int.mul_ediv_add_emod (-o₂) (ℓ : ℤ)
  refine ⟨(-o₂) / (ℓ : ℤ) - (-o₁) / (ℓ : ℤ), ?_⟩
  linarith

private lemma exists_comb_root_fixed_of_span_eq {ℓ : ℕ} [Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))} (hTℓ : primeDivisorsSet E ℓ ⊆ T)
    (hmU : IsUnit ((ℓ ^ 1 : ℕ) : E))
    (b₁ b₂ : FixedPoints.addSubgroup (sepSSupKer E T) (UnitsCoeff E))
    (hx_gal₁ : ∀ τ : Gal(AlgebraicClosure E/E),
      ∃ u : (↥(sSup (unramifiedGenSet E T)))ˣ,
        τ ((sSupUnitOfFixedUnitsCoeff b₁ : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) =
          ((sSupUnitOfFixedUnitsCoeff b₁ : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) *
            ((u : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) ^ ℓ)
    (hx_gal₂ : ∀ τ : Gal(AlgebraicClosure E/E),
      ∃ u : (↥(sSup (unramifiedGenSet E T)))ˣ,
        τ ((sSupUnitOfFixedUnitsCoeff b₂ : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) =
          ((sSupUnitOfFixedUnitsCoeff b₂ : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) *
            ((u : ↥(sSup (unramifiedGenSet E T))) : AlgebraicClosure E) ^ ℓ)
    {M₁ M₂ : IntermediateField E (AlgebraicClosure E)}
    (hM₁ : M₁ ∈ unramifiedGenSet E T) (hM₂ : M₂ ∈ unramifiedGenSet E T)
    (hx₁ : ((sSupUnitOfFixedUnitsCoeff b₁ : ↥(sSup (unramifiedGenSet E T))) :
      AlgebraicClosure E) ∈ M₁)
    (hx₂ : ((sSupUnitOfFixedUnitsCoeff b₂ : ↥(sSup (unramifiedGenSet E T))) :
      AlgebraicClosure E) ∈ M₂)
    {a₁ a₂ : 𝓞 E} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hspan_eq : Ideal.span {a₁} *
        (unramifiedModEllIdeal (ℓ := ℓ) (sSupUnitOfFixedUnitsCoeff b₁) hM₁ hx₁ : Ideal (𝓞 E)) =
      Ideal.span {a₂} *
        (unramifiedModEllIdeal (ℓ := ℓ) (sSupUnitOfFixedUnitsCoeff b₂) hM₂ hx₂ : Ideal (𝓞 E)))
    (uE : Eˣ)
    (huE : uE = Units.mk0 (algebraMap (𝓞 E) E a₁)
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr ha₁) *
      (Units.mk0 (algebraMap (𝓞 E) E a₂)
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr ha₂))⁻¹)
    (bComb_NT : FixedPoints.addSubgroup (sepSSupKer E T) (UnitsCoeff E))
    (hbComb : (bComb_NT : UnitsCoeff E).toMul =
      b₁.1.toMul * (b₂.1.toMul)⁻¹ *
        Units.map (algebraMap E (SeparableClosure E)).toMonoidHom uE) :
    ∃ β : UnitsCoeff E, unitsCoeffPow E (ℓ ^ 1) β = bComb_NT.1 ∧
      ∀ u : sepSSupKer E T, u • β = β := by
  let M₁₂ : IntermediateField E (AlgebraicClosure E) := M₁ ⊔ M₂
  have hM₁₂ : M₁₂ ∈ unramifiedGenSet E T := sup_mem_unramifiedGenSet hM₁ hM₂
  have _ : FiniteDimensional E M₁₂ := (mem_unramifiedGenSet_iff.mp hM₁₂).1
  have _ : NumberField M₁₂ := NumberField.of_module_finite E M₁₂
  let b₁M : M₁₂ˣ := Units.mk0 ⟨_, (le_sup_left : M₁ ≤ M₁₂) hx₁⟩
    fun h0 ↦ (sSupUnitOfFixedUnitsCoeff b₁).ne_zero
      (Subtype.ext (congrArg (Subtype.val : M₁₂ → AlgebraicClosure E) h0))
  let b₂M : M₁₂ˣ := Units.mk0 ⟨_, (le_sup_right : M₂ ≤ M₁₂) hx₂⟩
    fun h0 ↦ (sSupUnitOfFixedUnitsCoeff b₂).ne_zero
      (Subtype.ext (congrArg (Subtype.val : M₁₂ → AlgebraicClosure E) h0))
  let bComb_M : M₁₂ˣ := b₁M * b₂M⁻¹ * Units.map (algebraMap E M₁₂).toMonoidHom uE
  have hdvd_comb : ∀ Q : HeightOneSpectrum (𝓞 M₁₂), Q.under (𝓞 E) ∉ T →
      (ℓ : ℤ) ∣ Multiplicative.toAdd (Q.valuationOfNeZero bComb_M) := fun Q hQ_not_T ↦ by
    dsimp only [bComb_M]
    rw [huE]
    exact dvd_valuation_comb_of_span_eq (sSupUnitOfFixedUnitsCoeff b₁)
      (sSupUnitOfFixedUnitsCoeff b₂) hM₁ hM₂ hx₁ hx₂ hx_gal₁ hx_gal₂ ha₁ ha₂ hspan_eq hM₁₂
      le_sup_left le_sup_right b₁M b₂M rfl rfl Q hQ_not_T
  obtain ⟨β_comb, hβ_comb_proj⟩ := unitsCoeffPow_surjective E (ℓ ^ 1) hmU bComb_NT.1
  have hβ_comb_pow : (β_comb.toMul : (SeparableClosure E)ˣ) ^ ℓ = bComb_NT.1.toMul := by
    have hp := congrArg Additive.toMul hβ_comb_proj
    rw [toMul_unitsCoeffPow] at hp
    simpa using hp
  have hβ_alg_pow : (((β_comb.toMul : SeparableClosure E) : AlgebraicClosure E)) ^ ℓ =
      ((bComb_M : M₁₂) : AlgebraicClosure E) := by
    have hp : (((β_comb.toMul : SeparableClosure E) : AlgebraicClosure E)) ^ ℓ =
        (((bComb_NT.1.toMul : SeparableClosure E) : AlgebraicClosure E)) := by
      simpa using congrArg (fun w : (SeparableClosure E)ˣ ↦
        ((w : SeparableClosure E) : AlgebraicClosure E)) hβ_comb_pow
    rw [hp]
    change (((bComb_NT : UnitsCoeff E).toMul : SeparableClosure E) : AlgebraicClosure E) =
      ((bComb_M : M₁₂) : AlgebraicClosure E)
    rw [hbComb, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
      IntermediateField.coe_mul, IntermediateField.coe_mul, IntermediateField.coe_inv]
    dsimp only [bComb_M]
    rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
      IntermediateField.coe_mul, IntermediateField.coe_mul, IntermediateField.coe_inv]
    have huE_alg :
        (((Units.map (algebraMap E (SeparableClosure E)).toMonoidHom uE :
          (SeparableClosure E)ˣ) : SeparableClosure E) : AlgebraicClosure E) =
        (((Units.map (algebraMap E M₁₂).toMonoidHom uE : M₁₂ˣ) : M₁₂) : AlgebraicClosure E) := by
      rw [Units.coe_map, Units.coe_map]
      rfl
    rw [huE_alg]
    rfl
  have hβ_in_ET : ((β_comb.toMul : SeparableClosure E) : AlgebraicClosure E) ∈
      sSup (unramifiedGenSet E T) :=
    mem_sSup_of_dvd_valuation hTℓ hM₁₂ bComb_M hdvd_comb hβ_alg_pow
  exact ⟨β_comb, hβ_comb_proj, fun ⟨g, hg⟩ ↦
    Additive.toMul.injective ((mem_fixedPoints_sepSSupKer_iff β_comb.toMul).mpr hβ_in_ET g hg)⟩

private def globalFixedUnitOfFieldUnit {E : Type} [Field E] (uE : Eˣ) :
    FixedPoints.addSubgroup (AbsoluteGaloisGroup E) (UnitsCoeff E) :=
  ⟨Additive.ofMul (Units.map (algebraMap E (SeparableClosure E)).toMonoidHom uE), fun g ↦
    Additive.toMul.injective (Units.ext (g.commutes (uE : E)))⟩

private def kerFixedUnitOfFieldUnit {E : Type} [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E))) (uE : Eˣ) :
    FixedPoints.addSubgroup (sepSSupKer E T) (UnitsCoeff E) :=
  ⟨(globalFixedUnitOfFieldUnit uE).1, fun n ↦ (globalFixedUnitOfFieldUnit uE).2 n.1⟩

private lemma explicitResConj1_explicitDelta0_globalFixedUnit {ℓ : ℕ}
    {E : Type} [Field E] [NumberField E] (T : Set (HeightOneSpectrum (𝓞 E)))
    (hmU : IsUnit ((ℓ ^ 1 : ℕ) : E)) (uE : Eˣ) :
    (explicitResConj1 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T)
        ((kummerShortExact E (ℓ ^ 1) hmU).explicitDelta0 (globalFixedUnitOfFieldUnit uE))).1 =
      ((kummerShortExact E (ℓ ^ 1) hmU).restrict (sepSSupKer E T)).explicitDelta0
        (kerFixedUnitOfFieldUnit T uE) := by
  rw [coe_explicitResConj1, explicitRes1_eq_explicitMap1]
  exact (kummerShortExact E (ℓ ^ 1) hmU).explicitDelta0_naturality
    ((kummerShortExact E (ℓ ^ 1) hmU).restrict (sepSSupKer E T))
    (ContinuousMonoidHom.subgroupSubtype (sepSSupKer E T))
    (AddMonoidHom.id _) (AddMonoidHom.id _) (AddMonoidHom.id _)
    (ContinuousMonoidHom.id_subgroupSubtype_smul _ (sepSSupKer E T))
    (ContinuousMonoidHom.id_subgroupSubtype_smul _ (sepSSupKer E T))
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (globalFixedUnitOfFieldUnit uE) (kerFixedUnitOfFieldUnit T uE) rfl

private lemma explicitDelta0_comb_eq_zero {ℓ : ℕ}
    {E : Type} [Field E] [NumberField E] (T : Set (HeightOneSpectrum (𝓞 E)))
    (hmU : IsUnit ((ℓ ^ 1 : ℕ) : E))
    (bComb : FixedPoints.addSubgroup (sepSSupKer E T) (UnitsCoeff E))
    (β : UnitsCoeff E) (hβ_proj : unitsCoeffPow E (ℓ ^ 1) β = bComb.1)
    (hβ_fixed : ∀ u : sepSSupKer E T, u • β = β) :
    ((kummerShortExact E (ℓ ^ 1) hmU).restrict (sepSSupKer E T)).explicitDelta0 bComb = 0 := by
  have ha0_incl : ∀ u : sepSSupKer E T,
      ((kummerShortExact E (ℓ ^ 1) hmU).restrict (sepSSupKer E T)).incl
        ((0 : Z1 (sepSSupKer E T) (KummerCoeff E (ℓ ^ 1))).1 u) = u • β - β :=
    fun u ↦ by rw [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, hβ_fixed u, sub_self]
  have hβ_proj' : ((kummerShortExact E (ℓ ^ 1) hmU).restrict (sepSSupKer E T)).proj β = bComb := by
    rw [DiscreteShortExact.restrict_proj, kummerShortExact_proj]
    exact hβ_proj
  exact (((kummerShortExact E (ℓ ^ 1) hmU).restrict (sepSSupKer E T)).explicitDelta0_apply
    bComb hβ_proj' ha0_incl).trans (H1pi (sepSSupKer E T) (KummerCoeff E (ℓ ^ 1))).map_zero

private lemma sub_mem_range_explicitResConj1_of_span_eq {ℓ : ℕ} [Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))} (hTℓ : primeDivisorsSet E ℓ ⊆ T)
    (hmU : IsUnit ((ℓ ^ 1 : ℕ) : E))
    (y₁ y₂ : H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T))
    (b₁ b₂ : FixedPoints.addSubgroup (sepSSupKer E T) (UnitsCoeff E))
    (hb₁ : ((kummerShortExact E (ℓ ^ 1) hmU).restrict (sepSSupKer E T)).explicitDelta0 b₁ = y₁.1)
    (hb₂ : ((kummerShortExact E (ℓ ^ 1) hmU).restrict (sepSSupKer E T)).explicitDelta0 b₂ = y₂.1)
    {M₁ M₂ : IntermediateField E (AlgebraicClosure E)}
    (hM₁ : M₁ ∈ unramifiedGenSet E T) (hM₂ : M₂ ∈ unramifiedGenSet E T)
    (hx₁ : ((sSupUnitOfFixedUnitsCoeff b₁ : ↥(sSup (unramifiedGenSet E T))) :
      AlgebraicClosure E) ∈ M₁)
    (hx₂ : ((sSupUnitOfFixedUnitsCoeff b₂ : ↥(sSup (unramifiedGenSet E T))) :
      AlgebraicClosure E) ∈ M₂)
    {a₁ a₂ : 𝓞 E} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hspan_eq : Ideal.span {a₁} *
        (unramifiedModEllIdeal (ℓ := ℓ) (sSupUnitOfFixedUnitsCoeff b₁) hM₁ hx₁ : Ideal (𝓞 E)) =
      Ideal.span {a₂} *
        (unramifiedModEllIdeal (ℓ := ℓ) (sSupUnitOfFixedUnitsCoeff b₂) hM₂ hx₂ : Ideal (𝓞 E))) :
    ∃ x : H1 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)),
      y₁ = y₂ + explicitResConj1 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1))
        (sepSSupKer E T) x := by
  let uE : Eˣ := Units.mk0 (algebraMap (𝓞 E) E a₁)
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr ha₁) *
    (Units.mk0 (algebraMap (𝓞 E) E a₂)
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr ha₂))⁻¹
  have hmem₁ : ((kummerShortExact E (ℓ ^ 1) hmU).restrict (sepSSupKer E T)).explicitDelta0 b₁ ∈
      H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T) :=
    (mem_H1ConjInvariants_iff _ _ _).mpr fun g ↦
      (congrArg (explicitConj1 (sepSSupKer E T) g) hb₁).trans
        (((mem_H1ConjInvariants_iff _ _ _).mp y₁.2 g).trans hb₁.symm)
  have hmem₂ : ((kummerShortExact E (ℓ ^ 1) hmU).restrict (sepSSupKer E T)).explicitDelta0 b₂ ∈
      H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T) :=
    (mem_H1ConjInvariants_iff _ _ _).mpr fun g ↦
      (congrArg (explicitConj1 (sepSSupKer E T) g) hb₂).trans
        (((mem_H1ConjInvariants_iff _ _ _).mp y₂.2 g).trans hb₂.symm)
  have hbComb_coe : ((b₁ - b₂ + kerFixedUnitOfFieldUnit T uE :
      FixedPoints.addSubgroup (sepSSupKer E T) (UnitsCoeff E)) : UnitsCoeff E).toMul =
      b₁.1.toMul * (b₂.1.toMul)⁻¹ *
        Units.map (algebraMap E (SeparableClosure E)).toMonoidHom uE := by
    rw [AddSubgroup.coe_add, AddSubgroup.coe_sub, toMul_add, toMul_sub, div_eq_mul_inv]
    rfl
  obtain ⟨β_comb, hβ_comb_proj, hβ_fixed⟩ := exists_comb_root_fixed_of_span_eq hTℓ hmU b₁ b₂
    (fun τ ↦ galois_pow_of_mem_H1ConjInvariants hTℓ hmU b₁ hmem₁ τ)
    (fun τ ↦ galois_pow_of_mem_H1ConjInvariants hTℓ hmU b₂ hmem₂ τ)
    hM₁ hM₂ hx₁ hx₂ ha₁ ha₂ hspan_eq uE rfl
    (b₁ - b₂ + kerFixedUnitOfFieldUnit T uE) hbComb_coe
  have hδ_comb_zero := explicitDelta0_comb_eq_zero T hmU
    (b₁ - b₂ + kerFixedUnitOfFieldUnit T uE) β_comb hβ_comb_proj hβ_fixed
  have hy_sum_zero : y₁ - y₂ +
      explicitResConj1 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T)
        ((kummerShortExact E (ℓ ^ 1) hmU).explicitDelta0 (globalFixedUnitOfFieldUnit uE)) = 0 := by
    apply Subtype.ext
    have h1 := congrArg (y₁.1 - y₂.1 + ·)
      (explicitResConj1_explicitDelta0_globalFixedUnit T hmU uE)
    have h2 : y₁.1 - y₂.1 +
        ((kummerShortExact E (ℓ ^ 1) hmU).restrict (sepSSupKer E T)).explicitDelta0
          (kerFixedUnitOfFieldUnit T uE) =
        ((kummerShortExact E (ℓ ^ 1) hmU).restrict (sepSSupKer E T)).explicitDelta0 b₁ -
          ((kummerShortExact E (ℓ ^ 1) hmU).restrict (sepSSupKer E T)).explicitDelta0 b₂ +
          ((kummerShortExact E (ℓ ^ 1) hmU).restrict (sepSSupKer E T)).explicitDelta0
            (kerFixedUnitOfFieldUnit T uE) := by
      rw [hb₁, hb₂]
    have h3 := (congrArg
      (· + ((kummerShortExact E (ℓ ^ 1) hmU).restrict (sepSSupKer E T)).explicitDelta0
        (kerFixedUnitOfFieldUnit T uE))
      (((kummerShortExact E (ℓ ^ 1) hmU).restrict (sepSSupKer E T)).explicitDelta0.map_sub
        b₁ b₂).symm).trans
      (((kummerShortExact E (ℓ ^ 1) hmU).restrict (sepSSupKer E T)).explicitDelta0.map_add
        (b₁ - b₂) (kerFixedUnitOfFieldUnit T uE)).symm
    exact h1.trans (h2.trans (h3.trans hδ_comb_zero))
  refine ⟨-(kummerShortExact E (ℓ ^ 1) hmU).explicitDelta0 (globalFixedUnitOfFieldUnit uE), ?_⟩
  have hsub_neg := eq_neg_of_add_eq_zero_left hy_sum_zero
  have hy₁_eq := (sub_eq_iff_eq_add.mp hsub_neg).trans (add_comm _ y₂)
  exact hy₁_eq.trans (congrArg (y₂ + ·)
    (@AddMonoidHom.map_neg _ _ _ (AddSubgroup.toAddGroup _).toSubtractionMonoid
      (explicitResConj1 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T)) _).symm)

private def conjInvariantsUnitLift {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E] (T : Set (HeightOneSpectrum (𝓞 E)))
    (y : H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T)) :
    FixedPoints.addSubgroup (sepSSupKer E T) (UnitsCoeff E) :=
  have hmU : IsUnit ((ℓ ^ 1 : ℕ) : E) :=
    IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (pow_ne_zero 1 hℓ.out.ne_zero))
  have _ : Subsingleton (H1 (sepSSupKer E T) (UnitsCoeff E)) :=
    subsingleton_H1_unitsCoeff_of_isClosed E (sepSSupKer E T) (isClosed_sepSSupKer E T)
  Function.surjInv
    (((kummerShortExact E (ℓ ^ 1) hmU).restrict
      (sepSSupKer E T)).explicitDelta0_surjective_of_subsingleton) y.1

private lemma explicitDelta0_conjInvariantsUnitLift {ℓ : ℕ} [Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E] (T : Set (HeightOneSpectrum (𝓞 E)))
    (hmU : IsUnit ((ℓ ^ 1 : ℕ) : E))
    (y : H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T)) :
    ((kummerShortExact E (ℓ ^ 1) hmU).restrict (sepSSupKer E T)).explicitDelta0
      (conjInvariantsUnitLift T y) = y.1 := by
  have _ : Subsingleton (H1 (sepSSupKer E T) (UnitsCoeff E)) :=
    subsingleton_H1_unitsCoeff_of_isClosed E (sepSSupKer E T) (isClosed_sepSSupKer E T)
  exact Function.surjInv_eq
    (((kummerShortExact E (ℓ ^ 1) hmU).restrict
      (sepSSupKer E T)).explicitDelta0_surjective_of_subsingleton) y.1

private def conjInvariantsModEllIdeal {ℓ : ℕ} [Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E] (T : Set (HeightOneSpectrum (𝓞 E)))
    (y : H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T)) :
    (Ideal (𝓞 E))⁰ :=
  let u := sSupUnitOfFixedUnitsCoeff (conjInvariantsUnitLift T y)
  let hEx := exists_mem_unramifiedGenSet_of_mem_sSup u.1.2
  unramifiedModEllIdeal (ℓ := ℓ) u (Classical.choose_spec hEx).1 (Classical.choose_spec hEx).2

private lemma exists_res_of_classGroup_mk0_conjInvariantsModEllIdeal_eq {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))} (hTℓ : primeDivisorsSet E ℓ ⊆ T)
    (y₁ y₂ : H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T))
    (heq : ClassGroup.mk0 (conjInvariantsModEllIdeal T y₁) =
      ClassGroup.mk0 (conjInvariantsModEllIdeal T y₂)) :
    ∃ x : H1 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)),
      y₁ = y₂ + explicitResConj1 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1))
        (sepSSupKer E T) x := by
  obtain ⟨a₁, a₂, ha₁, ha₂, hspan_eq⟩ := ClassGroup.mk0_eq_mk0_iff.mp heq
  have hmU : IsUnit ((ℓ ^ 1 : ℕ) : E) :=
    IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (pow_ne_zero 1 hℓ.out.ne_zero))
  exact sub_mem_range_explicitResConj1_of_span_eq hTℓ hmU y₁ y₂
    (conjInvariantsUnitLift T y₁) (conjInvariantsUnitLift T y₂)
    (explicitDelta0_conjInvariantsUnitLift T hmU y₁)
    (explicitDelta0_conjInvariantsUnitLift T hmU y₂)
    (Classical.choose_spec (exists_mem_unramifiedGenSet_of_mem_sSup
      (sSupUnitOfFixedUnitsCoeff (conjInvariantsUnitLift T y₁)).1.2)).1
    (Classical.choose_spec (exists_mem_unramifiedGenSet_of_mem_sSup
      (sSupUnitOfFixedUnitsCoeff (conjInvariantsUnitLift T y₂)).1.2)).1
    (Classical.choose_spec (exists_mem_unramifiedGenSet_of_mem_sSup
      (sSupUnitOfFixedUnitsCoeff (conjInvariantsUnitLift T y₁)).1.2)).2
    (Classical.choose_spec (exists_mem_unramifiedGenSet_of_mem_sSup
      (sSupUnitOfFixedUnitsCoeff (conjInvariantsUnitLift T y₂)).1.2)).2
    ha₁ ha₂ hspan_eq

private def kerTransgressionPreimage {ℓ : ℕ} {E : Type} [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E)))
    (z : (explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T)).ker) :
    H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T) :=
  Classical.choose
    ((SetLike.ext_iff.mp
      (fiveTerm_exact_H2Q (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T)
        (isClosed_sepSSupKer E T)) z.1).mpr z.2)

private lemma transgression_kerTransgressionPreimage {ℓ : ℕ} {E : Type} [Field E] [NumberField E]
    (T : Set (HeightOneSpectrum (𝓞 E)))
    (z : (explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T)).ker) :
    transgression (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T)
        (isClosed_sepSSupKer E T) (kerTransgressionPreimage T z) = z.1 :=
  Classical.choose_spec
    ((SetLike.ext_iff.mp
      (fiveTerm_exact_H2Q (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T)
        (isClosed_sepSSupKer E T)) z.1).mpr z.2)

/-- Finiteness of the kernel of `explicitInfl2` on `KummerCoeff E (ℓ ^ 1)` via injection into the
finite ideal class group `ClassGroup (𝓞 E)` along five-term transgression preimages. -/
theorem finite_ker_explicitInfl2_sepSSupKer {ℓ : ℕ} [Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))} (hTℓ : primeDivisorsSet E ℓ ⊆ T) :
    Finite (explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1))
      (sepSSupKer E T)).ker := by
  have _ : Finite (ClassGroup (𝓞 E)) := inferInstance
  refine Finite.of_injective
    (fun z ↦ ClassGroup.mk0 (conjInvariantsModEllIdeal T (kerTransgressionPreimage T z)))
    fun z₁ z₂ heq ↦ ?_
  obtain ⟨x, hy_eq⟩ := exists_res_of_classGroup_mk0_conjInvariantsModEllIdeal_eq hTℓ
    (kerTransgressionPreimage T z₁) (kerTransgressionPreimage T z₂) heq
  let tg := transgression (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T)
    (isClosed_sepSSupKer E T)
  have htg_eq : tg (kerTransgressionPreimage T z₁) = tg (kerTransgressionPreimage T z₂) := by
    have h1 := congrArg tg hy_eq
    have h2 := tg.map_add (kerTransgressionPreimage T z₂)
      (explicitResConj1 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T) x)
    have h3 := transgression_explicitResConj1 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1))
      (sepSSupKer E T) (isClosed_sepSSupKer E T) x
    exact h1.trans (h2.trans ((congrArg (tg (kerTransgressionPreimage T z₂) + ·) h3).trans
      (add_zero _)))
  exact Subtype.ext
    ((transgression_kerTransgressionPreimage T z₁).symm.trans
      (htg_eq.trans (transgression_kerTransgressionPreimage T z₂)))

private def modPowOneEquivFixedSSup {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type u} [Field E] [NumberField E] {T : Set (HeightOneSpectrum (𝓞 E))}
    (hTℓ : primeDivisorsSet E ℓ ⊆ T) (n : ℕ)
    {ζ : (SeparableClosure E)ˣ} (hζ : IsPrimitiveRoot ζ (ℓ ^ n)) :
    ModPowTateTwist (sSupCyclotomicChar ℓ E T hTℓ) 1 n ≃+
      FixedPoints.addSubgroup (sepSSupKer E T) (KummerCoeff E (ℓ ^ n)) := by
  have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  let eZ : ZMod (ℓ ^ n) ≃+ KummerCoeff E (ℓ ^ n) := hζ.zmodEquivRootsOfUnity
  have hfix_all : ∀ y : KummerCoeff E (ℓ ^ n),
      y ∈ FixedPoints.addSubgroup (sepSSupKer E T) (KummerCoeff E (ℓ ^ n)) := fun y ⟨g, hg⟩ ↦ by
    let u : (SeparableClosure E)ˣ := (y.toMul : (SeparableClosure E)ˣ)
    have hu_pow : ((u : SeparableClosure E) : AlgebraicClosure E) ^ (ℓ ^ n) = 1 := by
      have hm := (mem_rootsOfUnity (ℓ ^ n) u).mp y.toMul.2
      exact (congrArg (fun v : (SeparableClosure E)ˣ ↦
        ((v : SeparableClosure E) : AlgebraicClosure E)) hm).trans rfl
    have hu_mem : ((u : SeparableClosure E) : AlgebraicClosure E) ∈ sSup (unramifiedGenSet E T) :=
      kummer_unit_mem_sSup_unramifiedGenSet hTℓ n 1 (by simpa using hu_pow)
    have hgu := (mem_fixedPoints_sepSSupKer_iff u).mpr hu_mem g hg
    exact Additive.toMul.injective (Subtype.ext hgu)
  exact
    { toFun := fun x ↦ ⟨eZ x.val, hfix_all (eZ x.val)⟩
      invFun := fun y ↦ ⟨eZ.symm y.1⟩
      left_inv := fun x ↦ ModPowTateTwist.ext (eZ.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (eZ.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add eZ x.val y.val) }

private theorem modPowOneEquivFixedSSup_smul {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {E : Type u} [Field E] [NumberField E] {T : Set (HeightOneSpectrum (𝓞 E))}
    (hTℓ : primeDivisorsSet E ℓ ⊆ T) (n : ℕ)
    {ζ : (SeparableClosure E)ˣ} (hζ : IsPrimitiveRoot ζ (ℓ ^ n))
    (q : AbsoluteGaloisGroup E ⧸ sepSSupKer E T)
    (x : ModPowTateTwist (sSupCyclotomicChar ℓ E T hTℓ) 1 n) :
    modPowOneEquivFixedSSup hTℓ n hζ (sepQuotEquivSSup E T q • x) =
      q • modPowOneEquivFixedSSup hTℓ n hζ x := by
  have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  induction q using QuotientGroup.induction_on with
  | H g =>
    apply Subtype.ext
    rw [coe_quotient_smul_fixedPoints_addSubgroup, sepQuotEquivSSup_mk, sepToSSupHom_apply]
    let σ : Field.absoluteGaloisGroup E := (absoluteGaloisGroupRestrictEquiv E).symm g
    change hζ.zmodEquivRootsOfUnity
        ((AlgEquiv.restrictNormalHom ↥(sSup (unramifiedGenSet E T))
          (σ : Gal(AlgebraicClosure E/E)) • x).val) =
      g • hζ.zmodEquivRootsOfUnity x.val
    have hval_smul : (AlgEquiv.restrictNormalHom ↥(sSup (unramifiedGenSet E T))
        (σ : Gal(AlgebraicClosure E/E)) • x).val =
        PadicInt.toZModPow n (localCyclotomicCharacter ℓ E σ : ℤ_[ℓ]) * x.val := by
      rw [ModPowTateTwist.val_smul, charScalar_apply, charPow_one,
        sSupCyclotomicChar_restrictNormal ℓ E T hTℓ σ]
    rw [hval_smul]
    refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
    let c : ZMod (ℓ ^ n) := PadicInt.toZModPow n (localCyclotomicCharacter ℓ E σ : ℤ_[ℓ])
    let xv : ℕ := x.val.val
    have hmul_cast : ((c.val * xv : ℕ) : ZMod (ℓ ^ n)) = c * x.val := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val c, ZMod.natCast_zmod_val x.val]
    have hx_cast : (xv : ZMod (ℓ ^ n)) = x.val := ZMod.natCast_zmod_val x.val
    have hlhs :
        (((hζ.zmodEquivRootsOfUnity (c * x.val)).toMul : (SeparableClosure E)ˣ) :
          SeparableClosure E) =
        ((ζ ^ (c.val * xv) : (SeparableClosure E)ˣ) : SeparableClosure E) := by
      rw [← hmul_cast, IsPrimitiveRoot.coe_zmodEquivRootsOfUnity_apply_natCast]
    have hrhs : (((hζ.zmodEquivRootsOfUnity x.val).toMul : (SeparableClosure E)ˣ) :
        SeparableClosure E) = ((ζ ^ xv : (SeparableClosure E)ˣ) : SeparableClosure E) := by
      rw [← hx_cast, IsPrimitiveRoot.coe_zmodEquivRootsOfUnity_apply_natCast]
    change (((hζ.zmodEquivRootsOfUnity (c * x.val)).toMul : (SeparableClosure E)ˣ) :
        SeparableClosure E) =
      g (((hζ.zmodEquivRootsOfUnity x.val).toMul : (SeparableClosure E)ˣ) : SeparableClosure E)
    rw [hlhs, hrhs, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, pow_mul]
    congr 1
    apply Subtype.ext
    let σG : Gal(AlgebraicClosure E/E) := σ
    have hg_ζ : (g (ζ : SeparableClosure E) : AlgebraicClosure E) =
        σG ((ζ : SeparableClosure E) : AlgebraicClosure E) :=
      (absoluteGaloisGroupRestrictEquiv_symm_apply_coe E g (ζ : SeparableClosure E)).symm
    have hζ_alg_pow : (((ζ : SeparableClosure E) : AlgebraicClosure E)) ^ (ℓ ^ n) = 1 := by
      have hp := congrArg (fun u : (SeparableClosure E)ˣ ↦
        ((u : SeparableClosure E) : AlgebraicClosure E)) hζ.pow_eq_one
      simpa using hp
    have hspec := cyclotomicCharacter.spec ℓ σG.toRingEquiv
      ((ζ : SeparableClosure E) : AlgebraicClosure E) hζ_alg_pow
    rw [← localCyclotomicCharacter_apply] at hspec
    change (((ζ : SeparableClosure E) : AlgebraicClosure E)) ^ c.val =
      (g (ζ : SeparableClosure E) : AlgebraicClosure E)
    rw [hg_ζ]
    exact hspec.symm

/-- **Unconditional Finiteness of `H²(G_{E, T}, (ℤ/ℓℤ)(1))` over `Type 0` Number Fields**:
combining `finite_ker_explicitInfl2_sepSSupKer` and `finite_range_explicitInfl2_sepSSupKer` proves
finiteness of `H2 Gal(↥(sSup (unramifiedGenSet E T))/E) (ModPowTateTwist χ 1 1)`. -/
theorem finite_h2_modPowTateTwist_one_sSup_typeZero (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    {E : Type} [Field E] [NumberField E]
    {T : Set (HeightOneSpectrum (𝓞 E))} (hTfin : T.Finite)
    (hTℓ : primeDivisorsSet E ℓ ⊆ T) :
    Finite (H2 Gal(↥(sSup (unramifiedGenSet E T))/E)
      (ModPowTateTwist (sSupCyclotomicChar ℓ E T hTℓ) 1 1)) := by
  have hm_ne : ℓ ^ 1 ≠ 0 := pow_ne_zero 1 hℓ.out.ne_zero
  obtain ⟨ζS, hζS⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure E) (ℓ ^ 1)
  let ζ : (SeparableClosure E)ˣ := (hζS.isUnit hm_ne).unit
  have hζ : IsPrimitiveRoot ζ (ℓ ^ 1) := IsPrimitiveRoot.coe_units_iff.mp (by simpa [ζ] using hζS)
  let infl := explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E (ℓ ^ 1)) (sepSSupKer E T)
  have hfin_ker : Finite infl.ker := finite_ker_explicitInfl2_sepSSupKer hTℓ
  have _ : Finite infl.rangeRestrict.ker := (AddMonoidHom.ker_rangeRestrict infl).symm ▸ hfin_ker
  have _ : Finite infl.range := finite_range_explicitInfl2_sepSSupKer hTfin hTℓ 1
  have hfin_quot : Finite (H2 (AbsoluteGaloisGroup E ⧸ sepSSupKer E T)
      (FixedPoints.addSubgroup (sepSSupKer E T) (KummerCoeff E (ℓ ^ 1)))) :=
    finite_of_ker_and_codomain infl.rangeRestrict
  let eH2 := explicitMap2Equiv
    Gal(↥(sSup (unramifiedGenSet E T))/E)
    (ModPowTateTwist (sSupCyclotomicChar ℓ E T hTℓ) 1 1)
    (AbsoluteGaloisGroup E ⧸ sepSSupKer E T)
    (FixedPoints.addSubgroup (sepSSupKer E T) (KummerCoeff E (ℓ ^ 1)))
    (sepQuotEquivSSup E T)
    (modPowOneEquivFixedSSup hTℓ 1 hζ)
    continuous_of_discreteTopology continuous_of_discreteTopology
    (modPowOneEquivFixedSSup_smul hTℓ 1 hζ)
  exact @Finite.of_equiv _ _ hfin_quot eH2.symm.toEquiv

/-- **Unconditional Twist-One Mod-`ℓⁿ` Étale `H²` Finiteness in Arbitrary Universe `Type u`**:
for every prime `ℓ`, number field `F : Type u`, finite set `S ⊇ primeDivisorsSet F ℓ`, and level
`n : ℕ`, `H2 Gal(↥(sSup (unramifiedGenSet F S))/F) (ModPowTateTwist χ 1 n)` is finite. -/
theorem finite_h2_modPowTateTwist_one_sSup (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite) (hSℓ : primeDivisorsSet F ℓ ⊆ S)
    (n : ℕ) :
    Finite (H2 Gal(↥(sSup (unramifiedGenSet F S))/F)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F S hSℓ) 1 n)) := by
  obtain ⟨F₀, _, _, ⟨e⟩⟩ := exists_small_numberField_equiv F
  let S₀ := heightOneSpectrumEquivOfFieldEquiv e.symm '' S
  have hSfin₀ : S₀.Finite := hSfin.image _
  have hSℓ₀ : primeDivisorsSet F₀ ℓ ⊆ S₀ := by
    rw [← image_primeDivisorsSet_heightOneSpectrumEquiv e.symm ℓ]
    exact Set.image_mono hSℓ
  have hfin₁ : Finite (H2 Gal(↥(sSup (unramifiedGenSet F₀ S₀))/F₀)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F₀ S₀ hSℓ₀) 1 1)) :=
    finite_h2_modPowTateTwist_one_sSup_typeZero ℓ hSfin₀ hSℓ₀
  have hfin₀ : Finite (H2 Gal(↥(sSup (unramifiedGenSet F₀ S₀))/F₀)
      (ModPowTateTwist (sSupCyclotomicChar ℓ F₀ S₀ hSℓ₀) 1 n)) :=
    finite_h2_modPowTateTwist_of_finite_modPrime _ 1 hfin₁ n
  exact @Finite.of_equiv _ _ hfin₀ (h2ModPowEquivOfFieldEquiv e.symm S hSℓ 1 n).symm.toEquiv

/-- Concrete rational cubic ground witness (`F = ℚ`, `ℓ = 3`, `r = 1`): `primeDivisorsSet ℚ 3` is
nonempty and finite, and every level-`n` cohomology group `H²(G_{ℚ, S₃}, (ℤ/3ⁿℤ)(1))` is finite. -/
theorem rat_three_primeDivisors_and_finite_h2_one :
    (primeDivisorsSet ℚ 3).Nonempty ∧ (primeDivisorsSet ℚ 3).Finite ∧
      ∀ n : ℕ, Finite (H2 Gal(↥(sSup (unramifiedGenSet ℚ (primeDivisorsSet ℚ 3)))/ℚ)
        (ModPowTateTwist (sSupCyclotomicChar 3 ℚ (primeDivisorsSet ℚ 3) Set.Subset.rfl) 1 n)) := by
  obtain ⟨hne, hfin⟩ := nonempty_and_finite_primeDivisorsSet ℚ 3
  exact ⟨hne, hfin, fun n ↦ finite_h2_modPowTateTwist_one_sSup 3 hfin Set.Subset.rfl n⟩

end KummerTwistOne

end PaperLib.NumberTheory.Iwasawa.KummerBrauerFiniteness
