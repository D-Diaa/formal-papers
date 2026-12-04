module

public import PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocusEnlargement

import PaperLib.NumberTheory.GaloisCohomology.CharacterExactness
import PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.GlobalSecondFiniteness
import PaperLib.NumberTheory.Iwasawa.EtaleSelmer.KummerBrauerDescent
import PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
import Mathlib.FieldTheory.Normal.Closure
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.FiniteIndex
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Quotient
import TauCeti.RepresentationTheory.Homological.ContCohomology.ConnectingMapComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Duality.Basic

/-!
# Finite-Level Poitou–Tate Shafarevich Cardinality Bound

For an odd prime $\ell \ne 2$, an algebraic number field $F : \mathrm{Type}$, a finite set
$S \supseteq S_\ell(F)$ of height-one prime ideals of $\mathcal{O}_F$, a torsion level
$n \in \mathbb{N}$, and an integer weight $i \in \mathbb{Z}$, this module establishes under
standard Lean axioms (`0` megatheorems) the finite-level Poitou–Tate Shafarevich cardinality
inequality
$$\#\Sha^1(\mathcal{O}_{F, S}, (\mathbb{Z}/\ell^n\mathbb{Z})(1 - i)) \le
  \# H^2_{\mathrm{cont}}(G_{F, S}, (\mathbb{Z}/\ell^n\mathbb{Z})(i))$$
(`card_modSha_le`), via simultaneous finite Galois layer trivialization, coinduced Mackey–Brauer
cup-product reciprocity, $\mathrm{cd}_\ell(G_{F, S}) \le 2$ dual $H^2$ surjectivity, and
Pontryagin character cardinality, together with an unconditional closed $3$-adic vanishing
realization over $\mathbb{Q}$ across all levels $n \in \mathbb{N}$ (`ratThree_modSha_subsingleton`).

## Main declarations

* `NumberTheory.Iwasawa.SouleGaloisReduction.ModularShaDuality.card_modSha_le`
* `NumberTheory.Iwasawa.SouleGaloisReduction.ModularShaDuality.ratThree_modSha_subsingleton`
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField NumberField
open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology ValuativeRel
open PaperLib.NumberTheory.Iwasawa PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.TransgressionClassGroup
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.GlobalSecondFiniteness
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
open PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ShrinkTameControl
open PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocusEnlargement
open scoped AdicCompletionExtension BigOperators PaperLib.NumberTheory.Iwasawa
  PaperLib.NumberTheory.Iwasawa.EtaleSelmer NumberField
open scoped PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
open scoped PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.TransgressionClassGroup
open scoped PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
open scoped PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ShrinkTameControl
open scoped PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocusEnlargement Pointwise Topology

namespace PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ModularShaDuality

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex
attribute [local instance]
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instAddCommGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instTopologicalSpace
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDiscreteTopology
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instIsTopologicalAddGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instFinite
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSubsingletonZero
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instModulePadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDistribMulActionG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulCommClassGPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulG
/-! ### 1. Finite-Level Poitou–Tate Shafarevich Cardinality Bound -/

section FiniteLevelPoitouTate

private theorem finite_h2_modPadic {ℓ : ℕ} [Fact ℓ.Prime] (F : Type) [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite) (hSℓ : primesAboveSet F ℓ ⊆ S)
    (n : ℕ) (i : ℤ) :
    Finite (H2 (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n i)) := by
  let G := unramifiedOutsideGaloisGroup F S
  let χ := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
  have hfin_pow : Finite (H2 G (ModPowTateTwist χ i n)) :=
    finite_h2_modPow_of_eq_sSup ℓ hSfin hSℓ (Iwasawa.unramifiedOutsideMaximalField_def F S) χ i n
  let eCoeff : ModPowTateTwist χ i n ≃+ ModPadicTateTwist χ n i :=
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eH2 := explicitCoeff2Equiv G (ModPowTateTwist χ i n) eCoeff
    continuous_of_discreteTopology continuous_of_discreteTopology fun g x ↦
      ModPadicTateTwist.ext <| by
        change (⟨(g • x).val⟩ : ModPadicTateTwist χ n i).val =
          (g • (⟨x.val⟩ : ModPadicTateTwist χ n i)).val
        rw [ModPowTateTwist.val_smul, ModPadicTateTwist.val_smul, charScalar_apply, charPow_apply]
  exact @Finite.of_equiv _ _ hfin_pow eH2.toEquiv

private theorem exists_uniform_galois_layer {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (F : Type) [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSfin : S.Finite) (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ) :
    ∃ (E : IntermediateField F ↥(unramifiedOutsideMaximalField F S)),
      FiniteDimensional F E ∧ IsGalois F E ∧
      (∀ w : E.fixingSubgroup,
        (((unramifiedOutsideCyclotomicChar ℓ F S hSℓ w : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) = 1) ∧
      (∀ (x : unramifiedOutsideModTateShafarevich ℓ F S hSℓ n (1 - i))
        (w : E.fixingSubgroup), (Quotient.out x.1).1 w = 0) := by
  let G := unramifiedOutsideGaloisGroup F S
  let χ := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
  let A := ModPadicTateTwist χ n (1 - i)
  let ShaMod := unramifiedOutsideModTateShafarevich ℓ F S hSℓ n (1 - i)
  have _ : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  have _ : Finite (H1 G A) := finite_H1_modPadicTateTwist ℓ hSfin hSℓ n (1 - i)
  have _ : Finite ShaMod := Subtype.finite
  let Φ : G → (ShaMod → A) × ModPadicTateTwist χ n 1 :=
    fun g ↦ (fun x ↦ (Quotient.out x.1).1 g, g • (⟨1⟩ : ModPadicTateTwist χ n 1))
  have hΦ_cont : Continuous Φ :=
    (continuous_pi fun x ↦ (mem_Z1_iff.mp (Quotient.out x.1).2).1).prodMk
      (continuous_id.smul continuous_const)
  have hΦ_one : Φ 1 = (0, ⟨1⟩) := Prod.ext (funext fun x ↦ by
    have hd := ((mem_Z1_iff.mp (Quotient.out x.1).2).2 1 1).trans (add_comm _ _)
    rw [mul_one, one_smul] at hd
    exact add_eq_left.mp hd.symm) (one_smul G _)
  have hnhds : {g : G | Φ g = (0, ⟨1⟩)} ∈ 𝓝 (1 : G) :=
    ((isOpen_discrete ({(0, (⟨1⟩ : ModPadicTateTwist χ n 1))} : Set _)).preimage hΦ_cont).mem_nhds
      hΦ_one
  rw [krullTopology_mem_nhds_one_iff] at hnhds
  obtain ⟨E₀, hfd₀, hE₀_sub⟩ := hnhds
  let _ := hfd₀
  let E := IntermediateField.normalClosure F E₀ ↥(unramifiedOutsideMaximalField F S)
  have hfd : FiniteDimensional F E :=
    normalClosure.is_finiteDimensional F E₀ ↥(unramifiedOutsideMaximalField F S)
  have hgal : IsGalois F E :=
    { to_isSeparable := Algebra.IsSeparable.of_integral F E
      to_normal := normalClosure.normal F E₀ ↥(unramifiedOutsideMaximalField F S) }
  have hle : E₀ ≤ E := IntermediateField.le_normalClosure E₀
  refine ⟨E, hfd, hgal, fun w ↦ ?_, fun x w ↦ ?_⟩
  · have hw := congrArg (fun p : (ShaMod → A) × ModPadicTateTwist χ n 1 ↦ p.2.val)
      (hE₀_sub (IntermediateField.fixingSubgroup_antitone hle w.2))
    dsimp only [Φ] at hw
    rwa [ModPadicTateTwist.val_smul, zpow_one, mul_one] at hw
  · exact congrFun (congrArg Prod.fst
      (hE₀_sub (IntermediateField.fixingSubgroup_antitone hle w.2))) x

private theorem surjective_dual_proj_h2 {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (F : Type) [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ)
    (W : Subgroup (unramifiedOutsideGaloisGroup F S)) [W.FiniteIndex] :
    let G := unramifiedOutsideGaloisGroup F S
    let A := ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i)
    let N := SClosureRootsAdd F S (ℓ ^ n)
    let sesDual := (coindShortExact G W A).dual N
      (precomp_coindShortExact_inclDistribMulActionHom_surjective G W A)
    Function.Surjective
      (explicitCoeff2 G (InternalHom G (DiscreteCoind G W A) N)
        sesDual.projDistribMulActionHom continuous_of_discreteTopology) := by
  intro G A N sesDual
  have hcd := cohomologicalDimensionAt_unramifiedOutsideGaloisGroup_le_two hℓ2 F S hSℓ
  have _ : Finite N := Finite.of_equiv _ (modPadicTateTwistEquivSClosureRoots F S hSℓ n).toEquiv
  have _ : Finite (InternalHom G (CoindQuotient G W A) N) :=
    Finite.of_injective (fun φ : InternalHom G (CoindQuotient G W A) N ↦ ⇑φ.toAddMonoidHom)
      (fun _ _ h ↦ InternalHom.ext (DFunLike.coe_injective h))
  have hPGroup : IsAddPGroup ℓ (InternalHom G (CoindQuotient G W A) N) := fun φ ↦
    ⟨n, InternalHom.ext <| AddMonoidHom.ext fun c ↦ by
      rw [InternalHom.toAddMonoidHom_nsmul, InternalHom.toAddMonoidHom_zero,
        AddMonoidHom.nsmul_apply, AddMonoidHom.zero_apply]
      exact SClosureRootsAdd.nsmul_self_eq_zero (φ.toAddMonoidHom c)⟩
  have _ : Subsingleton
      (continuousCohomology 3 (ofDiscreteModule ℤ G (InternalHom G (CoindQuotient G W A) N))) :=
    (TauCeti.cohomologicalDimensionAt_le_iff_forall_finite hℓ.out.ne_zero 2).1 hcd
      (InternalHom G (CoindQuotient G W A) N) hPGroup 3 (by decide)
  exact sesDual.explicitCoeff2_proj_surjective_of_subsingleton

private def stdLocalSepMap (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F) :=
  let h := exists_algClosure_lift_map (algebraMap F (v.adicCompletion F))
  let j_map := Classical.choose h
  have hj_alg := (Classical.choose_spec h).1
  { toRingHom := (sepEquivAlgClosure (v.adicCompletion F)).symm.toRingHom.comp
      (j_map.comp (sepEquivAlgClosure F).toRingHom)
    commutes' := fun c ↦ Subtype.ext (hj_alg c) }

private theorem localOutsideHom_stdLocalSepMap_eq (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (v : HeightOneSpectrum (𝓞 F))
    (h : AbsoluteGaloisGroup (v.adicCompletion F)) :
    (absToOutsideHom F S).comp (absoluteGaloisGroupMap (stdLocalSepMap F v)) h =
      unramifiedOutsideMk F S (Field.absoluteGaloisGroup.map
        (algebraMap F (v.adicCompletion F))
        ((absoluteGaloisGroupRestrictEquiv (v.adicCompletion F)).symm h)) := by
  let hex := exists_algClosure_lift_map (algebraMap F (v.adicCompletion F))
  let j_map := Classical.choose hex
  have hj_comm := (Classical.choose_spec hex).2
  change unramifiedOutsideMk F S ((absoluteGaloisGroupRestrictEquiv F).symm
    (absoluteGaloisGroupMap (stdLocalSepMap F v) h)) = _
  refine congrArg (unramifiedOutsideMk F S) (AlgEquiv.ext fun x ↦ j_map.injective ?_)
  have h1 := hj_comm ((absoluteGaloisGroupRestrictEquiv (v.adicCompletion F)).symm h) x
  let xSep : SeparableClosure F := (sepEquivAlgClosure F).symm x
  have ha1 := absoluteGaloisGroupRestrictEquiv_symm_apply_coe F
    (absoluteGaloisGroupMap (stdLocalSepMap F v) h) xSep
  have hτ_val : ((stdLocalSepMap F v (absoluteGaloisGroupMap (stdLocalSepMap F v) h xSep) :
      SeparableClosure (v.adicCompletion F)) : AlgebraicClosure (v.adicCompletion F)) =
      j_map ((absoluteGaloisGroupMap (stdLocalSepMap F v) h xSep : SeparableClosure F) :
        AlgebraicClosure F) := rfl
  have ha2 := congrArg Subtype.val
    (absoluteGaloisGroupMap_commutes (stdLocalSepMap F v) h xSep)
  have ha3 := absoluteGaloisGroupRestrictEquiv_symm_apply_coe (v.adicCompletion F) h
    (stdLocalSepMap F v xSep)
  exact ((congrArg j_map ha1).trans (hτ_val.symm.trans (ha2.trans ha3.symm))).trans h1.symm

private def compatLiftSubgroup {ℓ : ℕ} [Fact ℓ.Prime] (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ)
    (W : Subgroup (unramifiedOutsideGaloisGroup F S)) :
    AddSubgroup
      (H0 (unramifiedOutsideGaloisGroup F S)
        (CoindQuotient (unramifiedOutsideGaloisGroup F S) W
          (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))) ×
      (∀ v : S, H0 (localOutsideRange S (stdLocalSepMap F v.1))
        (DiscreteCoind (unramifiedOutsideGaloisGroup F S) W
          (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))))) where
  carrier := {p |
    (∀ v : S, (coindShortExact (unramifiedOutsideGaloisGroup F S) W
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))).proj
        (p.2 v).1 = p.1.1) ∧
    (coindShortExact (unramifiedOutsideGaloisGroup F S) W
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))).explicitDelta0
        p.1 ∈ unramifiedOutsideModTateShafarevich ℓ F S hSℓ n (1 - i)}
  zero_mem' := ⟨fun _ ↦ map_zero _, by
    change (coindShortExact (unramifiedOutsideGaloisGroup F S) W
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))).explicitDelta0 0 ∈
        _
    rw [map_zero]
    exact zero_mem _⟩
  add_mem' {p q} hp hq := ⟨fun v ↦ by
      change (coindShortExact (unramifiedOutsideGaloisGroup F S) W
        (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))).proj
          ((p.2 v).1 + (q.2 v).1) = p.1.1 + q.1.1
      rw [map_add, hp.1 v, hq.1 v],
    by
      change (coindShortExact (unramifiedOutsideGaloisGroup F S) W
        (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))).explicitDelta0
          (p.1 + q.1) ∈ _
      rw [map_add]
      exact add_mem hp.2 hq.2⟩
  neg_mem' {p} hp := ⟨fun v ↦ by
      change (coindShortExact (unramifiedOutsideGaloisGroup F S) W
        (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))).proj
          (-(p.2 v).1) = -p.1.1
      rw [map_neg, hp.1 v],
    by
      change (coindShortExact (unramifiedOutsideGaloisGroup F S) W
        (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))).explicitDelta0
          (-p.1) ∈ _
      rw [map_neg]
      exact neg_mem hp.2⟩

private theorem compatLiftSubgroup_proj {ℓ : ℕ} [Fact ℓ.Prime] (F : Type) [Field F]
    [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primesAboveSet F ℓ ⊆ S)
    (n : ℕ) (i : ℤ) (W : Subgroup (unramifiedOutsideGaloisGroup F S))
    (p : compatLiftSubgroup F S hSℓ n i W) (v : S) :
    (coindShortExact (unramifiedOutsideGaloisGroup F S) W
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))).proj
        (p.1.2 v).1 = p.1.1.1 :=
  p.2.1 v

private def compatDeltaHom {ℓ : ℕ} [Fact ℓ.Prime] (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ)
    (W : Subgroup (unramifiedOutsideGaloisGroup F S)) :
    compatLiftSubgroup F S hSℓ n i W →+
      unramifiedOutsideModTateShafarevich ℓ F S hSℓ n (1 - i) where
  toFun p := ⟨(coindShortExact (unramifiedOutsideGaloisGroup F S) W
    (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))).explicitDelta0
      p.1.1, p.2.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' p q := Subtype.ext (map_add _ p.1.1 q.1.1)

private theorem compatDeltaHom_eq_zero_of_explicitDelta0 {ℓ : ℕ} [Fact ℓ.Prime]
    (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ)
    (W : Subgroup (unramifiedOutsideGaloisGroup F S))
    (p : compatLiftSubgroup F S hSℓ n i W)
    (h0 : (coindShortExact (unramifiedOutsideGaloisGroup F S) W
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))).explicitDelta0
        p.1.1 = 0) :
    compatDeltaHom F S hSℓ n i W p = 0 :=
  Subtype.ext h0

private theorem surjective_compatDeltaHom {ℓ : ℕ} [Fact ℓ.Prime] (F : Type) [Field F]
    [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primesAboveSet F ℓ ⊆ S)
    (n : ℕ) (i : ℤ) (W : Subgroup (unramifiedOutsideGaloisGroup F S))
    (hW_actA : ∀ (w : W)
      (a : ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i)),
      (w : unramifiedOutsideGaloisGroup F S) • a = a)
    (hW_coc : ∀ (x : unramifiedOutsideModTateShafarevich ℓ F S hSℓ n (1 - i)) (w : W),
      (Quotient.out x.1).1 w = 0) :
    Function.Surjective (compatDeltaHom F S hSℓ n i W) := fun x ↦ by
  let G := unramifiedOutsideGaloisGroup F S
  let χ := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
  let A := ModPadicTateTwist χ n (1 - i)
  let ses := coindShortExact G W A
  let c_x : Z1 G A := Quotient.out x.1
  have hc_x_eq : (c_x : H1 G A) = x.1 := Quotient.out_eq' x.1
  have hc_x_mul : ∀ g₁ g₂ : G, c_x.1 (g₁ * g₂) = c_x.1 g₁ + g₁ • c_x.1 g₂ := fun g₁ g₂ ↦
    ((mem_Z1_iff.mp c_x.2).2 g₁ g₂).trans (add_comm _ _)
  let f_x : DiscreteCoind G W A := DiscreteCoind.mk G W A c_x.1
    ((IsLocallyConstant.iff_continuous _).mpr (mem_Z1_iff.mp c_x.2).1)
    (fun w y ↦ by rw [hc_x_mul w y, hW_coc x w, zero_add, Subgroup.smul_def, hW_actA w (c_x.1 y)])
  have hdf_x : ∀ g : G, g • f_x - f_x = ses.incl (c_x.1 g) := fun g ↦
    DiscreteCoind.ext fun y ↦ by
      rw [DiscreteCoind.coe_sub, Pi.sub_apply, DiscreteCoind.coe_smul, DiscreteCoind.mk_apply,
        DiscreteCoind.mk_apply, coindShortExact_incl]
      change c_x.1 (y * g) - c_x.1 y = DiscreteCoind.unit G W A (c_x.1 g) y
      rw [DiscreteCoind.unit_apply, hc_x_mul y g, add_sub_cancel_left]
  let c_glob : H0 G (CoindQuotient G W A) := ⟨CoindQuotient.mk G W A f_x,
    (FixedPoints.mem_addSubgroup G (CoindQuotient G W A) _).mpr fun g ↦ by
      rw [← CoindQuotient.mk_smul]
      exact sub_eq_zero.mp (by
        rw [← map_sub, hdf_x g, ← coindShortExact_proj, ses.exact]
        exact ⟨c_x.1 g, rfl⟩)⟩
  have hdelta : ses.explicitDelta0 c_glob = x.1 :=
    (ses.explicitDelta0_apply c_glob (b := f_x) (by rw [coindShortExact_proj])
      (a := c_x.1) (fun g ↦ (hdf_x g).symm)).trans hc_x_eq
  have hex_loc : ∀ v : S, ∃ a_v : A,
      ∀ h : Field.absoluteGaloisGroup (v.1.adicCompletion F),
        c_x.1 (unramifiedOutsideMk F S
          (Field.absoluteGaloisGroup.map (algebraMap F (v.1.adicCompletion F)) h)) =
          unramifiedOutsideMk F S
            (Field.absoluteGaloisGroup.map (algebraMap F (v.1.adicCompletion F)) h) • a_v -
            a_v := fun v ↦ by
    have hv0 := (mem_unramifiedOutsideModTateShafarevich_iff ℓ F S hSℓ n (1 - i) _).mp
      (hc_x_eq.symm ▸ x.2) v
    rw [explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hv0
    obtain ⟨a_loc, ha_loc⟩ := hv0
    refine ⟨⟨a_loc.val⟩, fun h ↦ ModPadicTateTwist.ext ?_⟩
    have hh := congrArg ModPadicTateTwist.val (ha_loc h)
    rw [cocyclesMap1_apply] at hh
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hh
    have hh' : (c_x.1 (unramifiedOutsideMk F S
        (Field.absoluteGaloisGroup.map (algebraMap F (v.1.adicCompletion F)) h))).val =
        (h • a_loc - a_loc).val := hh.symm
    rw [hh', ModPadicTateTwist.val_sub, ModPadicTateTwist.val_sub,
      ModPadicTateTwist.val_smul, ModPadicTateTwist.val_smul]
    dsimp only
    rw [unramifiedOutsideCyclotomicChar_mk, localCyclotomicCharacter_map,
      continuousLocalCyclotomicCharacter_apply]
  choose a_loc ha_loc using hex_loc
  let b_v (v : S) : H0 (localOutsideRange S (stdLocalSepMap F v.1)) (DiscreteCoind G W A) :=
    ⟨f_x - DiscreteCoind.unit G W A (a_loc v),
      (FixedPoints.mem_addSubgroup _ _ _).mpr fun r ↦ DiscreteCoind.ext fun y ↦ by
        obtain ⟨h, hh⟩ := r.2
        have hr : (r : G) =
            (absToOutsideHom F S).comp (absoluteGaloisGroupMap (stdLocalSepMap F v.1)) h :=
          hh.symm
        rw [Subgroup.smul_def, DiscreteCoind.coe_smul, DiscreteCoind.coe_sub, Pi.sub_apply,
          Pi.sub_apply, DiscreteCoind.mk_apply, DiscreteCoind.mk_apply, DiscreteCoind.unit_apply,
          DiscreteCoind.unit_apply, hr, hc_x_mul, localOutsideHom_stdLocalSepMap_eq, ha_loc v _,
          smul_sub, ← mul_smul, ← localOutsideHom_stdLocalSepMap_eq]
        abel⟩
  have hb_proj : ∀ v : S, ses.proj (b_v v).1 = c_glob.1 := fun v ↦ by
    rw [coindShortExact_proj]
    change CoindQuotient.mk G W A (f_x - DiscreteCoind.unit G W A (a_loc v)) =
      CoindQuotient.mk G W A f_x
    have h0 : CoindQuotient.mk G W A (DiscreteCoind.unit G W A (a_loc v)) = 0 :=
      CoindQuotient.mk_eq_zero_iff.mpr ⟨a_loc v, rfl⟩
    rw [map_sub, h0, sub_zero]
  exact ⟨⟨(c_glob, b_v), hb_proj, hdelta.symm ▸ x.2⟩, Subtype.ext hdelta⟩

private def localInvMapAt {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) (v : S) :
    H2 (localOutsideRange S (stdLocalSepMap F v.1)) (SClosureRootsAdd F S (ℓ ^ n)) →+
      AddCircle (1 : ℚ) :=
  have hln_pos : 0 < ℓ ^ n := pow_pos hℓ.out.pos n
  (invMap (v.1.adicCompletion F)).toAddMonoidHom.comp <|
    (unitsRepH2Equiv (v.1.adicCompletion F)).toAddMonoidHom.comp <|
      explicitMap2 (localOutsideRange S (stdLocalSepMap F v.1)) (SClosureRootsAdd F S (ℓ ^ n))
        (AbsoluteGaloisGroup (v.1.adicCompletion F)) (UnitsCoeff (v.1.adicCompletion F))
        (localOutsideRangeRestrict S (stdLocalSepMap F v.1))
        (localRootsToUnitsHom S hln_pos (stdLocalSepMap F v.1)) continuous_of_discreteTopology
        (unitsCoeffBaseChange_sClosureRoots_range_smul S hln_pos (stdLocalSepMap F v.1))

private def localCupInvAt {ℓ : ℕ} [Fact ℓ.Prime] (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ)
    (W : Subgroup (unramifiedOutsideGaloisGroup F S)) [W.FiniteIndex] (v : S) :
    H0 (localOutsideRange S (stdLocalSepMap F v.1))
      (DiscreteCoind (unramifiedOutsideGaloisGroup F S) W
        (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))) →+
      H2 (unramifiedOutsideGaloisGroup F S)
        (InternalHom (unramifiedOutsideGaloisGroup F S)
          (DiscreteCoind (unramifiedOutsideGaloisGroup F S) W
            (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i)))
          (SClosureRootsAdd F S (ℓ ^ n))) →+ AddCircle (1 : ℚ) :=
  let G := unramifiedOutsideGaloisGroup F S
  let B := DiscreteCoind G W
    (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))
  let N := SClosureRootsAdd F S (ℓ ^ n)
  let R_v := localOutsideRange S (stdLocalSepMap F v.1)
  (AddMonoidHom.compHom (localInvMapAt F S n v)).comp <|
    (AddMonoidHom.compHom' (explicitRes2 G (InternalHom G B N) R_v)).comp
      (explicitCup20 R_v (InternalHom G B N) B N (InternalHom.evalPairing G)
        continuous_of_discreteTopology
        (fun u φ f₀ ↦ InternalHom.evalPairing_equivariant (u : G) φ f₀)).flip

private theorem localCupInvAt_apply {ℓ : ℕ} [Fact ℓ.Prime] (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ)
    (W : Subgroup (unramifiedOutsideGaloisGroup F S)) [W.FiniteIndex] (v : S)
    (b_loc : H0 (localOutsideRange S (stdLocalSepMap F v.1))
      (DiscreteCoind (unramifiedOutsideGaloisGroup F S) W
        (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))))
    (z : H2 (unramifiedOutsideGaloisGroup F S)
      (InternalHom (unramifiedOutsideGaloisGroup F S)
        (DiscreteCoind (unramifiedOutsideGaloisGroup F S) W
          (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i)))
        (SClosureRootsAdd F S (ℓ ^ n)))) :
    localCupInvAt F S hSℓ n i W v b_loc z =
      localInvMapAt F S n v
        (explicitCup20 (localOutsideRange S (stdLocalSepMap F v.1)) _ _ _
          (InternalHom.evalPairing (unramifiedOutsideGaloisGroup F S))
          continuous_of_discreteTopology
          (fun u φ f₀ ↦ InternalHom.evalPairing_equivariant
            (u : unramifiedOutsideGaloisGroup F S) φ f₀)
          (explicitRes2 (unramifiedOutsideGaloisGroup F S) _
            (localOutsideRange S (stdLocalSepMap F v.1)) z) b_loc) := rfl

private theorem brBaseChange_muToBr_res {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] (S : Set (HeightOneSpectrum (𝓞 F))) {m : ℕ} (hm : 0 < m)
    (τ_std : SeparableClosure F →ₐ[F] SeparableClosure K)
    (w_glob : H2 (unramifiedOutsideGaloisGroup F S) (SClosureRootsAdd F S m)) :
    brBaseChange F K (sRamifiedMuToBr F S hm w_glob) =
      unitsRepH2Equiv K (explicitMap2 (localOutsideRange S τ_std)
        (SClosureRootsAdd F S m) (AbsoluteGaloisGroup K) (UnitsCoeff K)
        (localOutsideRangeRestrict S τ_std) (localRootsToUnitsHom S hm τ_std)
        continuous_of_discreteTopology
        (unitsCoeffBaseChange_sClosureRoots_range_smul S hm τ_std)
        (explicitRes2 (unramifiedOutsideGaloisGroup F S) (SClosureRootsAdd F S m)
          (localOutsideRange S τ_std) w_glob)) := by
  let G := unramifiedOutsideGaloisGroup F S
  let ψ_v : AbsoluteGaloisGroup K →ₜ* G :=
    (absToOutsideHom F S).comp (absoluteGaloisGroupMap τ_std)
  apply (unitsRepH2Equiv K).symm.injective
  rw [brBaseChange_apply F K τ_std, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
    sRamifiedMuToBr_apply, sClosureToBr_apply, AddEquiv.symm_apply_apply]
  induction w_glob using QuotientAddGroup.induction_on with
  | _ cw =>
    rw [explicitCoeff2_mk, explicitCoeff2_mk, explicitMap2_mk, explicitMap2_mk,
      explicitRes2_mk, explicitMap2_mk]
    congr 1
    refine Subtype.ext (funext fun ⟨h₁, h₂⟩ ↦ ?_)
    let γ₁ := ψ_v h₁
    let γ₂ := ψ_v h₂
    let c₁ := cocyclesMap2 G (SClosureRootsAdd F S m) G (SClosureUnitsAdd F S)
      (ContinuousMonoidHom.id G) (sClosureRootsInclHom F S hm) continuous_of_discreteTopology
      (fun g z ↦ (sClosureRootsInclHom F S hm).map_smul g z) cw
    let c₂ := cocyclesMap2 G (SClosureUnitsAdd F S) G (SClosureFieldUnitsAdd F S)
      (ContinuousMonoidHom.id G) (sClosureUnitsInclHom F S) continuous_of_discreteTopology
      (fun g x ↦ (sClosureUnitsInclHom F S).map_smul g x) c₁
    have hm1 := cocyclesMap2_apply G (SClosureUnitsAdd F S) G (SClosureFieldUnitsAdd F S)
      (ContinuousMonoidHom.id G) (sClosureUnitsInclHom F S) continuous_of_discreteTopology
      (fun g x ↦ (sClosureUnitsInclHom F S).map_smul g x) c₁ γ₁ γ₂
    have hm2 := cocyclesMap2_apply G (SClosureRootsAdd F S m) G (SClosureUnitsAdd F S)
      (ContinuousMonoidHom.id G) (sClosureRootsInclHom F S hm) continuous_of_discreteTopology
      (fun g z ↦ (sClosureRootsInclHom F S hm).map_smul g z) cw γ₁ γ₂
    simp only [cocyclesMap2_apply, AddMonoidHom.id_apply]
    have hid : ∀ x : G, ContinuousMonoidHom.id G x = x := fun _ ↦ rfl
    change unitsCoeffBaseChange τ_std (sClosureUnitsCoeffHom F S ((c₂ : _ → _) (γ₁, γ₂))) = _
    rw [hm1, hid, hid, hm2, hid, hid]
    rfl

private theorem res_cup20_dual_incl_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (W R : Subgroup G) [W.FiniteIndex]
    {A N : Type*} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A] [Finite A]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
    (w_dual : H2 G (InternalHom G (CoindQuotient G W A) N))
    (c_glob : H0 G (CoindQuotient G W A))
    (b_loc : H0 R (DiscreteCoind G W A))
    (hb_proj : (coindShortExact G W A).proj b_loc.1 = c_glob.1) :
    explicitCup20 R (InternalHom G (DiscreteCoind G W A) N) (DiscreteCoind G W A) N
      (InternalHom.evalPairing G) continuous_of_discreteTopology
      (fun u φ f₀ ↦ InternalHom.evalPairing_equivariant (u : G) φ f₀)
      (explicitRes2 G (InternalHom G (DiscreteCoind G W A) N) R
        (explicitCoeff2 G (InternalHom G (CoindQuotient G W A) N)
          (((coindShortExact G W A).dual N
            (precomp_coindShortExact_inclDistribMulActionHom_surjective G W A))
              |>.inclDistribMulActionHom)
          continuous_of_discreteTopology w_dual)) b_loc =
      explicitRes2 G N R (explicitDualityPairing20 G (CoindQuotient G W A) N w_dual c_glob) := by
  let B := DiscreteCoind G W A
  let C := CoindQuotient G W A
  let ses := coindShortExact G W A
  let sesDual := ses.dual N (precomp_coindShortExact_inclDistribMulActionHom_surjective G W A)
  symm
  induction w_dual using QuotientAddGroup.induction_on with
  | _ wc =>
    rw [explicitDualityPairing20_def, explicitCup20_mk, explicitRes2_mk, explicitCoeff2_mk,
      explicitRes2_mk, explicitCup20_mk]
    congr 1
    refine Subtype.ext (funext fun ⟨r₁, r₂⟩ ↦ ?_)
    have hc_fix : (r₁.1 * r₂.1) • c_glob.1 = c_glob.1 :=
      (FixedPoints.mem_addSubgroup G C c_glob.1).mp c_glob.2 (r₁.1 * r₂.1)
    have hb_fix : (r₁ * r₂) • b_loc.1 = b_loc.1 :=
      (FixedPoints.mem_addSubgroup R B b_loc.1).mp b_loc.2 (r₁ * r₂)
    have hincl_wc := cocyclesMap2_apply G (InternalHom G C N) G (InternalHom G B N)
      (ContinuousMonoidHom.id G) sesDual.inclDistribMulActionHom continuous_of_discreteTopology
      (fun g m ↦ sesDual.inclDistribMulActionHom.map_smul g m) wc r₁.1 r₂.1
    simp only [cocyclesMap2_apply, AddMonoidHom.id_apply,
      ContinuousMonoidHom.subgroupSubtype_apply]
    rw [hincl_wc]
    change InternalHom.evalPairing G (wc.1 (r₁.1, r₂.1)) ((r₁.1 * r₂.1) • c_glob.1) =
      InternalHom.evalPairing G (sesDual.inclDistribMulActionHom (wc.1 (r₁.1, r₂.1)))
        ((r₁ * r₂) • b_loc.1)
    rw [hc_fix, hb_fix, ← hb_proj, sesDual.inclDistribMulActionHom_apply]
    exact (ses.evalPairing_dual_incl N
      (precomp_coindShortExact_inclDistribMulActionHom_surjective G W A)
      (wc.1 (r₁.1, r₂.1)) b_loc.1).symm

private theorem localInvMapAt_res_eq {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (F : Type) [Field F]
    [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) (v : S)
    (w_glob : H2 (unramifiedOutsideGaloisGroup F S) (SClosureRootsAdd F S (ℓ ^ n))) :
    localInvMapAt F S n v
      (explicitRes2 (unramifiedOutsideGaloisGroup F S) (SClosureRootsAdd F S (ℓ ^ n))
        (localOutsideRange S (stdLocalSepMap F v.1)) w_glob) =
      finiteInvAt F v.1 (sRamifiedMuToBr F S (pow_pos hℓ.out.pos n) w_glob) := by
  rw [finiteInvAt_apply, brBaseChange_muToBr_res S (pow_pos hℓ.out.pos n) (stdLocalSepMap F v.1)
    w_glob]
  rfl

private theorem sum_localCupInvAt_eq_zero_of_ker {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (F : Type) [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    [instFintypeS : Fintype S] (hSfin : S.Finite) (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ)
    (W : Subgroup (unramifiedOutsideGaloisGroup F S)) [W.FiniteIndex]
    (p : compatLiftSubgroup F S hSℓ n i W)
    {z : H2 (unramifiedOutsideGaloisGroup F S)
      (InternalHom (unramifiedOutsideGaloisGroup F S)
        (DiscreteCoind (unramifiedOutsideGaloisGroup F S) W
          (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i)))
        (SClosureRootsAdd F S (ℓ ^ n)))}
    (hz : z ∈ (explicitCoeff2 (unramifiedOutsideGaloisGroup F S) _
      ((coindShortExact (unramifiedOutsideGaloisGroup F S) W
        (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))).dual
        (SClosureRootsAdd F S (ℓ ^ n))
        (precomp_coindShortExact_inclDistribMulActionHom_surjective _ W _)).projDistribMulActionHom
      continuous_of_discreteTopology).ker) :
    (∑ v : S, localCupInvAt F S hSℓ n i W v (p.1.2 v) z) = 0 := by
  let G := unramifiedOutsideGaloisGroup F S
  let A := ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i)
  let C := CoindQuotient G W A
  let N := SClosureRootsAdd F S (ℓ ^ n)
  let ses := coindShortExact G W A
  let sesDual := ses.dual N (precomp_coindShortExact_inclDistribMulActionHom_surjective G W A)
  rw [← sesDual.explicitLongExact_H2B] at hz
  obtain ⟨w_dual, rfl⟩ := hz
  let w_glob := explicitDualityPairing20 G C N w_dual p.1.1
  have hln_pos : 0 < ℓ ^ n := pow_pos hℓ.out.pos n
  have hterm : ∀ v : S, localCupInvAt F S hSℓ n i W v (p.1.2 v)
      (explicitCoeff2 G (InternalHom G C N) sesDual.inclDistribMulActionHom
        continuous_of_discreteTopology w_dual) =
      finiteInvAt F v.1 (sRamifiedMuToBr F S hln_pos w_glob) := fun v ↦
    (localCupInvAt_apply F S hSℓ n i W v (p.1.2 v) _).trans
      ((congrArg (localInvMapAt F S n v)
        (res_cup20_dual_incl_eq W (localOutsideRange S (stdLocalSepMap F v.1))
          w_dual p.1.1 (p.1.2 v) (p.2.1 v))).trans (localInvMapAt_res_eq F S n v w_glob))
  rw [Finset.sum_congr rfl fun v _ ↦ hterm v]
  obtain ⟨S_fin, rfl⟩ := hSfin.exists_finset_coe
  have hsum_eq : (∑ v : (S_fin : Set (HeightOneSpectrum (𝓞 F))),
      finiteInvAt F v.1 (sRamifiedMuToBr F ↑S_fin hln_pos w_glob)) =
      ∑ v ∈ S_fin, finiteInvAt F v (sRamifiedMuToBr F ↑S_fin hln_pos w_glob) := by
    cases Subsingleton.elim instFintypeS (Finset.Subtype.fintype S_fin)
    exact Finset.sum_attach S_fin
      (fun v ↦ finiteInvAt F v (sRamifiedMuToBr F ↑S_fin hln_pos w_glob))
  exact hsum_eq.trans (sum_finiteInvAt_sRamifiedMuToBr_eq_zero hℓ2 S_fin n w_glob)

private theorem exists_sigmaCosetEquivPullback {F L : Type} [Field F] [Field L] [Algebra F L]
    {S : Set (HeightOneSpectrum (𝓞 F))} {T_L : Finset (HeightOneSpectrum (𝓞 L))}
    (hTL_eq : (T_L : Set (HeightOneSpectrum (𝓞 L))) = primesAbovePullback (E := L) S)
    {P : S → Type*}
    (ePlace : ∀ v : S, P v ≃ {u : HeightOneSpectrum (𝓞 L) // u.asIdeal.LiesOver v.1.asIdeal}) :
    ∃ sigmaEquiv : (Σ v : S, P v) ≃ T_L,
      ∀ q : Σ v : S, P v, (sigmaEquiv q).1 = (ePlace q.1 q.2).1 := by
  refine ⟨Equiv.ofBijective
    (fun p ↦ ⟨(ePlace p.1 p.2).1, Finset.mem_coe.mp <| by
      rw [hTL_eq]
      change HeightOneSpectrum.mk ((ePlace p.1 p.2).1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)))
        _ _ ∈ S
      convert p.1.2
      exact (ePlace p.1 p.2).2.over.symm⟩)
    ⟨fun ⟨v₁, D₁⟩ ⟨v₂, D₂⟩ h ↦ by
      have hu_eq : (ePlace v₁ D₁).1 = (ePlace v₂ D₂).1 := congrArg Subtype.val h
      have hv_eq : v₁ = v₂ := Subtype.ext <| HeightOneSpectrum.ext <|
        ((ePlace v₁ D₁).2.over.trans (congrArg (fun u : HeightOneSpectrum (𝓞 L) ↦
          u.asIdeal.under (𝓞 F)) hu_eq)).trans (ePlace v₂ D₂).2.over.symm
      subst hv_eq
      exact Sigma.ext rfl (heq_of_eq ((ePlace v₁).injective (Subtype.ext hu_eq))),
     fun ⟨u, hu⟩ ↦ by
      have hu_mem : u ∈ primesAbovePullback (E := L) S := hTL_eq ▸ Finset.mem_coe.mpr hu
      let v_u : S := ⟨u.under (𝓞 F), hu_mem⟩
      refine ⟨⟨v_u, (ePlace v_u).symm ⟨u, ⟨rfl⟩⟩⟩, Subtype.ext ?_⟩
      dsimp only
      exact congrArg Subtype.val ((ePlace v_u).apply_symm_apply ⟨u, ⟨rfl⟩⟩)⟩, fun _ ↦ rfl⟩

private theorem transport_muToBr_sum_of_set_eq {L : Type} [Field L] [NumberField L]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 L))} (hS : S₁ = S₂) {m : ℕ} (hm : 0 < m)
    {ι : Type*} [Fintype ι] (w : ι → ℕ) (pl : ι → HeightOneSpectrum (𝓞 L))
    (h : ∀ ξ : H2 (unramifiedOutsideGaloisGroup L S₂) (SClosureRootsAdd L S₂ m),
      ∑ j : ι, w j • finiteInvAt L (pl j) (sRamifiedMuToBr L S₂ hm ξ) = 0)
    (ξ₁ : H2 (unramifiedOutsideGaloisGroup L S₁) (SClosureRootsAdd L S₁ m)) :
    ∑ j : ι, w j • finiteInvAt L (pl j) (sRamifiedMuToBr L S₁ hm ξ₁) = 0 := by
  subst hS
  exact h ξ₁

private theorem sum_nsmul_reindex_eq_zero {α β U M : Type*} [Fintype α] [Fintype β]
    [AddCommMonoid M] (e : α ≃ β) (w : α → ℕ) (plA : α → U) (plB : β → U)
    (hpl : ∀ a : α, plB (e a) = plA a) (g : U → M)
    (hsum : ∑ a : α, w a • g (plA a) = 0) :
    ∑ b : β, w (e.symm b) • g (plB b) = 0 :=
  (Fintype.sum_equiv e (fun a ↦ w a • g (plA a)) (fun b ↦ w (e.symm b) • g (plB b)) fun a ↦
    congrArg₂ (fun k u ↦ k • g u) (congrArg w (e.symm_apply_apply a)).symm (hpl a).symm).symm.trans
    hsum

private theorem eq_of_zero_muToBr_sum {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {L : Type} [Field L]
    [NumberField L] (T_L : Finset (HeightOneSpectrum (𝓞 L)))
    (hTLℓ : primesAboveSet L ℓ ⊆ (T_L : Set (HeightOneSpectrum (𝓞 L)))) (n : ℕ)
    {M : Type*} (valZMod : M → ZMod (ℓ ^ n)) (hval_inj : Function.Injective valZMod)
    (coeff_TL : T_L → M)
    (hsum_rel : ∀ ξ_L : H2 (unramifiedOutsideGaloisGroup L ↑T_L)
      (SClosureRootsAdd L ↑T_L (ℓ ^ n)),
      ∑ u : T_L, (valZMod (coeff_TL u)).val •
        finiteInvAt L u.1 (sRamifiedMuToBr L ↑T_L (pow_pos hℓ.out.pos n) ξ_L) = 0)
    (u₁ u₂ : T_L) :
    coeff_TL u₁ = coeff_TL u₂ := by
  classical
  have hln_pos : 0 < ℓ ^ n := pow_pos hℓ.out.pos n
  have _ : NeZero (ℓ ^ n) := ⟨hln_pos.ne'⟩
  by_cases heq : u₁ = u₂
  · exact congrArg coeff_TL heq
  let unitCirc : AddCircle (1 : ℚ) := ((1 : ℚ) / ((ℓ ^ n : ℕ) : ℚ) : AddCircle (1 : ℚ))
  have hunit_tors : (ℓ ^ n) • unitCirc = 0 := by
    rw [← natCast_zsmul]
    exact AddCircle.zsmul_coe_eq_zero (c := 1) <| by
      rw [Int.cast_natCast]
      exact mul_div_cancel₀ 1 (Nat.cast_ne_zero.mpr hln_pos.ne')
  let α : T_L → AddCircle (1 : ℚ) := fun u ↦
    if u = u₁ then unitCirc else if u = u₂ then -unitCirc else 0
  have hα_tors : ∀ u : T_L, (ℓ ^ n) • α u = 0 := fun u ↦ by
    by_cases h1 : u = u₁
    · simp [α, h1, hunit_tors]
    · by_cases h2 : u = u₂
      · simp [α, h2, hunit_tors]
      · simp [α, h1, h2]
  have hα_sum : ∑ u : T_L, α u = 0 := by
    rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ u₁),
      ← Finset.add_sum_erase (Finset.univ.erase u₁) α
        (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ u₂⟩)]
    rw [Finset.sum_eq_zero fun u hu ↦ by
      simp [α, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1, (Finset.mem_erase.mp hu).1]]
    simp only [α, add_zero, Ne.symm heq, ↓reduceIte, add_neg_cancel]
  obtain ⟨ξ_L, hξ_L⟩ := exists_sRamifiedMuCohomology_of_sum_inv_eq_zero T_L hTLℓ n α
    hα_tors hα_sum
  have hrel := hsum_rel ξ_L
  have hsimp_sum : (∑ u : T_L, (valZMod (coeff_TL u)).val •
      finiteInvAt L u.1 (sRamifiedMuToBr L ↑T_L hln_pos ξ_L)) =
      (valZMod (coeff_TL u₁)).val • unitCirc - (valZMod (coeff_TL u₂)).val • unitCirc := by
    rw [Finset.sum_congr rfl fun u _ ↦ by rw [hξ_L u],
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₁),
      ← Finset.add_sum_erase (Finset.univ.erase u₁) _
        (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ u₂⟩)]
    rw [Finset.sum_eq_zero fun u hu ↦ by
      simp [α, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1, (Finset.mem_erase.mp hu).1]]
    simp only [α, add_zero, Ne.symm heq, ↓reduceIte, smul_neg, sub_eq_add_neg]
  rw [hsimp_sum] at hrel
  have hdiff_circ : (((((valZMod (coeff_TL u₁)).val : ℤ) -
      ((valZMod (coeff_TL u₂)).val : ℤ) : ℤ) : ℚ) /
      ((ℓ ^ n : ℕ) : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    have hq : ((((valZMod (coeff_TL u₁)).val : ℤ) -
        ((valZMod (coeff_TL u₂)).val : ℤ) : ℤ) : ℚ) / ((ℓ ^ n : ℕ) : ℚ) =
        ((valZMod (coeff_TL u₁)).val : ℚ) * ((1 : ℚ) / ((ℓ ^ n : ℕ) : ℚ)) -
          ((valZMod (coeff_TL u₂)).val : ℚ) * ((1 : ℚ) / ((ℓ ^ n : ℕ) : ℚ)) := by
      push_cast
      ring
    rw [hq, AddCircle.coe_sub, ← nsmul_eq_mul, ← nsmul_eq_mul, AddCircle.coe_nsmul,
      AddCircle.coe_nsmul]
    exact hrel
  rw [AddCircle.coe_eq_zero_iff_mem_one, Submodule.mem_one] at hdiff_circ
  obtain ⟨k_int, hk_int⟩ := hdiff_circ
  have hdvd_int : ((ℓ ^ n : ℕ) : ℤ) ∣
      ((valZMod (coeff_TL u₁)).val : ℤ) - ((valZMod (coeff_TL u₂)).val : ℤ) := by
    refine ⟨k_int, ?_⟩
    have hmul := congrArg (· * ((ℓ ^ n : ℕ) : ℚ)) hk_int
    rw [eq_intCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hln_pos.ne')] at hmul
    exact Int.cast_injective (hmul.symm.trans ((mul_comm (k_int : ℚ) _).trans (by push_cast; rfl)))
  apply hval_inj
  have hzmod := (ZMod.intCast_eq_intCast_iff_dvd_sub ((valZMod (coeff_TL u₂)).val : ℤ)
    ((valZMod (coeff_TL u₁)).val : ℤ) (ℓ ^ n)).mpr hdvd_int
  simpa [ZMod.natCast_zmod_val] using hzmod.symm

private theorem explicitDelta0_eq_zero_of_const_on_doubleCoset {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (R W : Subgroup G)
    {A : Type*} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
    (hW_actA : ∀ (w : W) (a : A), (w : G) • a = a)
    (c : H0 G (CoindQuotient G W A)) (b : H0 R (DiscreteCoind G W A))
    (hb_proj : (coindShortExact G W A).proj b.1 = c.1)
    (hconst : ∀ D : DoubleCoset.Quotient (R : Set G) (W : Set G),
      b.1 (Quotient.out D)⁻¹ = b.1 (Quotient.out (DoubleCoset.mk R W 1))⁻¹) :
    (coindShortExact G W A).explicitDelta0 c = 0 := by
  let a₀ : H0 W A := ⟨b.1 (Quotient.out (DoubleCoset.mk R W 1))⁻¹,
    (FixedPoints.mem_addSubgroup W A _).mpr fun w ↦ hW_actA w _⟩
  have hb_const : b.1 = constCoind G a₀ := DiscreteCoind.ext fun y ↦ by
    let D_y := DoubleCoset.mk R W y⁻¹
    obtain ⟨h_r, hh_r, w_k, hw_k, hy_eq⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' D_y)
    have hy_inv : y = w_k⁻¹ * (Quotient.out D_y)⁻¹ * h_r⁻¹ := by
      have h1 := congrArg Inv.inv hy_eq
      rw [inv_inv, mul_inv_rev, mul_inv_rev] at h1
      simpa [mul_assoc] using h1
    have hhr_fix := (FixedPoints.mem_addSubgroup R _ _).mp b.2 ⟨h_r⁻¹, R.inv_mem hh_r⟩
    have hval1 : b.1 y = b.1 (Quotient.out D_y)⁻¹ := by
      rw [hy_inv, mul_assoc, DiscreteCoind.apply_mul _ ⟨w_k⁻¹, W.inv_mem hw_k⟩, Subgroup.smul_def,
        hW_actA]
      exact DFunLike.congr_fun hhr_fix (Quotient.out D_y)⁻¹
    rw [hval1, hconst D_y, constCoind_apply]
  let ses := coindShortExact G W A
  let β_glob : H0 G (DiscreteCoind G W A) := ⟨constCoind G a₀, constCoind_mem_H0 a₀⟩
  have hc_range : c ∈ (explicitCoeff0 G _ ses.projDistribMulActionHom).range :=
    ⟨β_glob, Subtype.ext <| by
      rw [coe_explicitCoeff0, ses.projDistribMulActionHom_apply]
      change ses.proj (constCoind G a₀) = c.1
      rw [← hb_const]
      exact hb_proj⟩
  rwa [ses.explicitLongExact_H0C] at hc_range

private theorem exists_doubleCoset_place_equiv_zero_sum {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    {S : Set (HeightOneSpectrum (𝓞 F))} [Fintype S] (hSℓ : primesAboveSet F ℓ ⊆ S)
    (n : ℕ) (i : ℤ) (W : Subgroup (unramifiedOutsideGaloisGroup F S)) [W.FiniteIndex]
    (hW_open : IsOpen (W : Set (unramifiedOutsideGaloisGroup F S)))
    (jL : L →ₐ[F] ↥(unramifiedOutsideMaximalField F S))
    (hL_fix : ∀ g : unramifiedOutsideGaloisGroup F S, g ∈ W ↔ ∀ y : L, g (jL y) = jL y)
    (hW_actA : ∀ (w : W)
      (a : ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i)),
      (w : unramifiedOutsideGaloisGroup F S) • a = a)
    [∀ v : S, Fintype (DoubleCoset.Quotient
      (localOutsideRange S (stdLocalSepMap F v.1) : Set (unramifiedOutsideGaloisGroup F S))
      (W : Set (unramifiedOutsideGaloisGroup F S)))]
    (p : compatLiftSubgroup F S hSℓ n i W)
    (hzero : ∀ z : H2 (unramifiedOutsideGaloisGroup F S)
      (InternalHom (unramifiedOutsideGaloisGroup F S)
        (DiscreteCoind (unramifiedOutsideGaloisGroup F S) W
          (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i)))
        (SClosureRootsAdd F S (ℓ ^ n))),
      (∑ v : S, localCupInvAt F S hSℓ n i W v (p.1.2 v) z) = 0) :
    ∃ ePlace : ∀ v : S, DoubleCoset.Quotient
        (localOutsideRange S (stdLocalSepMap F v.1) : Set (unramifiedOutsideGaloisGroup F S))
        (W : Set (unramifiedOutsideGaloisGroup F S)) ≃
        {u : HeightOneSpectrum (𝓞 L) // u.asIdeal.LiesOver v.1.asIdeal},
      ∀ ξ_L : H2 (unramifiedOutsideGaloisGroup L (primesAbovePullback (E := L) S))
          (SClosureRootsAdd L (primesAbovePullback (E := L) S) (ℓ ^ n)),
        (∑ q : (Σ v : S, DoubleCoset.Quotient
            (localOutsideRange S (stdLocalSepMap F v.1) : Set (unramifiedOutsideGaloisGroup F S))
            (W : Set (unramifiedOutsideGaloisGroup F S))),
          ((p.1.2 q.1).1 (Quotient.out q.2)⁻¹).val.val •
            finiteInvAt L (ePlace q.1 q.2).1
              (sRamifiedMuToBr L (primesAbovePullback (E := L) S) (pow_pos hℓ.out.pos n) ξ_L)) =
          0 := by
  let G := unramifiedOutsideGaloisGroup F S
  let A := ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i)
  let N := SClosureRootsAdd F S (ℓ ^ n)
  let R_v (v : S) : Subgroup G := localOutsideRange S (stdLocalSepMap F v.1)
  have hln_pos : 0 < ℓ ^ n := pow_pos hℓ.out.pos n
  have hval_add : ∀ a₁ a₂ : A, ∃ q : ℕ,
      a₁.val.val + a₂.val.val = (a₁ + a₂).val.val + ℓ ^ n * q := fun a₁ a₂ ↦
    ⟨(a₁.val.val + a₂.val.val) / ℓ ^ n, by
      rw [ModPadicTateTwist.val_add, ZMod.val_add]
      exact (Nat.mod_add_div (a₁.val.val + a₂.val.val) (ℓ ^ n)).symm⟩
  obtain ⟨eClos, eGrp, heClos_alg, heGrp_comm⟩ :=
    exists_openSubfield_sClosureEquiv ⟨W, hW_open⟩ jL hL_fix
  choose ePlace hePlace_inv using fun v : S ↦
    local_place_doubleCoset_data hW_open jL hL_fix eClos eGrp heClos_alg heGrp_comm v.1
      (stdLocalSepMap F v.1)
  refine ⟨ePlace, fun ξ_L ↦ ?_⟩
  let ξ := sClosureRootsPullbackH2 eClos eGrp heGrp_comm (ℓ ^ n) ξ_L
  let z_ξ := explicitCoeff2 G _ (DiscreteCoind.toInternalHom W A N)
    continuous_of_discreteTopology ((explicitShapiro2 G W (InternalHom W A N)
      (W.isClosed_of_isOpen hW_open)).symm (explicitCoeff2 W N
        (trivActionMultHom (fun a : A ↦ a.val.val) ZMod.val_zero hval_add
          SClosureRootsAdd.nsmul_self_eq_zero hW_actA) continuous_of_discreteTopology ξ))
  have hterm_v : ∀ v : S, localCupInvAt F S hSℓ n i W v (p.1.2 v) z_ξ =
      ∑ D : DoubleCoset.Quotient (R_v v : Set G) (W : Set G),
        ((p.1.2 v).1 (Quotient.out D)⁻¹).val.val •
          finiteInvAt L (ePlace v D).1
            (sRamifiedMuToBr L (primesAbovePullback (E := L) S) hln_pos ξ_L) := fun v ↦ by
    have hcup := cup20_shapiro_eq_weighted_mackey hW_open (R_v v) (fun a : A ↦ a.val.val)
      ZMod.val_zero hval_add SClosureRootsAdd.nsmul_self_eq_zero hW_actA
      Quotient.out DoubleCoset.out_eq' ξ (p.1.2 v)
    exact (localCupInvAt_apply F S hSℓ n i W v (p.1.2 v) z_ξ).trans
      ((congrArg (localInvMapAt F S n v) hcup).trans
        ((map_sum (localInvMapAt F S n v) _ _).trans
          (Finset.sum_congr rfl fun D _ ↦
            (map_nsmul (localInvMapAt F S n v) _ _).trans
              (congrArg (((p.1.2 v).1 (Quotient.out D)⁻¹).val.val • ·)
                (hePlace_inv v (Quotient.out D) D (DoubleCoset.out_eq' D) (ℓ ^ n) hln_pos ξ_L)))))
  exact ((Fintype.sum_sigma (fun q : (Σ v : S, DoubleCoset.Quotient (R_v v : Set G) (W : Set G)) ↦
    ((p.1.2 q.1).1 (Quotient.out q.2)⁻¹).val.val •
      finiteInvAt L (ePlace q.1 q.2).1
        (sRamifiedMuToBr L (primesAbovePullback (E := L) S) hln_pos ξ_L))).trans
    (Finset.sum_congr rfl fun v _ ↦ (hterm_v v).symm)).trans (hzero z_ξ)

private theorem nonempty_fintype_doubleCoset {G : Type*} [Group G] (R W : Subgroup G)
    [W.FiniteIndex] :
    Nonempty (Fintype (DoubleCoset.Quotient (R : Set G) (W : Set G))) := by
  let _ : Fintype (G ⧸ W) := Subgroup.fintypeQuotientOfFiniteIndex
  let π : G ⧸ W → DoubleCoset.Quotient (R : Set G) (W : Set G) :=
    Quotient.lift (fun g ↦ DoubleCoset.mk R W g) fun a b hab ↦ by
      have hw : a⁻¹ * b ∈ W := QuotientGroup.leftRel_apply.mp hab
      exact DoubleCoset.eq.mpr ⟨1, R.one_mem, a⁻¹ * b, hw,
        (mul_inv_cancel_left a b).symm.trans (by rw [one_mul])⟩
  have hπ : Function.Surjective π := fun D ↦
    ⟨QuotientGroup.mk (Quotient.out D), DoubleCoset.out_eq' D⟩
  have _ : Finite (DoubleCoset.Quotient (R : Set G) (W : Set G)) := Finite.of_surjective π hπ
  exact ⟨Fintype.ofFinite _⟩

private theorem exists_pullback_finset_zero_sum {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    {S : Set (HeightOneSpectrum (𝓞 F))} [Fintype S] (hSfin : S.Finite)
    (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ)
    (W : Subgroup (unramifiedOutsideGaloisGroup F S)) [W.FiniteIndex]
    (hW_open : IsOpen (W : Set (unramifiedOutsideGaloisGroup F S)))
    (jL : L →ₐ[F] ↥(unramifiedOutsideMaximalField F S))
    (hL_fix : ∀ g : unramifiedOutsideGaloisGroup F S, g ∈ W ↔ ∀ y : L, g (jL y) = jL y)
    (hW_actA : ∀ (w : W)
      (a : ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i)),
      (w : unramifiedOutsideGaloisGroup F S) • a = a)
    (instDC : ∀ v : S, Fintype (DoubleCoset.Quotient
      (localOutsideRange S (stdLocalSepMap F v.1) : Set (unramifiedOutsideGaloisGroup F S))
      (W : Set (unramifiedOutsideGaloisGroup F S))))
    (p : compatLiftSubgroup F S hSℓ n i W)
    (hzero : ∀ z : H2 (unramifiedOutsideGaloisGroup F S)
      (InternalHom (unramifiedOutsideGaloisGroup F S)
        (DiscreteCoind (unramifiedOutsideGaloisGroup F S) W
          (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i)))
        (SClosureRootsAdd F S (ℓ ^ n))),
      (∑ v : S, localCupInvAt F S hSℓ n i W v (p.1.2 v) z) = 0) :
    ∃ (T_L : Finset (HeightOneSpectrum (𝓞 L)))
      (_ : primesAboveSet L ℓ ⊆ (T_L : Set (HeightOneSpectrum (𝓞 L))))
      (sigmaEquiv : (Σ v : S, DoubleCoset.Quotient
        (localOutsideRange S (stdLocalSepMap F v.1) : Set (unramifiedOutsideGaloisGroup F S))
        (W : Set (unramifiedOutsideGaloisGroup F S))) ≃ T_L),
      ∀ ξ_L : H2 (unramifiedOutsideGaloisGroup L ↑T_L) (SClosureRootsAdd L ↑T_L (ℓ ^ n)),
        ∑ u : T_L,
          ((p.1.2 (sigmaEquiv.symm u).1).1 (Quotient.out (sigmaEquiv.symm u).2)⁻¹).val.val •
            finiteInvAt L u.1 (sRamifiedMuToBr L ↑T_L (pow_pos hℓ.out.pos n) ξ_L) = 0 := by
  let _ := instDC
  obtain ⟨ePlace, hsigma_zero⟩ := exists_doubleCoset_place_equiv_zero_sum hSℓ n i W hW_open jL
    hL_fix hW_actA p hzero
  obtain ⟨T_L, hTL_eq⟩ := (finite_primesAbovePullback (L := L) hSfin).exists_finset_coe
  have hTLℓ : primesAboveSet L ℓ ⊆ (T_L : Set _) :=
    hTL_eq.symm ▸ primesAboveSet_le_primesAbovePullback hSℓ
  obtain ⟨sigmaEquiv, hsigma_coe⟩ := exists_sigmaCosetEquivPullback hTL_eq ePlace
  refine ⟨T_L, hTLℓ, sigmaEquiv, ?_⟩
  have hsum_SL : ∀ ξ_L : H2 (unramifiedOutsideGaloisGroup L (primesAbovePullback (E := L) S))
      (SClosureRootsAdd L (primesAbovePullback (E := L) S) (ℓ ^ n)),
      ∑ u : T_L,
        ((p.1.2 (sigmaEquiv.symm u).1).1 (Quotient.out (sigmaEquiv.symm u).2)⁻¹).val.val •
          finiteInvAt L u.1
            (sRamifiedMuToBr L (primesAbovePullback (E := L) S) (pow_pos hℓ.out.pos n) ξ_L) = 0 :=
    fun ξ_L ↦ sum_nsmul_reindex_eq_zero sigmaEquiv
      (fun q ↦ ((p.1.2 q.1).1 (Quotient.out q.2)⁻¹).val.val)
      (fun q ↦ (ePlace q.1 q.2).1) Subtype.val hsigma_coe
      (fun u ↦ finiteInvAt L u
        (sRamifiedMuToBr L (primesAbovePullback (E := L) S) (pow_pos hℓ.out.pos n) ξ_L))
      (hsigma_zero ξ_L)
  exact transport_muToBr_sum_of_set_eq hTL_eq (pow_pos hℓ.out.pos n)
    (fun u : T_L ↦
      ((p.1.2 (sigmaEquiv.symm u).1).1 (Quotient.out (sigmaEquiv.symm u).2)⁻¹).val.val)
    Subtype.val hsum_SL

private theorem const_on_doubleCoset_of_pullback_sum {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {L : Type} [Field L] [NumberField L]
    (T_L : Finset (HeightOneSpectrum (𝓞 L)))
    (hTLℓ : primesAboveSet L ℓ ⊆ (T_L : Set (HeightOneSpectrum (𝓞 L)))) (n : ℕ)
    {Q_idx : Type*} {P_fam : Q_idx → Type*} (sigmaEquiv : (Σ q : Q_idx, P_fam q) ≃ T_L)
    (f_eval : (Σ q : Q_idx, P_fam q) → ZMod (ℓ ^ n))
    (hsum_TL : ∀ ξ_L : H2 (unramifiedOutsideGaloisGroup L ↑T_L) (SClosureRootsAdd L ↑T_L (ℓ ^ n)),
      ∑ u : T_L, (f_eval (sigmaEquiv.symm u)).val •
        finiteInvAt L u.1 (sRamifiedMuToBr L ↑T_L (pow_pos hℓ.out.pos n) ξ_L) = 0)
    (q₁ q₂ : Σ q : Q_idx, P_fam q) :
    f_eval q₁ = f_eval q₂ := by
  have hc := eq_of_zero_muToBr_sum T_L hTLℓ n id Function.injective_id
    (fun u : T_L ↦ f_eval (sigmaEquiv.symm u)) hsum_TL (sigmaEquiv q₁) (sigmaEquiv q₂)
  exact ((congrArg f_eval (sigmaEquiv.symm_apply_apply q₁)).symm.trans hc).trans
    (congrArg f_eval (sigmaEquiv.symm_apply_apply q₂))

private theorem const_doubleCoset_of_zero_pairing {ℓ : ℕ} [Fact ℓ.Prime]
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    {S : Set (HeightOneSpectrum (𝓞 F))} [Fintype S] (hSfin : S.Finite)
    (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ)
    (W : Subgroup (unramifiedOutsideGaloisGroup F S)) [W.FiniteIndex]
    (hW_open : IsOpen (W : Set (unramifiedOutsideGaloisGroup F S)))
    (jL : L →ₐ[F] ↥(unramifiedOutsideMaximalField F S))
    (hL_fix : ∀ g : unramifiedOutsideGaloisGroup F S, g ∈ W ↔ ∀ y : L, g (jL y) = jL y)
    (hW_actA : ∀ (w : W)
      (a : ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i)),
      (w : unramifiedOutsideGaloisGroup F S) • a = a)
    (instDC : ∀ v : S, Fintype (DoubleCoset.Quotient
      (localOutsideRange S (stdLocalSepMap F v.1) : Set (unramifiedOutsideGaloisGroup F S))
      (W : Set (unramifiedOutsideGaloisGroup F S))))
    (p : compatLiftSubgroup F S hSℓ n i W)
    (hzero : ∀ z : H2 (unramifiedOutsideGaloisGroup F S)
      (InternalHom (unramifiedOutsideGaloisGroup F S)
        (DiscreteCoind (unramifiedOutsideGaloisGroup F S) W
          (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i)))
        (SClosureRootsAdd F S (ℓ ^ n))),
      (∑ v : S, localCupInvAt F S hSℓ n i W v (p.1.2 v) z) = 0)
    (v₀ : S)
    (D₁ D₂ : DoubleCoset.Quotient
      (localOutsideRange S (stdLocalSepMap F v₀.1) : Set (unramifiedOutsideGaloisGroup F S))
      (W : Set (unramifiedOutsideGaloisGroup F S))) :
    (p.1.2 v₀).1 (Quotient.out D₁)⁻¹ = (p.1.2 v₀).1 (Quotient.out D₂)⁻¹ := by
  obtain ⟨T_L, hTLℓ, sigmaEquiv, hsum_TL⟩ := exists_pullback_finset_zero_sum hSfin hSℓ n i W
    hW_open jL hL_fix hW_actA instDC p hzero
  exact ModPadicTateTwist.ext <|
    const_on_doubleCoset_of_pullback_sum T_L hTLℓ n sigmaEquiv
      (fun q ↦ ((p.1.2 q.1).1 (Quotient.out q.2)⁻¹).val) hsum_TL ⟨v₀, D₁⟩ ⟨v₀, D₂⟩

private theorem eq_constCoind_of_const_at_place {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ)
    (W : Subgroup (unramifiedOutsideGaloisGroup F S))
    (hW_actA : ∀ (w : W)
      (a : ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i)),
      (w : unramifiedOutsideGaloisGroup F S) • a = a)
    (p : compatLiftSubgroup F S hSℓ n i W) (v₀ : S)
    (hconst : ∀ D : DoubleCoset.Quotient
      (localOutsideRange S (stdLocalSepMap F v₀.1) : Set (unramifiedOutsideGaloisGroup F S))
      (W : Set (unramifiedOutsideGaloisGroup F S)),
      (p.1.2 v₀).1 (Quotient.out D)⁻¹ =
        (p.1.2 v₀).1 (Quotient.out
          (DoubleCoset.mk (localOutsideRange S (stdLocalSepMap F v₀.1)) W 1))⁻¹) :
    compatDeltaHom F S hSℓ n i W p = 0 :=
  compatDeltaHom_eq_zero_of_explicitDelta0 F S hSℓ n i W p
    (explicitDelta0_eq_zero_of_const_on_doubleCoset
      (localOutsideRange S (stdLocalSepMap F v₀.1)) W hW_actA p.1.1 (p.1.2 v₀)
      (compatLiftSubgroup_proj F S hSℓ n i W p v₀) hconst)

private theorem eq_constCoind_of_zero_pairing {ℓ : ℕ} [Fact ℓ.Prime]
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    {S : Set (HeightOneSpectrum (𝓞 F))} [Fintype S] (hSfin : S.Finite)
    (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ)
    (W : Subgroup (unramifiedOutsideGaloisGroup F S)) [W.FiniteIndex]
    (hW_open : IsOpen (W : Set (unramifiedOutsideGaloisGroup F S)))
    (jL : L →ₐ[F] ↥(unramifiedOutsideMaximalField F S))
    (hL_fix : ∀ g : unramifiedOutsideGaloisGroup F S, g ∈ W ↔ ∀ y : L, g (jL y) = jL y)
    (hW_actA : ∀ (w : W)
      (a : ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i)),
      (w : unramifiedOutsideGaloisGroup F S) • a = a)
    (p : compatLiftSubgroup F S hSℓ n i W)
    (hzero : ∀ z : H2 (unramifiedOutsideGaloisGroup F S)
      (InternalHom (unramifiedOutsideGaloisGroup F S)
        (DiscreteCoind (unramifiedOutsideGaloisGroup F S) W
          (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i)))
        (SClosureRootsAdd F S (ℓ ^ n))),
      (∑ v : S, localCupInvAt F S hSℓ n i W v (p.1.2 v) z) = 0) :
    compatDeltaHom F S hSℓ n i W p = 0 := by
  have hDC : Nonempty (∀ v : S, Fintype (DoubleCoset.Quotient
      (localOutsideRange S (stdLocalSepMap F v.1) : Set (unramifiedOutsideGaloisGroup F S))
      (W : Set (unramifiedOutsideGaloisGroup F S)))) :=
    ⟨fun v ↦ Classical.choice
      (nonempty_fintype_doubleCoset (localOutsideRange S (stdLocalSepMap F v.1)) W)⟩
  obtain ⟨v₀_raw, hv₀_mem⟩ := nonempty_primesAboveSet (ℓ := ℓ) F
  refine hDC.elim fun instDC ↦
    eq_constCoind_of_const_at_place hSℓ n i W hW_actA p ⟨v₀_raw, hSℓ hv₀_mem⟩ fun D ↦ ?_
  exact const_doubleCoset_of_zero_pairing hSfin hSℓ n i W hW_open jL hL_fix hW_actA instDC p
    hzero ⟨v₀_raw, hSℓ hv₀_mem⟩ D _

private theorem card_target_le_card_of_surjective_and_pairing
    {D Q H M S_mod ι : Type*} [AddCommGroup D] [AddCommGroup Q] [AddCommGroup H]
    [AddCommGroup M] [Finite M] [AddCommGroup S_mod] [Fintype ι]
    {Loc : ι → Type*} [∀ j, AddCommGroup (Loc j)]
    (pHom : H →+ Q) (hp_surj : Function.Surjective pHom) (eM : M ≃+ Q)
    (evalLoc : ∀ j, D →+ Loc j)
    (locPair : ∀ j, Loc j →+ H →+ AddCircle (1 : ℚ))
    (hker_le : ∀ d : D, ∀ z ∈ pHom.ker, (∑ j : ι, locPair j (evalLoc j d) z) = 0)
    (δ : D →+ S_mod) (hδ_surj : Function.Surjective δ)
    (hzero_imp : ∀ d : D, (∀ z : H, (∑ j : ι, locPair j (evalLoc j d) z) = 0) → δ d = 0) :
    Nat.card S_mod ≤ Nat.card M := by
  let rawPair : D →+ H →+ AddCircle (1 : ℚ) :=
    { toFun := fun d ↦
        { toFun := fun z ↦ ∑ j : ι, locPair j (evalLoc j d) z
          map_zero' := Finset.sum_eq_zero fun _ _ ↦ map_zero _
          map_add' := fun z₁ z₂ ↦
            (Finset.sum_congr rfl fun _ _ ↦ map_add _ z₁ z₂).trans Finset.sum_add_distrib }
      map_zero' := AddMonoidHom.ext fun z ↦ Finset.sum_eq_zero fun j _ ↦ by
        change locPair j (evalLoc j 0) z = 0
        rw [map_zero, map_zero, AddMonoidHom.zero_apply]
      map_add' := fun d₁ d₂ ↦ AddMonoidHom.ext fun z ↦ by
        change (∑ j : ι, locPair j (evalLoc j (d₁ + d₂)) z) =
          (∑ j : ι, locPair j (evalLoc j d₁) z) + ∑ j : ι, locPair j (evalLoc j d₂) z
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [map_add, map_add, AddMonoidHom.add_apply] }
  have hker_raw : ∀ d : D, pHom.ker ≤ (rawPair d).ker := fun d z hz ↦
    AddMonoidHom.mem_ker.mpr (hker_le d z hz)
  let qEquiv : (H ⧸ pHom.ker) ≃+ Q := QuotientAddGroup.quotientKerEquivOfSurjective pHom hp_surj
  let Ψ : D →+ CharacterModule M :=
    { toFun := fun d ↦
        (QuotientAddGroup.lift pHom.ker (rawPair d) (hker_raw d)).comp
          (qEquiv.symm.toAddMonoidHom.comp eM.toAddMonoidHom)
      map_zero' := by
        ext y
        obtain ⟨z, hz⟩ := hp_surj (eM y)
        have hq : qEquiv.symm (eM y) = QuotientAddGroup.mk z :=
          qEquiv.injective ((qEquiv.apply_symm_apply _).trans hz.symm)
        change QuotientAddGroup.lift pHom.ker (rawPair 0) (hker_raw 0) (qEquiv.symm (eM y)) = 0
        rw [hq, QuotientAddGroup.lift_mk', map_zero, AddMonoidHom.zero_apply]
      map_add' := fun d₁ d₂ ↦ by
        ext y
        obtain ⟨z, hz⟩ := hp_surj (eM y)
        have hq : qEquiv.symm (eM y) = QuotientAddGroup.mk z :=
          qEquiv.injective ((qEquiv.apply_symm_apply _).trans hz.symm)
        change QuotientAddGroup.lift pHom.ker (rawPair (d₁ + d₂)) (hker_raw (d₁ + d₂))
            (qEquiv.symm (eM y)) =
          QuotientAddGroup.lift pHom.ker (rawPair d₁) (hker_raw d₁) (qEquiv.symm (eM y)) +
            QuotientAddGroup.lift pHom.ker (rawPair d₂) (hker_raw d₂) (qEquiv.symm (eM y))
        rw [hq, QuotientAddGroup.lift_mk', QuotientAddGroup.lift_mk', QuotientAddGroup.lift_mk',
          map_add, AddMonoidHom.add_apply] }
  have hker_sub : Ψ.ker ≤ δ.ker := fun d hd ↦
    AddMonoidHom.mem_ker.mpr <| hzero_imp d fun z ↦ by
      have hy := DFunLike.congr_fun (AddMonoidHom.mem_ker.mp hd) (eM.symm (pHom z))
      have hq : qEquiv.symm (eM (eM.symm (pHom z))) = QuotientAddGroup.mk z :=
        qEquiv.injective ((qEquiv.apply_symm_apply _).trans (eM.apply_symm_apply (pHom z)))
      have hy' : QuotientAddGroup.lift pHom.ker (rawPair d) (hker_raw d)
          (qEquiv.symm (eM (eM.symm (pHom z)))) = 0 := hy
      rwa [hq, QuotientAddGroup.lift_mk'] at hy'
  let descδ : (D ⧸ Ψ.ker) →+ S_mod := QuotientAddGroup.lift Ψ.ker δ hker_sub
  have hdesc_surj : Function.Surjective descδ := fun x ↦ by
    obtain ⟨d, rfl⟩ := hδ_surj x
    exact ⟨QuotientAddGroup.mk d, rfl⟩
  have hcard_char : Nat.card (CharacterModule M) = Nat.card M := TauCeti.natCard_characterModule M
  have _ : Finite (CharacterModule M) :=
    Nat.finite_of_card_ne_zero (hcard_char.trans_ne Nat.card_pos.ne')
  have _ : Finite Ψ.range := Subtype.finite
  have _ : Finite (D ⧸ Ψ.ker) :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange Ψ).symm.toEquiv
  have hle1 : Nat.card S_mod ≤ Nat.card (D ⧸ Ψ.ker) :=
    Nat.card_le_card_of_surjective descδ hdesc_surj
  have hle2 : Nat.card (D ⧸ Ψ.ker) ≤ Nat.card (CharacterModule M) := by
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange Ψ).toEquiv]
    exact Nat.card_le_card_of_injective Ψ.range.subtype Subtype.val_injective
  exact (hle1.trans hle2).trans_eq hcard_char

private def modTateInternalHomH2Equiv {ℓ : ℕ} [Fact ℓ.Prime] (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ)
    (hn : 0 < n) :
    H2 (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n i) ≃+
      H2 (unramifiedOutsideGaloisGroup F S)
        (InternalHom (unramifiedOutsideGaloisGroup F S)
          (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))
          (SClosureRootsAdd F S (ℓ ^ n))) :=
  have _ := hn
  explicitMap2Equiv (unramifiedOutsideGaloisGroup F S) _ (unramifiedOutsideGaloisGroup F S) _
    (ContinuousMulEquiv.refl _)
    (AddEquiv.ofBijective (modTateToInternalHom F S hSℓ n i)
      (modTateToInternalHom_bijective F S hSℓ n i))
    continuous_of_discreteTopology continuous_of_discreteTopology
    (fun g m ↦ (modTateToInternalHom F S hSℓ n i).map_smul g m)

/-- **Finite-level Poitou–Tate Shafarevich cardinality bound**:
for every odd prime `ℓ ≠ 2`, base-universe number field `F : Type`, finite set
`S ⊇ primesAboveSet F ℓ`, level `n : ℕ`, and integer weight `i : ℤ`,
`#Sha¹(𝓞_{F, S}, (ℤ/ℓ^nℤ)(1 - i)) ≤ #H²_cont(G_{F, S}, (ℤ/ℓ^nℤ)(i))`. -/
theorem card_modSha_le {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (F : Type) [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSfin : S.Finite) (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ) :
    Nat.card (unramifiedOutsideModTateShafarevich ℓ F S hSℓ n (1 - i)) ≤
      Nat.card (H2 (unramifiedOutsideGaloisGroup F S)
        (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n i)) := by
  let G := unramifiedOutsideGaloisGroup F S
  let χ := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
  have _ : Finite (H2 G (ModPadicTateTwist χ n i)) := finite_h2_modPadic F hSfin hSℓ n i
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have _ : Subsingleton (ZMod (ℓ ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero ℓ)
    have _ : Subsingleton (ModPadicTateTwist χ 0 (1 - i)) :=
      ⟨fun x y ↦ ModPadicTateTwist.ext (Subsingleton.elim x.val y.val)⟩
    have hsub : Subsingleton (H1 G (ModPadicTateTwist χ 0 (1 - i))) :=
      subsingleton_H1_of_subsingleton_coefficients G _
    have hsub0 : Subsingleton (unramifiedOutsideModTateShafarevich ℓ F S hSℓ 0 (1 - i)) :=
      ⟨fun x y ↦ Subtype.ext (hsub.elim x.1 y.1)⟩
    exact (@Nat.card_unique _ ⟨0⟩ hsub0).trans_le Nat.card_pos
  obtain ⟨E, hfd, hgal, hW_triv, hW_coc⟩ := exists_uniform_galois_layer F hSfin hSℓ n i
  let _ := hfd
  let _ := hgal
  let _ : NumberField E := NumberField.of_module_finite F E
  let W : Subgroup G := E.fixingSubgroup
  have _ : W.FiniteIndex := ⟨by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index (F := F)]
    exact Module.finrank_pos.ne'⟩
  have hW_actA : ∀ (w : W) (a : ModPadicTateTwist χ n (1 - i)), (w : G) • a = a := fun w a ↦
    ModPadicTateTwist.ext <| by
      have hu : Units.map (PadicInt.toZModPow n).toMonoidHom (χ w) = 1 := Units.ext (hW_triv w)
      have hz : (((χ w ^ (1 - i) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) = 1 := by
        change (Units.map (PadicInt.toZModPow n).toMonoidHom (χ w ^ (1 - i)) : ZMod (ℓ ^ n)) = 1
        rw [map_zpow, hu, one_zpow, Units.val_one]
      rw [ModPadicTateTwist.val_smul, hz, one_mul]
  let _ : Fintype S := hSfin.fintype
  let sesDual := (coindShortExact G W (ModPadicTateTwist χ n (1 - i))).dual
    (SClosureRootsAdd F S (ℓ ^ n))
    (precomp_coindShortExact_inclDistribMulActionHom_surjective G W _)
  let evalLoc (v : S) : compatLiftSubgroup F S hSℓ n i W →+
      H0 (localOutsideRange S (stdLocalSepMap F v.1))
        (DiscreteCoind G W (ModPadicTateTwist χ n (1 - i))) :=
    (Pi.evalAddMonoidHom _ v).comp
      ((AddMonoidHom.snd _ _).comp (compatLiftSubgroup F S hSℓ n i W).subtype)
  exact card_target_le_card_of_surjective_and_pairing
    (explicitCoeff2 G _ sesDual.projDistribMulActionHom continuous_of_discreteTopology)
    (surjective_dual_proj_h2 hℓ2 F hSℓ n i W) (modTateInternalHomH2Equiv F S hSℓ n i hn)
    evalLoc (localCupInvAt F S hSℓ n i W)
    (fun p _ hz ↦ sum_localCupInvAt_eq_zero_of_ker hℓ2 F hSfin hSℓ n i W p hz)
    (compatDeltaHom F S hSℓ n i W) (surjective_compatDeltaHom F S hSℓ n i W hW_actA hW_coc)
    (fun p hzero ↦ eq_constCoind_of_zero_pairing hSfin hSℓ n i W E.fixingSubgroup_isOpen E.val
      (fun _ ↦ Iff.rfl) hW_actA p hzero)

end FiniteLevelPoitouTate

/-- **Unconditional finite-level $3$-adic Shafarevich vanishing over $\mathbb{Q}$**:
for every torsion level $n \in \mathbb{N}$,
`unramifiedOutsideModTateShafarevich 3 ℚ (primesAboveSet ℚ 3) Set.Subset.rfl n (-1)` is a
subsingleton. -/
theorem ratThree_modSha_subsingleton (n : ℕ) :
    Subsingleton
      (unramifiedOutsideModTateShafarevich 3 ℚ (primesAboveSet ℚ 3) Set.Subset.rfl n (-1)) := by
  have hSfin : (primesAboveSet ℚ 3).Finite :=
    (EtaleSelmer.nonempty_and_finite_primesAboveSet ℚ 3).2
  have hM : unramifiedOutsideMaximalField ℚ (primesAboveSet ℚ 3) =
      EtaleSelmer.maximalUnramifiedField ℚ (primesAboveSet ℚ 3) :=
    (Iwasawa.unramifiedOutsideMaximalField_def ℚ _).trans
      (EtaleSelmer.unramifiedOutsideMaximalField_eq_sSup ℚ _).symm
  let eG : unramifiedOutsideGaloisGroup ℚ (primesAboveSet ℚ 3) ≃ₜ*
      EtaleSelmer.sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 3) :=
    { toFun := subextResHom hM.symm.le
      invFun := subextResHom hM.le
      left_inv := fun g ↦ by
        obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) g
        simp only [subextResHom_restrictNormal]
      right_inv := fun g ↦ by
        obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) g
        simp only [subextResHom_restrictNormal]
      map_mul' := map_mul (subextResHom hM.symm.le)
      continuous_toFun := (subextResHom hM.symm.le).continuous
      continuous_invFun := (subextResHom hM.le).continuous }
  have hχ : ∀ g₂ : EtaleSelmer.sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 3),
      unramifiedOutsideCyclotomicChar 3 ℚ _ Set.Subset.rfl (eG.symm g₂) =
        EtaleSelmer.sRamifiedCyclotomicChar 3 ℚ _ Set.Subset.rfl g₂ := fun g₂ ↦ by
    obtain ⟨σ, rfl⟩ := EtaleSelmer.surjective_sRamifiedMk ℚ _ g₂
    let σG : Gal(AlgebraicClosure ℚ/ℚ) := σ
    have hs : eG.symm (EtaleSelmer.sRamifiedMk ℚ _ σ) =
        AlgEquiv.restrictNormalHom (unramifiedOutsideMaximalField ℚ (primesAboveSet ℚ 3)) σG := by
      rw [EtaleSelmer.sRamifiedMk_apply]
      exact subextResHom_restrictNormal hM.le σG
    rw [hs, unramifiedOutsideChar_mk, EtaleSelmer.sRamifiedCyclotomicChar_mk]
  let eC : PadicTateTwist (unramifiedOutsideCyclotomicChar 3 ℚ _ Set.Subset.rfl) 2 ≃+
      PadicTateTwist (EtaleSelmer.sRamifiedCyclotomicChar 3 ℚ _ Set.Subset.rfl) 2 :=
    { toFun := fun x ↦ ⟨x.val⟩, invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let e2 := explicitMap2Equiv _ _ _ _ eG.symm eC
    ((PadicTateTwist.isInducing_val _ _).continuous_iff.mpr
      (PadicTateTwist.isInducing_val _ _).continuous)
    ((PadicTateTwist.isInducing_val _ _).continuous_iff.mpr
      (PadicTateTwist.isInducing_val _ _).continuous)
    (fun g₂ x ↦ PadicTateTwist.ext <| by
      change (eG.symm g₂ • x).val = (g₂ • (⟨x.val⟩ : PadicTateTwist _ 2)).val
      rw [PadicTateTwist.val_smul, PadicTateTwist.val_smul, hχ g₂])
  have _ : Subsingleton (H2 (EtaleSelmer.sRamifiedGaloisGroup ℚ (primesAboveSet ℚ 3))
      (PadicTateTwist (EtaleSelmer.sRamifiedCyclotomicChar 3 ℚ _ Set.Subset.rfl) 2)) :=
    (EtaleSelmer.subsingleton_and_finite_h2_padicTateTwist_rat_three 2).1
  have _ : Subsingleton (H2 (unramifiedOutsideGaloisGroup ℚ (primesAboveSet ℚ 3))
      (PadicTateTwist (unramifiedOutsideCyclotomicChar 3 ℚ _ Set.Subset.rfl) 2)) :=
    e2.injective.subsingleton
  have hsub2 : Subsingleton (H2 (unramifiedOutsideGaloisGroup ℚ (primesAboveSet ℚ 3))
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar 3 ℚ _ Set.Subset.rfl) n 2)) :=
    (surjective_toModHom_h2_padicTateTwist (by decide) ℚ _ Set.Subset.rfl n 2).subsingleton
  have hle1 : Nat.card (unramifiedOutsideModTateShafarevich 3 ℚ (primesAboveSet ℚ 3)
      Set.Subset.rfl n (1 - (2 : ℤ))) ≤ 1 :=
    (card_modSha_le (ℓ := 3) (by decide) ℚ hSfin Set.Subset.rfl n 2).trans_eq
      (@Nat.card_unique _ ⟨0⟩ hsub2)
  have _ : Finite (H1 (unramifiedOutsideGaloisGroup ℚ (primesAboveSet ℚ 3))
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar 3 ℚ _ Set.Subset.rfl) n (-1))) :=
    finite_H1_modPadicTateTwist 3 hSfin Set.Subset.rfl n (-1)
  have _ : Finite (unramifiedOutsideModTateShafarevich 3 ℚ (primesAboveSet ℚ 3)
      Set.Subset.rfl n (-1)) := Subtype.finite
  exact Finite.card_le_one_iff_subsingleton.mp hle1

end PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ModularShaDuality

end
