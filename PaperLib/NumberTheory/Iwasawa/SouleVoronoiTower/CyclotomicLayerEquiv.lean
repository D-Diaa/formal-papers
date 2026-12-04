/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.CyclotomicShaTower

import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.FieldTheory.KrullTopology
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Range
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Twisted Layer Recovery of Locally Trivial Shafarevich–Tate Groups Along Cyclotomic Towers

Following K. Iwasawa (*Ann. of Math.* (2) **98** (1973), 246–326) and C. Soulé (*Invent. Math.*
**55** (1979), 251–295, §§II–III), this module establishes local/global cyclotomic kernel
conjugation transport across finite extensions and identifies the locally trivial negative-twist
Shafarevich–Tate group `absTateShafarevich p (cyclotomicZpLayer p L n) (-e)` ($e \ge 1$) with the
twisted $\omega_{p, n}$-torsion of `discreteShaTower p L`:

1. **Procyclic conjugation invariants and local/global kernel transport**:
   `mem_conjInvariants_iff_gen` and `local_ker_conj_forward`.
2. **Cyclotomic layer Galois subgroups and procyclic quotients**:
   `layerSubgroup`, `mem_layerSubgroup_iff_dvd`, `ker_le_layerSubgroup`, `isClosed_layerSubgroup`,
   `exists_layerGalEquiv`, `layerQuotEquiv`, `pow_gen_mem_layerSubgroup`,
   `layerQuotEquiv_gen`, `hnSubgroupEquiv`, and `hnSubgroupEquiv_val`.
3. **Exact twisted layer recovery of `absTateShafarevich`**:
   `nonempty_shaLayerEquiv`, `shaLayerEquiv`, and `shaLayerEquiv_zero`.
4. **Cyclotomic layer ground realizations at $p = 3$ and $p = 5$**:
   `instPrimeTwo`, `IsLayerTwist`, `isLayerTwist_three_and_five`,
   `not_isLayerTwist_two_and_zero`, `cyclotomic_three_layer_equiv`, and
   `cyclotomic_five_layer_equiv`.
-/

public noncomputable section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField IsLocalRing
open NumberField PowerSeries
open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology Iwasawa
open PaperLib.NumberTheory.Iwasawa PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.NumberTheory.Iwasawa.FerreroWashington
open PaperLib.Iwasawa.CoatesLichtenbaumTorsion PaperLib.Iwasawa.LambdaTorsionFiniteness
open PaperLib.Iwasawa.PontryaginIwasawa PaperLib.Iwasawa.ProcyclicBase
open PaperLib.Iwasawa.ProcyclicDescent PaperLib.Iwasawa.ZpCohomology
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.WeierstrassCenterAvoid
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.CyclotomicShaTower
open scoped AdicCompletionExtension IsMulCommutative PaperLib.Iwasawa.PontryaginIwasawa
  NumberField PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.CyclotomicShaTower
  PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge Pointwise Polynomial
  PowerSeries TensorProduct Topology

namespace PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.CyclotomicLayerEquiv

attribute [local instance]
  DivisibleTateTwist.instAddCommGroup DivisibleTateTwist.instTopologicalSpace
  DivisibleTateTwist.instDiscreteTopology DivisibleTateTwist.instIsTopologicalAddGroup
  DivisibleTateTwist.instSMulG DivisibleTateTwist.instDistribMulActionG
  DivisibleTateTwist.instContinuousSMulG
  instRingHomInvPairTwist instRingHomInvPairTwistInv

universe u

/-! ### 1. Procyclic Conjugation Invariants and Local/Global Kernel Transport -/

section LocalGlobalConjTransport

private theorem shaTower_val_add {p : ℕ} [Fact p.Prime] {L : Type u} [Field L] [NumberField L]
    (x y : discreteShaTower p L) : (x + y).val = x.val + y.val := rfl

private theorem shaTower_val_sub {p : ℕ} [Fact p.Prime] {L : Type u} [Field L] [NumberField L]
    (x y : discreteShaTower p L) : (x - y).val = x.val - y.val := rfl

private theorem shaTower_val_smul {p : ℕ} [Fact p.Prime] {L : Type u} [Field L] [NumberField L]
    (r : ℤ_[p]) (x : discreteShaTower p L) : (r • x).val = r • x.val := rfl

private theorem coe_gamma_shaTower_pow (p : ℕ) [Fact p.Prime] (L : Type u) [Field L]
    [NumberField L] (k : ℕ) (x : discreteShaTower p L) :
    (((DiscreteIwasawaTowerModule.gamma (p := p) (M := discreteShaTower p L)) ^ k) x).1 =
      Additive.ofMul ((Additive.toMul x.1).comp
        ((absCyclotomicZpChar p L).ker.inverseConjugationHom ((cyclotomicGen p L) ^ k))) :=
  shaGammaEquiv_pow_val p L k x

private def trivKerEquiv {p : ℕ} [Fact p.Prime] {G H₀ : Type u} [Group G] [TopologicalSpace G]
    [Group H₀] [TopologicalSpace H₀]
    (χ : G →ₜ* ℤ_[p]ˣ) (χ₀ : H₀ →ₜ* ℤ_[p]ˣ) (K : Subgroup G) (j : ℤ)
    (hχK : ∀ k ∈ K, χ k = 1) :
    H1 K (DivisiblePadicTateTwist χ j) ≃+
      Additive (K →ₜ* Multiplicative (DivisiblePadicTateTwist χ₀ 0)) :=
  let M := DivisiblePadicTateTwist χ j
  let M₀ := DivisiblePadicTateTwist χ₀ 0
  have htriv : ∀ (k : K) (m : M), k • m = m := fun k m ↦ DivisiblePadicTateTwist.ext <| by
    change ((χ k.1 ^ j : ℤ_[p]ˣ) : ℤ_[p]) • m.val = m.val
    rw [hχK k.1 k.2, one_zpow, Units.val_one, one_smul]
  let fwdM : Multiplicative M →ₜ* Multiplicative M₀ :=
    { toFun := fun m ↦
        Multiplicative.ofAdd (DivisiblePadicTateTwist.mk (Multiplicative.toAdd m).val)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun :=
        let _ : DiscreteTopology (Multiplicative M₀) :=
          Multiplicative.toAdd.toHomeomorphOfDiscrete.symm.discreteTopology
        continuous_of_discreteTopology }
  let bwdM : Multiplicative M₀ →ₜ* Multiplicative M :=
    { toFun := fun q ↦
        Multiplicative.ofAdd (DivisiblePadicTateTwist.mk (Multiplicative.toAdd q).val)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun :=
        let _ : DiscreteTopology (Multiplicative M) :=
          Multiplicative.toAdd.toHomeomorphOfDiscrete.symm.discreteTopology
        continuous_of_discreteTopology }
  (H1EquivOfSmulEqSelf htriv).trans
    { toFun := fun f ↦ Additive.ofMul (fwdM.comp (Additive.toMul f))
      invFun := fun g ↦ Additive.ofMul (bwdM.comp (Additive.toMul g))
      left_inv := fun _ ↦ Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦ rfl
      right_inv := fun _ ↦ Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦ rfl }

private theorem trivKerEquiv_mk {p : ℕ} [Fact p.Prime] {G H₀ : Type u} [Group G]
    [TopologicalSpace G] [Group H₀] [TopologicalSpace H₀]
    (χ : G →ₜ* ℤ_[p]ˣ) (χ₀ : H₀ →ₜ* ℤ_[p]ˣ) (K : Subgroup G) (j : ℤ)
    (hχK : ∀ k ∈ K, χ k = 1) (c : Z1 K (DivisiblePadicTateTwist χ j)) (k : K) :
    (Multiplicative.toAdd (Additive.toMul
      (trivKerEquiv χ χ₀ K j hχK (c : H1 K (DivisiblePadicTateTwist χ j))) k)).val =
      (c.1 k).val := by
  dsimp only [trivKerEquiv, AddEquiv.trans_apply]
  rw [H1EquivOfSmulEqSelf_mk]
  change (Multiplicative.toAdd (Additive.toMul (Z1EquivOfSmulEqSelf _ c) k)).val = (c.1 k).val
  rw [Z1EquivOfSmulEqSelf_apply, toAdd_ofAdd]

private theorem trivKerEquiv_conj {p : ℕ} [Fact p.Prime] {G H₀ : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Group H₀] [TopologicalSpace H₀]
    (χ : G →ₜ* ℤ_[p]ˣ) (χ₀ : H₀ →ₜ* ℤ_[p]ˣ) (K : Subgroup G) [K.Normal]
    (j : ℤ) (hχK : ∀ k ∈ K, χ k = 1) (g : G) (y : H1 K (DivisiblePadicTateTwist χ j))
    (k : K) :
    (Multiplicative.toAdd (Additive.toMul
      (trivKerEquiv χ χ₀ K j hχK (explicitConj1 K g y)) k)).val =
      ((χ g ^ j : ℤ_[p]ˣ) : ℤ_[p]) •
        (Multiplicative.toAdd (Additive.toMul
          (trivKerEquiv χ χ₀ K j hχK y) (K.inverseConjugationHom g k))).val := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [explicitConj1_eq_explicitMap1 K g continuous_of_discreteTopology
    (K.inverseConjugationHom_smul g), explicitMap1_mk, trivKerEquiv_mk, trivKerEquiv_mk,
    cocyclesMap1_apply]
  rfl

/-- Topological generator characterization of `H1ConjInvariants U M K` when $U / K \simeq
\mathbb{Z}_p$ (`\label{lem:svt-cle-local-conj}`). -/
theorem mem_conjInvariants_iff_gen {p : ℕ} [Fact p.Prime] {U : Type u} [Group U]
    [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [TotallyDisconnectedSpace U]
    (K : Subgroup U) [K.Normal] (hKc : IsClosed (K : Set U))
    (κ : (U ⧸ K) ≃ₜ* Multiplicative ℤ_[p]) {γ : U}
    (hγ : QuotientGroup.mk (s := K) γ = κ.symm (Multiplicative.ofAdd 1))
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [IsTopologicalAddGroup M] [DistribMulAction U M] [ContinuousSMul U M]
    (z : H1 K M) :
    z ∈ H1ConjInvariants U M K ↔ explicitConj1 K γ z = z := by
  let _ : DistribMulAction (U ⧸ K) (DiscreteH1 K M) := instDistribMulActionQuotH1 K
  have hcontQ : ContinuousSMul (U ⧸ K) (DiscreteH1 K M) := instContinuousSMulQuotH1 K
  let _ : DistribMulAction (Multiplicative ℤ_[p]) (DiscreteH1 K M) :=
    DistribMulAction.compHom (DiscreteH1 K M) κ.symm.toMulEquiv.toMonoidHom
  have _ : ContinuousSMul (Multiplicative ℤ_[p]) (DiscreteH1 K M) :=
    { continuous_smul := hcontQ.continuous_smul.comp
        ((κ.symm.continuous.comp continuous_fst).prodMk continuous_snd) }
  have _ := hKc
  rw [mem_H1ConjInvariants_iff]
  refine ⟨fun hz ↦ hz γ, fun hgen u ↦ ?_⟩
  let dz : DiscreteH1 K M := (discreteH1Equiv K M).symm z
  obtain ⟨b, hb, _⟩ := existsUnique_stabilizer_eq_padicIntClosedLevel p dz
  let Stab : ClosedSubgroup (Multiplicative ℤ_[p]) :=
    ⟨MulAction.stabilizer (Multiplicative ℤ_[p]) dz,
      hb ▸ (padicIntClosedLevel p b).isClosed'⟩
  have h1_mem : Multiplicative.ofAdd (1 : ℤ_[p]) ∈ Stab := by
    change κ.symm (Multiplicative.ofAdd 1) • dz = dz
    rw [← hγ]
    apply (discreteH1Equiv K M).injective
    rw [discreteH1_quot_smul_mk, AddEquiv.apply_symm_apply, hgen]
  have htop := closedSubgroup_eq_top_of_one p Stab h1_mem
  have hu_fix : κ.symm (κ (QuotientGroup.mk (s := K) u)) • dz = dz :=
    (htop ▸ trivial : κ (QuotientGroup.mk (s := K) u) ∈ Stab)
  rw [ContinuousMulEquiv.symm_apply_apply] at hu_fix
  have hval := congrArg (discreteH1Equiv K M) hu_fix
  rwa [discreteH1_quot_smul_mk, AddEquiv.apply_symm_apply] at hval

private theorem exists_algLift_ringMap {K L : Type u} [Field K] [Field L] (f : K →+* L) :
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
  exact ⟨g.toRingHom, RingHom.ext g.commutes, fun σ x ↦
    (((σ : Gal(AlgebraicClosure L/L)).restrictScalarsHom K).restrictNormal_commutes
      (AlgebraicClosure K) x).symm⟩

private def closureLiftEquiv {F E : Type u} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure E) :
    AlgebraicClosure F ≃ₐ[F] AlgebraicClosure E := by
  let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure E) := g.toRingHom.toAlgebra
  have _ : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure E) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (g.commutes c).symm
  have _ : Algebra.IsIntegral F E := Algebra.IsIntegral.of_finite F E
  have _ : Algebra.IsIntegral F (AlgebraicClosure E) := Algebra.IsIntegral.trans E
  have _ : Algebra.IsIntegral (AlgebraicClosure F) (AlgebraicClosure E) :=
    Algebra.IsIntegral.tower_top F
  exact AlgEquiv.ofBijective g IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- Forward local-to-global cyclotomic kernel conjugation transport across a number field extension
$E / L$ (`\label{lem:svt-cle-local-conj}`). -/
theorem local_ker_conj_forward (p : ℕ) [Fact p.Prime] (L E : Type u) [Field L]
    [NumberField L] [Field E] [NumberField E] [Algebra L E]
    (w : HeightOneSpectrum (𝓞 E))
    {σ : Field.absoluteGaloisGroup (w.adicCompletion E)}
    (hσ : σ ∈ (absCyclotomicZpChar p (w.adicCompletion E)).ker) :
    ∃ (v : HeightOneSpectrum (𝓞 L))
      (σ_v : Field.absoluteGaloisGroup (v.adicCompletion L))
      (_ : σ_v ∈ (absCyclotomicZpChar p (v.adicCompletion L)).ker)
      (τ₀ : Field.absoluteGaloisGroup L),
      Field.absoluteGaloisGroup.map (algebraMap L E)
        (Field.absoluteGaloisGroup.map (algebraMap E (w.adicCompletion E)) σ) =
        τ₀⁻¹ * Field.absoluteGaloisGroup.map (algebraMap L (v.adicCompletion L)) σ_v * τ₀ := by
  let v : HeightOneSpectrum (𝓞 L) := w.under (𝓞 L)
  have _ : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let Lv := v.adicCompletion L
  let Ew := w.adicCompletion E
  let _ : Algebra L (AlgebraicClosure Ew) :=
    ((algebraMap Ew (AlgebraicClosure Ew)).comp (algebraMap L Ew)).toAlgebra
  obtain ⟨gLLv, cLLv, galLLv⟩ := exists_algLift_ringMap (algebraMap L Lv)
  obtain ⟨gLvEw, cLvEw, galLvEw⟩ := exists_algLift_ringMap (algebraMap Lv Ew)
  obtain ⟨gLE, cLE, galLE⟩ := exists_algLift_ringMap (algebraMap L E)
  obtain ⟨gEEw, cEEw, galEEw⟩ := exists_algLift_ringMap (algebraMap E Ew)
  let α₁ : AlgebraicClosure L →ₐ[L] AlgebraicClosure Ew :=
    { toRingHom := gLvEw.comp gLLv
      commutes' := fun c ↦ by
        change gLvEw ((gLLv.comp (algebraMap L (AlgebraicClosure L))) c) = _
        rw [cLLv, RingHom.comp_apply]
        change (gLvEw.comp (algebraMap Lv (AlgebraicClosure Lv))) (algebraMap L Lv c) = _
        rw [cLvEw, RingHom.comp_apply, HeightOneSpectrum.algebraMap_eq_completionAlgHom v w]
        exact congrArg (algebraMap Ew (AlgebraicClosure Ew))
          ((HeightOneSpectrum.completionAlgHom v w).commutes c) }
  let α₂ : AlgebraicClosure L →ₐ[L] AlgebraicClosure Ew :=
    { toRingHom := gEEw.comp gLE
      commutes' := fun c ↦ by
        change gEEw ((gLE.comp (algebraMap L (AlgebraicClosure L))) c) = _
        rw [cLE, RingHom.comp_apply]
        change (gEEw.comp (algebraMap E (AlgebraicClosure E))) (algebraMap L E c) = _
        rw [cEEw, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply L E Ew c]
        rfl }
  obtain ⟨τ₀G, hτ₀⟩ := α₁.exists_comp_eq_of_normal α₂
  let τ₀ : Field.absoluteGaloisGroup L := τ₀G
  let mapLLv := Field.absoluteGaloisGroup.map (algebraMap L Lv)
  let mapLvEw := Field.absoluteGaloisGroup.map (algebraMap Lv Ew)
  let mapLE := Field.absoluteGaloisGroup.map (algebraMap L E)
  let mapEEw := Field.absoluteGaloisGroup.map (algebraMap E Ew)
  have hσ_Lv : mapLvEw σ ∈ (absCyclotomicZpChar p Lv).ker := by
    rw [MonoidHom.mem_ker]
    change absCyclotomicZpChar p Lv (mapLvEw σ) = 1
    rw [absCyclotomicZpChar_apply, localCyclotomicCharacter_map, ← absCyclotomicZpChar_apply]
    exact hσ
  refine ⟨v, mapLvEw σ, hσ_Lv, τ₀, AlgEquiv.ext fun y ↦ τ₀G.injective <| α₁.injective ?_⟩
  have hα₂ : ∀ u, α₁ (τ₀G u) = α₂ u := AlgHom.congr_fun hτ₀
  have hcomm₁ : ∀ u, α₁ (DFunLike.coe (F := Gal(AlgebraicClosure L/L)) (mapLLv (mapLvEw σ)) u) =
      DFunLike.coe (F := Gal(AlgebraicClosure Ew/Ew)) σ (α₁ u) := fun u ↦
    (congrArg gLvEw (galLLv (mapLvEw σ) u).symm).trans (galLvEw σ (gLLv u)).symm
  have hcomm₂ : ∀ u, α₂ (DFunLike.coe (F := Gal(AlgebraicClosure L/L)) (mapLE (mapEEw σ)) u) =
      DFunLike.coe (F := Gal(AlgebraicClosure Ew/Ew)) σ (α₂ u) := fun u ↦
    (congrArg gEEw (galLE (mapEEw σ) u).symm).trans (galEEw σ (gLE u)).symm
  calc α₁ (τ₀G (DFunLike.coe (F := Gal(AlgebraicClosure L/L)) (mapLE (mapEEw σ)) y))
      = DFunLike.coe (F := Gal(AlgebraicClosure Ew/Ew)) σ (α₂ y) := (hα₂ _).trans (hcomm₂ y)
    _ = DFunLike.coe (F := Gal(AlgebraicClosure Ew/Ew)) σ (α₁ (τ₀G y)) :=
        congrArg _ (hα₂ y).symm
    _ = α₁ (DFunLike.coe (F := Gal(AlgebraicClosure L/L)) (mapLLv (mapLvEw σ)) (τ₀G y)) :=
        (hcomm₁ (τ₀G y)).symm
    _ = α₁ (τ₀G (DFunLike.coe (F := Gal(AlgebraicClosure L/L))
          (τ₀⁻¹ * mapLLv (mapLvEw σ) * τ₀) y)) :=
        congrArg α₁ (τ₀G.apply_symm_apply _).symm

private theorem local_ker_conj_backward (p : ℕ) [Fact p.Prime] (L E : Type u) [Field L]
    [NumberField L] [Field E] [NumberField E] [Algebra L E]
    (e_E : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure E)
    (he_E : ∀ (σ : Field.absoluteGaloisGroup E) (z : AlgebraicClosure L),
      DFunLike.coe (F := Gal(AlgebraicClosure E/E)) σ (e_E z) =
        e_E (DFunLike.coe (F := Gal(AlgebraicClosure L/L))
          (Field.absoluteGaloisGroup.map (algebraMap L E) σ) z))
    {U : Subgroup (Field.absoluteGaloisGroup L)}
    (hU_fix : ∀ g ∈ U, ∀ a : E,
      DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g
        (e_E.symm (algebraMap E (AlgebraicClosure E) a)) =
        e_E.symm (algebraMap E (AlgebraicClosure E) a))
    (hfix_U : ∀ g : Field.absoluteGaloisGroup L,
      (∀ a : E, DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g
        (e_E.symm (algebraMap E (AlgebraicClosure E) a)) =
        e_E.symm (algebraMap E (AlgebraicClosure E) a)) → g ∈ U)
    (hker_U : (absCyclotomicZpChar p L).ker ≤ U)
    (v : HeightOneSpectrum (𝓞 L))
    {σ_v : Field.absoluteGaloisGroup (v.adicCompletion L)}
    (hσ_v : σ_v ∈ (absCyclotomicZpChar p (v.adicCompletion L)).ker)
    (τ : Field.absoluteGaloisGroup L) :
    ∃ (w : HeightOneSpectrum (𝓞 E))
      (σ_w : Field.absoluteGaloisGroup (w.adicCompletion E))
      (_ : σ_w ∈ (absCyclotomicZpChar p (w.adicCompletion E)).ker)
      (u : U),
      Field.absoluteGaloisGroup.map (algebraMap L E)
        (Field.absoluteGaloisGroup.map (algebraMap E (w.adicCompletion E)) σ_w) =
        u.1⁻¹ * (τ⁻¹ * Field.absoluteGaloisGroup.map (algebraMap L (v.adicCompletion L)) σ_v * τ) *
          u.1 := by
  classical
  let Lv := v.adicCompletion L
  let ιE : E →ₐ[L] AlgebraicClosure L :=
    e_E.symm.toAlgHom.comp (IsScalarTower.toAlgHom L E (AlgebraicClosure E))
  obtain ⟨gLv, hgLv_c, hgLv_gal⟩ := exists_algLift_ringMap (algebraMap L Lv)
  let algLift : AlgebraicClosure L →ₐ[L] AlgebraicClosure Lv :=
    { gLv with
      commutes' := fun c ↦ (RingHom.congr_fun hgLv_c c).trans
        (IsScalarTower.algebraMap_apply L Lv (AlgebraicClosure Lv) c).symm }
  let τG : Gal(AlgebraicClosure L/L) := τ
  let algLift_τ : AlgebraicClosure L →ₐ[L] AlgebraicClosure Lv := algLift.comp τG.toAlgHom
  let φ : E →ₐ[L] AlgebraicClosure Lv := algLift_τ.comp ιE
  obtain ⟨w, hw_lies, ψ, hψ_eq⟩ := TauCeti.exists_algHom_adicCompletion_eq E v φ
  let _ : w.asIdeal.LiesOver v.asIdeal := hw_lies
  let Ew := w.adicCompletion E
  let h₀ : (absCyclotomicZpChar p L).ker := ⟨_, locConj_mem_ker p L v hσ_v τ⟩
  have hσ_v_gal : ∀ z : AlgebraicClosure L,
      DFunLike.coe (F := Gal(AlgebraicClosure Lv/Lv)) σ_v (algLift_τ z) =
        algLift_τ (DFunLike.coe (F := Gal(AlgebraicClosure L/L)) h₀.1 z) := fun z ↦ by
    change DFunLike.coe (F := Gal(AlgebraicClosure Lv/Lv)) σ_v (gLv (τG z)) =
      gLv (τG (DFunLike.coe (F := Gal(AlgebraicClosure L/L))
        (τ⁻¹ * Field.absoluteGaloisGroup.map (algebraMap L Lv) σ_v * τ) z))
    rw [hgLv_gal σ_v (τG z)]
    exact congrArg gLv (τG.apply_symm_apply _).symm
  have hfix_ψ : ∀ y : Ew,
      DFunLike.coe (F := Gal(AlgebraicClosure Lv/Lv)) σ_v (ψ y) = ψ y := fun y ↦ by
    let σK : Gal(AlgebraicClosure Lv/Lv) := σ_v
    let wSub : {w' : HeightOneSpectrum (𝓞 E) // w'.asIdeal.LiesOver v.asIdeal} := ⟨w, hw_lies⟩
    let evW : (Lv ⊗[L] E) →ₐ[Lv] Ew :=
      (Pi.evalAlgHom _ (fun w' : {w' : HeightOneSpectrum (𝓞 E) //
        w'.asIdeal.LiesOver v.asIdeal} ↦ w'.1.adicCompletion E) wSub).comp
        (v.adicCompletionSemilocalEquiv L (𝓞 E) E).toAlgHom
    obtain ⟨uTen, huTen⟩ := (v.adicCompletionSemilocalEquiv L (𝓞 E) E).surjective
      (Function.update (0 : ∀ w' : {w' : HeightOneSpectrum (𝓞 E) //
        w'.asIdeal.LiesOver v.asIdeal}, w'.1.adicCompletion E) wSub y)
    have hev_u : evW uTen = y := by
      change v.adicCompletionSemilocalEquiv L (𝓞 E) E uTen wSub = y
      rw [huTen, Function.update_self]
    have hcomp_eq : ψ.comp evW = (σK.toAlgHom.comp ψ).comp evW := by
      apply Algebra.TensorProduct.ext
      · ext
      · ext a
        change ψ (v.adicCompletionSemilocalEquiv L (𝓞 E) E (1 ⊗ₜ[L] a) wSub) =
          σK (ψ (v.adicCompletionSemilocalEquiv L (𝓞 E) E (1 ⊗ₜ[L] a) wSub))
        rw [v.adicCompletionSemilocalEquiv_tmul, map_one, one_mul, (hψ_eq a).symm]
        change φ a = DFunLike.coe (F := Gal(AlgebraicClosure Lv/Lv)) σ_v (algLift_τ (ιE a))
        rw [hσ_v_gal (ιE a)]
        exact congrArg algLift_τ (hU_fix h₀.1 (hker_U h₀.2) a).symm
    have hval := AlgHom.congr_fun hcomp_eq uTen
    simp only [AlgHom.comp_apply, hev_u] at hval
    exact hval.symm
  let _ : Algebra Ew (AlgebraicClosure Lv) := ψ.toRingHom.toAlgebra
  have _ : IsScalarTower Lv Ew (AlgebraicClosure Lv) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (ψ.commutes c).symm
  have _ : Module.Finite Lv ψ.fieldRange := Module.Finite.equiv ψ.equivFieldRange.toLinearEquiv
  have _ : FiniteDimensional Lv Ew := Module.Finite.equiv ψ.equivFieldRange.symm.toLinearEquiv
  have _ : Algebra.IsAlgebraic Lv Ew := Algebra.IsAlgebraic.of_finite Lv Ew
  have _ : Algebra.IsAlgebraic Lv (AlgebraicClosure Lv) := AlgebraicClosure.isAlgebraic Lv
  have _ : Algebra.IsAlgebraic Ew (AlgebraicClosure Lv) :=
    Algebra.IsAlgebraic.tower_top (K := Lv) (L := Ew) (A := AlgebraicClosure Lv)
  let lift_w : AlgebraicClosure Lv →ₐ[Ew] AlgebraicClosure Ew := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure Lv) (AlgebraicClosure Ew) := lift_w.toRingHom.toAlgebra
  have _ : IsScalarTower Ew (AlgebraicClosure Lv) (AlgebraicClosure Ew) :=
    IsScalarTower.of_algebraMap_eq fun y ↦ (lift_w.commutes y).symm
  have _ : Algebra.IsAlgebraic Ew (AlgebraicClosure Ew) := AlgebraicClosure.isAlgebraic Ew
  have _ : Algebra.IsIntegral Ew (AlgebraicClosure Ew) := Algebra.IsAlgebraic.isIntegral
  have _ : Algebra.IsIntegral (AlgebraicClosure Lv) (AlgebraicClosure Ew) :=
    Algebra.IsIntegral.tower_top Ew
  let e_w : AlgebraicClosure Lv ≃ₐ[Ew] AlgebraicClosure Ew :=
    AlgEquiv.ofBijective lift_w IsAlgClosed.algebraMap_bijective_of_isIntegral
  let σ_wG : Gal(AlgebraicClosure Ew/Ew) :=
    AlgEquiv.ofRingEquiv
      (f := e_w.symm.toRingEquiv.trans
        ((σ_v : Gal(AlgebraicClosure Lv/Lv)).toRingEquiv.trans e_w.toRingEquiv))
      fun y ↦ by
        change e_w (DFunLike.coe (F := Gal(AlgebraicClosure Lv/Lv)) σ_v
          (e_w.symm (algebraMap Ew (AlgebraicClosure Ew) y))) =
          algebraMap Ew (AlgebraicClosure Ew) y
        rw [e_w.symm.commutes y]
        exact (congrArg e_w (hfix_ψ y)).trans (e_w.commutes y)
  let σ_w : Field.absoluteGaloisGroup Ew := σ_wG
  obtain ⟨gEw, hgEw_c, hgEw_gal⟩ := exists_algLift_ringMap (algebraMap E Ew)
  let gEwAlg : AlgebraicClosure E →ₐ[E] AlgebraicClosure Ew :=
    { gEw with
      commutes' := fun a ↦ (RingHom.congr_fun hgEw_c a).trans
        (IsScalarTower.algebraMap_apply E Ew (AlgebraicClosure Ew) a).symm }
  let _ : Algebra L (AlgebraicClosure Ew) :=
    ((algebraMap Ew (AlgebraicClosure Ew)).comp (algebraMap L Ew)).toAlgebra
  let α₁ : AlgebraicClosure L →ₐ[L] AlgebraicClosure Ew :=
    { (e_w.toAlgHom.toRingHom.comp algLift_τ.toRingHom) with
      commutes' := fun c ↦ by
        change e_w (algLift_τ (algebraMap L (AlgebraicClosure L) c)) =
          algebraMap Ew (AlgebraicClosure Ew) (algebraMap L Ew c)
        calc e_w (algLift_τ (algebraMap L (AlgebraicClosure L) c))
            = e_w (algebraMap Lv (AlgebraicClosure Lv) (algebraMap L Lv c)) := by
                rw [algLift_τ.commutes c,
                  IsScalarTower.algebraMap_apply L Lv (AlgebraicClosure Lv) c]
          _ = e_w (ψ (algebraMap Lv Ew (algebraMap L Lv c))) :=
                congrArg e_w (ψ.commutes (algebraMap L Lv c)).symm
          _ = algebraMap Ew (AlgebraicClosure Ew) (algebraMap Lv Ew (algebraMap L Lv c)) :=
                e_w.commutes _
          _ = algebraMap Ew (AlgebraicClosure Ew) (algebraMap L Ew c) := by
                rw [HeightOneSpectrum.algebraMap_eq_completionAlgHom v w]
                exact congrArg (algebraMap Ew (AlgebraicClosure Ew))
                  ((HeightOneSpectrum.completionAlgHom v w).commutes c) }
  let α₂ : AlgebraicClosure L →ₐ[L] AlgebraicClosure Ew :=
    { (gEwAlg.toRingHom.comp e_E.toAlgHom.toRingHom) with
      commutes' := fun c ↦ by
        change gEwAlg (e_E (algebraMap L (AlgebraicClosure L) c)) =
          algebraMap Ew (AlgebraicClosure Ew) (algebraMap L Ew c)
        rw [e_E.commutes c, IsScalarTower.algebraMap_apply L E (AlgebraicClosure E) c,
          gEwAlg.commutes, IsScalarTower.algebraMap_apply E Ew (AlgebraicClosure Ew),
          IsScalarTower.algebraMap_apply L E Ew c] }
  obtain ⟨uG, huG⟩ := α₁.exists_comp_eq_of_normal α₂
  have hu_fix : ∀ a : E, uG (ιE a) = ιE a := fun a ↦ α₁.injective <| by
    have hα₁₂ : α₁ (uG (ιE a)) = α₂ (ιE a) := AlgHom.congr_fun huG (ιE a)
    have h2 : α₂ (ιE a) = algebraMap Ew (AlgebraicClosure Ew) (algebraMap E Ew a) := by
      change gEwAlg (e_E (e_E.symm (algebraMap E (AlgebraicClosure E) a))) = _
      rw [e_E.apply_symm_apply, gEwAlg.commutes,
        IsScalarTower.algebraMap_apply E Ew (AlgebraicClosure Ew)]
    have h1 : α₁ (ιE a) = algebraMap Ew (AlgebraicClosure Ew) (algebraMap E Ew a) := by
      change e_w (φ a) = _
      rw [hψ_eq a]
      exact e_w.commutes (algebraMap E Ew a)
    exact hα₁₂.trans (h2.trans h1.symm)
  let u_el : U := ⟨uG, hfix_U uG hu_fix⟩
  let mapLE := Field.absoluteGaloisGroup.map (algebraMap L E)
  let mapEEw := Field.absoluteGaloisGroup.map (algebraMap E Ew)
  have hconj_w : mapLE (mapEEw σ_w) = u_el.1⁻¹ * h₀.1 * u_el.1 :=
    AlgEquiv.ext fun z₀ ↦ uG.injective <| α₁.injective <| by
      have hα₁₂ : ∀ b, α₁ (uG b) = α₂ b := AlgHom.congr_fun huG
      have hlhs : α₂ (DFunLike.coe (F := Gal(AlgebraicClosure L/L))
          (mapLE (mapEEw σ_w)) z₀) = σ_wG (α₂ z₀) := by
        change gEw (e_E (DFunLike.coe (F := Gal(AlgebraicClosure L/L))
          (mapLE (mapEEw σ_w)) z₀)) = σ_wG (gEw (e_E z₀))
        rw [← he_E (mapEEw σ_w) z₀, ← hgEw_gal σ_w (e_E z₀)]
      have hrhs : σ_wG (α₁ (uG z₀)) = α₁ (DFunLike.coe (F := Gal(AlgebraicClosure L/L))
          h₀.1 (uG z₀)) := by
        change e_w (DFunLike.coe (F := Gal(AlgebraicClosure Lv/Lv)) σ_v
          (e_w.symm (e_w (algLift_τ (uG z₀))))) = e_w (algLift_τ _)
        rw [e_w.symm_apply_apply, hσ_v_gal (uG z₀)]
      calc α₁ (uG (DFunLike.coe (F := Gal(AlgebraicClosure L/L)) (mapLE (mapEEw σ_w)) z₀))
          = σ_wG (α₂ z₀) := (hα₁₂ _).trans hlhs
        _ = σ_wG (α₁ (uG z₀)) := congrArg σ_wG (hα₁₂ z₀).symm
        _ = α₁ (DFunLike.coe (F := Gal(AlgebraicClosure L/L)) h₀.1 (uG z₀)) := hrhs
        _ = α₁ (uG (DFunLike.coe (F := Gal(AlgebraicClosure L/L))
              (u_el.1⁻¹ * h₀.1 * u_el.1) z₀)) :=
            congrArg α₁ (uG.apply_symm_apply _).symm
  have hσ_w_ker : σ_w ∈ (absCyclotomicZpChar p Ew).ker := by
    rw [MonoidHom.mem_ker]
    change absCyclotomicZpChar p Ew σ_w = 1
    rw [absCyclotomicZpChar_apply, ← localCyclotomicCharacter_map p (algebraMap E Ew) σ_w,
      ← localCyclotomicCharacter_map p (algebraMap L E) (mapEEw σ_w),
      ← absCyclotomicZpChar_apply, hconj_w]
    simpa [mul_assoc] using (instKerNormal p L).conj_mem h₀.1 h₀.2 u_el.1⁻¹
  exact ⟨w, σ_w, hσ_w_ker, u_el, hconj_w⟩

end LocalGlobalConjTransport

/-! ### 2. Cyclotomic Layer Galois Subgroups and Procyclic Quotients -/

section LayerGaloisSubgroups

/-- Fixing subgroup inside `Field.absoluteGaloisGroup L` of the $n$-th cyclotomic layer
`cyclotomicZpLayer p L n` (`\label{def:svt-cle-layer-subgroup}`). -/
@[expose]
def layerSubgroup (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [NumberField L]
    (n : ℕ) : Subgroup (Field.absoluteGaloisGroup L) :=
  ((cyclotomicZpLayer p L n).map (cyclotomicZpExtension p L).val).fixingSubgroup

/-- Divisibility criterion $p^n \mid \kappa(\bar{\sigma})$ for membership in `layerSubgroup p L n`
(`\label{def:svt-cle-layer-subgroup}`). -/
theorem mem_layerSubgroup_iff_dvd (p : ℕ) [Fact p.Prime] (L : Type u) [Field L]
    [NumberField L] (n : ℕ) (σ : Field.absoluteGaloisGroup L) :
    σ ∈ layerSubgroup p L n ↔
      (p : ℤ_[p]) ^ n ∣
        (cyclotomicQuotEquiv p L
          (QuotientGroup.mk (s := (absCyclotomicZpChar p L).ker) σ)).toAdd :=
  Classical.choose_spec (exists_cyclotomicQuotEquiv p L) n σ

/-- Containment `(absCyclotomicZpChar p L).ker ≤ layerSubgroup p L n`
(`\label{def:svt-cle-layer-subgroup}`). -/
theorem ker_le_layerSubgroup (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [NumberField L]
    (n : ℕ) : (absCyclotomicZpChar p L).ker ≤ layerSubgroup p L n := fun σ hσ ↦ by
  rw [mem_layerSubgroup_iff_dvd, (QuotientGroup.eq_one_iff σ).mpr hσ, map_one, toAdd_one]
  exact dvd_zero _

/-- Closedness of `layerSubgroup p L n` in the Krull topology
(`\label{def:svt-cle-layer-subgroup}`). -/
theorem isClosed_layerSubgroup (p : ℕ) [Fact p.Prime] (L : Type u) [Field L]
    [NumberField L] (n : ℕ) :
    IsClosed (layerSubgroup p L n : Set (Field.absoluteGaloisGroup L)) := by
  have hpre : (layerSubgroup p L n : Set (Field.absoluteGaloisGroup L)) =
      (fun σ ↦ cyclotomicQuotEquiv p L
        (QuotientGroup.mk (s := (absCyclotomicZpChar p L).ker) σ)) ⁻¹'
        ((padicIntClosedLevel p n).toSubgroup : Set (Multiplicative ℤ_[p])) := by
    ext σ
    change σ ∈ layerSubgroup p L n ↔ _ ∈ padicIntClosedLevel p n
    rw [mem_layerSubgroup_iff_dvd, mem_padicIntClosedLevel_iff]
  rw [hpre]
  exact (padicIntClosedLevel p n).isClosed'.preimage
    ((cyclotomicQuotEquiv p L).continuous.comp continuous_quotient_mk')

private theorem layerGal_surj_and_equiv (p : ℕ) [Fact p.Prime] (L : Type u) [Field L]
    [NumberField L] (n : ℕ) :
    ∃ (e_n : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure (cyclotomicZpLayer p L n))
      (toUn : Field.absoluteGaloisGroup (cyclotomicZpLayer p L n) ≃ₜ* layerSubgroup p L n),
      (∀ (σ : Field.absoluteGaloisGroup (cyclotomicZpLayer p L n)) (z : AlgebraicClosure L),
        DFunLike.coe (F := Gal(AlgebraicClosure (cyclotomicZpLayer p L n)/cyclotomicZpLayer p L n))
          σ (e_n z) =
          e_n (DFunLike.coe (F := Gal(AlgebraicClosure L/L))
            (Field.absoluteGaloisGroup.map (algebraMap L (cyclotomicZpLayer p L n)) σ) z)) ∧
      (∀ g ∈ layerSubgroup p L n, ∀ b : cyclotomicZpLayer p L n,
        DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g
          (e_n.symm (algebraMap _ (AlgebraicClosure (cyclotomicZpLayer p L n)) b)) =
          e_n.symm (algebraMap _ (AlgebraicClosure (cyclotomicZpLayer p L n)) b)) ∧
      (∀ g : Field.absoluteGaloisGroup L,
        (∀ b : cyclotomicZpLayer p L n,
          DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g
            (e_n.symm (algebraMap _ (AlgebraicClosure (cyclotomicZpLayer p L n)) b)) =
            e_n.symm (algebraMap _ (AlgebraicClosure (cyclotomicZpLayer p L n)) b)) →
          g ∈ layerSubgroup p L n) ∧
      (∀ σ : Field.absoluteGaloisGroup (cyclotomicZpLayer p L n),
        (toUn σ : Field.absoluteGaloisGroup L) =
          Field.absoluteGaloisGroup.map (algebraMap L (cyclotomicZpLayer p L n)) σ) := by
  let Ln := cyclotomicZpLayer p L n
  let Mn : IntermediateField L (AlgebraicClosure L) :=
    (cyclotomicZpLayer p L n).map (cyclotomicZpExtension p L).val
  have hnorm_fix : Mn.fixingSubgroup.Normal :=
    { conj_mem := fun g hg τ ↦ by
        let gL : Field.absoluteGaloisGroup L := g
        let τL : Field.absoluteGaloisGroup L := τ
        refine (mem_layerSubgroup_iff_dvd p L n (τL * gL * τL⁻¹)).mpr ?_
        have hcomm : cyclotomicQuotEquiv p L (QuotientGroup.mk (τL * gL * τL⁻¹)) =
            cyclotomicQuotEquiv p L (QuotientGroup.mk gL) := by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
            map_mul, map_mul, map_inv, mul_comm (cyclotomicQuotEquiv p L _)]
          group
        rw [hcomm]
        exact (mem_layerSubgroup_iff_dvd p L n gL).mp hg }
  have _ : IsGalois L Mn := (InfiniteGalois.normal_iff_isGalois Mn).mp hnorm_fix
  have _ : Normal L Mn := IsGalois.to_normal
  obtain ⟨gRing, hg_comm, he_n⟩ := exists_algLift_ringMap (algebraMap L Ln)
  let e_n : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure Ln :=
    closureLiftEquiv
      { gRing with
        commutes' := fun c ↦ (RingHom.congr_fun hg_comm c).trans
          (IsScalarTower.algebraMap_apply L Ln (AlgebraicClosure Ln) c).symm }
  let mapLLn := Field.absoluteGaloisGroup.map (algebraMap L Ln)
  have he_n' : ∀ (σ : Field.absoluteGaloisGroup Ln) (z : AlgebraicClosure L),
      DFunLike.coe (F := Gal(AlgebraicClosure Ln/Ln)) σ (e_n z) =
        e_n (DFunLike.coe (F := Gal(AlgebraicClosure L/L)) (mapLLn σ) z) := he_n
  let ιE : Ln →ₐ[L] AlgebraicClosure L :=
    e_n.symm.toAlgHom.comp (IsScalarTower.toAlgHom L Ln (AlgebraicClosure Ln))
  let ι_std : Ln →ₐ[L] AlgebraicClosure L :=
    (cyclotomicZpExtension p L).val.comp (cyclotomicZpLayer p L n).val
  have hstd_range : ι_std.fieldRange = Mn := by
    ext x
    rw [AlgHom.mem_fieldRange, IntermediateField.mem_map]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.1, a.2, ha⟩, fun ⟨y, hy, hx⟩ ↦ ⟨⟨y, hy⟩, hx⟩⟩
  let eStd : Ln ≃ₐ[L] Mn :=
    ι_std.equivFieldRange.trans (IntermediateField.equivOfEq hstd_range)
  have hrange_eq : ιE.fieldRange = Mn := by
    have hcomp_range : (ιE.comp eStd.symm.toAlgHom).fieldRange = Mn :=
      AlgHom.fieldRange_of_normal (ιE.comp eStd.symm.toAlgHom)
    ext x
    rw [← hcomp_range]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨eStd a, by simpa using ha⟩, fun ⟨b, hb⟩ ↦ ⟨eStd.symm b, hb⟩⟩
  have hU_fix : ∀ g ∈ layerSubgroup p L n, ∀ b : Ln,
      DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g (ιE b) = ιE b := fun g hg b ↦ by
    have hb_mem : ιE b ∈ Mn := hrange_eq ▸ (⟨b, rfl⟩ : ιE b ∈ ιE.fieldRange)
    exact hg ⟨ιE b, hb_mem⟩
  have hfix_U : ∀ g : Field.absoluteGaloisGroup L,
      (∀ b : Ln, DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g (ιE b) = ιE b) →
      g ∈ layerSubgroup p L n := fun g hg ↦ by
    change (g : Gal(AlgebraicClosure L/L)) ∈ Mn.fixingSubgroup
    rw [← hrange_eq]
    rintro ⟨_, b, rfl⟩
    exact hg b
  have hmem : ∀ σ : Field.absoluteGaloisGroup Ln, mapLLn σ ∈ layerSubgroup p L n := fun σ ↦
    hfix_U (mapLLn σ) fun b ↦ e_n.injective <| by
      rw [← he_n' σ (ιE b)]
      change DFunLike.coe (F := Gal(AlgebraicClosure Ln/Ln)) σ
        (e_n (e_n.symm (algebraMap Ln (AlgebraicClosure Ln) b))) =
        e_n (e_n.symm (algebraMap Ln (AlgebraicClosure Ln) b))
      rw [e_n.apply_symm_apply]
      exact (σ : Gal(AlgebraicClosure Ln/Ln)).commutes b
  have hbij : Bijective (mapLLn.toMonoidHom.codRestrict (layerSubgroup p L n) hmem) := by
    refine ⟨fun σ₁ σ₂ h12 ↦ AlgEquiv.ext fun z ↦ ?_, fun u ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := e_n.surjective z
      have hval := congrArg (fun u : layerSubgroup p L n ↦
        e_n (DFunLike.coe (F := Gal(AlgebraicClosure L/L)) u.1 y)) h12
      exact (he_n' σ₁ y).trans (hval.trans (he_n' σ₂ y).symm)
    · let uG : Gal(AlgebraicClosure L/L) := u.1
      let σG : Gal(AlgebraicClosure Ln/Ln) :=
        AlgEquiv.ofRingEquiv
          (f := e_n.symm.toRingEquiv.trans (uG.toRingEquiv.trans e_n.toRingEquiv))
          fun a ↦ by
            change e_n (uG (ιE a)) = _
            rw [hU_fix u.1 u.2 a]
            exact e_n.apply_symm_apply _
      refine ⟨σG, Subtype.ext <| AlgEquiv.ext fun z ↦ e_n.injective ((he_n' σG z).symm.trans ?_)⟩
      change e_n (uG (e_n.symm (e_n z))) = e_n (uG z)
      rw [e_n.symm_apply_apply]
  let mulEq := MulEquiv.ofBijective _ hbij
  have hcont : Continuous mulEq := mapLLn.continuous.subtype_mk hmem
  let _ : CompactSpace (Field.absoluteGaloisGroup Ln) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure Ln/Ln))
  exact ⟨e_n, ContinuousMulEquiv.mk mulEq hcont
    (hcont.continuous_symm_of_equiv_compact_to_t2 (f := mulEq.toEquiv)),
    he_n', hU_fix, hfix_U, fun _ ↦ rfl⟩

/-- Topological group isomorphism identifying `Field.absoluteGaloisGroup (cyclotomicZpLayer p L n)`
with `layerSubgroup p L n` (`\label{def:svt-cle-layer-subgroup}`). -/
theorem exists_layerGalEquiv (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [NumberField L]
    (n : ℕ) :
    ∃ toUn : Field.absoluteGaloisGroup (cyclotomicZpLayer p L n) ≃ₜ* layerSubgroup p L n,
      ∀ σ : Field.absoluteGaloisGroup (cyclotomicZpLayer p L n),
        (toUn σ : Field.absoluteGaloisGroup L) =
          Field.absoluteGaloisGroup.map (algebraMap L (cyclotomicZpLayer p L n)) σ := by
  obtain ⟨_, toUn, _, _, _, htoUn_val⟩ := layerGal_surj_and_equiv p L n
  exact ⟨toUn, htoUn_val⟩

/-- Membership $\gamma_L^{p^n} \in U_n$ (`\label{def:svt-cle-layer-subgroup}`). -/
theorem pow_gen_mem_layerSubgroup (p : ℕ) [Fact p.Prime] (L : Type u) [Field L]
    [NumberField L] (n : ℕ) :
    (cyclotomicGen p L) ^ (p ^ n) ∈ layerSubgroup p L n := by
  rw [mem_layerSubgroup_iff_dvd, QuotientGroup.mk_pow, cyclotomicGen_mk, map_pow,
    ContinuousMulEquiv.apply_symm_apply, toAdd_pow, toAdd_ofAdd, nsmul_one, Nat.cast_pow]

/-- Existence of a topological group isomorphism identifying `layerSubgroup p L n ⧸ H_n` with
`Multiplicative ℤ_[p]` sending $\gamma_L^{p^n} \bmod H_n$ to `Multiplicative.ofAdd 1`
(`\label{def:svt-cle-layer-subgroup}`). -/
theorem exists_layerQuotEquiv (p : ℕ) [Fact p.Prime] (L : Type u) [Field L]
    [NumberField L] (n : ℕ) :
    ∃ κ : (layerSubgroup p L n ⧸
        (absCyclotomicZpChar p L).ker.subgroupOf (layerSubgroup p L n)) ≃ₜ*
        Multiplicative ℤ_[p],
      (QuotientGroup.mk
        (s := (absCyclotomicZpChar p L).ker.subgroupOf (layerSubgroup p L n))
        ⟨(cyclotomicGen p L) ^ (p ^ n), pow_gen_mem_layerSubgroup p L n⟩) =
        κ.symm (Multiplicative.ofAdd 1) := by
  let U_n := layerSubgroup p L n
  let H := (absCyclotomicZpChar p L).ker
  let _ : CompactSpace (Field.absoluteGaloisGroup L) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure L/L))
  let _ : CompactSpace U_n :=
    isCompact_iff_compactSpace.mp (isClosed_layerSubgroup p L n).isCompact
  let φ_n : U_n →ₜ* Multiplicative ℤ_[p] :=
    (cyclotomicQuotEquiv p L :
      (Field.absoluteGaloisGroup L ⧸ H) →ₜ* Multiplicative ℤ_[p]).comp
      ⟨(QuotientGroup.mk' H).comp U_n.subtype,
        continuous_quotient_mk'.comp continuous_subtype_val⟩
  have hker : φ_n.toMonoidHom.ker = H.subgroupOf U_n := by
    ext u
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    change cyclotomicQuotEquiv p L (QuotientGroup.mk (s := H) u.1) = 1 ↔ u.1 ∈ H
    rw [← map_one (cyclotomicQuotEquiv p L), (cyclotomicQuotEquiv p L).injective.eq_iff,
      QuotientGroup.eq_one_iff]
  have hrange : φ_n.toMonoidHom.range = (padicIntClosedLevel p n).toSubgroup := by
    ext z
    refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ (mem_padicIntClosedLevel_iff p).mpr
      ((mem_layerSubgroup_iff_dvd p L n u.1).mp u.2), fun hz ↦ ?_⟩
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective ((cyclotomicQuotEquiv p L).symm z)
    have hg_mem : g ∈ U_n := by
      rw [mem_layerSubgroup_iff_dvd, hg, ContinuousMulEquiv.apply_symm_apply]
      exact (mem_padicIntClosedLevel_iff p).mp hz
    exact ⟨⟨g, hg_mem⟩, by
      change cyclotomicQuotEquiv p L (QuotientGroup.mk g) = z
      rw [hg, ContinuousMulEquiv.apply_symm_apply]⟩
  let eKer : (U_n ⧸ H.subgroupOf U_n) ≃ₜ* (U_n ⧸ φ_n.toMonoidHom.ker) :=
    let _ : φ_n.toMonoidHom.ker.Normal := φ_n.toMonoidHom.normal_ker
    let _ : (H.subgroupOf U_n).Normal := Subgroup.normal_subgroupOf
    ContinuousMulEquiv.mk (QuotientGroup.quotientMulEquivOfEq hker.symm)
      ((QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr continuous_quotient_mk')
      ((QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr continuous_quotient_mk')
  let κ_n := eKer.trans (rangeQuotEquiv p φ_n n hrange)
  refine ⟨κ_n, κ_n.eq_symm_apply.mpr ?_⟩
  apply (PaperLib.Iwasawa.CyclotomicTower.padicIntClosedLevelEquiv p n).injective
  apply Subtype.ext
  apply Multiplicative.toAdd.injective
  let u : U_n := ⟨(cyclotomicGen p L) ^ (p ^ n), pow_gen_mem_layerSubgroup p L n⟩
  have h1 : κ_n (QuotientGroup.mk (s := H.subgroupOf U_n) u) =
      rangeQuotEquiv p φ_n n hrange (QuotientGroup.mk (s := φ_n.toMonoidHom.ker) u) := rfl
  have h2 :
      (PaperLib.Iwasawa.CyclotomicTower.padicIntClosedLevelEquiv p n
        (κ_n (QuotientGroup.mk (s := H.subgroupOf U_n) u)) :
        Multiplicative ℤ_[p]).toAdd = (φ_n u).toAdd :=
    congrArg (fun z : padicIntClosedLevel p n ↦ (z : Multiplicative ℤ_[p]).toAdd)
      ((congrArg (PaperLib.Iwasawa.CyclotomicTower.padicIntClosedLevelEquiv p n) h1).trans
        (rangeQuotEquiv_apply p φ_n n hrange u))
  refine h2.trans ?_
  rw [PaperLib.Iwasawa.CyclotomicTower.coe_toAdd_padicIntClosedLevelEquiv, toAdd_ofAdd, mul_one]
  change (cyclotomicQuotEquiv p L (QuotientGroup.mk ((cyclotomicGen p L) ^ (p ^ n)))).toAdd =
    (p : ℤ_[p]) ^ n
  rw [QuotientGroup.mk_pow, cyclotomicGen_mk, map_pow, ContinuousMulEquiv.apply_symm_apply,
    toAdd_pow, toAdd_ofAdd, nsmul_one, Nat.cast_pow]

/-- Topological group isomorphism identifying `layerSubgroup p L n ⧸ H_n` with
`Multiplicative ℤ_[p]` (`\label{def:svt-cle-layer-subgroup}`). -/
def layerQuotEquiv (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [NumberField L]
    (n : ℕ) :
    (layerSubgroup p L n ⧸
      (absCyclotomicZpChar p L).ker.subgroupOf (layerSubgroup p L n)) ≃ₜ*
      Multiplicative ℤ_[p] :=
  Classical.choose (exists_layerQuotEquiv p L n)

/-- Topological generator evaluation of `layerQuotEquiv p L n` at $\gamma_L^{p^n}$
(`\label{def:svt-cle-layer-subgroup}`). -/
theorem layerQuotEquiv_gen (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [NumberField L]
    (n : ℕ) :
    (QuotientGroup.mk
      (s := (absCyclotomicZpChar p L).ker.subgroupOf (layerSubgroup p L n))
      ⟨(cyclotomicGen p L) ^ (p ^ n), pow_gen_mem_layerSubgroup p L n⟩) =
      (layerQuotEquiv p L n).symm (Multiplicative.ofAdd 1) :=
  Classical.choose_spec (exists_layerQuotEquiv p L n)

/-- Topological group isomorphism identifying `H.subgroupOf (layerSubgroup p L n)` with `H`
(`\label{def:svt-cle-layer-subgroup}`). -/
@[expose]
def hnSubgroupEquiv (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [NumberField L]
    (n : ℕ) :
    (absCyclotomicZpChar p L).ker.subgroupOf (layerSubgroup p L n) ≃ₜ*
      (absCyclotomicZpChar p L).ker where
  toFun h := ⟨h.1.1, h.2⟩
  invFun h := ⟨⟨h.1, ker_le_layerSubgroup p L n h.2⟩, h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Underlying element projection of `hnSubgroupEquiv` (`\label{def:svt-cle-layer-subgroup}`). -/
@[scoped simp]
theorem hnSubgroupEquiv_val (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [NumberField L]
    (n : ℕ) (h : (absCyclotomicZpChar p L).ker.subgroupOf (layerSubgroup p L n)) :
    (hnSubgroupEquiv p L n h).1 = h.1.1 :=
  rfl

private def layerHomEquiv (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [NumberField L]
    (n : ℕ) :
    Additive (((absCyclotomicZpChar p L).ker.subgroupOf (layerSubgroup p L n)) →ₜ*
      Multiplicative (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter p L) 0)) ≃+
      Additive ((absCyclotomicZpChar p L).ker →ₜ*
        Multiplicative (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter p L) 0)) where
  toFun f := Additive.ofMul ((Additive.toMul f).comp
    ⟨(hnSubgroupEquiv p L n).symm.toMonoidHom, (hnSubgroupEquiv p L n).symm.continuous⟩)
  invFun g := Additive.ofMul ((Additive.toMul g).comp
    ⟨(hnSubgroupEquiv p L n).toMonoidHom, (hnSubgroupEquiv p L n).continuous⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

end LayerGaloisSubgroups

/-! ### 3. Twisted Layer Recovery of `absTateShafarevich` -/

section TwistedLayerRecovery

private theorem divisibleResHom_mk_eq {p : ℕ} [Fact p.Prime] {G H : Type*}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (χG : G →ₜ* ℤ_[p]ˣ) (χH : H →ₜ* ℤ_[p]ˣ) (j : ℤ) (φ : H →ₜ* G)
    (hφ : ∀ h : H, χG (φ h) = χH h) (c : Z1 G (DivisiblePadicTateTwist χG j)) :
    divisibleResHom χG χH j φ hφ (c : H1 G (DivisiblePadicTateTwist χG j)) =
      ((cocyclesMap1 G (DivisiblePadicTateTwist χG j) H (DivisiblePadicTateTwist χH j) φ
        { toFun := fun m ↦ ⟨m.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        continuous_of_discreteTopology
        (fun h m ↦ DivisiblePadicTateTwist.ext <| by
          change ((χG (φ h) ^ j : ℤ_[p]ˣ) : ℤ_[p]) • m.val =
            ((χH h ^ j : ℤ_[p]ˣ) : ℤ_[p]) • m.val
          rw [hφ h]) c : Z1 H (DivisiblePadicTateTwist χH j)) :
        H1 H (DivisiblePadicTateTwist χH j)) := by
  change explicitMap1 _ _ _ _ _ _ _ _ (c : H1 G (DivisiblePadicTateTwist χG j)) = _
  exact explicitMap1_mk _ _ _ _ _ _ _ _ c

private theorem invConj_mem_ker (p : ℕ) [Fact p.Prime] (L : Type u) [Field L]
    {h : Field.absoluteGaloisGroup L} (hh : h ∈ (absCyclotomicZpChar p L).ker)
    (g : Field.absoluteGaloisGroup L) :
    g⁻¹ * h * g ∈ (absCyclotomicZpChar p L).ker := by
  have hc := (instKerNormal p L).conj_mem h hh g⁻¹
  rwa [inv_inv] at hc

private theorem abstract_layer_equiv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (L E : Type u)
    [Field L] [NumberField L] [Field E] [NumberField E] [Algebra L E]
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ p) (n : ℕ) {e : ℕ} (he : 1 ≤ e)
    (e_E : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure E)
    (toUn : Field.absoluteGaloisGroup E ≃ₜ* layerSubgroup p L n)
    (he_E : ∀ (σ : Field.absoluteGaloisGroup E) (z : AlgebraicClosure L),
      DFunLike.coe (F := Gal(AlgebraicClosure E/E)) σ (e_E z) =
        e_E (DFunLike.coe (F := Gal(AlgebraicClosure L/L))
          (Field.absoluteGaloisGroup.map (algebraMap L E) σ) z))
    (hU_fix : ∀ g ∈ layerSubgroup p L n, ∀ b : E,
      DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g
        (e_E.symm (algebraMap E (AlgebraicClosure E) b)) =
        e_E.symm (algebraMap E (AlgebraicClosure E) b))
    (hfix_U : ∀ g : Field.absoluteGaloisGroup L,
      (∀ b : E, DFunLike.coe (F := Gal(AlgebraicClosure L/L)) g
        (e_E.symm (algebraMap E (AlgebraicClosure E) b)) =
        e_E.symm (algebraMap E (AlgebraicClosure E) b)) → g ∈ layerSubgroup p L n)
    (htoUn_val : ∀ σ : Field.absoluteGaloisGroup E,
      (toUn σ : Field.absoluteGaloisGroup L) =
        Field.absoluteGaloisGroup.map (algebraMap L E) σ) :
    Nonempty (absTateShafarevich p E (-(e : ℤ)) ≃+
      LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ (discreteShaTower p L)
        (twistRingEquiv ((cyclotomicBaseUnit p L hζ) ^ (-(e : ℤ))).2
          (omegaSeries p ℤ_[p] n)))) := by
  let U_n := layerSubgroup p L n
  let H := (absCyclotomicZpChar p L).ker
  let H_n := H.subgroupOf U_n
  let _ : H_n.Normal := Subgroup.normal_subgroupOf
  have _ : CompactSpace (Field.absoluteGaloisGroup L) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure L/L))
  have _ : TotallyDisconnectedSpace (Field.absoluteGaloisGroup L) :=
    inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure L/L))
  have _ : CompactSpace U_n :=
    isCompact_iff_compactSpace.mp (isClosed_layerSubgroup p L n).isCompact
  have _ : TotallyDisconnectedSpace U_n := inferInstance
  have hHn_cl : IsClosed (H_n : Set U_n) :=
    (instKerClosed p L).preimage continuous_subtype_val
  let χL := continuousLocalCyclotomicCharacter p L
  let χE := continuousLocalCyclotomicCharacter p E
  let χUn := χL.comp ⟨U_n.subtype, continuous_subtype_val⟩
  have hchar_toUn : ∀ σ : Field.absoluteGaloisGroup E,
      χUn ((toUn : Field.absoluteGaloisGroup E →ₜ* U_n) σ) = χE σ := fun σ ↦ by
    change continuousLocalCyclotomicCharacter p L (toUn σ).1 =
      continuousLocalCyclotomicCharacter p E σ
    rw [continuousLocalCyclotomicCharacter_apply, continuousLocalCyclotomicCharacter_apply,
      htoUn_val σ, localCyclotomicCharacter_map]
  have hchar_symm : ∀ u : U_n, χE ((toUn.symm : U_n →ₜ* _) u) = χUn u := fun u ↦
    (hchar_toUn (toUn.symm u)).symm.trans (congrArg χUn (toUn.apply_symm_apply u))
  let fwdEUn := divisibleResHom χE χUn (-(e : ℤ)) (toUn.symm : U_n →ₜ* _) hchar_symm
  let bwdEUn := divisibleResHom χUn χE (-(e : ℤ)) (toUn : _ →ₜ* U_n) hchar_toUn
  let eEToUn : H1 (Field.absoluteGaloisGroup E) (DivisiblePadicTateTwist χE (-(e : ℤ))) ≃+
      H1 U_n (DivisiblePadicTateTwist χUn (-(e : ℤ))) :=
    AddEquiv.mk' (Equiv.mk fwdEUn bwdEUn
      (fun x ↦ by
        obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
        dsimp only [bwdEUn, fwdEUn]
        rw [divisibleResHom_mk_eq, divisibleResHom_mk_eq]
        congr 1
        apply Subtype.ext
        funext σ
        rw [cocyclesMap1_apply, cocyclesMap1_apply]
        exact DivisiblePadicTateTwist.ext (congrArg (fun g ↦ (c.1 g).val)
          (toUn.symm_apply_apply σ)))
      (fun y ↦ by
        obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
        dsimp only [bwdEUn, fwdEUn]
        rw [divisibleResHom_mk_eq, divisibleResHom_mk_eq]
        congr 1
        apply Subtype.ext
        funext u
        rw [cocyclesMap1_apply, cocyclesMap1_apply]
        exact DivisiblePadicTateTwist.ext (congrArg (fun g ↦ (c.1 g).val)
          (toUn.apply_symm_apply u))))
      fwdEUn.map_add
  let γ_n : U_n := ⟨(cyclotomicGen p L) ^ (p ^ n), pow_gen_mem_layerSubgroup p L n⟩
  have hγn_princ : χUn γ_n ∈ unitsPrincipal p 1 :=
    (continuousLocalCyclotomicCharacter_apply p L γ_n.1).symm ▸
      mem_unitsPrincipal_of_zeta hζ γ_n.1
  have hγn_ne : χUn γ_n ≠ 1 := by
    change continuousLocalCyclotomicCharacter p L γ_n.1 ≠ 1
    rw [continuousLocalCyclotomicCharacter_apply]
    have hbase_ne : localCyclotomicCharacter p L (cyclotomicGen p L) ≠ 1 := fun h1 ↦
      cyclotomicBaseUnit_ne_one p hp2 L hζ (Subtype.ext h1)
    let uP : unitsPrincipal p (padicUnitsDepth p) :=
      ⟨localCyclotomicCharacter p L (cyclotomicGen p L),
        (padicUnitsDepth_of_ne_two hp2).symm ▸
          mem_unitsPrincipal_of_zeta hζ (cyclotomicGen p L)⟩
    have hlog_ne : (unitsPrincipalLogEquiv p uP).toAdd ≠ 0 := fun h0 ↦ hbase_ne <|
      congrArg Subtype.val ((unitsPrincipalLogEquiv p).injective
        ((Multiplicative.toAdd.injective h0).trans (map_one _).symm))
    intro hpow1
    have hp1 : uP ^ (p ^ n) = 1 := Subtype.ext (by
      change localCyclotomicCharacter p L (cyclotomicGen p L) ^ (p ^ n) = 1
      rwa [← map_pow])
    have hlog_pow : (unitsPrincipalLogEquiv p (uP ^ (p ^ n))).toAdd = 0 := by
      rw [hp1, map_one, toAdd_one]
    rw [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow] at hlog_pow
    exact mul_ne_zero (pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
      hlog_ne hlog_pow
  have hχHn : ∀ h ∈ H_n, χUn h = 1 := fun h hh ↦
    (continuousLocalCyclotomicCharacter_apply p L h.1).trans
      ((mem_absCyclotomicKer_iff_eq_one hp2 hζ h.1).mp hh)
  let eUnToConj := procyclicResEquiv hp2 H_n hHn_cl (layerQuotEquiv p L n) χUn hχHn
    (layerQuotEquiv_gen p L n) hγn_princ hγn_ne he
  let eTriv := trivKerEquiv χUn χL H_n (-(e : ℤ)) hχHn
  let eOpenHom := layerHomEquiv p L n
  have hinv_iff_gen := fun z ↦
    mem_conjInvariants_iff_gen H_n hHn_cl (layerQuotEquiv p L n) (layerQuotEquiv_gen p L n)
      (M := DivisiblePadicTateTwist χUn (-(e : ℤ))) z
  let w_unit := (cyclotomicBaseUnit p L hζ) ^ (-(e : ℤ))
  let g_ser := twistRingEquiv w_unit.2 (omegaSeries p ℤ_[p] n)
  have hser_smul : ∀ y : discreteShaTower p L,
      (g_ser • y).1 =
        (((w_unit.1 : ℤ_[p]ˣ) : ℤ_[p]) ^ (p ^ n)) •
          Additive.ofMul ((Additive.toMul y.1).comp
            (H.inverseConjugationHom ((cyclotomicGen p L) ^ (p ^ n)))) - y.1 := fun y ↦ by
    have hser : g_ser =
        PowerSeries.C ((((w_unit.1 : ℤ_[p]ˣ) : ℤ_[p]) ^ (p ^ n))) * ((1 + X) ^ (p ^ n) - 1) +
          PowerSeries.C ((((w_unit.1 : ℤ_[p]ˣ) : ℤ_[p]) ^ (p ^ n)) - 1) := by
      dsimp only [g_ser]
      rw [omegaSeries_eq_one_add_X_pow_sub_one, twistRingEquiv_apply, map_sub, map_pow,
        twistAlgHom_one_add_X, map_one, mul_pow, ← map_pow, map_sub, map_one]
      ring
    have hy_eq : g_ser • y =
        (((w_unit.1 : ℤ_[p]ˣ) : ℤ_[p]) ^ (p ^ n)) •
          (((DiscreteIwasawaTowerModule.gamma (p := p)
            (M := discreteShaTower p L)) ^ (p ^ n)) y - y) +
          ((((w_unit.1 : ℤ_[p]ˣ) : ℤ_[p]) ^ (p ^ n)) - 1) • y := by
      rw [hser, add_smul, mul_smul, C_smul_discrete, C_smul_discrete,
        one_add_X_pow_sub_one_smul_discrete]
    have hval := congrArg Subtype.val hy_eq
    rw [hval, shaTower_val_add, shaTower_val_smul, shaTower_val_smul, shaTower_val_sub,
      coe_gamma_shaTower_pow, smul_sub, sub_smul, one_smul]
    abel
  have hsha_iff : ∀ a : H1 (Field.absoluteGaloisGroup E) (DivisiblePadicTateTwist χE (-(e : ℤ))),
      a ∈ absTateShafarevich p E (-(e : ℤ)) ↔
        ∀ (v : HeightOneSpectrum (𝓞 L))
          (σ : Field.absoluteGaloisGroup (v.adicCompletion L))
          (hσ : σ ∈ (absCyclotomicZpChar p (v.adicCompletion L)).ker)
          (τ : Field.absoluteGaloisGroup L),
          (Multiplicative.toAdd (Additive.toMul (eOpenHom (eTriv (eUnToConj (eEToUn a)).1))
            ⟨_, locConj_mem_ker p L v hσ τ⟩)).val = 0 := fun a ↦ by
    let z := eUnToConj (eEToUn a)
    let fH := eOpenHom (eTriv z.1)
    have hconj_zero : ∀ (u : U_n) (h : H),
        (Multiplicative.toAdd (Additive.toMul fH
          ⟨u.1⁻¹ * h.1 * u.1, invConj_mem_ker p L h.2 u.1⟩)).val = 0 ↔
          (Multiplicative.toAdd (Additive.toMul fH h)).val = 0 := fun u h ↦ by
      have hz_u : explicitConj1 H_n u z.1 = z.1 := (mem_H1ConjInvariants_iff _ _ _).mp z.2 u
      have h1 := trivKerEquiv_conj χUn χL H_n (-(e : ℤ)) hχHn u z.1
        ((hnSubgroupEquiv p L n).symm h)
      have hhn_u : H_n.inverseConjugationHom u ((hnSubgroupEquiv p L n).symm h) =
          (hnSubgroupEquiv p L n).symm ⟨u.1⁻¹ * h.1 * u.1, invConj_mem_ker p L h.2 u.1⟩ := by
        apply Subtype.ext
        rw [Subgroup.inverseConjugationHom_apply]
        rfl
      rw [hz_u, hhn_u] at h1
      change (Multiplicative.toAdd (Additive.toMul fH h)).val =
        ((χUn u ^ (-(e : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) •
          (Multiplicative.toAdd (Additive.toMul fH ⟨u.1⁻¹ * h.1 * u.1, _⟩)).val at h1
      let unitU : ℤ_[p]ˣ := χUn u ^ (-(e : ℤ))
      refine ⟨fun h0 ↦ by rw [h1, h0, smul_zero], fun h0 ↦ ?_⟩
      rw [h0] at h1
      have hinv := congrArg (((unitU⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • ·) h1.symm
      rwa [smul_zero, smul_smul, Units.inv_mul, one_smul] at hinv
    have hmap_ker : ∀ (w' : HeightOneSpectrum (𝓞 E))
        {σ : Field.absoluteGaloisGroup (w'.adicCompletion E)},
        σ ∈ (absCyclotomicZpChar p (w'.adicCompletion E)).ker →
        Field.absoluteGaloisGroup.map (algebraMap L E)
          (Field.absoluteGaloisGroup.map (algebraMap E (w'.adicCompletion E)) σ) ∈ H :=
      fun w' {σ} hσ ↦ by
        rw [MonoidHom.mem_ker]
        change absCyclotomicZpChar p L _ = 1
        rw [absCyclotomicZpChar_apply, localCyclotomicCharacter_map,
          localCyclotomicCharacter_map, ← absCyclotomicZpChar_apply]
        exact hσ
    have hloc_eval : ∀ (w : HeightOneSpectrum (𝓞 E)),
        divisibleResHom χE (continuousLocalCyclotomicCharacter p (w.adicCompletion E)) (-(e : ℤ))
          (Field.absoluteGaloisGroup.map (algebraMap E (w.adicCompletion E)))
          (absCyclotomicChar_map p (algebraMap E (w.adicCompletion E))) a = 0 ↔
          ∀ (σ : Field.absoluteGaloisGroup (w.adicCompletion E))
            (hσ : σ ∈ (absCyclotomicZpChar p (w.adicCompletion E)).ker),
            (Multiplicative.toAdd (Additive.toMul fH
              ⟨Field.absoluteGaloisGroup.map (algebraMap L E)
                (Field.absoluteGaloisGroup.map (algebraMap E (w.adicCompletion E)) σ),
                hmap_ker w hσ⟩)).val = 0 := fun w ↦ by
      let Ew := w.adicCompletion E
      obtain ⟨ζ₀, hζ₀⟩ := hζ
      have hζ_Ew : ∃ ζ' : Ew, IsPrimitiveRoot ζ' p :=
        ⟨algebraMap L Ew ζ₀, hζ₀.map_of_injective (algebraMap L Ew).injective⟩
      have hinj_loc := (res_ker_and_quotHom_of_odd_zeta hp2 Ew hζ_Ew).1 he
      have hχEw : ∀ k ∈ (absCyclotomicZpChar p Ew).ker,
          continuousLocalCyclotomicCharacter p Ew k = 1 := fun k hk ↦
        (continuousLocalCyclotomicCharacter_apply p Ew k).trans
          ((mem_absCyclotomicKer_iff_eq_one hp2 hζ_Ew k).mp hk)
      let eTrivLoc := trivKerEquiv (continuousLocalCyclotomicCharacter p Ew) χL
        (absCyclotomicZpChar p Ew).ker (-(e : ℤ)) hχEw
      rw [← hinj_loc.eq_iff, map_zero, ← eTrivLoc.map_eq_zero_iff]
      have hev : ∀ (σ : Field.absoluteGaloisGroup Ew)
          (hσ : σ ∈ (absCyclotomicZpChar p Ew).ker),
          (Multiplicative.toAdd (Additive.toMul (eTrivLoc
            (explicitRes1 _ _ (absCyclotomicZpChar p Ew).ker
              (divisibleResHom _ _ (-(e : ℤ))
                (Field.absoluteGaloisGroup.map (algebraMap E Ew))
                (absCyclotomicChar_map p (algebraMap E Ew)) a))) ⟨σ, hσ⟩)).val =
          (Multiplicative.toAdd (Additive.toMul fH ⟨Field.absoluteGaloisGroup.map (algebraMap L E)
            (Field.absoluteGaloisGroup.map (algebraMap E Ew) σ),
            hmap_ker w hσ⟩)).val := fun σ hσ ↦ by
        obtain ⟨ca, rfl⟩ := QuotientAddGroup.mk_surjective a
        have hlhs : (Multiplicative.toAdd (Additive.toMul (eTrivLoc
            (explicitRes1 _ _ (absCyclotomicZpChar p Ew).ker
              (divisibleResHom _ _ (-(e : ℤ))
                (Field.absoluteGaloisGroup.map (algebraMap E Ew))
                (absCyclotomicChar_map p (algebraMap E Ew)) (ca : H1 _ _)))) ⟨σ, hσ⟩)).val =
            (ca.1 (Field.absoluteGaloisGroup.map (algebraMap E Ew) σ)).val := by
          dsimp only [eTrivLoc]
          rw [divisibleResHom_mk_eq, explicitRes1_mk, trivKerEquiv_mk, cocyclesMap1_apply,
            cocyclesMap1_apply]
          rfl
        have hrhs : (Multiplicative.toAdd (Additive.toMul fH
            ⟨Field.absoluteGaloisGroup.map (algebraMap L E)
              (Field.absoluteGaloisGroup.map (algebraMap E Ew) σ), hmap_ker w hσ⟩)).val =
            (ca.1 (toUn.symm ((hnSubgroupEquiv p L n).symm
              ⟨Field.absoluteGaloisGroup.map (algebraMap L E)
                (Field.absoluteGaloisGroup.map (algebraMap E Ew) σ), hmap_ker w hσ⟩).1)).val := by
          change (Multiplicative.toAdd (Additive.toMul (eTriv (eUnToConj (fwdEUn (ca : H1 _ _))).1)
            ((hnSubgroupEquiv p L n).symm ⟨_, _⟩))).val = _
          rw [coe_procyclicResEquiv]
          dsimp only [eTriv, fwdEUn]
          rw [divisibleResHom_mk_eq, explicitRes1_mk, trivKerEquiv_mk, cocyclesMap1_apply,
            cocyclesMap1_apply]
          rfl
        rw [hlhs, hrhs]
        refine congrArg (fun g ↦ (ca.1 g).val) ?_
        have hsub : ((hnSubgroupEquiv p L n).symm ⟨Field.absoluteGaloisGroup.map (algebraMap L E)
            (Field.absoluteGaloisGroup.map (algebraMap E Ew) σ), hmap_ker w hσ⟩).1 =
            toUn (Field.absoluteGaloisGroup.map (algebraMap E Ew) σ) :=
          Subtype.ext (htoUn_val _).symm
        rw [hsub, toUn.symm_apply_apply]
      refine ⟨fun h0 σ hσ ↦ by
          rw [← hev σ hσ, h0]
          rfl,
        fun h0 ↦ Additive.toMul.injective <| ContinuousMonoidHom.ext fun k ↦
          Multiplicative.toAdd.injective <| DivisiblePadicTateTwist.ext ?_⟩
      exact (hev k.1 k.2).trans (h0 k.1 k.2)
    rw [mem_absTateShafarevich_iff p]
    refine ⟨fun ha v σ_v hσ_v τ ↦ ?_, fun hf w ↦ (hloc_eval w).mpr fun σ hσ ↦ ?_⟩
    · obtain ⟨w, σ_w, hσ_w, u, hconj_w⟩ := local_ker_conj_backward p L E e_E he_E hU_fix hfix_U
        (ker_le_layerSubgroup p L n) v hσ_v τ
      refine (hconj_zero u ⟨_, locConj_mem_ker p L v hσ_v τ⟩).mp ?_
      have hsub : (⟨u.1⁻¹ * (τ⁻¹ * Field.absoluteGaloisGroup.map (algebraMap L (v.adicCompletion L))
          σ_v * τ) * u.1,
          invConj_mem_ker p L (locConj_mem_ker p L v hσ_v τ) u.1⟩ :
          H) = ⟨Field.absoluteGaloisGroup.map (algebraMap L E)
            (Field.absoluteGaloisGroup.map (algebraMap E (w.adicCompletion E)) σ_w),
            hmap_ker w hσ_w⟩ := Subtype.ext hconj_w.symm
      rw [hsub]
      exact (hloc_eval w).mp (ha w) σ_w hσ_w
    · obtain ⟨v, σ_v, hσ_v, τ₀, hmap_eq⟩ := local_ker_conj_forward p L E w hσ
      have hsub : (⟨Field.absoluteGaloisGroup.map (algebraMap L E)
          (Field.absoluteGaloisGroup.map (algebraMap E (w.adicCompletion E)) σ),
          hmap_ker w hσ⟩ : H) = ⟨_, locConj_mem_ker p L v hσ_v τ₀⟩ := Subtype.ext hmap_eq
      rw [hsub]
      exact hf v σ_v hσ_v τ₀
  have hunit_eq : ((χUn γ_n ^ (-(e : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) =
      (((w_unit.1 : ℤ_[p]ˣ) : ℤ_[p]) ^ (p ^ n)) := by
    have h1 : χUn γ_n = (cyclotomicBaseUnit p L hζ).1 ^ (p ^ n) := by
      change continuousLocalCyclotomicCharacter p L ((cyclotomicGen p L) ^ (p ^ n)) = _
      rw [continuousLocalCyclotomicCharacter_apply, map_pow]
      rfl
    have h2 : ((cyclotomicBaseUnit p L hζ).1 ^ (p ^ n)) ^ (-(e : ℤ)) = w_unit.1 ^ (p ^ n) := by
      dsimp only [w_unit]
      change ((cyclotomicBaseUnit p L hζ).1 ^ (p ^ n)) ^ (-(e : ℤ)) =
        ((cyclotomicBaseUnit p L hζ).1 ^ (-(e : ℤ))) ^ (p ^ n)
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    rw [h1, h2, Units.val_pow_eq_pow_val]
  have hker_iff_gen : ∀ y : discreteShaTower p L,
      y ∈ LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ (discreteShaTower p L) g_ser) ↔
        explicitConj1 H_n γ_n (eTriv.symm (eOpenHom.symm y.1)) =
          eTriv.symm (eOpenHom.symm y.1) := fun y ↦ by
    let z₀ := eTriv.symm (eOpenHom.symm y.1)
    have hext0 : g_ser • y = 0 ↔ (g_ser • y).val = 0 :=
      ⟨congrArg Subtype.val, fun h ↦ Subtype.ext h⟩
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply, hext0,
      hser_smul y, sub_eq_zero, ← (eOpenHom.injective.comp eTriv.injective).eq_iff]
    change _ ↔ eOpenHom (eTriv (explicitConj1 H_n γ_n z₀)) = eOpenHom (eTriv z₀)
    rw [eTriv.apply_symm_apply, eOpenHom.apply_symm_apply]
    have heval_conj : ∀ h : H,
        (Multiplicative.toAdd (Additive.toMul (eOpenHom.symm y.1)
          (H_n.inverseConjugationHom γ_n ((hnSubgroupEquiv p L n).symm h)))).val =
        (Multiplicative.toAdd (Additive.toMul
          (Additive.ofMul ((Additive.toMul y.1).comp
            (H.inverseConjugationHom ((cyclotomicGen p L) ^ (p ^ n))))) h)).val := fun h ↦ by
      change (Multiplicative.toAdd (Additive.toMul y.1
        (hnSubgroupEquiv p L n
          (H_n.inverseConjugationHom γ_n ((hnSubgroupEquiv p L n).symm h))))).val =
        (Multiplicative.toAdd (Additive.toMul y.1
          (H.inverseConjugationHom ((cyclotomicGen p L) ^ (p ^ n)) h))).val
      refine congrArg (fun k ↦ (Multiplicative.toAdd (Additive.toMul y.1 k)).val) (Subtype.ext ?_)
      change ((H_n.inverseConjugationHom γ_n ((hnSubgroupEquiv p L n).symm h)) : U_n).1 =
        ((H.inverseConjugationHom ((cyclotomicGen p L) ^ (p ^ n)) h) : Field.absoluteGaloisGroup L)
      rw [Subgroup.inverseConjugationHom_apply, Subgroup.inverseConjugationHom_apply]
      rfl
    refine ⟨fun hsmul ↦ Additive.toMul.injective <| ContinuousMonoidHom.ext fun h ↦
        Multiplicative.toAdd.injective <| DivisiblePadicTateTwist.ext ?_,
      fun hconj ↦ Additive.toMul.injective <| ContinuousMonoidHom.ext fun h ↦
        Multiplicative.toAdd.injective <| DivisiblePadicTateTwist.ext ?_⟩
    · have hl := trivKerEquiv_conj χUn χL H_n (-(e : ℤ)) hχHn γ_n z₀
        ((hnSubgroupEquiv p L n).symm h)
      rw [eTriv.apply_symm_apply, hunit_eq, heval_conj h] at hl
      have hr : (Multiplicative.toAdd (Additive.toMul
          ((((w_unit.1 : ℤ_[p]ˣ) : ℤ_[p]) ^ (p ^ n)) •
            Additive.ofMul ((Additive.toMul y.1).comp
              (H.inverseConjugationHom ((cyclotomicGen p L) ^ (p ^ n))))) h)).val =
          (Multiplicative.toAdd (Additive.toMul y.1 h)).val :=
        congrArg DivisiblePadicTateTwist.val
          (congrArg Multiplicative.toAdd (DFunLike.congr_fun (congrArg Additive.toMul hsmul) h))
      exact hl.trans hr
    · have hl := trivKerEquiv_conj χUn χL H_n (-(e : ℤ)) hχHn γ_n z₀
        ((hnSubgroupEquiv p L n).symm h)
      rw [eTriv.apply_symm_apply, hunit_eq, heval_conj h] at hl
      have hr : (Multiplicative.toAdd (Additive.toMul
          (eOpenHom (eTriv (explicitConj1 H_n γ_n z₀))) h)).val =
          (Multiplicative.toAdd (Additive.toMul y.1 h)).val :=
        congrArg DivisiblePadicTateTwist.val
          (congrArg Multiplicative.toAdd (DFunLike.congr_fun (congrArg Additive.toMul hconj) h))
      exact hl.symm.trans hr
  let fwdSha : absTateShafarevich p E (-(e : ℤ)) →
      LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ (discreteShaTower p L) g_ser) := fun x ↦
    let z := eUnToConj (eEToUn x.1)
    let y : discreteShaTower p L := ⟨eOpenHom (eTriv z.1), (hsha_iff x.1).mp x.2⟩
    ⟨y, (hker_iff_gen y).mpr <| by
      dsimp only [y]
      rw [eOpenHom.symm_apply_apply, eTriv.symm_apply_apply]
      exact (hinv_iff_gen z.1).mp z.2⟩
  have hfwd_add : ∀ x₁ x₂, fwdSha (x₁ + x₂) = fwdSha x₁ + fwdSha x₂ :=
    fun x₁ x₂ ↦ Subtype.ext <| discreteShaTower_ext <|
      (congrArg (fun z : H1ConjInvariants U_n _ H_n ↦ eOpenHom (eTriv z.1))
        ((congrArg eUnToConj (eEToUn.map_add x₁.1 x₂.1)).trans
          (eUnToConj.map_add _ _))).trans
        ((congrArg eOpenHom (eTriv.map_add _ _)).trans (eOpenHom.map_add _ _))
  let bwdSha : LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ (discreteShaTower p L) g_ser) →
      absTateShafarevich p E (-(e : ℤ)) := fun y ↦
    let z₀ := eTriv.symm (eOpenHom.symm y.1.1)
    have hz₀ : z₀ ∈ H1ConjInvariants U_n _ H_n := (hinv_iff_gen z₀).mpr ((hker_iff_gen y.1).mp y.2)
    let a := eEToUn.symm (eUnToConj.symm ⟨z₀, hz₀⟩)
    ⟨a, (hsha_iff a).mpr fun v σ_v hσ_v τ ↦ by
      dsimp only [a]
      rw [eEToUn.apply_symm_apply, eUnToConj.apply_symm_apply, eTriv.apply_symm_apply,
        eOpenHom.apply_symm_apply]
      exact y.1.2 v σ_v hσ_v τ⟩
  exact ⟨AddEquiv.mk' (Equiv.mk fwdSha bwdSha
    (fun x ↦ Subtype.ext <|
      (congrArg eEToUn.symm
        ((congrArg eUnToConj.symm
          (Subtype.ext
            ((congrArg eTriv.symm (eOpenHom.symm_apply_apply _)).trans
              (eTriv.symm_apply_apply _)))).trans
          (eUnToConj.symm_apply_apply _))).trans
        (eEToUn.symm_apply_apply x.1))
    (fun y ↦ Subtype.ext <| discreteShaTower_ext <|
      (congrArg (fun z : H1ConjInvariants U_n _ H_n ↦ eOpenHom (eTriv z.1))
        ((congrArg eUnToConj (eEToUn.apply_symm_apply _)).trans
          (eUnToConj.apply_symm_apply _))).trans
        ((congrArg eOpenHom (eTriv.apply_symm_apply _)).trans
          (eOpenHom.apply_symm_apply y.1.1)))) hfwd_add⟩

/-- Nonemptiness of the twisted layer additive equivalence for `absTateShafarevich`
(`\label{thm:svt-cle-layer-equiv}`). -/
theorem nonempty_shaLayerEquiv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (L : Type u)
    [Field L] [NumberField L] (hζ : ∃ ζ : L, IsPrimitiveRoot ζ p) (n : ℕ) {e : ℕ} (he : 1 ≤ e) :
    Nonempty (absTateShafarevich p (cyclotomicZpLayer p L n) (-(e : ℤ)) ≃+
      LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ (discreteShaTower p L)
        (twistRingEquiv ((cyclotomicBaseUnit p L hζ) ^ (-(e : ℤ))).2
          (omegaSeries p ℤ_[p] n)))) := by
  obtain ⟨e_n, toUn, he_n, hU_fix, hfix_U, htoUn_val⟩ := layerGal_surj_and_equiv p L n
  exact abstract_layer_equiv hp2 L (cyclotomicZpLayer p L n) hζ n he e_n toUn he_n hU_fix hfix_U
    htoUn_val

/-- **Exact twisted layer recovery of `absTateShafarevich` from `CyclotomicShaTower`**
(`\label{thm:svt-cle-layer-equiv}`): for odd $p \ne 2$, $\zeta_p \in L$, $n \in \mathbb{N}$, and
$e \ge 1$, `absTateShafarevich p (cyclotomicZpLayer p L n) (-e)` is additively isomorphic to the
$\tau_{u_0^{-e}}(\omega_{p, n})$-torsion of `discreteShaTower p L`. -/
def shaLayerEquiv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (L : Type u) [Field L]
    [NumberField L] (hζ : ∃ ζ : L, IsPrimitiveRoot ζ p) (n : ℕ) {e : ℕ} (he : 1 ≤ e) :
    absTateShafarevich p (cyclotomicZpLayer p L n) (-(e : ℤ)) ≃+
      LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ (discreteShaTower p L)
        (twistRingEquiv ((cyclotomicBaseUnit p L hζ) ^ (-(e : ℤ))).2
          (omegaSeries p ℤ_[p] n))) :=
  Classical.choice (nonempty_shaLayerEquiv hp2 L hζ n he)

/-- Zero-preservation of `shaLayerEquiv` (`\label{thm:svt-cle-layer-equiv}`). -/
@[scoped simp]
theorem shaLayerEquiv_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (L : Type u) [Field L]
    [NumberField L] (hζ : ∃ ζ : L, IsPrimitiveRoot ζ p) (n : ℕ) {e : ℕ} (he : 1 ≤ e) :
    shaLayerEquiv hp2 L hζ n he 0 = 0 :=
  map_zero _

end TwistedLayerRecovery

/-! ### 4. Cyclotomic Layer Ground Realizations at $p = 3$ and $p = 5$ -/

section GroundRealizations

/-- Primality instance for $p = 2$ (`\label{prop:svt-cle-realizations}`). -/
scoped instance instPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Admissibility predicate for an odd-prime cyclotomic layer twisted-torsion configuration
$(p, n, e, L)$ with $e \ge 1$, $[L_{n, p} : \mathbb{Q}] \ge 2$, and $\zeta_p \in L$
(`\label{prop:svt-cle-realizations}`). -/
@[expose]
def IsLayerTwist (p n e : ℕ) [Fact p.Prime] (L : Type u) [Field L] [NumberField L] : Prop :=
  3 ≤ p ∧ 1 ≤ e ∧ 2 ≤ Module.finrank ℚ (cyclotomicZpLayer p L n) ∧ ∃ ζ : L, IsPrimitiveRoot ζ p

/-- **Closed positive `IsLayerTwist` realizations at $p = 3$ and $p = 5$**
(`\label{prop:svt-cle-realizations}`). -/
theorem isLayerTwist_three_and_five :
    IsLayerTwist 3 1 1 (CyclotomicField 3 ℚ) ∧
      IsLayerTwist 5 1 2 (CyclotomicField 5 ℚ) := by
  have hdeg03 : Module.finrank ℚ (CyclotomicField 3 ℚ) = 2 :=
    (IsCyclotomicExtension.finrank (CyclotomicField 3 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 3))).trans
      (Nat.totient_prime Nat.prime_three)
  have hdeg13 : Module.finrank ℚ (cyclotomicZpLayer 3 (CyclotomicField 3 ℚ) 1) = 6 := by
    rw [← Module.finrank_mul_finrank ℚ (CyclotomicField 3 ℚ)
      (cyclotomicZpLayer 3 (CyclotomicField 3 ℚ) 1), finrank_cyclotomicZpLayer, hdeg03]
    rfl
  have hdeg05 : Module.finrank ℚ (CyclotomicField 5 ℚ) = 4 :=
    (IsCyclotomicExtension.finrank (CyclotomicField 5 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 5))).trans
      (Nat.totient_prime Nat.prime_five)
  have hdeg15 : Module.finrank ℚ (cyclotomicZpLayer 5 (CyclotomicField 5 ℚ) 1) = 20 := by
    rw [← Module.finrank_mul_finrank ℚ (CyclotomicField 5 ℚ)
      (cyclotomicZpLayer 5 (CyclotomicField 5 ℚ) 1), finrank_cyclotomicZpLayer, hdeg05]
    rfl
  exact ⟨⟨le_rfl, le_rfl, by omega,
      IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ),
      IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)⟩,
    ⟨by decide, by decide, by omega,
      IsCyclotomicExtension.zeta 5 ℚ (CyclotomicField 5 ℚ),
      IsCyclotomicExtension.zeta_spec 5 ℚ (CyclotomicField 5 ℚ)⟩⟩

/-- **Closed negative `IsLayerTwist` witnesses at $p = 2$ and $e = 0$**
(`\label{prop:svt-cle-realizations}`). -/
theorem not_isLayerTwist_two_and_zero :
    ¬ IsLayerTwist 2 1 1 (CyclotomicField 3 ℚ) ∧
      ¬ IsLayerTwist 3 1 0 (CyclotomicField 3 ℚ) :=
  ⟨fun h ↦ absurd h.1 (by decide), fun h ↦ absurd h.2.1 (by decide)⟩

/-- **Degree-$6$ ground realization of `shaLayerEquiv` at $(p, n, e) = (3, 1, 1)$ over
$\mathbb{Q}(\zeta_3)$** (`\label{prop:svt-cle-realizations}`). -/
theorem cyclotomic_three_layer_equiv :
    Module.finrank ℚ (cyclotomicZpLayer 3 (CyclotomicField 3 ℚ) 1) = 6 ∧
      ∃ hζ : ∃ ζ : CyclotomicField 3 ℚ, IsPrimitiveRoot ζ 3,
        shaLayerEquiv (by decide : (3 : ℕ) ≠ 2) (CyclotomicField 3 ℚ) hζ 1 (le_refl 1) 0 = 0 := by
  have hζ : ∃ ζ : CyclotomicField 3 ℚ, IsPrimitiveRoot ζ 3 :=
    ⟨IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ),
      IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)⟩
  have hdeg0 : Module.finrank ℚ (CyclotomicField 3 ℚ) = 2 :=
    (IsCyclotomicExtension.finrank (CyclotomicField 3 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 3))).trans
      (Nat.totient_prime Nat.prime_three)
  have hdeg1 : Module.finrank ℚ (cyclotomicZpLayer 3 (CyclotomicField 3 ℚ) 1) = 6 := by
    rw [← Module.finrank_mul_finrank ℚ (CyclotomicField 3 ℚ)
      (cyclotomicZpLayer 3 (CyclotomicField 3 ℚ) 1), finrank_cyclotomicZpLayer, hdeg0]
    rfl
  exact ⟨hdeg1, hζ, map_zero _⟩

/-- **Degree-$20$ ground realization of `shaLayerEquiv` at $(p, n, e) = (5, 1, 2)$ over
$\mathbb{Q}(\zeta_5)$** (`\label{prop:svt-cle-realizations}`). -/
theorem cyclotomic_five_layer_equiv :
    Module.finrank ℚ (cyclotomicZpLayer 5 (CyclotomicField 5 ℚ) 1) = 20 ∧
      ∃ hζ : ∃ ζ : CyclotomicField 5 ℚ, IsPrimitiveRoot ζ 5,
        shaLayerEquiv (by decide : (5 : ℕ) ≠ 2) (CyclotomicField 5 ℚ) hζ 1
          (by decide : 1 ≤ 2) 0 = 0 := by
  have hζ : ∃ ζ : CyclotomicField 5 ℚ, IsPrimitiveRoot ζ 5 :=
    ⟨IsCyclotomicExtension.zeta 5 ℚ (CyclotomicField 5 ℚ),
      IsCyclotomicExtension.zeta_spec 5 ℚ (CyclotomicField 5 ℚ)⟩
  have hdeg0 : Module.finrank ℚ (CyclotomicField 5 ℚ) = 4 :=
    (IsCyclotomicExtension.finrank (CyclotomicField 5 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 5))).trans
      (Nat.totient_prime Nat.prime_five)
  have hdeg1 : Module.finrank ℚ (cyclotomicZpLayer 5 (CyclotomicField 5 ℚ) 1) = 20 := by
    rw [← Module.finrank_mul_finrank ℚ (CyclotomicField 5 ℚ)
      (cyclotomicZpLayer 5 (CyclotomicField 5 ℚ) 1), finrank_cyclotomicZpLayer, hdeg0]
    rfl
  exact ⟨hdeg1, hζ, map_zero _⟩

end GroundRealizations

end PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.CyclotomicLayerEquiv
