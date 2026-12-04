/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.AbelianMuZero.CyclotomicTowerLayers
public import PaperLib.NumberTheory.Iwasawa.FerreroWashington
public import PaperLib.NumberTheory.Iwasawa.GreenbergControl.PontryaginIwasawaDual
public import PaperLib.NumberTheory.Iwasawa.GreenbergControl.ZpCohomologyBound
public import PaperLib.NumberTheory.Iwasawa.LayerClassModule
public import PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
public import PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.WeierstrassCenterAvoid
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.LambdaTorsionFiniteness
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.ProcyclicDescent
public import PaperLib.NumberTheory.Iwasawa.TowerStabilization
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

import PaperLib.NumberTheory.Iwasawa.ClassGroupTower
import PaperLib.NumberTheory.Iwasawa.FerreroWashington.AbelianMuTower
import PaperLib.NumberTheory.Iwasawa.PlusShaGrowth.MuVanishing
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.FieldTheory.KrullTopology
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Range
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Discrete Cyclotomic Shafarevich–Tate Tower Module and Mod-$p$ $\mu = 0$ Criterion

Following K. Iwasawa (*Ann. of Math.* (2) **98** (1973), 246–326) and C. Soulé (*Invent. Math.*
**55** (1979), 251–295, §§II–III), this module constructs the discrete cyclotomic Shafarevich–Tate
tower $\mathbb{Z}_p$-module `discreteShaTower p L` with its `DiscreteIwasawaTowerModule`
structure and establishes the algebraic and Hilbert class-field tools governing its Pontryagin
dual:

1. **$p$-adic Pontryagin finite generation and linear mod-$p$ $\mu = 0$ criterion**:
   `module_finite_dual_of_finite_mod_p` and `muZero_of_linear_mod_p_invariants`.
2. **Tower prime stabilization, abelian $\zeta_p$-adjoining, and Hilbert mod-$p$ control**:
   `unramified_infinite_of_odd_zeta`, `mem_fixing_cyclotomicZpExt`, `exists_primesAbove_bound`,
   `isAbelianGalois_adjoin_zeta`, `quotientPruferEquiv`, `zmodPruferEquiv`, `zmodQuotientEquiv`,
   and `natCard_inertiaModP_le`.
3. **Discrete cyclotomic Shafarevich–Tate tower module**:
   `instKerNormal`, `instKerClosed`,
   `closedSubgroup_eq_top_of_one`, `rangeQuotEquiv`, `exists_cyclotomicQuotEquiv`,
   `cyclotomicQuotEquiv`, `cyclotomicGen`, `cyclotomicGen_mk`, `mem_unitsPrincipal_of_zeta`,
   `mem_absCyclotomicKer_iff_eq_one`, `cyclotomicBaseUnit`, `cyclotomicBaseUnit_ne_one`,
   `res_ker_and_quotHom_of_odd_zeta`, `instHomModule`, `locConj_mem_ker`,
   `cyclotomicShaSub`, `zero_mem_cyclotomicShaSub`, `discreteShaTower`, `shaGammaEquiv`,
   `shaGammaEquiv_pow_val`, and `instDiscreteTower`.
4. **Degree-$2$ and degree-$4$ cyclotomic ground realizations**:
   `IsShaField`, `cubicZeroSha`, `quinticZeroSha`, `isShaField_three_and_five`,
   `not_isShaField_two_and_rat`, `cyclotomic_three_sha_tower`, and `cyclotomic_five_sha_tower`.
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
open scoped AdicCompletionExtension IsMulCommutative PaperLib.Iwasawa.PontryaginIwasawa
  NumberField PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge Pointwise
  Polynomial PowerSeries TensorProduct Topology

namespace PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.CyclotomicShaTower

attribute [local instance]
  DivisibleTateTwist.instAddCommGroup DivisibleTateTwist.instTopologicalSpace
  DivisibleTateTwist.instDiscreteTopology DivisibleTateTwist.instIsTopologicalAddGroup
  DivisibleTateTwist.instSMulG DivisibleTateTwist.instDistribMulActionG
  DivisibleTateTwist.instContinuousSMulG
  instRingHomInvPairTwist instRingHomInvPairTwistInv

universe u

/-! ### 1. $p$-Adic Pontryagin Finite Generation and Linear Mod-$p$ $\mu = 0$ Criterion -/

section SubexpMuZeroCriterion

/-- **$p$-adic Pontryagin finite-generation criterion from finite $p$-torsion dual**
(`\label{prop:svt-cst-modp-mu-zero}`): if a $p$-primary torsion $\mathbb{Z}_p$-module $B$ has
finite $(B[p])^\vee$, then `PadicPontryaginDual p B` is finitely generated over $\mathbb{Z}_p$. -/
theorem module_finite_dual_of_finite_mod_p {p : ℕ} [Fact p.Prime] {B : Type u}
    [AddCommGroup B] [Module ℤ_[p] B]
    (htors : ∀ b : B, ∃ a : ℕ, ((p : ℤ_[p]) ^ a) • b = 0)
    (hfin : Finite (PadicPontryaginDual p (LinearMap.ker (LinearMap.lsmul ℤ_[p] B (p : ℤ_[p]))))) :
    Module.Finite ℤ_[p] (PadicPontryaginDual p B) := by
  classical
  let Bp : Submodule ℤ_[p] B := LinearMap.ker (LinearMap.lsmul ℤ_[p] B (p : ℤ_[p]))
  let Q := PadicPontryaginDual p Bp
  let _ : Finite Q := hfin
  let _ : Fintype Q := Fintype.ofFinite Q
  choose liftFn hlift using fun q : Q ↦
    dualMap_surjective_of_injective (p := p) Bp.subtype_injective q
  let Φ : B →ₗ[ℤ_[p]] (Q → PadicPrufer p) :=
    { toFun := fun b q ↦ liftFn q b
      map_add' := fun a b ↦ funext fun q ↦ map_add (liftFn q) a b
      map_smul' := fun r b ↦ funext fun q ↦ map_smul (liftFn q) r b }
  have hΦ_inj : Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    by_contra hb_ne
    let k := Nat.find (htors b)
    have hk_spec : ((p : ℤ_[p]) ^ k) • b = 0 := Nat.find_spec (htors b)
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦
      hb_ne (by rwa [hk0, pow_zero, one_smul] at hk_spec)
    let b' : B := ((p : ℤ_[p]) ^ (k - 1)) • b
    have hb'_ne : b' ≠ 0 := fun h0 ↦
      Nat.lt_irrefl (k - 1) (lt_of_lt_of_le (Nat.sub_lt hk_pos zero_lt_one)
        (Nat.find_min' (htors b) h0))
    have hb'_mem : b' ∈ Bp := by
      rw [LinearMap.mem_ker, LinearMap.lsmul_apply, smul_smul, ← pow_succ',
        Nat.sub_add_cancel hk_pos, hk_spec]
    have hb'sub_ne : (⟨b', hb'_mem⟩ : Bp) ≠ 0 := fun h0 ↦ hb'_ne (congrArg Subtype.val h0)
    obtain ⟨q₀, hq₀⟩ := exists_dual_apply_ne_zero (p := p) hb'sub_ne ⟨1, Subtype.ext <| by
      change ((p : ℤ_[p]) ^ 1) • b' = 0
      rw [pow_one]
      exact hb'_mem⟩
    have hΦ_b' : Φ b' = 0 := by rw [map_smul, hb, smul_zero]
    have hΦ_q₀ : Φ b' q₀ = 0 := congrFun hΦ_b' q₀
    have hl_eq : Φ b' q₀ = q₀ ⟨b', hb'_mem⟩ := DFunLike.congr_fun (hlift q₀) ⟨b', hb'_mem⟩
    exact hq₀ (hl_eq ▸ hΦ_q₀)
  let Ψ : (Q → ℤ_[p]) →ₗ[ℤ_[p]] PadicPontryaginDual p (Q → PadicPrufer p) :=
    { toFun := fun c ↦ PadicPontryaginDual.ofLinearMap
        { toFun := fun v ↦ ∑ q : Q, c q • v q
          map_add' := fun u v ↦ by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun q _ ↦ smul_add (c q) (u q) (v q)
          map_smul' := fun r v ↦ by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun q _ ↦ smul_comm (c q) r (v q) }
      map_add' := fun c₁ c₂ ↦ by
        ext v
        change (∑ q : Q, (c₁ q + c₂ q) • v q) =
          (∑ q : Q, c₁ q • v q) + ∑ q : Q, c₂ q • v q
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ add_smul (c₁ q) (c₂ q) (v q)
      map_smul' := fun r c ↦ by
        ext v
        change (∑ q : Q, (r * c q) • v q) = r • ∑ q : Q, c q • v q
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ mul_smul r (c q) (v q) }
  have hΨ_surj : Surjective Ψ := fun χ ↦ by
    let singleMap (q : Q) : PadicPrufer p →ₗ[ℤ_[p]] (Q → PadicPrufer p) :=
      LinearMap.single ℤ_[p] (fun _ : Q ↦ PadicPrufer p) q
    refine ⟨fun q ↦ (padicPontryaginDualPruferEquiv p).symm (dualMap (singleMap q) χ), ?_⟩
    ext v
    have hv_sum : v = ∑ q : Q, singleMap q (v q) := funext fun q₀ ↦ by
      rw [Finset.sum_apply]
      simp [singleMap, Pi.single_apply]
    conv_rhs => rw [hv_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hev := DFunLike.congr_fun
      ((padicPontryaginDualPruferEquiv p).apply_symm_apply (dualMap (singleMap q) χ)) (v q)
    exact hev
  exact Module.Finite.of_surjective ((dualMap (p := p) Φ).comp Ψ)
    ((dualMap_surjective_of_injective (p := p) hΦ_inj).comp hΨ_surj)

/-- **Linear mod-$p$ invariant bound implies $\mu = 0$ and $\mathbb{Z}_p$-finite generation**
(`\label{prop:svt-cst-modp-mu-zero}`): if $|(B^{\Gamma_n})[p]| \le p^{C n + C}$ for all $n$, then
`PadicPontryaginDual p B` has $\mu_{\mathbb{Z}_p} = 0$ and is finitely generated over
$\mathbb{Z}_p$. -/
theorem muZero_of_linear_mod_p_invariants {p : ℕ} [hp : Fact p.Prime] {B : Type u}
    [AddCommGroup B] [Module ℤ_[p] B] [DiscreteIwasawaTowerModule p B] {C : ℕ}
    (hbound : ∀ n : ℕ,
      Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p] (layerInvariants p B n) (p : ℤ_[p]))) ∧
      Nat.card (LinearMap.ker (LinearMap.lsmul ℤ_[p] (layerInvariants p B n) (p : ℤ_[p]))) ≤
        p ^ (C * n + C)) :
    TauCeti.Iwasawa.muInvariant ℤ_[p] (PadicPontryaginDual p B) = 0 ∧
      Module.Finite ℤ_[p] (PadicPontryaginDual p B) := by
  let Bp : Submodule ℤ_[p] B := LinearMap.ker (LinearMap.lsmul ℤ_[p] B (p : ℤ_[p]))
  let γB := DiscreteIwasawaTowerModule.gamma (p := p) (M := B)
  have hγ_mem : ∀ x : Bp, γB x.1 ∈ Bp := fun x ↦ by
    change (p : ℤ_[p]) • γB x.1 = 0
    rw [← map_smul, show (p : ℤ_[p]) • x.1 = 0 from x.2, map_zero]
  have hγ_symm_mem : ∀ x : Bp, γB.symm x.1 ∈ Bp := fun x ↦ by
    change (p : ℤ_[p]) • γB.symm x.1 = 0
    rw [← map_smul, show (p : ℤ_[p]) • x.1 = 0 from x.2, map_zero]
  let γBp : Bp ≃ₗ[ℤ_[p]] Bp :=
    { toFun := fun x ↦ ⟨γB x.1, hγ_mem x⟩
      invFun := fun x ↦ ⟨γB.symm x.1, hγ_symm_mem x⟩
      left_inv := fun x ↦ Subtype.ext (γB.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (γB.apply_symm_apply x.1)
      map_add' := fun x y ↦ Subtype.ext (map_add γB x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul γB r x.1) }
  have hpow_γBp : ∀ (k : ℕ) (x : Bp), ((γBp ^ k) x).1 = (γB ^ k) x.1 := fun k x ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [DFunLike.congr_fun (pow_succ' γBp k) x, DFunLike.congr_fun (pow_succ' γB k) x.1]
      exact congrArg (γB : B → B) ih
  let _ : DiscreteIwasawaTowerModule p Bp :=
    { gamma := γBp
      exists_pow_p_smul_eq_zero := fun x ↦ ⟨1, Subtype.ext <| by
        change ((p : ℤ_[p]) ^ 1) • x.1 = 0
        rw [pow_one]
        exact x.2⟩
      exists_gamma_pow_eq_self := fun x ↦ by
        obtain ⟨b, hb⟩ := DiscreteIwasawaTowerModule.exists_gamma_pow_eq_self (p := p) x.1
        exact ⟨b, Subtype.ext ((hpow_γBp (p ^ b) x).trans hb)⟩ }
  let eInv (n : ℕ) : layerInvariants p Bp n ≃+
      LinearMap.ker (LinearMap.lsmul ℤ_[p] (layerInvariants p B n) (p : ℤ_[p])) :=
    { toFun := fun x ↦ ⟨⟨x.1.1, mem_layerInvariants_iff.mpr
        ((hpow_γBp (p ^ n) x.1).symm.trans
          (congrArg Subtype.val (mem_layerInvariants_iff.mp x.2)))⟩,
        Subtype.ext x.1.2⟩
      invFun := fun y ↦ ⟨⟨y.1.1, congrArg Subtype.val y.2⟩,
        mem_layerInvariants_iff.mpr (Subtype.ext
          ((hpow_γBp (p ^ n) ⟨y.1.1, congrArg Subtype.val y.2⟩).trans
            (mem_layerInvariants_iff.mp y.1.2)))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hfin_inv : ∀ n : ℕ, Finite (layerInvariants p Bp n) := fun n ↦ by
    have _ := (hbound n).1
    exact Finite.of_equiv _ (eInv n).symm.toEquiv
  have hfin_base_Bp : Finite (baseInvariants p Bp) := by
    have _ := hfin_inv 0
    exact Finite.of_injective
      (Submodule.inclusion (baseInvariants_le_layerInvariants (p := p) (M := Bp) 0))
      (Submodule.inclusion_injective _)
  let N := PadicPontryaginDual p Bp
  have _ : Module.Finite ℤ_[p]⟦X⟧ N := module_finite_dual_of_finite_invariants hfin_base_Bp
  have homega_eq : ∀ n : ℕ, omegaSeries p ℤ_[p] n = omegaPoly p n := fun n ↦
    omegaSeries_eq_one_add_X_pow_sub_one p ℤ_[p] n
  have hfin_Q : ∀ n : ℕ, Finite (QuotSMulTop (omegaSeries p ℤ_[p] n) N) := fun n ↦ by
    rw [homega_eq n]
    have _ := hfin_inv n
    exact Finite.of_equiv _ (quotSMulTopOmegaDualEquiv (p := p) (M := Bp) n).symm.toEquiv
  have hμN : TauCeti.Iwasawa.muInvariant ℤ_[p] N = 0 := by
    open PaperLib.FerreroWashington.AbelianTower in
    exact (muInvariant_eq_zero_iff_exists_linear_upper_bound_padicValNat (p := p) hfin_Q).mpr
      ⟨C, C, 0, fun n _ ↦ by
        have _ := hfin_inv n
        have hcard_eq : Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) N) =
            Nat.card (LinearMap.ker (LinearMap.lsmul ℤ_[p]
              (layerInvariants p B n) (p : ℤ_[p]))) := by
          rw [homega_eq n, natCard_quotSMulTop_omegaPoly_dual, Nat.card_congr (eInv n).toEquiv]
        have hdvd_pow : p ^ padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) N)) ∣
            Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) N) := by
          rw [Nat.padicValNat_def]
          exact pow_multiplicity_dvd p _
        have hdvd : p ^ padicValNat p (Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) N)) ≤
            Nat.card (QuotSMulTop (omegaSeries p ℤ_[p] n) N) :=
          Nat.le_of_dvd Nat.card_pos hdvd_pow
        exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
          (hdvd.trans (hcard_eq.trans_le (hbound n).2))⟩
  let cP : ℤ_[p]⟦X⟧ := PowerSeries.C (p : ℤ_[p])
  have hcP_ne : cP ≠ 0 := fun h0 ↦
    hp.out.ne_zero (Nat.cast_eq_zero.mp (PowerSeries.C_injective (h0.trans (map_zero _).symm)))
  have hcP_kill : ∀ ψ : N, cP • ψ = 0 := fun ψ ↦ by
    ext x
    change ψ (cP • x) = 0
    have hx0 : cP • x = 0 := Subtype.ext <| by
      rw [C_smul_discrete]
      exact x.2
    rw [hx0, map_zero]
  have hN_tors : Module.IsTorsion ℤ_[p]⟦X⟧ N := fun ψ ↦
    ⟨⟨cP, mem_nonZeroDivisors_of_ne_zero hcP_ne⟩, hcP_kill ψ⟩
  have _ : Module.Finite ℤ_[p] N :=
    Iwasawa.module_finite_iff_isTorsion_and_muInvariant_eq_zero.mpr ⟨hN_tors, hμN⟩
  have _ : Finite (QuotSMulTop cP N) :=
    (Iwasawa.module_finite_iff_finite_quotSMulTop_C (M := N) PadicInt.irreducible_p).mp
      inferInstance
  have hinj_mkQ : Injective (cP • (⊤ : Submodule ℤ_[p]⟦X⟧ N)).mkQ :=
    LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun ψ hψ ↦ by
      rw [Submodule.ker_mkQ, Submodule.mem_smul_pointwise_iff_exists] at hψ
      obtain ⟨φ, _, rfl⟩ := hψ
      exact hcP_kill φ
  have hfin_N : Finite N := Finite.of_injective _ hinj_mkQ
  have hfin_dualB : Module.Finite ℤ_[p] (PadicPontryaginDual p B) :=
    module_finite_dual_of_finite_mod_p
      (DiscreteIwasawaTowerModule.exists_pow_p_smul_eq_zero (p := p)) hfin_N
  obtain ⟨⟨sB, hsB⟩⟩ := id hfin_dualB
  have _ : Module.Finite ℤ_[p]⟦X⟧ (PadicPontryaginDual p B) := ⟨⟨sB, top_unique fun χ _ ↦ by
    have hχ : χ ∈ Submodule.span ℤ_[p] (sB : Set (PadicPontryaginDual p B)) :=
      hsB ▸ Submodule.mem_top
    exact Submodule.span_induction (fun x hx ↦ Submodule.subset_span hx) (zero_mem _)
      (fun _ _ _ _ ha hb ↦ add_mem ha hb)
      (fun r x _ hx ↦ (IsScalarTower.algebraMap_smul ℤ_[p]⟦X⟧ r x) ▸
        Submodule.smul_mem _ (algebraMap ℤ_[p] ℤ_[p]⟦X⟧ r) hx) hχ⟩⟩
  exact ⟨(Iwasawa.module_finite_iff_isTorsion_and_muInvariant_eq_zero.mp hfin_dualB).2,
    hfin_dualB⟩

end SubexpMuZeroCriterion

/-! ### 2. Tower Ramification, Abelian $\zeta_p$-Adjoining, and Hilbert Mod-$p$ Control -/

section TowerRamificationAndHilbert

/-- Any extension $M / E$ of a field $E$ containing a primitive odd-prime root of unity
$\zeta_p$ ($p \ne 2$) is automatically unramified at all infinite places
(`\label{lem:svt-cst-tower-primes}`). -/
theorem unramified_infinite_of_odd_zeta {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (E M : Type u) [Field E] [Field M] [Algebra E M]
    (hζ : ∃ ζ : E, IsPrimitiveRoot ζ p) :
    IsUnramifiedAtInfinitePlaces E M where
  isUnramified w := by
    rw [InfinitePlace.isUnramified_iff]
    refine .inr (InfinitePlace.not_isReal_iff_isComplex.mp fun hv ↦ ?_)
    obtain ⟨ζ, hζp⟩ := hζ
    let v := w.comap (algebraMap E M)
    have hreal : ComplexEmbedding.IsReal v.embedding := InfinitePlace.isReal_iff.mp hv
    have hconj : starRingEnd ℂ (v.embedding ζ) = v.embedding ζ :=
      RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hreal) ζ
    have him0 : (v.embedding ζ).im = 0 := Complex.conj_eq_iff_im.mp hconj
    have hre_eq : ((v.embedding ζ).re : ℂ) = v.embedding ζ := Complex.ext rfl him0.symm
    have hpowC : ((v.embedding ζ).re : ℂ) ^ p = 1 := by
      rw [hre_eq, ← map_pow, hζp.pow_eq_one, map_one]
    have hpowR : (v.embedding ζ).re ^ p = 1 := by exact_mod_cast hpowC
    have habs1 : |(v.embedding ζ).re| = 1 :=
      (pow_eq_one_iff_of_nonneg (abs_nonneg _) hp.out.ne_zero).mp
        (by rw [← abs_pow, hpowR, abs_one])
    rcases (abs_eq (zero_le_one' ℝ)).mp habs1 with hre1 | hrem1
    · have hφ1 : v.embedding ζ = v.embedding 1 := by
        rw [← hre_eq, hre1, Complex.ofReal_one, map_one]
      exact hζp.ne_one hp.out.one_lt (v.embedding.injective hφ1)
    · rw [hrem1, (hp.out.odd_of_ne_two hp2).neg_one_pow] at hpowR
      norm_num at hpowR

private theorem ncard_primesAbove_le_of_ramificationIdx_ge (p : ℕ) [Fact p.Prime]
    (E : Type u) [Field E] [NumberField E] {B : ℕ}
    (hram : ∀ Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 E), B ≤ Q.ramificationIdx ℤ) :
    (primesAboveSet E p).ncard * B ≤ Module.finrank ℚ E := by
  let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpZ_max : pZ.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have _ : pZ.IsPrime := hpZ_max.isPrime
  have hmaps : Set.MapsTo HeightOneSpectrum.asIdeal (primesAboveSet E p) (pZ.primesOver (𝓞 E)) :=
    fun v hv ↦ ⟨v.isPrime, ⟨hpZ_max.eq_of_le
      (Ideal.comap_ne_top (algebraMap ℤ (𝓞 E)) v.isPrime.ne_top) <| by
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq,
          Int.coe_castRingHom]
        simpa only [Int.cast_natCast] using mem_primesAboveSet_iff.mp hv⟩⟩
  have hinj : Set.InjOn HeightOneSpectrum.asIdeal (primesAboveSet E p) :=
    fun _ _ _ _ h ↦ HeightOneSpectrum.ext h
  have hfin_over : (pZ.primesOver (𝓞 E)).Finite := Algebra.QuasiFinite.finite_primesOver pZ
  have hle_over : (primesAboveSet E p).ncard ≤ (pZ.primesOver (𝓞 E)).ncard :=
    Set.ncard_le_ncard_of_injOn HeightOneSpectrum.asIdeal hmaps hinj hfin_over
  let _ : Fintype (pZ.primesOver (𝓞 E)) := hfin_over.fintype
  have hfund := Ideal.sum_ramification_inertia_eq_finrank (S := 𝓞 E) pZ
  calc (primesAboveSet E p).ncard * B
      ≤ (pZ.primesOver (𝓞 E)).ncard * B := Nat.mul_le_mul_right B hle_over
    _ = ∑ _Q : pZ.primesOver (𝓞 E), B := by
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← Finset.card_univ,
          Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ Q : pZ.primesOver (𝓞 E), Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ :=
        Finset.sum_le_sum fun Q _ ↦ le_trans (hram Q.1 Q.2)
          (Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos Q.1 ℤ))
    _ = Module.finrank ℤ (𝓞 E) := hfund
    _ = Module.finrank ℚ E := RingOfIntegers.rank E

/-- Membership characterization of `(cyclotomicZpExtension p L).fixingSubgroup` via the
$\mathbb{Z}_p$-component of the cyclotomic character (`\label{lem:svt-cst-tower-primes}`). -/
theorem mem_fixing_cyclotomicZpExt (p : ℕ) [Fact p.Prime] (L : Type u) [Field L]
    [CharZero L] (σ : Gal(AlgebraicClosure L/L)) :
    σ ∈ (cyclotomicZpExtension p L).fixingSubgroup ↔
      (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p L σ)).2 = 1 := by
  have hfix : (cyclotomicZpExtension p L).fixingSubgroup =
      ((absCyclotomicZpChar p L).ker : Subgroup Gal(AlgebraicClosure L/L)) :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, (absCyclotomicZpChar p L).isClosed_ker⟩
  rw [hfix]
  let σA : Field.absoluteGaloisGroup L := σ
  change absCyclotomicZpChar p L σA = 1 ↔ _
  rw [absCyclotomicZpChar_apply]

/-- **Uniform boundedness of primes above $p$ along `cyclotomicZpLayer p L n`**
(`\label{lem:svt-cst-tower-primes}`): for every prime $p$ and number field $L$, there exists
$s_{\max} \in \mathbb{N}$ bounding `(primesAboveSet (cyclotomicZpLayer p L n) p).ncard` for all
$n \in \mathbb{N}$. -/
theorem exists_primesAbove_bound (p : ℕ) [hp : Fact p.Prime] (L : Type u) [Field L]
    [NumberField L] :
    ∃ s_max : ℕ, ∀ n : ℕ, (primesAboveSet (cyclotomicZpLayer p L n) p).ncard ≤ s_max := by
  let Qinf := cyclotomicZpExtension p ℚ
  let Linf := cyclotomicZpExtension p L
  obtain ⟨e₀, S₀, ⟨v₀, hv₀S⟩, hS₀_p, _, htot, _⟩ :=
    exists_layer_totallyRamified_primesAbove_prime p ℚ Qinf
      (isUnramifiedAway_prime_cyclotomicZpLayer p (mem_fixing_cyclotomicZpExt p ℚ))
      (isUnramifiedAtInfinitePlaces_cyclotomicZpLayer p (mem_fixing_cyclotomicZpExt p ℚ))
  let F₀ := zpLayer p ℚ Qinf e₀
  let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpZ_max : pZ.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have _ : pZ.IsPrime := hpZ_max.isPrime
  refine ⟨Module.finrank ℚ L * p ^ e₀, fun n ↦ ?_⟩
  change (primesAboveSet (zpLayer p L Linf n) p).ncard ≤ _
  rcases le_or_gt n e₀ with hle | hgt
  · have h1 := ncard_primesAbove_le_of_ramificationIdx_ge p (zpLayer p L Linf n)
      (B := 1) (fun Q ⟨hQp, hQl⟩ ↦ by
        have _ : Q.IsPrime := hQp
        have _ : Q.LiesOver pZ := hQl
        exact Ideal.ramificationIdx_pos ℤ Q)
    rw [mul_one, ← Module.finrank_mul_finrank ℚ L (zpLayer p L Linf n), finrank_zpLayer] at h1
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.out.pos hle))
  · let m : ℕ := n - e₀
    have hn_eq : e₀ + m = n := Nat.add_sub_of_le hgt.le
    let Fm := zpLayer p F₀ Qinf m
    let Qn := zpLayer p ℚ Qinf n
    let eShift : Fm ≃ₐ[ℚ] Qn :=
      (zpLayerShiftEquiv p ℚ Qinf e₀ m).trans (IntermediateField.equivOfEq (by rw [hn_eq]))
    let _ : Algebra Fm Qn := eShift.toAlgHom.toRingHom.toAlgebra
    have _ : Module.Finite (𝓞 Fm) (𝓞 Qn) :=
      Module.Finite.of_restrictScalars_finite ℤ (𝓞 Fm) (𝓞 Qn)
    have _ : IsScalarTower ℤ (𝓞 Fm) (𝓞 Qn) :=
      IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    obtain ⟨w₀I, hw₀_p, hw₀_over⟩ := (inferInstance : Nonempty (v₀.asIdeal.primesOver (𝓞 Fm)))
    let w₀ : HeightOneSpectrum (𝓞 Fm) :=
      ⟨w₀I, hw₀_p, Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot w₀I⟩
    have hw₀_under : w₀.under (𝓞 F₀) = v₀ := HeightOneSpectrum.ext hw₀_over.over.symm
    have hw₀_ram_F₀ : w₀.asIdeal.ramificationIdx (𝓞 F₀) = p ^ m :=
      htot m w₀ (hw₀_under.symm ▸ hv₀S)
    have _ : w₀.asIdeal.LiesOver v₀.asIdeal := hw₀_over
    have hv₀_pZ : v₀.asIdeal.LiesOver pZ := ⟨hpZ_max.eq_of_le
      (Ideal.comap_ne_top (algebraMap ℤ (𝓞 F₀)) v₀.isPrime.ne_top) <| by
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq,
          Int.coe_castRingHom]
        simpa only [Int.cast_natCast] using hS₀_p v₀ hv₀S⟩
    have _ : w₀.asIdeal.LiesOver pZ := Ideal.LiesOver.trans w₀.asIdeal v₀.asIdeal pZ
    have hw₀_ram_Z : p ^ m ≤ w₀.asIdeal.ramificationIdx ℤ := by
      rw [Ideal.ramificationIdx_tower (R := ℤ) v₀.asIdeal w₀.asIdeal, hw₀_ram_F₀]
      exact Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos ℤ v₀.asIdeal)
    obtain ⟨u₀I, hu₀_p, hu₀_over⟩ := (inferInstance : Nonempty (w₀.asIdeal.primesOver (𝓞 Qn)))
    have _ : u₀I.IsPrime := hu₀_p
    have _ : u₀I.LiesOver w₀.asIdeal := hu₀_over
    have _ : u₀I.LiesOver pZ := Ideal.LiesOver.trans u₀I w₀.asIdeal pZ
    have hu₀_ram_Z : p ^ m ≤ u₀I.ramificationIdx ℤ := by
      rw [Ideal.ramificationIdx_tower (R := ℤ) w₀.asIdeal u₀I]
      exact le_trans hw₀_ram_Z (Nat.le_mul_of_pos_right _ (Ideal.ramificationIdx_pos (𝓞 Fm) u₀I))
    have _ : IsGalois ℚ Qn := inferInstance
    let _ : MulSemiringAction Gal(Qn/ℚ) (𝓞 Qn) :=
      IsIntegralClosure.MulSemiringAction ℤ ℚ Qn (𝓞 Qn)
    have _ : IsGaloisGroup Gal(Qn/ℚ) ℤ (𝓞 Qn) :=
      IsGaloisGroup.of_isFractionRing Gal(Qn/ℚ) ℤ (𝓞 Qn) ℚ Qn
    have hQn_ram : ∀ P ∈ pZ.primesOver (𝓞 Qn), p ^ m ≤ P.ramificationIdx ℤ := by
      rintro P ⟨hPp, hPl⟩
      have _ : P.IsPrime := hPp
      have _ : P.LiesOver pZ := hPl
      rw [Ideal.ramificationIdx_eq_of_isGaloisGroup pZ P u₀I Gal(Qn/ℚ)]
      exact hu₀_ram_Z
    obtain ⟨φ, _, _⟩ := nonempty_algHom_cyclotomicZpLayer_of_algHom p (Algebra.ofId ℚ L)
      (mem_fixing_cyclotomicZpExt p ℚ) (mem_fixing_cyclotomicZpExt p L) n
    let Ln := zpLayer p L Linf n
    let _ : Algebra Qn Ln := φ.toRingHom.toAlgebra
    have _ : Module.Finite (𝓞 Qn) (𝓞 Ln) :=
      Module.Finite.of_restrictScalars_finite ℤ (𝓞 Qn) (𝓞 Ln)
    have _ : IsScalarTower ℤ (𝓞 Qn) (𝓞 Ln) :=
      IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    have hLn_ram : ∀ Q ∈ pZ.primesOver (𝓞 Ln), p ^ m ≤ Q.ramificationIdx ℤ := by
      rintro Q ⟨hQp, hQl⟩
      have _ : Q.IsPrime := hQp
      have _ : Q.LiesOver pZ := hQl
      let P : Ideal (𝓞 Qn) := Q.under (𝓞 Qn)
      have hP_p : P.IsPrime := Q.comap_isPrime _
      have _ : Q.LiesOver P := ⟨rfl⟩
      have hP_l : P.LiesOver pZ := ⟨by
        rw [Q.over_def pZ, Ideal.under_def, Ideal.under_def,
          show algebraMap ℤ (𝓞 Ln) = (algebraMap (𝓞 Qn) (𝓞 Ln)).comp (algebraMap ℤ (𝓞 Qn)) from
            Subsingleton.elim _ _,
          ← Ideal.comap_comap]⟩
      have _ : P.LiesOver pZ := hP_l
      rw [Ideal.ramificationIdx_tower (R := ℤ) P Q]
      exact le_trans (hQn_ram P ⟨hP_p, hP_l⟩)
        (Nat.le_mul_of_pos_right _ (Ideal.ramificationIdx_pos (𝓞 Qn) Q))
    have hmul := ncard_primesAbove_le_of_ramificationIdx_ge p Ln hLn_ram
    have hdeg_Ln : Module.finrank ℚ Ln = (Module.finrank ℚ L * p ^ e₀) * p ^ m := by
      rw [← Module.finrank_mul_finrank ℚ L Ln, finrank_zpLayer, ← hn_eq, pow_add, mul_assoc]
    exact Nat.le_of_mul_le_mul_right (hmul.trans_eq hdeg_Ln) (pow_pos hp.out.pos m)

/-- **Abelian Galois preservation and coprime degree on adjoining $\zeta_p$**
(`\label{lem:svt-cst-tower-primes}`): for an abelian Galois number field $K / \mathbb{Q}$ and a
primitive $p$-th root of unity $\zeta \in \overline{K}$, $L = K(\zeta)$ is finite over $K$ of
degree coprime to $p$ and `IsAbelianGalois ℚ ↥(IntermediateField.adjoin K {ζ})` holds. -/
theorem isAbelianGalois_adjoin_zeta {p : ℕ} [hp : Fact p.Prime] (K : Type u) [Field K]
    [NumberField K] [IsAbelianGalois ℚ K] {ζ : AlgebraicClosure K} (hζ : IsPrimitiveRoot ζ p) :
    FiniteDimensional K ↥(IntermediateField.adjoin K {ζ}) ∧
      (Module.finrank K ↥(IntermediateField.adjoin K {ζ})).Coprime p ∧
      IsAbelianGalois ℚ ↥(IntermediateField.adjoin K {ζ}) := by
  let L := IntermediateField.adjoin K {ζ}
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have _ : IsCyclotomicExtension {p} K L := hζ.intermediateField_adjoin_isCyclotomicExtension K
  obtain ⟨hfin, _, hcop⟩ := cyclotomic_prime_coprime p K L
  have _ : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have _ : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have _ : IsAbelianGalois ℚ (CyclotomicField p ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {p} ℚ (CyclotomicField p ℚ)
  let jΩ : AlgebraicClosure K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let jK : K →ₐ[ℚ] AlgebraicClosure ℚ := jΩ.comp (IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K))
  let jC : CyclotomicField p ℚ →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  have _ : IsAbelianGalois ℚ ↥jK.fieldRange :=
    IsAbelianGalois.of_algHom jK.equivFieldRange.symm.toAlgHom
  have _ : IsAbelianGalois ℚ ↥jC.fieldRange :=
    IsAbelianGalois.of_algHom jC.equivFieldRange.symm.toAlgHom
  let E : IntermediateField ℚ (AlgebraicClosure ℚ) := jK.fieldRange ⊔ jC.fieldRange
  have _ : IsAbelianGalois ℚ ↥E := inferInstance
  have hleL : jK.fieldRange ≤ E := le_sup_left
  have hleR : jC.fieldRange ≤ E := le_sup_right
  let EK : IntermediateField K (AlgebraicClosure K) :=
    { (E.toSubfield.comap jΩ.toRingHom) with
      algebraMap_mem' := fun a ↦ hleL ⟨a, rfl⟩ }
  have hζQ : IsPrimitiveRoot (jΩ ζ) p := hζ.map_of_injective jΩ.injective
  have hζC : IsPrimitiveRoot (jC (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ))) p :=
    (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).map_of_injective jC.injective
  obtain ⟨k, _, hk⟩ := hζC.eq_pow_of_pow_eq_one hζQ.pow_eq_one
  have hζ_mem : ζ ∈ EK := by
    change jΩ ζ ∈ E
    rw [← hk, ← map_pow]
    exact hleR ⟨_, rfl⟩
  have hL_le : L ≤ EK := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hζ_mem)
  let jL : L →ₐ[ℚ] ↥E :=
    { toFun := fun x ↦ ⟨jΩ x.1, hL_le x.2⟩
      map_one' := Subtype.ext jΩ.map_one
      map_mul' := fun a b ↦ Subtype.ext (jΩ.map_mul a.1 b.1)
      map_zero' := Subtype.ext jΩ.map_zero
      map_add' := fun a b ↦ Subtype.ext (jΩ.map_add a.1 b.1)
      commutes' := fun q ↦ Subtype.ext (jΩ.commutes q) }
  exact ⟨hfin, hcop, IsAbelianGalois.of_algHom jL⟩

/-- $\mathbb{Z}_p$-linear isomorphism identifying `PadicQuotientZ p` with `PadicPrufer p`
(`\label{lem:svt-cst-hilbert-modp}`). -/
def quotientPruferEquiv (p : ℕ) [Fact p.Prime] :
    PadicQuotientZ p ≃ₗ[ℤ_[p]] PadicPrufer p :=
  (Submodule.span ℤ_[p] {(1 : ℚ_[p])}).quotEquivOfEq (1 : Submodule ℤ_[p] ℚ_[p]) <| by
    ext x
    simp [Submodule.mem_one, Submodule.mem_span_singleton, Algebra.smul_def]

/-- Zero-preservation of `quotientPruferEquiv` (`\label{lem:svt-cst-hilbert-modp}`). -/
@[scoped simp]
theorem quotientPruferEquiv_zero (p : ℕ) [Fact p.Prime] :
    quotientPruferEquiv p 0 = 0 :=
  map_zero _

/-- Additive isomorphism identifying `ZMod p` with the $p$-torsion of `PadicPrufer p`
(`\label{lem:svt-cst-hilbert-modp}`). -/
def zmodPruferEquiv (p : ℕ) [hp : Fact p.Prime] :
    ZMod p ≃+ LinearMap.ker (LinearMap.lsmul ℤ_[p] (PadicPrufer p) (p : ℤ_[p])) :=
  let fwd : ZMod p →+ LinearMap.ker (LinearMap.lsmul ℤ_[p] (PadicPrufer p) (p : ℤ_[p])) :=
    { toFun := fun z ↦ ⟨z.val • PadicPrufer.invPow p 1, by
        rw [LinearMap.mem_ker, LinearMap.lsmul_apply, ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_comm,
          ← pow_one (p : ℤ_[p]), PadicPrufer.pow_p_smul_invPow_self, smul_zero]⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b ↦ Subtype.ext <| by
        have hmod : (a + b).val = (a.val + b.val) % p := ZMod.val_add a b
        have hp0 : p ^ 1 • PadicPrufer.invPow p 1 = 0 := by
          rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
          exact PadicPrufer.pow_p_smul_invPow_self p 1
        rw [pow_one] at hp0
        change (a + b).val • PadicPrufer.invPow p 1 =
          a.val • PadicPrufer.invPow p 1 + b.val • PadicPrufer.invPow p 1
        rw [hmod, mod_nsmul_eq_of_nsmul_eq_zero hp0, add_nsmul] }
  AddEquiv.ofBijective fwd ⟨fun z₁ z₂ heq ↦ by
      have hval : z₁.val • PadicPrufer.invPow p 1 = z₂.val • PadicPrufer.invPow p 1 :=
        congrArg Subtype.val heq
      have hsub : ((z₁.val : ℤ_[p]) - (z₂.val : ℤ_[p])) • PadicPrufer.invPow p 1 = 0 := by
        rw [sub_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, hval, sub_self]
      have hdvd_p : (p : ℤ_[p]) ^ 1 ∣ (z₁.val : ℤ_[p]) - (z₂.val : ℤ_[p]) :=
        (PadicPrufer.smul_invPow_eq_zero_iff p 1 _).mp hsub
      have htoZMod : PadicInt.toZModPow 1 ((z₁.val : ℤ_[p]) - (z₂.val : ℤ_[p])) = 0 :=
        (PadicInt.toZModPow_eq_zero_iff_dvd 1 _).mpr hdvd_p
      rw [map_sub, map_natCast, map_natCast, sub_eq_zero] at htoZMod
      have hz_cast : (z₁.val : ZMod p) = (z₂.val : ZMod p) := by
        simpa using congrArg (ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p)) htoZMod
      rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz_cast,
    fun ⟨q, hq⟩ ↦ by
      have hq1 : ((p : ℤ_[p]) ^ 1) • q = 0 := (pow_one (p : ℤ_[p])).symm ▸ hq
      obtain ⟨w, hw⟩ := PadicPrufer.exists_eq_smul_invPow_of_pow_p_smul_eq_zero p hq1
      have _ : NeZero p := ⟨hp.out.ne_zero⟩
      have _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.out.ne_zero⟩
      let t : ZMod (p ^ 1) := PadicInt.toZModPow 1 w
      let z : ZMod p := (t.val : ZMod p)
      refine ⟨z, Subtype.ext ?_⟩
      have hlt : t.val < p := (ZMod.val_lt t).trans_eq (pow_one p)
      have hz_val : z.val = t.val := ZMod.val_natCast_of_lt hlt
      have hto0 : PadicInt.toZModPow 1 (w - (t.val : ℤ_[p])) = 0 := by
        rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
      have hsmul0 := (PadicPrufer.smul_invPow_eq_zero_iff p 1 _).mpr
        ((PadicInt.toZModPow_eq_zero_iff_dvd 1 _).mp hto0)
      rw [sub_smul, sub_eq_zero, Nat.cast_smul_eq_nsmul] at hsmul0
      change z.val • PadicPrufer.invPow p 1 = q
      rw [hz_val, ← hsmul0, hw]⟩

/-- Zero-preservation of `zmodPruferEquiv` (`\label{lem:svt-cst-hilbert-modp}`). -/
@[scoped simp]
theorem zmodPruferEquiv_zero (p : ℕ) [Fact p.Prime] :
    zmodPruferEquiv p 0 = 0 :=
  map_zero _

/-- Additive isomorphism identifying `ZMod p` with the $p$-torsion of `PadicQuotientZ p`
(`\label{lem:svt-cst-hilbert-modp}`). -/
def zmodQuotientEquiv (p : ℕ) [Fact p.Prime] :
    ZMod p ≃+ LinearMap.ker (LinearMap.lsmul ℤ_[p] (PadicQuotientZ p) (p : ℤ_[p])) :=
  let eP := quotientPruferEquiv p
  (zmodPruferEquiv p).trans
    ({ toFun := fun x ↦ ⟨eP.symm x.1, by
        change (p : ℤ_[p]) • eP.symm x.1 = 0
        rw [← map_smul, show (p : ℤ_[p]) • x.1 = 0 from x.2, map_zero]⟩
       invFun := fun y ↦ ⟨eP y.1, by
        change (p : ℤ_[p]) • eP y.1 = 0
        rw [← map_smul, show (p : ℤ_[p]) • y.1 = 0 from y.2, map_zero]⟩
       left_inv := fun x ↦ Subtype.ext (eP.apply_symm_apply x.1)
       right_inv := fun y ↦ Subtype.ext (eP.symm_apply_apply y.1)
       map_add' := fun x y ↦ Subtype.ext (map_add eP.symm x.1 y.1) } :
      LinearMap.ker (LinearMap.lsmul ℤ_[p] (PadicPrufer p) (p : ℤ_[p])) ≃+
        LinearMap.ker (LinearMap.lsmul ℤ_[p] (PadicQuotientZ p) (p : ℤ_[p])))

/-- Zero-preservation of `zmodQuotientEquiv` (`\label{lem:svt-cst-hilbert-modp}`). -/
@[scoped simp]
theorem zmodQuotientEquiv_zero (p : ℕ) [Fact p.Prime] :
    zmodQuotientEquiv p 0 = 0 :=
  map_zero _

/-- **Hilbert class-field bound on everywhere-unramified mod-$p$ characters**
(`\label{lem:svt-cst-hilbert-modp}`): when $p \ne 2$ and $\zeta_p \in E$, the group of continuous
mod-$p$ characters of $G_E$ vanishing on all inertia subgroups has cardinality at most
$p^{v_p(h(E))}$. -/
theorem natCard_inertiaModP_le (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (E : Type u) [Field E] [NumberField E] (hζE : ∃ ζ : E, IsPrimitiveRoot ζ p) :
    Finite {ψ : Field.absoluteGaloisGroup E →ₜ* Multiplicative (ZMod p) //
        ∀ v : HeightOneSpectrum (𝓞 E), ∀ σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion E),
          ψ (Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)) σ) = 1} ∧
      Nat.card {ψ : Field.absoluteGaloisGroup E →ₜ* Multiplicative (ZMod p) //
        ∀ v : HeightOneSpectrum (𝓞 E), ∀ σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion E),
          ψ (Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)) σ) = 1} ≤
        p ^ padicValNat p (NumberField.classNumber E) := by
  let S := {ψ : Field.absoluteGaloisGroup E →ₜ* Multiplicative (ZMod p) //
    ∀ v : HeightOneSpectrum (𝓞 E), ∀ σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion E),
      ψ (Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)) σ) = 1}
  classical
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨L_H, _, _, _, _, _, artin, hLH⟩ := exists_isPHilbertField p E
  let jH : L_H →ₐ[E] AlgebraicClosure E := IsAlgClosed.lift
  let H_img : IntermediateField E (AlgebraicClosure E) := jH.fieldRange
  have _ : IsGalois E H_img := (jH.equivFieldRange.symm.transfer_galois).mpr inferInstance
  have _ : Normal E H_img := IsGalois.to_normal
  have _ : H_img.fixingSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois H_img).mpr inferInstance
  have hle_fix : ∀ ψ : S,
      H_img.fixingSubgroup ≤ (ψ.1.toMonoidHom.ker : Subgroup Gal(AlgebraicClosure E/E)) :=
    fun ψ ↦ by
      let kerψ : Subgroup Gal(AlgebraicClosure E/E) := ψ.1.toMonoidHom.ker
      have _ : kerψ.Normal := ψ.1.toMonoidHom.normal_ker
      let Kψ : IntermediateField E (AlgebraicClosure E) := IntermediateField.fixedField kerψ
      have hopen : IsOpen (kerψ : Set Gal(AlgebraicClosure E/E)) :=
        (isOpen_discrete ({1} : Set (Multiplicative (ZMod p)))).preimage ψ.1.continuous
      have hfix_K : Kψ.fixingSubgroup = kerψ :=
        InfiniteGalois.fixingSubgroup_fixedField ⟨kerψ, Subgroup.isClosed_of_isOpen _ hopen⟩
      have _ : FiniteDimensional E Kψ := (InfiniteGalois.isOpen_iff_finite Kψ).mp (hfix_K ▸ hopen)
      have _ : NumberField Kψ := NumberField.of_module_finite E Kψ
      have _ : IsGalois E Kψ :=
        (InfiniteGalois.normal_iff_isGalois Kψ).mp (hfix_K ▸ ψ.1.toMonoidHom.normal_ker)
      have _ : Normal E Kψ := IsGalois.to_normal
      have _ : IsMulCommutative Gal(Kψ/E) := ⟨⟨fun x y ↦ by
        obtain ⟨σ₁, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure E) x
        obtain ⟨σ₂, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure E) y
        have hcomm : σ₁ * σ₂ * σ₁⁻¹ * σ₂⁻¹ ∈ Kψ.fixingSubgroup := by
          rw [hfix_K]
          let g₁ : Field.absoluteGaloisGroup E := σ₁
          let g₂ : Field.absoluteGaloisGroup E := σ₂
          change ψ.1 (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) = 1
          rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (ψ.1 g₁) (ψ.1 g₂)]
          group
        have h1 : AlgEquiv.restrictNormalHom Kψ (σ₁ * σ₂ * σ₁⁻¹ * σ₂⁻¹) = 1 :=
          AlgEquiv.ext fun z ↦ Subtype.ext
            ((AlgEquiv.restrictNormal_commutes _ Kψ z).trans (hcomm z))
        rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
        exact eq_of_mul_inv_eq_one (by rwa [mul_inv_rev, ← mul_assoc])⟩⟩
      have _ : IsAbelianGalois E Kψ := {}
      have hdeg : ∃ r : ℕ, Module.finrank E Kψ = p ^ r := by
        have hcard_eq : Module.finrank E Kψ = Nat.card ψ.1.toMonoidHom.range := by
          rw [← IsGalois.card_aut_eq_finrank E Kψ,
            ← Nat.card_congr (quotientFixingSubgroupEquiv E (AlgebraicClosure E) Kψ).toEquiv,
            Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hfix_K).toEquiv]
          exact Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ.1.toMonoidHom).toEquiv
        have hdvd_p : Nat.card ψ.1.toMonoidHom.range ∣ p := by
          have hd := Subgroup.card_subgroup_dvd_card ψ.1.toMonoidHom.range
          rwa [show Nat.card (Multiplicative (ZMod p)) = p from
            (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)] at hd
        rcases (Nat.dvd_prime hp.out).mp hdvd_p with h1 | hp_eq
        · exact ⟨0, hcard_eq.trans (h1.trans (pow_zero p).symm)⟩
        · exact ⟨1, hcard_eq.trans (hp_eq.trans (pow_one p).symm)⟩
      have hfin : ∀ w : HeightOneSpectrum (𝓞 Kψ), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal :=
        fun w ↦ ((isUnramifiedIn_iff_inertia_le Kψ (w.under (𝓞 E))).mpr fun σ hσ ↦
          hfix_K ▸ ψ.2 (w.under (𝓞 E)) σ hσ) w.asIdeal w.isPrime ⟨rfl⟩
      have hinf : IsUnramifiedAtInfinitePlaces E Kψ :=
        unramified_infinite_of_odd_zeta hp2 E Kψ hζE
      obtain ⟨fH⟩ := nonempty_algHom_of_isPHilbertField p hLH hdeg hfin hinf
      have hK_eq : (jH.comp fH).fieldRange = Kψ := AlgHom.fieldRange_of_normal (jH.comp fH)
      have hK_le : Kψ ≤ H_img := by
        rw [← hK_eq]
        rintro _ ⟨x, rfl⟩
        exact ⟨fH x, rfl⟩
      have hsub_fix : H_img.fixingSubgroup ≤ Kψ.fixingSubgroup :=
        IntermediateField.fixingSubgroup_antitone hK_le
      rwa [hfix_K] at hsub_fix
  let qEquiv := quotientFixingSubgroupEquiv E (AlgebraicClosure E) H_img
  let artinToImg : pPrimaryClassSubgroup p E →* Gal(AlgebraicClosure E/E) ⧸ H_img.fixingSubgroup :=
    qEquiv.symm.toMonoidHom.comp (jH.equivFieldRange.autCongr.toMonoidHom.comp artin.toMonoidHom)
  have hartin_surj : Surjective artinToImg :=
    qEquiv.symm.surjective.comp (jH.equivFieldRange.autCongr.surjective.comp artin.surjective)
  let A_cl := Additive (pPrimaryClassSubgroup p E)
  have hA_p : ∀ a : A_cl, ∃ k : ℕ, p ^ k • a = 0 := fun a ↦
    ⟨padicValNat p (NumberField.classNumber E), Additive.toMul.injective <| by
      rw [toMul_nsmul, toMul_zero, ← natCard_pPrimaryClassSubgroup p E]
      exact pow_card_eq_one'⟩
  let _ : Module ℤ_[p] A_cl := pPrimaryModule p hA_p
  have hA_padic : ∀ a : A_cl, ∃ k : ℕ, ((p : ℤ_[p]) ^ k) • a = 0 := fun a ↦ by
    obtain ⟨k, hk⟩ := hA_p a
    exact ⟨k, by rwa [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]⟩
  let eTors := zmodPruferEquiv p
  let toDual : S → PadicPontryaginDual p A_cl := fun ψ ↦
    let fCl : pPrimaryClassSubgroup p E →* Multiplicative (ZMod p) :=
      (QuotientGroup.lift H_img.fixingSubgroup ψ.1.toMonoidHom (hle_fix ψ)).comp artinToImg
    let φAdd : A_cl →+ PadicPrufer p :=
      ((LinearMap.ker
          (LinearMap.lsmul ℤ_[p] (PadicPrufer p) (p : ℤ_[p]))).subtype.toAddMonoidHom.comp
        eTors.toAddMonoidHom).comp
        { toFun := fun a ↦ Multiplicative.toAdd (fCl (Additive.toMul a))
          map_zero' := by simp
          map_add' := fun a b ↦ by
            change Multiplicative.toAdd (fCl (Additive.toMul a * Additive.toMul b)) = _
            rw [map_mul, toAdd_mul] }
    PadicPontryaginDual.ofLinearMap
      { toFun := φAdd
        map_add' := φAdd.map_add
        map_smul' := map_padicInt_smul_of_pPrimary hA_padic
          (PadicPrufer.exists_pow_p_smul_eq_zero p) φAdd }
  have hinj_dual : Injective toDual := fun ψ₁ ψ₂ heq ↦ Subtype.ext <| ContinuousMonoidHom.ext
    fun τ ↦ by
      obtain ⟨c, hc⟩ := hartin_surj (QuotientGroup.mk (s := H_img.fixingSubgroup) τ)
      have hval := DFunLike.congr_fun heq (Additive.ofMul c)
      have hsub := eTors.injective (Subtype.ext hval)
      have hmul := Multiplicative.toAdd.injective hsub
      change (QuotientGroup.lift H_img.fixingSubgroup ψ₁.1.toMonoidHom (hle_fix ψ₁))
          (artinToImg c) =
        (QuotientGroup.lift H_img.fixingSubgroup ψ₂.1.toMonoidHom (hle_fix ψ₂))
          (artinToImg c) at hmul
      rwa [hc] at hmul
  have _ : Finite A_cl := Finite.of_equiv (pPrimaryClassSubgroup p E) Additive.ofMul
  have _ : Finite (PadicPontryaginDual p A_cl) := inferInstance
  refine ⟨Finite.of_injective toDual hinj_dual, ?_⟩
  calc Nat.card S
      ≤ Nat.card (PadicPontryaginDual p A_cl) := Nat.card_le_card_of_injective toDual hinj_dual
    _ = Nat.card A_cl := natCard_padicPontryaginDual_eq p A_cl
    _ = p ^ padicValNat p (NumberField.classNumber E) :=
        (Nat.card_congr Additive.toMul).trans (natCard_pPrimaryClassSubgroup p E)

end TowerRamificationAndHilbert

/-! ### 3. Discrete Cyclotomic Shafarevich–Tate Tower Module -/

section CyclotomicShaTowerSection

/-- Normality of `(absCyclotomicZpChar p L).ker` inside `Field.absoluteGaloisGroup L`
(`\label{def:svt-cst-sha-tower}`). -/
@[expose]
scoped instance instKerNormal (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] :
    (absCyclotomicZpChar p L).ker.Normal :=
  (absCyclotomicZpChar p L).toMonoidHom.normal_ker

/-- Closedness of `(absCyclotomicZpChar p L).ker` inside `Field.absoluteGaloisGroup L`
(`\label{def:svt-cst-sha-tower}`). -/
@[expose]
scoped instance instKerClosed (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] :
    IsClosed ((absCyclotomicZpChar p L).ker : Set (Field.absoluteGaloisGroup L)) :=
  isClosed_singleton.preimage (absCyclotomicZpChar p L).continuous

/-- Any closed subgroup of `Multiplicative ℤ_[p]` containing `Multiplicative.ofAdd 1` equals `⊤`
(`\label{def:svt-cst-sha-tower}`). -/
theorem closedSubgroup_eq_top_of_one (p : ℕ) [Fact p.Prime]
    (S : ClosedSubgroup (Multiplicative ℤ_[p]))
    (h1 : Multiplicative.ofAdd (1 : ℤ_[p]) ∈ S) : S = ⊤ := by
  have hne : S ≠ ⊥ := fun hbot ↦ by
    rw [hbot, ClosedSubgroup.mem_bot] at h1
    exact one_ne_zero (congrArg Multiplicative.toAdd h1)
  obtain ⟨k, hk, _⟩ := (closedSubgroup_padicInt_eq_bot_or_existsUnique p S).resolve_left hne
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [hk]
    ext
    simp
  · rw [hk, mem_padicIntClosedLevel_iff, toAdd_ofAdd] at h1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk_pos.ne'
    exact absurd (isUnit_of_dvd_one ((dvd_pow_self (p : ℤ_[p]) (Nat.succ_ne_zero j)).trans h1))
      PadicInt.irreducible_p.not_isUnit

/-- Topological group isomorphism `(G ⧸ φ.ker) ≃ₜ* Multiplicative ℤ_[p]` for a continuous
homomorphism with range `padicIntClosedLevel p m` (`\label{def:svt-cst-sha-tower}`). -/
def rangeQuotEquiv (p : ℕ) [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [CompactSpace G]
    (φ : G →ₜ* Multiplicative ℤ_[p]) (m : ℕ)
    (hrange : φ.toMonoidHom.range = (padicIntClosedLevel p m).toSubgroup) :
    (G ⧸ φ.toMonoidHom.ker) ≃ₜ* Multiplicative ℤ_[p] :=
  let _ : φ.toMonoidHom.ker.Normal := φ.toMonoidHom.normal_ker
  let e1 : (G ⧸ φ.toMonoidHom.ker) ≃* φ.toMonoidHom.range :=
    QuotientGroup.quotientKerEquivRange φ.toMonoidHom
  have he1_cont : Continuous e1 :=
    (QuotientGroup.isQuotientMap_mk φ.toMonoidHom.ker).continuous_iff.mpr
      (φ.continuous.subtype_mk _)
  let _ : CompactSpace (G ⧸ φ.toMonoidHom.ker) := Quotient.compactSpace
  let e1Top : (G ⧸ φ.toMonoidHom.ker) ≃ₜ* φ.toMonoidHom.range :=
    ContinuousMulEquiv.mk e1 he1_cont
      (he1_cont.continuous_symm_of_equiv_compact_to_t2 (f := e1.toEquiv))
  let e2Top : φ.toMonoidHom.range ≃ₜ* padicIntClosedLevel p m :=
    { toMulEquiv := MulEquiv.subgroupCongr hrange
      continuous_toFun := continuous_id.subtype_map fun _ hx ↦ hrange ▸ hx
      continuous_invFun := continuous_id.subtype_map fun _ hx ↦ hrange.symm ▸ hx }
  e1Top.trans (e2Top.trans (PaperLib.Iwasawa.CyclotomicTower.padicIntClosedLevelEquiv p m).symm)

/-- Evaluation of `padicIntClosedLevelEquiv` on `rangeQuotEquiv` cosets
(`\label{def:svt-cst-sha-tower}`). -/
theorem rangeQuotEquiv_apply (p : ℕ) [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [CompactSpace G]
    (φ : G →ₜ* Multiplicative ℤ_[p]) (m : ℕ)
    (hrange : φ.toMonoidHom.range = (padicIntClosedLevel p m).toSubgroup) (g : G) :
    PaperLib.Iwasawa.CyclotomicTower.padicIntClosedLevelEquiv p m
      (rangeQuotEquiv p φ m hrange (QuotientGroup.mk (s := φ.toMonoidHom.ker) g)) =
      ⟨φ g, by
        change φ g ∈ (padicIntClosedLevel p m).toSubgroup
        rw [← hrange]
        exact ⟨g, rfl⟩⟩ := by
  dsimp only [rangeQuotEquiv, ContinuousMulEquiv.trans_apply]
  exact (PaperLib.Iwasawa.CyclotomicTower.padicIntClosedLevelEquiv p m).apply_symm_apply _

/-- Existence of a topological isomorphism identifying $G_L / \ker(\psi_{p, L})$ with
`Multiplicative ℤ_[p]` compatibly with the finite layers `cyclotomicZpLayer p L n`
(`\label{def:svt-cst-sha-tower}`). -/
theorem exists_cyclotomicQuotEquiv (p : ℕ) [hp : Fact p.Prime] (L : Type u) [Field L]
    [NumberField L] :
    ∃ κ : (Field.absoluteGaloisGroup L ⧸ (absCyclotomicZpChar p L).ker) ≃ₜ* Multiplicative ℤ_[p],
      ∀ (n : ℕ) (σ : Field.absoluteGaloisGroup L),
        (σ : Gal(AlgebraicClosure L/L)) ∈
          ((cyclotomicZpLayer p L n).map (cyclotomicZpExtension p L).val).fixingSubgroup ↔
          (p : ℤ_[p]) ^ n ∣
            (κ (QuotientGroup.mk (s := (absCyclotomicZpChar p L).ker) σ)).toAdd := by
  let _ : CompactSpace (Field.absoluteGaloisGroup L) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure L/L))
  obtain ⟨mL, hrange, hlvl⟩ :=
    exists_level_fixingSubgroup_map_zpLayer p (mem_fixing_cyclotomicZpExt p L)
  let κ := rangeQuotEquiv p (absCyclotomicZpChar p L) mL hrange
  refine ⟨κ, fun n σ ↦ ?_⟩
  let σG : Gal(AlgebraicClosure L/L) := σ
  have h1_iff : σG ∈
      ((cyclotomicZpLayer p L n).map (cyclotomicZpExtension p L).val).fixingSubgroup ↔
      absCyclotomicZpChar p L σ ∈ (padicIntLevel p (mL + n)).toOpenSubgroup :=
    hlvl n σG
  refine h1_iff.trans ?_
  change absCyclotomicZpChar p L σ ∈ padicIntLevel p (mL + n) ↔ _
  have hmem_lvl : absCyclotomicZpChar p L σ ∈ padicIntClosedLevel p mL := by
    change absCyclotomicZpChar p L σ ∈ (padicIntClosedLevel p mL).toSubgroup
    rw [← hrange]
    exact ⟨σ, rfl⟩
  let q := κ (QuotientGroup.mk (s := (absCyclotomicZpChar p L).ker) σ)
  have h1 : PaperLib.Iwasawa.CyclotomicTower.padicIntClosedLevelEquiv p mL q =
      ⟨absCyclotomicZpChar p L σ, hmem_lvl⟩ :=
    (PaperLib.Iwasawa.CyclotomicTower.padicIntClosedLevelEquiv p mL).apply_symm_apply _
  have hmul : (p : ℤ_[p]) ^ mL * q.toAdd = (absCyclotomicZpChar p L σ).toAdd :=
    (PaperLib.Iwasawa.CyclotomicTower.coe_toAdd_padicIntClosedLevelEquiv p mL q).symm.trans
      (congrArg (fun z : padicIntClosedLevel p mL ↦ (z : Multiplicative ℤ_[p]).toAdd) h1)
  rw [mem_padicIntLevel_iff, ← hmul, pow_add]
  exact mul_dvd_mul_iff_left (pow_ne_zero mL (Nat.cast_ne_zero.mpr hp.out.ne_zero))

/-- Chosen topological group isomorphism identifying $G_L / \ker(\psi_{p, L})$ with
`Multiplicative ℤ_[p]` (`\label{def:svt-cst-sha-tower}`). -/
@[expose]
def cyclotomicQuotEquiv (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [NumberField L] :
    (Field.absoluteGaloisGroup L ⧸ (absCyclotomicZpChar p L).ker) ≃ₜ* Multiplicative ℤ_[p] :=
  Classical.choose (exists_cyclotomicQuotEquiv p L)

/-- Chosen lift $\gamma_L \in G_L$ mapping to `Multiplicative.ofAdd 1` under `cyclotomicQuotEquiv`
(`\label{def:svt-cst-sha-tower}`). -/
def cyclotomicGen (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [NumberField L] :
    Field.absoluteGaloisGroup L :=
  Classical.choose
    (QuotientGroup.mk_surjective ((cyclotomicQuotEquiv p L).symm (Multiplicative.ofAdd 1)))

/-- Quotient evaluation of `cyclotomicGen` (`\label{def:svt-cst-sha-tower}`). -/
theorem cyclotomicGen_mk (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [NumberField L] :
    (QuotientGroup.mk (s := (absCyclotomicZpChar p L).ker) (cyclotomicGen p L)) =
      (cyclotomicQuotEquiv p L).symm (Multiplicative.ofAdd 1) :=
  Classical.choose_spec
    (QuotientGroup.mk_surjective ((cyclotomicQuotEquiv p L).symm (Multiplicative.ofAdd 1)))

/-- Whenever $F$ contains a primitive $p$-th root of unity, the $p$-adic cyclotomic character takes
values in `unitsPrincipal p 1` (`\label{def:svt-cst-sha-tower}`). -/
theorem mem_unitsPrincipal_of_zeta {p : ℕ} [Fact p.Prime] {F : Type u} [Field F]
    (hζ : ∃ ζ : F, IsPrimitiveRoot ζ p) (σ : Field.absoluteGaloisGroup F) :
    localCyclotomicCharacter p F σ ∈ unitsPrincipal p 1 := by
  obtain ⟨ζ, hζp⟩ := hζ
  exact localCyclotomicCharacter_mem_unitsPrincipal ⟨ζ, (pow_one p).symm ▸ hζp⟩ σ

/-- For odd $p \ne 2$ and $\zeta_p \in F$, $\ker(\psi_{p, F})$ coincides with
$\ker(\chi_{\mathrm{cyc}})$ (`\label{def:svt-cst-sha-tower}`). -/
theorem mem_absCyclotomicKer_iff_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {F : Type u} [Field F] (hζ : ∃ ζ : F, IsPrimitiveRoot ζ p)
    (σ : Field.absoluteGaloisGroup F) :
    σ ∈ (absCyclotomicZpChar p F).ker ↔ localCyclotomicCharacter p F σ = 1 := by
  rw [MonoidHom.mem_ker]
  change absCyclotomicZpChar p F σ = 1 ↔ _
  rw [absCyclotomicZpChar_apply]
  refine ⟨fun hker ↦ ?_, fun h1 ↦ by
    rw [h1, map_one]
    rfl⟩
  have hmem : localCyclotomicCharacter p F σ ∈ unitsPrincipal p (padicUnitsDepth p) :=
    (padicUnitsDepth_of_ne_two hp2).symm ▸ mem_unitsPrincipal_of_zeta hζ σ
  have hfst : (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p F σ)).1 = 1 := by
    rw [padicIntUnitsEquivZModUnitsProd_apply_fst, unitsToZModPow_eq_one_iff]
    exact hmem
  exact (padicIntUnitsEquivZModUnitsProd p).injective
    ((Prod.ext hfst hker).trans (map_one _).symm)

/-- Principal $p$-adic unit $u_0 = \chi_{\mathrm{cyc}}(\gamma_L) \in U^{(1)}(\mathbb{Z}_p)$ when
$\zeta_p \in L$ (`\label{def:svt-cst-sha-tower}`). -/
@[expose]
def cyclotomicBaseUnit (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [NumberField L]
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ p) : principalUnits ℤ_[p] :=
  ⟨localCyclotomicCharacter p L (cyclotomicGen p L),
    (principalUnits_padicInt_eq p).symm ▸ mem_unitsPrincipal_of_zeta hζ (cyclotomicGen p L)⟩

/-- Nontriviality $u_0 \ne 1$ for odd $p \ne 2$ (`\label{def:svt-cst-sha-tower}`). -/
theorem cyclotomicBaseUnit_ne_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (L : Type u) [Field L]
    [NumberField L] (hζ : ∃ ζ : L, IsPrimitiveRoot ζ p) :
    cyclotomicBaseUnit p L hζ ≠ 1 := fun h1 ↦ by
  have hmem : cyclotomicGen p L ∈ (absCyclotomicZpChar p L).ker :=
    (mem_absCyclotomicKer_iff_eq_one hp2 hζ (cyclotomicGen p L)).mpr (congrArg Subtype.val h1)
  have hmk1 : QuotientGroup.mk (s := (absCyclotomicZpChar p L).ker) (cyclotomicGen p L) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hmem
  have hq := congrArg (cyclotomicQuotEquiv p L) (hmk1.symm.trans (cyclotomicGen_mk p L))
  rw [map_one, ContinuousMulEquiv.apply_symm_apply] at hq
  exact one_ne_zero (congrArg Multiplicative.toAdd hq.symm)

/-- Injectivity of restriction to $\ker(\psi_{p, F})$ on negative twists ($e \ge 1$) and mod-$p$
character bound on $G_F / \ker(\psi_{p, F})$ when $p \ne 2$ and $\zeta_p \in F$
(`\label{def:svt-cst-sha-tower}`). -/
theorem res_ker_and_quotHom_of_odd_zeta {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (F : Type u) [Field F] (hζ : ∃ ζ : F, IsPrimitiveRoot ζ p) :
    (∀ {e : ℕ}, 1 ≤ e →
      Injective (explicitRes1 (Field.absoluteGaloisGroup F)
        (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter p F) (-(e : ℤ)))
        (absCyclotomicZpChar p F).ker)) ∧
    Finite ((Field.absoluteGaloisGroup F ⧸ (absCyclotomicZpChar p F).ker) →ₜ*
      Multiplicative (ZMod p)) ∧
    Nat.card ((Field.absoluteGaloisGroup F ⧸ (absCyclotomicZpChar p F).ker) →ₜ*
      Multiplicative (ZMod p)) ≤ p := by
  let G := Field.absoluteGaloisGroup F
  let _ : CompactSpace G := inferInstanceAs (CompactSpace Gal(AlgebraicClosure F/F))
  let _ : TotallyDisconnectedSpace G :=
    inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure F/F))
  let K_F := (absCyclotomicZpChar p F).ker
  let R_cl : ClosedSubgroup (Multiplicative ℤ_[p]) :=
    ⟨(absCyclotomicZpChar p F).range,
      (isCompact_range (absCyclotomicZpChar p F).continuous).isClosed⟩
  rcases closedSubgroup_padicInt_eq_bot_or_existsUnique p R_cl with hbot | ⟨m, hm, _⟩
  · have htop : K_F = ⊤ := eq_top_iff.mpr fun σ _ ↦ by
      have hmem : absCyclotomicZpChar p F σ ∈ R_cl := ⟨σ, rfl⟩
      rwa [hbot, ClosedSubgroup.mem_bot] at hmem
    refine ⟨fun {e} _ x y hxy ↦ ?_, ?_⟩
    · have hzero : explicitRes1 G _ K_F (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (x - y)
      rw [← hc, explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hzero
      obtain ⟨m₀, hm₀⟩ := hzero
      refine sub_eq_zero.mp ?_
      rw [← hc, H1pi_eq_zero_iff, mem_B1_iff]
      exact ⟨m₀, fun g ↦ by simpa [cocyclesMap1_apply] using hm₀ ⟨g, htop ▸ trivial⟩⟩
    · have hsub_Q : Subsingleton (G ⧸ K_F) := ⟨fun a b ↦ by
        obtain ⟨ga, rfl⟩ := QuotientGroup.mk_surjective a
        obtain ⟨gb, rfl⟩ := QuotientGroup.mk_surjective b
        exact ((QuotientGroup.eq_one_iff ga).mpr (htop ▸ trivial)).trans
          ((QuotientGroup.eq_one_iff gb).mpr (htop ▸ trivial)).symm⟩
      have _ : Unique ((G ⧸ K_F) →ₜ* Multiplicative (ZMod p)) :=
        { default := ⟨1, continuous_const⟩
          uniq := fun f ↦ ContinuousMonoidHom.ext fun q ↦ by
            rw [hsub_Q.elim q 1, map_one]
            rfl }
      exact ⟨inferInstance, (Nat.card_unique).trans_le hp.out.pos⟩
  · let κ_F : (G ⧸ K_F) ≃ₜ* Multiplicative ℤ_[p] :=
      rangeQuotEquiv p (absCyclotomicZpChar p F) m (congrArg ClosedSubgroup.toSubgroup hm)
    obtain ⟨γ_F, hγ_F⟩ := QuotientGroup.mk_surjective (κ_F.symm (Multiplicative.ofAdd 1))
    have hγ_ne : localCyclotomicCharacter p F γ_F ≠ 1 := fun h1 ↦ by
      have hmk1 : QuotientGroup.mk (s := K_F) γ_F = 1 :=
        (QuotientGroup.eq_one_iff γ_F).mpr ((mem_absCyclotomicKer_iff_eq_one hp2 hζ γ_F).mpr h1)
      have hq := congrArg κ_F (hmk1.symm.trans hγ_F)
      rw [map_one, ContinuousMulEquiv.apply_symm_apply] at hq
      exact one_ne_zero (congrArg Multiplicative.toAdd hq.symm)
    refine ⟨fun {e} he x y hxy ↦ ?_, ?_⟩
    · have hbij := bijective_zpQuotientRes hp2 K_F (instKerClosed p F) κ_F
        (continuousLocalCyclotomicCharacter p F)
        (fun h hh ↦ (continuousLocalCyclotomicCharacter_apply p F h).trans
          ((mem_absCyclotomicKer_iff_eq_one hp2 hζ h).mp hh))
        hγ_F
        ((continuousLocalCyclotomicCharacter_apply p F γ_F).symm ▸
          mem_unitsPrincipal_of_zeta hζ γ_F)
        ((continuousLocalCyclotomicCharacter_apply p F γ_F).symm ▸ hγ_ne) he
      exact hbij.1 (Subtype.ext (by rw [coe_explicitResConj1, coe_explicitResConj1, hxy]))
    · let evGen : ((G ⧸ K_F) →ₜ* Multiplicative (ZMod p)) → Multiplicative (ZMod p) :=
        fun f ↦ f (κ_F.symm (Multiplicative.ofAdd 1))
      have hinj : Injective evGen := fun f₁ f₂ heq ↦ ContinuousMonoidHom.ext fun q ↦ by
        let g₁ := f₁.comp (κ_F.symm : Multiplicative ℤ_[p] →ₜ* (G ⧸ K_F))
        let g₂ := f₂.comp (κ_F.symm : Multiplicative ℤ_[p] →ₜ* (G ⧸ K_F))
        let EqS : ClosedSubgroup (Multiplicative ℤ_[p]) :=
          ⟨{ carrier := {x | g₁ x = g₂ x}
             one_mem' := (map_one g₁).trans (map_one g₂).symm
             mul_mem' := fun {a b} ha hb ↦ by
               change g₁ (a * b) = g₂ (a * b)
               rw [map_mul, map_mul, ha, hb]
             inv_mem' := fun {a} ha ↦ by
               change g₁ a⁻¹ = g₂ a⁻¹
               rw [map_inv, map_inv, ha] },
           isClosed_eq g₁.continuous g₂.continuous⟩
        have htopS := closedSubgroup_eq_top_of_one p EqS heq
        have hgk : g₁ (κ_F q) = g₂ (κ_F q) := (htopS ▸ trivial : κ_F q ∈ EqS)
        simpa [g₁, g₂] using hgk
      have _ : NeZero p := ⟨hp.out.ne_zero⟩
      exact ⟨Finite.of_injective evGen hinj,
        (Nat.card_le_card_of_injective evGen hinj).trans_eq
          ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p))⟩

/-- Pointwise $\mathbb{Z}_p$-module structure on continuous homomorphisms into
`Multiplicative (DivisiblePadicTateTwist χ 0)` (`\label{def:svt-cst-sha-tower}`). -/
scoped instance instHomModule (p : ℕ) [Fact p.Prime] {G K : Type u} [Group G]
    [TopologicalSpace G] [Group K] [TopologicalSpace K] (χ : G →ₜ* ℤ_[p]ˣ) :
    Module ℤ_[p] (Additive (K →ₜ* Multiplicative (DivisiblePadicTateTwist χ 0))) where
  smul r f :=
    let sc : Multiplicative (DivisiblePadicTateTwist χ 0) →
        Multiplicative (DivisiblePadicTateTwist χ 0) :=
      fun q ↦ Multiplicative.ofAdd (DivisiblePadicTateTwist.mk (r • (Multiplicative.toAdd q).val))
    Additive.ofMul
      { toFun := sc ∘ fun k ↦ Additive.toMul f k
        map_one' := Multiplicative.toAdd.injective <| DivisiblePadicTateTwist.ext <| by
          change r • (Multiplicative.toAdd (Additive.toMul f 1)).val = 0
          rw [map_one, toAdd_one]
          exact smul_zero r
        map_mul' := fun a b ↦ Multiplicative.toAdd.injective <| DivisiblePadicTateTwist.ext <| by
          change r • (Multiplicative.toAdd (Additive.toMul f (a * b))).val =
            r • (Multiplicative.toAdd (Additive.toMul f a)).val +
              r • (Multiplicative.toAdd (Additive.toMul f b)).val
          rw [map_mul, toAdd_mul, DivisiblePadicTateTwist.val_add, smul_add]
        continuous_toFun := by
          let _ : DiscreteTopology (Multiplicative (DivisiblePadicTateTwist χ 0)) :=
            (Multiplicative.toAdd
              (α := DivisiblePadicTateTwist χ 0)).toHomeomorphOfDiscrete.symm.discreteTopology
          exact Continuous.comp (g := sc) continuous_of_discreteTopology
            (Additive.toMul f).continuous }
  one_smul f := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    Multiplicative.toAdd.injective (DivisiblePadicTateTwist.ext (one_smul _ _))
  mul_smul r s f := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    Multiplicative.toAdd.injective (DivisiblePadicTateTwist.ext (mul_smul r s _))
  smul_zero r := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    Multiplicative.toAdd.injective (DivisiblePadicTateTwist.ext (smul_zero r))
  smul_add r f g := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    Multiplicative.toAdd.injective (DivisiblePadicTateTwist.ext (smul_add r _ _))
  add_smul r s f := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    Multiplicative.toAdd.injective (DivisiblePadicTateTwist.ext (add_smul r s _))
  zero_smul f := Additive.toMul.injective <| ContinuousMonoidHom.ext fun _ ↦
    Multiplicative.toAdd.injective (DivisiblePadicTateTwist.ext (zero_smul ℤ_[p] _))

/-- Global conjugates of local cyclotomic kernel elements lie in `(absCyclotomicZpChar p L).ker`
(`\label{def:svt-cst-sha-tower}`). -/
theorem locConj_mem_ker (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L))
    {σ : Field.absoluteGaloisGroup (v.adicCompletion L)}
    (hσ : σ ∈ (absCyclotomicZpChar p (v.adicCompletion L)).ker)
    (τ : Field.absoluteGaloisGroup L) :
    τ⁻¹ * Field.absoluteGaloisGroup.map (algebraMap L (v.adicCompletion L)) σ * τ ∈
      (absCyclotomicZpChar p L).ker := by
  have hmap_mem : Field.absoluteGaloisGroup.map (algebraMap L (v.adicCompletion L)) σ ∈
      (absCyclotomicZpChar p L).ker := by
    rw [MonoidHom.mem_ker]
    change absCyclotomicZpChar p L
      (Field.absoluteGaloisGroup.map (algebraMap L (v.adicCompletion L)) σ) = 1
    rw [absCyclotomicZpChar_apply, localCyclotomicCharacter_map, ← absCyclotomicZpChar_apply]
    exact hσ
  simpa [mul_assoc] using (instKerNormal p L).conj_mem _ hmap_mem τ⁻¹

/-- **Cyclotomic Shafarevich–Tate $\mathbb{Z}_p$-submodule** (`\label{def:svt-cst-sha-tower}`):
continuous $\mathbb{Q}_p / \mathbb{Z}_p$-valued characters of $\ker(\psi_{p, L})$ vanishing on all
global conjugates of local cyclotomic kernels. -/
@[expose]
def cyclotomicShaSub (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [NumberField L] :
    Submodule ℤ_[p]
      (Additive ((absCyclotomicZpChar p L).ker →ₜ*
        Multiplicative (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter p L) 0))) where
  carrier := {f | ∀ (v : HeightOneSpectrum (𝓞 L))
    (σ : Field.absoluteGaloisGroup (v.adicCompletion L))
    (hσ : σ ∈ (absCyclotomicZpChar p (v.adicCompletion L)).ker)
    (τ : Field.absoluteGaloisGroup L),
    (Multiplicative.toAdd (Additive.toMul f ⟨_, locConj_mem_ker p L v hσ τ⟩)).val = 0}
  zero_mem' _ _ _ _ := rfl
  add_mem' {f₁ f₂} hf₁ hf₂ v σ hσ τ := by
    change (Multiplicative.toAdd (Additive.toMul f₁ _)).val +
      (Multiplicative.toAdd (Additive.toMul f₂ _)).val = 0
    rw [hf₁ v σ hσ τ, hf₂ v σ hσ τ, add_zero]
  smul_mem' r f hf v σ hσ τ := by
    change r • (Multiplicative.toAdd (Additive.toMul f _)).val = 0
    rw [hf v σ hσ τ, smul_zero]

/-- Zero-membership in `cyclotomicShaSub p L` (`\label{def:svt-cst-sha-tower}`). -/
@[scoped simp]
theorem zero_mem_cyclotomicShaSub (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [NumberField L] :
    (0 : Additive ((absCyclotomicZpChar p L).ker →ₜ*
      Multiplicative (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter p L) 0))) ∈
      cyclotomicShaSub p L :=
  (cyclotomicShaSub p L).zero_mem

/-- **Discrete cyclotomic Shafarevich–Tate tower $\mathbb{Z}_p$-module**
(`\label{def:svt-cst-sha-tower}`): carrier of `cyclotomicShaSub p L`. -/
@[expose]
def discreteShaTower (p : ℕ) [Fact p.Prime] (L : Type u) [Field L]
    [NumberField L] : Type u :=
  ↥(cyclotomicShaSub p L)

/-- Extensionality for `discreteShaTower` (`\label{def:svt-cst-sha-tower}`). -/
theorem discreteShaTower_ext {p : ℕ} [Fact p.Prime] {L : Type u} [Field L] [NumberField L]
    {x y : discreteShaTower p L} (h : x.val = y.val) : x = y :=
  Subtype.ext h

/-- Additive group structure on `discreteShaTower p L` (`\label{def:svt-cst-sha-tower}`). -/
scoped instance instTowerGroup (p : ℕ) [Fact p.Prime] (L : Type u) [Field L]
    [NumberField L] : AddCommGroup (discreteShaTower p L) :=
  inferInstanceAs (AddCommGroup ↥(cyclotomicShaSub p L))

/-- $\mathbb{Z}_p$-module structure on `discreteShaTower p L`
(`\label{def:svt-cst-sha-tower}`). -/
scoped instance instTowerModule (p : ℕ) [Fact p.Prime] (L : Type u) [Field L]
    [NumberField L] : Module ℤ_[p] (discreteShaTower p L) :=
  inferInstanceAs (Module ℤ_[p] ↥(cyclotomicShaSub p L))

/-- Stability of `discreteShaTower p L` under inverse conjugation by any $g \in G_L$
(`\label{def:svt-cst-sha-tower}`). -/
theorem conj_discreteShaTower_prop (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [NumberField L]
    (g : Field.absoluteGaloisGroup L) (x : discreteShaTower p L)
    (v : HeightOneSpectrum (𝓞 L))
    (σ : Field.absoluteGaloisGroup (v.adicCompletion L))
    (hσ : σ ∈ (absCyclotomicZpChar p (v.adicCompletion L)).ker)
    (τ : Field.absoluteGaloisGroup L) :
    (Multiplicative.toAdd (Additive.toMul
      (Additive.ofMul ((Additive.toMul x.val).comp
        ((absCyclotomicZpChar p L).ker.inverseConjugationHom g)))
      ⟨_, locConj_mem_ker p L v hσ τ⟩)).val = 0 := by
  have hsub : (absCyclotomicZpChar p L).ker.inverseConjugationHom g
      ⟨_, locConj_mem_ker p L v hσ τ⟩ = ⟨_, locConj_mem_ker p L v hσ (τ * g)⟩ := by
    ext
    simp only [Subgroup.inverseConjugationHom_apply]
    group
  change (Multiplicative.toAdd (Additive.toMul x.val
    ((absCyclotomicZpChar p L).ker.inverseConjugationHom g ⟨_, locConj_mem_ker p L v hσ τ⟩))).val =
      0
  rw [hsub]
  exact x.prop v σ hσ (τ * g)

private theorem conjKer_mul (p : ℕ) [Fact p.Prime] (L : Type u) [Field L]
    (g₁ g₂ : Field.absoluteGaloisGroup L)
    (f : Additive ((absCyclotomicZpChar p L).ker →ₜ*
      Multiplicative (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter p L) 0))) :
    Additive.ofMul ((Additive.toMul f).comp
      ((absCyclotomicZpChar p L).ker.inverseConjugationHom (g₁ * g₂))) =
      Additive.ofMul ((Additive.toMul (Additive.ofMul ((Additive.toMul f).comp
        ((absCyclotomicZpChar p L).ker.inverseConjugationHom g₂)))).comp
        ((absCyclotomicZpChar p L).ker.inverseConjugationHom g₁)) :=
  Additive.toMul.injective <| ContinuousMonoidHom.ext fun h ↦ by
    change Additive.toMul f (((absCyclotomicZpChar p L).ker.inverseConjugationHom (g₁ * g₂)) h) =
      Additive.toMul f (((absCyclotomicZpChar p L).ker.inverseConjugationHom g₂)
        (((absCyclotomicZpChar p L).ker.inverseConjugationHom g₁) h))
    congr 1
    ext
    simp only [Subgroup.inverseConjugationHom_apply]
    group

private theorem conjKer_eq_self_of_mem_ker (p : ℕ) [Fact p.Prime] (L : Type u) [Field L]
    {g : Field.absoluteGaloisGroup L} (hg : g ∈ (absCyclotomicZpChar p L).ker)
    (f : Additive ((absCyclotomicZpChar p L).ker →ₜ*
      Multiplicative (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter p L) 0))) :
    Additive.ofMul ((Additive.toMul f).comp
      ((absCyclotomicZpChar p L).ker.inverseConjugationHom g)) = f :=
  Additive.toMul.injective <| ContinuousMonoidHom.ext fun h ↦ by
    let gH : (absCyclotomicZpChar p L).ker := ⟨g, hg⟩
    have hconj : (absCyclotomicZpChar p L).ker.inverseConjugationHom g h = gH⁻¹ * h * gH := by
      ext
      simp [Subgroup.inverseConjugationHom_apply, gH]
    change Additive.toMul f ((absCyclotomicZpChar p L).ker.inverseConjugationHom g h) =
      Additive.toMul f h
    rw [hconj, map_mul, map_mul, map_inv, mul_comm (Additive.toMul f gH)⁻¹, mul_assoc,
      inv_mul_cancel, mul_one]

/-- Topological generator $\gamma_L$-automorphism of `discreteShaTower p L` induced by inverse
conjugation on $\ker(\psi_{p, L})$ (`\label{def:svt-cst-sha-tower}`). -/
@[expose]
def shaGammaEquiv (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [NumberField L] :
    discreteShaTower p L ≃ₗ[ℤ_[p]] discreteShaTower p L where
  toFun x := ⟨Additive.ofMul ((Additive.toMul x.1).comp
    ((absCyclotomicZpChar p L).ker.inverseConjugationHom (cyclotomicGen p L))),
    conj_discreteShaTower_prop p L (cyclotomicGen p L) x⟩
  invFun x := ⟨Additive.ofMul ((Additive.toMul x.1).comp
    ((absCyclotomicZpChar p L).ker.inverseConjugationHom (cyclotomicGen p L)⁻¹)),
    conj_discreteShaTower_prop p L (cyclotomicGen p L)⁻¹ x⟩
  left_inv x := discreteShaTower_ext <| Additive.toMul.injective <|
    ContinuousMonoidHom.ext fun h ↦ by
      change Additive.toMul x.1
        ((absCyclotomicZpChar p L).ker.inverseConjugationHom (cyclotomicGen p L)
          ((absCyclotomicZpChar p L).ker.inverseConjugationHom (cyclotomicGen p L)⁻¹ h)) =
        Additive.toMul x.1 h
      congr 1
      ext
      simp only [Subgroup.inverseConjugationHom_apply, inv_inv]
      group
  right_inv x := discreteShaTower_ext <| Additive.toMul.injective <|
    ContinuousMonoidHom.ext fun h ↦ by
      change Additive.toMul x.1
        ((absCyclotomicZpChar p L).ker.inverseConjugationHom (cyclotomicGen p L)⁻¹
          ((absCyclotomicZpChar p L).ker.inverseConjugationHom (cyclotomicGen p L) h)) =
        Additive.toMul x.1 h
      congr 1
      ext
      simp only [Subgroup.inverseConjugationHom_apply, inv_inv]
      group
  map_add' _ _ := discreteShaTower_ext rfl
  map_smul' _ _ := discreteShaTower_ext rfl

/-- Iterated action of `shaGammaEquiv p L` on `discreteShaTower p L`
(`\label{def:svt-cst-sha-tower}`). -/
theorem shaGammaEquiv_pow_val (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [NumberField L]
    (k : ℕ) (x : discreteShaTower p L) :
    (((shaGammaEquiv p L) ^ k) x).val =
      Additive.ofMul ((Additive.toMul x.val).comp
        ((absCyclotomicZpChar p L).ker.inverseConjugationHom ((cyclotomicGen p L) ^ k))) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact (conjKer_eq_self_of_mem_ker p L (absCyclotomicZpChar p L).ker.one_mem x.val).symm
  | succ k ih =>
    rw [DFunLike.congr_fun (pow_succ' (shaGammaEquiv p L) k) x]
    change Additive.ofMul ((Additive.toMul (((shaGammaEquiv p L) ^ k) x).val).comp
      ((absCyclotomicZpChar p L).ker.inverseConjugationHom (cyclotomicGen p L))) = _
    rw [ih, ← conjKer_mul, ← pow_succ']

/-- `DiscreteIwasawaTowerModule` structure on `discreteShaTower p L`, equipping its Pontryagin
dual with its canonical $\mathbb{Z}_p\llbracket X \rrbracket$-action
(`\label{def:svt-cst-sha-tower}`). -/
scoped instance instDiscreteTower (p : ℕ) [Fact p.Prime] (L : Type u) [Field L]
    [NumberField L] :
    DiscreteIwasawaTowerModule p (discreteShaTower p L) where
  gamma := shaGammaEquiv p L
  exists_pow_p_smul_eq_zero x := by
    let H := (absCyclotomicZpChar p L).ker
    let M₀ := DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter p L) 0
    have _ : CompactSpace (Field.absoluteGaloisGroup L) :=
      inferInstanceAs (CompactSpace Gal(AlgebraicClosure L/L))
    have _ : CompactSpace H :=
      isCompact_iff_compactSpace.mp (instKerClosed p L).isCompact
    let _ : DiscreteTopology (Multiplicative M₀) :=
      (Multiplicative.toAdd (α := M₀)).toHomeomorphOfDiscrete.symm.discreteTopology
    have hfin : (Set.range fun h : H ↦ Additive.toMul x.1 h).Finite :=
      (isCompact_range (Additive.toMul x.1).continuous).finite_of_discrete
    have htorsQ : ∀ q : PadicQuotientZ p, ∃ k : ℕ, ((p : ℤ_[p]) ^ k) • q = 0 := fun q ↦ by
      obtain ⟨q', hq'⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨k, hk⟩ := PadicPrufer.exists_pow_p_smul_eq_zero p (Submodule.Quotient.mk q')
      refine ⟨k, ?_⟩
      rw [← hq', ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_span_singleton]
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_one] at hk
      obtain ⟨r, hr⟩ := hk
      exact ⟨r, by simpa [Algebra.smul_def] using hr⟩
    choose kfn hkfn using fun q : Multiplicative M₀ ↦ htorsQ (Multiplicative.toAdd q).val
    let A := hfin.toFinset.sup kfn
    refine ⟨A, discreteShaTower_ext <| Additive.toMul.injective <|
      ContinuousMonoidHom.ext fun h ↦ Multiplicative.toAdd.injective <|
        DivisiblePadicTateTwist.ext ?_⟩
    change ((p : ℤ_[p]) ^ A) • (Multiplicative.toAdd (Additive.toMul x.1 h)).val = 0
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
      (Finset.le_sup (f := kfn) (hfin.mem_toFinset.mpr ⟨h, rfl⟩))
    rw [show A = kfn (Additive.toMul x.1 h) + d from hd, add_comm, pow_add, mul_smul,
      hkfn (Additive.toMul x.1 h), smul_zero]
  exists_gamma_pow_eq_self x := by
    let G := Field.absoluteGaloisGroup L
    let H := (absCyclotomicZpChar p L).ker
    have _ : CompactSpace G := inferInstanceAs (CompactSpace Gal(AlgebraicClosure L/L))
    have _ : TotallyDisconnectedSpace G :=
      inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure L/L))
    let M₀ := DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter p L) 0
    have htriv0 : ∀ (h : H) (m : M₀), h • m = m := fun _ m ↦ DivisiblePadicTateTwist.ext <| by
      change (((continuousLocalCyclotomicCharacter p L _ ^ (0 : ℤ) : ℤ_[p]ˣ) : ℤ_[p])) • m.val =
        m.val
      rw [zpow_zero, Units.val_one, one_smul]
    let e0 := H1EquivOfSmulEqSelf htriv0
    let _ : DistribMulAction (G ⧸ H) (DiscreteH1 H M₀) := instDistribMulActionQuotH1 H
    have hcontQ : ContinuousSMul (G ⧸ H) (DiscreteH1 H M₀) := instContinuousSMulQuotH1 H
    let κ := cyclotomicQuotEquiv p L
    let _ : DistribMulAction (Multiplicative ℤ_[p]) (DiscreteH1 H M₀) :=
      DistribMulAction.compHom (DiscreteH1 H M₀) κ.symm.toMulEquiv.toMonoidHom
    have _ : ContinuousSMul (Multiplicative ℤ_[p]) (DiscreteH1 H M₀) :=
      { continuous_smul := hcontQ.continuous_smul.comp
          ((κ.symm.continuous.comp continuous_fst).prodMk continuous_snd) }
    let dz : DiscreteH1 H M₀ := (discreteH1Equiv H M₀).symm (e0.symm x.1)
    obtain ⟨b, hb, _⟩ := existsUnique_stabilizer_eq_padicIntClosedLevel p dz
    have hsmul_dz : κ.symm (Multiplicative.ofAdd ((p : ℤ_[p]) ^ b)) • dz = dz := by
      change Multiplicative.ofAdd ((p : ℤ_[p]) ^ b) ∈ MulAction.stabilizer (Multiplicative ℤ_[p]) dz
      rw [hb]
      exact (mem_padicIntClosedLevel_iff p).mpr (by rw [toAdd_ofAdd])
    have hmk_pow : QuotientGroup.mk (s := H) ((cyclotomicGen p L) ^ (p ^ b)) =
        κ.symm (Multiplicative.ofAdd ((p : ℤ_[p]) ^ b)) := by
      rw [QuotientGroup.mk_pow, cyclotomicGen_mk, ← map_pow]
      congr 1
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_one, Nat.cast_pow]
    rw [← hmk_pow] at hsmul_dz
    have hconj_e0 : explicitConj1 H ((cyclotomicGen p L) ^ (p ^ b)) (e0.symm x.1) =
        e0.symm x.1 := by
      have hv := congrArg (discreteH1Equiv H M₀) hsmul_dz
      rwa [discreteH1_quot_smul_mk, AddEquiv.apply_symm_apply] at hv
    refine ⟨b, discreteShaTower_ext ?_⟩
    rw [shaGammaEquiv_pow_val p L (p ^ b) x]
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (e0.symm x.1)
    have h1 := congrArg (fun z ↦ Additive.toMul (e0 z)) hconj_e0
    rw [e0.apply_symm_apply] at h1
    refine Additive.toMul.injective <| ContinuousMonoidHom.ext fun h ↦ ?_
    have h2 := DFunLike.congr_fun h1 h
    rw [← hc, explicitConj1_eq_explicitMap1 H ((cyclotomicGen p L) ^ (p ^ b))
      continuous_of_discreteTopology (H.inverseConjugationHom_smul _), explicitMap1_mk,
      H1EquivOfSmulEqSelf_mk, Z1EquivOfSmulEqSelf_apply, cocyclesMap1_apply] at h2
    have hsm0 : ∀ (g : G) (m : M₀), g • m = m := fun g m ↦ DivisiblePadicTateTwist.ext <| by
      change (((continuousLocalCyclotomicCharacter p L g ^ (0 : ℤ) : ℤ_[p]ˣ) : ℤ_[p])) • m.val =
        m.val
      rw [zpow_zero, Units.val_one, one_smul]
    rw [DistribSMul.toAddMonoidHom_apply, hsm0] at h2
    have h3 : Additive.toMul x.1 (H.inverseConjugationHom ((cyclotomicGen p L) ^ (p ^ b)) h) =
        Multiplicative.ofAdd (c.1 (H.inverseConjugationHom ((cyclotomicGen p L) ^ (p ^ b)) h)) := by
      have hx_c : x.1 = e0 (c : H1 H M₀) := by rw [hc, e0.apply_symm_apply]
      rw [hx_c, H1EquivOfSmulEqSelf_mk, Z1EquivOfSmulEqSelf_apply]
    change Additive.toMul x.1 (H.inverseConjugationHom ((cyclotomicGen p L) ^ (p ^ b)) h) =
      Additive.toMul x.1 h
    exact h3.trans h2

end CyclotomicShaTowerSection

/-! ### 4. Cyclotomic Ground Realizations at $p = 3$ and $p = 5$ -/

section GroundRealizations

/-- Admissibility predicate for an odd-prime cyclotomic Shafarevich–Tate base field of degree at
least $2$ containing $\zeta_p$ (`\label{prop:svt-cst-realizations}`). -/
@[expose]
def IsShaField (p : ℕ) (L : Type u) [Field L] [NumberField L] : Prop :=
  3 ≤ p ∧ 2 ≤ Module.finrank ℚ L ∧ ∃ ζ : L, IsPrimitiveRoot ζ p

/-- Closed ground tower element at $p = 3$ over $\mathbb{Q}(\zeta_3)$
(`\label{prop:svt-cst-realizations}`). -/
@[expose]
def cubicZeroSha : discreteShaTower 3 (CyclotomicField 3 ℚ) := 0

/-- Closed ground tower element at $p = 5$ over $\mathbb{Q}(\zeta_5)$
(`\label{prop:svt-cst-realizations}`). -/
@[expose]
def quinticZeroSha : discreteShaTower 5 (CyclotomicField 5 ℚ) := 0

/-- **Closed positive `IsShaField` realizations at $p = 3$ and $p = 5$**
(`\label{prop:svt-cst-realizations}`). -/
theorem isShaField_three_and_five :
    IsShaField 3 (CyclotomicField 3 ℚ) ∧ IsShaField 5 (CyclotomicField 5 ℚ) := by
  have hdeg3 : Module.finrank ℚ (CyclotomicField 3 ℚ) = 2 :=
    (IsCyclotomicExtension.finrank (CyclotomicField 3 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 3))).trans
      (Nat.totient_prime Nat.prime_three)
  have hdeg5 : Module.finrank ℚ (CyclotomicField 5 ℚ) = 4 :=
    (IsCyclotomicExtension.finrank (CyclotomicField 5 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 5))).trans
      (Nat.totient_prime Nat.prime_five)
  exact ⟨⟨le_rfl, hdeg3.symm ▸ le_rfl,
      IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ),
      IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)⟩,
    ⟨by decide, by omega,
      IsCyclotomicExtension.zeta 5 ℚ (CyclotomicField 5 ℚ),
      IsCyclotomicExtension.zeta_spec 5 ℚ (CyclotomicField 5 ℚ)⟩⟩

/-- **Closed negative `IsShaField` witnesses at $p = 2$ and over $\mathbb{Q}$**
(`\label{prop:svt-cst-realizations}`). -/
theorem not_isShaField_two_and_rat :
    ¬ IsShaField 2 (CyclotomicField 3 ℚ) ∧ ¬ IsShaField 3 ℚ := by
  refine ⟨fun h ↦ absurd h.1 (by decide), fun h ↦ ?_⟩
  have hQ : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  exact absurd (hQ ▸ h.2.1) (by decide)

/-- **Degree-$2$ ground realization of `discreteShaTower` at $p = 3$ on $\mathbb{Q}(\zeta_3)$**
(`\label{prop:svt-cst-realizations}`). -/
theorem cyclotomic_three_sha_tower :
    shaGammaEquiv 3 (CyclotomicField 3 ℚ) cubicZeroSha = cubicZeroSha ∧
      ∃ hζ : ∃ ζ : CyclotomicField 3 ℚ, IsPrimitiveRoot ζ 3,
        cyclotomicBaseUnit 3 (CyclotomicField 3 ℚ) hζ ≠ 1 :=
  let hζ : ∃ ζ : CyclotomicField 3 ℚ, IsPrimitiveRoot ζ 3 :=
    ⟨IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ),
      IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)⟩
  ⟨map_zero _, hζ, cyclotomicBaseUnit_ne_one 3 (by decide) (CyclotomicField 3 ℚ) hζ⟩

/-- **Degree-$4$ ground realization of `discreteShaTower` at $p = 5$ on $\mathbb{Q}(\zeta_5)$**
(`\label{prop:svt-cst-realizations}`). -/
theorem cyclotomic_five_sha_tower :
    quinticZeroSha.val ∈ cyclotomicShaSub 5 (CyclotomicField 5 ℚ) ∧
      shaGammaEquiv 5 (CyclotomicField 5 ℚ) quinticZeroSha = quinticZeroSha :=
  ⟨zero_mem_cyclotomicShaSub 5 (CyclotomicField 5 ℚ), map_zero _⟩

end GroundRealizations

end PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.CyclotomicShaTower
