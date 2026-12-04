/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.LambdaTorsionFiniteness
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.ProcyclicDescent
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.TateTwistTower

import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.QuotSMulTop

/-!
# Projective-Limit Bounds, Twisted Annihilator Criteria, and $\mathbb{Z}_p^2$ Witness Towers

This synthesis companion module provides the algebraic and profinite-cohomological infrastructure
feeding into the flagship chapter `PaperLib.NumberTheory.Iwasawa.TateTwistCohomology`, proved
from standard Lean axioms with zero custom axioms or megatheorems:

1. **Pigeonhole finiteness and cardinality bounds for inverse limits of module towers**:
   `finite_and_natCard_lim_le_of_bdd` proves that if every finite level $F_n$ of a projective
   tower `F : ModuleTower R` is finite of cardinality at most $C$, then $\varprojlim_n F_n$ is
   finite of cardinality at most $C$.
2. **Augmentation-prime annihilator criterion and finite-level coinvariant stabilization**:
   `not_annihilator_twisted_le_span_X_iff_finite` proves that for any finitely generated
   $\mathcal{O}\llbracket X \rrbracket$-module $M$, non-containment
   $\mathrm{Ann}_\Lambda(M\langle u^k \rangle) \not\subseteq (X)$ is equivalent to finiteness of
   the twisted coinvariants $M / (u^k(1 + X) - 1) M$; `modPowTwistedCoinvariants_stabilizes`
   proves stabilization of $(M / \theta M) / p^n$ for $n \ge n_0$; and
   `natCard_twisted_torsion_eq_quotient_of_finite` proves equal invariant/coinvariant cardinalities
   on finite layers alongside `twisted_eulerChar_of_not_annihilator_le_span_X`.
3. **Abelian $\mathbb{Z}_p \times \mathbb{Z}_p$ profinite Tate-twist witness tower**:
   `PadicAbelianTower p` with base subgroup `padicAbelianBaseSubgroup p`, $\mathbb{Z}_p$-quotient
   `padicAbelianQuotEquiv p`, and weight-$2$ twist of `padicAbelianChar p`, computing
   $H^1(N, (\mathbb{Z}/p^n\mathbb{Z})(\chi^2))_\gamma \simeq_+ \mathbb{Z}/p\mathbb{Z}$ for
   $p \ge 3$, $n \ge 1$ while $H^2(N, M_n)^\gamma = 0$.

## Main declarations

* `Iwasawa.CohomologySynthesis.finite_and_natCard_lim_le_of_bdd`
* `Iwasawa.CohomologySynthesis.not_annihilator_twisted_le_span_X_iff_finite`
* `Iwasawa.CohomologySynthesis.twisted_eulerChar_of_not_annihilator_le_span_X`
* `Iwasawa.CohomologySynthesis.ModPowTwistedCoinvariants`,
  `Iwasawa.CohomologySynthesis.modPowTwistedCoinvariants_stabilizes`,
  `Iwasawa.CohomologySynthesis.natCard_twisted_torsion_eq_quotient_of_finite`
* `Iwasawa.CohomologySynthesis.PadicAbelianTower`,
  `Iwasawa.CohomologySynthesis.padicAbelianBaseSubgroup`,
  `Iwasawa.CohomologySynthesis.padicAbelianQuotEquiv`,
  `Iwasawa.CohomologySynthesis.padicAbelianChar`,
  `Iwasawa.CohomologySynthesis.padicAbelianCoinvariantsEquivZMod`,
  `Iwasawa.CohomologySynthesis.padicAbelian_subsingleton_H2_and_finite_H1`,
  `Iwasawa.CohomologySynthesis.cyclicZModEquivOfCardPrime`
-/

public section

open PaperLib.NumberTheory.Iwasawa

open CategoryTheory Opposite Function Submodule IsLocalRing PowerSeries
open TauCeti TauCeti.ContCohomology
open PaperLib.Iwasawa.ProcyclicBase PaperLib.Iwasawa.ProcyclicDescent
open PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.Iwasawa.TateTwistTower
open PaperLib.Iwasawa.CoatesLichtenbaumTorsion PaperLib.Iwasawa.LambdaTorsionFiniteness
open scoped Pointwise Polynomial PowerSeries

namespace PaperLib.Iwasawa.CohomologySynthesis

attribute [local instance]
  ModPowTateTwist.instAddCommGroup ModPowTateTwist.instTopologicalSpace
  ModPowTateTwist.instDiscreteTopology ModPowTateTwist.instIsTopologicalAddGroup
  ModPowTateTwist.instFinite ModPowTateTwist.instSubsingletonZero
  ModPowTateTwist.instSMulPadicInt ModPowTateTwist.instModulePadicInt
  ModPowTateTwist.instContinuousSMulPadicInt ModPowTateTwist.instSMulG
  ModPowTateTwist.instDistribMulActionG ModPowTateTwist.instSMulCommClassGPadicInt
  ModPowTateTwist.instContinuousSMulG
  ProcyclicDescent.instDistribMulActionQuotH1 ProcyclicDescent.instDistribMulActionQuotH2
  ProcyclicDescent.instContinuousSMulQuotH1 ProcyclicDescent.instContinuousSMulQuotH2
  instInhabitedTwistedModule instSubsingletonTwistedModule instNontrivialTwistedModule
  instAddCommMonoidTwistedModule instAddCommGroupTwistedModule instModuleBaseTwistedModule
  instSMulPowerSeriesTwistedModule instModulePowerSeriesTwistedModule
  instIsScalarTowerTwistedModule instModuleFiniteTwistedModule
  instRingHomInvPairTwist instRingHomInvPairTwistInv

/-! ### 1. Pigeonhole Finiteness and Cardinality Bound for Projective Limits -/

private theorem transitionOfLE_limπ {R : Type*} [Ring R] (F : ModuleTower R) {k N : ℕ}
    (h : k ≤ N) (x : F.lim) :
    F.transitionOfLE h (F.limπ N x) = F.limπ k x := by
  induction N, h using Nat.le_induction with
  | base => rw [F.transitionOfLE_refl, LinearMap.id_apply]
  | succ m hkm ih =>
    have hstep : F.transition m (F.limπ (m + 1) x) = F.limπ m x :=
      LinearMap.congr_fun (F.transition_comp_limπ m) x
    have hcomp : F.transitionOfLE (hkm.trans (Nat.le_succ m)) (F.limπ (m + 1) x) =
        F.transitionOfLE hkm (F.transition m (F.limπ (m + 1) x)) := by
      rw [← F.transitionOfLE_succ m, F.transitionOfLE_transitionOfLE]
    rw [hcomp, hstep, ih]

/-- **Pigeonhole finiteness and cardinality bound for projective limits of modules**
(`\label{prop:finite_and_nat_card_lim_le_of_bdd}`): if every level of `F : ModuleTower R` is finite
of cardinality at most `C`, then `F.lim` is finite of cardinality at most `C`. -/
theorem finite_and_natCard_lim_le_of_bdd {R : Type*} [Ring R] (F : ModuleTower R) (C : ℕ)
    (hfin : ∀ n : ℕ, Finite (F.obj (op n)))
    (hbdd : ∀ n : ℕ, Nat.card (F.obj (op n)) ≤ C) :
    Finite F.lim ∧ Nat.card F.lim ≤ C := by
  classical
  have hsep : ∀ q : F.lim × F.lim, ∃ k : ℕ, q.1 ≠ q.2 → F.limπ k q.1 ≠ F.limπ k q.2 := fun q ↦ by
    by_cases h : q.1 ≠ q.2
    · obtain ⟨k, hk⟩ := not_forall.mp (mt (fun hall ↦ F.lim_ext hall) h)
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨0, fun hc ↦ absurd hc h⟩
  choose sepIdx hsepIdx using hsep
  have hfinset : ∀ s : Finset F.lim, s.card ≤ C := fun s ↦ by
    let N : ℕ := (s ×ˢ s).sup sepIdx
    have hinj : Set.InjOn (F.limπ N) (s : Set F.lim) := by
      intro x hx y hy hEq
      by_contra hne
      have hk_le : sepIdx (x, y) ≤ N :=
        Finset.le_sup (f := sepIdx) (Finset.mem_product.mpr ⟨hx, hy⟩)
      have hk_ne : F.limπ (sepIdx (x, y)) x ≠ F.limπ (sepIdx (x, y)) y := hsepIdx (x, y) hne
      have hk_eq : F.limπ (sepIdx (x, y)) x = F.limπ (sepIdx (x, y)) y := by
        rw [← transitionOfLE_limπ F hk_le x, ← transitionOfLE_limπ F hk_le y, hEq]
      exact hk_ne hk_eq
    have _ : Fintype (F.obj (op N)) := @Fintype.ofFinite _ (hfin N)
    calc s.card
        = (s.image (F.limπ N)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (F.obj (op N)) := Finset.card_le_univ _
      _ = Nat.card (F.obj (op N)) := (Nat.card_eq_fintype_card).symm
      _ ≤ C := hbdd N
  have hFinLim : Finite F.lim := by
    rw [← not_infinite_iff_finite]
    intro hInf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq F.lim (C + 1)
    have hle := hfinset s
    omega
  have _ : Fintype F.lim := Fintype.ofFinite F.lim
  refine ⟨hFinLim, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact hfinset Finset.univ

/-! ### 2. Augmentation-Prime Annihilator Equivalence & Stabilization -/

section AnnihilatorAndStabilization

variable {O : Type*} [CommRing O] [IsDomain O] [CharZero O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]

omit [CharZero O] [IsAdicComplete (maximalIdeal O) O] in
private theorem finite_quotient_span_of_ne_zero {a : O} (ha : a ≠ 0) :
    Finite (O ⧸ Ideal.span {a}) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have hspan : Ideal.span {(u : O) * ϖ ^ k} = maximalIdeal O ^ k := by
    rw [Ideal.span_singleton_mul_left_unit u.isUnit, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hcard : Nat.card (O ⧸ maximalIdeal O ^ k) ≠ 0 := by
    rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]
    exact pow_ne_zero k Nat.card_pos.ne'
  have _ : Finite (O ⧸ maximalIdeal O ^ k) := Nat.finite_of_card_ne_zero hcard
  exact Finite.of_equiv (O ⧸ maximalIdeal O ^ k) (Submodule.quotEquivOfEq _ _ hspan.symm).toEquiv

omit [IsAdicComplete (maximalIdeal O) O] in
private theorem not_annihilator_le_span_X_iff_finite_quotSMulTop_X {N : Type*} [AddCommGroup N]
    [Module O N] [Module O⟦X⟧ N] [IsScalarTower O O⟦X⟧ N] [Module.Finite O⟦X⟧ N] :
    ¬ (Module.annihilator O⟦X⟧ N ≤ Ideal.span {(X : O⟦X⟧)}) ↔
      Finite (QuotSMulTop (X : O⟦X⟧) N) := by
  classical
  have hker : RingHom.ker (constantCoeff (R := O)) = Ideal.span {(X : O⟦X⟧)} := by
    ext f
    exact X_dvd_iff.symm.trans Ideal.mem_span_singleton.symm
  refine ⟨fun hnot ↦ ?_, fun hfin hle ↦ ?_⟩
  · obtain ⟨g, hg_ann, hg_not⟩ := Set.not_subset.mp hnot
    have ha_ne : g.constantCoeff ≠ 0 := fun h0 ↦
      hg_not (hker ▸ RingHom.mem_ker.mpr h0)
    obtain ⟨h, hh⟩ : X ∣ g - PowerSeries.C g.constantCoeff := by
      rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker, map_sub, constantCoeff_C, sub_self]
    have hkill : ∀ q : QuotSMulTop (X : O⟦X⟧) N, g.constantCoeff • q = 0 := fun q ↦ by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      have hgy : g • y = 0 := Module.mem_annihilator.mp hg_ann y
      have hsub : (g - PowerSeries.C g.constantCoeff) • y = (X : O⟦X⟧) • (h • y) := by
        rw [hh, mul_smul]
      rw [sub_smul, hgy, zero_sub, ← PowerSeries.algebraMap_eq, algebraMap_smul,
        neg_eq_iff_eq_neg] at hsub
      rw [hsub]
      exact ((X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ N)).neg_mem ⟨h • y, Submodule.mem_top, rfl⟩
    have hfin_quot : Module.Finite (O⟦X⟧ ⧸ Ideal.span {(X : O⟦X⟧)}) (QuotSMulTop (X : O⟦X⟧) N) :=
      Module.Finite.of_restrictScalars_finite O⟦X⟧ _ _
    have _ : Module.Finite O (QuotSMulTop (X : O⟦X⟧) N) := by
      obtain ⟨s, hs⟩ := hfin_quot
      refine ⟨s, eq_top_iff.mpr fun q _ ↦ ?_⟩
      have hq : q ∈ Submodule.span (O⟦X⟧ ⧸ Ideal.span {(X : O⟦X⟧)}) (s : Set _) :=
        hs ▸ Submodule.mem_top
      refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
        (fun _ _ _ _ ↦ Submodule.add_mem _) (fun r y _ hy ↦ ?_) hq
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
      obtain ⟨w, hw⟩ : X ∣ f - PowerSeries.C f.constantCoeff := by
        rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker, map_sub, constantCoeff_C, sub_self]
      have hmk : Ideal.Quotient.mk (Ideal.span {(X : O⟦X⟧)}) f =
          Ideal.Quotient.mk (Ideal.span {(X : O⟦X⟧)}) (PowerSeries.C f.constantCoeff) := by
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact ⟨w, hw⟩
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have hsmul : Ideal.Quotient.mk (Ideal.span {(X : O⟦X⟧)}) f •
          (Submodule.Quotient.mk m : QuotSMulTop (X : O⟦X⟧) N) =
          f.constantCoeff • (Submodule.Quotient.mk m : QuotSMulTop (X : O⟦X⟧) N) := by
        rw [hmk, QuotSMulTop.mk_smul_mk, ← PowerSeries.algebraMap_eq, algebraMap_smul,
          Submodule.Quotient.mk_smul]
      exact hsmul ▸ Submodule.smul_mem _ _ hy
    obtain ⟨m, φ, hφ_surj⟩ := Module.Finite.exists_fin' O (QuotSMulTop (X : O⟦X⟧) N)
    let Q_a := O ⧸ Ideal.span {g.constantCoeff}
    have _ : Finite Q_a := finite_quotient_span_of_ne_zero ha_ne
    let liftCoord (i : Fin m) : Q_a →+ QuotSMulTop (X : O⟦X⟧) N :=
      QuotientAddGroup.lift (Ideal.span {g.constantCoeff}).toAddSubgroup
        (LinearMap.toSpanSingleton O _ (φ (Pi.single i 1))).toAddMonoidHom
        fun r hr ↦ by
          obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hr
          change (g.constantCoeff * d) • φ (Pi.single i 1) = 0
          rw [mul_comm, mul_smul, hkill, smul_zero]
    let ψ : (Fin m → Q_a) →+ QuotSMulTop (X : O⟦X⟧) N :=
      { toFun := fun v ↦ ∑ i : Fin m, liftCoord i (v i)
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib] }
    have hψ_surj : Surjective ψ := fun q ↦ by
      obtain ⟨w, rfl⟩ := hφ_surj q
      refine ⟨fun i ↦ QuotientAddGroup.mk (w i), ?_⟩
      have hsum : ψ (fun i ↦ QuotientAddGroup.mk (w i)) =
          ∑ i : Fin m, w i • φ (Pi.single i 1) := rfl
      have hsingle (i : Fin m) : w i • (Pi.single i 1 : Fin m → O) = Pi.single i (w i) := by
        ext j
        simp [Pi.single_apply]
      rw [hsum]
      exact (Finset.sum_congr rfl fun i _ ↦ (map_smul φ (w i) (Pi.single i 1)).symm.trans
        (congrArg φ (hsingle i))).trans
        ((map_sum φ _ _).symm.trans (congrArg φ (Finset.univ_sum_single w)))
    exact Finite.of_surjective ψ hψ_surj
  · let P : Ideal O⟦X⟧ := Ideal.span {(X : O⟦X⟧)}
    have hP_eq : P = RingHom.ker (constantCoeff (R := O)) := hker.symm
    have hP_prime : P.IsPrime := by
      rw [hP_eq]
      exact RingHom.ker_isPrime _
    let S := P.primeCompl
    let c : O := (Nat.card (QuotSMulTop (X : O⟦X⟧) N) : O)
    have hc0 : c ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hcS : (PowerSeries.C c : O⟦X⟧) ∈ S := by
      change PowerSeries.C c ∉ P
      rw [hP_eq, RingHom.mem_ker, constantCoeff_C]
      exact hc0
    let Rₚ := Localization.AtPrime P
    have hcm : ∀ m : N, c • m ∈ (X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ N) := fun m ↦ by
      have h0 : Nat.card (QuotSMulTop (X : O⟦X⟧) N) •
          (Submodule.Quotient.mk m : QuotSMulTop (X : O⟦X⟧) N) = 0 := card_nsmul_eq_zero'
      have h0' : c • (Submodule.Quotient.mk m : QuotSMulTop (X : O⟦X⟧) N) = 0 := by
        simpa only [c, Nat.cast_smul_eq_nsmul] using h0
      rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0'
    have htop : (⊤ : Submodule Rₚ (LocalizedModule S N)) = ⊥ := by
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal Rₚ) _ Module.Finite.fg_top
      · intro z _
        induction z using LocalizedModule.induction_on with
        | h m s =>
          obtain ⟨y, _, hy⟩ := hcm m
          have hcy : (⟨PowerSeries.C c, hcS⟩ : S) • m = (X : O⟦X⟧) • y := by
            change PowerSeries.C c • m = (X : O⟦X⟧) • y
            rw [← PowerSeries.algebraMap_eq, algebraMap_smul]
            exact hy.symm
          have hmk : LocalizedModule.mk m s =
              algebraMap O⟦X⟧ Rₚ (X : O⟦X⟧) •
                LocalizedModule.mk y (⟨PowerSeries.C c, hcS⟩ * s) := by
            rw [algebraMap_smul, LocalizedModule.smul'_mk, ← hcy,
              LocalizedModule.mk_cancel_common_left]
          rw [hmk]
          refine Submodule.smul_mem_smul ?_ trivial
          rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P Rₚ]
          exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
      · rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    have hSub : Subsingleton (LocalizedModule S N) :=
      subsingleton_of_forall_eq 0 fun z ↦ (Submodule.mem_bot Rₚ).mp (htop ▸ Submodule.mem_top)
    obtain ⟨s, hs⟩ := ‹Module.Finite O⟦X⟧ N›
    have hall : ∀ y : N, ∃ u : S, (u : O⟦X⟧) • y = 0 := fun y ↦
      (IsLocalizedModule.eq_zero_iff S (LocalizedModule.mkLinearMap S N)).mp (hSub.elim _ 0)
    choose u hu using hall
    let U : S := ∏ y ∈ s, u y
    have hU_ann : (U : O⟦X⟧) ∈ Module.annihilator O⟦X⟧ N := by
      rw [Module.mem_annihilator]
      intro z
      have hz : z ∈ Submodule.span O⟦X⟧ (s : Set N) := hs ▸ Submodule.mem_top
      refine Submodule.span_induction (fun y hy ↦ ?_) (smul_zero _)
        (fun _ _ _ _ ha hb ↦ by rw [smul_add, ha, hb, add_zero])
        (fun f _ _ ha ↦ by rw [smul_comm, ha, smul_zero]) hz
      have hU_coe : (U : O⟦X⟧) = ∏ x ∈ s, (u x : O⟦X⟧) := map_prod S.subtype u s
      rw [hU_coe, ← Finset.prod_erase_mul _ _ hy, mul_smul, hu y, smul_zero]
    exact U.2 (hle hU_ann)

/-- **Twisted annihilator non-exceptionality equivalence**
(`\label{thm:not_annihilator_twisted_le_span_x_iff_finite}`): for any finitely generated
$\mathcal{O}\llbracket X \rrbracket$-module $M$, $\mathrm{Ann}_\Lambda(M\langle u^k \rangle)
\not\subseteq (X)$ holds if and only if $M / (u^k(1 + X) - 1) M$ is finite. -/
theorem not_annihilator_twisted_le_span_X_iff_finite (u : principalUnits O) (k : ℤ)
    {M : Type*} [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] :
    ¬ (Module.annihilator O⟦X⟧ (TwistedModule O (u ^ k) M) ≤ Ideal.span {(X : O⟦X⟧)}) ↔
      Finite (QuotSMulTop (twistSeries (((u ^ k : principalUnits O) : Oˣ) : O)) M) :=
  not_annihilator_le_span_X_iff_finite_quotSMulTop_X.trans
    (twistedQuotSMulTopXEquiv (u ^ k) (M := M)).toEquiv.finite_iff

/-- **Exact Coates–Lichtenbaum Euler-characteristic formula from annihilator non-exceptionality**
(`\label{thm:not_annihilator_twisted_le_span_x_iff_finite}`). -/
theorem twisted_eulerChar_of_not_annihilator_le_span_X (u : principalUnits O) (k : ℤ)
    {M : Type*} [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] {F : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {F})
    (hnon : ¬ (Module.annihilator O⟦X⟧ (TwistedModule O (u ^ k) M) ≤ Ideal.span {(X : O⟦X⟧)})) :
    let θ := twistSeries (((u ^ k : principalUnits O) : Oˣ) : O)
    evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) F ≠ 0 ∧
      Nat.card (QuotSMulTop θ M) =
        Nat.card (Submodule.torsionBy O⟦X⟧ M θ) *
          Nat.card (ResidueField O) ^
            (IsDiscreteValuationRing.addVal O
              (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) F)).toNat := by
  intro θ
  have hFin : Finite (QuotSMulTop θ M) :=
    (not_annihilator_twisted_le_span_X_iff_finite u k).mp hnon
  have hM : Module.IsTorsion O⟦X⟧ M := isTorsion_of_finite_quotSMulTop_twist (u ^ k) hFin
  have hne : evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-k))) F ≠ 0 :=
    ((tfae_coates_lichtenbaum_finiteness u k hM hchar).out 6 1).mp hFin
  exact ⟨hne, twisted_eulerChar_natCard u k hM hchar hne⟩

end AnnihilatorAndStabilization

/-- Finite-level mod-$p^n$ quotient $(M / \theta_{u^k} M) / p^n$ of the twisted coinvariants of a
$\mathbb{Z}_p\llbracket X \rrbracket$-module
(`\label{thm:not_annihilator_twisted_le_span_x_iff_finite}`). -/
abbrev ModPowTwistedCoinvariants {p : ℕ} [Fact p.Prime] (u : principalUnits ℤ_[p]) (k : ℤ)
    (M : Type*) [AddCommGroup M] [Module ℤ_[p] M] [Module ℤ_[p]⟦X⟧ M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] (n : ℕ) : Type _ :=
  QuotSMulTop ((p : ℤ_[p]) ^ n)
    (QuotSMulTop (twistSeries (((u ^ k : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])) M)

/-- **Stabilization of finite-level twisted coinvariant quotients**
(`\label{thm:not_annihilator_twisted_le_span_x_iff_finite}`). -/
theorem modPowTwistedCoinvariants_stabilizes {p : ℕ} [hp : Fact p.Prime]
    (u : principalUnits ℤ_[p]) (k : ℤ) {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    [Module ℤ_[p]⟦X⟧ M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hnon : ¬ (Module.annihilator ℤ_[p]⟦X⟧ (TwistedModule ℤ_[p] (u ^ k) M) ≤
      Ideal.span {(X : ℤ_[p]⟦X⟧)})) :
    let θ := twistSeries (((u ^ k : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])
    Finite (QuotSMulTop θ M) ∧
      (∀ n : ℕ, Nat.card (ModPowTwistedCoinvariants u k M n) ≤ Nat.card (QuotSMulTop θ M)) ∧
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        Nonempty (QuotSMulTop θ M ≃ₗ[ℤ_[p]] ModPowTwistedCoinvariants u k M n) ∧
          Nat.card (ModPowTwistedCoinvariants u k M n) = Nat.card (QuotSMulTop θ M) := by
  intro θ
  have hFin : Finite (QuotSMulTop θ M) :=
    (not_annihilator_twisted_le_span_X_iff_finite u k).mp hnon
  have _ : Fintype (QuotSMulTop θ M) := @Fintype.ofFinite _ hFin
  have hle : ∀ n : ℕ, Nat.card (ModPowTwistedCoinvariants u k M n) ≤ Nat.card (QuotSMulTop θ M) :=
    fun n ↦ Nat.card_le_card_of_surjective _ (Submodule.mkQ_surjective _)
  let m : ℕ := Nat.card (QuotSMulTop θ M)
  have hm_pos : 0 < m := Nat.card_pos
  let n₀ : ℕ := m.factorization p
  have hcop : p.Coprime (m / p ^ n₀) :=
    hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp.out hm_pos.ne')
  have hdvd : p ^ n₀ * (m / p ^ n₀) = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hkill₀ : ∀ q : QuotSMulTop θ M, ((p : ℤ_[p]) ^ n₀) • q = 0 := fun q ↦ by
    have hm_kill : (m : ℤ_[p]) • q = 0 := by
      rw [Nat.cast_smul_eq_nsmul]
      exact card_nsmul_eq_zero'
    have hu_unit : IsUnit ((m / p ^ n₀ : ℕ) : ℤ_[p]) := PadicInt.isUnit_natCast_of_coprime hcop
    have hmul : ((m / p ^ n₀ : ℕ) : ℤ_[p]) • (((p : ℤ_[p]) ^ n₀) • q) = 0 := by
      rw [← mul_smul, mul_comm, ← Nat.cast_pow, ← Nat.cast_mul, hdvd]
      exact hm_kill
    have hcancel := congrArg ((((hu_unit.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) • ·) hmul
    rwa [← mul_smul, IsUnit.val_inv_mul, one_smul, smul_zero] at hcancel
  refine ⟨hFin, hle, n₀, fun n hn ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hbot : ((p : ℤ_[p]) ^ (n₀ + d)) • (⊤ : Submodule ℤ_[p] (QuotSMulTop θ M)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨q, -, rfl⟩
    change ((p : ℤ_[p]) ^ (n₀ + d)) • q = 0
    rw [add_comm, pow_add, mul_smul, hkill₀ q, smul_zero]
  let e : QuotSMulTop θ M ≃ₗ[ℤ_[p]] ModPowTwistedCoinvariants u k M (n₀ + d) :=
    (Submodule.quotEquivOfEqBot _ hbot).symm
  exact ⟨⟨e⟩, Nat.card_congr e.symm.toEquiv⟩

/-- Equal twisted invariant and coinvariant cardinalities on any finite
$\mathcal{O}\llbracket X \rrbracket$-module $A$
(`\label{thm:not_annihilator_twisted_le_span_x_iff_finite}`). -/
theorem natCard_twisted_torsion_eq_quotient_of_finite {O : Type*} [CommRing O] [IsLocalRing O]
    (u : principalUnits O) (k : ℤ) (A : Type*) [AddCommGroup A] [Module O⟦X⟧ A] [Finite A] :
    let θ := twistSeries (((u ^ k : principalUnits O) : Oˣ) : O)
    Nat.card (Submodule.torsionBy O⟦X⟧ A θ) = Nat.card (QuotSMulTop θ A) := by
  intro θ
  let g_tw : O⟦X⟧ := PowerSeries.C (((u ^ k : principalUnits O) : Oˣ) : O) * ((1 : O⟦X⟧) + X)
  let γA : A →ₗ[O⟦X⟧] A := DistribSMul.toLinearMap O⟦X⟧ A g_tw
  have haug : augMap γA = DistribSMul.toLinearMap O⟦X⟧ A θ := by
    ext a
    change g_tw • a - a = θ • a
    have hθ : θ = g_tw - 1 := twistSeries_def _
    rw [hθ, sub_smul, one_smul]
  have hker : invariants γA = Submodule.torsionBy O⟦X⟧ A θ := by
    ext a
    rw [mem_invariants_iff, Submodule.mem_torsionBy_iff]
    change g_tw • a = a ↔ θ • a = 0
    have hθ : θ = g_tw - 1 := twistSeries_def _
    rw [hθ, sub_smul, one_smul, sub_eq_zero]
  have hran : LinearMap.range (augMap γA) = θ • (⊤ : Submodule O⟦X⟧ A) := by
    rw [haug]
    ext b
    simp only [LinearMap.mem_range, DistribSMul.toLinearMap_apply,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  have h1 : Nat.card (invariants γA) = Nat.card (Submodule.torsionBy O⟦X⟧ A θ) := by rw [hker]
  have h2 : Nat.card (coinvariants γA) = Nat.card (QuotSMulTop θ A) :=
    Nat.card_congr (Submodule.quotEquivOfEq _ _ hran).toEquiv
  rw [← h1, ← h2]
  exact natCard_invariants_eq_natCard_coinvariants γA

/-! ### 3. Abelian $\mathbb{Z}_p \times \mathbb{Z}_p$ Profinite Tate-Twist Witness Tower -/

/-- Abelian profinite tower group $G = \mathbb{Z}_p \times \mathbb{Z}_p$ realized multiplicatively
(`\label{prop:padic_abelian_coinvariants_equiv_zmod}`). -/
abbrev PadicAbelianTower (p : ℕ) [Fact p.Prime] : Type :=
  Multiplicative ℤ_[p] × Multiplicative ℤ_[p]

/-- Closed normal base subgroup $N = \mathbb{Z}_p \times \{1\} \trianglelefteq G$
(`\label{prop:padic_abelian_coinvariants_equiv_zmod}`). -/
@[expose] noncomputable def padicAbelianBaseSubgroup (p : ℕ) [Fact p.Prime] :
    Subgroup (PadicAbelianTower p) :=
  (MonoidHom.snd (Multiplicative ℤ_[p]) (Multiplicative ℤ_[p])).ker

/-- Closedness of `padicAbelianBaseSubgroup p` in `PadicAbelianTower p`
(`\label{prop:padic_abelian_coinvariants_equiv_zmod}`). -/
theorem isClosed_padicAbelianBaseSubgroup (p : ℕ) [Fact p.Prime] :
    IsClosed (padicAbelianBaseSubgroup p : Set (PadicAbelianTower p)) :=
  isClosed_singleton.preimage continuous_snd

attribute [local instance] isClosed_padicAbelianBaseSubgroup

/-- Topological group isomorphism $G / N \simeq_{\mathrm{top}} \mathbb{Z}_p$ via the second factor
(`\label{prop:padic_abelian_coinvariants_equiv_zmod}`). -/
@[expose] noncomputable def padicAbelianQuotEquiv (p : ℕ) [Fact p.Prime] :
    (PadicAbelianTower p ⧸ padicAbelianBaseSubgroup p) ≃ₜ* Multiplicative ℤ_[p] where
  toFun := QuotientGroup.lift (padicAbelianBaseSubgroup p)
    (MonoidHom.snd (Multiplicative ℤ_[p]) (Multiplicative ℤ_[p])) fun _ hx ↦ hx
  invFun z := QuotientGroup.mk (1, z)
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      apply QuotientGroup.eq.mpr
      change ((1, g.2)⁻¹ * g).2 = 1
      simp
  right_inv _ := rfl
  map_mul' := map_mul _
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk (padicAbelianBaseSubgroup p)).continuous_iff.mpr continuous_snd
  continuous_invFun :=
    QuotientGroup.continuous_mk.comp (continuous_const.prodMk continuous_id)

/-- Topological group isomorphism $N \simeq_{\mathrm{top}} \mathbb{Z}_p$ via the first factor
(`\label{prop:padic_abelian_coinvariants_equiv_zmod}`). -/
@[expose] noncomputable def padicAbelianBaseEquiv (p : ℕ) [Fact p.Prime] :
    padicAbelianBaseSubgroup p ≃ₜ* Multiplicative ℤ_[p] where
  toFun x := x.1.1
  invFun a := ⟨(a, 1), rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl x.2.symm)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_id.prodMk continuous_const) _

/-- Continuous $p$-adic character $\chi : \mathbb{Z}_p \times \mathbb{Z}_p \to_{\mathrm{t}*}
\mathbb{Z}_p^\times$ mapping $(a, b) \mapsto (1 + p)^b$
(`\label{prop:padic_abelian_coinvariants_equiv_zmod}`). -/
@[expose] noncomputable def padicAbelianChar (p : ℕ) [Fact p.Prime] :
    PadicAbelianTower p →ₜ* ℤ_[p]ˣ :=
  (oneAddPChar p).comp ⟨MonoidHom.snd _ _, continuous_snd⟩

@[simp]
theorem padicAbelianChar_apply (p : ℕ) [Fact p.Prime] (g : PadicAbelianTower p) :
    padicAbelianChar p g = oneAddPChar p g.2 :=
  rfl

/-- Triviality of the `padicAbelianBaseSubgroup p` action on
`ModPowTateTwist (padicAbelianChar p) 2 n`
(`\label{prop:padic_abelian_coinvariants_equiv_zmod}`). -/
theorem padicAbelianBase_smul_trivial (p : ℕ) [Fact p.Prime] {n : ℕ}
    (h : padicAbelianBaseSubgroup p) (x : ModPowTateTwist (padicAbelianChar p) 2 n) :
    h • x = x := by
  have h2 : (h : PadicAbelianTower p).2 = 1 := h.2
  apply ModPowTateTwist.ext
  change ((h : PadicAbelianTower p) • x).val = x.val
  rw [ModPowTateTwist.val_smul, charScalar_apply]
  have hchar1 : charPow (padicAbelianChar p) 2 (h : PadicAbelianTower p) = 1 := by
    rw [charPow_apply, padicAbelianChar_apply, h2, map_one, one_zpow]
  rw [hchar1, Units.val_one, map_one, one_mul]

/-- Explicit evaluation equivalence $H^1_{\mathrm{cont}}(N, (\mathbb{Z}/p^n\mathbb{Z})(\chi^2))
\simeq_+ \mathbb{Z}/p^n\mathbb{Z}$ (`\label{prop:padic_abelian_coinvariants_equiv_zmod}`). -/
@[expose] noncomputable def padicAbelianDiscreteH1EquivZMod (p : ℕ) [Fact p.Prime] (n : ℕ) :
    DiscreteH1 (padicAbelianBaseSubgroup p) (ModPowTateTwist (padicAbelianChar p) 2 n) ≃+
      ZMod (p ^ n) := by
  let N := padicAbelianBaseSubgroup p
  let M := ModPowTateTwist (padicAbelianChar p) 2 n
  obtain ⟨hN_proP, hgen, htf⟩ := proP_topGen_of_equiv_padicInt (padicAbelianBaseEquiv p)
  let h₀ : N := (padicAbelianBaseEquiv p).symm (Multiplicative.ofAdd 1)
  have hMp : IsAddPGroup p M := fun x ↦ ⟨n, ModPowTateTwist.pow_nsmul_eq_zero _ 2 n x⟩
  let e1 : DiscreteH1 N M ≃+ coinvariants (intSmulEnd h₀ M) :=
    (discreteH1Equiv N M).trans (H1ProPProcyclicAddEquiv hN_proP hgen htf M hMp)
  have hbot : LinearMap.range (augMap (intSmulEnd h₀ M)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨m, rfl⟩
    rw [augMap_apply, smulEnd_apply, padicAbelianBase_smul_trivial p h₀ m, sub_self]
  let e2 : coinvariants (intSmulEnd h₀ M) ≃+ M :=
    (Submodule.quotEquivOfEqBot _ hbot).toAddEquiv
  exact (e1.trans e2).trans (ModPowTateTwist.toZModAddEquiv (padicAbelianChar p) 2 n)

/-- Cocycle evaluation formula for `padicAbelianDiscreteH1EquivZMod`
(`\label{prop:padic_abelian_coinvariants_equiv_zmod}`). -/
theorem padicAbelianDiscreteH1EquivZMod_apply_of_mk (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : DiscreteH1 (padicAbelianBaseSubgroup p) (ModPowTateTwist (padicAbelianChar p) 2 n))
    (c : Z1 (padicAbelianBaseSubgroup p) (ModPowTateTwist (padicAbelianChar p) 2 n))
    (hc : discreteH1Equiv (padicAbelianBaseSubgroup p)
      (ModPowTateTwist (padicAbelianChar p) 2 n) x = (c : H1 _ _)) :
    padicAbelianDiscreteH1EquivZMod p n x =
      ((c : padicAbelianBaseSubgroup p → ModPowTateTwist (padicAbelianChar p) 2 n)
        ((padicAbelianBaseEquiv p).symm (Multiplicative.ofAdd 1))).val := by
  unfold padicAbelianDiscreteH1EquivZMod
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.trans_apply, hc]
  change ModPowTateTwist.toZModAddEquiv (padicAbelianChar p) 2 n
    ((Submodule.quotEquivOfEqBot _ _).toAddEquiv
      (evalH1 ((padicAbelianBaseEquiv p).symm (Multiplicative.ofAdd 1)) _ (c : H1 _ _))) = _
  rw [evalH1_mk]
  rfl

/-- Equivariance of `padicAbelianDiscreteH1EquivZMod` under the quotient generator $\gamma$,
which acts as multiplication by $(1 + p)^2 \bmod p^n$
(`\label{prop:padic_abelian_coinvariants_equiv_zmod}`). -/
theorem padicAbelianDiscreteH1EquivZMod_gamma (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : DiscreteH1 (padicAbelianBaseSubgroup p) (ModPowTateTwist (padicAbelianChar p) 2 n)) :
    let γ := (padicAbelianQuotEquiv p).symm (Multiplicative.ofAdd 1)
    padicAbelianDiscreteH1EquivZMod p n (γ • x) =
      ((1 + (p : ZMod (p ^ n))) ^ 2) * padicAbelianDiscreteH1EquivZMod p n x := by
  intro γ
  let N := padicAbelianBaseSubgroup p
  let M := ModPowTateTwist (padicAbelianChar p) 2 n
  let g₀ : PadicAbelianTower p := (1, Multiplicative.ofAdd 1)
  have hγ : γ = (g₀ : PadicAbelianTower p ⧸ N) := rfl
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (discreteH1Equiv N M x)
  let h₀ : N := (padicAbelianBaseEquiv p).symm (Multiplicative.ofAdd 1)
  have hconj_h₀ : N.inverseConjugationHom g₀ h₀ = h₀ := by
    rw [Subgroup.inverseConjugationHom_apply]
    apply Subtype.ext
    change g₀⁻¹ * (h₀ : PadicAbelianTower p) * g₀ = (h₀ : PadicAbelianTower p)
    rw [mul_right_comm, inv_mul_cancel, one_mul]
  have hval_x := padicAbelianDiscreteH1EquivZMod_apply_of_mk p n x c hc.symm
  have hsmul : discreteH1Equiv N M (γ • x) =
      ((cocyclesMap1 N M N M (N.inverseConjugationHom g₀) (DistribSMul.toAddMonoidHom M g₀)
        ((continuous_const_smul g₀).congr fun _ ↦ rfl) (N.inverseConjugationHom_smul g₀) c :
          Z1 N M) : H1 N M) := by
    rw [hγ, discreteH1_quot_smul_mk, ← hc, explicitConj1_apply_eq_smul, smul_mk]
  have hval_gx := padicAbelianDiscreteH1EquivZMod_apply_of_mk p n (γ • x) _ hsmul
  rw [hval_gx, hval_x, cocyclesMap1_apply, DistribSMul.toAddMonoidHom_apply, hconj_h₀,
    ModPowTateTwist.val_smul, charScalar_apply]
  have hg₀_char : ((charPow (padicAbelianChar p) 2 g₀ : ℤ_[p]ˣ) : ℤ_[p]) =
      (1 + (p : ℤ_[p])) ^ 2 := by
    rw [charPow_apply, padicAbelianChar_apply, zpow_two, Units.val_mul,
      coe_oneAddPChar_ofAdd_one, sq]
  rw [hg₀_char, map_pow, map_add, map_one, map_natCast]

/-- Exact coinvariant equivalence $H^1_{\mathrm{cont}}(N, (\mathbb{Z}/p^n\mathbb{Z})(\chi^2))_\gamma
\simeq_+ \mathbb{Z}/p\mathbb{Z}$ for odd prime $p \ge 3$ and $n \ge 1$
(`\label{prop:padic_abelian_coinvariants_equiv_zmod}`). -/
@[expose] noncomputable def padicAbelianCoinvariantsEquivZMod {p : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    coinvariants (intSmulEnd ((padicAbelianQuotEquiv p).symm (Multiplicative.ofAdd 1))
      (DiscreteH1 (padicAbelianBaseSubgroup p) (ModPowTateTwist (padicAbelianChar p) 2 n))) ≃+
      ZMod p := by
  let N := padicAbelianBaseSubgroup p
  let M := ModPowTateTwist (padicAbelianChar p) 2 n
  let γ := (padicAbelianQuotEquiv p).symm (Multiplicative.ofAdd 1)
  have hdvd : p ∣ p ^ n := dvd_pow_self p (by omega : n ≠ 0)
  let eZ := padicAbelianDiscreteH1EquivZMod p n
  let φ : DiscreteH1 N M →+ ZMod p := (ZMod.castHom hdvd (ZMod p)).toAddMonoidHom.comp eZ
  have hφ_surj : Surjective φ := (ZMod.castHom_surjective hdvd).comp eZ.surjective
  have hcop : Nat.Coprime (2 + p) (p ^ n) := by
    refine Nat.Coprime.pow_right n ?_
    rw [Nat.coprime_comm, Nat.coprime_add_self_right]
    exact hp.out.coprime_iff_not_dvd.mpr fun h2 ↦ by
      have := Nat.le_of_dvd (by decide : 0 < 2) h2
      omega
  let u2p : (ZMod (p ^ n))ˣ := ZMod.unitOfCoprime (2 + p) hcop
  have hker : (LinearMap.range (augMap (intSmulEnd γ (DiscreteH1 N M)))).toAddSubgroup = φ.ker := by
    ext x
    rw [Submodule.mem_toAddSubgroup, LinearMap.mem_range, AddMonoidHom.mem_ker]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨y, rfl⟩
      have heZ : eZ (augMap (intSmulEnd γ (DiscreteH1 N M)) y) =
          (p : ZMod (p ^ n)) * ((2 + p : ℕ) : ZMod (p ^ n)) * eZ y := by
        rw [augMap_apply, map_sub, smulEnd_apply, padicAbelianDiscreteH1EquivZMod_gamma]
        push_cast
        ring
      change ZMod.castHom hdvd (ZMod p) (eZ (augMap (intSmulEnd γ (DiscreteH1 N M)) y)) = 0
      rw [heZ, map_mul, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, zero_mul]
    · have hcast : (((eZ x).val : ℕ) : ZMod p) = 0 := by
        have hx' : ZMod.castHom hdvd (ZMod p) (eZ x) = 0 := hx
        rwa [← ZMod.natCast_zmod_val (eZ x), map_natCast] at hx'
      obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (eZ x).val p).mp hcast
      let y0 : ZMod (p ^ n) := ((u2p⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * (q : ZMod (p ^ n))
      refine ⟨eZ.symm y0, eZ.injective ?_⟩
      rw [augMap_apply, map_sub, smulEnd_apply, padicAbelianDiscreteH1EquivZMod_gamma,
        eZ.apply_symm_apply]
      have hu_inv : ((2 + (p : ZMod (p ^ n))) *
          ((u2p⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) = 1 := by
        have hcoe : ((u2p : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) = 2 + (p : ZMod (p ^ n)) := by
          simp [u2p, Nat.cast_add]
        rw [← hcoe, Units.mul_inv]
      calc ((1 + (p : ZMod (p ^ n))) ^ 2) * y0 - y0
          = (p : ZMod (p ^ n)) * ((2 + (p : ZMod (p ^ n))) *
              ((u2p⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) * (q : ZMod (p ^ n)) := by
              dsimp only [y0]
              ring
        _ = (p : ZMod (p ^ n)) * (q : ZMod (p ^ n)) := by rw [hu_inv, mul_one]
        _ = eZ x := by rw [← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj)

/-- Vanishing of $H^2(N, (\mathbb{Z}/p^n\mathbb{Z})(\chi^2))^\gamma$ and finiteness of
$H^1(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^2))$ on `PadicAbelianTower p`
(`\label{prop:padic_abelian_coinvariants_equiv_zmod}`). -/
theorem padicAbelian_subsingleton_H2_and_finite_H1 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Subsingleton (invariants (intSmulEnd ((padicAbelianQuotEquiv p).symm (Multiplicative.ofAdd 1))
      (DiscreteH2 (padicAbelianBaseSubgroup p) (ModPowTateTwist (padicAbelianChar p) 2 n)))) ∧
      Finite (H1 (PadicAbelianTower p) (ModPowTateTwist (padicAbelianChar p) 2 n)) := by
  let N := padicAbelianBaseSubgroup p
  let M := ModPowTateTwist (padicAbelianChar p) 2 n
  have hMp : IsAddPGroup p M := fun x ↦ ⟨n, ModPowTateTwist.pow_nsmul_eq_zero _ 2 n x⟩
  obtain ⟨hN_proP, hgen, htf⟩ := proP_topGen_of_equiv_padicInt (padicAbelianBaseEquiv p)
  have _ : Subsingleton (H2 N M) := subsingleton_H2_of_isProP_procyclic hN_proP hgen htf M hMp
  have _ : Subsingleton (DiscreteH2 N M) := (discreteH2Equiv N M).toEquiv.subsingleton
  have hSubInv : Subsingleton (invariants (intSmulEnd
      ((padicAbelianQuotEquiv p).symm (Multiplicative.ofAdd 1)) (DiscreteH2 N M))) :=
    inferInstance
  have hcd : CohomologicalDimensionLE.{0} p (PadicAbelianTower p ⧸ N) 1 :=
    cohomologicalDimensionLE_one_of_equiv_padicInt (padicAbelianQuotEquiv p)
  obtain ⟨_, h_ex, _⟩ := infRes1_shortExact_of_cohomologicalDimensionLE_one N hcd hMp
  obtain ⟨hQ_proP, hQ_gen, hQ_tf⟩ := proP_topGen_of_equiv_padicInt (padicAbelianQuotEquiv p)
  have hMN_p : IsAddPGroup p (FixedPoints.addSubgroup N M) :=
    fun a ↦ ⟨n, Subtype.ext (ModPowTateTwist.pow_nsmul_eq_zero _ 2 n a.1)⟩
  let γ := (padicAbelianQuotEquiv p).symm (Multiplicative.ofAdd 1)
  let eLeft := H1ProPProcyclicAddEquiv hQ_proP hQ_gen hQ_tf (FixedPoints.addSubgroup N M) hMN_p
  have _ : Finite (FixedPoints.addSubgroup N M) := Subtype.finite
  have _ : Finite (coinvariants (intSmulEnd γ (FixedPoints.addSubgroup N M))) :=
    Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have _ : Finite (H1 (PadicAbelianTower p ⧸ N) (FixedPoints.addSubgroup N M)) :=
    Finite.of_equiv _ eLeft.symm.toEquiv
  have _ : Finite (H1 N M) :=
    Finite.of_equiv (ZMod (p ^ n))
      ((discreteH1Equiv N M).symm.trans (padicAbelianDiscreteH1EquivZMod p n)).symm.toEquiv
  have _ : Finite (H1ConjInvariants (PadicAbelianTower p) M N) := Subtype.finite
  let _ := Fintype.ofFinite (H1 (PadicAbelianTower p ⧸ N) (FixedPoints.addSubgroup N M))
  let _ := Fintype.ofFinite (H1ConjInvariants (PadicAbelianTower p) M N)
  exact ⟨hSubInv, (AddGroup.fintypeOfKerLeRange (explicitInfl1 (PadicAbelianTower p) M N)
    (explicitResConj1 (PadicAbelianTower p) M N) fun x hx ↦ (h_ex x).mp hx).finite⟩

/-- Canonical additive equivalence $Q \simeq_+ \mathbb{Z}/p\mathbb{Z}$ for any additive group $Q$
of prime cardinality $p$ (`\label{prop:padic_abelian_coinvariants_equiv_zmod}`). -/
@[expose] noncomputable def cyclicZModEquivOfCardPrime {Q : Type*} [AddCommGroup Q] {p : ℕ}
    [hp : Fact p.Prime] (hcard : Nat.card Q = p) : Q ≃+ ZMod p := by
  have _ : Fintype Q :=
    @Fintype.ofFinite Q (Nat.finite_of_card_ne_zero (hcard.trans_ne hp.out.ne_zero))
  have _ : Nontrivial Q := nontrivial_of_natCard_eq_prime hcard
  let q₀ : Q := Classical.choose (exists_ne (0 : Q))
  have hq₀ : q₀ ≠ 0 := Classical.choose_spec (exists_ne (0 : Q))
  let zmap : ℤ →+ Q :=
    { toFun := fun k ↦ k • q₀
      map_zero' := zero_zsmul q₀
      map_add' := fun a b ↦ add_zsmul q₀ a b }
  let φ : ℤ ⧸ AddSubgroup.zmultiples (p : ℤ) →+ Q :=
    QuotientAddGroup.lift (AddSubgroup.zmultiples (p : ℤ)) zmap (by
      rintro _ ⟨k, rfl⟩
      change (k * (p : ℤ)) • q₀ = 0
      rw [mul_comm, mul_zsmul, natCast_zsmul, ← hcard, card_nsmul_eq_zero'])
  let ψ : ZMod p →+ Q := φ.comp (Int.quotientZMultiplesNatEquivZMod p).symm.toAddMonoidHom
  have hψ_inj : Injective ψ := by
    rw [← AddMonoidHom.ker_eq_bot_iff]
    let K : AddSubgroup (ZMod p) := ψ.ker
    have hK_dvd : Nat.card K ∣ p :=
      ⟨K.index, by rw [mul_comm, K.index_mul_card, Nat.card_zmod]⟩
    rcases hp.out.eq_one_or_self_of_dvd _ hK_dvd with h1 | hpK
    · exact AddSubgroup.eq_bot_of_card_eq K h1
    · exfalso
      have htop : K = ⊤ := AddSubgroup.eq_top_of_card_eq K (by rw [hpK, Nat.card_zmod])
      have h1mem : (1 : ZMod p) ∈ K := by
        rw [htop]
        trivial
      have hψ1 : ψ 1 = 0 := h1mem
      have hsymm : (Int.quotientZMultiplesNatEquivZMod p).symm 1 =
          QuotientAddGroup.mk (1 : ℤ) := by
        apply (Int.quotientZMultiplesNatEquivZMod p).injective
        rw [AddEquiv.apply_symm_apply]
        exact Int.cast_one.symm
      have heval : ψ 1 = q₀ := by
        change φ ((Int.quotientZMultiplesNatEquivZMod p).symm 1) = q₀
        rw [hsymm]
        exact one_zsmul q₀
      exact hq₀ (heval ▸ hψ1)
  have hψ_bij : Bijective ψ :=
    (Nat.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by rw [Nat.card_zmod, hcard]⟩
  exact (AddEquiv.ofBijective ψ hψ_bij).symm

end PaperLib.Iwasawa.CohomologySynthesis

end
