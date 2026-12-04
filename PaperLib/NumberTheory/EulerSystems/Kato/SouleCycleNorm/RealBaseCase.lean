/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google LLC
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.RealPeriodicity

import TauCeti.FieldTheory.Galois.Complex
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ClassFormation
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.InfinitePlace
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Exactness
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Acyclic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.IndexTwo
import TauCeti.RepresentationTheory.Homological.ContCohomology.ComparisonDegreeTwo
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.IndexTwo.Exact
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion

/-!
# Real-Place Localization Bijectivity for `μ₂` at `p = 2`

This file proves the `μ₂` base case of the global-to-real localization isomorphism at `p = 2` for
every open subgroup `U ≤ Q₀` of the maximal `S₀`-ramified Galois quotient:
1. Exact cardinality `|H³(U, μ₂)| = 2 ^ r₁(F)` via the Kummer exact sequence and the global
   Brauer–Hasse–Noether sequence.
2. Surjectivity of `loc_∞^2(U, μ₂) : H²(U, μ₂) → ∏_{v real} H²(C_{2, v}, μ₂)` via archimedean
   Brauer base change and equal-cardinality counting.
3. Bijectivity of `loc_∞^q(U, μ₂)` for every `q ≥ 3` via the index-two corestriction exact sequence
   for `U⁺ = U ∩ Q₀⁺ ◁ U`.

## Main results

* `natCard_h3_q0Roots_two`: `|H³(U, μ₂)| = 2 ^ r₁(F)` for every open subgroup `U ≤ Q₀`.
* `surjective_q0RealLocMap_two_q0Roots`: surjectivity of `loc_∞^2(U, μ₂)`.
* `bijective_q0RealLocMap_ge_three_q0Roots`: bijectivity of `loc_∞^q(U, μ₂)` for all `q ≥ 3`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter VIII, §6.
* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter II.
-/

public section

noncomputable section

open CategoryTheory Function IntermediateField IsDedekindDomain Module NumberField
open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology TauCeti.ContinuousCohomology
open scoped NumberField Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

/-! ### 1. Base Case `M = μ₂` at `p = 2` -/

section MuTwoRealLocalization

private theorem q0Roots_two_smul_trivial (N : ℕ)
    (q : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N) (r : q0RootsAddSubgroup 2 N) :
    q • r = r := by
  have hcard : Nat.card (q0RootsAddSubgroup 2 N) = 2 := natCard_q0RootsAddSubgroup 2 N
  have _ : Finite (q0RootsAddSubgroup 2 N) := Nat.finite_of_card_ne_zero (by omega)
  by_cases hr : r = 0
  · subst hr
    exact smul_zero q
  · have hqne : q • r ≠ 0 := fun h0 ↦ hr (by
      have := congrArg (q⁻¹ • ·) h0
      rwa [inv_smul_smul, smul_zero] at this)
    have hmem : ∀ a b : q0RootsAddSubgroup 2 N, a ≠ 0 → b ≠ 0 → a = b := fun a b ha hb ↦ by
      by_contra hne
      have h3 : 3 ≤ Nat.card (q0RootsAddSubgroup 2 N) := by
        let s : Finset (q0RootsAddSubgroup 2 N) := by
          classical exact {0, a, b}
        have hs : s.card = 3 := by
          classical
          rw [Finset.card_insert_of_notMem (by simp [ha.symm, hb.symm]),
            Finset.card_pair hne]
        let _ : Fintype (q0RootsAddSubgroup 2 N) := Fintype.ofFinite _
        rw [← hs, Nat.card_eq_fintype_card]
        exact Finset.card_le_univ s
      omega
    exact hmem (q • r) r hqne hr

private theorem q0Roots_two_nsmul_eq_zero (N : ℕ) (r : q0RootsAddSubgroup 2 N) : 2 • r = 0 := by
  have hcard : Nat.card (q0RootsAddSubgroup 2 N) = 2 := natCard_q0RootsAddSubgroup 2 N
  have _ : Finite (q0RootsAddSubgroup 2 N) := Nat.finite_of_card_ne_zero (by omega)
  have hdvd : addOrderOf r ∣ Nat.card (q0RootsAddSubgroup 2 N) := addOrderOf_dvd_natCard r
  rw [hcard] at hdvd
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd

private theorem exists_sBrauerTwoTorsion_of_realInv (N : ℕ) (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (gInf : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal} → AddCircle (1 : ℚ))
    (hgInf : ∀ v, gInf v ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (2 : ℤ)) :
    ∃ b : GaloisCohomology.BrauerTorsion.sBrauerTorsion (q0FixedField 2 N U)
        (q0RamifiedFinset 2 N hN U) (2 ^ 1),
      ∀ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal},
        infiniteInvAt (q0FixedField 2 N U) v.1 b.1 = gInf v := by
  classical
  let F := q0FixedField 2 N U
  let S_F := q0RamifiedFinset 2 N hN U
  obtain ⟨w₀, hw₀⟩ := nonempty_q0RamifiedFinset 2 N hN U
  let fInf : InfinitePlace F → AddCircle (1 : ℚ) := fun w ↦
    if hw : w.IsReal then gInf ⟨w, hw⟩ else 0
  let fFin : HeightOneSpectrum (𝓞 F) → AddCircle (1 : ℚ) := fun v ↦
    if v = w₀ then -(∑ w : InfinitePlace F, fInf w) else 0
  have hfFin_out : ∀ v ∉ S_F, fFin v = 0 := fun v hv ↦ by
    have hne : v ≠ w₀ := fun h ↦ hv (h ▸ hw₀)
    simp [fFin, hne]
  have hfInf_mem : ∀ w : InfinitePlace F, w.IsReal →
      fInf w ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (2 : ℤ) := fun w hw ↦ by
    dsimp only [fInf]
    rw [dite_eq_left hw]
    exact hgInf ⟨w, hw⟩
  have hfInf_cx : ∀ w : InfinitePlace F, w.IsComplex → fInf w = 0 := fun w hw ↦ by
    dsimp only [fInf]
    rw [dite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr hw)]
  have hsum0 : ∑ v ∈ S_F, fFin v + ∑ w : InfinitePlace F, fInf w = 0 := by
    have h1 : ∑ v ∈ S_F, fFin v = -(∑ w : InfinitePlace F, fInf w) := by
      dsimp only [fFin]
      rw [Finset.sum_ite_eq' S_F w₀, ite_eq_left hw₀]
    rw [h1, neg_add_cancel]
  obtain ⟨b, hbf, hbi⟩ := exists_br_of_sum_eq_zero F S_F fFin hfFin_out fInf hfInf_mem hfInf_cx
    hsum0
  have h2b : 2 • b = 0 := by
    apply brLocalization_injective F
    rw [_root_.map_zero]
    apply Prod.ext
    · refine DFinsupp.ext fun v ↦ ?_
      rw [brLocalization_fst_apply]
      apply (invMap (v.adicCompletion F)).injective
      simp only [Prod.fst_zero, DFinsupp.zero_apply, _root_.map_zero, ← finiteInvAt_apply,
        _root_.map_nsmul, hbf v]
      dsimp only [fFin]
      split_ifs
      · rw [smul_neg, Finset.smul_sum]
        have h0 : ∑ w : InfinitePlace F, 2 • fInf w = 0 :=
          Finset.sum_eq_zero fun w _ ↦ by
            rcases w.isReal_or_isComplex with hw | hw
            · exact AddSubgroup.torsionBy.nsmul_iff.mp (hfInf_mem w hw)
            · rw [hfInf_cx w hw, smul_zero]
        rw [h0, neg_zero]
      · exact smul_zero 2
    · funext w
      rw [brLocalization_snd_apply]
      apply infiniteInvMap_injective w
      simp only [Prod.snd_zero, Pi.zero_apply, _root_.map_zero, ← infiniteInvAt_apply,
        _root_.map_nsmul, hbi w]
      rcases w.isReal_or_isComplex with hw | hw
      · exact AddSubgroup.torsionBy.nsmul_iff.mp (hfInf_mem w hw)
      · rw [hfInf_cx w hw, smul_zero]
  refine ⟨⟨b, by simpa [pow_one] using h2b, fun v hv ↦ (hbf v).trans (hfFin_out v hv)⟩, fun v ↦ ?_⟩
  rw [hbi v.1]
  simp [fInf, v.2]

private theorem surjective_delta_of_two_nsmul_zero
    {G A B C : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    (S : DiscreteShortExact G A B C)
    (h2A : ∀ a : A, 2 • a = 0)
    (hB3 : ∀ z : continuousCohomology 3 (ofDiscreteModule ℤ G B), 2 • z = 0 → z = 0) :
    Surjective (S.delta 2).hom := fun y ↦ by
  let z0 : A →+ A := 0
  have hz0 : ∀ (g : G) (a : A), z0 (g • a) = g • z0 a := fun _ _ ↦ (smul_zero _).symm
  have h2y : 2 • y = 0 :=
    (coeffMap_nsmul_eq 2 z0 hz0 (fun a ↦ (h2A a).symm) 3 y).symm.trans
      ((coeffMap_nsmul_eq 0 z0 hz0 (fun a ↦ (zero_nsmul a).symm) 3 y).trans (zero_nsmul y))
  have hy2 : y + y = 0 := (two_nsmul y).symm.trans h2y
  let hincl := (TauCeti.ContinuousCohomology.coeffMap
    (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) 3).hom
  have hincl0 : hincl y = 0 := hB3 (hincl y) (by
    rw [two_nsmul, ← _root_.map_add, hy2, _root_.map_zero])
  exact (S.longExact_exact₁ 2 y).mp hincl0

private theorem bijective_of_surjective_of_natCard_eq {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (hf : Surjective f) (hcard : Nat.card α = Nat.card β) :
    Bijective f := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  refine (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact hcard

private def q0H2RealInv (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N)) :
    H2 U.toSubgroup (q0SUnitsAddSubgroup 2 N) →+
      (∀ _ : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal}, ZMod 2) :=
  let _ : AddCommGroup (H2 U.toSubgroup (q0SUnitsAddSubgroup 2 N)) :=
    QuotientAddGroup.Quotient.addCommGroup _
  let eCircle := GaloisCohomology.BrauerTorsion.addCircleTorsionEquivZMod 2
  AddMonoidHom.pi fun v ↦
    eCircle.symm.toAddMonoidHom.comp
      (((infiniteInvAt (q0FixedField 2 N U) v.1).comp (h2Q0SUnitsToBr 2 N U)).codRestrict
        (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (2 : ℤ))
        (fun _ ↦ infiniteInvAt_mem_torsionBy_two (q0FixedField 2 N U) v.1 _))

private theorem exists_two_pow_decomp {A : Type*} [AddCommGroup A] (x : A) {n : ℕ}
    (hn_pos : 0 < n) (hnx : n • x = 0) :
    ∃ (k : ℕ) (x2 w₁ : A) (c : ℤ), (2 ^ k) • x2 = 0 ∧ x = 2 • w₁ + x2 ∧ x2 = c • x := by
  let k := n.factorization 2
  let k2 : ℕ := 2 ^ k
  let m := n / k2
  have hm_odd : Nat.Coprime 2 m :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (Nat.not_dvd_ordCompl Nat.prime_two hn_pos.ne')
  have hnm : n = k2 * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)).symm
  let a : ℤ := Nat.gcdA k2 m
  let b : ℤ := Nat.gcdB k2 m
  have hab : (Nat.gcd k2 m : ℤ) = (k2 : ℤ) * a + (m : ℤ) * b :=
    Nat.gcd_eq_gcd_ab k2 m
  have hcop : Nat.Coprime k2 m := hm_odd.pow_left k
  have hx_split : x = (k2 : ℤ) • (a • x) + (m : ℤ) • (b • x) := by
    rw [← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← hab, hcop.gcd_eq_one, Nat.cast_one, one_zsmul]
  let x2 : A := ((m : ℤ) * b) • x
  let xodd : A := (k2 : ℤ) • (a • x)
  have hxodd_m : m • xodd = 0 := by
    dsimp only [xodd]
    rw [← natCast_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (m : ℤ) (k2 : ℤ),
      ← Nat.cast_mul, ← hnm, mul_comm, mul_zsmul, natCast_zsmul, hnx, zsmul_zero]
  let u : ℤ := Nat.gcdA 2 m
  let v : ℤ := Nat.gcdB 2 m
  have huv : (Nat.gcd 2 m : ℤ) = (2 : ℤ) * u + (m : ℤ) * v := Nat.gcd_eq_gcd_ab 2 m
  have hw₁ : 2 • (u • xodd) = xodd := by
    have hmv : ((m : ℤ) * v) • xodd = 0 := by
      rw [mul_comm, mul_zsmul, natCast_zsmul, hxodd_m, zsmul_zero]
    have h1 : xodd = (2 : ℤ) • (u • xodd) + ((m : ℤ) * v) • xodd := by
      rw [← mul_zsmul, ← add_zsmul, ← huv, hm_odd.gcd_eq_one, Nat.cast_one, one_zsmul]
    rw [hmv, add_zero] at h1
    exact ((two_nsmul _).trans (two_zsmul _).symm).trans h1.symm
  have hx2_pow : (2 ^ k) • x2 = 0 := by
    change k2 • x2 = 0
    dsimp only [x2]
    rw [← natCast_zsmul, ← mul_zsmul, ← mul_assoc, ← Nat.cast_mul, ← hnm,
      mul_comm, mul_zsmul, natCast_zsmul, hnx, zsmul_zero]
  refine ⟨k, x2, u • xodd, (m : ℤ) * b, hx2_pow, ?_, rfl⟩
  rw [hw₁, hx_split]
  dsimp only [xodd, x2]
  rw [mul_zsmul]

private theorem surjective_q0H2RealInv (N : ℕ) (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N)) :
    Surjective (q0H2RealInv N U) := fun y ↦ by
  let eCircle := GaloisCohomology.BrauerTorsion.addCircleTorsionEquivZMod 2
  refine (exists_sBrauerTwoTorsion_of_realInv N hN U
    (fun v ↦ (eCircle (y v) : AddCircle (1 : ℚ))) (fun v ↦ (eCircle (y v)).2)).elim fun bs hbs ↦ ?_
  let x := (h2Q0SUnitsTorsionEquivSBrauer 2 N hN U 1).symm bs
  refine ⟨x.1, funext fun v ↦ ?_⟩
  apply eCircle.injective
  apply Subtype.ext
  have h1 : (eCircle (q0H2RealInv N U x.1 v) : AddCircle (1 : ℚ)) =
      infiniteInvAt (q0FixedField 2 N U) v.1 (h2Q0SUnitsToBr 2 N U x.1) :=
    congrArg Subtype.val (eCircle.apply_symm_apply
      ⟨infiniteInvAt (q0FixedField 2 N U) v.1 (h2Q0SUnitsToBr 2 N U x.1),
        infiniteInvAt_mem_torsionBy_two (q0FixedField 2 N U) v.1 _⟩)
  refine h1.trans ?_
  rw [← coe_h2Q0SUnitsTorsionEquivSBrauer_apply 2 N hN U 1 x,
    (h2Q0SUnitsTorsionEquivSBrauer 2 N hN U 1).apply_symm_apply]
  exact hbs v

private theorem exists_pos_nsmul_eq_zero_H2
    {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
    [ContinuousSMul G M] (x : H2 G M) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  let e := explicitH2AddEquivContinuousCohomology G M
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (TauCeti.ContinuousCohomology.isAddTorsion_continuousCohomology
      (X := ofDiscreteModule ℤ G M) 1 (e x))
  exact ⟨n, hn, e.injective ((_root_.map_nsmul e n x).trans (hnx.trans e.map_zero.symm))⟩

private theorem two_nsmul_mem_torsionBy_pow {A : Type*} [AddCommGroup A] (k : ℕ)
    (y : AddSubgroup.torsionBy A (2 ^ (k + 1) : ℕ)) : (2 ^ k) • (2 • y.1) = 0 := by
  have h1 := AddSubgroup.torsionBy.nsmul_iff.mp y.2
  generalize (y.1 : A) = v at h1 ⊢
  rw [pow_succ, mul_nsmul'] at h1
  exact h1

private theorem two_nsmul_eq_zero_of_mem_torsionBy_pow_one {A : Type*} [AddCommGroup A]
    (x : AddSubgroup.torsionBy A (2 ^ 1 : ℕ)) : 2 • x.1 = 0 := by
  have h := AddSubgroup.torsionBy.nsmul_iff.mp x.2
  generalize (x.1 : A) = v at h ⊢
  rw [pow_one] at h
  exact h

private theorem infiniteInvAt_eq_zero_of_q0H2RealInv_eq_zero (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (x : H2 U.toSubgroup (q0SUnitsAddSubgroup 2 N))
    (hinv : q0H2RealInv N U x = 0) (w : InfinitePlace (q0FixedField 2 N U)) :
    infiniteInvAt (q0FixedField 2 N U) w (h2Q0SUnitsToBr 2 N U x) = 0 := by
  let eCircle := GaloisCohomology.BrauerTorsion.addCircleTorsionEquivZMod 2
  rcases w.isReal_or_isComplex with hw | hw
  · have hv := congrFun hinv ⟨w, hw⟩
    have h1 := congrArg (fun d : ZMod 2 ↦ (eCircle d : AddCircle (1 : ℚ))) hv
    have h2 : (eCircle (q0H2RealInv N U x ⟨w, hw⟩) : AddCircle (1 : ℚ)) =
        infiniteInvAt (q0FixedField 2 N U) w (h2Q0SUnitsToBr 2 N U x) :=
      congrArg Subtype.val (eCircle.apply_symm_apply
        ⟨infiniteInvAt (q0FixedField 2 N U) w (h2Q0SUnitsToBr 2 N U x),
          infiniteInvAt_mem_torsionBy_two (q0FixedField 2 N U) w _⟩)
    exact h2.symm.trans
      (h1.trans (by rw [Pi.zero_apply, _root_.map_zero, ZeroMemClass.coe_zero]))
  · exact infiniteInvAt_eq_zero_of_isComplex (q0FixedField 2 N U) w hw _

private theorem exists_two_nsmul_of_two_pow_div {A : Type*} [AddCommGroup A] (x : A)
    (htor : ∃ n : ℕ, 0 < n ∧ n • x = 0)
    (hdiv : ∀ (k : ℕ) (x2 : A) (c : ℤ), (2 ^ k) • x2 = 0 → x2 = c • x → ∃ y : A, 2 • y = x2) :
    ∃ w : A, 2 • w = x := by
  obtain ⟨n, hn_pos, hnx⟩ := htor
  obtain ⟨k, x2, w₁, c, hx2_pow, hx_split, hx2_eq⟩ := exists_two_pow_decomp x hn_pos hnx
  obtain ⟨y, hpy⟩ := hdiv k x2 c hx2_pow hx2_eq
  exact ⟨w₁ + y, (smul_add 2 w₁ y).trans ((congrArg (2 • w₁ + ·) hpy).trans hx_split.symm)⟩

private theorem exists_two_nsmul_of_pow_torsion_inv_zero (N : ℕ) (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (k : ℕ) (x2 : H2 U.toSubgroup (q0SUnitsAddSubgroup 2 N)) (hx2_pow : (2 ^ k) • x2 = 0)
    (hx2_inv : ∀ w : InfinitePlace (q0FixedField 2 N U),
      infiniteInvAt (q0FixedField 2 N U) w (h2Q0SUnitsToBr 2 N U x2) = 0) :
    ∃ y : H2 U.toSubgroup (q0SUnitsAddSubgroup 2 N), 2 • y = x2 := by
  let x2' : AddSubgroup.torsionBy (H2 U.toSubgroup (q0SUnitsAddSubgroup 2 N)) (2 ^ k) :=
    ⟨x2, AddSubgroup.torsionBy.nsmul_iff.mpr hx2_pow⟩
  let β := h2Q0SUnitsTorsionEquivSBrauer 2 N hN U k x2'
  have _ : NeZero 2 := ⟨by omega⟩
  have _ : NeZero (2 ^ k) := ⟨pow_ne_zero k (by omega)⟩
  have _ : NeZero (2 * 2 ^ k) := ⟨mul_ne_zero (by omega) (pow_ne_zero k (by omega))⟩
  have hβ_inv : ∀ w : InfinitePlace (q0FixedField 2 N U),
      infiniteInvAt (q0FixedField 2 N U) w β.1 = 0 := fun w ↦
    (congrArg (infiniteInvAt (q0FixedField 2 N U) w)
      (coe_h2Q0SUnitsTorsionEquivSBrauer_apply 2 N hN U k x2')).trans (hx2_inv w)
  have hΓ := exists_nsmul_sBrauerTorsion_of_infiniteInvAt_eq_zero
    (q0RamifiedFinset 2 N hN U) 2 (2 ^ k) β hβ_inv
  refine hΓ.elim fun γ hγ ↦ ?_
  have hpow_succ : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
  let γ' : GaloisCohomology.BrauerTorsion.sBrauerTorsion (q0FixedField 2 N U)
      (q0RamifiedFinset 2 N hN U) (2 ^ (k + 1)) :=
    ⟨γ.1, hpow_succ ▸ γ.2.1, γ.2.2⟩
  let y' := (h2Q0SUnitsTorsionEquivSBrauer 2 N hN U (k + 1)).symm γ'
  refine ⟨y'.1, ?_⟩
  have htor_p : (2 ^ k) • (2 • y'.1) = 0 := two_nsmul_mem_torsionBy_pow k y'
  have hsub : (⟨2 • y'.1, AddSubgroup.torsionBy.nsmul_iff.mpr htor_p⟩ :
      AddSubgroup.torsionBy (H2 U.toSubgroup (q0SUnitsAddSubgroup 2 N)) (2 ^ k)) = x2' := by
    apply (h2Q0SUnitsTorsionEquivSBrauer 2 N hN U k).injective
    apply Subtype.ext
    refine (coe_h2Q0SUnitsTorsionEquivSBrauer_apply 2 N hN U k _).trans ?_
    refine (_root_.map_nsmul (h2Q0SUnitsToBr 2 N U) 2 y'.1).trans ?_
    have h1 : h2Q0SUnitsToBr 2 N U y'.1 = γ.1 :=
      (coe_h2Q0SUnitsTorsionEquivSBrauer_apply 2 N hN U (k + 1) y').symm.trans
        (congrArg Subtype.val
          ((h2Q0SUnitsTorsionEquivSBrauer 2 N hN U (k + 1)).apply_symm_apply γ'))
    exact (congrArg (2 • ·) h1).trans hγ
  exact congrArg Subtype.val hsub

private theorem mem_ker_q0H2RealInv_iff_two_nsmul (N : ℕ) (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (x : H2 U.toSubgroup (q0SUnitsAddSubgroup 2 N)) :
    q0H2RealInv N U x = 0 ↔ ∃ w : H2 U.toSubgroup (q0SUnitsAddSubgroup 2 N), 2 • w = x := by
  let eCircle := GaloisCohomology.BrauerTorsion.addCircleTorsionEquivZMod 2
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  constructor
  · intro hinv
    exact exists_two_nsmul_of_two_pow_div x (exists_pos_nsmul_eq_zero_H2 x) fun k x2 c
        hx2_pow hx2_eq ↦
      exists_two_nsmul_of_pow_torsion_inv_zero N hN U k x2 hx2_pow fun w ↦
        have hx0 := infiniteInvAt_eq_zero_of_q0H2RealInv_eq_zero N U x hinv w
        have hbr_eq : h2Q0SUnitsToBr 2 N U x2 = c • h2Q0SUnitsToBr 2 N U x :=
          (congrArg (h2Q0SUnitsToBr 2 N U) hx2_eq).trans
            (_root_.map_zsmul (h2Q0SUnitsToBr 2 N U) c x)
        (congrArg (infiniteInvAt (q0FixedField 2 N U) w) hbr_eq).trans
          ((_root_.map_zsmul (infiniteInvAt (q0FixedField 2 N U) w) c _).trans
            ((congrArg (c • ·) hx0).trans (zsmul_zero c)))
  · rintro ⟨w, rfl⟩
    funext v
    apply eCircle.injective
    apply Subtype.ext
    have h1 : (eCircle (q0H2RealInv N U (2 • w) v) : AddCircle (1 : ℚ)) =
        infiniteInvAt (q0FixedField 2 N U) v.1 (h2Q0SUnitsToBr 2 N U (2 • w)) :=
      congrArg Subtype.val (eCircle.apply_symm_apply
        ⟨infiniteInvAt (q0FixedField 2 N U) v.1 (h2Q0SUnitsToBr 2 N U (2 • w)),
          infiniteInvAt_mem_torsionBy_two (q0FixedField 2 N U) v.1 _⟩)
    refine h1.trans ?_
    have h0 : (eCircle (0 : ZMod 2) : AddCircle (1 : ℚ)) = 0 := by
      rw [_root_.map_zero, ZeroMemClass.coe_zero]
    refine ((congrArg (infiniteInvAt (q0FixedField 2 N U) v.1)
        (_root_.map_nsmul (h2Q0SUnitsToBr 2 N U) 2 w)).trans
      ((_root_.map_nsmul (infiniteInvAt (q0FixedField 2 N U) v.1) 2 _).trans
        (AddSubgroup.torsionBy.nsmul_iff.mp
          (infiniteInvAt_mem_torsionBy_two (q0FixedField 2 N U) v.1 _)))).trans h0.symm

private theorem delta_eq_zero_iff_two_nsmul
    {G A B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B]
    (S : DiscreteShortExact G A B B) (hproj : ∀ b : B, S.proj b = 2 • b)
    (x : continuousCohomology 2 (ofDiscreteModule ℤ G B)) :
    (S.delta 2).hom x = 0 ↔
      ∃ w : continuousCohomology 2 (ofDiscreteModule ℤ G B), 2 • w = x := by
  have hproj2 : ∀ w : continuousCohomology 2 (ofDiscreteModule ℤ G B),
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) 2).hom w = 2 • w :=
    coeffMap_nsmul_eq 2 S.proj S.proj_equivariant hproj 2
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := (S.longExact_exact₃ 2 x).mp hx
    exact ⟨w, (hproj2 w).symm.trans hw⟩
  · rintro ⟨w, rfl⟩
    rw [← hproj2 w]
    exact (S.longExact_exact₃ 2).apply_apply_eq_zero w

private theorem natCard_codomain_of_ker_eq_two_nsmul
    {A A' B C : Type*} [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B] [AddCommGroup C]
    (e : A' ≃+ A) (f : A →+ B) (g : A' →+ C) (hf : Surjective f) (hg : Surjective g)
    (hker_f : ∀ x : A, f x = 0 ↔ ∃ w : A, 2 • w = x)
    (hker_g : ∀ x : A', g x = 0 ↔ ∃ w : A', 2 • w = x) :
    Nat.card B = Nat.card C := by
  let gA : A →+ C := g.comp e.symm.toAddMonoidHom
  have hgA_surj : Surjective gA := hg.comp e.symm.surjective
  have hker_eq : f.ker = gA.ker := by
    ext x
    change f x = 0 ↔ g (e.symm x) = 0
    rw [hker_f, hker_g]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, by rw [← map_nsmul, hw]⟩,
      fun ⟨w, hw⟩ ↦ ⟨e w, by rw [← map_nsmul, hw, e.apply_symm_apply]⟩⟩
  let e1 : A ⧸ f.ker ≃+ B := QuotientAddGroup.quotientKerEquivOfSurjective f hf
  let e2 : A ⧸ gA.ker ≃+ C := QuotientAddGroup.quotientKerEquivOfSurjective gA hgA_surj
  let eQ : A ⧸ f.ker ≃+ A ⧸ gA.ker := QuotientAddGroup.quotientAddEquivOfEq hker_eq
  exact Nat.card_congr ((e1.symm.trans eQ).trans e2).toEquiv

/-- Exact cardinality `|H³(U, μ₂)| = 2 ^ r₁(F)` for every open subgroup `U ≤ Q₀` at `p = 2`. -/
theorem natCard_h3_q0Roots_two (N : ℕ) (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N)) :
    let _ := Classical.decPred (fun v : InfinitePlace (q0FixedField 2 N U) ↦ v.IsReal)
    Nat.card (continuousCohomology 3
      (ofDiscreteModule ℤ U.toSubgroup (q0RootsAddSubgroup 2 N))) =
      2 ^ Fintype.card {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal} := by
  classical
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  let S := (q0KummerShortExact 2 N).restrict U.toSubgroup
  let _ : AddCommGroup (H2 U.toSubgroup (q0SUnitsAddSubgroup 2 N)) :=
    QuotientAddGroup.Quotient.addCommGroup _
  let eH2 := explicitH2AddEquivContinuousCohomology U.toSubgroup (q0SUnitsAddSubgroup 2 N)
  have hproj : ∀ u : q0SUnitsAddSubgroup 2 N, S.proj u = 2 • u := fun u ↦ by
    rw [DiscreteShortExact.restrict_proj, q0KummerShortExact_proj]
    rfl
  have hcard := natCard_codomain_of_ker_eq_two_nsmul eH2 (S.delta 2).hom.toAddMonoidHom
    (q0H2RealInv N U)
    (surjective_delta_of_two_nsmul_zero S (q0Roots_two_nsmul_eq_zero N)
      (eq_zero_of_nsmul_h3_q0SUnits 2 N hN U))
    (surjective_q0H2RealInv N hN U)
    (delta_eq_zero_iff_two_nsmul S hproj)
    (mem_ker_q0H2RealInv_iff_two_nsmul N hN U)
  refine hcard.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

private theorem exists_realCompletion_sepClosure_equiv {F : Type} [Field F]
    (v : InfinitePlace F) (hv : v.IsReal) :
    ∃ eC : SeparableClosure v.Completion ≃+* ℂ,
      (∀ a : F, eC (algebraMap F (SeparableClosure v.Completion) a) = v.embedding a) ∧
      (∀ g : AbsoluteGaloisGroup v.Completion,
        (∀ z : ℂ, eC (g (eC.symm z)) = z) ∨
        (∀ z : ℂ, eC (g (eC.symm z)) = Complex.conjAe z)) := by
  let eR : v.Completion ≃+* ℝ := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv
  let _ : Algebra v.Completion ℂ :=
    (NumberField.InfinitePlace.Completion.extensionEmbedding v).toAlgebra
  have hAlg : Algebra.IsAlgebraic v.Completion ℂ := by
    constructor
    intro z
    have hR : IsIntegral ℝ z := IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic z)
    obtain ⟨P, hP_monic, hPz⟩ := hR
    let Q : Polynomial v.Completion := P.map eR.symm.toRingHom
    refine (isAlgebraic_iff_isIntegral.mpr ⟨Q, hP_monic.map eR.symm.toRingHom, ?_⟩)
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap v.Completion ℂ).comp eR.symm.toRingHom = algebraMap ℝ ℂ := by
      ext r
      change NumberField.InfinitePlace.Completion.extensionEmbedding v (eR.symm r) = (r : ℂ)
      have h1 : NumberField.InfinitePlace.Completion.extensionEmbedding v (eR.symm r) =
          (NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hv (eR.symm r) : ℂ) :=
        (NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv (eR.symm r)).symm
      rw [h1]
      exact congrArg Complex.ofReal (eR.apply_symm_apply r)
    rw [hcomp]
    exact hPz
  have _ : IsAlgClosure v.Completion ℂ := ⟨inferInstance, hAlg⟩
  have _ : CharZero v.Completion := RingHom.charZero eR.toRingHom
  have _ : IsSepClosure v.Completion ℂ :=
    IsSepClosure.of_isAlgClosure_of_perfectField v.Completion ℂ
  let eC : SeparableClosure v.Completion ≃ₐ[v.Completion] ℂ :=
    IsSepClosure.equiv v.Completion (SeparableClosure v.Completion) ℂ
  refine ⟨eC.toRingEquiv, fun a ↦ ?_, fun g ↦ ?_⟩
  · have hsc : algebraMap F (SeparableClosure v.Completion) a =
        algebraMap v.Completion (SeparableClosure v.Completion) (algebraMap F v.Completion a) :=
      IsScalarTower.algebraMap_apply F v.Completion (SeparableClosure v.Completion) a
    change eC (algebraMap F (SeparableClosure v.Completion) a) = v.embedding a
    rw [hsc, eC.commutes]
    change NumberField.InfinitePlace.Completion.extensionEmbedding v (algebraMap F v.Completion a) =
      v.embedding a
    rw [AbsoluteValue.Completion.algebraMap_def v.1 a,
      NumberField.InfinitePlace.Completion.extensionEmbedding_coe]
    exact congrArg v.embedding ((WithAbs.equiv v.1).apply_symm_apply a)
  · let σC : ℂ ≃ₐ[ℝ] ℂ :=
      { toRingEquiv := (eC.symm.toRingEquiv.trans g.toRingEquiv).trans eC.toRingEquiv
        commutes' := fun r ↦ by
          change eC (g (eC.symm (r : ℂ))) = (r : ℂ)
          have hr : (r : ℂ) = algebraMap v.Completion ℂ (eR.symm r) := by
            change (r : ℂ) = NumberField.InfinitePlace.Completion.extensionEmbedding v (eR.symm r)
            rw [← NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv]
            exact congrArg Complex.ofReal (eR.apply_symm_apply r).symm
          rw [hr, ← eC.commutes, eC.symm_apply_apply, g.commutes, eC.commutes] }
    rcases Complex.real_algHom_eq_id_or_conj σC.toAlgHom with h1 | h2
    · exact Or.inl fun z ↦ congrFun (congrArg DFunLike.coe h1) z
    · exact Or.inr fun z ↦ congrFun (congrArg DFunLike.coe h2) z

private def q0RealBrMap (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (v : InfinitePlace (q0FixedField 2 N U)) :
    continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup (q0RootsAddSubgroup 2 N)) →+
      Br v.Completion :=
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  let _ : AddCommGroup (H2 U.toSubgroup (q0SUnitsAddSubgroup 2 N)) :=
    QuotientAddGroup.Quotient.addCommGroup _
  (brBaseChange (q0FixedField 2 N U) v.Completion).comp
    ((h2Q0SUnitsToBr 2 N U).comp
      ((explicitH2AddEquivContinuousCohomology U.toSubgroup
        (q0SUnitsAddSubgroup 2 N)).symm.toAddMonoidHom.comp
        (TauCeti.ContinuousCohomology.coeffMap
          (ofDiscreteModuleMap
            ((q0KummerShortExact 2 N).restrict U.toSubgroup).incl.toIntLinearMap
            ((q0KummerShortExact 2 N).restrict U.toSubgroup).incl_equivariant)
          2).hom.toAddMonoidHom))

private theorem q0RealBrMap_apply (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (v : InfinitePlace (q0FixedField 2 N U))
    (z : continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup (q0RootsAddSubgroup 2 N))) :
    q0RealBrMap N U v z =
      let _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
      brBaseChange (q0FixedField 2 N U) v.Completion
        (h2Q0SUnitsToBr 2 N U
          ((explicitH2AddEquivContinuousCohomology U.toSubgroup
            (q0SUnitsAddSubgroup 2 N)).symm
            ((TauCeti.ContinuousCohomology.coeffMap
              (ofDiscreteModuleMap
                ((q0KummerShortExact 2 N).restrict U.toSubgroup).incl.toIntLinearMap
                ((q0KummerShortExact 2 N).restrict U.toSubgroup).incl_equivariant)
              2).hom z))) := by
  rfl

private theorem explicitH2Equiv_symm_res
    {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
    [ContinuousSMul G M] (K : Subgroup G) [CompactSpace K]
    (x : continuousCohomology 2 (ofDiscreteModule ℤ G M)) :
    (explicitH2AddEquivContinuousCohomology K M).symm
      ((TauCeti.ContinuousCohomology.res K (ofDiscreteModule ℤ G M) 2 ≫
        eqToHom (congrArg (continuousCohomology 2) (res_ofDiscreteModule (R := ℤ) K))).hom x) =
      explicitMap2 G M K M (ContinuousMonoidHom.subgroupSubtype K) (AddMonoidHom.id M)
        continuous_of_discreteTopology (fun _ _ ↦ rfl)
        ((explicitH2AddEquivContinuousCohomology G M).symm x) := by
  apply (explicitH2AddEquivContinuousCohomology K M).injective
  rw [AddEquiv.apply_symm_apply]
  have h := explicitH2AddEquivContinuousCohomology_map G M K M
    (ContinuousMonoidHom.subgroupSubtype K) (AddMonoidHom.id M) (fun _ _ ↦ rfl)
    ((explicitH2AddEquivContinuousCohomology G M).symm x)
  rw [AddEquiv.apply_symm_apply] at h
  have hmap : _root_.ContinuousCohomology.map (ContinuousMonoidHom.subgroupSubtype K)
      (ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype K : K →* G)
        (AddMonoidHom.id M).toIntLinearMap (fun _ _ ↦ rfl)) 2 =
      TauCeti.ContinuousCohomology.res K (ofDiscreteModule ℤ G M) 2 ≫
        eqToHom (congrArg (continuousCohomology 2) (res_ofDiscreteModule (R := ℤ) K)) := by
    rw [TauCeti.ContinuousCohomology.res_def]
    have heq : eqToHom (congrArg (continuousCohomology 2)
          (res_ofDiscreteModule (R := ℤ) (M := M) K)) =
        _root_.ContinuousCohomology.map (ContinuousMonoidHom.id K)
          (eqToHom (res_ofDiscreteModule (R := ℤ) (M := M) K)) 2 := by
      have h1 := eqToHom_map (continuousCohomologyFunctor ℤ K 2)
        (res_ofDiscreteModule (R := ℤ) (M := M) K)
      rw [continuousCohomologyFunctor_map, TauCeti.ContinuousCohomology.coeffMap_def] at h1
      exact h1.symm
    have hpair : ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype K : K →* G)
        (AddMonoidHom.id M).toIntLinearMap (fun _ _ ↦ rfl) =
        eqToHom (res_ofDiscreteModule (R := ℤ) (M := M) K) := by
      refine TopRep.hom_ext (DFunLike.ext _ _ fun (r : M) ↦ ?_)
      exact ofDiscreteModulePair_hom_apply _ _ _ r
    have hcomp := _root_.ContinuousCohomology.map_comp
      (X := ofDiscreteModule ℤ G M)
      (Y := TopRep.res (K.subtype : K →* G) (ofDiscreteModule ℤ G M))
      (Z := ofDiscreteModule ℤ K M)
      (ContinuousMonoidHom.subgroupSubtype K) (ContinuousMonoidHom.id K)
      (𝟙 _) (eqToHom (res_ofDiscreteModule (R := ℤ) (M := M) K)) 2
    rw [heq]
    exact (map_congr (ContinuousMonoidHom.ext fun _ ↦ rfl) (heq_of_eq hpair) 2).trans hcomp
  exact (congrArg (fun F ↦ F.hom x) hmap.symm).trans h

private theorem explicitH2Equiv_symm_coeffMap
    {G A B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [ContinuousSMul G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B]
    (f : A →+ B) (hf : ∀ g a, f (g • a) = g • f a)
    (x : continuousCohomology 2 (ofDiscreteModule ℤ G A)) :
    (explicitH2AddEquivContinuousCohomology G B).symm
      ((TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap f.toIntLinearMap hf) 2).hom x) =
      explicitMap2 G A G B (ContinuousMonoidHom.id G) f
        continuous_of_discreteTopology hf
        ((explicitH2AddEquivContinuousCohomology G A).symm x) := by
  apply (explicitH2AddEquivContinuousCohomology G B).injective
  rw [AddEquiv.apply_symm_apply]
  have h := explicitH2AddEquivContinuousCohomology_map G A G B
    (ContinuousMonoidHom.id G) f hf
    ((explicitH2AddEquivContinuousCohomology G A).symm x)
  rw [AddEquiv.apply_symm_apply] at h
  have hmap : _root_.ContinuousCohomology.map (ContinuousMonoidHom.id G)
      (ofDiscreteModulePair (ContinuousMonoidHom.id G : G →* G) f.toIntLinearMap hf) 2 =
      TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap f.toIntLinearMap hf) 2 := by
    rw [TauCeti.ContinuousCohomology.coeffMap_def]
    exact map_congr_of_hom_apply rfl _ _ (fun a ↦
      (ofDiscreteModulePair_hom_apply (R := ℤ) (ContinuousMonoidHom.id G : G →* G)
        f.toIntLinearMap hf a).trans
        (ofDiscreteModuleMap_hom_apply (R := ℤ) f.toIntLinearMap hf a).symm) 2
  exact (congrArg (fun F ↦ F.hom x) hmap.symm).trans h

private theorem explicitMap2_comp_eq_comp3
    {G₁ M₁ G₂ M₂ G₃ M₃ G₄ M₄ G₅ M₅ : Type}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [Group G₃] [TopologicalSpace G₃] [IsTopologicalGroup G₃]
    [Group G₄] [TopologicalSpace G₄] [IsTopologicalGroup G₄]
    [Group G₅] [TopologicalSpace G₅] [IsTopologicalGroup G₅]
    [AddCommGroup M₁] [TopologicalSpace M₁] [IsTopologicalAddGroup M₁]
    [DistribMulAction G₁ M₁] [ContinuousSMul G₁ M₁]
    [AddCommGroup M₂] [TopologicalSpace M₂] [IsTopologicalAddGroup M₂]
    [DistribMulAction G₂ M₂] [ContinuousSMul G₂ M₂]
    [AddCommGroup M₃] [TopologicalSpace M₃] [IsTopologicalAddGroup M₃]
    [DistribMulAction G₃ M₃] [ContinuousSMul G₃ M₃]
    [AddCommGroup M₄] [TopologicalSpace M₄] [IsTopologicalAddGroup M₄]
    [DistribMulAction G₄ M₄] [ContinuousSMul G₄ M₄]
    [AddCommGroup M₅] [TopologicalSpace M₅] [IsTopologicalAddGroup M₅]
    [DistribMulAction G₅ M₅] [ContinuousSMul G₅ M₅]
    (φ₁ : G₂ →ₜ* G₁) (f₁ : M₁ →+ M₂) (hf₁ : Continuous f₁)
    (heq₁ : ∀ g m, f₁ (φ₁ g • m) = g • f₁ m)
    (φ₂ : G₃ →ₜ* G₂) (f₂ : M₂ →+ M₃) (hf₂ : Continuous f₂)
    (heq₂ : ∀ g m, f₂ (φ₂ g • m) = g • f₂ m)
    (ψ₁ : G₄ →ₜ* G₁) (g₁ : M₁ →+ M₄) (hg₁ : Continuous g₁)
    (heqg₁ : ∀ g m, g₁ (ψ₁ g • m) = g • g₁ m)
    (ψ₂ : G₅ →ₜ* G₄) (g₂ : M₄ →+ M₅) (hg₂ : Continuous g₂)
    (heqg₂ : ∀ g m, g₂ (ψ₂ g • m) = g • g₂ m)
    (ψ₃ : G₃ →ₜ* G₅) (g₃ : M₅ →+ M₃) (hg₃ : Continuous g₃)
    (heqg₃ : ∀ g m, g₃ (ψ₃ g • m) = g • g₃ m)
    (hφ : ∀ g : G₃, φ₁ (φ₂ g) = ψ₁ (ψ₂ (ψ₃ g)))
    (hf : ∀ m : M₁, f₂ (f₁ m) = g₃ (g₂ (g₁ m)))
    (x : H2 G₁ M₁) :
    explicitMap2 G₂ M₂ G₃ M₃ φ₂ f₂ hf₂ heq₂
        (explicitMap2 G₁ M₁ G₂ M₂ φ₁ f₁ hf₁ heq₁ x) =
      explicitMap2 G₅ M₅ G₃ M₃ ψ₃ g₃ hg₃ heqg₃
        (explicitMap2 G₄ M₄ G₅ M₅ ψ₂ g₂ hg₂ heqg₂
          (explicitMap2 G₁ M₁ G₄ M₄ ψ₁ g₁ hg₁ heqg₁ x)) := by
  have hL := congrArg (fun F ↦ F x)
    (explicitMap2_comp G₁ M₁ G₂ M₂ φ₁ f₁ hf₁ heq₁ G₃ M₃ φ₂ f₂ hf₂ heq₂)
  have hR1 := congrArg (fun F ↦ F x)
    (explicitMap2_comp G₁ M₁ G₄ M₄ ψ₁ g₁ hg₁ heqg₁ G₅ M₅ ψ₂ g₂ hg₂ heqg₂)
  have hR2 := congrArg (fun F ↦ F x)
    (explicitMap2_comp G₁ M₁ G₅ M₅ (ψ₁.comp ψ₂) (g₂.comp g₁) (hg₂.comp hg₁)
      (fun g m ↦ (congrArg g₂ (heqg₁ (ψ₂ g) m)).trans (heqg₂ g (g₁ m))) G₃ M₃ ψ₃ g₃ hg₃ heqg₃)
  have hφ' : φ₁.comp φ₂ = (ψ₁.comp ψ₂).comp ψ₃ := ContinuousMonoidHom.ext hφ
  have hf' : f₂.comp f₁ = g₃.comp (g₂.comp g₁) := AddMonoidHom.ext hf
  exact hL.symm.trans ((congrArg (fun F ↦ F x) (explicitMap2_congr_of_eq G₁ M₁ G₃ M₃
    (φ₁.comp φ₂) ((ψ₁.comp ψ₂).comp ψ₃) (f₂.comp f₁) (g₃.comp (g₂.comp g₁))
    hφ' hf')).trans (hR2.trans (congrArg (explicitMap2 G₅ M₅ G₃ M₃ ψ₃ g₃ hg₃ heqg₃) hR1)))

private theorem realPlace_act_eq {F : Type} [Field F] [Algebra ℚ F]
    (iF : F →ₐ[ℚ] SeparableClosure ℚ) (v : InfinitePlace F)
    (eC : SeparableClosure v.Completion ≃+* ℂ) (ι : SeparableClosure ℚ →+* ℂ)
    (τ : SeparableClosure F →ₐ[F] SeparableClosure v.Completion)
    (hτ : ∀ y : SeparableClosure F, eC (τ y) = ι (separableClosureRingEquiv ℚ F iF y))
    (g : AbsoluteGaloisGroup v.Completion) (x : SeparableClosure ℚ) :
    ι ((absoluteGaloisGroupEquivFixingSubgroup ℚ F iF (absoluteGaloisGroupMap τ g)).1 x) =
      eC (g (eC.symm (ι x))) := by
  let y := (separableClosureRingEquiv ℚ F iF).symm x
  have hy : separableClosureRingEquiv ℚ F iF y = x :=
    (separableClosureRingEquiv ℚ F iF).apply_symm_apply x
  rw [absoluteGaloisGroupEquivFixingSubgroup_apply, ← hτ, absoluteGaloisGroupMap_commutes τ g y]
  congr 1
  congr 1
  apply eC.injective
  rw [eC.apply_symm_apply, hτ, hy]

private theorem exists_realPlace_tau_aux {F : Type} [Field F] [Algebra ℚ F]
    (iF : F →ₐ[ℚ] SeparableClosure ℚ) (v : InfinitePlace F) (hv : v.IsReal)
    (ι : SeparableClosure ℚ →+* ℂ) (hι : ∀ a : F, ι (iF a) = v.embedding a) :
    ∃ τ : SeparableClosure F →ₐ[F] SeparableClosure v.Completion,
      ∀ g : AbsoluteGaloisGroup v.Completion,
        (absoluteGaloisGroupEquivFixingSubgroup ℚ F iF (absoluteGaloisGroupMap τ g)).1 = 1 ∨
        (absoluteGaloisGroupEquivFixingSubgroup ℚ F iF (absoluteGaloisGroupMap τ g)).1 =
          sepComplexConj ι := by
  obtain ⟨eC, heC_alg, heC_gal⟩ := exists_realCompletion_sepClosure_equiv v hv
  let τRing : SeparableClosure F →+* SeparableClosure v.Completion :=
    eC.symm.toRingHom.comp (ι.comp (separableClosureRingEquiv ℚ F iF).toRingHom)
  let τ : SeparableClosure F →ₐ[F] SeparableClosure v.Completion :=
    { τRing with
      commutes' := fun a ↦ by
        apply eC.injective
        have h1 : eC (τRing (algebraMap F (SeparableClosure F) a)) = ι (iF a) := by
          change eC (eC.symm (ι (separableClosureRingEquiv ℚ F iF
            (algebraMap F (SeparableClosure F) a)))) = _
          rw [eC.apply_symm_apply, separableClosureRingEquiv_algebraMap]
        exact h1.trans ((hι a).trans (heC_alg a).symm) }
  refine ⟨τ, fun g ↦ ?_⟩
  have hact : ∀ x : SeparableClosure ℚ,
      ι ((absoluteGaloisGroupEquivFixingSubgroup ℚ F iF (absoluteGaloisGroupMap τ g)).1 x) =
        eC (g (eC.symm (ι x))) := fun x ↦
    realPlace_act_eq iF v eC ι τ (fun y ↦ eC.apply_symm_apply _) g x
  rcases heC_gal g with h1 | h2
  · exact Or.inl (AlgEquiv.ext fun x ↦ ι.injective ((hact x).trans (h1 (ι x))))
  · exact Or.inr (AlgEquiv.ext fun x ↦ ι.injective ((hact x).trans ((h2 (ι x)).trans (by
      rw [sepComplexConj_apply]; rfl))))

private theorem exists_realPlace_brBaseChange_tau
    {F : Type} [Field F] [Algebra ℚ F]
    (iF : F →ₐ[ℚ] SeparableClosure ℚ) (v : InfinitePlace F) (hv : v.IsReal)
    (ι : SeparableClosure ℚ →+* ℂ) (hι : ∀ a : F, ι (iF a) = v.embedding a) :
    ∃ (φ : AbsoluteGaloisGroup v.Completion →ₜ* AbsoluteGaloisGroup F)
      (f : UnitsCoeff F →+ UnitsCoeff v.Completion)
      (hf : ∀ g u, f (φ g • u) = g • f u),
      (∀ g : AbsoluteGaloisGroup v.Completion,
        (absoluteGaloisGroupEquivFixingSubgroup ℚ F iF (φ g)).1 = 1 ∨
        (absoluteGaloisGroupEquivFixingSubgroup ℚ F iF (φ g)).1 = sepComplexConj ι) ∧
      (∀ b : Br F, brBaseChange F v.Completion b =
        unitsRepH2Equiv v.Completion
          (explicitMap2 (AbsoluteGaloisGroup F) (UnitsCoeff F)
            (AbsoluteGaloisGroup v.Completion) (UnitsCoeff v.Completion)
            φ f continuous_of_discreteTopology hf ((unitsRepH2Equiv F).symm b))) := by
  obtain ⟨τ, hτ_cases⟩ := exists_realPlace_tau_aux iF v hv ι hι
  exact ⟨absoluteGaloisGroupMap τ, unitsCoeffBaseChange τ, unitsCoeffBaseChange_smul τ,
    hτ_cases, fun b ↦ brBaseChange_apply F v.Completion τ b⟩

private def explicitH2CompBr
    {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    (L : Type) [Field L]
    (φ : AbsoluteGaloisGroup L →ₜ* G) (f : M →+ UnitsCoeff L)
    (hf_cont : Continuous f) (hf_smul : ∀ g m, f (φ g • m) = g • f m) :
    continuousCohomology 2 (ofDiscreteModule ℤ G M) →+ Br L :=
  let _ : AddCommGroup (H2 G M) := QuotientAddGroup.Quotient.addCommGroup _
  let _ : AddCommGroup (H2 (AbsoluteGaloisGroup L) (UnitsCoeff L)) :=
    QuotientAddGroup.Quotient.addCommGroup _
  (unitsRepH2Equiv L).toAddMonoidHom.comp
    ((explicitMap2 G M (AbsoluteGaloisGroup L) (UnitsCoeff L) φ f hf_cont hf_smul).comp
      (explicitH2AddEquivContinuousCohomology G M).symm.toAddMonoidHom)

private theorem explicitH2CompBr_apply
    {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    (L : Type) [Field L]
    (φ : AbsoluteGaloisGroup L →ₜ* G) (f : M →+ UnitsCoeff L)
    (hf_cont : Continuous f) (hf_smul : ∀ g m, f (φ g • m) = g • f m)
    (x : continuousCohomology 2 (ofDiscreteModule ℤ G M)) :
    explicitH2CompBr L φ f hf_cont hf_smul x =
      unitsRepH2Equiv L (explicitMap2 G M (AbsoluteGaloisGroup L) (UnitsCoeff L) φ f hf_cont hf_smul
        ((explicitH2AddEquivContinuousCohomology G M).symm x)) :=
  rfl

private theorem exists_realPlace_phiK (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (v : InfinitePlace (q0FixedField 2 N U)) (hv : v.IsReal) :
    ∃ (φ : AbsoluteGaloisGroup v.Completion →ₜ* AbsoluteGaloisGroup (q0FixedField 2 N U))
      (f : UnitsCoeff (q0FixedField 2 N U) →+ UnitsCoeff v.Completion)
      (hf : ∀ g u, f (φ g • u) = g • f u)
      (φK : AbsoluteGaloisGroup v.Completion →ₜ* q0RealSubgroup 2 N U v hv),
      (∀ g, (φK g).1 = ((q0LiftProjHom 2 N U).comp (q0AbsGalEquivLift 2 N U :
        AbsoluteGaloisGroup (q0FixedField 2 N U) →ₜ*
          (q0LiftOpenSubgroup 2 N U).toSubgroup)) (φ g)) ∧
      (∀ b : Br (q0FixedField 2 N U), brBaseChange (q0FixedField 2 N U) v.Completion b =
        unitsRepH2Equiv v.Completion
          (explicitMap2 (AbsoluteGaloisGroup (q0FixedField 2 N U))
            (UnitsCoeff (q0FixedField 2 N U))
            (AbsoluteGaloisGroup v.Completion) (UnitsCoeff v.Completion)
            φ f continuous_of_discreteTopology hf
            ((unitsRepH2Equiv (q0FixedField 2 N U)).symm b))) := by
  have hEx := exists_realPlace_brBaseChange_tau
    (q0FixedField 2 N U).val v hv (q0RealPlaceLift 2 N U v) (q0RealPlaceLift_apply 2 N U v)
  refine hEx.elim fun φ h1 ↦ h1.elim fun f h2 ↦ h2.elim fun hf h3 ↦ ?_
  have hφ_cases := h3.1
  have hbr := h3.2
  let gToU : AbsoluteGaloisGroup (q0FixedField 2 N U) →ₜ* U.toSubgroup :=
    (q0LiftProjHom 2 N U).comp (q0AbsGalEquivLift 2 N U :
      AbsoluteGaloisGroup (q0FixedField 2 N U) →ₜ* (q0LiftOpenSubgroup 2 N U).toSubgroup)
  have hgMap_mem : ∀ g : AbsoluteGaloisGroup v.Completion, gToU (φ g) ∈ q0RealSubgroup 2 N U v hv :=
    fun g ↦ by
      have hcoe : (q0AbsGalEquivLift 2 N U (φ g)).1 =
          (absoluteGaloisGroupEquivFixingSubgroup ℚ (q0FixedField 2 N U)
            (q0FixedField 2 N U).val (φ g)).1 :=
        q0AbsGalEquivLift_coe_val 2 N U (φ g)
      rcases hφ_cases g with h1 | h2
      · have htriv : (q0AbsGalEquivLift 2 N U (φ g)).1 = 1 := hcoe.trans h1
        have hg1 : gToU (φ g) = 1 := Subtype.ext (by
          change (q0LiftProjHom 2 N U (q0AbsGalEquivLift 2 N U (φ g))).1 = 1
          rw [q0LiftProjHom_coe_val, htriv, QuotientGroup.mk_one])
        rw [hg1]
        exact (q0RealSubgroup 2 N U v hv).one_mem
      · have hconj : (q0AbsGalEquivLift 2 N U (φ g)).1 = sepComplexConj (q0RealPlaceLift 2 N U v) :=
          hcoe.trans h2
        have hgc : gToU (φ g) = q0RealConj 2 N U v hv := Subtype.ext (by
          change (q0LiftProjHom 2 N U (q0AbsGalEquivLift 2 N U (φ g))).1 =
            (q0RealConj 2 N U v hv).1
          rw [q0LiftProjHom_coe_val, hconj, q0RealConj_val])
        rw [hgc]
        exact Subgroup.mem_zpowers _
  have _ : Finite (AbsoluteGaloisGroup v.Completion) :=
    Nat.finite_of_card_ne_zero (by
      rw [NumberField.InfinitePlace.natCard_absoluteGaloisGroup_of_isReal v hv]
      omega)
  let φK : AbsoluteGaloisGroup v.Completion →ₜ* q0RealSubgroup 2 N U v hv :=
    { toFun := fun g ↦ ⟨gToU (φ g), hgMap_mem g⟩
      map_one' := Subtype.ext (by
        change gToU (φ 1) = 1
        rw [_root_.map_one φ, _root_.map_one gToU])
      map_mul' := fun a b ↦ Subtype.ext (by
        change gToU (φ (a * b)) = gToU (φ a) * gToU (φ b)
        rw [_root_.map_mul φ, _root_.map_mul gToU])
      continuous_toFun := continuous_of_discreteTopology }
  exact ⟨φ, f, hf, φK, fun _ ↦ rfl, hbr⟩

private theorem realPlace_h2_diagram_eq (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (v : InfinitePlace (q0FixedField 2 N U)) (hv : v.IsReal)
    [CompactSpace U.toSubgroup] [CompactSpace (q0RealSubgroup 2 N U v hv)]
    (φ : AbsoluteGaloisGroup v.Completion →ₜ* AbsoluteGaloisGroup (q0FixedField 2 N U))
    (f : UnitsCoeff (q0FixedField 2 N U) →+ UnitsCoeff v.Completion)
    (hf : ∀ g u, f (φ g • u) = g • f u)
    (φK : AbsoluteGaloisGroup v.Completion →ₜ* q0RealSubgroup 2 N U v hv)
    (hφK : ∀ g, (φK g).1 = ((q0LiftProjHom 2 N U).comp (q0AbsGalEquivLift 2 N U :
      AbsoluteGaloisGroup (q0FixedField 2 N U) →ₜ*
        (q0LiftOpenSubgroup 2 N U).toSubgroup)) (φ g))
    (rToU : q0RootsAddSubgroup 2 N →+ UnitsCoeff v.Completion)
    (hrToU_eq : ∀ m, rToU m = f (((unitsCoeffMap ℚ (q0FixedField 2 N U)
      (q0FixedField 2 N U).val).comp
      (((FixedPoints.addSubgroup (sepSRamifiedKer 2 N) (UnitsCoeff ℚ)).subtype).comp
        (q0SUnitsInclMap 2 N U).toAddMonoidHom))
      (((q0KummerShortExact 2 N).restrict U.toSubgroup).incl m)))
    (hrToU_smul : ∀ (g : AbsoluteGaloisGroup v.Completion) (r : q0RootsAddSubgroup 2 N),
      rToU (φK g • r) = g • rToU r)
    (x : continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup (q0RootsAddSubgroup 2 N))) :
    explicitMap2 (q0RealSubgroup 2 N U v hv) (q0RootsAddSubgroup 2 N)
        (AbsoluteGaloisGroup v.Completion) (UnitsCoeff v.Completion) φK rToU
        continuous_of_discreteTopology hrToU_smul
        ((explicitH2AddEquivContinuousCohomology (q0RealSubgroup 2 N U v hv)
          (q0RootsAddSubgroup 2 N)).symm
          (q0RealLocMap 2 N U (q0RootsAddSubgroup 2 N) 2 x ⟨v, hv⟩)) =
      explicitMap2 (AbsoluteGaloisGroup (q0FixedField 2 N U)) (UnitsCoeff (q0FixedField 2 N U))
        (AbsoluteGaloisGroup v.Completion) (UnitsCoeff v.Completion) φ f
        continuous_of_discreteTopology hf
        ((unitsRepH2Equiv (q0FixedField 2 N U)).symm
          (h2Q0SUnitsToBr 2 N U
            ((explicitH2AddEquivContinuousCohomology U.toSubgroup (q0SUnitsAddSubgroup 2 N)).symm
              ((TauCeti.ContinuousCohomology.coeffMap
                (ofDiscreteModuleMap
                  ((q0KummerShortExact 2 N).restrict U.toSubgroup).incl.toIntLinearMap
                  ((q0KummerShortExact 2 N).restrict U.toSubgroup).incl_equivariant)
                2).hom x)))) := by
  have hL1 := congrArg (explicitMap2 (q0RealSubgroup 2 N U v hv) (q0RootsAddSubgroup 2 N)
      (AbsoluteGaloisGroup v.Completion) (UnitsCoeff v.Completion) φK rToU
      continuous_of_discreteTopology hrToU_smul)
    ((congrArg (explicitH2AddEquivContinuousCohomology (q0RealSubgroup 2 N U v hv)
        (q0RootsAddSubgroup 2 N)).symm
        (q0RealLocMap_apply 2 N U (q0RootsAddSubgroup 2 N) 2 x ⟨v, hv⟩)).trans
      (explicitH2Equiv_symm_res (q0RealSubgroup 2 N U v hv) x))
  have hR1 := congrArg (explicitMap2 (AbsoluteGaloisGroup (q0FixedField 2 N U))
      (UnitsCoeff (q0FixedField 2 N U)) (AbsoluteGaloisGroup v.Completion)
      (UnitsCoeff v.Completion) φ f continuous_of_discreteTopology hf)
    ((unitsRepH2Equiv_symm_h2Q0SUnitsToBr 2 N U _).trans
      (congrArg (explicitMap2 U.toSubgroup (q0SUnitsAddSubgroup 2 N)
          (AbsoluteGaloisGroup (q0FixedField 2 N U)) (UnitsCoeff (q0FixedField 2 N U))
          ((q0LiftProjHom 2 N U).comp (q0AbsGalEquivLift 2 N U :
            AbsoluteGaloisGroup (q0FixedField 2 N U) →ₜ*
              (q0LiftOpenSubgroup 2 N U).toSubgroup))
          ((unitsCoeffMap ℚ (q0FixedField 2 N U) (q0FixedField 2 N U).val).comp
            (((FixedPoints.addSubgroup (sepSRamifiedKer 2 N) (UnitsCoeff ℚ)).subtype).comp
              (q0SUnitsInclMap 2 N U).toAddMonoidHom))
          continuous_of_discreteTopology (q0SUnitsToUnitsCoeff_smul 2 N U))
        (explicitH2Equiv_symm_coeffMap
          ((q0KummerShortExact 2 N).restrict U.toSubgroup).incl
          ((q0KummerShortExact 2 N).restrict U.toSubgroup).incl_equivariant x)))
  have hM := explicitMap2_comp_eq_comp3
    (ContinuousMonoidHom.subgroupSubtype (q0RealSubgroup 2 N U v hv)) (AddMonoidHom.id _)
    continuous_of_discreteTopology (fun _ _ ↦ rfl)
    φK rToU continuous_of_discreteTopology hrToU_smul
    (ContinuousMonoidHom.id U.toSubgroup)
    ((q0KummerShortExact 2 N).restrict U.toSubgroup).incl
    continuous_of_discreteTopology
    ((q0KummerShortExact 2 N).restrict U.toSubgroup).incl_equivariant
    ((q0LiftProjHom 2 N U).comp (q0AbsGalEquivLift 2 N U :
      AbsoluteGaloisGroup (q0FixedField 2 N U) →ₜ* (q0LiftOpenSubgroup 2 N U).toSubgroup))
    ((unitsCoeffMap ℚ (q0FixedField 2 N U) (q0FixedField 2 N U).val).comp
      (((FixedPoints.addSubgroup (sepSRamifiedKer 2 N) (UnitsCoeff ℚ)).subtype).comp
        (q0SUnitsInclMap 2 N U).toAddMonoidHom))
    continuous_of_discreteTopology (q0SUnitsToUnitsCoeff_smul 2 N U)
    φ f continuous_of_discreteTopology hf
    hφK hrToU_eq
    ((explicitH2AddEquivContinuousCohomology U.toSubgroup (q0RootsAddSubgroup 2 N)).symm x)
  exact hL1.trans (hM.trans hR1.symm)

private theorem exists_realPlace_factorization (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (v : InfinitePlace (q0FixedField 2 N U)) (hv : v.IsReal) :
    ∃ ψ : continuousCohomology 2
        (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v hv) (q0RootsAddSubgroup 2 N)) →+
        Br v.Completion,
      ∀ x : continuousCohomology 2
          (ofDiscreteModule ℤ U.toSubgroup (q0RootsAddSubgroup 2 N)),
        ψ (q0RealLocMap 2 N U (q0RootsAddSubgroup 2 N) 2 x ⟨v, hv⟩) = q0RealBrMap N U v x := by
  have hEx := exists_realPlace_phiK N U v hv
  refine hEx.elim fun φ h1 ↦ h1.elim fun f h2 ↦ h2.elim fun hf h3 ↦ h3.elim fun φK h4 ↦ ?_
  have hφK := h4.1
  have hbr := h4.2
  let sMap : q0SUnitsAddSubgroup 2 N →+ UnitsCoeff (q0FixedField 2 N U) :=
    (unitsCoeffMap ℚ (q0FixedField 2 N U) (q0FixedField 2 N U).val).comp
      (((FixedPoints.addSubgroup (sepSRamifiedKer 2 N) (UnitsCoeff ℚ)).subtype).comp
        (q0SUnitsInclMap 2 N U).toAddMonoidHom)
  let rToU : q0RootsAddSubgroup 2 N →+ UnitsCoeff v.Completion :=
    f.comp (sMap.comp ((q0KummerShortExact 2 N).restrict U.toSubgroup).incl)
  have hrToU_smul : ∀ (g : AbsoluteGaloisGroup v.Completion) (r : q0RootsAddSubgroup 2 N),
      rToU (φK g • r) = g • rToU r := fun g r ↦
    have h1 : ((q0KummerShortExact 2 N).restrict U.toSubgroup).incl (φK g • r) =
        ((q0LiftProjHom 2 N U).comp (q0AbsGalEquivLift 2 N U :
          AbsoluteGaloisGroup (q0FixedField 2 N U) →ₜ*
            (q0LiftOpenSubgroup 2 N U).toSubgroup)) (φ g) •
          ((q0KummerShortExact 2 N).restrict U.toSubgroup).incl r :=
      (((q0KummerShortExact 2 N).restrict U.toSubgroup).incl_equivariant (φK g).1 r).trans
        (congrArg (· • _) (hφK g))
    have h2 : sMap (((q0KummerShortExact 2 N).restrict U.toSubgroup).incl (φK g • r)) =
        φ g • sMap (((q0KummerShortExact 2 N).restrict U.toSubgroup).incl r) :=
      (congrArg sMap h1).trans
        (q0SUnitsToUnitsCoeff_smul 2 N U (φ g)
          (((q0KummerShortExact 2 N).restrict U.toSubgroup).incl r))
    (congrArg f h2).trans
      (hf g (sMap (((q0KummerShortExact 2 N).restrict U.toSubgroup).incl r)))
  have _ : CompactSpace (q0RealSubgroup 2 N U v hv) :=
    isCompact_iff_compactSpace.mp (isClosed_q0RealSubgroup 2 N U v hv).isCompact
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  refine ⟨explicitH2CompBr v.Completion φK rToU continuous_of_discreteTopology hrToU_smul,
    fun x ↦ ?_⟩
  refine (explicitH2CompBr_apply v.Completion φK rToU continuous_of_discreteTopology
    hrToU_smul _).trans ?_
  have hR := (q0RealBrMap_apply N U v x).trans (hbr _)
  exact (congrArg (unitsRepH2Equiv v.Completion)
    (realPlace_h2_diagram_eq N U v hv φ f hf φK hφK rToU (fun _ ↦ rfl) hrToU_smul x)).trans
    hR.symm

private theorem exists_preimage_incl_H2_of_two_nsmul_zero
    {G A B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B]
    (S : DiscreteShortExact G A B B) (hproj : ∀ b : B, S.proj b = 2 • b)
    (x : H2 G B) (hx : 2 • x = 0) :
    ∃ z : continuousCohomology 2 (ofDiscreteModule ℤ G A),
      (explicitH2AddEquivContinuousCohomology G B).symm
        ((TauCeti.ContinuousCohomology.coeffMap
          (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) 2).hom z) = x := by
  let e := explicitH2AddEquivContinuousCohomology G B
  have h2e : 2 • e x = 0 := by rw [← _root_.map_nsmul, hx, _root_.map_zero]
  have hproj2 := coeffMap_nsmul_eq 2 S.proj S.proj_equivariant hproj 2 (e x)
  obtain ⟨z, hz⟩ := (S.longExact_exact₂ 2 (e x)).mp (hproj2.trans h2e)
  exact ⟨z, (congrArg e.symm hz).trans (e.symm_apply_apply x)⟩

private theorem exists_h2_q0Roots_brReal (N : ℕ) (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (y : ∀ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal}, Br v.1.Completion) :
    ∃ z : continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup (q0RootsAddSubgroup 2 N)),
      ∀ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal},
        q0RealBrMap N U v.1 z = y v := by
  have hgInf : ∀ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal},
      infiniteInvMap v.1 (y v) ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (2 : ℤ) := fun v ↦ by
    have hmem : infiniteInvMap v.1 (y v) ∈ Set.range (infiniteInvMap v.1) := ⟨y v, rfl⟩
    rw [range_infiniteInvMap_of_isReal v.1 v.2] at hmem
    exact hmem
  refine (exists_sBrauerTwoTorsion_of_realInv N hN U
    (fun v ↦ infiniteInvMap v.1 (y v)) hgInf).elim fun bs hbs ↦ ?_
  let xH2 := (h2Q0SUnitsTorsionEquivSBrauer 2 N hN U 1).symm bs
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  have h2x : 2 • xH2.1 = 0 := two_nsmul_eq_zero_of_mem_torsionBy_pow_one xH2
  have hEX := exists_preimage_incl_H2_of_two_nsmul_zero
    ((q0KummerShortExact 2 N).restrict U.toSubgroup)
    (fun u ↦ by
      rw [DiscreteShortExact.restrict_proj, q0KummerShortExact_proj]
      rfl)
    xH2.1 h2x
  refine hEX.elim fun z hz ↦ ⟨z, fun v ↦ ?_⟩
  have hbr : q0RealBrMap N U v.1 z =
      brBaseChange (q0FixedField 2 N U) v.1.Completion (h2Q0SUnitsToBr 2 N U xH2.1) :=
    (q0RealBrMap_apply N U v.1 z).trans
      (congrArg (brBaseChange (q0FixedField 2 N U) v.1.Completion)
        (congrArg (h2Q0SUnitsToBr 2 N U) hz))
  refine hbr.trans ?_
  rw [← coe_h2Q0SUnitsTorsionEquivSBrauer_apply 2 N hN U 1 xH2,
    (h2Q0SUnitsTorsionEquivSBrauer 2 N hN U 1).apply_symm_apply]
  apply infiniteInvMap_injective v.1
  rw [← infiniteInvAt_apply]
  exact hbs v

/-- Surjectivity of `loc_∞^2(U, μ₂) : H²(U, μ₂) → ∏_{v real} H²(C_{2, v}, μ₂)`. -/
theorem surjective_q0RealLocMap_two_q0Roots (N : ℕ) (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N)) :
    Surjective (q0RealLocMap 2 N U (q0RootsAddSubgroup 2 N) 2) := by
  classical
  choose ψ hψ using fun v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal} ↦
    exists_realPlace_factorization N U v.1 v.2
  let Ψ : (∀ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal},
      continuousCohomology 2 (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2)
        (q0RootsAddSubgroup 2 N))) →+
      (∀ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal}, Br v.1.Completion) :=
    { toFun := fun f v ↦ ψ v (f v)
      map_zero' := funext fun v ↦ _root_.map_zero (ψ v)
      map_add' := fun a b ↦ funext fun v ↦ _root_.map_add (ψ v) (a v) (b v) }
  have hcomp_surj : Surjective (Ψ.comp (q0RealLocMap 2 N U (q0RootsAddSubgroup 2 N) 2)) := fun y ↦
    (exists_h2_q0Roots_brReal N hN U y).elim fun z hz ↦ ⟨z, funext fun v ↦ (hψ v z).trans (hz v)⟩
  have hΨ_surj : Surjective Ψ := fun y ↦ (hcomp_surj y).elim fun x hx ↦ ⟨_, hx⟩
  have hcard_dom : Nat.card (∀ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal},
      continuousCohomology 2 (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2)
        (q0RootsAddSubgroup 2 N))) =
      2 ^ Fintype.card {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal} := by
    have hfin : ∀ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal},
        Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2)
          (q0RootsAddSubgroup 2 N))) = 2 := fun v ↦ by
      have _ : Finite (q0RealSubgroup 2 N U v.1 v.2) := finite_q0RealSubgroup 2 N U v.1 v.2
      have _ : CompactSpace (q0RealSubgroup 2 N U v.1 v.2) :=
        isCompact_iff_compactSpace.mp (isClosed_q0RealSubgroup 2 N U v.1 v.2).isCompact
      exact natCard_c2_succ_eq_two ⟨q0RealConj 2 N U v.1 v.2, Subgroup.mem_zpowers _⟩
        (Subtype.ext (q0RealConj_mul_self 2 N U v.1 v.2))
        (fun h ↦ q0RealConj_ne_one 2 N U v.1 v.2 (congrArg Subtype.val h))
        (eq_one_or_gen_q0RealSubgroup 2 N U v.1 v.2)
        (fun g r ↦ q0Roots_two_smul_trivial N g.1.1 r)
        (natCard_q0RootsAddSubgroup 2 N) 1
    rw [Nat.card_pi]
    simp [hfin]
  have hcard_cod : Nat.card (∀ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal},
      Br v.1.Completion) =
      2 ^ Fintype.card {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal} := by
    have hbr : ∀ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal},
        Nat.card (Br v.1.Completion) = 2 := by
      intro v
      let eR : Br v.1.Completion ≃+ Br ℝ :=
        brCongr (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal v.2)
      rw [Nat.card_congr (eR.trans realInvEquiv).toEquiv, Nat.card_zmod]
    rw [Nat.card_pi]
    simp [hbr]
  have _ : Finite (∀ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal},
      continuousCohomology 2 (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2)
        (q0RootsAddSubgroup 2 N))) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_dom]; positivity)
  have _ : Finite (∀ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal},
      Br v.1.Completion) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_cod]; positivity)
  have hΨ_bij : Bijective Ψ :=
    bijective_of_surjective_of_natCard_eq Ψ hΨ_surj (hcard_dom.trans hcard_cod.symm)
  intro y
  exact (hcomp_surj (Ψ y)).elim fun x hx ↦ ⟨x, hΨ_bij.1 hx⟩

private theorem index_bot_q0RealSubgroup (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (v : InfinitePlace (q0FixedField 2 N U)) (hv : v.IsReal) :
    (⊥ : Subgroup (q0RealSubgroup 2 N U v hv)).index = 2 := by
  rw [Subgroup.index_bot]
  let eB : Bool ≃ q0RealSubgroup 2 N U v hv :=
    Equiv.ofBijective (fun b ↦ if b then ⟨q0RealConj 2 N U v hv,
        Subgroup.mem_zpowers _⟩ else 1)
      ⟨fun a b h ↦ by
        cases a <;> cases b
        · rfl
        · exact absurd h.symm (fun h' ↦ q0RealConj_ne_one 2 N U v hv
            (congrArg Subtype.val h'))
        · exact absurd h (fun h' ↦ q0RealConj_ne_one 2 N U v hv
            (congrArg Subtype.val h'))
        · rfl,
       fun g ↦ by
        rcases eq_one_or_gen_q0RealSubgroup 2 N U v hv g with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩⟩
  rw [← Nat.card_congr eB, Nat.card_eq_fintype_card, Fintype.card_bool]

private theorem isOpen_bot_q0RealSubgroup (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (v : InfinitePlace (q0FixedField 2 N U)) (hv : v.IsReal) :
    IsOpen ((⊥ : Subgroup (q0RealSubgroup 2 N U v hv)) : Set (q0RealSubgroup 2 N U v hv)) := by
  have _ : Finite (q0RealSubgroup 2 N U v hv) := finite_q0RealSubgroup 2 N U v hv
  rw [← isClosed_compl_iff]
  exact Set.Finite.isClosed (Set.toFinite _)

private theorem res_indexTwo_delta
    {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
    [ContinuousSMul G M]
    (Uplus K : Subgroup G) [CompactSpace K] [Uplus.FiniteIndex] [(⊥ : Subgroup K).FiniteIndex]
    (hUplus_idx : Uplus.index = 2) (hUplus_open : IsOpen (Uplus : Set G))
    (hbot_idx : (⊥ : Subgroup K).index = 2) (hbot_open : IsOpen ((⊥ : Subgroup K) : Set K))
    (h2M : ∀ m : M, 2 • m = 0) (c : K) (hcU : c.1 ∉ Uplus) (hcK : c ∉ (⊥ : Subgroup K))
    (n : ℕ) (x : continuousCohomology n (ofDiscreteModule ℤ G M)) :
    (TauCeti.ContinuousCohomology.res K (ofDiscreteModule ℤ G M) (n + 1) ≫
        eqToHom (congrArg (continuousCohomology (n + 1)) (res_ofDiscreteModule (R := ℤ) K))).hom
      (((DiscreteCoind.indexTwoShortExact G Uplus M hUplus_idx hUplus_open h2M).delta n).hom x) =
      ((DiscreteCoind.indexTwoShortExact K ⊥ M hbot_idx hbot_open h2M).delta n).hom
        ((TauCeti.ContinuousCohomology.res K (ofDiscreteModule ℤ G M) n ≫
            eqToHom (congrArg (continuousCohomology n)
              (res_ofDiscreteModule (R := ℤ) K))).hom x) := by
  let S_U := DiscreteCoind.indexTwoShortExact G Uplus M hUplus_idx hUplus_open h2M
  let T_v := DiscreteCoind.indexTwoShortExact K ⊥ M hbot_idx hbot_open h2M
  let resCoind : DiscreteCoind G Uplus M →+ DiscreteCoind K ⊥ M :=
    { toFun := fun Φ ↦ DiscreteCoind.mk K ⊥ M (fun k ↦ Φ k.1)
        (Φ.isLocallyConstant.comp_continuous continuous_subtype_val) (fun u k ↦ by
          rw [Subsingleton.elim u 1, one_smul, OneMemClass.coe_one, one_mul])
      map_zero' := DiscreteCoind.ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ DiscreteCoind.ext fun _ ↦ rfl }
  have hresCoind_smul : ∀ (k : K) (Φ : DiscreteCoind G Uplus M),
      resCoind (k.1 • Φ) = k • resCoind Φ := fun _ _ ↦ DiscreteCoind.ext fun _ ↦ rfl
  have hnat := S_U.delta_map T_v (ContinuousMonoidHom.subgroupSubtype K)
    (AddMonoidHom.id M) resCoind (AddMonoidHom.id M)
    (fun _ _ ↦ rfl) hresCoind_smul (fun _ _ ↦ rfl)
    (fun r ↦ DiscreteCoind.ext fun k ↦ by
      rw [DiscreteCoind.indexTwoShortExact_incl, DiscreteCoind.indexTwoShortExact_incl]
      change (DiscreteCoind.unit G Uplus M r) k.1 = (DiscreteCoind.unit K ⊥ M r) k
      rw [DiscreteCoind.unit_apply, DiscreteCoind.unit_apply]
      rfl)
    (fun Φ ↦ by
      rw [DiscreteCoind.indexTwoShortExact_proj, DiscreteCoind.indexTwoShortExact_proj]
      change DiscreteCoind.trace G Uplus M Φ = DiscreteCoind.trace K ⊥ M (resCoind Φ)
      rw [DiscreteCoind.trace_eq_add_of_index_two hUplus_idx hcU,
        DiscreteCoind.trace_eq_add_of_index_two hbot_idx hcK]
      rfl) n
  have hres : ∀ (m : ℕ),
      _root_.ContinuousCohomology.map (ContinuousMonoidHom.subgroupSubtype K)
        (ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype K : K →* G)
          (AddMonoidHom.id M).toIntLinearMap (fun _ _ ↦ rfl)) m =
      TauCeti.ContinuousCohomology.res K (ofDiscreteModule ℤ G M) m ≫
        eqToHom (congrArg (continuousCohomology m) (res_ofDiscreteModule (R := ℤ) (M := M) K)) := by
    intro m
    rw [TauCeti.ContinuousCohomology.res_def]
    have heq : eqToHom (congrArg (continuousCohomology m)
          (res_ofDiscreteModule (R := ℤ) (M := M) K)) =
        _root_.ContinuousCohomology.map (ContinuousMonoidHom.id K)
          (eqToHom (res_ofDiscreteModule (R := ℤ) (M := M) K)) m := by
      have h1 := eqToHom_map (continuousCohomologyFunctor ℤ K m)
        (res_ofDiscreteModule (R := ℤ) (M := M) K)
      rw [continuousCohomologyFunctor_map, TauCeti.ContinuousCohomology.coeffMap_def] at h1
      exact h1.symm
    have hpair : ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype K : K →* G)
        (AddMonoidHom.id M).toIntLinearMap (fun _ _ ↦ rfl) =
        eqToHom (res_ofDiscreteModule (R := ℤ) (M := M) K) := by
      refine TopRep.hom_ext (DFunLike.ext _ _ fun (r : M) ↦ ?_)
      exact ofDiscreteModulePair_hom_apply _ _ _ r
    have hcomp := _root_.ContinuousCohomology.map_comp
      (X := ofDiscreteModule ℤ G M)
      (Y := TopRep.res (K.subtype : K →* G) (ofDiscreteModule ℤ G M))
      (Z := ofDiscreteModule ℤ K M)
      (ContinuousMonoidHom.subgroupSubtype K) (ContinuousMonoidHom.id K)
      (𝟙 _) (eqToHom (res_ofDiscreteModule (R := ℤ) (M := M) K)) m
    rw [heq]
    exact (map_congr (ContinuousMonoidHom.ext fun _ ↦ rfl) (heq_of_eq hpair) m).trans hcomp
  rw [hres (n + 1), hres n] at hnat
  have hnat' := congrArg (fun φ ↦ φ.hom x) hnat
  simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at hnat'
  exact hnat'

private theorem bijective_indexTwo_delta
    {K M : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction K M]
    [ContinuousSMul K M] [(⊥ : Subgroup K).FiniteIndex]
    (hbot_idx : (⊥ : Subgroup K).index = 2) (hbot_open : IsOpen ((⊥ : Subgroup K) : Set K))
    (h2M : ∀ m : M, 2 • m = 0) (m : ℕ) (hm : 1 ≤ m) :
    Bijective
      ((DiscreteCoind.indexTwoShortExact K ⊥ M hbot_idx hbot_open h2M).delta m).hom := by
  rcases m with _ | n
  · omega
  · let T_v := DiscreteCoind.indexTwoShortExact K ⊥ M hbot_idx hbot_open h2M
    have hs1 : Subsingleton (continuousCohomology (n + 1)
        (ofDiscreteModule ℤ K (DiscreteCoind K ⊥ M))) :=
      subsingleton_continuousCohomology_discreteCoind_bot_int K M n
    have hs2 : Subsingleton (continuousCohomology (n + 2)
        (ofDiscreteModule ℤ K (DiscreteCoind K ⊥ M))) :=
      subsingleton_continuousCohomology_discreteCoind_bot_int K M (n + 1)
    refine ⟨(injective_iff_map_eq_zero (T_v.delta (n + 1)).hom.toAddMonoidHom).mpr fun a ha ↦ ?_,
      fun b ↦ (T_v.longExact_exact₁ (n + 1) b).mp (hs2.elim _ 0)⟩
    obtain ⟨y, rfl⟩ := (T_v.longExact_exact₃ (n + 1) a).mp ha
    rw [hs1.elim y 0, _root_.map_zero]

private theorem index_subgroupOf_q0Plus (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (hUplus : ¬ U ≤ q0PlusOpenSubgroup 2 N) :
    ((q0PlusOpenSubgroup 2 N).toSubgroup.subgroupOf U.toSubgroup).index = 2 := by
  let Uplus : Subgroup U.toSubgroup := (q0PlusOpenSubgroup 2 N).toSubgroup.subgroupOf U.toSubgroup
  have h2 : (q0PlusOpenSubgroup 2 N).toSubgroup.index = 2 := by
    rw [index_q0PlusOpenSubgroup 2 N, padicUnitsDepth_two,
      Nat.totient_prime_pow Nat.prime_two (by omega)]
    norm_num
  let φ : U.toSubgroup ⧸ Uplus →
      (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N) ⧸
        (q0PlusOpenSubgroup 2 N).toSubgroup :=
    QuotientGroup.map Uplus (q0PlusOpenSubgroup 2 N).toSubgroup U.toSubgroup.subtype (fun _ h ↦ h)
  have hφ_inj : Injective φ := by
    intro a b hab
    induction a using QuotientGroup.induction_on with
    | H x =>
      induction b using QuotientGroup.induction_on with
      | H y =>
        change QuotientGroup.mk (U.toSubgroup.subtype x) =
          QuotientGroup.mk (U.toSubgroup.subtype y) at hab
        rw [QuotientGroup.eq] at hab ⊢
        exact hab
  have hfin_cod : Finite ((TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N) ⧸
      (q0PlusOpenSubgroup 2 N).toSubgroup) :=
    Nat.finite_of_card_ne_zero (by rw [← Subgroup.index_eq_card, h2]; omega)
  have _ : Finite (U.toSubgroup ⧸ Uplus) := Finite.of_injective φ hφ_inj
  have hle : Uplus.index ≤ 2 := by
    have hcard : Nat.card (U.toSubgroup ⧸ Uplus) ≤
        Nat.card ((TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N) ⧸
          (q0PlusOpenSubgroup 2 N).toSubgroup) :=
      Nat.card_le_card_of_injective φ hφ_inj
    rwa [← Subgroup.index_eq_card, ← Subgroup.index_eq_card, h2] at hcard
  have hne1 : Uplus.index ≠ 1 := fun h1 ↦ hUplus (fun u hu ↦ by
    have htop : Uplus = ⊤ := Subgroup.index_eq_one.mp h1
    have : (⟨u, hu⟩ : U.toSubgroup) ∈ Uplus := htop ▸ Subgroup.mem_top _
    exact this)
  have hpos : 0 < Uplus.index := by
    have _ : Uplus.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hne0 : Uplus.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    omega
  exact show Uplus.index = 2 by omega

private theorem bijective_q0RealLocMap_three_q0Roots (N : ℕ) (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (hUplus : ¬ U ≤ q0PlusOpenSubgroup 2 N) :
    Bijective (q0RealLocMap 2 N U (q0RootsAddSubgroup 2 N) 3) := by
  classical
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  let Uplus : Subgroup U.toSubgroup := (q0PlusOpenSubgroup 2 N).toSubgroup.subgroupOf U.toSubgroup
  have hUplus_open : IsOpen (Uplus : Set U.toSubgroup) :=
    (q0PlusOpenSubgroup 2 N).isOpen.preimage continuous_subtype_val
  have hUplus_idx : Uplus.index = 2 := index_subgroupOf_q0Plus N U hUplus
  have _ : Uplus.FiniteIndex := ⟨by omega⟩
  let S_U := DiscreteCoind.indexTwoShortExact U.toSubgroup Uplus (q0RootsAddSubgroup 2 N)
    hUplus_idx hUplus_open (q0Roots_two_nsmul_eq_zero N)
  have hsurj3 : Surjective (q0RealLocMap 2 N U (q0RootsAddSubgroup 2 N) 3) := by
    intro y
    have hsurj_v : ∀ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal},
        ∃ a : continuousCohomology 2 (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2)
          (q0RootsAddSubgroup 2 N)),
          have _ : CompactSpace (q0RealSubgroup 2 N U v.1 v.2) :=
            isCompact_iff_compactSpace.mp (isClosed_q0RealSubgroup 2 N U v.1 v.2).isCompact
          have _ : (⊥ : Subgroup (q0RealSubgroup 2 N U v.1 v.2)).FiniteIndex :=
            ⟨by rw [index_bot_q0RealSubgroup N U v.1 v.2]; omega⟩
          ((DiscreteCoind.indexTwoShortExact (q0RealSubgroup 2 N U v.1 v.2) ⊥
            (q0RootsAddSubgroup 2 N) (index_bot_q0RealSubgroup N U v.1 v.2)
            (isOpen_bot_q0RealSubgroup N U v.1 v.2)
            (q0Roots_two_nsmul_eq_zero N)).delta 2).hom a = y v := fun v ↦ by
      have _ : CompactSpace (q0RealSubgroup 2 N U v.1 v.2) :=
        isCompact_iff_compactSpace.mp (isClosed_q0RealSubgroup 2 N U v.1 v.2).isCompact
      have _ : (⊥ : Subgroup (q0RealSubgroup 2 N U v.1 v.2)).FiniteIndex :=
        ⟨by rw [index_bot_q0RealSubgroup N U v.1 v.2]; omega⟩
      exact (bijective_indexTwo_delta (K := q0RealSubgroup 2 N U v.1 v.2)
        (M := q0RootsAddSubgroup 2 N) (index_bot_q0RealSubgroup N U v.1 v.2)
        (isOpen_bot_q0RealSubgroup N U v.1 v.2) (q0Roots_two_nsmul_eq_zero N) 2 (by omega)).2 (y v)
    choose y2 hy2 using hsurj_v
    refine (surjective_q0RealLocMap_two_q0Roots N hN U y2).elim fun x2 hx2 ↦
      ⟨(S_U.delta 2).hom x2, funext fun v ↦ ?_⟩
    have _ : CompactSpace (q0RealSubgroup 2 N U v.1 v.2) :=
      isCompact_iff_compactSpace.mp (isClosed_q0RealSubgroup 2 N U v.1 v.2).isCompact
    have _ : (⊥ : Subgroup (q0RealSubgroup 2 N U v.1 v.2)).FiniteIndex :=
      ⟨by rw [index_bot_q0RealSubgroup N U v.1 v.2]; omega⟩
    have hcomm := res_indexTwo_delta Uplus (q0RealSubgroup 2 N U v.1 v.2)
      hUplus_idx hUplus_open (index_bot_q0RealSubgroup N U v.1 v.2)
      (isOpen_bot_q0RealSubgroup N U v.1 v.2) (q0Roots_two_nsmul_eq_zero N)
      ⟨q0RealConj 2 N U v.1 v.2, Subgroup.mem_zpowers _⟩
      (q0RealConj_not_mem_q0PlusOpenSubgroup 2 N U v.1 v.2)
      (fun h ↦ q0RealConj_ne_one 2 N U v.1 v.2 (congrArg Subtype.val (Subgroup.mem_bot.mp h)))
      2 x2
    rw [q0RealLocMap_apply]
    exact hcomm.trans ((congrArg _ ((q0RealLocMap_apply 2 N U _ 2 x2 v).symm.trans
      (congrFun hx2 v))).trans (hy2 v))
  have hcard_dom : Nat.card (continuousCohomology 3
      (ofDiscreteModule ℤ U.toSubgroup (q0RootsAddSubgroup 2 N))) =
      2 ^ Fintype.card {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal} :=
    natCard_h3_q0Roots_two N hN U
  have hcard_cod : Nat.card (∀ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal},
      continuousCohomology 3 (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2)
        (q0RootsAddSubgroup 2 N))) =
      2 ^ Fintype.card {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal} := by
    have hfin : ∀ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal},
        Nat.card (continuousCohomology 3 (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2)
          (q0RootsAddSubgroup 2 N))) = 2 := fun v ↦ by
      have _ : Finite (q0RealSubgroup 2 N U v.1 v.2) := finite_q0RealSubgroup 2 N U v.1 v.2
      have _ : CompactSpace (q0RealSubgroup 2 N U v.1 v.2) :=
        isCompact_iff_compactSpace.mp (isClosed_q0RealSubgroup 2 N U v.1 v.2).isCompact
      exact natCard_c2_succ_eq_two ⟨q0RealConj 2 N U v.1 v.2, Subgroup.mem_zpowers _⟩
        (Subtype.ext (q0RealConj_mul_self 2 N U v.1 v.2))
        (fun h ↦ q0RealConj_ne_one 2 N U v.1 v.2 (congrArg Subtype.val h))
        (eq_one_or_gen_q0RealSubgroup 2 N U v.1 v.2)
        (fun g r ↦ q0Roots_two_smul_trivial N g.1.1 r)
        (natCard_q0RootsAddSubgroup 2 N) 2
    rw [Nat.card_pi]
    simp [hfin]
  have _ : Finite (continuousCohomology 3
      (ofDiscreteModule ℤ U.toSubgroup (q0RootsAddSubgroup 2 N))) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_dom]; positivity)
  have _ : Finite (∀ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal},
      continuousCohomology 3 (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2)
        (q0RootsAddSubgroup 2 N))) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_cod]; positivity)
  exact bijective_of_surjective_of_natCard_eq _ hsurj3 (hcard_dom.trans hcard_cod.symm)

private theorem bijective_indexTwo_delta_of_cd_le_two
    {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
    [ContinuousSMul G M]
    (Uplus : Subgroup G) [Uplus.FiniteIndex]
    (hUplus_idx : Uplus.index = 2) (hUplus_open : IsOpen (Uplus : Set G))
    (h2M : ∀ m : M, 2 • m = 0)
    (hUplus_cd : cohomologicalDimensionAt.{0} 2 Uplus ≤ 2)
    (hM2 : IsAddPGroup 2 M) (m : ℕ) (hm : 3 ≤ m) :
    Bijective
      ((DiscreteCoind.indexTwoShortExact G Uplus M hUplus_idx hUplus_open h2M).delta m).hom := by
  have _ : CompactSpace Uplus :=
    isCompact_iff_compactSpace.mp (Uplus.isClosed_of_isOpen hUplus_open).isCompact
  have _ : TotallyDisconnectedSpace Uplus := Subtype.totallyDisconnectedSpace
  have hcd1 : Subsingleton (continuousCohomology m (ofDiscreteModule ℤ Uplus M)) :=
    (cohomologicalDimensionLE_iff.mp ((cohomologicalDimensionAt_le_iff 2 Uplus 2).mp hUplus_cd))
      M hM2 m (by omega)
  have hcd2 : Subsingleton (continuousCohomology (m + 1) (ofDiscreteModule ℤ Uplus M)) :=
    (cohomologicalDimensionLE_iff.mp ((cohomologicalDimensionAt_le_iff 2 Uplus 2).mp hUplus_cd))
      M hM2 (m + 1) (by omega)
  have hex1 := exact_corestriction_delta_of_index_two Uplus hUplus_open M hUplus_idx h2M m
  have hex2 := exact_delta_res_of_index_two Uplus hUplus_open M hUplus_idx h2M m
  let S_U := DiscreteCoind.indexTwoShortExact G Uplus M hUplus_idx hUplus_open h2M
  refine ⟨(injective_iff_map_eq_zero (S_U.delta m).hom.toAddMonoidHom).mpr fun a ha ↦ ?_,
    fun b ↦ ?_⟩
  · obtain ⟨y, hy⟩ := (hex1 a).mp ha
    rw [hcd1.elim y 0, _root_.map_zero] at hy
    exact hy.symm
  · have hres_sub : Subsingleton (continuousCohomology (m + 1)
        (TopRep.res Uplus.subtype (ofDiscreteModule ℤ G M))) := by
      rw [res_ofDiscreteModule]
      exact hcd2
    exact (hex2 b).mp (hres_sub.elim _ 0)

private theorem bijective_q0RealLocMap_add_three_q0Roots (N : ℕ) (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (hUplus : ¬ U ≤ q0PlusOpenSubgroup 2 N) (k : ℕ) :
    Bijective (q0RealLocMap 2 N U (q0RootsAddSubgroup 2 N) (3 + k)) := by
  classical
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  have _ : TotallyDisconnectedSpace U.toSubgroup := Subtype.totallyDisconnectedSpace
  let Uplus : Subgroup U.toSubgroup := (q0PlusOpenSubgroup 2 N).toSubgroup.subgroupOf U.toSubgroup
  have hUplus_open : IsOpen (Uplus : Set U.toSubgroup) :=
    (q0PlusOpenSubgroup 2 N).isOpen.preimage continuous_subtype_val
  have hUplus_idx : Uplus.index = 2 := index_subgroupOf_q0Plus N U hUplus
  have _ : Uplus.FiniteIndex := ⟨by omega⟩
  let S_U := DiscreteCoind.indexTwoShortExact U.toSubgroup Uplus (q0RootsAddSubgroup 2 N)
    hUplus_idx hUplus_open (q0Roots_two_nsmul_eq_zero N)
  have hUplus_cd : cohomologicalDimensionAt.{0} 2 Uplus ≤ 2 := by
    let W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N) :=
      U ⊓ q0PlusOpenSubgroup 2 N
    let eW : Uplus ≃ₜ* W.toSubgroup :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, w.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    rw [cohomologicalDimensionAt_congr eW]
    exact cohomologicalDimensionAt_q0OpenSubgroup_le_two 2 N hN W (Or.inl inf_le_right)
  have hR2 : IsAddPGroup 2 (q0RootsAddSubgroup 2 N) := fun r ↦
    ⟨1, by rw [pow_one]; exact q0Roots_two_nsmul_eq_zero N r⟩
  induction k with
  | zero => exact bijective_q0RealLocMap_three_q0Roots N hN U hUplus
  | succ k ih =>
    have hdelta_U_bij := bijective_indexTwo_delta_of_cd_le_two Uplus hUplus_idx hUplus_open
      (q0Roots_two_nsmul_eq_zero N) hUplus_cd hR2 (3 + k) (by omega)
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · refine (hdelta_U_bij.2 a).elim fun a' ha' ↦ (hdelta_U_bij.2 b).elim fun b' hb' ↦ ?_
      rw [← ha', ← hb'] at hab ⊢
      refine congrArg (S_U.delta (3 + k)).hom (ih.1 (funext fun v ↦ ?_))
      have _ : CompactSpace (q0RealSubgroup 2 N U v.1 v.2) :=
        isCompact_iff_compactSpace.mp (isClosed_q0RealSubgroup 2 N U v.1 v.2).isCompact
      have _ : (⊥ : Subgroup (q0RealSubgroup 2 N U v.1 v.2)).FiniteIndex :=
        ⟨by rw [index_bot_q0RealSubgroup N U v.1 v.2]; omega⟩
      have hcommA := res_indexTwo_delta Uplus (q0RealSubgroup 2 N U v.1 v.2)
        hUplus_idx hUplus_open (index_bot_q0RealSubgroup N U v.1 v.2)
        (isOpen_bot_q0RealSubgroup N U v.1 v.2) (q0Roots_two_nsmul_eq_zero N)
        ⟨q0RealConj 2 N U v.1 v.2, Subgroup.mem_zpowers _⟩
        (q0RealConj_not_mem_q0PlusOpenSubgroup 2 N U v.1 v.2)
        (fun h ↦ q0RealConj_ne_one 2 N U v.1 v.2 (congrArg Subtype.val (Subgroup.mem_bot.mp h)))
        (3 + k) a'
      have hcommB := res_indexTwo_delta Uplus (q0RealSubgroup 2 N U v.1 v.2)
        hUplus_idx hUplus_open (index_bot_q0RealSubgroup N U v.1 v.2)
        (isOpen_bot_q0RealSubgroup N U v.1 v.2) (q0Roots_two_nsmul_eq_zero N)
        ⟨q0RealConj 2 N U v.1 v.2, Subgroup.mem_zpowers _⟩
        (q0RealConj_not_mem_q0PlusOpenSubgroup 2 N U v.1 v.2)
        (fun h ↦ q0RealConj_ne_one 2 N U v.1 v.2 (congrArg Subtype.val (Subgroup.mem_bot.mp h)))
        (3 + k) b'
      have hv_raw :=
        (q0RealLocMap_apply 2 N U (q0RootsAddSubgroup 2 N) (3 + (k + 1)) _ v).symm.trans
          ((congrFun hab v).trans
            (q0RealLocMap_apply 2 N U (q0RootsAddSubgroup 2 N) (3 + (k + 1)) _ v))
      have hv : _ = _ := hcommA.symm.trans (hv_raw.trans hcommB)
      have hres_eq := (bijective_indexTwo_delta (K := q0RealSubgroup 2 N U v.1 v.2)
        (M := q0RootsAddSubgroup 2 N) (index_bot_q0RealSubgroup N U v.1 v.2)
        (isOpen_bot_q0RealSubgroup N U v.1 v.2) (q0Roots_two_nsmul_eq_zero N)
        (3 + k) (by omega)).1 hv
      exact (q0RealLocMap_apply 2 N U (q0RootsAddSubgroup 2 N) (3 + k) a' v).trans
        (hres_eq.trans (q0RealLocMap_apply 2 N U (q0RootsAddSubgroup 2 N) (3 + k) b' v).symm)
    · have hsurj_v : ∀ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal},
          ∃ a : continuousCohomology (3 + k)
            (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2) (q0RootsAddSubgroup 2 N)),
            have _ : CompactSpace (q0RealSubgroup 2 N U v.1 v.2) :=
              isCompact_iff_compactSpace.mp (isClosed_q0RealSubgroup 2 N U v.1 v.2).isCompact
            have _ : (⊥ : Subgroup (q0RealSubgroup 2 N U v.1 v.2)).FiniteIndex :=
              ⟨by rw [index_bot_q0RealSubgroup N U v.1 v.2]; omega⟩
            ((DiscreteCoind.indexTwoShortExact (q0RealSubgroup 2 N U v.1 v.2) ⊥
              (q0RootsAddSubgroup 2 N) (index_bot_q0RealSubgroup N U v.1 v.2)
              (isOpen_bot_q0RealSubgroup N U v.1 v.2)
              (q0Roots_two_nsmul_eq_zero N)).delta (3 + k)).hom a = y v := fun v ↦ by
        have _ : CompactSpace (q0RealSubgroup 2 N U v.1 v.2) :=
          isCompact_iff_compactSpace.mp (isClosed_q0RealSubgroup 2 N U v.1 v.2).isCompact
        have _ : (⊥ : Subgroup (q0RealSubgroup 2 N U v.1 v.2)).FiniteIndex :=
          ⟨by rw [index_bot_q0RealSubgroup N U v.1 v.2]; omega⟩
        exact (bijective_indexTwo_delta (K := q0RealSubgroup 2 N U v.1 v.2)
          (M := q0RootsAddSubgroup 2 N) (index_bot_q0RealSubgroup N U v.1 v.2)
          (isOpen_bot_q0RealSubgroup N U v.1 v.2) (q0Roots_two_nsmul_eq_zero N)
          (3 + k) (by omega)).2 (y v)
      choose y' hy' using hsurj_v
      refine (ih.2 y').elim fun x' hx' ↦ ⟨(S_U.delta (3 + k)).hom x', funext fun v ↦ ?_⟩
      have _ : CompactSpace (q0RealSubgroup 2 N U v.1 v.2) :=
        isCompact_iff_compactSpace.mp (isClosed_q0RealSubgroup 2 N U v.1 v.2).isCompact
      have _ : (⊥ : Subgroup (q0RealSubgroup 2 N U v.1 v.2)).FiniteIndex :=
        ⟨by rw [index_bot_q0RealSubgroup N U v.1 v.2]; omega⟩
      have hcomm := res_indexTwo_delta Uplus (q0RealSubgroup 2 N U v.1 v.2)
        hUplus_idx hUplus_open (index_bot_q0RealSubgroup N U v.1 v.2)
        (isOpen_bot_q0RealSubgroup N U v.1 v.2) (q0Roots_two_nsmul_eq_zero N)
        ⟨q0RealConj 2 N U v.1 v.2, Subgroup.mem_zpowers _⟩
        (q0RealConj_not_mem_q0PlusOpenSubgroup 2 N U v.1 v.2)
        (fun h ↦ q0RealConj_ne_one 2 N U v.1 v.2 (congrArg Subtype.val (Subgroup.mem_bot.mp h)))
        (3 + k) x'
      exact (q0RealLocMap_apply 2 N U (q0RootsAddSubgroup 2 N) (3 + (k + 1)) _ v).trans
        (hcomm.trans ((congrArg _ ((q0RealLocMap_apply 2 N U _ (3 + k) x' v).symm.trans
          (congrFun hx' v))).trans (hy' v)))

/-- Bijectivity of `loc_∞^q(U, μ₂)` for every `q ≥ 3` and every open subgroup `U ≤ Q₀`. -/
theorem bijective_q0RealLocMap_ge_three_q0Roots (N : ℕ) (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    {q : ℕ} (hq : 3 ≤ q) :
    Bijective (q0RealLocMap 2 N U (q0RootsAddSubgroup 2 N) q) := by
  by_cases hUplus : U ≤ q0PlusOpenSubgroup 2 N
  · have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
    have _ : TotallyDisconnectedSpace U.toSubgroup := Subtype.totallyDisconnectedSpace
    have hcx : IsTotallyComplex (q0FixedField 2 N U) :=
      isTotallyComplex_q0FixedField_of_le_plus 2 N hUplus
    have hemp : IsEmpty {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal} :=
      ⟨fun v ↦ (InfinitePlace.not_isReal_iff_isComplex.mpr (hcx.isComplex v.1)) v.2⟩
    have _ : Subsingleton (∀ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal},
        continuousCohomology q (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2)
          (q0RootsAddSubgroup 2 N))) := inferInstance
    have hcd : cohomologicalDimensionAt.{0} 2 U.toSubgroup ≤ 2 :=
      cohomologicalDimensionAt_q0OpenSubgroup_le_two 2 N hN U (Or.inl hUplus)
    have hR2 : IsAddPGroup 2 (q0RootsAddSubgroup 2 N) := fun r ↦
      ⟨1, by rw [pow_one]; exact q0Roots_two_nsmul_eq_zero N r⟩
    have hsub : Subsingleton (continuousCohomology q
        (ofDiscreteModule ℤ U.toSubgroup (q0RootsAddSubgroup 2 N))) := by
      have hq' : 2 < q := by omega
      exact (cohomologicalDimensionLE_iff.mp ((cohomologicalDimensionAt_le_iff 2 U.toSubgroup 2).mp
        hcd)) (q0RootsAddSubgroup 2 N) hR2 q hq'
    exact ⟨fun a b _ ↦ hsub.elim a b, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
  · have hq_eq : q = 3 + (q - 3) := by omega
    rw [hq_eq]
    exact bijective_q0RealLocMap_add_three_q0Roots N hN U hUplus (q - 3)

end MuTwoRealLocalization

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
