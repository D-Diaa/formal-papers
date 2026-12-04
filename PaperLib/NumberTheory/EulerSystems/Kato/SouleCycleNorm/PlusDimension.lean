/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisCohomology.BrauerTorsionSequence
public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.BrauerBridge
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic

import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.RepresentationTheory.Homological.ContCohomology.ClosedSubgroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClosedSubgroup
import TauCeti.NumberTheory.ClassFieldTheory.Local.CohomologicalDimension.AbsoluteGaloisGroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.IndexNotDvd
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.TrivialFp
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion
import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence

/-!
# Divisibility of `H²(W, Q0SUnits)` and Cohomological Dimension of `Q₀⁺` and `G_{ℚ, S₀}⁺`
-/

public section

noncomputable section

open PaperLib

open CategoryTheory Function IntermediateField IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum PaperLib.Iwasawa.TateChernBijection
open NumberField TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology
open scoped NumberField Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

private theorem totallyDisconnectedSpace_openSubgroup {G : Type} [Group G] [TopologicalSpace G]
    [TotallyDisconnectedSpace G] (W : OpenSubgroup G) :
    TotallyDisconnectedSpace W.toSubgroup :=
  Subtype.totallyDisconnectedSpace

/-! ### 3. Dividing Local Invariants and `H³(W, μ_p) = 0` for `W ≤ Q₀⁺` -/

section PlusDivisibilityAndDimension

private theorem exists_nsmul_torsionBy_addCircle {m n : ℕ} [hm : NeZero m] [NeZero n]
    [NeZero (m * n)] (r : AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n) :
    ∃ r' : AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (m * n), m • r'.1 = r.1 := by
  let k : ℕ := ((GaloisCohomology.BrauerTorsion.addCircleTorsionEquivZMod n).symm r).val
  let r' := GaloisCohomology.BrauerTorsion.addCircleTorsionEquivZMod (m * n) (k : ZMod (m * n))
  refine ⟨r', ?_⟩
  rw [GaloisCohomology.BrauerTorsion.coe_addCircleTorsionEquivZMod_apply,
    ZMod.toRatAddCircle_natCast]
  have hr_eq : (r : AddCircle (1 : ℚ)) = (((k : ℚ) / (n : ℚ)) : AddCircle (1 : ℚ)) := by
    rw [← GaloisCohomology.BrauerTorsion.toRatAddCircle_addCircleTorsionEquivZMod_symm n r,
      ← ZMod.natCast_zmod_val ((GaloisCohomology.BrauerTorsion.addCircleTorsionEquivZMod n).symm r),
      ZMod.toRatAddCircle_natCast]
  rw [hr_eq, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  refine congrArg (QuotientAddGroup.mk : ℚ → AddCircle (1 : ℚ)) ?_
  push_cast
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.out
  rw [← mul_div_assoc, mul_div_mul_left _ _ hm0]

/-- Over any number field `F`, any `n`-torsion `S`-Brauer class with vanishing archimedean
invariants is `m`-divisible inside `sBrauerTorsion F S (m * n)`. -/
theorem exists_nsmul_sBrauerTorsion_of_infiniteInvAt_eq_zero {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m * n)]
    (x : GaloisCohomology.BrauerTorsion.sBrauerTorsion F S n)
    (hinf : ∀ w : InfinitePlace F, infiniteInvAt F w x.1 = 0) :
    ∃ y : GaloisCohomology.BrauerTorsion.sBrauerTorsion F S (m * n), m • y.1 = x.1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · refine ⟨0, ?_⟩
    rw [AddSubgroup.coe_zero, smul_zero]
    symm
    apply brLocalization_injective F
    rw [map_zero]
    refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun w ↦ ?_)
    · rw [brLocalization_fst_apply, Prod.fst_zero, DFinsupp.zero_apply, ← finiteInvAt_eq_zero_iff]
      exact x.2.2 v (Finset.notMem_empty v)
    · rw [brLocalization_snd_apply, Prod.snd_zero, Pi.zero_apply, ← infiniteInvAt_eq_zero_iff]
      exact hinf w
  · have hdiv : ∀ v : S, ∃ b : AddSubgroup.torsionBy (Br (v.1.adicCompletion F)) (m * n),
        m • b.1 = brBaseChange F (v.1.adicCompletion F) x.1 := fun v ↦ by
      let r : AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n :=
        ⟨invMap (v.1.adicCompletion F) (brBaseChange F (v.1.adicCompletion F) x.1),
          AddSubgroup.torsionBy.nsmul_iff.mpr <| by
            rw [← map_nsmul, ← map_nsmul, x.2.1, map_zero, map_zero]⟩
      obtain ⟨r', hr'⟩ := exists_nsmul_torsionBy_addCircle (m := m) r
      refine ⟨⟨(invMap (v.1.adicCompletion F)).symm r'.1,
        AddSubgroup.torsionBy.nsmul_iff.mpr <| by
          rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp r'.2, map_zero]⟩, ?_⟩
      apply (invMap (v.1.adicCompletion F)).injective
      rw [map_nsmul, AddEquiv.apply_symm_apply, hr']
    choose b hb using hdiv
    let s : AddCircle (1 : ℚ) := ∑ v : S, invMap (v.1.adicCompletion F) (b v).1
    have hms : m • s = 0 := by
      rw [Finset.smul_sum]
      have h1 : ∑ v : S, m • invMap (v.1.adicCompletion F) (b v).1 =
          ∑ v ∈ S, finiteInvAt F v x.1 := by
        rw [← Finset.sum_attach S (fun v ↦ finiteInvAt F v x.1)]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← map_nsmul, hb v, finiteInvAt_apply]
      rw [h1]
      have htot := sumLocalInv_brLocalization_eq_zero F x.1
      rw [sumLocalInv_brLocalization F x.1 (S := S)] at htot
      · simp only [hinf, Finset.sum_const_zero, add_zero] at htot
        exact htot
      · intro v hv
        exact Classical.byContradiction fun hvS ↦ (mem_brauerSupport F).mp hv (x.2.2 v hvS)
    let v₀S : S := ⟨v₀, hv₀⟩
    let sv₀ : AddSubgroup.torsionBy (Br (v₀S.1.adicCompletion F)) (m * n) :=
      ⟨(invMap (v₀S.1.adicCompletion F)).symm s, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
        rw [← map_nsmul, mul_nsmul, hms, smul_zero, map_zero]⟩
    let b' : ∀ v : S, AddSubgroup.torsionBy (Br (v.1.adicCompletion F)) (m * n) :=
      fun v ↦ b v - Pi.single
        (M := fun w : S ↦ AddSubgroup.torsionBy (Br (w.1.adicCompletion F)) (m * n)) v₀S sv₀ v
    have hb'_m (v : S) : m • (b' v).1 = brBaseChange F (v.1.adicCompletion F) x.1 := by
      dsimp only [b']
      rw [AddSubgroup.coe_sub, smul_sub, hb v]
      by_cases hv : v = v₀S
      · subst hv
        rw [Pi.single_eq_same]
        have hsv0 : m • sv₀.1 = 0 := (invMap (v₀S.1.adicCompletion F)).injective <| by
          rw [map_nsmul, AddEquiv.apply_symm_apply, hms, map_zero]
        rw [hsv0, sub_zero]
      · rw [Pi.single_eq_of_ne hv, AddSubgroup.coe_zero, smul_zero, sub_zero]
    have hsum0 : GaloisCohomology.BrauerTorsion.sBrauerSum F S (m * n) (b', 0) = 0 := by
      apply (GaloisCohomology.BrauerTorsion.addCircleTorsionEquivCharZMod (m * n)).symm.injective
      apply Subtype.ext
      rw [GaloisCohomology.BrauerTorsion.coe_addCircleTorsionEquivCharZMod_symm_apply,
        GaloisCohomology.BrauerTorsion.sBrauerSum_apply_one, map_zero, AddSubgroup.coe_zero]
      simp only [Pi.zero_apply, AddSubgroup.coe_zero, map_zero, Finset.sum_const_zero, add_zero]
      have hsingle : ∑ v : S, invMap (v.1.adicCompletion F)
          (Pi.single (M := fun w : S ↦
            AddSubgroup.torsionBy (Br (w.1.adicCompletion F)) (m * n)) v₀S sv₀ v).1 = s := by
        rw [Finset.sum_eq_single v₀S]
        · rw [Pi.single_eq_same]
          exact (invMap (v₀S.1.adicCompletion F)).apply_symm_apply s
        · intro v _ hv
          rw [Pi.single_eq_of_ne hv, AddSubgroup.coe_zero, map_zero]
        · intro habs
          exact absurd (Finset.mem_univ v₀S) habs
      have hsub : ∑ v : S, invMap (v.1.adicCompletion F) (b' v).1 =
          ∑ v : S, invMap (v.1.adicCompletion F) (b v).1 -
            ∑ v : S, invMap (v.1.adicCompletion F)
              (Pi.single (M := fun w : S ↦
                AddSubgroup.torsionBy (Br (w.1.adicCompletion F)) (m * n)) v₀S sv₀ v).1 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        dsimp only [b']
        rw [AddSubgroup.coe_sub, map_sub]
      rw [hsub, hsingle]
      exact sub_self s
    obtain ⟨y, hy_loc⟩ :=
      (GaloisCohomology.BrauerTorsion.exact_sBrauerLoc_sBrauerSum F S (m * n) (b', 0)).mp hsum0
    refine ⟨y, brLocalization_injective F ?_⟩
    refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun w ↦ ?_)
    · rw [brLocalization_fst_apply, brLocalization_fst_apply]
      by_cases hv : v ∈ S
      · have hloc_v := congrArg (fun p ↦ ((p.1 ⟨v, hv⟩) : Br (v.adicCompletion F))) hy_loc
        change brBaseChange F (v.adicCompletion F) y.1 = (b' ⟨v, hv⟩).1 at hloc_v
        rw [map_nsmul, hloc_v, hb'_m ⟨v, hv⟩]
      · have hy0 : brBaseChange F (v.adicCompletion F) y.1 = 0 := by
          rw [← finiteInvAt_eq_zero_iff]
          exact y.2.2 v hv
        have hx0 : brBaseChange F (v.adicCompletion F) x.1 = 0 := by
          rw [← finiteInvAt_eq_zero_iff]
          exact x.2.2 v hv
        rw [map_nsmul, hy0, hx0, smul_zero]
    · rw [brLocalization_snd_apply, brLocalization_snd_apply]
      have hloc_w := congrArg (fun p ↦ ((p.2 w) : Br w.Completion)) hy_loc
      change brBaseChange F w.Completion y.1 = 0 at hloc_w
      have hx0 : brBaseChange F w.Completion x.1 = 0 := by
        rw [← infiniteInvAt_eq_zero_iff]
        exact hinf w
      rw [map_nsmul, hloc_w, hx0, smul_zero]

private theorem exists_nsmul_of_isAddTorsion_and_primary {A : Type} [AddCommGroup A]
    {p : ℕ} (hp : p.Prime)
    (hdiv_p : ∀ (k : ℕ) (x : A), p ^ k • x = 0 → ∃ y : A, p • y = x)
    (htor : ∀ z : A, ∃ n : ℕ, 0 < n ∧ n • z = 0) (z : A) :
    ∃ w : A, p • w = z := by
  obtain ⟨n, hn_pos, hnz⟩ := htor z
  obtain ⟨k, q, hq_ndvd, hnq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn_pos.ne' p hp.ne_one
  have hcop_pq : p.Coprime q := hp.coprime_iff_not_dvd.mpr hq_ndvd
  have hcop : (p ^ k).Coprime q := hcop_pq.pow_left k
  have hbez1 : (1 : ℤ) = (q : ℤ) * Nat.gcdA q (p ^ k) + (p ^ k : ℕ) * Nat.gcdB q (p ^ k) := by
    rw [← Nat.cast_one, ← hcop.symm.gcd_eq_one]
    exact Nat.gcd_eq_gcd_ab q (p ^ k)
  let z_p : A := Nat.gcdA q (p ^ k) • (q • z)
  let z_q : A := Nat.gcdB q (p ^ k) • ((p ^ k) • z)
  have hz_sum : z = z_p + z_q := by
    calc z = (1 : ℤ) • z := (one_zsmul z).symm
      _ = ((q : ℤ) * Nat.gcdA q (p ^ k) + (p ^ k : ℕ) * Nat.gcdB q (p ^ k)) • z := by rw [← hbez1]
      _ = z_p + z_q := by
        rw [add_zsmul, mul_comm (q : ℤ), mul_comm ((p ^ k : ℕ) : ℤ), mul_zsmul, mul_zsmul,
          natCast_zsmul, natCast_zsmul]
  have hzp_tor : p ^ k • z_p = 0 := by
    change p ^ k • (Nat.gcdA q (p ^ k) • (q • z)) = 0
    rw [smul_comm (p ^ k), ← mul_nsmul, mul_comm q, ← hnq, hnz, smul_zero]
  obtain ⟨w_p, hwp⟩ := hdiv_p k z_p hzp_tor
  have hzq_tor : q • z_q = 0 := by
    change q • (Nat.gcdB q (p ^ k) • ((p ^ k) • z)) = 0
    rw [smul_comm q, ← mul_nsmul, ← hnq, hnz, smul_zero]
  have hbez_p : (1 : ℤ) = (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q := by
    rw [← Nat.cast_one, ← hcop_pq.gcd_eq_one]
    exact Nat.gcd_eq_gcd_ab p q
  let w_q : A := Nat.gcdA p q • z_q
  have hwq : p • w_q = z_q := by
    calc p • w_q = ((p : ℤ) * Nat.gcdA p q) • z_q := by
          rw [mul_zsmul, natCast_zsmul]
      _ = ((p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q) • z_q := by
          have h0 : ((q : ℤ) * Nat.gcdB p q) • z_q = 0 := by
            rw [mul_comm (q : ℤ), mul_zsmul, natCast_zsmul, hzq_tor, smul_zero]
          rw [add_zsmul, h0, add_zero, mul_zsmul]
      _ = (1 : ℤ) • z_q := by rw [← hbez_p]
      _ = z_q := one_zsmul z_q
  exact ⟨w_p + w_q, by rw [smul_add, hwp, hwq, ← hz_sum]⟩

private theorem addEquiv_nsmul_eq_zero {A : Type} {X : TopModuleCat ℤ} [AddCommGroup A]
    (e : A ≃+ X) {n : ℕ} {x : X} (hx : n • x = 0) : n • e.symm x = 0 := by
  rw [← map_nsmul, hx, map_zero]

private theorem addEquiv_nsmul_apply {A : Type} {X : TopModuleCat ℤ} [AddCommGroup A]
    (e : A ≃+ X) {n : ℕ} {y : A} {x : X} (hy : n • y = e.symm x) : n • e y = x := by
  rw [← map_nsmul, hy, e.apply_symm_apply]

private theorem topModuleHom_nsmul_eq_zero {X Y : TopModuleCat ℤ} (φ : X ⟶ Y) {n : ℕ} {x : X}
    (hx : n • x = 0) : n • φ.hom x = 0 := by
  rw [← map_nsmul, hx, map_zero]

private theorem nsmul_torsionBy_eq_of_br {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {p k : ℕ} (C_sub : ℕ → AddSubgroup B)
    (e_k : AddSubgroup.torsionBy A (p ^ k) ≃+ C_sub (p ^ k))
    (e_succ : AddSubgroup.torsionBy A (p ^ (k + 1)) ≃+ C_sub (p ^ (k + 1)))
    (f : A →+ B)
    (he_k : ∀ t : AddSubgroup.torsionBy A (p ^ k), (e_k t : B) = f t.1)
    (he_succ : ∀ t : AddSubgroup.torsionBy A (p ^ (k + 1)), (e_succ t : B) = f t.1)
    {x : AddSubgroup.torsionBy A (p ^ k)} {γ : C_sub (p ^ (k + 1))}
    (hγ : p • (γ : B) = (e_k x : B)) :
    p • ((e_succ.symm γ).1 : A) = x.1 := by
  let y := e_succ.symm γ
  have hy_tor : (p ^ k) • (p • y.1) = 0 := by
    rw [← mul_nsmul, ← pow_succ']
    exact AddSubgroup.torsionBy.nsmul_iff.mp y.2
  have hsub : (⟨p • y.1, AddSubgroup.torsionBy.nsmul_iff.mpr hy_tor⟩ :
      AddSubgroup.torsionBy A (p ^ k)) = x := by
    apply e_k.injective
    apply Subtype.ext
    rw [he_k, map_nsmul, ← he_succ y, e_succ.apply_symm_apply]
    exact hγ
  exact congrArg Subtype.val hsub

private theorem exists_nsmul_continuousCohomology_two_of_primary {G M : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]
    {p : ℕ} (hp : p.Prime)
    (hdiv_p : ∀ (k : ℕ) (x : continuousCohomology 2 (ofDiscreteModule ℤ G M)),
      p ^ k • x = 0 → ∃ y, p • y = x)
    (z : continuousCohomology 2 (ofDiscreteModule ℤ G M)) :
    ∃ w : continuousCohomology 2 (ofDiscreteModule ℤ G M), p • w = z :=
  exists_nsmul_of_isAddTorsion_and_primary hp hdiv_p
    (fun y ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mp
      (TauCeti.ContinuousCohomology.isAddTorsion_continuousCohomology
        (X := ofDiscreteModule ℤ G M) 1 y)) z

/-- Multiplication by `p` is surjective on `H²(W, Q0SUnits)` for every open subgroup
`W ≤ q0PlusOpenSubgroup p N`. -/
theorem surjective_nsmul_h2_q0SUnits_of_le_plus (p N : ℕ) [hp : Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (hW : W ≤ q0PlusOpenSubgroup p N)
    (z : continuousCohomology 2 (ofDiscreteModule ℤ W.toSubgroup (q0SUnitsAddSubgroup p N))) :
    ∃ w : continuousCohomology 2 (ofDiscreteModule ℤ W.toSubgroup (q0SUnitsAddSubgroup p N)),
      p • w = z := by
  have _ : CompactSpace W.toSubgroup := compactSpace_openSubgroup W
  have hcx : IsTotallyComplex (q0FixedField p N W) :=
    isTotallyComplex_q0FixedField_of_le_plus p N hW
  let eH2 := explicitH2AddEquivContinuousCohomology W.toSubgroup (q0SUnitsAddSubgroup p N)
  refine exists_nsmul_continuousCohomology_two_of_primary hp.out (fun k x hxk ↦ ?_) z
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
  have _ : NeZero (p * p ^ k) := ⟨mul_ne_zero hp.out.ne_zero (pow_ne_zero k hp.out.ne_zero)⟩
  let x' : AddSubgroup.torsionBy (H2 W.toSubgroup (q0SUnitsAddSubgroup p N)) (p ^ k) :=
    ⟨eH2.symm x, AddSubgroup.torsionBy.nsmul_iff.mpr (addEquiv_nsmul_eq_zero eH2 hxk)⟩
  let β := h2Q0SUnitsTorsionEquivSBrauer p N hN W k x'
  have hinf (w : InfinitePlace (q0FixedField p N W)) :
      infiniteInvAt (q0FixedField p N W) w β.1 = 0 := by
    have _ : Subsingleton (Br w.Completion) :=
      GaloisCohomology.BrauerTorsion.subsingleton_br_of_isComplex w (hcx.isComplex w)
    rw [infiniteInvAt_eq_zero_iff]
    exact Subsingleton.elim _ 0
  let hex := exists_nsmul_sBrauerTorsion_of_infiniteInvAt_eq_zero
    (q0RamifiedFinset p N hN W) p (p ^ k) β hinf
  let γ := hex.choose
  have hγ : p • γ.1 = β.1 := hex.choose_spec
  have hpow_succ : p * p ^ k = p ^ (k + 1) := by rw [pow_succ']
  let γ' : GaloisCohomology.BrauerTorsion.sBrauerTorsion
      (q0FixedField p N W) (q0RamifiedFinset p N hN W) (p ^ (k + 1)) :=
    ⟨γ.1, hpow_succ ▸ γ.2.1, γ.2.2⟩
  have hpy'_eq : p • ((h2Q0SUnitsTorsionEquivSBrauer p N hN W (k + 1)).symm γ').1 = x'.1 :=
    nsmul_torsionBy_eq_of_br
      (GaloisCohomology.BrauerTorsion.sBrauerTorsion (q0FixedField p N W)
        (q0RamifiedFinset p N hN W))
      (h2Q0SUnitsTorsionEquivSBrauer p N hN W k)
      (h2Q0SUnitsTorsionEquivSBrauer p N hN W (k + 1))
      (h2Q0SUnitsToBr p N W)
      (coe_h2Q0SUnitsTorsionEquivSBrauer_apply p N hN W k)
      (coe_h2Q0SUnitsTorsionEquivSBrauer_apply p N hN W (k + 1))
      hγ
  exact ⟨eH2 ((h2Q0SUnitsTorsionEquivSBrauer p N hN W (k + 1)).symm γ').1,
    addEquiv_nsmul_apply eH2 hpy'_eq⟩

private theorem coeffMap_eq_nsmul_of_apply_eq {G M : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]
    {p : ℕ} (proj : M →+ M)
    (hproj_smul : ∀ (g : G) (m : M), proj.toIntLinearMap (g • m) = g • proj.toIntLinearMap m)
    (hproj_apply : ∀ m : M, proj m = p • m) (n : ℕ)
    (w : continuousCohomology n (ofDiscreteModule ℤ G M)) :
    (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap proj.toIntLinearMap hproj_smul) n).hom w = p • w := by
  let idR := CategoryTheory.CategoryStruct.id (ofDiscreteModule ℤ G M)
  have hf : ofDiscreteModuleMap proj.toIntLinearMap hproj_smul = p • idR := by
    ext m
    exact hproj_apply m
  have hmap : TauCeti.ContinuousCohomology.coeffMap (p • idR) n =
      p • TauCeti.ContinuousCohomology.coeffMap idR n :=
    (TauCeti.ContinuousCohomology.continuousCohomologyFunctor ℤ G n).map_nsmul
  rw [← hf, TauCeti.ContinuousCohomology.coeffMap_id] at hmap
  have hw := congrArg (fun φ ↦ φ.hom w) hmap
  simpa [TopModuleCat.hom_id, TopModuleCat.hom_nsmul] using hw

private theorem nsmul_continuousCohomology_eq_zero_of_incl {G R U : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup R] [DistribMulAction G R] [TopologicalSpace R] [DiscreteTopology R]
    [AddCommGroup U]
    (incl : R →+ U) (hinj : Function.Injective incl) {p : ℕ}
    (hexact : ∀ r : R, p • incl r = 0) (n : ℕ)
    (u : continuousCohomology n (ofDiscreteModule ℤ G R)) :
    p • u = 0 := by
  have hr0 : ∀ r : R, (0 : R →+ R) r = p • r := fun r ↦
    (hinj (by rw [AddMonoidHom.zero_apply, map_nsmul, hexact r, map_zero])).symm
  have h1 := coeffMap_eq_nsmul_of_apply_eq (G := G) (0 : R →+ R)
    (fun g _ ↦ (smul_zero g).symm) hr0 n u
  have hz : ofDiscreteModuleMap (0 : R →+ R).toIntLinearMap
      (fun (g : G) (_ : R) ↦ (smul_zero g).symm) = 0 := by
    ext
    rfl
  rw [hz] at h1
  have hmap0 : TauCeti.ContinuousCohomology.coeffMap
      (0 : ofDiscreteModule ℤ G R ⟶ ofDiscreteModule ℤ G R) n = 0 :=
    (TauCeti.ContinuousCohomology.continuousCohomologyFunctor ℤ G n).map_zero _ _
  rw [hmap0] at h1
  simpa [TopModuleCat.hom_zero] using h1.symm

private theorem subsingleton_h3_of_kummer_shortExact {G R U : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup R] [TopologicalSpace R] [DiscreteTopology R]
    [DistribMulAction G R]
    [AddCommGroup U] [TopologicalSpace U] [DiscreteTopology U]
    [DistribMulAction G U] [ContinuousSMul G U]
    {p : ℕ} (S : DiscreteShortExact G R U U)
    (hproj : ∀ m : U, S.proj m = p • m)
    (h3 : ∀ x : continuousCohomology 3 (ofDiscreteModule ℤ G U), p • x = 0 → x = 0)
    (h2 : ∀ z : continuousCohomology 2 (ofDiscreteModule ℤ G U), ∃ w, p • w = z) :
    Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ G R)) := by
  refine subsingleton_of_forall_eq 0 fun u ↦ ?_
  have hpu : p • u = 0 :=
    nsmul_continuousCohomology_eq_zero_of_incl S.incl S.incl_injective
      (fun r ↦ (hproj (S.incl r)).symm.trans ((S.exact _).mpr ⟨r, rfl⟩)) 3 u
  let φ_incl := TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) 3
  have hincl0 : φ_incl.hom u = 0 := h3 (φ_incl.hom u) (topModuleHom_nsmul_eq_zero φ_incl hpu)
  obtain ⟨z, rfl⟩ := (S.longExact_exact₁ 2 u).mp hincl0
  obtain ⟨w, rfl⟩ := h2 z
  have hproj_eq : (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) 2).hom w = p • w :=
    coeffMap_eq_nsmul_of_apply_eq S.proj S.proj_equivariant hproj 2 w
  rw [← hproj_eq]
  exact (S.longExact_exact₃ 2).apply_apply_eq_zero w

/-- Vanishing of `H³(W, q0RootsAddSubgroup p N)` for every open subgroup
`W ≤ q0PlusOpenSubgroup p N`. -/
theorem subsingleton_h3_q0Roots_of_le_plus (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (hW : W ≤ q0PlusOpenSubgroup p N) :
    Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ W.toSubgroup (q0RootsAddSubgroup p N))) := by
  have _ : CompactSpace W.toSubgroup := compactSpace_openSubgroup W
  exact subsingleton_h3_of_kummer_shortExact ((q0KummerShortExact p N).restrict W.toSubgroup)
    (fun m ↦ by
      rw [DiscreteShortExact.restrict_proj, q0KummerShortExact_proj]
      rfl)
    (eq_zero_of_nsmul_h3_q0SUnits p N hN W)
    (surjective_nsmul_h2_q0SUnits_of_le_plus p N hN W hW)

private theorem subsingleton_h3_q0Roots_sub_q0Plus (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (V : OpenSubgroup (q0PlusOpenSubgroup p N).toSubgroup) :
    Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ V.toSubgroup (q0RootsAddSubgroup p N))) := by
  let Gplus := (q0PlusOpenSubgroup p N).toSubgroup
  let W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) :=
    { toSubgroup := V.toSubgroup.map Gplus.subtype
      isOpen' := (q0PlusOpenSubgroup p N).isOpen.isOpenMap_subtype_val _ V.isOpen }
  have hW_le : W ≤ q0PlusOpenSubgroup p N := by
    rintro _ ⟨v, _, rfl⟩
    exact v.2
  have hmemV : ∀ w : W.toSubgroup, (⟨w.1, hW_le w.2⟩ : Gplus) ∈ V.toSubgroup := fun w ↦ by
    rcases w.2 with ⟨v, hv, hvw⟩
    have hv_eq : v = ⟨w.1, hW_le w.2⟩ := Subtype.ext hvw
    rwa [← hv_eq]
  let eVW : V.toSubgroup ≃ₜ* W.toSubgroup :=
    { toFun := fun v ↦ ⟨v.1.1, v.1, v.2, rfl⟩
      invFun := fun w ↦ ⟨⟨w.1, hW_le w.2⟩, hmemV w⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        (fun v ↦ ⟨v.1, v.2, rfl⟩)
      continuous_invFun :=
        (continuous_subtype_val.subtype_mk (fun w : W.toSubgroup ↦ hW_le w.2)).subtype_mk hmemV }
  have _ : Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ W.toSubgroup (q0RootsAddSubgroup p N))) :=
    subsingleton_h3_q0Roots_of_le_plus p N hN W hW_le
  exact
    ContinuousCohomology.subsingleton_continuousCohomology_ofDiscreteModule_of_continuousMulEquiv
      eVW (LinearEquiv.refl ℤ (q0RootsAddSubgroup p N)) (fun _ _ ↦ rfl) 3

private theorem cohomologicalDimensionAt_le_two_of_forall_openSubgroup_h3
    {Gplus R : Type} [Group Gplus] [TopologicalSpace Gplus] [IsTopologicalGroup Gplus]
    [CompactSpace Gplus] [TotallyDisconnectedSpace Gplus]
    [AddCommGroup R] [TopologicalSpace R] [DiscreteTopology R]
    [DistribMulAction Gplus R] [ContinuousSMul Gplus R]
    {p : ℕ} [Fact p.Prime] (hcard : Nat.card R = p)
    (htriv : ∀ (g : Gplus) (a : R), g • a = a)
    (hV : ∀ V : OpenSubgroup Gplus,
      Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ V.toSubgroup R))) :
    cohomologicalDimensionAt.{0} p Gplus ≤ 2 := by
  obtain ⟨P, hP⟩ := exists_isProPSylow p Gplus
  have _ : CompactSpace P := isCompact_iff_compactSpace.mp hP.isClosed.isCompact
  erw [hP.cohomologicalDimensionAt_eq,
    hP.isProP.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp 2]
  refine (subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq
    R hcard (fun g a ↦ htriv g.1 a) 3).mp ?_
  refine subsingleton_of_forall_eq 0 fun y ↦ ?_
  obtain ⟨V, _, x, hx⟩ := TauCeti.ContinuousCohomology.exists_openSubgroup_le_resLE_eq
    (ofDiscreteModule_isSmoothDiscrete ℤ Gplus R) hP.isClosed y
  have hsub : Subsingleton (continuousCohomology 3
      (TopRep.res V.toSubgroup.subtype (ofDiscreteModule ℤ Gplus R))) := by
    rw [res_ofDiscreteModule]
    exact hV V
  rw [← hx, hsub.elim x 0, map_zero]
  rfl

/-- Cohomological dimension bound `cd_p(q0PlusOpenSubgroup p N) ≤ 2` for all primes `p`. -/
theorem cohomologicalDimensionAt_q0Plus_le_two (p N : ℕ) [Fact p.Prime] (hN : 0 < N) :
    cohomologicalDimensionAt.{0} p (q0PlusOpenSubgroup p N).toSubgroup ≤ 2 := by
  have _ : CompactSpace (q0PlusOpenSubgroup p N).toSubgroup :=
    compactSpace_openSubgroup (q0PlusOpenSubgroup p N)
  have _ : TotallyDisconnectedSpace (q0PlusOpenSubgroup p N).toSubgroup :=
    totallyDisconnectedSpace_openSubgroup (q0PlusOpenSubgroup p N)
  exact cohomologicalDimensionAt_le_two_of_forall_openSubgroup_h3
    (natCard_q0RootsAddSubgroup p N)
    (fun g a ↦ smul_q0Roots_eq_self_of_plus p N g.1
      ((mem_q0PlusOpenSubgroup_iff p N g.1).mp g.2) a)
    (subsingleton_h3_q0Roots_sub_q0Plus p N hN)

/-- Cohomological dimension bound `cd_p(sRamifiedPlusSubgroup p N) ≤ 2` for all primes `p`. -/
theorem cohomologicalDimensionAt_sRamifiedPlusSubgroup_le_two
    (p N : ℕ) [Fact p.Prime] (hN : 0 < N) :
    cohomologicalDimensionAt.{0} p (sRamifiedPlusSubgroup p N) ≤ 2 := by
  let ePlus : (q0PlusOpenSubgroup p N).toSubgroup ≃ₜ* sRamifiedPlusSubgroup p N :=
    { toFun := fun q ↦ ⟨sepQuotEquivSRamified p N q.1,
        (mem_q0PlusOpenSubgroup_iff p N q.1).mp q.2⟩
      invFun := fun g ↦ ⟨(sepQuotEquivSRamified p N).symm g.1,
        (mem_q0PlusOpenSubgroup_iff p N _).mpr (by
          rw [ContinuousMulEquiv.apply_symm_apply]
          exact g.2)⟩
      left_inv := fun q ↦ Subtype.ext ((sepQuotEquivSRamified p N).symm_apply_apply q.1)
      right_inv := fun g ↦ Subtype.ext ((sepQuotEquivSRamified p N).apply_symm_apply g.1)
      map_mul' := fun a b ↦ Subtype.ext (map_mul (sepQuotEquivSRamified p N) a.1 b.1)
      continuous_toFun := ((sepQuotEquivSRamified p N).continuous.comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun := ((sepQuotEquivSRamified p N).continuous_invFun.comp
        continuous_subtype_val).subtype_mk _ }
  rw [← cohomologicalDimensionAt_congr ePlus]
  exact cohomologicalDimensionAt_q0Plus_le_two p N hN

/-- Cohomological dimension bound `cd_p ≤ 2` for every closed subgroup of `G_{ℚ, S₀}` contained in
`sRamifiedPlusSubgroup p N` (in particular every `G_r⁺` in the cyclotomic tower). -/
theorem cohomologicalDimensionAt_le_two_of_le_sRamifiedPlusSubgroup
    (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    {H : Subgroup (sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N))}
    (hH_closed : IsClosed (H : Set (sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N))))
    (hH_le : H ≤ sRamifiedPlusSubgroup p N) :
    cohomologicalDimensionAt.{0} p H ≤ 2 := by
  let H' : Subgroup (sRamifiedPlusSubgroup p N) := H.subgroupOf (sRamifiedPlusSubgroup p N)
  have hH'_closed : IsClosed (H' : Set (sRamifiedPlusSubgroup p N)) :=
    hH_closed.preimage continuous_subtype_val
  let eHH' : H ≃ₜ* H' :=
    { toMulEquiv := (Subgroup.subgroupOfEquivOfLe hH_le).symm
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have _ : CompactSpace (sRamifiedPlusSubgroup p N) :=
    isCompact_iff_compactSpace.mp
      (Subgroup.isClosed_of_isOpen _ (isOpen_sRamifiedPlusSubgroup p N)).isCompact
  have _ : TotallyDisconnectedSpace (sRamifiedPlusSubgroup p N) :=
    Subtype.totallyDisconnectedSpace
  rw [cohomologicalDimensionAt_congr eHH']
  exact (cohomologicalDimensionAt_le_of_isClosed hH'_closed).trans
    (cohomologicalDimensionAt_sRamifiedPlusSubgroup_le_two p N hN)

/-- When `p ≠ 2`, the full `S₀`-ramified Galois group has `cd_p(G_{ℚ, S₀}) ≤ 2`. -/
theorem cohomologicalDimensionAt_sRamifiedGaloisGroup_le_two_of_ne_two
    (p N : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : 0 < N) :
    cohomologicalDimensionAt.{0} p
      (sRamifiedGaloisGroup ℚ (ratModularRamifiedSet p N)) ≤ 2 := by
  rw [← cohomologicalDimensionAt_congr (sepQuotEquivSRamified p N)]
  have hndvd : ¬ p ∣ (q0PlusOpenSubgroup p N).toSubgroup.index := by
    rw [index_q0PlusOpenSubgroup p N, padicUnitsDepth_of_ne_two hp2, pow_one,
      Nat.totient_prime hp.out]
    have hp_gt2 : 2 < p := lt_of_le_of_ne hp.out.two_le hp2.symm
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [cohomologicalDimensionAt_eq_of_not_dvd_index hp.out (q0PlusOpenSubgroup p N) hndvd]
  exact cohomologicalDimensionAt_q0Plus_le_two p N hN

end PlusDivisibilityAndDimension

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
