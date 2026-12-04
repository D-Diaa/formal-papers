/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.RealConjugation

import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.NumberField.ComplexConjugation.Basic
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.LatticeDefect.Basic
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.LatticeDefect.Finite
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Projection
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.TensorInvariants
import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousMulEquiv
import TauCeti.RepresentationTheory.Invariants

/-!
# Tate Global Euler–Poincaré Formula on Open Subgroups of `Q₀`

This file proves the coprime-index global Euler–Poincaré characteristic formula for open subgroups
of the `S₀`-ramified Galois group `Q₀`:
1. Equivariant Kummer–Brauer cancellation in `G₀(𝔽_p[Gal(E/F)])`:
   `[H¹(V, 𝔽_p)] - [H⁰(V, 𝔽_p)] - [H²(V, 𝔽_p)] = [(μ_p)^∨] * [𝔽_p[InfinitePlace E]]`.
2. Archimedean orbit evaluation yielding `coprime_euler_finrank_q0` for every coprime-index Galois
   quotient `V ◁ U ≤ Q₀` with `V' ≤ Q₀⁺`.

## Main definitions

* `q0RootsRepQuot`: the `𝔽_p`-linear representation of `U ⧸ V` on `q0RootsAddSubgroup p N` when
  `openSubgroupMap U V.toOpenSubgroup ≤ q0PlusOpenSubgroup p N`.

## Main results

* `coprime_euler_finrank_q0`: Tate's coprime global Euler–Poincaré dimension identity for
  finite-dimensional `𝔽_p`-representations of `U ⧸ V` inflated to `U`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter VIII, §7.
* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter II.
-/

public section

noncomputable section

open CategoryTheory Function IntermediateField IsDedekindDomain Module MonoidalCategory
open IsDedekindDomain.HeightOneSpectrum NumberField TauCeti TauCeti.ClassFieldTheory
open TauCeti.ContCohomology TauCeti.ContinuousCohomology
open scoped MonoidAlgebra NumberField TensorProduct Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

/-! ### 1. Equivariant Kummer–Brauer Cancellation in `G₀(𝔽_p[Gal(E/F)])` -/

section KummerBrauerCancellation

private instance instFiniteQ0Roots (p N : ℕ) [hp : Fact p.Prime] :
    Finite (q0RootsAddSubgroup p N) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_q0RootsAddSubgroup]; exact hp.out.ne_zero)

/-- Representation of `U ⧸ V` on `q0RootsAddSubgroup p N` when `V' ≤ q0PlusOpenSubgroup p N`. -/
@[expose]
def q0RootsRepQuot (p N : ℕ) [Fact p.Prime]
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup)
    (hVplus : openSubgroupMap U V.toOpenSubgroup ≤ q0PlusOpenSubgroup p N) :
    let _ : Module (ZMod p) (q0RootsAddSubgroup p N) := q0RootsZModModule p N
    Representation (ZMod p) (U.toSubgroup ⧸ V.toSubgroup) (q0RootsAddSubgroup p N) := by
  intro _
  let V' := openSubgroupMap U V.toOpenSubgroup
  let ρU : Representation (ZMod p) U.toSubgroup (q0RootsAddSubgroup p N) :=
    { toFun := fun u ↦ AddMonoidHom.toZModLinearMap p (DistribSMul.toAddMonoidHom _ u.1)
      map_one' := LinearMap.ext fun r ↦ by
        change (1 : U.toSubgroup).1 • r = r
        exact one_smul _ r
      map_mul' := fun a b ↦ LinearMap.ext fun r ↦ by
        change (a * b).1 • r = a.1 • (b.1 • r)
        exact mul_smul a.1 b.1 r }
  have hV_ker : ∀ v ∈ V.toSubgroup, ρU v = 1 := fun v hv ↦ LinearMap.ext fun r ↦ by
    have hv' : v.1 ∈ V'.toSubgroup := by
      have hmem := (openSubgroupMapEquiv U V.toOpenSubgroup ⟨v, hv⟩).2
      rwa [openSubgroupMapEquiv_apply_val] at hmem
    exact smul_q0Roots_eq_self_of_plus p N v.1
      ((mem_q0PlusOpenSubgroup_iff p N v.1).mp (hVplus hv')) r
  exact QuotientGroup.lift V.toSubgroup ρU hV_ker

private theorem rep_comp_mulEquiv_symm_apply {R G H M : Type*} [CommSemiring R] [Group G] [Group H]
    [AddCommMonoid M] [Module R M] (ρ : Representation R G M) (e : G ≃* H) (g : G) (m : M) :
    (ρ.comp e.symm.toMonoidHom) (e g) m = ρ g m := by
  change ρ (e.symm (e g)) m = ρ g m
  rw [e.symm_apply_apply]

private theorem q0RootsRepQuot_apply_mk (p N : ℕ) [Fact p.Prime]
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup)
    (hVplus : openSubgroupMap U V.toOpenSubgroup ≤ q0PlusOpenSubgroup p N)
    (u : U.toSubgroup) (r : q0RootsAddSubgroup p N) :
    q0RootsRepQuot p N U V hVplus (QuotientGroup.mk u) r = u.1 • r := rfl

private theorem finrank_q0RootsAddSubgroup (p N : ℕ) [hp : Fact p.Prime] :
    let _ : Module (ZMod p) (q0RootsAddSubgroup p N) := q0RootsZModModule p N
    finrank (ZMod p) (q0RootsAddSubgroup p N) = 1 := by
  intro _
  have hcard : Nat.card (q0RootsAddSubgroup p N) =
      Nat.card (ZMod p) ^ finrank (ZMod p) (q0RootsAddSubgroup p N) :=
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := q0RootsAddSubgroup p N)
  rw [natCard_q0RootsAddSubgroup, Nat.card_zmod] at hcard
  have hpow : p ^ 1 = p ^ finrank (ZMod p) (q0RootsAddSubgroup p N) := by
    rw [pow_one]
    exact hcard
  exact (Nat.pow_right_injective hp.out.two_le hpow).symm

private theorem untwist_cohom_k0_of_equiv {U H : Type} [Group U] [TopologicalSpace U]
    [IsTopologicalGroup U] (V : Subgroup U) [V.Normal] [CompactSpace V]
    [Group H] [Finite H] (eGal : U ⧸ V ≃* H)
    (p : ℕ) [Fact p.Prime]
    {R : Type} [AddCommGroup R] [Module (ZMod p) R] [Module.Finite (ZMod p) R]
    [TopologicalSpace R] [DiscreteTopology R] [DistribMulAction U R]
    (ρL : Representation (ZMod p) H R)
    (hV_triv : ∀ v ∈ V, ∀ r : R, v • r = r)
    (hL_act : ∀ (u : U) (r : R), ρL (eGal (QuotientGroup.mk u)) r = u • r)
    (n : ℕ)
    (hFinZ : let _ : DistribMulAction U (ZMod p) := trivialZModAction p U
      let _ : ContinuousSMul U (ZMod p) := ⟨continuous_snd⟩
      Finite (continuousCohomology n (ofDiscreteModule ℤ V (ZMod p))))
    [Finite (continuousCohomology n (ofDiscreteModule ℤ V R))] :
    let _ : DistribMulAction U (ZMod p) := trivialZModAction p U
    let _ : ContinuousSMul U (ZMod p) := ⟨continuous_snd⟩
    let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V (ZMod p))) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) n
    let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V R)) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) n
    let _ : DistribMulAction H (continuousCohomology n (ofDiscreteModule ℤ V R)) :=
      conjQuotDistribMulAction V eGal n
    let ρn : Representation (ZMod p) H (continuousCohomology n (ofDiscreteModule ℤ V (ZMod p))) :=
      (conjQuotRep (G := U) (M := ZMod p) V p
        (ZModModule.char_nsmul_eq_zero p) n).comp eGal.symm.toMonoidHom
    let _ : Finite (continuousCohomology n (ofDiscreteModule ℤ V (ZMod p))) := hFinZ
    let _ : Module.Finite (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V (ZMod p))) :=
      Module.Finite.of_finite
    let _ : Module.Finite (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V R)) :=
      Module.Finite.of_finite
    let _ : Module.Finite (ZMod p)[H] ρn.asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
    let _ : Module.Finite (ZMod p)[H]
        (Representation.ofDistribMulAction (ZMod p) H
          (continuousCohomology n (ofDiscreteModule ℤ V R))).asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
    (ExactK0.of (FGModuleCat.of (ZMod p)[H]
        (Representation.ofDistribMulAction (ZMod p) H
          (continuousCohomology n (ofDiscreteModule ℤ V R))).asModule) :
      ExactK0 (finiteModulesExactStructure (ZMod p)[H])) =
      ExactK0.of (FGModuleCat.of (ZMod p)[H] ρn.asModule) *
        fdRepK0RingEquiv (ZMod p) H (ExactK0.of (FDRep.of ρL)) := by
  intro _ _ _ _ _ ρn _ _ _ _ _
  let ρR_Q : Representation (ZMod p) (U ⧸ V) R := ρL.comp eGal.toMonoidHom
  have hρR_Q : ∀ (u : U) (r : R), ρR_Q (QuotientGroup.mk u) r = u • r := hL_act
  have eT := cohomologyTensorRepEquiv (G := U) (M := R) V p hV_triv ρR_Q hρR_Q n
  have eH : (ρn.tprod ρL).Equiv
      (Representation.ofDistribMulAction (ZMod p) H
        (continuousCohomology n (ofDiscreteModule ℤ V R))) :=
    Representation.Equiv.mk eT.toLinearEquiv fun h ↦ by
      obtain ⟨q, hq⟩ := eGal.surjective h
      obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective q
      have h_eq : h = eGal (QuotientGroup.mk u) := hq.symm.trans (congrArg eGal hu.symm)
      refine LinearMap.ext fun t ↦ ?_
      have hint := LinearMap.congr_fun (eT.isIntertwining' (QuotientGroup.mk u)) t
      have hL : (ρn.tprod ρL) h t =
          ((conjQuotRep (G := U) (M := ZMod p) V p
            (ZModModule.char_nsmul_eq_zero p) n).tprod ρR_Q) (QuotientGroup.mk u) t := by
        refine (congrArg (fun g ↦ (ρn.tprod ρL) g t) h_eq).trans ?_
        change TensorProduct.map (ρn (eGal (QuotientGroup.mk u)))
          (ρL (eGal (QuotientGroup.mk u))) t = _
        have h1 : ρn (eGal (QuotientGroup.mk u)) =
            conjQuotRep (G := U) (M := ZMod p) V p
              (ZModModule.char_nsmul_eq_zero p) n (QuotientGroup.mk u) := by
          change conjQuotRep _ _ _ _ (eGal.symm (eGal (QuotientGroup.mk u))) = _
          rw [eGal.symm_apply_apply]
        rw [h1]
        rfl
      have hR : (Representation.ofDistribMulAction (ZMod p) H _) h (eT.toLinearEquiv t) =
          conjQuotRep (G := U) (M := R) V p
            (ZModModule.char_nsmul_eq_zero p) n (QuotientGroup.mk u) (eT.toLinearEquiv t) := by
        refine (congrArg (fun g ↦ g • eT.toLinearEquiv t) h_eq).trans ?_
        rw [conjQuotDistribMulAction_mk, conjQuotRep_mk_apply]
      change eT.toLinearEquiv ((ρn.tprod ρL) h t) =
        (Representation.ofDistribMulAction (ZMod p) H _) h (eT.toLinearEquiv t)
      rw [hL, hR]
      exact hint
  have _ : Module.Finite (ZMod p)[H] (ρn.tprod ρL).asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
  have hL_eq : (ExactK0.of (FGModuleCat.of (ZMod p)[H] ρn.asModule) :
      ExactK0 (finiteModulesExactStructure (ZMod p)[H])) =
      fdRepK0RingEquiv (ZMod p) H (ExactK0.of (FDRep.of ρn)) :=
    (fdRepK0RingEquiv_of (FDRep.of ρn)).symm
  rw [hL_eq, ← _root_.map_mul, ExactK0.of_mul_of, fdRepK0RingEquiv_of]
  exact ExactK0.of_congr (Representation.asModuleLinearEquivOfEquiv eH.symm).toFGModuleCatIso

private theorem addCommGroup_kummer_combine {G : Type} [AddCommGroup G]
    {r0 r1 r2 u0_q u0_t u1_q u1_t u2_t P Q oneG : G}
    (h0 : r0 = u0_t) (h1 : r1 = u0_q + u1_t) (h2 : r2 = u1_q + u2_t)
    (hd0 : u0_q - u0_t + oneG = P + Q) (hd1 : u1_q - u1_t = 0) (hbr : u2_t + oneG = Q) :
    r1 - r0 - r2 = P := by
  have h : (r1 - r0 - r2) + (u1_q - u1_t) + (u2_t + oneG) = u0_q - u0_t + oneG := by
    rw [h0, h1, h2]
    abel
  rw [hd1, add_zero, hbr, hd0] at h
  exact add_right_cancel h

private theorem kummer_brauer_combine {R : Type} [CommRing R]
    {r0 r1 r2 u0 u1 u2 L Li P : R}
    (hsum : r1 - r0 - r2 = P)
    (hu0 : r0 = u0 * L) (hu1 : r1 = u1 * L) (hu2 : r2 = u2 * L)
    (hinv : Li * L = 1) :
    u1 - u0 - u2 = Li * P := by
  have h : (u1 - u0 - u2) * L = P := by linear_combination hsum - hu1 + hu0 + hu2
  calc u1 - u0 - u2 = (Li * L) * (u1 - u0 - u2) := by rw [hinv, one_mul]
    _ = Li * ((u1 - u0 - u2) * L) := by ring
    _ = Li * P := by rw [h]

private theorem finrank_invariants_conjQuot_eq {U H : Type} [Group U] [TopologicalSpace U]
    [IsTopologicalGroup U] [CompactSpace U] [TotallyDisconnectedSpace U]
    (V : OpenNormalSubgroup U) [Group H] [Finite H] (eGal : U ⧸ V.toSubgroup ≃* H)
    (p : ℕ) [Fact p.Prime] (hcop : V.toSubgroup.index.Coprime p)
    [NeZero (Nat.card H : ZMod p)]
    (A : FDRep (ZMod p) (U ⧸ V.toSubgroup))
    [CompactSpace V.toSubgroup] (n : ℕ)
    (hFinZ : let _ : DistribMulAction U (ZMod p) := trivialZModAction p U
      let _ : ContinuousSMul U (ZMod p) := ⟨continuous_snd⟩
      Finite (continuousCohomology n (ofDiscreteModule ℤ V.toSubgroup (ZMod p)))) :
    let _ : DistribMulAction U (ZMod p) := trivialZModAction p U
    let _ : ContinuousSMul U (ZMod p) := ⟨continuous_snd⟩
    let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ V.toSubgroup (ZMod p))) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) n
    let _ : Module (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ U (QuotInflMod A))) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) n
    let ρn : Representation (ZMod p) H
        (continuousCohomology n (ofDiscreteModule ℤ V.toSubgroup (ZMod p))) :=
      (conjQuotRep (G := U) (M := ZMod p) V.toSubgroup p
        (ZModModule.char_nsmul_eq_zero p) n).comp eGal.symm.toMonoidHom
    let A_H : FDRep (ZMod p) H := FDRep.of (A.ρ.comp eGal.symm.toMonoidHom)
    let _ : Finite (continuousCohomology n (ofDiscreteModule ℤ V.toSubgroup (ZMod p))) := hFinZ
    let _ : Module.Finite (ZMod p)
        (continuousCohomology n (ofDiscreteModule ℤ V.toSubgroup (ZMod p))) :=
      Module.Finite.of_finite
    let _ : Module.Finite (ZMod p)[H] ρn.asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
    finrankTensorInvariantsK0 A_H
        (ExactK0.of (FGModuleCat.of (ZMod p)[H] ρn.asModule)) =
      (finrank (ZMod p) (continuousCohomology n (ofDiscreteModule ℤ U (QuotInflMod A))) : ℤ) := by
  intro _ _ _ _ ρn A_H _ _ _
  have hof : finrankTensorInvariantsK0 A_H (ExactK0.of (FGModuleCat.of (ZMod p)[H] ρn.asModule)) =
      (finrank (ZMod p) (Representation.invariants (FDRep.of ρn ⊗ A_H : FDRep (ZMod p) H).ρ) : ℤ) :=
    finrankTensorInvariantsK0_of A_H (FDRep.of ρn)
  rw [hof]
  have eInv : Representation.invariants ((FDRep.of ρn ⊗ A_H).ρ.comp eGal.toMonoidHom) ≃ₗ[ZMod p]
      Representation.invariants (FDRep.of ρn ⊗ A_H).ρ :=
    { toFun := fun x ↦ ⟨x.1, fun g₂ ↦ by
        obtain ⟨g₁, rfl⟩ := eGal.surjective g₂
        exact x.2 g₁⟩
      invFun := fun y ↦ ⟨y.1, fun g₁ ↦ y.2 (eGal g₁)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp : ((FDRep.of ρn ⊗ A_H).ρ).comp eGal.toMonoidHom =
      (conjQuotRep (G := U) (M := ZMod p) V.toSubgroup p
        (ZModModule.char_nsmul_eq_zero p) n).tprod A.ρ := by
    refine MonoidHom.ext fun q ↦ ?_
    change TensorProduct.map
      (conjQuotRep (G := U) (M := ZMod p) V.toSubgroup p
        (ZModModule.char_nsmul_eq_zero p) n (eGal.symm (eGal q)))
      (A.ρ (eGal.symm (eGal q))) = _
    rw [eGal.symm_apply_apply]
    rfl
  rw [← eInv.finrank_eq, hcomp]
  exact congrArg Nat.cast
    (finrank_continuousCohomology_quotInflMod_eq_invariants V p hcop A n).symm

end KummerBrauerCancellation

/-! ### 2. Archimedean Orbit Evaluation and Coprime Global Euler–Poincaré -/

section ArchimedeanEuler

private theorem coprime_euler_rhs_term {p : ℕ} [Fact p.Prime] {H : Type} [Group H] [Finite H]
    [NeZero (Nat.card H : ZMod p)] (S : Subgroup H) (L_dual A_H : FDRep (ZMod p) H) :
    let resS : FDRep (ZMod p) S := (Action.res (FGModuleCat (ZMod p)) S.subtype).obj (L_dual ⊗ A_H)
    finrankTensorInvariantsK0 A_H
        (fdRepK0RingEquiv (ZMod p) H (ExactK0.of L_dual) * indK0 (ZMod p) S 1) =
      (finrank (ZMod p) (Representation.invariants resS.ρ) : ℤ) := by
  intro resS
  have hndvdH : ¬ p ∣ Nat.card H := fun hd ↦
    NeZero.ne (Nat.card H : ZMod p) ((ZMod.natCast_eq_zero_iff _ p).mpr hd)
  have hndvdS : ¬ p ∣ Nat.card S := fun hd ↦ hndvdH (hd.trans (Subgroup.card_subgroup_dvd_card S))
  have _ : NeZero (Nat.card S : ZMod p) := ⟨fun h0 ↦ hndvdS ((ZMod.natCast_eq_zero_iff _ p).mp h0)⟩
  have hprod : fdRepK0RingEquiv (ZMod p) H (ExactK0.of L_dual) * indK0 (ZMod p) S 1 *
        fdRepK0RingEquiv (ZMod p) H (ExactK0.of A_H) =
      indK0 (ZMod p) S 1 * fdRepK0RingEquiv (ZMod p) H (ExactK0.of (L_dual ⊗ A_H)) := by
    rw [← ExactK0.of_mul_of, _root_.map_mul]
    ring
  rw [finrankTensorInvariantsK0_apply, hprod, ← indK0_mul_resK0, one_mul,
    finrankInvariantsK0_indK0, resK0_fdRepK0RingEquiv_of, fdRepK0RingEquiv_of,
    finrankInvariantsK0_of]

private theorem coprime_euler_rhs_abstract {F E : Type} [Field F] [Field E]
    [NumberField F] [NumberField E] [Algebra F E] [IsGalois F E]
    (hcx : IsTotallyComplex E) {p : ℕ} [Fact p.Prime]
    [NeZero (Nat.card (E ≃ₐ[F] E) : ZMod p)]
    (L A_H : FDRep (ZMod p) (E ≃ₐ[F] E)) (hdimL : finrank (ZMod p) L = 1)
    (w₀ : InfinitePlace F → InfinitePlace E)
    (hw₀ : ∀ v : InfinitePlace F, (w₀ v).comap (algebraMap F E) = v)
    (hL_conj : ∀ (v : InfinitePlace F) (hv : v.IsReal) (x : L),
      L.ρ (TauCeti.NumberField.complexConjugationAt F (w₀ v)
        (InfinitePlace.isRamified_iff.mpr ⟨hcx.isComplex (w₀ v), (hw₀ v).symm ▸ hv⟩)) x = -x) :
    let _ := Classical.decPred (fun v : InfinitePlace F ↦ v.IsReal)
    finrankTensorInvariantsK0 A_H
        (fdRepK0RingEquiv (ZMod p) (E ≃ₐ[F] E)
          (ExactK0.of (FDRep.of (Representation.dual L.ρ))) *
          permK0 (ZMod p) (E ≃ₐ[F] E) (InfinitePlace E)) =
      ∑ v : InfinitePlace F,
        if hv : v.IsReal then
          (finrank (ZMod p) A_H : ℤ) -
            finrank (ZMod p) (LinearMap.ker (A_H.ρ (TauCeti.NumberField.complexConjugationAt F
              (w₀ v) (InfinitePlace.isRamified_iff.mpr
                ⟨hcx.isComplex (w₀ v), (hw₀ v).symm ▸ hv⟩)) - LinearMap.id))
        else (finrank (ZMod p) A_H : ℤ) := by
  intro _
  let H := E ≃ₐ[F] E
  have hndvdH : ¬ p ∣ Nat.card H := fun hd ↦
    NeZero.ne (Nat.card H : ZMod p) ((ZMod.natCast_eq_zero_iff _ p).mpr hd)
  let L_dual : FDRep (ZMod p) H := FDRep.of (Representation.dual L.ρ)
  rw [permK0_infinitePlace_decomp (ZMod p) w₀ hw₀, Finset.mul_sum, _root_.map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  let S := MulAction.stabilizer H (w₀ v)
  have hndvdS : ¬ p ∣ Nat.card S := fun hd ↦ hndvdH (hd.trans (Subgroup.card_subgroup_dvd_card S))
  have _ : NeZero (Nat.card S : ZMod p) := ⟨fun h0 ↦ hndvdS ((ZMod.natCast_eq_zero_iff _ p).mp h0)⟩
  rw [coprime_euler_rhs_term S L_dual A_H]
  let resS : FDRep (ZMod p) S := (Action.res (FGModuleCat (ZMod p)) S.subtype).obj (L_dual ⊗ A_H)
  by_cases hv : v.IsReal
  · simp only [hv, ↓reduceDIte]
    have hw_ram : (w₀ v).IsRamified F :=
      InfinitePlace.isRamified_iff.mpr ⟨hcx.isComplex (w₀ v), (hw₀ v).symm ▸ hv⟩
    let c_w := TauCeti.NumberField.complexConjugationAt F (w₀ v) hw_ram
    let cS : S := ⟨c_w, TauCeti.NumberField.complexConjugationAt_mem_stabilizer F (w₀ v) hw_ram⟩
    have hcS_sq : cS * cS = 1 := Subtype.ext <| by
      have ho : orderOf c_w = 2 := TauCeti.NumberField.orderOf_complexConjugationAt F (w₀ v) hw_ram
      have hp2 := pow_orderOf_eq_one c_w
      rwa [ho, sq] at hp2
    have hcS_ne : cS ≠ 1 := fun h ↦
      TauCeti.NumberField.complexConjugationAt_ne_one F (w₀ v) hw_ram (congrArg Subtype.val h)
    have hS_pair : ∀ s : S, s = 1 ∨ s = cS := fun s ↦ by
      have hs : s.1 ∈ ({1, c_w} : Set H) := by
        rw [← TauCeti.NumberField.coe_stabilizer_eq_pair F (w₀ v) hw_ram]
        exact s.2
      rcases hs with h1 | h2
      · exact Or.inl (Subtype.ext h1)
      · exact Or.inr (Subtype.ext h2)
    let L_S : FDRep (ZMod p) S := (Action.res (FGModuleCat (ZMod p)) S.subtype).obj L
    let A_S : FDRep (ZMod p) S := (Action.res (FGModuleCat (ZMod p)) S.subtype).obj A_H
    let LA_S : FDRep (ZMod p) S := FDRep.of (Representation.dual L_S.ρ) ⊗ A_S
    have hinv_eq : Representation.invariants resS.ρ = Representation.invariants LA_S.ρ := by
      ext t
      rfl
    have hdim := finrank_invariants_dualLine_tprod_of_orderTwo cS hcS_sq hcS_ne hS_pair L_S A_S
      hdimL (fun x ↦ hL_conj v hv x)
    rw [hinv_eq]
    have hdimA : finrank (ZMod p) A_S = finrank (ZMod p) A_H := rfl
    have hker : LinearMap.ker (A_S.ρ cS - LinearMap.id) =
        LinearMap.ker (A_H.ρ c_w - LinearMap.id) := rfl
    rw [hdimA, hker] at hdim
    exact eq_sub_of_add_eq (by exact_mod_cast hdim)
  · simp only [hv, ↓reduceDIte]
    have hS_bot : S = ⊥ :=
      (InfinitePlace.isUnramified_iff.mpr (Or.inr
        ((hw₀ v).symm ▸ InfinitePlace.not_isReal_iff_isComplex.mp hv))).stabilizer_eq_bot
    have htop : Representation.invariants resS.ρ = ⊤ :=
      eq_top_iff.mpr fun t _ s ↦ by
        have hs1 : s = 1 := Subtype.ext (Subgroup.mem_bot.mp (hS_bot ▸ s.2))
        rw [hs1, _root_.map_one]
        rfl
    rw [htop, finrank_top]
    have hdim : finrank (ZMod p) (L_dual ⊗ A_H : FDRep (ZMod p) H) = finrank (ZMod p) A_H := by
      change finrank (ZMod p) (Module.Dual (ZMod p) L ⊗[ZMod p] A_H) = finrank (ZMod p) A_H
      rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq, hdimL, one_mul]
    exact_mod_cast hdim

private theorem intermediateField_comap_norm {F E : IntermediateField ℚ (SeparableClosure ℚ)}
    [Algebra F E] (halg : ∀ a : F, ((algebraMap F E a : E) : SeparableClosure ℚ) = a.1)
    (v : InfinitePlace F) (w : InfinitePlace E) (hw : w.comap (algebraMap F E) = v)
    (a : F) (b : E) (hba : b.1 = a.1) :
    ‖w.embedding b‖ = ‖v.embedding a‖ := by
  have hb : b = algebraMap F E a := Subtype.ext (hba.trans (halg a).symm)
  rw [hb, InfinitePlace.norm_embedding_eq w, ← InfinitePlace.comap_apply, hw,
    ← InfinitePlace.norm_embedding_eq v]

private theorem finrank_ker_sub_id_eq_of_act_eq {p : ℕ} [NeZero p] {U H : Type} [Group U]
    [Group H] (V : Subgroup U) [V.Normal] (eGal : U ⧸ V ≃* H)
    (A : FDRep (ZMod p) (U ⧸ V)) (c : H) (u_w c₀ : U)
    (hact : eGal (QuotientGroup.mk u_w) = c) (hconj : IsConj u_w c₀) :
    finrank (ZMod p) (LinearMap.ker ((FDRep.of (A.ρ.comp eGal.symm.toMonoidHom)).ρ c -
        LinearMap.id)) =
      finrank (ZMod p) (fixedSubspaceOfSMul (p := p) (M := QuotInflMod A) c₀) := by
  let e : LinearMap.ker ((FDRep.of (A.ρ.comp eGal.symm.toMonoidHom)).ρ c - LinearMap.id) ≃ₗ[ZMod p]
      fixedSubspaceOfSMul (p := p) (M := QuotInflMod A) u_w :=
    { toFun := fun x ↦ ⟨x.1, by
        let v : A := x.1
        have hx : (A.ρ.comp eGal.symm.toMonoidHom) c v = v := sub_eq_zero.mp x.2
        rw [← hact, rep_comp_mulEquiv_symm_apply A.ρ eGal (QuotientGroup.mk u_w) v] at hx
        exact (mem_fixedSubspaceOfSMul_iff (p := p) (M := QuotInflMod A) u_w _).mpr hx⟩
      invFun := fun x ↦ ⟨x.1, by
        let v : A := x.1
        change (A.ρ.comp eGal.symm.toMonoidHom) c v - v = 0
        rw [sub_eq_zero, ← hact, rep_comp_mulEquiv_symm_apply A.ρ eGal (QuotientGroup.mk u_w) v]
        exact (mem_fixedSubspaceOfSMul_iff (p := p) (M := QuotInflMod A) u_w _).mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.finrank_eq.trans (finrank_fixedSubspaceOfSMul_eq_of_isConj (p := p) (M := QuotInflMod A)
    hconj)

private theorem coprime_euler_rhs_of_lift {p : ℕ} [Fact p.Prime]
    {F E U R : Type} [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (hcx : IsTotallyComplex E)
    [Group U] (V : Subgroup U) [V.Normal] (eGal : U ⧸ V ≃* (E ≃ₐ[F] E))
    [NeZero (Nat.card (E ≃ₐ[F] E) : ZMod p)]
    (A : FDRep (ZMod p) (U ⧸ V))
    [AddCommGroup R] [Module (ZMod p) R] [Module.Finite (ZMod p) R]
    (ρQ : Representation (ZMod p) (U ⧸ V) R) (hR_dim : finrank (ZMod p) R = 1)
    (c₀ : ∀ v : InfinitePlace F, v.IsReal → U)
    (hlift : ∀ (v : InfinitePlace F) (hv : v.IsReal) (w : InfinitePlace E),
      w.comap (algebraMap F E) = v → ∀ hw_ram : w.IsRamified F,
      ∃ u_w : U,
        eGal (QuotientGroup.mk u_w) = TauCeti.NumberField.complexConjugationAt F w hw_ram ∧
        (∀ r : R, ρQ (QuotientGroup.mk u_w) r = -r) ∧
        IsConj u_w (c₀ v hv)) :
    let _ := Classical.decPred (fun v : InfinitePlace F ↦ v.IsReal)
    let H := E ≃ₐ[F] E
    let ρL : Representation (ZMod p) H R := ρQ.comp eGal.symm.toMonoidHom
    let A_H : FDRep (ZMod p) H := FDRep.of (A.ρ.comp eGal.symm.toMonoidHom)
    finrankTensorInvariantsK0 A_H
        (fdRepK0RingEquiv (ZMod p) H (ExactK0.of (FDRep.of (Representation.dual ρL))) *
          permK0 (ZMod p) H (InfinitePlace E)) =
      ∑ v : InfinitePlace F,
        if hv : v.IsReal then
          (finrank (ZMod p) A : ℤ) -
            finrank (ZMod p) (fixedSubspaceOfSMul (p := p) (M := QuotInflMod A) (c₀ v hv))
        else (finrank (ZMod p) A : ℤ) := by
  intro _ H ρL A_H
  let w₀ : InfinitePlace F → InfinitePlace E := fun v ↦ (InfinitePlace.comap_surjective v).choose
  have hw₀ : ∀ v : InfinitePlace F, (w₀ v).comap (algebraMap F E) = v :=
    fun v ↦ (InfinitePlace.comap_surjective v).choose_spec
  let L : FDRep (ZMod p) H := FDRep.of ρL
  have hL_conj : ∀ (v : InfinitePlace F) (hv : v.IsReal) (x : L),
      L.ρ (TauCeti.NumberField.complexConjugationAt F (w₀ v)
        (InfinitePlace.isRamified_iff.mpr ⟨hcx.isComplex (w₀ v), (hw₀ v).symm ▸ hv⟩)) x = -x :=
    fun v hv x ↦ by
      obtain ⟨u_w, hu_eq, hu_roots, _⟩ := hlift v hv (w₀ v) (hw₀ v)
        (InfinitePlace.isRamified_iff.mpr ⟨hcx.isComplex (w₀ v), (hw₀ v).symm ▸ hv⟩)
      rw [← hu_eq]
      exact (rep_comp_mulEquiv_symm_apply ρQ eGal (QuotientGroup.mk u_w) x).trans (hu_roots x)
  refine (coprime_euler_rhs_abstract hcx L A_H hR_dim w₀ hw₀ hL_conj).trans ?_
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v.IsReal
  · simp only [hv, ↓reduceDIte]
    let c_v : H := TauCeti.NumberField.complexConjugationAt F (w₀ v)
      (InfinitePlace.isRamified_iff.mpr ⟨hcx.isComplex (w₀ v), (hw₀ v).symm ▸ hv⟩)
    obtain ⟨u_w, hu_eq, _, hu_conj⟩ := hlift v hv (w₀ v) (hw₀ v)
      (InfinitePlace.isRamified_iff.mpr ⟨hcx.isComplex (w₀ v), (hw₀ v).symm ▸ hv⟩)
    have hker_dim := finrank_ker_sub_id_eq_of_act_eq V eGal A c_v u_w (c₀ v hv) hu_eq hu_conj
    exact congrArg (fun n : ℕ ↦ (finrank (ZMod p) A : ℤ) - (n : ℤ)) hker_dim
  · simp only [hv, ↓reduceDIte]
    rfl

private theorem q0_complexConjugationAt_lift (p N : ℕ) [Fact p.Prime]
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup)
    (hVplus : openSubgroupMap U V.toOpenSubgroup ≤ q0PlusOpenSubgroup p N)
    (v : InfinitePlace (q0FixedField p N U)) (hv : v.IsReal)
    (w : InfinitePlace (q0FixedField p N (openSubgroupMap U V.toOpenSubgroup))) :
    let V' := openSubgroupMap U V.toOpenSubgroup
    let F := q0FixedField p N U
    let E := q0FixedField p N V'
    let _ : Algebra F E := instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
    have _ : IsGalois F E := isGalois_q0FixedField_openSubgroupMap p N U V
    let _ : Module (ZMod p) (q0RootsAddSubgroup p N) := q0RootsZModModule p N
    w.comap (algebraMap F E) = v →
    ∀ hw_ram : w.IsRamified F,
      ∃ u_w : U.toSubgroup,
        q0FixedFieldQuotEquivGal p N U V (QuotientGroup.mk u_w) =
          TauCeti.NumberField.complexConjugationAt F w hw_ram ∧
        (∀ r : q0RootsAddSubgroup p N, q0RootsRepQuot p N U V hVplus (QuotientGroup.mk u_w) r =
          -r) ∧
        IsConj u_w (q0RealConj p N U v hv) := by
  intro V' F E _ _ _ hw hw_ram
  have hnorm : ∀ (a : F) (b : E), b.1 = a.1 → ‖w.embedding b‖ = ‖v.embedding a‖ :=
    intermediateField_comap_norm
      (instAlgebraQ0FixedFieldOfLe_algebraMap_val p N (openSubgroupMap_le U V.toOpenSubgroup))
      v w hw
  obtain ⟨u_w, hu_emb, hu_roots, hu_conj⟩ := exists_q0RealConj_lift_of_comap p N U V v hv w hnorm
  have hact_eq : ∀ x : E,
      (q0FixedFieldQuotEquivGal p N U V (QuotientGroup.mk u_w)) x = q0FixedFieldAct p N U V u_w x :=
    fun x ↦ AlgEquiv.congr_fun (q0FixedFieldQuotEquivGal_mk p N U V u_w) x
  have hu_emb' : ∀ x : E,
      star (w.embedding x) = w.embedding ((q0FixedFieldQuotEquivGal p N U V (QuotientGroup.mk u_w))
        x) :=
    fun x ↦ (hu_emb x).trans (congrArg w.embedding (hact_eq x).symm)
  exact ⟨u_w, TauCeti.NumberField.eq_complexConjugationAt F hw_ram (RingHom.ext hu_emb'),
    fun r ↦ (q0RootsRepQuot_apply_mk p N U V hVplus u_w r).trans (hu_roots r), hu_conj⟩

private theorem coprime_euler_rhs_eq (p N : ℕ) [Fact p.Prime]
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup)
    (hVplus : openSubgroupMap U V.toOpenSubgroup ≤ q0PlusOpenSubgroup p N)
    (hcop : V.toSubgroup.index.Coprime p)
    (A : FDRep (ZMod p) (U.toSubgroup ⧸ V.toSubgroup)) :
    let _ := Classical.decPred (fun v : InfinitePlace (q0FixedField p N U) ↦ v.IsReal)
    let V' := openSubgroupMap U V.toOpenSubgroup
    let F := q0FixedField p N U
    let E := q0FixedField p N V'
    let _ : Algebra F E := instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
    let H := E ≃ₐ[F] E
    let eGal := q0FixedFieldQuotEquivGal p N U V
    let _ : Module (ZMod p) (q0RootsAddSubgroup p N) := q0RootsZModModule p N
    let _ : Module.Finite (ZMod p) (q0RootsAddSubgroup p N) := Module.Finite.of_finite
    let ρL : Representation (ZMod p) H (q0RootsAddSubgroup p N) :=
      (q0RootsRepQuot p N U V hVplus).comp eGal.symm.toMonoidHom
    let A_H : FDRep (ZMod p) H := FDRep.of (A.ρ.comp eGal.symm.toMonoidHom)
    have _ : NeZero (Nat.card H : ZMod p) := neZero_card_gal_of_coprime p N U V hcop
    finrankTensorInvariantsK0 A_H
        (fdRepK0RingEquiv (ZMod p) H (ExactK0.of (FDRep.of (Representation.dual ρL))) *
          permK0 (ZMod p) H (InfinitePlace E)) =
      ∑ v : InfinitePlace F,
        if hv : v.IsReal then
          (finrank (ZMod p) A : ℤ) -
            finrank (ZMod p) (q0RealPlaceFixedSubspace p N U v hv (QuotInflMod A))
        else (finrank (ZMod p) A : ℤ) := by
  intro _ V' F E _ H eGal _ _ _ _ _
  have _ : IsGalois F E := isGalois_q0FixedField_openSubgroupMap p N U V
  have hcx : IsTotallyComplex E := isTotallyComplex_q0FixedField_of_le_plus p N hVplus
  refine (coprime_euler_rhs_of_lift hcx V.toSubgroup eGal A (q0RootsRepQuot p N U V hVplus)
    (finrank_q0RootsAddSubgroup p N) (q0RealConj p N U)
    (fun v hv w hw hw_ram ↦ q0_complexConjugationAt_lift p N U V hVplus v hv w hw hw_ram)).trans ?_
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v.IsReal
  · simp only [hv, ↓reduceDIte]
    have hsub : fixedSubspaceOfSMul (p := p) (M := QuotInflMod A) (q0RealConj p N U v hv) =
        q0RealPlaceFixedSubspace p N U v hv (QuotInflMod A) :=
      Submodule.ext fun m ↦
        (mem_fixedSubspaceOfSMul_iff (p := p) (M := QuotInflMod A) (q0RealConj p N U v hv) m).trans
          (mem_q0RealPlaceFixedSubspace_iff p N U v hv (QuotInflMod A) m).symm
    rw [hsub]
  · simp only [hv, ↓reduceDIte]

private theorem finite_h1_q0SUnits_V (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup) :
    have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
    have _ : TotallyDisconnectedSpace U.toSubgroup := Subtype.totallyDisconnectedSpace
    have _ : CompactSpace V.toSubgroup :=
      isCompact_iff_compactSpace.mp (V.toSubgroup.isClosed_of_isOpen V.isOpen).isCompact
    Finite (continuousCohomology 1
      (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N))) := by
  intro _ _ _
  let V' := openSubgroupMap U V.toOpenSubgroup
  have _ : CompactSpace V'.toSubgroup := compactSpace_openSubgroup V'
  have _ : Finite (continuousCohomology 1
      (ofDiscreteModule ℤ V'.toSubgroup (q0SUnitsAddSubgroup p N))) :=
    finite_h1_q0SUnits p N hN V'
  let eCont := AddEquiv.ofBijective _
    (ContinuousCohomology.map_ofDiscreteModulePair_bijective_of_continuousMulEquiv
      (openSubgroupMapEquiv U V.toOpenSubgroup)
      (LinearEquiv.refl ℤ (q0SUnitsAddSubgroup p N)) (fun v m ↦ by
        change (openSubgroupMapEquiv U V.toOpenSubgroup v).1 • m = v.1.1 • m
        rw [openSubgroupMapEquiv_apply_val]) 1)
  exact Finite.of_equiv _ eCont.toEquiv

private theorem kummer_brauer_sum_abstract {G H R SU : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    (V : Subgroup G) [V.Normal] [CompactSpace V] [Group H] [Finite H] (eGal : G ⧸ V ≃* H)
    [AddCommGroup R] [TopologicalSpace R] [DiscreteTopology R]
    [DistribMulAction G R]
    [AddCommGroup SU] [TopologicalSpace SU] [DiscreteTopology SU]
    [DistribMulAction G SU] [ContinuousSMul G SU]
    (p : ℕ) [Fact p.Prime] (hpR : ∀ r : R, p • r = 0)
    (S : DiscreteShortExact G R SU SU) (hproj : ∀ u : SU, S.proj u = p • u)
    [Finite (continuousCohomology 0 (ofDiscreteModule ℤ V R))]
    [Finite (continuousCohomology 1 (ofDiscreteModule ℤ V R))]
    [Finite (continuousCohomology 2 (ofDiscreteModule ℤ V R))]
    [Finite (continuousCohomology 1 (ofDiscreteModule ℤ V SU))]
    [Finite (QuotSMulTop (p : ℤ) (CohomAddGroup (continuousCohomology 0
      (ofDiscreteModule ℤ V SU))))]
    [Finite (Submodule.torsionBy ℤ (CohomAddGroup (continuousCohomology 0
      (ofDiscreteModule ℤ V SU))) (p : ℤ))]
    [Finite (Submodule.torsionBy ℤ (CohomAddGroup (continuousCohomology 2
      (ofDiscreteModule ℤ V SU))) (p : ℤ))]
    (P Q : ExactK0 (finiteModulesExactStructure (ZMod p)[H]))
    (hd0 :
      let _ : DistribMulAction H (continuousCohomology 0 (ofDiscreteModule ℤ V SU)) :=
        conjQuotDistribMulAction V eGal 0
      let _ : DistribMulAction H (CohomAddGroup (continuousCohomology 0
          (ofDiscreteModule ℤ V SU))) := instDistribMulActionCohomAddGroup
      latticeDefect (ZMod p) H p (CohomAddGroup (continuousCohomology 0
        (ofDiscreteModule ℤ V SU))) + 1 = P + Q)
    (hbr :
      let _ : DistribMulAction H (continuousCohomology 2 (ofDiscreteModule ℤ V SU)) :=
        conjQuotDistribMulAction V eGal 2
      let _ : DistribMulAction H (CohomAddGroup (continuousCohomology 2
          (ofDiscreteModule ℤ V SU))) := instDistribMulActionCohomAddGroup
      have _ : Module.Finite ℤ (Submodule.torsionBy ℤ (CohomAddGroup (continuousCohomology 2
          (ofDiscreteModule ℤ V SU))) (p : ℤ)) := AddMonoid.FG.to_moduleFinite_int
      reductionK0 (ZMod p) ((Representation.ofDistribMulAction ℤ H
        (CohomAddGroup (continuousCohomology 2 (ofDiscreteModule ℤ V SU)))).torsionBy p) + 1 = Q) :
    let _ : Module (ZMod p) (continuousCohomology 0 (ofDiscreteModule ℤ V R)) :=
      moduleZModContinuousCohomology p hpR 0
    let _ : Module (ZMod p) (continuousCohomology 1 (ofDiscreteModule ℤ V R)) :=
      moduleZModContinuousCohomology p hpR 1
    let _ : Module (ZMod p) (continuousCohomology 2 (ofDiscreteModule ℤ V R)) :=
      moduleZModContinuousCohomology p hpR 2
    let _ : DistribMulAction H (continuousCohomology 0 (ofDiscreteModule ℤ V R)) :=
      conjQuotDistribMulAction V eGal 0
    let _ : DistribMulAction H (continuousCohomology 1 (ofDiscreteModule ℤ V R)) :=
      conjQuotDistribMulAction V eGal 1
    let _ : DistribMulAction H (continuousCohomology 2 (ofDiscreteModule ℤ V R)) :=
      conjQuotDistribMulAction V eGal 2
    have _ : Module.Finite (ZMod p) (continuousCohomology 0 (ofDiscreteModule ℤ V R)) :=
      Module.Finite.of_finite
    have _ : Module.Finite (ZMod p) (continuousCohomology 1 (ofDiscreteModule ℤ V R)) :=
      Module.Finite.of_finite
    have _ : Module.Finite (ZMod p) (continuousCohomology 2 (ofDiscreteModule ℤ V R)) :=
      Module.Finite.of_finite
    have _ : Module.Finite (ZMod p)[H] (Representation.ofDistribMulAction (ZMod p) H
        (continuousCohomology 0 (ofDiscreteModule ℤ V R))).asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
    have _ : Module.Finite (ZMod p)[H] (Representation.ofDistribMulAction (ZMod p) H
        (continuousCohomology 1 (ofDiscreteModule ℤ V R))).asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
    have _ : Module.Finite (ZMod p)[H] (Representation.ofDistribMulAction (ZMod p) H
        (continuousCohomology 2 (ofDiscreteModule ℤ V R))).asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
    (ExactK0.of (FGModuleCat.of (ZMod p)[H] (Representation.ofDistribMulAction (ZMod p) H
        (continuousCohomology 1 (ofDiscreteModule ℤ V R))).asModule) :
      ExactK0 (finiteModulesExactStructure (ZMod p)[H])) -
    ExactK0.of (FGModuleCat.of (ZMod p)[H] (Representation.ofDistribMulAction (ZMod p) H
        (continuousCohomology 0 (ofDiscreteModule ℤ V R))).asModule) -
    ExactK0.of (FGModuleCat.of (ZMod p)[H] (Representation.ofDistribMulAction (ZMod p) H
        (continuousCohomology 2 (ofDiscreteModule ℤ V R))).asModule) = P := by
  intro _ _ _ _ _ _ _ _ _ _ _ _
  have _ : Finite (CohomAddGroup (continuousCohomology 1 (ofDiscreteModule ℤ V SU))) :=
    Finite.of_equiv _ (cohomAddGroupEquiv _).symm.toEquiv
  let _ : DistribMulAction H (continuousCohomology 0 (ofDiscreteModule ℤ V SU)) :=
    conjQuotDistribMulAction V eGal 0
  let _ : DistribMulAction H (continuousCohomology 1 (ofDiscreteModule ℤ V SU)) :=
    conjQuotDistribMulAction V eGal 1
  let _ : DistribMulAction H (continuousCohomology 2 (ofDiscreteModule ℤ V SU)) :=
    conjQuotDistribMulAction V eGal 2
  let _ : DistribMulAction H (CohomAddGroup (continuousCohomology 0
      (ofDiscreteModule ℤ V SU))) := instDistribMulActionCohomAddGroup
  let _ : DistribMulAction H (CohomAddGroup (continuousCohomology 1
      (ofDiscreteModule ℤ V SU))) := instDistribMulActionCohomAddGroup
  let _ : DistribMulAction H (CohomAddGroup (continuousCohomology 2
      (ofDiscreteModule ℤ V SU))) := instDistribMulActionCohomAddGroup
  have h0 := kummer_k0_deg0 V eGal p hpR S hproj
  have h1 := kummer_k0_step V eGal p hpR S hproj 0
  have h2 := kummer_k0_step V eGal p hpR S hproj 1
  have hd1 : latticeDefect (ZMod p) H p (CohomAddGroup (continuousCohomology 1
      (ofDiscreteModule ℤ V SU))) = 0 := latticeDefect_eq_zero_of_finite (ZMod p) H p _
  dsimp only at h0 h1 h2 hd0 hbr
  rw [latticeDefect_def] at hd0 hd1
  exact addCommGroup_kummer_combine h0 h1 h2 hd0 hd1 hbr

private theorem untwist_eval_abstract {G H : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (V : OpenNormalSubgroup G) [CompactSpace V.toSubgroup]
    [Group H] [Finite H] (eGal : G ⧸ V.toSubgroup ≃* H)
    (p : ℕ) [Fact p.Prime] (hcop : V.toSubgroup.index.Coprime p)
    [NeZero (Nat.card H : ZMod p)]
    (A : FDRep (ZMod p) (G ⧸ V.toSubgroup))
    {R : Type} [AddCommGroup R] [Module (ZMod p) R] [Module.Finite (ZMod p) R]
    [TopologicalSpace R] [DiscreteTopology R] [DistribMulAction G R]
    (ρL : Representation (ZMod p) H R) (hL_dim : finrank (ZMod p) R = 1)
    (hV_triv : ∀ v ∈ V.toSubgroup, ∀ r : R, v • r = r)
    (hL_act : ∀ (u : G) (r : R), ρL (eGal (QuotientGroup.mk u)) r = u • r)
    (hFinZ : ∀ n : ℕ, n ≤ 2 →
      let _ : DistribMulAction G (ZMod p) := trivialZModAction p G
      let _ : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
      Finite (continuousCohomology n (ofDiscreteModule ℤ V.toSubgroup (ZMod p))))
    [Finite (continuousCohomology 0 (ofDiscreteModule ℤ V.toSubgroup R))]
    [Finite (continuousCohomology 1 (ofDiscreteModule ℤ V.toSubgroup R))]
    [Finite (continuousCohomology 2 (ofDiscreteModule ℤ V.toSubgroup R))]
    (P : ExactK0 (finiteModulesExactStructure (ZMod p)[H]))
    (hR_sum :
      let _ : Module (ZMod p) (continuousCohomology 0 (ofDiscreteModule ℤ V.toSubgroup R)) :=
        moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) 0
      let _ : Module (ZMod p) (continuousCohomology 1 (ofDiscreteModule ℤ V.toSubgroup R)) :=
        moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) 1
      let _ : Module (ZMod p) (continuousCohomology 2 (ofDiscreteModule ℤ V.toSubgroup R)) :=
        moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) 2
      let _ : DistribMulAction H (continuousCohomology 0 (ofDiscreteModule ℤ V.toSubgroup R)) :=
        conjQuotDistribMulAction V.toSubgroup eGal 0
      let _ : DistribMulAction H (continuousCohomology 1 (ofDiscreteModule ℤ V.toSubgroup R)) :=
        conjQuotDistribMulAction V.toSubgroup eGal 1
      let _ : DistribMulAction H (continuousCohomology 2 (ofDiscreteModule ℤ V.toSubgroup R)) :=
        conjQuotDistribMulAction V.toSubgroup eGal 2
      have _ : Module.Finite (ZMod p)
          (continuousCohomology 0 (ofDiscreteModule ℤ V.toSubgroup R)) := Module.Finite.of_finite
      have _ : Module.Finite (ZMod p)
          (continuousCohomology 1 (ofDiscreteModule ℤ V.toSubgroup R)) := Module.Finite.of_finite
      have _ : Module.Finite (ZMod p)
          (continuousCohomology 2 (ofDiscreteModule ℤ V.toSubgroup R)) := Module.Finite.of_finite
      have _ : Module.Finite (ZMod p)[H] (Representation.ofDistribMulAction (ZMod p) H
          (continuousCohomology 0 (ofDiscreteModule ℤ V.toSubgroup R))).asModule :=
        Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
      have _ : Module.Finite (ZMod p)[H] (Representation.ofDistribMulAction (ZMod p) H
          (continuousCohomology 1 (ofDiscreteModule ℤ V.toSubgroup R))).asModule :=
        Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
      have _ : Module.Finite (ZMod p)[H] (Representation.ofDistribMulAction (ZMod p) H
          (continuousCohomology 2 (ofDiscreteModule ℤ V.toSubgroup R))).asModule :=
        Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[H] _
      (ExactK0.of (FGModuleCat.of (ZMod p)[H] (Representation.ofDistribMulAction (ZMod p) H
          (continuousCohomology 1 (ofDiscreteModule ℤ V.toSubgroup R))).asModule) :
        ExactK0 (finiteModulesExactStructure (ZMod p)[H])) -
      ExactK0.of (FGModuleCat.of (ZMod p)[H] (Representation.ofDistribMulAction (ZMod p) H
          (continuousCohomology 0 (ofDiscreteModule ℤ V.toSubgroup R))).asModule) -
      ExactK0.of (FGModuleCat.of (ZMod p)[H] (Representation.ofDistribMulAction (ZMod p) H
          (continuousCohomology 2 (ofDiscreteModule ℤ V.toSubgroup R))).asModule) = P) :
    let A_H : FDRep (ZMod p) H := FDRep.of (A.ρ.comp eGal.symm.toMonoidHom)
    let _ : Module (ZMod p) (continuousCohomology 0 (ofDiscreteModule ℤ G (QuotInflMod A))) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) 0
    let _ : Module (ZMod p) (continuousCohomology 1 (ofDiscreteModule ℤ G (QuotInflMod A))) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) 1
    let _ : Module (ZMod p) (continuousCohomology 2 (ofDiscreteModule ℤ G (QuotInflMod A))) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) 2
    (finrank (ZMod p) (continuousCohomology 1 (ofDiscreteModule ℤ G (QuotInflMod A))) : ℤ) -
      finrank (ZMod p) (continuousCohomology 0 (ofDiscreteModule ℤ G (QuotInflMod A))) -
      finrank (ZMod p) (continuousCohomology 2 (ofDiscreteModule ℤ G (QuotInflMod A))) =
      finrankTensorInvariantsK0 A_H
        (fdRepK0RingEquiv (ZMod p) H (ExactK0.of (FDRep.of (Representation.dual ρL))) * P) := by
  intro A_H _ _ _
  have hu0 := untwist_cohom_k0_of_equiv V.toSubgroup eGal p ρL hV_triv hL_act 0
    (hFinZ 0 (Nat.zero_le 2))
  have hu1 := untwist_cohom_k0_of_equiv V.toSubgroup eGal p ρL hV_triv hL_act 1
    (hFinZ 1 (Nat.le_succ 1))
  have hu2 := untwist_cohom_k0_of_equiv V.toSubgroup eGal p ρL hV_triv hL_act 2
    (hFinZ 2 le_rfl)
  have hinv := fdRepK0RingEquiv_dual_mul_self_eq_one (FDRep.of ρL) hL_dim
  have hK0 := kummer_brauer_combine hR_sum hu0 hu1 hu2 hinv
  have hEval := congrArg (finrankTensorInvariantsK0 A_H) hK0
  rw [_root_.map_sub, _root_.map_sub,
    finrank_invariants_conjQuot_eq V eGal p hcop A 1 (hFinZ 1 (Nat.le_succ 1)),
    finrank_invariants_conjQuot_eq V eGal p hcop A 0 (hFinZ 0 (Nat.zero_le 2)),
    finrank_invariants_conjQuot_eq V eGal p hcop A 2 (hFinZ 2 le_rfl)] at hEval
  exact hEval

/-- **Coprime global Euler–Poincaré formula on `Q₀`**: for an open subgroup `U ≤ Q₀`, an open
normal subgroup `V ◁ U` of index coprime to `p` with `openSubgroupMap U V ≤ q0PlusOpenSubgroup p N`,
and any finite-dimensional `𝔽_p`-representation `A` of `U ⧸ V`,
`dim H¹(U, Inf A) - dim H⁰(U, Inf A) - dim H²(U, Inf A) =
  ∑_{v | ∞} (dim A - [v real] dim A^{c_v})`. -/
theorem coprime_euler_finrank_q0 (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (V : OpenNormalSubgroup U.toSubgroup)
    (hVplus : openSubgroupMap U V.toOpenSubgroup ≤ q0PlusOpenSubgroup p N)
    (hcop : V.toSubgroup.index.Coprime p)
    (A : FDRep (ZMod p) (U.toSubgroup ⧸ V.toSubgroup)) :
    let _ := Classical.decPred (fun v : InfinitePlace (q0FixedField p N U) ↦ v.IsReal)
    have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
    have _ : TotallyDisconnectedSpace U.toSubgroup := Subtype.totallyDisconnectedSpace
    let _ : Module (ZMod p) (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup
        (QuotInflMod A))) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) 0
    let _ : Module (ZMod p) (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup
        (QuotInflMod A))) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) 1
    let _ : Module (ZMod p) (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup
        (QuotInflMod A))) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) 2
    (finrank (ZMod p) (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup
        (QuotInflMod A))) : ℤ) -
      finrank (ZMod p) (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup
        (QuotInflMod A))) -
      finrank (ZMod p) (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup
        (QuotInflMod A))) =
      ∑ v : InfinitePlace (q0FixedField p N U),
        if hv : v.IsReal then
          (finrank (ZMod p) A : ℤ) -
            finrank (ZMod p) (q0RealPlaceFixedSubspace p N U v hv (QuotInflMod A))
        else (finrank (ZMod p) A : ℤ) := by
  intro _ _ _ _ _ _
  let V' := openSubgroupMap U V.toOpenSubgroup
  let F := q0FixedField p N U
  let E := q0FixedField p N V'
  let _ : Algebra F E := instAlgebraQ0FixedFieldOfLe p N (openSubgroupMap_le U V.toOpenSubgroup)
  let H := E ≃ₐ[F] E
  let eGal := q0FixedFieldQuotEquivGal p N U V
  let S_F := q0RamifiedFinset p N hN U
  let S_E := primesAbove (𝓞 F) (𝓞 E) (S_F : Set (HeightOneSpectrum (𝓞 F)))
  let _ : Finite S_E := (primesAbove_finite (𝓞 F) (𝓞 E) S_F.finite_toSet).to_subtype
  have _ : CompactSpace V.toSubgroup :=
    isCompact_iff_compactSpace.mp (V.toSubgroup.isClosed_of_isOpen V.isOpen).isCompact
  have _ : NeZero (Nat.card H : ZMod p) := neZero_card_gal_of_coprime p N U V hcop
  let _ : Module (ZMod p) (q0RootsAddSubgroup p N) := q0RootsZModModule p N
  have _ : Module.Finite (ZMod p) (q0RootsAddSubgroup p N) := Module.Finite.of_finite
  let ρL : Representation (ZMod p) H (q0RootsAddSubgroup p N) :=
    (q0RootsRepQuot p N U V hVplus).comp eGal.symm.toMonoidHom
  have _ : Finite (continuousCohomology 0
      (ofDiscreteModule ℤ V.toSubgroup (q0RootsAddSubgroup p N))) :=
    finite_q0Cohom_V p N hN U V (q0RootsAddSubgroup p N) (q0Roots_nsmul_eq_zero p N) 0
      (Nat.zero_le 2)
  have _ : Finite (continuousCohomology 1
      (ofDiscreteModule ℤ V.toSubgroup (q0RootsAddSubgroup p N))) :=
    finite_q0Cohom_V p N hN U V (q0RootsAddSubgroup p N) (q0Roots_nsmul_eq_zero p N) 1
      (Nat.le_succ 1)
  have _ : Finite (continuousCohomology 2
      (ofDiscreteModule ℤ V.toSubgroup (q0RootsAddSubgroup p N))) :=
    finite_q0Cohom_V p N hN U V (q0RootsAddSubgroup p N) (q0Roots_nsmul_eq_zero p N) 2 le_rfl
  have _ : Finite (continuousCohomology 1
      (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N))) :=
    finite_h1_q0SUnits_V p N hN U V
  have _ : Finite (QuotSMulTop (p : ℤ) (CohomAddGroup (continuousCohomology 0
      (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N))))) :=
    finite_quotSMulTop_h0_q0SUnits_V p N hN U V
  have _ : Finite (Submodule.torsionBy ℤ (CohomAddGroup (continuousCohomology 0
      (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N)))) (p : ℤ)) :=
    finite_torsionBy_h0_q0SUnits_V p N hN U V
  have _ : Finite (Submodule.torsionBy ℤ (CohomAddGroup (continuousCohomology 2
      (ofDiscreteModule ℤ V.toSubgroup (q0SUnitsAddSubgroup p N)))) (p : ℤ)) :=
    finite_torsionBy_h2_q0SUnits_V p N hN U V
  have hproj : ∀ x : q0SUnitsAddSubgroup p N,
      ((q0KummerShortExact p N).restrict U.toSubgroup).proj x = p • x := fun x ↦ by
    rw [DiscreteShortExact.restrict_proj, q0KummerShortExact_proj]
    rfl
  have hR_sum := kummer_brauer_sum_abstract V.toSubgroup eGal p (ZModModule.char_nsmul_eq_zero p)
    ((q0KummerShortExact p N).restrict U.toSubgroup) hproj
    (permK0 (ZMod p) H (InfinitePlace E)) (permK0 (ZMod p) H ↥S_E)
    (latticeDefect_h0_q0SUnits_eq p N hN U V)
    (h2Q0SUnits_torsion_k0 p N hN U V hVplus)
  have hV_triv : ∀ v ∈ V.toSubgroup, ∀ r : q0RootsAddSubgroup p N, v • r = r :=
    fun v hv r ↦ by
      have hv' : v.1 ∈ V'.toSubgroup := by
        have hmem := (openSubgroupMapEquiv U V.toOpenSubgroup ⟨v, hv⟩).2
        rwa [openSubgroupMapEquiv_apply_val] at hmem
      exact smul_q0Roots_eq_self_of_plus p N v.1
        ((mem_q0PlusOpenSubgroup_iff p N v.1).mp (hVplus hv')) r
  have hL_act : ∀ (u : U.toSubgroup) (r : q0RootsAddSubgroup p N),
      ρL (eGal (QuotientGroup.mk u)) r = u • r := fun u r ↦
    (rep_comp_mulEquiv_symm_apply (q0RootsRepQuot p N U V hVplus) eGal
      (QuotientGroup.mk u) r).trans (q0RootsRepQuot_apply_mk p N U V hVplus u r)
  have hFinZ : ∀ n : ℕ, n ≤ 2 →
      let _ : DistribMulAction U.toSubgroup (ZMod p) := trivialZModAction p U.toSubgroup
      let _ : ContinuousSMul U.toSubgroup (ZMod p) := ⟨continuous_snd⟩
      Finite (continuousCohomology n (ofDiscreteModule ℤ V.toSubgroup (ZMod p))) := fun n hn ↦
    let _ : DistribMulAction (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) (ZMod p) :=
      trivialZModAction p _
    let _ : ContinuousSMul (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) (ZMod p) :=
      ⟨continuous_snd⟩
    finite_q0Cohom_V p N hN U V (ZMod p) (ZModModule.char_nsmul_eq_zero p) n hn
  exact (untwist_eval_abstract V eGal p hcop A ρL (finrank_q0RootsAddSubgroup p N)
    hV_triv hL_act hFinZ (permK0 (ZMod p) H (InfinitePlace E)) hR_sum).trans
    (coprime_euler_rhs_eq p N U V hVplus hcop A)

end ArchimedeanEuler

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
