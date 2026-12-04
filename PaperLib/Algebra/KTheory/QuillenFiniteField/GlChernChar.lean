/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlChernBundle
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomTorus

import Mathlib.Analysis.Convex.Contractible
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Topology.Covering.Quotient
import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
import TauCeti.AlgebraicTopology.Cohomology.Local.Basic
import TauCeti.AlgebraicTopology.Cohomology.Relative
import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import TauCeti.Topology.VectorBundle.EulerClass
import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
import TauCeti.Topology.VectorBundle.Orientation.ThomClass
import TauCeti.Topology.VectorBundle.Smul

/-!
# Character Line Bundles, Mod-`ℓ` Nonvanishing via `K(ℤ, 1)`, and Primitivity

Building on `GlChernBundle`, this module constructs the primitive cyclic character
`primitiveCyclicChar n : CyclicGrp n →* ℂˣ`, proves mod-`ℓ` nonvanishing of its top Chern class
via the contractible quotient covering `(EC_n × ℂ) / ℤ ≃ L_{χ_n} \ {0}` for every prime `ℓ ∣ n`,
and proves primitivity of `cyclicRingX ℓ n` via an explicit carry 2-cocycle, yielding exact
additivity `c_1(L_{χ₁ * χ₂}) = c_1(L_{χ₁}) + c_1(L_{χ₂})` for finite-order character bundles.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies **76**,
  Princeton Univ. Press, 1974, §§9–10, §14.
* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§4–7.
-/

public noncomputable section

open Bundle CategoryTheory Limits MonoidalCategory Module Set Topology TauCeti
  VectorBundleOrientation
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField


section CharacterChern

private lemma pow_card_cyclicGrpGen (n : ℕ) : (cyclicGrpGen n) ^ n = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  change n • (1 : ZMod n) = 0
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]

private lemma orderOf_cyclicGrpGen (n : ℕ) [NeZero n] : orderOf (cyclicGrpGen n) = n := by
  refine orderOf_eq_of_pow_and_pow_div_prime (pow_card_cyclicGrpGen n) fun p hp hdvd hpow ↦ ?_
  have h0 : ((n / p : ℕ) : ZMod n) = 0 := by
    have h := congrArg Multiplicative.toAdd hpow
    rw [toAdd_pow, toAdd_one] at h
    change (n / p : ℕ) • (1 : ZMod n) = 0 at h
    simpa [nsmul_eq_mul] using h
  have hdvd' : n ∣ n / p := (ZMod.natCast_eq_zero_iff (n / p) n).mp h0
  have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hdvd)
    hp.pos
  have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne n)) hp.one_lt
  exact absurd (Nat.le_of_dvd hpos hdvd') (not_le.mpr hlt)

/-- Primitive complex character `χ_n : CyclicGrp n →* ℂˣ` sending `g^k ↦ exp(2πi k / n)`. -/
def primitiveCyclicChar (n : ℕ) [NeZero n] : CyclicGrp n →* ℂˣ where
  toFun x :=
    Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * ((ZMod.val (Multiplicative.toAdd x) : ℂ) /
      (n : ℂ)))) (Complex.exp_ne_zero _)
  map_one' := by
    apply Units.ext
    simp [toAdd_one]
  map_mul' x y := by
    apply Units.ext
    change Complex.exp _ = Complex.exp _ * Complex.exp _
    rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    let a := ZMod.val (Multiplicative.toAdd x)
    let b := ZMod.val (Multiplicative.toAdd y)
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hval : (ZMod.val (Multiplicative.toAdd (x * y)) : ℤ) =
        (a : ℤ) + (b : ℤ) - (n : ℤ) * ((a + b) / n : ℕ) := by
      have hm : Multiplicative.toAdd (x * y) =
          Multiplicative.toAdd x + Multiplicative.toAdd y := toAdd_mul x y
      rw [hm, ZMod.val_add]
      have hdiv := Nat.div_add_mod (a + b) n
      zify at hdiv ⊢
      linarith
    refine ⟨-(((a + b) / n : ℕ) : ℤ), ?_⟩
    have hvalC : ((ZMod.val (Multiplicative.toAdd (x * y)) : ℕ) : ℂ) =
        (a : ℂ) + (b : ℂ) - (n : ℂ) * (((a + b) / n : ℕ) : ℂ) := by
      exact_mod_cast hval
    rw [hvalC]
    simp only [Int.cast_neg, Int.cast_natCast]
    dsimp only [a, b]
    field_simp [hn]
    ring

@[simp]
theorem primitiveCyclicChar_val (n : ℕ) [NeZero n] (x : CyclicGrp n) :
    ((primitiveCyclicChar n x : ℂˣ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((ZMod.val (Multiplicative.toAdd x) : ℂ) / (n : ℂ))) :=
  by rfl

private lemma primitiveCyclicChar_zpow (n : ℕ) [NeZero n] (k : ℤ) :
    ((primitiveCyclicChar n ((cyclicGrpGen n) ^ k) : ℂˣ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (n : ℂ))) := by
  have h1 : ((primitiveCyclicChar n (cyclicGrpGen n) : ℂˣ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((1 : ℂ) / (n : ℂ))) := by
    change Complex.exp _ = Complex.exp _
    rw [Complex.exp_eq_exp_iff_exists_int]
    have htoAdd : Multiplicative.toAdd (cyclicGrpGen n) = (1 : ZMod n) := rfl
    rw [htoAdd]
    rcases eq_or_ne n 1 with rfl | hne1
    · refine ⟨-1, ?_⟩
      have hv0 : ZMod.val (1 : ZMod 1) = 0 := by
        rw [Subsingleton.elim (1 : ZMod 1) 0, ZMod.val_zero]
      simp [hv0]
    · have _ : Fact (1 < n) := ⟨lt_of_le_of_ne (Nat.pos_of_ne_zero (NeZero.ne n)) hne1.symm⟩
      refine ⟨0, ?_⟩
      simp [ZMod.val_one]
  rw [map_zpow, Units.val_zpow_eq_zpow_val, h1, ← Complex.exp_int_mul]
  congr 1
  ring

/-- `Multiplicative ℤ` acts on `universalGSpace (CyclicGrp n) × ℂ` by
`k • (e, w) = (g^k • e, w + k / n)`. -/
@[instance_reducible]
private def intCoverAction (n : ℕ) :
    MulAction (Multiplicative ℤ) (universalGSpace (CyclicGrp n) × ℂ) where
  smul k p := ((cyclicGrpGen n) ^ (Multiplicative.toAdd k) • p.1,
    p.2 + (((Multiplicative.toAdd k : ℤ) : ℂ) / (n : ℂ)))
  one_smul p := by
    refine Prod.ext ?_ ?_
    · change (cyclicGrpGen n) ^ Multiplicative.toAdd (1 : Multiplicative ℤ) • p.1 = p.1
      simp [toAdd_one]
    · change p.2 + (((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℂ) / (n : ℂ)) = p.2
      simp [toAdd_one]
  mul_smul j k p := by
    refine Prod.ext ?_ ?_
    · change (cyclicGrpGen n) ^ Multiplicative.toAdd (j * k) • p.1 =
        (cyclicGrpGen n) ^ Multiplicative.toAdd j •
          ((cyclicGrpGen n) ^ Multiplicative.toAdd k • p.1)
      rw [← mul_smul, ← zpow_add, toAdd_mul]
    · change p.2 + (((Multiplicative.toAdd (j * k) : ℤ) : ℂ) / (n : ℂ)) =
        p.2 + (((Multiplicative.toAdd k : ℤ) : ℂ) / (n : ℂ)) +
          (((Multiplicative.toAdd j : ℤ) : ℂ) / (n : ℂ))
      rw [toAdd_mul, Int.cast_add, add_div]
      ring

/-- The `K(ℤ, 1)` covering map from `EC_n × ℂ` onto the punctured line bundle
`zeroSectionCompl (L_{χ_n})`. -/
private def intCoverMap (n : ℕ) [NeZero n] :
    universalGSpace (CyclicGrp n) × ℂ →
      zeroSectionCompl (Fin 1 → ℂ)
        ((isQuotientCoveringMap_classifyingSpaceProj (CyclicGrp n)).associatedFiniteRankBundle
          (Bundle.characterRep (primitiveCyclicChar n))).core.Fiber :=
  let hp := isQuotientCoveringMap_classifyingSpaceProj (CyclicGrp n)
  fun p ↦
    let b := classifyingSpaceProj (CyclicGrp n) p.1
    let eb := Function.surjInv hp.surjective b
    let g := hp.fiberEquivGroup ⟨p.1, rfl⟩ ⟨eb, Function.surjInv_eq hp.surjective b⟩
    let z : ℂ := ((primitiveCyclicChar n g : ℂˣ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * p.2)
    ⟨TotalSpace.mk' (Fin 1 → ℂ) b (fun _ : Fin 1 ↦ z),
      TauCeti.mem_zeroSectionCompl.mpr fun h0 ↦ by
        have h0' : (fun _ : Fin 1 ↦ z) = 0 := h0
        exact mul_ne_zero (Units.ne_zero _) (Complex.exp_ne_zero _) (congrFun h0' 0)⟩

private lemma intCoverMap_proj (n : ℕ) [NeZero n] (p : universalGSpace (CyclicGrp n) × ℂ) :
    (intCoverMap n p).1.proj = classifyingSpaceProj (CyclicGrp n) p.1 := rfl

private lemma intCoverMap_continuous (n : ℕ) [NeZero n] :
    Continuous (intCoverMap n) := by
  let hp := isQuotientCoveringMap_classifyingSpaceProj (CyclicGrp n)
  let L := hp.associatedFiniteRankBundle (Bundle.characterRep (primitiveCyclicChar n))
  refine Continuous.subtype_mk ?_ _
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  rw [FiberBundle.continuousAt_totalSpace]
  have hp_cont : Continuous (fun p : universalGSpace (CyclicGrp n) × ℂ ↦
      classifyingSpaceProj (CyclicGrp n) p.1) :=
    (continuous_classifyingSpaceProj (CyclicGrp n)).comp continuous_fst
  refine ⟨hp_cont.continuousAt, ?_⟩
  let b₀ := classifyingSpaceProj (CyclicGrp n) p₀.1
  let e₀ := Function.surjInv hp.surjective b₀
  let s := hp.isLocalHomeomorph.localInverseAt p₀.1
  have hs_mem : p₀.1 ∈ s.target := by
    have hself := hp.isLocalHomeomorph.localInverseAt_apply_self (x := p₀.1)
    rw [← hself]
    exact s.map_source (hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := p₀.1))
  let g₀ : CyclicGrp n := hp.fiberEquivGroup ⟨p₀.1, rfl⟩
    ⟨e₀, Function.surjInv_eq hp.surjective b₀⟩
  let c₀ : ℂ := ((primitiveCyclicChar n g₀ : ℂˣ) : ℂ)
  have hcont_chart : ContinuousAt (fun p : universalGSpace (CyclicGrp n) × ℂ ↦
      (fun _ : Fin 1 ↦ c₀ * Complex.exp (2 * Real.pi * Complex.I * p.2))) p₀ :=
    continuousAt_pi.2 fun _ ↦
      continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul continuous_snd.continuousAt))
  refine hcont_chart.congr_of_eventuallyEq ?_
  have hU1 : (fun p : universalGSpace (CyclicGrp n) × ℂ ↦ p.1) ⁻¹' s.target ∈ 𝓝 p₀ :=
    (s.open_target.preimage continuous_fst).mem_nhds hs_mem
  have hU2 : (fun p : universalGSpace (CyclicGrp n) × ℂ ↦
      classifyingSpaceProj (CyclicGrp n) p.1) ⁻¹' L.core.baseSet b₀ ∈ 𝓝 p₀ :=
    ((L.core.isOpen_baseSet b₀).preimage hp_cont).mem_nhds (L.mem_baseSet_self b₀)
  have hU3 : ∀ᶠ p in 𝓝 p₀, hp.deckChange p₀.1 e₀ (classifyingSpaceProj (CyclicGrp n) p.1) =
      hp.deckChange p₀.1 e₀ b₀ :=
    hp_cont.continuousAt.eventually (hp.eventually_deckChange_eq
      ⟨hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := p₀.1),
        by
          have he₀ : classifyingSpaceProj (CyclicGrp n) e₀ = b₀ :=
            Function.surjInv_eq hp.surjective b₀
          simpa only [he₀] using
            hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := e₀)⟩)
  filter_upwards [hU1, hU2, hU3] with p hp1 hp2 hp3
  rw [L.trivializationAt_core b₀, VectorBundleCore.localTriv_apply, L.indexAt_eq]
  ext i
  simp only [L, IsQuotientCoveringMap.coordChange_associatedFiniteRankBundle,
    Bundle.val_characterRep, smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul,
    ← mul_assoc]
  congr 1
  -- Show `deckChange eb e₀ b * fiberEquivGroup(p.1, eb) = g₀`!
  let b := classifyingSpaceProj (CyclicGrp n) p.1
  let eb := Function.surjInv hp.surjective b
  have hsp : s b = p.1 := by
    simpa only [b, s, hp.isLocalHomeomorph.localInverseAt_symm p₀.1] using s.right_inv hp1
  have hb_s : b ∈ s.source := by
    simpa only [b, s, hp.isLocalHomeomorph.localInverseAt_symm p₀.1] using s.map_target hp1
  have hb_eb : b ∈ (hp.isLocalHomeomorph.localInverseAt eb).source := by
    have heb : classifyingSpaceProj (CyclicGrp n) eb = b := Function.surjInv_eq hp.surjective b
    simpa only [heb] using
      hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := eb)
  have hgrp : hp.deckChange eb e₀ b *
      hp.fiberEquivGroup ⟨p.1, rfl⟩ ⟨eb, Function.surjInv_eq hp.surjective b⟩ = g₀ := by
    have h1 : hp.fiberEquivGroup ⟨p.1, rfl⟩ ⟨eb, Function.surjInv_eq hp.surjective b⟩ =
        hp.deckChange p₀.1 eb b := by
      refine ((hp.deckChange_eq_iff ⟨hb_s, hb_eb⟩).2 ?_).symm
      rw [hsp, hp.fiberEquivGroup_smul_self]
      have hself := hp.isLocalHomeomorph.localInverseAt_apply_self (x := eb)
      rw [Function.surjInv_eq hp.surjective b] at hself
      exact hself.symm
    have h2 : hp.deckChange p₀.1 e₀ b₀ = g₀ := by
      refine (hp.deckChange_eq_iff
        ⟨hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := p₀.1),
          by
            have he₀ : classifyingSpaceProj (CyclicGrp n) e₀ = b₀ :=
              Function.surjInv_eq hp.surjective b₀
            simpa only [he₀] using
              hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := e₀)⟩).2 ?_
      rw [hp.isLocalHomeomorph.localInverseAt_apply_self, hp.fiberEquivGroup_smul_self]
      have hself := hp.isLocalHomeomorph.localInverseAt_apply_self (x := e₀)
      rw [Function.surjInv_eq hp.surjective b₀] at hself
      exact hself.symm
    rw [h1, hp.deckChange_mul_deckChange ⟨⟨hb_s, hb_eb⟩, hp2⟩, hp3, h2]
  rw [← Units.val_mul, ← map_mul]
  exact congrArg (fun g ↦ ((primitiveCyclicChar n g : ℂˣ) : ℂ)) hgrp

private lemma intCoverMap_apply_eq_iff (n : ℕ) [NeZero n]
    (p₁ p₂ : universalGSpace (CyclicGrp n) × ℂ) :
    let _ := intCoverAction n
    intCoverMap n p₁ = intCoverMap n p₂ ↔ p₁ ∈ MulAction.orbit (Multiplicative ℤ) p₂ := by
  intro _
  let hp := isQuotientCoveringMap_classifyingSpaceProj (CyclicGrp n)
  constructor
  · intro heq
    have hproj : classifyingSpaceProj (CyclicGrp n) p₁.1 =
        classifyingSpaceProj (CyclicGrp n) p₂.1 := by
      simpa only [intCoverMap_proj] using congrArg (fun v ↦ v.1.proj) heq
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp hproj
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (forall_mem_zpowers_cyclicGrpGen n g)
    have hp1 : p₁.1 = (cyclicGrpGen n) ^ a • p₂.1 := by rw [← hg, ha]
    have hfib : ((intCoverMap n p₁).1.2 : Fin 1 → ℂ) = ((intCoverMap n p₂).1.2 : Fin 1 → ℂ) := by
      have h1 : (intCoverMap n p₁).1 = (intCoverMap n p₂).1 := congrArg Subtype.val heq
      exact congrArg TotalSpace.snd h1
    have hval := congrFun hfib (0 : Fin 1)
    have hfg : hp.fiberEquivGroup ⟨p₁.1, rfl⟩
        ⟨Function.surjInv hp.surjective (classifyingSpaceProj (CyclicGrp n) p₁.1),
          Function.surjInv_eq hp.surjective _⟩ =
        hp.fiberEquivGroup ⟨p₂.1, rfl⟩
          ⟨Function.surjInv hp.surjective (classifyingSpaceProj (CyclicGrp n) p₂.1),
            Function.surjInv_eq hp.surjective _⟩ * ((cyclicGrpGen n) ^ a)⁻¹ := by
      have hsub : ∀ (b₁ b₂ : classifyingSpace (CyclicGrp n)) (_hb : b₁ = b₂)
          (e₁ e₂ : universalGSpace (CyclicGrp n)) (he1 : classifyingSpaceProj (CyclicGrp n) e₁ = b₁)
          (he2 : classifyingSpaceProj (CyclicGrp n) e₂ = b₂)
          (_hact : e₁ = (cyclicGrpGen n) ^ a • e₂),
          hp.fiberEquivGroup ⟨e₁, he1⟩ ⟨Function.surjInv hp.surjective b₁,
            Function.surjInv_eq hp.surjective b₁⟩ =
          hp.fiberEquivGroup ⟨e₂, he2⟩ ⟨Function.surjInv hp.surjective b₂,
            Function.surjInv_eq hp.surjective b₂⟩ * ((cyclicGrpGen n) ^ a)⁻¹ := by
        rintro b _ rfl e₁ e₂ he1 he2 hact
        rw [hp.fiberEquivGroup_eq_iff]
        change (Function.surjInv hp.surjective b) = _ • e₁
        rw [hact, mul_smul, inv_smul_smul, hp.fiberEquivGroup_smul_self]
      exact hsub _ _ hproj p₁.1 p₂.1 rfl rfl hp1
    change ((primitiveCyclicChar n _ : ℂˣ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * p₁.2) =
      ((primitiveCyclicChar n _ : ℂˣ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * p₂.2)
      at hval
    rw [hfg, map_mul, Units.val_mul, mul_assoc] at hval
    have hexp := mul_left_cancel₀ (Units.ne_zero _) hval
    rw [← zpow_neg, primitiveCyclicChar_zpow, ← Complex.exp_add,
      Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨m, hm⟩ := hexp
    refine ⟨Multiplicative.ofAdd (a + n * m), ?_⟩
    refine Prod.ext ?_ ?_
    · change (cyclicGrpGen n) ^ (a + (n : ℤ) * m) • p₂.1 = p₁.1
      rw [hp1, zpow_add, zpow_mul, zpow_natCast, pow_card_cyclicGrpGen n,
        one_zpow, mul_one]
    · change p₂.2 + ((a + (n : ℤ) * m : ℤ) : ℂ) / (n : ℂ) = p₁.2
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      apply mul_left_cancel₀ h2pi
      have hm' : 2 * Real.pi * Complex.I * p₁.2 =
          2 * Real.pi * Complex.I * (p₂.2 + ((a : ℂ) / (n : ℂ)) + (m : ℂ)) := by
        have h1 : 2 * Real.pi * Complex.I * (-(a : ℂ) / (n : ℂ)) +
            2 * Real.pi * Complex.I * p₁.2 =
            2 * Real.pi * Complex.I * p₂.2 + (m : ℂ) * (2 * Real.pi * Complex.I) := by
          simpa [Int.cast_neg] using hm
        linear_combination h1
      rw [hm']
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      field_simp [hn]
      ring
  · rintro ⟨k, rfl⟩
    set m := Multiplicative.toAdd k
    have hproj : classifyingSpaceProj (CyclicGrp n) ((cyclicGrpGen n) ^ m • p₂.1) =
        classifyingSpaceProj (CyclicGrp n) p₂.1 := hp.map_smul _
    have hproj_cov : (intCoverMap n (k • p₂)).1.proj = (intCoverMap n p₂).1.proj := hproj
    apply Subtype.ext
    refine TotalSpace.ext hproj_cov ?_
    have hfg : hp.fiberEquivGroup ⟨(cyclicGrpGen n) ^ m • p₂.1, rfl⟩
        ⟨Function.surjInv hp.surjective
            (classifyingSpaceProj (CyclicGrp n) ((cyclicGrpGen n) ^ m • p₂.1)),
          Function.surjInv_eq hp.surjective _⟩ =
        hp.fiberEquivGroup ⟨p₂.1, rfl⟩
          ⟨Function.surjInv hp.surjective (classifyingSpaceProj (CyclicGrp n) p₂.1),
            Function.surjInv_eq hp.surjective _⟩ * ((cyclicGrpGen n) ^ m)⁻¹ := by
      have hsub : ∀ (b₁ b₂ : classifyingSpace (CyclicGrp n)) (_hb : b₁ = b₂)
          (e₁ e₂ : universalGSpace (CyclicGrp n)) (he1 : classifyingSpaceProj (CyclicGrp n) e₁ = b₁)
          (he2 : classifyingSpaceProj (CyclicGrp n) e₂ = b₂)
          (_hact : e₁ = (cyclicGrpGen n) ^ m • e₂),
          hp.fiberEquivGroup ⟨e₁, he1⟩ ⟨Function.surjInv hp.surjective b₁,
            Function.surjInv_eq hp.surjective b₁⟩ =
          hp.fiberEquivGroup ⟨e₂, he2⟩ ⟨Function.surjInv hp.surjective b₂,
            Function.surjInv_eq hp.surjective b₂⟩ * ((cyclicGrpGen n) ^ m)⁻¹ := by
        rintro b _ rfl e₁ e₂ he1 he2 hact
        rw [hp.fiberEquivGroup_eq_iff]
        change (Function.surjInv hp.surjective b) = _ • e₁
        rw [hact, mul_smul, inv_smul_smul, hp.fiberEquivGroup_smul_self]
      exact hsub _ _ hproj _ _ rfl rfl rfl
    apply heq_of_eq
    refine funext fun _ ↦ ?_
    change ((primitiveCyclicChar n
        (hp.fiberEquivGroup ⟨(cyclicGrpGen n) ^ m • p₂.1, rfl⟩
          ⟨Function.surjInv hp.surjective
              (classifyingSpaceProj (CyclicGrp n) ((cyclicGrpGen n) ^ m • p₂.1)),
            Function.surjInv_eq hp.surjective _⟩) : ℂˣ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (p₂.2 + (m : ℂ) / (n : ℂ))) =
      ((primitiveCyclicChar n
        (hp.fiberEquivGroup ⟨p₂.1, rfl⟩
          ⟨Function.surjInv hp.surjective (classifyingSpaceProj (CyclicGrp n) p₂.1),
            Function.surjInv_eq hp.surjective _⟩) : ℂˣ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * p₂.2)
    rw [hfg, map_mul, Units.val_mul, ← zpow_neg, primitiveCyclicChar_zpow,
      mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [Int.cast_neg]
    ring

private lemma isQuotientCoveringMap_intCoverMap (n : ℕ) [NeZero n] :
    let _ := intCoverAction n
    IsQuotientCoveringMap (intCoverMap n) (Multiplicative ℤ) := by
  intro _
  let hp := isQuotientCoveringMap_classifyingSpaceProj (CyclicGrp n)
  let L := hp.associatedFiniteRankBundle (Bundle.characterRep (primitiveCyclicChar n))
  have hcont_smul : ContinuousConstSMul (Multiplicative ℤ) (universalGSpace (CyclicGrp n) × ℂ) := by
    have _ := hp.toContinuousConstSMul
    exact ⟨fun k ↦ ((continuous_const_smul ((cyclicGrpGen n) ^ Multiplicative.toAdd k)).comp
      continuous_fst).prodMk (continuous_snd.add continuous_const)⟩
  have hsurj : Function.Surjective (intCoverMap n) := by
    rintro ⟨⟨b, v⟩, hv⟩
    let v' : Fin 1 → ℂ := v
    have hv0 : v' 0 ≠ 0 := fun h0 ↦ (TauCeti.mem_zeroSectionCompl.mp hv)
      (funext fun i ↦ by fin_cases i; exact h0)
    let e := Function.surjInv hp.surjective b
    have he : classifyingSpaceProj (CyclicGrp n) e = b := Function.surjInv_eq hp.surjective b
    let w : ℂ := Complex.log (v' 0) / (2 * Real.pi * Complex.I)
    refine ⟨(e, w), Subtype.ext (TotalSpace.ext (by simpa only [intCoverMap_proj] using he)
      (heq_of_eq (funext fun i ↦ ?_)))⟩
    fin_cases i
    change ((primitiveCyclicChar n (hp.fiberEquivGroup ⟨e, rfl⟩
        ⟨Function.surjInv hp.surjective (classifyingSpaceProj (CyclicGrp n) e),
          Function.surjInv_eq hp.surjective _⟩) : ℂˣ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * w) = v' 0
    have hfg : hp.fiberEquivGroup ⟨e, rfl⟩
        ⟨Function.surjInv hp.surjective (classifyingSpaceProj (CyclicGrp n) e),
          Function.surjInv_eq hp.surjective _⟩ = 1 := by
      rw [hp.fiberEquivGroup_eq_iff, one_smul]
      change Function.surjInv hp.surjective (classifyingSpaceProj (CyclicGrp n) e) = e
      rw [he]
    rw [hfg, map_one, Units.val_one, one_mul]
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    dsimp only [w]
    rw [mul_div_cancel₀ _ h2pi, Complex.exp_log hv0]
  have hopen : IsOpenMap (intCoverMap n) := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro ⟨⟨b₀, v₀⟩, hv₀⟩ ⟨⟨e₀, w₀⟩, hpU, hpq⟩
    have hb₀ : classifyingSpaceProj (CyclicGrp n) e₀ = b₀ := by
      simpa only [intCoverMap_proj] using congrArg (fun x ↦ x.1.proj) hpq
    let s := hp.isLocalHomeomorph.localInverseAt e₀
    have hs_mem : e₀ ∈ s.target := by
      have hself := hp.isLocalHomeomorph.localInverseAt_apply_self (x := e₀)
      rw [← hself]
      exact s.map_source (hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := e₀))
    have hU_nhds : U ∈ 𝓝 (e₀, w₀) := hU.mem_nhds hpU
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hU_nhds
    obtain ⟨U₁, hU₁, U₂, hU₂, hU12⟩ := hU_nhds
    obtain ⟨V₁, hV₁U, hV₁o, he₀V₁⟩ := mem_nhds_iff.1 hU₁
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.1 hU₂
    let V₁' := V₁ ∩ s.target
    have hV₁'o : IsOpen V₁' := hV₁o.inter s.open_target
    have he₀V₁' : e₀ ∈ V₁' := ⟨he₀V₁, hs_mem⟩
    -- Local inverse `z ↦ log(z / c₀) / (2πi)` on a small ball around `v₀ 0`:
    let eb₀ := Function.surjInv hp.surjective b₀
    let g₀ := hp.fiberEquivGroup ⟨e₀, hb₀⟩ ⟨eb₀, Function.surjInv_eq hp.surjective b₀⟩
    let c₀ : ℂ := ((primitiveCyclicChar n g₀ : ℂˣ) : ℂ)
    have hc₀ : c₀ ≠ 0 := Units.ne_zero _
    have htr_b₀ : b₀ ∈ L.core.baseSet b₀ := L.mem_baseSet_self b₀
    -- Over `W_base := s.target` mapped to `B`, `intCoverMap` reads in `localTriv b₀` as
    -- `(p e, c₀ * exp(2πi w))`.
    have hev_dc : ∀ᶠ b in 𝓝 b₀, hp.deckChange e₀ eb₀ b = hp.deckChange e₀ eb₀ b₀ :=
      hp.eventually_deckChange_eq
        ⟨by simpa only [hb₀] using
            hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := e₀),
          by
            have heb₀ : classifyingSpaceProj (CyclicGrp n) eb₀ = b₀ :=
              Function.surjInv_eq hp.surjective b₀
            simpa only [heb₀] using
              hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := eb₀)⟩
    obtain ⟨W_dc, hW_dc, hW_dco, hb₀W_dc⟩ := mem_nhds_iff.1 hev_dc
    let B_open : Set (classifyingSpace (CyclicGrp n)) :=
      (s.source ∩ s ⁻¹' V₁') ∩ L.core.baseSet b₀ ∩ W_dc
    have hB_open : IsOpen B_open :=
      ((s.continuousOn.isOpen_inter_preimage s.open_source hV₁'o).inter
        (L.core.isOpen_baseSet b₀)).inter hW_dco
    have hb₀_B : b₀ ∈ B_open := by
      have hs_b₀ : s b₀ = e₀ := by
        rw [← hb₀]; exact hp.isLocalHomeomorph.localInverseAt_apply_self (x := e₀)
      have hb₀_s : b₀ ∈ s.source := by
        rw [← hb₀]; exact hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := e₀)
      exact ⟨⟨⟨hb₀_s, by simp [hs_b₀, he₀V₁']⟩, htr_b₀⟩, hb₀W_dc⟩
    -- Local continuous right inverse `ψ` of `w ↦ c₀ * exp(2πi w)` near `z₀ := c₀ * exp(2πi w₀)`:
    let z₀ : ℂ := c₀ * Complex.exp (2 * Real.pi * Complex.I * w₀)
    have hz₀ : z₀ ≠ 0 := mul_ne_zero hc₀ (Complex.exp_ne_zero _)
    have hval_b₀ : ((L.core.localTriv b₀ ⟨b₀, v₀⟩).2 : Fin 1 → ℂ) (0 : Fin 1) = z₀ := by
      have h1 : (⟨b₀, v₀⟩ : L.core.TotalSpace) = (intCoverMap n (e₀, w₀)).1 :=
        (congrArg Subtype.val hpq).symm
      have hv0_eq : (v₀ : Fin 1 → ℂ) = ((intCoverMap n (e₀, w₀)).1.2 : Fin 1 → ℂ) :=
        congrArg TotalSpace.snd h1
      change ((L.core.coordChange (L.core.indexAt b₀) b₀ b₀ v₀ : Fin 1 → ℂ)) (0 : Fin 1) = z₀
      rw [L.indexAt_eq, L.coordChange_self b₀]
      change (v₀ : Fin 1 → ℂ) (0 : Fin 1) = z₀
      rw [hv0_eq]; cases hb₀; rfl
    let ψ : ℂ → ℂ := fun z ↦ w₀ + Complex.log (z / z₀) / (2 * Real.pi * Complex.I)
    have hψ_cont : ContinuousAt ψ z₀ := by
      have hdiv : ContinuousAt (fun z : ℂ ↦ z / z₀) z₀ := continuousAt_id.div_const z₀
      have hlog : ContinuousAt Complex.log ((fun z : ℂ ↦ z / z₀) z₀) := by
        dsimp only; rw [div_self hz₀]; exact continuousAt_clog (by simp)
      exact continuousAt_const.add
        ((ContinuousAt.comp (g := Complex.log) (f := fun z : ℂ ↦ z / z₀) hlog hdiv).div_const _)
    have hψ_z₀ : ψ z₀ = w₀ := by simp [ψ, div_self hz₀]
    have hball_nhds : ψ ⁻¹' Metric.ball w₀ r ∈ 𝓝 z₀ :=
      hψ_cont.preimage_mem_nhds (by rw [hψ_z₀]; exact Metric.ball_mem_nhds w₀ hr_pos)
    obtain ⟨W_fib, hW_fib, hW_fibo, hz₀W_fib⟩ := mem_nhds_iff.1 hball_nhds
    let W_fib' : Set ℂ := W_fib ∩ {0}ᶜ
    have hW_fib'o : IsOpen W_fib' := hW_fibo.inter isOpen_compl_singleton
    have hz₀W_fib' : z₀ ∈ W_fib' := ⟨hz₀W_fib, hz₀⟩
    -- Open neighborhood `N_tot` in `zeroSectionCompl`:
    let N_tot : Set L.core.TotalSpace :=
      (L.core.localTriv b₀).source ∩
        ((L.core.localTriv b₀) ⁻¹' (B_open ×ˢ {u : Fin 1 → ℂ | u (0 : Fin 1) ∈ W_fib'}))
    have hN_open : IsOpen N_tot :=
      (L.core.localTriv b₀).continuousOn.isOpen_inter_preimage (L.core.localTriv b₀).open_source
        (hB_open.prod (hW_fib'o.preimage (continuous_apply (0 : Fin 1))))
    have hN_mem : ⟨b₀, v₀⟩ ∈ N_tot := by
      refine ⟨(L.core.localTriv b₀).mem_source.2 htr_b₀, ?_⟩
      change (L.core.localTriv b₀ ⟨b₀, v₀⟩).1 ∈ B_open ∧
        ((L.core.localTriv b₀ ⟨b₀, v₀⟩).2 : Fin 1 → ℂ) (0 : Fin 1) ∈ W_fib'
      rw [hval_b₀, VectorBundleCore.localTriv_apply]
      exact ⟨hb₀_B, hz₀W_fib'⟩
    refine Filter.mem_of_superset
      ((hN_open.preimage continuous_subtype_val).mem_nhds hN_mem) ?_
    rintro ⟨⟨b, v⟩, hv⟩ ⟨_, hbB, hvW⟩
    simp only [VectorBundleCore.localTriv_apply, L.indexAt_eq] at hbB hvW
    let z : ℂ := ((L.core.coordChange b b₀ b v : Fin 1 → ℂ)) (0 : Fin 1)
    have hz_mem : z ∈ W_fib' := hvW
    have hw_mem : ψ z ∈ Metric.ball w₀ r := hW_fib hz_mem.1
    refine ⟨(s b, ψ z), hU12 ⟨hV₁U hbB.1.1.2.1, hball hw_mem⟩, ?_⟩
    have hps : classifyingSpaceProj (CyclicGrp n) (s b) = b :=
      hp.isLocalHomeomorph.apply_localInverseAt_of_mem hbB.1.1.1
    apply Subtype.ext
    refine TotalSpace.ext (by simpa only [intCoverMap_proj] using hps) ?_
    apply heq_of_eq
    have htr_inj : ∀ u₁ u₂ : Fin 1 → ℂ,
        L.core.coordChange b b₀ b u₁ = L.core.coordChange b b₀ b u₂ → u₁ = u₂ := by
      intro u₁ u₂ hu
      have h := congrArg (L.core.coordChange b₀ b b) hu
      rwa [L.core.coordChange_comp b b₀ b b ⟨⟨L.mem_baseSet_self b, hbB.1.2⟩, L.mem_baseSet_self b⟩,
        L.core.coordChange_comp b b₀ b b ⟨⟨L.mem_baseSet_self b, hbB.1.2⟩, L.mem_baseSet_self b⟩,
        L.coordChange_self, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply] at h
    apply htr_inj
    ext i; fin_cases i
    change ((L.core.coordChange b b₀ b _ : Fin 1 → ℂ)) (0 : Fin 1) = z
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hexp_ψ : c₀ * Complex.exp (2 * Real.pi * Complex.I * ψ z) = z := by
      dsimp only [ψ]
      rw [mul_add, Complex.exp_add, mul_div_cancel₀ _ h2pi,
        Complex.exp_log (div_ne_zero hz_mem.2 hz₀), ← mul_assoc]
      exact mul_div_cancel₀ z hz₀
    refine Eq.trans ?_ hexp_ψ
    let eb := Function.surjInv hp.surjective b
    have hb_eb : b ∈ (hp.isLocalHomeomorph.localInverseAt eb).source := by
      have heb : classifyingSpaceProj (CyclicGrp n) eb = b := Function.surjInv_eq hp.surjective b
      simpa only [heb] using
        hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := eb)
    have hgrp : hp.deckChange eb eb₀ b *
        hp.fiberEquivGroup ⟨s b, rfl⟩ ⟨Function.surjInv hp.surjective
          (classifyingSpaceProj (CyclicGrp n) (s b)),
            Function.surjInv_eq hp.surjective _⟩ = g₀ := by
      have h1 : hp.fiberEquivGroup ⟨s b, rfl⟩ ⟨Function.surjInv hp.surjective
            (classifyingSpaceProj (CyclicGrp n) (s b)), Function.surjInv_eq hp.surjective _⟩ =
          hp.deckChange e₀ eb b := by
        have hsub : ∀ (b₁ b₂ : classifyingSpace (CyclicGrp n)) (_hb : b₁ = b₂)
            (e₁ : universalGSpace (CyclicGrp n)) (he1 : classifyingSpaceProj (CyclicGrp n) e₁ = b₁)
            (_hs1 : s b₂ = e₁) (_hb_s : b₂ ∈ s.source)
            (_hb_eb' : b₂ ∈ (hp.isLocalHomeomorph.localInverseAt
              (Function.surjInv hp.surjective b₂)).source),
            hp.fiberEquivGroup ⟨e₁, he1⟩ ⟨Function.surjInv hp.surjective b₁,
              Function.surjInv_eq hp.surjective b₁⟩ =
            hp.deckChange e₀ (Function.surjInv hp.surjective b₂) b₂ := by
          rintro b' _ rfl e₁ he1 hs1 hb_s hb_eb'
          refine ((hp.deckChange_eq_iff ⟨hb_s, hb_eb'⟩).2 ?_).symm
          rw [hs1, hp.fiberEquivGroup_smul_self]
          have hself := hp.isLocalHomeomorph.localInverseAt_apply_self
            (x := Function.surjInv hp.surjective b')
          rw [Function.surjInv_eq hp.surjective b'] at hself
          exact hself.symm
        exact hsub _ _ hps (s b) rfl rfl hbB.1.1.1 hb_eb
      have h2 : hp.deckChange e₀ eb₀ b₀ = g₀ := by
        refine (hp.deckChange_eq_iff
          ⟨by simpa [hb₀] using hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := e₀),
            by
              have heb₀ : classifyingSpaceProj (CyclicGrp n) eb₀ = b₀ :=
                Function.surjInv_eq hp.surjective b₀
              simpa only [heb₀] using
                hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := eb₀)⟩).2 ?_
        rw [← hb₀, hp.isLocalHomeomorph.localInverseAt_apply_self, hp.fiberEquivGroup_smul_self]
        have hself := hp.isLocalHomeomorph.localInverseAt_apply_self (x := eb₀)
        rw [Function.surjInv_eq hp.surjective b₀] at hself
        rw [hb₀]
        exact hself.symm
      rw [h1, hp.deckChange_mul_deckChange ⟨⟨hbB.1.1.1, hb_eb⟩, hbB.1.2⟩, hW_dc hbB.2, h2]
    change ((primitiveCyclicChar n (hp.deckChange eb eb₀ b) : ℂˣ) : ℂ) *
        (((primitiveCyclicChar n (hp.fiberEquivGroup ⟨s b, rfl⟩
          ⟨Function.surjInv hp.surjective (classifyingSpaceProj (CyclicGrp n) (s b)),
            Function.surjInv_eq hp.surjective _⟩) : ℂˣ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ψ z)) =
      c₀ * Complex.exp (2 * Real.pi * Complex.I * ψ z)
    rw [← mul_assoc, ← Units.val_mul, ← map_mul]
    congr 1
    exact congrArg (fun g ↦ ((primitiveCyclicChar n g : ℂˣ) : ℂ)) hgrp
  have hquot : IsQuotientMap (intCoverMap n) :=
    (IsOpenQuotientMap.mk hsurj (intCoverMap_continuous n) hopen).isQuotientMap
  refine
    { toIsQuotientMap := hquot
      continuous_const_smul := hcont_smul.continuous_const_smul
      apply_eq_iff_mem_orbit := fun {p₁ p₂} ↦ intCoverMap_apply_eq_iff n p₁ p₂
      disjoint := fun ⟨e, w⟩ ↦ ?_ }
  obtain ⟨U_E, hU_E, hdisj_E⟩ := hp.disjoint e
  refine ⟨U_E ×ˢ Metric.ball w (1 / 2), by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hU_E
      (Metric.ball_mem_nhds w (by norm_num : (0 : ℝ) < 1 / 2)), fun k hk ↦ ?_⟩
  rcases hk with ⟨⟨e₂, w₂⟩, ⟨⟨e₁, w₁⟩, ⟨he₁, hw₁⟩, hsmul⟩, ⟨he₂, hw₂⟩⟩
  have h1 : (cyclicGrpGen n) ^ Multiplicative.toAdd k • e₁ = e₂ := congrArg Prod.fst hsmul
  have h2 : w₁ + ((Multiplicative.toAdd k : ℤ) : ℂ) / (n : ℂ) = w₂ := congrArg Prod.snd hsmul
  have hg1 : (cyclicGrpGen n) ^ Multiplicative.toAdd k = 1 :=
    hdisj_E _ ⟨e₂, ⟨e₁, he₁, h1⟩, he₂⟩
  have hdvd : (n : ℤ) ∣ Multiplicative.toAdd k := by
    have ho : orderOf (cyclicGrpGen n) = n := orderOf_cyclicGrpGen n
    rw [← ho]
    exact orderOf_dvd_iff_zpow_eq_one.mpr hg1
  rcases hdvd with ⟨m, hm⟩
  have hdist : ‖(m : ℂ)‖ < 1 := by
    have hdiff : (m : ℂ) = w₂ - w₁ := by
      have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      have hmC : ((Multiplicative.toAdd k : ℤ) : ℂ) = (n : ℂ) * (m : ℂ) := by exact_mod_cast hm
      rw [← h2, hmC, mul_div_cancel_left₀ _ hn]
      ring
    rw [hdiff]
    calc ‖w₂ - w₁‖ = dist w₂ w₁ := (dist_eq_norm w₂ w₁).symm
      _ ≤ dist w₂ w + dist w w₁ := dist_triangle w₂ w w₁
      _ = dist w₂ w + dist w₁ w := by rw [dist_comm w w₁]
      _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball.mp hw₂) (Metric.mem_ball.mp hw₁)
      _ = 1 := by norm_num
  have hm0 : m = 0 := by
    have hreal : |(m : ℝ)| < 1 := by simpa [Complex.norm_intCast] using hdist
    have habs : |m| < 1 := by exact_mod_cast hreal
    rcases abs_lt.mp habs with ⟨h1, h2⟩
    omega
  apply Multiplicative.toAdd.injective
  rw [toAdd_one, hm, hm0, mul_zero]

/-- Naturality of `groupCohomology.H1IsoOfIsTrivial` under arbitrary group homomorphisms. -/
private lemma H1IsoOfIsTrivial_map_natural {k G H : Type} [CommRing k] [Group G] [Group H]
    (φ : H →* G) (x : groupCohomology (Rep.trivial k G k) 1) (h : Additive H) :
    (groupCohomology.H1IsoOfIsTrivial (Rep.trivial k H k)).hom
        (groupCohomology.map φ (𝟙 (Rep.trivial k H k)) 1 x) h =
      (groupCohomology.H1IsoOfIsTrivial (Rep.trivial k G k)).hom x
        (Additive.ofMul (φ h.toMul)) := by
  refine groupCohomology.H1_induction_on x fun f ↦ ?_
  rw [groupCohomology.H1IsoOfIsTrivial_H1π_apply_apply]
  let fH : groupCohomology.cocycles₁ (Rep.trivial k H k) :=
    ⟨fun u ↦ f.1 (φ u), (groupCohomology.mem_cocycles₁_iff _).mpr fun u v ↦ by
      have hcoc := (groupCohomology.mem_cocycles₁_iff _).mp f.2 (φ u) (φ v)
      simpa [map_mul, Representation.isTrivial_apply] using hcoc⟩
  have hmap : groupCohomology.map φ (𝟙 (Rep.trivial k H k)) 1
      (groupCohomology.H1π (Rep.trivial k G k) f) =
      groupCohomology.H1π (Rep.trivial k H k) fH := by
    unfold groupCohomology.H1π
    rw [← ConcreteCategory.comp_apply, Category.assoc]
    have h1 : groupCohomology.π (Rep.trivial k G k) 1 ≫
        groupCohomology.map φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
          (𝟙 (Rep.trivial k H k)) 1 =
        HomologicalComplex.cyclesMap
            (groupCohomology.cochainsMap φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
              (𝟙 (Rep.trivial k H k))) 1 ≫
          groupCohomology.π (Rep.trivial k H k) 1 :=
      HomologicalComplex.homologyπ_naturality
        (groupCohomology.cochainsMap φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
          (𝟙 (Rep.trivial k H k))) 1
    rw [h1, ConcreteCategory.comp_apply]
    refine congrArg (groupCohomology.π (Rep.trivial k H k) 1) ?_
    apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles (Rep.trivial k H k) 1)).mp
      inferInstance
    have hci := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i
        (groupCohomology.cochainsMap φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
          (𝟙 (Rep.trivial k H k))) 1)
      ((groupCohomology.isoCocycles₁ (Rep.trivial k G k)).inv f)
    simp only [ConcreteCategory.comp_apply] at hci
    change (HomologicalComplex.iCycles
          (groupCohomology.inhomogeneousCochains (Rep.trivial k H k)) 1)
        ((HomologicalComplex.cyclesMap (groupCohomology.cochainsMap φ (A := Rep.trivial k G k)
          (B := Rep.trivial k H k) (𝟙 (Rep.trivial k H k))) 1)
          ((groupCohomology.isoCocycles₁ (Rep.trivial k G k)).inv f)) =
      (HomologicalComplex.iCycles (groupCohomology.inhomogeneousCochains (Rep.trivial k H k)) 1)
        ((groupCohomology.isoCocycles₁ (Rep.trivial k H k)).inv fH)
    rw [hci]
    change ((groupCohomology.cochainsMap φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
        (𝟙 (Rep.trivial k H k))).f 1)
        ((groupCohomology.iCocycles (Rep.trivial k G k) 1)
          ((groupCohomology.isoCocycles₁ (Rep.trivial k G k)).inv f)) =
      (groupCohomology.iCocycles (Rep.trivial k H k) 1)
        ((groupCohomology.isoCocycles₁ (Rep.trivial k H k)).inv fH)
    rw [groupCohomology.isoCocycles₁_inv_comp_iCocycles_apply,
      groupCohomology.isoCocycles₁_inv_comp_iCocycles_apply]
    rfl
  rw [hmap, groupCohomology.H1IsoOfIsTrivial_H1π_apply_apply]
  rfl

/-- **Nonvanishing of the Mod-`ℓ` Top Chern Class of the Primitive Character Line Bundle**:
for every prime `ℓ` and every `n ≥ 1` with `ℓ ∣ n`,
`repTopChern ℓ (CyclicGrp n) (Bundle.characterRep (primitiveCyclicChar n)) ≠ 0`. -/
theorem repTopChern_primitiveCyclicChar_ne_zero (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) :
    repTopChern ℓ (CyclicGrp n) (Bundle.characterRep (primitiveCyclicChar n)) ≠ 0 := by
  let G := CyclicGrp n
  let hp := isQuotientCoveringMap_classifyingSpaceProj G
  let L := hp.associatedFiniteRankBundle (Bundle.characterRep (primitiveCyclicChar n))
  let _ : VectorBundle ℝ (Fin 1 → ℂ) L.core.Fiber :=
    VectorBundle.restrictScalars ℝ ℂ (Fin 1 → ℂ) L.core.Fiber
  let _ := intCoverAction n
  have hcov := isQuotientCoveringMap_intCoverMap n
  have _ : ContractibleSpace (universalGSpace G × ℂ) := inferInstance
  -- Covering morphism `(Prod.fst, π|_{E₀})` along `φ : Multiplicative ℤ →* C_n`, `k ↦ g^k`:
  let φ : Multiplicative ℤ →* G :=
    { toFun := fun k ↦ (cyclicGrpGen n) ^ Multiplicative.toAdd k
      map_one' := by simp [toAdd_one]
      map_mul' := fun j k ↦ by simp [toAdd_mul, zpow_add] }
  let fE : TopCat.of (universalGSpace G × ℂ) ⟶ TopCat.of (universalGSpace G) :=
    TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  let E0 := (thomPair (Fin 1 → ℂ) L.core.Fiber).snd
  let π0 : E0 ⟶ TopCat.of (classifyingSpace G) :=
    TopCat.ofHom ⟨fun v ↦ v.1.proj, L.core.continuous_proj.comp continuous_subtype_val⟩
  let pCov : TopCat.of (universalGSpace G × ℂ) ⟶ E0 :=
    TopCat.ofHom ⟨intCoverMap n, intCoverMap_continuous n⟩
  let qCov : TopCat.of (universalGSpace G) ⟶ TopCat.of (classifyingSpace G) :=
    TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩
  have hcomm : pCov ≫ π0 = fE ≫ qCov :=
    TopCat.ext fun _ ↦ rfl
  have hequiv : ∀ (k : Multiplicative ℤ) (p : universalGSpace G × ℂ),
      fE (k • p) = φ k • fE p := fun _ _ ↦ rfl
  have hnat := hcov.singularCohomologyMap_comp_singularCohomologyIsoGroupCohomology_hom
    (E := TopCat.of (universalGSpace G × ℂ)) (p := pCov) (ZMod ℓ) (ZMod ℓ)
    (F := TopCat.of (universalGSpace G)) (q := qCov)
    hp fE hequiv π0 hcomm 1
  -- `groupCohomology.map φ (𝟙 _) 1` is surjective because `ℓ ∣ n`:
  have hsurj_grp : Function.Surjective (groupCohomology.map φ
      (A := Rep.trivial (ZMod ℓ) G (ZMod ℓ)) (B := Rep.trivial (ZMod ℓ) (Multiplicative ℤ) (ZMod ℓ))
      (𝟙 (Rep.trivial (ZMod ℓ) (Multiplicative ℤ) (ZMod ℓ))) 1) := by
    intro y
    let c : ZMod ℓ :=
      (groupCohomology.H1IsoOfIsTrivial _).hom y (Additive.ofMul (Multiplicative.ofAdd 1))
    let fG : Additive G →+ ZMod ℓ :=
      { toFun := fun x ↦ (ZMod.val (Multiplicative.toAdd x.toMul) : ZMod ℓ) * c
        map_zero' := by simp [toAdd_one]
        map_add' := fun x y ↦ by
          change ((ZMod.val (Multiplicative.toAdd (x.toMul * y.toMul)) : ℕ) : ZMod ℓ) * c = _
          rw [toAdd_mul, ZMod.val_add]
          have hmod : (((ZMod.val (Multiplicative.toAdd x.toMul) +
              ZMod.val (Multiplicative.toAdd y.toMul)) % n : ℕ) : ZMod ℓ) =
              ((ZMod.val (Multiplicative.toAdd x.toMul) +
                ZMod.val (Multiplicative.toAdd y.toMul) : ℕ) : ZMod ℓ) := by
            have hdiv := Nat.div_add_mod
              (ZMod.val (Multiplicative.toAdd x.toMul) + ZMod.val (Multiplicative.toAdd y.toMul)) n
            have hn0 : (n : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff n ℓ).mpr hdvd
            have hcast := congrArg (Nat.cast (R := ZMod ℓ)) hdiv
            simp only [Nat.cast_add, Nat.cast_mul, hn0, zero_mul, zero_add] at hcast
            simpa [Nat.cast_add] using hcast
          rw [hmod, Nat.cast_add, add_mul] }
    refine ⟨(groupCohomology.H1IsoOfIsTrivial _).inv fG, ?_⟩
    apply (ModuleCat.mono_iff_injective (groupCohomology.H1IsoOfIsTrivial _).hom).mp inferInstance
    apply AddMonoidHom.ext; intro z
    rw [H1IsoOfIsTrivial_map_natural, Iso.inv_hom_id_apply]
    -- Both sides are additive homomorphisms `ℤ →+ ZMod ℓ` agreeing on `1`:
    let L1 : ℤ →+ ZMod ℓ :=
      { toFun := fun m ↦ fG (Additive.ofMul (φ (Multiplicative.ofAdd m)))
        map_zero' := by simp [φ, map_zero]
        map_add' := fun a b ↦ by
          have hm : φ (Multiplicative.ofAdd (a + b)) =
              φ (Multiplicative.ofAdd a) * φ (Multiplicative.ofAdd b) := by
            simp [φ, zpow_add]
          rw [hm]; exact fG.map_add _ _ }
    let L2 : ℤ →+ ZMod ℓ :=
      { toFun := fun m ↦ (groupCohomology.H1IsoOfIsTrivial _).hom y
          (Additive.ofMul (Multiplicative.ofAdd m))
        map_zero' := by
          have : Additive.ofMul (Multiplicative.ofAdd (0 : ℤ)) = 0 := rfl
          rw [this, map_zero]
        map_add' := fun a b ↦ by
          have : Additive.ofMul (Multiplicative.ofAdd (a + b)) =
              Additive.ofMul (Multiplicative.ofAdd a) + Additive.ofMul (Multiplicative.ofAdd b) :=
            rfl
          rw [this, map_add] }
    have heq1 : L1 1 = L2 1 := by
      change fG (Additive.ofMul (cyclicGrpGen n ^ (1 : ℤ))) = c
      rw [zpow_one]
      change ((ZMod.val (Multiplicative.toAdd (Additive.toMul (Additive.ofMul (cyclicGrpGen n)))) :
        ℕ) : ZMod ℓ) * c = c
      have hto : Multiplicative.toAdd (cyclicGrpGen n) = (1 : ZMod n) := rfl
      rw [toMul_ofMul, hto]
      rcases eq_or_ne n 1 with rfl | hne1
      · exfalso; exact (Fact.out : ℓ.Prime).not_dvd_one hdvd
      · have _ : Fact (1 < n) := ⟨lt_of_le_of_ne (Nat.pos_of_ne_zero (NeZero.ne n)) hne1.symm⟩
        rw [ZMod.val_one, Nat.cast_one, one_mul]
    have hL : L1 = L2 := AddMonoidHom.ext_int heq1
    exact congrFun (congrArg DFunLike.coe hL) (Multiplicative.toAdd z.toMul)
  -- Deduce `π0^* : H¹(BG) → H¹(E₀)` is surjective, hence `H¹(E) → H¹(E₀)` is surjective:
  have hsurj_π0 : Function.Surjective (TopCat.singularCohomologyMap (R := modLObj ℓ) (k := ZMod ℓ)
      (M := modLObj ℓ) π0 1) := by
    intro y
    obtain ⟨x, hx⟩ :=
      hsurj_grp ((hcov.singularCohomologyIsoGroupCohomology (p := pCov) (ZMod ℓ) (ZMod ℓ) 1).hom y)
    refine ⟨(hp.singularCohomologyIsoGroupCohomology (p := qCov) (ZMod ℓ) (ZMod ℓ) 1).inv x, ?_⟩
    apply (ModuleCat.mono_iff_injective
      (hcov.singularCohomologyIsoGroupCohomology (p := pCov) (ZMod ℓ) (ZMod ℓ) 1).hom).mp
        inferInstance
    have h := ConcreteCategory.congr_hom hnat
      ((hp.singularCohomologyIsoGroupCohomology (p := qCov) (ZMod ℓ) (ZMod ℓ) 1).inv x)
    simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at h
    exact h.trans hx
  have hπ0_fac : (thomPair (Fin 1 → ℂ) L.core.Fiber).map ≫
      thomPairProj (Fin 1 → ℂ) L.core.Fiber = π0 :=
    TopCat.ext fun v ↦ by
      rw [ConcreteCategory.comp_apply]
      exact thomPairProj_apply (Fin 1 → ℂ) L.core.Fiber v.1
  have hsurj_sub : Function.Surjective (TopCat.singularCohomologyMap (R := modLObj ℓ) (k := ZMod ℓ)
      (M := modLObj ℓ) (thomPair (Fin 1 → ℂ) L.core.Fiber).map 1) := by
    intro y
    obtain ⟨x, hx⟩ := hsurj_π0 y
    refine ⟨TopCat.singularCohomologyMap (thomPairProj (Fin 1 → ℂ) L.core.Fiber) 1 x, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hπ0_fac]
    exact hx
  -- By exactness of the pair LES, `δ : H¹(E₀) → H²(E, E₀)` is zero, so `π_rel : H²(E, E₀) → H²(E)`
  -- is injective!
  have hdim : finrank ℝ (Fin 1 → ℂ) = 2 := by
    rw [finrank_real_eq_two_mul_finrank_complex, Module.finrank_fin_fun]
  have hδ0 : (thomPair (Fin 1 → ℂ) L.core.Fiber).singularCohomologyδ
      (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) 1 (finrank ℝ (Fin 1 → ℂ)) hdim.symm = 0 := by
    apply ModuleCat.hom_ext; ext y
    obtain ⟨x, rfl⟩ := hsurj_sub y
    have h := ConcreteCategory.congr_hom
      ((thomPair (Fin 1 → ℂ) L.core.Fiber).singularCohomologyMap_comp_singularCohomologyδ
        (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) 1 (finrank ℝ (Fin 1 → ℂ)) hdim.symm) x
    simpa using h
  have hinj_rel : Function.Injective ((thomPair (Fin 1 → ℂ) L.core.Fiber).singularCohomologyπ
      (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (finrank ℝ (Fin 1 → ℂ))) := by
    have hex := (ShortComplex.moduleCat_exact_iff _).mp
      ((thomPair (Fin 1 → ℂ) L.core.Fiber).singularCohomology_exact_relative
        (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) 1 (finrank ℝ (Fin 1 → ℂ)) hdim.symm)
    intro a b hab
    have hker : (thomPair (Fin 1 → ℂ) L.core.Fiber).singularCohomologyπ
        (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (finrank ℝ (Fin 1 → ℂ)) (a - b) = 0 := by
      rw [map_sub, hab, sub_self]
    obtain ⟨y, hy⟩ := hex (a - b) hker
    change (thomPair (Fin 1 → ℂ) L.core.Fiber).singularCohomologyδ
        (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) 1 (finrank ℝ (Fin 1 → ℂ)) hdim.symm y = a - b at hy
    rw [hδ0] at hy
    exact sub_eq_zero.mp hy.symm
  -- Zero section `s_0 : BG → E` is a homotopy inverse of `π : E → BG`, so `s_0^*` is injective!
  have hinj_s0 : Function.Injective (TopCat.singularCohomologyMap (R := modLObj ℓ) (k := ZMod ℓ)
      (M := modLObj ℓ) (zeroSectionHom (Fin 1 → ℂ) L.core.Fiber) (finrank ℝ (Fin 1 → ℂ))) := by
    have hcont_smul : Continuous fun p : ℝ × TotalSpace (Fin L.rank → ℂ) L.core.Fiber ↦
        TotalSpace.mk' (Fin L.rank → ℂ) p.2.proj (p.1 • p.2.2) := by
      let _ : VectorBundle ℝ (Fin L.rank → ℂ) L.core.Fiber :=
        VectorBundle.restrictScalars ℝ ℂ (Fin L.rank → ℂ) L.core.Fiber
      exact TauCeti.VectorBundle.continuous_smul ℝ (Fin L.rank → ℂ) L.core.Fiber
    let H : TopCat.Homotopy
        (thomPairProj (Fin 1 → ℂ) L.core.Fiber ≫ zeroSectionHom (Fin 1 → ℂ) L.core.Fiber)
        (𝟙 (thomPair (Fin 1 → ℂ) L.core.Fiber).fst) :=
      { toFun := fun p ↦ TotalSpace.mk' (Fin 1 → ℂ) p.2.proj ((p.1 : ℝ) • p.2.2)
        continuous_toFun :=
          hcont_smul.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        map_zero_left := fun v ↦ by
          let v' : TotalSpace (Fin 1 → ℂ) L.core.Fiber := v
          change TotalSpace.mk' (Fin 1 → ℂ) v'.proj ((0 : ℝ) • v'.2) =
            zeroSectionHom (Fin 1 → ℂ) L.core.Fiber (thomPairProj (Fin 1 → ℂ) L.core.Fiber v')
          rw [zero_smul, thomPairProj_apply, zeroSectionHom_apply]; rfl
        map_one_left := fun v ↦ by
          let v' : TotalSpace (Fin 1 → ℂ) L.core.Fiber := v
          change TotalSpace.mk' (Fin 1 → ℂ) v'.proj ((1 : ℝ) • v'.2) = v'
          rw [one_smul]; rfl }
    have hcomp := H.congr_singularCohomologyMap (modLObj ℓ) (ZMod ℓ) (modLObj ℓ)
      (finrank ℝ (Fin 1 → ℂ))
    rw [TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_id] at hcomp
    intro a b hab
    have h := congrArg (TopCat.singularCohomologyMap
      (thomPairProj (Fin 1 → ℂ) L.core.Fiber) (finrank ℝ (Fin 1 → ℂ))) hab
    have ha := ConcreteCategory.congr_hom hcomp a
    have hb := ConcreteCategory.congr_hom hcomp b
    simp only [ConcreteCategory.comp_apply, ModuleCat.id_apply] at ha hb
    rw [← ha, ← hb, h]
  -- Thom class `U` is nonzero (restricts to `modelClassOne ℓ ≠ 0` on a fibre over any `b₀ : BG`):
  have hι : Fintype.card (Fin (2 * finrank ℂ (Fin 1 → ℂ))) = finrank ℝ (Fin 1 → ℂ) := by
    rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex]
  let U := (VectorBundleOrientation.complex (Fin 1 → ℂ) L.core.Fiber).thomClassOfModel
    hι (complexOrientation (Fin 1 → ℂ)) (modLModelClassOne ℓ)
  have hU_ne : U ≠ 0 := by
    intro hU0
    obtain ⟨b₀⟩ : Nonempty (classifyingSpace G) :=
      ⟨classifyingSpaceProj G (Classical.arbitrary (universalGSpace G))⟩
    let e := trivializationAt (Fin 1 → ℂ) L.core.Fiber b₀
    have hb₀ : b₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b₀
    have _ : e.IsLinear ℝ := Trivialization.isLinear_restrictScalars ℝ ℂ e
    have hfib := singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq
      (hι := hι) (VectorBundleOrientation.complex (Fin 1 → ℂ) L.core.Fiber) e hb₀
      (VectorBundleOrientation.mapOrientation_complex (Fin 1 → ℂ) L.core.Fiber e hb₀)
      (g := modLModelClassOne ℓ)
    dsimp only [U] at hU0
    rw [hU0, map_zero] at hfib
    have hinj_e : Function.Injective (TopPair.singularCohomologyMap (R := modLObj ℓ) (k := ZMod ℓ)
        (M := modLObj ℓ) (e.continuousLinearEquivAt ℝ b₀ hb₀).complZeroPairIso.hom
        (finrank ℝ (Fin 1 → ℂ))) :=
      (ModuleCat.mono_iff_injective _).mp
        (IsIso.mono_of_iso ((TopPair.singularCohomologyFunctor (modLObj ℓ) (ZMod ℓ) (modLObj ℓ)
          (finrank ℝ (Fin 1 → ℂ))).mapIso
          (e.continuousLinearEquivAt ℝ b₀ hb₀).complZeroPairIso.op).hom)
    exact modLModelClassOne_ne_zero ℓ (hinj_e (by rw [map_zero]; exact hfib.symm))
  -- Therefore `repTopChern ≠ 0`!
  intro hz
  rw [repTopChern_eq_zero_iff] at hz
  have hz' : TauCeti.eulerClass (modLObj ℓ) (ZMod ℓ) (modLObj ℓ) (Fin 1 → ℂ) L.core.Fiber
      (finrank ℝ (Fin 1 → ℂ)) U = 0 :=
    (modLTopChern_rank_one_eq_zero_iff ℓ L.core L.indexAt_eq).mp hz
  rw [TauCeti.eulerClass_def, ConcreteCategory.comp_apply] at hz'
  have h3 : (thomPair (Fin 1 → ℂ) L.core.Fiber).singularCohomologyπ (modLObj ℓ) (ZMod ℓ)
      (modLObj ℓ) (finrank ℝ (Fin 1 → ℂ)) U = 0 :=
    hinj_s0 (hz'.trans (map_zero _).symm)
  exact hU_ne (hinj_rel (h3.trans (map_zero _).symm))

private lemma exists_repTopChern_primitiveCyclicChar_eq (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n] :
    ∃ c : ZMod ℓ,
      repTopChern ℓ (CyclicGrp n) (Bundle.characterRep (primitiveCyclicChar n)) =
        c • cyclicRingX ℓ n := by
  have hdeg := repTopChern_homogeneous ℓ (CyclicGrp n)
    (Bundle.characterRep (primitiveCyclicChar n))
  obtain ⟨⟨c, _⟩, hc⟩ := Rep.FiniteCyclicGroup.groupCohomologyπEven_surjective
    (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) (cyclicGrpGen n)
    (forall_mem_zpowers_cyclicGrpGen n) 2 (even_two_mul 1)
    ((repTopChern ℓ (CyclicGrp n) (Bundle.characterRep (primitiveCyclicChar n))) 2)
  refine ⟨c, ?_⟩
  rw [hdeg, cyclicRingX_eq, ← DirectSum.of_smul]
  congr 1
  rw [← hc, cyclicEvenClass_succ, ← map_smul]
  congr 1; apply Subtype.ext; simp

/-- Unit scalar `u_n ∈ (ZMod ℓ)ˣ` expressing `repTopChern ℓ (CyclicGrp n) L_{χ_n}` as
`(u_n : ZMod ℓ) • cyclicRingX ℓ n` when `ℓ ∣ n`. -/
def repChernUnit (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n] (hdvd : ℓ ∣ n) : (ZMod ℓ)ˣ :=
  Units.mk0 (Classical.choose (exists_repTopChern_primitiveCyclicChar_eq ℓ n)) fun hc0 ↦ by
    have h := Classical.choose_spec (exists_repTopChern_primitiveCyclicChar_eq ℓ n)
    rw [hc0, zero_smul] at h
    exact repTopChern_primitiveCyclicChar_ne_zero ℓ n hdvd h

theorem repTopChern_primitiveCyclicChar_eq (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n] (hdvd : ℓ ∣ n) :
    repTopChern ℓ (CyclicGrp n) (Bundle.characterRep (primitiveCyclicChar n)) =
      (repChernUnit ℓ n hdvd : ZMod ℓ) • cyclicRingX ℓ n :=
  Classical.choose_spec (exists_repTopChern_primitiveCyclicChar_eq ℓ n)

/-- **Explicit Carry 2-Cocycle on `CyclicGrp n`**: `z_n(x, y) = 1` iff `val(x) + val(y) ≥ n`.
Used to prove primitivity `μ^*(cyclicRingX ℓ n) = pr_1^*(cyclicRingX ℓ n) + pr_2^*(cyclicRingX ℓ n)`
uniformly for all primes `ℓ ∣ n` (including `ℓ = 2, n = 2` and `ℓ = 2, 4 ∣ n`). -/
private def carryCocycle (ℓ n : ℕ) [NeZero n] :
    groupCohomology.cocycles₂ (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) :=
  ⟨fun p ↦ if ZMod.val (Multiplicative.toAdd p.1) + ZMod.val (Multiplicative.toAdd p.2) < n
      then 0 else 1,
    (groupCohomology.mem_cocycles₂_iff _).mpr fun x y z ↦ by
      set a := ZMod.val (Multiplicative.toAdd x)
      set b := ZMod.val (Multiplicative.toAdd y)
      set c := ZMod.val (Multiplicative.toAdd z)
      have ha : a < n := ZMod.val_lt _
      have hb : b < n := ZMod.val_lt _
      have hc : c < n := ZMod.val_lt _
      have hab : ZMod.val (Multiplicative.toAdd (x * y)) =
          if a + b < n then a + b else a + b - n := by
        rw [toAdd_mul, ZMod.val_add]
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hbc : ZMod.val (Multiplicative.toAdd (y * z)) =
          if b + c < n then b + c else b + c - n := by
        rw [toAdd_mul, ZMod.val_add]
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [Representation.isTrivial_apply]
      rw [hab, hbc]
      split_ifs <;> first | (exfalso; omega) | ring⟩

private lemma carryCocycle_class_ne_zero (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n] (hdvd : ℓ ∣ n) :
    groupCohomology.H2π (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) (carryCocycle ℓ n) ≠ 0 := by
  rw [ne_eq, groupCohomology.H2π_eq_zero_iff]
  rintro ⟨f, hf⟩
  have hrel : ∀ x y : CyclicGrp n,
      f y - f (x * y) + f x = (carryCocycle ℓ n).1 (x, y) := fun x y ↦ by
    have h := congrFun hf (x, y)
    simpa [groupCohomology.d₁₂_hom_apply, Representation.isTrivial_apply] using h
  have hn1 : 1 < n := by
    have hp := (Fact.out : ℓ.Prime).two_le
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hdvd
    omega
  have _ : Fact (1 < n) := ⟨hn1⟩
  let g := cyclicGrpGen n
  have hsumL : ∑ k ∈ Finset.range n, (f g - f (g ^ k * g) + f (g ^ k)) = (n : ZMod ℓ) * f g := by
    have hsplit : ∑ k ∈ Finset.range n, (f g - f (g ^ k * g) + f (g ^ k)) =
        (∑ _ ∈ Finset.range n, f g) -
          ∑ k ∈ Finset.range n, (f (g ^ (k + 1)) - f (g ^ k)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ]; ring
    rw [hsplit, Finset.sum_range_sub (fun k ↦ f (g ^ k)) n, pow_card_cyclicGrpGen n,
      pow_zero, sub_self, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsumR : ∑ k ∈ Finset.range n, (carryCocycle ℓ n).1 (g ^ k, g) = (1 : ZMod ℓ) := by
    rw [Finset.sum_eq_single (n - 1)]
    · change (if ZMod.val (Multiplicative.toAdd (g ^ (n - 1))) +
          ZMod.val (Multiplicative.toAdd g) < n then (0 : ZMod ℓ) else 1) = 1
      have h1 : ZMod.val (Multiplicative.toAdd g) = 1 := ZMod.val_one n
      have h2 : ZMod.val (Multiplicative.toAdd (g ^ (n - 1))) = n - 1 := by
        rw [toAdd_pow, show Multiplicative.toAdd g = (1 : ZMod n) from rfl, nsmul_eq_mul, mul_one,
          ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2, ite_eq_right (by omega)]
    · intro k hk hne
      rw [Finset.mem_range] at hk
      change (if ZMod.val (Multiplicative.toAdd (g ^ k)) +
          ZMod.val (Multiplicative.toAdd g) < n then (0 : ZMod ℓ) else 1) = 0
      have h1 : ZMod.val (Multiplicative.toAdd g) = 1 := ZMod.val_one n
      have h2 : ZMod.val (Multiplicative.toAdd (g ^ k)) = k := by
        rw [toAdd_pow, show Multiplicative.toAdd g = (1 : ZMod n) from rfl, nsmul_eq_mul, mul_one,
          ZMod.val_natCast, Nat.mod_eq_of_lt hk]
      rw [h1, h2, ite_eq_left (by omega)]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have heq : ∑ k ∈ Finset.range n, (f g - f (g ^ k * g) + f (g ^ k)) =
      ∑ k ∈ Finset.range n, (carryCocycle ℓ n).1 (g ^ k, g) :=
    Finset.sum_congr rfl fun k _ ↦ hrel (g ^ k) g
  rw [hsumL, hsumR, (ZMod.natCast_eq_zero_iff n ℓ).mpr hdvd, zero_mul] at heq
  exact zero_ne_one heq

private lemma H2π_map_eq {k G H : Type} [CommRing k] [Group G] [Group H]
    (φ : H →* G) (z : groupCohomology.cocycles₂ (Rep.trivial k G k)) :
    groupCohomology.map φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
        (𝟙 (Rep.trivial k H k)) 2
        (groupCohomology.H2π (Rep.trivial k G k) z) =
      groupCohomology.H2π (Rep.trivial k H k)
        ⟨fun p ↦ z.1 (φ p.1, φ p.2), (groupCohomology.mem_cocycles₂_iff _).mpr fun x y w ↦ by
          have hcoc := (groupCohomology.mem_cocycles₂_iff _).mp z.2 (φ x) (φ y) (φ w)
          simpa [map_mul, Representation.isTrivial_apply] using hcoc⟩ := by
  unfold groupCohomology.H2π
  rw [← ConcreteCategory.comp_apply, Category.assoc]
  have h1 : groupCohomology.π (Rep.trivial k G k) 2 ≫
      groupCohomology.map φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
        (𝟙 (Rep.trivial k H k)) 2 =
      HomologicalComplex.cyclesMap
          (groupCohomology.cochainsMap φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
            (𝟙 (Rep.trivial k H k))) 2 ≫
        groupCohomology.π (Rep.trivial k H k) 2 :=
    HomologicalComplex.homologyπ_naturality
      (groupCohomology.cochainsMap φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
        (𝟙 (Rep.trivial k H k))) 2
  rw [h1, ConcreteCategory.comp_apply]
  refine congrArg (groupCohomology.π (Rep.trivial k H k) 2) ?_
  apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles (Rep.trivial k H k) 2)).mp
    inferInstance
  have hci := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i
      (groupCohomology.cochainsMap φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
        (𝟙 (Rep.trivial k H k))) 2)
    ((groupCohomology.isoCocycles₂ (Rep.trivial k G k)).inv z)
  simp only [ConcreteCategory.comp_apply] at hci
  change (HomologicalComplex.iCycles (groupCohomology.inhomogeneousCochains (Rep.trivial k H k)) 2)
      ((HomologicalComplex.cyclesMap (groupCohomology.cochainsMap φ (A := Rep.trivial k G k)
        (B := Rep.trivial k H k) (𝟙 (Rep.trivial k H k))) 2)
        ((groupCohomology.isoCocycles₂ (Rep.trivial k G k)).inv z)) =
    (HomologicalComplex.iCycles (groupCohomology.inhomogeneousCochains (Rep.trivial k H k)) 2)
      ((groupCohomology.isoCocycles₂ (Rep.trivial k H k)).inv _)
  rw [hci]
  change ((groupCohomology.cochainsMap φ (A := Rep.trivial k G k) (B := Rep.trivial k H k)
      (𝟙 (Rep.trivial k H k))).f 2)
      ((groupCohomology.iCocycles (Rep.trivial k G k) 2)
        ((groupCohomology.isoCocycles₂ (Rep.trivial k G k)).inv z)) =
    (groupCohomology.iCocycles (Rep.trivial k H k) 2)
      ((groupCohomology.isoCocycles₂ (Rep.trivial k H k)).inv _)
  rw [groupCohomology.isoCocycles₂_inv_comp_iCocycles_apply,
    groupCohomology.isoCocycles₂_inv_comp_iCocycles_apply]
  rfl

/-- Multiplication homomorphism `μ : C_n × C_n →* C_n`, `(x, y) ↦ x * y`. -/
def cyclicMulHom (n : ℕ) : CyclicGrp n × CyclicGrp n →* CyclicGrp n where
  toFun p := p.1 * p.2
  map_one' := mul_one 1
  map_mul' p q := mul_mul_mul_comm p.1 q.1 p.2 q.2

/-- **Primitivity of `cyclicRingX ℓ n`**: pulling back `cyclicRingX ℓ n` along multiplication
`μ : C_n × C_n →* C_n` gives `pr_1^*(cyclicRingX ℓ n) + pr_2^*(cyclicRingX ℓ n)` for EVERY
prime `ℓ ∣ n` (including `ℓ = 2, n = 2` and `ℓ = 2, 4 ∣ n`). -/
theorem cohomologyRingMap_cyclicMulHom_X (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n] (hdvd : ℓ ∣ n) :
    groupCohomology.cohomologyRingMap (k := ZMod ℓ) (cyclicMulHom n) (cyclicRingX ℓ n) =
      groupCohomology.cohomologyRingMap (k := ZMod ℓ)
        (MonoidHom.fst (CyclicGrp n) (CyclicGrp n)) (cyclicRingX ℓ n) +
      groupCohomology.cohomologyRingMap (k := ZMod ℓ)
        (MonoidHom.snd (CyclicGrp n) (CyclicGrp n)) (cyclicRingX ℓ n) := by
  let z := carryCocycle ℓ n
  let α := groupCohomology.H2π (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) z
  let TG := Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)
  let TP := Rep.trivial (ZMod ℓ) (CyclicGrp n × CyclicGrp n) (ZMod ℓ)
  have hprim : groupCohomology.map (cyclicMulHom n) (A := TG) (B := TP) (𝟙 TP) 2 α =
      groupCohomology.map (MonoidHom.fst (CyclicGrp n) (CyclicGrp n))
        (A := TG) (B := TP) (𝟙 TP) 2 α +
      groupCohomology.map (MonoidHom.snd (CyclicGrp n) (CyclicGrp n))
        (A := TG) (B := TP) (𝟙 TP) 2 α := by
    rw [H2π_map_eq, H2π_map_eq, H2π_map_eq, ← map_add, groupCohomology.H2π_eq_iff]
    refine ⟨fun p ↦ -(if ZMod.val (Multiplicative.toAdd p.1) +
        ZMod.val (Multiplicative.toAdd p.2) < n then (0 : ZMod ℓ) else 1), ?_⟩
    funext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
    set a₁ := ZMod.val (Multiplicative.toAdd x₁)
    set a₂ := ZMod.val (Multiplicative.toAdd x₂)
    set c₁ := ZMod.val (Multiplicative.toAdd y₁)
    set c₂ := ZMod.val (Multiplicative.toAdd y₂)
    have ha₁ : a₁ < n := ZMod.val_lt _
    have ha₂ : a₂ < n := ZMod.val_lt _
    have hc₁ : c₁ < n := ZMod.val_lt _
    have hc₂ : c₂ < n := ZMod.val_lt _
    have hval_add : ∀ u v : CyclicGrp n,
        ZMod.val (Multiplicative.toAdd (u * v)) =
          if ZMod.val (Multiplicative.toAdd u) + ZMod.val (Multiplicative.toAdd v) < n then
            ZMod.val (Multiplicative.toAdd u) + ZMod.val (Multiplicative.toAdd v)
          else ZMod.val (Multiplicative.toAdd u) + ZMod.val (Multiplicative.toAdd v) - n := by
      intro u v
      have hu := ZMod.val_lt (Multiplicative.toAdd u)
      have hv := ZMod.val_lt (Multiplicative.toAdd v)
      rw [toAdd_mul, ZMod.val_add]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    change (-(if c₁ + c₂ < n then (0 : ZMod ℓ) else 1)) -
        (-(if ZMod.val (Multiplicative.toAdd (x₁ * y₁)) +
          ZMod.val (Multiplicative.toAdd (x₂ * y₂)) < n then 0 else 1)) +
        (-(if a₁ + a₂ < n then 0 else 1)) =
      (if ZMod.val (Multiplicative.toAdd (x₁ * x₂)) +
        ZMod.val (Multiplicative.toAdd (y₁ * y₂)) < n then 0 else 1) -
      ((if a₁ + c₁ < n then 0 else 1) + (if a₂ + c₂ < n then 0 else 1))
    rw [hval_add x₁ y₁, hval_add x₂ y₂, hval_add x₁ x₂, hval_add y₁ y₂]
    dsimp only [a₁, a₂, c₁, c₂] at *
    split_ifs <;> first | (exfalso; omega) | ring
  -- Express `α = v • cyclicEvenClass ... 1` with `v ≠ 0`:
  obtain ⟨⟨v, _⟩, hv⟩ := Rep.FiniteCyclicGroup.groupCohomologyπEven_surjective
    (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) (cyclicGrpGen n)
    (forall_mem_zpowers_cyclicGrpGen n) 2 (even_two_mul 1) α
  have hα_eq : α = v • cyclicEvenClass (ZMod ℓ) (cyclicGrpGen n)
      (forall_mem_zpowers_cyclicGrpGen n) 1 := by
    rw [← hv, cyclicEvenClass_succ, ← map_smul]; congr 1; apply Subtype.ext; simp
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    rw [hv0, zero_smul] at hα_eq
    exact carryCocycle_class_ne_zero ℓ n hdvd hα_eq
  rw [hα_eq, map_smul, map_smul, map_smul, ← smul_add] at hprim
  have hbase := smul_right_injective _ hv_ne hprim
  rw [cyclicRingX_eq, groupCohomology.cohomologyRingMap_of, groupCohomology.cohomologyRingMap_of,
    groupCohomology.cohomologyRingMap_of, ← map_add, hbase]

/-- **Additivity of `cyclicRingX ℓ n` Pullbacks**: for any group `G` and any two homomorphisms
`φ₁, φ₂ : G →* CyclicGrp n`, `(φ₁ * φ₂)^*(cyclicRingX ℓ n) = φ₁^*(x) + φ₂^*(x)`. -/
theorem cohomologyRingMap_mul_cyclicRingX {G : Type} [Group G] (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (φ₁ φ₂ : G →* CyclicGrp n) :
    groupCohomology.cohomologyRingMap (k := ZMod ℓ) (φ₁ * φ₂) (cyclicRingX ℓ n) =
      groupCohomology.cohomologyRingMap (k := ZMod ℓ) φ₁ (cyclicRingX ℓ n) +
      groupCohomology.cohomologyRingMap (k := ZMod ℓ) φ₂ (cyclicRingX ℓ n) := by
  have hfac : φ₁ * φ₂ = (cyclicMulHom n).comp (MonoidHom.prod φ₁ φ₂) := by ext g; rfl
  rw [hfac, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
    cohomologyRingMap_cyclicMulHom_X ℓ n hdvd, map_add,
    ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp,
    ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
  rfl

/-- **Exact Character Formula**: for any group `G` and any homomorphism `φ : G →* CyclicGrp n`,
`repTopChern ℓ G (characterRep (primitiveCyclicChar n ∘ φ)) = (repChernUnit ℓ n) • φ^*(x)`. -/
theorem repTopChern_characterRep_comp {G : Type} [Group G] (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (φ : G →* CyclicGrp n) :
    repTopChern ℓ G (Bundle.characterRep ((primitiveCyclicChar n).comp φ)) =
      (repChernUnit ℓ n hdvd : ZMod ℓ) •
        groupCohomology.cohomologyRingMap (k := ZMod ℓ) φ (cyclicRingX ℓ n) := by
  have hcomp : Bundle.characterRep ((primitiveCyclicChar n).comp φ) =
      (Bundle.characterRep (primitiveCyclicChar n)).comp φ := rfl
  rw [hcomp, repTopChern_comp, repTopChern_primitiveCyclicChar_eq ℓ n hdvd, map_smul]

/-- **Tensor Additivity for Finite-Order Character Line Bundles**: for any `φ₁, φ₂ : G →* C_n`,
`c_1(L_{χ_n ∘ φ₁} ⊗ L_{χ_n ∘ φ₂}) = c_1(L_{χ_n ∘ φ₁}) + c_1(L_{χ_n ∘ φ₂})`. -/
theorem repTopChern_characterRep_mul {G : Type} [Group G] (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (φ₁ φ₂ : G →* CyclicGrp n) :
    repTopChern ℓ G (Bundle.characterRep ((primitiveCyclicChar n).comp (φ₁ * φ₂))) =
      repTopChern ℓ G (Bundle.characterRep ((primitiveCyclicChar n).comp φ₁)) +
      repTopChern ℓ G (Bundle.characterRep ((primitiveCyclicChar n).comp φ₂)) := by
  rw [repTopChern_characterRep_comp ℓ n hdvd (φ₁ * φ₂),
    repTopChern_characterRep_comp ℓ n hdvd φ₁,
    repTopChern_characterRep_comp ℓ n hdvd φ₂,
    cohomologyRingMap_mul_cyclicRingX ℓ n hdvd φ₁ φ₂, smul_add]

end CharacterChern

end PaperLib.Algebra.KTheory.QuillenFiniteField
