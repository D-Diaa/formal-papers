/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.MatrixReconstruction
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Prescription
import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Cardinality
import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem
import TauCeti.NumberTheory.ClassFieldTheory.MuNRep
import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.ContCohomology.NatCardComparison
import TauCeti.RingTheory.Henselian.Basic

/-!
# Principality of the Generic Principal Series Reducibility Ideal

For a prime `p > 3`, a finite field `k` of characteristic `p`, a complete Noetherian local ring
`(R, 𝔪_R)` with surjective residue map `res : R →+* k`, and a two-dimensional
pseudorepresentation `P : Pseudorep G_{ℚ_p} R` that is locally constant modulo every power
`𝔪_R^(n+1)` and reduces modulo `𝔪_R` to `χ₁ + χ₂` with `χ₁ ≠ χ₂`, `χ₁ ≠ χ₂ * χ̄_cyc`, and
`χ₂ ≠ χ₁ * χ̄_cyc`, this module constructs the Peirce corner reducibility ideal `r ⊆ R` and
proves that `r` is principal:

1. Local Galois cohomology bound (`finrank_z1Norm_le_one`): Tate's local Euler characteristic
   formula and local Tate duality give `dim_k Z¹_norm(G_{ℚ_p}, k(ψ)) ≤ 1` for every locally
   constant character `ψ : G_{ℚ_p} →* kˣ` with `ψ ≠ 1`, `ψ ≠ χ̄_cyc`.
2. Henselian idempotent and Peirce corner pairing: lifting the distinct residual eigenvalues of
   `g₀` via `TauCeti.IsAdicComplete.henselianLocalRing` produces an idempotent `e` in the trace
   radical quotient of `MonoidAlgebra R G_{ℚ_p}`, whose Bellaïche–Chenevier corner pairing
   generates a reducibility ideal `r`.
3. Artin–Rees and Nakayama principality: Artin–Rees gives local constancy of the normalized
   corner pairing modulo `𝔪_R · r`, the left/right bimodule cocycle identities collapse its
   image in `r / 𝔪_R r` to a line over `k`, and Nakayama's lemma concludes `r = Ideal.span {c}`.

## Main declarations
* `PadicLanglands.exists_principal_reducibilityIdeal_genericPrincipal`
-/

@[expose] public section

open CategoryTheory Polynomial TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology

namespace PadicLanglands

/-! ### 1. Local Galois Cohomology Dimension Bound for Generic Residual Characters -/

section LocalCohomologyBound

/-- The discrete `G_{ℚ_p}`-module `k(ψ)` underlying a finite field `k` of characteristic `p`
twisted by a character `ψ : G_{ℚ_p} →* kˣ`. -/
private structure CharMod (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    (ψ : Field.absoluteGaloisGroup ℚ_[p] →* kˣ) where
  val : k

private lemma charMod_ext {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    {ψ : Field.absoluteGaloisGroup ℚ_[p] →* kˣ} {x y : CharMod p k ψ}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private def charModEquiv (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    (ψ : Field.absoluteGaloisGroup ℚ_[p] →* kˣ) : CharMod p k ψ ≃ k where
  toFun x := x.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    {ψ : Field.absoluteGaloisGroup ℚ_[p] →* kˣ} : AddCommGroup (CharMod p k ψ) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := charMod_ext (add_assoc _ _ _)
  zero_add _ := charMod_ext (zero_add _)
  add_zero _ := charMod_ext (add_zero _)
  nsmul_zero _ := charMod_ext (zero_smul ℕ _)
  nsmul_succ _ _ := charMod_ext (succ_nsmul _ _)
  zsmul_zero' _ := charMod_ext (zero_smul ℤ _)
  zsmul_succ' _ _ := charMod_ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := charMod_ext (SubNegMonoid.zsmul_neg' _ _)
  sub_eq_add_neg _ _ := charMod_ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := charMod_ext (neg_add_cancel _)
  add_comm _ _ := charMod_ext (add_comm _ _)

private instance {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {ψ : Field.absoluteGaloisGroup ℚ_[p] →* kˣ} : Module (ZMod p) (CharMod p k ψ) where
  smul r x := ⟨ZMod.castHom dvd_rfl k r * x.val⟩
  one_smul x := charMod_ext (by
    change ZMod.castHom dvd_rfl k 1 * x.val = x.val
    simp)
  mul_smul r s x := charMod_ext (by
    change ZMod.castHom dvd_rfl k (r * s) * x.val =
      ZMod.castHom dvd_rfl k r * (ZMod.castHom dvd_rfl k s * x.val)
    simp [mul_assoc])
  smul_zero r := charMod_ext (mul_zero _)
  smul_add r x y := charMod_ext (mul_add _ _ _)
  add_smul r s x := charMod_ext (by
    change ZMod.castHom dvd_rfl k (r + s) * x.val =
      ZMod.castHom dvd_rfl k r * x.val + ZMod.castHom dvd_rfl k s * x.val
    simp [add_mul])
  zero_smul x := charMod_ext (by
    change ZMod.castHom dvd_rfl k 0 * x.val = 0
    simp)

private instance {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    {ψ : Field.absoluteGaloisGroup ℚ_[p] →* kˣ} :
    DistribMulAction (Field.absoluteGaloisGroup ℚ_[p]) (CharMod p k ψ) where
  smul g x := ⟨(ψ g : k) * x.val⟩
  one_smul x := charMod_ext (by
    change (ψ 1 : k) * x.val = x.val
    simp)
  mul_smul g h x := charMod_ext (by
    change (ψ (g * h) : k) * x.val = (ψ g : k) * ((ψ h : k) * x.val)
    simp [mul_assoc])
  smul_zero g := charMod_ext (mul_zero _)
  smul_add g x y := charMod_ext (mul_add _ _ _)

private instance {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {ψ : Field.absoluteGaloisGroup ℚ_[p] →* kˣ} :
    SMulCommClass (Field.absoluteGaloisGroup ℚ_[p]) (ZMod p) (CharMod p k ψ) where
  smul_comm g r x := charMod_ext (by
    change (ψ g : k) * (ZMod.castHom dvd_rfl k r * x.val) =
      ZMod.castHom dvd_rfl k r * ((ψ g : k) * x.val)
    ring)

private instance {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    {ψ : Field.absoluteGaloisGroup ℚ_[p] →* kˣ} : TopologicalSpace (CharMod p k ψ) := ⊥

private instance {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    {ψ : Field.absoluteGaloisGroup ℚ_[p] →* kˣ} :
    DiscreteTopology (CharMod p k ψ) := ⟨rfl⟩

private instance {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    {ψ : Field.absoluteGaloisGroup ℚ_[p] →* kˣ} : IsTopologicalAddGroup (CharMod p k ψ) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

private instance {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {ψ : Field.absoluteGaloisGroup ℚ_[p] →* kˣ} :
    ContinuousSMul (ZMod p) (CharMod p k ψ) where
  continuous_smul := continuous_of_discreteTopology

private lemma continuousSMul_charMod {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    {ψ : Field.absoluteGaloisGroup ℚ_[p] →* kˣ} (hψ : IsLocallyConstant ψ) :
    ContinuousSMul (Field.absoluteGaloisGroup ℚ_[p]) (CharMod p k ψ) where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    intro ⟨g, x⟩
    let act : Field.absoluteGaloisGroup ℚ_[p] → CharMod p k ψ := fun h ↦ h • x
    have hlc : IsLocallyConstant act :=
      hψ.comp (fun u : kˣ ↦ (⟨(u : k) * x.val⟩ : CharMod p k ψ))
    have hcont : Continuous act := hlc.continuous
    have hopen : IsOpen (act ⁻¹' {g • x}) :=
      hcont.isOpen_preimage _ (isOpen_discrete _)
    have hprod : IsOpen ((act ⁻¹' {g • x}) ×ˢ ({x} : Set (CharMod p k ψ))) :=
      hopen.prod (isOpen_discrete _)
    have hmem : (g, x) ∈ (act ⁻¹' {g • x}) ×ˢ ({x} : Set (CharMod p k ψ)) := ⟨rfl, rfl⟩
    rw [ContinuousAt, nhds_discrete (α := CharMod p k ψ), Filter.tendsto_pure]
    refine Filter.mem_of_superset (hprod.mem_nhds hmem) ?_
    rintro ⟨h, y⟩ ⟨hh, hy⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact hh

private lemma val_toZModPow_one (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    (PadicInt.toZModPow 1 x).val = (PadicInt.toZMod x).val := by
  have hcast :
      (ZMod.castHom (by rw [pow_one] : p ∣ p ^ 1) (ZMod p)).comp (PadicInt.toZModPow 1) =
        PadicInt.toZMod := by
    apply ZMod.ringHom_eq_of_ker_eq
    ext y
    simp only [RingHom.mem_ker, RingHom.comp_apply, ZMod.castHom_apply]
    have hbij : Function.Injective (ZMod.castHom (by rw [pow_one] : p ∣ p ^ 1) (ZMod p)) := by
      have hcard : Fintype.card (ZMod (p ^ 1)) = Fintype.card (ZMod p) := by
        simp [ZMod.card, pow_one]
      have hsurj : Function.Surjective (ZMod.castHom (by rw [pow_one] : p ∣ p ^ 1) (ZMod p)) :=
        ZMod.ringHom_surjective _
      exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩ |>.1
    have hzero : ZMod.cast (PadicInt.toZModPow 1 y) = (0 : ZMod p) ↔
        PadicInt.toZModPow 1 y = 0 := by
      constructor
      · intro h; exact hbij (by simpa using h)
      · intro h; simp [h]
    rw [hzero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one,
      ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  have heq : (ZMod.castHom (by rw [pow_one] : p ∣ p ^ 1) (ZMod p)) (PadicInt.toZModPow 1 x) =
      PadicInt.toZMod x := congrArg (fun f : ℤ_[p] →+* ZMod p ↦ f x) hcast
  have hlt : (PadicInt.toZModPow 1 x).val < p := by
    have h : (PadicInt.toZModPow 1 x).val < p ^ 1 := ZMod.val_lt _
    simpa [pow_one] using h
  rw [← heq, ZMod.castHom_apply]
  have hnat : ((PadicInt.toZModPow 1 x).val : ZMod p) =
      ZMod.cast (PadicInt.toZModPow 1 x) := by
    rw [← ZMod.cast_natCast (by rw [pow_one] : p ∣ p ^ 1), ZMod.natCast_zmod_val]
  rw [← hnat, ZMod.val_natCast_of_lt hlt]

private lemma muNRep_ρ_eq_smul_toZMod (p : ℕ) [Fact p.Prime]
    (g : Field.absoluteGaloisGroup ℚ_[p]) (x : (muNRep p ℚ_[p]).V) :
    (muNRep p ℚ_[p]).ρ g x =
      (PadicInt.toZMod (localCyclotomicCharacter p ℚ_[p] g : ℤ_[p])) • x := by
  let y : KummerCoeff ℚ_[p] p := (kummerCoeffEquivMuNRep p ℚ_[p]).symm x
  have hxy : kummerCoeffEquivMuNRep p ℚ_[p] y = x := AddEquiv.apply_symm_apply _ x
  rw [← hxy, ← kummerCoeffEquivMuNRep_smul]
  set τ : AbsoluteGaloisGroup ℚ_[p] := absoluteGaloisGroupRestrictEquiv ℚ_[p] g
  have hτ : τ • y =
      (PadicInt.toZMod (localCyclotomicCharacter p ℚ_[p] g : ℤ_[p])).val • y := by
    set u : (SeparableClosure ℚ_[p])ˣ := y.toMul.1
    have hu : ((u : SeparableClosure ℚ_[p]) : AlgebraicClosure ℚ_[p]) ^ p ^ 1 = 1 := by
      rw [pow_one, ← IntermediateField.coe_pow, ← Units.val_pow_eq_pow_val,
        (mem_rootsOfUnity _ _).1 y.toMul.2, Units.val_one, IntermediateField.coe_one]
    have hspec := cyclotomicCharacter.spec p g.toRingEquiv _ hu
    rw [val_toZModPow_one p _] at hspec
    refine Additive.toMul.injective (Subtype.ext (Units.ext (Subtype.ext ?_)))
    simp only [toMul_nsmul, SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, Additive.toMul_smul,
      rootsOfUnity.coe_smul, AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass]
    rw [localCyclotomicCharacter_apply, ← hspec]
    exact coe_absoluteGaloisGroupRestrictEquiv_apply ℚ_[p] g (u : SeparableClosure ℚ_[p])
  rw [hτ, map_nsmul, hxy, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

/-- The `k`-vector space of locally constant `1`-cocycles for `ψ : G_{ℚ_p} →* kˣ` normalized
to vanish at a chosen element `g₀ ∈ G_{ℚ_p}`. -/
private def z1Norm (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    (ψ : Field.absoluteGaloisGroup ℚ_[p] →* kˣ) (g₀ : Field.absoluteGaloisGroup ℚ_[p]) :
    Submodule k (Field.absoluteGaloisGroup ℚ_[p] → k) where
  carrier := { c | IsLocallyConstant c ∧
    (∀ g h, c (g * h) = (ψ g : k) * c h + c g) ∧ c g₀ = 0 }
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ ↦ by simp, rfl⟩
  add_mem' := fun {a b} ⟨ha_lc, ha_coc, ha0⟩ ⟨hb_lc, hb_coc, hb0⟩ ↦
    ⟨ha_lc.add hb_lc, fun g h ↦ by
      simp only [Pi.add_apply, ha_coc g h, hb_coc g h]
      ring, by simp [ha0, hb0]⟩
  smul_mem' := fun t {a} ⟨ha_lc, ha_coc, ha0⟩ ↦
    ⟨ha_lc.comp (fun x ↦ t * x), fun g h ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, ha_coc g h]
      ring, by simp [ha0]⟩

/-- For a finite field `k` of characteristic `p` and a locally constant character
`ψ : G_{ℚ_p} →* kˣ` with `ψ ≠ 1`, `ψ ≠ χ̄_cyc`, and `ψ g₀ ≠ 1`, the space of normalized
`1`-cocycles `z1Norm p k ψ g₀` is finite-dimensional of `k`-dimension at most `1`. -/
private theorem finrank_z1Norm_le_one (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k]
    [CharP k p] (ψ : Field.absoluteGaloisGroup ℚ_[p] →* kˣ) (hψ_lc : IsLocallyConstant ψ)
    (hψ_ne_cyc : ψ ≠
      (Units.map ((ZMod.castHom dvd_rfl k).toMonoidHom.comp PadicInt.toZMod.toMonoidHom)).comp
        (localCyclotomicCharacter p ℚ_[p]))
    (g₀ : Field.absoluteGaloisGroup ℚ_[p]) (hg₀ : ψ g₀ ≠ 1) :
    Module.Finite k (z1Norm p k ψ g₀) ∧ Module.finrank k (z1Norm p k ψ g₀) ≤ 1 := by
  let G := Field.absoluteGaloisGroup ℚ_[p]
  let _ : ContinuousSMul G (CharMod p k ψ) := continuousSMul_charMod hψ_lc
  have hFinM : Finite (CharMod p k ψ) := Finite.of_equiv k (charModEquiv p k ψ).symm
  let A : GalRep p ℚ_[p] := ofDiscreteModule (ZMod p) G (CharMod p k ψ)
  let _ : Finite A.V := hFinM
  let _ : DistribMulAction G A.V := TopRep.distribMulAction A
  let _ : DiscreteTopology A.V := inferInstanceAs (DiscreteTopology (CharMod p k ψ))
  let _ : ContinuousSMul G A.V := continuousSMul_charMod hψ_lc
  let _ : Fact (IsSmoothDiscrete (ZMod p) A) :=
    ⟨ofDiscreteModule_isSmoothDiscrete (ZMod p) G (CharMod p k ψ)⟩
  -- Step 1: `#H⁰(G, A) = 1` because `ψ g₀ ≠ 1`.
  have hH0_sub : Subsingleton (H0 G A.V) := by
    refine ⟨fun x y ↦ Subtype.ext (charMod_ext ?_)⟩
    have hx : g₀ • x.1 = x.1 := (FixedPoints.mem_addSubgroup G A.V x.1).mp x.2 g₀
    have hy : g₀ • y.1 = y.1 := (FixedPoints.mem_addSubgroup G A.V y.1).mp y.2 g₀
    have hne : (ψ g₀ : k) - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hg₀ (Units.ext h))
    have hx0 : x.1.val = 0 := by
      have h1 : ((ψ g₀ : k) - 1) * x.1.val = 0 := by
        have h2 : (ψ g₀ : k) * x.1.val = x.1.val := congrArg CharMod.val hx
        linear_combination h2
      exact (mul_eq_zero.mp h1).resolve_left hne
    have hy0 : y.1.val = 0 := by
      have h1 : ((ψ g₀ : k) - 1) * y.1.val = 0 := by
        have h2 : (ψ g₀ : k) * y.1.val = y.1.val := congrArg CharMod.val hy
        linear_combination h2
      exact (mul_eq_zero.mp h1).resolve_left hne
    exact hx0.trans hy0.symm
  have hCardH0 : Nat.card (continuousCohomology 0 A) = 1 := by
    rw [← TopRep.natCard_H0_eq_natCard_continuousCohomology]
    exact Nat.card_unique
  -- Step 2: `#H²(G, A) = #Hom(A, μ_p) = 1` because `ψ ≠ χ̄_cyc`.
  have hHom_zero : ∀ f : A ⟶ muNRep p ℚ_[p], f = 0 := by
    intro f
    have hex : ∃ g₁ : G, (ψ g₁ : k) ≠
        ZMod.castHom dvd_rfl k
          (PadicInt.toZMod (localCyclotomicCharacter p ℚ_[p] g₁ : ℤ_[p])) := by
      by_contra hall
      apply hψ_ne_cyc
      ext g₁
      by_contra hne
      exact hall ⟨g₁, hne⟩
    obtain ⟨g₁, hg₁⟩ := hex
    set c : ZMod p := PadicInt.toZMod (localCyclotomicCharacter p ℚ_[p] g₁ : ℤ_[p])
    set u : k := (ψ g₁ : k) - ZMod.castHom dvd_rfl k c
    have hu : u ≠ 0 := sub_ne_zero.mpr hg₁
    have hfval : ∀ y : CharMod p k ψ, f.hom y = 0 := fun y ↦ by
      let x : CharMod p k ψ := ⟨u⁻¹ * y.val⟩
      have hint : f.hom (A.ρ g₁ x) = (muNRep p ℚ_[p]).ρ g₁ (f.hom x) :=
        DFunLike.congr_fun (f.hom.isIntertwining' g₁) x
      rw [ofDiscreteModule_ρ_apply_apply, muNRep_ρ_eq_smul_toZMod p g₁] at hint
      change f.hom (g₁ • x) = c • f.hom x at hint
      have hmap : f.hom (c • x) = c • f.hom x := f.hom.toContinuousLinearMap.map_smul c x
      rw [← hmap] at hint
      have hsub : f.hom (g₁ • x - c • x) = 0 := by
        have hms : f.hom (g₁ • x - c • x) = f.hom (g₁ • x) - f.hom (c • x) :=
          f.hom.toContinuousLinearMap.map_sub (g₁ • x) (c • x)
        rw [hms, hint, sub_self]
      have heq : g₁ • x - c • x = y := charMod_ext (by
        change (ψ g₁ : k) * (u⁻¹ * y.val) -
          ZMod.castHom dvd_rfl k c * (u⁻¹ * y.val) = y.val
        calc (ψ g₁ : k) * (u⁻¹ * y.val) - ZMod.castHom dvd_rfl k c * (u⁻¹ * y.val)
            = u * u⁻¹ * y.val := by simp only [u]; ring
          _ = y.val := by rw [mul_inv_cancel₀ hu, one_mul])
      rwa [heq] at hsub
    ext y
    exact hfval y
  have hHom_sub : Subsingleton (A ⟶ muNRep p ℚ_[p]) :=
    ⟨fun f g ↦ (hHom_zero f).trans (hHom_zero g).symm⟩
  have hp_unit : IsUnit (p : ℚ_[p]) :=
    Ne.isUnit (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hCardH2 : Nat.card (continuousCohomology 2 A) = 1 := by
    rw [natCard_continuousCohomology_two_eq_natCard_hom hp_unit A]
    exact Nat.card_unique
  -- Step 3: Tate's local Euler characteristic gives `#H¹(G, A.V) = #k`.
  have hCardA : Nat.card A.V = Nat.card k := Nat.card_congr (charModEquiv p k ψ)
  let _ : Module (ZMod p) k := RingHom.toModule (ZMod.castHom dvd_rfl k)
  have hCardK_pow : Nat.card k = p ^ Module.finrank (ZMod p) k := by
    have : Module.Finite (ZMod p) k := Module.Finite.of_finite
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := k), Nat.card_zmod]
  have hCardH1 : Nat.card (H1 G A.V) = Nat.card k := by
    have hTate := eulerCharacteristic_mixed p ℚ_[p] p (Fact.out : p.Prime).ne_zero A hFinM
    have hval : padicValNat p (p ^ Module.finrank (ZMod p) k) = Module.finrank (ZMod p) k := by
      rw [Nat.padicValNat_def, Nat.multiplicity_prime_pow]
    rw [TopRep.natCard_H1_eq_natCard_continuousCohomology, hTate, hCardH0, hCardH2, one_mul,
      one_mul, CommSemiring.finrank_self, one_mul, hCardA, hCardK_pow, hval]
  -- Step 4: Inject `z1Norm p k ψ g₀` into `H1 G A.V`.
  let toZ1 : z1Norm p k ψ g₀ → Z1 G A.V := fun c ↦
    ⟨fun g ↦ (⟨c.1 g⟩ : CharMod p k ψ),
      mem_Z1_iff.mpr ⟨(c.2.1.comp fun t : k ↦ (⟨t⟩ : CharMod p k ψ)).continuous,
        fun g h ↦ charMod_ext (by
          change c.1 (g * h) = (ψ g : k) * c.1 h + c.1 g
          exact c.2.2.1 g h)⟩⟩
  let toH1 : z1Norm p k ψ g₀ → H1 G A.V := fun c ↦ H1pi G A.V (toZ1 c)
  have htoH1_inj : Function.Injective toH1 := by
    intro c₁ c₂ hEq
    have hB1 : (toZ1 c₁ : G → A.V) - (toZ1 c₂ : G → A.V) ∈ B1 G A.V :=
      (H1pi_eq_iff (G := G) (M := A.V)).mp hEq
    obtain ⟨m, hm⟩ := (mem_B1_iff (G := G) (M := A.V)).mp hB1
    have hm0 : m.val = 0 := by
      have h0 := congrArg CharMod.val (hm g₀)
      simp only [Pi.sub_apply] at h0
      change (ψ g₀ : k) * m.val - m.val = c₁.1 g₀ - c₂.1 g₀ at h0
      rw [c₁.2.2.2, c₂.2.2.2, sub_self] at h0
      have hfac : ((ψ g₀ : k) - 1) * m.val = 0 := by linear_combination h0
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr fun h ↦ hg₀ (Units.ext h))
    ext g
    have hg := congrArg CharMod.val (hm g)
    simp only [Pi.sub_apply] at hg
    change (ψ g : k) * m.val - m.val = c₁.1 g - c₂.1 g at hg
    rw [hm0, mul_zero, sub_zero] at hg
    exact sub_eq_zero.mp hg.symm
  -- Step 5: Cardinality comparison `#k ^ dim ≤ #k` implies `dim ≤ 1`.
  have hCardH1_pos : 0 < Nat.card (H1 G A.V) := by rw [hCardH1]; exact Nat.card_pos
  have hFinH1 : Finite (H1 G A.V) := Nat.finite_of_card_ne_zero hCardH1_pos.ne'
  have hFinZ : Finite (z1Norm p k ψ g₀) := Finite.of_injective toH1 htoH1_inj
  have hFinDim : Module.Finite k (z1Norm p k ψ g₀) := Module.Finite.of_finite
  have hCardLe : Nat.card (z1Norm p k ψ g₀) ≤ Nat.card k := by
    rw [← hCardH1]
    exact Nat.card_le_card_of_injective toH1 htoH1_inj
  rw [Module.natCard_eq_pow_finrank (K := k)] at hCardLe
  have hk_gt : 1 < Nat.card k := Finite.one_lt_card
  refine ⟨hFinDim, ?_⟩
  by_contra hgt
  have hge2 : 2 ≤ Module.finrank k (z1Norm p k ψ g₀) := by omega
  have hpow : Nat.card k ^ 2 ≤ Nat.card k ^ Module.finrank k (z1Norm p k ψ g₀) :=
    Nat.pow_le_pow_right (by omega) hge2
  have hsq : Nat.card k < Nat.card k ^ 2 := by
    rw [sq]
    exact lt_mul_of_one_lt_right (by omega) hk_gt
  omega

end LocalCohomologyBound

/-! ### 2. Trace Radical Quotient, Hensel Idempotent, and Cotangent Collapse -/

section TraceRadicalAndCotangent

/-- Two-sided trace radical congruence on `MonoidAlgebra R G` for a pseudorepresentation `P`. -/
private def traceRadCon {G R : Type*} [Monoid G] [CommRing R]
    (P : GaloisDeformation.Pseudorep G R) : RingCon (MonoidAlgebra R G) where
  r x y := ∀ z : MonoidAlgebra R G, P.traceLinearMap ((x - y) * z) = 0
  iseqv :=
    { refl := fun x z ↦ by simp
      symm := fun {x y} h z ↦ by
        have h1 : (y - x) * z = -((x - y) * z) := by noncomm_ring
        rw [h1, map_neg, h z, neg_zero]
      trans := fun {x y z} hxy hyz w ↦ by
        have h1 : (x - z) * w = (x - y) * w + (y - z) * w := by noncomm_ring
        rw [h1, map_add, hxy w, hyz w, add_zero] }
  add' := fun {a b c d} hab hcd z ↦ by
    have h1 : (a + c - (b + d)) * z = (a - b) * z + (c - d) * z := by noncomm_ring
    rw [h1, map_add, hab z, hcd z, add_zero]
  mul' := fun {a b c d} hab hcd z ↦ by
    have hcomm := P.isCayleyHamiltonTraceForm_traceLinearMap.map_mul_comm
    have h1 : (a * c - b * d) * z = (a - b) * (c * z) + b * ((c - d) * z) := by noncomm_ring
    rw [h1, map_add, hab (c * z), zero_add, hcomm b ((c - d) * z), mul_assoc, hcd (z * b)]

private noncomputable def traceRadForm {G R : Type*} [Monoid G] [CommRing R]
    (P : GaloisDeformation.Pseudorep G R) : (traceRadCon P).Quotient →ₗ[R] R where
  toFun := Quotient.lift (P.traceLinearMap : MonoidAlgebra R G → R) fun x y h ↦ by
    have h1 := h 1
    rw [mul_one, map_sub, sub_eq_zero] at h1
    exact h1
  map_add' := Quotient.ind₂' fun x y ↦ map_add P.traceLinearMap x y
  map_smul' r := Quotient.ind' fun x ↦ by
    change P.traceLinearMap (r • x) = r * P.traceLinearMap x
    rw [map_smul, smul_eq_mul]

private lemma isCayleyHamiltonTraceForm_traceRadForm {G R : Type*} [Monoid G] [CommRing R]
    (P : GaloisDeformation.Pseudorep G R) :
    GaloisDeformation.IsCayleyHamiltonTraceForm R (traceRadForm P) where
  map_one := P.isCayleyHamiltonTraceForm_traceLinearMap.map_one
  map_mul_comm := Quotient.ind₂' fun x y ↦
    P.isCayleyHamiltonTraceForm_traceLinearMap.map_mul_comm x y
  map_trilinear x y z :=
    Quotient.inductionOn' x fun a ↦
      Quotient.inductionOn' y fun b ↦
        Quotient.inductionOn' z fun d ↦
          P.isCayleyHamiltonTraceForm_traceLinearMap.map_trilinear a b d

private lemma traceRadForm_faithful {G R : Type*} [Monoid G] [CommRing R]
    (P : GaloisDeformation.Pseudorep G R) {x : (traceRadCon P).Quotient}
    (hx : ∀ y : (traceRadCon P).Quotient, traceRadForm P (x * y) = 0) : x = 0 := by
  induction x using Quotient.inductionOn' with
  | h a =>
    exact Quotient.sound fun z ↦ by
      rw [sub_zero]
      exact hx ((traceRadCon P).mk' z)

private lemma cayley_hamilton_in_traceRadQuotient {G R : Type*} [Monoid G] [CommRing R]
    (P : GaloisDeformation.Pseudorep G R) (g : G) :
    let ι : G →* (traceRadCon P).Quotient :=
      (traceRadCon P).mk'.toMonoidHom.comp (MonoidAlgebra.of R G)
    ι g ^ 2 - P.trace g • ι g + P.det g • 1 = 0 := by
  intro ι
  refine traceRadForm_faithful P fun y ↦ ?_
  induction y using Quotient.inductionOn' with
  | h z =>
    change P.traceLinearMap
      (((MonoidAlgebra.of R G g) ^ 2 - P.trace g • MonoidAlgebra.of R G g +
        P.det g • 1) * z) = 0
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, add_zero]
    | single h a =>
      have h1 : (MonoidAlgebra.of R G g) ^ 2 * MonoidAlgebra.single h a =
          MonoidAlgebra.single (g ^ 2 * h) a := by
        rw [← map_pow, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul]
      have h2 : (P.trace g • MonoidAlgebra.of R G g) * MonoidAlgebra.single h a =
          MonoidAlgebra.single (g * h) (P.trace g * a) := by
        rw [smul_mul_assoc, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul,
          MonoidAlgebra.smul_single, smul_eq_mul]
      have h3 : (P.det g • (1 : MonoidAlgebra R G)) * MonoidAlgebra.single h a =
          MonoidAlgebra.single h (P.det g * a) := by
        rw [smul_mul_assoc, one_mul, MonoidAlgebra.smul_single, smul_eq_mul]
      rw [add_mul, sub_mul, map_add, map_sub, h1, h2, h3,
        P.traceLinearMap_single, P.traceLinearMap_single, P.traceLinearMap_single]
      linear_combination a * P.cayley_hamilton_trace g h

/-- Wrapper for the `k`-vector space `r / (𝔪_R · r)` equipped with the residue action of `k` via
a surjective ring homomorphism `res : R →+* k`. -/
private structure IdealCotangent {R k : Type} [CommRing R] [IsLocalRing R] [Field k]
    (res : R →+* k) (hres : Function.Surjective res) (r : Ideal R) where
  val : ↥r ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R ↥r))

private lemma idealCotangent_ext {R k : Type} [CommRing R] [IsLocalRing R] [Field k]
    {res : R →+* k} {hres : Function.Surjective res} {r : Ideal R}
    {x y : IdealCotangent res hres r} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance {R k : Type} [CommRing R] [IsLocalRing R] [Field k]
    {res : R →+* k} {hres : Function.Surjective res} {r : Ideal R} :
    AddCommGroup (IdealCotangent res hres r) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := idealCotangent_ext (add_assoc _ _ _)
  zero_add _ := idealCotangent_ext (zero_add _)
  add_zero _ := idealCotangent_ext (add_zero _)
  nsmul_zero _ := idealCotangent_ext (zero_smul ℕ _)
  nsmul_succ _ _ := idealCotangent_ext (succ_nsmul _ _)
  zsmul_zero' _ := idealCotangent_ext (zero_smul ℤ _)
  zsmul_succ' _ _ := idealCotangent_ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := idealCotangent_ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := idealCotangent_ext (neg_add_cancel _)
  add_comm _ _ := idealCotangent_ext (add_comm _ _)

private lemma maxIdeal_smul_quot_eq_zero {R : Type} [CommRing R] [IsLocalRing R] (r : Ideal R)
    {a : R} (ha : a ∈ IsLocalRing.maximalIdeal R)
    (v : ↥r ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R ↥r))) : a • v = 0 := by
  induction v using Submodule.Quotient.induction_on with
  | H x =>
    change Submodule.Quotient.mk (a • x) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul ha Submodule.mem_top

private lemma smul_quot_eq_of_res_eq {R k : Type} [CommRing R] [IsLocalRing R] [Field k]
    {res : R →+* k} (hres : Function.Surjective res) (r : Ideal R)
    {a b : R} (hab : res a = res b)
    (v : ↥r ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R ↥r))) :
    a • v = b • v := by
  have hker : RingHom.ker res = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective res hres)
  have hmem : a - b ∈ IsLocalRing.maximalIdeal R := by
    rw [← hker, RingHom.mem_ker, map_sub, hab, sub_self]
  have h0 : (a - b) • v = 0 := maxIdeal_smul_quot_eq_zero r hmem v
  rw [sub_smul, sub_eq_zero] at h0
  exact h0

private noncomputable instance {R k : Type} [CommRing R] [IsLocalRing R] [Field k]
    {res : R →+* k} {hres : Function.Surjective res} {r : Ideal R} :
    Module k (IdealCotangent res hres r) where
  smul c x := ⟨(Classical.choose (hres c)) • x.val⟩
  one_smul x := idealCotangent_ext (by
    change (Classical.choose (hres 1)) • x.val = x.val
    have h1 : res (Classical.choose (hres 1)) = res 1 := by
      rw [Classical.choose_spec (hres 1), map_one]
    rw [smul_quot_eq_of_res_eq hres r h1 x.val, one_smul])
  mul_smul c d x := idealCotangent_ext (by
    change (Classical.choose (hres (c * d))) • x.val =
      (Classical.choose (hres c)) • ((Classical.choose (hres d)) • x.val)
    have h1 : res (Classical.choose (hres (c * d))) =
        res (Classical.choose (hres c) * Classical.choose (hres d)) := by
      rw [map_mul, Classical.choose_spec (hres (c * d)), Classical.choose_spec (hres c),
        Classical.choose_spec (hres d)]
    rw [smul_quot_eq_of_res_eq hres r h1 x.val, mul_smul])
  smul_zero c := idealCotangent_ext (smul_zero _)
  smul_add c x y := idealCotangent_ext (smul_add _ _ _)
  add_smul c d x := idealCotangent_ext (by
    change (Classical.choose (hres (c + d))) • x.val =
      (Classical.choose (hres c)) • x.val + (Classical.choose (hres d)) • x.val
    have h1 : res (Classical.choose (hres (c + d))) =
        res (Classical.choose (hres c) + Classical.choose (hres d)) := by
      rw [map_add, Classical.choose_spec (hres (c + d)), Classical.choose_spec (hres c),
        Classical.choose_spec (hres d)]
    rw [smul_quot_eq_of_res_eq hres r h1 x.val, add_smul])
  zero_smul x := idealCotangent_ext (by
    change (Classical.choose (hres 0)) • x.val = 0
    have h1 : res (Classical.choose (hres 0)) = res 0 := by
      rw [Classical.choose_spec (hres 0), map_zero]
    rw [smul_quot_eq_of_res_eq hres r h1 x.val, zero_smul])

private lemma idealCotangent_res_smul {R k : Type} [CommRing R] [IsLocalRing R] [Field k]
    {res : R →+* k} {hres : Function.Surjective res} {r : Ideal R} (a : R)
    (x : IdealCotangent res hres r) :
    res a • x = ⟨a • x.val⟩ := idealCotangent_ext (by
  exact smul_quot_eq_of_res_eq hres r (Classical.choose_spec (hres (res a))) x.val)

private lemma eq_zero_of_forall_dual_eq_zero {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {v : V} (h : ∀ φ : V →ₗ[k] k, φ v = 0) : v = 0 := by
  by_contra hv
  let b := Module.Basis.ofVectorSpace k V
  have hrepr : b.repr v ≠ 0 := fun hr ↦ hv (b.repr.injective (by simpa using hr))
  obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra hall
    apply hrepr
    ext i
    by_contra hi
    exact hall ⟨i, hi⟩
  exact hi (h (b.coord i))

private lemma exists_span_of_finrank_le_one {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    [Module.Finite k W] (hdim : Module.finrank k W ≤ 1) :
    ∃ w₀ : W, ∀ w : W, ∃ t : k, w = t • w₀ := by
  by_cases hzero : ∀ w : W, w = 0
  · exact ⟨0, fun w ↦ ⟨0, by rw [hzero w, zero_smul]⟩⟩
  · obtain ⟨w₀, hw₀⟩ : ∃ w₀ : W, w₀ ≠ 0 := by
      by_contra hall
      exact hzero fun w ↦ by by_contra hw; exact hall ⟨w, hw⟩
    refine ⟨w₀, fun w ↦ ?_⟩
    by_contra hnot
    have hlin : LinearIndependent k ![w₀, w] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c 0 • w₀ + c 1 • w = 0 := by simpa [Fin.sum_univ_two] using hc
      have hc1 : c 1 = 0 := by
        by_contra hc1
        apply hnot
        refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
        have h1 : c 1 • w = -(c 0 • w₀) := eq_neg_of_add_eq_zero_right hsum
        calc w = (c 1)⁻¹ • (c 1 • w) := by rw [inv_smul_smul₀ hc1]
          _ = (c 1)⁻¹ • (-(c 0 • w₀)) := by rw [h1]
          _ = (-(c 1)⁻¹ * c 0) • w₀ := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
      have hc0 : c 0 = 0 := by
        rw [hc1, zero_smul, add_zero] at hsum
        exact (smul_eq_zero.mp hsum).resolve_right hw₀
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
    have h2le : 2 ≤ Module.finrank k W := by
      have hle := LinearIndependent.fintype_card_le_finrank hlin
      simpa using hle
    omega

end TraceRadicalAndCotangent

/-! ### 3. Main Theorem: Principal Reducibility Ideal for Generic Principal Series -/

section GenericPrincipalTheorem

/-- **Principality of the reducibility ideal in the generic principal series case**:
for a prime `p > 3`, a finite field `k` of characteristic `p`, a complete Noetherian local ring
`R` with surjective residue map `res : R →+* k`, and a pseudorepresentation
`P : Pseudorep G_{ℚ_p} R` that is locally constant modulo every power of `𝔪_R` and reduces
modulo `𝔪_R` to `χ₁ + χ₂` with `χ₁ ≠ χ₂`, `χ₁ ≠ χ₂ * χ̄_cyc`, and `χ₂ ≠ χ₁ * χ̄_cyc`, there
exists a principal ideal `r = Ideal.span {c}` of `R` satisfying the universal reducibility ideal
property for `P`. -/
theorem exists_principal_reducibilityIdeal_genericPrincipal
    (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (k : Type) [Field k] [Finite k] [CharP k p]
    (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (res : R →+* k) (hresSurj : Function.Surjective res)
    (P : GaloisDeformation.Pseudorep (Field.absoluteGaloisGroup ℚ_[p]) R)
    (hP_mod_lc : ∀ n : ℕ,
      IsLocallyConstant (P.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ (n + 1)))).trace)
    (χ₁ χ₂ : Field.absoluteGaloisGroup ℚ_[p] →* kˣ)
    (hχ₁_lc : IsLocallyConstant χ₁) (hχ₂_lc : IsLocallyConstant χ₂)
    (hPres : P.map res = GaloisDeformation.Pseudorep.ofCharacters
      ((Units.coeHom k).comp χ₁) ((Units.coeHom k).comp χ₂))
    (hχ_ne : χ₁ ≠ χ₂)
    (hχ_ne_cyc₁ : χ₁ ≠ χ₂ *
      ((Units.map ((ZMod.castHom dvd_rfl k).toMonoidHom.comp PadicInt.toZMod.toMonoidHom)).comp
        (localCyclotomicCharacter p ℚ_[p])))
    (hχ_ne_cyc₂ : χ₂ ≠ χ₁ *
      ((Units.map ((ZMod.castHom dvd_rfl k).toMonoidHom.comp PadicInt.toZMod.toMonoidHom)).comp
        (localCyclotomicCharacter p ℚ_[p]))) :
    ∃ (r : Ideal R) (c : R), r = Ideal.span {c} ∧
      ∀ (F : Type) [Field F] (s : R →+* F),
        r ≤ RingHom.ker s ↔
          ∃ ψ₁ ψ₂ : Field.absoluteGaloisGroup ℚ_[p] →* (AlgebraicClosure F)ˣ,
            (P.map s).map (algebraMap F (AlgebraicClosure F)) =
              GaloisDeformation.Pseudorep.ofCharacters
                ((Units.coeHom (AlgebraicClosure F)).comp ψ₁)
                ((Units.coeHom (AlgebraicClosure F)).comp ψ₂) := by
  let G := Field.absoluteGaloisGroup ℚ_[p]
  let m : Ideal R := IsLocalRing.maximalIdeal R
  have hkerRes : RingHom.ker res = m :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective res hresSurj)
  have h2k : (2 : k) ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff k p 2).mp (by simpa using h))
    omega
  have h2unit : IsUnit (2 : R) := by
    by_contra hnot
    have hmem : (2 : R) ∈ m := by rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [← hkerRes, RingHom.mem_ker, map_ofNat] at hmem
    exact h2k hmem
  have hResTr : ∀ g : G, res (P.trace g) = (χ₁ g : k) + (χ₂ g : k) := fun g ↦
    congrArg (fun Q : GaloisDeformation.Pseudorep G k ↦ Q.trace g) hPres
  have hResDet : ∀ g : G, res (P.det g) = (χ₁ g : k) * (χ₂ g : k) := fun g ↦
    congrArg (fun Q : GaloisDeformation.Pseudorep G k ↦ Q.det g) hPres
  -- Step 1: Pick `g₀ ∈ G` with `χ₁ g₀ ≠ χ₂ g₀` and Hensel-lift its eigenvalues.
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, χ₁ g₀ ≠ χ₂ g₀ := by
    by_contra hall
    apply hχ_ne
    ext g
    by_contra hne
    exact hall ⟨g, Units.ext_iff.not.mpr hne⟩
  have hg₀_ne : (χ₁ g₀ : k) ≠ (χ₂ g₀ : k) := fun h ↦ hg₀ (Units.ext h)
  obtain ⟨a₀, ha₀⟩ := hresSurj (χ₁ g₀ : k)
  let f : R[X] := X ^ 2 - C (P.trace g₀) * X + C (P.det g₀)
  have hf_monic : f.Monic := by
    have hsub : (C (P.det g₀) - C (P.trace g₀) * X).degree ≤ 1 := by
      refine le_trans (Polynomial.degree_sub_le _ _) (max_le ?_ ?_)
      · exact le_trans Polynomial.degree_C_le (by decide)
      · exact le_trans (Polynomial.degree_mul_le (C (P.trace g₀)) X) (by
          have h1 : (C (P.trace g₀) : R[X]).degree ≤ 0 := Polynomial.degree_C_le
          have h2 : (X : R[X]).degree ≤ 1 := Polynomial.degree_X_le
          exact add_le_add h1 h2)
    have hdeg : (C (P.det g₀) - C (P.trace g₀) * X).degree < (X ^ 2 : R[X]).degree :=
      lt_of_le_of_lt hsub
        (by rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by decide))
    have hf_eq : f = X ^ 2 + (C (P.det g₀) - C (P.trace g₀) * X) := by simp only [f]; ring
    rw [hf_eq]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg
  have hf_eval : f.eval a₀ ∈ m := by
    rw [← hkerRes, RingHom.mem_ker]
    simp only [f, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, map_add, map_sub,
      map_pow, map_mul, ha₀, hResTr g₀, hResDet g₀]
    ring
  have hf_deriv : IsUnit (f.derivative.eval a₀) := by
    have hd : f.derivative.eval a₀ = 2 * a₀ - P.trace g₀ := by
      simp [f, derivative_add, derivative_sub, derivative_pow, derivative_mul, derivative_C,
        derivative_X]
    by_contra hnot
    have hmem : f.derivative.eval a₀ ∈ m := by
      rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [← hkerRes, RingHom.mem_ker, hd, map_sub, map_mul, map_ofNat, ha₀, hResTr g₀] at hmem
    exact hg₀_ne (sub_eq_zero.mp (by linear_combination hmem))
  have hHens : HenselianLocalRing R := TauCeti.IsAdicComplete.henselianLocalRing R
  obtain ⟨α, hα_root, hα_sub⟩ := hHens.is_henselian f hf_monic a₀ hf_eval hf_deriv
  have hresα : res α = (χ₁ g₀ : k) := by
    change α - a₀ ∈ m at hα_sub
    rw [← hkerRes, RingHom.mem_ker, map_sub, sub_eq_zero] at hα_sub
    exact hα_sub.trans ha₀
  let β : R := P.trace g₀ - α
  have hαβ_add : α + β = P.trace g₀ := by simp only [β]; ring
  have hαβ_mul : α * β = P.det g₀ := by
    have hr : α ^ 2 - P.trace g₀ * α + P.det g₀ = 0 := by
      simpa [f, Polynomial.IsRoot] using hα_root
    simp only [β]
    linear_combination -hr
  have hresβ : res β = (χ₂ g₀ : k) := by
    simp only [β, map_sub, hResTr g₀, hresα]
    ring
  have hδ_unit : IsUnit (α - β) := by
    by_contra hnot
    have hmem : α - β ∈ m := by rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [← hkerRes, RingHom.mem_ker, map_sub, hresα, hresβ, sub_eq_zero] at hmem
    exact hg₀_ne hmem
  let uδ : Rˣ := hδ_unit.unit
  have huδ : (uδ : R) = α - β := hδ_unit.unit_spec
  let invδ : R := ((uδ⁻¹ : Rˣ) : R)
  have hinvδ_mul : invδ * (α - β) = 1 := by
    rw [← huδ]
    exact uδ.inv_mul
  have hmul_invδ : (α - β) * invδ = 1 := by
    rw [← huδ]
    exact uδ.mul_inv
  -- Step 2: Build the Peirce idempotent `e` in the trace radical quotient `E`.
  let E : Type := (traceRadCon P).Quotient
  let T' : E →ₗ[R] R := traceRadForm P
  have hT' : GaloisDeformation.IsCayleyHamiltonTraceForm R T' :=
    isCayleyHamiltonTraceForm_traceRadForm P
  let ι : G →* E := (traceRadCon P).mk'.toMonoidHom.comp (MonoidAlgebra.of R G)
  have hT'ι : ∀ g : G, T' (ι g) = P.trace g := fun g ↦ P.traceLinearMap_of g
  have hCH0 : (ι g₀ - α • (1 : E)) * (ι g₀ - β • (1 : E)) = 0 := by
    have h1 : (ι g₀ - α • (1 : E)) * (ι g₀ - β • (1 : E)) =
        ι g₀ ^ 2 - (α + β) • ι g₀ + (α * β) • (1 : E) := by
      rw [sub_mul, mul_sub, mul_sub, sq, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, one_mul, mul_one, mul_one, smul_smul, add_smul]
      abel
    rw [h1, hαβ_add, hαβ_mul]
    exact cayley_hamilton_in_traceRadQuotient P g₀
  let e : E := invδ • (ι g₀ - β • (1 : E))
  have hιg₀_e : ι g₀ * e = α • e := by
    have h0 : (ι g₀ - α • (1 : E)) * e = 0 := by
      simp only [e, mul_smul_comm, hCH0, smul_zero]
    rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at h0
    exact h0
  have he_ιg₀ : e * ι g₀ = α • e := by
    have hcomm : (ι g₀ - β • (1 : E)) * (ι g₀ - α • (1 : E)) = 0 := by
      have h1 : (ι g₀ - β • (1 : E)) * (ι g₀ - α • (1 : E)) =
          ι g₀ ^ 2 - (α + β) • ι g₀ + (α * β) • (1 : E) := by
        rw [sub_mul, mul_sub, mul_sub, sq, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one, mul_one, smul_smul, mul_comm β α, add_smul]
        abel
      rw [h1, hαβ_add, hαβ_mul]
      exact cayley_hamilton_in_traceRadQuotient P g₀
    have h0 : e * (ι g₀ - α • (1 : E)) = 0 := by
      simp only [e, smul_mul_assoc, hcomm, smul_zero]
    rw [mul_sub, mul_smul_comm, mul_one, sub_eq_zero] at h0
    exact h0
  have he_idem : IsIdempotentElem e := by
    change e * e = e
    calc e * e = invδ • (e * (ι g₀ - β • (1 : E))) := by simp only [e, mul_smul_comm]
      _ = invδ • (α • e - β • e) := by rw [mul_sub, he_ιg₀, mul_smul_comm, mul_one]
      _ = (invδ * (α - β)) • e := by rw [← sub_smul, smul_smul]
      _ = e := by rw [hinvδ_mul, one_smul]
  have he_tr : T' e = 1 := by
    simp only [e, map_smul, map_sub, hT'ι g₀, hT'.map_one, smul_eq_mul]
    rw [← hαβ_add]
    calc invδ * (α + β - β * 2) = invδ * (α - β) := by ring
      _ = 1 := hinvδ_mul
  let a : G → R := fun g ↦ GaloisDeformation.cornerDiagLeft T' e (ι g)
  let d : G → R := fun g ↦ GaloisDeformation.cornerDiagRight T' e (ι g)
  let K : G → G → R := fun g h ↦ GaloisDeformation.cornerPairing T' e (ι g) (ι h)
  have ha_formula : ∀ g : G, a g = invδ * (P.trace (g₀ * g) - β * P.trace g) := fun g ↦ by
    change GaloisDeformation.cornerDiagLeft T' e (ι g) = _
    rw [GaloisDeformation.cornerDiagLeft_eq_trace_mul hT' he_idem]
    simp only [e, smul_mul_assoc, sub_mul, one_mul, map_smul, map_sub, smul_eq_mul,
      ← ι.map_mul, hT'ι]
  have had_add : ∀ g : G, a g + d g = P.trace g := fun g ↦ by
    simpa [a, d, hT'ι g] using
      GaloisDeformation.cornerDiagLeft_add_cornerDiagRight hT' he_idem (ι g)
  have ha_one : a 1 = 1 := by
    simpa [a, map_one, mul_one, GaloisDeformation.cornerDiagLeft_eq_trace_mul hT' he_idem] using
      he_tr
  have hd_one : d 1 = 1 := by
    have h1 := had_add 1
    rw [ha_one, P.trace_one] at h1
    linear_combination h1
  have ha_mul : ∀ g h : G, a (g * h) = a g * a h + K g h := fun g h ↦ by
    simpa [a, K, ι.map_mul] using
      GaloisDeformation.cornerDiagLeft_mul hT' he_idem he_tr (ι g) (ι h)
  have hd_mul : ∀ g h : G, d (g * h) = d g * d h + K h g := fun g h ↦ by
    simpa [d, K, ι.map_mul] using
      GaloisDeformation.cornerDiagRight_mul hT' he_idem he_tr (ι g) (ι h)
  have hK_eq : ∀ g h : G, K g h = a (g * h) - a g * a h := fun g h ↦ by
    linear_combination -(ha_mul g h)
  have hK_left : ∀ g₁ g₂ h : G,
      K (g₁ * g₂) h = a g₁ * K g₂ h + K g₁ h * d g₂ := fun g₁ g₂ h ↦ by
    simpa [a, d, K, ι.map_mul] using
      GaloisDeformation.cornerPairing_mul_left hT' he_idem he_tr (ι g₁) (ι g₂) (ι h)
  have hK_right : ∀ g h₁ h₂ : G,
      K g (h₁ * h₂) = K g h₁ * a h₂ + d h₁ * K g h₂ := fun g h₁ h₂ ↦ by
    simpa [a, d, K, ι.map_mul] using
      GaloisDeformation.cornerPairing_mul_right hT' he_idem he_tr (ι g) (ι h₁) (ι h₂)
  have hK_g₀_left : ∀ h : G, K g₀ h = 0 := fun h ↦ by
    change GaloisDeformation.cornerPairing T' e (ι g₀) (ι h) = 0
    rw [GaloisDeformation.cornerPairing_eq_trace_corners hT' he_idem (ι g₀) (ι h),
      he_ιg₀, smul_mul_assoc, he_idem.mul_one_sub_self, smul_zero, zero_mul, map_zero]
  have hK_g₀_right : ∀ g : G, K g g₀ = 0 := fun g ↦ by
    change GaloisDeformation.cornerPairing T' e (ι g) (ι g₀) = 0
    rw [GaloisDeformation.cornerPairing_eq_trace_corners hT' he_idem (ι g) (ι g₀),
      mul_assoc (1 - e), hιg₀_e, mul_smul_comm, he_idem.one_sub_mul_self, smul_zero, mul_zero,
      map_zero]
  have hres_a : ∀ g : G, res (a g) = (χ₁ g : k) := fun g ↦ by
    have hmul : res (α - β) * res (a g) = res (α - β) * (χ₁ g : k) := by
      rw [← map_mul, ha_formula g, ← mul_assoc, hmul_invδ, one_mul, map_sub, map_mul,
        hResTr (g₀ * g), hResTr g, hresβ, map_sub, hresα, hresβ]
      simp only [map_mul, Units.val_mul]
      ring
    have hne : res (α - β) ≠ 0 := by
      rw [map_sub, hresα, hresβ]
      exact sub_ne_zero.mpr hg₀_ne
    exact mul_left_cancel₀ hne hmul
  have hres_d : ∀ g : G, res (d g) = (χ₂ g : k) := fun g ↦ by
    have h1 := congrArg res (had_add g)
    rw [map_add, hres_a g, hResTr g] at h1
    linear_combination h1
  -- Step 3: Define the Peirce reducibility ideal `r` and prove `IsReducibilityIdeal P r`.
  let r : Ideal R := Ideal.span { x : R | ∃ g h : G, x = K g h }
  have hK_mem : ∀ g h : G, K g h ∈ r := fun g h ↦ Ideal.subset_span ⟨g, h, rfl⟩
  have hRed : ∀ (F : Type) [Field F] (s : R →+* F),
      r ≤ RingHom.ker s ↔
        ∃ ψ₁ ψ₂ : G →* (AlgebraicClosure F)ˣ,
          (P.map s).map (algebraMap F (AlgebraicClosure F)) =
            GaloisDeformation.Pseudorep.ofCharacters
              ((Units.coeHom (AlgebraicClosure F)).comp ψ₁)
              ((Units.coeHom (AlgebraicClosure F)).comp ψ₂) := by
    intro F _ s
    let Ω := AlgebraicClosure F
    let φ : R →+* Ω := (algebraMap F Ω).comp s
    have h2F : (2 : F) ≠ 0 := by
      have hu : IsUnit (s 2) := h2unit.map s
      rw [map_ofNat] at hu
      exact hu.ne_zero
    constructor
    · intro hle
      have hsK : ∀ g h : G, s (K g h) = 0 := fun g h ↦ hle (hK_mem g h)
      let ψ₁F : G →* F :=
        { toFun := fun g ↦ s (a g)
          map_one' := by rw [ha_one, map_one]
          map_mul' := fun g h ↦ by rw [ha_mul, map_add, map_mul, hsK g h, add_zero] }
      let ψ₂F : G →* F :=
        { toFun := fun g ↦ s (d g)
          map_one' := by rw [hd_one, map_one]
          map_mul' := fun g h ↦ by rw [hd_mul, map_add, map_mul, hsK h g, add_zero] }
      have hPF : P.map s = GaloisDeformation.Pseudorep.ofCharacters ψ₁F ψ₂F := by
        refine GaloisDeformation.Pseudorep.ext_of_two_mul_injective
          (fun x y hxy ↦ mul_left_cancel₀ h2F hxy) ?_
        ext g
        change s (P.trace g) = s (a g) + s (d g)
        rw [← map_add, had_add g]
      let u₁ : G →* Fˣ := MonoidHom.toHomUnits ψ₁F
      let u₂ : G →* Fˣ := MonoidHom.toHomUnits ψ₂F
      refine ⟨(Units.map (algebraMap F Ω).toMonoidHom).comp u₁,
        (Units.map (algebraMap F Ω).toMonoidHom).comp u₂, ?_⟩
      rw [hPF]
      ext g
      · change algebraMap F Ω (ψ₁F g + ψ₂F g) =
            algebraMap F Ω (ψ₁F g) + algebraMap F Ω (ψ₂F g)
        exact map_add _ _ _
      · change algebraMap F Ω (ψ₁F g * ψ₂F g) =
            algebraMap F Ω (ψ₁F g) * algebraMap F Ω (ψ₂F g)
        exact map_mul _ _ _
    · rintro ⟨ψ₁, ψ₂, hchar⟩
      dsimp only [r]
      rw [Ideal.span_le]
      rintro _ ⟨g, h, rfl⟩
      change s (K g h) = 0
      apply (algebraMap F Ω).injective
      rw [map_zero]
      change φ (K g h) = 0
      have hφTr : ∀ x : G, φ (P.trace x) = (ψ₁ x : Ω) + (ψ₂ x : Ω) := fun x ↦
        congrArg (fun Q : GaloisDeformation.Pseudorep G Ω ↦ Q.trace x) hchar
      have hφDet : ∀ x : G, φ (P.det x) = (ψ₁ x : Ω) * (ψ₂ x : Ω) := fun x ↦
        congrArg (fun Q : GaloisDeformation.Pseudorep G Ω ↦ Q.det x) hchar
      have hquad : ((ψ₁ g₀ : Ω) - φ α) * ((ψ₁ g₀ : Ω) - φ β) = 0 := by
        have h1 : (ψ₁ g₀ : Ω) + (ψ₂ g₀ : Ω) = φ α + φ β := by
          rw [← hφTr g₀, ← hαβ_add, map_add]
        have h2 : (ψ₁ g₀ : Ω) * (ψ₂ g₀ : Ω) = φ α * φ β := by
          rw [← hφDet g₀, ← hαβ_mul, map_mul]
        linear_combination (ψ₁ g₀ : Ω) * h1 - h2
      have hφδ : φ (α - β) ≠ 0 := (hδ_unit.map φ).ne_zero
      have hbranch : ∀ (η₁ η₂ : G →* Ωˣ),
          (∀ x, φ (P.trace x) = (η₁ x : Ω) + (η₂ x : Ω)) →
          (η₁ g₀ : Ω) = φ α → (η₂ g₀ : Ω) = φ β → φ (K g h) = 0 := by
        intro η₁ η₂ hηTr hη₁ hη₂
        have hφa : ∀ x : G, φ (a x) = (η₁ x : Ω) := fun x ↦ by
          have hmul : φ (α - β) * φ (a x) = φ (α - β) * (η₁ x : Ω) := by
            have h1 : (η₁ (g₀ * x) : Ω) = φ α * (η₁ x : Ω) := by
              rw [map_mul, Units.val_mul, hη₁]
            have h2 : (η₂ (g₀ * x) : Ω) = φ β * (η₂ x : Ω) := by
              rw [map_mul, Units.val_mul, hη₂]
            have hsub : φ (α - β) = φ α - φ β := map_sub φ α β
            rw [← map_mul, ha_formula x, ← mul_assoc, hmul_invδ, one_mul, map_sub, map_mul,
              hηTr (g₀ * x), hηTr x, h1, h2, hsub]
            ring
          exact mul_left_cancel₀ hφδ hmul
        rw [hK_eq g h, map_sub, map_mul, hφa (g * h), hφa g, hφa h, map_mul, Units.val_mul,
          sub_self]
      rcases mul_eq_zero.mp hquad with h1 | h2
      · have hα1 : (ψ₁ g₀ : Ω) = φ α := sub_eq_zero.mp h1
        have hβ2 : (ψ₂ g₀ : Ω) = φ β := by
          have hs := hφTr g₀
          rw [← hαβ_add, map_add, hα1] at hs
          linear_combination -hs
        exact hbranch ψ₁ ψ₂ hφTr hα1 hβ2
      · have hβ1 : (ψ₁ g₀ : Ω) = φ β := sub_eq_zero.mp h2
        have hα2 : (ψ₂ g₀ : Ω) = φ α := by
          have hs := hφTr g₀
          rw [← hαβ_add, map_add, hβ1] at hs
          linear_combination -hs
        exact hbranch ψ₂ ψ₁ (fun x ↦ (hφTr x).trans (add_comm _ _)) hα2 hβ1
  -- Step 4: Artin–Rees gives local constancy of `K` in `IdealCotangent res hresSurj r`.
  let V := IdealCotangent res hresSurj r
  let qR : ↥r → V := fun x ↦ ⟨Submodule.Quotient.mk x⟩
  let qK : G → G → V := fun g h ↦ qR ⟨K g h, hK_mem g h⟩
  obtain ⟨N, hAR⟩ := Ideal.exists_pow_inf_eq_pow_smul m (r : Submodule R R)
  have hAR1 : m ^ (N + 1) ⊓ r ≤ m * r := by
    have h1 := hAR (N + 1) (Nat.le_succ N)
    rw [smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel_left, pow_one, smul_eq_mul] at h1
    rw [h1]
    exact Ideal.mul_mono_right inf_le_right
  have hMemCotZero : ∀ {x : R} (hx : x ∈ r), x ∈ m * r → qR ⟨x, hx⟩ = 0 := by
    intro x hx hmr
    apply idealCotangent_ext
    change Submodule.Quotient.mk (⟨x, hx⟩ : ↥r) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    have hmapEq : (m • (⊤ : Submodule R ↥r)).map r.subtype = m * r := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, smul_eq_mul]
    rw [← hmapEq, Submodule.mem_map] at hmr
    rcases hmr with ⟨y, hy, hyx⟩
    have hyeq : y = ⟨x, hx⟩ := Subtype.ext hyx
    rwa [← hyeq]
  have hqK_of_mod_eq : ∀ {g₁ g₂ h₁ h₂ : G},
      Ideal.Quotient.mk (m ^ (N + 1)) (K g₁ h₁) =
        Ideal.Quotient.mk (m ^ (N + 1)) (K g₂ h₂) →
      qK g₁ h₁ = qK g₂ h₂ := by
    intro g₁ g₂ h₁ h₂ hmod
    have hdiff_pow : K g₁ h₁ - K g₂ h₂ ∈ m ^ (N + 1) := by
      rwa [Ideal.Quotient.eq] at hmod
    have hdiff_r : K g₁ h₁ - K g₂ h₂ ∈ r :=
      r.sub_mem (hK_mem g₁ h₁) (hK_mem g₂ h₂)
    have hzero : qR ⟨K g₁ h₁ - K g₂ h₂, hdiff_r⟩ = 0 :=
      hMemCotZero hdiff_r (hAR1 ⟨hdiff_pow, hdiff_r⟩)
    apply idealCotangent_ext
    have hdiff_eq : (⟨K g₁ h₁ - K g₂ h₂, hdiff_r⟩ : ↥r) =
        ⟨K g₁ h₁, hK_mem g₁ h₁⟩ - ⟨K g₂ h₂, hK_mem g₂ h₂⟩ := Subtype.ext rfl
    have hsub0 : (qK g₁ h₁).val - (qK g₂ h₂).val = 0 := by
      have hval := congrArg IdealCotangent.val hzero
      change Submodule.Quotient.mk (⟨K g₁ h₁ - K g₂ h₂, hdiff_r⟩ : ↥r) = 0 at hval
      rwa [hdiff_eq, Submodule.Quotient.mk_sub] at hval
    exact sub_eq_zero.mp hsub0
  let mkN : R →+* R ⧸ m ^ (N + 1) := Ideal.Quotient.mk (m ^ (N + 1))
  have ha_mod_lc : IsLocallyConstant (fun g : G ↦ mkN (a g)) := by
    have htr_lc : IsLocallyConstant (fun g : G ↦ mkN (P.trace g)) := hP_mod_lc N
    have htr_shift : IsLocallyConstant (fun g : G ↦ mkN (P.trace (g₀ * g))) :=
      htr_lc.comp_continuous (continuous_const.mul continuous_id)
    have hcomb : IsLocallyConstant (fun g : G ↦
        mkN invδ * (mkN (P.trace (g₀ * g)) - mkN β * mkN (P.trace g))) :=
      (IsLocallyConstant.const _).mul (htr_shift.sub ((IsLocallyConstant.const _).mul htr_lc))
    have heq : (fun g : G ↦ mkN (a g)) =
        (fun g : G ↦ mkN invδ * (mkN (P.trace (g₀ * g)) - mkN β * mkN (P.trace g))) :=
      funext fun g ↦ by rw [ha_formula g, map_mul, map_sub, map_mul]
    rw [heq]
    exact hcomb
  have hqK_lc_left : ∀ h : G, IsLocallyConstant (fun g : G ↦ qK g h) := fun h ↦ by
    have hK_mod : IsLocallyConstant (fun g : G ↦ mkN (K g h)) := by
      have hshift : IsLocallyConstant (fun g : G ↦ mkN (a (g * h))) :=
        ha_mod_lc.comp_continuous (continuous_id.mul continuous_const)
      have heq : (fun g : G ↦ mkN (K g h)) =
          (fun g : G ↦ mkN (a (g * h)) - mkN (a g) * mkN (a h)) :=
        funext fun g ↦ by rw [hK_eq g h, map_sub, map_mul]
      rw [heq]
      exact hshift.sub (ha_mod_lc.mul (IsLocallyConstant.const (mkN (a h))))
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [hK_mod.eventually_eq g] with g' hg'
    exact hqK_of_mod_eq hg'
  have hqK_lc_right : ∀ g : G, IsLocallyConstant (fun h : G ↦ qK g h) := fun g ↦ by
    have hK_mod : IsLocallyConstant (fun h : G ↦ mkN (K g h)) := by
      have hshift : IsLocallyConstant (fun h : G ↦ mkN (a (g * h))) :=
        ha_mod_lc.comp_continuous (continuous_const.mul continuous_id)
      have heq : (fun h : G ↦ mkN (K g h)) =
          (fun h : G ↦ mkN (a (g * h)) - mkN (a g) * mkN (a h)) :=
        funext fun h ↦ by rw [hK_eq g h, map_sub, map_mul]
      rw [heq]
      exact hshift.sub ((IsLocallyConstant.const (mkN (a g))).mul ha_mod_lc)
    rw [IsLocallyConstant.iff_eventually_eq]
    intro h
    filter_upwards [hK_mod.eventually_eq h] with h' hh'
    exact hqK_of_mod_eq hh'
  -- Step 5: Normalized pairing `B(g, h) ∈ V` satisfies cocycle laws and has rank ≤ 1.
  let B : G → G → V := fun g h ↦ (((χ₂ g : k)⁻¹ * (χ₁ h : k)⁻¹) : k) • qK g h
  have hqR_smul : ∀ (t : R) {x : R} (hx : x ∈ r),
      qR ⟨t * x, r.mul_mem_left t hx⟩ = res t • qR ⟨x, hx⟩ := fun t x hx ↦ by
    rw [idealCotangent_res_smul]
    rfl
  have hB_left : ∀ g₁ g₂ h : G,
      B (g₁ * g₂) h = (((χ₁ * χ₂⁻¹) g₁ : k) • B g₂ h) + B g₁ h := by
    intro g₁ g₂ h
    have hqmul : qK (g₁ * g₂) h =
        (χ₁ g₁ : k) • qK g₂ h + (χ₂ g₂ : k) • qK g₁ h := by
      have h1 : (⟨K (g₁ * g₂) h, hK_mem (g₁ * g₂) h⟩ : ↥r) =
          ⟨a g₁ * K g₂ h, r.mul_mem_left _ (hK_mem g₂ h)⟩ +
            ⟨d g₂ * K g₁ h, r.mul_mem_left _ (hK_mem g₁ h)⟩ := by
        ext; change K (g₁ * g₂) h = a g₁ * K g₂ h + d g₂ * K g₁ h
        rw [hK_left g₁ g₂ h, mul_comm (K g₁ h) (d g₂)]
      have h2 : qK (g₁ * g₂) h =
          qR ⟨a g₁ * K g₂ h, r.mul_mem_left _ (hK_mem g₂ h)⟩ +
            qR ⟨d g₂ * K g₁ h, r.mul_mem_left _ (hK_mem g₁ h)⟩ := by
        apply idealCotangent_ext
        change Submodule.Quotient.mk (⟨K (g₁ * g₂) h, hK_mem (g₁ * g₂) h⟩ : ↥r) = _
        rw [h1, Submodule.Quotient.mk_add]
        rfl
      rw [h2, hqR_smul, hqR_smul, hres_a g₁, hres_d g₂]
    simp only [B, hqmul, smul_add, smul_smul, map_mul, MonoidHom.mul_apply, MonoidHom.inv_apply,
      Units.val_mul, Units.val_inv_eq_inv_val]
    have hc1 : (χ₂ g₁ : k) ≠ 0 := (χ₂ g₁).ne_zero
    have hc2 : (χ₂ g₂ : k) ≠ 0 := (χ₂ g₂).ne_zero
    congr 1
    · congr 1; field_simp [hc1, hc2]
    · congr 1; field_simp [hc1, hc2]
  have hB_right : ∀ g h₁ h₂ : G,
      B g (h₁ * h₂) = (((χ₂ * χ₁⁻¹) h₁ : k) • B g h₂) + B g h₁ := by
    intro g h₁ h₂
    have hqmul : qK g (h₁ * h₂) =
        (χ₂ h₁ : k) • qK g h₂ + (χ₁ h₂ : k) • qK g h₁ := by
      have h1 : (⟨K g (h₁ * h₂), hK_mem g (h₁ * h₂)⟩ : ↥r) =
          ⟨d h₁ * K g h₂, r.mul_mem_left _ (hK_mem g h₂)⟩ +
            ⟨a h₂ * K g h₁, r.mul_mem_left _ (hK_mem g h₁)⟩ := by
        ext; change K g (h₁ * h₂) = d h₁ * K g h₂ + a h₂ * K g h₁
        rw [hK_right g h₁ h₂, add_comm, mul_comm (K g h₁) (a h₂)]
      have h2 : qK g (h₁ * h₂) =
          qR ⟨d h₁ * K g h₂, r.mul_mem_left _ (hK_mem g h₂)⟩ +
            qR ⟨a h₂ * K g h₁, r.mul_mem_left _ (hK_mem g h₁)⟩ := by
        apply idealCotangent_ext
        change Submodule.Quotient.mk (⟨K g (h₁ * h₂), hK_mem g (h₁ * h₂)⟩ : ↥r) = _
        rw [h1, Submodule.Quotient.mk_add]
        rfl
      rw [h2, hqR_smul, hqR_smul, hres_d h₁, hres_a h₂]
    simp only [B, hqmul, smul_add, smul_smul, map_mul, MonoidHom.mul_apply, MonoidHom.inv_apply,
      Units.val_mul, Units.val_inv_eq_inv_val]
    have hc1 : (χ₁ h₁ : k) ≠ 0 := (χ₁ h₁).ne_zero
    have hc2 : (χ₁ h₂ : k) ≠ 0 := (χ₁ h₂).ne_zero
    congr 1
    · congr 1; field_simp [hc1, hc2]
    · congr 1; field_simp [hc1, hc2]
  have hB_g₀_left : ∀ h : G, B g₀ h = 0 := fun h ↦ by
    have h0 : qK g₀ h = 0 := by
      apply idealCotangent_ext
      change Submodule.Quotient.mk (⟨K g₀ h, hK_mem g₀ h⟩ : ↥r) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have hz : (⟨K g₀ h, hK_mem g₀ h⟩ : ↥r) = 0 := Subtype.ext (hK_g₀_left h)
      rw [hz]; exact Submodule.zero_mem _
    simp [B, h0]
  have hB_g₀_right : ∀ g : G, B g g₀ = 0 := fun g ↦ by
    have h0 : qK g g₀ = 0 := by
      apply idealCotangent_ext
      change Submodule.Quotient.mk (⟨K g g₀, hK_mem g g₀⟩ : ↥r) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have hz : (⟨K g g₀, hK_mem g g₀⟩ : ↥r) = 0 := Subtype.ext (hK_g₀_right g)
      rw [hz]; exact Submodule.zero_mem _
    simp [B, h0]
  have hB_lc_left : ∀ h : G, IsLocallyConstant (fun g : G ↦ B g h) := fun h ↦ by
    have hsc : IsLocallyConstant (fun g : G ↦ ((χ₂ g : k)⁻¹ * (χ₁ h : k)⁻¹ : k)) :=
      hχ₂_lc.comp (fun u : kˣ ↦ (u : k)⁻¹ * (χ₁ h : k)⁻¹)
    exact hsc.comp₂ (hqK_lc_left h) (· • ·)
  have hB_lc_right : ∀ g : G, IsLocallyConstant (fun h : G ↦ B g h) := fun g ↦ by
    have hsc : IsLocallyConstant (fun h : G ↦ ((χ₂ g : k)⁻¹ * (χ₁ h : k)⁻¹ : k)) :=
      hχ₁_lc.comp (fun u : kˣ ↦ (χ₂ g : k)⁻¹ * (u : k)⁻¹)
    exact hsc.comp₂ (hqK_lc_right g) (· • ·)
  -- Apply `finrank_z1Norm_le_one` to `ψ₁ = χ₁ * χ₂⁻¹` and `ψ₂ = χ₂ * χ₁⁻¹`.
  let ψ₁ : G →* kˣ := χ₁ * χ₂⁻¹
  let ψ₂ : G →* kˣ := χ₂ * χ₁⁻¹
  have hψ₁_lc : IsLocallyConstant ψ₁ := hχ₁_lc.mul hχ₂_lc.inv
  have hψ₂_lc : IsLocallyConstant ψ₂ := hχ₂_lc.mul hχ₁_lc.inv
  have hψ₁_g₀ : ψ₁ g₀ ≠ 1 := fun h ↦ hg₀ (by
    have h1 : χ₁ g₀ * (χ₂ g₀)⁻¹ = 1 := h
    exact mul_inv_eq_one.mp h1)
  have hψ₂_g₀ : ψ₂ g₀ ≠ 1 := fun h ↦ hg₀ (by
    have h1 : χ₂ g₀ * (χ₁ g₀)⁻¹ = 1 := h
    exact (mul_inv_eq_one.mp h1).symm)
  have hψ₁_ne_cyc : ψ₁ ≠
      (Units.map ((ZMod.castHom dvd_rfl k).toMonoidHom.comp PadicInt.toZMod.toMonoidHom)).comp
        (localCyclotomicCharacter p ℚ_[p]) := fun h ↦ hχ_ne_cyc₁ (by
    ext g
    have hg := congrArg (fun f : G →* kˣ ↦ f g) h
    change χ₁ g * (χ₂ g)⁻¹ = _ at hg
    have h1 : χ₁ g = χ₂ g *
        ((Units.map ((ZMod.castHom dvd_rfl k).toMonoidHom.comp PadicInt.toZMod.toMonoidHom)).comp
          (localCyclotomicCharacter p ℚ_[p]) g) := by
      calc χ₁ g = χ₂ g * (χ₁ g * (χ₂ g)⁻¹) := by
            rw [mul_comm (χ₁ g), ← mul_assoc, mul_inv_cancel, one_mul]
        _ = _ := by rw [hg]
    exact congrArg Units.val h1)
  have hψ₂_ne_cyc : ψ₂ ≠
      (Units.map ((ZMod.castHom dvd_rfl k).toMonoidHom.comp PadicInt.toZMod.toMonoidHom)).comp
        (localCyclotomicCharacter p ℚ_[p]) := fun h ↦ hχ_ne_cyc₂ (by
    ext g
    have hg := congrArg (fun f : G →* kˣ ↦ f g) h
    change χ₂ g * (χ₁ g)⁻¹ = _ at hg
    have h1 : χ₂ g = χ₁ g *
        ((Units.map ((ZMod.castHom dvd_rfl k).toMonoidHom.comp PadicInt.toZMod.toMonoidHom)).comp
          (localCyclotomicCharacter p ℚ_[p]) g) := by
      calc χ₂ g = χ₁ g * (χ₂ g * (χ₁ g)⁻¹) := by
            rw [mul_comm (χ₂ g), ← mul_assoc, mul_inv_cancel, one_mul]
        _ = _ := by rw [hg]
    exact congrArg Units.val h1)
  obtain ⟨hfin₁, hdim₁⟩ :=
    finrank_z1Norm_le_one p k ψ₁ hψ₁_lc hψ₁_ne_cyc g₀ hψ₁_g₀
  obtain ⟨hfin₂, hdim₂⟩ :=
    finrank_z1Norm_le_one p k ψ₂ hψ₂_lc hψ₂_ne_cyc g₀ hψ₂_g₀
  let _ : Module.Finite k (z1Norm p k ψ₁ g₀) := hfin₁
  let _ : Module.Finite k (z1Norm p k ψ₂ g₀) := hfin₂
  obtain ⟨c₁, hc₁⟩ := exists_span_of_finrank_le_one hdim₁
  obtain ⟨c₂, hc₂⟩ := exists_span_of_finrank_le_one hdim₂
  -- Collapse `B g h` into a single `k`-line `k • v₀` using dual functionals.
  have hRankOne : ∃ v₀ : V, ∀ g h : G, ∃ t : k, B g h = t • v₀ := by
    by_cases hc1_zero : ∀ g : G, c₁.1 g = 0
    · refine ⟨0, fun g h ↦ ⟨0, ?_⟩⟩
      rw [zero_smul]
      refine eq_zero_of_forall_dual_eq_zero (k := k) fun φ ↦ ?_
      let z : z1Norm p k ψ₁ g₀ :=
        ⟨fun x ↦ φ (B x h), (hB_lc_left h).comp φ,
          fun x y ↦ by dsimp only; rw [hB_left x y h, map_add, map_smul, smul_eq_mul],
          by dsimp only; rw [hB_g₀_left h, map_zero]⟩
      obtain ⟨t, ht⟩ := hc₁ z
      have hz := congrArg (fun w : z1Norm p k ψ₁ g₀ ↦ w.1 g) ht
      simpa [z, hc1_zero g] using hz
    · obtain ⟨g₁, hg₁⟩ : ∃ g₁ : G, c₁.1 g₁ ≠ 0 := by
        by_contra hall
        exact hc1_zero fun g ↦ by by_contra hg; exact hall ⟨g, hg⟩
      have hLeftRed : ∀ g h : G,
          B g h = (c₁.1 g * (c₁.1 g₁)⁻¹) • B g₁ h := by
        intro g h
        apply sub_eq_zero.mp
        refine eq_zero_of_forall_dual_eq_zero (k := k) fun φ ↦ ?_
        let z : z1Norm p k ψ₁ g₀ :=
          ⟨fun x ↦ φ (B x h), (hB_lc_left h).comp φ,
            fun x y ↦ by dsimp only; rw [hB_left x y h, map_add, map_smul, smul_eq_mul],
            by dsimp only; rw [hB_g₀_left h, map_zero]⟩
        obtain ⟨t, ht⟩ := hc₁ z
        have hg := congrArg (fun w : z1Norm p k ψ₁ g₀ ↦ w.1 g) ht
        have hg1 := congrArg (fun w : z1Norm p k ψ₁ g₀ ↦ w.1 g₁) ht
        change φ (B g h) = t * c₁.1 g at hg
        change φ (B g₁ h) = t * c₁.1 g₁ at hg1
        rw [map_sub, hg, map_smul, smul_eq_mul, hg1]
        have hcalc : c₁.1 g * (c₁.1 g₁)⁻¹ * (t * c₁.1 g₁) = t * c₁.1 g := by
          calc c₁.1 g * (c₁.1 g₁)⁻¹ * (t * c₁.1 g₁)
              = t * c₁.1 g * ((c₁.1 g₁)⁻¹ * c₁.1 g₁) := by ring
            _ = t * c₁.1 g := by rw [inv_mul_cancel₀ hg₁, mul_one]
        rw [hcalc, sub_self]
      by_cases hc2_zero : ∀ h : G, c₂.1 h = 0
      · refine ⟨0, fun g h ↦ ⟨0, ?_⟩⟩
        rw [zero_smul, hLeftRed g h]
        have hBg1 : B g₁ h = 0 := by
          refine eq_zero_of_forall_dual_eq_zero (k := k) fun φ ↦ ?_
          let z : z1Norm p k ψ₂ g₀ :=
            ⟨fun y ↦ φ (B g₁ y), (hB_lc_right g₁).comp φ,
              fun x y ↦ by dsimp only; rw [hB_right g₁ x y, map_add, map_smul, smul_eq_mul],
              by dsimp only; rw [hB_g₀_right g₁, map_zero]⟩
          obtain ⟨t, ht⟩ := hc₂ z
          have hz := congrArg (fun w : z1Norm p k ψ₂ g₀ ↦ w.1 h) ht
          simpa [z, hc2_zero h] using hz
        rw [hBg1, smul_zero]
      · obtain ⟨h₁, hh₁⟩ : ∃ h₁ : G, c₂.1 h₁ ≠ 0 := by
          by_contra hall
          exact hc2_zero fun h ↦ by by_contra hh; exact hall ⟨h, hh⟩
        have hRightRed : ∀ h : G,
            B g₁ h = (c₂.1 h * (c₂.1 h₁)⁻¹) • B g₁ h₁ := by
          intro h
          apply sub_eq_zero.mp
          refine eq_zero_of_forall_dual_eq_zero (k := k) fun φ ↦ ?_
          let z : z1Norm p k ψ₂ g₀ :=
            ⟨fun y ↦ φ (B g₁ y), (hB_lc_right g₁).comp φ,
              fun x y ↦ by dsimp only; rw [hB_right g₁ x y, map_add, map_smul, smul_eq_mul],
              by dsimp only; rw [hB_g₀_right g₁, map_zero]⟩
          obtain ⟨t, ht⟩ := hc₂ z
          have hh := congrArg (fun w : z1Norm p k ψ₂ g₀ ↦ w.1 h) ht
          have hh1 := congrArg (fun w : z1Norm p k ψ₂ g₀ ↦ w.1 h₁) ht
          change φ (B g₁ h) = t * c₂.1 h at hh
          change φ (B g₁ h₁) = t * c₂.1 h₁ at hh1
          rw [map_sub, hh, map_smul, smul_eq_mul, hh1]
          have hcalc : c₂.1 h * (c₂.1 h₁)⁻¹ * (t * c₂.1 h₁) = t * c₂.1 h := by
            calc c₂.1 h * (c₂.1 h₁)⁻¹ * (t * c₂.1 h₁)
                = t * c₂.1 h * ((c₂.1 h₁)⁻¹ * c₂.1 h₁) := by ring
              _ = t * c₂.1 h := by rw [inv_mul_cancel₀ hh₁, mul_one]
          rw [hcalc, sub_self]
        refine ⟨B g₁ h₁, fun g h ↦
          ⟨(c₁.1 g * (c₁.1 g₁)⁻¹) * (c₂.1 h * (c₂.1 h₁)⁻¹), ?_⟩⟩
        rw [hLeftRed g h, hRightRed h, smul_smul]
  -- Step 6: Lift the generator `v₀ ∈ r / 𝔪_R r` to `c ∈ r` and conclude by Nakayama.
  obtain ⟨v₀, hv₀⟩ := hRankOne
  obtain ⟨⟨c, hc⟩, hcv₀⟩ := Submodule.Quotient.mk_surjective _ v₀.val
  have hqK_span : ∀ g h : G, ∃ t : k, qK g h = t • qR ⟨c, hc⟩ := fun g h ↦ by
    obtain ⟨t, ht⟩ := hv₀ g h
    refine ⟨((χ₂ g : k) * (χ₁ h : k)) * t, ?_⟩
    have hv : qR ⟨c, hc⟩ = v₀ := idealCotangent_ext hcv₀
    rw [hv, mul_smul, ← ht]
    simp only [B, smul_smul]
    have h1 : ((χ₂ g : k) * (χ₁ h : k)) * ((χ₂ g : k)⁻¹ * (χ₁ h : k)⁻¹) = 1 := by
      have hc1 : (χ₂ g : k) ≠ 0 := (χ₂ g).ne_zero
      have hc2 : (χ₁ h : k) ≠ 0 := (χ₁ h).ne_zero
      field_simp [hc1, hc2]
    rw [h1, one_smul]
  have hle_sup : r ≤ Ideal.span {c} ⊔ m • r := by
    dsimp only [r]
    rw [Ideal.span_le]
    rintro _ ⟨g, h, rfl⟩
    obtain ⟨t, ht⟩ := hqK_span g h
    obtain ⟨s, hs⟩ := hresSurj t
    have hzero : qR ⟨K g h - s * c, r.sub_mem (hK_mem g h) (r.mul_mem_left s hc)⟩ = 0 := by
      apply idealCotangent_ext
      have h1 : (⟨K g h - s * c, r.sub_mem (hK_mem g h) (r.mul_mem_left s hc)⟩ : ↥r) =
          ⟨K g h, hK_mem g h⟩ - s • ⟨c, hc⟩ := Subtype.ext rfl
      change Submodule.Quotient.mk _ = 0
      rw [h1, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
      have h2 := congrArg IdealCotangent.val ht
      rw [← hs, idealCotangent_res_smul] at h2
      exact sub_eq_zero.mpr h2
    have hmem_sub : (⟨K g h - s * c, r.sub_mem (hK_mem g h) (r.mul_mem_left s hc)⟩ : ↥r) ∈
        m • (⊤ : Submodule R ↥r) :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrArg IdealCotangent.val hzero)
    have hmem_mr : K g h - s * c ∈ m • r := by
      have hmap := Submodule.mem_map_of_mem (f := r.subtype) hmem_sub
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype] at hmap
      exact hmap
    have hsc : s * c ∈ Ideal.span {c} :=
      Ideal.mul_mem_left _ s (Ideal.subset_span (Set.mem_singleton c))
    change K g h ∈ Ideal.span {c} ⊔ m • r
    rw [Submodule.mem_sup]
    exact ⟨s * c, hsc, K g h - s * c, hmem_mr, by ring⟩
  have hr_eq : r = Ideal.span {c} := by
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem r).mpr hc)
    have hjac : m ≤ Ring.jacobson R := by
      rw [← Ideal.jacobson_bot]
      exact IsLocalRing.maximalIdeal_le_jacobson ⊥
    exact Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian r) hjac hle_sup
  exact ⟨r, c, hr_eq, hRed⟩

end GenericPrincipalTheorem

end PadicLanglands
