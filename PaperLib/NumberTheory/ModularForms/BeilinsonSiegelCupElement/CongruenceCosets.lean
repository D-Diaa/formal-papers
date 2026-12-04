/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.CongruenceUpperZero
public import TauCeti.NumberTheory.HeckeRing.GLn.Diagonal.Basic

import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.UpperTriCosets

/-!
# Coprime Right-Coset Transversals and `scaleGL` Factorizations for `Γ(M, N)`

This module constructs explicit right-coset transversals for coprime level changes `l ∤ M * N`
(`GammaMN M (l * N)`, `GammaMN (l * M) N` in `GammaMN M N ⊓ GammaUpper0 l`, and
`GammaMN M N ⊓ GammaUpper0 l` in `GammaMN M N`) together with real `GL₂` factorizations under
`TauCeti.scaleGL`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.ModularForms.gammaMNRightCoprimeTransversal`: explicit
  `(l² - 1)`-element right-coset transversal for `Γ(M, l N)` in `Γ(M, N)`.
* `PaperLib.NumberTheory.ModularForms.gammaMNLeftStep1Transversal`: explicit
  `(l - 1)`-element right-coset transversal for `Γ(l M, N)` in `Γ(M, N) ∩ Γ⁰(l)`.
* `PaperLib.NumberTheory.ModularForms.gammaMNInfUpper0Transversal`: explicit
  `(l + 1)`-element right-coset transversal for `Γ(M, N) ∩ Γ⁰(l)` in `Γ(M, N)`.

## Main results

* `PaperLib.NumberTheory.ModularForms.gammaMNRightCoprimeTransversal_bijective`,
  `PaperLib.NumberTheory.ModularForms.gammaMNLeftStep1Transversal_bijective`,
  `PaperLib.NumberTheory.ModularForms.gammaMNInfUpper0Transversal_bijective`: right-coset
  bijections onto the corresponding projective quotient spaces `H.withCenter ⧸ Δ.withCenter`.
* `PaperLib.NumberTheory.ModularForms.gammaMNInfUpper0Transversal_none_scaleGL_factorization`,
  `PaperLib.NumberTheory.ModularForms.gammaMNInfUpper0Transversal_some_scaleGL_factorization`:
  real `GL₂` factorizations of `(scaleGL l)⁻¹ * σ` and `(scaleGL l)⁻¹ * T^(j M)`.

## References

* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I, Sec. 1--2.
* [G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*][shimura1971]
  (1971), Princeton Univ. Press, Ch. 3.
-/

open Matrix Matrix.SpecialLinearGroup TauCeti UpperHalfPlane
open _root_.CongruenceSubgroup hiding Gamma
open PaperLib.CongruenceSubgroup
open scoped MatrixGroups ModularForm Pointwise

public noncomputable section

namespace PaperLib.NumberTheory.ModularForms

section CoprimeTransversals

private lemma intCast_zmod_eq_iff_dvd_sub {m : ℕ} {a b : ℤ} :
    ((a : ℤ) : ZMod m) = ((b : ℤ) : ZMod m) ↔ (m : ℤ) ∣ a - b := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

private noncomputable def sl2zModRightLift (l : ℕ) (hl : l.Prime)
    (p : { p : ZMod l × ZMod l // p ≠ 0 }) : SL(2, ZMod l) :=
  ⟨!![if p.1.2 ≠ 0 then p.1.2⁻¹ else 0,
      if p.1.2 ≠ 0 then 0 else -p.1.1⁻¹;
      p.1.1, p.1.2], by
    have : Fact l.Prime := ⟨hl⟩
    rw [Matrix.det_fin_two_of]
    by_cases hy : p.1.2 = 0
    · have hx : p.1.1 ≠ 0 := fun h ↦ p.2 (Prod.ext h hy)
      simp [hy, inv_mul_cancel₀ hx]
    · simp [hy]⟩

/-- Explicit `(l^2 - 1)`-element right-coset transversal for `GammaMN M (l * N)` in `GammaMN M N`
when `l` is prime and `Nat.Coprime l (M * N)`. -/
def gammaMNRightCoprimeTransversal (M N l : ℕ) (hl : l.Prime) (hcop : Nat.Coprime l (M * N))
    (p : { p : ZMod l × ZMod l // p ≠ 0 }) : SL(2, ℤ) :=
  Classical.choose
    (Matrix.SpecialLinearGroup.map_intCast_zmod_prod_surjective hcop (sl2zModRightLift l hl p, 1))

private lemma gammaMNRightCoprimeTransversal_spec (M N l : ℕ) (hl : l.Prime)
    (hcop : Nat.Coprime l (M * N)) (p : { p : ZMod l × ZMod l // p ≠ 0 }) :
    (SpecialLinearGroup.map (Int.castRingHom (ZMod l))
        (gammaMNRightCoprimeTransversal M N l hl hcop p) = sl2zModRightLift l hl p) ∧
      (SpecialLinearGroup.map (Int.castRingHom (ZMod (M * N)))
        (gammaMNRightCoprimeTransversal M N l hl hcop p) = 1) :=
  Prod.ext_iff.mp <| Classical.choose_spec
    (Matrix.SpecialLinearGroup.map_intCast_zmod_prod_surjective hcop (sl2zModRightLift l hl p, 1))

theorem gammaMNRightCoprimeTransversal_mem_Gamma (M N l : ℕ) (hl : l.Prime)
    (hcop : Nat.Coprime l (M * N)) (p : { p : ZMod l × ZMod l // p ≠ 0 }) :
    gammaMNRightCoprimeTransversal M N l hl hcop p ∈ _root_.CongruenceSubgroup.Gamma (M * N) := by
  rw [Gamma_mem']
  exact (gammaMNRightCoprimeTransversal_spec M N l hl hcop p).2

theorem gammaMNRightCoprimeTransversal_mem (M N l : ℕ) (hl : l.Prime)
    (hcop : Nat.Coprime l (M * N)) (p : { p : ZMod l × ZMod l // p ≠ 0 }) :
    gammaMNRightCoprimeTransversal M N l hl hcop p ∈ GammaMN M N := by
  have hG := gammaMNRightCoprimeTransversal_mem_Gamma M N l hl hcop p
  exact mem_GammaMN_iff.mpr
    ⟨(Gamma_le_GammaUpper1 M) ((Gamma_le_Gamma_of_dvd (dvd_mul_right M N)) hG),
     (Gamma_le_Gamma1 N) ((Gamma_le_Gamma_of_dvd (dvd_mul_left N M)) hG)⟩

@[simp]
theorem gammaMNRightCoprimeTransversal_apply_one_zero_mod_l (M N l : ℕ) (hl : l.Prime)
    (hcop : Nat.Coprime l (M * N)) (p : { p : ZMod l × ZMod l // p ≠ 0 }) :
    ((gammaMNRightCoprimeTransversal M N l hl hcop p 1 0 : ℤ) : ZMod l) = p.1.1 := by
  have h := congrArg (fun X : SL(2, ZMod l) ↦ X 1 0)
    (gammaMNRightCoprimeTransversal_spec M N l hl hcop p).1
  simpa [sl2zModRightLift] using h

@[simp]
theorem gammaMNRightCoprimeTransversal_apply_one_one_mod_l (M N l : ℕ) (hl : l.Prime)
    (hcop : Nat.Coprime l (M * N)) (p : { p : ZMod l × ZMod l // p ≠ 0 }) :
    ((gammaMNRightCoprimeTransversal M N l hl hcop p 1 1 : ℤ) : ZMod l) = p.1.2 := by
  have h := congrArg (fun X : SL(2, ZMod l) ↦ X 1 1)
    (gammaMNRightCoprimeTransversal_spec M N l hl hcop p).1
  simpa [sl2zModRightLift] using h

theorem gammaMNRightCoprimeTransversal_inj (M N l : ℕ) (hl : l.Prime)
    (hcop : Nat.Coprime l (M * N)) {p₁ p₂ : { p : ZMod l × ZMod l // p ≠ 0 }}
    (h : gammaMNRightCoprimeTransversal M N l hl hcop p₁ *
        (gammaMNRightCoprimeTransversal M N l hl hcop p₂)⁻¹ ∈ GammaMN M (l * N)) :
    p₁ = p₂ := by
  have hG1 := GammaMN_le_Gamma1 M (l * N) h
  rw [mul_inv_mem_Gamma1_iff_dvd_sub] at hG1
  have h10 : ((gammaMNRightCoprimeTransversal M N l hl hcop p₁ 1 0 : ℤ) : ZMod l) =
      ((gammaMNRightCoprimeTransversal M N l hl hcop p₂ 1 0 : ℤ) : ZMod l) :=
    intCast_zmod_eq_iff_dvd_sub.mpr
      (dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_right l N)) hG1.1)
  have h11 : ((gammaMNRightCoprimeTransversal M N l hl hcop p₁ 1 1 : ℤ) : ZMod l) =
      ((gammaMNRightCoprimeTransversal M N l hl hcop p₂ 1 1 : ℤ) : ZMod l) :=
    intCast_zmod_eq_iff_dvd_sub.mpr
      (dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_right l N)) hG1.2)
  rw [gammaMNRightCoprimeTransversal_apply_one_zero_mod_l,
    gammaMNRightCoprimeTransversal_apply_one_zero_mod_l] at h10
  rw [gammaMNRightCoprimeTransversal_apply_one_one_mod_l,
    gammaMNRightCoprimeTransversal_apply_one_one_mod_l] at h11
  exact Subtype.ext (Prod.ext h10 h11)

theorem gammaMNRightCoprimeTransversal_cov (M N l : ℕ) (hl : l.Prime)
    (hcop : Nat.Coprime l (M * N)) {g : SL(2, ℤ)} (hg : g ∈ GammaMN M N) :
    ∃ p : { p : ZMod l × ZMod l // p ≠ 0 },
      g * (gammaMNRightCoprimeTransversal M N l hl hcop p)⁻¹ ∈ GammaMN M (l * N) := by
  have hdet : ((g 0 0 : ℤ) : ZMod l) * ((g 1 1 : ℤ) : ZMod l) -
      ((g 0 1 : ℤ) : ZMod l) * ((g 1 0 : ℤ) : ZMod l) = 1 := by
    have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using g.det_coe
    have hcast := congrArg (Int.cast : ℤ → ZMod l) hd
    simpa using hcast
  have hne : (((g 1 0 : ℤ) : ZMod l), ((g 1 1 : ℤ) : ZMod l)) ≠ 0 := by
    intro hzero
    have h10 : ((g 1 0 : ℤ) : ZMod l) = 0 := congrArg Prod.fst hzero
    have h11 : ((g 1 1 : ℤ) : ZMod l) = 0 := congrArg Prod.snd hzero
    rw [h10, h11, mul_zero, mul_zero, sub_self] at hdet
    have : (0 : ZMod l) ≠ 1 := by
      have : Fact l.Prime := ⟨hl⟩
      exact zero_ne_one
    exact this hdet
  let p : { p : ZMod l × ZMod l // p ≠ 0 } :=
    ⟨(((g 1 0 : ℤ) : ZMod l), ((g 1 1 : ℤ) : ZMod l)), hne⟩
  refine ⟨p, mem_GammaMN_iff.mpr ⟨?_, ?_⟩⟩
  · exact (GammaUpper1 M).mul_mem (mem_GammaMN_iff.mp hg).1
      ((GammaUpper1 M).inv_mem
        (mem_GammaMN_iff.mp (gammaMNRightCoprimeTransversal_mem M N l hl hcop p)).1)
  · rw [mul_inv_mem_Gamma1_iff_dvd_sub]
    have hgN := (mem_GammaMN_iff.mp hg).2
    have hpN := (mem_GammaMN_iff.mp (gammaMNRightCoprimeTransversal_mem M N l hl hcop p)).2
    have hN := mul_inv_mem_Gamma1_iff_dvd_sub.mp
      ((Gamma1 N).mul_mem hgN ((Gamma1 N).inv_mem hpN))
    have hl10 : (l : ℤ) ∣ g 1 0 - gammaMNRightCoprimeTransversal M N l hl hcop p 1 0 := by
      rw [← intCast_zmod_eq_iff_dvd_sub,
        gammaMNRightCoprimeTransversal_apply_one_zero_mod_l]
    have hl11 : (l : ℤ) ∣ g 1 1 - gammaMNRightCoprimeTransversal M N l hl hcop p 1 1 := by
      rw [← intCast_zmod_eq_iff_dvd_sub,
        gammaMNRightCoprimeTransversal_apply_one_one_mod_l]
    have hlNcop : IsCoprime (l : ℤ) (N : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop.coprime_dvd_right (dvd_mul_left N M))
    rw [Nat.cast_mul]
    exact ⟨hlNcop.mul_dvd hl10 hN.1, hlNcop.mul_dvd hl11 hN.2⟩

theorem gammaMNRightCoprimeTransversal_bijective (M N l : ℕ)
    (hl : l.Prime) (hcop : Nat.Coprime l (M * N)) (hneg : (-1 : SL(2, ℤ)) ∉ GammaMN M N) :
    have : NeZero l := ⟨hl.ne_zero⟩
    Function.Bijective fun p : { p : ZMod l × ZMod l // p ≠ 0 } ↦
      (QuotientGroup.mk
        ⟨(gammaMNRightCoprimeTransversal M N l hl hcop p)⁻¹,
          (Subgroup.le_withCenter (Γ := GammaMN M N))
            ((GammaMN M N).inv_mem (gammaMNRightCoprimeTransversal_mem M N l hl hcop p))⟩ :
        (GammaMN M N).withCenter ⧸
          (GammaMN M (l * N)).withCenter.subgroupOf (GammaMN M N).withCenter) := by
  have : NeZero l := ⟨hl.ne_zero⟩
  exact bijective_quotientWithCenter_of_rightCosets
    (GammaMN_le_GammaMN_of_dvd (dvd_refl M) (dvd_mul_left N l)) hneg
    (gammaMNRightCoprimeTransversal M N l hl hcop)
    (gammaMNRightCoprimeTransversal_mem M N l hl hcop)
    (fun _ _ h ↦ gammaMNRightCoprimeTransversal_inj M N l hl hcop h)
    (fun _ hg ↦ gammaMNRightCoprimeTransversal_cov M N l hl hcop hg)

/-- Explicit `(l - 1)`-element right-coset transversal for `GammaMN (l * M) N` in
`GammaMN M N ⊓ GammaUpper0 l` when `Nat.Coprime l (M * N)`. -/
def gammaMNLeftStep1Transversal (M N l : ℕ) (hcop : Nat.Coprime l (M * N))
    (u : (ZMod l)ˣ) : SL(2, ℤ) :=
  let A : SL(2, ZMod l) := ⟨!![(u : ZMod l), 0; 0, ((u⁻¹ : (ZMod l)ˣ) : ZMod l)], by
    rw [Matrix.det_fin_two_of, zero_mul, sub_zero, Units.mul_inv]⟩
  Classical.choose (Matrix.SpecialLinearGroup.map_intCast_zmod_prod_surjective hcop (A, 1))

private lemma gammaMNLeftStep1Transversal_spec (M N l : ℕ) (hcop : Nat.Coprime l (M * N))
    (u : (ZMod l)ˣ) :
    (SpecialLinearGroup.map (Int.castRingHom (ZMod l))
        (gammaMNLeftStep1Transversal M N l hcop u) =
      ⟨!![(u : ZMod l), 0; 0, ((u⁻¹ : (ZMod l)ˣ) : ZMod l)], by
        rw [Matrix.det_fin_two_of, zero_mul, sub_zero, Units.mul_inv]⟩) ∧
      (SpecialLinearGroup.map (Int.castRingHom (ZMod (M * N)))
        (gammaMNLeftStep1Transversal M N l hcop u) = 1) :=
  Prod.ext_iff.mp <| Classical.choose_spec
    (Matrix.SpecialLinearGroup.map_intCast_zmod_prod_surjective hcop _)

theorem gammaMNLeftStep1Transversal_mem_Gamma (M N l : ℕ) (hcop : Nat.Coprime l (M * N))
    (u : (ZMod l)ˣ) :
    gammaMNLeftStep1Transversal M N l hcop u ∈ _root_.CongruenceSubgroup.Gamma (M * N) := by
  rw [Gamma_mem']
  exact (gammaMNLeftStep1Transversal_spec M N l hcop u).2

theorem gammaMNLeftStep1Transversal_mem (M N l : ℕ) (hcop : Nat.Coprime l (M * N))
    (u : (ZMod l)ˣ) :
    gammaMNLeftStep1Transversal M N l hcop u ∈ GammaMN M N ⊓ GammaUpper0 l := by
  have hG := gammaMNLeftStep1Transversal_mem_Gamma M N l hcop u
  refine Subgroup.mem_inf.mpr ⟨mem_GammaMN_iff.mpr
    ⟨(Gamma_le_GammaUpper1 M) ((Gamma_le_Gamma_of_dvd (dvd_mul_right M N)) hG),
     (Gamma_le_Gamma1 N) ((Gamma_le_Gamma_of_dvd (dvd_mul_left N M)) hG)⟩, ?_⟩
  rw [mem_GammaUpper0_iff]
  have h01 := congrArg (fun X : SL(2, ZMod l) ↦ X 0 1)
    (gammaMNLeftStep1Transversal_spec M N l hcop u).1
  simpa using h01

@[simp]
theorem gammaMNLeftStep1Transversal_apply_zero_zero_mod_l (M N l : ℕ)
    (hcop : Nat.Coprime l (M * N)) (u : (ZMod l)ˣ) :
    ((gammaMNLeftStep1Transversal M N l hcop u 0 0 : ℤ) : ZMod l) = (u : ZMod l) := by
  have h00 := congrArg (fun X : SL(2, ZMod l) ↦ X 0 0)
    (gammaMNLeftStep1Transversal_spec M N l hcop u).1
  simpa using h00

theorem gammaMNLeftStep1Transversal_inj (M N l : ℕ) (hcop : Nat.Coprime l (M * N))
    {u₁ u₂ : (ZMod l)ˣ}
    (h : gammaMNLeftStep1Transversal M N l hcop u₁ *
        (gammaMNLeftStep1Transversal M N l hcop u₂)⁻¹ ∈ GammaMN (l * M) N) :
    u₁ = u₂ := by
  have hU1 := GammaMN_le_GammaUpper1 (l * M) N h
  rw [mul_inv_mem_GammaUpper1_iff_dvd_sub] at hU1
  have h00 : ((gammaMNLeftStep1Transversal M N l hcop u₁ 0 0 : ℤ) : ZMod l) =
      ((gammaMNLeftStep1Transversal M N l hcop u₂ 0 0 : ℤ) : ZMod l) :=
    intCast_zmod_eq_iff_dvd_sub.mpr
      (dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_right l M)) hU1.1)
  rw [gammaMNLeftStep1Transversal_apply_zero_zero_mod_l,
    gammaMNLeftStep1Transversal_apply_zero_zero_mod_l] at h00
  exact Units.ext h00

theorem gammaMNLeftStep1Transversal_cov (M N l : ℕ) (hcop : Nat.Coprime l (M * N))
    {g : SL(2, ℤ)} (hg : g ∈ GammaMN M N ⊓ GammaUpper0 l) :
    ∃ u : (ZMod l)ˣ, g * (gammaMNLeftStep1Transversal M N l hcop u)⁻¹ ∈ GammaMN (l * M) N := by
  have hdet : ((g 0 0 : ℤ) : ZMod l) * ((g 1 1 : ℤ) : ZMod l) = 1 := by
    have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using g.det_coe
    have h01 : ((g 0 1 : ℤ) : ZMod l) = 0 := mem_GammaUpper0_iff.mp hg.2
    have hcast := congrArg (Int.cast : ℤ → ZMod l) hd
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_one] at hcast
    rw [h01, zero_mul, sub_zero] at hcast
    exact hcast
  let u : (ZMod l)ˣ := Units.mkOfMulEqOne ((g 0 0 : ℤ) : ZMod l) ((g 1 1 : ℤ) : ZMod l) hdet
  refine ⟨u, mem_GammaMN_iff.mpr ⟨?_, ?_⟩⟩
  · rw [mul_inv_mem_GammaUpper1_iff_dvd_sub]
    have hgM := (mem_GammaMN_iff.mp hg.1).1
    have huM := (mem_GammaMN_iff.mp (gammaMNLeftStep1Transversal_mem M N l hcop u).1).1
    have hM := mul_inv_mem_GammaUpper1_iff_dvd_sub.mp
      ((GammaUpper1 M).mul_mem hgM ((GammaUpper1 M).inv_mem huM))
    have hl00 : (l : ℤ) ∣ g 0 0 - gammaMNLeftStep1Transversal M N l hcop u 0 0 := by
      rw [← intCast_zmod_eq_iff_dvd_sub,
        gammaMNLeftStep1Transversal_apply_zero_zero_mod_l]
      rfl
    have hl01 : (l : ℤ) ∣ g 0 1 - gammaMNLeftStep1Transversal M N l hcop u 0 1 := by
      rw [← intCast_zmod_eq_iff_dvd_sub]
      rw [mem_GammaUpper0_iff.mp hg.2,
        mem_GammaUpper0_iff.mp (gammaMNLeftStep1Transversal_mem M N l hcop u).2]
    have hlMcop : IsCoprime (l : ℤ) (M : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop.coprime_dvd_right (dvd_mul_right M N))
    rw [Nat.cast_mul]
    exact ⟨hlMcop.mul_dvd hl00 hM.1, hlMcop.mul_dvd hl01 hM.2⟩
  · exact (Gamma1 N).mul_mem (mem_GammaMN_iff.mp hg.1).2
      ((Gamma1 N).inv_mem (mem_GammaMN_iff.mp (gammaMNLeftStep1Transversal_mem M N l hcop u).1).2)

theorem gammaMNLeftStep1Transversal_bijective (M N l : ℕ)
    (hcop : Nat.Coprime l (M * N)) (hneg : (-1 : SL(2, ℤ)) ∉ GammaMN M N) :
    Function.Bijective fun u : (ZMod l)ˣ ↦
      (QuotientGroup.mk
        ⟨(gammaMNLeftStep1Transversal M N l hcop u)⁻¹,
          (Subgroup.le_withCenter (Γ := GammaMN M N ⊓ GammaUpper0 l))
            ((GammaMN M N ⊓ GammaUpper0 l).inv_mem
              (gammaMNLeftStep1Transversal_mem M N l hcop u))⟩ :
        (GammaMN M N ⊓ GammaUpper0 l).withCenter ⧸
          (GammaMN (l * M) N).withCenter.subgroupOf
            (GammaMN M N ⊓ GammaUpper0 l).withCenter) :=
  have hΔH : GammaMN (l * M) N ≤ GammaMN M N ⊓ GammaUpper0 l :=
    le_inf (GammaMN_le_GammaMN_of_dvd (dvd_mul_left M l) (dvd_refl N))
      ((GammaMN_le_GammaUpper1 (l * M) N).trans
        ((GammaUpper1_le_GammaUpper1_of_dvd (dvd_mul_right l M)).trans
          (GammaUpper1_le_GammaUpper0 l)))
  bijective_quotientWithCenter_of_rightCosets
    hΔH (fun h ↦ hneg h.1)
    (gammaMNLeftStep1Transversal M N l hcop)
    (gammaMNLeftStep1Transversal_mem M N l hcop)
    (fun _ _ h ↦ gammaMNLeftStep1Transversal_inj M N l hcop h)
    (fun _ hg ↦ gammaMNLeftStep1Transversal_cov M N l hcop hg)

/-- Explicit `(l + 1)`-element right-coset transversal for `GammaMN M N ⊓ GammaUpper0 l` in
`GammaMN M N` when `Nat.Coprime l (M * N)`, consisting of `T^(j * M)` for `j : Fin l` and a lift
`σ_l` of `(S, 1) ∈ SL(2, ℤ/lℤ) × SL(2, ℤ/(M*N)ℤ)`. -/
def gammaMNInfUpper0Transversal (M N l : ℕ) (hcop : Nat.Coprime l (M * N)) :
    Option (Fin l) → SL(2, ℤ)
  | some j => ModularGroup.T ^ ((j.1 : ℤ) * M)
  | none => Classical.choose (Matrix.SpecialLinearGroup.map_intCast_zmod_prod_surjective hcop
      (ModularGroup.S.map (Int.castRingHom (ZMod l)), 1))

@[simp]
theorem gammaMNInfUpper0Transversal_some (M N l : ℕ) (hcop : Nat.Coprime l (M * N))
    (j : Fin l) :
    gammaMNInfUpper0Transversal M N l hcop (some j) = ModularGroup.T ^ ((j.1 : ℤ) * M) := by
  rw [gammaMNInfUpper0Transversal]

private lemma gammaMNInfUpper0Transversal_none_spec (M N l : ℕ) (hcop : Nat.Coprime l (M * N)) :
    (SpecialLinearGroup.map (Int.castRingHom (ZMod l))
        (gammaMNInfUpper0Transversal M N l hcop none) =
      ModularGroup.S.map (Int.castRingHom (ZMod l))) ∧
      (SpecialLinearGroup.map (Int.castRingHom (ZMod (M * N)))
        (gammaMNInfUpper0Transversal M N l hcop none) = 1) :=
  Prod.ext_iff.mp <| Classical.choose_spec
    (Matrix.SpecialLinearGroup.map_intCast_zmod_prod_surjective hcop
      (ModularGroup.S.map (Int.castRingHom (ZMod l)), 1))

theorem gammaMNInfUpper0Transversal_mem (M N l : ℕ) (hcop : Nat.Coprime l (M * N))
    (i : Option (Fin l)) :
    gammaMNInfUpper0Transversal M N l hcop i ∈ GammaMN M N := by
  cases i with
  | some j =>
    rw [mem_GammaMN_iff, mem_GammaUpper1_iff_dvd_upperRow, mem_Gamma1_iff_dvd_lowerRow]
    simp [gammaMNInfUpper0Transversal, ModularGroup.coe_T_zpow]
  | none =>
    have hG : gammaMNInfUpper0Transversal M N l hcop none ∈
        _root_.CongruenceSubgroup.Gamma (M * N) := by
      rw [Gamma_mem']
      exact (gammaMNInfUpper0Transversal_none_spec M N l hcop).2
    exact mem_GammaMN_iff.mpr
      ⟨(Gamma_le_GammaUpper1 M) ((Gamma_le_Gamma_of_dvd (dvd_mul_right M N)) hG),
       (Gamma_le_Gamma1 N) ((Gamma_le_Gamma_of_dvd (dvd_mul_left N M)) hG)⟩

private lemma mul_inv_entry_zero_one (A B : SL(2, ℤ)) :
    (A * B⁻¹) 0 1 = A 0 1 * B 0 0 - A 0 0 * B 0 1 := by
  rw [show (A * B⁻¹) 0 1 = ((A * B⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 from rfl,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  change A 0 0 * B⁻¹ 0 1 + A 0 1 * B⁻¹ 1 1 = _
  rw [Matrix.SpecialLinearGroup.inv_apply_zero_one, Matrix.SpecialLinearGroup.inv_apply_one_one]
  ring

theorem gammaMNInfUpper0Transversal_inj (M N l : ℕ) (hl : l.Prime)
    (hcop : Nat.Coprime l (M * N)) {i₁ i₂ : Option (Fin l)}
    (h : gammaMNInfUpper0Transversal M N l hcop i₁ *
        (gammaMNInfUpper0Transversal M N l hcop i₂)⁻¹ ∈ GammaMN M N ⊓ GammaUpper0 l) :
    i₁ = i₂ := by
  have hU0 := mem_GammaUpper0_iff.mp h.2
  have h01 : ((gammaMNInfUpper0Transversal M N l hcop i₁ 0 1 : ℤ) : ZMod l) *
      ((gammaMNInfUpper0Transversal M N l hcop i₂ 0 0 : ℤ) : ZMod l) =
      ((gammaMNInfUpper0Transversal M N l hcop i₁ 0 0 : ℤ) : ZMod l) *
      ((gammaMNInfUpper0Transversal M N l hcop i₂ 0 1 : ℤ) : ZMod l) := by
    have hz : (((gammaMNInfUpper0Transversal M N l hcop i₁ *
        (gammaMNInfUpper0Transversal M N l hcop i₂)⁻¹) 0 1 : ℤ) : ZMod l) = 0 := hU0
    rw [mul_inv_entry_zero_one] at hz
    push_cast at hz
    exact sub_eq_zero.mp hz
  have hs00 : ((gammaMNInfUpper0Transversal M N l hcop none 0 0 : ℤ) : ZMod l) = 0 := by
    have h0 := congrArg (fun X : SL(2, ZMod l) ↦ X 0 0)
      (gammaMNInfUpper0Transversal_none_spec M N l hcop).1
    simpa using h0
  have hs01 : ((gammaMNInfUpper0Transversal M N l hcop none 0 1 : ℤ) : ZMod l) = -1 := by
    have h1 := congrArg (fun X : SL(2, ZMod l) ↦ X 0 1)
      (gammaMNInfUpper0Transversal_none_spec M N l hcop).1
    simpa using h1
  have hMunit : IsUnit (M : ZMod l) :=
    (ZMod.isUnit_iff_coprime M l).mpr (hcop.symm.coprime_dvd_left (dvd_mul_right M N))
  have : Fact l.Prime := ⟨hl⟩
  cases i₁ with
  | some j₁ =>
    cases i₂ with
    | some j₂ =>
      simp only [gammaMNInfUpper0Transversal, ModularGroup.coe_T_zpow, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, mul_one, one_mul,
        Int.cast_mul, Int.cast_natCast] at h01
      have hj : (j₁.1 : ZMod l) = (j₂.1 : ZMod l) := hMunit.mul_right_cancel h01
      rw [ZMod.natCast_eq_natCast_iff] at hj
      congr 1
      exact Fin.ext (hj.eq_of_lt_of_lt j₁.2 j₂.2)
    | none =>
      rw [hs00, hs01, mul_zero] at h01
      have h00' : ((gammaMNInfUpper0Transversal M N l hcop (some j₁) 0 0 : ℤ) : ZMod l) = 1 := by
        simp [gammaMNInfUpper0Transversal, ModularGroup.coe_T_zpow]
      rw [h00', one_mul] at h01
      exact absurd h01.symm (neg_ne_zero.mpr one_ne_zero)
  | none =>
    cases i₂ with
    | some j₂ =>
      rw [hs00, hs01, zero_mul] at h01
      have h00' : ((gammaMNInfUpper0Transversal M N l hcop (some j₂) 0 0 : ℤ) : ZMod l) = 1 := by
        simp [gammaMNInfUpper0Transversal, ModularGroup.coe_T_zpow]
      rw [h00', mul_one] at h01
      exact absurd h01 (neg_ne_zero.mpr one_ne_zero)
    | none => rfl

theorem gammaMNInfUpper0Transversal_cov (M N l : ℕ) (hl : l.Prime)
    (hcop : Nat.Coprime l (M * N)) {g : SL(2, ℤ)} (hg : g ∈ GammaMN M N) :
    ∃ i : Option (Fin l),
      g * (gammaMNInfUpper0Transversal M N l hcop i)⁻¹ ∈ GammaMN M N ⊓ GammaUpper0 l := by
  have : Fact l.Prime := ⟨hl⟩
  have hmem (i : Option (Fin l)) :
      g * (gammaMNInfUpper0Transversal M N l hcop i)⁻¹ ∈ GammaMN M N :=
    (GammaMN M N).mul_mem hg
      ((GammaMN M N).inv_mem (gammaMNInfUpper0Transversal_mem M N l hcop i))
  have hs00 : ((gammaMNInfUpper0Transversal M N l hcop none 0 0 : ℤ) : ZMod l) = 0 := by
    have h0 := congrArg (fun X : SL(2, ZMod l) ↦ X 0 0)
      (gammaMNInfUpper0Transversal_none_spec M N l hcop).1
    simpa using h0
  by_cases hg00 : ((g 0 0 : ℤ) : ZMod l) = 0
  · refine ⟨none, Subgroup.mem_inf.mpr ⟨hmem none, ?_⟩⟩
    rw [mem_GammaUpper0_iff, mul_inv_entry_zero_one]
    push_cast
    rw [hg00, hs00, mul_zero, zero_mul, sub_self]
  · have hMunit : IsUnit (M : ZMod l) :=
      (ZMod.isUnit_iff_coprime M l).mpr (hcop.symm.coprime_dvd_left (dvd_mul_right M N))
    let z : ZMod l := ((g 0 1 : ℤ) : ZMod l) * ((g 0 0 : ℤ) : ZMod l)⁻¹ * (M : ZMod l)⁻¹
    let j : Fin l := ⟨z.val, z.val_lt⟩
    refine ⟨some j, Subgroup.mem_inf.mpr ⟨hmem (some j), ?_⟩⟩
    rw [mem_GammaUpper0_iff, mul_inv_entry_zero_one]
    push_cast
    simp only [gammaMNInfUpper0Transversal, ModularGroup.coe_T_zpow, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, mul_one, Int.cast_mul,
      Int.cast_natCast]
    have hjz : (j.1 : ZMod l) = z := ZMod.natCast_zmod_val z
    rw [hjz]
    simp only [z]
    have hM0 : (M : ZMod l) ≠ 0 := hMunit.ne_zero
    field_simp
    ring

theorem gammaMNInfUpper0Transversal_bijective (M N l : ℕ)
    (hl : l.Prime) (hcop : Nat.Coprime l (M * N)) (hneg : (-1 : SL(2, ℤ)) ∉ GammaMN M N) :
    Function.Bijective fun i : Option (Fin l) ↦
      (QuotientGroup.mk
        ⟨(gammaMNInfUpper0Transversal M N l hcop i)⁻¹,
          (Subgroup.le_withCenter (Γ := GammaMN M N))
            ((GammaMN M N).inv_mem (gammaMNInfUpper0Transversal_mem M N l hcop i))⟩ :
        (GammaMN M N).withCenter ⧸
          (GammaMN M N ⊓ GammaUpper0 l).withCenter.subgroupOf (GammaMN M N).withCenter) :=
  bijective_quotientWithCenter_of_rightCosets
    inf_le_left hneg
    (gammaMNInfUpper0Transversal M N l hcop)
    (gammaMNInfUpper0Transversal_mem M N l hcop)
    (fun _ _ h ↦ gammaMNInfUpper0Transversal_inj M N l hl hcop h)
    (fun _ hg ↦ gammaMNInfUpper0Transversal_cov M N l hl hcop hg)

private lemma coe_scalar_inv_nat (l : ℕ) [NeZero l] :
    ((Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.mk0 (l : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne l)))⁻¹ : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![(l : ℝ)⁻¹, 0; 0, (l : ℝ)⁻¹] := by
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma mat2_mul (a b c d e f g h : ℝ) :
    (!![a, b; c, d] * !![e, f; g, h] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem gammaMNInfUpper0Transversal_none_scaleGL_factorization (M N l : ℕ) [NeZero l]
    (hcop : Nat.Coprime l (M * N)) :
    let σ := gammaMNInfUpper0Transversal M N l hcop none
    ∃ M₁ : SL(2, ℤ), M₁ ∈ Gamma0 (M * N) ∧
      ((M₁ 1 1 : ℤ) : ZMod (M * N)) = (l : ZMod (M * N)) ∧
      (TauCeti.scaleGL l)⁻¹ * mapGL ℝ σ =
        Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.mk0 (l : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne l)))⁻¹ *
          mapGL ℝ M₁ * TauCeti.scaleGL l := by
  intro σ
  have hspec := gammaMNInfUpper0Transversal_none_spec M N l hcop
  have hs00 := congrArg (fun X : SL(2, ZMod l) ↦ X 0 0) hspec.1
  have hs11 := congrArg (fun X : SL(2, ZMod l) ↦ X 1 1) hspec.1
  have ha : (l : ℤ) ∣ σ 0 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using hs00
  have hd : (l : ℤ) ∣ σ 1 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using hs11
  obtain ⟨a, ha_eq⟩ := ha
  obtain ⟨d, hd_eq⟩ := hd
  have hdet : a * ((l : ℤ) ^ 2 * d) - σ 0 1 * σ 1 0 = 1 := by
    have hσdet : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using σ.det_coe
    linear_combination hσdet + (-(σ 1 1) * ha_eq) + (-(l * a) * hd_eq)
  let M₁ : SL(2, ℤ) := ⟨!![a, σ 0 1; σ 1 0, (l : ℤ) ^ 2 * d], by
    simpa [Matrix.det_fin_two] using hdet⟩
  refine ⟨M₁, ?_, ?_, ?_⟩
  · rw [mem_Gamma0_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h10 := congrArg (fun X : SL(2, ZMod (M * N)) ↦ X 1 0) hspec.2
    simpa [M₁] using h10
  · have h11 := congrArg (fun X : SL(2, ZMod (M * N)) ↦ X 1 1) hspec.2
    have hld : (((l : ℤ) * d : ℤ) : ZMod (M * N)) = 1 := by
      rw [← hd_eq]
      simpa using h11
    change (((l : ℤ) ^ 2 * d : ℤ) : ZMod (M * N)) = (l : ZMod (M * N))
    calc (((l : ℤ) ^ 2 * d : ℤ) : ZMod (M * N))
        = (l : ZMod (M * N)) * (((l : ℤ) * d : ℤ) : ZMod (M * N)) := by push_cast; ring
      _ = (l : ZMod (M * N)) * 1 := by rw [hld]
      _ = (l : ZMod (M * N)) := mul_one _
  · have hlne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
    have hM1 : ((mapGL ℝ M₁ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![(a : ℝ), (σ 0 1 : ℝ); (σ 1 0 : ℝ), ((l : ℝ) ^ 2 * (d : ℝ))] := by
      rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M₁]
    have hσM : ((mapGL ℝ σ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![(l : ℝ) * (a : ℝ), (σ 0 1 : ℝ); (σ 1 0 : ℝ), (l : ℝ) * (d : ℝ)] := by
      rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha_eq, hd_eq]
    ext i j
    rw [Units.val_mul, Units.val_mul, Units.val_mul,
      TauCeti.coe_inv_scaleGL, coe_scalar_inv_nat, hM1, hσM, TauCeti.coe_scaleGL,
      mat2_mul, mat2_mul, mat2_mul]
    fin_cases i <;> fin_cases j
    · change (l : ℝ)⁻¹ * ((l : ℝ) * (a : ℝ)) + 0 * (σ 1 0 : ℝ) =
        ((l : ℝ)⁻¹ * (a : ℝ) + 0 * (σ 1 0 : ℝ)) * (l : ℝ) +
        ((l : ℝ)⁻¹ * (σ 0 1 : ℝ) + 0 * ((l : ℝ) ^ 2 * (d : ℝ))) * 0
      ring
    · change (l : ℝ)⁻¹ * (σ 0 1 : ℝ) + 0 * ((l : ℝ) * (d : ℝ)) =
        ((l : ℝ)⁻¹ * (a : ℝ) + 0 * (σ 1 0 : ℝ)) * 0 +
        ((l : ℝ)⁻¹ * (σ 0 1 : ℝ) + 0 * ((l : ℝ) ^ 2 * (d : ℝ))) * 1
      ring
    · change 0 * ((l : ℝ) * (a : ℝ)) + 1 * (σ 1 0 : ℝ) =
        (0 * (a : ℝ) + (l : ℝ)⁻¹ * (σ 1 0 : ℝ)) * (l : ℝ) +
        (0 * (σ 0 1 : ℝ) + (l : ℝ)⁻¹ * ((l : ℝ) ^ 2 * (d : ℝ))) * 0
      linear_combination -(σ 1 0 : ℝ) * inv_mul_cancel₀ hlne
    · change 0 * (σ 0 1 : ℝ) + 1 * ((l : ℝ) * (d : ℝ)) =
        (0 * (a : ℝ) + (l : ℝ)⁻¹ * (σ 1 0 : ℝ)) * 0 +
        (0 * (σ 0 1 : ℝ) + (l : ℝ)⁻¹ * ((l : ℝ) ^ 2 * (d : ℝ))) * 1
      rw [sq]
      linear_combination -(l : ℝ) * (d : ℝ) * inv_mul_cancel₀ hlne

theorem gammaMNInfUpper0Transversal_some_scaleGL_factorization (M N l : ℕ) [NeZero l]
    (hcop : Nat.Coprime l (M * N)) (j : Fin l) :
    (TauCeti.scaleGL l)⁻¹ *
        mapGL ℝ (gammaMNInfUpper0Transversal M N l hcop (some j)) =
      Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.mk0 (l : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne l)))⁻¹ *
        Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
          (HeckeRing.GLn.natDiagGL 2 ![1, l] *
            mapGL ℚ (ModularGroup.T ^ ((j.1 : ℤ) * M))) := by
  have hT : (ModularGroup.T ^ ((j.1 : ℤ) * M) : SL(2, ℤ)) = !![1, (j.1 : ℤ) * M; 0, 1] :=
    ModularGroup.coe_T_zpow _
  have hTe (x y : Fin 2) :
      (ModularGroup.T ^ ((j.1 : ℤ) * M) : SL(2, ℤ)) x y =
        (!![1, (j.1 : ℤ) * M; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) x y :=
    congrFun (congrFun hT x) y
  have hTmat : ((mapGL ℝ (ModularGroup.T ^ ((j.1 : ℤ) * M)) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![1, ((j.1 : ℤ) * M : ℝ); 0, 1] := by
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]
    ext a b
    rw [Matrix.map_apply, hTe a b]
    fin_cases a <;> fin_cases b <;> simp
  have hLHS : ((mapGL ℝ (gammaMNInfUpper0Transversal M N l hcop (some j)) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![1, ((j.1 : ℤ) * M : ℝ); 0, 1] := hTmat
  have hNat : ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
      (HeckeRing.GLn.natDiagGL 2 ![1, l] * mapGL ℚ (ModularGroup.T ^ ((j.1 : ℤ) * M))) :
      GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, ((j.1 : ℤ) * M : ℝ); 0, (l : ℝ)] := by
    rw [Matrix.GeneralLinearGroup.map_mul, Matrix.SpecialLinearGroup.map_mapGL, Units.val_mul]
    have hD : ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
        (HeckeRing.GLn.natDiagGL 2 ![1, l]) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![1, 0; 0, (l : ℝ)] :=
      HeckeRing.GL2.coe_map_natDiagGL_one
    rw [hD, hTmat]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ext i j'
  rw [Units.val_mul, Units.val_mul, TauCeti.coe_inv_scaleGL, coe_scalar_inv_nat, hLHS, hNat]
  fin_cases i <;> fin_cases j' <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

end CoprimeTransversals

end PaperLib.NumberTheory.ModularForms

end
