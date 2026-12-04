/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.SmoothedSiegelFunction
public import TauCeti.NumberTheory.ModularForms.WithCenter

import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.CongruenceUpperZero
import Mathlib.Data.Nat.ModEq

/-!
# Explicit Divisibility Right-Coset Transversals for `Γ(M, N)`

This module constructs explicit `l²`-element right-coset transversals for `GammaMN M (l * N)` and
`GammaMN (l * M) N` inside `GammaMN M N` under divisibility `l ∣ N` (`l ∣ M`) and establishes
the resulting quotient bijections on `H.withCenter ⧸ Δ.withCenter.subgroupOf H.withCenter`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.ModularForms.gammaMNRightDvdTransversal`: explicit `l²`-element
  right-coset transversal for `Γ(M, l N)` in `Γ(M, N)` when `l ∣ N` and `gcd(M, l N) ∣ N`.
* `PaperLib.NumberTheory.ModularForms.gammaMNLeftDvdTransversal`: explicit `l²`-element
  right-coset transversal for `Γ(l M, N)` in `Γ(M, N)` when `l ∣ M` and `gcd(l M, N) ∣ M`.

## Main results

* `PaperLib.NumberTheory.ModularForms.gammaMNRightDvdTransversal_bijective`: right-coset
  bijection from `Fin l × Fin l` onto
  `(GammaMN M N).withCenter ⧸ (GammaMN M (l * N)).withCenter.subgroupOf ...`.
* `PaperLib.NumberTheory.ModularForms.gammaMNLeftDvdTransversal_bijective`: right-coset
  bijection from `Fin l × Fin l` onto
  `(GammaMN M N).withCenter ⧸ (GammaMN (l * M) N).withCenter.subgroupOf ...`.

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

namespace PaperLib.NumberTheory.ModularForms

section DivisibilityTransversals

private lemma intCast_zmod_eq_iff_dvd_sub {m : ℕ} {a b : ℤ} :
    ((a : ℤ) : ZMod m) = ((b : ℤ) : ZMod m) ↔ (m : ℤ) ∣ a - b := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma fin_eq_of_dvd_sub {l : ℕ} (a b : Fin l) (h : (l : ℤ) ∣ (a.1 : ℤ) - (b.1 : ℤ)) :
    a = b := by
  apply Fin.ext
  have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
  rwa [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr a.2),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr b.2),
    Int.natCast_inj] at this

private def emodFin (l : ℕ) [NeZero l] (q : ℤ) : Fin l :=
  have hlpos : (0 : ℤ) < l := Int.natCast_pos.mpr (NeZero.pos l)
  ⟨(q % l).toNat, by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg (Int.emod_nonneg _ hlpos.ne')]
    exact Int.emod_lt_of_pos _ hlpos⟩

private lemma dvd_sub_emodFin {l : ℕ} [NeZero l] (q : ℤ) : (l : ℤ) ∣ q - (emodFin l q).1 := by
  have hlpos : (0 : ℤ) < l := Int.natCast_pos.mpr (NeZero.pos l)
  have hk : ((emodFin l q).1 : ℤ) = q % l := Int.toNat_of_nonneg (Int.emod_nonneg _ hlpos.ne')
  refine ⟨q / l, ?_⟩
  have hdiv := Int.mul_ediv_add_emod q l
  linarith

private lemma dvd_sub_of_dvd_of_map_eq {L D : ℕ} (hDL : D ∣ L) {γ : SL(2, ℤ)} {i j : Fin 2}
    {m : ℤ} (hmap : ((SpecialLinearGroup.map (Int.castRingHom (ZMod L)) γ :
      Matrix (Fin 2) (Fin 2) (ZMod L)) i j) = (m : ZMod L)) :
    (D : ℤ) ∣ γ i j - m := by
  have hL : ((γ i j - m : ℤ) : ZMod L) = 0 := by
    push_cast
    rw [sub_eq_zero]
    simpa using hmap
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hL
  exact dvd_trans (Int.ofNat_dvd.mpr hDL) hL

private noncomputable def rightDvdLift (M N l : ℕ) (hgcd : Nat.gcd M (l * N) ∣ N)
    (k₁ : Fin l) : { v : ℕ // v ≡ k₁.1 * N [MOD l * N] ∧ v ≡ 0 [MOD M] } :=
  Nat.chineseRemainder' (n := l * N) (m := M) (a := k₁.1 * N) (b := 0) <|
    Nat.modEq_zero_iff_dvd.mpr <|
      dvd_trans (by rw [Nat.gcd_comm]; exact hgcd) (dvd_mul_left N k₁.1)

private lemma rightDvdLift_sq_dvd (M N l : ℕ) (hlN : l ∣ N) (hgcd : Nat.gcd M (l * N) ∣ N)
    (k₁ : Fin l) : Nat.lcm M (l * N) ∣ (rightDvdLift M N l hgcd k₁).1 ^ 2 := by
  set v := (rightDvdLift M N l hgcd k₁).1
  have hvM : M ∣ v := Nat.modEq_zero_iff_dvd.mp (rightDvdLift M N l hgcd k₁).2.2
  have hNv : N ∣ v := by
    have h2 : v ≡ 0 [MOD N] := ((rightDvdLift M N l hgcd k₁).2.1.of_dvd
      (dvd_mul_left N l)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left N k₁.1))
    exact Nat.modEq_zero_iff_dvd.mp h2
  have hlNv2 : l * N ∣ v ^ 2 := by
    have hNN : l * N ∣ N * N := Nat.mul_dvd_mul_right hlN N
    have hv2 : N * N ∣ v * v := Nat.mul_dvd_mul hNv hNv
    simpa [sq] using dvd_trans hNN hv2
  exact Nat.lcm_dvd (dvd_trans hvM (dvd_pow_self v two_ne_zero)) hlNv2

public noncomputable section

/-- Explicit `l^2`-element right-coset transversal for `GammaMN M (l * N)` in `GammaMN M N`
when `l ∣ N` and `Nat.gcd M (l * N) ∣ N`. -/
def gammaMNRightDvdTransversal (M N l : ℕ) (hlN : l ∣ N) (hgcd : Nat.gcd M (l * N) ∣ N)
    (p : Fin l × Fin l) : SL(2, ℤ) :=
  let L := Nat.lcm M (l * N)
  let v : ℕ := (rightDvdLift M N l hgcd p.2).1
  have hv2 : ((v : ZMod L) ^ 2) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact rightDvdLift_sq_dvd M N l hlN hgcd p.2
  let A : SL(2, ZMod L) :=
    ⟨!![(1 - v : ZMod L), 0; ((p.1.1 * N : ℕ) : ZMod L), (1 + v : ZMod L)], by
      rw [Matrix.det_fin_two_of]
      calc ((1 - v : ZMod L) * (1 + v : ZMod L) - 0 * ((p.1.1 * N : ℕ) : ZMod L))
          = 1 - (v : ZMod L) ^ 2 := by ring
        _ = 1 := by rw [hv2, sub_zero]⟩
  Classical.choose (Matrix.SpecialLinearGroup.map_intCast_zmod_surjective A)

private lemma gammaMNRightDvdTransversal_map_spec (M N l : ℕ) (hlN : l ∣ N)
    (hgcd : Nat.gcd M (l * N) ∣ N) (p : Fin l × Fin l) :
    let L := Nat.lcm M (l * N)
    let v : ℕ := (rightDvdLift M N l hgcd p.2).1
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod L))
        (gammaMNRightDvdTransversal M N l hlN hgcd p) =
      ⟨!![(1 - v : ZMod L), 0; ((p.1.1 * N : ℕ) : ZMod L), (1 + v : ZMod L)], by
        have hv2 : ((v : ZMod L) ^ 2) = 0 := by
          rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
          exact rightDvdLift_sq_dvd M N l hlN hgcd p.2
        rw [Matrix.det_fin_two_of]
        calc ((1 - v : ZMod L) * (1 + v : ZMod L) - 0 * ((p.1.1 * N : ℕ) : ZMod L))
            = 1 - (v : ZMod L) ^ 2 := by ring
          _ = 1 := by rw [hv2, sub_zero]⟩ :=
  Classical.choose_spec (Matrix.SpecialLinearGroup.map_intCast_zmod_surjective _)

theorem gammaMNRightDvdTransversal_mem (M N l : ℕ) (hlN : l ∣ N)
    (hgcd : Nat.gcd M (l * N) ∣ N) (p : Fin l × Fin l) :
    gammaMNRightDvdTransversal M N l hlN hgcd p ∈ GammaMN M N := by
  set γ := gammaMNRightDvdTransversal M N l hlN hgcd p
  set v := (rightDvdLift M N l hgcd p.2).1
  have hspec := gammaMNRightDvdTransversal_map_spec M N l hlN hgcd p
  have hM00 : (M : ℤ) ∣ γ 0 0 - (1 - v : ℤ) := by
    refine dvd_sub_of_dvd_of_map_eq (Nat.dvd_lcm_left M (l * N)) ?_
    have h := congrArg (fun X : SL(2, ZMod (Nat.lcm M (l * N))) ↦ X 0 0) hspec
    simpa [γ, v] using h
  have hM01 : (M : ℤ) ∣ γ 0 1 - 0 := by
    refine dvd_sub_of_dvd_of_map_eq (Nat.dvd_lcm_left M (l * N)) ?_
    have h := congrArg (fun X : SL(2, ZMod (Nat.lcm M (l * N))) ↦ X 0 1) hspec
    simpa [γ, v] using h
  have hN10 : ((l * N : ℕ) : ℤ) ∣ γ 1 0 - (p.1.1 * N : ℤ) := by
    refine dvd_sub_of_dvd_of_map_eq (Nat.dvd_lcm_right M (l * N)) ?_
    have h := congrArg (fun X : SL(2, ZMod (Nat.lcm M (l * N))) ↦ X 1 0) hspec
    simpa [γ, v] using h
  have hN11 : ((l * N : ℕ) : ℤ) ∣ γ 1 1 - (1 + v : ℤ) := by
    refine dvd_sub_of_dvd_of_map_eq (Nat.dvd_lcm_right M (l * N)) ?_
    have h := congrArg (fun X : SL(2, ZMod (Nat.lcm M (l * N))) ↦ X 1 1) hspec
    simpa [γ, v] using h
  have hvM : (M : ℤ) ∣ (v : ℤ) := Int.ofNat_dvd.mpr
    (Nat.modEq_zero_iff_dvd.mp (rightDvdLift M N l hgcd p.2).2.2)
  have h00' : (M : ℤ) ∣ γ 0 0 - 1 := by
    have : γ 0 0 - 1 = (γ 0 0 - (1 - v : ℤ)) - v := by ring
    exact this ▸ dvd_sub hM00 hvM
  have h10' : (N : ℤ) ∣ γ 1 0 := by
    have hd1 : (N : ℤ) ∣ γ 1 0 - (p.1.1 * N : ℤ) :=
      dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_left N l)) hN10
    have : γ 1 0 = (γ 1 0 - (p.1.1 * N : ℤ)) + p.1.1 * N := by ring
    exact this ▸ dvd_add hd1 (dvd_mul_left (N : ℤ) _)
  have h11' : (N : ℤ) ∣ γ 1 1 - 1 := by
    have hd1 : (N : ℤ) ∣ γ 1 1 - (1 + v : ℤ) :=
      dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_left N l)) hN11
    have hvN : (N : ℤ) ∣ (v : ℤ) := by
      have h2 : v ≡ 0 [MOD N] := ((rightDvdLift M N l hgcd p.2).2.1.of_dvd
        (dvd_mul_left N l)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left N p.2.1))
      exact Int.ofNat_dvd.mpr (Nat.modEq_zero_iff_dvd.mp h2)
    have : γ 1 1 - 1 = (γ 1 1 - (1 + v : ℤ)) + v := by ring
    exact this ▸ dvd_add hd1 hvN
  rw [mem_GammaMN_iff, mem_GammaUpper1_iff_dvd_upperRow, mem_Gamma1_iff_dvd_lowerRow]
  exact ⟨⟨h00', by simpa using hM01⟩, h10', h11'⟩

theorem gammaMNRightDvdTransversal_apply_one_zero_mod (M N l : ℕ) (hlN : l ∣ N)
    (hgcd : Nat.gcd M (l * N) ∣ N) (p : Fin l × Fin l) :
    ((l * N : ℕ) : ℤ) ∣
      gammaMNRightDvdTransversal M N l hlN hgcd p 1 0 - (p.1.1 : ℤ) * N := by
  refine dvd_sub_of_dvd_of_map_eq (Nat.dvd_lcm_right M (l * N)) ?_
  have h := congrArg (fun X : SL(2, ZMod (Nat.lcm M (l * N))) ↦ X 1 0)
    (gammaMNRightDvdTransversal_map_spec M N l hlN hgcd p)
  simpa using h

theorem gammaMNRightDvdTransversal_apply_one_one_mod (M N l : ℕ) (hlN : l ∣ N)
    (hgcd : Nat.gcd M (l * N) ∣ N) (p : Fin l × Fin l) :
    ((l * N : ℕ) : ℤ) ∣
      gammaMNRightDvdTransversal M N l hlN hgcd p 1 1 - (1 + (p.2.1 : ℤ) * N) := by
  set v := (rightDvdLift M N l hgcd p.2).1
  have h1 : ((l * N : ℕ) : ℤ) ∣
      gammaMNRightDvdTransversal M N l hlN hgcd p 1 1 - (1 + v : ℤ) := by
    refine dvd_sub_of_dvd_of_map_eq (Nat.dvd_lcm_right M (l * N)) ?_
    have h := congrArg (fun X : SL(2, ZMod (Nat.lcm M (l * N))) ↦ X 1 1)
      (gammaMNRightDvdTransversal_map_spec M N l hlN hgcd p)
    simpa [v] using h
  have h2 : ((l * N : ℕ) : ℤ) ∣ (v : ℤ) - (p.2.1 : ℤ) * N := by
    rw [← intCast_zmod_eq_iff_dvd_sub]
    have hmod := (rightDvdLift M N l hgcd p.2).2.1
    simpa [Nat.ModEq] using congrArg (Nat.cast : ℕ → ZMod (l * N)) hmod
  have hsub : gammaMNRightDvdTransversal M N l hlN hgcd p 1 1 - (1 + (p.2.1 : ℤ) * N) =
      (gammaMNRightDvdTransversal M N l hlN hgcd p 1 1 - (1 + v : ℤ)) +
        ((v : ℤ) - (p.2.1 : ℤ) * N) := by ring
  exact hsub ▸ dvd_add h1 h2

theorem gammaMNRightDvdTransversal_inj (M N l : ℕ) [NeZero N] (hlN : l ∣ N)
    (hgcd : Nat.gcd M (l * N) ∣ N) {p₁ p₂ : Fin l × Fin l}
    (h : gammaMNRightDvdTransversal M N l hlN hgcd p₁ *
        (gammaMNRightDvdTransversal M N l hlN hgcd p₂)⁻¹ ∈ GammaMN M (l * N)) :
    p₁ = p₂ := by
  have hG1 := GammaMN_le_Gamma1 M (l * N) h
  rw [mul_inv_mem_Gamma1_iff_dvd_sub] at hG1
  have hd0 : ((l * N : ℕ) : ℤ) ∣ ((p₁.1.1 : ℤ) - (p₂.1.1 : ℤ)) * N := by
    have h1 := gammaMNRightDvdTransversal_apply_one_zero_mod M N l hlN hgcd p₁
    have h2 := gammaMNRightDvdTransversal_apply_one_zero_mod M N l hlN hgcd p₂
    have heq : ((p₁.1.1 : ℤ) - (p₂.1.1 : ℤ)) * N =
        (gammaMNRightDvdTransversal M N l hlN hgcd p₁ 1 0 -
          gammaMNRightDvdTransversal M N l hlN hgcd p₂ 1 0) -
        (gammaMNRightDvdTransversal M N l hlN hgcd p₁ 1 0 - (p₁.1.1 : ℤ) * N) +
        (gammaMNRightDvdTransversal M N l hlN hgcd p₂ 1 0 - (p₂.1.1 : ℤ) * N) := by ring
    exact heq ▸ dvd_add (dvd_sub hG1.1 h1) h2
  have hd1 : ((l * N : ℕ) : ℤ) ∣ ((p₁.2.1 : ℤ) - (p₂.2.1 : ℤ)) * N := by
    have h1 := gammaMNRightDvdTransversal_apply_one_one_mod M N l hlN hgcd p₁
    have h2 := gammaMNRightDvdTransversal_apply_one_one_mod M N l hlN hgcd p₂
    have heq : ((p₁.2.1 : ℤ) - (p₂.2.1 : ℤ)) * N =
        (gammaMNRightDvdTransversal M N l hlN hgcd p₁ 1 1 -
          gammaMNRightDvdTransversal M N l hlN hgcd p₂ 1 1) -
        (gammaMNRightDvdTransversal M N l hlN hgcd p₁ 1 1 - (1 + (p₁.2.1 : ℤ) * N)) +
        (gammaMNRightDvdTransversal M N l hlN hgcd p₂ 1 1 - (1 + (p₂.2.1 : ℤ) * N)) := by ring
    exact heq ▸ dvd_add (dvd_sub hG1.2 h1) h2
  have hNne : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne N)
  rw [Nat.cast_mul] at hd0 hd1
  exact Prod.ext
    (fin_eq_of_dvd_sub _ _ ((mul_dvd_mul_iff_right hNne).mp hd0))
    (fin_eq_of_dvd_sub _ _ ((mul_dvd_mul_iff_right hNne).mp hd1))

theorem gammaMNRightDvdTransversal_cov (M N l : ℕ) [NeZero l] (hlN : l ∣ N)
    (hgcd : Nat.gcd M (l * N) ∣ N) {g : SL(2, ℤ)} (hg : g ∈ GammaMN M N) :
    ∃ p : Fin l × Fin l,
      g * (gammaMNRightDvdTransversal M N l hlN hgcd p)⁻¹ ∈ GammaMN M (l * N) := by
  have hgU := (mem_GammaMN_iff.mp hg).1
  have hgL := (mem_GammaMN_iff.mp hg).2
  rw [mem_Gamma1_iff_dvd_lowerRow] at hgL
  obtain ⟨q₀, hq₀⟩ := hgL.1
  obtain ⟨q₁, hq₁⟩ := hgL.2
  let k₀ := emodFin l q₀
  let k₁ := emodFin l q₁
  refine ⟨(k₀, k₁), mem_GammaMN_iff.mpr ⟨?_, ?_⟩⟩
  · exact (GammaUpper1 M).mul_mem hgU
      ((GammaUpper1 M).inv_mem
        (mem_GammaMN_iff.mp (gammaMNRightDvdTransversal_mem M N l hlN hgcd (k₀, k₁))).1)
  · rw [mul_inv_mem_Gamma1_iff_dvd_sub]
    have hk0 : (l : ℤ) ∣ q₀ - k₀.1 := dvd_sub_emodFin q₀
    have hk1 : (l : ℤ) ∣ q₁ - k₁.1 := dvd_sub_emodFin q₁
    have h0 : ((l * N : ℕ) : ℤ) ∣
        g 1 0 - gammaMNRightDvdTransversal M N l hlN hgcd (k₀, k₁) 1 0 := by
      have hsub : g 1 0 - gammaMNRightDvdTransversal M N l hlN hgcd (k₀, k₁) 1 0 =
          (q₀ - k₀.1) * N -
          (gammaMNRightDvdTransversal M N l hlN hgcd (k₀, k₁) 1 0 - (k₀.1 : ℤ) * N) := by
        rw [hq₀]; ring
      rw [hsub]
      refine dvd_sub ?_ (gammaMNRightDvdTransversal_apply_one_zero_mod M N l hlN hgcd (k₀, k₁))
      rw [Nat.cast_mul]
      exact mul_dvd_mul_right hk0 (N : ℤ)
    have h1 : ((l * N : ℕ) : ℤ) ∣
        g 1 1 - gammaMNRightDvdTransversal M N l hlN hgcd (k₀, k₁) 1 1 := by
      have hsub : g 1 1 - gammaMNRightDvdTransversal M N l hlN hgcd (k₀, k₁) 1 1 =
          (q₁ - k₁.1) * N -
          (gammaMNRightDvdTransversal M N l hlN hgcd (k₀, k₁) 1 1 - (1 + (k₁.1 : ℤ) * N)) := by
        linear_combination hq₁
      rw [hsub]
      refine dvd_sub ?_ (gammaMNRightDvdTransversal_apply_one_one_mod M N l hlN hgcd (k₀, k₁))
      rw [Nat.cast_mul]
      exact mul_dvd_mul_right hk1 (N : ℤ)
    exact ⟨h0, h1⟩

theorem gammaMNRightDvdTransversal_bijective (M N l : ℕ) [NeZero N] [NeZero l] (hlN : l ∣ N)
    (hgcd : Nat.gcd M (l * N) ∣ N) (hneg : (-1 : SL(2, ℤ)) ∉ GammaMN M N) :
    Function.Bijective fun p : Fin l × Fin l ↦
      (QuotientGroup.mk
        ⟨(gammaMNRightDvdTransversal M N l hlN hgcd p)⁻¹,
          (Subgroup.le_withCenter (Γ := GammaMN M N))
            ((GammaMN M N).inv_mem (gammaMNRightDvdTransversal_mem M N l hlN hgcd p))⟩ :
        (GammaMN M N).withCenter ⧸
          (GammaMN M (l * N)).withCenter.subgroupOf (GammaMN M N).withCenter) :=
  bijective_quotientWithCenter_of_rightCosets
    (GammaMN_le_GammaMN_of_dvd (dvd_refl M) (dvd_mul_left N l)) hneg
    (gammaMNRightDvdTransversal M N l hlN hgcd)
    (gammaMNRightDvdTransversal_mem M N l hlN hgcd)
    (fun _ _ h ↦ gammaMNRightDvdTransversal_inj M N l hlN hgcd h)
    (fun _ hg ↦ gammaMNRightDvdTransversal_cov M N l hlN hgcd hg)

end

private noncomputable def leftDvdLift (M N l : ℕ) (hgcd : Nat.gcd (l * M) N ∣ M)
    (k₀ : Fin l) : { u : ℕ // u ≡ k₀.1 * M [MOD l * M] ∧ u ≡ 0 [MOD N] } :=
  Nat.chineseRemainder' (n := l * M) (m := N) (a := k₀.1 * M) (b := 0) <|
    Nat.modEq_zero_iff_dvd.mpr <| dvd_trans hgcd (dvd_mul_left M k₀.1)

private lemma leftDvdLift_sq_dvd (M N l : ℕ) (hlM : l ∣ M) (hgcd : Nat.gcd (l * M) N ∣ M)
    (k₀ : Fin l) : Nat.lcm (l * M) N ∣ (leftDvdLift M N l hgcd k₀).1 ^ 2 := by
  set u := (leftDvdLift M N l hgcd k₀).1
  have huN : N ∣ u := Nat.modEq_zero_iff_dvd.mp (leftDvdLift M N l hgcd k₀).2.2
  have huM : M ∣ u := by
    have h2 : u ≡ 0 [MOD M] := ((leftDvdLift M N l hgcd k₀).2.1.of_dvd
      (dvd_mul_left M l)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left M k₀.1))
    exact Nat.modEq_zero_iff_dvd.mp h2
  have hlMu2 : l * M ∣ u ^ 2 := by
    have hMM : l * M ∣ M * M := Nat.mul_dvd_mul_right hlM M
    have hu2 : M * M ∣ u * u := Nat.mul_dvd_mul huM huM
    simpa [sq] using dvd_trans hMM hu2
  exact Nat.lcm_dvd hlMu2 (dvd_trans huN (dvd_pow_self u two_ne_zero))

public noncomputable section

/-- Explicit `l^2`-element right-coset transversal for `GammaMN (l * M) N` in `GammaMN M N`
when `l ∣ M` and `Nat.gcd (l * M) N ∣ M`. -/
def gammaMNLeftDvdTransversal (M N l : ℕ) (hlM : l ∣ M) (hgcd : Nat.gcd (l * M) N ∣ M)
    (p : Fin l × Fin l) : SL(2, ℤ) :=
  let L := Nat.lcm (l * M) N
  let u : ℕ := (leftDvdLift M N l hgcd p.1).1
  have hu2 : ((u : ZMod L) ^ 2) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact leftDvdLift_sq_dvd M N l hlM hgcd p.1
  let A : SL(2, ZMod L) :=
    ⟨!![(1 + u : ZMod L), ((p.2.1 * M : ℕ) : ZMod L); 0, (1 - u : ZMod L)], by
      rw [Matrix.det_fin_two_of]
      calc ((1 + u : ZMod L) * (1 - u : ZMod L) - ((p.2.1 * M : ℕ) : ZMod L) * 0)
          = 1 - (u : ZMod L) ^ 2 := by ring
        _ = 1 := by rw [hu2, sub_zero]⟩
  Classical.choose (Matrix.SpecialLinearGroup.map_intCast_zmod_surjective A)

private lemma gammaMNLeftDvdTransversal_map_spec (M N l : ℕ) (hlM : l ∣ M)
    (hgcd : Nat.gcd (l * M) N ∣ M) (p : Fin l × Fin l) :
    let L := Nat.lcm (l * M) N
    let u : ℕ := (leftDvdLift M N l hgcd p.1).1
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod L))
        (gammaMNLeftDvdTransversal M N l hlM hgcd p) =
      ⟨!![(1 + u : ZMod L), ((p.2.1 * M : ℕ) : ZMod L); 0, (1 - u : ZMod L)], by
        have hu2 : ((u : ZMod L) ^ 2) = 0 := by
          rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
          exact leftDvdLift_sq_dvd M N l hlM hgcd p.1
        rw [Matrix.det_fin_two_of]
        calc ((1 + u : ZMod L) * (1 - u : ZMod L) - ((p.2.1 * M : ℕ) : ZMod L) * 0)
            = 1 - (u : ZMod L) ^ 2 := by ring
          _ = 1 := by rw [hu2, sub_zero]⟩ :=
  Classical.choose_spec (Matrix.SpecialLinearGroup.map_intCast_zmod_surjective _)

theorem gammaMNLeftDvdTransversal_mem (M N l : ℕ) (hlM : l ∣ M)
    (hgcd : Nat.gcd (l * M) N ∣ M) (p : Fin l × Fin l) :
    gammaMNLeftDvdTransversal M N l hlM hgcd p ∈ GammaMN M N := by
  set γ := gammaMNLeftDvdTransversal M N l hlM hgcd p
  set u := (leftDvdLift M N l hgcd p.1).1
  have hspec := gammaMNLeftDvdTransversal_map_spec M N l hlM hgcd p
  have hM00 : ((l * M : ℕ) : ℤ) ∣ γ 0 0 - (1 + u : ℤ) := by
    refine dvd_sub_of_dvd_of_map_eq (Nat.dvd_lcm_left (l * M) N) ?_
    have h := congrArg (fun X : SL(2, ZMod (Nat.lcm (l * M) N)) ↦ X 0 0) hspec
    simpa [γ, u] using h
  have hM01 : ((l * M : ℕ) : ℤ) ∣ γ 0 1 - (p.2.1 * M : ℤ) := by
    refine dvd_sub_of_dvd_of_map_eq (Nat.dvd_lcm_left (l * M) N) ?_
    have h := congrArg (fun X : SL(2, ZMod (Nat.lcm (l * M) N)) ↦ X 0 1) hspec
    simpa [γ, u] using h
  have hN10 : (N : ℤ) ∣ γ 1 0 - 0 := by
    refine dvd_sub_of_dvd_of_map_eq (Nat.dvd_lcm_right (l * M) N) ?_
    have h := congrArg (fun X : SL(2, ZMod (Nat.lcm (l * M) N)) ↦ X 1 0) hspec
    simpa [γ, u] using h
  have hN11 : (N : ℤ) ∣ γ 1 1 - (1 - u : ℤ) := by
    refine dvd_sub_of_dvd_of_map_eq (Nat.dvd_lcm_right (l * M) N) ?_
    have h := congrArg (fun X : SL(2, ZMod (Nat.lcm (l * M) N)) ↦ X 1 1) hspec
    simpa [γ, u] using h
  have huN : (N : ℤ) ∣ (u : ℤ) := Int.ofNat_dvd.mpr
    (Nat.modEq_zero_iff_dvd.mp (leftDvdLift M N l hgcd p.1).2.2)
  have huM : (M : ℤ) ∣ (u : ℤ) := by
    have h2 : u ≡ 0 [MOD M] := ((leftDvdLift M N l hgcd p.1).2.1.of_dvd
      (dvd_mul_left M l)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left M p.1.1))
    exact Int.ofNat_dvd.mpr (Nat.modEq_zero_iff_dvd.mp h2)
  have h00' : (M : ℤ) ∣ γ 0 0 - 1 := by
    have hd1 : (M : ℤ) ∣ γ 0 0 - (1 + u : ℤ) :=
      dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_left M l)) hM00
    have : γ 0 0 - 1 = (γ 0 0 - (1 + u : ℤ)) + u := by ring
    exact this ▸ dvd_add hd1 huM
  have h01' : (M : ℤ) ∣ γ 0 1 := by
    have hd1 : (M : ℤ) ∣ γ 0 1 - (p.2.1 * M : ℤ) :=
      dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_left M l)) hM01
    have : γ 0 1 = (γ 0 1 - (p.2.1 * M : ℤ)) + p.2.1 * M := by ring
    exact this ▸ dvd_add hd1 (dvd_mul_left (M : ℤ) _)
  have h11' : (N : ℤ) ∣ γ 1 1 - 1 := by
    have : γ 1 1 - 1 = (γ 1 1 - (1 - u : ℤ)) - u := by ring
    exact this ▸ dvd_sub hN11 huN
  rw [mem_GammaMN_iff, mem_GammaUpper1_iff_dvd_upperRow, mem_Gamma1_iff_dvd_lowerRow]
  exact ⟨⟨h00', h01'⟩, by simpa using hN10, h11'⟩

theorem gammaMNLeftDvdTransversal_apply_zero_zero_mod (M N l : ℕ) (hlM : l ∣ M)
    (hgcd : Nat.gcd (l * M) N ∣ M) (p : Fin l × Fin l) :
    ((l * M : ℕ) : ℤ) ∣
      gammaMNLeftDvdTransversal M N l hlM hgcd p 0 0 - (1 + (p.1.1 : ℤ) * M) := by
  set u := (leftDvdLift M N l hgcd p.1).1
  have h1 : ((l * M : ℕ) : ℤ) ∣
      gammaMNLeftDvdTransversal M N l hlM hgcd p 0 0 - (1 + u : ℤ) := by
    refine dvd_sub_of_dvd_of_map_eq (Nat.dvd_lcm_left (l * M) N) ?_
    have h := congrArg (fun X : SL(2, ZMod (Nat.lcm (l * M) N)) ↦ X 0 0)
      (gammaMNLeftDvdTransversal_map_spec M N l hlM hgcd p)
    simpa [u] using h
  have h2 : ((l * M : ℕ) : ℤ) ∣ (u : ℤ) - (p.1.1 : ℤ) * M := by
    rw [← intCast_zmod_eq_iff_dvd_sub]
    have hmod := (leftDvdLift M N l hgcd p.1).2.1
    simpa [Nat.ModEq] using congrArg (Nat.cast : ℕ → ZMod (l * M)) hmod
  have hsub : gammaMNLeftDvdTransversal M N l hlM hgcd p 0 0 - (1 + (p.1.1 : ℤ) * M) =
      (gammaMNLeftDvdTransversal M N l hlM hgcd p 0 0 - (1 + u : ℤ)) +
        ((u : ℤ) - (p.1.1 : ℤ) * M) := by ring
  exact hsub ▸ dvd_add h1 h2

theorem gammaMNLeftDvdTransversal_apply_zero_one_mod (M N l : ℕ) (hlM : l ∣ M)
    (hgcd : Nat.gcd (l * M) N ∣ M) (p : Fin l × Fin l) :
    ((l * M : ℕ) : ℤ) ∣
      gammaMNLeftDvdTransversal M N l hlM hgcd p 0 1 - (p.2.1 : ℤ) * M := by
  refine dvd_sub_of_dvd_of_map_eq (Nat.dvd_lcm_left (l * M) N) ?_
  have h := congrArg (fun X : SL(2, ZMod (Nat.lcm (l * M) N)) ↦ X 0 1)
    (gammaMNLeftDvdTransversal_map_spec M N l hlM hgcd p)
  simpa using h

theorem gammaMNLeftDvdTransversal_inj (M N l : ℕ) [NeZero M] (hlM : l ∣ M)
    (hgcd : Nat.gcd (l * M) N ∣ M) {p₁ p₂ : Fin l × Fin l}
    (h : gammaMNLeftDvdTransversal M N l hlM hgcd p₁ *
        (gammaMNLeftDvdTransversal M N l hlM hgcd p₂)⁻¹ ∈ GammaMN (l * M) N) :
    p₁ = p₂ := by
  have hU1 := GammaMN_le_GammaUpper1 (l * M) N h
  rw [mul_inv_mem_GammaUpper1_iff_dvd_sub] at hU1
  have hd0 : ((l * M : ℕ) : ℤ) ∣ ((p₁.1.1 : ℤ) - (p₂.1.1 : ℤ)) * M := by
    have h1 := gammaMNLeftDvdTransversal_apply_zero_zero_mod M N l hlM hgcd p₁
    have h2 := gammaMNLeftDvdTransversal_apply_zero_zero_mod M N l hlM hgcd p₂
    have heq : ((p₁.1.1 : ℤ) - (p₂.1.1 : ℤ)) * M =
        (gammaMNLeftDvdTransversal M N l hlM hgcd p₁ 0 0 -
          gammaMNLeftDvdTransversal M N l hlM hgcd p₂ 0 0) -
        (gammaMNLeftDvdTransversal M N l hlM hgcd p₁ 0 0 - (1 + (p₁.1.1 : ℤ) * M)) +
        (gammaMNLeftDvdTransversal M N l hlM hgcd p₂ 0 0 - (1 + (p₂.1.1 : ℤ) * M)) := by ring
    exact heq ▸ dvd_add (dvd_sub hU1.1 h1) h2
  have hd1 : ((l * M : ℕ) : ℤ) ∣ ((p₁.2.1 : ℤ) - (p₂.2.1 : ℤ)) * M := by
    have h1 := gammaMNLeftDvdTransversal_apply_zero_one_mod M N l hlM hgcd p₁
    have h2 := gammaMNLeftDvdTransversal_apply_zero_one_mod M N l hlM hgcd p₂
    have heq : ((p₁.2.1 : ℤ) - (p₂.2.1 : ℤ)) * M =
        (gammaMNLeftDvdTransversal M N l hlM hgcd p₁ 0 1 -
          gammaMNLeftDvdTransversal M N l hlM hgcd p₂ 0 1) -
        (gammaMNLeftDvdTransversal M N l hlM hgcd p₁ 0 1 - (p₁.2.1 : ℤ) * M) +
        (gammaMNLeftDvdTransversal M N l hlM hgcd p₂ 0 1 - (p₂.2.1 : ℤ) * M) := by ring
    exact heq ▸ dvd_add (dvd_sub hU1.2 h1) h2
  have hMne : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne M)
  rw [Nat.cast_mul] at hd0 hd1
  exact Prod.ext
    (fin_eq_of_dvd_sub _ _ ((mul_dvd_mul_iff_right hMne).mp hd0))
    (fin_eq_of_dvd_sub _ _ ((mul_dvd_mul_iff_right hMne).mp hd1))

theorem gammaMNLeftDvdTransversal_cov (M N l : ℕ) [NeZero l] (hlM : l ∣ M)
    (hgcd : Nat.gcd (l * M) N ∣ M) {g : SL(2, ℤ)} (hg : g ∈ GammaMN M N) :
    ∃ p : Fin l × Fin l,
      g * (gammaMNLeftDvdTransversal M N l hlM hgcd p)⁻¹ ∈ GammaMN (l * M) N := by
  have hgU := (mem_GammaMN_iff.mp hg).1
  have hgL := (mem_GammaMN_iff.mp hg).2
  rw [mem_GammaUpper1_iff_dvd_upperRow] at hgU
  obtain ⟨q₀, hq₀⟩ := hgU.1
  obtain ⟨q₁, hq₁⟩ := hgU.2
  let k₀ := emodFin l q₀
  let k₁ := emodFin l q₁
  refine ⟨(k₀, k₁), mem_GammaMN_iff.mpr ⟨?_, ?_⟩⟩
  · rw [mul_inv_mem_GammaUpper1_iff_dvd_sub]
    have hk0 : (l : ℤ) ∣ q₀ - k₀.1 := dvd_sub_emodFin q₀
    have hk1 : (l : ℤ) ∣ q₁ - k₁.1 := dvd_sub_emodFin q₁
    have h0 : ((l * M : ℕ) : ℤ) ∣
        g 0 0 - gammaMNLeftDvdTransversal M N l hlM hgcd (k₀, k₁) 0 0 := by
      have hsub : g 0 0 - gammaMNLeftDvdTransversal M N l hlM hgcd (k₀, k₁) 0 0 =
          (q₀ - k₀.1) * M -
          (gammaMNLeftDvdTransversal M N l hlM hgcd (k₀, k₁) 0 0 - (1 + (k₀.1 : ℤ) * M)) := by
        linear_combination hq₀
      rw [hsub]
      refine dvd_sub ?_ (gammaMNLeftDvdTransversal_apply_zero_zero_mod M N l hlM hgcd (k₀, k₁))
      rw [Nat.cast_mul]
      exact mul_dvd_mul_right hk0 (M : ℤ)
    have h1 : ((l * M : ℕ) : ℤ) ∣
        g 0 1 - gammaMNLeftDvdTransversal M N l hlM hgcd (k₀, k₁) 0 1 := by
      have hsub : g 0 1 - gammaMNLeftDvdTransversal M N l hlM hgcd (k₀, k₁) 0 1 =
          (q₁ - k₁.1) * M -
          (gammaMNLeftDvdTransversal M N l hlM hgcd (k₀, k₁) 0 1 - (k₁.1 : ℤ) * M) := by
        rw [hq₁]; ring
      rw [hsub]
      refine dvd_sub ?_ (gammaMNLeftDvdTransversal_apply_zero_one_mod M N l hlM hgcd (k₀, k₁))
      rw [Nat.cast_mul]
      exact mul_dvd_mul_right hk1 (M : ℤ)
    exact ⟨h0, h1⟩
  · exact (Gamma1 N).mul_mem hgL
      ((Gamma1 N).inv_mem
        (mem_GammaMN_iff.mp (gammaMNLeftDvdTransversal_mem M N l hlM hgcd (k₀, k₁))).2)

theorem gammaMNLeftDvdTransversal_bijective (M N l : ℕ) [NeZero M] [NeZero l] (hlM : l ∣ M)
    (hgcd : Nat.gcd (l * M) N ∣ M) (hneg : (-1 : SL(2, ℤ)) ∉ GammaMN M N) :
    Function.Bijective fun p : Fin l × Fin l ↦
      (QuotientGroup.mk
        ⟨(gammaMNLeftDvdTransversal M N l hlM hgcd p)⁻¹,
          (Subgroup.le_withCenter (Γ := GammaMN M N))
            ((GammaMN M N).inv_mem (gammaMNLeftDvdTransversal_mem M N l hlM hgcd p))⟩ :
        (GammaMN M N).withCenter ⧸
          (GammaMN (l * M) N).withCenter.subgroupOf (GammaMN M N).withCenter) :=
  bijective_quotientWithCenter_of_rightCosets
    (GammaMN_le_GammaMN_of_dvd (dvd_mul_left M l) (dvd_refl N)) hneg
    (gammaMNLeftDvdTransversal M N l hlM hgcd)
    (gammaMNLeftDvdTransversal_mem M N l hlM hgcd)
    (fun _ _ h ↦ gammaMNLeftDvdTransversal_inj M N l hlM hgcd h)
    (fun _ hg ↦ gammaMNLeftDvdTransversal_cov M N l hlM hgcd hg)

end

end DivisibilityTransversals

end PaperLib.NumberTheory.ModularForms
