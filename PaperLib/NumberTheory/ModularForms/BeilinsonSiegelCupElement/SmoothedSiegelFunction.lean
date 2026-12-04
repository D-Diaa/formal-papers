/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic

import Mathlib.RingTheory.Int.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Congruence

/-!
# Mixed Congruence Subgroups and Smoothed Siegel Functions

This module defines the upper-triangular and mixed congruence subgroups `GammaUpper1 M` and
`GammaMN M N := GammaUpper1 M ⊓ Gamma1 N`, proves `scaleGL` conjugation bounds, and establishes
exact `ℤ²`-periodicity and `SL(2, ℤ)`-equivariance of
`smoothedSiegelFunction c r τ := siegelFunction r τ ^ (c.natAbs ^ 2) / siegelFunction (c • r) τ`.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.ModularForms.GammaUpper1`,
  `PaperLib.NumberTheory.ModularForms.GammaMN`: upper-triangular and mixed congruence subgroups
  of `SL(2, ℤ)`.
* `PaperLib.NumberTheory.ModularForms.smoothedSiegelFunction`: Kato's auxiliary-integer smoothed
  Siegel function `{}_c g_r(τ)`.

## Main results

* `PaperLib.NumberTheory.ModularForms.GammaMN_map_le_conjAct_scaleGL_of_dvd`,
  `PaperLib.NumberTheory.ModularForms.GammaMN_map_le_conjAct_inv_scaleGL_of_dvd`: `scaleGL`
  conjugation inclusions for `GammaMN M N`.
* `PaperLib.NumberTheory.ModularForms.smoothedSiegelFunction_add_intCast`,
  `PaperLib.NumberTheory.ModularForms.smoothedSiegelFunction_smul`,
  `PaperLib.NumberTheory.ModularForms.smoothedSiegelFunction_smul_of_mem_GammaMN_left`,
  `PaperLib.NumberTheory.ModularForms.smoothedSiegelFunction_smul_of_mem_GammaMN_right`: exact
  `ℤ²`-periodicity and `SL(2, ℤ)`-equivariance without 12th roots of unity when `IsCoprime c 6`.

## References

* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I, Sec. 1.
* [A. J. Scholl, *An introduction to Kato's Euler systems*][scholl1998] (1998), LMS Lecture
  Note Ser. 254, Cambridge Univ. Press, 379--460.
* [D. S. Kubert and S. Lang, *Modular Units*][kubert-lang1981] (1981), Grundlehren math. Wiss.
  244, Springer-Verlag.
-/

public section

noncomputable section

open Complex Matrix
open UpperHalfPlane hiding I
open _root_.CongruenceSubgroup
open scoped Manifold MatrixGroups ModularForm Pointwise Real

namespace PaperLib.NumberTheory.ModularForms

/-! ### Upper and Mixed Congruence Subgroups `Γ¹(M)` and `Γ(M, N)` -/

/-- The upper-triangular congruence subgroup `Γ¹(M) ≤ SL(2, ℤ)` consisting of matrices congruent
modulo `M` to `![![1, 0], ![*, *]]`. -/
def GammaUpper1 (M : ℕ) : Subgroup SL(2, ℤ) where
  carrier := {γ : SL(2, ℤ) | ((γ 0 0 : ℤ) : ZMod M) = 1 ∧ ((γ 0 1 : ℤ) : ZMod M) = 0}
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    refine ⟨?_, ?_⟩
    · have h00 : ((A * B : SL(2, ℤ)) 0 0 : ℤ) = A 0 0 * B 0 0 + A 0 1 * B 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h00]
      push_cast
      rw [hA.1, hA.2, hB.1]
      ring
    · have h01 : ((A * B : SL(2, ℤ)) 0 1 : ℤ) = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h01]
      push_cast
      rw [hA.1, hA.2, hB.2]
      ring
  inv_mem' {A} hA := by
    have hdet : ((A 0 0 : ℤ) : ZMod M) * ((A 1 1 : ℤ) : ZMod M) -
        ((A 0 1 : ℤ) : ZMod M) * ((A 1 0 : ℤ) : ZMod M) = 1 := by
      have h := congrArg (Int.cast (R := ZMod M)) (Matrix.SpecialLinearGroup.det_coe A)
      rw [Matrix.det_fin_two] at h
      simpa using h
    rw [hA.1, hA.2] at hdet
    have h11 : ((A 1 1 : ℤ) : ZMod M) = 1 := by simpa using hdet
    have hinv00 : ((A⁻¹ : SL(2, ℤ)) 0 0 : ℤ) = A 1 1 := by simp
    have hinv01 : ((A⁻¹ : SL(2, ℤ)) 0 1 : ℤ) = -A 0 1 := by simp
    exact ⟨by rw [hinv00, h11], by rw [hinv01]; push_cast; rw [hA.2, neg_zero]⟩

/-- Membership criterion for `GammaUpper1 M` in terms of `ZMod M` entries. -/
theorem mem_GammaUpper1_iff {M : ℕ} {γ : SL(2, ℤ)} :
    γ ∈ GammaUpper1 M ↔ ((γ 0 0 : ℤ) : ZMod M) = 1 ∧ ((γ 0 1 : ℤ) : ZMod M) = 0 :=
  Iff.rfl

/-- Divisibility characterization of membership in `GammaUpper1 M`. -/
theorem mem_GammaUpper1_iff_dvd_upperRow {M : ℕ} {γ : SL(2, ℤ)} :
    γ ∈ GammaUpper1 M ↔ (M : ℤ) ∣ γ 0 0 - 1 ∧ (M : ℤ) ∣ γ 0 1 := by
  rw [mem_GammaUpper1_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨h00, h01⟩
    refine ⟨?_, h01⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h00, sub_self]
  · rintro ⟨h00, h01⟩
    refine ⟨?_, h01⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h00
    push_cast at h00
    exact sub_eq_zero.mp h00

/-- Level-1 trivialization: `GammaUpper1 1 = ⊤`. -/
@[simp] theorem GammaUpper1_one_top : GammaUpper1 1 = ⊤ := by
  ext γ
  simp only [mem_GammaUpper1_iff, Subgroup.mem_top, iff_true]
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The principal congruence subgroup `Gamma M` is contained in `GammaUpper1 M`. -/
theorem Gamma_le_GammaUpper1 (M : ℕ) : Gamma M ≤ GammaUpper1 M := fun γ hγ ↦ by
  have hm := CongruenceSubgroup.map_eq_one_of_mem_Gamma hγ
  have h00 := congrFun (congrFun hm 0) 0
  have h01 := congrFun (congrFun hm 0) 1
  simpa [mem_GammaUpper1_iff, Matrix.one_apply] using And.intro h00 h01

/-- Level antitonicity for `GammaUpper1`: `M₁ ∣ M₂` implies `GammaUpper1 M₂ ≤ GammaUpper1 M₁`. -/
theorem GammaUpper1_le_GammaUpper1_of_dvd {M₁ M₂ : ℕ} (h : M₁ ∣ M₂) :
    GammaUpper1 M₂ ≤ GammaUpper1 M₁ := fun γ hγ ↦ by
  rw [mem_GammaUpper1_iff_dvd_upperRow] at hγ ⊢
  exact ⟨dvd_trans (Int.natCast_dvd_natCast.mpr h) hγ.1,
    dvd_trans (Int.natCast_dvd_natCast.mpr h) hγ.2⟩

/-- Intersection compatibility: `GammaUpper1 (Nat.lcm a b) = GammaUpper1 a ⊓ GammaUpper1 b`. -/
theorem GammaUpper1_lcm_eq_inf (a b : ℕ) :
    GammaUpper1 (Nat.lcm a b) = GammaUpper1 a ⊓ GammaUpper1 b := by
  ext γ
  simp only [Subgroup.mem_inf, mem_GammaUpper1_iff_dvd_upperRow]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨⟨dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left a b)) h1,
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left a b)) h2⟩,
      ⟨dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right a b)) h1,
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right a b)) h2⟩⟩
  · rintro ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
    exact ⟨Int.coe_lcm_dvd ha1 hb1, Int.coe_lcm_dvd ha2 hb2⟩

instance instFiniteIndexGammaUpper1 (M : ℕ) [NeZero M] : (GammaUpper1 M).FiniteIndex :=
  Subgroup.finiteIndex_of_le (Gamma_le_GammaUpper1 M)

/-- The mixed congruence subgroup `Γ(M, N) := Γ¹(M) ∩ Γ₁(N) ≤ SL(2, ℤ)` defining Kato's
modular curve `Y(M, N)`. -/
def GammaMN (M N : ℕ) : Subgroup SL(2, ℤ) :=
  GammaUpper1 M ⊓ Gamma1 N

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.GammaMN`. -/
theorem GammaMN_def (M N : ℕ) : GammaMN M N = GammaUpper1 M ⊓ Gamma1 N := by
  rw [GammaMN]

/-- Membership criterion for `GammaMN M N`. -/
theorem mem_GammaMN_iff {M N : ℕ} {γ : SL(2, ℤ)} :
    γ ∈ GammaMN M N ↔ γ ∈ GammaUpper1 M ∧ γ ∈ Gamma1 N :=
  Iff.rfl

/-- `GammaMN M N` is contained in `GammaUpper1 M`. -/
theorem GammaMN_le_GammaUpper1 (M N : ℕ) : GammaMN M N ≤ GammaUpper1 M := inf_le_left

/-- `GammaMN M N` is contained in `Gamma1 N`. -/
theorem GammaMN_le_Gamma1 (M N : ℕ) : GammaMN M N ≤ Gamma1 N := inf_le_right

/-- Degeneracy at `M = 1`: `GammaMN 1 N = Gamma1 N`. -/
@[simp] theorem GammaMN_one_left (N : ℕ) : GammaMN 1 N = Gamma1 N := by
  simp [GammaMN]

/-- Degeneracy at `N = 1`: `GammaMN M 1 = GammaUpper1 M`. -/
@[simp] theorem GammaMN_one_right (M : ℕ) : GammaMN M 1 = GammaUpper1 M := by
  ext γ
  simp only [mem_GammaMN_iff, CongruenceSubgroup.Gamma1_mem, and_iff_left_iff_imp]
  intro _
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Principal congruence containment: `Gamma (Nat.lcm M N) ≤ GammaMN M N`. -/
theorem Gamma_lcm_le_GammaMN (M N : ℕ) : Gamma (Nat.lcm M N) ≤ GammaMN M N :=
  le_inf ((Gamma_le_GammaUpper1 M).trans' (Gamma_le_Gamma_of_dvd (Nat.dvd_lcm_left M N)))
    ((Gamma_le_Gamma1 N).trans' (Gamma_le_Gamma_of_dvd (Nat.dvd_lcm_right M N)))

/-- Level antitonicity for `GammaMN`: `M₁ ∣ M₂` and `N₁ ∣ N₂` give
`GammaMN M₂ N₂ ≤ GammaMN M₁ N₁`. -/
theorem GammaMN_le_GammaMN_of_dvd {M₁ M₂ N₁ N₂ : ℕ} (hM : M₁ ∣ M₂) (hN : N₁ ∣ N₂) :
    GammaMN M₂ N₂ ≤ GammaMN M₁ N₁ :=
  inf_le_inf (GammaUpper1_le_GammaUpper1_of_dvd hM) (Gamma1_le_Gamma1_of_dvd hN)

instance instFiniteIndexGammaMN (M N : ℕ) [NeZero M] [NeZero N] : (GammaMN M N).FiniteIndex := by
  have : NeZero (Nat.lcm M N) := ⟨Nat.lcm_ne_zero (NeZero.ne M) (NeZero.ne N)⟩
  exact Subgroup.finiteIndex_of_le (Gamma_lcm_le_GammaMN M N)

/-- Integral matrix conjugation `TauCeti.conjScale d` maps `GammaMN M N'` into `GammaMN M N`
whenever `d * N ∣ N'`. -/
theorem conjScale_mem_GammaMN_of_mem_GammaMN_mul_right {M N d : ℕ}
    {N' : ℕ} (hN' : d * N ∣ N') {γ : SL(2, ℤ)} (hγ : γ ∈ GammaMN M N') :
    ∃ (c : ℤ) (hc : γ 1 0 = d * c), TauCeti.conjScale d γ c hc ∈ GammaMN M N := by
  have h1' : γ ∈ Gamma1 N' := hγ.2
  rw [mem_Gamma1_iff_dvd_lowerRow] at h1'
  have hdiv : ((d * N : ℕ) : ℤ) ∣ γ 1 0 := dvd_trans (Int.natCast_dvd_natCast.mpr hN') h1'.1
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨(N : ℤ) * k, by rw [hk]; push_cast; ring, (mem_GammaMN_iff).mpr ⟨?_, ?_⟩⟩
  · have hup := (mem_GammaUpper1_iff_dvd_upperRow).mp hγ.1
    rw [mem_GammaUpper1_iff_dvd_upperRow]
    refine ⟨?_, ?_⟩
    · simpa [TauCeti.coe_conjScale] using hup.1
    · simpa [TauCeti.coe_conjScale] using dvd_mul_of_dvd_right hup.2 (d : ℤ)
  · rw [mem_Gamma1_iff_dvd_lowerRow]
    refine ⟨?_, ?_⟩
    · simp [TauCeti.coe_conjScale]
    · have h11 : (N : ℤ) ∣ γ 1 1 - 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.dvd_mul_left N d) hN')) h1'.2
      simpa [TauCeti.coe_conjScale] using h11

/-- Real `GL₂` conjugation inclusion: `diag(d, 1) Γ(M, N') diag(d, 1)⁻¹ ≤ Γ(M, N)` for
`d * N ∣ N'` (`d ≠ 0`). -/
theorem GammaMN_map_le_conjAct_scaleGL_of_dvd {M N d N' : ℕ} [NeZero d] (hN' : d * N ∣ N') :
    ((GammaMN M N').map (Matrix.SpecialLinearGroup.mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (TauCeti.scaleGL d)⁻¹ •
        ((GammaMN M N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [TauCeti.mem_conjAct_inv_scaleGL_iff]
  obtain ⟨c, hc, hmem⟩ := conjScale_mem_GammaMN_of_mem_GammaMN_mul_right hN' hγ
  rw [TauCeti.mapGL_conjScale (d := d) γ c hc]
  exact Subgroup.mem_map_of_mem _ hmem

private def invConjScale (d : ℕ) (γ : SL(2, ℤ)) (b : ℤ) (hb : γ 0 1 = d * b) : SL(2, ℤ) :=
  ⟨!![γ 0 0, b; (d : ℤ) * γ 1 0, γ 1 1], by
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      rw [← Matrix.det_fin_two, Matrix.SpecialLinearGroup.det_coe]
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hdet + (hb ▸ rfl : γ 0 1 * γ 1 0 = (d : ℤ) * b * γ 1 0)⟩

private lemma mapGL_invConjScale {d : ℕ} [NeZero d] (γ : SL(2, ℤ)) (b : ℤ)
    (hb : γ 0 1 = d * b) :
    (TauCeti.scaleGL d)⁻¹ * Matrix.SpecialLinearGroup.mapGL ℝ γ * TauCeti.scaleGL d =
      Matrix.SpecialLinearGroup.mapGL ℝ (invConjScale d γ b hb) := by
  ext i j
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hb' : (γ 0 1 : ℝ) = (d : ℝ) * (b : ℝ) := by exact_mod_cast hb
  rw [Units.val_mul, Units.val_mul, TauCeti.coe_inv_scaleGL, TauCeti.coe_scaleGL]
  dsimp [Matrix.SpecialLinearGroup.mapGL, Matrix.SpecialLinearGroup.toGL]
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.map_apply, invConjScale] <;>
    push_cast <;>
    (rw [hb']; field_simp [hd]; ring)

/-- Real `GL₂` conjugation inclusion: `diag(d, 1)⁻¹ Γ(M', N) diag(d, 1) ≤ Γ(M, N)` for
`d * M ∣ M'` (`d ≠ 0`). -/
theorem GammaMN_map_le_conjAct_inv_scaleGL_of_dvd {M N d M' : ℕ} [NeZero d] (hM' : d * M ∣ M') :
    ((GammaMN M' N).map (Matrix.SpecialLinearGroup.mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (TauCeti.scaleGL d) •
        ((GammaMN M N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  have hup := (mem_GammaUpper1_iff_dvd_upperRow).mp hγ.1
  obtain ⟨k, hk⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr hM') hup.2
  have hb : γ 0 1 = d * ((M : ℤ) * k) := by rw [hk]; push_cast; ring
  refine ⟨_, Subgroup.mem_map_of_mem _ (x := invConjScale d γ ((M : ℤ) * k) hb)
    ((mem_GammaMN_iff).mpr ⟨?_, ?_⟩), ?_⟩
  · rw [mem_GammaUpper1_iff_dvd_upperRow]
    have h00 : (M : ℤ) ∣ γ 0 0 - 1 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.dvd_mul_left M d) hM')) hup.1
    exact ⟨by simpa [invConjScale] using h00, by simp [invConjScale]⟩
  · rw [mem_Gamma1_iff_dvd_lowerRow]
    have hlo := (mem_Gamma1_iff_dvd_lowerRow).mp hγ.2
    exact ⟨by simpa [invConjScale] using dvd_mul_of_dvd_right hlo.1 (d : ℤ),
      by simpa [invConjScale] using hlo.2⟩
  · rw [← mapGL_invConjScale (d := d) γ ((M : ℤ) * k) hb]
    simp [ConjAct.smul_def]
    group

/-! ### Smoothed Siegel Functions and Transformation Laws -/

/-- **The smoothed Siegel function** `{}_c g_r(τ) := g_r(τ)^(c^2) / g_{c r}(τ)` for an integer
smoothing factor `c : ℤ` and parameter vector `r : Fin 2 → ℝ`. -/
def smoothedSiegelFunction (c : ℤ) (r : Fin 2 → ℝ) (τ : ℂ) : ℂ :=
  TauCeti.ModularForm.siegelFunction r τ ^ (c.natAbs ^ 2) /
    TauCeti.ModularForm.siegelFunction (c • r) τ

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.smoothedSiegelFunction`. -/
theorem smoothedSiegelFunction_def (c : ℤ) (r : Fin 2 → ℝ) (τ : ℂ) :
    smoothedSiegelFunction c r τ =
      TauCeti.ModularForm.siegelFunction r τ ^ (c.natAbs ^ 2) /
        TauCeti.ModularForm.siegelFunction (c • r) τ := by
  rw [smoothedSiegelFunction]

/-- Smoothing with `c = 1` yields the constant `1` whenever `r ∉ ℤ²` and `0 < τ.im`. -/
theorem smoothedSiegelFunction_one (r : Fin 2 → ℝ) {τ : ℂ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ)) (hτ : 0 < τ.im) :
    smoothedSiegelFunction 1 r τ = 1 := by
  rw [smoothedSiegelFunction_def]
  simp [div_self (TauCeti.ModularForm.siegelFunction_ne_zero hr hτ)]

/-- Nonvanishing of `smoothedSiegelFunction c r τ` on `ℍ` when `r ∉ ℤ²` and `c r ∉ ℤ²`. -/
theorem smoothedSiegelFunction_ne_zero {c : ℤ} {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ))
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ))
    {τ : ℂ} (hτ : 0 < τ.im) :
    smoothedSiegelFunction c r τ ≠ 0 := by
  rw [smoothedSiegelFunction_def]
  exact div_ne_zero
    (pow_ne_zero _ (TauCeti.ModularForm.siegelFunction_ne_zero hr hτ))
    (TauCeti.ModularForm.siegelFunction_ne_zero hcr hτ)

/-- Complex differentiability of `smoothedSiegelFunction c r` on `upperHalfPlaneSet` when
`c r ∉ ℤ²`. -/
theorem differentiableOn_smoothedSiegelFunction (c : ℤ) {r : Fin 2 → ℝ}
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ)) :
    DifferentiableOn ℂ (smoothedSiegelFunction c r) upperHalfPlaneSet := by
  refine DifferentiableOn.div ?_ (TauCeti.ModularForm.differentiableOn_siegelFunction (c • r))
    fun τ hτ ↦ TauCeti.ModularForm.siegelFunction_ne_zero hcr hτ
  exact (TauCeti.ModularForm.differentiableOn_siegelFunction r).pow _

/-- Manifold holomorphy of `smoothedSiegelFunction c r` on `ℍ` when `c r ∉ ℤ²`. -/
theorem mdifferentiable_smoothedSiegelFunction (c : ℤ) {r : Fin 2 → ℝ}
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ)) :
    MDiff fun τ : ℍ ↦ smoothedSiegelFunction c r τ := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact (differentiableOn_smoothedSiegelFunction c hcr).congr fun z hz ↦ by
    simp [Function.comp_apply, ofComplex_apply_of_im_pos hz]

/-- **Exact `ℤ²`-periodicity of smoothed Siegel functions** for `c : ℤ` when `c r ∉ ℤ²`. -/
theorem smoothedSiegelFunction_add_intCast (c : ℤ) (r : Fin 2 → ℝ) (s : Fin 2 → ℤ)
    (hcr : ∀ s' : Fin 2 → ℤ, c • r ≠ fun i ↦ (s' i : ℝ))
    {τ : ℂ} (hτ : 0 < τ.im) :
    smoothedSiegelFunction c (r + fun i ↦ (s i : ℝ)) τ = smoothedSiegelFunction c r τ := by
  rw [smoothedSiegelFunction_def, smoothedSiegelFunction_def]
  have hcr_eq : c • (r + fun i ↦ (s i : ℝ)) = c • r + fun i ↦ ((c * s i : ℤ) : ℝ) := by
    ext i
    simp [Pi.smul_apply, zsmul_eq_mul]
  rw [hcr_eq, TauCeti.ModularForm.siegelFunction_add_intCast r s hτ,
    TauCeti.ModularForm.siegelFunction_add_intCast (c • r) (fun i ↦ c * s i) hτ]
  have hexp :
      cexp (-(π * I * ((s 0 : ℂ) * r 1 - s 1 * r 0))) ^ (c.natAbs ^ 2) =
        cexp (-(π * I * (((c * s 0 : ℤ) : ℂ) * ((c • r) 1) -
          ((c * s 1 : ℤ) : ℂ) * ((c • r) 0)))) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [Pi.smul_apply, zsmul_eq_mul]
    have hc2 : (c.natAbs : ℂ) ^ 2 = (c : ℂ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    push_cast
    rw [hc2]
    ring
  have hsgn :
      ((-1 : ℂ) ^ (s 0 * s 1 + s 0 + s 1)) ^ (c.natAbs ^ 2) =
        (-1 : ℂ) ^ ((c * s 0) * (c * s 1) + c * s 0 + c * s 1) := by
    rw [← zpow_natCast, ← _root_.zpow_mul]
    have hc2 : ((c.natAbs ^ 2 : ℕ) : ℤ) = c ^ 2 := by exact_mod_cast Int.natAbs_sq c
    rw [hc2]
    have heven : Even ((s 0 * s 1 + s 0 + s 1) * c ^ 2 -
        ((c * s 0) * (c * s 1) + c * s 0 + c * s 1)) := by
      have hcc : Even (c ^ 2 - c) := by
        simpa [sq, mul_sub, mul_one] using Int.even_mul_pred_self c
      have heq : (s 0 * s 1 + s 0 + s 1) * c ^ 2 -
          ((c * s 0) * (c * s 1) + c * s 0 + c * s 1) = (c ^ 2 - c) * (s 0 + s 1) := by ring
      rw [heq]
      exact hcc.mul_right _
    have h := Even.neg_one_zpow (α := ℂ) heven
    rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0)] at h
    exact eq_of_div_eq_one h
  rw [mul_pow, mul_pow, hsgn, hexp]
  set A := (-1 : ℂ) ^ ((c * s 0) * (c * s 1) + c * s 0 + c * s 1)
  set B := cexp (-(π * I * (((c * s 0 : ℤ) : ℂ) * ((c • r) 1) -
    ((c * s 1 : ℤ) : ℂ) * ((c • r) 0))))
  have hB : B ≠ 0 := Complex.exp_ne_zero _
  have hA : A ≠ 0 := by dsimp [A]; exact zpow_ne_zero _ (by norm_num)
  have hden : TauCeti.ModularForm.siegelFunction (c • r) τ ≠ 0 :=
    TauCeti.ModularForm.siegelFunction_ne_zero hcr hτ
  rw [mul_assoc, mul_assoc]
  field_simp [hA, hB, hden]

private lemma twelve_dvd_sq_sub_one_of_isCoprime_six {c : ℤ} (hc6 : IsCoprime c 6) :
    12 ∣ c.natAbs ^ 2 - 1 := by
  have hcop : Nat.Coprime c.natAbs 6 := Int.isCoprime_iff_nat_coprime.mp hc6
  have h2 : ¬ 2 ∣ c.natAbs := fun h ↦ by
    have : 2 ∣ Nat.gcd c.natAbs 6 := Nat.dvd_gcd h (by norm_num)
    rw [hcop] at this; omega
  have h3 : ¬ 3 ∣ c.natAbs := fun h ↦ by
    have : 3 ∣ Nat.gcd c.natAbs 6 := Nat.dvd_gcd h (by norm_num)
    rw [hcop] at this; omega
  have hpos : 1 ≤ c.natAbs := by
    by_contra! h0
    have hz : c.natAbs = 0 := by omega
    rw [hz] at h2
    exact h2 (dvd_zero 2)
  have hm : c.natAbs % 6 = 1 ∨ c.natAbs % 6 = 5 := by omega
  rcases hm with h1 | h5
  · obtain ⟨k, hk⟩ : ∃ k, c.natAbs = 6 * k + 1 := ⟨c.natAbs / 6, by omega⟩
    rw [hk]
    refine ⟨3 * k ^ 2 + k, ?_⟩
    have hsq1 : 1 ≤ (6 * k + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    zify [hsq1]
    ring
  · obtain ⟨k, hk⟩ : ∃ k, c.natAbs = 6 * k + 5 := ⟨c.natAbs / 6, by omega⟩
    rw [hk]
    refine ⟨3 * k ^ 2 + 5 * k + 2, ?_⟩
    have hsq5 : 1 ≤ (6 * k + 5) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    zify [hsq5]
    ring

private lemma not_intCast_smul_vecMul {c : ℤ} {r : Fin 2 → ℝ}
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ)) (γ : SL(2, ℤ))
    (s : Fin 2 → ℤ) :
    c • (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) ≠
      fun i ↦ (s i : ℝ) := by
  intro hs
  refine hcr (s ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ?_
  have hmul :
      ((c • r) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) ᵥ*
        ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
      c • r := by
    rw [Matrix.vecMul_vecMul, ← Matrix.map_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.vecMul_one]
  have hlhs :
      c • (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) =
      (c • r) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) := by
    ext i
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, zsmul_eq_mul]
    ring
  have hcr_eq :
      c • r = (fun i ↦ (s i : ℝ)) ᵥ*
        ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) := by
    rw [← hmul, ← hlhs, hs]
  rw [hcr_eq]
  ext i
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- **Exact `SL(2, ℤ)`-equivariance** of `{}_c g_r` whenever `IsCoprime c 6` and `c r ∉ ℤ²`. -/
theorem smoothedSiegelFunction_smul {c : ℤ} (hc6 : IsCoprime c 6) (r : Fin 2 → ℝ)
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ))
    (γ : SL(2, ℤ)) (τ : ℍ) :
    smoothedSiegelFunction c r ↑(γ • τ) =
      smoothedSiegelFunction c
        (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) τ := by
  obtain ⟨ε, hε12, hε⟩ := TauCeti.ModularForm.exists_siegelFunction_smul_eq_mul γ
  have hε0 : ε ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hε12; exact zero_ne_one hε12
  have hdvd := twelve_dvd_sq_sub_one_of_isCoprime_six hc6
  obtain ⟨k, hk⟩ := hdvd
  have hpos : 1 ≤ c.natAbs ^ 2 := by
    have hcop : Nat.Coprime c.natAbs 6 := Int.isCoprime_iff_nat_coprime.mp hc6
    by_contra! h0
    have hc0 : c.natAbs = 0 := by nlinarith
    simp [hc0] at hcop
  have hpow : c.natAbs ^ 2 = 12 * k + 1 := by omega
  have hεpow : ε ^ (c.natAbs ^ 2) = ε := by
    rw [hpow, pow_add, pow_mul, hε12, one_pow, one_mul, pow_one]
  have hvec : (c • r) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
      c • (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) := by
    ext i
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, zsmul_eq_mul]
    ring
  have hden :
      TauCeti.ModularForm.siegelFunction
        (c • (r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))) τ ≠ 0 :=
    TauCeti.ModularForm.siegelFunction_ne_zero (not_intCast_smul_vecMul hcr γ) τ.im_pos
  rw [smoothedSiegelFunction_def, smoothedSiegelFunction_def, hε r τ, hε (c • r) τ,
    mul_pow, hεpow, hvec]
  field_simp [hε0, hden]

/-- Principal congruence invariance of `{}_c g_{a/N}` under `Gamma N` (`N ≠ 0`) when
`c r ∉ ℤ²`. -/
theorem smoothedSiegelFunction_smul_of_mem_Gamma {N : ℕ} [NeZero N] {c : ℤ}
    (hc6 : IsCoprime c 6) (a : Fin 2 → ℤ)
    (hca : ¬ ((N : ℤ) ∣ c * a 0 ∧ (N : ℤ) ∣ c * a 1))
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma N) (τ : ℍ) :
    smoothedSiegelFunction c (fun i ↦ (a i : ℝ) / N) ↑(γ • τ) =
      smoothedSiegelFunction c (fun i ↦ (a i : ℝ) / N) τ := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcr : ∀ s : Fin 2 → ℤ, c • (fun i ↦ (a i : ℝ) / N) ≠ fun i ↦ (s i : ℝ) := by
    intro s hs
    refine hca ⟨⟨s 0, ?_⟩, ⟨s 1, ?_⟩⟩
    · have h0 := congrFun hs 0
      have h0' : ((c * a 0 : ℤ) : ℝ) / N = (s 0 : ℝ) := by
        simpa [Pi.smul_apply, zsmul_eq_mul, mul_div_assoc] using h0
      exact_mod_cast (by simpa [div_eq_iff hNr] using h0' :
        ((c * a 0 : ℤ) : ℝ) = (s 0 : ℝ) * N) |>.trans (mul_comm _ _)
    · have h1 := congrFun hs 1
      have h1' : ((c * a 1 : ℤ) : ℝ) / N = (s 1 : ℝ) := by
        simpa [Pi.smul_apply, zsmul_eq_mul, mul_div_assoc] using h1
      exact_mod_cast (by simpa [div_eq_iff hNr] using h1' :
        ((c * a 1 : ℤ) : ℝ) = (s 1 : ℝ) * N) |>.trans (mul_comm _ _)
  rw [smoothedSiegelFunction_smul hc6 _ hcr]
  rw [CongruenceSubgroup.Gamma_mem] at hγ
  obtain ⟨s00, hs00⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 0 0 - 1) N).mp
    (by push_cast; rw [hγ.1, sub_self])
  obtain ⟨s01, hs01⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 0 1) N).mp hγ.2.1
  obtain ⟨s10, hs10⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) N).mp hγ.2.2.1
  obtain ⟨s11, hs11⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 1 - 1) N).mp
    (by push_cast; rw [hγ.2.2.2, sub_self])
  have hvec : (fun i ↦ (a i : ℝ) / N) ᵥ*
        (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
      (fun i ↦ (a i : ℝ) / N) +
        fun i ↦ ((![a 0 * s00 + a 1 * s10, a 0 * s01 + a 1 * s11] : Fin 2 → ℤ) i : ℝ) := by
    ext i
    have h00' : (γ 0 0 : ℝ) = (N : ℝ) * s00 + 1 := by exact_mod_cast eq_add_of_sub_eq hs00
    have h01' : (γ 0 1 : ℝ) = (N : ℝ) * s01 := by exact_mod_cast hs01
    have h10' : (γ 1 0 : ℝ) = (N : ℝ) * s10 := by exact_mod_cast hs10
    have h11' : (γ 1 1 : ℝ) = (N : ℝ) * s11 + 1 := by exact_mod_cast eq_add_of_sub_eq hs11
    fin_cases i <;> dsimp <;>
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
    · rw [h00', h10']; field_simp [hNr]; push_cast; ring
    · rw [h01', h11']; field_simp [hNr]; push_cast; ring
  rw [hvec, smoothedSiegelFunction_add_intCast _ _ _ hcr τ.im_pos]

private lemma not_intCast_smul_left {M : ℕ} [NeZero M] {c a₀ : ℤ}
    (hca : ¬ (M : ℤ) ∣ c * a₀) (s : Fin 2 → ℤ) :
    c • ![(a₀ : ℝ) / M, 0] ≠ fun i ↦ (s i : ℝ) := by
  intro hs
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h0 := congrFun hs 0
  have h0' : ((c * a₀ : ℤ) : ℝ) / M = (s 0 : ℝ) := by
    simpa [Pi.smul_apply, zsmul_eq_mul, mul_div_assoc] using h0
  exact hca ⟨s 0, by
    exact_mod_cast (by simpa [div_eq_iff hM] using h0' :
      ((c * a₀ : ℤ) : ℝ) = (s 0 : ℝ) * M) |>.trans (mul_comm _ _)⟩

private lemma not_intCast_smul_right {N : ℕ} [NeZero N] {c a₁ : ℤ}
    (hca : ¬ (N : ℤ) ∣ c * a₁) (s : Fin 2 → ℤ) :
    c • ![0, (a₁ : ℝ) / N] ≠ fun i ↦ (s i : ℝ) := by
  intro hs
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h1 := congrFun hs 1
  have h1' : ((c * a₁ : ℤ) : ℝ) / N = (s 1 : ℝ) := by
    simpa [Pi.smul_apply, zsmul_eq_mul, mul_div_assoc] using h1
  exact hca ⟨s 1, by
    exact_mod_cast (by simpa [div_eq_iff hN] using h1' :
      ((c * a₁ : ℤ) : ℝ) = (s 1 : ℝ) * N) |>.trans (mul_comm _ _)⟩

/-- Upper-triangular congruence invariance of `{}_c g_{(a₀/M, 0)}` under `GammaUpper1 M` when
`M ∤ c * a₀`. -/
theorem smoothedSiegelFunction_smul_of_mem_GammaUpper1 {M : ℕ} [NeZero M] {c : ℤ}
    (hc6 : IsCoprime c 6) (a₀ : ℤ) (hca : ¬ (M : ℤ) ∣ c * a₀) {γ : SL(2, ℤ)}
    (hγ : γ ∈ GammaUpper1 M) (τ : ℍ) :
    smoothedSiegelFunction c ![(a₀ : ℝ) / M, 0] ↑(γ • τ) =
      smoothedSiegelFunction c ![(a₀ : ℝ) / M, 0] τ := by
  have hcr := not_intCast_smul_left hca
  rw [smoothedSiegelFunction_smul hc6 _ hcr]
  have hup := mem_GammaUpper1_iff_dvd_upperRow.mp hγ
  obtain ⟨s0, hs0⟩ := hup.1
  obtain ⟨s1, hs1⟩ := hup.2
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hvec : ![(a₀ : ℝ) / M, 0] ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
      ![(a₀ : ℝ) / M, 0] + fun i ↦ ((![a₀ * s0, a₀ * s1] : Fin 2 → ℤ) i : ℝ) := by
    ext i
    fin_cases i <;> dsimp
    · have hs0' : (γ 0 0 : ℝ) = (M : ℝ) * s0 + 1 := by exact_mod_cast eq_add_of_sub_eq hs0
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.map_apply]
      rw [hs0']; field_simp [hM]; push_cast; ring
    · have hs1' : (γ 0 1 : ℝ) = (M : ℝ) * s1 := by exact_mod_cast hs1
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.map_apply]
      rw [hs1']; field_simp [hM]; push_cast; ring
  rw [hvec, smoothedSiegelFunction_add_intCast _ _ _ hcr τ.im_pos]

/-- Lower-triangular congruence invariance of `{}_c g_{(0, a₁/N)}` under `Gamma1 N` when
`N ∤ c * a₁`. -/
theorem smoothedSiegelFunction_smul_of_mem_Gamma1 {N : ℕ} [NeZero N] {c : ℤ}
    (hc6 : IsCoprime c 6) (a₁ : ℤ) (hca : ¬ (N : ℤ) ∣ c * a₁) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma1 N) (τ : ℍ) :
    smoothedSiegelFunction c ![0, (a₁ : ℝ) / N] ↑(γ • τ) =
      smoothedSiegelFunction c ![0, (a₁ : ℝ) / N] τ := by
  have hcr := not_intCast_smul_right hca
  rw [smoothedSiegelFunction_smul hc6 _ hcr]
  have hlo := (CongruenceSubgroup.mem_Gamma1_iff_dvd_lowerRow).mp hγ
  obtain ⟨s0, hs0⟩ := hlo.1
  obtain ⟨s1, hs1⟩ := hlo.2
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hvec : ![0, (a₁ : ℝ) / N] ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
      ![0, (a₁ : ℝ) / N] + fun i ↦ ((![a₁ * s0, a₁ * s1] : Fin 2 → ℤ) i : ℝ) := by
    ext i
    fin_cases i <;> dsimp
    · have hs0' : (γ 1 0 : ℝ) = (N : ℝ) * s0 := by exact_mod_cast hs0
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.map_apply, zero_mul, zero_add]
      rw [hs0']; field_simp [hN]; push_cast; ring
    · have hs1' : (γ 1 1 : ℝ) = (N : ℝ) * s1 + 1 := by exact_mod_cast eq_add_of_sub_eq hs1
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.map_apply, zero_mul, zero_add]
      rw [hs1']; field_simp [hN]; push_cast; ring
  rw [hvec, smoothedSiegelFunction_add_intCast _ _ _ hcr τ.im_pos]

/-- Mixed congruence invariance of the horizontal smoothed Siegel function `{}_c g_{(a₀/M, 0)}`
under `GammaMN M N` when `M ∤ c * a₀`. -/
theorem smoothedSiegelFunction_smul_of_mem_GammaMN_left {M N : ℕ} [NeZero M] {c : ℤ}
    (hc6 : IsCoprime c 6) (a₀ : ℤ) (hca : ¬ (M : ℤ) ∣ c * a₀) {γ : SL(2, ℤ)}
    (hγ : γ ∈ GammaMN M N) (τ : ℍ) :
    smoothedSiegelFunction c ![(a₀ : ℝ) / M, 0] ↑(γ • τ) =
      smoothedSiegelFunction c ![(a₀ : ℝ) / M, 0] τ :=
  smoothedSiegelFunction_smul_of_mem_GammaUpper1 hc6 a₀ hca hγ.1 τ

/-- Mixed congruence invariance of the vertical smoothed Siegel function `{}_c g_{(0, a₁/N)}`
under `GammaMN M N` when `N ∤ c * a₁`. -/
theorem smoothedSiegelFunction_smul_of_mem_GammaMN_right {M N : ℕ} [NeZero N] {c : ℤ}
    (hc6 : IsCoprime c 6) (a₁ : ℤ) (hca : ¬ (N : ℤ) ∣ c * a₁) {γ : SL(2, ℤ)}
    (hγ : γ ∈ GammaMN M N) (τ : ℍ) :
    smoothedSiegelFunction c ![0, (a₁ : ℝ) / N] ↑(γ • τ) =
      smoothedSiegelFunction c ![0, (a₁ : ℝ) / N] τ :=
  smoothedSiegelFunction_smul_of_mem_Gamma1 hc6 a₁ hca hγ.2 τ

/-- Inversion formula `{}_c g_r(-1 / τ) = {}_c g_{(r₁, -r₀)}(τ)` for `IsCoprime c 6` and
`c r ∉ ℤ²`. -/
theorem smoothedSiegelFunction_apply_neg_one_div {c : ℤ} (hc6 : IsCoprime c 6)
    (r : Fin 2 → ℝ) (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ))
    {τ : ℂ} (hτ : 0 < τ.im) :
    smoothedSiegelFunction c r (-1 / τ) =
      smoothedSiegelFunction c ![r 1, -r 0] τ := by
  have h1 := TauCeti.ModularForm.siegelFunction_apply_neg_one_div r hτ
  have h2 := TauCeti.ModularForm.siegelFunction_apply_neg_one_div (c • r) hτ
  have hvec2 : ![((c • r) 1), -((c • r) 0)] = c • ![r 1, -r 0] := by
    ext i; fin_cases i <;> simp [zsmul_eq_mul]
  rw [hvec2] at h2
  have hcr_swap : ∀ s : Fin 2 → ℤ, c • ![r 1, -r 0] ≠ fun i ↦ (s i : ℝ) := by
    intro s hs
    refine hcr ![-s 1, s 0] ?_
    ext i
    fin_cases i
    · have h1' := congrFun hs 1
      dsimp at h1' ⊢
      rw [zsmul_eq_mul] at h1' ⊢
      push_cast; linarith
    · exact congrFun hs 0
  have hden : TauCeti.ModularForm.siegelFunction (c • ![r 1, -r 0]) τ ≠ 0 :=
    TauCeti.ModularForm.siegelFunction_ne_zero hcr_swap hτ
  have hcop : Nat.Coprime c.natAbs 6 := Int.isCoprime_iff_nat_coprime.mp hc6
  have h2odd : c.natAbs % 2 = 1 := by
    have h2n : ¬ 2 ∣ c.natAbs := fun h ↦ by
      have := Nat.dvd_gcd h (by norm_num : 2 ∣ 6); rw [hcop] at this; omega
    omega
  have h8 : 4 ∣ c.natAbs ^ 2 - 1 := by
    obtain ⟨m, hm⟩ : ∃ m, c.natAbs = 2 * m + 1 := ⟨c.natAbs / 2, by omega⟩
    rw [hm]
    refine ⟨m * (m + 1), ?_⟩
    have h1le : 1 ≤ (2 * m + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    zify [h1le]; ring
  obtain ⟨k, hk⟩ := h8
  have h1le : 1 ≤ c.natAbs ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hpow : c.natAbs ^ 2 = 4 * k + 1 := by omega
  have hi4 : (-Complex.I) ^ 4 = 1 := by
    calc (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by simp
      _ = 1 := by norm_num
  have hipow : (-Complex.I) ^ (c.natAbs ^ 2) = -Complex.I := by
    rw [hpow, pow_add, pow_mul, hi4, one_pow, one_mul, pow_one]
  rw [smoothedSiegelFunction_def, smoothedSiegelFunction_def, h1, h2, mul_pow, hipow]
  field_simp [neg_ne_zero.mpr Complex.I_ne_zero, hden]

private theorem GammaMN_nonvacuity_witness :
    let γ : SL(2, ℤ) := ⟨!![1, 2; 3, 7], by simp⟩
    γ ∈ GammaMN 2 3 ∧ γ ≠ 1 := by
  intro γ
  refine ⟨(mem_GammaMN_iff).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [mem_GammaUpper1_iff]
    exact ⟨by decide, by decide⟩
  · rw [CongruenceSubgroup.Gamma1_mem]
    exact ⟨by decide, by decide, by decide⟩
  · intro h
    have h01 := congrArg (fun M : SL(2, ℤ) ↦ M 0 1) h
    norm_num [γ] at h01

end PaperLib.NumberTheory.ModularForms
