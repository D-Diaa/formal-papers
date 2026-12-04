/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.DihedralWeightOne
public import PaperLib.NumberTheory.LSeries.NewformLFunctions

import PaperLib.NumberTheory.ExponentialSum.BinaryFormWeyl
import PaperLib.NumberTheory.LSeries.NewformApproxEq
import PaperLib.NumberTheory.ModularForms.CubicDihedralNewform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Critical-Line Weyl Subconvexity for Cubic Dihedral Newforms

Proves the critical-line Weyl-exponent subconvexity bound
`‖L(1 / 2 + i t, f)‖ ≤ C * (1 + |t|) ^ (1 / 3 + ε)` for the weight-`1` dihedral newform
`f = PaperLib.NumberField.cubicDihedralNewform K hdeg hdisc` attached to a negative-discriminant
cubic number field `K`, strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

None (uses `PaperLib.NumberField.cubicDihedralNewform` and
`PaperLib.HeckeRing.GL2.Newform.analyticL`).

## Main results

- `PaperLib.AutomorphicSubconvexity.cubicDihedralNewform_criticalLine_subconvexity`:
  critical-line `1 / 3 + ε` Weyl subconvexity bound for
  `PaperLib.HeckeRing.GL2.Newform.analyticL le_rfl
    (PaperLib.NumberField.cubicDihedralNewform K hdeg hdisc)`.

## References

- E. Hecke, *Zur Theorie der elliptischen Modulfunktionen*,
  Math. Ann. **97** (1927), 210–242, DOI `10.1007/bf01447866`.
- A. Good, *The square mean of Dirichlet series associated with cusp forms*,
  Mathematika **29** (1982), 278–295, DOI `10.1112/s0025579300012377`.
- H. Iwaniec, *Topics in Classical Automorphic Forms*, GSM **17**, AMS (1997),
  DOI `10.1090/gsm/017`.
- H. Iwaniec and E. Kowalski, *Analytic Number Theory*, Colloq. Publ. **53**, AMS (2004),
  DOI `10.1090/coll/053`.
-/

public section

namespace PaperLib.AutomorphicSubconvexity

open Complex Finset MeasureTheory UpperHalfPlane
open PaperLib.ExponentialSum PaperLib.LSeries
open scoped Real

/-! ### Part 1: Lattice Linear Independence, Covering Box, and Dyadic-Shell Weyl Bound -/

private lemma linearIndependent_of_det_ne_zero {ω₁ ω₂ : ℂ}
    (hdet : ω₁.re * ω₂.im - ω₁.im * ω₂.re ≠ 0) :
    LinearIndependent ℝ ![ω₁, ω₂] := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h0 : a 0 • ω₁ + a 1 • ω₂ = 0 := by simpa [Fin.sum_univ_two] using ha
  have hre : a 0 * ω₁.re + a 1 * ω₂.re = 0 := by
    simpa [Complex.real_smul] using congrArg Complex.re h0
  have him : a 0 * ω₁.im + a 1 * ω₂.im = 0 := by
    simpa [Complex.real_smul] using congrArg Complex.im h0
  have ha0 : a 0 = 0 := by
    have : a 0 * (ω₁.re * ω₂.im - ω₁.im * ω₂.re) = 0 := by
      linear_combination ω₂.im * hre - ω₂.re * him
    exact (mul_eq_zero.mp this).resolve_right hdet
  have ha1 : a 1 = 0 := by
    have : a 1 * (ω₁.re * ω₂.im - ω₁.im * ω₂.re) = 0 := by
      linear_combination ω₁.re * him - ω₁.im * hre
    exact (mul_eq_zero.mp this).resolve_right hdet
  fin_cases i
  · exact ha0
  · exact ha1

private lemma exists_lattice_box_cover {ω₁ ω₂ z₀ : ℂ}
    (hdet : ω₁.re * ω₂.im - ω₁.im * ω₂.re ≠ 0) (R : ℝ) :
    ∃ N_lat : ℤ, 0 ≤ N_lat ∧
      ∀ p : ℤ × ℤ, ‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀‖ ^ 2 ≤ 2 * R →
        p.1 ∈ Finset.Icc (-N_lat) N_lat ∧ p.2 ∈ Finset.Icc (-N_lat) N_lat := by
  set D : ℝ := ω₁.re * ω₂.im - ω₁.im * ω₂.re
  have hD_pos : 0 < |D| := abs_pos.mpr hdet
  set B : ℝ := Real.sqrt (2 * R) + ‖z₀‖
  set L : ℝ := max (B * (|ω₂.im| + |ω₂.re|) / |D|) (B * (|ω₁.re| + |ω₁.im|) / |D|)
  refine ⟨(⌈L⌉₊ : ℤ), Int.natCast_nonneg _, fun p hp ↦ ?_⟩
  set w : ℂ := (p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂
  have hnorm_wz : ‖w + z₀‖ ≤ Real.sqrt (2 * R) :=
    (Real.le_sqrt_of_sq_le hp).trans_eq rfl
  have hnorm_w : ‖w‖ ≤ B := by
    have h1 : ‖w‖ ≤ ‖w + z₀‖ + ‖z₀‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le (w + z₀) z₀
    linarith
  have hre_bd : |w.re| ≤ B := (Complex.abs_re_le_norm w).trans hnorm_w
  have him_bd : |w.im| ≤ B := (Complex.abs_im_le_norm w).trans hnorm_w
  have hw_re : w.re = (p.1 : ℝ) * ω₁.re + (p.2 : ℝ) * ω₂.re := by simp [w, Complex.real_smul]
  have hw_im : w.im = (p.1 : ℝ) * ω₁.im + (p.2 : ℝ) * ω₂.im := by simp [w, Complex.real_smul]
  have hp1_eq : (p.1 : ℝ) * D = w.re * ω₂.im - w.im * ω₂.re := by
    dsimp [D]; rw [hw_re, hw_im]; ring
  have hp2_eq : (p.2 : ℝ) * D = ω₁.re * w.im - ω₁.im * w.re := by
    dsimp [D]; rw [hw_re, hw_im]; ring
  have hp1_bd : |(p.1 : ℝ)| ≤ (⌈L⌉₊ : ℝ) := by
    have hmul : |(p.1 : ℝ)| * |D| ≤ B * (|ω₂.im| + |ω₂.re|) := by
      rw [← abs_mul, hp1_eq]
      calc |w.re * ω₂.im - w.im * ω₂.re|
          ≤ |w.re * ω₂.im| + |w.im * ω₂.re| := abs_sub _ _
        _ = |w.re| * |ω₂.im| + |w.im| * |ω₂.re| := by rw [abs_mul, abs_mul]
        _ ≤ B * |ω₂.im| + B * |ω₂.re| := by gcongr
        _ = B * (|ω₂.im| + |ω₂.re|) := by ring
    exact ((le_div_iff₀ hD_pos).mpr hmul).trans ((le_max_left _ _).trans (Nat.le_ceil L))
  have hp2_bd : |(p.2 : ℝ)| ≤ (⌈L⌉₊ : ℝ) := by
    have hmul : |(p.2 : ℝ)| * |D| ≤ B * (|ω₁.re| + |ω₁.im|) := by
      rw [← abs_mul, hp2_eq]
      calc |ω₁.re * w.im - ω₁.im * w.re|
          ≤ |ω₁.re * w.im| + |ω₁.im * w.re| := abs_sub _ _
        _ = |ω₁.re| * |w.im| + |ω₁.im| * |w.re| := by rw [abs_mul, abs_mul]
        _ ≤ |ω₁.re| * B + |ω₁.im| * B := by gcongr
        _ = B * (|ω₁.re| + |ω₁.im|) := by ring
    exact ((le_div_iff₀ hD_pos).mpr hmul).trans ((le_max_right _ _).trans (Nat.le_ceil L))
  have h1 : -((⌈L⌉₊ : ℤ) : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ ((⌈L⌉₊ : ℤ) : ℝ) := by
    simpa [Int.cast_natCast] using abs_le.mp hp1_bd
  have h2 : -((⌈L⌉₊ : ℤ) : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ ((⌈L⌉₊ : ℤ) : ℝ) := by
    simpa [Int.cast_natCast] using abs_le.mp hp2_bd
  exact ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩,
    Finset.mem_Icc.mpr ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩⟩

private lemma nat_cpow_neg_add_I_eq {k : ℕ} (hk : 1 ≤ k) (σ τ R : ℝ) (hR : 0 < R) :
    (k : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) =
      ((R ^ (-σ) : ℝ) : ℂ) * ((((k : ℝ) / R) ^ (-σ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hk_ne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hk_pos.le]
  have hexp : (Real.log (k : ℝ) : ℂ) * -((σ : ℂ) + (τ : ℂ) * Complex.I) =
      ((Real.log (k : ℝ) * (-σ) : ℝ) : ℂ) +
        (-Complex.I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ)) := by push_cast; ring
  rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hk_pos]
  congr 1
  rw [← Complex.ofReal_mul, ← Real.mul_rpow hR.le (div_nonneg hk_pos.le hR.le),
    mul_div_cancel₀ _ hR.ne']

private lemma single_coset_dyadicShell_sum_eq {ω₁ ω₂ z₀ : ℂ}
    (hint : ∀ p : ℤ × ℤ, ∃ k : ℕ, ‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀‖ ^ 2 = (k : ℝ))
    {σ τ R : ℝ} (hR : 0 < R) {N_hi : ℕ} (hN_hi : 2 * R ≤ (N_hi : ℝ))
    {N_lat : ℤ}
    (hcover : ∀ p : ℤ × ℤ, ‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀‖ ^ 2 ≤ 2 * R →
      p.1 ∈ Finset.Icc (-N_lat) N_lat ∧ p.2 ∈ Finset.Icc (-N_lat) N_lat) :
    ∑ n ∈ Finset.Icc 1 N_hi,
        (dyadicShell ((n : ℝ) / R) : ℂ) *
          ((Set.ncard {p : ℤ × ℤ |
            ‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀‖ ^ 2 = (n : ℝ)} : ℕ) : ℂ) *
          (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) =
      ((R ^ (-σ) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (-N_lat) N_lat, ∑ n ∈ Finset.Icc (-N_lat) N_lat,
          ((dyadicShell (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 / R) *
            (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 / R) ^ (-σ) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (τ : ℂ) *
              (Real.log (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2) : ℂ)) := by
  classical
  let Q : ℤ × ℤ → ℝ := fun p ↦ ‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀‖ ^ 2
  let Box : Finset (ℤ × ℤ) := Finset.Icc (-N_lat) N_lat ×ˢ Finset.Icc (-N_lat) N_lat
  have h1 : ∀ n ∈ Finset.Icc 1 N_hi,
      (dyadicShell ((n : ℝ) / R) : ℂ) * ((Set.ncard {p : ℤ × ℤ | Q p = (n : ℝ)} : ℕ) : ℂ) *
        (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) =
      ∑ p ∈ Box, if Q p = (n : ℝ) then
        (dyadicShell ((n : ℝ) / R) : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))
      else 0 := fun n _ ↦ by
    by_cases hn2 : 2 * R ≤ (n : ℝ)
    · have h0 : dyadicShell ((n : ℝ) / R) = 0 :=
        dyadicShell_eq_zero_of_two_le ((le_div_iff₀ hR).mpr hn2)
      simp [h0]
    · have hset : {p : ℤ × ℤ | Q p = (n : ℝ)} =
          ((Box.filter fun p ↦ Q p = (n : ℝ)) : Set (ℤ × ℤ)) := by
        ext p
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Box, Finset.mem_product]
        constructor
        · intro hp
          exact ⟨hcover p (by change Q p ≤ 2 * R; rw [hp]; exact le_of_not_ge hn2), hp⟩
        · exact fun h ↦ h.2
      rw [hset, Set.ncard_coe_finset, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [show ∑ m ∈ Finset.Icc (-N_lat) N_lat, ∑ n ∈ Finset.Icc (-N_lat) N_lat,
        ((dyadicShell (Q (m, n) / R) * (Q (m, n) / R) ^ (-σ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (Q (m, n)) : ℂ)) =
      ∑ p ∈ Box, ((dyadicShell (Q p / R) * (Q p / R) ^ (-σ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (Q p) : ℂ)) from
    (Finset.sum_product (Finset.Icc (-N_lat) N_lat) (Finset.Icc (-N_lat) N_lat)
      (fun p : ℤ × ℤ ↦ ((dyadicShell (Q p / R) * (Q p / R) ^ (-σ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (Q p) : ℂ)))).symm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  obtain ⟨k, hk⟩ := hint p
  change Q p = (k : ℝ) at hk
  by_cases hk0 : k = 0
  · have hQp0 : Q p = 0 := by rw [hk, hk0, Nat.cast_zero]
    have hLHS : ∑ n ∈ Finset.Icc 1 N_hi,
        (if Q p = (n : ℝ) then
          (dyadicShell ((n : ℝ) / R) : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))
        else 0) = 0 := Finset.sum_eq_zero fun n hn ↦ by
      rw [hQp0, ite_eq_right_iff]
      intro h0
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hn).1
      linarith
    have hdy0 : dyadicShell (Q p / R) = 0 := by
      rw [hQp0, zero_div]
      exact dyadicShell_eq_zero_of_le_half (by norm_num)
    rw [hLHS, hdy0]; simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    by_cases hkhi : k ≤ N_hi
    · have hkmem : k ∈ Finset.Icc 1 N_hi := Finset.mem_Icc.mpr ⟨hk1, hkhi⟩
      have hLHS : ∑ n ∈ Finset.Icc 1 N_hi,
          (if Q p = (n : ℝ) then
            (dyadicShell ((n : ℝ) / R) : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))
          else 0) =
          (dyadicShell ((k : ℝ) / R) : ℂ) * (k : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
        rw [Finset.sum_eq_single k]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
        · intro n _ hnk
          rw [hk, ite_eq_right_iff]
          intro hEq
          exact absurd (Nat.cast_injective hEq.symm) hnk
        · intro hnot; exact absurd hkmem hnot
      rw [hLHS, hk, nat_cpow_neg_add_I_eq hk1 σ τ R hR, Complex.ofReal_mul]
      ring
    · have hLHS : ∑ n ∈ Finset.Icc 1 N_hi,
          (if Q p = (n : ℝ) then
            (dyadicShell ((n : ℝ) / R) : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))
          else 0) = 0 := Finset.sum_eq_zero fun n hn ↦ by
        rw [hk, ite_eq_right_iff]
        intro hEq
        have hkn : k = n := Nat.cast_injective hEq
        have := (Finset.mem_Icc.mp hn).2
        omega
      have h2R : 2 ≤ Q p / R := by
        rw [hk, le_div_iff₀ hR]
        have : (N_hi : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (not_le.mp hkhi)
        linarith
      rw [hLHS, dyadicShell_eq_zero_of_two_le h2R]; simp

private lemma exists_cubicDihedralNewform_dyadicShell_weyl_bound (K : Type*) [Field K]
    [NumberField K] (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) :
    have : NeZero (NumberField.discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr hdisc.ne⟩
    ∃ C_weyl T₀ : ℝ, 0 < C_weyl ∧ 1 ≤ T₀ ∧
      ∀ (σ : ℝ), 0 ≤ σ → σ ≤ 2 → ∀ (τ R : ℝ), T₀ ≤ |τ| → 1 ≤ R →
        R ≤ 2 * |τ| ^ ((4 : ℝ) / 3) → ∀ N_hi : ℕ, 2 * R ≤ (N_hi : ℝ) →
          ‖∑ n ∈ Finset.Icc 1 N_hi, (dyadicShell ((n : ℝ) / R) : ℂ) *
            normCoeff (PaperLib.NumberField.cubicDihedralNewform K hdeg hdisc) n *
            (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ ≤
          C_weyl * R ^ (1 / 2 - σ) * |τ| ^ ((1 : ℝ) / 3) := by
  let _ : NeZero (NumberField.discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr hdisc.ne⟩
  set f := PaperLib.NumberField.cubicDihedralNewform K hdeg hdisc
  have hf_zeta : ∀ n : ℕ, 1 ≤ n →
      (TauCeti.dedekindZetaCoeff K n : ℂ) =
        ∑ d ∈ n.divisors, (qExpansion 1 f.toCuspForm).coeff d := fun n hn ↦
    PaperLib.NumberField.dedekindZetaCoeff_eq_sum_divisors_cubicDihedralNewform K hdeg hdisc hn
  obtain ⟨m, c, ω₁, ω₂, z₀, hdet, hint, hdecomp⟩ :=
    PaperLib.ModularForm.exists_complexLattice_decomp_of_cubic_dihedral_newform K hdeg hdisc f
      hf_zeta
  have hex : ∀ i : Fin m, ∃ C_i T_i : ℝ, 0 < C_i ∧ 1 ≤ T_i ∧
      ∀ (σ : ℝ), 0 ≤ σ → σ ≤ 2 → ∀ (τ R : ℝ), T_i ≤ |τ| → 1 ≤ R →
        R ≤ 2 * |τ| ^ ((4 : ℝ) / 3) →
        ∀ M₁ M₂ N₁ N₂ : ℤ,
          (∀ a b : ℤ, ‖(a : ℝ) • ω₁ i + (b : ℝ) • ω₂ i + z₀ i‖ ^ 2 ≤ 2 * R →
            a ∈ Finset.Icc M₁ M₂ ∧ b ∈ Finset.Icc N₁ N₂) →
          ‖∑ a ∈ Finset.Icc M₁ M₂, ∑ b ∈ Finset.Icc N₁ N₂,
              ((dyadicShell (‖(a : ℝ) • ω₁ i + (b : ℝ) • ω₂ i + z₀ i‖ ^ 2 / R) *
                (‖(a : ℝ) • ω₁ i + (b : ℝ) • ω₂ i + z₀ i‖ ^ 2 / R) ^ (-σ) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (τ : ℂ) *
                  (Real.log (‖(a : ℝ) • ω₁ i + (b : ℝ) • ω₂ i + z₀ i‖ ^ 2) : ℂ))‖ ≤
            C_i * Real.sqrt R * |τ| ^ ((1 : ℝ) / 3) := fun i ↦
    norm_binaryQuadForm_dyadicShell_rpow_log_expSum_le (linearIndependent_of_det_ne_zero (hdet i))
  choose C_i T_i hCi_pos hTi_ge hweyl_i using hex
  let C_weyl : ℝ := 1 + ∑ i : Fin m, ‖c i‖ * C_i i
  let T₀ : ℝ := 1 + ∑ i : Fin m, T_i i
  have hC_pos : 0 < C_weyl :=
    add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (hCi_pos i).le)
  have hT_ge : 1 ≤ T₀ :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ by linarith [hTi_ge i])
  refine ⟨C_weyl, T₀, hC_pos, hT_ge, fun σ hσ0 hσ2 τ R hτ hR hR_ub N_hi hN_hi ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  have hsplit : ∑ n ∈ Finset.Icc 1 N_hi,
      (dyadicShell ((n : ℝ) / R) : ℂ) * normCoeff f n *
        (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) =
      ∑ i : Fin m, c i * ∑ n ∈ Finset.Icc 1 N_hi,
        (dyadicShell ((n : ℝ) / R) : ℂ) *
          ((Set.ncard {p : ℤ × ℤ |
            ‖(p.1 : ℝ) • ω₁ i + (p.2 : ℝ) • ω₂ i + z₀ i‖ ^ 2 = (n : ℝ)} : ℕ) : ℂ) *
          (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
    have hterm : ∀ n ∈ Finset.Icc 1 N_hi,
        (dyadicShell ((n : ℝ) / R) : ℂ) * normCoeff f n *
          (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) =
        ∑ i : Fin m, c i * ((dyadicShell ((n : ℝ) / R) : ℂ) *
          ((Set.ncard {p : ℤ × ℤ |
            ‖(p.1 : ℝ) • ω₁ i + (p.2 : ℝ) • ω₂ i + z₀ i‖ ^ 2 = (n : ℝ)} : ℕ) : ℂ) *
          (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) := fun n hn ↦ by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [normCoeff_of_weight_eq_one f hn1, hdecomp n hn1,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hset : {p : ℤ × ℤ | ‖(p.1 : ℂ) * ω₁ i + (p.2 : ℂ) * ω₂ i + z₀ i‖ ^ 2 = (n : ℝ)} =
          {p : ℤ × ℤ | ‖(p.1 : ℝ) • ω₁ i + (p.2 : ℝ) • ω₂ i + z₀ i‖ ^ 2 = (n : ℝ)} := by
        ext p; simp [Complex.real_smul]
      rw [hset]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsplit]
  refine (norm_sum_le _ _).trans ?_
  have hi_bd : ∀ i : Fin m,
      ‖c i * ∑ n ∈ Finset.Icc 1 N_hi, (dyadicShell ((n : ℝ) / R) : ℂ) *
        ((Set.ncard {p : ℤ × ℤ |
          ‖(p.1 : ℝ) • ω₁ i + (p.2 : ℝ) • ω₂ i + z₀ i‖ ^ 2 = (n : ℝ)} : ℕ) : ℂ) *
        (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ ≤
      (‖c i‖ * C_i i) * R ^ (1 / 2 - σ) * |τ| ^ ((1 : ℝ) / 3) := fun i ↦ by
    obtain ⟨N_lat, _, hcover⟩ := exists_lattice_box_cover (hdet i) R
    have hint_i : ∀ p : ℤ × ℤ, ∃ k : ℕ,
        ‖(p.1 : ℝ) • ω₁ i + (p.2 : ℝ) • ω₂ i + z₀ i‖ ^ 2 = (k : ℝ) := fun p ↦ by
      simpa [Complex.real_smul] using hint i p
    rw [single_coset_dyadicShell_sum_eq hint_i hR_pos hN_hi hcover, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hR_pos.le _)]
    have hTi_le : T_i i ≤ |τ| := by
      have : T_i i ≤ ∑ j : Fin m, T_i j :=
        Finset.single_le_sum (fun j _ ↦ by linarith [hTi_ge j]) (Finset.mem_univ i)
      linarith
    have hbd := hweyl_i i σ hσ0 hσ2 τ R hTi_le hR hR_ub (-N_lat) N_lat (-N_lat) N_lat
      (fun a b hab ↦ hcover (a, b) hab)
    have hRpow : R ^ (-σ) * Real.sqrt R = R ^ (1 / 2 - σ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hR_pos]; congr 1; ring
    calc ‖c i‖ * (R ^ (-σ) * ‖_‖)
        ≤ ‖c i‖ * (R ^ (-σ) * (C_i i * Real.sqrt R * |τ| ^ ((1 : ℝ) / 3))) := by gcongr
      _ = (‖c i‖ * C_i i) * (R ^ (-σ) * Real.sqrt R) * |τ| ^ ((1 : ℝ) / 3) := by ring
      _ = (‖c i‖ * C_i i) * R ^ (1 / 2 - σ) * |τ| ^ ((1 : ℝ) / 3) := by rw [hRpow]
  calc ∑ i : Fin m, ‖c i * _‖
      ≤ ∑ i : Fin m, (‖c i‖ * C_i i) * R ^ (1 / 2 - σ) * |τ| ^ ((1 : ℝ) / 3) :=
        Finset.sum_le_sum fun i _ ↦ hi_bd i
    _ = (∑ i : Fin m, ‖c i‖ * C_i i) * R ^ (1 / 2 - σ) * |τ| ^ ((1 : ℝ) / 3) := by
        simp_rw [← Finset.sum_mul]
    _ ≤ C_weyl * R ^ (1 / 2 - σ) * |τ| ^ ((1 : ℝ) / 3) := by
        gcongr
        dsimp [C_weyl]; linarith

/-! ### Part 2: Geometric Sums, Smooth Tail Decay, and Smooth Head/Tail Weyl Bounds -/

private lemma sum_range_succ_geom_le {r : ℝ} (hr : 1 < r) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), r ^ j ≤ (r / (r - 1)) * r ^ J := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  induction J with
  | zero =>
    simp only [Nat.reduceAdd, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
    exact (one_le_div hr1).mpr (by linarith)
  | succ k ih =>
    rw [Finset.sum_range_succ]
    calc (∑ j ∈ Finset.range (k + 1), r ^ j) + r ^ (k + 1)
        ≤ (r / (r - 1)) * r ^ k + r ^ (k + 1) := by gcongr
      _ = (r / (r - 1)) * r ^ (k + 1) := by
          rw [pow_succ]; field_simp [hr1.ne']; ring

private lemma sum_Ico_inv_two_pow_le (J J_hi : ℕ) (hJ : J ≤ J_hi) :
    ∑ j ∈ Finset.Ico (J + 1) (J_hi + 1), ((2 : ℝ) ^ j)⁻¹ ≤ ((2 : ℝ) ^ J)⁻¹ := by
  induction J_hi, hJ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have hsplit : ∑ j ∈ Finset.Ico (J + 1) (k + 1), ((2 : ℝ) ^ j)⁻¹ + ((2 : ℝ) ^ (k + 1))⁻¹ ≤
        ((2 : ℝ) ^ J)⁻¹ := by
      have hgeom : ∑ j ∈ Finset.Ico (J + 1) (k + 2), ((2 : ℝ) ^ j)⁻¹ =
          ((2 : ℝ) ^ J)⁻¹ - ((2 : ℝ) ^ (k + 1))⁻¹ := by
        clear ih
        induction k, hk using Nat.le_induction with
        | base =>
          rw [Nat.Ico_succ_singleton, Finset.sum_singleton, pow_succ]
          field_simp; ring
        | succ m hm ihm =>
          rw [Finset.sum_Ico_succ_top (by omega), ihm, pow_succ (2 : ℝ) (m + 1)]
          field_simp; ring
      rw [← Finset.sum_Ico_succ_top (by omega), hgeom]
      linarith [inv_nonneg.mpr (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (k + 1))]
    exact hsplit

private lemma norm_smoothHeadL_pow_two_le_weyl {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {C_weyl T₀ : ℝ}
    (hweyl : ∀ (σ : ℝ), 0 ≤ σ → σ ≤ 2 → ∀ (τ R : ℝ), T₀ ≤ |τ| → 1 ≤ R →
      R ≤ 2 * |τ| ^ ((4 : ℝ) / 3) → ∀ N_hi : ℕ, 2 * R ≤ (N_hi : ℝ) →
        ‖∑ n ∈ Finset.Icc 1 N_hi, (dyadicShell ((n : ℝ) / R) : ℂ) * normCoeff f n *
          (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ ≤
        C_weyl * R ^ (1 / 2 - σ) * |τ| ^ ((1 : ℝ) / 3))
    {σ τ : ℝ} (hσ0 : 0 ≤ σ) (hσ2 : σ ≤ 2) (hτ : T₀ ≤ |τ|)
    {J : ℕ} (hJ_ub : ((2 ^ J : ℕ) : ℝ) ≤ 2 * |τ| ^ ((4 : ℝ) / 3)) :
    ‖smoothHeadL f (2 ^ J) ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
      C_weyl * (∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ (1 / 2 - σ)) ^ j) *
        |τ| ^ ((1 : ℝ) / 3) := by
  rw [smoothHeadL_pow_two_eq_sum_dyadicShell]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range (J + 1), ‖∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (J + 1)), _‖
      ≤ ∑ j ∈ Finset.range (J + 1),
          C_weyl * ((2 : ℝ) ^ j) ^ (1 / 2 - σ) * |τ| ^ ((1 : ℝ) / 3) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hRj : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hRj_ub : (2 : ℝ) ^ j ≤ 2 * |τ| ^ ((4 : ℝ) / 3) :=
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjJ).trans (by simpa using hJ_ub)
        have h2Rj : 2 * (2 : ℝ) ^ j ≤ ((2 ^ (J + 1) : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ']
          gcongr; norm_num
        exact hweyl σ hσ0 hσ2 τ ((2 : ℝ) ^ j) hτ hRj hRj_ub (2 ^ (J + 1)) h2Rj
    _ = C_weyl * (∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ (1 / 2 - σ)) ^ j) *
          |τ| ^ ((1 : ℝ) / 3) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpow : ((2 : ℝ) ^ j) ^ (1 / 2 - σ) = ((2 : ℝ) ^ (1 / 2 - σ)) ^ j := by
          rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 - σ)) j, ← Real.rpow_mul zero_le_two, mul_comm]
        rw [hpow]

private lemma smoothTailL_sub_pow_two_eq_sum_dyadicShell {N : ℕ} [NeZero N] {k : ℕ}
    (hk : 1 ≤ k) (f : HeckeRing.GL2.Newform N (k : ℤ))
    {J J_hi : ℕ} (hJ : J ≤ J_hi) {z : ℂ} (hz : 1 < z.re) :
    smoothTailL f (2 ^ J) z =
      (∑ j ∈ Finset.Ico (J + 1) (J_hi + 1),
        ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (J_hi + 1)),
          (dyadicShell ((n : ℝ) / (2 : ℝ) ^ j) : ℂ) * normCoeff f n * (n : ℂ) ^ (-z)) +
      smoothTailL f (2 ^ J_hi) z := by
  have h1 := L_an_eq_smoothHeadL_add_smoothTailL hk f (M := 2 ^ J) (Nat.one_le_two_pow) hz
  have h2 := L_an_eq_smoothHeadL_add_smoothTailL hk f (M := 2 ^ J_hi) (Nat.one_le_two_pow) hz
  have hdiff : smoothTailL f (2 ^ J) z =
      (smoothHeadL f (2 ^ J_hi) z - smoothHeadL f (2 ^ J) z) + smoothTailL f (2 ^ J_hi) z := by
    linear_combination h1.symm.trans h2
  rw [hdiff]; congr 1
  rw [smoothHeadL_pow_two_eq_sum_dyadicShell f J_hi z,
    smoothHeadL_pow_two_eq_sum_dyadicShell f J z,
    ← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hJ 1)]
  have hext : ∑ j ∈ Finset.range (J + 1),
      ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (J_hi + 1)),
        (dyadicShell ((n : ℝ) / (2 : ℝ) ^ j) : ℂ) * normCoeff f n * (n : ℂ) ^ (-z) =
      ∑ j ∈ Finset.range (J + 1),
      ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (J + 1)),
        (dyadicShell ((n : ℝ) / (2 : ℝ) ^ j) : ℂ) * normCoeff f n * (n : ℂ) ^ (-z) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.pow_le_pow_right (by norm_num)
      (Nat.add_le_add_right hJ 1))) fun n hn hnot ↦ ?_).symm
    have hn_gt : 2 ^ (J + 1) < n := by
      simp only [Finset.mem_Icc] at hn hnot; omega
    have h2j : 2 ≤ (n : ℝ) / (2 : ℝ) ^ j := by
      rw [le_div_iff₀ (pow_pos zero_lt_two j)]
      have h1 : 2 * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (J + 1) := by
        rw [pow_succ']; gcongr; norm_num
      have h2 : (2 : ℝ) ^ (J + 1) < (n : ℝ) := by exact_mod_cast hn_gt
      linarith
    simp [dyadicShell_eq_zero_of_two_le h2j]
  rw [hext, add_sub_cancel_left]

private lemma norm_smoothTailL_three_half_le_rpow {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {C_rs : ℝ} (hC_rs : 0 < C_rs)
    (hsum1 : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ≤ C_rs * (M : ℝ))
    {M : ℕ} (hM : 1 ≤ M) {z : ℂ} (hz : z.re = 3 / 2) :
    ‖smoothTailL f M z‖ ≤ 8 * C_rs * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsn := summable_normCoeff_mul_cpow f (s := (3 / 2 : ℂ)) (by norm_num)
  let g : ℕ → ℝ := fun n ↦ if M < n then ‖normCoeff f n‖ * (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0
  have hdom : ∀ n : ℕ,
      ‖if M < n then (smoothRamp ((n : ℝ) / M - 1) : ℂ) * normCoeff f n * (n : ℂ) ^ (-z)
        else 0‖ ≤ g n := fun n ↦ by
    dsimp only [g]; split_ifs with hMn
    · have hn1 : 1 ≤ n := by omega
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (smoothRamp_nonneg _), norm_nat_cpow_eq hn1, Complex.neg_re, hz]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (smoothRamp_le_one _))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · simp
  have hg_le : ∀ n : ℕ, g n ≤ ‖normCoeff f n * (n : ℂ) ^ (-(3 / 2 : ℂ))‖ := fun n ↦ by
    dsimp only [g]; split_ifs with hMn
    · rw [norm_mul, norm_nat_cpow_eq (by omega)]; simp
    · exact norm_nonneg _
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n ↦ by
    dsimp only [g]; split_ifs <;> positivity
  have hterm_summable : Summable (fun n : ℕ ↦
      ‖if M < n then (smoothRamp ((n : ℝ) / M - 1) : ℂ) * normCoeff f n * (n : ℂ) ^ (-z)
        else 0‖) :=
    hsn.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ (hdom n).trans (hg_le n)
  have hg_summable : Summable g := hsn.of_nonneg_of_le hg_nn hg_le
  refine (norm_tsum_le_tsum_norm hterm_summable).trans
    ((hterm_summable.tsum_le_tsum hdom hg_summable).trans ?_)
  refine Real.tsum_le_of_sum_range_le hg_nn fun L ↦ ?_
  have hL_le : L ≤ 2 ^ L * M := by
    have h1 : L ≤ 2 ^ L := Nat.le_of_lt Nat.lt_two_pow_self
    exact h1.trans (Nat.le_mul_of_pos_right _ hM)
  have hsub : ∑ n ∈ Finset.range L, g n ≤ ∑ n ∈ Finset.Ioc M (2 ^ L * M), g n := by
    have hfilt : ∑ n ∈ Finset.range L, g n =
        ∑ n ∈ (Finset.range L).filter (fun n ↦ M < n), g n := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [g]; split_ifs <;> rfl
    rw [hfilt]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) (fun _ _ _ ↦ hg_nn _)
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    exact Finset.mem_Ioc.mpr ⟨hn.2, by omega⟩
  have hdyad_eq : ∑ n ∈ Finset.Ioc M (2 ^ L * M), g n =
      ∑ j ∈ Finset.range L, ∑ n ∈ Finset.Ioc (2 ^ j * M) (2 ^ (j + 1) * M), g n := by
    clear hL_le hsub
    induction L with
    | zero => simp
    | succ K ih =>
      have hsplit_set : Finset.Ioc M (2 ^ (K + 1) * M) =
          Finset.Ioc M (2 ^ K * M) ∪ Finset.Ioc (2 ^ K * M) (2 ^ (K + 1) * M) := by
        ext n; simp only [Finset.mem_union, Finset.mem_Ioc]
        have : M ≤ 2 ^ K * M := Nat.le_mul_of_pos_left M (pow_pos (by norm_num : 0 < 2) K)
        have : 2 ^ K * M ≤ 2 ^ (K + 1) * M :=
          Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by omega) (Nat.le_succ K))
        omega
      have hdisj : Disjoint (Finset.Ioc M (2 ^ K * M))
          (Finset.Ioc (2 ^ K * M) (2 ^ (K + 1) * M)) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_Ioc] at h1 h2; omega
      rw [hsplit_set, Finset.sum_union hdisj, ih, Finset.sum_range_succ]
  have hblock : ∀ j : ℕ, ∑ n ∈ Finset.Ioc (2 ^ j * M) (2 ^ (j + 1) * M), g n ≤
      2 * C_rs * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt 2)⁻¹ ^ j := fun j ↦ by
    have hlow_pos : (0 : ℝ) < (2 : ℝ) ^ j * (M : ℝ) := by positivity
    have hle1 : ∑ n ∈ Finset.Ioc (2 ^ j * M) (2 ^ (j + 1) * M), g n ≤
        (∑ n ∈ Finset.Ioc (2 ^ j * M) (2 ^ (j + 1) * M), ‖normCoeff f n‖) *
          ((2 : ℝ) ^ j * (M : ℝ)) ^ (-(3 / 2 : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn_lo : 2 ^ j * M < n := (Finset.mem_Ioc.mp hn).1
      have hMn : M < n :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left M (pow_pos (by norm_num : 0 < 2) j)) hn_lo
      dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hMn h]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact Real.rpow_le_rpow_of_nonpos hlow_pos (by exact_mod_cast hn_lo.le) (by norm_num)
    have hle2 : ∑ n ∈ Finset.Ioc (2 ^ j * M) (2 ^ (j + 1) * M), ‖normCoeff f n‖ ≤
        C_rs * ((2 ^ (j + 1) * M : ℕ) : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_)
        (fun _ _ _ ↦ norm_nonneg _)).trans
        (hsum1 (2 ^ (j + 1) * M) (Nat.mul_pos (pow_pos (by norm_num : 0 < 2) _) hM))
      simp only [Finset.mem_Ioc] at hn
      exact Finset.mem_Icc.mpr ⟨by omega, hn.2⟩
    refine hle1.trans ((mul_le_mul_of_nonneg_right hle2 (by positivity)).trans_eq ?_)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ,
      Real.mul_rpow (pow_nonneg zero_le_two j) hM_pos.le]
    have hM_exp : (M : ℝ) * (M : ℝ) ^ (-(3 / 2 : ℝ)) = (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (M : ℝ)]
      rw [← Real.rpow_add hM_pos]; norm_num
    have h2_exp : (2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ (-(3 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ ^ j := by
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add zero_lt_two, Real.sqrt_eq_rpow, ← Real.rpow_neg zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) j, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    calc C_rs * ((2 : ℝ) ^ j * 2 * (M : ℝ)) *
            (((2 : ℝ) ^ j) ^ (-(3 / 2 : ℝ)) * (M : ℝ) ^ (-(3 / 2 : ℝ)))
        = 2 * C_rs * ((M : ℝ) * (M : ℝ) ^ (-(3 / 2 : ℝ))) *
            ((2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ (-(3 / 2 : ℝ))) := by ring
      _ = 2 * C_rs * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt 2)⁻¹ ^ j := by
          rw [hM_exp, h2_exp]
  have hgeom : ∑ j ∈ Finset.range L, (Real.sqrt 2)⁻¹ ^ j ≤ 4 := by
    have hr_lt : (Real.sqrt 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one]; norm_num)
    have hdenom : (1 : ℝ) / 4 ≤ 1 - (Real.sqrt 2)⁻¹ := by
      have hsq : (1 : ℝ) ≤ (Real.sqrt 2) * (3 / 4) := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hinv : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
        rw [inv_le_comm₀ (Real.sqrt_pos.mpr zero_lt_two) (by norm_num)]
        nlinarith
      linarith
    rw [geom_sum_eq hr_lt.ne]
    have hnum : 1 - (Real.sqrt 2)⁻¹ ^ L ≤ 1 := by
      linarith [pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)) L]
    have h1 : ((Real.sqrt 2)⁻¹ ^ L - 1) / ((Real.sqrt 2)⁻¹ - 1) =
        (1 - (Real.sqrt 2)⁻¹ ^ L) / (1 - (Real.sqrt 2)⁻¹) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [h1]
    calc (1 - (Real.sqrt 2)⁻¹ ^ L) / (1 - (Real.sqrt 2)⁻¹)
        ≤ 1 / (1 / 4) := div_le_div₀ zero_le_one hnum (by norm_num) hdenom
      _ = 4 := by norm_num
  calc ∑ n ∈ Finset.range L, g n
      ≤ ∑ j ∈ Finset.range L, ∑ n ∈ Finset.Ioc (2 ^ j * M) (2 ^ (j + 1) * M), g n :=
        hsub.trans_eq hdyad_eq
    _ ≤ ∑ j ∈ Finset.range L,
          2 * C_rs * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt 2)⁻¹ ^ j :=
        Finset.sum_le_sum fun j _ ↦ hblock j
    _ = 2 * C_rs * (M : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ j ∈ Finset.range L, (Real.sqrt 2)⁻¹ ^ j :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * C_rs * (M : ℝ) ^ (-(1 / 2 : ℝ)) * 4 := by gcongr
    _ = 8 * C_rs * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by ring

/-! ### Part 3: Elementary Real Inequalities for Gaussian Tails and Dyadic Parameters -/

private lemma exp_neg_sq_div_eight_le {t : ℝ} (ht : 1 ≤ |t|) :
    |t| ^ 2 * Real.exp (-(t ^ 2 / 8)) ≤ 8 := by
  have h1 : t ^ 2 / 8 ≤ Real.exp (t ^ 2 / 8) := by
    linarith [Real.add_one_le_exp (t ^ 2 / 8)]
  have h2 : Real.exp (-(t ^ 2 / 8)) = (Real.exp (t ^ 2 / 8))⁻¹ := Real.exp_neg _
  rw [h2, sq_abs]
  have ht0 : t ≠ 0 := abs_pos.mp (by linarith)
  calc t ^ 2 * (Real.exp (t ^ 2 / 8))⁻¹
      ≤ t ^ 2 * (t ^ 2 / 8)⁻¹ := by gcongr
    _ = 8 := by field_simp [ht0]

private lemma one_add_sq_mul_exp_neg_sq_le (y : ℝ) :
    (1 + y ^ 2) * Real.exp (-(y ^ 2)) ≤ 4 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
  have h1 : 1 + y ^ 2 ≤ 4 * Real.exp (y ^ 2 / 4) := by
    linarith [Real.add_one_le_exp (y ^ 2 / 4), sq_nonneg y]
  have h2 : Real.exp (y ^ 2 / 4) * Real.exp (-(y ^ 2)) ≤ Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
  calc (1 + y ^ 2) * Real.exp (-(y ^ 2))
      ≤ (4 * Real.exp (y ^ 2 / 4)) * Real.exp (-(y ^ 2)) := by gcongr
    _ = 4 * (Real.exp (y ^ 2 / 4) * Real.exp (-(y ^ 2))) := by ring
    _ ≤ 4 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by gcongr

private lemma norm_integral_le_const_mul_gaussian {F : ℝ → ℂ} {A : ℝ}
    (hF : ∀ y : ℝ, ‖F y‖ ≤ A * Real.exp (-(1 / 4 : ℝ) * y ^ 2)) :
    ‖∫ y : ℝ, F y‖ ≤ A * Real.sqrt (4 * Real.pi) := by
  have hint : Integrable (fun y : ℝ ↦ A * Real.exp (-(1 / 4 : ℝ) * y ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num)).const_mul A
  refine (MeasureTheory.norm_integral_le_integral_norm F).trans ?_
  refine (MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    hint (Filter.Eventually.of_forall hF)).trans_eq ?_
  rw [MeasureTheory.integral_const_mul, integral_gaussian (1 / 4 : ℝ)]
  congr 2; ring

private lemma two_mul_le_half_rpow_four_thirds {t : ℝ} (ht : 256 ≤ |t|) :
    2 * |t| ≤ (|t| / 2) ^ ((4 : ℝ) / 3) := by
  have h1 : (4 : ℝ) ≤ (|t| / 2) ^ ((1 : ℝ) / 3) := by
    have h64 : (4 : ℝ) ^ (3 : ℕ) ≤ |t| / 2 := by linarith
    have := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (3 : ℕ)) h64
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast (4 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)] at this
    simpa [show (3 : ℕ) * ((1 : ℝ) / 3) = 1 by norm_num] using this
  have h43 : (|t| / 2) ^ ((4 : ℝ) / 3) = (|t| / 2) * (|t| / 2) ^ ((1 : ℝ) / 3) := by
    rw [show ((4 : ℝ) / 3) = (1 : ℝ) + (1 : ℝ) / 3 by norm_num,
      Real.rpow_add (by linarith), Real.rpow_one]
  rw [h43]; nlinarith

private lemma exp_neg_sq_le_mul_of_half_lt {t y : ℝ} (ht : 0 < |t|) (hy : |t| / 2 < |y|) :
    Real.exp (-(y ^ 2)) ≤ Real.exp (-(t ^ 2 / 8)) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hy2 : t ^ 2 / 4 ≤ y ^ 2 := by
    have := sq_le_sq.mpr (show |(|t| / 2)| ≤ |y| by rw [abs_of_pos (by linarith)]; exact hy.le)
    rw [div_pow, sq_abs] at this; linarith
  linarith [sq_nonneg t]

private lemma rpow_third_add_le_two_mul {t y : ℝ} (hty : |t + y| ≤ 2 * |t|) :
    |t + y| ^ ((1 : ℝ) / 3) ≤ 2 * |t| ^ ((1 : ℝ) / 3) := by
  calc |t + y| ^ ((1 : ℝ) / 3)
      ≤ (2 * |t|) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (abs_nonneg _) hty (by norm_num)
    _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * |t| ^ ((1 : ℝ) / 3) :=
        Real.mul_rpow zero_le_two (abs_nonneg t)
    _ ≤ 2 * |t| ^ ((1 : ℝ) / 3) := by
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (1 : ℝ) / 3 ≤ 1)).trans_eq (Real.rpow_one 2)

private lemma norm_smoothTailL_far_le {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {C_rs : ℝ} (hC_rs : 0 < C_rs)
    (hsum1 : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ≤ C_rs * (M : ℝ))
    {t : ℝ} (ht_pos : 0 < |t|) {J_hi : ℕ}
    (hN_lo : (|t| / 2) ^ ((4 : ℝ) / 3) / 2 ≤ ((2 ^ J_hi : ℕ) : ℝ))
    {z : ℂ} (hz_re : z.re = 3 / 2) :
    ‖smoothTailL f (2 ^ J_hi) z‖ ≤ 32 * C_rs * |t| ^ (-(2 / 3 : ℝ)) := by
  have h1 := norm_smoothTailL_three_half_le_rpow f hC_rs hsum1 (M := 2 ^ J_hi)
    Nat.one_le_two_pow hz_re
  have h2 : ((2 ^ J_hi : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 4 * |t| ^ (-(2 / 3 : ℝ)) := by
    have hpos : 0 < (|t| / 2) ^ ((4 : ℝ) / 3) / 2 := by positivity
    have hle := Real.rpow_le_rpow_of_nonpos hpos hN_lo (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [Real.div_rpow (by positivity) zero_le_two, ← Real.rpow_mul (by linarith),
      show ((4 : ℝ) / 3) * -(1 / 2 : ℝ) = -(2 / 3 : ℝ) by norm_num,
      Real.div_rpow (by linarith) zero_le_two] at hle
    have hdiv : |t| ^ (-(2 / 3 : ℝ)) / (2 : ℝ) ^ (-(2 / 3 : ℝ)) / (2 : ℝ) ^ (-(1 / 2 : ℝ)) =
        (2 : ℝ) ^ ((7 : ℝ) / 6) * |t| ^ (-(2 / 3 : ℝ)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, Real.rpow_neg zero_le_two,
        Real.rpow_neg zero_le_two, inv_inv, inv_inv,
        show |t| ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) =
          ((2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) * |t| ^ (-(2 / 3 : ℝ)) by ring,
        ← Real.rpow_add zero_lt_two]
      norm_num
    rw [hdiv] at hle
    have h276 : (2 : ℝ) ^ ((7 : ℝ) / 6) ≤ 4 := by
      calc (2 : ℝ) ^ ((7 : ℝ) / 6) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    exact hle.trans (by gcongr)
  calc ‖smoothTailL f (2 ^ J_hi) z‖
      ≤ 8 * C_rs * ((2 ^ J_hi : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := h1
    _ ≤ 8 * C_rs * (4 * |t| ^ (-(2 / 3 : ℝ))) := by gcongr
    _ = 32 * C_rs * |t| ^ (-(2 / 3 : ℝ)) := by ring

private lemma norm_sum_dyadicShell_mid_le {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {C_weyl T₀ : ℝ} (hC_weyl : 0 < C_weyl)
    (hweyl : ∀ (σ : ℝ), 0 ≤ σ → σ ≤ 2 → ∀ (τ R : ℝ), T₀ ≤ |τ| → 1 ≤ R →
      R ≤ 2 * |τ| ^ ((4 : ℝ) / 3) → ∀ N_hi : ℕ, 2 * R ≤ (N_hi : ℝ) →
        ‖∑ n ∈ Finset.Icc 1 N_hi, (dyadicShell ((n : ℝ) / R) : ℂ) * normCoeff f n *
          (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ ≤
        C_weyl * R ^ (1 / 2 - σ) * |τ| ^ ((1 : ℝ) / 3))
    {t τ : ℝ} (hτ_lo : T₀ ≤ |τ|) (hτ_half : |t| / 2 ≤ |τ|) (hτ_hi : |τ| ≤ 2 * |t|)
    (ht_pos : 0 < |t|) {J J_hi : ℕ} (hJ : J ≤ J_hi)
    (hN_ub : ((2 ^ J_hi : ℕ) : ℝ) ≤ (|t| / 2) ^ ((4 : ℝ) / 3)) :
    ‖∑ j ∈ Finset.Ico (J + 1) (J_hi + 1),
      ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (J_hi + 1)),
        (dyadicShell ((n : ℝ) / (2 : ℝ) ^ j) : ℂ) * normCoeff f n *
          (n : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I))‖ ≤
      2 * C_weyl * ((2 ^ J : ℕ) : ℝ)⁻¹ * |t| ^ ((1 : ℝ) / 3) := by
  refine (norm_sum_le _ _).trans ?_
  have hj_bd : ∀ j ∈ Finset.Ico (J + 1) (J_hi + 1),
      ‖∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (J_hi + 1)),
        (dyadicShell ((n : ℝ) / (2 : ℝ) ^ j) : ℂ) * normCoeff f n *
          (n : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I))‖ ≤
      C_weyl * ((2 : ℝ) ^ j)⁻¹ * |τ| ^ ((1 : ℝ) / 3) := fun j hj ↦ by
    have hj_hi : j ≤ J_hi := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    have hRj : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hRj_ub : (2 : ℝ) ^ j ≤ 2 * |τ| ^ ((4 : ℝ) / 3) := by
      calc (2 : ℝ) ^ j ≤ ((2 ^ J_hi : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_le_pow_right₀ (by norm_num) hj_hi
        _ ≤ (|t| / 2) ^ ((4 : ℝ) / 3) := hN_ub
        _ ≤ |τ| ^ ((4 : ℝ) / 3) := Real.rpow_le_rpow (by linarith) hτ_half (by norm_num)
        _ ≤ 2 * |τ| ^ ((4 : ℝ) / 3) := by linarith [Real.rpow_nonneg (abs_nonneg τ) (4 / 3 : ℝ)]
    have h2Rj : 2 * (2 : ℝ) ^ j ≤ ((2 ^ (J_hi + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ']; gcongr; norm_num
    have h := hweyl (3 / 2) (by norm_num) (by norm_num) τ ((2 : ℝ) ^ j)
      hτ_lo hRj hRj_ub (2 ^ (J_hi + 1)) h2Rj
    have hinv : ((2 : ℝ) ^ j) ^ (1 / 2 - (3 / 2 : ℝ)) = ((2 : ℝ) ^ j)⁻¹ := by
      rw [show (1 / 2 - (3 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    rw [hinv] at h; exact h
  have hτ13 : |τ| ^ ((1 : ℝ) / 3) ≤ 2 * |t| ^ ((1 : ℝ) / 3) := by
    calc |τ| ^ ((1 : ℝ) / 3)
        ≤ (2 * |t|) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (abs_nonneg _) hτ_hi (by norm_num)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * |t| ^ ((1 : ℝ) / 3) := Real.mul_rpow zero_le_two (abs_nonneg t)
      _ ≤ 2 * |t| ^ ((1 : ℝ) / 3) := by
          gcongr
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (1 : ℝ) / 3 ≤ 1)).trans_eq (Real.rpow_one 2)
  calc ∑ j ∈ Finset.Ico (J + 1) (J_hi + 1), ‖_‖
      ≤ ∑ j ∈ Finset.Ico (J + 1) (J_hi + 1), C_weyl * ((2 : ℝ) ^ j)⁻¹ * |τ| ^ ((1 : ℝ) / 3) :=
        Finset.sum_le_sum hj_bd
    _ = C_weyl * (∑ j ∈ Finset.Ico (J + 1) (J_hi + 1), ((2 : ℝ) ^ j)⁻¹) * |τ| ^ ((1 : ℝ) / 3) := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ C_weyl * ((2 : ℝ) ^ J)⁻¹ * (2 * |t| ^ ((1 : ℝ) / 3)) := by
        gcongr; exact sum_Ico_inv_two_pow_le J J_hi hJ
    _ = 2 * C_weyl * ((2 ^ J : ℕ) : ℝ)⁻¹ * |t| ^ ((1 : ℝ) / 3) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]; ring

/-! ### Part 4: Pointwise Bounds on the Four Contour Integrals -/

private lemma bound_term3_integrand {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {C_weyl C_rs T₀ : ℝ}
    (hC_weyl : 0 < C_weyl) (hC_rs : 0 < C_rs) (hT₀ : 1 ≤ T₀)
    (hsum1 : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ≤ C_rs * (M : ℝ))
    (hweyl : ∀ (σ : ℝ), 0 ≤ σ → σ ≤ 2 → ∀ (τ R : ℝ), T₀ ≤ |τ| → 1 ≤ R →
      R ≤ 2 * |τ| ^ ((4 : ℝ) / 3) → ∀ N_hi : ℕ, 2 * R ≤ (N_hi : ℝ) →
        ‖∑ n ∈ Finset.Icc 1 N_hi, (dyadicShell ((n : ℝ) / R) : ℂ) * normCoeff f n *
          (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ ≤
        C_weyl * R ^ (1 / 2 - σ) * |τ| ^ ((1 : ℝ) / 3))
    {t : ℝ} (htT : 2 * T₀ ≤ |t|) (ht256 : 256 ≤ |t|) {J : ℕ}
    (hM_ub : ((2 ^ J : ℕ) : ℝ) ≤ 2 * |t|) (y : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ‖gaussKer (2 ^ J) (((-(1 / 2 : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
      smoothHeadL f (2 ^ J) (s + ((-(1 / 2 : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (64 * Real.exp 1 * (C_weyl + C_rs)) * |t| ^ ((1 : ℝ) / 3) *
        Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
  intro s
  have ht1 : 1 ≤ |t| := by linarith
  have ht13 : 1 ≤ |t| ^ ((1 : ℝ) / 3) := Real.one_le_rpow ht1 (by norm_num)
  have hM1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have hM_pos : (0 : ℝ) < ((2 ^ J : ℕ) : ℝ) := by positivity
  have hker := norm_gaussKer_le hM1 (x := -(1 / 2 : ℝ)) (by norm_num) (by norm_num) y
  rw [show |(-(1 / 2 : ℝ))|⁻¹ = 2 by norm_num] at hker
  rw [norm_mul]
  by_cases hy : |y| ≤ |t| / 2
  · have hty_lo : |t| / 2 ≤ |t + y| := by
      have := abs_sub_abs_le_abs_add t y; linarith
    have hty_hi : |t + y| ≤ 2 * |t| := by
      have := abs_add_le t y; linarith
    have hJ_ub : ((2 ^ J : ℕ) : ℝ) ≤ 2 * |t + y| ^ ((4 : ℝ) / 3) := by
      calc ((2 ^ J : ℕ) : ℝ) ≤ 2 * |t| := hM_ub
        _ ≤ (|t| / 2) ^ ((4 : ℝ) / 3) := two_mul_le_half_rpow_four_thirds ht256
        _ ≤ |t + y| ^ ((4 : ℝ) / 3) := Real.rpow_le_rpow (by linarith) hty_lo (by norm_num)
        _ ≤ 2 * |t + y| ^ ((4 : ℝ) / 3) := by
          linarith [Real.rpow_nonneg (abs_nonneg (t + y)) (4 / 3 : ℝ)]
    have harg : s + ((-(1 / 2 : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I =
        ((0 : ℝ) : ℂ) + ((t + y : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [s]
    rw [harg]
    have hhd := norm_smoothHeadL_pow_two_le_weyl f hweyl (σ := 0) (τ := t + y)
      le_rfl (by norm_num) (by linarith) hJ_ub
    have hr_gt : 1 < (2 : ℝ) ^ (1 / 2 - (0 : ℝ)) := by
      rw [sub_zero, ← Real.sqrt_eq_rpow, Real.lt_sqrt zero_le_one]; norm_num
    have hgeom := sum_range_succ_geom_le hr_gt J
    have hratio : (2 : ℝ) ^ (1 / 2 - (0 : ℝ)) / ((2 : ℝ) ^ (1 / 2 - (0 : ℝ)) - 1) ≤ 4 := by
      rw [sub_zero, ← Real.sqrt_eq_rpow]
      have hpos : 0 < Real.sqrt 2 - 1 := sub_pos.mpr (by rw [Real.lt_sqrt zero_le_one]; norm_num)
      rw [div_le_iff₀ hpos]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hpowM : ((2 : ℝ) ^ (1 / 2 - (0 : ℝ))) ^ J = ((2 ^ J : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      rw [sub_zero, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) J,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) J,
        ← Real.rpow_mul zero_le_two, mul_comm]
    have hhd' : ‖smoothHeadL f (2 ^ J) (((0 : ℝ) : ℂ) + ((t + y : ℝ) : ℂ) * Complex.I)‖ ≤
        8 * C_weyl * ((2 ^ J : ℕ) : ℝ) ^ (1 / 2 : ℝ) * |t| ^ ((1 : ℝ) / 3) := by
      have hty13 := rpow_third_add_le_two_mul hty_hi
      calc _ ≤ C_weyl * ((2 : ℝ) ^ (1 / 2 - (0 : ℝ)) / ((2 : ℝ) ^ (1 / 2 - (0 : ℝ)) - 1) *
              ((2 : ℝ) ^ (1 / 2 - (0 : ℝ))) ^ J) * |t + y| ^ ((1 : ℝ) / 3) :=
            hhd.trans (by gcongr)
        _ ≤ C_weyl * (4 * ((2 ^ J : ℕ) : ℝ) ^ (1 / 2 : ℝ)) * (2 * |t| ^ ((1 : ℝ) / 3)) := by
            rw [hpowM]; gcongr
        _ = 8 * C_weyl * ((2 ^ J : ℕ) : ℝ) ^ (1 / 2 : ℝ) * |t| ^ ((1 : ℝ) / 3) := by ring
    have hexp_le : Real.exp (-(y ^ 2)) ≤ Real.exp (-(1 / 4 : ℝ) * y ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
    have hMcancel : ((2 ^ J : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 ^ J : ℕ) : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hM_pos]; norm_num
    calc ‖gaussKer (2 ^ J) _‖ * ‖smoothHeadL f (2 ^ J) _‖
        ≤ (Real.exp 1 * 2 * ((2 ^ J : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(y ^ 2))) *
            (8 * C_weyl * ((2 ^ J : ℕ) : ℝ) ^ (1 / 2 : ℝ) * |t| ^ ((1 : ℝ) / 3)) := by gcongr
      _ = 16 * Real.exp 1 * C_weyl *
            (((2 ^ J : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 ^ J : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
            |t| ^ ((1 : ℝ) / 3) * Real.exp (-(y ^ 2)) := by ring
      _ ≤ 64 * Real.exp 1 * (C_weyl + C_rs) * |t| ^ ((1 : ℝ) / 3) *
            Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
          rw [hMcancel, mul_one]
          have h16 : 16 * Real.exp 1 * C_weyl ≤ 64 * Real.exp 1 * (C_weyl + C_rs) := by
            nlinarith [Real.exp_pos 1]
          gcongr
  · push Not at hy
    have hre : 0 ≤ (s + ((-(1 / 2 : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I).re := by
      simp [s]
    have htriv := norm_smoothHeadL_le_of_re_nonneg f hsum1 hM1 hre
    have hMhalf : ((2 ^ J : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 ^ J : ℕ) : ℝ) ≤ 2 * |t| ^ 2 := by
      have h1 : ((2 ^ J : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hM1) (by norm_num)
      calc ((2 ^ J : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 ^ J : ℕ) : ℝ)
          ≤ 1 * (2 * |t|) := by gcongr
        _ ≤ 2 * |t| ^ 2 := by nlinarith
    have hexp_split := exp_neg_sq_le_mul_of_half_lt (by linarith) hy
    have ht_decay := exp_neg_sq_div_eight_le ht1
    calc ‖gaussKer (2 ^ J) _‖ * ‖smoothHeadL f (2 ^ J) _‖
        ≤ (Real.exp 1 * 2 * ((2 ^ J : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(y ^ 2))) *
            (2 * C_rs * ((2 ^ J : ℕ) : ℝ)) := by gcongr
      _ = 4 * Real.exp 1 * C_rs *
            (((2 ^ J : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 ^ J : ℕ) : ℝ)) * Real.exp (-(y ^ 2)) := by
          ring
      _ ≤ 4 * Real.exp 1 * C_rs * (2 * |t| ^ 2) *
            (Real.exp (-(t ^ 2 / 8)) * Real.exp (-(1 / 4 : ℝ) * y ^ 2)) := by gcongr
      _ = 8 * Real.exp 1 * C_rs * (|t| ^ 2 * Real.exp (-(t ^ 2 / 8))) *
            Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by ring
      _ ≤ 8 * Real.exp 1 * C_rs * 8 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by gcongr
      _ ≤ 64 * Real.exp 1 * (C_weyl + C_rs) * |t| ^ ((1 : ℝ) / 3) *
            Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
          have h1 : 8 * Real.exp 1 * C_rs * 8 ≤ 64 * Real.exp 1 * (C_weyl + C_rs) * 1 := by
            nlinarith [Real.exp_pos 1]
          have h2 : 64 * Real.exp 1 * (C_weyl + C_rs) * 1 ≤
              64 * Real.exp 1 * (C_weyl + C_rs) * |t| ^ ((1 : ℝ) / 3) := by gcongr
          exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le

private lemma bound_term4_integrand {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {C_weyl C_rs T₀ : ℝ}
    (hC_weyl : 0 < C_weyl) (hC_rs : 0 < C_rs) (hT₀ : 1 ≤ T₀)
    (hsum1 : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ≤ C_rs * (M : ℝ))
    (hweyl : ∀ (σ : ℝ), 0 ≤ σ → σ ≤ 2 → ∀ (τ R : ℝ), T₀ ≤ |τ| → 1 ≤ R →
      R ≤ 2 * |τ| ^ ((4 : ℝ) / 3) → ∀ N_hi : ℕ, 2 * R ≤ (N_hi : ℝ) →
        ‖∑ n ∈ Finset.Icc 1 N_hi, (dyadicShell ((n : ℝ) / R) : ℂ) * normCoeff f n *
          (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ ≤
        C_weyl * R ^ (1 / 2 - σ) * |τ| ^ ((1 : ℝ) / 3))
    {t : ℝ} (htT : 2 * T₀ ≤ |t|) (ht256 : 256 ≤ |t|) {J J_hi : ℕ} (hJ : J ≤ J_hi)
    (hM_ub : ((2 ^ J : ℕ) : ℝ) ≤ 2 * |t|)
    (hN_lo : (|t| / 2) ^ ((4 : ℝ) / 3) / 2 ≤ ((2 ^ J_hi : ℕ) : ℝ))
    (hN_ub : ((2 ^ J_hi : ℕ) : ℝ) ≤ (|t| / 2) ^ ((4 : ℝ) / 3)) (y : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ‖gaussKer (2 ^ J) (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
      smoothTailL f (2 ^ J) (s + ((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (128 * Real.exp 1 * (C_weyl + C_rs)) * |t| ^ ((1 : ℝ) / 3) *
        Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
  intro s
  have ht1 : 1 ≤ |t| := by linarith
  have ht13 : 1 ≤ |t| ^ ((1 : ℝ) / 3) := Real.one_le_rpow ht1 (by norm_num)
  have hM1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have hM_pos : (0 : ℝ) < ((2 ^ J : ℕ) : ℝ) := Nat.cast_pos.mpr hM1
  have hker := norm_gaussKer_le hM1 (x := (1 : ℝ)) one_ne_zero (by norm_num) y
  rw [abs_one, inv_one, mul_one, Real.rpow_one] at hker
  rw [norm_mul]
  by_cases hy : |y| ≤ |t| / 2
  · have hty_lo : |t| / 2 ≤ |t + y| := by
      have := abs_sub_abs_le_abs_add t y; linarith
    have hty_hi : |t + y| ≤ 2 * |t| := by
      have := abs_add_le t y; linarith
    have harg : s + ((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I =
        ((3 / 2 : ℝ) : ℂ) + ((t + y : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [s]; ring
    rw [harg]
    set z : ℂ := ((3 / 2 : ℝ) : ℂ) + ((t + y : ℝ) : ℂ) * Complex.I
    have hz_re : z.re = 3 / 2 := by simp [z]
    rw [smoothTailL_sub_pow_two_eq_sum_dyadicShell hk f hJ (by linarith [hz_re])]
    have hmid := norm_sum_dyadicShell_mid_le f hC_weyl hweyl (τ := t + y)
      (by linarith) hty_lo hty_hi (by linarith) hJ hN_ub
    have hfar := norm_smoothTailL_far_le f hC_rs hsum1 (by linarith) hN_lo hz_re
    have htail : ‖(∑ j ∈ Finset.Ico (J + 1) (J_hi + 1),
          ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (J_hi + 1)),
            (dyadicShell ((n : ℝ) / (2 : ℝ) ^ j) : ℂ) * normCoeff f n * (n : ℂ) ^ (-z)) +
        smoothTailL f (2 ^ J_hi) z‖ ≤
        2 * C_weyl * ((2 ^ J : ℕ) : ℝ)⁻¹ * |t| ^ ((1 : ℝ) / 3) +
          32 * C_rs * |t| ^ (-(2 / 3 : ℝ)) :=
      (norm_add_le _ _).trans (add_le_add hmid hfar)
    have hMt : ((2 ^ J : ℕ) : ℝ) * |t| ^ (-(2 / 3 : ℝ)) ≤ 2 * |t| ^ ((1 : ℝ) / 3) := by
      calc ((2 ^ J : ℕ) : ℝ) * |t| ^ (-(2 / 3 : ℝ))
          ≤ (2 * |t|) * |t| ^ (-(2 / 3 : ℝ)) := by gcongr
        _ = 2 * (|t| ^ (1 : ℝ) * |t| ^ (-(2 / 3 : ℝ))) := by rw [Real.rpow_one]; ring
        _ = 2 * |t| ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add (by linarith)]; norm_num
    have hexp_le : Real.exp (-(y ^ 2)) ≤ Real.exp (-(1 / 4 : ℝ) * y ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
    calc ‖gaussKer (2 ^ J) _‖ * ‖_‖
        ≤ (Real.exp 1 * ((2 ^ J : ℕ) : ℝ) * Real.exp (-(y ^ 2))) *
            (2 * C_weyl * ((2 ^ J : ℕ) : ℝ)⁻¹ * |t| ^ ((1 : ℝ) / 3) +
              32 * C_rs * |t| ^ (-(2 / 3 : ℝ))) := by gcongr
      _ = Real.exp 1 * (2 * C_weyl * (((2 ^ J : ℕ) : ℝ) * ((2 ^ J : ℕ) : ℝ)⁻¹) *
              |t| ^ ((1 : ℝ) / 3) +
            32 * C_rs * (((2 ^ J : ℕ) : ℝ) * |t| ^ (-(2 / 3 : ℝ)))) *
            Real.exp (-(y ^ 2)) := by ring
      _ ≤ Real.exp 1 * (2 * C_weyl * 1 * |t| ^ ((1 : ℝ) / 3) +
            32 * C_rs * (2 * |t| ^ ((1 : ℝ) / 3))) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
          rw [mul_inv_cancel₀ hM_pos.ne']; gcongr
      _ ≤ 128 * Real.exp 1 * (C_weyl + C_rs) * |t| ^ ((1 : ℝ) / 3) *
            Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
          have : Real.exp 1 * (2 * C_weyl * 1 + 32 * C_rs * 2) ≤
              128 * Real.exp 1 * (C_weyl + C_rs) := by nlinarith [Real.exp_pos 1]
          calc Real.exp 1 * (2 * C_weyl * 1 * |t| ^ ((1 : ℝ) / 3) +
                  32 * C_rs * (2 * |t| ^ ((1 : ℝ) / 3))) * Real.exp (-(1 / 4 : ℝ) * y ^ 2)
              = (Real.exp 1 * (2 * C_weyl * 1 + 32 * C_rs * 2)) * |t| ^ ((1 : ℝ) / 3) *
                  Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by ring
            _ ≤ _ := by gcongr
  · push Not at hy
    have hz_re : (s + ((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = 3 / 2 := by
      simp [s]; norm_num
    have htriv : ‖smoothTailL f (2 ^ J) (s + ((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 8 * C_rs := by
      refine (norm_smoothTailL_three_half_le_rpow f hC_rs hsum1 hM1 hz_re).trans ?_
      exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hM1) (by norm_num))
    have hexp_split := exp_neg_sq_le_mul_of_half_lt (by linarith) hy
    have ht_decay := exp_neg_sq_div_eight_le ht1
    have hMt2 : ((2 ^ J : ℕ) : ℝ) ≤ 2 * |t| ^ 2 := by nlinarith
    calc ‖gaussKer (2 ^ J) _‖ * ‖smoothTailL f (2 ^ J) _‖
        ≤ (Real.exp 1 * ((2 ^ J : ℕ) : ℝ) * Real.exp (-(y ^ 2))) * (8 * C_rs) := by gcongr
      _ ≤ (Real.exp 1 * (2 * |t| ^ 2) *
            (Real.exp (-(t ^ 2 / 8)) * Real.exp (-(1 / 4 : ℝ) * y ^ 2))) * (8 * C_rs) := by
          gcongr
      _ = 16 * Real.exp 1 * C_rs * (|t| ^ 2 * Real.exp (-(t ^ 2 / 8))) *
            Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by ring
      _ ≤ 16 * Real.exp 1 * C_rs * 8 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by gcongr
      _ ≤ 128 * Real.exp 1 * (C_weyl + C_rs) * |t| ^ ((1 : ℝ) / 3) *
            Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
          have h1 : 16 * Real.exp 1 * C_rs * 8 ≤ 128 * Real.exp 1 * (C_weyl + C_rs) * 1 := by
            nlinarith [Real.exp_pos 1]
          have h2 : 128 * Real.exp 1 * (C_weyl + C_rs) * 1 ≤
              128 * Real.exp 1 * (C_weyl + C_rs) * |t| ^ ((1 : ℝ) / 3) := by gcongr
          exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le

private lemma bound_term5_integrand {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {C_weyl C_rs C_fe T₀ : ℝ}
    (hC_weyl : 0 < C_weyl) (hC_rs : 0 < C_rs) (hC_fe : 0 < C_fe)
    (hsum1 : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ≤ C_rs * (M : ℝ))
    (hfe_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖feFactor f z‖ ≤ C_fe * (1 + |z.im|) ^ (1 - 2 * z.re))
    (hweyl : ∀ (σ : ℝ), 0 ≤ σ → σ ≤ 2 → ∀ (τ R : ℝ), T₀ ≤ |τ| → 1 ≤ R →
      R ≤ 2 * |τ| ^ ((4 : ℝ) / 3) → ∀ N_hi : ℕ, 2 * R ≤ (N_hi : ℝ) →
        ‖∑ n ∈ Finset.Icc 1 N_hi, (dyadicShell ((n : ℝ) / R) : ℂ) * normCoeff f n *
          (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ ≤
        C_weyl * R ^ (1 / 2 - σ) * |τ| ^ ((1 : ℝ) / 3))
    {t : ℝ} (htT : 2 * T₀ ≤ |t|) (ht256 : 256 ≤ |t|) {J : ℕ}
    (hM_ub : ((2 ^ J : ℕ) : ℝ) ≤ 2 * |t|) (y : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    let C_q : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) / ((2 : ℝ) ^ (1 / 4 : ℝ) - 1)
    ‖(gaussKer (2 ^ J) (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        feFactor f (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
      smoothHeadL f (2 ^ J) (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      (256 * Real.exp 1 * C_fe * (C_q * C_weyl + C_rs)) * |t| ^ ((1 : ℝ) / 3) *
        Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
  intro s C_q
  have ht1 : 1 ≤ |t| := by linarith
  have ht13 : 1 ≤ |t| ^ ((1 : ℝ) / 3) := Real.one_le_rpow ht1 (by norm_num)
  have hM1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have hM_pos : (0 : ℝ) < ((2 ^ J : ℕ) : ℝ) := Nat.cast_pos.mpr hM1
  have hr4_gt : 1 < (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hCq_pos : 0 < C_q := div_pos (by positivity) (sub_pos.mpr hr4_gt)
  have hker := norm_gaussKer_le hM1 (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num) y
  rw [show |(1 / 4 : ℝ)|⁻¹ = 4 by norm_num] at hker
  set w : ℂ := s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have hw_re : w.re = 3 / 4 := by simp [w, s]; norm_num
  have hw_im : w.im = t + y := by simp [w, s]
  have hfe : ‖feFactor f w‖ ≤ C_fe * (1 + |t + y|) ^ (-(1 / 2 : ℝ)) := by
    have h := hfe_bd w (by linarith [hw_re]) (by linarith [hw_re])
    rwa [hw_re, hw_im, show 1 - 2 * (3 / 4 : ℝ) = -(1 / 2 : ℝ) by norm_num] at h
  rw [norm_mul, norm_mul]
  by_cases hy : |y| ≤ |t| / 2
  · have hty_lo : |t| / 2 ≤ |t + y| := by
      have := abs_sub_abs_le_abs_add t y; linarith
    have hty_hi : |t + y| ≤ 2 * |t| := by
      have := abs_add_le t y; linarith
    have hfe' : ‖feFactor f w‖ ≤ 2 * C_fe * |t| ^ (-(1 / 2 : ℝ)) := by
      have h1 : (1 + |t + y|) ^ (-(1 / 2 : ℝ)) ≤ 2 * |t| ^ (-(1 / 2 : ℝ)) := by
        have hle := Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < |t| / 2)
          (by linarith : |t| / 2 ≤ 1 + |t + y|) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
        rw [Real.div_rpow (by linarith) zero_le_two, Real.rpow_neg zero_le_two,
          div_inv_eq_mul, mul_comm] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)) (by positivity))
      calc ‖feFactor f w‖ ≤ C_fe * (1 + |t + y|) ^ (-(1 / 2 : ℝ)) := hfe
        _ ≤ C_fe * (2 * |t| ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = 2 * C_fe * |t| ^ (-(1 / 2 : ℝ)) := by ring
    have harg : 1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        ((1 / 4 : ℝ) : ℂ) + ((-(t + y) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [s] <;> ring
    rw [harg]
    have hJ_ub : ((2 ^ J : ℕ) : ℝ) ≤ 2 * |-(t + y)| ^ ((4 : ℝ) / 3) := by
      rw [abs_neg]
      calc ((2 ^ J : ℕ) : ℝ) ≤ 2 * |t| := hM_ub
        _ ≤ (|t| / 2) ^ ((4 : ℝ) / 3) := two_mul_le_half_rpow_four_thirds ht256
        _ ≤ |t + y| ^ ((4 : ℝ) / 3) := Real.rpow_le_rpow (by linarith) hty_lo (by norm_num)
        _ ≤ 2 * |t + y| ^ ((4 : ℝ) / 3) := by
            linarith [Real.rpow_nonneg (abs_nonneg (t + y)) (4 / 3 : ℝ)]
    have hhd := norm_smoothHeadL_pow_two_le_weyl f hweyl (σ := 1 / 4) (τ := -(t + y))
      (by norm_num) (by norm_num) (by rw [abs_neg]; linarith) hJ_ub
    rw [show (1 / 2 - (1 / 4 : ℝ)) = 1 / 4 by norm_num, abs_neg] at hhd
    have hgeom := sum_range_succ_geom_le hr4_gt J
    have hpowM : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ J = ((2 ^ J : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) J,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) J,
        ← Real.rpow_mul zero_le_two, mul_comm]
    have hty13 := rpow_third_add_le_two_mul hty_hi
    have hhd' : ‖smoothHeadL f (2 ^ J) (((1 / 4 : ℝ) : ℂ) + ((-(t + y) : ℝ) : ℂ) * Complex.I)‖ ≤
        2 * C_q * C_weyl * ((2 ^ J : ℕ) : ℝ) ^ (1 / 4 : ℝ) * |t| ^ ((1 : ℝ) / 3) := by
      calc _ ≤ C_weyl * (C_q * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ J) * (2 * |t| ^ ((1 : ℝ) / 3)) :=
            hhd.trans (by gcongr)
        _ = 2 * C_q * C_weyl * ((2 ^ J : ℕ) : ℝ) ^ (1 / 4 : ℝ) * |t| ^ ((1 : ℝ) / 3) := by
            rw [hpowM]; ring
    have hMt : ((2 ^ J : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((2 ^ J : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
        |t| ^ (-(1 / 2 : ℝ)) ≤ 2 := by
      rw [← Real.rpow_add hM_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
      calc ((2 ^ J : ℕ) : ℝ) ^ (1 / 2 : ℝ) * |t| ^ (-(1 / 2 : ℝ))
          ≤ (2 * |t|) ^ (1 / 2 : ℝ) * |t| ^ (-(1 / 2 : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (|t| ^ (1 / 2 : ℝ) * |t| ^ (-(1 / 2 : ℝ))) := by
            rw [Real.mul_rpow zero_le_two (abs_nonneg t)]; ring
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add (by linarith)]; simp
        _ ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq
            (Real.rpow_one 2)
    have hexp_le : Real.exp (-(y ^ 2)) ≤ Real.exp (-(1 / 4 : ℝ) * y ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
    calc ‖gaussKer (2 ^ J) _‖ * ‖feFactor f w‖ * ‖smoothHeadL f (2 ^ J) _‖
        ≤ (Real.exp 1 * 4 * ((2 ^ J : ℕ) : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(y ^ 2))) *
            (2 * C_fe * |t| ^ (-(1 / 2 : ℝ))) *
            (2 * C_q * C_weyl * ((2 ^ J : ℕ) : ℝ) ^ (1 / 4 : ℝ) * |t| ^ ((1 : ℝ) / 3)) := by
          gcongr
      _ = 16 * Real.exp 1 * C_fe * (C_q * C_weyl) *
            (((2 ^ J : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((2 ^ J : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
              |t| ^ (-(1 / 2 : ℝ))) * |t| ^ ((1 : ℝ) / 3) * Real.exp (-(y ^ 2)) := by ring
      _ ≤ 16 * Real.exp 1 * C_fe * (C_q * C_weyl) * 2 * |t| ^ ((1 : ℝ) / 3) *
            Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by gcongr
      _ ≤ 256 * Real.exp 1 * C_fe * (C_q * C_weyl + C_rs) * |t| ^ ((1 : ℝ) / 3) *
            Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
          have : 16 * Real.exp 1 * C_fe * (C_q * C_weyl) * 2 ≤
              256 * Real.exp 1 * C_fe * (C_q * C_weyl + C_rs) := by
            have hEC : 0 < Real.exp 1 * C_fe := mul_pos (Real.exp_pos 1) hC_fe
            nlinarith [mul_pos hCq_pos hC_weyl]
          gcongr
  · push Not at hy
    have hfe' : ‖feFactor f w‖ ≤ C_fe :=
      hfe.trans (mul_le_of_le_one_right hC_fe.le
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg (t + y)]) (by norm_num)))
    have hre : 0 ≤ (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re := by
      simp [s]; norm_num
    have htriv := norm_smoothHeadL_le_of_re_nonneg f hsum1 hM1 hre
    have hMpow : ((2 ^ J : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((2 ^ J : ℕ) : ℝ) ≤ 4 * |t| ^ 2 := by
      have h1 : ((2 ^ J : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM1) (by norm_num)).trans_eq
          (Real.rpow_one _)
      calc ((2 ^ J : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((2 ^ J : ℕ) : ℝ)
          ≤ ((2 ^ J : ℕ) : ℝ) * ((2 ^ J : ℕ) : ℝ) := by gcongr
        _ ≤ (2 * |t|) * (2 * |t|) := by gcongr
        _ = 4 * |t| ^ 2 := by ring
    have hexp_split := exp_neg_sq_le_mul_of_half_lt (by linarith) hy
    have ht_decay := exp_neg_sq_div_eight_le ht1
    calc ‖gaussKer (2 ^ J) _‖ * ‖feFactor f w‖ * ‖smoothHeadL f (2 ^ J) _‖
        ≤ (Real.exp 1 * 4 * ((2 ^ J : ℕ) : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(y ^ 2))) *
            C_fe * (2 * C_rs * ((2 ^ J : ℕ) : ℝ)) := by gcongr
      _ = 8 * Real.exp 1 * C_fe * C_rs *
            (((2 ^ J : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((2 ^ J : ℕ) : ℝ)) * Real.exp (-(y ^ 2)) := by
          ring
      _ ≤ 8 * Real.exp 1 * C_fe * C_rs * (4 * |t| ^ 2) *
            (Real.exp (-(t ^ 2 / 8)) * Real.exp (-(1 / 4 : ℝ) * y ^ 2)) := by gcongr
      _ = 32 * Real.exp 1 * C_fe * C_rs * (|t| ^ 2 * Real.exp (-(t ^ 2 / 8))) *
            Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by ring
      _ ≤ 32 * Real.exp 1 * C_fe * C_rs * 8 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by gcongr
      _ ≤ 256 * Real.exp 1 * C_fe * (C_q * C_weyl + C_rs) * |t| ^ ((1 : ℝ) / 3) *
            Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
          have h1 : 32 * Real.exp 1 * C_fe * C_rs * 8 ≤
              256 * Real.exp 1 * C_fe * (C_q * C_weyl + C_rs) * 1 := by
            have hEC : 0 < Real.exp 1 * C_fe := mul_pos (Real.exp_pos 1) hC_fe
            nlinarith [mul_pos hCq_pos hC_weyl]
          have h2 : 256 * Real.exp 1 * C_fe * (C_q * C_weyl + C_rs) * 1 ≤
              256 * Real.exp 1 * C_fe * (C_q * C_weyl + C_rs) * |t| ^ ((1 : ℝ) / 3) := by gcongr
          exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le

private lemma bound_term6_integrand_tail {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {C_weyl C_rs C_fe : ℝ}
    (hC_weyl : 0 < C_weyl) (hC_rs : 0 < C_rs) (hC_fe : 0 < C_fe)
    (hsum1 : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ≤ C_rs * (M : ℝ))
    {t y : ℝ} (ht1 : 1 ≤ |t|) (hy : |t| / 2 < |y|) {J : ℕ}
    (hfe : ‖feFactor f ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((-1 : ℝ) : ℂ) +
      (y : ℂ) * Complex.I)‖ ≤ C_fe * (1 + |t + y|) ^ 2) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ‖gaussKer (2 ^ J) (((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ *
      ‖feFactor f (s + ((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ *
      ‖smoothTailL f (2 ^ J) (1 - s - (((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      (512 * Real.exp 1 * C_fe * (C_weyl + C_rs)) * |t| ^ ((1 : ℝ) / 3) *
        Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
  intro s
  have ht13 : 1 ≤ |t| ^ ((1 : ℝ) / 3) := Real.one_le_rpow ht1 (by norm_num)
  have hM1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have hker := norm_gaussKer_le hM1 (x := (-1 : ℝ)) (by norm_num) (by norm_num) y
  rw [abs_neg, abs_one, inv_one, mul_one, Real.rpow_neg_one] at hker
  have hty : |t + y| ≤ 3 * |y| := by have := abs_add_le t y; linarith
  have hfe' : ‖feFactor f (s + ((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      16 * C_fe * (1 + y ^ 2) := by
    have hsq : (1 + |t + y|) ^ 2 ≤ 16 * (1 + y ^ 2) := by
      have h2 : (1 + |t + y|) ^ 2 ≤ (1 + 3 * |y|) ^ 2 := by nlinarith [abs_nonneg (t + y)]
      have hsq1 : (1 + 3 * |y|) ^ 2 ≤ 16 * (1 + |y| ^ 2) := by nlinarith [sq_nonneg (|y| - 1)]
      rw [sq_abs] at hsq1; exact h2.trans hsq1
    exact hfe.trans ((mul_le_mul_of_nonneg_left hsq hC_fe.le).trans_eq (by ring))
  have hz_re : (1 - s - (((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = 3 / 2 := by
    simp [s]; norm_num
  have htriv : ‖smoothTailL f (2 ^ J) (1 - s - (((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      8 * C_rs :=
    (norm_smoothTailL_three_half_le_rpow f hC_rs hsum1 hM1 hz_re).trans
      (mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hM1) (by norm_num)))
  have hMinv : ((2 ^ J : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hM1)
  have hgauss := one_add_sq_mul_exp_neg_sq_le y
  have hEC : 0 < Real.exp 1 * C_fe := mul_pos (Real.exp_pos 1) hC_fe
  have h1 : 512 * Real.exp 1 * C_fe * C_rs ≤
      512 * Real.exp 1 * C_fe * (C_weyl + C_rs) * |t| ^ ((1 : ℝ) / 3) := by
    have ha : 512 * Real.exp 1 * C_fe * C_rs ≤ 512 * Real.exp 1 * C_fe * (C_weyl + C_rs) := by
      nlinarith
    exact ha.trans (le_mul_of_one_le_right (by positivity) ht13)
  calc ‖gaussKer (2 ^ J) _‖ * ‖feFactor f _‖ * ‖smoothTailL f (2 ^ J) _‖
      ≤ (Real.exp 1 * ((2 ^ J : ℕ) : ℝ)⁻¹ * Real.exp (-(y ^ 2))) *
          (16 * C_fe * (1 + y ^ 2)) * (8 * C_rs) := by gcongr
    _ ≤ (Real.exp 1 * 1 * Real.exp (-(y ^ 2))) * (16 * C_fe * (1 + y ^ 2)) * (8 * C_rs) := by
        gcongr
    _ = 128 * Real.exp 1 * C_fe * C_rs * ((1 + y ^ 2) * Real.exp (-(y ^ 2))) := by ring
    _ ≤ 128 * Real.exp 1 * C_fe * C_rs * (4 * Real.exp (-(1 / 4 : ℝ) * y ^ 2)) := by gcongr
    _ = (512 * Real.exp 1 * C_fe * C_rs) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

private lemma bound_term6_integrand {N : ℕ} [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {C_weyl C_rs C_fe T₀ : ℝ}
    (hC_weyl : 0 < C_weyl) (hC_rs : 0 < C_rs) (hC_fe : 0 < C_fe) (hT₀ : 1 ≤ T₀)
    (hsum1 : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ≤ C_rs * (M : ℝ))
    (hfe_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖feFactor f z‖ ≤ C_fe * (1 + |z.im|) ^ (1 - 2 * z.re))
    (hweyl : ∀ (σ : ℝ), 0 ≤ σ → σ ≤ 2 → ∀ (τ R : ℝ), T₀ ≤ |τ| → 1 ≤ R →
      R ≤ 2 * |τ| ^ ((4 : ℝ) / 3) → ∀ N_hi : ℕ, 2 * R ≤ (N_hi : ℝ) →
        ‖∑ n ∈ Finset.Icc 1 N_hi, (dyadicShell ((n : ℝ) / R) : ℂ) * normCoeff f n *
          (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ ≤
        C_weyl * R ^ (1 / 2 - σ) * |τ| ^ ((1 : ℝ) / 3))
    {t : ℝ} (htT : 2 * T₀ ≤ |t|) (ht256 : 256 ≤ |t|) {J J_hi : ℕ} (hJ : J ≤ J_hi)
    (hM_lo : |t| ≤ ((2 ^ J : ℕ) : ℝ))
    (hN_lo : (|t| / 2) ^ ((4 : ℝ) / 3) / 2 ≤ ((2 ^ J_hi : ℕ) : ℝ))
    (hN_ub : ((2 ^ J_hi : ℕ) : ℝ) ≤ (|t| / 2) ^ ((4 : ℝ) / 3)) (y : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ‖(gaussKer (2 ^ J) (((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        feFactor f (s + ((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
      smoothTailL f (2 ^ J) (1 - s - (((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      (512 * Real.exp 1 * C_fe * (C_weyl + C_rs)) * |t| ^ ((1 : ℝ) / 3) *
        Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
  intro s
  have ht1 : 1 ≤ |t| := by linarith
  have hM1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have hker := norm_gaussKer_le hM1 (x := (-1 : ℝ)) (by norm_num) (by norm_num) y
  rw [abs_neg, abs_one, inv_one, mul_one, Real.rpow_neg_one] at hker
  set w : ℂ := s + ((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have hw_re : w.re = -(1 / 2 : ℝ) := by simp [w, s]; norm_num
  have hw_im : w.im = t + y := by simp [w, s]
  have hfe : ‖feFactor f w‖ ≤ C_fe * (1 + |t + y|) ^ 2 := by
    have h := hfe_bd w (by linarith [hw_re]) (by linarith [hw_re])
    rw [hw_re, hw_im, show 1 - 2 * -(1 / 2 : ℝ) = (2 : ℝ) by norm_num, Real.rpow_two] at h
    exact h
  rw [norm_mul, norm_mul]
  by_cases hy : |y| ≤ |t| / 2
  · have hty_lo : |t| / 2 ≤ |t + y| := by
      have := abs_sub_abs_le_abs_add t y; linarith
    have hty_hi : |t + y| ≤ 2 * |t| := by
      have := abs_add_le t y; linarith
    have hfe' : ‖feFactor f w‖ ≤ 9 * C_fe * |t| ^ 2 := by
      have h1 : (1 + |t + y|) ^ 2 ≤ 9 * |t| ^ 2 := by
        nlinarith [abs_nonneg (t + y)]
      calc ‖feFactor f w‖ ≤ C_fe * (1 + |t + y|) ^ 2 := hfe
        _ ≤ C_fe * (9 * |t| ^ 2) := by gcongr
        _ = 9 * C_fe * |t| ^ 2 := by ring
    have harg : 1 - s - (((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        ((3 / 2 : ℝ) : ℂ) + ((-(t + y) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [s] <;> ring
    rw [harg]
    set z : ℂ := ((3 / 2 : ℝ) : ℂ) + ((-(t + y) : ℝ) : ℂ) * Complex.I
    have hz_re : z.re = 3 / 2 := by simp [z]
    rw [smoothTailL_sub_pow_two_eq_sum_dyadicShell hk f hJ (by linarith [hz_re])]
    have hmid := norm_sum_dyadicShell_mid_le f hC_weyl hweyl (τ := -(t + y))
      (by rw [abs_neg]; linarith) (by rwa [abs_neg]) (by rwa [abs_neg]) (by linarith) hJ hN_ub
    have hfar := norm_smoothTailL_far_le f hC_rs hsum1 (by linarith) hN_lo hz_re
    have htail : ‖(∑ j ∈ Finset.Ico (J + 1) (J_hi + 1),
          ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (J_hi + 1)),
            (dyadicShell ((n : ℝ) / (2 : ℝ) ^ j) : ℂ) * normCoeff f n * (n : ℂ) ^ (-z)) +
        smoothTailL f (2 ^ J_hi) z‖ ≤
        2 * C_weyl * ((2 ^ J : ℕ) : ℝ)⁻¹ * |t| ^ ((1 : ℝ) / 3) +
          32 * C_rs * |t| ^ (-(2 / 3 : ℝ)) :=
      (norm_add_le _ _).trans (add_le_add hmid hfar)
    have hMinv : ((2 ^ J : ℕ) : ℝ)⁻¹ ≤ |t|⁻¹ :=
      inv_anti₀ (by linarith) hM_lo
    have hM2t2 : ((2 ^ J : ℕ) : ℝ)⁻¹ * |t| ^ 2 * ((2 ^ J : ℕ) : ℝ)⁻¹ ≤ 1 := by
      have : ((2 ^ J : ℕ) : ℝ)⁻¹ * |t| ≤ 1 := by
        calc ((2 ^ J : ℕ) : ℝ)⁻¹ * |t| ≤ |t|⁻¹ * |t| := by gcongr
          _ = 1 := inv_mul_cancel₀ (by linarith)
      calc ((2 ^ J : ℕ) : ℝ)⁻¹ * |t| ^ 2 * ((2 ^ J : ℕ) : ℝ)⁻¹
          = (((2 ^ J : ℕ) : ℝ)⁻¹ * |t|) ^ 2 := by ring
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        _ = 1 := one_pow 2
    have hMt23 : ((2 ^ J : ℕ) : ℝ)⁻¹ * |t| ^ 2 * |t| ^ (-(2 / 3 : ℝ)) ≤ |t| ^ ((1 : ℝ) / 3) := by
      calc ((2 ^ J : ℕ) : ℝ)⁻¹ * |t| ^ 2 * |t| ^ (-(2 / 3 : ℝ))
          ≤ |t|⁻¹ * |t| ^ 2 * |t| ^ (-(2 / 3 : ℝ)) := by gcongr
        _ = |t| ^ (1 : ℝ) * |t| ^ (-(2 / 3 : ℝ)) := by
            rw [Real.rpow_one, sq, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
        _ = |t| ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add (by linarith)]; norm_num
    have hexp_le : Real.exp (-(y ^ 2)) ≤ Real.exp (-(1 / 4 : ℝ) * y ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
    calc ‖gaussKer (2 ^ J) _‖ * ‖feFactor f w‖ * ‖_‖
        ≤ (Real.exp 1 * ((2 ^ J : ℕ) : ℝ)⁻¹ * Real.exp (-(y ^ 2))) * (9 * C_fe * |t| ^ 2) *
            (2 * C_weyl * ((2 ^ J : ℕ) : ℝ)⁻¹ * |t| ^ ((1 : ℝ) / 3) +
              32 * C_rs * |t| ^ (-(2 / 3 : ℝ))) := by gcongr
      _ = 9 * Real.exp 1 * C_fe *
            (2 * C_weyl * (((2 ^ J : ℕ) : ℝ)⁻¹ * |t| ^ 2 * ((2 ^ J : ℕ) : ℝ)⁻¹) *
                |t| ^ ((1 : ℝ) / 3) +
              32 * C_rs * (((2 ^ J : ℕ) : ℝ)⁻¹ * |t| ^ 2 * |t| ^ (-(2 / 3 : ℝ)))) *
            Real.exp (-(y ^ 2)) := by ring
      _ ≤ 9 * Real.exp 1 * C_fe *
            (2 * C_weyl * 1 * |t| ^ ((1 : ℝ) / 3) + 32 * C_rs * |t| ^ ((1 : ℝ) / 3)) *
            Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by gcongr
      _ ≤ 512 * Real.exp 1 * C_fe * (C_weyl + C_rs) * |t| ^ ((1 : ℝ) / 3) *
            Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
          have : 9 * Real.exp 1 * C_fe * (2 * C_weyl * 1 + 32 * C_rs) ≤
              512 * Real.exp 1 * C_fe * (C_weyl + C_rs) := by
            have hEC : 0 < Real.exp 1 * C_fe := mul_pos (Real.exp_pos 1) hC_fe
            nlinarith
          calc 9 * Real.exp 1 * C_fe *
                  (2 * C_weyl * 1 * |t| ^ ((1 : ℝ) / 3) + 32 * C_rs * |t| ^ ((1 : ℝ) / 3)) *
                  Real.exp (-(1 / 4 : ℝ) * y ^ 2)
              = (9 * Real.exp 1 * C_fe * (2 * C_weyl * 1 + 32 * C_rs)) * |t| ^ ((1 : ℝ) / 3) *
                  Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by ring
            _ ≤ _ := by gcongr
  · push Not at hy
    exact bound_term6_integrand_tail f hC_weyl hC_rs hC_fe hsum1 ht1 hy hfe

/-! ### Part 5: Critical-Line Weyl Subconvexity Theorem -/

/-- Critical-line Weyl-exponent `1 / 3 + ε` subconvexity bound for the weight-`1` dihedral
newform `PaperLib.NumberField.cubicDihedralNewform K hdeg hdisc` attached to a negative-discriminant
cubic number field `K`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). -/
theorem cubicDihedralNewform_criticalLine_subconvexity (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖PaperLib.HeckeRing.GL2.Newform.analyticL le_rfl
          (PaperLib.NumberField.cubicDihedralNewform K hdeg hdisc)
          ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (1 + |t|) ^ ((1 / 3 : ℝ) + ε) := by
  let _ : NeZero (NumberField.discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr hdisc.ne⟩
  set f := PaperLib.NumberField.cubicDihedralNewform K hdeg hdisc
  have hconj_coeff : ∀ n : ℕ, normCoeff f.conj n = normCoeff f n :=
    normCoeff_conj_eq_of_isSelfDual f
      (PaperLib.NumberField.isSelfDual_cubicDihedralNewform K hdeg hdisc)
  have hconj_head : ∀ (M : ℕ) (z : ℂ), smoothHeadL f.conj M z = smoothHeadL f M z :=
    smoothHeadL_eq_of_forall_normCoeff_eq hconj_coeff
  have hconj_tail : ∀ (M : ℕ) (z : ℂ), smoothTailL f.conj M z = smoothTailL f M z :=
    smoothTailL_eq_of_forall_normCoeff_eq hconj_coeff
  obtain ⟨C_weyl, T₀, hC_weyl, hT₀, hweyl⟩ :=
    exists_cubicDihedralNewform_dyadicShell_weyl_bound K hdeg hdisc
  obtain ⟨C_rs, hC_rs, hrs⟩ := exists_rankin_selberg_sums f
  have hsum1 : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f n‖ ≤ C_rs * (M : ℝ) :=
    fun M hM ↦ (hrs M hM).2.1
  have hsum1' : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Icc 1 M, ‖normCoeff f.conj n‖ ≤ C_rs * (M : ℝ) :=
    fun M hM ↦ by simpa only [hconj_coeff] using hsum1 M hM
  obtain ⟨C_fe, hC_fe, hfe_bd⟩ := exists_norm_feFactor_le le_rfl f
  obtain ⟨C_ord, hC_ord, hord⟩ := exists_norm_L_an_exp_three_half_le le_rfl f
  set T_big : ℝ := max (2 * T₀) 256
  have hcont : Continuous (fun t : ℝ ↦
      PaperLib.HeckeRing.GL2.Newform.analyticL le_rfl f ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
    (PaperLib.HeckeRing.GL2.Newform.differentiable_analyticL le_rfl f).continuous.comp
      (by fun_prop)
  obtain ⟨C_cpt, hC_cpt⟩ :=
    (isCompact_Icc (a := -T_big) (b := T_big)).exists_bound_of_continuousOn hcont.continuousOn
  set C_q : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) / ((2 : ℝ) ^ (1 / 4 : ℝ) - 1)
  have hCq_pos : 0 < C_q :=
    div_pos (by positivity) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num)))
  set C_log : ℝ := 2 + 1 / (ε * Real.log 2)
  set G_int : ℝ := Real.sqrt (4 * Real.pi)
  set C_hi : ℝ :=
    2 * C_weyl * C_log +
      (64 * Real.exp 1 * (C_weyl + C_rs) +
       128 * Real.exp 1 * (C_weyl + C_rs) +
       256 * Real.exp 1 * C_fe * (C_q * C_weyl + C_rs) +
       512 * Real.exp 1 * C_fe * (C_weyl + C_rs)) * G_int
  refine ⟨max (max C_cpt 1) C_hi, by positivity, fun t ↦ ?_⟩
  by_cases ht_big : T_big ≤ |t|
  · have htT : 2 * T₀ ≤ |t| := (le_max_left _ _).trans ht_big
    have ht256 : 256 ≤ |t| := (le_max_right _ _).trans ht_big
    have ht_pos : 0 < |t| := by linarith
    have ht1 : 1 ≤ |t| := by linarith
    set J : ℕ := Nat.log 2 ⌊|t|⌋₊ + 1
    have hfl_pos : 1 ≤ ⌊|t|⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hM_lo : |t| ≤ ((2 ^ J : ℕ) : ℝ) := by
      have h1 : ⌊|t|⌋₊ + 1 ≤ 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) ⌊|t|⌋₊
      have h2 : |t| < (⌊|t|⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one |t|
      have h3 : (⌊|t|⌋₊ : ℝ) + 1 ≤ ((2 ^ J : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hM_ub : ((2 ^ J : ℕ) : ℝ) ≤ 2 * |t| := by
      have h1 : 2 ^ (Nat.log 2 ⌊|t|⌋₊) ≤ ⌊|t|⌋₊ := Nat.pow_log_le_self 2 (by omega)
      have h2 : (⌊|t|⌋₊ : ℝ) ≤ |t| := Nat.floor_le (abs_nonneg t)
      have h3 : ((2 ^ J : ℕ) : ℝ) = 2 * ((2 ^ (Nat.log 2 ⌊|t|⌋₊) : ℕ) : ℝ) := by
        dsimp [J]; rw [pow_succ']; push_cast; ring
      rw [h3]
      have h1' : ((2 ^ (Nat.log 2 ⌊|t|⌋₊) : ℕ) : ℝ) ≤ (⌊|t|⌋₊ : ℝ) := by exact_mod_cast h1
      linarith
    set X : ℝ := (|t| / 2) ^ ((4 : ℝ) / 3)
    have hM_le_X : ((2 ^ J : ℕ) : ℝ) ≤ X := hM_ub.trans (two_mul_le_half_rpow_four_thirds ht256)
    have hflX_ge : 2 ^ J ≤ ⌊X⌋₊ := Nat.le_floor hM_le_X
    set J_hi : ℕ := Nat.log 2 ⌊X⌋₊
    have hJ_le : J ≤ J_hi := by
      have : J = Nat.log 2 (2 ^ J) := (Nat.log_pow (by norm_num) J).symm
      rw [this]
      exact Nat.log_mono_right hflX_ge
    have hN_ub : ((2 ^ J_hi : ℕ) : ℝ) ≤ X := by
      have h1 : 2 ^ J_hi ≤ ⌊X⌋₊ := Nat.pow_log_le_self 2 (by
        have : 1 ≤ 2 ^ J := Nat.one_le_two_pow; omega)
      exact (by exact_mod_cast h1 : ((2 ^ J_hi : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hN_lo : X / 2 ≤ ((2 ^ J_hi : ℕ) : ℝ) := by
      have h1 : ⌊X⌋₊ + 1 ≤ 2 ^ (J_hi + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊X⌋₊
      have h2 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
      have h3 : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (J_hi + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_add, Nat.cast_one, pow_succ', Nat.cast_mul, Nat.cast_ofNat] at h3
      linarith
    have hJ_log : (J + 1 : ℝ) ≤ C_log * |t| ^ ε := by
      have hpow_le : (2 : ℝ) ^ (Nat.log 2 ⌊|t|⌋₊) ≤ |t| := by
        have h1 : 2 ^ (Nat.log 2 ⌊|t|⌋₊) ≤ ⌊|t|⌋₊ := Nat.pow_log_le_self 2 (by omega)
        exact (by exact_mod_cast h1 : (2 : ℝ) ^ (Nat.log 2 ⌊|t|⌋₊) ≤ (⌊|t|⌋₊ : ℝ)).trans
          (Nat.floor_le (abs_nonneg t))
      have hlog1 : (Nat.log 2 ⌊|t|⌋₊ : ℝ) * Real.log 2 ≤ Real.log |t| := by
        have := Real.log_le_log (pow_pos zero_lt_two _) hpow_le
        rwa [Real.log_pow] at this
      have hlog2 : Real.log |t| ≤ |t| ^ ε / ε := by
        have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos ε)
        rw [Real.log_rpow ht_pos] at this
        rw [le_div_iff₀ hε]; linarith
      have hlog3 : (Nat.log 2 ⌊|t|⌋₊ : ℝ) ≤ |t| ^ ε / (ε * Real.log 2) := by
        rw [le_div_iff₀ (mul_pos hε (Real.log_pos one_lt_two))]
        have := (le_div_iff₀ hε).mp hlog2
        nlinarith [Real.log_pos one_lt_two]
      have h1_le : (1 : ℝ) ≤ |t| ^ ε := Real.one_le_rpow ht1 hε.le
      have hJ_cast : (J + 1 : ℝ) = (Nat.log 2 ⌊|t|⌋₊ : ℝ) + 2 := by
        dsimp [J]; push_cast; ring
      rw [hJ_cast]
      dsimp [C_log]
      calc (Nat.log 2 ⌊|t|⌋₊ : ℝ) + 2
          ≤ |t| ^ ε / (ε * Real.log 2) + 2 * |t| ^ ε := by linarith
        _ = (2 + 1 / (ε * Real.log 2)) * |t| ^ ε := by ring
    set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    have hL_eq :
        PaperLib.HeckeRing.GL2.Newform.analyticL le_rfl f s = newformAnalyticL le_rfl f s := by
      rw [PaperLib.HeckeRing.GL2.Newform.analyticL_def]; rfl
    rw [hL_eq, L_an_smooth_decomp_half le_rfl f hC_rs hC_rs hC_fe hC_ord hsum1 hsum1' hfe_bd hord
      (M := 2 ^ J) Nat.one_le_two_pow t]
    simp only [hconj_head, hconj_tail]
    have hJ_ub_t : ((2 ^ J : ℕ) : ℝ) ≤ 2 * |t| ^ ((4 : ℝ) / 3) := by
      calc ((2 ^ J : ℕ) : ℝ) ≤ 2 * |t| := hM_ub
        _ ≤ (|t| / 2) ^ ((4 : ℝ) / 3) := two_mul_le_half_rpow_four_thirds ht256
        _ ≤ |t| ^ ((4 : ℝ) / 3) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ ≤ 2 * |t| ^ ((4 : ℝ) / 3) := by linarith [Real.rpow_nonneg (abs_nonneg t) (4 / 3 : ℝ)]
    have hT1 : ‖smoothHeadL f (2 ^ J) s‖ ≤ C_weyl * C_log * |t| ^ ((1 / 3 : ℝ) + ε) := by
      have h := norm_smoothHeadL_pow_two_le_weyl f hweyl (σ := 1 / 2) (τ := t)
        (by norm_num) (by norm_num) (by linarith) hJ_ub_t
      simp only [sub_self, Real.rpow_zero, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at h
      have hpow : |t| ^ ε * |t| ^ ((1 : ℝ) / 3) = |t| ^ ((1 / 3 : ℝ) + ε) := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      calc ‖smoothHeadL f (2 ^ J) s‖
          ≤ C_weyl * ((J : ℝ) + 1) * |t| ^ ((1 : ℝ) / 3) := by simpa [s] using h
        _ ≤ C_weyl * (C_log * |t| ^ ε) * |t| ^ ((1 : ℝ) / 3) := by gcongr
        _ = C_weyl * C_log * (|t| ^ ε * |t| ^ ((1 : ℝ) / 3)) := by ring
        _ = C_weyl * C_log * |t| ^ ((1 / 3 : ℝ) + ε) := by rw [hpow]
    have hT2 : ‖feFactor f s * smoothHeadL f (2 ^ J) (1 - s)‖ ≤
        C_weyl * C_log * |t| ^ ((1 / 3 : ℝ) + ε) := by
      rw [norm_mul, norm_feFactor_half_eq_one le_rfl f t, one_mul]
      have h1s : 1 - s = ((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [s]; ring
      rw [h1s]
      have h := norm_smoothHeadL_pow_two_le_weyl f hweyl (σ := 1 / 2) (τ := -t)
        (by norm_num) (by norm_num) (by rw [abs_neg]; linarith) (by rwa [abs_neg])
      simp only [sub_self, Real.rpow_zero, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one, abs_neg] at h
      have hpow : |t| ^ ε * |t| ^ ((1 : ℝ) / 3) = |t| ^ ((1 / 3 : ℝ) + ε) := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      calc ‖smoothHeadL f (2 ^ J) _‖
          ≤ C_weyl * ((J : ℝ) + 1) * |t| ^ ((1 : ℝ) / 3) := h
        _ ≤ C_weyl * (C_log * |t| ^ ε) * |t| ^ ((1 : ℝ) / 3) := by gcongr
        _ = C_weyl * C_log * (|t| ^ ε * |t| ^ ((1 : ℝ) / 3)) := by ring
        _ = C_weyl * C_log * |t| ^ ((1 / 3 : ℝ) + ε) := by rw [hpow]
    have hT3 := norm_integral_le_const_mul_gaussian
      (bound_term3_integrand f hC_weyl hC_rs hT₀ hsum1 hweyl htT ht256 hM_ub)
    have hT4 := norm_integral_le_const_mul_gaussian
      (bound_term4_integrand le_rfl f hC_weyl hC_rs hT₀ hsum1 hweyl htT ht256 hJ_le hM_ub
        hN_lo hN_ub)
    have hT5 := norm_integral_le_const_mul_gaussian
      (bound_term5_integrand f hC_weyl hC_rs hC_fe hsum1 hfe_bd hweyl htT ht256 hM_ub)
    have hT6 := norm_integral_le_const_mul_gaussian
      (bound_term6_integrand le_rfl f hC_weyl hC_rs hC_fe hT₀ hsum1 hfe_bd hweyl htT ht256 hJ_le
        hM_lo hN_lo hN_ub)
    have ht13_le : |t| ^ ((1 : ℝ) / 3) ≤ (1 + |t|) ^ ((1 / 3 : ℝ) + ε) := by
      calc |t| ^ ((1 : ℝ) / 3)
          ≤ |t| ^ ((1 / 3 : ℝ) + ε) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
        _ ≤ (1 + |t|) ^ ((1 / 3 : ℝ) + ε) :=
            Real.rpow_le_rpow (abs_nonneg t) (by linarith) (by positivity)
    have ht_eps_le : |t| ^ ((1 / 3 : ℝ) + ε) ≤ (1 + |t|) ^ ((1 / 3 : ℝ) + ε) :=
      Real.rpow_le_rpow (abs_nonneg t) (by linarith) (by positivity)
    have htri : ∀ a b c d e g : ℂ,
        ‖a + b + c + d - e - g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖g‖ := fun a b c d e g ↦ by
      have h1 := norm_sub_le (a + b + c + d - e) g
      have h2 := norm_sub_le (a + b + c + d) e
      have h3 := norm_add_le (a + b + c) d
      have h4 := norm_add_le (a + b) c
      have h5 := norm_add_le a b
      linarith
    refine (htri _ _ _ _ _ _).trans ?_
    calc _ ≤ C_weyl * C_log * |t| ^ ((1 / 3 : ℝ) + ε) +
              C_weyl * C_log * |t| ^ ((1 / 3 : ℝ) + ε) +
              64 * Real.exp 1 * (C_weyl + C_rs) * |t| ^ ((1 : ℝ) / 3) * G_int +
              128 * Real.exp 1 * (C_weyl + C_rs) * |t| ^ ((1 : ℝ) / 3) * G_int +
              256 * Real.exp 1 * C_fe * (C_q * C_weyl + C_rs) * |t| ^ ((1 : ℝ) / 3) * G_int +
              512 * Real.exp 1 * C_fe * (C_weyl + C_rs) * |t| ^ ((1 : ℝ) / 3) * G_int := by
            linarith [hT1, hT2, hT3, hT4, hT5, hT6]
      _ ≤ 2 * C_weyl * C_log * (1 + |t|) ^ ((1 / 3 : ℝ) + ε) +
            (64 * Real.exp 1 * (C_weyl + C_rs) +
             128 * Real.exp 1 * (C_weyl + C_rs) +
             256 * Real.exp 1 * C_fe * (C_q * C_weyl + C_rs) +
             512 * Real.exp 1 * C_fe * (C_weyl + C_rs)) * G_int *
              (1 + |t|) ^ ((1 / 3 : ℝ) + ε) := by
          have hA : 2 * C_weyl * C_log * |t| ^ ((1 / 3 : ℝ) + ε) ≤
              2 * C_weyl * C_log * (1 + |t|) ^ ((1 / 3 : ℝ) + ε) := by gcongr
          have hB : (64 * Real.exp 1 * (C_weyl + C_rs) +
              128 * Real.exp 1 * (C_weyl + C_rs) +
              256 * Real.exp 1 * C_fe * (C_q * C_weyl + C_rs) +
              512 * Real.exp 1 * C_fe * (C_weyl + C_rs)) * G_int * |t| ^ ((1 : ℝ) / 3) ≤
            (64 * Real.exp 1 * (C_weyl + C_rs) +
              128 * Real.exp 1 * (C_weyl + C_rs) +
              256 * Real.exp 1 * C_fe * (C_q * C_weyl + C_rs) +
              512 * Real.exp 1 * C_fe * (C_weyl + C_rs)) * G_int *
                (1 + |t|) ^ ((1 / 3 : ℝ) + ε) := by gcongr
          linarith
      _ = C_hi * (1 + |t|) ^ ((1 / 3 : ℝ) + ε) := by dsimp [C_hi]; ring
      _ ≤ max (max C_cpt 1) C_hi * (1 + |t|) ^ ((1 / 3 : ℝ) + ε) := by
          gcongr; exact le_max_right _ _
  · push Not at ht_big
    have ht_mem : t ∈ Set.Icc (-T_big) T_big := abs_le.mp ht_big.le
    have h1 : 1 ≤ (1 + |t|) ^ ((1 / 3 : ℝ) + ε) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
    calc ‖PaperLib.HeckeRing.GL2.Newform.analyticL le_rfl f ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C_cpt := hC_cpt t ht_mem
      _ ≤ max C_cpt 1 := le_max_left _ _
      _ ≤ max (max C_cpt 1) C_hi := le_max_left _ _
      _ ≤ max (max C_cpt 1) C_hi * (1 + |t|) ^ ((1 / 3 : ℝ) + ε) :=
          le_mul_of_one_le_right (by positivity) h1

end PaperLib.AutomorphicSubconvexity
