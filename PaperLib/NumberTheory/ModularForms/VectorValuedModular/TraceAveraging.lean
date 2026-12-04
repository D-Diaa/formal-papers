/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.NumberTheory.VectorValuedModular.Basic
public import PaperLib.NumberTheory.VectorValuedModular.SpectralAlpha
public import PaperLib.NumberTheory.ModularForms.VectorValuedModular.LocalMonodromy
public import Mathlib.LinearAlgebra.Trace

import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.LinearAlgebra.Matrix.Trace
import PaperLib.NumberTheory.ModularForms.VectorValuedModular.CyclicCharacterDimension
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Trace Averaging and Spectral Fourier Identities

This module establishes the finite-order discrete Fourier and spectral-projector identities
for `LinearMap.spectralAlpha` and `LinearMap.ker (M - 1)`, together with the finite-group
invariant averaging formulas expressing `dim M_k(ρ)` and `dim S_k(ρ)` as weighted sums of
traces of `SL(2, ℤ) ⧸ Γ` on `M_k(Γ)` and `S_k(Γ)`.

## References

- R. E. Borcherds, *Reflection groups of Lorentzian lattices*, Duke Math. J. 104 (2000),
  319–366, Section 4.
- W. Eholzer and N.-P. Skoruppa, *Modular invariance and uniqueness of conformal characters*,
  Comm. Math. Phys. 174 (1995), 117–136, Lemma 3.1.
- N.-P. Skoruppa, *Über den Zusammenhang zwischen Jacobiformen und Modulformen halbganzen
  Gewichts*, Bonner Mathematische Schriften 159, 1985, Satz 2.3.
-/

public noncomputable section

universe u

open ModularForm

namespace PaperLib.VectorValuedModular

open UpperHalfPlane Matrix Matrix.SpecialLinearGroup Subgroup
open TauCeti Complex
open scoped MatrixGroups ModularForm Manifold

/-! ### 1. Finite-Order Fourier Identities and Lagrange Spectral Projectors -/

private lemma exp_two_pi_I_div_ne_one {m r : ℕ} (hr1 : 0 < r) (hrm : r < m) :
    Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)) ≠ 1 := by
  intro h1
  have hm : 0 < m := lt_trans hr1 hrm
  have hmod := (exp_int_div_eq_one_iff_emod_eq_zero hm (r : ℤ)).mp (by simpa using h1)
  have hlt : (r : ℤ) % (m : ℤ) = (r : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
  omega

private lemma exp_neg_two_pi_I_div_ne_one {m r : ℕ} (hr1 : 0 < r) (hrm : r < m) :
    Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)) ≠ 1 := by
  intro h1
  have hinv : Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)) = 1 := by
    have hneg : -(2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (m : ℂ)) =
        -2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ) := by ring
    rw [← inv_eq_one, ← Complex.exp_neg, hneg, h1]
  exact exp_two_pi_I_div_ne_one hr1 hrm hinv

private lemma sum_geom_root_of_unity {m : ℕ} {z : ℂ} (hz1 : z ≠ 1) (hzm : z ^ m = 1) :
    ∑ r ∈ Finset.range m, z ^ r = 0 := by
  have h := mul_geom_sum z m
  rw [hzm, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hz1)

private lemma sum_inv_one_sub_exp {m : ℕ} (hm : 0 < m) :
    ∑ r ∈ Finset.Ico 1 m,
      (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)))⁻¹ =
      ((m : ℂ) - 1) / 2 := by
  set S := ∑ r ∈ Finset.Ico 1 m,
    (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)))⁻¹
  have hrev : S = ∑ r ∈ Finset.Ico 1 m,
      (1 - Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)))⁻¹ := by
    dsimp only [S]
    refine Finset.sum_bij (fun r _ ↦ m - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Ico] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_Ico] at hr₁ hr₂; omega
    · intro r hr; simp only [Finset.mem_Ico] at hr
      exact ⟨m - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; simp only [Finset.mem_Ico] at hr
      congr 2
      have hsub : 2 * (Real.pi : ℂ) * Complex.I * ((m - r : ℕ) : ℂ) / (m : ℂ) =
          -2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ) + (1 : ℤ) * (2 * Real.pi * Complex.I) := by
        rw [Nat.cast_sub hr.2.le]
        have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        push_cast; field_simp [hmC]; ring
      rw [hsub, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h2S : S + S = ((m : ℂ) - 1) := by
    conv_rhs =>
      rw [show ((m : ℂ) - 1) = ∑ _r ∈ Finset.Ico 1 m, (1 : ℂ) by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hm, Nat.cast_one]]
    conv_lhs => rhs; rw [hrev]
    dsimp only [S]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Finset.mem_Ico] at hr
    set w := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ))
    have hw_ne1 : w ≠ 1 := exp_two_pi_I_div_ne_one hr.1 hr.2
    have hw_ne0 : w ≠ 0 := Complex.exp_ne_zero _
    have hwinv : Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)) = w⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [hwinv]
    have h1 : 1 - w⁻¹ ≠ 0 := by
      intro h0
      have : w⁻¹ = 1 := sub_eq_zero.mp h0 |>.symm
      exact hw_ne1 (inv_eq_one.mp this)
    have h2 : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne1.symm
    field_simp [h1, h2, hw_ne0]
    ring
  linear_combination h2S / 2

private lemma scalarAlpha_fourier_exp {m : ℕ} (hm : 0 < m) {j : ℕ} (hj : j < m) :
    1 / 2 - scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ))) =
      1 / (2 * (m : ℂ)) + (1 / (m : ℂ)) *
        ∑ r ∈ Finset.Ico 1 m,
          (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ))) ^ r /
            (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ))) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsc : ∀ n : ℕ, n < m →
      scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (m : ℂ))) =
        (n : ℂ) / (m : ℂ) := fun n hn ↦ by
    have h := scalarAlpha_exp_int_div hm (n : ℤ)
    have hmod : (n : ℤ) % (m : ℤ) = (n : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    simpa [hmod] using h
  -- Prove by induction on `j < m`.
  induction j with
  | zero =>
    rw [hsc 0 hm]
    simp only [Nat.cast_zero, zero_div, sub_zero, mul_zero, Complex.exp_zero, one_pow, one_div]
    rw [sum_inv_one_sub_exp hm]
    field_simp [hmC]; ring
  | succ j ih =>
    have hj_lt : j < m := Nat.lt_of_succ_lt hj
    have ih' := ih hj_lt
    rw [hsc (j + 1) hj]
    rw [hsc j hj_lt] at ih'
    have hdiff : ∑ r ∈ Finset.Ico 1 m,
        ((Complex.exp (2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) / (m : ℂ))) ^ r -
          (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ))) ^ r) /
          (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ))) = -1 := by
      have hterm : ∀ r ∈ Finset.Ico 1 m,
          ((Complex.exp (2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) / (m : ℂ))) ^ r -
            (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ))) ^ r) /
            (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ))) =
          (Complex.exp (2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) / (m : ℂ))) ^ r := by
        intro r hr
        simp only [Finset.mem_Ico] at hr
        have hden : 1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)) ≠ 0 :=
          sub_ne_zero.mpr (exp_neg_two_pi_I_div_ne_one hr.1 hr.2).symm
        rw [div_eq_iff hden]
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_sub, mul_one, ← Complex.exp_add]
        congr 2
        push_cast; ring
      rw [Finset.sum_congr rfl hterm]
      set z := Complex.exp (2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) / (m : ℂ))
      have hz1 : z ≠ 1 := exp_two_pi_I_div_ne_one (Nat.succ_pos j) hj
      have hzm : z ^ m = 1 := by
        dsimp only [z]
        rw [← Complex.exp_nat_mul]
        have harg : (m : ℕ) * (2 * (Real.pi : ℂ) * Complex.I * ((j + 1 : ℕ) : ℂ) / (m : ℂ)) =
            ((j + 1 : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hmC]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hsum0 := sum_geom_root_of_unity hz1 hzm
      have hsplit : ∑ r ∈ Finset.range m, z ^ r = 1 + ∑ r ∈ Finset.Ico 1 m, z ^ r := by
        have := Finset.sum_eq_sum_Ico_succ_bot hm (fun r ↦ z ^ r)
        rw [← Nat.Ico_zero_eq_range, this, pow_zero]
      linear_combination hsum0 - hsplit
    have hsub_sum :
        (∑ r ∈ Finset.Ico 1 m,
          (Complex.exp (2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) / (m : ℂ))) ^ r /
            (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)))) -
        (∑ r ∈ Finset.Ico 1 m,
          (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ))) ^ r /
            (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)))) = -1 := by
      rw [← Finset.sum_sub_distrib]
      simpa [sub_div] using hdiff
    have hcast : ((j + 1 : ℕ) : ℂ) / (m : ℂ) = (j : ℂ) / (m : ℂ) + 1 / (m : ℂ) := by
      push_cast; ring
    rw [hcast]
    linear_combination ih' - (1 / (m : ℂ)) * hsub_sum

private lemma exists_exp_of_pow_eq_one {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) :
    ∃ j < m, ζ = Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, zero_pow hm.ne'] at hζ; exact zero_ne_one hζ
  have hnorm : ‖ζ‖ = 1 := by
    have h1 : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, hζ, norm_one]
    have hnn : 0 ≤ ‖ζ‖ := norm_nonneg ζ
    nlinarith [pow_left_inj₀ hnn zero_le_one hm.ne' |>.mp (h1.trans (one_pow m).symm)]
  have hexp : Complex.exp (Complex.arg ζ * Complex.I) = ζ := by
    have h := Complex.norm_mul_exp_arg_mul_I ζ
    rwa [hnorm, Complex.ofReal_one, one_mul] at h
  have hpow : Complex.exp ((m : ℕ) * (Complex.arg ζ * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, hexp, hζ]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hpow
  have harg : Complex.arg ζ * Complex.I =
      2 * Real.pi * Complex.I * (n : ℂ) / (m : ℂ) := by
    apply mul_left_cancel₀ hmC
    have : (m : ℂ) * (Complex.arg ζ * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
      simpa using hn
    rw [this]; field_simp [hmC]
  set r : ℤ := n % (m : ℤ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg n (Int.natCast_ne_zero.mpr hm.ne')
  have hr_lt : r < (m : ℤ) := Int.emod_lt_of_pos n (Int.natCast_pos.mpr hm)
  refine ⟨r.toNat, by omega, ?_⟩
  rw [← hexp, harg]
  have hdiv : n = (m : ℤ) * (n / (m : ℤ)) + r := (Int.mul_ediv_add_emod n (m : ℤ)).symm
  have hr_eq : (r.toNat : ℂ) = (r : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hr_nn
  rw [hr_eq]
  have hsplit : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (m : ℂ) =
      2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ) +
        ((n / (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hnC : (n : ℂ) = (m : ℂ) * ((n / (m : ℤ) : ℤ) : ℂ) + (r : ℂ) := by exact_mod_cast hdiv
    rw [hnC]; field_simp [hmC]; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Discrete Fourier expansion of `1 / 2 - scalarAlpha ζ` for any `m`-th root of unity `ζ`. -/
theorem scalarAlpha_fourier {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) :
    1 / 2 - scalarAlpha ζ =
      1 / (2 * (m : ℂ)) + (1 / (m : ℂ)) *
        ∑ r ∈ Finset.Ico 1 m,
          ζ ^ r / (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ))) := by
  obtain ⟨j, hj, rfl⟩ := exists_exp_of_pow_eq_one hm hζ
  exact scalarAlpha_fourier_exp hm hj

/-- Discrete Fourier indicator of `ζ = 1` for any `m`-th root of unity `ζ`. -/
theorem indicator_eq_one_fourier {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) :
    (if ζ = 1 then (1 : ℂ) else 0) = (1 / (m : ℂ)) * ∑ r ∈ Finset.range m, ζ ^ r := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  by_cases h1 : ζ = 1
  · subst h1
    simp only [↓reduceIte, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp [hmC]
  · simp only [h1, ↓reduceIte, sum_geom_root_of_unity h1 hζ, mul_zero]

private lemma trace_eq_finrank_range_of_idempotent {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {P : Module.End ℂ W} (hP : P * P = P) :
    LinearMap.trace ℂ W P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]
      rintro x ⟨⟨y, rfl⟩, hx⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hx
      have hPy : P (P y) = P y := congrFun (congrArg DFunLike.coe hP) y
      rw [← hPy, hx]
      exact Submodule.zero_mem _
    · rw [eq_top_iff]
      intro x _
      have h1 : P x ∈ LinearMap.range P := ⟨x, rfl⟩
      have h2 : x - P x ∈ LinearMap.ker P := by
        rw [LinearMap.mem_ker, map_sub]
        have hPx : P (P x) = P x := congrFun (congrArg DFunLike.coe hP) x
        rw [hPx, sub_self]
      have hx : x = P x + (x - P x) := by abel
      rw [hx]
      exact Submodule.add_mem_sup h1 h2
  let e := Submodule.prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) hcompl
  let b1 := Module.finBasis ℂ (LinearMap.range P)
  let b2 := Module.finBasis ℂ (LinearMap.ker P)
  let b := (b1.prod b2).map e
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sum_type]
  have hleft : ∀ i, LinearMap.toMatrix b b P (Sum.inl i) (Sum.inl i) = 1 := fun i ↦ by
    rw [LinearMap.toMatrix_apply]
    have hb : b (Sum.inl i) = (b1 i : W) := by simp [b, e]
    have hPb : P (b1 i : W) = (b1 i : W) := by
      rcases (b1 i).2 with ⟨y, hy⟩
      rw [← hy]; exact congrFun (congrArg DFunLike.coe hP) y
    rw [hb, hPb, ← hb, b.repr_self, Finsupp.single_eq_same]
  have hright : ∀ j, LinearMap.toMatrix b b P (Sum.inr j) (Sum.inr j) = 0 := fun j ↦ by
    rw [LinearMap.toMatrix_apply]
    have hb : b (Sum.inr j) = (b2 j : W) := by simp [b, e]
    have hPb : P (b2 j : W) = 0 := LinearMap.mem_ker.mp (b2 j).2
    rw [hb, hPb, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  simp [hleft, hright]

/-- Spectral decomposition of traces of powers of an endomorphism `M` with `M ^ m = 1`. -/
theorem spectral_decomposition_of_pow_eq_one {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {M : Module.End ℂ W} {m : ℕ} (hm : 0 < m) (hM : M ^ m = 1) :
    ∀ r : ℕ, LinearMap.trace ℂ W (M ^ r) =
      ∑ j ∈ Finset.range m,
        (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ))) ^ r *
          (Module.finrank ℂ (LinearMap.ker
            (M - Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) • 1)) : ℂ) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let ζ : ℕ → ℂ := fun j ↦ Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ))
  have hζ_pow : ∀ j, ζ j ^ m = 1 := fun j ↦ by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]
    have harg : (m : ℕ) * (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (m : ℂ)) =
        (j : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hmC]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  let P : ℕ → Module.End ℂ W := fun j ↦
    (1 / (m : ℂ)) • ∑ t ∈ Finset.range m, ((ζ j)⁻¹ ^ t) • (M ^ t)
  have hM_mul_P : ∀ j, M * P j = ζ j • P j := fun j ↦ by
    dsimp only [P]
    rw [mul_smul_comm, smul_smul, mul_comm (ζ j), ← smul_smul]
    congr 1
    rw [Finset.mul_sum, Finset.smul_sum]
    have hshift : ∑ t ∈ Finset.range m, M * ((ζ j)⁻¹ ^ t • M ^ t) =
        ∑ t ∈ Finset.range m, (ζ j)⁻¹ ^ t • M ^ (t + 1) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [mul_smul_comm, ← pow_succ']
    rw [hshift]
    have hreidx : ∑ t ∈ Finset.range m, (ζ j)⁻¹ ^ t • M ^ (t + 1) =
        ∑ t ∈ Finset.range m, (ζ j * (ζ j)⁻¹ ^ t) • M ^ t := by
      have hζ0 : ζ j ≠ 0 := Complex.exp_ne_zero _
      refine Finset.sum_bij (fun t _ ↦ (t + 1) % m) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_range] at ht₁ ht₂
        by_cases h1 : t₁ + 1 < m <;> by_cases h2 : t₂ + 1 < m
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
        · have h2' : t₂ + 1 = m := by omega
          rw [Nat.mod_eq_of_lt h1, h2', Nat.mod_self] at heq; omega
        · have h1' : t₁ + 1 = m := by omega
          rw [h1', Nat.mod_self, Nat.mod_eq_of_lt h2] at heq; omega
        · omega
      · intro s hs; simp only [Finset.mem_range] at hs
        by_cases hs0 : s = 0
        · refine ⟨m - 1, Finset.mem_range.mpr (by omega), ?_⟩
          rw [Nat.sub_add_cancel hm, Nat.mod_self, hs0]
        · refine ⟨s - 1, Finset.mem_range.mpr (by omega), ?_⟩
          rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hs]
      · intro t ht; simp only [Finset.mem_range] at ht
        by_cases hlt : t + 1 < m
        · rw [Nat.mod_eq_of_lt hlt]
          congr 1
          rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]
        · have htm : t + 1 = m := by omega
          rw [htm, Nat.mod_self, pow_zero, hM, pow_zero, mul_one]
          have hinv : (ζ j)⁻¹ ^ t = ζ j := by
            apply mul_left_cancel₀ (inv_ne_zero hζ0)
            rw [← pow_succ', htm, inv_pow, hζ_pow j, inv_one, inv_mul_cancel₀ hζ0]
          rw [hinv]
    rw [hreidx]
    refine Finset.sum_congr rfl fun t _ ↦ by rw [smul_smul]
  have hMpow_mul_P : ∀ j r, M ^ r * P j = (ζ j) ^ r • P j := fun j r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, hM_mul_P, smul_smul, ← pow_succ]
  have hP_idem : ∀ j, P j * P j = P j := fun j ↦ by
    conv_lhs => lhs; dsimp only [P]
    rw [smul_mul_assoc, Finset.sum_mul]
    have hterm : ∀ t ∈ Finset.range m, ((ζ j)⁻¹ ^ t • M ^ t) * P j = P j := fun t _ ↦ by
      rw [smul_mul_assoc, hMpow_mul_P, smul_smul, ← mul_pow,
        inv_mul_cancel₀ (Complex.exp_ne_zero _), one_pow, one_smul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℂ m (P j), smul_smul, one_div, inv_mul_cancel₀ hmC, one_smul]
  have hrange_P : ∀ j, LinearMap.range (P j) = LinearMap.ker (M - ζ j • 1) := fun j ↦ by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      change M (P j v) - ζ j • P j v = 0
      rw [sub_eq_zero]
      exact congrFun (congrArg DFunLike.coe (hM_mul_P j)) v
    · intro hw
      rw [LinearMap.mem_ker] at hw
      change M w - ζ j • w = 0 at hw
      rw [sub_eq_zero] at hw
      have hMw : ∀ t : ℕ, (M ^ t) w = (ζ j ^ t) • w := fun t ↦ by
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hw, smul_smul, ← pow_succ]
      refine ⟨w, ?_⟩
      dsimp only [P]
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, hMw, smul_smul]
      have h1 : ∀ t ∈ Finset.range m, ((ζ j)⁻¹ ^ t * ζ j ^ t) • w = w := fun t _ ↦ by
        rw [← mul_pow, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_pow, one_smul]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℂ m w, smul_smul, one_div, inv_mul_cancel₀ hmC, one_smul]
  have hsum_P : ∑ j ∈ Finset.range m, P j = 1 := by
    dsimp only [P]
    rw [← Finset.smul_sum, Finset.sum_comm]
    have hinner : ∀ t ∈ Finset.range m,
        ∑ j ∈ Finset.range m, (ζ j)⁻¹ ^ t • M ^ t =
          if t = 0 then (m : ℂ) • (1 : Module.End ℂ W) else 0 := fun t ht ↦ by
      rw [← Finset.sum_smul]
      by_cases ht0 : t = 0
      · subst ht0
        simp only [pow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ↓reduceIte]
      · simp only [ht0, ↓reduceIte]
        have hzero : ∑ j ∈ Finset.range m, (ζ j)⁻¹ ^ t = 0 := by
          have hrew : ∀ j, (ζ j)⁻¹ ^ t =
              (Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) / (m : ℂ))) ^ j := fun j ↦ by
            dsimp only [ζ]
            rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
            congr 1; ring
          simp_rw [hrew]
          refine sum_geom_root_of_unity
            (exp_neg_two_pi_I_div_ne_one (Nat.pos_of_ne_zero ht0) (Finset.mem_range.mp ht)) ?_
          rw [← Complex.exp_nat_mul]
          have harg : (m : ℕ) * (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) / (m : ℂ)) =
              ((-(t : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            rw [Int.cast_neg, Int.cast_natCast]; field_simp [hmC]
          rw [harg, Complex.exp_int_mul_two_pi_mul_I]
        rw [hzero, zero_smul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp only [Finset.mem_range.mpr hm, ↓reduceIte, smul_smul, one_div, inv_mul_cancel₀ hmC,
      one_smul]
  intro r
  have hMr : M ^ r = ∑ j ∈ Finset.range m, (ζ j) ^ r • P j := by
    calc
      M ^ r = M ^ r * 1 := (mul_one _).symm
      _ = M ^ r * ∑ j ∈ Finset.range m, P j := by rw [hsum_P]
      _ = ∑ j ∈ Finset.range m, M ^ r * P j := Finset.mul_sum _ _ _
      _ = ∑ j ∈ Finset.range m, (ζ j) ^ r • P j := Finset.sum_congr rfl fun j _ ↦ hMpow_mul_P j r
  rw [hMr, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, trace_eq_finrank_range_of_idempotent (hP_idem j), hrange_P j]

/-- Dimension of `ker (M - 1)` as the average of traces of `M ^ r` for `M ^ m = 1`. -/
theorem finrank_ker_sub_one_eq_avg_trace {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {M : Module.End ℂ W} {m : ℕ} (hm : 0 < m) (hM : M ^ m = 1) :
    (Module.finrank ℂ (LinearMap.ker (M - 1)) : ℂ) =
      (1 / (m : ℂ)) * ∑ r ∈ Finset.range m, LinearMap.trace ℂ W (M ^ r) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp_rw [spectral_decomposition_of_pow_eq_one hm hM]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range m,
      (1 / (m : ℂ)) * ∑ r ∈ Finset.range m,
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) ^ r *
          (Module.finrank ℂ (LinearMap.ker
            (M - Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) • 1)) : ℂ) =
      if j = 0 then (Module.finrank ℂ (LinearMap.ker (M - 1)) : ℂ) else 0 := fun j hj ↦ by
    rw [← Finset.sum_mul, ← mul_assoc]
    have hpow : Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) ^ m = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (m : ℕ) * (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (m : ℂ)) =
          (j : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hmC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [← indicator_eq_one_fourier hm hpow]
    by_cases hj0 : j = 0
    · subst hj0
      have h0 : Complex.exp (2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) / (m : ℂ)) = 1 := by simp
      rw [h0, one_smul]; simp
    · have hne := exp_two_pi_I_div_ne_one (Nat.pos_of_ne_zero hj0) (Finset.mem_range.mp hj)
      simp [hj0, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range.mpr hm, ↓reduceIte]

/-- Fourier trace formula for `(dim W) / 2 - LinearMap.spectralAlpha M` when `M ^ m = 1`. -/
theorem spectralAlpha_eq_trace_fourier {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {M : Module.End ℂ W} {m : ℕ} (hm : 0 < m) (hM : M ^ m = 1) :
    (Module.finrank ℂ W : ℂ) / 2 - LinearMap.spectralAlpha M =
      (Module.finrank ℂ W : ℂ) / (2 * (m : ℂ)) + (1 / (m : ℂ)) *
        ∑ r ∈ Finset.Ico 1 m,
          LinearMap.trace ℂ W (M ^ r) /
            (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ))) := by
  have htr0 : (Module.finrank ℂ W : ℂ) =
      ∑ j ∈ Finset.range m,
        (Module.finrank ℂ (LinearMap.ker
          (M - Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) • 1)) : ℂ) := by
    have h := spectral_decomposition_of_pow_eq_one hm hM 0
    simpa [LinearMap.trace_id] using h
  rw [LinearMap.spectralAlpha_eq_sum_of_pow_eq_one hm hM]
  simp_rw [spectral_decomposition_of_pow_eq_one hm hM]
  have hsc : ∀ j ∈ Finset.range m,
      ((j : ℂ) / (m : ℂ)) =
        scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ))) := fun j hj ↦ by
    have h := scalarAlpha_exp_int_div hm (j : ℤ)
    have hmod : (j : ℤ) % (m : ℤ) = (j : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast Finset.mem_range.mp hj)
    simpa [hmod] using h.symm
  have hLHS : (Module.finrank ℂ W : ℂ) / 2 -
      ∑ j ∈ Finset.range m, ((j : ℂ) / (m : ℂ)) *
        (Module.finrank ℂ (LinearMap.ker
          (M - Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) • 1)) : ℂ) =
      ∑ j ∈ Finset.range m,
        (1 / 2 - scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)))) *
          (Module.finrank ℂ (LinearMap.ker
            (M - Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) • 1)) : ℂ) := by
    rw [htr0, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hsc j hj]; ring
  rw [hLHS]
  have hrew : ∀ j ∈ Finset.range m,
      (1 / 2 - scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)))) *
        (Module.finrank ℂ (LinearMap.ker
          (M - Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) • 1)) : ℂ) =
      (1 / (2 * (m : ℂ))) *
        (Module.finrank ℂ (LinearMap.ker
          (M - Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) • 1)) : ℂ) +
      (1 / (m : ℂ)) * ∑ r ∈ Finset.Ico 1 m,
        (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) ^ r *
          (Module.finrank ℂ (LinearMap.ker
            (M - Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) • 1)) : ℂ)) /
          (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ))) := fun j hj ↦ by
    rw [scalarAlpha_fourier_exp hm (Finset.mem_range.mp hj), add_mul]
    congr 1
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_comm]
  rw [← htr0]
  congr 1
  · ring
  · congr 1
    refine Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_div]

/-! ### 2. Finite-Group Invariant Averaging and Vector-Valued Modular Forms -/

/-- Dimension of the fixed submodule of a finite group representation as the average trace. -/
theorem finrank_fixedSubmodule_eq_avg_trace {G W : Type*} [Group G] [Fintype G]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (T : G →* Module.End ℂ W) :
    (Module.finrank ℂ (Representation.invariants T) : ℂ) =
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, LinearMap.trace ℂ W (T g) := by
  have hGpos : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let P : Module.End ℂ W := (Fintype.card G : ℂ)⁻¹ • ∑ g : G, T g
  have hTG : ∀ g : G, T g * P = P := fun g ↦ by
    dsimp only [P]
    rw [mul_smul_comm, Finset.mul_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x ↦ ?_
    simp [map_mul]
  have hP_idem : P * P = P := by
    conv_lhs => lhs; dsimp only [P]
    rw [smul_mul_assoc, Finset.sum_mul]
    simp_rw [hTG]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ (Fintype.card G) P,
      smul_smul, inv_mul_cancel₀ hGpos, one_smul]
  have hrange : LinearMap.range P = Representation.invariants T := by
    ext w
    rw [LinearMap.mem_range, Representation.mem_invariants]
    constructor
    · rintro ⟨v, rfl⟩ g
      exact congrFun (congrArg DFunLike.coe (hTG g)) v
    · intro hw
      refine ⟨w, ?_⟩
      dsimp only [P]
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, hw, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℂ (Fintype.card G) w, smul_smul, inv_mul_cancel₀ hGpos,
        one_smul]
  rw [← hrange, ← trace_eq_finrank_range_of_idempotent hP_idem]
  dsimp only [P]
  rw [map_smul, map_sum, smul_eq_mul]

private def blockAction {d : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (A : Matrix (Fin d) (Fin d) ℂ) (L : Module.End ℂ M) : Module.End ℂ (Fin d → M) where
  toFun f i := ∑ j : Fin d, A i j • L (f j)
  map_add' f g := by ext i; simp [Finset.sum_add_distrib, smul_add]
  map_smul' c f := by
    ext i
    simp only [Finset.smul_sum, Pi.smul_apply, map_smul, smul_smul]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [RingHom.id_apply, mul_comm]

private lemma trace_blockAction {d : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (A : Matrix (Fin d) (Fin d) ℂ) (L : Module.End ℂ M) :
    LinearMap.trace ℂ (Fin d → M) (blockAction A L) = Matrix.trace A * LinearMap.trace ℂ M L := by
  let bm := Module.finBasis ℂ M
  let bp := Pi.basis (fun _ : Fin d ↦ bm)
  rw [LinearMap.trace_eq_matrix_trace ℂ bp, LinearMap.trace_eq_matrix_trace ℂ bm,
    Matrix.trace, Matrix.trace, Matrix.trace, Fintype.sum_sigma]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, bp, Pi.basis_apply, Pi.basis_repr]
  change (bm.repr (∑ j : Fin d, A i j • L (Pi.single (M := fun _ : Fin d ↦ M) i (bm a) j))) a = _
  have hsingle : (∑ j : Fin d, A i j • L (Pi.single (M := fun _ : Fin d ↦ M) i (bm a) j)) =
      A i i • L (bm a) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsingle, map_smul, Finsupp.smul_apply, smul_eq_mul]

private lemma modularForm_sum_apply {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {ι : Type*}
    (s : Finset ι) (f : ι → ModularForm (Γ.map (mapGL ℝ)) k) (τ : ℍ) :
    (∑ i ∈ s, f i) τ = ∑ i ∈ s, f i τ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma cuspForm_sum_apply {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {ι : Type*}
    (s : Finset ι) (f : ι → CuspForm (Γ.map (mapGL ℝ)) k) (τ : ℍ) :
    (∑ i ∈ s, f i) τ = ∑ i ∈ s, f i τ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- Left action of `SL(2, ℤ) ⧸ Γ` on `M_k(Γ)` via `⟦g⟧ ↦ modularFormSlash g⁻¹`. -/
def modularFormLeftRep (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [Γ.Normal] (k : ℤ) :
    (SL(2, ℤ) ⧸ Γ) →* Module.End ℂ (ModularForm (Γ.map (mapGL ℝ)) k) :=
  QuotientGroup.lift Γ
    { toFun := fun g ↦
        { toFun := modularFormSlash g⁻¹
          map_add' := modularFormSlash_add g⁻¹
          map_smul' := modularFormSlash_smul g⁻¹ }
      map_one' := by ext f z; simp [modularFormSlash_one]
      map_mul' := fun g₁ g₂ ↦ by
        ext f z
        change modularFormSlash (g₁ * g₂)⁻¹ f z = modularFormSlash g₁⁻¹ (modularFormSlash g₂⁻¹ f) z
        rw [_root_.mul_inv_rev, ← modularFormSlash_mul] }
    fun γ hγ ↦ by
      ext f z
      change modularFormSlash γ⁻¹ f z = f z
      rw [modularFormSlash_of_mem (Γ.inv_mem hγ)]

/-- Evaluation of `modularFormLeftRep` on a coset `QuotientGroup.mk g`. -/
theorem modularFormLeftRep_mk (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [Γ.Normal] (k : ℤ)
    (g : SL(2, ℤ)) (f : ModularForm (Γ.map (mapGL ℝ)) k) :
    modularFormLeftRep Γ k (QuotientGroup.mk g) f = modularFormSlash g⁻¹ f := by rfl

/-- Left action of `SL(2, ℤ) ⧸ Γ` on `S_k(Γ)` via `⟦g⟧ ↦ cuspFormSlash g⁻¹`. -/
def cuspFormLeftRep (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [Γ.Normal] (k : ℤ) :
    (SL(2, ℤ) ⧸ Γ) →* Module.End ℂ (CuspForm (Γ.map (mapGL ℝ)) k) :=
  QuotientGroup.lift Γ
    { toFun := fun g ↦
        { toFun := cuspFormSlash g⁻¹
          map_add' := cuspFormSlash_add g⁻¹
          map_smul' := cuspFormSlash_smul g⁻¹ }
      map_one' := by ext f z; simp [cuspFormSlash_one]
      map_mul' := fun g₁ g₂ ↦ by
        ext f z
        change cuspFormSlash (g₁ * g₂)⁻¹ f z = cuspFormSlash g₁⁻¹ (cuspFormSlash g₂⁻¹ f) z
        rw [_root_.mul_inv_rev, ← cuspFormSlash_mul] }
    fun γ hγ ↦ by
      ext f z
      change cuspFormSlash γ⁻¹ f z = f z
      rw [cuspFormSlash_of_mem (Γ.inv_mem hγ)]

/-- Evaluation of `cuspFormLeftRep` on a coset `QuotientGroup.mk g`. -/
theorem cuspFormLeftRep_mk (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [Γ.Normal] (k : ℤ)
    (g : SL(2, ℤ)) (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    cuspFormLeftRep Γ k (QuotientGroup.mk g) f = cuspFormSlash g⁻¹ f := by rfl

/-- Dimension of `VectorValuedModularForm ρ k` as the average product of traces over `SL(2, ℤ) ⧸ Γ`.
-/
theorem finrank_vectorValuedModularForm_eq_avg_trace
    {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : SL(2, ℤ) →* Module.End ℂ V) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [Γ.Normal]
    [Fintype (SL(2, ℤ) ⧸ Γ)] (hΓker : Γ ≤ ρ.ker) (k : ℤ) :
    (Module.finrank ℂ (VectorValuedModularForm ρ k) : ℂ) =
      (Fintype.card (SL(2, ℤ) ⧸ Γ) : ℂ)⁻¹ *
        ∑ g : SL(2, ℤ) ⧸ Γ,
          LinearMap.trace ℂ V (QuotientGroup.lift Γ ρ (fun _ hγ ↦ hΓker hγ) g) *
            LinearMap.trace ℂ (ModularForm (Γ.map (mapGL ℝ)) k) (modularFormLeftRep Γ k g) := by
  let b := Module.finBasis ℂ V
  let d := Module.finrank ℂ V
  let ρQ : (SL(2, ℤ) ⧸ Γ) →* Module.End ℂ V := QuotientGroup.lift Γ ρ (fun _ hγ ↦ hΓker hγ)
  let A : (SL(2, ℤ) ⧸ Γ) → Matrix (Fin d) (Fin d) ℂ := fun g ↦ LinearMap.toMatrix b b (ρQ g)
  let T : (SL(2, ℤ) ⧸ Γ) →* Module.End ℂ (Fin d → ModularForm (Γ.map (mapGL ℝ)) k) :=
    { toFun := fun g ↦ blockAction (A g) (modularFormLeftRep Γ k g)
      map_one' := by
        apply LinearMap.ext; intro f; funext i; ext z
        change (∑ j : Fin d, A 1 i j • modularFormLeftRep Γ k 1 (f j)) z = f i z
        dsimp only [A]
        rw [map_one (f := ρQ), map_one (f := modularFormLeftRep Γ k), LinearMap.toMatrix_one]
        simp [Matrix.one_apply]
      map_mul' := fun g₁ g₂ ↦ by
        apply LinearMap.ext; intro f; funext i; ext z
        change (∑ j : Fin d, A (g₁ * g₂) i j • modularFormLeftRep Γ k (g₁ * g₂) (f j)) z =
          (∑ l : Fin d, A g₁ i l • modularFormLeftRep Γ k g₁
            (∑ j : Fin d, A g₂ l j • modularFormLeftRep Γ k g₂ (f j))) z
        dsimp only [A]
        rw [map_mul (f := ρQ), map_mul (f := modularFormLeftRep Γ k), LinearMap.toMatrix_mul]
        simp only [mul_apply_eq_comp, map_sum, map_smul, Finset.smul_sum, smul_smul,
          Matrix.mul_apply, Finset.sum_mul, modularForm_sum_apply, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm] }
  let e : VectorValuedModularForm ρ k ≃ₗ[ℂ] Representation.invariants T :=
    { toFun := fun F ↦
        ⟨fun i ↦
          { toFun := fun τ ↦ b.coord i (F τ)
            slash_action_eq' := by
              rintro _ ⟨γ, hγ, rfl⟩
              rw [F.slash_mapGL_comp_dual (b.coord i) γ, MonoidHom.mem_ker.mp (hΓker hγ)]; rfl
            holo' := F.holo (b.coord i)
            bdd_at_cusps' := fun hc ↦
              (OnePoint.isBoundedAt_iff_forall_SL2Z
                (hc.mono (Subgroup.map_le_range (mapGL ℝ) Γ))).mpr
                fun M _ ↦ F.slash_comp_dual (b.coord i) M ▸
                  F.bdd_at_infty ((b.coord i).comp (ρ M)) },
          Representation.mem_invariants _ _ |>.mpr fun g ↦ by
            induction g using QuotientGroup.induction_on with
            | H g =>
              ext i τ
              let Fcomp : Fin d → ModularForm (Γ.map (mapGL ℝ)) k := fun j ↦
                { toFun := fun τ ↦ b.coord j (F τ)
                  slash_action_eq' := by
                    rintro _ ⟨γ, hγ, rfl⟩
                    rw [F.slash_mapGL_comp_dual (b.coord j) γ, MonoidHom.mem_ker.mp (hΓker hγ)]; rfl
                  holo' := F.holo (b.coord j)
                  bdd_at_cusps' := fun hc ↦
                    (OnePoint.isBoundedAt_iff_forall_SL2Z
                      (hc.mono (Subgroup.map_le_range (mapGL ℝ) Γ))).mpr
                      fun M _ ↦ F.slash_comp_dual (b.coord j) M ▸
                        F.bdd_at_infty ((b.coord j).comp (ρ M)) }
              change (∑ j : Fin d, A (QuotientGroup.mk g) i j •
                modularFormLeftRep Γ k (QuotientGroup.mk g) (Fcomp j)) τ = b.coord i (F τ)
              rw [modularForm_sum_apply]
              simp only [A, ρQ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, QuotientGroup.lift_mk,
                modularFormLeftRep_mk, modularFormSlash_coe]
              have hcomp : ∀ j : Fin d, ((Fcomp j : ℍ → ℂ) ∣[k] g⁻¹) τ =
                  b.coord j (ρ g⁻¹ (F τ)) := fun j ↦
                congrFun (F.slash_comp_dual (b.coord j) g⁻¹) τ
              simp_rw [hcomp]
              have hsum : ∑ j : Fin d, LinearMap.toMatrix b b (ρ g) i j *
                  b.coord j (ρ g⁻¹ (F τ)) = b.coord i (ρ g (ρ g⁻¹ (F τ))) := by
                have hrepr := b.sum_repr (ρ g⁻¹ (F τ))
                conv_rhs => rw [← hrepr, map_sum, map_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [map_smul, map_smul, smul_eq_mul, LinearMap.toMatrix_apply,
                  Module.Basis.coord_apply, Module.Basis.coord_apply, mul_comm]
              rw [hsum, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
                one_apply_eq_self]⟩
      invFun := fun ⟨f, hf⟩ ↦
        { toFun := fun τ ↦ ∑ j : Fin d, (f j τ) • b j
          slash_action_eq' := fun M τ ↦ by
            have hinv := Representation.mem_invariants _ _ |>.mp hf (QuotientGroup.mk M)
            have hcoord : ∀ i : Fin d,
                (∑ j : Fin d, LinearMap.toMatrix b b (ρ M) i j •
                  modularFormSlash M⁻¹ (f j)) = f i := fun i ↦ congrFun hinv i
            have hslash : ∀ i : Fin d,
                modularFormSlash M (f i) = ∑ j : Fin d, LinearMap.toMatrix b b (ρ M) i j • f j := by
              intro i
              have hinv_eq : modularFormLeftRep Γ k (QuotientGroup.mk M⁻¹)
                  (∑ j : Fin d, LinearMap.toMatrix b b (ρ M) i j •
                    modularFormSlash M⁻¹ (f j)) = modularFormSlash M (f i) := by
                rw [hcoord i, modularFormLeftRep_mk, inv_inv]
              rw [← hinv_eq, map_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_smul, modularFormLeftRep_mk, inv_inv, ← modularFormSlash_mul, inv_mul_cancel,
                modularFormSlash_one]
            apply b.ext_elem
            intro i
            change b.coord i _ = b.coord i _
            rw [map_sum, map_smul, map_sum, map_sum]
            have hL : ∑ j : Fin d, b.coord i (f j (M • τ) • b j) = f i (M • τ) := by
              simp [Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
            rw [hL]
            have hR : (UpperHalfPlane.denom M τ ^ k) •
                ∑ j : Fin d, b.coord i (ρ M (f j τ • b j)) =
                (UpperHalfPlane.denom M τ ^ k) *
                  ∑ j : Fin d, LinearMap.toMatrix b b (ρ M) i j * f j τ := by
              rw [smul_eq_mul]; congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_smul, map_smul, smul_eq_mul, Module.Basis.coord_apply,
                LinearMap.toMatrix_apply, mul_comm]
            rw [hR]
            have hsl := congrFun (congrArg DFunLike.coe (hslash i)) τ
            simp only [modularFormSlash_coe, ModularForm.SL_slash_apply, modularForm_sum_apply,
              FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hsl
            rw [← hsl, mul_left_comm, ← zpow_add₀ (UpperHalfPlane.denom_ne_zero M τ),
              add_neg_cancel, zpow_zero, mul_one]
          holo' := fun ℓ ↦ by
            have heq : (fun τ ↦ ℓ (∑ j : Fin d, f j τ • b j)) =
                ∑ j : Fin d, fun τ ↦ (ℓ (b j)) * f j τ := by
              ext τ; simp [map_sum, map_smul, mul_comm]
            rw [heq]
            exact Finset.sum_induction _ (fun g ↦ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
              (fun _ _ h₁ h₂ ↦ h₁.add h₂) mdifferentiable_const
              (fun j _ ↦ mdifferentiable_const.mul (f j).holo')
          bdd_at_infty' := fun ℓ ↦ by
            have heq : (fun τ ↦ ℓ (∑ j : Fin d, f j τ • b j)) =
                ∑ j : Fin d, fun τ ↦ (ℓ (b j)) • f j τ := by
              ext τ; simp [map_sum, map_smul, smul_eq_mul, mul_comm]
            rw [heq]
            exact Finset.sum_induction _ (fun g ↦ UpperHalfPlane.IsBoundedAtImInfty g)
              (fun _ _ h₁ h₂ ↦ h₁.add h₂) UpperHalfPlane.zero_form_isBoundedAtImInfty
              (fun j _ ↦ (ModularFormClass.bdd_at_infty (f j)).smul (ℓ (b j))) }
      map_add' := fun F G ↦ by ext i τ; exact map_add (b.coord i) (F τ) (G τ)
      map_smul' := fun c F ↦ by ext i τ; exact map_smul (b.coord i) c (F τ)
      left_inv := fun F ↦ by ext τ; exact b.sum_repr (F τ)
      right_inv := fun ⟨f, hf⟩ ↦ by
        ext i τ
        change b.coord i (∑ j : Fin d, f j τ • b j) = f i τ
        simp [Module.Basis.coord_apply, map_sum, map_smul, b.repr_self, Finsupp.single_apply] }
  rw [e.finrank_eq, finrank_fixedSubmodule_eq_avg_trace T]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  change LinearMap.trace ℂ (Fin d → ModularForm (Γ.map (mapGL ℝ)) k)
    (blockAction (A g) (modularFormLeftRep Γ k g)) = _
  rw [trace_blockAction, ← LinearMap.trace_eq_matrix_trace ℂ b]

/-- Dimension of `VectorValuedCuspForm ρ k` as the average product of traces over `SL(2, ℤ) ⧸ Γ`.
-/
theorem finrank_vectorValuedCuspForm_eq_avg_trace
    {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : SL(2, ℤ) →* Module.End ℂ V) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [Γ.Normal]
    [Fintype (SL(2, ℤ) ⧸ Γ)] (hΓker : Γ ≤ ρ.ker) (k : ℤ) :
    (Module.finrank ℂ (VectorValuedCuspForm ρ k) : ℂ) =
      (Fintype.card (SL(2, ℤ) ⧸ Γ) : ℂ)⁻¹ *
        ∑ g : SL(2, ℤ) ⧸ Γ,
          LinearMap.trace ℂ V (QuotientGroup.lift Γ ρ (fun _ hγ ↦ hΓker hγ) g) *
            LinearMap.trace ℂ (CuspForm (Γ.map (mapGL ℝ)) k) (cuspFormLeftRep Γ k g) := by
  let b := Module.finBasis ℂ V
  let d := Module.finrank ℂ V
  let ρQ : (SL(2, ℤ) ⧸ Γ) →* Module.End ℂ V := QuotientGroup.lift Γ ρ (fun _ hγ ↦ hΓker hγ)
  let A : (SL(2, ℤ) ⧸ Γ) → Matrix (Fin d) (Fin d) ℂ := fun g ↦ LinearMap.toMatrix b b (ρQ g)
  let T : (SL(2, ℤ) ⧸ Γ) →* Module.End ℂ (Fin d → CuspForm (Γ.map (mapGL ℝ)) k) :=
    { toFun := fun g ↦ blockAction (A g) (cuspFormLeftRep Γ k g)
      map_one' := by
        apply LinearMap.ext; intro f; funext i; ext z
        change (∑ j : Fin d, A 1 i j • cuspFormLeftRep Γ k 1 (f j)) z = f i z
        dsimp only [A]
        rw [map_one (f := ρQ), map_one (f := cuspFormLeftRep Γ k), LinearMap.toMatrix_one]
        simp [Matrix.one_apply]
      map_mul' := fun g₁ g₂ ↦ by
        apply LinearMap.ext; intro f; funext i; ext z
        change (∑ j : Fin d, A (g₁ * g₂) i j • cuspFormLeftRep Γ k (g₁ * g₂) (f j)) z =
          (∑ l : Fin d, A g₁ i l • cuspFormLeftRep Γ k g₁
            (∑ j : Fin d, A g₂ l j • cuspFormLeftRep Γ k g₂ (f j))) z
        dsimp only [A]
        rw [map_mul (f := ρQ), map_mul (f := cuspFormLeftRep Γ k), LinearMap.toMatrix_mul]
        simp only [mul_apply_eq_comp, map_sum, map_smul, Finset.smul_sum, smul_smul,
          Matrix.mul_apply, Finset.sum_mul, cuspForm_sum_apply, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm] }
  let e : VectorValuedCuspForm ρ k ≃ₗ[ℂ] Representation.invariants T :=
    { toFun := fun F ↦
        ⟨fun i ↦
          { toFun := fun τ ↦ b.coord i (F τ)
            slash_action_eq' := by
              rintro _ ⟨γ, hγ, rfl⟩
              rw [F.slash_mapGL_comp_dual (b.coord i) γ, MonoidHom.mem_ker.mp (hΓker hγ)]; rfl
            holo' := F.holo (b.coord i)
            zero_at_cusps' := fun hc ↦
              (OnePoint.isZeroAt_iff_forall_SL2Z
                (hc.mono (Subgroup.map_le_range (mapGL ℝ) Γ))).mpr
                fun M _ ↦ F.slash_comp_dual (b.coord i) M ▸
                  F.zero_at_infty ((b.coord i).comp (ρ M)) },
          Representation.mem_invariants _ _ |>.mpr fun g ↦ by
            induction g using QuotientGroup.induction_on with
            | H g =>
              ext i τ
              let Fcomp : Fin d → CuspForm (Γ.map (mapGL ℝ)) k := fun j ↦
                { toFun := fun τ ↦ b.coord j (F τ)
                  slash_action_eq' := by
                    rintro _ ⟨γ, hγ, rfl⟩
                    rw [F.slash_mapGL_comp_dual (b.coord j) γ, MonoidHom.mem_ker.mp (hΓker hγ)]; rfl
                  holo' := F.holo (b.coord j)
                  zero_at_cusps' := fun hc ↦
                    (OnePoint.isZeroAt_iff_forall_SL2Z
                      (hc.mono (Subgroup.map_le_range (mapGL ℝ) Γ))).mpr
                      fun M _ ↦ F.slash_comp_dual (b.coord j) M ▸
                        F.zero_at_infty ((b.coord j).comp (ρ M)) }
              change (∑ j : Fin d, A (QuotientGroup.mk g) i j •
                cuspFormLeftRep Γ k (QuotientGroup.mk g) (Fcomp j)) τ = b.coord i (F τ)
              rw [cuspForm_sum_apply]
              simp only [A, ρQ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, QuotientGroup.lift_mk,
                cuspFormLeftRep_mk, cuspFormSlash_coe]
              have hcomp : ∀ j : Fin d, ((Fcomp j : ℍ → ℂ) ∣[k] g⁻¹) τ =
                  b.coord j (ρ g⁻¹ (F τ)) := fun j ↦
                congrFun (F.slash_comp_dual (b.coord j) g⁻¹) τ
              simp_rw [hcomp]
              have hsum : ∑ j : Fin d, LinearMap.toMatrix b b (ρ g) i j *
                  b.coord j (ρ g⁻¹ (F τ)) = b.coord i (ρ g (ρ g⁻¹ (F τ))) := by
                have hrepr := b.sum_repr (ρ g⁻¹ (F τ))
                conv_rhs => rw [← hrepr, map_sum, map_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [map_smul, map_smul, smul_eq_mul, LinearMap.toMatrix_apply,
                  Module.Basis.coord_apply, Module.Basis.coord_apply, mul_comm]
              rw [hsum, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
                one_apply_eq_self]⟩
      invFun := fun ⟨f, hf⟩ ↦
        { toFun := fun τ ↦ ∑ j : Fin d, (f j τ) • b j
          slash_action_eq' := fun M τ ↦ by
            have hinv := Representation.mem_invariants _ _ |>.mp hf (QuotientGroup.mk M)
            have hcoord : ∀ i : Fin d,
                (∑ j : Fin d, LinearMap.toMatrix b b (ρ M) i j •
                  cuspFormSlash M⁻¹ (f j)) = f i := fun i ↦ congrFun hinv i
            have hslash : ∀ i : Fin d,
                cuspFormSlash M (f i) = ∑ j : Fin d, LinearMap.toMatrix b b (ρ M) i j • f j := by
              intro i
              have hinv_eq : cuspFormLeftRep Γ k (QuotientGroup.mk M⁻¹)
                  (∑ j : Fin d, LinearMap.toMatrix b b (ρ M) i j •
                    cuspFormSlash M⁻¹ (f j)) = cuspFormSlash M (f i) := by
                rw [hcoord i, cuspFormLeftRep_mk, inv_inv]
              rw [← hinv_eq, map_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_smul, cuspFormLeftRep_mk, inv_inv, ← cuspFormSlash_mul, inv_mul_cancel,
                cuspFormSlash_one]
            apply b.ext_elem
            intro i
            change b.coord i _ = b.coord i _
            rw [map_sum, map_smul, map_sum, map_sum]
            have hL : ∑ j : Fin d, b.coord i (f j (M • τ) • b j) = f i (M • τ) := by
              simp [Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
            rw [hL]
            have hR : (UpperHalfPlane.denom M τ ^ k) •
                ∑ j : Fin d, b.coord i (ρ M (f j τ • b j)) =
                (UpperHalfPlane.denom M τ ^ k) *
                  ∑ j : Fin d, LinearMap.toMatrix b b (ρ M) i j * f j τ := by
              rw [smul_eq_mul]; congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_smul, map_smul, smul_eq_mul, Module.Basis.coord_apply,
                LinearMap.toMatrix_apply, mul_comm]
            rw [hR]
            have hsl := congrFun (congrArg DFunLike.coe (hslash i)) τ
            simp only [cuspFormSlash_coe, ModularForm.SL_slash_apply, cuspForm_sum_apply,
              FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hsl
            rw [← hsl, mul_left_comm, ← zpow_add₀ (UpperHalfPlane.denom_ne_zero M τ),
              add_neg_cancel, zpow_zero, mul_one]
          holo' := fun ℓ ↦ by
            have heq : (fun τ ↦ ℓ (∑ j : Fin d, f j τ • b j)) =
                ∑ j : Fin d, fun τ ↦ (ℓ (b j)) * f j τ := by
              ext τ; simp [map_sum, map_smul, mul_comm]
            rw [heq]
            exact Finset.sum_induction _ (fun g ↦ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
              (fun _ _ h₁ h₂ ↦ h₁.add h₂) mdifferentiable_const
              (fun j _ ↦ mdifferentiable_const.mul (f j).holo')
          zero_at_infty' := fun ℓ ↦ by
            have heq : (fun τ ↦ ℓ (∑ j : Fin d, f j τ • b j)) =
                ∑ j : Fin d, fun τ ↦ (ℓ (b j)) • f j τ := by
              ext τ; simp [map_sum, map_smul, smul_eq_mul, mul_comm]
            rw [heq]
            exact Finset.sum_induction _ (fun g ↦ UpperHalfPlane.IsZeroAtImInfty g)
              (fun _ _ h₁ h₂ ↦ h₁.add h₂)
              (CuspFormClass.zero_at_infty (0 : CuspForm (Γ.map (mapGL ℝ)) k))
              (fun j _ ↦ (CuspFormClass.zero_at_infty (f j)).smul (ℓ (b j))) }
      map_add' := fun F G ↦ by ext i τ; exact map_add (b.coord i) (F τ) (G τ)
      map_smul' := fun c F ↦ by ext i τ; exact map_smul (b.coord i) c (F τ)
      left_inv := fun F ↦ by ext τ; exact b.sum_repr (F τ)
      right_inv := fun ⟨f, hf⟩ ↦ by
        ext i τ
        change b.coord i (∑ j : Fin d, f j τ • b j) = f i τ
        simp [Module.Basis.coord_apply, map_sum, map_smul, b.repr_self, Finsupp.single_apply] }
  rw [e.finrank_eq, finrank_fixedSubmodule_eq_avg_trace T]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  change LinearMap.trace ℂ (Fin d → CuspForm (Γ.map (mapGL ℝ)) k)
    (blockAction (A g) (cuspFormLeftRep Γ k g)) = _
  rw [trace_blockAction, ← LinearMap.trace_eq_matrix_trace ℂ b]

end PaperLib.VectorValuedModular
