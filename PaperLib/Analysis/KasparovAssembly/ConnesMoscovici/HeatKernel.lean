/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.SobolevNabla
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Heat Semigroup Calculus on Spectral Triple Eigenbases

Diagonal heat operators `heatOp b lam t = e^{-t D²}`, `absDiracPowHeat b lam m t = |D|^m e^{-t D²}`,
and `diracHeat b lam t = D e^{-t D²}`: semigroup laws, grading (anti)commutation, Sobolev mapping,
operator-norm and trace-class bounds, operator-norm derivatives, strong continuity at `t = 0`,
and Weierstrass-M-test continuity of traces of strongly continuous families times a heat kernel.
-/

public section
noncomputable section

open Complex Filter Topology ContinuousLinearMap InnerProductSpace PaperLib
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder lp

namespace TauCeti
namespace ConnesMoscovici

/-! ### 1. Elementary Real Heat-Decay Bounds -/

/-- Elementary bound `y^α * exp(-y) ≤ 1 + (⌈α⌉₊)!` for all `α ≥ 0` and `y ≥ 0`. -/
theorem rpow_mul_exp_neg_le {α y : ℝ} (hα : 0 ≤ α) (hy : 0 ≤ y) :
    y ^ α * Real.exp (-y) ≤ 1 + ((Nat.ceil α).factorial : ℝ) := by
  set n := Nat.ceil α
  have hαn : α ≤ (n : ℝ) := Nat.le_ceil α
  have hfact_pos : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
  by_cases hy1 : y ≤ 1
  · have hpow : y ^ α ≤ 1 := Real.rpow_le_one hy hy1 hα
    have hexp : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.rpow_nonneg hy α, Real.exp_pos (-y)]
  · have hy1 : 1 < y := lt_of_not_ge hy1
    have hpow : y ^ α ≤ y ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1.le hαn
    rw [Real.rpow_natCast] at hpow
    have hfac := Real.pow_div_factorial_le_exp y hy n
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hmul : y ^ n * Real.exp (-y) ≤ (n.factorial : ℝ) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos y)]
      have h1 := (div_le_iff₀ hfac_pos).mp hfac
      linarith
    have h2 : y ^ α * Real.exp (-y) ≤ y ^ n * Real.exp (-y) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-y)).le
    linarith

/-- Uniform decay bound `|x|^α * exp(-t x²) ≤ (1 + ⌈α/2⌉₊!) * t^{-α/2}` for `α ≥ 0`, `t > 0`. -/
theorem abs_rpow_mul_exp_neg_sq_le {α t : ℝ} (hα : 0 ≤ α) (ht : 0 < t) (x : ℝ) :
    |x| ^ α * Real.exp (-t * x ^ 2) ≤
      (1 + ((Nat.ceil (α / 2)).factorial : ℝ)) * t ^ (-α / 2) := by
  by_cases hx : x = 0
  · subst hx
    by_cases hα0 : α = 0
    · subst hα0; simp
    · rw [abs_zero, Real.zero_rpow hα0, zero_mul]
      positivity
  · have hax : 0 < |x| := abs_pos.mpr hx
    have h1 := rpow_mul_exp_neg_le (α := α / 2) (y := t * x ^ 2) (by linarith) (by positivity)
    have hrew : (t * x ^ 2) ^ (α / 2) = t ^ (α / 2) * |x| ^ α := by
      rw [Real.mul_rpow ht.le (sq_nonneg x), ← sq_abs x, ← Real.rpow_natCast |x| 2,
        ← Real.rpow_mul hax.le]
      congr 2; ring
    rw [hrew, ← neg_mul] at h1
    have ht_pos : 0 < t ^ (α / 2) := Real.rpow_pos_of_pos ht _
    have hinv : t ^ (-α / 2) = (t ^ (α / 2))⁻¹ := by
      rw [show -α / 2 = -(α / 2) by ring, Real.rpow_neg ht.le]
    rw [hinv, ← div_eq_mul_inv, le_div_iff₀ ht_pos]
    linarith

/-- Integer-power specialization `|x|^m * exp(-t x²) ≤ (1 + ⌈m/2⌉₊!) * t^{-m/2}`. -/
private lemma abs_pow_mul_exp_neg_sq_le (m : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |x| ^ m * Real.exp (-t * x ^ 2) ≤
      (1 + ((Nat.ceil ((m : ℝ) / 2)).factorial : ℝ)) * t ^ (-(m : ℝ) / 2) := by
  simpa only [Real.rpow_natCast] using abs_rpow_mul_exp_neg_sq_le (Nat.cast_nonneg m) ht x

/-! ### 2. Heat Semigroup and Power-Heat Operators -/

section HeatOperators

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma hilbertBasis_ext {κ : Type*} (b : HilbertBasis κ ℂ H) {u v : H}
    (h : ∀ k : κ, ⟪b k, u⟫_ℂ = ⟪b k, v⟫_ℂ) : u = v :=
  b.repr.injective <| lp.ext <| funext fun k ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply, h k]

/-- Diagonal heat operator `e^{-t D²}` on an eigenbasis `(b, lam)` (defined for `t ≥ 0`;
for `t < 0` we clamp to `max t 0`). -/
def heatOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (t : ℝ) : H →L[ℂ] H :=
  hilbertDiag b (mkLinfty (fun k ↦ (Real.exp (-max t 0 * lam k ^ 2) : ℂ)) (M := 1) fun k ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_right t 0, sq_nonneg (lam k)]))

/-- Diagonal operator `|D|^m e^{-t D²}` (`m : ℕ`, `t > 0`; zero for `t ≤ 0`). -/
def absDiracPowHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (m : ℕ) (t : ℝ) :
    H →L[ℂ] H :=
  if ht : 0 < t then
    hilbertDiag b (mkLinfty (fun k ↦ ((|lam k| ^ m * Real.exp (-t * lam k ^ 2) : ℝ) : ℂ))
      (M := (1 + ((Nat.ceil ((m : ℝ) / 2)).factorial : ℝ)) * t ^ (-(m : ℝ) / 2)) fun k ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact abs_pow_mul_exp_neg_sq_le m ht (lam k))
  else 0

/-- Diagonal operator `D e^{-t D²}` (`t > 0`; zero for `t ≤ 0`). -/
def diracHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (t : ℝ) : H →L[ℂ] H :=
  if ht : 0 < t then
    hilbertDiag b (mkLinfty (fun k ↦ ((lam k * Real.exp (-t * lam k ^ 2) : ℝ) : ℂ))
      (M := (1 + ((Nat.ceil ((1 : ℝ) / 2)).factorial : ℝ)) * t ^ (-(1 : ℝ) / 2)) fun k ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        simpa using abs_pow_mul_exp_neg_sq_le 1 ht (lam k))
  else 0

theorem heatOp_apply_basis {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (k : κ) :
    heatOp b lam t (b k) = (Real.exp (-t * lam k ^ 2) : ℂ) • b k := by
  rw [heatOp, hilbertDiag_apply_basis, mkLinfty_apply, max_eq_left ht]

theorem absDiracPowHeat_apply_basis {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (m : ℕ) {t : ℝ} (ht : 0 < t) (k : κ) :
    absDiracPowHeat b lam m t (b k) =
      ((|lam k| ^ m * Real.exp (-t * lam k ^ 2) : ℝ) : ℂ) • b k := by
  rw [absDiracPowHeat, dite_eq_left ht, hilbertDiag_apply_basis, mkLinfty_apply]

theorem diracHeat_apply_basis {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {t : ℝ} (ht : 0 < t) (k : κ) :
    diracHeat b lam t (b k) = ((lam k * Real.exp (-t * lam k ^ 2) : ℝ) : ℂ) • b k := by
  rw [diracHeat, dite_eq_left ht, hilbertDiag_apply_basis, mkLinfty_apply]

@[simp] theorem heatOp_zero {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    heatOp b lam 0 = 1 := by
  refine ext_on_hilbertBasis b fun k ↦ ?_
  rw [heatOp_apply_basis b lam le_rfl k]
  simp

theorem absDiracPowHeat_zero_pow {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {t : ℝ} (ht : 0 < t) :
    absDiracPowHeat b lam 0 t = heatOp b lam t := by
  refine ext_on_hilbertBasis b fun k ↦ ?_
  rw [absDiracPowHeat_apply_basis b lam 0 ht k, heatOp_apply_basis b lam ht.le k]
  simp

theorem norm_heatOp_le_one {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (t : ℝ) :
    ‖heatOp b lam t‖ ≤ 1 := by
  rw [heatOp]
  exact norm_hilbertDiag_le b _ zero_le_one fun k ↦ by
    rw [mkLinfty_apply, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_right t 0, sq_nonneg (lam k)])

theorem norm_absDiracPowHeat_le {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (m : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖absDiracPowHeat b lam m t‖ ≤
      (1 + ((Nat.ceil ((m : ℝ) / 2)).factorial : ℝ)) * t ^ (-(m : ℝ) / 2) := by
  rw [absDiracPowHeat, dite_eq_left ht]
  exact norm_hilbertDiag_le b _ (by positivity) fun k ↦ by
    rw [mkLinfty_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact abs_pow_mul_exp_neg_sq_le m ht (lam k)

theorem norm_diracHeat_le {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {t : ℝ} (ht : 0 < t) :
    ‖diracHeat b lam t‖ ≤
      (1 + ((Nat.ceil ((1 : ℝ) / 2)).factorial : ℝ)) * t ^ (-(1 : ℝ) / 2) := by
  rw [diracHeat, dite_eq_left ht]
  exact norm_hilbertDiag_le b _ (by positivity) fun k ↦ by
    rw [mkLinfty_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa using abs_pow_mul_exp_neg_sq_le 1 ht (lam k)

theorem heatOp_mul_heatOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    heatOp b lam a * heatOp b lam c = heatOp b lam (a + c) := by
  refine ext_on_hilbertBasis b fun k ↦ ?_
  rw [mul_apply_eq_comp, heatOp_apply_basis b lam hc k, map_smul, heatOp_apply_basis b lam ha k,
    heatOp_apply_basis b lam (add_nonneg ha hc) k, smul_smul, ← Complex.ofReal_mul,
    ← Real.exp_add]
  congr 3; ring

theorem absDiracPowHeat_mul_heatOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (m : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    absDiracPowHeat b lam m a * heatOp b lam c = absDiracPowHeat b lam m (a + c) := by
  refine ext_on_hilbertBasis b fun k ↦ ?_
  rw [mul_apply_eq_comp, heatOp_apply_basis b lam hc k, map_smul,
    absDiracPowHeat_apply_basis b lam m ha k, absDiracPowHeat_apply_basis b lam m (by linarith) k,
    smul_smul, ← Complex.ofReal_mul]
  congr 2
  rw [mul_comm (Real.exp (-c * lam k ^ 2)), mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem heatOp_mul_absDiracPowHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (m : ℕ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    heatOp b lam a * absDiracPowHeat b lam m c = absDiracPowHeat b lam m (a + c) := by
  refine ext_on_hilbertBasis b fun k ↦ ?_
  rw [mul_apply_eq_comp, absDiracPowHeat_apply_basis b lam m hc k, map_smul,
    heatOp_apply_basis b lam ha k, absDiracPowHeat_apply_basis b lam m (by linarith) k,
    smul_smul, ← Complex.ofReal_mul]
  congr 2
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem absDiracPowHeat_mul_absDiracPowHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (m₁ m₂ : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    absDiracPowHeat b lam m₁ a * absDiracPowHeat b lam m₂ c =
      absDiracPowHeat b lam (m₁ + m₂) (a + c) := by
  refine ext_on_hilbertBasis b fun k ↦ ?_
  rw [mul_apply_eq_comp, absDiracPowHeat_apply_basis b lam m₂ hc k, map_smul,
    absDiracPowHeat_apply_basis b lam m₁ ha k,
    absDiracPowHeat_apply_basis b lam (m₁ + m₂) (by linarith) k, smul_smul, ← Complex.ofReal_mul]
  congr 2
  rw [pow_add, show |lam k| ^ m₂ * Real.exp (-c * lam k ^ 2) *
      (|lam k| ^ m₁ * Real.exp (-a * lam k ^ 2)) =
      (|lam k| ^ m₁ * |lam k| ^ m₂) * (Real.exp (-a * lam k ^ 2) * Real.exp (-c * lam k ^ 2))
      by ring, ← Real.exp_add]
  congr 2; ring

theorem diracHeat_mul_heatOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    diracHeat b lam a * heatOp b lam c = diracHeat b lam (a + c) := by
  refine ext_on_hilbertBasis b fun k ↦ ?_
  rw [mul_apply_eq_comp, heatOp_apply_basis b lam hc k, map_smul, diracHeat_apply_basis b lam ha k,
    diracHeat_apply_basis b lam (by linarith) k, smul_smul, ← Complex.ofReal_mul]
  congr 2
  rw [mul_comm (Real.exp (-c * lam k ^ 2)), mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem heatOp_mul_diracHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    heatOp b lam a * diracHeat b lam c = diracHeat b lam (a + c) := by
  refine ext_on_hilbertBasis b fun k ↦ ?_
  rw [mul_apply_eq_comp, diracHeat_apply_basis b lam hc k, map_smul, heatOp_apply_basis b lam ha k,
    diracHeat_apply_basis b lam (by linarith) k, smul_smul, ← Complex.ofReal_mul]
  congr 2
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem diracHeat_mul_diracHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    diracHeat b lam a * diracHeat b lam c = absDiracPowHeat b lam 2 (a + c) := by
  refine ext_on_hilbertBasis b fun k ↦ ?_
  rw [mul_apply_eq_comp, diracHeat_apply_basis b lam hc k, map_smul,
    diracHeat_apply_basis b lam ha k, absDiracPowHeat_apply_basis b lam 2 (by linarith) k,
    smul_smul, ← Complex.ofReal_mul]
  congr 2
  rw [sq_abs, show lam k * Real.exp (-c * lam k ^ 2) * (lam k * Real.exp (-a * lam k ^ 2)) =
      lam k ^ 2 * (Real.exp (-a * lam k ^ 2) * Real.exp (-c * lam k ^ 2)) by ring, ← Real.exp_add]
  congr 2; ring

theorem heatOp_adjoint {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (t : ℝ) :
    (heatOp b lam t).adjoint = heatOp b lam t := by
  rw [heatOp]
  exact hilbertDiag_adjoint b _ _ fun k ↦ by
    rw [mkLinfty_apply, Complex.star_def, Complex.conj_ofReal]

theorem absDiracPowHeat_adjoint {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (m : ℕ) (t : ℝ) : (absDiracPowHeat b lam m t).adjoint = absDiracPowHeat b lam m t := by
  rw [absDiracPowHeat]
  split_ifs with ht
  · exact hilbertDiag_adjoint b _ _ fun k ↦ by
      rw [mkLinfty_apply, Complex.star_def, Complex.conj_ofReal]
  · simp

theorem diracHeat_adjoint {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (t : ℝ) :
    (diracHeat b lam t).adjoint = diracHeat b lam t := by
  rw [diracHeat]
  split_ifs with ht
  · exact hilbertDiag_adjoint b _ _ fun k ↦ by
      rw [mkLinfty_apply, Complex.star_def, Complex.conj_ofReal]
  · simp

/-- `E.grading` commutes with `heatOp b lam t` for every `EvenSpectralTriple`. -/
theorem heatOp_commute_grading {κ : Type*} (E : EvenSpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ E.dirac.domain, E.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {t : ℝ} (ht : 0 ≤ t) :
    E.grading * heatOp b lam t = heatOp b lam t * E.grading := by
  refine ext_on_hilbertBasis b fun k ↦ hilbertBasis_ext b fun j ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, heatOp_apply_basis b lam ht k, map_smul,
    inner_smul_right, ← adjoint_inner_left (heatOp b lam t), heatOp_adjoint,
    heatOp_apply_basis b lam ht j, inner_smul_left, Complex.conj_ofReal]
  by_cases hsq : lam j ^ 2 = lam k ^ 2
  · rw [hsq]
  · have hzero : ⟪b j, E.grading (b k)⟫_ℂ = 0 := by
      obtain ⟨hkd, hke⟩ := heig k
      obtain ⟨hjd, hje⟩ := heig j
      have hgk_dom : E.grading (b k) ∈ E.dirac.domain := E.grading_mem_domain ⟨b k, hkd⟩
      have hgk_eig : E.dirac ⟨E.grading (b k), hgk_dom⟩ = (-lam k : ℂ) • E.grading (b k) := by
        rw [E.dirac_grading ⟨b k, hkd⟩, hke, map_smul, neg_smul]
      have hsym : ⟪E.dirac ⟨b j, hjd⟩, E.grading (b k)⟫_ℂ =
          ⟪b j, E.dirac ⟨E.grading (b k), hgk_dom⟩⟫_ℂ :=
        E.isSelfAdjoint_dirac.isFormalAdjoint ⟨b j, hjd⟩ ⟨E.grading (b k), hgk_dom⟩
      rw [hje, hgk_eig, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym
      have hsum_ne : (lam j : ℂ) + (lam k : ℂ) ≠ 0 := by
        intro h0
        have hr : lam j + lam k = 0 := by
          have := congrArg Complex.re h0; simpa using this
        exact hsq (by rw [show lam j = -lam k by linarith]; ring)
      have hmul0 : ((lam j : ℂ) + (lam k : ℂ)) * ⟪b j, E.grading (b k)⟫_ℂ = 0 := by
        linear_combination hsym
      exact (mul_eq_zero.mp hmul0).resolve_left hsum_ne
    simp [hzero]

/-- `E.grading` anticommutes with `diracHeat b lam t` for `t > 0`. -/
theorem diracHeat_anticommute_grading {κ : Type*} (E : EvenSpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ E.dirac.domain, E.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {t : ℝ} (ht : 0 < t) :
    E.grading * diracHeat b lam t = -(diracHeat b lam t * E.grading) := by
  refine ext_on_hilbertBasis b fun k ↦ hilbertBasis_ext b fun j ↦ ?_
  rw [neg_apply, mul_apply_eq_comp, mul_apply_eq_comp, diracHeat_apply_basis b lam ht k,
    map_smul, inner_smul_right, inner_neg_right, ← adjoint_inner_left (diracHeat b lam t),
    diracHeat_adjoint, diracHeat_apply_basis b lam ht j, inner_smul_left, Complex.conj_ofReal]
  obtain ⟨hkd, hke⟩ := heig k
  obtain ⟨hjd, hje⟩ := heig j
  have hgk_dom : E.grading (b k) ∈ E.dirac.domain := E.grading_mem_domain ⟨b k, hkd⟩
  have hgk_eig : E.dirac ⟨E.grading (b k), hgk_dom⟩ = (-lam k : ℂ) • E.grading (b k) := by
    rw [E.dirac_grading ⟨b k, hkd⟩, hke, map_smul, neg_smul]
  have hsym : ⟪E.dirac ⟨b j, hjd⟩, E.grading (b k)⟫_ℂ =
      ⟪b j, E.dirac ⟨E.grading (b k), hgk_dom⟩⟫_ℂ :=
    E.isSelfAdjoint_dirac.isFormalAdjoint ⟨b j, hjd⟩ ⟨E.grading (b k), hgk_dom⟩
  rw [hje, hgk_eig, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym
  by_cases hsum : lam j + lam k = 0
  · have hlj : lam j = -lam k := by linarith
    rw [hlj]
    push_cast; ring_nf
  · have hsum_ne : (lam j : ℂ) + (lam k : ℂ) ≠ 0 := by
      intro h0; exact hsum (by have := congrArg Complex.re h0; simpa using this)
    have hzero : ⟪b j, E.grading (b k)⟫_ℂ = 0 :=
      (mul_eq_zero.mp (by linear_combination hsym :
        ((lam j : ℂ) + (lam k : ℂ)) * ⟪b j, E.grading (b k)⟫_ℂ = 0)).resolve_left hsum_ne
    simp [hzero]

/-! ### 3. Sobolev Mapping Properties of `heatOp` -/

theorem inner_basis_heatOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (k : κ) (x : H) :
    ⟪b k, heatOp b lam t x⟫_ℂ = (Real.exp (-t * lam k ^ 2) : ℂ) * ⟪b k, x⟫_ℂ := by
  rw [← adjoint_inner_left, heatOp_adjoint, heatOp_apply_basis b lam ht k, inner_smul_left,
    Complex.conj_ofReal]

theorem inner_basis_absDiracPowHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (m : ℕ) {t : ℝ} (ht : 0 < t) (k : κ) (x : H) :
    ⟪b k, absDiracPowHeat b lam m t x⟫_ℂ =
      ((|lam k| ^ m * Real.exp (-t * lam k ^ 2) : ℝ) : ℂ) * ⟪b k, x⟫_ℂ := by
  rw [← adjoint_inner_left, absDiracPowHeat_adjoint, absDiracPowHeat_apply_basis b lam m ht k,
    inner_smul_left, Complex.conj_ofReal]

/-- For `t > 0`, `heatOp b lam t x` lies in every Sobolev space `H^m(D)`. -/
theorem heatOp_mem_sobolevMem {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (m : ℕ) {t : ℝ} (ht : 0 < t) (x : H) :
    sobolevMem b lam m (heatOp b lam t x) := by
  rw [sobolevMem_iff]
  set C := (1 + ((Nat.ceil ((m : ℝ) / 2)).factorial : ℝ)) * t ^ (-(m : ℝ) / 2)
  have hC0 : 0 ≤ C := by positivity
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((b.summable_norm_sq_inner x).mul_left (C ^ 2))
  simp only [inner_basis_heatOp b lam ht.le k x, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : |lam k| ^ m * Real.exp (-t * lam k ^ 2) ≤ C := abs_pow_mul_exp_neg_sq_le m ht (lam k)
  have h2 : |lam k| ^ m * (Real.exp (-t * lam k ^ 2) * ‖⟪b k, x⟫_ℂ‖) =
      (|lam k| ^ m * Real.exp (-t * lam k ^ 2)) * ‖⟪b k, x⟫_ℂ‖ := by ring
  rw [h2, mul_pow]
  have hsq : (|lam k| ^ m * Real.exp (-t * lam k ^ 2)) ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖⟪b k, x⟫_ℂ‖)

theorem absDiracPowApply_heatOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (m : ℕ) {t : ℝ} (ht : 0 < t) (x : H) :
    absDiracPowApply b lam m (heatOp b lam t x) (heatOp_mem_sobolevMem b lam m ht x) =
      absDiracPowHeat b lam m t x := by
  refine hilbertBasis_ext b fun k ↦ ?_
  rw [inner_basis_absDiracPowApply, inner_basis_heatOp b lam ht.le k x,
    inner_basis_absDiracPowHeat b lam m ht k x]
  push_cast; ring

theorem dirac_heatOp {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {t : ℝ} (ht : 0 < t) (x : H) :
    ∃ hxd : heatOp b lam t x ∈ S.dirac.domain,
      S.dirac ⟨heatOp b lam t x, hxd⟩ = diracHeat b lam t x := by
  have hxd : heatOp b lam t x ∈ S.dirac.domain :=
    (mem_dirac_domain_iff_sobolevMem_one S b lam heig _).mpr (heatOp_mem_sobolevMem b lam 1 ht x)
  refine ⟨hxd, hilbertBasis_ext b fun k ↦ ?_⟩
  rw [inner_basis_dirac S b lam heig ⟨heatOp b lam t x, hxd⟩ k,
    inner_basis_heatOp b lam ht.le k x, ← adjoint_inner_left, diracHeat_adjoint,
    diracHeat_apply_basis b lam ht k, inner_smul_left, Complex.conj_ofReal]
  push_cast; ring

theorem laplacian_heatOp {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {t : ℝ} (ht : 0 < t) (x : H) :
    ∃ hxd : heatOp b lam t x ∈ (PaperLib.SpectralTriple.laplacian S).domain,
      PaperLib.SpectralTriple.laplacian S ⟨heatOp b lam t x, hxd⟩ =
        absDiracPowHeat b lam 2 t x := by
  have hxd : heatOp b lam t x ∈ (PaperLib.SpectralTriple.laplacian S).domain :=
    (mem_laplacian_domain_iff_sobolevMem_two S b lam heig _).mpr
      (heatOp_mem_sobolevMem b lam 2 ht x)
  refine ⟨hxd, ?_⟩
  rw [laplacian_eq_absDiracPowApply_two S b lam heig ⟨heatOp b lam t x, hxd⟩,
    absDiracPowApply_heatOp b lam 2 ht x]

/-! ### 4. Trace-Class Membership and Quantitative Trace Bounds -/

/-- Summability and quantitative bound for `∑_k |λ_k|^m e^{-t λ_k²}` given eigenvalue
`s`-summability (`s ≥ 0`) and finite kernel. -/
theorem summable_and_tsum_abs_pow_mul_exp_neg_sq {κ : Type*} (lam : κ → ℝ)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun k : κ ↦ |lam k| ^ m * Real.exp (-t * lam k ^ 2)) ∧
      (∑' k : κ, |lam k| ^ m * Real.exp (-t * lam k ^ 2)) ≤
        (if m = 0 then (hfin.toFinset.card : ℝ) else 0) +
          (1 + ((Nat.ceil (((m : ℝ) + s) / 2)).factorial : ℝ)) *
            (∑' k : κ, if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)) *
              t ^ (-((m : ℝ) + s) / 2) := by
  classical
  set C := 1 + ((Nat.ceil (((m : ℝ) + s) / 2)).factorial : ℝ)
  set f0 : κ → ℝ := fun k ↦ if lam k = 0 then (if m = 0 then 1 else 0) else 0
  set f1 : κ → ℝ := fun k ↦ if lam k = 0 then 0 else |lam k| ^ (-s)
  have hf0_summ : Summable f0 :=
    summable_of_ne_finset_zero (s := hfin.toFinset) fun k hk ↦ by
      have hne : lam k ≠ 0 := fun h0 ↦ hk (hfin.mem_toFinset.mpr h0)
      simp [f0, hne]
  have hf0_tsum : ∑' k : κ, f0 k = if m = 0 then (hfin.toFinset.card : ℝ) else 0 := by
    rw [tsum_eq_sum (s := hfin.toFinset) fun k hk ↦ by
      have hne : lam k ≠ 0 := fun h0 ↦ hk (hfin.mem_toFinset.mpr h0)
      simp [f0, hne]]
    have hcongr : ∑ k ∈ hfin.toFinset, f0 k =
        ∑ _k ∈ hfin.toFinset, (if m = 0 then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have h0 : lam k = 0 := hfin.mem_toFinset.mp hk
        simp [f0, h0]
    rw [hcongr]
    split_ifs <;> simp
  have hdom : ∀ k : κ, |lam k| ^ m * Real.exp (-t * lam k ^ 2) ≤
      f0 k + (C * t ^ (-((m : ℝ) + s) / 2)) * f1 k := by
    intro k
    by_cases h0 : lam k = 0
    · simp only [h0, abs_zero, zero_pow_eq, sq, mul_zero, Real.exp_zero, mul_one, f0, f1,
        ↓reduceIte, add_zero]
      split_ifs <;> norm_num
    · have hax : 0 < |lam k| := abs_pos.mpr h0
      simp only [f0, f1, h0, ↓reduceIte, zero_add]
      have hpow : |lam k| ^ m = |lam k| ^ (-s) * |lam k| ^ ((m : ℝ) + s) := by
        rw [← Real.rpow_add hax, show -s + ((m : ℝ) + s) = (m : ℝ) by ring, Real.rpow_natCast]
      rw [hpow, mul_assoc]
      have hdec := abs_rpow_mul_exp_neg_sq_le (α := (m : ℝ) + s) (by positivity) ht (lam k)
      calc |lam k| ^ (-s) * (|lam k| ^ ((m : ℝ) + s) * Real.exp (-t * lam k ^ 2))
          ≤ |lam k| ^ (-s) * (C * t ^ (-((m : ℝ) + s) / 2)) :=
            mul_le_mul_of_nonneg_left hdec (Real.rpow_nonneg hax.le _)
        _ = C * t ^ (-((m : ℝ) + s) / 2) * |lam k| ^ (-s) := by ring
  have hmaj : Summable (fun k : κ ↦ f0 k + (C * t ^ (-((m : ℝ) + s) / 2)) * f1 k) :=
    hf0_summ.add (hsumm.mul_left _)
  have hsumm_lhs : Summable (fun k : κ ↦ |lam k| ^ m * Real.exp (-t * lam k ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom hmaj
  refine ⟨hsumm_lhs, ?_⟩
  calc ∑' k : κ, |lam k| ^ m * Real.exp (-t * lam k ^ 2)
      ≤ ∑' k : κ, (f0 k + (C * t ^ (-((m : ℝ) + s) / 2)) * f1 k) :=
        hsumm_lhs.tsum_le_tsum hdom hmaj
    _ = (∑' k : κ, f0 k) + (C * t ^ (-((m : ℝ) + s) / 2)) * ∑' k : κ, f1 k := by
        rw [hf0_summ.tsum_add (hsumm.mul_left _), tsum_mul_left]
    _ = (if m = 0 then (hfin.toFinset.card : ℝ) else 0) +
          C * (∑' k : κ, f1 k) * t ^ (-((m : ℝ) + s) / 2) := by
        rw [hf0_tsum]; ring

theorem isTraceClass_absDiracPowHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    (m : ℕ) {t : ℝ} (ht : 0 < t) :
    IsTraceClass (absDiracPowHeat b lam m t) := by
  rw [absDiracPowHeat, dite_eq_left ht]
  refine (isTraceClass_hilbertDiag b _ ?_).1
  refine (summable_and_tsum_abs_pow_mul_exp_neg_sq lam hfin hs hsumm m ht).1.congr fun k ↦ ?_
  rw [mkLinfty_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem isTraceClass_heatOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {t : ℝ} (ht : 0 < t) :
    IsTraceClass (heatOp b lam t) := by
  rw [← absDiracPowHeat_zero_pow b lam ht]
  exact isTraceClass_absDiracPowHeat b lam hfin hs hsumm 0 ht

theorem isTraceClass_diracHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {t : ℝ} (ht : 0 < t) :
    IsTraceClass (diracHeat b lam t) := by
  rw [diracHeat, dite_eq_left ht]
  refine (isTraceClass_hilbertDiag b _ ?_).1
  refine (summable_and_tsum_abs_pow_mul_exp_neg_sq lam hfin hs hsumm 1 ht).1.congr fun k ↦ ?_
  rw [mkLinfty_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    pow_one]

/-- Trace bound `‖hilbertTrace (B * |D|^m e^{-t D²})‖ ≤ ‖B‖ * ∑_k |λ_k|^m e^{-t λ_k²}`. -/
theorem norm_hilbertTrace_mul_absDiracPowHeat_le {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) (B : H →L[ℂ] H) (m : ℕ) {t : ℝ} (ht : 0 < t)
    (hsumm : Summable (fun k : κ ↦ |lam k| ^ m * Real.exp (-t * lam k ^ 2))) :
    ‖hilbertTrace (B * absDiracPowHeat b lam m t)‖ ≤
      ‖B‖ * ∑' k : κ, |lam k| ^ m * Real.exp (-t * lam k ^ 2) := by
  have htc : IsTraceClass (absDiracPowHeat b lam m t) := by
    rw [absDiracPowHeat, dite_eq_left ht]
    refine (isTraceClass_hilbertDiag b _ ?_).1
    refine hsumm.congr fun k ↦ ?_
    rw [mkLinfty_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [← operatorTraceOn_eq_hilbertTrace (isTraceClass_mul_left B htc) b, operatorTraceOn_def]
  have hterm : ∀ k : κ, ⟪b k, (B * absDiracPowHeat b lam m t) (b k)⟫_ℂ =
      ((|lam k| ^ m * Real.exp (-t * lam k ^ 2) : ℝ) : ℂ) * ⟪b k, B (b k)⟫_ℂ := fun k ↦ by
    rw [mul_apply_eq_comp, absDiracPowHeat_apply_basis b lam m ht k, map_smul, inner_smul_right]
  simp_rw [hterm]
  have hnorm_le : ∀ k : κ,
      ‖((|lam k| ^ m * Real.exp (-t * lam k ^ 2) : ℝ) : ℂ) * ⟪b k, B (b k)⟫_ℂ‖ ≤
        ‖B‖ * (|lam k| ^ m * Real.exp (-t * lam k ^ 2)) := fun k ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hcs : ‖⟪b k, B (b k)⟫_ℂ‖ ≤ ‖B‖ := by
      calc ‖⟪b k, B (b k)⟫_ℂ‖ ≤ ‖b k‖ * ‖B (b k)‖ := norm_inner_le_norm _ _
        _ = ‖B (b k)‖ := by rw [b.orthonormal.1 k, one_mul]
        _ ≤ ‖B‖ * ‖b k‖ := B.le_opNorm (b k)
        _ = ‖B‖ := by rw [b.orthonormal.1 k, mul_one]
    nlinarith [mul_nonneg (pow_nonneg (abs_nonneg (lam k)) m) (Real.exp_pos (-t * lam k ^ 2)).le]
  have hsumm_norm : Summable (fun k : κ ↦
      ‖((|lam k| ^ m * Real.exp (-t * lam k ^ 2) : ℝ) : ℂ) * ⟪b k, B (b k)⟫_ℂ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le (hsumm.mul_left ‖B‖)
  calc ‖∑' k : κ, ((|lam k| ^ m * Real.exp (-t * lam k ^ 2) : ℝ) : ℂ) * ⟪b k, B (b k)⟫_ℂ‖
      ≤ ∑' k : κ, ‖((|lam k| ^ m * Real.exp (-t * lam k ^ 2) : ℝ) : ℂ) * ⟪b k, B (b k)⟫_ℂ‖ :=
        norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' k : κ, ‖B‖ * (|lam k| ^ m * Real.exp (-t * lam k ^ 2)) :=
        hsumm_norm.tsum_le_tsum hnorm_le (hsumm.mul_left ‖B‖)
    _ = ‖B‖ * ∑' k : κ, |lam k| ^ m * Real.exp (-t * lam k ^ 2) := tsum_mul_left

/-! ### 5. Operator-Norm Differentiation and Strong Continuity -/

private lemma abs_exp_sub_add_mul_le {t h a : ℝ} (ha : 0 ≤ a) (hh : |h| ≤ t / 2) :
    |Real.exp (-(t + h) * a) - Real.exp (-t * a) + h * a * Real.exp (-t * a)| ≤
      h ^ 2 * a ^ 2 * Real.exp (-(t / 2) * a) := by
  have hfact : Real.exp (-(t + h) * a) - Real.exp (-t * a) + h * a * Real.exp (-t * a) =
      Real.exp (-t * a) * (Real.exp (-h * a) - 1 + h * a) := by
    rw [show -(t + h) * a = -t * a + -h * a by ring, Real.exp_add]; ring
  rw [hfact, abs_mul, abs_of_pos (Real.exp_pos _)]
  -- For any real `y`, `|exp y - 1 - y| ≤ y² * exp(|y|)`.
  have hexp_rem : ∀ y : ℝ, |Real.exp y - 1 - y| ≤ y ^ 2 * Real.exp |y| := by
    intro y
    have hf : ∀ x ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun u ↦ Real.exp u - 1 - u) (Real.exp x - 1) x := fun x _ ↦
      ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)
    have hbd1 : ∀ x ∈ Set.uIcc (0 : ℝ) y, |Real.exp x - 1| ≤ |y| * Real.exp |y| := by
      intro x hx
      have hxu : |x| ≤ |y| := by
        rcases le_total 0 y with hy | hy
        · rw [Set.uIcc_of_le hy] at hx
          rw [abs_of_nonneg hx.1, abs_of_nonneg hy]; exact hx.2
        · rw [Set.uIcc_of_ge hy] at hx
          rw [abs_of_nonpos hx.2, abs_of_nonpos hy]; linarith [hx.1]
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Real.exp) (f' := Real.exp) (s := Set.uIcc 0 x)
        (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt)
        (fun u hu ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
          have hu_le : u ≤ |y| := by
            rcases le_total 0 x with hx0 | hx0
            · rw [Set.uIcc_of_le hx0] at hu; linarith [hu.2, le_abs_self x, hxu]
            · rw [Set.uIcc_of_ge hx0] at hu; linarith [hu.2, abs_nonneg y]
          exact Real.exp_le_exp.mpr hu_le)
        (convex_uIcc 0 x) Set.left_mem_uIcc Set.right_mem_uIcc
      simp only [Real.exp_zero, Real.norm_eq_abs, sub_zero] at hmv
      calc |Real.exp x - 1| ≤ Real.exp |y| * |x| := hmv
        _ ≤ Real.exp |y| * |y| := mul_le_mul_of_nonneg_left hxu (Real.exp_pos _).le
        _ = |y| * Real.exp |y| := by ring
    have hmv2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u ↦ Real.exp u - 1 - u) (f' := fun u ↦ Real.exp u - 1) (s := Set.uIcc 0 y)
      (fun u hu ↦ (hf u hu).hasDerivWithinAt)
      (fun u hu ↦ by simpa [Real.norm_eq_abs] using hbd1 u hu)
      (convex_uIcc 0 y) Set.left_mem_uIcc Set.right_mem_uIcc
    simp only [Real.exp_zero, sub_self, sub_zero, Real.norm_eq_abs] at hmv2
    calc |Real.exp y - 1 - y| ≤ |y| * Real.exp |y| * |y| := hmv2
      _ = y ^ 2 * Real.exp |y| := by rw [← sq_abs y]; ring
  have h1 := hexp_rem (-h * a)
  have h1' : |Real.exp (-h * a) - 1 + h * a| ≤ h ^ 2 * a ^ 2 * Real.exp (|h| * a) := by
    have hl : Real.exp (-h * a) - 1 + h * a = Real.exp (-h * a) - 1 - -h * a := by ring
    have hr : h ^ 2 * a ^ 2 * Real.exp (|h| * a) = (-h * a) ^ 2 * Real.exp |-h * a| := by
      rw [abs_mul, abs_neg, abs_of_nonneg ha]; ring
    rw [hl, hr]
    exact h1
  have h2 : Real.exp (-t * a) * Real.exp (|h| * a) ≤ Real.exp (-(t / 2) * a) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc Real.exp (-t * a) * |Real.exp (-h * a) - 1 + h * a|
      ≤ Real.exp (-t * a) * (h ^ 2 * a ^ 2 * Real.exp (|h| * a)) :=
        mul_le_mul_of_nonneg_left h1' (Real.exp_pos _).le
    _ = h ^ 2 * a ^ 2 * (Real.exp (-t * a) * Real.exp (|h| * a)) := by ring
    _ ≤ h ^ 2 * a ^ 2 * Real.exp (-(t / 2) * a) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Operator-norm derivative of `t ↦ |D|^m e^{-t D²}` on `(0, ∞)`. -/
theorem hasDerivAt_absDiracPowHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (m : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ absDiracPowHeat b lam m u) (-absDiracPowHeat b lam (m + 2) t) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  set C := (1 + ((Nat.ceil (((m + 4 : ℕ) : ℝ) / 2)).factorial : ℝ)) *
    (t / 2) ^ (-((m + 4 : ℕ) : ℝ) / 2)
  have hC0 : 0 ≤ C := by positivity
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hδ : 0 < min (t / 2) (ε / (C + 1)) := lt_min (half_pos ht) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hh1 : |h| < t / 2 := hh.trans_le (min_le_left _ _)
  have hh2 : |h| < ε / (C + 1) := hh.trans_le (min_le_right _ _)
  have hth : 0 < t + h := by linarith [(abs_lt.mp hh1).1]
  have hbd : ∀ k : κ, ‖((|lam k| ^ m *
      (Real.exp (-(t + h) * lam k ^ 2) - Real.exp (-t * lam k ^ 2) +
        h * lam k ^ 2 * Real.exp (-t * lam k ^ 2)) : ℝ) : ℂ)‖ ≤ C * h ^ 2 := fun k ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hrem := abs_exp_sub_add_mul_le (sq_nonneg (lam k)) hh1.le
    have hdec := abs_pow_mul_exp_neg_sq_le (m + 4) (half_pos ht) (lam k)
    calc |lam k| ^ m * |Real.exp (-(t + h) * lam k ^ 2) - Real.exp (-t * lam k ^ 2) +
          h * lam k ^ 2 * Real.exp (-t * lam k ^ 2)|
        ≤ |lam k| ^ m * (h ^ 2 * (lam k ^ 2) ^ 2 * Real.exp (-(t / 2) * lam k ^ 2)) :=
          mul_le_mul_of_nonneg_left hrem (by positivity)
      _ = h ^ 2 * (|lam k| ^ (m + 4) * Real.exp (-(t / 2) * lam k ^ 2)) := by
          rw [pow_add, show (lam k ^ 2) ^ 2 = |lam k| ^ 4 by rw [← sq_abs (lam k)]; ring]
          ring
      _ ≤ h ^ 2 * C := mul_le_mul_of_nonneg_left hdec (sq_nonneg h)
      _ = C * h ^ 2 := by ring
  let d := mkLinfty (fun k ↦ ((|lam k| ^ m *
    (Real.exp (-(t + h) * lam k ^ 2) - Real.exp (-t * lam k ^ 2) +
      h * lam k ^ 2 * Real.exp (-t * lam k ^ 2)) : ℝ) : ℂ)) (M := C * h ^ 2) hbd
  have hdiff_eq : absDiracPowHeat b lam m (t + h) - absDiracPowHeat b lam m t -
      h • (-absDiracPowHeat b lam (m + 2) t) = hilbertDiag b d := by
    refine ext_on_hilbertBasis b fun k ↦ ?_
    rw [sub_apply, sub_apply, smul_apply, neg_apply, absDiracPowHeat_apply_basis b lam m hth k,
      absDiracPowHeat_apply_basis b lam m ht k, absDiracPowHeat_apply_basis b lam (m + 2) ht k,
      hilbertDiag_apply_basis, mkLinfty_apply, smul_neg, sub_neg_eq_add, ← sub_smul,
      ← Complex.coe_smul, smul_smul, ← add_smul]
    congr 1
    rw [pow_add, sq_abs]
    push_cast; ring
  rw [hdiff_eq]
  have hnorm : ‖hilbertDiag b d‖ ≤ C * h ^ 2 :=
    norm_hilbertDiag_le b d (by positivity) fun k ↦ by
      rw [mkLinfty_apply]; exact hbd k
  rw [Real.norm_eq_abs]
  have hCh : C * |h| ≤ ε := by
    have h1 : |h| * (C + 1) < ε := (lt_div_iff₀ (by linarith : 0 < C + 1)).mp hh2
    nlinarith [abs_nonneg h]
  calc ‖hilbertDiag b d‖ ≤ C * h ^ 2 := hnorm
    _ = (C * |h|) * |h| := by rw [← sq_abs h]; ring
    _ ≤ ε * |h| := mul_le_mul_of_nonneg_right hCh (abs_nonneg h)

/-- Operator-norm derivative of `t ↦ e^{-t D²}` on `(0, ∞)`. -/
theorem hasDerivAt_heatOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ heatOp b lam u) (-absDiracPowHeat b lam 2 t) t := by
  have hev : (fun u ↦ heatOp b lam u) =ᶠ[𝓝 t] fun u ↦ absDiracPowHeat b lam 0 u := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact (absDiracPowHeat_zero_pow b lam hu).symm
  exact (hasDerivAt_absDiracPowHeat b lam 0 ht).congr_of_eventuallyEq hev

/-- Strong continuity of `t ↦ heatOp b lam t x` on `[0, ∞)` for every `x : H`. -/
theorem continuousOn_heatOp_apply {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (x : H) :
    ContinuousOn (fun t ↦ heatOp b lam t x) (Set.Ici 0) := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε ^ 2 / 2 := by positivity
  -- Choose a finite subset `s` of basis indices carrying all but `ε² / 8` of `‖x‖²`.
  have hsumm_x : Summable (fun k : κ ↦ ‖⟪b k, x⟫_ℂ‖ ^ 2) := b.summable_norm_sq_inner x
  have hhs := hsumm_x.hasSum
  have hmem : Set.Ioo (∑' k, ‖⟪b k, x⟫_ℂ‖ ^ 2 - ε ^ 2 / 8) (∑' k, ‖⟪b k, x⟫_ℂ‖ ^ 2 + 1) ∈
      𝓝 (∑' k, ‖⟪b k, x⟫_ℂ‖ ^ 2) := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp (hhs.eventually hmem)
  have htail : ∑' k : ↑((s : Set κ)ᶜ), ‖⟪b k.1, x⟫_ℂ‖ ^ 2 < ε ^ 2 / 8 := by
    have hsplit := hsumm_x.sum_add_tsum_compl (s := s)
    have hgt : ∑' k, ‖⟪b k, x⟫_ℂ‖ ^ 2 - ε ^ 2 / 8 < ∑ k ∈ s, ‖⟪b k, x⟫_ℂ‖ ^ 2 :=
      (hs s (Finset.Subset.refl s)).1
    linarith
  -- Each finite-sum term `t ↦ (e^{-t λ_k²} - e^{-t₀ λ_k²})² ‖⟪b_k, x⟫‖²` is continuous at `t₀`.
  have hfin_cont : ContinuousAt (fun t ↦ ∑ k ∈ s,
      (Real.exp (-max t 0 * lam k ^ 2) - Real.exp (-t₀ * lam k ^ 2)) ^ 2 *
        ‖⟪b k, x⟫_ℂ‖ ^ 2) t₀ := by
    refine (continuous_finsetSum s fun k _ ↦ ?_).continuousAt
    have hc1 : Continuous (fun t ↦ Real.exp (-max t 0 * lam k ^ 2)) :=
      Real.continuous_exp.comp ((continuous_id.max continuous_const).neg.mul continuous_const)
    exact ((hc1.sub continuous_const).pow 2).mul continuous_const
  have hfin_zero : ∑ k ∈ s,
      (Real.exp (-max t₀ 0 * lam k ^ 2) - Real.exp (-t₀ * lam k ^ 2)) ^ 2 *
        ‖⟪b k, x⟫_ℂ‖ ^ 2 = 0 := by
    simp [max_eq_left (Set.mem_Ici.mp ht₀)]
  have hev := hfin_cont.tendsto.eventually (gt_mem_nhds (by rw [hfin_zero]; exact hε2))
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht_fin ht0
  rw [dist_eq_norm]
  have hsq_eq : ‖heatOp b lam t x - heatOp b lam t₀ x‖ ^ 2 =
      ∑' k : κ, (Real.exp (-t * lam k ^ 2) - Real.exp (-t₀ * lam k ^ 2)) ^ 2 *
        ‖⟪b k, x⟫_ℂ‖ ^ 2 := by
    rw [← b.repr.norm_map, ← Real.rpow_two,
      show (2 : ℝ) = (2 : ℝ≥0∞).toReal by simp,
      lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, map_sub, lp.coeFn_sub, Pi.sub_apply,
      HilbertBasis.repr_apply_apply, inner_basis_heatOp b lam ht0,
      inner_basis_heatOp b lam ht₀, ← sub_mul, norm_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsumm_d : Summable (fun k : κ ↦
      (Real.exp (-t * lam k ^ 2) - Real.exp (-t₀ * lam k ^ 2)) ^ 2 * ‖⟪b k, x⟫_ℂ‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hsumm_x.mul_left 4)
    have hle1 : Real.exp (-t * lam k ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ici.mp ht0, sq_nonneg (lam k)])
    have hle2 : Real.exp (-t₀ * lam k ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ici.mp ht₀, sq_nonneg (lam k)])
    have hdiff_le : (Real.exp (-t * lam k ^ 2) - Real.exp (-t₀ * lam k ^ 2)) ^ 2 ≤ 4 := by
      nlinarith [Real.exp_pos (-t * lam k ^ 2), Real.exp_pos (-t₀ * lam k ^ 2)]
    exact mul_le_mul_of_nonneg_right hdiff_le (sq_nonneg ‖⟪b k, x⟫_ℂ‖)
  rw [← hsumm_d.sum_add_tsum_compl (s := s)] at hsq_eq
  have htail_le : ∑' k : ↑((s : Set κ)ᶜ),
      (Real.exp (-t * lam k.1 ^ 2) - Real.exp (-t₀ * lam k.1 ^ 2)) ^ 2 * ‖⟪b k.1, x⟫_ℂ‖ ^ 2 ≤
      4 * ∑' k : ↑((s : Set κ)ᶜ), ‖⟪b k.1, x⟫_ℂ‖ ^ 2 := by
    rw [← tsum_mul_left]
    refine (hsumm_d.comp_injective Subtype.val_injective).tsum_le_tsum (fun k ↦ ?_)
      ((hsumm_x.comp_injective Subtype.val_injective).mul_left 4)
    have hle1 : Real.exp (-t * lam k.1 ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ici.mp ht0, sq_nonneg (lam k.1)])
    have hle2 : Real.exp (-t₀ * lam k.1 ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ici.mp ht₀, sq_nonneg (lam k.1)])
    have hdiff_le : (Real.exp (-t * lam k.1 ^ 2) - Real.exp (-t₀ * lam k.1 ^ 2)) ^ 2 ≤ 4 := by
      nlinarith [Real.exp_pos (-t * lam k.1 ^ 2), Real.exp_pos (-t₀ * lam k.1 ^ 2)]
    exact mul_le_mul_of_nonneg_right hdiff_le (sq_nonneg ‖⟪b k.1, x⟫_ℂ‖)
  have hfin_lt : ∑ k ∈ s,
      (Real.exp (-t * lam k ^ 2) - Real.exp (-t₀ * lam k ^ 2)) ^ 2 * ‖⟪b k, x⟫_ℂ‖ ^ 2 <
      ε ^ 2 / 2 := by
    simpa only [max_eq_left (Set.mem_Ici.mp ht0)] using ht_fin
  have hsq_lt : ‖heatOp b lam t x - heatOp b lam t₀ x‖ ^ 2 < ε ^ 2 := by linarith
  nlinarith [norm_nonneg (heatOp b lam t x - heatOp b lam t₀ x)]

omit [CompleteSpace H] in
/-- Strong continuity of products of uniformly bounded strongly continuous operator families. -/
theorem continuousOn_mul_apply_of_strong {X : Type*} [TopologicalSpace X] {U : Set X}
    {P Q : X → (H →L[ℂ] H)} {M : ℝ} (hM : ∀ x ∈ U, ‖P x‖ ≤ M)
    (hP : ∀ v : H, ContinuousOn (fun x ↦ P x v) U)
    (hQ : ∀ v : H, ContinuousOn (fun x ↦ Q x v) U) (v : H) :
    ContinuousOn (fun x ↦ (P x * Q x) v) U := by
  intro x₀ hx₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hM1 : 0 < max M 0 + 1 := by positivity
  have hQ_ev := (Metric.tendsto_nhds.mp (hQ v x₀ hx₀)) (ε / (2 * (max M 0 + 1))) (by positivity)
  have hP_ev := (Metric.tendsto_nhds.mp (hP (Q x₀ v) x₀ hx₀)) (ε / 2) (half_pos hε)
  filter_upwards [hQ_ev, hP_ev, self_mem_nhdsWithin] with x hxQ hxP hxU
  rw [dist_eq_norm] at hxQ hxP ⊢
  simp only [mul_apply_eq_comp]
  have hsplit : P x (Q x v) - P x₀ (Q x₀ v) =
      P x (Q x v - Q x₀ v) + (P x (Q x₀ v) - P x₀ (Q x₀ v)) := by
    rw [map_sub]; abel
  rw [hsplit]
  have h1 : ‖P x (Q x v - Q x₀ v)‖ ≤ (max M 0 + 1) * ‖Q x v - Q x₀ v‖ := by
    calc ‖P x (Q x v - Q x₀ v)‖ ≤ ‖P x‖ * ‖Q x v - Q x₀ v‖ := (P x).le_opNorm _
      _ ≤ (max M 0 + 1) * ‖Q x v - Q x₀ v‖ :=
          mul_le_mul_of_nonneg_right ((hM x hxU).trans (by linarith [le_max_left M 0]))
            (norm_nonneg _)
  have h2 : (max M 0 + 1) * ‖Q x v - Q x₀ v‖ < ε / 2 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (max M 0 + 1))).mp hxQ
    linarith
  calc ‖P x (Q x v - Q x₀ v) + (P x (Q x₀ v) - P x₀ (Q x₀ v))‖
      ≤ ‖P x (Q x v - Q x₀ v)‖ + ‖P x (Q x₀ v) - P x₀ (Q x₀ v)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- Continuity of `x ↦ hilbertTrace (P x * |D|^m e^{-δ D²})` via Weierstrass M-test whenever `P`
is uniformly bounded and strongly continuous on `U`. -/
theorem continuousOn_hilbertTrace_strong_mul_absDiracPowHeat {X κ : Type*} [TopologicalSpace X]
    {U : Set X} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hsumm : Summable (fun k : κ ↦ |lam k| ^ m * Real.exp (-δ * lam k ^ 2)))
    {P : X → (H →L[ℂ] H)} {M : ℝ} (hM : ∀ x ∈ U, ‖P x‖ ≤ M)
    (hP : ∀ v : H, ContinuousOn (fun x ↦ P x v) U) :
    ContinuousOn (fun x ↦ hilbertTrace (P x * absDiracPowHeat b lam m δ)) U := by
  have htc : IsTraceClass (absDiracPowHeat b lam m δ) := by
    rw [absDiracPowHeat, dite_eq_left hδ]
    refine (isTraceClass_hilbertDiag b _ ?_).1
    refine hsumm.congr fun k ↦ ?_
    rw [mkLinfty_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hrew : ∀ x : X, hilbertTrace (P x * absDiracPowHeat b lam m δ) =
      ∑' k : κ, ((|lam k| ^ m * Real.exp (-δ * lam k ^ 2) : ℝ) : ℂ) * ⟪b k, P x (b k)⟫_ℂ := by
    intro x
    rw [← operatorTraceOn_eq_hilbertTrace (isTraceClass_mul_left (P x) htc) b, operatorTraceOn_def]
    refine tsum_congr fun k ↦ ?_
    rw [mul_apply_eq_comp, absDiracPowHeat_apply_basis b lam m hδ k, map_smul, inner_smul_right]
  simp_rw [hrew]
  refine continuousOn_tsum (u := fun k ↦ max M 0 * (|lam k| ^ m * Real.exp (-δ * lam k ^ 2)))
    (fun k ↦ continuousOn_const.mul (continuous_const.continuousOn.inner (hP (b k))))
    (hsumm.mul_left (max M 0)) fun k x hx ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hcs : ‖⟪b k, P x (b k)⟫_ℂ‖ ≤ max M 0 := by
    calc ‖⟪b k, P x (b k)⟫_ℂ‖ ≤ ‖b k‖ * ‖P x (b k)‖ := norm_inner_le_norm _ _
      _ = ‖P x (b k)‖ := by rw [b.orthonormal.1 k, one_mul]
      _ ≤ ‖P x‖ * ‖b k‖ := (P x).le_opNorm (b k)
      _ = ‖P x‖ := by rw [b.orthonormal.1 k, mul_one]
      _ ≤ max M 0 := (hM x hx).trans (le_max_left M 0)
  nlinarith [mul_nonneg (pow_nonneg (abs_nonneg (lam k)) m) (Real.exp_pos (-δ * lam k ^ 2)).le]

/-- Specialization to `m = 0`: continuity of `x ↦ hilbertTrace (P x * heatOp b lam δ)`. -/
theorem continuousOn_hilbertTrace_strong_mul_heatOp {X κ : Type*} [TopologicalSpace X]
    {U : Set X} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsumm : Summable (fun k : κ ↦ Real.exp (-δ * lam k ^ 2)))
    {P : X → (H →L[ℂ] H)} {M : ℝ} (hM : ∀ x ∈ U, ‖P x‖ ≤ M)
    (hP : ∀ v : H, ContinuousOn (fun x ↦ P x v) U) :
    ContinuousOn (fun x ↦ hilbertTrace (P x * heatOp b lam δ)) U := by
  rw [← absDiracPowHeat_zero_pow b lam hδ]
  exact continuousOn_hilbertTrace_strong_mul_absDiracPowHeat b lam 0 hδ
    (by simpa using hsumm) hM hP

end HeatOperators

end ConnesMoscovici
end TauCeti
