/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Normalized
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Normalized
public import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct
public import TauCeti.NumberTheory.ModularForms.Twist.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
# Twisted Edge Nonvanishing and Hecke-Damped Eisenstein Analytic Continuation

Under standard Lean axioms, this submodule proves the Euler-product nonvanishing of twisted newform
$L$-series at $s = k - 1$ ($k \ge 4$) and constructs the Hecke-damped weighted Eisenstein series
`dampedEisenstein W j τ s` across all weights $j \ge 1$ (via two-term damped Weierstrass $\zeta$
and $\wp$ series in weights $1$ and $2$), proving holomorphy on `dampedDom`, evaluation at $s = 0$,
identification with `dampedLat` for $\mathrm{Re}(s) > 1$, and $\mathrm{SL}_2(\mathbb{Z})$-slash
equivariance (`\label{sec:esk-damped-eisenstein}`).
-/

public noncomputable section

open Complex CongruenceSubgroup Filter HeckeRing.GL2
open Matrix Matrix.SpecialLinearGroup ModularForm Set
open UpperHalfPlane hiding I
open scoped ComplexConjugate MatrixGroups ModularForm Pointwise Real Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods

/-- Agreement of `ModularForm.L` with the $q$-expansion `LSeries` on the half-plane of absolute
convergence $\mathrm{Re}(s) > (k + 1) / 2$. -/
theorem cuspForm_L_eq_LSeries_of_lt_re {L : ℕ} [NeZero L] {k : ℤ} (hk0 : 0 < k)
    (g : CuspForm ((Gamma1 L).map (mapGL ℝ)) k) {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    ModularForm.L hk0 g s = LSeries (fun n ↦ (qExpansion 1 g).coeff n) s := by
  obtain ⟨F, hF, hFa⟩ := (CuspForm.hasEntireExtension_qExpansion_coeff g).exists_extension
  have habs := CuspForm.abscissaOfAbsConv_qExpansion_coeff_le g
  have hFE := CuspForm.eq_strictWidthInfty_cpow_mul_L g hk0 hF fun {z} hz ↦
    hFa (habs.trans_lt (by exact_mod_cast (by linarith : ((k : ℝ) + 1) / 2 < z.re)))
  have hs_eq := congrFun hFE s
  rw [hFa (habs.trans_lt (by exact_mod_cast hs)), strictWidthInfty_Gamma1, Complex.ofReal_one,
    Complex.one_cpow, one_mul] at hs_eq
  exact hs_eq.symm

/-- Euler product factorization and nonvanishing of the twisted newform `LSeries` on
$\mathrm{Re}(s) > (k + 1) / 2$ for any Dirichlet character $\psi$ modulo $q$. -/
theorem twist_LSeries_hasProd_and_ne_zero {N q : ℕ} [NeZero N] [NeZero q] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (ψ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : ((k : ℝ) + 1) / 2 < s.re) :
    HasProd (fun p : Nat.Primes ↦
        (1 - ψ (p : ℕ) * (qExpansion 1 f.toCuspForm).coeff (p : ℕ) * (p : ℂ) ^ (-s) +
          (ψ (p : ℕ) ^ 2 * f.dirichletLift (p : ℕ) * (p : ℂ) ^ (k - 1)) *
            (p : ℂ) ^ (-2 * s))⁻¹)
      (LSeries (fun n : ℕ ↦ ψ n * (qExpansion 1 f.toCuspForm).coeff n) s) ∧
    LSeries (fun n : ℕ ↦ ψ n * (qExpansion 1 f.toCuspForm).coeff n) s ≠ 0 := by
  let L : ℕ := N * (q * q)
  let _ : NeZero L := ⟨mul_ne_zero (NeZero.ne N) (mul_ne_zero (NeZero.ne q) (NeZero.ne q))⟩
  have hNL : N * q ∣ L := ⟨q, by ring⟩
  have hML : q * q ∣ L := dvd_mul_left (q * q) N
  let g := CuspForm.twist ψ hNL hML f.toCuspForm
  let a : ℕ → ℂ := fun n ↦ ψ n * (qExpansion 1 f.toCuspForm).coeff n
  have hsum := CuspForm.LSeriesSummable_qExpansion_coeff g hs
  rw [strictWidthInfty_Gamma1] at hsum
  have heq : (fun n : ℕ ↦ (qExpansion 1 g).coeff n) = a :=
    funext fun n ↦ CuspForm.qExpansion_twist_coeff ψ hNL hML f.toCuspForm n
  have hsum' : LSeriesSummable a s := heq ▸ hsum
  have hf1 : (qExpansion 1 f.toEigenform.toCuspForm).coeff 1 = 1 := by
    simpa only [HeckeRing.GL2.Newform.toEigenform_toCuspForm] using f.isNorm
  have h₁ : a 1 = 1 := by
    dsimp [a]
    rw [Nat.cast_one, map_one, one_mul, f.isNorm]
  have hmul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → a (m * n) = a m * a n :=
    fun _ _ hmn ↦ by
      have hfm := f.toEigenform.qExpansion_coeff_mul hf1 hmn
      simp only [HeckeRing.GL2.Newform.toEigenform_toCuspForm] at hfm
      dsimp [a]
      rw [Nat.cast_mul, map_mul, hfm]
      ring
  have hrec : ∀ p : ℕ, p.Prime → ∀ r : ℕ,
      a (p ^ (r + 2)) =
        a p * a (p ^ (r + 1)) -
          (ψ p ^ 2 * f.dirichletLift p * (p : ℂ) ^ (k - 1)) * a (p ^ r) := fun p hp r ↦ by
    have hfr := f.toEigenform.qExpansion_coeff_prime_pow_add_two hf1 hp r
    simp only [HeckeRing.GL2.Newform.toEigenform_toCuspForm,
      HeckeRing.GL2.Newform.toEigenform_χ, ← HeckeRing.GL2.Newform.dirichletLift_def] at hfr
    dsimp [a]
    rw [hfr, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, map_pow, map_pow, map_pow, pow_add,
      pow_succ]
    ring
  have hp := TauCeti.LSeries.LSeries_eulerProduct_hasProd_of_recurrence h₁ hmul hrec hsum'
  have hne := TauCeti.LSeries.LSeries_ne_zero_of_recurrence h₁ hmul hrec hsum'
  refine ⟨hp.congr_fun fun p ↦ ?_, hne⟩
  dsimp [a]

/-- Nonvanishing of the twisted newform $L$-function at the edge point $s = k - 1$ for weight
$k \ge 4$. -/
theorem L_twist_ne_zero {N q k : ℕ} [NeZero N] [NeZero q] [NeZero (N * (q * q))]
    (hk4 : 4 ≤ k) (hk0 : 0 < (k : ℤ)) (f : HeckeRing.GL2.Newform N (k : ℤ))
    (ψ : DirichletCharacter ℂ q) :
    ModularForm.L hk0
      (CuspForm.twist ψ ⟨q, by ring⟩ (dvd_mul_left (q * q) N) f.toCuspForm)
      ((k - 1 : ℕ) : ℂ) ≠ 0 := by
  have hs : (((k : ℤ) : ℝ) + 1) / 2 < (((k - 1 : ℕ) : ℂ)).re := by
    rw [Complex.natCast_re, Nat.cast_sub (by omega : 1 ≤ k)]
    have hk4' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    push_cast
    linarith
  rw [cuspForm_L_eq_LSeries_of_lt_re hk0 _ hs]
  have hcongr : (fun n : ℕ ↦ (qExpansion 1
      (CuspForm.twist ψ ⟨q, by ring⟩ (dvd_mul_left (q * q) N) f.toCuspForm)).coeff n) =
      fun n : ℕ ↦ ψ n * (qExpansion 1 f.toCuspForm).coeff n :=
    funext fun n ↦ CuspForm.qExpansion_twist_coeff ψ _ _ f.toCuspForm n
  rw [hcongr]
  exact (twist_LSeries_hasProd_and_ne_zero f ψ hs).2

/-- The open right half-plane $\{s \in \mathbb{C} : -1/5 < \mathrm{Re}(s)\}$ of holomorphy for
Hecke-damped Eisenstein series. -/
@[expose] def dampedDom : Set ℂ :=
  {s : ℂ | -1 / 5 < s.re}

/-- Membership in `dampedDom` means $-1/5 < \mathrm{Re}(s)$. -/
@[simp]
theorem mem_dampedDom_iff {s : ℂ} : s ∈ dampedDom ↔ -1 / 5 < s.re :=
  Iff.rfl

/-- `dampedDom` is an open subset of $\mathbb{C}$. -/
theorem isOpen_dampedDom : IsOpen dampedDom :=
  isOpen_lt continuous_const Complex.continuous_re

/-- Complex power $|w|^{-2s} = \exp(\log(|w|^2) \cdot (-s))$ extended by $0$ at $w = 0$. -/
@[expose] def normSqCpow (w s : ℂ) : ℂ :=
  if w = 0 then 0 else Complex.exp ((Real.log (Complex.normSq w) : ℂ) * (-s))

private theorem differentiable_normSqCpow (w : ℂ) : Differentiable ℂ (normSqCpow w) := by
  unfold normSqCpow
  split_ifs
  · exact differentiable_const 0
  · exact ((differentiable_id.neg).const_mul _).cexp

/-- Explicit formula for `normSqCpow`. -/
theorem normSqCpow_def (w s : ℂ) :
    normSqCpow w s = if w = 0 then 0 else Complex.exp ((Real.log (Complex.normSq w) : ℂ) * (-s)) :=
  rfl

/-- `normSqCpow` vanishes at $w = 0$. -/
@[simp]
theorem normSqCpow_zero_left (s : ℂ) : normSqCpow 0 s = 0 := by
  simp [normSqCpow]

/-- At $s = 0$, `normSqCpow w 0 = 1` for every $w \neq 0$. -/
theorem normSqCpow_zero_right {w : ℂ} (hw : w ≠ 0) : normSqCpow w 0 = 1 := by
  simp [normSqCpow, hw]

/-- Evenness `normSqCpow (-w) s = normSqCpow w s`. -/
@[simp]
theorem normSqCpow_neg (w s : ℂ) : normSqCpow (-w) s = normSqCpow w s := by
  simp [normSqCpow]

/-- Complex norm identity `‖normSqCpow w s‖ = ‖w‖ ^ (-2 * s.re)` for $w \neq 0$. -/
theorem norm_normSqCpow {w : ℂ} (hw : w ≠ 0) (s : ℂ) :
    ‖normSqCpow w s‖ = ‖w‖ ^ (-2 * s.re) := by
  rw [normSqCpow, ite_eq_right hw, Complex.norm_exp]
  have hre : (((Real.log (Complex.normSq w) : ℂ) * (-s))).re =
      Real.log ‖w‖ * (-2 * s.re) := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, zero_mul, sub_zero, Complex.normSq_eq_norm_sq, Real.log_pow, Nat.cast_ofNat]
    ring
  rw [hre, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

/-- Multiplicativity of `normSqCpow` in its first argument. -/
theorem normSqCpow_mul (w₁ w₂ s : ℂ) :
    normSqCpow (w₁ * w₂) s = normSqCpow w₁ s * normSqCpow w₂ s := by
  rcases eq_or_ne w₁ 0 with rfl | hw₁
  · simp [normSqCpow]
  · rcases eq_or_ne w₂ 0 with rfl | hw₂
    · simp [normSqCpow]
    · have h12 : w₁ * w₂ ≠ 0 := mul_ne_zero hw₁ hw₂
      rw [normSqCpow, normSqCpow, normSqCpow, ite_eq_right h12, ite_eq_right hw₁,
        ite_eq_right hw₂, map_mul Complex.normSq,
        Real.log_mul (Complex.normSq_pos.mpr hw₁).ne' (Complex.normSq_pos.mpr hw₂).ne',
        Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem normSqCpow_one_left (s : ℂ) : normSqCpow 1 s = 1 := by
  simp [normSqCpow]

private theorem zpow_mul_normSqCpow_zero {j : ℤ} (hj : j ≠ 0) (w : ℂ) :
    w ^ (-j) * normSqCpow w 0 = w ^ (-j) := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [_root_.zero_zpow _ (neg_ne_zero.mpr hj), zero_mul]
  · rw [normSqCpow_zero_right hw, mul_one]

/-- Parity transformation of `w ^ (-j) * normSqCpow w s` under $w \mapsto -w$. -/
theorem zpow_mul_normSqCpow_neg (j : ℕ) (w s : ℂ) :
    (-w) ^ (-((j : ℕ) : ℤ)) * normSqCpow (-w) s =
      (-1 : ℂ) ^ j * (w ^ (-((j : ℕ) : ℤ)) * normSqCpow w s) := by
  rw [normSqCpow_neg]
  have h1 : (-w) = (-1 : ℂ) * w := by ring
  rw [h1, mul_zpow, _root_.zpow_neg, zpow_natCast, _root_.zpow_neg, zpow_natCast]
  have hinv : ((-1 : ℂ) ^ j)⁻¹ = (-1 : ℂ) ^ j :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])
  rw [hinv, mul_assoc]

/-- Lattice point $y_0 \tau + y_1 \in \mathbb{C}$ attached to $\tau \in \mathbb{H}$ and
$y \in \mathbb{Z}^2$. -/
@[expose] def latPoint (τ : ℍ) (y : Fin 2 → ℤ) : ℂ :=
  (y 0 : ℂ) * τ + y 1

/-- Explicit formula `latPoint τ y = y 0 * τ + y 1`. -/
theorem latPoint_def (τ : ℍ) (y : Fin 2 → ℤ) : latPoint τ y = (y 0 : ℂ) * τ + y 1 :=
  rfl

/-- `latPoint τ 0 = 0`. -/
@[simp]
theorem latPoint_zero (τ : ℍ) : latPoint τ 0 = 0 := by
  simp [latPoint]

/-- Oddness `latPoint τ (-y) = -latPoint τ y`. -/
@[simp]
theorem latPoint_neg (τ : ℍ) (y : Fin 2 → ℤ) : latPoint τ (-y) = -latPoint τ y := by
  simp only [latPoint, Pi.neg_apply, Int.cast_neg]
  ring

/-- Regularized lattice summand of the Hecke-damped Weierstrass $\wp$-series. -/
@[expose] def dampedPTerm (u : ℂ) (τ : ℍ) (y : Fin 2 → ℤ) (s : ℂ) : ℂ :=
  (u - latPoint τ y) ^ (-2 : ℤ) * normSqCpow (u - latPoint τ y) s -
    (latPoint τ y) ^ (-2 : ℤ) * normSqCpow (latPoint τ y) s

/-- Definitional unfolding of `dampedPTerm`. -/
theorem dampedPTerm_def (u : ℂ) (τ : ℍ) (y : Fin 2 → ℤ) (s : ℂ) :
    dampedPTerm u τ y s =
      (u - latPoint τ y) ^ (-2 : ℤ) * normSqCpow (u - latPoint τ y) s -
        (latPoint τ y) ^ (-2 : ℤ) * normSqCpow (latPoint τ y) s :=
  rfl

/-- Hecke-damped Weierstrass $\wp$-series summed over $\mathbb{Z}^2$. -/
@[expose] def dampedP (u : ℂ) (τ : ℍ) (s : ℂ) : ℂ :=
  ∑' y : Fin 2 → ℤ, dampedPTerm u τ y s

/-- Definitional unfolding of `dampedP`. -/
theorem dampedP_def (u : ℂ) (τ : ℍ) (s : ℂ) :
    dampedP u τ s = ∑' y : Fin 2 → ℤ, dampedPTerm u τ y s :=
  rfl

/-- Two-term-regularized lattice summand of the Hecke-damped Weierstrass $\zeta$-series, holomorphic
in $s$ across $\mathrm{Re}(s) > -1/5$. -/
@[expose] def dampedZetaTerm (u : ℂ) (τ : ℍ) (y : Fin 2 → ℤ) (s : ℂ) : ℂ :=
  (u - latPoint τ y)⁻¹ * normSqCpow (u - latPoint τ y) s +
    (latPoint τ y)⁻¹ * normSqCpow (latPoint τ y) s +
    ((1 + s) * u * (latPoint τ y) ^ (-2 : ℤ) +
      s * conj u * (latPoint τ y)⁻¹ * (conj (latPoint τ y))⁻¹) *
      normSqCpow (latPoint τ y) s

/-- Definitional unfolding of `dampedZetaTerm`. -/
theorem dampedZetaTerm_def (u : ℂ) (τ : ℍ) (y : Fin 2 → ℤ) (s : ℂ) :
    dampedZetaTerm u τ y s =
      (u - latPoint τ y)⁻¹ * normSqCpow (u - latPoint τ y) s +
        (latPoint τ y)⁻¹ * normSqCpow (latPoint τ y) s +
        ((1 + s) * u * (latPoint τ y) ^ (-2 : ℤ) +
          s * conj u * (latPoint τ y)⁻¹ * (conj (latPoint τ y))⁻¹) *
          normSqCpow (latPoint τ y) s :=
  rfl

/-- Hecke-damped Weierstrass $\zeta$-series summed over $\mathbb{Z}^2$. -/
@[expose] def dampedZeta (u : ℂ) (τ : ℍ) (s : ℂ) : ℂ :=
  ∑' y : Fin 2 → ℤ, dampedZetaTerm u τ y s

/-- Definitional unfolding of `dampedZeta`. -/
theorem dampedZeta_def (u : ℂ) (τ : ℍ) (s : ℂ) :
    dampedZeta u τ s = ∑' y : Fin 2 → ℤ, dampedZetaTerm u τ y s :=
  rfl

/-- Real-analytic Hecke-damped weighted Eisenstein series of weight $j \ge 1$, continuing
holomorphically in $s$ across `dampedDom`. -/
@[expose] def dampedEisenstein {M : ℕ} [NeZero M] (W : (Fin 2 → ZMod M) → ℂ) : ℕ → ℍ → ℂ → ℂ
  | 0, _, _ => 0
  | 1, τ, s =>
      (τ.im : ℂ) ^ s * (M : ℂ)⁻¹ * normSqCpow (M : ℂ) s *
        ∑ a : Fin 2 → ZMod M, W a *
          (dampedZeta (((a 0).val * (τ : ℂ) + (a 1).val) / M) τ s -
            (2 * (a 0).val / (M : ℂ)) * dampedZeta ((τ : ℂ) / 2) τ s -
            (2 * (a 1).val / (M : ℂ)) * dampedZeta (1 / 2) τ s)
  | 2, τ, s =>
      (τ.im : ℂ) ^ s * ((M : ℂ) ^ 2)⁻¹ * normSqCpow (M : ℂ) s *
        ∑ a : Fin 2 → ZMod M, W a *
          dampedP (((a 0).val * (τ : ℂ) + (a 1).val) / M) τ s
  | m + 3, τ, s =>
      (τ.im : ℂ) ^ s * ∑' v : Fin 2 → ℤ,
        W ((↑) ∘ v) * (latPoint τ v) ^ (-((m + 3 : ℕ) : ℤ)) * normSqCpow (latPoint τ v) s

/-- Weight-$1$ formula for `dampedEisenstein`. -/
@[simp]
theorem dampedEisenstein_one {M : ℕ} [NeZero M] (W : (Fin 2 → ZMod M) → ℂ) (τ : ℍ) (s : ℂ) :
    dampedEisenstein W 1 τ s =
      (τ.im : ℂ) ^ s * (M : ℂ)⁻¹ * normSqCpow (M : ℂ) s *
        ∑ a : Fin 2 → ZMod M, W a *
          (dampedZeta (((a 0).val * (τ : ℂ) + (a 1).val) / M) τ s -
            (2 * (a 0).val / (M : ℂ)) * dampedZeta ((τ : ℂ) / 2) τ s -
            (2 * (a 1).val / (M : ℂ)) * dampedZeta (1 / 2) τ s) :=
  rfl

/-- Weight-$2$ formula for `dampedEisenstein`. -/
@[simp]
theorem dampedEisenstein_two {M : ℕ} [NeZero M] (W : (Fin 2 → ZMod M) → ℂ) (τ : ℍ) (s : ℂ) :
    dampedEisenstein W 2 τ s =
      (τ.im : ℂ) ^ s * ((M : ℂ) ^ 2)⁻¹ * normSqCpow (M : ℂ) s *
        ∑ a : Fin 2 → ZMod M, W a *
          dampedP (((a 0).val * (τ : ℂ) + (a 1).val) / M) τ s :=
  rfl

/-- Higher-weight ($j = m + 3$) formula for `dampedEisenstein`. -/
@[simp]
theorem dampedEisenstein_add_three {M : ℕ} [NeZero M] (W : (Fin 2 → ZMod M) → ℂ)
    (m : ℕ) (τ : ℍ) (s : ℂ) :
    dampedEisenstein W (m + 3) τ s =
      (τ.im : ℂ) ^ s * ∑' v : Fin 2 → ℤ,
        W ((↑) ∘ v) * (latPoint τ v) ^ (-((m + 3 : ℕ) : ℤ)) * normSqCpow (latPoint τ v) s :=
  rfl

private theorem one_sub_mul_bounds {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1 / 2) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ ‖1 - (t : ℂ) * ξ‖ ∧ 1 - (t : ℂ) * ξ ≠ 0 ∧
      1 / 4 ≤ Complex.normSq (1 - (t : ℂ) * ξ) ∧ Complex.normSq (1 - (t : ℂ) * ξ) ≤ 4 := by
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have htx : ‖(t : ℂ) * ξ‖ ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg ξ, abs_nonneg t]
  have hlow : 1 / 2 ≤ ‖1 - (t : ℂ) * ξ‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * ξ)
    rw [norm_one] at htri
    linarith
  have hup : ‖1 - (t : ℂ) * ξ‖ ≤ 2 := by
    have htri := norm_sub_le (1 : ℂ) ((t : ℂ) * ξ)
    rw [norm_one] at htri
    linarith
  refine ⟨hlow, norm_pos_iff.mp (by linarith), ?_, ?_⟩
  · rw [Complex.normSq_eq_norm_sq]
    nlinarith
  · rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (1 - (t : ℂ) * ξ)]

private theorem hasDerivAt_normSqCpow_line (s : ℂ) {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1 / 2) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ normSqCpow (1 - (x : ℂ) * ξ) s)
      (normSqCpow (1 - (t : ℂ) * ξ) s *
        (-s * (((-2 * ξ.re + 2 * Complex.normSq ξ * t) /
          Complex.normSq (1 - (t : ℂ) * ξ) : ℝ) : ℂ))) t ∧
    ‖normSqCpow (1 - (t : ℂ) * ξ) s‖ ≤ Real.exp (2 * ‖s‖) ∧
    |(-2 * ξ.re + 2 * Complex.normSq ξ * t) / Complex.normSq (1 - (t : ℂ) * ξ)| ≤ 16 * ‖ξ‖ := by
  obtain ⟨_, hne, hq_lo, hq_hi⟩ := one_sub_mul_bounds hξ ht
  let q : ℝ → ℝ := fun x ↦ 1 - 2 * ξ.re * x + Complex.normSq ξ * x ^ 2
  have hq_eq : ∀ x : ℝ, Complex.normSq (1 - (x : ℂ) * ξ) = q x := fun x ↦ by
    simp only [q, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im,
      Complex.mul_im]
    ring
  have hqt_pos : 0 < q t := by
    rw [← hq_eq t]
    linarith
  have hq_deriv : HasDerivAt q (-2 * ξ.re + 2 * Complex.normSq ξ * t) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * ξ.re * x) (-2 * ξ.re) t :=
      (HasDerivAt.const_sub (1 : ℝ) ((hasDerivAt_id' t).const_mul (2 * ξ.re))).congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.normSq ξ * x ^ 2) (2 * Complex.normSq ξ * t) t :=
      ((hasDerivAt_pow 2 t).const_mul (Complex.normSq ξ)).congr_deriv (by ring)
    exact h1.add h2
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (q x))
      ((-2 * ξ.re + 2 * Complex.normSq ξ * t) / q t) t := hq_deriv.log hqt_pos.ne'
  have hlogC : HasDerivAt (fun x : ℝ ↦ (Real.log (q x) : ℂ))
      (((-2 * ξ.re + 2 * Complex.normSq ξ * t) / q t : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hlog
  have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp ((Real.log (q x) : ℂ) * (-s)))
      (Complex.exp ((Real.log (q t) : ℂ) * (-s)) *
        (((((-2 * ξ.re + 2 * Complex.normSq ξ * t) / q t : ℝ) : ℂ)) * (-s))) t := by
    have hmul : HasDerivAt (fun x : ℝ ↦ (Real.log (q x) : ℂ) * (-s))
        (((((-2 * ξ.re + 2 * Complex.normSq ξ * t) / q t : ℝ) : ℂ)) * (-s)) t :=
      (hlogC.mul (hasDerivAt_const t (-s))).congr_deriv (by ring)
    exact hmul.cexp
  have hloc : (fun x : ℝ ↦ Complex.exp ((Real.log (q x) : ℂ) * (-s))) =ᶠ[𝓝 t]
      (fun x : ℝ ↦ normSqCpow (1 - (x : ℂ) * ξ) s) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ 1 - (x : ℂ) * ξ) t :=
      continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    filter_upwards [hcont.eventually_ne hne] with x hx
    rw [normSqCpow, ite_eq_right hx, hq_eq x]
  have hd : HasDerivAt (fun x : ℝ ↦ normSqCpow (1 - (x : ℂ) * ξ) s) _ t :=
    hexp.congr_of_eventuallyEq hloc.symm
  have hd' : HasDerivAt (fun x : ℝ ↦ normSqCpow (1 - (x : ℂ) * ξ) s)
      (normSqCpow (1 - (t : ℂ) * ξ) s *
        (-s * (((-2 * ξ.re + 2 * Complex.normSq ξ * t) /
          Complex.normSq (1 - (t : ℂ) * ξ) : ℝ) : ℂ))) t := by
    refine hd.congr_deriv ?_
    rw [normSqCpow, ite_eq_right hne, hq_eq t]
    ring
  have hnorm_B : ‖normSqCpow (1 - (t : ℂ) * ξ) s‖ ≤ Real.exp (2 * ‖s‖) := by
    rw [normSqCpow, ite_eq_right hne, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, zero_mul, sub_zero]
    have hlog_abs : |Real.log (Complex.normSq (1 - (t : ℂ) * ξ))| ≤ 2 := by
      rw [abs_le]
      have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h := Real.add_one_le_exp (1 : ℝ)
        have hsq : (4 : ℝ) ≤ (1 + 1) ^ 2 := by norm_num
        have h2 : (2 : ℕ) * (1 : ℝ) = 2 := by norm_num
        calc (4 : ℝ) ≤ (Real.exp 1) ^ 2 := hsq.trans (pow_le_pow_left₀ (by norm_num) h 2)
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul, h2]
      have hexp_neg2 : Real.exp (-2) ≤ 1 / 4 := by
        rw [Real.exp_neg, one_div]
        exact (inv_le_inv₀ (Real.exp_pos 2) (by norm_num)).mpr hexp2
      have hlo : -2 ≤ Real.log (Complex.normSq (1 - (t : ℂ) * ξ)) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith
      exact ⟨hlo, (Real.log_le_iff_le_exp (by linarith)).mpr (hq_hi.trans hexp2)⟩
    calc Real.log (Complex.normSq (1 - (t : ℂ) * ξ)) * (-s.re)
        ≤ |Real.log (Complex.normSq (1 - (t : ℂ) * ξ)) * (-s.re)| := le_abs_self _
      _ = |Real.log (Complex.normSq (1 - (t : ℂ) * ξ))| * |s.re| := by rw [abs_mul, abs_neg]
      _ ≤ 2 * ‖s‖ := mul_le_mul hlog_abs (Complex.abs_re_le_norm s) (abs_nonneg _) (by norm_num)
  have hquot_le : |(-2 * ξ.re + 2 * Complex.normSq ξ * t) / Complex.normSq (1 - (t : ℂ) * ξ)| ≤
      16 * ‖ξ‖ := by
    rw [abs_div, abs_of_pos (by linarith : 0 < Complex.normSq (1 - (t : ℂ) * ξ))]
    have hnum : |-2 * ξ.re + 2 * Complex.normSq ξ * t| ≤ 4 * ‖ξ‖ := by
      have hre : |ξ.re| ≤ ‖ξ‖ := Complex.abs_re_le_norm ξ
      have hns : Complex.normSq ξ ≤ ‖ξ‖ := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg ξ]
      have hnst : Complex.normSq ξ * t ≤ ‖ξ‖ :=
        (mul_le_of_le_one_right (Complex.normSq_nonneg ξ) ht.2).trans hns
      have htri := abs_add_le (-2 * ξ.re) (2 * Complex.normSq ξ * t)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (Complex.normSq_nonneg ξ), abs_of_nonneg ht.1] at htri
      linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg ξ]
  exact ⟨hd', hnorm_B, hquot_le⟩

private theorem hasDerivAt_one_sub_ofReal_mul (ξ : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 - (x : ℂ) * ξ) (-ξ) t := by
  have hc : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  exact (HasDerivAt.const_sub (1 : ℂ) (hc.mul (hasDerivAt_const t ξ))).congr_deriv (by ring)

private theorem norm_dampedP_bracket_le {ξ s : ℂ} (hξ : ‖ξ‖ ≤ 1 / 2) :
    ‖(1 - ξ) ^ (-2 : ℤ) * normSqCpow (1 - ξ) s - 1‖ ≤
      (80 * (1 + ‖s‖) * Real.exp (2 * ‖s‖)) * ‖ξ‖ := by
  let g : ℝ → ℂ := fun t ↦ ((1 - (t : ℂ) * ξ) ^ 2)⁻¹ * normSqCpow (1 - (t : ℂ) * ξ) s
  let g' : ℝ → ℂ := fun t ↦
    (2 * ξ * ((1 - (t : ℂ) * ξ) ^ 3)⁻¹ +
      ((1 - (t : ℂ) * ξ) ^ 2)⁻¹ *
        (-s * (((-2 * ξ.re + 2 * Complex.normSq ξ * t) /
          Complex.normSq (1 - (t : ℂ) * ξ) : ℝ) : ℂ))) *
      normSqCpow (1 - (t : ℂ) * ξ) s
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Icc 0 1) t := by
    intro t ht
    obtain ⟨_, hne, _, _⟩ := one_sub_mul_bounds hξ ht
    obtain ⟨hdB, _, _⟩ := hasDerivAt_normSqCpow_line s hξ ht
    have hd_lin := hasDerivAt_one_sub_ofReal_mul ξ t
    have hd_sq : HasDerivAt (fun x : ℝ ↦ (1 - (x : ℂ) * ξ) ^ 2)
        (2 * (1 - (t : ℂ) * ξ) * (-ξ)) t :=
      (hd_lin.pow 2).congr_deriv (by simp)
    have hd_inv2 : HasDerivAt (fun x : ℝ ↦ ((1 - (x : ℂ) * ξ) ^ 2)⁻¹)
        (2 * ξ * ((1 - (t : ℂ) * ξ) ^ 3)⁻¹) t :=
      (hd_sq.inv (pow_ne_zero 2 hne)).congr_deriv (by field_simp [hne])
    refine HasDerivAt.hasDerivWithinAt ?_
    exact (hd_inv2.mul hdB).congr_deriv (by dsimp [g']; ring)
  have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖g' t‖ ≤ (80 * (1 + ‖s‖) * Real.exp (2 * ‖s‖)) * ‖ξ‖ := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    obtain ⟨h1_lo, _, _, _⟩ := one_sub_mul_bounds hξ ht'
    obtain ⟨_, hnormB, hquot⟩ := hasDerivAt_normSqCpow_line s hξ ht'
    have hinv2 : ‖((1 - (t : ℂ) * ξ) ^ 2)⁻¹‖ ≤ 4 := by
      rw [norm_inv, norm_pow, inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have hinv3 : ‖((1 - (t : ℂ) * ξ) ^ 3)⁻¹‖ ≤ 8 := by
      rw [norm_inv, norm_pow, inv_le_comm₀ (by positivity) (by norm_num)]
      have hsq : (1 / 4 : ℝ) ≤ ‖1 - (t : ℂ) * ξ‖ ^ 2 := by nlinarith
      nlinarith
    dsimp [g']
    rw [norm_mul]
    have hA : ‖2 * ξ * ((1 - (t : ℂ) * ξ) ^ 3)⁻¹ +
        ((1 - (t : ℂ) * ξ) ^ 2)⁻¹ *
          (-s * (((-2 * ξ.re + 2 * Complex.normSq ξ * t) /
            Complex.normSq (1 - (t : ℂ) * ξ) : ℝ) : ℂ))‖ ≤ 80 * (1 + ‖s‖) * ‖ξ‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_ofNat, norm_mul, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_eq_abs]
      have hterm1 : 2 * ‖ξ‖ * ‖((1 - (t : ℂ) * ξ) ^ 3)⁻¹‖ ≤ 16 * ‖ξ‖ := by
        nlinarith [norm_nonneg ξ]
      have h2a : ‖s‖ * |(-2 * ξ.re + 2 * Complex.normSq ξ * t) / Complex.normSq (1 - (t : ℂ) * ξ)| ≤
          ‖s‖ * (16 * ‖ξ‖) := mul_le_mul_of_nonneg_left hquot (norm_nonneg s)
      have h2b : ‖((1 - (t : ℂ) * ξ) ^ 2)⁻¹‖ *
          (‖s‖ * |(-2 * ξ.re + 2 * Complex.normSq ξ * t) / Complex.normSq (1 - (t : ℂ) * ξ)|) ≤
          4 * (‖s‖ * (16 * ‖ξ‖)) :=
        mul_le_mul hinv2 h2a (by positivity) (by norm_num)
      linarith [mul_nonneg (norm_nonneg s) (norm_nonneg ξ), norm_nonneg ξ]
    calc _ ≤ (80 * (1 + ‖s‖) * ‖ξ‖) * Real.exp (2 * ‖s‖) :=
          mul_le_mul hA hnormB (norm_nonneg _) (by positivity)
      _ = (80 * (1 + ‖s‖) * Real.exp (2 * ‖s‖)) * ‖ξ‖ := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hg hbd
  have hg1 : g 1 = (1 - ξ) ^ (-2 : ℤ) * normSqCpow (1 - ξ) s := by
    simp [g, _root_.zpow_neg, zpow_ofNat]
  have hg0 : g 0 = 1 := by
    simp [g, normSqCpow]
  rwa [hg1, hg0] at hmvt

private theorem norm_dampedZeta_bracket_le {ξ s : ℂ} (hξ : ‖ξ‖ ≤ 1 / 2) :
    ‖-(1 - ξ)⁻¹ * normSqCpow (1 - ξ) s + 1 + (1 + s) * ξ + s * conj ξ‖ ≤
      (200 * (1 + ‖s‖) ^ 2 * Real.exp (2 * ‖s‖)) * ‖ξ‖ ^ 2 := by
  have hB_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖normSqCpow (1 - (t : ℂ) * ξ) s - 1‖ ≤ (16 * ‖s‖ * Real.exp (2 * ‖s‖)) * ‖ξ‖ := by
    intro t ht
    let b : ℝ → ℂ := fun x ↦ normSqCpow (1 - (x : ℂ) * ξ) s
    let b' : ℝ → ℂ := fun x ↦ normSqCpow (1 - (x : ℂ) * ξ) s *
      (-s * (((-2 * ξ.re + 2 * Complex.normSq ξ * x) /
        Complex.normSq (1 - (x : ℂ) * ξ) : ℝ) : ℂ))
    have hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt b (b' x) (Set.Icc 0 1) x := fun x hx ↦
      (hasDerivAt_normSqCpow_line s hξ hx).1.hasDerivWithinAt
    have hbb : ∀ x ∈ Set.Ico (0 : ℝ) 1, ‖b' x‖ ≤ (16 * ‖s‖ * Real.exp (2 * ‖s‖)) * ‖ξ‖ := by
      intro x hx
      obtain ⟨_, hnB, hqB⟩ := hasDerivAt_normSqCpow_line s hξ (Set.Ico_subset_Icc_self hx)
      dsimp [b']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖s‖ * |(-2 * ξ.re + 2 * Complex.normSq ξ * x) / Complex.normSq (1 - (x : ℂ) * ξ)| ≤
          ‖s‖ * (16 * ‖ξ‖) := mul_le_mul_of_nonneg_left hqB (norm_nonneg s)
      calc _ ≤ Real.exp (2 * ‖s‖) * (‖s‖ * (16 * ‖ξ‖)) :=
            mul_le_mul hnB h1 (by positivity) (by positivity)
        _ = (16 * ‖s‖ * Real.exp (2 * ‖s‖)) * ‖ξ‖ := by ring
    have hm := norm_image_sub_le_of_norm_deriv_le_segment' hb hbb t ht
    have hb0 : b 0 = 1 := by simp [b, normSqCpow]
    rw [hb0, sub_zero] at hm
    exact hm.trans (mul_le_of_le_one_right (by positivity) ht.2)
  let c0 : ℂ := -((1 + s) * ξ + s * conj ξ)
  let f : ℝ → ℂ := fun t ↦ -(1 - (t : ℂ) * ξ)⁻¹ * normSqCpow (1 - (t : ℂ) * ξ) s - (t : ℂ) * c0
  let f' : ℝ → ℂ := fun t ↦
    (-ξ * ((1 - (t : ℂ) * ξ) ^ 2)⁻¹ +
      -(1 - (t : ℂ) * ξ)⁻¹ *
        (-s * (((-2 * ξ.re + 2 * Complex.normSq ξ * t) /
          Complex.normSq (1 - (t : ℂ) * ξ) : ℝ) : ℂ))) *
      normSqCpow (1 - (t : ℂ) * ξ) s - c0
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc 0 1) t := by
    intro t ht
    obtain ⟨_, hne, _, _⟩ := one_sub_mul_bounds hξ ht
    obtain ⟨hdB, _, _⟩ := hasDerivAt_normSqCpow_line s hξ ht
    have hd_lin := hasDerivAt_one_sub_ofReal_mul ξ t
    have hd_inv : HasDerivAt (fun x : ℝ ↦ -(1 - (x : ℂ) * ξ)⁻¹)
        (-ξ * ((1 - (t : ℂ) * ξ) ^ 2)⁻¹) t :=
      ((hd_lin.inv hne).neg).congr_deriv (by field_simp [hne])
    have hd_t : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * c0) c0 t := by
      have hc : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      exact (hc.mul (hasDerivAt_const t c0)).congr_deriv (by ring)
    refine HasDerivAt.hasDerivWithinAt ?_
    exact ((hd_inv.mul hdB).sub hd_t).congr_deriv (by dsimp [f']; ring)
  have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖f' t‖ ≤ (200 * (1 + ‖s‖) ^ 2 * Real.exp (2 * ‖s‖)) * ‖ξ‖ ^ 2 := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    obtain ⟨h1_lo, hne, hq_lo, hq_hi⟩ := one_sub_mul_bounds hξ ht'
    obtain ⟨_, hnormB, _⟩ := hasDerivAt_normSqCpow_line s hξ ht'
    set qt : ℝ := Complex.normSq (1 - (t : ℂ) * ξ)
    set dqt : ℝ := -2 * ξ.re + 2 * Complex.normSq ξ * t
    have hc0_eq : c0 = -ξ + s * ((-2 * ξ.re : ℝ) : ℂ) := by
      dsimp [c0]
      have hre_eq : ((-2 * ξ.re : ℝ) : ℂ) = -(ξ + conj ξ) := by
        have h := Complex.add_conj ξ
        push_cast at h ⊢
        linear_combination h
      rw [hre_eq]
      ring
    set At : ℂ := -ξ * ((1 - (t : ℂ) * ξ) ^ 2)⁻¹ +
      s * ((1 - (t : ℂ) * ξ)⁻¹ * ((dqt / qt : ℝ) : ℂ))
    have hf'_eq : f' t = (At - c0) * normSqCpow (1 - (t : ℂ) * ξ) s +
        c0 * (normSqCpow (1 - (t : ℂ) * ξ) s - 1) := by
      dsimp [f', At, dqt, qt]
      ring
    have hinv1 : ‖(1 - (t : ℂ) * ξ)⁻¹‖ ≤ 2 := by
      rw [norm_inv, inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    have hinv2 : ‖((1 - (t : ℂ) * ξ) ^ 2)⁻¹‖ ≤ 4 := by
      rw [norm_inv, norm_pow, inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have hsq_le : ‖ξ‖ ^ 2 ≤ ‖ξ‖ := by nlinarith [norm_nonneg ξ]
    have ht_sq : t ^ 2 ≤ 1 := by nlinarith [ht'.1, ht'.2]
    have hp1 : ‖((1 - (t : ℂ) * ξ) ^ 2)⁻¹ - 1‖ ≤ 12 * ‖ξ‖ := by
      have hid : ((1 - (t : ℂ) * ξ) ^ 2)⁻¹ - 1 =
          ((2 * (t : ℂ) * ξ - (t : ℂ) ^ 2 * ξ ^ 2)) * ((1 - (t : ℂ) * ξ) ^ 2)⁻¹ := by
        field_simp [hne]
        ring
      rw [hid, norm_mul]
      have hnum : ‖2 * (t : ℂ) * ξ - (t : ℂ) ^ 2 * ξ ^ 2‖ ≤ 3 * ‖ξ‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_ofNat, norm_mul, norm_pow, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg ht'.1]
        have h1 : 2 * t * ‖ξ‖ ≤ 2 * ‖ξ‖ := by nlinarith [norm_nonneg ξ, ht'.2]
        have h2 : t ^ 2 * ‖ξ‖ ^ 2 ≤ 1 * ‖ξ‖ :=
          mul_le_mul ht_sq hsq_le (sq_nonneg ‖ξ‖) zero_le_one
        linarith
      calc _ ≤ (3 * ‖ξ‖) * 4 := mul_le_mul hnum hinv2 (by positivity) (by positivity)
        _ = 12 * ‖ξ‖ := by ring
    have hp2 : ‖(1 - (t : ℂ) * ξ)⁻¹ * ((dqt / qt : ℝ) : ℂ) - ((-2 * ξ.re : ℝ) : ℂ)‖ ≤
        128 * ‖ξ‖ ^ 2 := by
      have hqt_ne : (qt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hid : (1 - (t : ℂ) * ξ)⁻¹ * ((dqt / qt : ℝ) : ℂ) - ((-2 * ξ.re : ℝ) : ℂ) =
          (((dqt - (-2 * ξ.re) : ℝ) : ℂ) +
            ((-2 * ξ.re : ℝ) : ℂ) * (((1 - qt : ℝ) : ℂ) + (t : ℂ) * ξ * (qt : ℂ))) *
          (1 - (t : ℂ) * ξ)⁻¹ * (qt : ℂ)⁻¹ := by
        push_cast
        field_simp [hne, hqt_ne]
        ring
      rw [hid, norm_mul, norm_mul]
      have hq_inv : ‖(qt : ℂ)⁻¹‖ ≤ 4 := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
          inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      have hdq_diff : |dqt - (-2 * ξ.re)| ≤ 2 * ‖ξ‖ ^ 2 := by
        have heq : dqt - (-2 * ξ.re) = 2 * ‖ξ‖ ^ 2 * t := by
          dsimp [dqt]
          rw [Complex.normSq_eq_norm_sq]
          ring
        rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (sq_nonneg ‖ξ‖), abs_of_nonneg ht'.1]
        nlinarith [ht'.2, sq_nonneg ‖ξ‖]
      have h1_qt : |1 - qt| ≤ 3 * ‖ξ‖ := by
        have heq : 1 - qt = 2 * ξ.re * t - ‖ξ‖ ^ 2 * t ^ 2 := by
          dsimp [qt]
          rw [← Complex.normSq_eq_norm_sq]
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im,
            Complex.one_im, Complex.mul_im]
          ring
        rw [heq]
        have htri := abs_sub (2 * ξ.re * t) (‖ξ‖ ^ 2 * t ^ 2)
        have hre : |ξ.re| ≤ ‖ξ‖ := Complex.abs_re_le_norm ξ
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg ht'.1,
          abs_mul, abs_of_nonneg (sq_nonneg ‖ξ‖), abs_pow, abs_of_nonneg ht'.1] at htri
        have h1 : 2 * |ξ.re| * t ≤ 2 * ‖ξ‖ := by
          calc 2 * |ξ.re| * t ≤ 2 * ‖ξ‖ * 1 :=
                mul_le_mul (by linarith) ht'.2 ht'.1 (by positivity)
            _ = 2 * ‖ξ‖ := mul_one _
        have h2 : ‖ξ‖ ^ 2 * t ^ 2 ≤ ‖ξ‖ * 1 :=
          mul_le_mul hsq_le ht_sq (sq_nonneg t) (norm_nonneg ξ)
        linarith
      have hmid : ‖((1 - qt : ℝ) : ℂ) + (t : ℂ) * ξ * (qt : ℂ)‖ ≤ 7 * ‖ξ‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg ht'.1, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < qt)]
        have h1 : t * ‖ξ‖ ≤ ‖ξ‖ := mul_le_of_le_one_left (norm_nonneg ξ) ht'.2
        have h2 : (t * ‖ξ‖) * qt ≤ ‖ξ‖ * 4 := mul_le_mul h1 hq_hi (by linarith) (norm_nonneg ξ)
        linarith
      have hnum : ‖(((dqt - (-2 * ξ.re) : ℝ) : ℂ) +
          ((-2 * ξ.re : ℝ) : ℂ) * (((1 - qt : ℝ) : ℂ) + (t : ℂ) * ξ * (qt : ℂ)))‖ ≤
          16 * ‖ξ‖ ^ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hre : 2 * |ξ.re| ≤ 2 * ‖ξ‖ := by linarith [Complex.abs_re_le_norm ξ]
        have hm := mul_le_mul hre hmid (norm_nonneg _) (by positivity)
        linarith
      calc _ ≤ (16 * ‖ξ‖ ^ 2) * 2 * 4 := by gcongr
        _ = 128 * ‖ξ‖ ^ 2 := by ring
    have hAt_diff : ‖At - c0‖ ≤ 140 * (1 + ‖s‖) * ‖ξ‖ ^ 2 := by
      have hsub : At - c0 = -ξ * (((1 - (t : ℂ) * ξ) ^ 2)⁻¹ - 1) +
          s * ((1 - (t : ℂ) * ξ)⁻¹ * ((dqt / qt : ℝ) : ℂ) - ((-2 * ξ.re : ℝ) : ℂ)) := by
        rw [hc0_eq]
        dsimp [At]
        ring
      rw [hsub]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_neg, norm_mul]
      have h1 : ‖ξ‖ * ‖((1 - (t : ℂ) * ξ) ^ 2)⁻¹ - 1‖ ≤ ‖ξ‖ * (12 * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left hp1 (norm_nonneg ξ)
      have h2 : ‖s‖ * ‖(1 - (t : ℂ) * ξ)⁻¹ * ((dqt / qt : ℝ) : ℂ) - ((-2 * ξ.re : ℝ) : ℂ)‖ ≤
          ‖s‖ * (128 * ‖ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hp2 (norm_nonneg s)
      nlinarith [sq_nonneg ‖ξ‖, norm_nonneg s, mul_nonneg (norm_nonneg s) (sq_nonneg ‖ξ‖)]
    have hc0_norm : ‖c0‖ ≤ 3 * (1 + ‖s‖) * ‖ξ‖ := by
      dsimp [c0]
      rw [norm_neg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      have h1s : ‖1 + s‖ ≤ 1 + ‖s‖ := by simpa using norm_add_le (1 : ℂ) s
      have hm1 : ‖1 + s‖ * ‖ξ‖ ≤ (1 + ‖s‖) * ‖ξ‖ :=
        mul_le_mul_of_nonneg_right h1s (norm_nonneg ξ)
      linarith [mul_nonneg (norm_nonneg s) (norm_nonneg ξ), norm_nonneg ξ]
    rw [hf'_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hB1 := hB_diff t ht'
    have hcoeff : 140 * (1 + ‖s‖) + 48 * (1 + ‖s‖) * ‖s‖ ≤ 200 * (1 + ‖s‖) ^ 2 := by
      nlinarith [norm_nonneg s]
    calc ‖At - c0‖ * ‖normSqCpow (1 - (t : ℂ) * ξ) s‖ +
          ‖c0‖ * ‖normSqCpow (1 - (t : ℂ) * ξ) s - 1‖
        ≤ (140 * (1 + ‖s‖) * ‖ξ‖ ^ 2) * Real.exp (2 * ‖s‖) +
            (3 * (1 + ‖s‖) * ‖ξ‖) * ((16 * ‖s‖ * Real.exp (2 * ‖s‖)) * ‖ξ‖) :=
          add_le_add (mul_le_mul hAt_diff hnormB (norm_nonneg _) (by positivity))
            (mul_le_mul hc0_norm hB1 (norm_nonneg _) (by positivity))
      _ = (140 * (1 + ‖s‖) + 48 * (1 + ‖s‖) * ‖s‖) * (Real.exp (2 * ‖s‖) * ‖ξ‖ ^ 2) := by ring
      _ ≤ (200 * (1 + ‖s‖) ^ 2) * (Real.exp (2 * ‖s‖) * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (200 * (1 + ‖s‖) ^ 2 * Real.exp (2 * ‖s‖)) * ‖ξ‖ ^ 2 := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hf hbd
  have hf1 : f 1 - f 0 = -(1 - ξ)⁻¹ * normSqCpow (1 - ξ) s + 1 + (1 + s) * ξ + s * conj ξ := by
    dsimp [f, c0]
    rw [one_mul, zero_mul, sub_zero, inv_one, normSqCpow_one_left]
    ring
  rwa [hf1] at hmvt

/-- Cubic-decay tail bound `‖dampedPTerm u τ y s‖ ≤ C(s) * ‖u‖ * ‖latPoint τ y‖ ^ (-3 - 2 s.re)`. -/
theorem norm_dampedPTerm_tail {u : ℂ} {τ : ℍ} {y : Fin 2 → ℤ} {s : ℂ}
    (hs : s ∈ dampedDom) (hy : 2 * ‖u‖ ≤ ‖latPoint τ y‖) (hy0 : y ≠ 0) :
    ‖dampedPTerm u τ y s‖ ≤
      (80 * (1 + ‖s‖) * Real.exp (2 * ‖s‖)) * ‖u‖ * ‖latPoint τ y‖ ^ (-3 - 2 * s.re) := by
  have _ := hs
  set ω := latPoint τ y
  have hω_pos : 0 < ‖ω‖ :=
    norm_pos_iff.mpr fun h0 ↦ hy0 (by
      have hm := EisensteinSeries.r_mul_max_le τ hy0
      change EisensteinSeries.r τ * ‖y‖ ≤ ‖ω‖ at hm
      rw [h0, norm_zero] at hm
      linarith [mul_pos (EisensteinSeries.r_pos τ) (norm_pos_iff.mpr hy0)])
  have hω_ne : ω ≠ 0 := norm_pos_iff.mp hω_pos
  set ξ : ℂ := u / ω
  have hξ : ‖ξ‖ ≤ 1 / 2 := by
    rw [norm_div, div_le_iff₀ hω_pos]
    linarith
  have hu_sub : u - ω = -ω * (1 - ξ) := by
    dsimp [ξ]
    field_simp [hω_ne]
    ring
  have hterm : dampedPTerm u τ y s =
      ω ^ (-2 : ℤ) * normSqCpow ω s * ((1 - ξ) ^ (-2 : ℤ) * normSqCpow (1 - ξ) s - 1) := by
    dsimp [dampedPTerm]
    change (u - ω) ^ (-2 : ℤ) * normSqCpow (u - ω) s - ω ^ (-2 : ℤ) * normSqCpow ω s = _
    rw [hu_sub, mul_zpow, normSqCpow_mul, normSqCpow_neg]
    have hneg_sq : (-ω) ^ (-2 : ℤ) = ω ^ (-2 : ℤ) := by
      rw [_root_.zpow_neg, zpow_ofNat, neg_sq, ← zpow_ofNat, ← _root_.zpow_neg]
    rw [hneg_sq]
    ring
  rw [hterm, norm_mul, norm_mul, norm_zpow, norm_normSqCpow hω_ne]
  have hbr := norm_dampedP_bracket_le (s := s) hξ
  have hpow : ‖ω‖ ^ (-2 : ℤ) * ‖ω‖ ^ (-2 * s.re) * (‖u‖ / ‖ω‖) =
      ‖u‖ * ‖ω‖ ^ (-3 - 2 * s.re) := by
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_ofNat, ← Real.rpow_add hω_pos,
      div_eq_mul_inv, ← Real.rpow_neg_one ‖ω‖, mul_left_comm _ ‖u‖, ← Real.rpow_add hω_pos]
    ring_nf
  calc ‖ω‖ ^ (-2 : ℤ) * ‖ω‖ ^ (-2 * s.re) * ‖(1 - ξ) ^ (-2 : ℤ) * normSqCpow (1 - ξ) s - 1‖
      ≤ ‖ω‖ ^ (-2 : ℤ) * ‖ω‖ ^ (-2 * s.re) *
          ((80 * (1 + ‖s‖) * Real.exp (2 * ‖s‖)) * (‖u‖ / ‖ω‖)) := by
        rw [← norm_div]
        exact mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = (80 * (1 + ‖s‖) * Real.exp (2 * ‖s‖)) *
          (‖ω‖ ^ (-2 : ℤ) * ‖ω‖ ^ (-2 * s.re) * (‖u‖ / ‖ω‖)) := by ring
    _ = (80 * (1 + ‖s‖) * Real.exp (2 * ‖s‖)) * ‖u‖ * ‖ω‖ ^ (-3 - 2 * s.re) := by
        rw [hpow]
        ring

/-- Cubic-decay tail bound
`‖dampedZetaTerm u τ y s‖ ≤ C(s) * ‖u‖² * ‖latPoint τ y‖ ^ (-3 - 2 s.re)`. -/
theorem norm_dampedZetaTerm_tail {u : ℂ} {τ : ℍ} {y : Fin 2 → ℤ} {s : ℂ}
    (hs : s ∈ dampedDom) (hy : 2 * ‖u‖ ≤ ‖latPoint τ y‖) (hy0 : y ≠ 0) :
    ‖dampedZetaTerm u τ y s‖ ≤
      (200 * (1 + ‖s‖) ^ 2 * Real.exp (2 * ‖s‖)) * ‖u‖ ^ 2 *
        ‖latPoint τ y‖ ^ (-3 - 2 * s.re) := by
  have _ := hs
  set ω := latPoint τ y
  have hω_pos : 0 < ‖ω‖ :=
    norm_pos_iff.mpr fun h0 ↦ hy0 (by
      have hm := EisensteinSeries.r_mul_max_le τ hy0
      change EisensteinSeries.r τ * ‖y‖ ≤ ‖ω‖ at hm
      rw [h0, norm_zero] at hm
      linarith [mul_pos (EisensteinSeries.r_pos τ) (norm_pos_iff.mpr hy0)])
  have hω_ne : ω ≠ 0 := norm_pos_iff.mp hω_pos
  set ξ : ℂ := u / ω
  have hξ : ‖ξ‖ ≤ 1 / 2 := by
    rw [norm_div, div_le_iff₀ hω_pos]
    linarith
  have hu_sub : u - ω = -ω * (1 - ξ) := by
    dsimp [ξ]
    field_simp [hω_ne]
    ring
  have hterm : dampedZetaTerm u τ y s =
      ω⁻¹ * normSqCpow ω s *
        (-(1 - ξ)⁻¹ * normSqCpow (1 - ξ) s + 1 + (1 + s) * ξ + s * conj ξ) := by
    have hξ_mul : u = ξ * ω := (div_mul_cancel₀ u hω_ne).symm
    have hconj_ne : conj ω ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hω_ne
    dsimp only [dampedZetaTerm]
    change (u - ω)⁻¹ * normSqCpow (u - ω) s + ω⁻¹ * normSqCpow ω s +
      ((1 + s) * u * ω ^ (-2 : ℤ) + s * conj u * ω⁻¹ * (conj ω)⁻¹) * normSqCpow ω s = _
    rw [hu_sub, mul_inv, inv_neg, normSqCpow_mul, normSqCpow_neg, _root_.zpow_neg, zpow_ofNat,
      hξ_mul, map_mul]
    field_simp [hω_ne, hconj_ne]
    ring
  rw [hterm, norm_mul, norm_mul, norm_inv, norm_normSqCpow hω_ne]
  have hbr := norm_dampedZeta_bracket_le (s := s) hξ
  have hpow : ‖ω‖⁻¹ * ‖ω‖ ^ (-2 * s.re) * (‖u‖ / ‖ω‖) ^ 2 =
      ‖u‖ ^ 2 * ‖ω‖ ^ (-3 - 2 * s.re) := by
    rw [← Real.rpow_neg_one ‖ω‖, ← Real.rpow_add hω_pos, div_pow, div_eq_mul_inv,
      ← Real.rpow_natCast ‖ω‖ 2, ← Real.rpow_neg hω_pos.le, Nat.cast_ofNat,
      mul_left_comm _ (‖u‖ ^ 2), ← Real.rpow_add hω_pos]
    ring_nf
  calc ‖ω‖⁻¹ * ‖ω‖ ^ (-2 * s.re) *
        ‖-(1 - ξ)⁻¹ * normSqCpow (1 - ξ) s + 1 + (1 + s) * ξ + s * conj ξ‖
      ≤ ‖ω‖⁻¹ * ‖ω‖ ^ (-2 * s.re) *
          ((200 * (1 + ‖s‖) ^ 2 * Real.exp (2 * ‖s‖)) * (‖u‖ / ‖ω‖) ^ 2) := by
        rw [← norm_div]
        exact mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = (200 * (1 + ‖s‖) ^ 2 * Real.exp (2 * ‖s‖)) *
          (‖ω‖⁻¹ * ‖ω‖ ^ (-2 * s.re) * (‖u‖ / ‖ω‖) ^ 2) := by ring
    _ = (200 * (1 + ‖s‖) ^ 2 * Real.exp (2 * ‖s‖)) * ‖u‖ ^ 2 * ‖ω‖ ^ (-3 - 2 * s.re) := by
        rw [hpow]
        ring

/-- Finite $\ell^\infty$-box $\{y \in \mathbb{Z}^2 : \|y\|_\infty \le B\}$. -/
@[expose] def boxFinset (B : ℕ) : Finset (Fin 2 → ℤ) :=
  (Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B).map
    ⟨(finTwoArrowEquiv ℤ).symm, (finTwoArrowEquiv ℤ).symm.injective⟩

/-- Membership characterization `y ∈ boxFinset B ↔ ‖y‖ ≤ B`. -/
@[simp]
theorem mem_boxFinset_iff {B : ℕ} {y : Fin 2 → ℤ} :
    y ∈ boxFinset B ↔ ‖y‖ ≤ B := by
  simp only [boxFinset, Finset.mem_map, Finset.mem_product, Finset.mem_Icc,
    Function.Embedding.coeFn_mk, EisensteinSeries.norm_eq_max_natAbs, Nat.cast_max, max_le_iff]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl⟩
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by exact_mod_cast (by omega : a.natAbs ≤ B),
      by exact_mod_cast (by omega : b.natAbs ≤ B)⟩
  · rintro ⟨h0, h1⟩
    have h0' : (y 0).natAbs ≤ B := by exact_mod_cast h0
    have h1' : (y 1).natAbs ≤ B := by exact_mod_cast h1
    refine ⟨(y 0, y 1), ⟨by omega, by omega⟩, ?_⟩
    ext i
    fin_cases i
    · rfl
    · rfl

/-- Exact cardinality `(boxFinset B).card = (2 * B + 1) ^ 2`. -/
theorem card_boxFinset (B : ℕ) :
    (boxFinset B).card = (2 * B + 1) ^ 2 := by
  rw [boxFinset, Finset.card_map, Finset.card_product, Int.card_Icc, sq]
  have hcard : (B + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
  rw [hcard]

private theorem differentiableOn_tsum_lattice_of_tail {F : (Fin 2 → ℤ) → ℂ → ℂ}
    (hF : ∀ y, Differentiable ℂ (F y)) (B : ℕ)
    (htail : ∀ s₀ ∈ dampedDom, ∃ r > 0, Metric.closedBall s₀ r ⊆ dampedDom ∧
      ∃ C ≥ 0, ∀ (y : Fin 2 → ℤ), y ∉ boxFinset B → ∀ s ∈ Metric.ball s₀ r,
        ‖F y s‖ ≤ C * ‖y‖ ^ (-(13 / 5) : ℝ)) :
    DifferentiableOn ℂ (fun s ↦ ∑' y : Fin 2 → ℤ, F y s) dampedDom := by
  intro s₀ hs₀
  obtain ⟨r, hr, _, C, _, hbd_tail⟩ := htail s₀ hs₀
  have hex_head : ∀ y : Fin 2 → ℤ, ∃ My : ℝ, ∀ s ∈ Metric.closedBall s₀ r, ‖F y s‖ ≤ My :=
    fun y ↦ (isCompact_closedBall s₀ r).exists_bound_of_continuousOn
      (hF y).continuous.continuousOn
  choose Mhead hMhead using hex_head
  let u : (Fin 2 → ℤ) → ℝ := fun y ↦
    (if y ∈ boxFinset B then max (Mhead y) 0 else 0) + C * ‖y‖ ^ (-(13 / 5) : ℝ)
  have hu : Summable u :=
    (summable_of_ne_finset_zero (s := boxFinset B) fun y hy ↦ ite_eq_right hy).add
      ((EisensteinSeries.summable_one_div_norm_rpow (by linarith : (2 : ℝ) < 13 / 5)).mul_left C)
  have hd : DifferentiableOn ℂ (fun s ↦ ∑' y : Fin 2 → ℤ, F y s) (Metric.ball s₀ r) :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun y ↦ (hF y).differentiableOn) Metric.isOpen_ball fun y s hs ↦ by
        dsimp [u]
        by_cases hy : y ∈ boxFinset B
        · rw [ite_eq_left hy]
          have h1 : ‖F y s‖ ≤ max (Mhead y) 0 :=
            (hMhead y s (Metric.ball_subset_closedBall hs)).trans (le_max_left _ _)
          have h2 : 0 ≤ C * ‖y‖ ^ (-(13 / 5) : ℝ) := by positivity
          linarith
        · rw [ite_eq_right hy, zero_add]
          exact hbd_tail y hy s hs
  exact (hd.differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt

/-- Uniform closed-ball inclusion inside `dampedDom` around any point
$s_0 \in \mathrm{dampedDom}$. -/
theorem ball_in_dampedDom {s₀ : ℂ} (hs₀ : s₀ ∈ dampedDom) :
    let r := (s₀.re + 1 / 5) / 4
    0 < r ∧ Metric.closedBall s₀ (2 * r) ⊆ dampedDom ∧
      ∀ s ∈ Metric.closedBall s₀ (2 * r), -1 / 5 < s.re ∧ 13 / 5 ≤ 3 + 2 * s.re ∧
        ‖s‖ ≤ ‖s₀‖ + 2 * r := by
  intro r
  have hs₀' : -1 / 5 < s₀.re := hs₀
  have hr : 0 < r := by
    dsimp [r]
    linarith
  have hall : ∀ s ∈ Metric.closedBall s₀ (2 * r),
      -1 / 5 < s.re ∧ 13 / 5 ≤ 3 + 2 * s.re ∧ ‖s‖ ≤ ‖s₀‖ + 2 * r := by
    intro s hs
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    have hre_diff : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm (s - s₀)
    have hre_lo : s₀.re - 2 * r ≤ s.re := by linarith [(abs_le.mp (hre_diff.trans hs)).1]
    have h1 : -1 / 5 < s.re := by
      dsimp [r] at hre_lo
      linarith
    have h2 : 13 / 5 ≤ 3 + 2 * s.re := by linarith
    have h3 : ‖s‖ ≤ ‖s₀‖ + 2 * r := by
      have htri := norm_add_le s₀ (s - s₀)
      rw [add_sub_cancel] at htri
      linarith
    exact ⟨h1, h2, h3⟩
  exact ⟨hr, fun s hs ↦ (hall s hs).1, hall⟩

private theorem differentiableOn_dampedP (u : ℂ) (τ : ℍ) :
    DifferentiableOn ℂ (dampedP u τ) dampedDom := by
  set r₀ := min (EisensteinSeries.r τ) 1
  have hr₀ : 0 < r₀ := lt_min (EisensteinSeries.r_pos τ) one_pos
  let B : ℕ := Nat.ceil (2 * ‖u‖ / r₀) + 1
  refine differentiableOn_tsum_lattice_of_tail (fun y ↦ ?_) B fun s₀ hs₀ ↦ ?_
  · exact ((differentiable_normSqCpow _).const_mul _).sub
      ((differentiable_normSqCpow _).const_mul _)
  · obtain ⟨hr, hsub, hall⟩ := ball_in_dampedDom hs₀
    set R := ‖s₀‖ + 2 * ((s₀.re + 1 / 5) / 4)
    set C₀ := (80 * (1 + R) * Real.exp (2 * R)) * ‖u‖ * r₀ ^ (-3 - 2 * (R + 1))
    refine ⟨(s₀.re + 1 / 5) / 4, hr,
      Metric.closedBall_subset_closedBall (by linarith) |>.trans hsub, max C₀ 0,
      le_max_right _ _, fun y hy s hs ↦ ?_⟩
    have hs_cb : s ∈ Metric.closedBall s₀ (2 * ((s₀.re + 1 / 5) / 4)) :=
      Metric.ball_subset_closedBall hs |>
        (Metric.closedBall_subset_closedBall (by linarith) ·)
    obtain ⟨hs_dom, hexp, hs_norm⟩ := hall s hs_cb
    rw [mem_boxFinset_iff, not_le] at hy
    have hy1 : (1 : ℝ) ≤ ‖y‖ := by
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
      linarith
    have hy0 : y ≠ 0 := norm_pos_iff.mp (by linarith)
    have hr_le : r₀ ≤ EisensteinSeries.r τ := min_le_left _ _
    have hω_lo : r₀ * ‖y‖ ≤ ‖latPoint τ y‖ :=
      (mul_le_mul_of_nonneg_right hr_le (norm_nonneg y)).trans
        (EisensteinSeries.r_mul_max_le τ hy0)
    have h2u : 2 * ‖u‖ ≤ ‖latPoint τ y‖ := by
      have hceil : 2 * ‖u‖ / r₀ < (B : ℝ) := by
        dsimp [B]
        push_cast
        linarith [Nat.le_ceil (2 * ‖u‖ / r₀)]
      have hmul : 2 * ‖u‖ < r₀ * (B : ℝ) := (div_lt_iff₀' hr₀).mp hceil
      nlinarith
    have htail := norm_dampedPTerm_tail hs_dom h2u hy0
    have hexp_neg : -3 - 2 * s.re ≤ -(13 / 5) := by linarith
    have hr₀_1 : r₀ ≤ 1 := min_le_right _ _
    have hpow_le : ‖latPoint τ y‖ ^ (-3 - 2 * s.re) ≤
        r₀ ^ (-3 - 2 * (R + 1)) * ‖y‖ ^ (-(13 / 5) : ℝ) := by
      have h1 : ‖latPoint τ y‖ ^ (-3 - 2 * s.re) ≤ (r₀ * ‖y‖) ^ (-3 - 2 * s.re) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hω_lo (by linarith)
      rw [Real.mul_rpow hr₀.le (norm_nonneg y)] at h1
      have hs_re_le : s.re ≤ R + 1 := by
        linarith [le_abs_self s.re, Complex.abs_re_le_norm s, hs_norm]
      have hr₀_pow : r₀ ^ (-3 - 2 * s.re) ≤ r₀ ^ (-3 - 2 * (R + 1)) :=
        Real.rpow_le_rpow_of_exponent_ge hr₀ hr₀_1 (by linarith)
      have hy_pow : ‖y‖ ^ (-3 - 2 * s.re) ≤ ‖y‖ ^ (-(13 / 5) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hy1 hexp_neg
      exact h1.trans (mul_le_mul hr₀_pow hy_pow (by positivity) (by positivity))
    have hC_s : 80 * (1 + ‖s‖) * Real.exp (2 * ‖s‖) ≤ 80 * (1 + R) * Real.exp (2 * R) := by
      gcongr
    calc ‖dampedPTerm u τ y s‖
        ≤ (80 * (1 + R) * Real.exp (2 * R)) * ‖u‖ *
            (r₀ ^ (-3 - 2 * (R + 1)) * ‖y‖ ^ (-(13 / 5) : ℝ)) :=
          htail.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC_s (norm_nonneg u)) hpow_le
            (by positivity) (by positivity))
      _ = C₀ * ‖y‖ ^ (-(13 / 5) : ℝ) := by
          dsimp [C₀, R]
          ring
      _ ≤ max C₀ 0 * ‖y‖ ^ (-(13 / 5) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

private theorem differentiableOn_dampedZeta (u : ℂ) (τ : ℍ) :
    DifferentiableOn ℂ (dampedZeta u τ) dampedDom := by
  set r₀ := min (EisensteinSeries.r τ) 1
  have hr₀ : 0 < r₀ := lt_min (EisensteinSeries.r_pos τ) one_pos
  let B : ℕ := Nat.ceil (2 * ‖u‖ / r₀) + 1
  refine differentiableOn_tsum_lattice_of_tail (fun y ↦ ?_) B fun s₀ hs₀ ↦ ?_
  · refine (((differentiable_normSqCpow _).const_mul _).add
      ((differentiable_normSqCpow _).const_mul _)).add ?_
    have hlin : Differentiable ℂ (fun s : ℂ ↦
        (1 + s) * u * (latPoint τ y) ^ (-2 : ℤ) +
          s * conj u * (latPoint τ y)⁻¹ * (conj (latPoint τ y))⁻¹) := by
      have h1 : Differentiable ℂ (fun s : ℂ ↦ (1 + s) * (u * (latPoint τ y) ^ (-2 : ℤ))) :=
        ((differentiable_const (1 : ℂ)).add differentiable_id).mul_const _
      have h2 : Differentiable ℂ (fun s : ℂ ↦
          s * (conj u * (latPoint τ y)⁻¹ * (conj (latPoint τ y))⁻¹)) :=
        differentiable_id.mul_const _
      convert h1.add h2 using 1
      ext s
      simp only [Pi.add_apply]
      ring
    exact hlin.mul (differentiable_normSqCpow _)
  · obtain ⟨hr, hsub, hall⟩ := ball_in_dampedDom hs₀
    set R := ‖s₀‖ + 2 * ((s₀.re + 1 / 5) / 4)
    set C₀ := (200 * (1 + R) ^ 2 * Real.exp (2 * R)) * ‖u‖ ^ 2 *
      r₀ ^ (-3 - 2 * (R + 1))
    refine ⟨(s₀.re + 1 / 5) / 4, hr,
      Metric.closedBall_subset_closedBall (by linarith) |>.trans hsub, max C₀ 0,
      le_max_right _ _, fun y hy s hs ↦ ?_⟩
    have hs_cb : s ∈ Metric.closedBall s₀ (2 * ((s₀.re + 1 / 5) / 4)) :=
      Metric.ball_subset_closedBall hs |>
        (Metric.closedBall_subset_closedBall (by linarith) ·)
    obtain ⟨hs_dom, hexp, hs_norm⟩ := hall s hs_cb
    rw [mem_boxFinset_iff, not_le] at hy
    have hy1 : (1 : ℝ) ≤ ‖y‖ := by
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
      linarith
    have hy0 : y ≠ 0 := norm_pos_iff.mp (by linarith)
    have hr_le : r₀ ≤ EisensteinSeries.r τ := min_le_left _ _
    have hω_lo : r₀ * ‖y‖ ≤ ‖latPoint τ y‖ :=
      (mul_le_mul_of_nonneg_right hr_le (norm_nonneg y)).trans
        (EisensteinSeries.r_mul_max_le τ hy0)
    have h2u : 2 * ‖u‖ ≤ ‖latPoint τ y‖ := by
      have hceil : 2 * ‖u‖ / r₀ < (B : ℝ) := by
        dsimp [B]
        push_cast
        linarith [Nat.le_ceil (2 * ‖u‖ / r₀)]
      have hmul : 2 * ‖u‖ < r₀ * (B : ℝ) := (div_lt_iff₀' hr₀).mp hceil
      nlinarith
    have htail := norm_dampedZetaTerm_tail hs_dom h2u hy0
    have hexp_neg : -3 - 2 * s.re ≤ -(13 / 5) := by linarith
    have hr₀_1 : r₀ ≤ 1 := min_le_right _ _
    have hpow_le : ‖latPoint τ y‖ ^ (-3 - 2 * s.re) ≤
        r₀ ^ (-3 - 2 * (R + 1)) * ‖y‖ ^ (-(13 / 5) : ℝ) := by
      have h1 : ‖latPoint τ y‖ ^ (-3 - 2 * s.re) ≤ (r₀ * ‖y‖) ^ (-3 - 2 * s.re) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hω_lo (by linarith)
      rw [Real.mul_rpow hr₀.le (norm_nonneg y)] at h1
      have hs_re_le : s.re ≤ R + 1 := by
        linarith [le_abs_self s.re, Complex.abs_re_le_norm s, hs_norm]
      have hr₀_pow : r₀ ^ (-3 - 2 * s.re) ≤ r₀ ^ (-3 - 2 * (R + 1)) :=
        Real.rpow_le_rpow_of_exponent_ge hr₀ hr₀_1 (by linarith)
      have hy_pow : ‖y‖ ^ (-3 - 2 * s.re) ≤ ‖y‖ ^ (-(13 / 5) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hy1 hexp_neg
      exact h1.trans (mul_le_mul hr₀_pow hy_pow (by positivity) (by positivity))
    have hC_s : 200 * (1 + ‖s‖) ^ 2 * Real.exp (2 * ‖s‖) ≤
        200 * (1 + R) ^ 2 * Real.exp (2 * R) := by
      gcongr
    calc ‖dampedZetaTerm u τ y s‖
        ≤ (200 * (1 + R) ^ 2 * Real.exp (2 * R)) * ‖u‖ ^ 2 *
            (r₀ ^ (-3 - 2 * (R + 1)) * ‖y‖ ^ (-(13 / 5) : ℝ)) :=
          htail.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC_s (sq_nonneg ‖u‖)) hpow_le
            (by positivity) (by positivity))
      _ = C₀ * ‖y‖ ^ (-(13 / 5) : ℝ) := by
          dsimp [C₀, R]
          ring
      _ ≤ max C₀ 0 * ‖y‖ ^ (-(13 / 5) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Pointwise holomorphy in $s \in \mathrm{dampedDom}$ of `dampedEisenstein W j τ` for all
$j \ge 1$. -/
theorem differentiableOn_dampedEisenstein {M : ℕ} [NeZero M]
    (W : (Fin 2 → ZMod M) → ℂ) (j : ℕ) (hj : 1 ≤ j) (τ : ℍ) :
    DifferentiableOn ℂ (dampedEisenstein W j τ) dampedDom := by
  have him : Differentiable ℂ (fun s : ℂ ↦ (τ.im : ℂ) ^ s) :=
    Differentiable.const_cpow differentiable_id (Or.inl (Complex.ofReal_ne_zero.mpr τ.im_ne_zero))
  match j, hj with
  | 1, _ =>
    refine (((him.mul_const _).mul (differentiable_normSqCpow _)).differentiableOn).mul ?_
    refine DifferentiableOn.fun_sum fun a _ ↦ DifferentiableOn.const_mul ?_ _
    exact ((differentiableOn_dampedZeta _ τ).sub
      ((differentiableOn_dampedZeta _ τ).const_mul _)).sub
      ((differentiableOn_dampedZeta _ τ).const_mul _)
  | 2, _ =>
    refine (((him.mul_const _).mul (differentiable_normSqCpow _)).differentiableOn).mul ?_
    exact DifferentiableOn.fun_sum fun a _ ↦
      (differentiableOn_dampedP _ τ).const_mul _
  | m + 3, _ =>
    refine him.differentiableOn.mul ?_
    set r₀ := min (EisensteinSeries.r τ) 1
    have hr₀ : 0 < r₀ := lt_min (EisensteinSeries.r_pos τ) one_pos
    refine differentiableOn_tsum_lattice_of_tail
      (fun v ↦ (differentiable_normSqCpow _).const_mul _) 1 fun s₀ hs₀ ↦ ?_
    obtain ⟨hr, hsub, hall⟩ := ball_in_dampedDom hs₀
    set R := ‖s₀‖ + 2 * ((s₀.re + 1 / 5) / 4)
    set Wsum : ℝ := ∑ b : Fin 2 → ZMod M, ‖W b‖
    set C₀ : ℝ := Wsum * r₀ ^ (-((m + 3 : ℕ) : ℝ) - 2 * (R + 1))
    refine ⟨(s₀.re + 1 / 5) / 4, hr,
      Metric.closedBall_subset_closedBall (by linarith) |>.trans hsub, max C₀ 0,
      le_max_right _ _, fun v hv s hs ↦ ?_⟩
    have hs_cb : s ∈ Metric.closedBall s₀ (2 * ((s₀.re + 1 / 5) / 4)) :=
      Metric.ball_subset_closedBall hs |>
        (Metric.closedBall_subset_closedBall (by linarith) ·)
    obtain ⟨hs_dom, hexp, hs_norm⟩ := hall s hs_cb
    rw [mem_boxFinset_iff, Nat.cast_one, not_le] at hv
    have hv0 : v ≠ 0 := norm_pos_iff.mp (by linarith)
    have hω_lo : r₀ * ‖v‖ ≤ ‖latPoint τ v‖ :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg v)).trans
        (EisensteinSeries.r_mul_max_le τ hv0)
    have hω_ne : latPoint τ v ≠ 0 := norm_pos_iff.mp (by nlinarith)
    rw [norm_mul, norm_mul, norm_zpow, norm_normSqCpow hω_ne, ← Real.rpow_intCast, Int.cast_neg,
      Int.cast_natCast, mul_assoc, ← Real.rpow_add (norm_pos_iff.mpr hω_ne)]
    have hexp_le : -((m + 3 : ℕ) : ℝ) + -2 * s.re ≤ -(13 / 5) := by
      have hm3 : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 m
      linarith
    have hW_le : ‖W ((↑) ∘ v)‖ ≤ Wsum :=
      Finset.single_le_sum (f := fun b ↦ ‖W b‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)
    have hpow_le : ‖latPoint τ v‖ ^ (-((m + 3 : ℕ) : ℝ) + -2 * s.re) ≤
        r₀ ^ (-((m + 3 : ℕ) : ℝ) - 2 * (R + 1)) * ‖v‖ ^ (-(13 / 5) : ℝ) := by
      have h1 : ‖latPoint τ v‖ ^ (-((m + 3 : ℕ) : ℝ) + -2 * s.re) ≤
          (r₀ * ‖v‖) ^ (-((m + 3 : ℕ) : ℝ) + -2 * s.re) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hω_lo (by linarith)
      rw [Real.mul_rpow hr₀.le (norm_nonneg v)] at h1
      have hs_re_le : s.re ≤ R + 1 := by
        linarith [le_abs_self s.re, Complex.abs_re_le_norm s, hs_norm]
      exact h1.trans (mul_le_mul
        (Real.rpow_le_rpow_of_exponent_ge hr₀ (min_le_right _ _) (by linarith))
        (Real.rpow_le_rpow_of_exponent_le hv.le hexp_le) (by positivity) (by positivity))
    calc ‖W ((↑) ∘ v)‖ * ‖latPoint τ v‖ ^ (-((m + 3 : ℕ) : ℝ) + -2 * s.re)
        ≤ Wsum * (r₀ ^ (-((m + 3 : ℕ) : ℝ) - 2 * (R + 1)) * ‖v‖ ^ (-(13 / 5) : ℝ)) :=
          mul_le_mul hW_le hpow_le (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      _ = C₀ * ‖v‖ ^ (-(13 / 5) : ℝ) := by
          dsimp [C₀]
          ring
      _ ≤ max C₀ 0 * ‖v‖ ^ (-(13 / 5) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Specialization of `dampedEisenstein W j τ s` at $s = 0$ to the holomorphic weighted Eisenstein
series of weight $j \ge 1$. -/
theorem dampedEisenstein_zero {M : ℕ} [NeZero M]
    (W : (Fin 2 → ZMod M) → ℂ) (j : ℕ) (hj : 1 ≤ j) (τ : ℍ) :
    dampedEisenstein W j τ 0 =
      match j, hj with
      | 1, _ => TauCeti.EisensteinSeries.weightedE1 W τ
      | 2, _ => TauCeti.EisensteinSeries.weightedG2 W τ
      | m + 3, _ => TauCeti.EisensteinSeries.weightedEisensteinSeries W (m + 3 : ℕ) τ := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  match j, hj with
  | 1, _ =>
    have hZ0 : ∀ u : ℂ, dampedZeta u τ 0 = τ.periodPair.weierstrassZeta u := fun u ↦ by
      rw [dampedZeta, ← (UpperHalfPlane.hasSum_weierstrassZeta_periodPair τ u).tsum_eq]
      refine tsum_congr fun y ↦ ?_
      have h1 := zpow_mul_normSqCpow_zero one_ne_zero (u - latPoint τ y)
      have h2 := zpow_mul_normSqCpow_zero one_ne_zero (latPoint τ y)
      have h3 := zpow_mul_normSqCpow_zero two_ne_zero (latPoint τ y)
      rw [_root_.zpow_neg, zpow_one] at h1 h2
      rw [_root_.zpow_neg, zpow_ofNat] at h3
      simp only [dampedZetaTerm, zero_mul, add_zero, one_mul, h1, h2]
      rw [mul_assoc u, show ((latPoint τ y) ^ (-2 : ℤ)) = ((latPoint τ y) ^ 2)⁻¹ by
        rw [_root_.zpow_neg, zpow_ofNat], h3]
      simp [latPoint, div_eq_mul_inv]
    have hη₁ := τ.periodPair.quasiPeriod_eq_two_mul_weierstrassZeta
      ⟨_, τ.periodPair.ω₁_mem_lattice⟩
    have hη₂ := τ.periodPair.quasiPeriod_eq_two_mul_weierstrassZeta
      ⟨_, τ.periodPair.ω₂_mem_lattice⟩
    dsimp only
    rw [dampedEisenstein, Complex.cpow_zero, one_mul, normSqCpow_zero_right hM0, mul_one,
      TauCeti.EisensteinSeries.weightedE1_def]
    simp_rw [hZ0, hη₁, hη₂, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    field_simp [hM0]
    ring
  | 2, _ =>
    have hP0 : ∀ u : ℂ, dampedP u τ 0 = PeriodPair.weierstrassP τ.periodPair u := fun u ↦ by
      rw [dampedP, ← (UpperHalfPlane.hasSum_weierstrassP_periodPair τ u).tsum_eq]
      refine tsum_congr fun y ↦ ?_
      dsimp [dampedPTerm]
      rw [zpow_mul_normSqCpow_zero two_ne_zero, zpow_mul_normSqCpow_zero two_ne_zero,
        _root_.zpow_neg, zpow_ofNat, _root_.zpow_neg, zpow_ofNat]
      simp [latPoint, one_div]
    dsimp only
    rw [dampedEisenstein, Complex.cpow_zero, one_mul, normSqCpow_zero_right hM0, mul_one,
      TauCeti.EisensteinSeries.weightedG2_def]
    simp_rw [hP0]
  | m + 3, _ =>
    dsimp only
    rw [dampedEisenstein, Complex.cpow_zero, one_mul,
      TauCeti.EisensteinSeries.weightedEisensteinSeries_def]
    refine tsum_congr fun v ↦ ?_
    rw [mul_assoc, zpow_mul_normSqCpow_zero (by omega)]
    rfl

end PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods
