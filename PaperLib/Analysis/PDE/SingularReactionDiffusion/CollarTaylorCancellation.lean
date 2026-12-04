/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SingularReactionDiffusion.BoundaryLayerEstimates

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Curvilinear Collar Taylor Cancellation and Inner-Strip PDE Residual Bounds

Develops the normal Taylor remainder operator `collarTaylorRem`, the rescaled stretched
boundary-layer terms `scaledBdyTerm`, and the curvilinear collar reaction-diffusion differential
operator `collarOp2D`, proves the exact order-by-order ODE cancellation identity
`collarOp2D_bdyLayerSeries_eq_rem` removing all powers $\varepsilon^j$ ($0 \le j \le 2M + 1$),
and establishes the uniform inner-collar residual estimate
`exists_collarOp2D_bdyLayerSeries_inner_bound`.

## Main declarations

* `PaperLib.SingularReactionDiffusion.collarTaylorRem`,
  `PaperLib.SingularReactionDiffusion.collarTaylorRem_apply`,
  `PaperLib.SingularReactionDiffusion.collarTaylorRem_zero_order`
* `PaperLib.SingularReactionDiffusion.scaledBdyTerm`,
  `PaperLib.SingularReactionDiffusion.scaledBdyTerm_apply`
* `PaperLib.SingularReactionDiffusion.collarOp2D`,
  `PaperLib.SingularReactionDiffusion.collarOp2D_apply`,
  `PaperLib.SingularReactionDiffusion.collarOp2D_zero`
* `PaperLib.SingularReactionDiffusion.collarOp2D_bdyLayerSeries_eq_rem`
* `PaperLib.SingularReactionDiffusion.exists_collarOp2D_bdyLayerSeries_inner_bound`

## References

* J. M. Melenk and C. Schwab, *hp FEM for reaction-diffusion equations I: Robust exponential
  convergence*, SIAM J. Numer. Anal. **35** (1998), no. 4, 1520--1557,
  DOI: `10.1137/S0036142997317602`.
* J. M. Melenk, *hp-Finite Element Methods for Singular Perturbations*, Lecture Notes in
  Mathematics, vol. 1796, Springer, 2002, ISBN: `978-3-540-44201-1`, DOI: `10.1007/b84212`.
-/

public section

noncomputable section

namespace PaperLib.SingularReactionDiffusion

open PaperLib.PDE _root_.MeasureTheory Metric Set Filter Topology
open scoped ContDiff

/-! ### 1. Definitions and Basic Combinatorial Helpers -/

section TaylorCancellationDefs

/-- Univariate normal Taylor remainder of order `d` around $\rho = 0$ for a collar function
$A(\rho, \theta)$. -/
def collarTaylorRem (A : ℝ × ℝ → ℝ) (d : ℕ) (p : ℝ × ℝ) : ℝ :=
  A p - ∑ n ∈ Finset.range d, collarTaylorCoeff A n p.2 * p.1 ^ n

/-- Pointwise evaluation formula for `collarTaylorRem`. -/
lemma collarTaylorRem_apply (A : ℝ × ℝ → ℝ) (d : ℕ) (p : ℝ × ℝ) :
    collarTaylorRem A d p =
      A p - ∑ n ∈ Finset.range d, collarTaylorCoeff A n p.2 * p.1 ^ n := by rfl

/-- Order-zero normal Taylor remainder equals the function itself. -/
@[simp]
lemma collarTaylorRem_zero_order (A : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    collarTaylorRem A 0 p = A p := by
  simp [collarTaylorRem_apply]

/-- Rescaled $k$-th stretched boundary-layer term $\varepsilon^k U_k(\rho / \varepsilon, \theta)$.
-/
def scaledBdyTerm (cb : ℝ) (b f : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ)
    (ε : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  ε ^ k * bdyLayerTerm cb b f X Y k (p.1 / ε, p.2)

/-- Pointwise evaluation formula for `scaledBdyTerm`. -/
lemma scaledBdyTerm_apply (cb : ℝ) (b f : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ)
    (ε : ℝ) (k : ℕ) (p : ℝ × ℝ) :
    scaledBdyTerm cb b f X Y ε k p = ε ^ k * bdyLayerTerm cb b f X Y k (p.1 / ε, p.2) := by rfl

/-- Curvilinear collar differential operator corresponding to $(-\varepsilon^2 \Delta + b)$
in $(\rho, \theta)$ coordinates. -/
def collarOp2D (ε : ℝ) (b : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -ε ^ 2 * planarIteratedPartial 2 0 v p.1 p.2 +
    collarB b X Y p * v p +
    ε ^ 2 * collarC1 X Y p * planarPartialX v p.1 p.2 +
    ε ^ 2 * collarC2 X Y p * planarIteratedPartial 0 2 v p.1 p.2 +
    ε ^ 2 * collarC3 X Y p * planarPartialY v p.1 p.2

/-- Pointwise evaluation formula for `collarOp2D`. -/
lemma collarOp2D_apply (ε : ℝ) (b : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ)
    (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    collarOp2D ε b X Y v p =
      -ε ^ 2 * planarIteratedPartial 2 0 v p.1 p.2 +
        collarB b X Y p * v p +
        ε ^ 2 * collarC1 X Y p * planarPartialX v p.1 p.2 +
        ε ^ 2 * collarC2 X Y p * planarIteratedPartial 0 2 v p.1 p.2 +
        ε ^ 2 * collarC3 X Y p * planarPartialY v p.1 p.2 := by rfl

/-- The curvilinear collar operator vanishes on the zero function. -/
@[simp]
lemma collarOp2D_zero (ε : ℝ) (b : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) (p : ℝ × ℝ) :
    collarOp2D ε b X Y 0 p = 0 := by
  simp [collarOp2D_apply, Pi.zero_def, planarIteratedPartial_const]

end TaylorCancellationDefs

section CancellationHelpers

private lemma nat_le_top_enat_ctc (k : ℕ) : (k : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp

private lemma add_factorial_le_two_pow_mul_ctc (a b : ℕ) :
    ((a + b).factorial : ℝ) ≤ (2 : ℝ) ^ (a + b) * (a.factorial : ℝ) * (b.factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  have hle : (a + b).factorial ≤ 2 ^ (a + b) * a.factorial * b.factorial := by
    rw [← h]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
  exact_mod_cast hle

private lemma mul_factorial_le_factorial_add_ctc (a b : ℕ) :
    (a.factorial : ℝ) * (b.factorial : ℝ) ≤ ((a + b).factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  have hc : 1 ≤ (a + b).choose a := Nat.choose_pos (Nat.le_add_right a b)
  have hle : a.factorial * b.factorial ≤ (a + b).factorial := by
    rw [← h]
    calc a.factorial * b.factorial = 1 * (a.factorial * b.factorial) := by ring
      _ ≤ (a + b).choose a * (a.factorial * b.factorial) := Nat.mul_le_mul_right _ hc
      _ = (a + b).choose a * a.factorial * b.factorial := by ring
  exact_mod_cast hle

private lemma factorial_le_pow_self_ctc (n : ℕ) : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
  exact_mod_cast (show n.factorial ≤ n ^ n by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.factorial_succ, pow_succ']
        exact Nat.mul_le_mul (le_refl _) (ih.trans (Nat.pow_le_pow_left (by omega) n)))

private lemma nat_le_two_pow_ctc (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  exact_mod_cast (show n ≤ 2 ^ n by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ']
        have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
        omega)

private lemma pow_mul_exp_neg_le_ctc (s : ℕ) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ s * Real.exp (-c * x) ≤ (s.factorial : ℝ) * (c⁻¹) ^ s := by
  have h1 : (c * x) ^ s / (s.factorial : ℝ) ≤ Real.exp (c * x) :=
    Real.pow_div_factorial_le_exp (c * x) (mul_nonneg hc.le hx) s
  have he : Real.exp (c * x) * Real.exp (-c * x) = 1 := by
    rw [← Real.exp_add, show c * x + -c * x = 0 by ring, Real.exp_zero]
  have h2 : (c ^ s * (x ^ s / (s.factorial : ℝ))) * Real.exp (-c * x) ≤ 1 := by
    calc (c ^ s * (x ^ s / (s.factorial : ℝ))) * Real.exp (-c * x)
        = ((c * x) ^ s / (s.factorial : ℝ)) * Real.exp (-c * x) := by rw [mul_pow]; ring
      _ ≤ Real.exp (c * x) * Real.exp (-c * x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := he
  have h3 : (x ^ s / (s.factorial : ℝ)) * Real.exp (-c * x) ≤ (c⁻¹) ^ s := by
    calc (x ^ s / (s.factorial : ℝ)) * Real.exp (-c * x)
        = (c⁻¹) ^ s * ((c ^ s * (x ^ s / (s.factorial : ℝ))) * Real.exp (-c * x)) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
      _ ≤ (c⁻¹) ^ s * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (c⁻¹) ^ s := mul_one _
  calc x ^ s * Real.exp (-c * x)
      = (s.factorial : ℝ) * ((x ^ s / (s.factorial : ℝ)) * Real.exp (-c * x)) := by
        have hs : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
        field_simp [hs]
    _ ≤ (s.factorial : ℝ) * (c⁻¹) ^ s := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)

private lemma planarIteratedPartial_comp_ctc {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (α₁ α₂ β₁ β₂ : ℕ) (x y : ℝ) :
    planarIteratedPartial α₁ α₂ (fun p ↦ planarIteratedPartial β₁ β₂ g p.1 p.2) x y =
      planarIteratedPartial (β₁ + α₁) (β₂ + α₂) g x y := by
  induction α₁ generalizing x y with
  | zero =>
      rw [Nat.add_zero]
      induction α₂ generalizing x y with
      | zero => simp
      | succ α₂ ih₂ =>
          rw [planarIteratedPartial_succ_right
              (contDiff_planarIteratedPartial hg β₁ β₂) 0 α₂ x y,
            show planarPartialY (fun p ↦ planarIteratedPartial 0 α₂
                (fun q ↦ planarIteratedPartial β₁ β₂ g q.1 q.2) p.1 p.2) x y =
              planarPartialY (fun p ↦ planarIteratedPartial β₁ (β₂ + α₂) g p.1 p.2) x y from
              congrArg (fun h ↦ planarPartialY h x y) (funext fun p ↦ ih₂ p.1 p.2),
            ← planarIteratedPartial_succ_right hg β₁ (β₂ + α₂) x y, Nat.add_assoc]
  | succ α₁ ih₁ =>
      rw [planarIteratedPartial_succ_left (contDiff_planarIteratedPartial hg β₁ β₂) α₁ α₂ x y,
        show planarPartialX (fun p ↦ planarIteratedPartial α₁ α₂
            (fun q ↦ planarIteratedPartial β₁ β₂ g q.1 q.2) p.1 p.2) x y =
          planarPartialX
            (fun p ↦ planarIteratedPartial (β₁ + α₁) (β₂ + α₂) g p.1 p.2) x y from
          congrArg (fun h ↦ planarPartialX h x y) (funext fun p ↦ ih₁ p.1 p.2),
        ← planarIteratedPartial_succ_left hg (β₁ + α₁) (β₂ + α₂) x y, Nat.add_assoc]

private lemma contDiff_collarTaylorRem {A : ℝ × ℝ → ℝ} (hA : ContDiff ℝ (⊤ : ℕ∞) A) (d : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (collarTaylorRem A d) := by
  have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦
      ∑ n ∈ Finset.range d, collarTaylorCoeff A n p.2 * p.1 ^ n) :=
    ContDiff.sum fun n _ ↦
      ((contDiff_collarTaylorCoeff hA n).comp contDiff_snd).mul (contDiff_fst.pow n)
  rw [funext (collarTaylorRem_apply A d)]
  exact hA.sub hpoly

private lemma planarIteratedPartial_collarTaylorPoly_term {A : ℝ × ℝ → ℝ}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (n i r : ℕ) (ρ θ : ℝ) :
    planarIteratedPartial i r (fun p : ℝ × ℝ ↦ collarTaylorCoeff A n p.2 * p.1 ^ n) ρ θ =
      if i ≤ n then ((n - i).factorial : ℝ)⁻¹ * planarIteratedPartial n r A 0 θ * ρ ^ (n - i)
      else 0 := by
  rw [planarIteratedPartial_def]
  have hy : (fun s ↦ iteratedDeriv r (fun t ↦ collarTaylorCoeff A n t * s ^ n) θ) =
      fun s ↦ iteratedDeriv r (collarTaylorCoeff A n) θ * s ^ n := funext fun s ↦ by
    have hmul : (fun t ↦ collarTaylorCoeff A n t * s ^ n) =
        fun t ↦ s ^ n * collarTaylorCoeff A n t := funext fun t ↦ mul_comm _ _
    rw [hmul, iteratedDeriv_const_mul_field]; ring
  rw [hy, iteratedDeriv_const_mul_field, iteratedDeriv_pow, iteratedDeriv_collarTaylorCoeff hA]
  by_cases hi : i ≤ n
  · simp only [hi, ↓reduceIte]
    have hdesc : (n.descFactorial i : ℝ) * ((n - i).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast (by rw [mul_comm]; exact Nat.factorial_mul_descFactorial hi)
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hni_ne : ((n - i).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
    field_simp [hn_ne, hni_ne]
    linear_combination (planarIteratedPartial n r A 0 θ * ρ ^ (n - i)) * hdesc
  · simp only [hi, ↓reduceIte, Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hi),
      Nat.cast_zero, zero_mul, mul_zero]

private lemma abs_planarIteratedPartial_collarTaylorRem_le {A : ℝ × ℝ → ℝ}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) {R C0 γ0 : ℝ} (_hR : 0 ≤ R) (_hC0 : 0 ≤ C0) (_hγ0 : 0 ≤ γ0)
    {θ : ℝ} (hbd : ∀ a b : ℕ, ∀ ρ ∈ Icc 0 R,
      |planarIteratedPartial a b A ρ θ| ≤ C0 * γ0 ^ (a + b) * ((a + b).factorial : ℝ))
    (d i r : ℕ) {ρ : ℝ} (hρ : ρ ∈ Icc 0 R) :
    (i < d → |planarIteratedPartial i r (collarTaylorRem A d) ρ θ| ≤
      C0 * γ0 ^ (d + r) * ((d + r).factorial : ℝ) * ρ ^ (d - i) / ((d - i).factorial : ℝ)) ∧
    (d ≤ i → |planarIteratedPartial i r (collarTaylorRem A d) ρ θ| ≤
      C0 * γ0 ^ (i + r) * ((i + r).factorial : ℝ)) := by
  have hsum_cd : ∀ n ∈ Finset.range d, ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ collarTaylorCoeff A n p.2 * p.1 ^ n) := fun n _ ↦
    ((contDiff_collarTaylorCoeff hA n).comp contDiff_snd).mul (contDiff_fst.pow n)
  have hpoly_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦
      ∑ n ∈ Finset.range d, collarTaylorCoeff A n p.2 * p.1 ^ n) :=
    ContDiff.sum hsum_cd
  have hsub_eq : planarIteratedPartial i r (collarTaylorRem A d) ρ θ =
      planarIteratedPartial i r A ρ θ -
        ∑ n ∈ Finset.range d, planarIteratedPartial i r
          (fun p : ℝ × ℝ ↦ collarTaylorCoeff A n p.2 * p.1 ^ n) ρ θ := by
    rw [funext (collarTaylorRem_apply A d), planarIteratedPartial_fun_sub hA hpoly_cd i r ρ θ,
      planarIteratedPartial_fun_sum (Finset.range d) hsum_cd i r ρ θ]
  constructor
  · intro hid
    have hsum_filt : (∑ n ∈ Finset.range d, planarIteratedPartial i r
          (fun p : ℝ × ℝ ↦ collarTaylorCoeff A n p.2 * p.1 ^ n) ρ θ) =
        ∑ s ∈ Finset.range (d - i), ((s.factorial : ℝ)⁻¹ * ρ ^ s) *
          planarIteratedPartial (s + i) r A 0 θ := by
      simp_rw [planarIteratedPartial_collarTaylorPoly_term hA _ i r ρ θ]
      rw [← Finset.sum_filter (p := fun n ↦ i ≤ n)]
      refine Finset.sum_nbij' (fun n ↦ n - i) (fun s ↦ s + i)
        (fun n hn ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega)
        (fun s hs ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢; omega)
        (fun n hn ↦ by simp only [Finset.mem_filter] at hn; omega)
        (fun s _ ↦ by omega)
        (fun n hn ↦ by
          have hni : i ≤ n := (Finset.mem_filter.mp hn).2
          rw [Nat.sub_add_cancel hni]; ring)
    let g : ℝ → ℝ := fun s ↦ planarIteratedPartial i r A s θ
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
      (contDiff_planarIteratedPartial hA i r).comp (contDiff_id.prodMk contDiff_const)
    have hdg : ∀ s : ℕ, ∀ t : ℝ, iteratedDeriv s g t = planarIteratedPartial (i + s) r A t θ :=
      fun s t ↦ by
        have h1 : iteratedDeriv s g t =
            planarIteratedPartial s 0 (fun p ↦ planarIteratedPartial i r A p.1 p.2) t θ := by
          simp [planarIteratedPartial_def, g]
        rw [h1, planarIteratedPartial_comp_ctc hA s 0 i r t θ, Nat.add_zero]
    let m : ℕ := d - i - 1
    have hm1 : m + 1 = d - i := by omega
    have htay : taylorWithinEval g m univ 0 ρ =
        ∑ s ∈ Finset.range (d - i), ((s.factorial : ℝ)⁻¹ * ρ ^ s) *
          planarIteratedPartial (s + i) r A 0 θ := by
      rw [taylor_within_apply, hm1]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [iteratedDerivWithin_univ, hdg s 0, sub_zero, smul_eq_mul, Nat.add_comm i s]
    have htay_le := TauCeti.abs_sub_taylorWithinEval_le (f := g) (n := m) (x₀ := 0) (x := ρ)
      (M := C0 * γ0 ^ (d + r) * ((d + r).factorial : ℝ))
      (fun t _ ↦ (hg_cd.contDiffAt (x := t)).of_le (nat_le_top_enat_ctc (m + 1)))
      (fun t ht ↦ by
        have ht_cc : t ∈ Icc 0 R := by
          rw [uIoo_of_le hρ.1] at ht
          exact ⟨ht.1.le, ht.2.le.trans hρ.2⟩
        rw [hm1, hdg (d - i) t, show i + (d - i) = d by omega]
        exact hbd d r t ht_cc)
    rw [hm1, sub_zero, abs_of_nonneg hρ.1] at htay_le
    rw [hsub_eq, hsum_filt, ← htay]
    exact htay_le
  · intro hdi
    have hzero : (∑ n ∈ Finset.range d, planarIteratedPartial i r
          (fun p : ℝ × ℝ ↦ collarTaylorCoeff A n p.2 * p.1 ^ n) ρ θ) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hni : ¬ i ≤ n := not_le.mpr ((Finset.mem_range.mp hn).trans_le hdi)
        rw [planarIteratedPartial_collarTaylorPoly_term hA n i r ρ θ]
        simp only [hni, ↓reduceIte]
    rw [hsub_eq, hzero, sub_zero]
    exact hbd i r ρ hρ

private lemma contDiff_scaledBdyTerm {cb : ℝ} (hcb : 0 < cb) {b f : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hf : ContDiff ℝ (⊤ : ℕ∞) f) {X Y : ℝ → ℝ}
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (ε : ℝ) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (scaledBdyTerm cb b f X Y ε k) := by
  rw [funext (scaledBdyTerm_apply cb b f X Y ε k)]
  exact contDiff_const.mul ((contDiff_bdyLayerTerm hcb hb hf hX hY k).comp
    ((contDiff_fst.div_const ε).prodMk contDiff_snd))

private lemma planarIteratedPartial_scaledBdyTerm {cb : ℝ} (hcb : 0 < cb) {b f : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hf : ContDiff ℝ (⊤ : ℕ∞) f) {X Y : ℝ → ℝ}
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (ε : ℝ)
    (k m q : ℕ) (ρ θ : ℝ) :
    planarIteratedPartial m q (scaledBdyTerm cb b f X Y ε k) ρ θ =
      ε ^ k * (ε⁻¹) ^ m * planarIteratedPartial m q (bdyLayerTerm cb b f X Y k) (ρ / ε) θ := by
  have hU_cd := contDiff_bdyLayerTerm hcb hb hf hX hY k
  have hcomp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦
      bdyLayerTerm cb b f X Y k (p.1 / ε, p.2)) :=
    hU_cd.comp ((contDiff_fst.div_const ε).prodMk contDiff_snd)
  have hscale_m : ∀ m' : ℕ, ∀ x y : ℝ,
      planarIteratedPartial m' 0 (fun p : ℝ × ℝ ↦
        bdyLayerTerm cb b f X Y k (p.1 / ε, p.2)) x y =
      (ε⁻¹) ^ m' * planarIteratedPartial m' 0 (bdyLayerTerm cb b f X Y k) (x / ε) y := by
    intro m'; induction m' with
    | zero => intro x y; simp
    | succ m' ih =>
        intro x y
        rw [planarIteratedPartial_succ_left hcomp_cd m' 0 x y, planarPartialX_def,
          show (fun t ↦ planarIteratedPartial m' 0 (fun p : ℝ × ℝ ↦
            bdyLayerTerm cb b f X Y k (p.1 / ε, p.2)) t y) = fun t ↦ (ε⁻¹) ^ m' *
            planarIteratedPartial m' 0 (bdyLayerTerm cb b f X Y k) (t / ε) y from
            funext fun t ↦ ih t y]
        have hd1 : HasDerivAt (fun t ↦ planarIteratedPartial m' 0
              (bdyLayerTerm cb b f X Y k) t y)
            (planarIteratedPartial (m' + 1) 0 (bdyLayerTerm cb b f X Y k) (x / ε) y)
            (x / ε) := by
          rw [planarIteratedPartial_succ_left hU_cd m' 0 (x / ε) y, planarPartialX_def]
          exact (((contDiff_planarIteratedPartial hU_cd m' 0).comp
            (contDiff_id.prodMk contDiff_const)).differentiable (by decide) (x / ε)).hasDerivAt
        have hd2 : HasDerivAt (fun t : ℝ ↦ t / ε) (ε⁻¹) x := by
          simpa using (hasDerivAt_id x).div_const ε
        have hdc := ((hd1.comp x hd2).const_mul ((ε⁻¹) ^ m')).deriv
        simpa only [Function.comp_apply, smul_eq_mul] using hdc.trans (by rw [pow_succ']; ring)
  have hfst_eq : ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → ∀ x y : ℝ,
      iteratedDeriv q (fun s ↦ planarIteratedPartial m 0 g x s) y =
        planarIteratedPartial m q g x y := by
    intro g hg x y
    have haux : ∀ r x' y',
        planarIteratedPartial 0 r (fun p ↦ planarIteratedPartial m 0 g p.1 p.2) x' y' =
          planarIteratedPartial m r g x' y' := fun r x' y' ↦ by
      rw [planarIteratedPartial_comp_ctc hg 0 r m 0 x' y', Nat.add_zero, Nat.zero_add]
    rw [show iteratedDeriv q (fun s ↦ planarIteratedPartial m 0 g x s) y =
        planarIteratedPartial 0 q (fun p ↦ planarIteratedPartial m 0 g p.1 p.2) x y by
      simp [planarIteratedPartial_def], haux q x y]
  rw [funext (scaledBdyTerm_apply cb b f X Y ε k), planarIteratedPartial_const_mul,
    ← hfst_eq _ hcomp_cd ρ θ, ← hfst_eq _ hU_cd (ρ / ε) θ,
    show (fun s ↦ planarIteratedPartial m 0 (fun p : ℝ × ℝ ↦
      bdyLayerTerm cb b f X Y k (p.1 / ε, p.2)) ρ s) = fun s ↦ (ε⁻¹) ^ m *
      planarIteratedPartial m 0 (bdyLayerTerm cb b f X Y k) (ρ / ε) s from
      funext fun s ↦ hscale_m m ρ s,
    iteratedDeriv_const_mul_field]
  ring

private lemma sum_triangle_zero_eq {α : Type*} [AddCommMonoid α] (N : ℕ) (g : ℕ → ℕ → α) :
    (∑ k ∈ Finset.range N, ∑ n ∈ Finset.range (N - k), g k n) =
      ∑ j ∈ Finset.range N, ∑ n ∈ Finset.range (j + 1), g (j - n) n := by
  calc (∑ k ∈ Finset.range N, ∑ n ∈ Finset.range (N - k), g k n)
      = ∑ p ∈ (Finset.range N).sigma (fun k ↦ Finset.range (N - k)), g p.1 p.2 :=
        Finset.sum_sigma' _ _ _
    _ = ∑ q ∈ (Finset.range N).sigma (fun j ↦ Finset.range (j + 1)), g (q.1 - q.2) q.2 :=
        Finset.sum_nbij' (fun p ↦ ⟨p.1 + p.2, p.2⟩) (fun q ↦ ⟨q.1 - q.2, q.2⟩)
          (fun p hp ↦ by
            simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
            exact ⟨by omega, by omega⟩)
          (fun q hq ↦ by
            simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
            exact ⟨by omega, by omega⟩)
          (fun p _ ↦ by rcases p with ⟨k, n⟩; simp)
          (fun q hq ↦ by
            rcases q with ⟨j, n⟩
            simp only [Finset.mem_sigma, Finset.mem_range] at hq
            have hjn : n ≤ j := by omega
            simp [Nat.sub_add_cancel hjn])
          (fun p _ ↦ by rcases p with ⟨k, n⟩; simp)
    _ = ∑ j ∈ Finset.range N, ∑ n ∈ Finset.range (j + 1), g (j - n) n :=
        (Finset.sum_sigma' _ _ (fun j n ↦ g (j - n) n)).symm

private lemma sum_triangle_offset_eq {α : Type*} [AddCommMonoid α]
    (N δ : ℕ) (g : ℕ → ℕ → α) :
    (∑ k ∈ Finset.range N, ∑ s ∈ Finset.range (N - δ - k), g k s) =
      ∑ j ∈ Finset.range N, ∑ n ∈ Finset.Icc δ j, g (j - n) (n - δ) := by
  calc (∑ k ∈ Finset.range N, ∑ s ∈ Finset.range (N - δ - k), g k s)
      = ∑ p ∈ (Finset.range N).sigma (fun k ↦ Finset.range (N - δ - k)), g p.1 p.2 :=
        Finset.sum_sigma' _ _ _
    _ = ∑ q ∈ (Finset.range N).sigma (fun j ↦ Finset.Icc δ j), g (q.1 - q.2) (q.2 - δ) :=
        Finset.sum_nbij' (fun p ↦ ⟨p.1 + p.2 + δ, p.2 + δ⟩) (fun q ↦ ⟨q.1 - q.2, q.2 - δ⟩)
          (fun p hp ↦ by
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
            exact ⟨by omega, ⟨by omega, by omega⟩⟩)
          (fun q hq ↦ by
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq ⊢
            exact ⟨by omega, by omega⟩)
          (fun p _ ↦ by rcases p with ⟨k, s⟩; simp [show k + s + δ - (s + δ) = k by omega])
          (fun q hq ↦ by
            rcases q with ⟨j, n⟩
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
            simp [show j - n + (n - δ) + δ = j by omega, show n - δ + δ = n by omega])
          (fun p _ ↦ by rcases p with ⟨k, s⟩; simp [show k + s + δ - (s + δ) = k by omega])
    _ = ∑ j ∈ Finset.range N, ∑ n ∈ Finset.Icc δ j, g (j - n) (n - δ) :=
        (Finset.sum_sigma' _ _ (fun j n ↦ g (j - n) (n - δ))).symm

end CancellationHelpers

/-! ### 2. Exact Order-by-Order Taylor Cancellation and Inner-Collar Residual Bound -/

section InnerCancellation

/-- **Exact Taylor-cancellation identity in collar coordinates**: expanding the curvilinear
coefficients $\tilde{b}, c_1, c_2, c_3$ in univariate normal Taylor polynomials at $\rho = 0$
eliminates all terms of order $\varepsilon^j$ ($0 \le j \le 2M + 1$) in
`collarOp2D ε b X Y (bdyLayerSeries cb b f X Y ε M)` by `bdyLayerTerm_ode_eq`, leaving only the
four truncated univariate Taylor remainder sums. -/
theorem collarOp2D_bdyLayerSeries_eq_rem {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) {b f : ℝ × ℝ → ℝ}
    (hbf : IsAnalyticReactionDiffusion2D Ω b f) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    let N := 2 * M + 2
    let V : ℕ → ℝ × ℝ → ℝ := fun k ↦ scaledBdyTerm cb b f X Y ε k
    collarOp2D ε b X Y (bdyLayerSeries cb b f X Y ε M) = fun p ↦
      (∑ k ∈ Finset.range N, collarTaylorRem (collarB b X Y) (N - k) p * V k p) +
      (∑ k ∈ Finset.range N,
        ε ^ 2 * collarTaylorRem (collarC1 X Y) (N - 1 - k) p * planarPartialX (V k) p.1 p.2) +
      (∑ k ∈ Finset.range N, ε ^ 2 * collarTaylorRem (collarC2 X Y) (N - 2 - k) p *
        planarIteratedPartial 0 2 (V k) p.1 p.2) +
      (∑ k ∈ Finset.range N,
        ε ^ 2 * collarTaylorRem (collarC3 X Y) (N - 2 - k) p * planarPartialY (V k) p.1 p.2) := by
  have hchart := isBoundaryCollarChart2D_iff.mp (isAnalyticCollarExtension2D_iff.mp hcol).1
  have hX_cd := hchart.2.2.2.2.1; have hY_cd := hchart.2.2.2.2.2.1
  have hbf' := hbf
  rcases hbf' with ⟨_, _, _, _, _, _, _, _, _, _, hb_cd, hf_cd, _, _, _⟩
  intro N V
  ext p
  rcases p with ⟨ρ, θ⟩
  have hV_cd : ∀ k ∈ Finset.range N, ContDiff ℝ (⊤ : ℕ∞) (V k) := fun k _ ↦
    contDiff_scaledBdyTerm hcb hb_cd hf_cd hX_cd hY_cd ε k
  have hser_eq : bdyLayerSeries cb b f X Y ε M = fun q ↦ ∑ k ∈ Finset.range N, V k q :=
    funext fun q ↦ bdyLayerSeries_apply cb b f X Y ε M q
  have h20 : planarIteratedPartial 2 0 (bdyLayerSeries cb b f X Y ε M) ρ θ =
      ∑ k ∈ Finset.range N, planarIteratedPartial 2 0 (V k) ρ θ := by
    rw [hser_eq]; exact planarIteratedPartial_fun_sum (Finset.range N) hV_cd 2 0 ρ θ
  have h10 : planarPartialX (bdyLayerSeries cb b f X Y ε M) ρ θ =
      ∑ k ∈ Finset.range N, planarPartialX (V k) ρ θ := by
    rw [← planarIteratedPartial_one_zero (bdyLayerSeries cb b f X Y ε M) ρ θ, hser_eq,
      planarIteratedPartial_fun_sum (Finset.range N) hV_cd 1 0 ρ θ]
    exact Finset.sum_congr rfl fun k _ ↦ planarIteratedPartial_one_zero (V k) ρ θ
  have h02 : planarIteratedPartial 0 2 (bdyLayerSeries cb b f X Y ε M) ρ θ =
      ∑ k ∈ Finset.range N, planarIteratedPartial 0 2 (V k) ρ θ := by
    rw [hser_eq]; exact planarIteratedPartial_fun_sum (Finset.range N) hV_cd 0 2 ρ θ
  have h01 : planarPartialY (bdyLayerSeries cb b f X Y ε M) ρ θ =
      ∑ k ∈ Finset.range N, planarPartialY (V k) ρ θ := by
    rw [← planarIteratedPartial_zero_one (bdyLayerSeries cb b f X Y ε M) ρ θ, hser_eq,
      planarIteratedPartial_fun_sum (Finset.range N) hV_cd 0 1 ρ θ]
    exact Finset.sum_congr rfl fun k _ ↦ planarIteratedPartial_zero_one (V k) ρ θ
  have hremB : collarB b X Y (ρ, θ) * (∑ k ∈ Finset.range N, V k (ρ, θ)) =
      (∑ k ∈ Finset.range N, collarTaylorRem (collarB b X Y) (N - k) (ρ, θ) * V k (ρ, θ)) +
      ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range (N - k),
        collarTaylorCoeff (collarB b X Y) n θ * ρ ^ n * V k (ρ, θ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, collarTaylorRem_apply]; dsimp only; ring
  have hremC1 : ε ^ 2 * collarC1 X Y (ρ, θ) * ∑ k ∈ Finset.range N, planarPartialX (V k) ρ θ =
      (∑ k ∈ Finset.range N,
        ε ^ 2 * collarTaylorRem (collarC1 X Y) (N - 1 - k) (ρ, θ) * planarPartialX (V k) ρ θ) +
      ∑ k ∈ Finset.range N, ∑ s ∈ Finset.range (N - 1 - k),
        ε ^ 2 * collarTaylorCoeff (collarC1 X Y) s θ * ρ ^ s * planarPartialX (V k) ρ θ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [← Finset.sum_mul, mul_assoc (ε ^ 2), ← Finset.mul_sum]
    rw [collarTaylorRem_apply]; dsimp only; ring
  have hremC2 : ε ^ 2 * collarC2 X Y (ρ, θ) *
        ∑ k ∈ Finset.range N, planarIteratedPartial 0 2 (V k) ρ θ =
      (∑ k ∈ Finset.range N, ε ^ 2 * collarTaylorRem (collarC2 X Y) (N - 2 - k) (ρ, θ) *
        planarIteratedPartial 0 2 (V k) ρ θ) +
      ∑ k ∈ Finset.range N, ∑ s ∈ Finset.range (N - 2 - k),
        ε ^ 2 * collarTaylorCoeff (collarC2 X Y) s θ * ρ ^ s *
          planarIteratedPartial 0 2 (V k) ρ θ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [← Finset.sum_mul, mul_assoc (ε ^ 2), ← Finset.mul_sum]
    rw [collarTaylorRem_apply]; dsimp only; ring
  have hremC3 : ε ^ 2 * collarC3 X Y (ρ, θ) * ∑ k ∈ Finset.range N, planarPartialY (V k) ρ θ =
      (∑ k ∈ Finset.range N,
        ε ^ 2 * collarTaylorRem (collarC3 X Y) (N - 2 - k) (ρ, θ) * planarPartialY (V k) ρ θ) +
      ∑ k ∈ Finset.range N, ∑ s ∈ Finset.range (N - 2 - k),
        ε ^ 2 * collarTaylorCoeff (collarC3 X Y) s θ * ρ ^ s * planarPartialY (V k) ρ θ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [← Finset.sum_mul, mul_assoc (ε ^ 2), ← Finset.mul_sum]
    rw [collarTaylorRem_apply]; dsimp only; ring
  have hsc20 : ∀ k, -ε ^ 2 * planarIteratedPartial 2 0 (V k) ρ θ =
      ε ^ k * (-planarIteratedPartial 2 0 (bdyLayerTerm cb b f X Y k) (ρ / ε) θ) := fun k ↦ by
    rw [show planarIteratedPartial 2 0 (V k) ρ θ =
        ε ^ k * (ε⁻¹) ^ 2 * planarIteratedPartial 2 0 (bdyLayerTerm cb b f X Y k) (ρ / ε) θ from
      planarIteratedPartial_scaledBdyTerm hcb hb_cd hf_cd hX_cd hY_cd ε k 2 0 ρ θ]
    field_simp [hε.ne']
  have hscB : ∀ k n : ℕ, collarTaylorCoeff (collarB b X Y) n θ * ρ ^ n * V k (ρ, θ) =
      ε ^ (k + n) * (collarTaylorCoeff (collarB b X Y) n θ * (ρ / ε) ^ n *
        bdyLayerTerm cb b f X Y k (ρ / ε, θ)) := fun k n ↦ by
    dsimp only [V]
    rw [scaledBdyTerm_apply, div_pow, pow_add]; field_simp [hε.ne']
  have hscC1 : ∀ k s : ℕ,
      ε ^ 2 * collarTaylorCoeff (collarC1 X Y) s θ * ρ ^ s * planarPartialX (V k) ρ θ =
        ε ^ (k + s + 1) * (collarTaylorCoeff (collarC1 X Y) s θ * (ρ / ε) ^ s *
          planarPartialX (bdyLayerTerm cb b f X Y k) (ρ / ε) θ) := fun k s ↦ by
    rw [← planarIteratedPartial_one_zero (V k) ρ θ,
      planarIteratedPartial_scaledBdyTerm hcb hb_cd hf_cd hX_cd hY_cd ε k 1 0 ρ θ,
      planarIteratedPartial_one_zero (bdyLayerTerm cb b f X Y k) (ρ / ε) θ,
      div_pow, pow_add, pow_add, pow_one, pow_one]
    field_simp [hε.ne']
  have hscC2 : ∀ k s : ℕ,
      ε ^ 2 * collarTaylorCoeff (collarC2 X Y) s θ * ρ ^ s *
          planarIteratedPartial 0 2 (V k) ρ θ =
        ε ^ (k + s + 2) * (collarTaylorCoeff (collarC2 X Y) s θ * (ρ / ε) ^ s *
          planarIteratedPartial 0 2 (bdyLayerTerm cb b f X Y k) (ρ / ε) θ) := fun k s ↦ by
    rw [planarIteratedPartial_scaledBdyTerm hcb hb_cd hf_cd hX_cd hY_cd ε k 0 2 ρ θ,
      pow_zero, mul_one, div_pow, pow_add, pow_add]
    field_simp [hε.ne']
  have hscC3 : ∀ k s : ℕ,
      ε ^ 2 * collarTaylorCoeff (collarC3 X Y) s θ * ρ ^ s * planarPartialY (V k) ρ θ =
        ε ^ (k + s + 2) * (collarTaylorCoeff (collarC3 X Y) s θ * (ρ / ε) ^ s *
          planarPartialY (bdyLayerTerm cb b f X Y k) (ρ / ε) θ) := fun k s ↦ by
    rw [← planarIteratedPartial_zero_one (V k) ρ θ,
      planarIteratedPartial_scaledBdyTerm hcb hb_cd hf_cd hX_cd hY_cd ε k 0 1 ρ θ,
      planarIteratedPartial_zero_one (bdyLayerTerm cb b f X Y k) (ρ / ε) θ,
      pow_zero, mul_one, div_pow, pow_add, pow_add]
    field_simp [hε.ne']
  have hpoly_zero :
      (-ε ^ 2 * ∑ k ∈ Finset.range N, planarIteratedPartial 2 0 (V k) ρ θ) +
      (∑ k ∈ Finset.range N, ∑ n ∈ Finset.range (N - k),
        collarTaylorCoeff (collarB b X Y) n θ * ρ ^ n * V k (ρ, θ)) +
      (∑ k ∈ Finset.range N, ∑ s ∈ Finset.range (N - 1 - k),
        ε ^ 2 * collarTaylorCoeff (collarC1 X Y) s θ * ρ ^ s * planarPartialX (V k) ρ θ) +
      (∑ k ∈ Finset.range N, ∑ s ∈ Finset.range (N - 2 - k),
        ε ^ 2 * collarTaylorCoeff (collarC2 X Y) s θ * ρ ^ s *
          planarIteratedPartial 0 2 (V k) ρ θ) +
      (∑ k ∈ Finset.range N, ∑ s ∈ Finset.range (N - 2 - k),
        ε ^ 2 * collarTaylorCoeff (collarC3 X Y) s θ * ρ ^ s * planarPartialY (V k) ρ θ) = 0 := by
    rw [Finset.mul_sum]
    simp_rw [hsc20, hscB, hscC1, hscC2, hscC3]
    rw [sum_triangle_zero_eq N (fun k n ↦ ε ^ (k + n) *
        (collarTaylorCoeff (collarB b X Y) n θ * (ρ / ε) ^ n *
          bdyLayerTerm cb b f X Y k (ρ / ε, θ))),
      sum_triangle_offset_eq N 1 (fun k s ↦ ε ^ (k + s + 1) *
        (collarTaylorCoeff (collarC1 X Y) s θ * (ρ / ε) ^ s *
          planarPartialX (bdyLayerTerm cb b f X Y k) (ρ / ε) θ)),
      sum_triangle_offset_eq N 2 (fun k s ↦ ε ^ (k + s + 2) *
        (collarTaylorCoeff (collarC2 X Y) s θ * (ρ / ε) ^ s *
          planarIteratedPartial 0 2 (bdyLayerTerm cb b f X Y k) (ρ / ε) θ)),
      sum_triangle_offset_eq N 2 (fun k s ↦ ε ^ (k + s + 2) *
        (collarTaylorCoeff (collarC3 X Y) s θ * (ρ / ε) ^ s *
          planarPartialY (bdyLayerTerm cb b f X Y k) (ρ / ε) θ))]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hB_j : ∑ n ∈ Finset.range (j + 1), ε ^ ((j - n) + n) *
          (collarTaylorCoeff (collarB b X Y) n θ * (ρ / ε) ^ n *
            bdyLayerTerm cb b f X Y (j - n) (ρ / ε, θ)) =
        ε ^ j * (collarTaylorCoeff (collarB b X Y) 0 θ *
          bdyLayerTerm cb b f X Y j (ρ / ε, θ)) +
        ε ^ j * ∑ n ∈ Finset.Icc 1 j,
          collarTaylorCoeff (collarB b X Y) n θ * (ρ / ε) ^ n *
            bdyLayerTerm cb b f X Y (j - n) (ρ / ε, θ) := by
      rw [Finset.sum_range_succ', Nat.sub_zero, Nat.add_zero, pow_zero, mul_one,
        Finset.mul_sum]
      have hsub : ∑ x ∈ Finset.range j, ε ^ (j - (x + 1) + (x + 1)) *
            (collarTaylorCoeff (collarB b X Y) (x + 1) θ * (ρ / ε) ^ (x + 1) *
              bdyLayerTerm cb b f X Y (j - (x + 1)) (ρ / ε, θ)) =
          ∑ n ∈ Finset.Icc 1 j, ε ^ j *
            (collarTaylorCoeff (collarB b X Y) n θ * (ρ / ε) ^ n *
              bdyLayerTerm cb b f X Y (j - n) (ρ / ε, θ)) :=
        Finset.sum_nbij' (fun x ↦ x + 1) (fun n ↦ n - 1)
          (fun x hx ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hx ⊢; omega)
          (fun n hn ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega)
          (fun _ _ ↦ by omega)
          (fun n hn ↦ by simp only [Finset.mem_Icc] at hn; omega)
          (fun x hx ↦ by
            have hx1 : x + 1 ≤ j := Nat.succ_le_of_lt (Finset.mem_range.mp hx)
            rw [Nat.sub_add_cancel hx1])
      rw [hsub]; ring
    have hC1_j : ∑ n ∈ Finset.Icc 1 j, ε ^ ((j - n) + (n - 1) + 1) *
          (collarTaylorCoeff (collarC1 X Y) (n - 1) θ * (ρ / ε) ^ (n - 1) *
            planarPartialX (bdyLayerTerm cb b f X Y (j - n)) (ρ / ε) θ) =
        ε ^ j * ∑ n ∈ Finset.Icc 1 j,
          collarTaylorCoeff (collarC1 X Y) (n - 1) θ * (ρ / ε) ^ (n - 1) *
            planarPartialX (bdyLayerTerm cb b f X Y (j - n)) (ρ / ε) θ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn' := Finset.mem_Icc.mp hn
      rw [show (j - n) + (n - 1) + 1 = j by omega]
    have hC2_j : ∑ n ∈ Finset.Icc 2 j, ε ^ ((j - n) + (n - 2) + 2) *
          (collarTaylorCoeff (collarC2 X Y) (n - 2) θ * (ρ / ε) ^ (n - 2) *
            planarIteratedPartial 0 2 (bdyLayerTerm cb b f X Y (j - n)) (ρ / ε) θ) =
        ε ^ j * ∑ n ∈ Finset.Icc 2 j,
          collarTaylorCoeff (collarC2 X Y) (n - 2) θ * (ρ / ε) ^ (n - 2) *
            planarIteratedPartial 0 2 (bdyLayerTerm cb b f X Y (j - n)) (ρ / ε) θ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn' := Finset.mem_Icc.mp hn
      rw [show (j - n) + (n - 2) + 2 = j by omega]
    have hC3_j : ∑ n ∈ Finset.Icc 2 j, ε ^ ((j - n) + (n - 2) + 2) *
          (collarTaylorCoeff (collarC3 X Y) (n - 2) θ * (ρ / ε) ^ (n - 2) *
            planarPartialY (bdyLayerTerm cb b f X Y (j - n)) (ρ / ε) θ) =
        ε ^ j * ∑ n ∈ Finset.Icc 2 j,
          collarTaylorCoeff (collarC3 X Y) (n - 2) θ * (ρ / ε) ^ (n - 2) *
            planarPartialY (bdyLayerTerm cb b f X Y (j - n)) (ρ / ε) θ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn' := Finset.mem_Icc.mp hn
      rw [show (j - n) + (n - 2) + 2 = j by omega]
    rw [hB_j, hC1_j, hC2_j, hC3_j]
    have hode := bdyLayerTerm_ode_eq hcol hbf hcb hb_lo j (ρ / ε) θ
    have hfac : ε ^ j * (-planarIteratedPartial 2 0 (bdyLayerTerm cb b f X Y j) (ρ / ε) θ) +
          (ε ^ j * (collarTaylorCoeff (collarB b X Y) 0 θ *
              bdyLayerTerm cb b f X Y j (ρ / ε, θ)) +
            ε ^ j * ∑ n ∈ Finset.Icc 1 j,
              collarTaylorCoeff (collarB b X Y) n θ * (ρ / ε) ^ n *
                bdyLayerTerm cb b f X Y (j - n) (ρ / ε, θ)) +
          ε ^ j * ∑ n ∈ Finset.Icc 1 j, collarTaylorCoeff (collarC1 X Y) (n - 1) θ *
            (ρ / ε) ^ (n - 1) * planarPartialX (bdyLayerTerm cb b f X Y (j - n)) (ρ / ε) θ +
          ε ^ j * ∑ n ∈ Finset.Icc 2 j, collarTaylorCoeff (collarC2 X Y) (n - 2) θ *
            (ρ / ε) ^ (n - 2) *
            planarIteratedPartial 0 2 (bdyLayerTerm cb b f X Y (j - n)) (ρ / ε) θ +
          ε ^ j * ∑ n ∈ Finset.Icc 2 j, collarTaylorCoeff (collarC3 X Y) (n - 2) θ *
            (ρ / ε) ^ (n - 2) * planarPartialY (bdyLayerTerm cb b f X Y (j - n)) (ρ / ε) θ =
        ε ^ j * (-planarIteratedPartial 2 0 (bdyLayerTerm cb b f X Y j) (ρ / ε) θ +
          collarTaylorCoeff (collarB b X Y) 0 θ * bdyLayerTerm cb b f X Y j (ρ / ε, θ) +
          ∑ n ∈ Finset.Icc 1 j,
            collarTaylorCoeff (collarB b X Y) n θ * (ρ / ε) ^ n *
              bdyLayerTerm cb b f X Y (j - n) (ρ / ε, θ) +
          ∑ n ∈ Finset.Icc 1 j, collarTaylorCoeff (collarC1 X Y) (n - 1) θ *
            (ρ / ε) ^ (n - 1) * planarPartialX (bdyLayerTerm cb b f X Y (j - n)) (ρ / ε) θ +
          ∑ n ∈ Finset.Icc 2 j, collarTaylorCoeff (collarC2 X Y) (n - 2) θ *
            (ρ / ε) ^ (n - 2) *
            planarIteratedPartial 0 2 (bdyLayerTerm cb b f X Y (j - n)) (ρ / ε) θ +
          ∑ n ∈ Finset.Icc 2 j, collarTaylorCoeff (collarC3 X Y) (n - 2) θ *
            (ρ / ε) ^ (n - 2) * planarPartialY (bdyLayerTerm cb b f X Y (j - n)) (ρ / ε) θ) := by
      ring
    rw [hfac, hode, mul_zero]
  rw [collarOp2D_apply, h20, h10, h02, h01, hser_eq, hremB, hremC1, hremC2, hremC3]
  dsimp only [V]
  linear_combination hpoly_zero

private lemma abs_planarIteratedPartial_remSum_le {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) {b f : ℝ × ℝ → ℝ}
    (hbf : IsAnalyticReactionDiffusion2D Ω b f) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt cb) :
    ∃ K_in > 0, ∃ C_in : ℕ → ℝ, (∀ l : ℕ, 0 < C_in l) ∧
      ∀ (A : ℝ × ℝ → ℝ) (C0 γ0 : ℝ), ContDiff ℝ (⊤ : ℕ∞) A → 0 ≤ C0 → 0 ≤ γ0 →
        (∀ a b' : ℕ, ∀ ρ ∈ Icc 0 (2 * ρ₀ / 3), ∀ θ : ℝ,
          |planarIteratedPartial a b' A ρ θ| ≤ C0 * γ0 ^ (a + b') * ((a + b').factorial : ℝ)) →
        ∀ (δ u₁ u₂ : ℕ), u₁ ≤ 2 → u₂ ≤ 2 →
          ∀ {ε : ℝ}, ε ∈ Ioc (0 : ℝ) 1 → ∀ (M l m q : ℕ), m + q ≤ l →
            ∀ {ρ : ℝ}, ρ ∈ Icc 0 (2 * ρ₀ / 3) → ∀ (θ : ℝ),
              |planarIteratedPartial m q (fun p : ℝ × ℝ ↦
                ∑ k ∈ Finset.range (2 * M + 2), ε ^ (δ + u₁) *
                  collarTaylorRem A (2 * M + 2 - δ - k) p *
                  planarIteratedPartial u₁ u₂ (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ| ≤
                (max C0 1) * (max γ0 1) ^ l * C_in l * (ε⁻¹) ^ l *
                  (ε * (max γ0 1 * K_in) * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) := by
  have hchart := isBoundaryCollarChart2D_iff.mp (isAnalyticCollarExtension2D_iff.mp hcol).1
  have hρ₀ : 0 < ρ₀ := hchart.2.1
  have hX_cd := hchart.2.2.2.2.1; have hY_cd := hchart.2.2.2.2.2.1
  have hbf' := hbf
  rcases hbf' with ⟨_, _, _, _, _, _, _, _, _, _, hb_cd, hf_cd, _, _, _⟩
  obtain ⟨CU, hCU, AU, hAU, K1, hK1, K2, hK2, hU_bd⟩ :=
    exists_bdyLayerTerm_deriv_bound hcol hbf hcb hb_lo hβ_pos hβ_lt
  let AU1 : ℝ := max AU 1; let K1m : ℝ := max K1 1; let K2m : ℝ := max K2 1
  let βinv : ℝ := max (β⁻¹) 1
  let K_in : ℝ := 4 * AU1 * βinv
  let C_in : ℕ → ℝ := fun l ↦
    CU * (4 : ℝ) ^ l * (l.factorial : ℝ) * ((l + 2).factorial : ℝ) *
      K2m ^ (l + 2) * K1m ^ (l + 2) + 1
  refine ⟨K_in, by positivity, C_in, fun l ↦ by dsimp [C_in]; positivity,
    fun A C0 γ0 hA_cd hC0 hγ0 hA_bd δ u₁ u₂ hu₁ hu₂ ε hε M l m q hmq ρ hρ θ ↦ ?_⟩
  let N : ℕ := 2 * M + 2
  let C01 : ℝ := max C0 1; let γ1 : ℝ := max γ0 1
  have hC01_1 : 1 ≤ C01 := le_max_right _ _; have hγ1_1 : 1 ≤ γ1 := le_max_right _ _
  have hAU1_1 : 1 ≤ AU1 := le_max_right _ _; have hβ1_1 : 1 ≤ βinv := le_max_right _ _
  have hK1_1 : 1 ≤ K1m := le_max_right _ _; have hK2_1 : 1 ≤ K2m := le_max_right _ _
  have hε0 : 0 < ε := hε.1; have hε1 : ε ≤ 1 := hε.2
  have hinv_ge : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  have _hC01_nn : 0 ≤ C01 := le_trans zero_le_one hC01_1
  have _hγ1_nn : 0 ≤ γ1 := le_trans zero_le_one hγ1_1
  have hρ_nn : 0 ≤ ρ := hρ.1
  have hV_cd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (scaledBdyTerm cb b f X Y ε k) :=
    fun k ↦ contDiff_scaledBdyTerm hcb hb_cd hf_cd hX_cd hY_cd ε k
  have hterm_cd : ∀ k ∈ Finset.range N, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦
      ε ^ (δ + u₁) * collarTaylorRem A (N - δ - k) p *
        planarIteratedPartial u₁ u₂ (scaledBdyTerm cb b f X Y ε k) p.1 p.2) :=
    fun k _ ↦ ((contDiff_const.mul (contDiff_collarTaylorRem hA_cd (N - δ - k))).mul
      (contDiff_planarIteratedPartial (hV_cd k) u₁ u₂))
  rw [planarIteratedPartial_fun_sum (Finset.range N) hterm_cd m q ρ θ]
  have hsingle : ∀ k ∈ Finset.range N,
      |planarIteratedPartial m q (fun p : ℝ × ℝ ↦
          ε ^ (δ + u₁) * collarTaylorRem A (N - δ - k) p *
            planarIteratedPartial u₁ u₂ (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ| ≤
        (C01 * γ1 ^ l * CU * (4 : ℝ) ^ l * (l.factorial : ℝ) * ((l + 2).factorial : ℝ) *
          K2m ^ (l + 2) * K1m ^ (l + 2)) * (ε⁻¹) ^ l *
            (ε * (γ1 * (2 * AU1 * βinv)) * (N : ℝ)) ^ N := fun k hk ↦ by
    have hkN : k < N := Finset.mem_range.mp hk
    let d : ℕ := N - δ - k
    have hmul_eq : (fun p : ℝ × ℝ ↦ ε ^ (δ + u₁) * collarTaylorRem A d p *
          planarIteratedPartial u₁ u₂ (scaledBdyTerm cb b f X Y ε k) p.1 p.2) =
        fun p ↦ collarTaylorRem A d p *
          (ε ^ (δ + u₁) * planarIteratedPartial u₁ u₂ (scaledBdyTerm cb b f X Y ε k) p.1 p.2) :=
      funext fun p ↦ by ring
    have hW_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦
        ε ^ (δ + u₁) * planarIteratedPartial u₁ u₂ (scaledBdyTerm cb b f X Y ε k) p.1 p.2) :=
      contDiff_const.mul (contDiff_planarIteratedPartial (hV_cd k) u₁ u₂)
    rw [hmul_eq, planarIteratedPartial_fun_mul (contDiff_collarTaylorRem hA_cd d) hW_cd m q ρ θ]
    let B_sum : ℝ := C01 * γ1 ^ l * CU * (2 : ℝ) ^ l * (l.factorial : ℝ) *
      ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2) * (ε⁻¹) ^ l *
        (ε * (γ1 * (2 * AU1 * βinv)) * (N : ℝ)) ^ N
    have hterm_ir : ∀ i ≤ m, ∀ r ≤ q,
        |planarIteratedPartial i r (collarTaylorRem A d) ρ θ| *
          |planarIteratedPartial (m - i) (q - r) (fun p : ℝ × ℝ ↦ ε ^ (δ + u₁) *
            planarIteratedPartial u₁ u₂ (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ| ≤
          B_sum := fun i him r hrq ↦ by
      let a : ℕ := m - i; let b' : ℕ := q - r
      have hW_eq : planarIteratedPartial a b' (fun p : ℝ × ℝ ↦ ε ^ (δ + u₁) *
            planarIteratedPartial u₁ u₂ (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ =
          ε ^ (k + δ) * (ε⁻¹) ^ a *
            planarIteratedPartial (u₁ + a) (u₂ + b') (bdyLayerTerm cb b f X Y k) (ρ / ε) θ := by
        rw [planarIteratedPartial_const_mul,
          planarIteratedPartial_comp_ctc (hV_cd k) a b' u₁ u₂ ρ θ,
          planarIteratedPartial_scaledBdyTerm hcb hb_cd hf_cd hX_cd hY_cd ε k
            (u₁ + a) (u₂ + b') ρ θ,
          pow_add ε δ u₁, pow_add (ε⁻¹) u₁ a]
        have heu : ε ^ u₁ * (ε⁻¹) ^ u₁ = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hε0.ne', one_pow]
        calc ε ^ δ * ε ^ u₁ * (ε ^ k * ((ε⁻¹) ^ u₁ * (ε⁻¹) ^ a) *
              planarIteratedPartial (u₁ + a) (u₂ + b') (bdyLayerTerm cb b f X Y k) (ρ / ε) θ)
            = ε ^ k * ε ^ δ * (ε ^ u₁ * (ε⁻¹) ^ u₁) * (ε⁻¹) ^ a *
                planarIteratedPartial (u₁ + a) (u₂ + b') (bdyLayerTerm cb b f X Y k) (ρ / ε) θ :=
              by ring
          _ = ε ^ (k + δ) * (ε⁻¹) ^ a *
                planarIteratedPartial (u₁ + a) (u₂ + b') (bdyLayerTerm cb b f X Y k) (ρ / ε) θ := by
              rw [heu, pow_add]; ring
      have hU_le := hU_bd k (u₁ + a) (u₂ + b') (ρ / ε) (div_nonneg hρ_nn hε0.le) θ
      rw [show -β * (ρ / ε) = -β * ρ / ε by ring] at hU_le
      have hU_bd2 : |planarIteratedPartial (u₁ + a) (u₂ + b')
            (bdyLayerTerm cb b f X Y k) (ρ / ε) θ| ≤
          CU * AU1 ^ k * (k.factorial : ℝ) * ((l + 2).factorial : ℝ) * K2m ^ (l + 2) *
            K1m ^ (l + 2) * Real.exp (-β * ρ / ε) := by
        have hAUk : AU ^ k ≤ AU1 ^ k := pow_le_pow_left₀ hAU.le (le_max_left AU 1) k
        have hfac_u : ((u₂ + b').factorial : ℝ) ≤ ((l + 2).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega)
        have hK2p : K2 ^ (u₂ + b') ≤ K2m ^ (l + 2) :=
          (pow_le_pow_left₀ hK2.le (le_max_left K2 1) _).trans
            (pow_le_pow_right₀ hK2_1 (by omega))
        have hK1p : K1 ^ (u₁ + a) ≤ K1m ^ (l + 2) :=
          (pow_le_pow_left₀ hK1.le (le_max_left K1 1) _).trans
            (pow_le_pow_right₀ hK1_1 (by omega))
        refine hU_le.trans ?_
        gcongr
      have hW_abs : |planarIteratedPartial a b' (fun p : ℝ × ℝ ↦ ε ^ (δ + u₁) *
            planarIteratedPartial u₁ u₂ (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ| ≤
          ε ^ (k + δ) * (ε⁻¹) ^ a * (CU * AU1 ^ k * (k.factorial : ℝ) *
            ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2) * Real.exp (-β * ρ / ε)) := by
        rw [hW_eq, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hU_bd2 (by positivity)
      have hA_le := abs_planarIteratedPartial_collarTaylorRem_le hA_cd
        (show 0 ≤ 2 * ρ₀ / 3 by positivity) hC0 hγ0 (fun a' b'' ρ' hρ' ↦ hA_bd a' b'' ρ' hρ' θ)
        d i r hρ
      have h_eps_inv : (ε⁻¹) ^ m ≤ (ε⁻¹) ^ l := pow_le_pow_right₀ hinv_ge (by omega)
      have hN_fac : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := factorial_le_pow_self_ctc N
      have hAU1_N : AU1 ^ k ≤ AU1 ^ N := pow_le_pow_right₀ hAU1_1 (by omega)
      have h2γ_N : (2 : ℝ) ^ N * γ1 ^ N * AU1 ^ N * βinv ^ N = (γ1 * (2 * AU1 * βinv)) ^ N := by
        rw [mul_pow, mul_pow, mul_pow]; ring
      have hC0_le : C0 ≤ C01 := le_max_left _ _
      by_cases hid : i < d
      · have hrem := hA_le.1 hid
        have hkδd : k + δ + d = N := by dsimp [d]; omega
        have hρ_pow : ρ ^ (d - i) * Real.exp (-β * ρ / ε) ≤
            ε ^ (d - i) * (((d - i).factorial : ℝ) * (β⁻¹) ^ (d - i)) := by
          have hexp := pow_mul_exp_neg_le_ctc (d - i) hβ_pos (div_nonneg hρ_nn hε0.le)
          rw [show -β * (ρ / ε) = -β * ρ / ε by ring] at hexp
          calc ρ ^ (d - i) * Real.exp (-β * ρ / ε)
              = ε ^ (d - i) * ((ρ / ε) ^ (d - i) * Real.exp (-β * ρ / ε)) := by
                rw [div_pow]; field_simp [hε0.ne']
            _ ≤ ε ^ (d - i) * (((d - i).factorial : ℝ) * (β⁻¹) ^ (d - i)) :=
                mul_le_mul_of_nonneg_left hexp (pow_nonneg hε0.le _)
        have hβ_pow : (β⁻¹) ^ (d - i) ≤ βinv ^ N :=
          (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _).trans
            (pow_le_pow_right₀ hβ1_1 (by omega))
        have hε_pow : ε ^ (k + δ) * (ε⁻¹) ^ a * ε ^ (d - i) ≤ ε ^ N * (ε⁻¹) ^ l := by
          have heq : ε ^ (k + δ) * (ε⁻¹) ^ a * ε ^ (d - i) = ε ^ N * (ε⁻¹) ^ m := by
            have h1 : ε ^ d = ε ^ i * ε ^ (d - i) := by
              rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hid)]
            have h2 : (ε⁻¹) ^ m = (ε⁻¹) ^ i * (ε⁻¹) ^ a := by
              rw [← pow_add, show i + a = m by dsimp [a]; omega]
            have h3 : ε ^ i * (ε⁻¹) ^ i = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ hε0.ne', one_pow]
            calc ε ^ (k + δ) * (ε⁻¹) ^ a * ε ^ (d - i)
                = ε ^ (k + δ) * (ε ^ i * ε ^ (d - i)) * ((ε⁻¹) ^ i * (ε⁻¹) ^ a) := by
                  have : ε ^ i * (ε⁻¹) ^ i = 1 := h3
                  linear_combination (ε ^ (k + δ) * (ε⁻¹) ^ a * ε ^ (d - i)) * this.symm
              _ = ε ^ (k + δ + d) * (ε⁻¹) ^ m := by rw [← h1, ← h2, pow_add]; ring
              _ = ε ^ N * (ε⁻¹) ^ m := by rw [hkδd]
          rw [heq]; exact mul_le_mul_of_nonneg_left h_eps_inv (pow_nonneg hε0.le _)
        have hfac_tot : (((d + r).factorial : ℝ) / ((d - i).factorial : ℝ)) *
              ((d - i).factorial : ℝ) * (k.factorial : ℝ) ≤
            (2 : ℝ) ^ l * (2 : ℝ) ^ N * (l.factorial : ℝ) * (N.factorial : ℝ) := by
          have hne : ((d - i).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [div_mul_cancel₀ _ hne]
          have h1 := add_factorial_le_two_pow_mul_ctc d r
          have h2 : (2 : ℝ) ^ (d + r) ≤ (2 : ℝ) ^ l * (2 : ℝ) ^ N := by
            rw [pow_add (2 : ℝ) d r, mul_comm ((2 : ℝ) ^ d) ((2 : ℝ) ^ r)]
            have hdN : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ N :=
              pow_le_pow_right₀ one_le_two (by dsimp [d]; omega)
            have hrl : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ one_le_two (by omega)
            gcongr
          have h3 : (r.factorial : ℝ) ≤ (l.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (by omega)
          have h4 : (d.factorial : ℝ) * (k.factorial : ℝ) ≤ (N.factorial : ℝ) :=
            (mul_factorial_le_factorial_add_ctc d k).trans
              (by exact_mod_cast Nat.factorial_le (by omega))
          calc ((d + r).factorial : ℝ) * (k.factorial : ℝ)
              ≤ ((2 : ℝ) ^ (d + r) * (d.factorial : ℝ) * (r.factorial : ℝ)) * (k.factorial : ℝ) :=
                mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
            _ = (2 : ℝ) ^ (d + r) * (r.factorial : ℝ) * ((d.factorial : ℝ) * (k.factorial : ℝ)) :=
                by ring
            _ ≤ ((2 : ℝ) ^ l * (2 : ℝ) ^ N) * (l.factorial : ℝ) * (N.factorial : ℝ) := by gcongr
            _ = (2 : ℝ) ^ l * (2 : ℝ) ^ N * (l.factorial : ℝ) * (N.factorial : ℝ) := by ring
        have hγ_pow : γ0 ^ (d + r) ≤ γ1 ^ l * γ1 ^ N := by
          have h1 : γ0 ^ (d + r) ≤ γ1 ^ (d + r) := pow_le_pow_left₀ hγ0 (le_max_left _ _) _
          have h2 : γ1 ^ (d + r) = γ1 ^ r * γ1 ^ d := by rw [← pow_add, Nat.add_comm]
          have hr : γ1 ^ r ≤ γ1 ^ l := pow_le_pow_right₀ hγ1_1 (by omega)
          have hd : γ1 ^ d ≤ γ1 ^ N := pow_le_pow_right₀ hγ1_1 (by dsimp [d]; omega)
          exact h1.trans (h2 ▸ mul_le_mul hr hd (by positivity) (by positivity))
        calc |planarIteratedPartial i r (collarTaylorRem A d) ρ θ| *
              |planarIteratedPartial a b' (fun p : ℝ × ℝ ↦ ε ^ (δ + u₁) *
                planarIteratedPartial u₁ u₂ (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ|
            ≤ (C01 * (γ1 ^ l * γ1 ^ N) * ((d + r).factorial : ℝ) * ρ ^ (d - i) /
                ((d - i).factorial : ℝ)) *
              (ε ^ (k + δ) * (ε⁻¹) ^ a * (CU * AU1 ^ N * (k.factorial : ℝ) *
                ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2) *
                Real.exp (-β * ρ / ε))) := by
              refine mul_le_mul ?_ (hW_abs.trans ?_) (abs_nonneg _) (by positivity)
              · refine hrem.trans ?_
                have _hρd_nn : 0 ≤ ρ ^ (d - i) := pow_nonneg hρ_nn _
                gcongr
              · gcongr
          _ = (C01 * γ1 ^ l * CU * ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2)) *
                γ1 ^ N * AU1 ^ N *
                ((((d + r).factorial : ℝ) / ((d - i).factorial : ℝ)) * (k.factorial : ℝ)) *
                (ε ^ (k + δ) * (ε⁻¹) ^ a * (ρ ^ (d - i) * Real.exp (-β * ρ / ε))) := by ring
          _ ≤ (C01 * γ1 ^ l * CU * ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2)) *
                γ1 ^ N * AU1 ^ N *
                ((((d + r).factorial : ℝ) / ((d - i).factorial : ℝ)) * (k.factorial : ℝ)) *
                (ε ^ (k + δ) * (ε⁻¹) ^ a *
                  (ε ^ (d - i) * (((d - i).factorial : ℝ) * βinv ^ N))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (hρ_pow.trans (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hβ_pow (Nat.cast_nonneg _)) (pow_nonneg hε0.le _)))
                (by positivity)) (by positivity)
          _ = (C01 * γ1 ^ l * CU * ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2)) *
                γ1 ^ N * AU1 ^ N * βinv ^ N *
                ((((d + r).factorial : ℝ) / ((d - i).factorial : ℝ)) *
                  ((d - i).factorial : ℝ) * (k.factorial : ℝ)) *
                (ε ^ (k + δ) * (ε⁻¹) ^ a * ε ^ (d - i)) := by ring
          _ ≤ (C01 * γ1 ^ l * CU * ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2)) *
                γ1 ^ N * AU1 ^ N * βinv ^ N *
                ((2 : ℝ) ^ l * (2 : ℝ) ^ N * (l.factorial : ℝ) * (N.factorial : ℝ)) *
                (ε ^ N * (ε⁻¹) ^ l) := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left hfac_tot (by positivity)) hε_pow
                (by positivity) (by positivity)
          _ ≤ B_sum := by
              dsimp only [B_sum]
              calc _ = (C01 * γ1 ^ l * CU * (2 : ℝ) ^ l * (l.factorial : ℝ) *
                      ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2) * (ε⁻¹) ^ l) *
                      (ε ^ N * ((2 : ℝ) ^ N * γ1 ^ N * AU1 ^ N * βinv ^ N) * (N.factorial : ℝ)) :=
                    by ring
                _ ≤ (C01 * γ1 ^ l * CU * (2 : ℝ) ^ l * (l.factorial : ℝ) *
                      ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2) * (ε⁻¹) ^ l) *
                      (ε ^ N * (γ1 * (2 * AU1 * βinv)) ^ N * (N : ℝ) ^ N) := by
                    rw [h2γ_N]; gcongr
                _ = B_sum := by dsimp [B_sum]; rw [mul_pow, mul_pow]; ring
      · have hdi : d ≤ i := not_lt.mp hid
        have hrem := hA_le.2 hdi
        have hexp1 : Real.exp (-β * ρ / ε) ≤ 1 := Real.exp_le_one_iff.mpr (by
          rw [neg_mul, neg_div, neg_nonpos]; positivity)
        have hε_pow : ε ^ (k + δ) * (ε⁻¹) ^ a ≤ ε ^ N * (ε⁻¹) ^ l := by
          have hkδi : N ≤ k + δ + i := by dsimp [d] at hdi; omega
          have h1 : ε ^ (k + δ) * (ε⁻¹) ^ a = ε ^ (k + δ + i) * (ε⁻¹) ^ m := by
            have h2 : (ε⁻¹) ^ m = (ε⁻¹) ^ i * (ε⁻¹) ^ a := by
              rw [← pow_add, show i + a = m by dsimp [a]; omega]
            have h3 : ε ^ i * (ε⁻¹) ^ i = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ hε0.ne', one_pow]
            calc ε ^ (k + δ) * (ε⁻¹) ^ a
                = ε ^ (k + δ) * (ε ^ i * ((ε⁻¹) ^ i * (ε⁻¹) ^ a)) := by
                  have : ε ^ i * (ε⁻¹) ^ i = 1 := h3
                  linear_combination (ε ^ (k + δ) * (ε⁻¹) ^ a) * this.symm
              _ = ε ^ (k + δ + i) * (ε⁻¹) ^ m := by rw [← h2, pow_add]; ring
          have hε_N : ε ^ (k + δ + i) ≤ ε ^ N := by
            rw [show k + δ + i = N + (k + δ + i - N) by omega, pow_add]
            exact mul_le_of_le_one_right (pow_nonneg hε0.le _) (pow_le_one₀ hε0.le hε1)
          rw [h1]; exact mul_le_mul hε_N h_eps_inv (by positivity) (pow_nonneg hε0.le _)
        have hγ_pow : γ0 ^ (i + r) ≤ γ1 ^ l * γ1 ^ N := by
          have h1 : γ0 ^ (i + r) ≤ γ1 ^ l :=
            (pow_le_pow_left₀ hγ0 (le_max_left _ _) _).trans (pow_le_pow_right₀ hγ1_1 (by omega))
          have h2 : 1 ≤ γ1 ^ N := one_le_pow₀ hγ1_1
          exact h1.trans (le_mul_of_one_le_right (by positivity) h2)
        have hfac_ir : ((i + r).factorial : ℝ) ≤ (l.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega)
        have hfac_k : (k.factorial : ℝ) ≤ (N.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega)
        have h1_le_2β : (1 : ℝ) ≤ (2 : ℝ) ^ N * βinv ^ N :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ hβ1_1)
        have h1_le_2l : (1 : ℝ) ≤ (2 : ℝ) ^ l := one_le_pow₀ one_le_two
        calc |planarIteratedPartial i r (collarTaylorRem A d) ρ θ| *
              |planarIteratedPartial a b' (fun p : ℝ × ℝ ↦ ε ^ (δ + u₁) *
                planarIteratedPartial u₁ u₂ (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ|
            ≤ (C01 * (γ1 ^ l * γ1 ^ N) * (l.factorial : ℝ)) *
              (ε ^ (k + δ) * (ε⁻¹) ^ a * (CU * AU1 ^ N * (N.factorial : ℝ) *
                ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2) * 1)) := by
              refine mul_le_mul (hrem.trans ?_) (hW_abs.trans ?_) (abs_nonneg _) (by positivity)
              · gcongr
              · gcongr
          _ = (C01 * γ1 ^ l * CU * 1 * (l.factorial : ℝ) * ((l + 2).factorial : ℝ) *
                K2m ^ (l + 2) * K1m ^ (l + 2)) * (γ1 ^ N * AU1 ^ N * 1) * (N.factorial : ℝ) *
                (ε ^ (k + δ) * (ε⁻¹) ^ a) := by ring
          _ ≤ (C01 * γ1 ^ l * CU * (2 : ℝ) ^ l * (l.factorial : ℝ) * ((l + 2).factorial : ℝ) *
                K2m ^ (l + 2) * K1m ^ (l + 2)) *
                (γ1 ^ N * AU1 ^ N * ((2 : ℝ) ^ N * βinv ^ N)) *
                (N : ℝ) ^ N * (ε ^ N * (ε⁻¹) ^ l) := by
              gcongr
          _ = B_sum := by
              dsimp only [B_sum]
              calc _ = (C01 * γ1 ^ l * CU * (2 : ℝ) ^ l * (l.factorial : ℝ) *
                      ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2) * (ε⁻¹) ^ l) *
                      (ε ^ N * ((2 : ℝ) ^ N * γ1 ^ N * AU1 ^ N * βinv ^ N) * (N : ℝ) ^ N) :=
                    by ring
                _ = B_sum := by dsimp [B_sum]; rw [h2γ_N, mul_pow, mul_pow]; ring
    have hsum_bin : ∑ i ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (q + 1),
          (m.choose i : ℝ) * (q.choose r : ℝ) = (2 : ℝ) ^ (m + q) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hm_b : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) = (2 : ℝ) ^ m := by
        exact_mod_cast Nat.sum_range_choose m
      have hq_b : ∑ r ∈ Finset.range (q + 1), (q.choose r : ℝ) = (2 : ℝ) ^ q := by
        exact_mod_cast Nat.sum_range_choose q
      rw [hm_b, hq_b, pow_add]
    have h24 : (2 : ℝ) ^ l * (2 : ℝ) ^ l = (4 : ℝ) ^ l := by
      rw [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]
    calc |∑ i ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (q + 1),
            (m.choose i : ℝ) * (q.choose r : ℝ) *
              planarIteratedPartial i r (collarTaylorRem A d) ρ θ *
              planarIteratedPartial (m - i) (q - r) (fun p : ℝ × ℝ ↦ ε ^ (δ + u₁) *
                planarIteratedPartial u₁ u₂ (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ|
        ≤ ∑ i ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (q + 1),
            (m.choose i : ℝ) * (q.choose r : ℝ) *
              (|planarIteratedPartial i r (collarTaylorRem A d) ρ θ| *
                |planarIteratedPartial (m - i) (q - r) (fun p : ℝ × ℝ ↦ ε ^ (δ + u₁) *
                  planarIteratedPartial u₁ u₂ (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
          rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, mul_assoc]
      _ ≤ ∑ i ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (q + 1),
            (m.choose i : ℝ) * (q.choose r : ℝ) * B_sum := by
          refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun r hr ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (hterm_ir i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
              r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) (by positivity)
      _ = (∑ i ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (q + 1),
            (m.choose i : ℝ) * (q.choose r : ℝ)) * B_sum := by
          simp_rw [← Finset.sum_mul]
      _ = (2 : ℝ) ^ (m + q) * B_sum := by rw [hsum_bin]
      _ ≤ (2 : ℝ) ^ l * B_sum :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hmq)
            (by dsimp [B_sum]; positivity)
      _ = (C01 * γ1 ^ l * CU * (4 : ℝ) ^ l * (l.factorial : ℝ) * ((l + 2).factorial : ℝ) *
            K2m ^ (l + 2) * K1m ^ (l + 2)) * (ε⁻¹) ^ l *
            (ε * (γ1 * (2 * AU1 * βinv)) * (N : ℝ)) ^ N := by
          dsimp [B_sum]
          calc (2 : ℝ) ^ l * (C01 * γ1 ^ l * CU * (2 : ℝ) ^ l * (l.factorial : ℝ) *
                  ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2) * (ε⁻¹) ^ l *
                  (ε * (γ1 * (2 * AU1 * βinv)) * (N : ℝ)) ^ N)
              = (C01 * γ1 ^ l * CU * ((2 : ℝ) ^ l * (2 : ℝ) ^ l) * (l.factorial : ℝ) *
                  ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2)) * (ε⁻¹) ^ l *
                  (ε * (γ1 * (2 * AU1 * βinv)) * (N : ℝ)) ^ N := by ring
            _ = _ := by rw [h24]
  calc |∑ k ∈ Finset.range N, planarIteratedPartial m q (fun p : ℝ × ℝ ↦
          ε ^ (δ + u₁) * collarTaylorRem A (N - δ - k) p *
            planarIteratedPartial u₁ u₂ (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ|
      ≤ ∑ k ∈ Finset.range N, |planarIteratedPartial m q (fun p : ℝ × ℝ ↦
          ε ^ (δ + u₁) * collarTaylorRem A (N - δ - k) p *
            planarIteratedPartial u₁ u₂ (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, (C01 * γ1 ^ l * CU * (4 : ℝ) ^ l * (l.factorial : ℝ) *
          ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2)) * (ε⁻¹) ^ l *
            (ε * (γ1 * (2 * AU1 * βinv)) * (N : ℝ)) ^ N := Finset.sum_le_sum hsingle
    _ = (N : ℝ) * ((C01 * γ1 ^ l * CU * (4 : ℝ) ^ l * (l.factorial : ℝ) *
          ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2)) * (ε⁻¹) ^ l *
            (ε * (γ1 * (2 * AU1 * βinv)) * (N : ℝ)) ^ N) := by simp [Finset.sum_const]
    _ ≤ (2 : ℝ) ^ N * ((C01 * γ1 ^ l * CU * (4 : ℝ) ^ l * (l.factorial : ℝ) *
          ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2)) * (ε⁻¹) ^ l *
            (ε * (γ1 * (2 * AU1 * βinv)) * (N : ℝ)) ^ N) :=
        mul_le_mul_of_nonneg_right (nat_le_two_pow_ctc N) (by positivity)
    _ ≤ C01 * γ1 ^ l * C_in l * (ε⁻¹) ^ l * (ε * (γ1 * K_in) * (N : ℝ)) ^ N := by
        have hpow_eq : (2 : ℝ) ^ N * (ε * (γ1 * (2 * AU1 * βinv)) * (N : ℝ)) ^ N =
            (ε * (γ1 * K_in) * (N : ℝ)) ^ N := by
          dsimp only [K_in]; rw [← mul_pow]; congr 1; ring
        have hCin_le : C01 * γ1 ^ l * (CU * (4 : ℝ) ^ l * (l.factorial : ℝ) *
            ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2)) ≤ C01 * γ1 ^ l * C_in l := by
          dsimp only [C_in]
          refine mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg (le_refl _) zero_le_one)
            (by positivity)
        calc (2 : ℝ) ^ N * ((C01 * γ1 ^ l * CU * (4 : ℝ) ^ l * (l.factorial : ℝ) *
                ((l + 2).factorial : ℝ) * K2m ^ (l + 2) * K1m ^ (l + 2)) * (ε⁻¹) ^ l *
                  (ε * (γ1 * (2 * AU1 * βinv)) * (N : ℝ)) ^ N)
            = (C01 * γ1 ^ l * (CU * (4 : ℝ) ^ l * (l.factorial : ℝ) * ((l + 2).factorial : ℝ) *
                K2m ^ (l + 2) * K1m ^ (l + 2))) * (ε⁻¹) ^ l *
                ((2 : ℝ) ^ N * (ε * (γ1 * (2 * AU1 * βinv)) * (N : ℝ)) ^ N) := by ring
          _ ≤ C01 * γ1 ^ l * C_in l * (ε⁻¹) ^ l * (ε * (γ1 * K_in) * (N : ℝ)) ^ N := by
              rw [hpow_eq]; gcongr

/-- **Inner-collar curvilinear operator residual bound**: on the inner collar strip
$\rho \in [0, 2\rho_0/3]$, every mixed partial derivative of
`collarOp2D ε b X Y (bdyLayerSeries cb b f X Y ε M)` up to order $l$ is bounded by
$C_{\mathrm{in}}(l)\, \varepsilon^{-l} (\varepsilon K_{\mathrm{in}} (2M + 2))^{2M + 2}$. -/
theorem exists_collarOp2D_bdyLayerSeries_inner_bound {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ}
    {X Y χ : ℝ → ℝ} (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) {b f : ℝ × ℝ → ℝ}
    (hbf : IsAnalyticReactionDiffusion2D Ω b f) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt cb) :
    ∃ K_in > 0, ∃ C_in : ℕ → ℝ, (∀ l : ℕ, 0 < C_in l) ∧
      ∀ {ε : ℝ}, ε ∈ Ioc (0 : ℝ) 1 → ∀ (M l m q : ℕ), m + q ≤ l →
        ∀ {ρ : ℝ}, ρ ∈ Icc 0 (2 * ρ₀ / 3) → ∀ (θ : ℝ),
          |planarIteratedPartial m q
              (collarOp2D ε b X Y (bdyLayerSeries cb b f X Y ε M)) ρ θ| ≤
            C_in l * (ε⁻¹) ^ l * (ε * K_in * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) := by
  have hchart := isBoundaryCollarChart2D_iff.mp (isAnalyticCollarExtension2D_iff.mp hcol).1
  have hX_cd := hchart.2.2.2.2.1; have hY_cd := hchart.2.2.2.2.2.1
  have hbf' := hbf
  rcases hbf' with ⟨_, _, _, _, _, _, _, _, _, _, hb_cd, hf_cd, _, _, _⟩
  obtain ⟨C0, hC0, γ0, hγ0, hA_bd, _⟩ := exists_collarCoeff_factorial_bound hcol hbf hcb hb_lo
  obtain ⟨K_base, hK_base, C_base, hC_base, hrem_bd⟩ :=
    abs_planarIteratedPartial_remSum_le hcol hbf hcb hb_lo hβ_pos hβ_lt
  let K_in : ℝ := max γ0 1 * K_base
  let C_in : ℕ → ℝ := fun l ↦ 4 * (max C0 1 * (max γ0 1) ^ l * C_base l)
  refine ⟨K_in, by positivity, C_in, fun l ↦ by
      have := hC_base l; dsimp [C_in]; positivity,
    fun {ε} hε M l m q hmq {ρ} hρ θ ↦ ?_⟩
  have hε0 : 0 < ε := hε.1
  rw [collarOp2D_bdyLayerSeries_eq_rem hcol hbf hcb hb_lo hε0 M]
  have hB_cd := contDiff_collarB hb_cd hX_cd hY_cd
  have hC1_cd := contDiff_collarC1 hX_cd hY_cd
  have hC2_cd := contDiff_collarC2 hX_cd hY_cd
  have hC3_cd := contDiff_collarC3 hX_cd hY_cd
  have hV_cd := fun k ↦ contDiff_scaledBdyTerm hcb hb_cd hf_cd hX_cd hY_cd ε k
  let N := 2 * M + 2
  have hrem_cd : ∀ (A : ℝ × ℝ → ℝ) (δ u₁ u₂ : ℕ), ContDiff ℝ (⊤ : ℕ∞) A →
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range N, ε ^ (δ + u₁) *
        collarTaylorRem A (N - δ - k) p *
        planarIteratedPartial u₁ u₂ (scaledBdyTerm cb b f X Y ε k) p.1 p.2) :=
    fun A δ u₁ u₂ hA ↦ ContDiff.sum fun k _ ↦
      (contDiff_const.mul (contDiff_collarTaylorRem hA (N - δ - k))).mul
        (contDiff_planarIteratedPartial (hV_cd k) u₁ u₂)
  have hcB := hrem_cd (collarB b X Y) 0 0 0 hB_cd
  have hcC1 := hrem_cd (collarC1 X Y) 1 1 0 hC1_cd
  have hcC2 := hrem_cd (collarC2 X Y) 2 0 2 hC2_cd
  have hcC3 := hrem_cd (collarC3 X Y) 2 0 1 hC3_cd
  have heq_f : (fun p : ℝ × ℝ ↦
      (∑ k ∈ Finset.range N, collarTaylorRem (collarB b X Y) (N - k) p *
        scaledBdyTerm cb b f X Y ε k p) +
      (∑ k ∈ Finset.range N, ε ^ 2 * collarTaylorRem (collarC1 X Y) (N - 1 - k) p *
        planarPartialX (scaledBdyTerm cb b f X Y ε k) p.1 p.2) +
      (∑ k ∈ Finset.range N, ε ^ 2 * collarTaylorRem (collarC2 X Y) (N - 2 - k) p *
        planarIteratedPartial 0 2 (scaledBdyTerm cb b f X Y ε k) p.1 p.2) +
      (∑ k ∈ Finset.range N, ε ^ 2 * collarTaylorRem (collarC3 X Y) (N - 2 - k) p *
        planarPartialY (scaledBdyTerm cb b f X Y ε k) p.1 p.2)) =
      fun p : ℝ × ℝ ↦
        (∑ k ∈ Finset.range N, ε ^ (0 + 0) * collarTaylorRem (collarB b X Y) (N - 0 - k) p *
          planarIteratedPartial 0 0 (scaledBdyTerm cb b f X Y ε k) p.1 p.2) +
        (∑ k ∈ Finset.range N, ε ^ (1 + 1) * collarTaylorRem (collarC1 X Y) (N - 1 - k) p *
          planarIteratedPartial 1 0 (scaledBdyTerm cb b f X Y ε k) p.1 p.2) +
        (∑ k ∈ Finset.range N, ε ^ (2 + 0) * collarTaylorRem (collarC2 X Y) (N - 2 - k) p *
          planarIteratedPartial 0 2 (scaledBdyTerm cb b f X Y ε k) p.1 p.2) +
        (∑ k ∈ Finset.range N, ε ^ (2 + 0) * collarTaylorRem (collarC3 X Y) (N - 2 - k) p *
          planarIteratedPartial 0 1 (scaledBdyTerm cb b f X Y ε k) p.1 p.2) := by
    ext p
    simp only [pow_zero, one_mul, Nat.sub_zero, planarIteratedPartial_zero_zero,
      planarIteratedPartial_one_zero, planarIteratedPartial_zero_one, Nat.add_zero]
  rw [heq_f, planarIteratedPartial_fun_add ((hcB.add hcC1).add hcC2) hcC3 m q ρ θ,
    planarIteratedPartial_fun_add (hcB.add hcC1) hcC2 m q ρ θ,
    planarIteratedPartial_fun_add hcB hcC1 m q ρ θ]
  have hb0 := hrem_bd (collarB b X Y) C0 γ0 hB_cd hC0.le hγ0.le
    (fun a b' ρ' hρ' θ' ↦ (hA_bd a b' ρ' hρ' θ').1) 0 0 0 (by omega) (by omega) hε M l m q hmq hρ θ
  have hb1 := hrem_bd (collarC1 X Y) C0 γ0 hC1_cd hC0.le hγ0.le
    (fun a b' ρ' hρ' θ' ↦ (hA_bd a b' ρ' hρ' θ').2.1) 1 1 0 (by omega) (by omega)
    hε M l m q hmq hρ θ
  have hb2 := hrem_bd (collarC2 X Y) C0 γ0 hC2_cd hC0.le hγ0.le
    (fun a b' ρ' hρ' θ' ↦ (hA_bd a b' ρ' hρ' θ').2.2.1) 2 0 2 (by omega) (by omega)
    hε M l m q hmq hρ θ
  have hb3 := hrem_bd (collarC3 X Y) C0 γ0 hC3_cd hC0.le hγ0.le
    (fun a b' ρ' hρ' θ' ↦ (hA_bd a b' ρ' hρ' θ').2.2.2) 2 0 1 (by omega) (by omega)
    hε M l m q hmq hρ θ
  calc |planarIteratedPartial m q (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range N, ε ^ (0 + 0) *
          collarTaylorRem (collarB b X Y) (N - 0 - k) p *
          planarIteratedPartial 0 0 (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ +
        planarIteratedPartial m q (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range N, ε ^ (1 + 1) *
          collarTaylorRem (collarC1 X Y) (N - 1 - k) p *
          planarIteratedPartial 1 0 (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ +
        planarIteratedPartial m q (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range N, ε ^ (2 + 0) *
          collarTaylorRem (collarC2 X Y) (N - 2 - k) p *
          planarIteratedPartial 0 2 (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ +
        planarIteratedPartial m q (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range N, ε ^ (2 + 0) *
          collarTaylorRem (collarC3 X Y) (N - 2 - k) p *
          planarIteratedPartial 0 1 (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ|
      ≤ 4 * (max C0 1 * (max γ0 1) ^ l * C_base l * (ε⁻¹) ^ l *
          (ε * (max γ0 1 * K_base) * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2)) := by
        linarith [abs_add_le
          (planarIteratedPartial m q (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range N, ε ^ (0 + 0) *
            collarTaylorRem (collarB b X Y) (N - 0 - k) p *
            planarIteratedPartial 0 0 (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ +
          planarIteratedPartial m q (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range N, ε ^ (1 + 1) *
            collarTaylorRem (collarC1 X Y) (N - 1 - k) p *
            planarIteratedPartial 1 0 (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ +
          planarIteratedPartial m q (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range N, ε ^ (2 + 0) *
            collarTaylorRem (collarC2 X Y) (N - 2 - k) p *
            planarIteratedPartial 0 2 (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ)
          (planarIteratedPartial m q (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range N, ε ^ (2 + 0) *
            collarTaylorRem (collarC3 X Y) (N - 2 - k) p *
            planarIteratedPartial 0 1 (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ),
          abs_add_le
          (planarIteratedPartial m q (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range N, ε ^ (0 + 0) *
            collarTaylorRem (collarB b X Y) (N - 0 - k) p *
            planarIteratedPartial 0 0 (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ +
          planarIteratedPartial m q (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range N, ε ^ (1 + 1) *
            collarTaylorRem (collarC1 X Y) (N - 1 - k) p *
            planarIteratedPartial 1 0 (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ)
          (planarIteratedPartial m q (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range N, ε ^ (2 + 0) *
            collarTaylorRem (collarC2 X Y) (N - 2 - k) p *
            planarIteratedPartial 0 2 (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ),
          abs_add_le
          (planarIteratedPartial m q (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range N, ε ^ (0 + 0) *
            collarTaylorRem (collarB b X Y) (N - 0 - k) p *
            planarIteratedPartial 0 0 (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ)
          (planarIteratedPartial m q (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range N, ε ^ (1 + 1) *
            collarTaylorRem (collarC1 X Y) (N - 1 - k) p *
            planarIteratedPartial 1 0 (scaledBdyTerm cb b f X Y ε k) p.1 p.2) ρ θ),
          hb0, hb1, hb2, hb3]
    _ = C_in l * (ε⁻¹) ^ l * (ε * K_in * ((2 * M + 2 : ℕ) : ℝ)) ^ (2 * M + 2) := by
        dsimp [C_in, K_in]; ring

end InnerCancellation

end PaperLib.SingularReactionDiffusion

end
