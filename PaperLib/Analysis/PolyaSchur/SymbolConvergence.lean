module

public import PaperLib.Analysis.PolyaSchur.SymbolPolydisc

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Transcendental Symbol Convergence for Hyperbolicity Preservers Above Rank Two

This module completes the analytic necessity half of Borcea–Brändén's univariate characterization
theorem (Borcea–Brändén 2009, Theorem 5): if `S : ℝ[X] →ₗ[ℝ] ℝ[X]` is nonzero and there exists a
strictly increasing sequence `idx : ℕ → ℕ` along which every rescaled approximate symbol
`approxSymbolPoly S (idx m)` belongs to `IsRealStableBivariate`, then `S` has an everywhere
convergent formal symbol `HasConvergentSymbol S` and `symbolFun S ∈ realStableBivariateClosure`.

Combining the compact polydisc anchor from `PaperLib.Analysis.PolyaSchur.SymbolPolydisc` with
complex half-plane root-product estimates, Cauchy derivative bounds, and a diagonal maximum-modulus
circle bridge yields uniform bounds on every compact bi-disc in `ℂ²`. Cauchy's integral estimates in
`w` then bound `‖(S (X ^ k)).aeval z‖ / k!` geometrically and prove uniform convergence on compacta
of `approxSymbolPoly S (idx m)` to `symbolFun S`.

## Main declarations

* `Polynomial.hasConvergentSymbol_and_mem_closure_of_approxSymbolPoly`:
  if `S ≠ 0`, `StrictMono idx`, and `∀ m, IsRealStableBivariate (approxSymbolPoly S (idx m))`, then
  `HasConvergentSymbol S ∧ symbolFun S ∈ realStableBivariateClosure`.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Polynomial

/-! ### Section 1: Elementary complex root-factor inequalities -/

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  nlinarith

private lemma real_one_add_le_exp (u : ℝ) : 1 + u ≤ Real.exp u := by
  linarith [Real.add_one_le_exp u]

private lemma complex_norm_one_add_sq_le_exp (u : ℂ) :
    ‖(1 : ℂ) + u‖ ^ 2 ≤ Real.exp (2 * u.re + ‖u‖ ^ 2) := by
  have hid : ‖(1 : ℂ) + u‖ ^ 2 = 1 + (2 * u.re + ‖u‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
      Complex.one_im, zero_add]
    ring
  rw [hid]
  exact real_one_add_le_exp _

private lemma complex_inv_norm_one_add_sq_le_exp {γ δ : ℂ} {R : ℝ} (hR1 : 1 ≤ R) (hδ : ‖δ‖ ≤ R)
    (hγ_le : ‖γ‖ ≤ ‖(1 : ℂ) + γ * δ‖) :
    (‖(1 : ℂ) + γ * δ‖ ^ 2)⁻¹ ≤
      Real.exp (-2 * (γ * δ).re + (8 + 256 * R ^ 2) * ‖γ * δ‖ ^ 2) := by
  set u : ℂ := γ * δ
  have hre_abs : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
  have hre_bounds := abs_le.mp hre_abs
  by_cases hu : ‖u‖ ≤ 1 / 4
  · have hnorm1 : 0 < ‖(1 : ℂ) + u‖ := by
      have htri : 1 - ‖u‖ ≤ ‖(1 : ℂ) + u‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) (-u)
      linarith
    have hid : ‖(1 : ℂ) + u‖ ^ 2 = 1 + 2 * u.re + ‖u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, zero_add]
      ring
    have hprod : 1 ≤ (1 + 2 * u.re + ‖u‖ ^ 2) * (1 - 2 * u.re + 8 * ‖u‖ ^ 2) := by
      have h1 : u.re ^ 2 ≤ ‖u‖ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg u)])
      have h2 : -(1 / 4 : ℝ) * ‖u‖ ^ 2 ≤ u.re * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖u‖)
      nlinarith [sq_nonneg (‖u‖ ^ 2), sq_nonneg ‖u‖]
    have hinv_le : (‖(1 : ℂ) + u‖ ^ 2)⁻¹ ≤ 1 - 2 * u.re + 8 * ‖u‖ ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (pow_pos hnorm1 2), mul_comm, hid]
      exact hprod
    have hmore : 1 - 2 * u.re + 8 * ‖u‖ ^ 2 ≤
        1 + (-2 * u.re + (8 + 256 * R ^ 2) * ‖u‖ ^ 2) := by
      nlinarith [sq_nonneg R, sq_nonneg ‖u‖]
    exact (hinv_le.trans hmore).trans (real_one_add_le_exp _)
  · push Not at hu
    have hR_pos : 0 < R := by linarith
    have hγ_gt : 1 / (4 * R) < ‖γ‖ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / 4 < ‖γ‖ * ‖δ‖ := by simpa [u, norm_mul] using hu
      have h2 : ‖γ‖ * ‖δ‖ ≤ ‖γ‖ * R := mul_le_mul_of_nonneg_left hδ (norm_nonneg γ)
      linarith
    have h1u_gt : 1 / (4 * R) < ‖(1 : ℂ) + u‖ := hγ_gt.trans_le hγ_le
    have hinv_le : (‖(1 : ℂ) + u‖ ^ 2)⁻¹ ≤ 16 * R ^ 2 := by
      have hsq : (1 / (4 * R)) ^ 2 < ‖(1 : ℂ) + u‖ ^ 2 :=
        pow_lt_pow_left₀ h1u_gt (by positivity) two_ne_zero
      have hpos1 : 0 < (1 / (4 * R)) ^ 2 := by positivity
      rw [inv_eq_one_div, div_le_iff₀ (lt_trans hpos1 hsq)]
      have hrew : (16 * R ^ 2) * (1 / (4 * R)) ^ 2 = 1 := by
        field_simp [hR_pos.ne']
        ring
      rw [← hrew]
      exact mul_le_mul_of_nonneg_left hsq.le (by positivity)
    have hu_sq : 1 / 16 < ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    have hlin_nonneg : 0 ≤ -2 * u.re + 8 * ‖u‖ ^ 2 := by nlinarith
    have h256 : 16 * R ^ 2 ≤ 256 * R ^ 2 * ‖u‖ ^ 2 := by nlinarith [sq_nonneg R]
    have harg : 16 * R ^ 2 ≤ 1 + (-2 * u.re + (8 + 256 * R ^ 2) * ‖u‖ ^ 2) := by linarith
    exact (hinv_le.trans harg).trans (real_one_add_le_exp _)

/-! ### Section 2: Complex half-plane root-product extension to compact bi-discs -/

private lemma eval_div_eval_eq_prod_roots {f : ℂ[X]} (hf : f.IsHalfPlaneStable)
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) (z : ℂ) :
    f.eval z / f.eval z₀ =
      (f.roots.map fun r : ℂ ↦ (1 : ℂ) + (z₀ - r)⁻¹ * (z - z₀)).prod := by
  have hne₀ : f.eval z₀ ≠ 0 := hf.eval_ne_zero hz₀
  have hzr_ne : ∀ r ∈ f.roots, z₀ - r ≠ 0 := fun r hr h0 ↦ by
    rw [sub_eq_zero.mp h0] at hne₀
    exact hne₀ (isRoot_of_mem_roots hr)
  have hsplit : f = C f.leadingCoeff * (f.roots.map (X - C ·)).prod :=
    (IsAlgClosed.splits f).eq_prod_roots
  have hev_prod : ∀ (s : Multiset ℂ) (u : ℂ), ((s.map (X - C ·)).prod).eval u =
      (s.map fun r ↦ u - r).prod := fun s u ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, ih]
      simp
  have hprod_div : ∀ s : Multiset ℂ, (∀ r ∈ s, z₀ - r ≠ 0) →
      (s.map fun r ↦ z - r).prod / (s.map fun r ↦ z₀ - r).prod =
        (s.map fun r ↦ (1 : ℂ) + (z₀ - r)⁻¹ * (z - z₀)).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      have ha : z₀ - a ≠ 0 := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ r ∈ s, z₀ - r ≠ 0 := fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
      have hterm : (z - a) / (z₀ - a) = (1 : ℂ) + (z₀ - a)⁻¹ * (z - z₀) := by
        field_simp [ha]; ring
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        mul_div_mul_comm, hterm, ih hs']
      simp only [Multiset.map_cons, Multiset.prod_cons]
  conv_lhs => rw [hsplit]
  rw [eval_mul, eval_mul, eval_C, eval_C,
    mul_div_mul_left _ _ (leadingCoeff_ne_zero.mpr hf.ne_zero),
    hev_prod, hev_prod, hprod_div f.roots hzr_ne]

private lemma sum_norm_sq_inv_roots_le {f : ℂ[X]} (hf : f.IsHalfPlaneStable)
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    (f.roots.map fun r : ℂ ↦ ‖(z₀ - r)⁻¹‖ ^ 2).sum ≤
      ‖f.derivative.eval z₀ / f.eval z₀‖ / z₀.im := by
  have hterm : ∀ r ∈ f.roots, ‖(z₀ - r)⁻¹‖ ^ 2 ≤ (-((z₀ - r)⁻¹).im) / z₀.im := by
    intro r hr
    have hrim : r.im ≤ 0 := hf.im_le_zero_of_mem_roots hr
    have hzim : z₀.im ≤ (z₀ - r).im := by rw [Complex.sub_im]; linarith
    have hne : z₀ - r ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.im h0; simp at this; linarith
    have hnsq_pos : 0 < Complex.normSq (z₀ - r) := Complex.normSq_pos.mpr hne
    have him_eq : -((z₀ - r)⁻¹).im = (z₀ - r).im / Complex.normSq (z₀ - r) := by
      rw [Complex.inv_im]; ring
    rw [norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, him_eq,
      div_div, inv_eq_one_div, div_le_div_iff₀ hnsq_pos (mul_pos hnsq_pos hz₀)]
    nlinarith
  have hsum_im : ∀ s : Multiset ℂ,
      (∀ r ∈ s, ‖(z₀ - r)⁻¹‖ ^ 2 ≤ (-((z₀ - r)⁻¹).im) / z₀.im) →
        (s.map fun r : ℂ ↦ ‖(z₀ - r)⁻¹‖ ^ 2).sum ≤
          (-((s.map fun r : ℂ ↦ (z₀ - r)⁻¹).sum).im) / z₀.im := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_im, neg_add, add_div]
      exact add_le_add (hs a (Multiset.mem_cons_self a s))
        (ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr))
  refine (hsum_im f.roots hterm).trans ?_
  rw [← hf.eval_derivative_div_eval_eq_sum_roots hz₀]
  refine div_le_div_of_nonneg_right ?_ hz₀.le
  exact (neg_le_abs _).trans (Complex.abs_im_le_norm _)

private lemma norm_eval_le_of_isHalfPlaneStable {f : ℂ[X]} (hf : f.IsHalfPlaneStable)
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) {L : ℝ} (hL : ‖f.derivative.eval z₀ / f.eval z₀‖ ≤ L)
    (z : ℂ) :
    ‖f.eval z‖ ≤ ‖f.eval z₀‖ * Real.exp (L * ‖z - z₀‖ + L * ‖z - z₀‖ ^ 2 / (2 * z₀.im)) := by
  have hne₀ : f.eval z₀ ≠ 0 := hf.eval_ne_zero hz₀
  set δ : ℂ := z - z₀
  set Γ : Multiset ℂ := f.roots.map fun r : ℂ ↦ (z₀ - r)⁻¹
  have hquot : ‖f.eval z / f.eval z₀‖ ^ 2 ≤
      Real.exp ((Γ.map fun γ : ℂ ↦ 2 * (γ * δ).re + ‖γ * δ‖ ^ 2).sum) := by
    rw [eval_div_eval_eq_prod_roots hf hz₀ z]
    have hmap : (f.roots.map fun r : ℂ ↦ (1 : ℂ) + (z₀ - r)⁻¹ * δ) =
        Γ.map fun γ : ℂ ↦ (1 : ℂ) + γ * δ := by simp [Γ]
    rw [hmap]
    clear hmap
    induction Γ using Multiset.induction_on with
    | empty => simp
    | cons γ s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
        norm_mul, mul_pow, Real.exp_add]
      exact mul_le_mul (complex_norm_one_add_sq_le_exp (γ * δ)) ih
        (by positivity) (by positivity)
  have hsum_eq : (Γ.map fun γ : ℂ ↦ 2 * (γ * δ).re + ‖γ * δ‖ ^ 2).sum =
      2 * (Γ.sum * δ).re + (Γ.map fun γ : ℂ ↦ ‖γ‖ ^ 2).sum * ‖δ‖ ^ 2 := by
    clear hquot
    induction Γ using Multiset.induction_on with
    | empty => simp
    | cons γ s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons, Multiset.map_cons,
        Multiset.sum_cons]
      simp only [add_mul, Complex.add_re, norm_mul, mul_pow]
      ring
  have hΓ_sum : Γ.sum = f.derivative.eval z₀ / f.eval z₀ :=
    (hf.eval_derivative_div_eval_eq_sum_roots hz₀).symm
  have hΓ_sq : (Γ.map fun γ : ℂ ↦ ‖γ‖ ^ 2).sum ≤ L / z₀.im := by
    have h1 : (Γ.map fun γ : ℂ ↦ ‖γ‖ ^ 2).sum ≤ ‖f.derivative.eval z₀ / f.eval z₀‖ / z₀.im := by
      simpa [Γ, Multiset.map_map] using sum_norm_sq_inv_roots_le hf hz₀
    exact h1.trans (div_le_div_of_nonneg_right hL hz₀.le)
  have hre_le : (Γ.sum * δ).re ≤ L * ‖δ‖ := by
    calc
      (Γ.sum * δ).re ≤ ‖Γ.sum * δ‖ := Complex.re_le_norm _
      _ = ‖f.derivative.eval z₀ / f.eval z₀‖ * ‖δ‖ := by rw [norm_mul, hΓ_sum]
      _ ≤ L * ‖δ‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg δ)
  have hquad_le : (Γ.map fun γ : ℂ ↦ ‖γ‖ ^ 2).sum * ‖δ‖ ^ 2 ≤ (L / z₀.im) * ‖δ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hΓ_sq (sq_nonneg ‖δ‖)
  have hexp_le : ‖f.eval z / f.eval z₀‖ ^ 2 ≤
      (Real.exp (L * ‖δ‖ + L * ‖δ‖ ^ 2 / (2 * z₀.im))) ^ 2 := by
    rw [sq (Real.exp _), ← Real.exp_add, ← two_mul]
    refine hquot.trans (Real.exp_le_exp.mpr ?_)
    rw [hsum_eq]
    have h1 : 2 * (L * ‖δ‖ + L * ‖δ‖ ^ 2 / (2 * z₀.im)) =
        2 * (L * ‖δ‖) + (L / z₀.im) * ‖δ‖ ^ 2 := by
      field_simp [hz₀.ne']
    linarith
  have hdiv_le : ‖f.eval z‖ / ‖f.eval z₀‖ ≤
      Real.exp (L * ‖δ‖ + L * ‖δ‖ ^ 2 / (2 * z₀.im)) := by
    rw [← norm_div]
    exact le_of_sq_le_sq_nonneg (Real.exp_pos _).le hexp_le
  rwa [div_le_iff₀ (norm_pos_iff.mpr hne₀), mul_comm _ ‖f.eval z₀‖] at hdiv_le

private lemma norm_eval_ge_of_isHalfPlaneStable {f : ℂ[X]} (hf : f.IsHalfPlaneStable)
    {z₀ z : ℂ} (hz₀ : 1 ≤ z₀.im) (hz : 1 ≤ z.im) {R L : ℝ} (hR1 : 1 ≤ R)
    (hδR : ‖z - z₀‖ ≤ R) (hL : ‖f.derivative.eval z₀ / f.eval z₀‖ ≤ L) :
    ‖f.eval z₀‖ * Real.exp (-(L * R + (4 + 128 * R ^ 2) * R ^ 2 * L)) ≤ ‖f.eval z‖ := by
  have hz₀_pos : 0 < z₀.im := by linarith
  have hz_pos : 0 < z.im := by linarith
  have hL_nn : 0 ≤ L := (norm_nonneg _).trans hL
  have hnez : f.eval z ≠ 0 := hf.eval_ne_zero hz_pos
  have hne₀ : f.eval z₀ ≠ 0 := hf.eval_ne_zero hz₀_pos
  set δ : ℂ := z - z₀
  have hterm : ∀ r ∈ f.roots, ‖(z₀ - r)⁻¹‖ ≤ ‖(1 : ℂ) + (z₀ - r)⁻¹ * δ‖ := by
    intro r hr
    have hzr0_ne : z₀ - r ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.im h0; simp at this
      linarith [hf.im_le_zero_of_mem_roots hr]
    have hid : (1 : ℂ) + (z₀ - r)⁻¹ * δ = (z - r) * (z₀ - r)⁻¹ := by
      dsimp [δ]; field_simp [hzr0_ne]; ring
    have hzr_ge1 : 1 ≤ ‖z - r‖ := by
      have him : 1 ≤ (z - r).im := by
        rw [Complex.sub_im]; linarith [hf.im_le_zero_of_mem_roots hr]
      exact him.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    rw [hid, norm_mul]
    calc
      ‖(z₀ - r)⁻¹‖ = 1 * ‖(z₀ - r)⁻¹‖ := (one_mul _).symm
      _ ≤ ‖z - r‖ * ‖(z₀ - r)⁻¹‖ := mul_le_mul_of_nonneg_right hzr_ge1 (norm_nonneg _)
  have hprod_inv : (‖f.eval z / f.eval z₀‖ ^ 2)⁻¹ ≤
      Real.exp ((f.roots.map fun r : ℂ ↦
        -2 * ((z₀ - r)⁻¹ * δ).re + (8 + 256 * R ^ 2) * ‖(z₀ - r)⁻¹ * δ‖ ^ 2).sum) := by
    rw [eval_div_eval_eq_prod_roots hf hz₀_pos z]
    revert hterm
    induction f.roots using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
        norm_mul, mul_pow, mul_inv, Real.exp_add]
      exact mul_le_mul
        (complex_inv_norm_one_add_sq_le_exp hR1 hδR (hs a (Multiset.mem_cons_self a s)))
        (ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr))
        (by positivity) (by positivity)
  set Γ : Multiset ℂ := f.roots.map fun r : ℂ ↦ (z₀ - r)⁻¹
  have hsum_eq : (f.roots.map fun r : ℂ ↦
      -2 * ((z₀ - r)⁻¹ * δ).re + (8 + 256 * R ^ 2) * ‖(z₀ - r)⁻¹ * δ‖ ^ 2).sum =
      -2 * (Γ.sum * δ).re + (8 + 256 * R ^ 2) * ‖δ‖ ^ 2 * (Γ.map fun γ : ℂ ↦ ‖γ‖ ^ 2).sum := by
    have hmap : (f.roots.map fun r : ℂ ↦
        -2 * ((z₀ - r)⁻¹ * δ).re + (8 + 256 * R ^ 2) * ‖(z₀ - r)⁻¹ * δ‖ ^ 2) =
        Γ.map fun γ : ℂ ↦ -2 * (γ * δ).re + (8 + 256 * R ^ 2) * ‖γ * δ‖ ^ 2 := by
      simp [Γ]
    rw [hmap]
    clear hmap hprod_inv hterm
    induction Γ using Multiset.induction_on with
    | empty => simp
    | cons γ s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons, Multiset.map_cons,
        Multiset.sum_cons]
      simp only [add_mul, Complex.add_re, norm_mul, mul_pow]
      ring
  have hΓ_sum : Γ.sum = f.derivative.eval z₀ / f.eval z₀ :=
    (hf.eval_derivative_div_eval_eq_sum_roots hz₀_pos).symm
  have hΓ_sq : (Γ.map fun γ : ℂ ↦ ‖γ‖ ^ 2).sum ≤ L := by
    have h1 : (Γ.map fun γ : ℂ ↦ ‖γ‖ ^ 2).sum ≤ ‖f.derivative.eval z₀ / f.eval z₀‖ / z₀.im := by
      simpa [Γ, Multiset.map_map] using sum_norm_sq_inv_roots_le hf hz₀_pos
    exact (h1.trans (div_le_div_of_nonneg_right hL hz₀_pos.le)).trans (div_le_self hL_nn hz₀)
  have hre_ge : -2 * (Γ.sum * δ).re ≤ 2 * L * R := by
    have h1 : |(Γ.sum * δ).re| ≤ L * R := by
      calc
        |(Γ.sum * δ).re| ≤ ‖Γ.sum * δ‖ := Complex.abs_re_le_norm _
        _ = ‖f.derivative.eval z₀ / f.eval z₀‖ * ‖δ‖ := by rw [norm_mul, hΓ_sum]
        _ ≤ L * R := mul_le_mul hL hδR (norm_nonneg δ) hL_nn
    linarith [(abs_le.mp h1).1]
  have hquad_le : (8 + 256 * R ^ 2) * ‖δ‖ ^ 2 * (Γ.map fun γ : ℂ ↦ ‖γ‖ ^ 2).sum ≤
      (8 + 256 * R ^ 2) * R ^ 2 * L := by
    have hd2 : ‖δ‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg δ) hδR 2
    have hnn : 0 ≤ (Γ.map fun γ : ℂ ↦ ‖γ‖ ^ 2).sum :=
      Multiset.sum_nonneg fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨γ, -, rfl⟩; positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd2 (by positivity)) hΓ_sq hnn (by positivity)
  have hexp_inv : (‖f.eval z / f.eval z₀‖ ^ 2)⁻¹ ≤
      (Real.exp (L * R + (4 + 128 * R ^ 2) * R ^ 2 * L)) ^ 2 := by
    rw [sq (Real.exp _), ← Real.exp_add, ← two_mul]
    refine hprod_inv.trans (Real.exp_le_exp.mpr ?_)
    rw [hsum_eq]
    linarith
  have hquot_pos : 0 < ‖f.eval z / f.eval z₀‖ := norm_pos_iff.mpr (div_ne_zero hnez hne₀)
  have hsq_ge : (Real.exp (-(L * R + (4 + 128 * R ^ 2) * R ^ 2 * L))) ^ 2 ≤
      ‖f.eval z / f.eval z₀‖ ^ 2 := by
    rw [Real.exp_neg, inv_pow]
    exact (inv_le_comm₀ (pow_pos hquot_pos 2) (by positivity)).mp hexp_inv
  have hge_div : Real.exp (-(L * R + (4 + 128 * R ^ 2) * R ^ 2 * L)) ≤
      ‖f.eval z‖ / ‖f.eval z₀‖ := by
    rw [← norm_div]
    exact le_of_sq_le_sq_nonneg hquot_pos.le hsq_ge
  rwa [le_div_iff₀ (norm_pos_iff.mpr hne₀), mul_comm] at hge_div

private lemma poly_sliceZ_eval (Q : MvPolynomial (Fin 2) ℝ) (z w : ℂ) :
    ((MvPolynomial.aeval ![X, C w] (MvPolynomial.map (algebraMap ℝ ℂ) Q) : ℂ[X]).eval z) =
      MvPolynomial.aeval ![z, w] Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, eval_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.map_X, map_mul, eval_mul, map_mul, hp]
    fin_cases i <;> simp

private lemma poly_sliceW_eval (Q : MvPolynomial (Fin 2) ℝ) (z w : ℂ) :
    ((MvPolynomial.aeval ![C z, X] (MvPolynomial.map (algebraMap ℝ ℂ) Q) : ℂ[X]).eval w) =
      MvPolynomial.aeval ![z, w] Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, eval_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.map_X, map_mul, eval_mul, map_mul, hp]
    fin_cases i <;> simp

private lemma aeval_conj_bivariate (P : MvPolynomial (Fin 2) ℝ) (z w : ℂ) :
    MvPolynomial.aeval ![starRingEnd ℂ z, starRingEnd ℂ w] P =
      starRingEnd ℂ (MvPolynomial.aeval ![z, w] P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    fin_cases i <;> simp

private lemma cauchy_logDeriv_bound {f : ℂ[X]} {z₀ : ℂ} {ρ c M : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hf0 : c ≤ ‖f.eval z₀‖)
    (hball : ∀ z ∈ Metric.closedBall z₀ ρ, ‖f.eval z‖ ≤ M) :
    ‖f.derivative.eval z₀ / f.eval z₀‖ ≤ (2 * M / ρ) / c := by
  have hr : 0 < ρ / 2 := half_pos hρ
  have hsphere : ∀ z ∈ Metric.sphere z₀ (ρ / 2), ‖f.eval z‖ ≤ M := fun z hz ↦
    hball z (Metric.closedBall_subset_closedBall (by linarith)
      (Metric.sphere_subset_closedBall hz))
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 hr
    f.differentiable.diffContOnCl hsphere
  rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one, f.deriv] at hcauchy
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg (f.eval z₀)).trans (hball z₀ (Metric.mem_closedBall_self hρ.le))
  have hrew : M / (ρ / 2) = 2 * M / ρ := by ring
  rw [hrew] at hcauchy
  rw [norm_div]
  exact div_le_div₀ (by positivity) hcauchy hc hf0

private noncomputable def stripUpperBound (ρ₀ c₁ M₂ R₁ : ℝ) : ℝ :=
  let L₁ := (2 * M₂ / ρ₀) / c₁
  let c₂ := c₁ * Real.exp (-(L₁ * R₁ + (4 + 128 * R₁ ^ 2) * R₁ ^ 2 * L₁))
  let M₃ := M₂ * Real.exp (L₁ * R₁ + L₁ * R₁ ^ 2)
  let L₂ := (2 * M₃ / ρ₀) / c₂
  M₃ * Real.exp (L₂ * R₁ + L₂ * R₁ ^ 2 / 2)

private lemma stripUpperBound_nonneg {ρ₀ c₁ M₂ R₁ : ℝ} (hM₂ : 0 ≤ M₂) :
    0 ≤ stripUpperBound ρ₀ c₁ M₂ R₁ := by
  dsimp [stripUpperBound]
  exact mul_nonneg (mul_nonneg hM₂ (Real.exp_pos _).le) (Real.exp_pos _).le

private lemma norm_aeval_le_of_abs_im_first_ge_one {P : MvPolynomial (Fin 2) ℝ}
    (hP : IsRealStableBivariate P) {x₀ y₀ ρ₀ c₁ M₂ : ℝ}
    (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1 / 8) (hc₁ : 0 < c₁) (hM₂_ge : c₁ ≤ M₂)
    (hpoly : ∀ z ∈ Metric.closedBall ((x₀ : ℂ) + Complex.I) ρ₀,
      ∀ w ∈ Metric.closedBall ((y₀ : ℂ) + Complex.I) ρ₀,
        c₁ ≤ ‖MvPolynomial.aeval ![z, w] P‖ ∧ ‖MvPolynomial.aeval ![z, w] P‖ ≤ M₂)
    {R_in : ℝ} (hR_in : 0 ≤ R_in) {z w : ℂ}
    (hz_im : 1 ≤ |z.im|) (hz_norm : ‖z‖ ≤ R_in + 4) (hw_norm : ‖w‖ ≤ R_in + 4) :
    ‖MvPolynomial.aeval ![z, w] P‖ ≤
      stripUpperBound ρ₀ c₁ M₂ (R_in + |x₀| + |y₀| + 10) := by
  set z₁ : ℂ := (x₀ : ℂ) + Complex.I
  set z₂ : ℂ := (y₀ : ℂ) + Complex.I
  set R₁ : ℝ := R_in + |x₀| + |y₀| + 10
  have hR₁_ge1 : 1 ≤ R₁ := by dsimp [R₁]; linarith [abs_nonneg x₀, abs_nonneg y₀]
  have hz₁_im : z₁.im = 1 := by simp [z₁]
  have hz₂_im : z₂.im = 1 := by simp [z₂]
  have hupper_im : ∀ u v : ℂ, 1 ≤ u.im → ‖u - z₁‖ ≤ R₁ → ‖v - z₂‖ ≤ R₁ →
      ‖MvPolynomial.aeval ![u, v] P‖ ≤ stripUpperBound ρ₀ c₁ M₂ R₁ := by
    intro u v hu_im hu_dist hv_dist
    set L₁ : ℝ := (2 * M₂ / ρ₀) / c₁
    set c₂ : ℝ := c₁ * Real.exp (-(L₁ * R₁ + (4 + 128 * R₁ ^ 2) * R₁ ^ 2 * L₁))
    set M₃ : ℝ := M₂ * Real.exp (L₁ * R₁ + L₁ * R₁ ^ 2)
    set L₂ : ℝ := (2 * M₃ / ρ₀) / c₂
    have hL₁_nn : 0 ≤ L₁ := by
      dsimp [L₁]; have := lt_of_lt_of_le hc₁ hM₂_ge; positivity
    have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
    have hM₃_pos : 0 < M₃ := mul_pos (lt_of_lt_of_le hc₁ hM₂_ge) (Real.exp_pos _)
    have hL₂_nn : 0 ≤ L₂ := by dsimp [L₂]; positivity
    have hslice_z : ∀ w' ∈ Metric.closedBall z₂ ρ₀,
        ‖MvPolynomial.aeval ![u, w'] P‖ ≤ M₃ := fun w' hw' ↦ by
      have hw'_im : 1 / 2 ≤ w'.im := by
        have h := (Complex.abs_im_le_norm (w' - z₂)).trans (by simpa [dist_eq_norm] using hw')
        simp only [z₂, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.I_im,
          zero_add] at h
        linarith [(abs_le.mp h).1, hρ₀_le]
      let f_w : ℂ[X] := MvPolynomial.aeval ![X, C w'] (MvPolynomial.map (algebraMap ℝ ℂ) P)
      have hf_st : f_w.IsHalfPlaneStable :=
        isHalfPlaneStable_iff_forall.mpr fun ζ hζ ↦ by
          rw [poly_sliceZ_eval]
          exact hP ζ w' hζ (by linarith)
      have hLd : ‖f_w.derivative.eval z₁ / f_w.eval z₁‖ ≤ L₁ := by
        refine cauchy_logDeriv_bound hρ₀_pos hc₁ ?_ ?_
        · rw [poly_sliceZ_eval]
          exact (hpoly z₁ (Metric.mem_closedBall_self hρ₀_pos.le) w' hw').1
        · intro ζ hζ
          rw [poly_sliceZ_eval]
          exact (hpoly ζ hζ w' hw').2
      have hbound := norm_eval_le_of_isHalfPlaneStable hf_st (by linarith : 0 < z₁.im) hLd u
      rw [poly_sliceZ_eval, poly_sliceZ_eval, hz₁_im] at hbound
      have hz₁_le : ‖MvPolynomial.aeval ![z₁, w'] P‖ ≤ M₂ :=
        (hpoly z₁ (Metric.mem_closedBall_self hρ₀_pos.le) w' hw').2
      refine hbound.trans (mul_le_mul hz₁_le (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        (lt_of_lt_of_le hc₁ hM₂_ge).le)
      have ht1 : L₁ * ‖u - z₁‖ ≤ L₁ * R₁ := mul_le_mul_of_nonneg_left hu_dist hL₁_nn
      have hu2 : ‖u - z₁‖ ^ 2 ≤ R₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_dist 2
      have ht2 : L₁ * ‖u - z₁‖ ^ 2 / (2 * 1) ≤ L₁ * R₁ ^ 2 := by
        have hmul : L₁ * ‖u - z₁‖ ^ 2 ≤ L₁ * R₁ ^ 2 := mul_le_mul_of_nonneg_left hu2 hL₁_nn
        linarith [mul_nonneg hL₁_nn (sq_nonneg R₁)]
      linarith
    have hu_z₂_ge : c₂ ≤ ‖MvPolynomial.aeval ![u, z₂] P‖ := by
      let f_z₂ : ℂ[X] := MvPolynomial.aeval ![X, C z₂] (MvPolynomial.map (algebraMap ℝ ℂ) P)
      have hf_st : f_z₂.IsHalfPlaneStable :=
        isHalfPlaneStable_iff_forall.mpr fun ζ hζ ↦ by
          rw [poly_sliceZ_eval]
          exact hP ζ z₂ hζ (by rw [hz₂_im]; exact zero_lt_one)
      have hz₂_mem : z₂ ∈ Metric.closedBall z₂ ρ₀ := Metric.mem_closedBall_self hρ₀_pos.le
      have hLd : ‖f_z₂.derivative.eval z₁ / f_z₂.eval z₁‖ ≤ L₁ := by
        refine cauchy_logDeriv_bound hρ₀_pos hc₁ ?_ ?_
        · rw [poly_sliceZ_eval]
          exact (hpoly z₁ (Metric.mem_closedBall_self hρ₀_pos.le) z₂ hz₂_mem).1
        · intro ζ hζ
          rw [poly_sliceZ_eval]
          exact (hpoly ζ hζ z₂ hz₂_mem).2
      have hlow := norm_eval_ge_of_isHalfPlaneStable hf_st (by rw [hz₁_im]) hu_im hR₁_ge1
        hu_dist hLd
      rw [poly_sliceZ_eval, poly_sliceZ_eval] at hlow
      have hz₁_ge : c₁ ≤ ‖MvPolynomial.aeval ![z₁, z₂] P‖ :=
        (hpoly z₁ (Metric.mem_closedBall_self hρ₀_pos.le) z₂ hz₂_mem).1
      exact (mul_le_mul_of_nonneg_right hz₁_ge (Real.exp_pos _).le).trans hlow
    let g_u : ℂ[X] := MvPolynomial.aeval ![C u, X] (MvPolynomial.map (algebraMap ℝ ℂ) P)
    have hg_st : g_u.IsHalfPlaneStable :=
      isHalfPlaneStable_iff_forall.mpr fun ω hω ↦ by
        rw [poly_sliceW_eval]
        exact hP u ω (by linarith) hω
    have hLd2 : ‖g_u.derivative.eval z₂ / g_u.eval z₂‖ ≤ L₂ := by
      refine cauchy_logDeriv_bound hρ₀_pos hc₂_pos ?_ ?_
      · rwa [poly_sliceW_eval]
      · intro ω hω
        rw [poly_sliceW_eval]
        exact hslice_z ω hω
    have hbound2 := norm_eval_le_of_isHalfPlaneStable hg_st
      (by rw [hz₂_im]; exact zero_lt_one) hLd2 v
    rw [poly_sliceW_eval, poly_sliceW_eval, hz₂_im] at hbound2
    have huz₂_le : ‖MvPolynomial.aeval ![u, z₂] P‖ ≤ M₃ :=
      hslice_z z₂ (Metric.mem_closedBall_self hρ₀_pos.le)
    refine hbound2.trans (mul_le_mul huz₂_le (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      hM₃_pos.le)
    have ht1 : L₂ * ‖v - z₂‖ ≤ L₂ * R₁ := mul_le_mul_of_nonneg_left hv_dist hL₂_nn
    have hv2 : ‖v - z₂‖ ^ 2 ≤ R₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_dist 2
    have ht2 : L₂ * ‖v - z₂‖ ^ 2 / (2 * 1) ≤ L₂ * R₁ ^ 2 / 2 := by
      have hmul : L₂ * ‖v - z₂‖ ^ 2 ≤ L₂ * R₁ ^ 2 := mul_le_mul_of_nonneg_left hv2 hL₂_nn
      linarith
    linarith
  have hnorm_z₁ : ‖z₁‖ ≤ |x₀| + 1 := by
    refine (norm_add_le (x₀ : ℂ) Complex.I).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
  have hnorm_z₂ : ‖z₂‖ ≤ |y₀| + 1 := by
    refine (norm_add_le (y₀ : ℂ) Complex.I).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
  by_cases hpos : 1 ≤ z.im
  · refine hupper_im z w hpos ?_ ?_
    · refine (norm_sub_le z z₁).trans ?_; dsimp [R₁]; linarith [abs_nonneg x₀, abs_nonneg y₀]
    · refine (norm_sub_le w z₂).trans ?_; dsimp [R₁]; linarith [abs_nonneg x₀, abs_nonneg y₀]
  · have hneg : z.im ≤ -1 := by
      rcases le_or_gt 0 z.im with h0 | h0
      · rw [abs_of_nonneg h0] at hz_im; exact absurd hz_im hpos
      · rw [abs_of_neg h0] at hz_im; linarith
    have hconj_im : 1 ≤ (starRingEnd ℂ z).im := by simp; linarith
    have heq_norm : ‖MvPolynomial.aeval ![z, w] P‖ =
        ‖MvPolynomial.aeval ![starRingEnd ℂ z, starRingEnd ℂ w] P‖ := by
      rw [aeval_conj_bivariate, Complex.norm_conj]
    rw [heq_norm]
    refine hupper_im (starRingEnd ℂ z) (starRingEnd ℂ w) hconj_im ?_ ?_
    · refine (norm_sub_le _ z₁).trans ?_
      rw [Complex.norm_conj]; dsimp [R₁]; linarith [abs_nonneg x₀, abs_nonneg y₀]
    · refine (norm_sub_le _ z₂).trans ?_
      rw [Complex.norm_conj]; dsimp [R₁]; linarith [abs_nonneg x₀, abs_nonneg y₀]

private lemma aeval_swap_bivariate (P : MvPolynomial (Fin 2) ℝ) (z w : ℂ) :
    MvPolynomial.aeval ![w, z] (MvPolynomial.rename (Equiv.swap (0 : Fin 2) (1 : Fin 2)) P) =
      MvPolynomial.aeval ![z, w] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    fin_cases i <;> simp

private lemma exists_compact_bidisc_bounds {S : ℝ[X] →ₗ[ℝ] ℝ[X]} (hS0 : S ≠ 0)
    {idx : ℕ → ℕ} (hidx : StrictMono idx)
    (hst : ∀ m, IsRealStableBivariate (approxSymbolPoly S (idx m))) :
    ∀ R : ℝ, 0 ≤ R →
      ∃ (M_R : ℝ) (M₀ : ℕ), 0 ≤ M_R ∧
        ∀ m ≥ M₀, ∀ z w : ℂ, ‖z‖ ≤ R → ‖w‖ ≤ R →
          ‖MvPolynomial.aeval ![z, w] (approxSymbolPoly S (idx m))‖ ≤ M_R := by
  obtain ⟨x₀, y₀, ρ₀, c₁, M₂, M₀, hρ₀_pos, hρ₀_le, hc₁, hM₂_ge, hpoly⟩ :=
    exists_polydisc_bounds_approxSymbolPoly hS0 hidx hst
  intro R hR
  set R₁ : ℝ := R + |x₀| + |y₀| + 10
  set R₂ : ℝ := R + |y₀| + |x₀| + 10
  set M_R : ℝ := max (stripUpperBound ρ₀ c₁ M₂ R₁) (stripUpperBound ρ₀ c₁ M₂ R₂)
  have hM₂_nonneg : 0 ≤ M₂ := (hc₁.le).trans hM₂_ge
  have hM_R_nonneg : 0 ≤ M_R :=
    (stripUpperBound_nonneg hM₂_nonneg).trans (le_max_left _ _)
  refine ⟨M_R, M₀, hM_R_nonneg, fun m hm z w hz hw ↦ ?_⟩
  set P : MvPolynomial (Fin 2) ℝ := approxSymbolPoly S (idx m)
  let P_swap : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) (1 : Fin 2)) P
  have hP_swap_st : IsRealStableBivariate P_swap := fun u v hu hv ↦ by
    rw [aeval_swap_bivariate]; exact hst m v u hv hu
  have hpoly_swap : ∀ w' ∈ Metric.closedBall ((y₀ : ℂ) + Complex.I) ρ₀,
      ∀ z' ∈ Metric.closedBall ((x₀ : ℂ) + Complex.I) ρ₀,
        c₁ ≤ ‖MvPolynomial.aeval ![w', z'] P_swap‖ ∧
          ‖MvPolynomial.aeval ![w', z'] P_swap‖ ≤ M₂ := fun w' hw' z' hz' ↦ by
    rw [aeval_swap_bivariate]
    exact hpoly m hm z' hz' w' hw'
  have hstrip : ∀ u v : ℂ, (1 ≤ |u.im| ∨ 1 ≤ |v.im|) → ‖u‖ ≤ R + 4 → ‖v‖ ≤ R + 4 →
      ‖MvPolynomial.aeval ![u, v] P‖ ≤ M_R := by
    intro u v hor hu hv
    rcases hor with hu_im | hv_im
    · exact (norm_aeval_le_of_abs_im_first_ge_one (hst m) hρ₀_pos hρ₀_le hc₁ hM₂_ge
        (hpoly m hm) hR hu_im hu hv).trans (le_max_left _ _)
    · rw [← aeval_swap_bivariate]
      exact (norm_aeval_le_of_abs_im_first_ge_one hP_swap_st hρ₀_pos hρ₀_le hc₁ hM₂_ge
        hpoly_swap hR hv_im hv hu).trans (le_max_right _ _)
  by_cases hbig : 1 ≤ |z.im| ∨ 1 ≤ |w.im|
  · exact hstrip z w hbig (by linarith) (by linarith)
  · push Not at hbig
    rcases hbig with ⟨hz_im_lt, hw_im_lt⟩
    let p_ζ : ℂ[X] := MvPolynomial.aeval ![C z + X, C w + C Complex.I * X]
      (MvPolynomial.map (algebraMap ℝ ℂ) P)
    have hp_eval : ∀ ζ : ℂ, p_ζ.eval ζ = MvPolynomial.aeval ![z + ζ, w + Complex.I * ζ] P := by
      intro ζ
      dsimp only [p_ζ]
      clear hstrip hpoly_swap hP_swap_st hpoly
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => rw [map_add, map_add, eval_add, map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, MvPolynomial.map_X, map_mul, eval_mul, map_mul, hp]
        fin_cases i <;> simp
    have hsphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) 4, ‖p_ζ.eval ζ‖ ≤ M_R := by
      intro ζ hζ
      rw [hp_eval]
      have hζ_norm : ‖ζ‖ = 4 := by simpa using hζ
      have hnsq : ζ.re ^ 2 + ζ.im ^ 2 = 16 := by
        have h1 : Complex.normSq ζ = ‖ζ‖ ^ 2 := Complex.normSq_eq_norm_sq ζ
        rw [hζ_norm, Complex.normSq_apply] at h1
        linarith
      have hor_ζ : 2 < |ζ.im| ∨ 2 < |ζ.re| := by
        by_contra hboth; push Not at hboth
        have h1 : ζ.im ^ 2 ≤ 4 := by
          have := abs_le.mp hboth.1; nlinarith
        have h2 : ζ.re ^ 2 ≤ 4 := by
          have := abs_le.mp hboth.2; nlinarith
        linarith
      have hor_shift : 1 ≤ |(z + ζ).im| ∨ 1 ≤ |(w + Complex.I * ζ).im| := by
        rcases hor_ζ with him2 | hre2
        · left
          rw [Complex.add_im]
          have htri := abs_sub_abs_le_abs_sub ζ.im (-z.im)
          rw [abs_neg, sub_neg_eq_add, add_comm ζ.im z.im] at htri
          linarith
        · right
          have him_eq : (w + Complex.I * ζ).im = w.im + ζ.re := by simp
          rw [him_eq]
          have htri := abs_sub_abs_le_abs_sub ζ.re (-w.im)
          rw [abs_neg, sub_neg_eq_add, add_comm ζ.re w.im] at htri
          linarith
      have hzu : ‖z + ζ‖ ≤ R + 4 := (norm_add_le z ζ).trans (by linarith [hζ_norm])
      have hwu : ‖w + Complex.I * ζ‖ ≤ R + 4 := by
        refine (norm_add_le w (Complex.I * ζ)).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul, hζ_norm]
        linarith
      exact hstrip (z + ζ) (w + Complex.I * ζ) hor_shift hzu hwu
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0
      (by norm_num : (0 : ℝ) < 4) p_ζ.differentiable.diffContOnCl hsphere
    simpa [iteratedDeriv_zero, hp_eval 0] using hcauchy

/-! ### Section 3: Cauchy coefficient extraction and uniform convergence on compacta -/

private lemma iteratedDeriv_pow_eq (k j : ℕ) :
    iteratedDeriv k (fun w : ℂ ↦ w ^ j) =
      fun w : ℂ ↦ (j.descFactorial k : ℂ) * w ^ (j - k) := by
  induction k with
  | zero => ext w; simp
  | succ k ih =>
    ext w
    rw [iteratedDeriv_succ, ih]
    by_cases hkj : k < j
    · have hderiv : deriv (fun u : ℂ ↦ (j.descFactorial k : ℂ) * u ^ (j - k)) w =
          (j.descFactorial k : ℂ) * (((j - k : ℕ) : ℂ) * w ^ (j - k - 1)) := by
        rw [deriv_const_mul_field]
        congr 1
        simp [(hasDerivAt_pow (j - k) w).deriv]
      rw [hderiv, Nat.descFactorial_succ, Nat.cast_mul, show j - k - 1 = j - (k + 1) by omega]
      ring
    · have hsub : j - k = 0 := by omega
      simp [hsub]

private lemma iteratedDeriv_pow_zero_eq (k j : ℕ) :
    iteratedDeriv k (fun w : ℂ ↦ w ^ j) 0 =
      if j = k then (k.factorial : ℂ) else 0 := by
  rw [iteratedDeriv_pow_eq]
  by_cases hjk : j = k
  · subst hjk
    simp [Nat.descFactorial_self]
  · simp only [hjk, ite_false]
    by_cases hlt : j < k
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    · have hne : j - k ≠ 0 := by omega
      simp [zero_pow hne]

private lemma iteratedDeriv_finsetSum_pow_zero (k : ℕ) {n : ℕ} (hkn : k ≤ n) (c : ℕ → ℂ) :
    iteratedDeriv k (fun w : ℂ ↦ ∑ j ∈ Finset.range (n + 1), c j * w ^ j) 0 =
      c k * (k.factorial : ℂ) := by
  have haux : ∀ s : Finset ℕ,
      iteratedDeriv k (fun w : ℂ ↦ ∑ j ∈ s, c j * w ^ j) 0 =
        ∑ j ∈ s, c j * iteratedDeriv k (fun w : ℂ ↦ w ^ j) 0 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      have hfun : (fun w : ℂ ↦ ∑ j ∈ insert a t, c j * w ^ j) =
          (fun w : ℂ ↦ c a * w ^ a) + (fun w : ℂ ↦ ∑ j ∈ t, c j * w ^ j) := by
        ext w; simp [Finset.sum_insert hat]
      have hcd1 : ContDiffAt ℂ k (fun w : ℂ ↦ c a * w ^ a) 0 :=
        (contDiff_const.mul (contDiff_id.pow a)).contDiffAt
      have hcd2 : ContDiffAt ℂ k (fun w : ℂ ↦ ∑ j ∈ t, c j * w ^ j) 0 :=
        (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_id.pow j)).contDiffAt
      have hcd_pow : ContDiffAt ℂ k (fun w : ℂ ↦ w ^ a) 0 := (contDiff_id.pow a).contDiffAt
      rw [hfun, iteratedDeriv_add hcd1 hcd2,
        iteratedDeriv_const_mul (c a) hcd_pow, ih, Finset.sum_insert hat]
  rw [haux, Finset.sum_eq_single k]
  · rw [iteratedDeriv_pow_zero_eq]; simp
  · intro j _ hjk
    rw [iteratedDeriv_pow_zero_eq]; simp [hjk]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

private lemma sum_half_pow_le_two (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have hid : ∀ K : ℕ, ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k = 2 * (1 - (1 / 2 : ℝ) ^ K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hid]
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
  linarith

/-- **Transcendental symbol convergence**: if `S : ℝ[X] →ₗ[ℝ] ℝ[X]` is nonzero and there exists a
strictly increasing sequence `idx : ℕ → ℕ` such that `approxSymbolPoly S (idx m)` is real stable
for every `m : ℕ`, then `S` has an everywhere convergent symbol on `ℂ²` and
`symbolFun S ∈ realStableBivariateClosure`. -/
theorem hasConvergentSymbol_and_mem_closure_of_approxSymbolPoly
    {S : ℝ[X] →ₗ[ℝ] ℝ[X]} (hS0 : S ≠ 0) {idx : ℕ → ℕ} (hidx : StrictMono idx)
    (hst : ∀ m, IsRealStableBivariate (approxSymbolPoly S (idx m))) :
    HasConvergentSymbol S ∧ symbolFun S ∈ realStableBivariateClosure := by
  have hbidisc := exists_compact_bidisc_bounds hS0 hidx hst
  have hcauchy_coeff : ∀ R : ℝ, 1 ≤ R →
      ∃ M_R : ℝ, 0 ≤ M_R ∧
        ∀ z : ℂ, ‖z‖ ≤ R → ∀ k : ℕ,
          ‖aeval z (S (X ^ k))‖ / (k.factorial : ℝ) ≤ 2 * M_R / R ^ k := by
    intro R hR1
    have hR0 : 0 ≤ R := by linarith
    obtain ⟨M_R, M₀, hM_R_nn, hM_R⟩ := hbidisc R hR0
    refine ⟨M_R, hM_R_nn, fun z hz k ↦ ?_⟩
    set m : ℕ := max M₀ (2 * k ^ 2 + 1)
    have hm_M₀ : M₀ ≤ m := le_max_left _ _
    set n : ℕ := idx m
    have hmn : m ≤ n := hidx.id_le m
    have hn_2k2 : 2 * k ^ 2 ≤ n := by
      have : 2 * k ^ 2 + 1 ≤ m := le_max_right _ _; omega
    have hn1 : 1 ≤ n := by
      have : 2 * k ^ 2 + 1 ≤ m := le_max_right _ _; omega
    have hkn : k ≤ n := by nlinarith
    let p_z : ℂ[X] := MvPolynomial.aeval ![C z, X]
      (MvPolynomial.map (algebraMap ℝ ℂ) (approxSymbolPoly S n))
    have hp_eval : (fun w : ℂ ↦ p_z.eval w) =
        fun w : ℂ ↦ ∑ j ∈ Finset.range (n + 1),
          ((((n.choose j : ℂ) / ((n : ℂ) ^ j)) * (-1 : ℂ) ^ j) * aeval z (S (X ^ j))) * w ^ j := by
      ext w
      rw [poly_sliceW_eval, aeval_approxSymbolPoly]
    have hsphere : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖p_z.eval w‖ ≤ M_R := fun w hw ↦ by
      rw [poly_sliceW_eval]
      have hw_norm : ‖w‖ = R := by simpa using hw
      exact hM_R m hm_M₀ z w hz hw_norm.le
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
      (by linarith : 0 < R) p_z.differentiable.diffContOnCl hsphere
    rw [hp_eval, iteratedDeriv_finsetSum_pow_zero k hkn] at hc
    have hnorm_lhs :
        ‖(((n.choose k : ℂ) / (n : ℂ) ^ k * (-1 : ℂ) ^ k) * aeval z (S (X ^ k))) *
            (k.factorial : ℂ)‖ =
          (binomScale n k * (k.factorial : ℝ)) * ‖aeval z (S (X ^ k))‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_natCast, norm_pow,
        Complex.norm_natCast, norm_pow, norm_neg, norm_one, one_pow, mul_one,
        Complex.norm_natCast, binomScale_def]
      ring
    rw [hnorm_lhs] at hc
    have hhalf := half_le_binomScale_mul_factorial hn1 hn_2k2
    have h1 : (1 / 2 : ℝ) * ‖aeval z (S (X ^ k))‖ ≤ (k.factorial : ℝ) * M_R / R ^ k :=
      (mul_le_mul_of_nonneg_right hhalf (norm_nonneg _)).trans hc
    have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [div_le_iff₀ hk_pos]
    calc
      ‖aeval z (S (X ^ k))‖ = 2 * ((1 / 2 : ℝ) * ‖aeval z (S (X ^ k))‖) := by ring
      _ ≤ 2 * ((k.factorial : ℝ) * M_R / R ^ k) := mul_le_mul_of_nonneg_left h1 two_pos.le
      _ = 2 * M_R / R ^ k * (k.factorial : ℝ) := by ring
  have hconv : HasConvergentSymbol S := fun z w ↦ by
    set R : ℝ := max (‖z‖ + 1) (2 * (‖w‖ + 1))
    have hR1 : 1 ≤ R := by
      have : 2 * (‖w‖ + 1) ≤ R := le_max_right _ _
      linarith [norm_nonneg w]
    have hzR : ‖z‖ ≤ R := by
      have : ‖z‖ + 1 ≤ R := le_max_left _ _; linarith
    have hw_half : ‖w‖ / R ≤ 1 / 2 := by
      have hR_pos : 0 < R := by linarith
      have h2w : 2 * (‖w‖ + 1) ≤ R := le_max_right _ _
      rw [div_le_div_iff₀ hR_pos two_pos]
      linarith
    obtain ⟨M_R, hM_R_nn, hbound⟩ := hcauchy_coeff R hR1
    have hgeom : Summable fun k : ℕ ↦ (2 * M_R) * (1 / 2 : ℝ) ^ k :=
      summable_geometric_two.mul_left (2 * M_R)
    refine hgeom.of_norm_bounded fun k ↦ ?_
    have hR_pos : 0 < R := by linarith
    have hterm_norm : ‖symbolTerm S z w k‖ =
        (‖aeval z (S (X ^ k))‖ / (k.factorial : ℝ)) * ‖w‖ ^ k := by
      rw [symbolTerm_def, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, norm_pow, Complex.norm_natCast, div_mul_eq_mul_div]
    rw [hterm_norm]
    calc
      (‖aeval z (S (X ^ k))‖ / (k.factorial : ℝ)) * ‖w‖ ^ k ≤
          (2 * M_R / R ^ k) * ‖w‖ ^ k :=
        mul_le_mul_of_nonneg_right (hbound z hzR k) (by positivity)
      _ = (2 * M_R) * (‖w‖ / R) ^ k := by rw [div_pow]; ring
      _ ≤ (2 * M_R) * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg (norm_nonneg w) hR_pos.le) hw_half k) (by positivity)
  refine ⟨hconv, mem_realStableBivariateClosure.mpr ⟨fun m ↦ approxSymbolPoly S (idx m), hst, ?_⟩⟩
  intro K hKc
  obtain ⟨R₀_raw, hR₀_raw⟩ := hKc.isBounded.subset_closedBall (0 : ℂ × ℂ)
  set R₀ : ℝ := max R₀_raw 1
  have hR₀_ge1 : 1 ≤ R₀ := le_max_right _ _
  have hK_bound : ∀ zw ∈ K, ‖zw.1‖ ≤ R₀ ∧ ‖zw.2‖ ≤ R₀ := fun zw hzw ↦ by
    have hmem := hR₀_raw hzw
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
    have hle : max ‖zw.1‖ ‖zw.2‖ ≤ R₀ := hmem.trans (le_max_left _ _)
    exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
  set R : ℝ := 2 * R₀
  have hR1 : 1 ≤ R := by dsimp [R]; linarith
  obtain ⟨M_R, hM_R_nn, hbound⟩ := hcauchy_coeff R hR1
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htail_lim : Tendsto (fun N : ℕ ↦ (8 * M_R + 1) * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
    have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using hpow0.const_mul (8 * M_R + 1)
  obtain ⟨N, hN_lt⟩ := ((tendsto_order.mp htail_lim).2 (ε / 2) (half_pos hε)).exists
  set C_head : ℝ := 2 * M_R * (N : ℝ) ^ 3 + 1
  have hC_pos : 0 < C_head := by dsimp [C_head]; positivity
  have hhead_lim : Tendsto (fun m : ℕ ↦ C_head / (m : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [div_eq_mul_inv] using hinv.const_mul C_head
  filter_upwards [(tendsto_order.mp hhead_lim).2 (ε / 2) (half_pos hε),
    eventually_ge_atTop (N + 1)] with m hm_head hm_ge zw hzw
  rcases hK_bound zw hzw with ⟨hz_le, hw_le⟩
  set z : ℂ := zw.1
  set w : ℂ := zw.2
  set n : ℕ := idx m
  have hm1 : 1 ≤ m := by omega
  have hmn : m ≤ n := hidx.id_le m
  have hn_ge : N + 1 ≤ n := hm_ge.trans hmn
  have hn1 : 1 ≤ n := by omega
  have hz_leR : ‖z‖ ≤ R := by dsimp [R]; linarith [norm_nonneg z]
  have hterm_dom : ∀ k : ℕ, ‖symbolTerm S z w k‖ ≤ (2 * M_R) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hnorm : ‖symbolTerm S z w k‖ =
        (‖aeval z (S (X ^ k))‖ / (k.factorial : ℝ)) * ‖w‖ ^ k := by
      rw [symbolTerm_def, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, norm_pow, Complex.norm_natCast, div_mul_eq_mul_div]
    rw [hnorm]
    have hwR : ‖w‖ / R ≤ 1 / 2 := by
      have hR_pos : 0 < R := by linarith
      rw [div_le_div_iff₀ hR_pos two_pos]; dsimp [R]; linarith
    calc
      (‖aeval z (S (X ^ k))‖ / (k.factorial : ℝ)) * ‖w‖ ^ k ≤
          (2 * M_R / R ^ k) * ‖w‖ ^ k :=
        mul_le_mul_of_nonneg_right (hbound z hz_leR k) (by positivity)
      _ = (2 * M_R) * (‖w‖ / R) ^ k := by rw [div_pow]; ring
      _ ≤ (2 * M_R) * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg (norm_nonneg w) (by linarith)) hwR k) (by positivity)
  let approxTerm : ℕ → ℂ := fun k ↦
    (((n.choose k : ℂ) / ((n : ℂ) ^ k)) * (-1 : ℂ) ^ k) * aeval z (S (X ^ k)) * w ^ k
  have happrox_eq_mul : ∀ k : ℕ,
      approxTerm k = ((binomScale n k * (k.factorial : ℝ) : ℝ) : ℂ) * symbolTerm S z w k :=
    fun k ↦ by
      have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      dsimp only [approxTerm]
      rw [symbolTerm_def, binomScale_def]
      push_cast
      field_simp [hk_ne]
  have happrox_dom : ∀ k : ℕ, ‖approxTerm k‖ ≤ (2 * M_R) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [happrox_eq_mul k, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (binomScale_nonneg n k) (Nat.cast_nonneg _))]
    have hle1 : binomScale n k * (k.factorial : ℝ) ≤ 1 := by
      have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      exact (mul_le_mul_of_nonneg_right (binomScale_le_inv_factorial n k) hk_pos.le).trans
        (by rw [inv_mul_cancel₀ hk_pos.ne'])
    calc
      (binomScale n k * (k.factorial : ℝ)) * ‖symbolTerm S z w k‖ ≤
          1 * ((2 * M_R) * (1 / 2 : ℝ) ^ k) :=
        mul_le_mul hle1 (hterm_dom k) (norm_nonneg _) zero_le_one
      _ = (2 * M_R) * (1 / 2 : ℝ) ^ k := one_mul _
  have hsym_split : symbolFun S z w =
      (∑ k ∈ Finset.range N, symbolTerm S z w k) + ∑' k : ℕ, symbolTerm S z w (k + N) :=
    ((hconv z w).sum_add_tsum_nat_add N).symm
  have happrox_split : MvPolynomial.aeval ![z, w] (approxSymbolPoly S n) =
      (∑ k ∈ Finset.range N, approxTerm k) +
        ∑ j ∈ Finset.range (n + 1 - N), approxTerm (N + j) := by
    conv_lhs =>
      rw [aeval_approxSymbolPoly, show n + 1 = N + (n + 1 - N) by omega, Finset.sum_range_add]
  rw [dist_eq_norm, hsym_split, happrox_split]
  have hdiff_split : ((∑ k ∈ Finset.range N, symbolTerm S z w k) +
        ∑' k : ℕ, symbolTerm S z w (k + N)) -
      ((∑ k ∈ Finset.range N, approxTerm k) +
        ∑ j ∈ Finset.range (n + 1 - N), approxTerm (N + j)) =
      (∑ k ∈ Finset.range N, (symbolTerm S z w k - approxTerm k)) +
        ((∑' k : ℕ, symbolTerm S z w (k + N)) -
          ∑ j ∈ Finset.range (n + 1 - N), approxTerm (N + j)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hdiff_split]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hmn_cast : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hhead_lt : ‖∑ k ∈ Finset.range N, (symbolTerm S z w k - approxTerm k)‖ < ε / 2 := by
    have hterm_head : ∀ k ∈ Finset.range N,
        ‖symbolTerm S z w k - approxTerm k‖ ≤ (2 * M_R * (N : ℝ) ^ 2) / (n : ℝ) := by
      intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      have hkn : k ≤ n := by omega
      have hrew : symbolTerm S z w k - approxTerm k =
          ((1 - binomScale n k * (k.factorial : ℝ) : ℝ) : ℂ) * symbolTerm S z w k := by
        rw [happrox_eq_mul k, Complex.ofReal_sub, Complex.ofReal_one]; ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      have hbin := abs_binomScale_mul_factorial_sub_one_le hn1 hkn
      have hk2_le : (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast hkN.le) 2
      have hbin' : |binomScale n k * (k.factorial : ℝ) - 1| ≤ ((N : ℝ) ^ 2) / (n : ℝ) :=
        hbin.trans (div_le_div_of_nonneg_right hk2_le hn_pos.le)
      have hst_le : ‖symbolTerm S z w k‖ ≤ 2 * M_R := by
        refine (hterm_dom k).trans ?_
        have hp1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        calc
          (2 * M_R) * (1 / 2 : ℝ) ^ k ≤ (2 * M_R) * 1 :=
            mul_le_mul_of_nonneg_left hp1 (by positivity)
          _ = 2 * M_R := mul_one _
      calc
        |binomScale n k * (k.factorial : ℝ) - 1| * ‖symbolTerm S z w k‖ ≤
            (((N : ℝ) ^ 2) / (n : ℝ)) * (2 * M_R) :=
          mul_le_mul hbin' hst_le (norm_nonneg _) (by positivity)
        _ = (2 * M_R * (N : ℝ) ^ 2) / (n : ℝ) := by ring
    have hsum_le : ‖∑ k ∈ Finset.range N, (symbolTerm S z w k - approxTerm k)‖ ≤
        (2 * M_R * (N : ℝ) ^ 3) / (n : ℝ) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_head).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have hle_C : (2 * M_R * (N : ℝ) ^ 3) / (n : ℝ) ≤ C_head / (m : ℝ) := by
      have h1 : (2 * M_R * (N : ℝ) ^ 3) / (n : ℝ) ≤ C_head / (n : ℝ) :=
        div_le_div_of_nonneg_right (by dsimp [C_head]; linarith) hn_pos.le
      exact h1.trans (div_le_div_of_nonneg_left hC_pos.le hm_pos hmn_cast)
    exact (hsum_le.trans hle_C).trans_lt hm_head
  have htail1_le : ‖∑' k : ℕ, symbolTerm S z w (k + N)‖ ≤ 4 * M_R * (1 / 2 : ℝ) ^ N := by
    have hshift_sum := ((hconv z w).comp_injective (add_left_injective N)).hasSum
    refine le_of_tendsto' hshift_sum.tendsto_sum_nat.norm fun K ↦ ?_
    calc
      ‖∑ k ∈ Finset.range K, symbolTerm S z w (k + N)‖ ≤
          ∑ k ∈ Finset.range K, ‖symbolTerm S z w (k + N)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range K, (2 * M_R) * (1 / 2 : ℝ) ^ (k + N) :=
          Finset.sum_le_sum fun k _ ↦ hterm_dom (k + N)
      _ = ((2 * M_R) * (1 / 2 : ℝ) ^ N) * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
      _ ≤ ((2 * M_R) * (1 / 2 : ℝ) ^ N) * 2 :=
          mul_le_mul_of_nonneg_left (sum_half_pow_le_two K) (by positivity)
      _ = 4 * M_R * (1 / 2 : ℝ) ^ N := by ring
  have htail2_le : ‖∑ j ∈ Finset.range (n + 1 - N), approxTerm (N + j)‖ ≤
      4 * M_R * (1 / 2 : ℝ) ^ N := by
    calc
      ‖∑ j ∈ Finset.range (n + 1 - N), approxTerm (N + j)‖ ≤
          ∑ j ∈ Finset.range (n + 1 - N), ‖approxTerm (N + j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1 - N), (2 * M_R) * (1 / 2 : ℝ) ^ (N + j) :=
          Finset.sum_le_sum fun j _ ↦ happrox_dom (N + j)
      _ = ((2 * M_R) * (1 / 2 : ℝ) ^ N) *
            ∑ j ∈ Finset.range (n + 1 - N), (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
      _ ≤ ((2 * M_R) * (1 / 2 : ℝ) ^ N) * 2 :=
          mul_le_mul_of_nonneg_left (sum_half_pow_le_two _) (by positivity)
      _ = 4 * M_R * (1 / 2 : ℝ) ^ N := by ring
  have htail_lt :
      ‖(∑' k : ℕ, symbolTerm S z w (k + N)) -
        ∑ j ∈ Finset.range (n + 1 - N), approxTerm (N + j)‖ < ε / 2 := by
    have htri := (norm_sub_le (∑' k : ℕ, symbolTerm S z w (k + N))
      (∑ j ∈ Finset.range (n + 1 - N), approxTerm (N + j))).trans
      (add_le_add htail1_le htail2_le)
    have hstrict : 8 * M_R * (1 / 2 : ℝ) ^ N < (8 * M_R + 1) * (1 / 2 : ℝ) ^ N :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    exact (htri.trans (by linarith)).trans_lt (hstrict.trans hN_lt)
  refine (norm_add_le _ _).trans_lt ?_
  linarith

end Polynomial
