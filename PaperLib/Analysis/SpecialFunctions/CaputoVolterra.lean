module

public import PaperLib.Analysis.SpecialFunctions.CaputoLimit

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Higher-Order Caputo–Volterra Right-Inverse and Derivative Boundary Identities

Develops the arbitrary-order Caputo–Volterra right-inverse theorem
$(I_{a^+}^\alpha ({}^C D_{a^+}^{n, \alpha} f))(x)
  = f(x) - \sum_{k = 0}^{n - 1} \frac{(x - a)^k}{k!} f_{[a, b]}^{(k)}(a)$
on real Banach spaces for $n \ge 1$ and $n - 1 < \alpha < n$, its $n = 2$ specialization and global
$C^n(\mathbb{R})$ versions, the boundary-defect identity differentiating $({}^C D_{a^+}^{2, \alpha}
f)(x)$ for $\alpha < 2$:
$\frac{\mathrm{d}}{\mathrm{d}x} ({}^C D_{a^+}^{2, \alpha} f)(x)
  = ({}^C D_{a^+}^{3, \alpha + 1} f)(x)
    + \frac{(x - a)^{1 - \alpha}}{\Gamma(2 - \alpha)} f_{[a, b]}''(a)$,
its homogeneous $f''(a) = 0$ coincidence corollary, and explicit non-vacuity witnesses.

## Main declarations

- `MeasureTheory.riemannLiouvilleIntegral_caputoDerivOrder`: arbitrary-order Caputo–Volterra
  right-inverse identity on $[a, b]$.
- `MeasureTheory.riemannLiouvilleIntegral_caputoDerivOrder_global`: global $C^n(\mathbb{R})$
  Caputo–Volterra identity.
- `MeasureTheory.riemannLiouvilleIntegral_caputoDerivOrder_two`: second-order Caputo–Volterra
  identity on $[a, b]$.
- `MeasureTheory.riemannLiouvilleIntegral_caputoDerivOrder_two_global`: global second-order
  Caputo–Volterra identity.
- `MeasureTheory.deriv_caputoDerivOrder_two_within`, `MeasureTheory.deriv_caputoDerivOrder_two`:
  first derivative of the second-order Caputo derivative and its initial-hessian boundary defect.
- `MeasureTheory.deriv_caputoDerivOrder_two_within_of_eq_zero`,
  `MeasureTheory.deriv_caputoDerivOrder_two_of_eq_zero`: coincidence with
  $({}^C D_{a^+}^{3, \alpha + 1} f)$ when $f''(a) = 0$.
- `MeasureTheory.caputoVolterra_two_witness`,
  `MeasureTheory.deriv_caputoDerivOrder_two_defect_witness`: concrete non-vacuity and defect
  witnesses.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace MeasureTheory

section CaputoVolterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma iteratedDerivWithin_congr_set_pt {f : ℝ → E} {s t : Set ℝ} {x : ℝ} {n : ℕ}
    (h : s =ᶠ[𝓝 x] t) : iteratedDerivWithin n f s x = iteratedDerivWithin n f t x := by
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_congr_set h n]

private lemma taylor_eq_sum_add_rl {n : ℕ} {a b x : ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hf : ContDiffOn ℝ n f (Icc a b)) (hx : x ∈ Ioo a b) :
    f x = (∑ k ∈ Finset.range n,
        ((x - a) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k f (Icc a b) a) +
      riemannLiouvilleIntegral (n : ℝ) a (iteratedDerivWithin n f (Icc a b)) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have htay := taylor_integral_remainder
    (by rw [uIcc_of_le hx.1.le]; exact hf.mono (Icc_subset_Icc_right hx.2.le) :
      ContDiffOn ℝ (m + 1 : ℕ) f (uIcc a x))
  rw [uIcc_of_le hx.1.le, taylor_within_apply] at htay
  have hsum : (∑ k ∈ Finset.range (m + 1),
        ((k.factorial : ℝ)⁻¹ * (x - a) ^ k) • iteratedDerivWithin k f (Icc a x) a) =
      ∑ k ∈ Finset.range (m + 1),
        ((x - a) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k f (Icc a b) a := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hset : Icc a x =ᶠ[𝓝 a] Icc a b := by
      filter_upwards [Iio_mem_nhds hx.1] with s hs
      exact ⟨fun h ↦ ⟨h.1, h.2.trans hx.2.le⟩, fun h ↦ ⟨h.1, (mem_Iio.mp hs).le⟩⟩
    rw [div_eq_inv_mul, iteratedDerivWithin_congr_set_pt hset]
  have hrem : (∫ s in a..x, ((x - s) ^ m / (m.factorial : ℝ)) •
        iteratedDerivWithin (m + 1) f (Icc a x) s) =
      riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) a
        (iteratedDerivWithin (m + 1) f (Icc a b)) x := by
    rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo,
      riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hset : Icc a x =ᶠ[𝓝 s] Icc a b := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
      exact ⟨fun h ↦ ⟨h.1, h.2.trans hx.2.le⟩, fun h ↦ ⟨h.1, hu.2.le⟩⟩
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast,
      Real.Gamma_nat_eq_factorial, iteratedDerivWithin_congr_set_pt hset]
  rw [hsum, hrem] at htay
  exact eq_add_of_sub_eq' htay

omit [CompleteSpace E] in
private lemma contDiffOn_iteratedDerivWithin_eq_rl {n : ℕ} {a b x : ℝ} {f : ℝ → E}
    (hx : x ∈ Ioo a b) :
    iteratedDerivWithin n f (Icc a b) x = iteratedDeriv n f x := by
  have hset : Icc a b =ᶠ[𝓝 x] univ := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    exact ⟨fun _ ↦ trivial, fun _ ↦ Ioo_subset_Icc_self hu⟩
  rw [iteratedDerivWithin_congr_set_pt hset, iteratedDerivWithin_univ]

/-- **Arbitrary-order Caputo–Volterra right-inverse theorem** on $[a, b]$: on a real Banach space
$E$, for $n \ge 1$, $n - 1 < \alpha < n$, $f \in C^n([a, b])$, and $x \in [a, b]$,
$(I_{a^+}^\alpha ({}^C D_{a^+}^{n, \alpha} f))(x) =
f(x) - \sum_{k = 0}^{n - 1} \frac{(x - a)^k}{k!} f_{[a, b]}^{(k)}(a)$. -/
theorem riemannLiouvilleIntegral_caputoDerivOrder {n : ℕ} {α a b x : ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ))
    (hf : ContDiffOn ℝ n f (Icc a b)) (hx : x ∈ Icc a b) :
    riemannLiouvilleIntegral α a (caputoDerivOrder n α a f) x =
      f x - ∑ k ∈ Finset.range n,
        ((x - a) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k f (Icc a b) a := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp only [riemannLiouvilleIntegral_same, sub_self]
    have hsum : ∑ k ∈ Finset.range n,
        ((0 : ℝ) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k f (Icc a b) a =
        f a := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
      rw [Finset.sum_range_succ']
      simp [iteratedDerivWithin_zero]
    rw [hsum, sub_self]
  · have hα_pos : 0 < α := by
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
      linarith
    have hab : a < b := hax.trans_le hx.2
    rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
      let g : ℝ → E := iteratedDerivWithin (m + 1) f (Icc a x)
      have hg_cont : ContinuousOn g (Icc a x) :=
        hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hax)
      have hcongr : riemannLiouvilleIntegral α a (caputoDerivOrder (m + 1) α a f) x =
          riemannLiouvilleIntegral α a
            (riemannLiouvilleIntegral (((m + 1 : ℕ) : ℝ) - α) a g) x := by
        refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
        rw [caputoDerivOrder_def]
        refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
        exact (contDiffOn_iteratedDerivWithin_eq_rl ⟨hs.1, hs.2.trans ht.2⟩).symm
      rw [hcongr,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral hα_pos (sub_pos.mpr hα_hi) hg_cont
          ⟨hax.le, le_rfl⟩,
        add_sub_cancel]
      have htay := taylor_integral_remainder
        (by rw [uIcc_of_le hax.le]; exact hf : ContDiffOn ℝ (m + 1 : ℕ) f (uIcc a x))
      rw [uIcc_of_le hax.le, taylor_within_apply] at htay
      have hrem : (∫ s in a..x, ((x - s) ^ m / (m.factorial : ℝ)) •
            iteratedDerivWithin (m + 1) f (Icc a x) s) =
          riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) a g x := by
        rw [intervalIntegral.integral_of_le hax.le, integral_Ioc_eq_integral_Ioo,
          riemannLiouvilleIntegral_def]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast,
          Real.Gamma_nat_eq_factorial]
      rw [hrem] at htay
      have heq : riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) a g x =
          f x - ∑ k ∈ Finset.range (m + 1),
            ((x - a) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k f (Icc a x) a := by
        rw [← htay]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [div_eq_inv_mul]
      exact heq
    · have hxa_sub : x ∈ Ioo a b := ⟨hax, hxb⟩
      let g : ℝ → E := iteratedDerivWithin n f (Icc a b)
      have hg_cont : ContinuousOn g (Icc a b) :=
        hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
      have hcongr : riemannLiouvilleIntegral α a (caputoDerivOrder n α a f) x =
          riemannLiouvilleIntegral α a (riemannLiouvilleIntegral ((n : ℝ) - α) a g) x := by
        refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
        rw [caputoDerivOrder_def]
        refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
        exact (contDiffOn_iteratedDerivWithin_eq_rl ⟨hs.1, hs.2.trans (ht.2.trans hxb)⟩).symm
      rw [hcongr,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral hα_pos (sub_pos.mpr hα_hi) hg_cont hx,
        add_sub_cancel]
      have htay := taylor_eq_sum_add_rl hn hf hxa_sub
      exact eq_sub_iff_add_eq'.mpr htay.symm

/-- **Global arbitrary-order Caputo–Volterra right-inverse theorem**: for $n \ge 1$,
$n - 1 < \alpha < n$, $f \in C^n(\mathbb{R})$, and $a \le x$,
$(I_{a^+}^\alpha ({}^C D_{a^+}^{n, \alpha} f))(x) =
f(x) - \sum_{k = 0}^{n - 1} \frac{(x - a)^k}{k!} f^{(k)}(a)$. -/
theorem riemannLiouvilleIntegral_caputoDerivOrder_global {n : ℕ} {α a x : ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ))
    (hf : ContDiff ℝ n f) (hax : a ≤ x) :
    riemannLiouvilleIntegral α a (caputoDerivOrder n α a f) x =
      f x - ∑ k ∈ Finset.range n, ((x - a) ^ k / (k.factorial : ℝ)) • iteratedDeriv k f a := by
  have hab : a < x + 1 := by linarith
  rw [riemannLiouvilleIntegral_caputoDerivOrder hn hα_lo hα_hi (b := x + 1) hf.contDiffOn
    ⟨hax, by linarith⟩]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    (hf.contDiffAt.of_le (by exact_mod_cast (Finset.mem_range.mp hk).le)) ⟨le_rfl, by linarith⟩]

/-- **Second-order Caputo–Volterra right-inverse theorem** on $[a, b]$: for $1 < \alpha < 2$,
$f \in C^2([a, b])$, and $x \in [a, b]$,
$(I_{a^+}^\alpha ({}^C D_{a^+}^{2, \alpha} f))(x) = f(x) - f(a) - (x - a) \cdot f_{[a, b]}'(a)$. -/
theorem riemannLiouvilleIntegral_caputoDerivOrder_two {α a b x : ℝ} {f : ℝ → E}
    (hα_lo : 1 < α) (hα_hi : α < 2) (hf : ContDiffOn ℝ 2 f (Icc a b)) (hx : x ∈ Icc a b) :
    riemannLiouvilleIntegral α a (caputoDerivOrder 2 α a f) x =
      f x - f a - (x - a) • derivWithin f (Icc a b) a := by
  have h := riemannLiouvilleIntegral_caputoDerivOrder (n := 2) (by omega)
    (by norm_num; exact hα_lo) (by norm_num; exact hα_hi) hf hx
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, iteratedDerivWithin_zero,
    one_smul, pow_one, Nat.factorial_one, iteratedDerivWithin_one] at h
  rw [h, sub_add_eq_sub_sub]

/-- **Global second-order Caputo–Volterra right-inverse theorem**: for $1 < \alpha < 2$,
$f \in C^2(\mathbb{R})$, and $a \le x$,
$(I_{a^+}^\alpha ({}^C D_{a^+}^{2, \alpha} f))(x) = f(x) - f(a) - (x - a) \cdot f'(a)$. -/
theorem riemannLiouvilleIntegral_caputoDerivOrder_two_global {α a x : ℝ} {f : ℝ → E}
    (hα_lo : 1 < α) (hα_hi : α < 2) (hf : ContDiff ℝ 2 f) (hax : a ≤ x) :
    riemannLiouvilleIntegral α a (caputoDerivOrder 2 α a f) x =
      f x - f a - (x - a) • deriv f a := by
  have h := riemannLiouvilleIntegral_caputoDerivOrder_global (n := 2) (by omega)
    (by norm_num; exact hα_lo) (by norm_num; exact hα_hi) hf hax
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero,
    one_smul, pow_one, Nat.factorial_one, iteratedDeriv_one] at h
  rw [h, sub_add_eq_sub_sub]

/-- **Differentiation of the second-order Caputo derivative** on $(a, b)$: for $\alpha < 2$,
$f \in C^3([a, b])$, and $x \in (a, b)$,
$\frac{\mathrm{d}}{\mathrm{d}x} ({}^C D_{a^+}^{2, \alpha} f)(x)
  = ({}^C D_{a^+}^{3, \alpha + 1} f)(x)
    + \frac{(x - a)^{1 - \alpha}}{\Gamma(2 - \alpha)} f_{[a, b]}''(a)$. -/
theorem deriv_caputoDerivOrder_two_within {α a b x : ℝ} {f : ℝ → E}
    (hα_hi : α < 2) (hf : ContDiffOn ℝ 3 f (Icc a b)) (hx : x ∈ Ioo a b) :
    deriv (caputoDerivOrder 2 α a f) x =
      caputoDerivOrder 3 (α + 1) a f x +
        ((x - a) ^ (1 - α) / Real.Gamma (2 - α)) • iteratedDerivWithin 2 f (Icc a b) a := by
  have hab : a < b := hx.1.trans hx.2
  let g : ℝ → E := iteratedDerivWithin 2 f (Icc a b)
  have hcd_g : ContDiffOn ℝ 1 g (Icc a b) :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 2)
      (uniqueDiffOn_Icc hab)).mp hf).2
  have hg_eq : ∀ t ∈ Ioo a b, iteratedDeriv 2 f t = g t := fun t ht ↦
    (contDiffOn_iteratedDerivWithin_eq_rl ht).symm
  have hcap_congr : caputoDerivOrder 2 α a f =ᶠ[𝓝 x]
      riemannLiouvilleIntegral (1 - (α - 1)) a g := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [caputoDerivOrder_def, show ((2 : ℕ) : ℝ) - α = 1 - (α - 1) by norm_num; ring]
    exact riemannLiouvilleIntegral_congr fun t ht ↦ hg_eq t ⟨ht.1, ht.2.trans hy.2⟩
  have hrld := riemannLiouvilleDeriv_eq_caputoDeriv_add (α := α - 1) (a := a) (b := b) (x := x)
    (f := g) (by linarith) hcd_g hx
  rw [hcap_congr.deriv_eq, ← riemannLiouvilleDeriv_def, hrld, caputoDeriv_def]
  congr 1
  · rw [caputoDerivOrder_def, show ((3 : ℕ) : ℝ) - (α + 1) = 1 - (α - 1) by norm_num; ring]
    refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
    have htIoo : t ∈ Ioo a b := ⟨ht.1, ht.2.trans hx.2⟩
    have hev_g : g =ᶠ[𝓝 t] iteratedDeriv 2 f := by
      filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with u hu using (hg_eq u hu).symm
    rw [hev_g.deriv_eq, ← iteratedDeriv_succ]
  · rw [show -(α - 1) = 1 - α by ring, show 1 - (α - 1) = 2 - α by ring]

/-- **Global differentiation of the second-order Caputo derivative**: for $\alpha < 2$,
$f \in C^3(\mathbb{R})$, and $a < x$,
$\frac{\mathrm{d}}{\mathrm{d}x} ({}^C D_{a^+}^{2, \alpha} f)(x)
  = ({}^C D_{a^+}^{3, \alpha + 1} f)(x)
    + \frac{(x - a)^{1 - \alpha}}{\Gamma(2 - \alpha)} f''(a)$. -/
theorem deriv_caputoDerivOrder_two {α a x : ℝ} {f : ℝ → E}
    (hα_hi : α < 2) (hf : ContDiff ℝ 3 f) (hax : a < x) :
    deriv (caputoDerivOrder 2 α a f) x =
      caputoDerivOrder 3 (α + 1) a f x +
        ((x - a) ^ (1 - α) / Real.Gamma (2 - α)) • iteratedDeriv 2 f a := by
  have hab : a < x + 1 := by linarith
  rw [deriv_caputoDerivOrder_two_within hα_hi hf.contDiffOn (b := x + 1) ⟨hax, by linarith⟩,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hf.contDiffAt.of_le (by norm_num)) ⟨le_rfl, hab.le⟩]

/-- **Homogeneous derivative coincidence on $[a, b]$**: when $f_{[a, b]}''(a) = 0$ and
$\alpha < 2$, $\frac{\mathrm{d}}{\mathrm{d}x} ({}^C D_{a^+}^{2, \alpha} f)(x)
  = ({}^C D_{a^+}^{3, \alpha + 1} f)(x)$. -/
theorem deriv_caputoDerivOrder_two_within_of_eq_zero {α a b x : ℝ} {f : ℝ → E}
    (hα_hi : α < 2) (hf : ContDiffOn ℝ 3 f (Icc a b)) (hx : x ∈ Ioo a b)
    (hzero : iteratedDerivWithin 2 f (Icc a b) a = 0) :
    deriv (caputoDerivOrder 2 α a f) x = caputoDerivOrder 3 (α + 1) a f x := by
  rw [deriv_caputoDerivOrder_two_within hα_hi hf hx, hzero, smul_zero, add_zero]

/-- **Global homogeneous derivative coincidence**: when $f''(a) = 0$, $f \in C^3(\mathbb{R})$, and
$\alpha < 2$, $\frac{\mathrm{d}}{\mathrm{d}x} ({}^C D_{a^+}^{2, \alpha} f)(x)
  = ({}^C D_{a^+}^{3, \alpha + 1} f)(x)$. -/
theorem deriv_caputoDerivOrder_two_of_eq_zero {α a x : ℝ} {f : ℝ → E}
    (hα_hi : α < 2) (hf : ContDiff ℝ 3 f) (hax : a < x)
    (hzero : iteratedDeriv 2 f a = 0) :
    deriv (caputoDerivOrder 2 α a f) x = caputoDerivOrder 3 (α + 1) a f x := by
  rw [deriv_caputoDerivOrder_two hα_hi hf hax, hzero, smul_zero, add_zero]

end CaputoVolterra

section Witnesses

/-- Non-vacuity witness for `riemannLiouvilleIntegral_caputoDerivOrder_two_global`: on
$f(t) = t^2 / 2$, $({}^C D_{0^+}^{2, 3/2} f)(1) = 2 / \sqrt{\pi} \neq 0$ and its fractional
integral of order $3/2$ recovers $f(1) - f(0) - f'(0) = 1/2$. -/
theorem caputoVolterra_two_witness :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    riemannLiouvilleIntegral (3 / 2) 0 (caputoDerivOrder 2 (3 / 2) 0 f) 1 = 1 / 2 ∧
      caputoDerivOrder 2 (3 / 2) 0 f 1 ≠ 0 := by
  dsimp only
  have hf : ContDiff ℝ 2 (fun t : ℝ ↦ t ^ 2 / 2) := (contDiff_id.pow 2).div_const 2
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2 / 2) = fun _ ↦ (1 : ℝ) := by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv (fun s : ℝ ↦ s ^ 2 / 2) = id := by
      ext s
      have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) ((2 : ℝ) * s ^ (2 - 1) / 2) s :=
        (hasDerivAt_pow 2 s).div_const 2
      simp [hd.deriv]
    rw [h1, deriv_id]
  have hf0 : ((0 : ℝ) ^ 2 / 2) = 0 := by norm_num
  have hd0 : deriv (fun t : ℝ ↦ t ^ 2 / 2) 0 = 0 := by
    have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) ((2 : ℝ) * (0 : ℝ) ^ (2 - 1) / 2) (0 : ℝ) :=
      (hasDerivAt_pow 2 (0 : ℝ)).div_const 2
    simp [hd.deriv]
  refine ⟨?_, ?_⟩
  · rw [riemannLiouvilleIntegral_caputoDerivOrder_two_global (by norm_num) (by norm_num) hf
      (zero_le_one' ℝ), hf0, hd0]
    norm_num
  · rw [caputoDerivOrder_def, hd2, show ((2 : ℕ) : ℝ) - 3 / 2 = 1 / 2 by norm_num,
      riemannLiouvilleIntegral_const (by norm_num) (zero_le_one' ℝ) (1 : ℝ)]
    have hG : Real.Gamma (1 / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    simpa [smul_eq_mul] using inv_ne_zero hG

/-- Sharpness witness for `deriv_caputoDerivOrder_two`: on $f(t) = t^2 / 2$,
$({}^C D_{0^+}^{3, 5/2} f)(1) = 0$ whereas
$\frac{\mathrm{d}}{\mathrm{d}x}({}^C D_{0^+}^{2, 3/2} f)(1) = \Gamma(1/2)^{-1} \neq 0$,
demonstrating that $f''(0) = 0$ is sharp for coincidence. -/
theorem deriv_caputoDerivOrder_two_defect_witness :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    caputoDerivOrder 3 (3 / 2 + 1) 0 f 1 = 0 ∧
      deriv (caputoDerivOrder 2 (3 / 2) 0 f) 1 = (Real.Gamma (1 / 2))⁻¹ ∧
      deriv (caputoDerivOrder 2 (3 / 2) 0 f) 1 ≠ caputoDerivOrder 3 (3 / 2 + 1) 0 f 1 := by
  dsimp only
  have hf : ContDiff ℝ 3 (fun t : ℝ ↦ t ^ 2 / 2) := (contDiff_id.pow 2).div_const 2
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2 / 2) = fun _ ↦ (1 : ℝ) := by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv (fun s : ℝ ↦ s ^ 2 / 2) = id := by
      ext s
      have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) ((2 : ℝ) * s ^ (2 - 1) / 2) s :=
        (hasDerivAt_pow 2 s).div_const 2
      simp [hd.deriv]
    rw [h1, deriv_id]
  have hd3 : iteratedDeriv 3 (fun t : ℝ ↦ t ^ 2 / 2) = 0 := by
    ext t; rw [iteratedDeriv_succ, hd2, deriv_const]; rfl
  have hcap3 : caputoDerivOrder 3 (3 / 2 + 1) 0 (fun t : ℝ ↦ t ^ 2 / 2) 1 = 0 := by
    rw [caputoDerivOrder_def, hd3, riemannLiouvilleIntegral_zero]
  have hderiv : deriv (caputoDerivOrder 2 (3 / 2) 0 (fun t : ℝ ↦ t ^ 2 / 2)) 1 =
      (Real.Gamma (1 / 2))⁻¹ := by
    rw [deriv_caputoDerivOrder_two (by norm_num) hf (zero_lt_one' ℝ), hcap3,
      zero_add, hd2]
    norm_num [smul_eq_mul]
  exact ⟨hcap3, hderiv, by
    rw [hderiv, hcap3]; exact inv_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne'⟩

end Witnesses

end MeasureTheory
