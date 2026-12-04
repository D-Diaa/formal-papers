module

public import PaperLib.Analysis.FractionalCalculus.CaputoCeil

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Left-Tail Caputo Fractional Derivative and Regularity Space

Develops the left-tail ($a = -\infty$) Caputo fractional derivative ${}^C D_{-\infty^+}^\gamma f$
of real order $\gamma \in \mathbb{R}$ on real normed vector spaces, together with:

- its spliced definition agreeing with `iteratedDeriv ⌈γ⌉₊ f` at natural-number orders and the
  left-infinite Riemann–Liouville fractional integral of `iteratedDeriv ⌈γ⌉₊ f` otherwise,
  along with specialization at $\gamma = n, 1, 2$ and on intervals $(n - 1, n)$;
- algebraic, constant-annihilation, locality, translation, and positive-dilation laws;
- the coincidence theorem identifying ${}^C D_{-\infty^+}^\gamma f$ with the finite-basepoint
  ceiling-order Caputo derivative `caputoDerivCeil γ a f` whenever $f^{(\lceil \gamma \rceil_+)}$
  vanishes on $(-\infty, a)$ (in particular, when $\gamma > 0$ and $f$ is constant on
  $(-\infty, a)$), together with the unified `WithBot ℝ`-anchored operator `caputoDerivTail`;
- the left-tail Caputo regularity and integrability space `MemLeftTailCaputoSpace k γ f`, closed
  under linear combinations, translations, positive dilations, and functions constant on
  $(-\infty, a)$ with integrable finite-interval remainder, yielding linearity of
  `caputoDerivInf` on `MemLeftTailCaputoSpace`;
- explicit non-vacuity and eigenvalue witnesses for piecewise quadratic functions, exponential
  functions $t \mapsto \mathrm{e}^{c t}$ ($c > 0$), and linear growth non-membership.

## Main declarations

- `MeasureTheory.caputoDerivInf`, `MeasureTheory.caputoDerivInf_def`,
  `MeasureTheory.caputoDerivInf_eq_inv_gamma_smul_integral`, `MeasureTheory.caputoDerivInf_natCast`,
  `MeasureTheory.caputoDerivInf_one`, `MeasureTheory.caputoDerivInf_two`,
  `MeasureTheory.caputoDerivInf_eq_of_mem_Ioo`: left-tail Caputo fractional derivative and its
  branch specializations.
- `MeasureTheory.caputoDerivInf_zero_fun`, `MeasureTheory.caputoDerivInf_neg`,
  `MeasureTheory.caputoDerivInf_const_smul`, `MeasureTheory.caputoDerivInf_const`,
  `MeasureTheory.caputoDerivInf_congr_Iio_nhds`, `MeasureTheory.caputoDerivInf_congr_Iic`,
  `MeasureTheory.caputoDerivInf_comp_sub`, `MeasureTheory.caputoDerivInf_comp_mul_pos`:
  algebraic, locality, translation, and scaling calculus.
- `MeasureTheory.caputoDerivInf_eq_caputoDerivCeil_of_iteratedDeriv_eq_zero`,
  `MeasureTheory.caputoDerivInf_eq_caputoDerivCeil_of_eq_const_left`,
  `MeasureTheory.caputoDerivTail`, `MeasureTheory.caputoDerivTail_def`,
  `MeasureTheory.caputoDerivTail_bot`, `MeasureTheory.caputoDerivTail_coe`,
  `MeasureTheory.caputoDerivTail_zero_fun`, `MeasureTheory.caputoDerivTail_neg`,
  `MeasureTheory.caputoDerivTail_const_smul`, `MeasureTheory.caputoDerivTail_const`:
  finite-basepoint coincidence theorems and unified `WithBot ℝ`-indexed operator.
- `MeasureTheory.MemLeftTailCaputoSpace`, `MeasureTheory.memLeftTailCaputoSpace_iff`,
  `MeasureTheory.MemLeftTailCaputoSpace.contDiff`,
  `MeasureTheory.MemLeftTailCaputoSpace.ae_contDiffAt`,
  `MeasureTheory.MemLeftTailCaputoSpace.integrableOn`,
  `MeasureTheory.memLeftTailCaputoSpace_zero`, `MeasureTheory.memLeftTailCaputoSpace_const`,
  `MeasureTheory.MemLeftTailCaputoSpace.neg`, `MeasureTheory.MemLeftTailCaputoSpace.const_smul`,
  `MeasureTheory.MemLeftTailCaputoSpace.add`, `MeasureTheory.MemLeftTailCaputoSpace.finset_sum`,
  `MeasureTheory.MemLeftTailCaputoSpace.comp_sub`,
  `MeasureTheory.MemLeftTailCaputoSpace.comp_mul_pos`,
  `MeasureTheory.memLeftTailCaputoSpace_of_const_left_of_integrableOn`,
  `MeasureTheory.caputoDerivInf_add_of_mem`, `MeasureTheory.caputoDerivInf_finset_sum_of_mem`:
  left-tail Caputo space, closure properties, and linearity.
- `MeasureTheory.memLeftTailCaputoSpace_piecewise_sq`,
  `MeasureTheory.caputoDerivInf_piecewise_sq_one`,
  `MeasureTheory.memLeftTailCaputoSpace_exp_mul`, `MeasureTheory.caputoDerivInf_exp_mul`,
  `MeasureTheory.not_memLeftTailCaputoSpace_id`: concrete positive and negative witnesses under
  standard Lean axioms.
-/

public section

open Filter Set
open scoped ContDiff Pointwise Topology

namespace MeasureTheory

/-! ### Left-Tail Caputo Fractional Derivative and Basic Specializations -/

section CaputoInf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-tail ($a = -\infty$) Caputo fractional derivative of real order $\gamma \in \mathbb{R}$
on a real normed space $E$: equals `iteratedDeriv ⌈γ⌉₊ f x` at natural-number orders
$\gamma = \lceil \gamma \rceil_+$ and the left-infinite fractional integral
$\Gamma(\lceil \gamma \rceil_+ - \gamma)^{-1}
\int_{-\infty}^x (x - t)^{\lceil \gamma \rceil_+ - \gamma - 1} f^{(\lceil \gamma \rceil_+)}(t)\,
\mathrm{d}t$ otherwise. -/
noncomputable def caputoDerivInf (γ : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  if γ = (Nat.ceil γ : ℝ) then iteratedDeriv (Nat.ceil γ) f x
  else ∫ t in Iio x,
    ((x - t) ^ ((Nat.ceil γ : ℝ) - γ - 1) / Real.Gamma ((Nat.ceil γ : ℝ) - γ)) •
      iteratedDeriv (Nat.ceil γ) f t

/-- Definitional unfolding of `MeasureTheory.caputoDerivInf`. -/
lemma caputoDerivInf_def (γ : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivInf γ f x =
      if γ = (Nat.ceil γ : ℝ) then iteratedDeriv (Nat.ceil γ) f x
      else ∫ t in Iio x,
        ((x - t) ^ ((Nat.ceil γ : ℝ) - γ - 1) / Real.Gamma ((Nat.ceil γ : ℝ) - γ)) •
          iteratedDeriv (Nat.ceil γ) f t := by
  rw [caputoDerivInf]

/-- Outside natural-number orders $\gamma \notin \mathbb{N}$, `caputoDerivInf` factors the
constant $\Gamma(\lceil \gamma \rceil_+ - \gamma)^{-1}$ outside the Bochner integral. -/
theorem caputoDerivInf_eq_inv_gamma_smul_integral {γ : ℝ} (hγ : γ ≠ (Nat.ceil γ : ℝ))
    (f : ℝ → E) (x : ℝ) :
    caputoDerivInf γ f x =
      (Real.Gamma ((Nat.ceil γ : ℝ) - γ))⁻¹ •
        ∫ t in Iio x,
          (x - t) ^ ((Nat.ceil γ : ℝ) - γ - 1) • iteratedDeriv (Nat.ceil γ) f t := by
  rw [caputoDerivInf_def, ite_eq_right hγ, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
  rw [div_eq_inv_mul, mul_smul]

/-- At natural-number orders $\gamma = n \in \mathbb{N}$, `caputoDerivInf` reduces to
`iteratedDeriv n f x`. -/
@[simp, grind =] theorem caputoDerivInf_natCast (n : ℕ) (f : ℝ → E) (x : ℝ) :
    caputoDerivInf (n : ℝ) f x = iteratedDeriv n f x := by
  simp [caputoDerivInf_def]

/-- At order $\gamma = 1$, `caputoDerivInf` reduces to `deriv f x`. -/
@[simp, grind =] theorem caputoDerivInf_one (f : ℝ → E) (x : ℝ) :
    caputoDerivInf 1 f x = deriv f x := by
  simpa only [Nat.cast_one, iteratedDeriv_one] using caputoDerivInf_natCast 1 f x

/-- At order $\gamma = 2$, `caputoDerivInf` reduces to `iteratedDeriv 2 f x`. -/
@[simp, grind =] theorem caputoDerivInf_two (f : ℝ → E) (x : ℝ) :
    caputoDerivInf 2 f x = iteratedDeriv 2 f x := by
  simpa only [Nat.cast_ofNat] using caputoDerivInf_natCast 2 f x

private lemma ceil_eq_of_mem_Ioo {n : ℕ} {γ : ℝ} (hlo : (n : ℝ) - 1 < γ) (hhi : γ < n) :
    Nat.ceil γ = n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact Nat.ceil_eq_zero.mpr (by simpa using hhi.le)
  · rw [Nat.ceil_eq_iff hn.ne', Nat.cast_sub hn, Nat.cast_one]
    exact ⟨hlo, hhi.le⟩

/-- For non-integer order $\gamma \in (n - 1, n)$, `caputoDerivInf` is the left-infinite
Riemann–Liouville integral of order $n - \gamma$ applied to $f^{(n)}$. -/
theorem caputoDerivInf_eq_of_mem_Ioo {n : ℕ} {γ : ℝ} {f : ℝ → E} {x : ℝ}
    (hlo : (n : ℝ) - 1 < γ) (hhi : γ < n) :
    caputoDerivInf γ f x =
      ∫ t in Iio x,
        ((x - t) ^ ((n : ℝ) - γ - 1) / Real.Gamma ((n : ℝ) - γ)) • iteratedDeriv n f t := by
  rw [caputoDerivInf_def, ceil_eq_of_mem_Ioo hlo hhi, ite_eq_right hhi.ne]

/-! ### Algebraic, Locality, Translation, and Scaling Calculus -/

/-- `caputoDerivInf` maps the zero function to `0`. -/
@[simp, grind =] theorem caputoDerivInf_zero_fun (γ x : ℝ) :
    caputoDerivInf γ (0 : ℝ → E) x = 0 := by
  rw [caputoDerivInf_def]
  simp

/-- `caputoDerivInf` commutes with negation. -/
@[simp, grind =] theorem caputoDerivInf_neg (γ : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivInf γ (-f) x = -caputoDerivInf γ f x := by
  rw [caputoDerivInf_def, caputoDerivInf_def]
  split_ifs
  · exact iteratedDeriv_neg _ f x
  · rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
    rw [iteratedDeriv_neg, smul_neg]

/-- `caputoDerivInf` commutes with real scalar multiplication. -/
@[simp, grind =] theorem caputoDerivInf_const_smul (γ c : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivInf γ (c • f) x = c • caputoDerivInf γ f x := by
  rw [caputoDerivInf_def, caputoDerivInf_def]
  split_ifs
  · exact iteratedDeriv_const_smul_field c f
  · rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
    rw [iteratedDeriv_const_smul_field, smul_comm]

/-- For $\gamma > 0$, `caputoDerivInf` annihilates constant functions. -/
theorem caputoDerivInf_const {γ : ℝ} (hγ : 0 < γ) (c : E) (x : ℝ) :
    caputoDerivInf γ (fun _ ↦ c) x = 0 := by
  have hm : 1 ≤ Nat.ceil γ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hγ).ne'
  have hc : ∀ t : ℝ, iteratedDeriv (Nat.ceil γ) (fun _ : ℝ ↦ c) t = 0 := fun t ↦ by
    rw [iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ by omega]
  rw [caputoDerivInf_def]
  split_ifs
  · exact hc x
  · simp [hc]

/-- Locality of `caputoDerivInf` at $x$: equality on $(-\infty, x)$ together with equality in a
neighborhood of $x$ implies equality of `caputoDerivInf` at $x$. -/
theorem caputoDerivInf_congr_Iio_nhds {γ x : ℝ} {f g : ℝ → E}
    (hIio : EqOn f g (Iio x)) (hnhds : f =ᶠ[𝓝 x] g) :
    caputoDerivInf γ f x = caputoDerivInf γ g x := by
  rw [caputoDerivInf_def, caputoDerivInf_def]
  split_ifs
  · exact hnhds.iteratedDeriv_eq (Nat.ceil γ)
  · refine setIntegral_congr_fun measurableSet_Iio fun t ht ↦ ?_
    rw [hIio.iteratedDeriv_of_isOpen isOpen_Iio (Nat.ceil γ) ht]

/-- Locality of `caputoDerivInf` on $(-\infty, b]$ whenever $x < b$. -/
theorem caputoDerivInf_congr_Iic {γ x b : ℝ} {f g : ℝ → E}
    (hxb : x < b) (h : EqOn f g (Iic b)) :
    caputoDerivInf γ f x = caputoDerivInf γ g x := by
  refine caputoDerivInf_congr_Iio_nhds (h.mono (Iio_subset_Iic hxb.le)) ?_
  filter_upwards [Iio_mem_nhds hxb] with t ht
  exact h ht.le

/-- Translation covariance of `caputoDerivInf`. -/
theorem caputoDerivInf_comp_sub (γ x₀ : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivInf γ (fun t ↦ f (t - x₀)) x = caputoDerivInf γ f (x - x₀) := by
  rw [caputoDerivInf_def, caputoDerivInf_def]
  split_ifs with h
  · rw [iteratedDeriv_comp_sub_const]
  · let n : ℕ := Nat.ceil γ
    let g : ℝ → E := fun s ↦
      ((x - x₀ - s) ^ ((n : ℝ) - γ - 1) / Real.Gamma ((n : ℝ) - γ)) • iteratedDeriv n f s
    have hint_eq : (∫ t in Iio x,
          ((x - t) ^ ((n : ℝ) - γ - 1) / Real.Gamma ((n : ℝ) - γ)) •
            iteratedDeriv n (fun z ↦ f (z - x₀)) t) =
        ∫ t in Iio x, g (t - x₀) := by
      refine setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
      rw [iteratedDeriv_comp_sub_const]
      dsimp only [g]
      rw [show x - x₀ - (t - x₀) = x - t by ring]
    have hind : (Iio x).indicator (fun t ↦ g (t - x₀)) =
        fun t ↦ (Iio (x - x₀)).indicator g (t - x₀) := by
      ext t
      by_cases ht : t < x
      · simp [ht, show t - x₀ < x - x₀ by linarith]
      · simp [ht, show ¬ t - x₀ < x - x₀ by linarith]
    rw [hint_eq, ← integral_indicator measurableSet_Iio, hind,
      integral_sub_right_eq_self ((Iio (x - x₀)).indicator g) x₀,
      integral_indicator measurableSet_Iio]

private lemma iteratedDeriv_comp_mul_left_uncond (n : ℕ) (c : ℝ) (f : ℝ → E) (x : ℝ) :
    iteratedDeriv n (fun t ↦ f (c * t)) x = c ^ n • iteratedDeriv n f (c * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hfun : iteratedDeriv n (fun t ↦ f (c * t)) =
        fun t ↦ c ^ n • iteratedDeriv n f (c * t) := funext ih
    rw [iteratedDeriv_succ, hfun, deriv_fun_const_smul_field, deriv_comp_mul_left,
      smul_smul, ← pow_succ c n, iteratedDeriv_succ]

private lemma smul_Iio_eq_of_pos {c : ℝ} (hc : 0 < c) (x : ℝ) :
    c • Iio x = Iio (c * x) := by
  ext s
  simp only [Set.mem_smul_set, mem_Iio, smul_eq_mul]
  refine ⟨?_, fun hs ↦ ⟨c⁻¹ * s, ?_, mul_inv_cancel_left₀ hc.ne' s⟩⟩
  · rintro ⟨t, ht, rfl⟩
    exact mul_lt_mul_of_pos_left ht hc
  · calc c⁻¹ * s < c⁻¹ * (c * x) := mul_lt_mul_of_pos_left hs (inv_pos.mpr hc)
      _ = x := inv_mul_cancel_left₀ hc.ne' x

/-- Positive-dilation homogeneity of `caputoDerivInf` for every order $\gamma \in \mathbb{R}$
and scaling factor $c > 0$. -/
theorem caputoDerivInf_comp_mul_pos (γ : ℝ) {c : ℝ} (hc : 0 < c) (f : ℝ → E) (x : ℝ) :
    caputoDerivInf γ (fun t ↦ f (c * t)) x = c ^ γ • caputoDerivInf γ f (c * x) := by
  rw [caputoDerivInf_def, caputoDerivInf_def]
  split_ifs with h
  · rw [iteratedDeriv_comp_mul_left_uncond, ← Real.rpow_natCast c (Nat.ceil γ), ← h]
  · let n : ℕ := Nat.ceil γ
    let g : ℝ → E := fun s ↦
      ((c * x - s) ^ ((n : ℝ) - γ - 1) / Real.Gamma ((n : ℝ) - γ)) • iteratedDeriv n f s
    have hpow : c ^ (γ + 1) * c ^ ((n : ℝ) - γ - 1) = (c ^ n : ℝ) := by
      rw [← Real.rpow_add hc, show γ + 1 + ((n : ℝ) - γ - 1) = (n : ℝ) by ring, Real.rpow_natCast]
    have hcongr : (∫ t in Iio x,
          ((x - t) ^ ((n : ℝ) - γ - 1) / Real.Gamma ((n : ℝ) - γ)) •
            iteratedDeriv n (fun z ↦ f (c * z)) t) =
        c ^ (γ + 1) • ∫ t in Iio x, g (c * t) := by
      rw [← integral_smul]
      refine setIntegral_congr_fun measurableSet_Iio fun t ht ↦ ?_
      have hxt : 0 < x - t := sub_pos.mpr (mem_Iio.mp ht)
      rw [iteratedDeriv_comp_mul_left_uncond]
      dsimp only [g]
      rw [show c * x - c * t = c * (x - t) by ring, Real.mul_rpow hc.le hxt.le, smul_smul,
        smul_smul]
      congr 1
      rw [← mul_div_assoc, ← mul_assoc, hpow]
      ring
    have hscale : (∫ t in Iio x, g (c * t)) = c⁻¹ • ∫ s in Iio (c * x), g s := by
      simpa only [smul_eq_mul, Module.finrank_self, pow_one, smul_Iio_eq_of_pos hc x] using
        Measure.setIntegral_comp_smul_of_pos volume g (Iio x) hc
    rw [hcongr, hscale, smul_smul, ← Real.rpow_neg_one c, ← Real.rpow_add hc,
      add_neg_cancel_right]

/-! ### Coincidence with Finite-Basepoint Caputo Derivative and Unified Tail Operator -/

/-- **Coincidence theorem (general derivative-vanishing form)**: if $f^{(\lceil \gamma \rceil_+)}$
vanishes on $(-\infty, a)$, then `caputoDerivInf γ f x = caputoDerivCeil γ a f x` for all
$x \in \mathbb{R}$. -/
theorem caputoDerivInf_eq_caputoDerivCeil_of_iteratedDeriv_eq_zero
    {γ a x : ℝ} {f : ℝ → E}
    (hzero : ∀ t ∈ Iio a, iteratedDeriv (Nat.ceil γ) f t = 0) :
    caputoDerivInf γ f x = caputoDerivCeil γ a f x := by
  rw [caputoDerivInf_def, caputoDerivCeil_def]
  split_ifs with h
  · rfl
  · rw [caputoDerivOrder_def, riemannLiouvilleIntegral_def]
    let g : ℝ → E := fun t ↦
      ((x - t) ^ ((Nat.ceil γ : ℝ) - γ - 1) / Real.Gamma ((Nat.ceil γ : ℝ) - γ)) •
        iteratedDeriv (Nat.ceil γ) f t
    rcases le_or_gt x a with hxa | _
    · rw [Ioo_eq_empty_of_le hxa, setIntegral_empty]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have hta : t ∈ Iio a := lt_of_lt_of_le (mem_Iio.mp ht) hxa
      simp [hzero t hta]
    · rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      have hae : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
      filter_upwards [hae] with t hta
      rcases lt_or_gt_of_ne hta with hlt | hgt
      · have hnot : t ∉ Ioo a x := fun h' ↦ not_lt_of_gt hlt h'.1
        have hg0 : g t = 0 := by simp [g, hzero t hlt]
        rw [indicator_of_notMem hnot]
        by_cases htx : t < x
        · rw [indicator_of_mem (mem_Iio.mpr htx)]
          exact hg0
        · simp [htx]
      · by_cases htx : t < x
        · simp [htx, hgt]
        · simp [htx]

/-- **Coincidence theorem (constant left tail)**: for $\gamma > 0$, if $f$ is constant on
$(-\infty, a)$, then `caputoDerivInf γ f x = caputoDerivCeil γ a f x` for all
$x \in \mathbb{R}$. -/
theorem caputoDerivInf_eq_caputoDerivCeil_of_eq_const_left
    {γ a x : ℝ} {f : ℝ → E} (hγ : 0 < γ) (hconst : ∃ c : E, ∀ t < a, f t = c) :
    caputoDerivInf γ f x = caputoDerivCeil γ a f x := by
  obtain ⟨c, hc⟩ := hconst
  have hm : 1 ≤ Nat.ceil γ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hγ).ne'
  refine caputoDerivInf_eq_caputoDerivCeil_of_iteratedDeriv_eq_zero fun t ht ↦ ?_
  have hev : f =ᶠ[𝓝 t] fun _ : ℝ ↦ c := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact hc s hs
  rw [hev.iteratedDeriv_eq (Nat.ceil γ), iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Unified left-anchored Caputo fractional derivative indexed by `a : WithBot ℝ`: equals
`caputoDerivInf γ f x` at $a = -\infty$ (`⊥`) and `caputoDerivCeil γ r f x` at finite basepoints
$a = (r : \mathbb{R})$. -/
noncomputable def caputoDerivTail (γ : ℝ) (a : WithBot ℝ) (f : ℝ → E) (x : ℝ) : E :=
  match a with
  | ⊥ => caputoDerivInf γ f x
  | (r : ℝ) => caputoDerivCeil γ r f x

/-- Definitional unfolding of `MeasureTheory.caputoDerivTail`. -/
lemma caputoDerivTail_def (γ : ℝ) (a : WithBot ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivTail γ a f x =
      match a with
      | ⊥ => caputoDerivInf γ f x
      | (r : ℝ) => caputoDerivCeil γ r f x := by
  cases a <;> rfl

/-- At `a = ⊥`, `caputoDerivTail` reduces to `caputoDerivInf`. -/
@[simp, grind =] theorem caputoDerivTail_bot (γ : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivTail γ ⊥ f x = caputoDerivInf γ f x := by
  rw [caputoDerivTail_def]

/-- At finite basepoints `a = (r : WithBot ℝ)`, `caputoDerivTail` reduces to
`caputoDerivCeil`. -/
@[simp, grind =] theorem caputoDerivTail_coe (γ r : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivTail γ (r : WithBot ℝ) f x = caputoDerivCeil γ r f x := by
  rw [caputoDerivTail_def]

/-- `caputoDerivTail` maps the zero function to `0`. -/
@[simp, grind =] theorem caputoDerivTail_zero_fun (γ : ℝ) (a : WithBot ℝ) (x : ℝ) :
    caputoDerivTail γ a (0 : ℝ → E) x = 0 := by
  cases a using WithBot.recBotCoe <;> simp

/-- `caputoDerivTail` commutes with negation. -/
@[simp, grind =] theorem caputoDerivTail_neg (γ : ℝ) (a : WithBot ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivTail γ a (-f) x = -caputoDerivTail γ a f x := by
  cases a using WithBot.recBotCoe <;> simp

/-- `caputoDerivTail` commutes with real scalar multiplication. -/
@[simp, grind =] theorem caputoDerivTail_const_smul (γ : ℝ) (a : WithBot ℝ) (c : ℝ)
    (f : ℝ → E) (x : ℝ) :
    caputoDerivTail γ a (c • f) x = c • caputoDerivTail γ a f x := by
  cases a using WithBot.recBotCoe <;> simp

/-- For $\gamma > 0$, `caputoDerivTail` annihilates constant functions. -/
theorem caputoDerivTail_const {γ : ℝ} (hγ : 0 < γ) (a : WithBot ℝ) (c : E) (x : ℝ) :
    caputoDerivTail γ a (fun _ ↦ c) x = 0 := by
  cases a using WithBot.recBotCoe with
  | bot => exact caputoDerivInf_const hγ c x
  | coe r => exact caputoDerivCeil_const hγ r c x

end CaputoInf

/-! ### Left-Tail Caputo Space and Linearity -/

section LeftTailSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership predicate for the left-tail Caputo regularity and integrability space of integer
ceiling order $k \in \mathbb{N}$ and fractional order $\gamma \in \mathbb{R}$: $f$ is
$C^{k - 1}(\mathbb{R})$, is $C^k$ almost everywhere on $\mathbb{R}$, and when $\gamma \neq k$,
$t \mapsto (x - t)^{k - \gamma - 1} f^{(k)}(t)$ is Bochner integrable on $(-\infty, x)$ for every
$x \in \mathbb{R}$. -/
def MemLeftTailCaputoSpace (k : ℕ) (γ : ℝ) (f : ℝ → E) : Prop :=
  ContDiff ℝ (k - 1 : ℕ) f ∧ (∀ᵐ t : ℝ, ContDiffAt ℝ k f t) ∧
    (γ ≠ (k : ℝ) → ∀ x : ℝ,
      IntegrableOn (fun t ↦ (x - t) ^ ((k : ℝ) - γ - 1) • iteratedDeriv k f t) (Iio x))

/-- Definitional characterization of `MeasureTheory.MemLeftTailCaputoSpace`. -/
@[simp, grind =] theorem memLeftTailCaputoSpace_iff (k : ℕ) (γ : ℝ) (f : ℝ → E) :
    MemLeftTailCaputoSpace k γ f ↔
      ContDiff ℝ (k - 1 : ℕ) f ∧ (∀ᵐ t : ℝ, ContDiffAt ℝ k f t) ∧
        (γ ≠ (k : ℝ) → ∀ x : ℝ,
          IntegrableOn (fun t ↦ (x - t) ^ ((k : ℝ) - γ - 1) • iteratedDeriv k f t) (Iio x)) := by
  rw [MemLeftTailCaputoSpace]

/-- Extract global $C^{k - 1}$-regularity from membership in `MemLeftTailCaputoSpace`. -/
theorem MemLeftTailCaputoSpace.contDiff {k : ℕ} {γ : ℝ} {f : ℝ → E}
    (hf : MemLeftTailCaputoSpace k γ f) :
    ContDiff ℝ (k - 1 : ℕ) f :=
  (memLeftTailCaputoSpace_iff k γ f).mp hf |>.1

/-- Extract almost-everywhere $C^k$-regularity from membership in `MemLeftTailCaputoSpace`. -/
theorem MemLeftTailCaputoSpace.ae_contDiffAt {k : ℕ} {γ : ℝ} {f : ℝ → E}
    (hf : MemLeftTailCaputoSpace k γ f) :
    ∀ᵐ t : ℝ, ContDiffAt ℝ k f t :=
  (memLeftTailCaputoSpace_iff k γ f).mp hf |>.2.1

/-- Extract Bochner integrability of the left-tail kernel at $x$ when $\gamma \neq k$. -/
theorem MemLeftTailCaputoSpace.integrableOn {k : ℕ} {γ : ℝ} {f : ℝ → E}
    (hf : MemLeftTailCaputoSpace k γ f) (hγ : γ ≠ (k : ℝ)) (x : ℝ) :
    IntegrableOn (fun t ↦ (x - t) ^ ((k : ℝ) - γ - 1) • iteratedDeriv k f t) (Iio x) :=
  ((memLeftTailCaputoSpace_iff k γ f).mp hf).2.2 hγ x

/-- The zero function lies in `MemLeftTailCaputoSpace k γ`. -/
theorem memLeftTailCaputoSpace_zero (k : ℕ) (γ : ℝ) :
    MemLeftTailCaputoSpace k γ (0 : ℝ → E) := by
  rw [memLeftTailCaputoSpace_iff]
  refine ⟨contDiff_zero_fun, Eventually.of_forall fun _ ↦ contDiffAt_const, fun _ x ↦ ?_⟩
  have h0 : (fun t : ℝ ↦
      (x - t) ^ ((k : ℝ) - γ - 1) • iteratedDeriv k (0 : ℝ → E) t) = 0 := by
    ext t; simp [iteratedDeriv_const_zero]
  rw [h0]
  exact integrableOn_zero

/-- For $k \ge 1$, every constant function lies in `MemLeftTailCaputoSpace k γ`. -/
theorem memLeftTailCaputoSpace_const {k : ℕ} (hk : 1 ≤ k) (γ : ℝ) (c : E) :
    MemLeftTailCaputoSpace k γ (fun _ ↦ c) := by
  rw [memLeftTailCaputoSpace_iff]
  refine ⟨contDiff_const, Eventually.of_forall fun _ ↦ contDiffAt_const, fun _ x ↦ ?_⟩
  have h0 : (fun t : ℝ ↦
      (x - t) ^ ((k : ℝ) - γ - 1) • iteratedDeriv k (fun _ : ℝ ↦ c) t) = 0 := by
    ext t
    rw [iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ by omega, smul_zero, Pi.zero_apply]
  rw [h0]
  exact integrableOn_zero

/-- Closure of `MemLeftTailCaputoSpace` under negation. -/
theorem MemLeftTailCaputoSpace.neg {k : ℕ} {γ : ℝ} {f : ℝ → E}
    (hf : MemLeftTailCaputoSpace k γ f) :
    MemLeftTailCaputoSpace k γ (-f) := by
  rw [memLeftTailCaputoSpace_iff]
  refine ⟨hf.contDiff.neg, ?_, fun hγ x ↦ ?_⟩
  · filter_upwards [hf.ae_contDiffAt] with t ht using ht.neg
  · have heq : (fun t ↦ (x - t) ^ ((k : ℝ) - γ - 1) • iteratedDeriv k (-f) t) =
        -(fun t ↦ (x - t) ^ ((k : ℝ) - γ - 1) • iteratedDeriv k f t) := by
      ext t; simp [iteratedDeriv_neg]
    rw [heq]
    exact (hf.integrableOn hγ x).neg

/-- Closure of `MemLeftTailCaputoSpace` under real scalar multiplication. -/
theorem MemLeftTailCaputoSpace.const_smul {k : ℕ} {γ : ℝ} {f : ℝ → E} (c : ℝ)
    (hf : MemLeftTailCaputoSpace k γ f) :
    MemLeftTailCaputoSpace k γ (c • f) := by
  rw [memLeftTailCaputoSpace_iff]
  refine ⟨hf.contDiff.const_smul c, ?_, fun hγ x ↦ ?_⟩
  · filter_upwards [hf.ae_contDiffAt] with t ht using contDiffAt_const.smul ht
  · have heq : (fun t ↦ (x - t) ^ ((k : ℝ) - γ - 1) • iteratedDeriv k (c • f) t) =
        c • (fun t ↦ (x - t) ^ ((k : ℝ) - γ - 1) • iteratedDeriv k f t) := by
      ext t
      rw [iteratedDeriv_const_smul_field, Pi.smul_apply, smul_comm]
    rw [heq]
    exact (hf.integrableOn hγ x).smul c

/-- Closure of `MemLeftTailCaputoSpace` under addition. -/
theorem MemLeftTailCaputoSpace.add {k : ℕ} {γ : ℝ} {f g : ℝ → E}
    (hf : MemLeftTailCaputoSpace k γ f) (hg : MemLeftTailCaputoSpace k γ g) :
    MemLeftTailCaputoSpace k γ (f + g) := by
  rw [memLeftTailCaputoSpace_iff]
  refine ⟨hf.contDiff.add hg.contDiff, ?_, fun hγ x ↦ ?_⟩
  · filter_upwards [hf.ae_contDiffAt, hg.ae_contDiffAt] with t hft hgt using hft.add hgt
  · have hsum : IntegrableOn (fun t ↦
        (x - t) ^ ((k : ℝ) - γ - 1) • iteratedDeriv k f t +
        (x - t) ^ ((k : ℝ) - γ - 1) • iteratedDeriv k g t) (Iio x) :=
      (hf.integrableOn hγ x).add (hg.integrableOn hγ x)
    refine hsum.congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae hf.ae_contDiffAt,
      ae_restrict_of_ae hg.ae_contDiffAt] with t hft hgt
    rw [iteratedDeriv_add hft hgt, smul_add]

/-- Closure of `MemLeftTailCaputoSpace` under finite sums. -/
theorem MemLeftTailCaputoSpace.finset_sum {ι : Type*} (s : Finset ι) {k : ℕ} {γ : ℝ}
    {f : ι → ℝ → E} (hf : ∀ i ∈ s, MemLeftTailCaputoSpace k γ (f i)) :
    MemLeftTailCaputoSpace k γ (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact memLeftTailCaputoSpace_zero k γ
  | insert i s hi ih =>
    have hfun : (fun t ↦ ∑ j ∈ insert i s, f j t) = f i + fun t ↦ ∑ j ∈ s, f j t :=
      funext fun t ↦ by simp [Finset.sum_insert hi]
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Closure of `MemLeftTailCaputoSpace` under translation $t \mapsto f(t - x_0)$. -/
theorem MemLeftTailCaputoSpace.comp_sub {k : ℕ} {γ : ℝ} {f : ℝ → E} (x₀ : ℝ)
    (hf : MemLeftTailCaputoSpace k γ f) :
    MemLeftTailCaputoSpace k γ (fun t ↦ f (t - x₀)) := by
  rw [memLeftTailCaputoSpace_iff]
  refine ⟨hf.contDiff.comp (contDiff_id.sub contDiff_const), ?_, fun hγ x ↦ ?_⟩
  · have hqmp := (measurePreserving_sub_right (volume : Measure ℝ) x₀).quasiMeasurePreserving
    filter_upwards [hqmp.ae hf.ae_contDiffAt] with t ht
    exact ht.comp t (contDiffAt_id.sub contDiffAt_const)
  · rw [← integrable_indicator_iff measurableSet_Iio]
    let g : ℝ → E := fun s ↦ ((x - x₀) - s) ^ ((k : ℝ) - γ - 1) • iteratedDeriv k f s
    have hg : Integrable ((Iio (x - x₀)).indicator g) :=
      (integrable_indicator_iff measurableSet_Iio).mpr (hf.integrableOn hγ (x - x₀))
    have hcomp : Integrable (fun t ↦ (Iio (x - x₀)).indicator g (t - x₀)) :=
      hg.comp_sub_right x₀
    refine hcomp.congr (Eventually.of_forall fun t ↦ ?_)
    rw [iteratedDeriv_comp_sub_const]
    by_cases ht : t < x
    · have ht' : t - x₀ < x - x₀ := by linarith
      simp [ht, ht', g, show x - x₀ - (t - x₀) = x - t by ring]
    · have ht' : ¬ t - x₀ < x - x₀ := by linarith
      simp [ht, ht']

/-- Closure of `MemLeftTailCaputoSpace` under positive dilation $t \mapsto f(c t)$ ($c > 0$). -/
theorem MemLeftTailCaputoSpace.comp_mul_pos {k : ℕ} {γ c : ℝ} {f : ℝ → E} (hc : 0 < c)
    (hf : MemLeftTailCaputoSpace k γ f) :
    MemLeftTailCaputoSpace k γ (fun t ↦ f (c * t)) := by
  rw [memLeftTailCaputoSpace_iff]
  refine ⟨hf.contDiff.comp (contDiff_const.mul contDiff_id), ?_, fun hγ x ↦ ?_⟩
  · have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc.ne'
    filter_upwards [hqmp.ae hf.ae_contDiffAt] with t ht
    exact ht.comp t (contDiffAt_const.mul contDiffAt_id)
  · rw [← integrable_indicator_iff measurableSet_Iio]
    let g : ℝ → E := fun s ↦ (c * x - s) ^ ((k : ℝ) - γ - 1) • iteratedDeriv k f s
    have hg : Integrable ((Iio (c * x)).indicator g) :=
      (integrable_indicator_iff measurableSet_Iio).mpr (hf.integrableOn hγ (c * x))
    have hcomp : Integrable (fun t ↦ c ^ (γ + 1) • (Iio (c * x)).indicator g (c * t)) :=
      (hg.comp_mul_left' hc.ne').smul (c ^ (γ + 1))
    refine hcomp.congr (Eventually.of_forall fun t ↦ ?_)
    simp_rw [iteratedDeriv_comp_mul_left_uncond]
    by_cases ht : t < x
    · have hxt : 0 < x - t := sub_pos.mpr ht
      have hct : c * t < c * x := mul_lt_mul_of_pos_left ht hc
      have hpow : c ^ (γ + 1) * c ^ ((k : ℝ) - γ - 1) = (c ^ k : ℝ) := by
        rw [← Real.rpow_add hc, show γ + 1 + ((k : ℝ) - γ - 1) = (k : ℝ) by ring, Real.rpow_natCast]
      simp only [indicator_of_mem (mem_Iio.mpr ht), indicator_of_mem (mem_Iio.mpr hct)]
      dsimp only [g]
      rw [show c * x - c * t = c * (x - t) by ring, Real.mul_rpow hc.le hxt.le, smul_smul,
        smul_smul, ← mul_assoc, hpow, mul_comm]
    · have hct : ¬ c * t < c * x := fun h ↦ ht (lt_of_mul_lt_mul_left h hc.le)
      simp [ht, hct]

/-- Sufficient criterion for `MemLeftTailCaputoSpace` ($k \ge 1$): global $C^{k - 1}$-regularity,
constancy on $(-\infty, a)$, pointwise $C^k$-regularity on $(a, \infty)$, and Bochner integrability
of the kernel on $(a, x)$ for every $x > a$ when $\gamma \neq k$. -/
theorem memLeftTailCaputoSpace_of_const_left_of_integrableOn
    {k : ℕ} {γ a : ℝ} {f : ℝ → E} (hk : 1 ≤ k) (hcd : ContDiff ℝ (k - 1 : ℕ) f)
    (hconst : ∃ c : E, ∀ t ∈ Iio a, f t = c) (hdiff : ∀ t ∈ Ioi a, ContDiffAt ℝ k f t)
    (hint : γ ≠ (k : ℝ) → ∀ x : ℝ, a < x →
      IntegrableOn (fun t ↦ (x - t) ^ ((k : ℝ) - γ - 1) • iteratedDeriv k f t) (Ioo a x)) :
    MemLeftTailCaputoSpace k γ f := by
  obtain ⟨c, hc⟩ := hconst
  have hzero : ∀ t ∈ Iio a, iteratedDeriv k f t = 0 := fun t ht ↦ by
    have hev : f =ᶠ[𝓝 t] fun _ : ℝ ↦ c := by
      filter_upwards [Iio_mem_nhds ht] with s hs using hc s hs
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ by omega]
  rw [memLeftTailCaputoSpace_iff]
  refine ⟨hcd, ?_, fun hγ x ↦ ?_⟩
  · have hae : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
    filter_upwards [hae] with t hta
    rcases lt_or_gt_of_ne hta with hlt | hgt
    · exact contDiffAt_const.congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hlt] with s hs using hc s hs)
    · exact hdiff t hgt
  · rcases le_or_gt x a with hxa | hax
    · have h0 : IntegrableOn (0 : ℝ → E) (Iio x) := integrableOn_zero
      refine h0.congr_fun (fun t ht ↦ ?_) measurableSet_Iio
      have hta : t ∈ Iio a := lt_of_lt_of_le (mem_Iio.mp ht) hxa
      simp [hzero t hta]
    · rw [← integrable_indicator_iff measurableSet_Iio]
      have hint_oo : Integrable ((Ioo a x).indicator
          (fun t ↦ (x - t) ^ ((k : ℝ) - γ - 1) • iteratedDeriv k f t)) :=
        (integrable_indicator_iff measurableSet_Ioo).mpr (hint hγ x hax)
      refine hint_oo.congr ?_
      have hae : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
      filter_upwards [hae] with t hta
      rcases lt_or_gt_of_ne hta with hlt | hgt
      · have hnot : t ∉ Ioo a x := fun h' ↦ not_lt_of_gt hlt h'.1
        rw [indicator_of_notMem hnot]
        by_cases htx : t < x
        · simp [htx, hzero t hlt]
        · simp [htx]
      · by_cases htx : t < x
        · simp [htx, hgt]
        · simp [htx]

/-- Additivity of `caputoDerivInf` on `MemLeftTailCaputoSpace (Nat.ceil γ) γ`, assuming
$C^{\lceil \gamma \rceil_+}$-regularity at $x$ in the integer branch
$\gamma = \lceil \gamma \rceil_+$. -/
theorem caputoDerivInf_add_of_mem {γ : ℝ} {f g : ℝ → E} (x : ℝ)
    (hf : MemLeftTailCaputoSpace (Nat.ceil γ) γ f)
    (hg : MemLeftTailCaputoSpace (Nat.ceil γ) γ g)
    (h_int : γ = (Nat.ceil γ : ℝ) →
      ContDiffAt ℝ (Nat.ceil γ) f x ∧ ContDiffAt ℝ (Nat.ceil γ) g x) :
    caputoDerivInf γ (f + g) x = caputoDerivInf γ f x + caputoDerivInf γ g x := by
  rw [caputoDerivInf_def, caputoDerivInf_def, caputoDerivInf_def]
  split_ifs with h
  · obtain ⟨hfx, hgx⟩ := h_int h
    exact iteratedDeriv_add hfx hgx
  · rw [← integral_add]
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hf.ae_contDiffAt,
        ae_restrict_of_ae hg.ae_contDiffAt] with t hft hgt
      rw [iteratedDeriv_add hft hgt, smul_add]
    · exact IntegrableOn.congr_fun
        ((hf.integrableOn h x).smul ((Real.Gamma ((Nat.ceil γ : ℝ) - γ))⁻¹))
        (fun t _ ↦ by rw [Pi.smul_apply, div_eq_inv_mul, mul_smul]) measurableSet_Iio
    · exact IntegrableOn.congr_fun
        ((hg.integrableOn h x).smul ((Real.Gamma ((Nat.ceil γ : ℝ) - γ))⁻¹))
        (fun t _ ↦ by rw [Pi.smul_apply, div_eq_inv_mul, mul_smul]) measurableSet_Iio

/-- Finite-sum linearity of `caputoDerivInf` on `MemLeftTailCaputoSpace (Nat.ceil γ) γ`, assuming
$C^{\lceil \gamma \rceil_+}$-regularity at $x$ for each summand in the integer branch
$\gamma = \lceil \gamma \rceil_+$. -/
theorem caputoDerivInf_finset_sum_of_mem {ι : Type*} (s : Finset ι) {γ : ℝ} {f : ι → ℝ → E}
    (x : ℝ) (hf : ∀ i ∈ s, MemLeftTailCaputoSpace (Nat.ceil γ) γ (f i))
    (h_int : γ = (Nat.ceil γ : ℝ) → ∀ i ∈ s, ContDiffAt ℝ (Nat.ceil γ) (f i) x) :
    caputoDerivInf γ (fun t ↦ ∑ i ∈ s, f i t) x =
      ∑ i ∈ s, caputoDerivInf γ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact caputoDerivInf_zero_fun γ x
  | insert i s hi ih =>
    have hfun : (fun t ↦ ∑ j ∈ insert i s, f j t) = f i + fun t ↦ ∑ j ∈ s, f j t :=
      funext fun t ↦ by simp [Finset.sum_insert hi]
    rw [hfun, Finset.sum_insert hi]
    have hf_s : ∀ j ∈ s, MemLeftTailCaputoSpace (Nat.ceil γ) γ (f j) :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have h_int_s : γ = (Nat.ceil γ : ℝ) → ∀ j ∈ s, ContDiffAt ℝ (Nat.ceil γ) (f j) x :=
      fun h j hj ↦ h_int h j (Finset.mem_insert_of_mem hj)
    rw [caputoDerivInf_add_of_mem x (hf i (Finset.mem_insert_self i s))
        (MemLeftTailCaputoSpace.finset_sum s hf_s) fun h ↦
          ⟨h_int h i (Finset.mem_insert_self i s), ContDiffAt.sum (h_int_s h)⟩,
      ih hf_s h_int_s]

end LeftTailSpace

/-! ### Concrete Non-Vacuity and Eigenfunction Witnesses -/

section Witnesses

private noncomputable def piecewiseSq (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t ^ 2

private lemma hasDerivAt_piecewiseSq (t : ℝ) :
    HasDerivAt piecewiseSq (if t ≤ 0 then 0 else 2 * t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : piecewiseSq =ᶠ[𝓝 t] 0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [piecewiseSq, hs.le]
    simpa [ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have h0 : (if (0 : ℝ) ≤ 0 then (0 : ℝ) else 2 * 0) = 0 :=
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
    rw [h0, hasDerivAt_iff_tendsto_slope_zero]
    have hnorm : ∀ h : ℝ, ‖h⁻¹ • (piecewiseSq (0 + h) - piecewiseSq 0)‖ ≤ ‖h‖ := fun h ↦ by
      rw [zero_add, smul_eq_mul]
      by_cases hh : h ≤ 0
      · simp [piecewiseSq, hh]
      · have hh_pos : 0 < h := lt_of_not_ge hh
        suffices h⁻¹ * h ^ 2 ≤ h by simpa [piecewiseSq, hh, abs_of_pos hh_pos] using this
        exact le_of_eq (by field_simp [hh_pos.ne'])
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm
        ((tendsto_norm_zero.comp tendsto_id).mono_left nhdsWithin_le_nhds))
  · have hev : piecewiseSq =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp [piecewiseSq, not_le_of_gt hs]
    simpa [not_le_of_gt ht] using (((hasDerivAt_id' t).pow 2).congr_of_eventuallyEq hev)

private lemma contDiff_one_piecewiseSq : ContDiff ℝ ((2 - 1 : ℕ) : WithTop ℕ∞) piecewiseSq := by
  rw [show ((2 - 1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
  have hderiv : deriv piecewiseSq = fun t : ℝ ↦ if t ≤ 0 then 0 else 2 * t :=
    funext fun t ↦ (hasDerivAt_piecewiseSq t).deriv
  have hcont : Continuous (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else 2 * t) := by
    rw [show (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else 2 * t) = fun t : ℝ ↦ 2 * max t 0 by
      ext t
      rcases le_or_gt t 0 with ht | ht
      · simp [ht]
      · simp [not_le_of_gt ht, ht.le]]
    exact continuous_const.mul (continuous_id.max continuous_const)
  refine ⟨fun t ↦ (hasDerivAt_piecewiseSq t).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [Nat.cast_zero, contDiff_zero, hderiv]
  exact hcont

/-- Concrete piecewise-quadratic witness: $t \mapsto \mathbf{1}_{t > 0} t^2$ belongs to
`MemLeftTailCaputoSpace 2 (3 / 2)` despite lacking second-order differentiability at $0$. -/
theorem memLeftTailCaputoSpace_piecewise_sq :
    MemLeftTailCaputoSpace 2 (3 / 2) (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else t ^ 2) := by
  change MemLeftTailCaputoSpace 2 (3 / 2) piecewiseSq
  refine memLeftTailCaputoSpace_of_const_left_of_integrableOn (a := 0) (by omega)
    contDiff_one_piecewiseSq ⟨0, fun t ht ↦ by simp [piecewiseSq, ht.le]⟩ ?_ ?_
  · intro t ht
    have hev : piecewiseSq =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp [piecewiseSq, not_le_of_gt hs]
    exact ((contDiffAt_id.pow 2).congr_of_eventuallyEq hev)
  · intro _ x hx
    have hint := (riemannLiouvilleIntegrable_iff).mp
      (ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (a := 0) (x := x) (f := fun _ ↦ 2)
        (by norm_num : (0 : ℝ) < 1 / 2) continuousOn_const)
    have hscaled := hint.smul (Real.Gamma (1 / 2))
    refine IntegrableOn.congr_fun hscaled (fun t ht ↦ ?_) measurableSet_Ioo
    have hev : piecewiseSq =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht.1] with s hs
      simp [piecewiseSq, not_le_of_gt hs]
    have hd2 : iteratedDeriv 2 piecewiseSq t = 2 := by
      rw [hev.iteratedDeriv_eq 2, iteratedDeriv_pow]
      norm_num
    have hG : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    rw [Pi.smul_apply, hd2]
    simp only [smul_eq_mul]
    rw [show ((2 : ℕ) : ℝ) - 3 / 2 - 1 = 1 / 2 - 1 by norm_num]
    field_simp [hG]

/-- Exact evaluation of the piecewise-quadratic witness at $x = 1$ and order $\gamma = 3 / 2$:
${}^C D_{-\infty^+}^{3 / 2}(t \mapsto \mathbf{1}_{t > 0} t^2)(1) = 4 / \sqrt{\pi}$. -/
theorem caputoDerivInf_piecewise_sq_one :
    caputoDerivInf (3 / 2) (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else t ^ 2) 1 =
      4 / Real.sqrt Real.pi := by
  rw [caputoDerivInf_eq_caputoDerivCeil_of_eq_const_left (a := 0) (by norm_num)
    ⟨0, fun t ht ↦ by simp [ht.le]⟩]
  have hcongr : caputoDerivCeil (3 / 2) 0 (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else t ^ 2) 1 =
      caputoDerivCeil (3 / 2) 0 (fun t : ℝ ↦ (t - 0) ^ (2 : ℝ)) 1 := by
    refine caputoDerivCeil_congr (b := 2) (by norm_num) fun t ht ↦ ?_
    simp [not_le_of_gt ht.1]
  rw [hcongr, caputoDerivCeil_sub_rpow_order_two (by norm_num) (by norm_num) le_rfl
    (by norm_num : (0 : ℝ) < 1)]
  have hG3 : Real.Gamma (2 + 1 : ℝ) = 2 := by
    rw [show (2 + 1 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hG32 : Real.Gamma (2 + 1 - 3 / 2 : ℝ) = 1 / 2 * Real.sqrt Real.pi := by
    rw [show (2 + 1 - 3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  rw [hG3, hG32, sub_zero, Real.one_rpow, mul_one]
  ring

private lemma iteratedDeriv_exp_mul (n : ℕ) (c t : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ Real.exp (c * s)) t = c ^ n * Real.exp (c * t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hfun : iteratedDeriv n (fun s : ℝ ↦ Real.exp (c * s)) =
        fun s : ℝ ↦ c ^ n * Real.exp (c * s) := funext ih
    have hd : HasDerivAt (fun s : ℝ ↦ c ^ n * Real.exp (c * s))
        (c ^ n * (Real.exp (c * t) * (c * 1))) t :=
      (((hasDerivAt_id' t).const_mul c).exp).const_mul (c ^ n)
    rw [iteratedDeriv_succ, hfun, hd.deriv, pow_succ]
    ring

/-- Exponential membership witness: for every $k \in \mathbb{N}$, $\gamma \le k$, and $c > 0$,
$t \mapsto \mathrm{e}^{c t}$ belongs to `MemLeftTailCaputoSpace k γ`. -/
theorem memLeftTailCaputoSpace_exp_mul (k : ℕ) {γ c : ℝ} (hγ : γ ≤ (k : ℝ)) (hc : 0 < c) :
    MemLeftTailCaputoSpace k γ (fun t : ℝ ↦ Real.exp (c * t)) := by
  rw [memLeftTailCaputoSpace_iff]
  refine ⟨(contDiff_const.mul contDiff_id).exp,
    Eventually.of_forall fun _ ↦ (contDiffAt_const.mul contDiffAt_id).exp, fun hne x ↦ ?_⟩
  have hpos : 0 < (k : ℝ) - γ := sub_pos.mpr (lt_of_le_of_ne hγ hne)
  have hbase : IntegrableOn (fun u : ℝ ↦ u ^ ((k : ℝ) - γ - 1) * Real.exp (-c * u ^ (1 : ℝ)))
      (Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) zero_lt_one hc
  have hscaled : IntegrableOn (fun u : ℝ ↦ (c ^ k * Real.exp (c * x)) *
      (u ^ ((k : ℝ) - γ - 1) * Real.exp (-c * u ^ (1 : ℝ)))) (Ioi (0 : ℝ)) :=
    hbase.const_mul _
  rw [← integrable_indicator_iff measurableSet_Iio]
  have hind_oi : Integrable ((Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ (c ^ k * Real.exp (c * x)) *
      (u ^ ((k : ℝ) - γ - 1) * Real.exp (-c * u ^ (1 : ℝ))))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hscaled
  have hcomp : Integrable (fun t ↦
      (Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ (c ^ k * Real.exp (c * x)) *
        (u ^ ((k : ℝ) - γ - 1) * Real.exp (-c * u ^ (1 : ℝ)))) (x - t)) :=
    hind_oi.comp_sub_left x
  refine hcomp.congr (Eventually.of_forall fun t ↦ ?_)
  simp_rw [iteratedDeriv_exp_mul]
  by_cases ht : t < x
  · have hxt : 0 < x - t := sub_pos.mpr ht
    simp only [indicator_of_mem (mem_Iio.mpr ht), indicator_of_mem (mem_Ioi.mpr hxt),
      Real.rpow_one, smul_eq_mul]
    rw [show c * t = c * x + -c * (x - t) by ring, Real.exp_add]
    ring
  · have hxt : ¬ 0 < x - t := fun h ↦ ht (sub_pos.mp h)
    simp [ht, hxt]

/-- **Exponential eigenfunction witness**: for every order $\gamma \in \mathbb{R}$, rate $c > 0$,
and $x \in \mathbb{R}$, ${}^C D_{-\infty^+}^\gamma (t \mapsto \mathrm{e}^{c t})(x) =
c^\gamma \mathrm{e}^{c x}$. -/
theorem caputoDerivInf_exp_mul (γ : ℝ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    caputoDerivInf γ (fun t ↦ Real.exp (c * t)) x = c ^ γ * Real.exp (c * x) := by
  rw [caputoDerivInf_def]
  split_ifs with h
  · rw [iteratedDeriv_exp_mul, ← Real.rpow_natCast c (Nat.ceil γ), ← h]
  · let n : ℕ := Nat.ceil γ
    have hα : 0 < (n : ℝ) - γ := sub_pos.mpr (lt_of_le_of_ne (Nat.le_ceil γ) h)
    have hG : Real.Gamma ((n : ℝ) - γ) ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    let g : ℝ → ℝ := fun u ↦
      (c ^ n * Real.exp (c * x) / Real.Gamma ((n : ℝ) - γ)) *
        (u ^ ((n : ℝ) - γ - 1) * Real.exp (-(c * u)))
    have hind_eq : (∫ t in Iio x,
          ((x - t) ^ ((n : ℝ) - γ - 1) / Real.Gamma ((n : ℝ) - γ)) •
            iteratedDeriv n (fun s : ℝ ↦ Real.exp (c * s)) t) =
        ∫ u in Ioi (0 : ℝ), g u := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
        ← integral_sub_left_eq_self ((Ioi (0 : ℝ)).indicator g) volume x]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp_rw [iteratedDeriv_exp_mul]
      by_cases ht : t < x
      · have hxt : 0 < x - t := sub_pos.mpr ht
        simp only [indicator_of_mem (mem_Iio.mpr ht), indicator_of_mem (mem_Ioi.mpr hxt),
          smul_eq_mul]
        dsimp only [g]
        rw [show c * t = c * x + -(c * (x - t)) by ring, Real.exp_add]
        ring
      · have hxt : ¬ 0 < x - t := fun h' ↦ ht (sub_pos.mp h')
        simp [ht, hxt]
    rw [hind_eq]
    dsimp only [g]
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hα hc, one_div,
      Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, mul_comm ((c : ℝ) ^ (-((n : ℝ) - γ))),
      ← mul_assoc, div_mul_cancel₀ _ hG, mul_assoc, mul_comm (Real.exp (c * x)), ← mul_assoc,
      ← Real.rpow_natCast c n, ← Real.rpow_add hc, show (n : ℝ) + -((n : ℝ) - γ) = γ by ring]

/-- Negative sharpness witness: for $\gamma < 1$, the identity function grows too rapidly at
$-\infty$ to belong to `MemLeftTailCaputoSpace 1 γ`. -/
theorem not_memLeftTailCaputoSpace_id {γ : ℝ} (hγ : γ < 1) :
    ¬ MemLeftTailCaputoSpace 1 γ (id : ℝ → ℝ) := by
  intro hf
  have hint := hf.integrableOn (by simpa using hγ.ne) 0
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (-γ)) (Ioi (1 : ℝ)) := by
    have hind : Integrable ((Iio (0 : ℝ)).indicator
        (fun t : ℝ ↦ (0 - t) ^ ((1 : ℕ) - γ - 1) • iteratedDeriv 1 (id : ℝ → ℝ) t)) :=
      (integrable_indicator_iff measurableSet_Iio).mpr hint
    have hcomp : Integrable (fun u : ℝ ↦ (Iio (0 : ℝ)).indicator
        (fun t : ℝ ↦ (0 - t) ^ ((1 : ℕ) - γ - 1) • iteratedDeriv 1 (id : ℝ → ℝ) t) (-u)) :=
      hind.comp_neg
    have hmeas : IntegrableOn (fun u : ℝ ↦ u ^ (-γ)) (Ioi (0 : ℝ)) := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      refine hcomp.congr (Eventually.of_forall fun u ↦ ?_)
      by_cases hu : 0 < u
      · have hu_neg : -u < 0 := neg_lt_zero.mpr hu
        simp [hu, hu_neg, iteratedDeriv_one, deriv_id']
      · have hu_neg : ¬ -u < 0 := fun h ↦ hu (neg_lt_zero.mp h)
        simp [hu, hu_neg]
    exact hmeas.mono_set (Ioi_subset_Ioi zero_le_one)
  linarith [(integrableOn_Ioi_rpow_iff zero_lt_one).mp h1]

end Witnesses

end MeasureTheory
