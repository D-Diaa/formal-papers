module

public import PaperLib.Analysis.Calculus.SymmetricDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Central Finite-Difference Taylor Remainders and Parametric Partial-Derivative Calculus

This module develops quantitative one-dimensional symmetric central finite-difference Taylor
remainder bounds and two-variable parametric partial-derivative and periodic-strip utilities for
real- and complex-valued functions:
1. **Symmetric Central Finite-Difference Quotients and Interior Mean-Value Bounds**: first- and
   second-order central difference quotients `CentralDifference.centralDiff1`,
   `CentralDifference.centralDiff1Rem`, and `CentralDifference.centralDiff2`, the
   endpoint-continuous interior mean-value bound
   `CentralDifference.norm_sub_le_of_continuousOn_hasDerivAt`, and quantitative $O(\delta^2)$
   remainder estimates assuming only endpoint continuity on $[s - |\delta|, s + |\delta|]$ and
   interior differentiability on $(s - |\delta|, s + |\delta|)$.
2. **Recursive Bounded Interior Derivatives**: the inductive regularity predicate
   `CentralDifference.HasBoundedDerivsOn` on compact intervals $[a, b]$, its order/bound/domain
   monotonicity and algebraic closure under addition, negation, subtraction, scalar multiplication,
   complex conjugation, Leibniz multiplication, affine shifts, and oscillatory plane waves, plus
   non-constant positive and negative witnesses.
3. **$O(\delta^2)$ Taylor Remainder Bounds**: unified first- and second-order central difference,
   midpoint-average, and remainder bounds for both `CentralDifference.HasBoundedDerivsOn`
   (orders $1$–$4$) and global `ContDiff` functions.
4. **Parametric Partial Derivatives, Clairaut Symmetry, and Periodic Strip Bounds**: regularity of
   first-factor iterated partial derivatives on $\mathbb{R} \times E$, mixed-partial symmetry
   $\partial_x \partial_t f = \partial_t \partial_x f$ for $C^2$ fields, smoothness of squared
   complex modulus, and uniform bounds on $[t_1, t_2] \times \mathbb{R}$ for spatially periodic
   continuous fields.

## Main declarations

- `CentralDifference.centralDiff1`, `CentralDifference.centralDiff1Rem`,
  `CentralDifference.centralDiff2`: first- and second-order symmetric central finite-difference
  quotients and first-order derivative remainder.
- `CentralDifference.norm_sub_le_of_continuousOn_hasDerivAt`,
  `CentralDifference.norm_centralDiff1_sub_le_of_interior`,
  `CentralDifference.norm_centralDiff2_sub_le_of_interior`: interior mean-value and symmetric
  central-difference Taylor remainder bounds.
- `CentralDifference.HasBoundedDerivsOn`, `CentralDifference.exists_hasBoundedDerivsOn`,
  `CentralDifference.exists_not_hasBoundedDerivsOn`: recursive bounded interior derivative
  predicate with algebraic closure and non-constant/negative witnesses.
- `CentralDifference.norm_centralDiff1_sub_of_order3`,
  `CentralDifference.norm_centralDiff2_sub_of_order4`,
  `CentralDifference.norm_centralDiff1Rem_le`, `CentralDifference.norm_centralDiff2_le`:
  quantitative central-difference bounds under `CentralDifference.HasBoundedDerivsOn` and
  `ContDiff`.
- `CentralDifference.contDiff_iteratedDeriv_fst_param`,
  `CentralDifference.deriv_snd_deriv_fst_eq`,
  `CentralDifference.exists_strip_bound_of_periodic_continuous`: parametric partial-derivative
  regularity, Clairaut mixed-partial symmetry, and periodic strip bounds.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace CentralDifference

section CentralDifferenceOperatorsAndInteriorBounds

/-- Symmetric first-order central finite-difference quotient
$\frac{g(s + \delta) - g(s - \delta)}{2\delta}$ of $g : \mathbb{R} \to \mathbb{C}$, defined as the
complex-valued specialization of `symmDiffQuot`. -/
noncomputable def centralDiff1 (g : ℝ → ℂ) (s δ : ℝ) : ℂ :=
  symmDiffQuot g s δ

/-- Identification of `CentralDifference.centralDiff1` with `symmDiffQuot`. -/
lemma centralDiff1_eq_symmDiffQuot (g : ℝ → ℂ) (s δ : ℝ) :
    centralDiff1 g s δ = symmDiffQuot g s δ := rfl

/-- Pointwise evaluation of `CentralDifference.centralDiff1`:
$D_1^\delta g(s) = (g(s + \delta) - g(s - \delta)) / (2\delta)$. -/
@[simp, grind =] lemma centralDiff1_apply (g : ℝ → ℂ) (s δ : ℝ) :
    centralDiff1 g s δ = (g (s + δ) - g (s - δ)) / ((2 * δ : ℝ) : ℂ) := by
  rw [centralDiff1_eq_symmDiffQuot, symmDiffQuot_apply, Complex.real_smul, Complex.ofReal_inv,
    div_eq_inv_mul]

/-- Function-level unfolding of `CentralDifference.centralDiff1`. -/
lemma centralDiff1_def (g : ℝ → ℂ) :
    centralDiff1 g = fun s δ ↦ (g (s + δ) - g (s - δ)) / ((2 * δ : ℝ) : ℂ) := by
  funext s δ; exact centralDiff1_apply g s δ

/-- Symmetric first-order central finite-difference remainder
$\frac{g(s + \delta) - g(s - \delta)}{2\delta} - g'(s)$ of $g : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def centralDiff1Rem (g : ℝ → ℂ) (s δ : ℝ) : ℂ :=
  centralDiff1 g s δ - deriv g s

/-- Function-level unfolding of `CentralDifference.centralDiff1Rem`. -/
lemma centralDiff1Rem_def (g : ℝ → ℂ) :
    centralDiff1Rem g = fun s δ ↦ centralDiff1 g s δ - deriv g s := rfl

/-- Pointwise evaluation of `CentralDifference.centralDiff1Rem`:
$R_1^\delta g(s) = D_1^\delta g(s) - g'(s)$. -/
@[simp, grind =] lemma centralDiff1Rem_apply (g : ℝ → ℂ) (s δ : ℝ) :
    centralDiff1Rem g s δ = centralDiff1 g s δ - deriv g s := rfl

/-- Symmetric second-order central finite-difference quotient
$\frac{g(s + \delta) - 2 g(s) + g(s - \delta)}{\delta^2}$ of $g : \mathbb{R} \to \mathbb{C}$,
defined as the complex-valued specialization of `schwarzDiffQuot`. -/
noncomputable def centralDiff2 (g : ℝ → ℂ) (s δ : ℝ) : ℂ :=
  schwarzDiffQuot g s δ

/-- Identification of `CentralDifference.centralDiff2` with `schwarzDiffQuot`. -/
lemma centralDiff2_eq_schwarzDiffQuot (g : ℝ → ℂ) (s δ : ℝ) :
    centralDiff2 g s δ = schwarzDiffQuot g s δ := rfl

/-- Pointwise evaluation of `CentralDifference.centralDiff2`:
$D_2^\delta g(s) = (g(s + \delta) - 2g(s) + g(s - \delta)) / \delta^2$. -/
@[simp, grind =] lemma centralDiff2_apply (g : ℝ → ℂ) (s δ : ℝ) :
    centralDiff2 g s δ = (g (s + δ) - 2 * g s + g (s - δ)) / ((δ ^ 2 : ℝ) : ℂ) := by
  rw [centralDiff2_eq_schwarzDiffQuot, schwarzDiffQuot_apply, Complex.real_smul, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat, div_eq_inv_mul]
  ring

/-- Function-level unfolding of `CentralDifference.centralDiff2`. -/
lemma centralDiff2_def (g : ℝ → ℂ) :
    centralDiff2 g = fun s δ ↦ (g (s + δ) - 2 * g s + g (s - δ)) / ((δ ^ 2 : ℝ) : ℂ) := by
  funext s δ; exact centralDiff2_apply g s δ

/-- Mean-value norm bound on a closed interval $[a, b]$ ($a \le b$) for a map $f : \mathbb{R} \to E$
into a real normed space $E$ that is continuous on $[a, b]$ and differentiable on the open interior
$(a, b)$ with $\|f'(r)\| \le C$ ($C \ge 0$). -/
theorem norm_sub_le_of_continuousOn_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ r ∈ Ioo a b, HasDerivAt f (f' r) r) (hbd : ∀ r ∈ Ioo a b, ‖f' r‖ ≤ C) :
    ‖f b - f a‖ ≤ C * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [sub_self, norm_zero, mul_zero, le_rfl]
  · let δ : ℕ → ℝ := fun n ↦ (b - a) / ((n : ℝ) + 3)
    have hδ_tend : Tendsto δ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hδ_mem : ∀ n : ℕ, 0 < δ n ∧ δ n ≤ (b - a) / 3 := fun n ↦ by
      have hn : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨div_pos (sub_pos.mpr hlt) (by linarith),
        div_le_div_of_nonneg_left (sub_pos.mpr hlt).le (by norm_num) hn⟩
    have ha_tend : Tendsto (fun n ↦ f (a + δ n)) atTop (𝓝 (f a)) :=
      Filter.Tendsto.comp (hf a ⟨le_rfl, hab⟩) <| tendsto_nhdsWithin_iff.mpr
        ⟨by simpa only [add_zero] using tendsto_const_nhds.add hδ_tend,
          Eventually.of_forall fun n ↦ ⟨by linarith [(hδ_mem n).1], by linarith [(hδ_mem n).2]⟩⟩
    have hb_tend : Tendsto (fun n ↦ f (b - δ n)) atTop (𝓝 (f b)) :=
      Filter.Tendsto.comp (hf b ⟨hab, le_rfl⟩) <| tendsto_nhdsWithin_iff.mpr
        ⟨by simpa only [sub_zero] using tendsto_const_nhds.sub hδ_tend,
          Eventually.of_forall fun n ↦ ⟨by linarith [(hδ_mem n).2], by linarith [(hδ_mem n).1]⟩⟩
    refine le_of_tendsto ((hb_tend.sub ha_tend).norm) (Eventually.of_forall fun n ↦ ?_)
    obtain ⟨hpos, hle⟩ := hδ_mem n
    have hsub : Icc (a + δ n) (b - δ n) ⊆ Ioo a b :=
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Icc (a + δ n) (b - δ n)) (x := a + δ n) (y := b - δ n) (C := C)
      (fun x hx ↦ (hd x (hsub hx)).hasDerivWithinAt) (fun x hx ↦ hbd x (hsub hx))
      (convex_Icc _ _) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    rw [Real.norm_of_nonneg (by linarith)] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (by linarith) hC)

/-- First-order symmetric difference-quotient bound $\|D_1^\delta f(s)\| \le B$ for $\delta \ne 0$
when $f$ is continuous on $[s - |\delta|, s + |\delta|]$ and has interior derivative bounded by $B$
on $(s - |\delta|, s + |\delta|)$. -/
theorem norm_centralDiff1_le_of_interior {f f' : ℝ → ℂ} {s δ B : ℝ}
    (hδ : δ ≠ 0) (hf : ContinuousOn f (Icc (s - |δ|) (s + |δ|)))
    (hdf : ∀ r ∈ Ioo (s - |δ|) (s + |δ|), HasDerivAt f (f' r) r)
    (hbf' : ∀ r ∈ Ioo (s - |δ|) (s + |δ|), ‖f' r‖ ≤ B) :
    ‖centralDiff1 f s δ‖ ≤ B := by
  have hB : 0 ≤ B := (norm_nonneg (f' s)).trans
    (hbf' s ⟨by linarith [abs_pos.mpr hδ], by linarith [abs_pos.mpr hδ]⟩)
  have hdiff : ‖f (s + δ) - f (s - δ)‖ ≤ B * (2 * |δ|) := by
    have hm := norm_sub_le_of_continuousOn_hasDerivAt (a := s - |δ|) (b := s + |δ|) (C := B)
      (by linarith [abs_nonneg δ]) hB hf hdf hbf'
    have heq_len : s + |δ| - (s - |δ|) = 2 * |δ| := by ring
    rw [heq_len] at hm
    rcases lt_or_gt_of_ne hδ with hneg | hpos
    · have hswap : ‖f (s + δ) - f (s - δ)‖ = ‖f (s + |δ|) - f (s - |δ|)‖ := by
        rw [abs_of_neg hneg, ← norm_neg]; congr 1; ring_nf
      rwa [hswap]
    · have h1 : s + |δ| = s + δ := by rw [abs_of_pos hpos]
      have h2 : s - |δ| = s - δ := by rw [abs_of_pos hpos]
      rwa [h1, h2] at hm
  have hpos2 : 0 < 2 * |δ| := mul_pos two_pos (abs_pos.mpr hδ)
  rw [centralDiff1_apply, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos two_pos]
  exact (div_le_iff₀ hpos2).mpr hdiff

/-- Second-order symmetric stencil bound
$\|f(s + \delta) - 2 f(s) + f(s - \delta)\| \le 2 B \delta^2$ under two bounded interior
derivatives on $(s - |\delta|, s + |\delta|)$. -/
theorem norm_stencil2_le_of_interior {f f₁ f₂ : ℝ → ℂ} {s δ B : ℝ}
    (hB : 0 ≤ B) (hcf : ContinuousOn f (Icc (s - |δ|) (s + |δ|)))
    (hdf : ∀ r ∈ Ioo (s - |δ|) (s + |δ|), HasDerivAt f (f₁ r) r)
    (hcf₁ : ContinuousOn f₁ (Icc (s - |δ|) (s + |δ|)))
    (hdf₁ : ∀ r ∈ Ioo (s - |δ|) (s + |δ|), HasDerivAt f₁ (f₂ r) r)
    (hbf₂ : ∀ r ∈ Ioo (s - |δ|) (s + |δ|), ‖f₂ r‖ ≤ B) :
    ‖f (s + δ) - 2 * f s + f (s - δ)‖ ≤ 2 * B * δ ^ 2 := by
  by_cases hδ : δ = 0
  · subst hδ
    have hz : f (s + 0) - 2 * f s + f (s - 0) = 0 := by simp only [add_zero, sub_zero]; ring
    simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      le_rfl]
  · let d : ℝ := |δ|
    have hd_pos : 0 < d := abs_pos.mpr hδ
    let G : ℝ → ℂ := fun r ↦ f (s + r) + f (s - r) - 2 * f s
    let G' : ℝ → ℂ := fun r ↦ f₁ (s + r) - f₁ (s - r)
    have hG0 : G 0 = 0 := by dsimp only [G]; simp only [add_zero, sub_zero]; ring
    have hG_cont : ContinuousOn G (Icc 0 d) :=
      ((hcf.comp (by fun_prop) fun _ hr ↦ ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩).add
        (hcf.comp (by fun_prop) fun _ hr ↦
          ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩)).sub continuousOn_const
    have hG_deriv : ∀ r ∈ Ioo 0 d, HasDerivAt G (G' r) r := fun r hr ↦ by
      have hadd := (hdf (s + r) ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩).comp_const_add
        s r
      have hsub := (hdf (s - r) ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩).comp_const_sub
        s r
      refine ((hadd.add hsub).sub_const (2 * f s)).congr_deriv ?_
      dsimp only [G']; ring
    have hG'_bd : ∀ r ∈ Ioo 0 d, ‖G' r‖ ≤ 2 * B * d := fun r hr ↦ by
      have hm := norm_sub_le_of_continuousOn_hasDerivAt (a := s - r) (b := s + r) (C := B)
        (by linarith [hr.1]) hB
        (hcf₁.mono (Icc_subset_Icc (by linarith [hr.2]) (by linarith [hr.2])))
        (fun x hx ↦ hdf₁ x (Ioo_subset_Ioo (by linarith [hr.2]) (by linarith [hr.2]) hx))
        (fun x hx ↦ hbf₂ x (Ioo_subset_Ioo (by linarith [hr.2]) (by linarith [hr.2]) hx))
      calc
        ‖G' r‖ ≤ B * ((s + r) - (s - r)) := hm
        _ = 2 * B * r := by ring
        _ ≤ 2 * B * d := mul_le_mul_of_nonneg_left hr.2.le (by positivity)
    have hm := norm_sub_le_of_continuousOn_hasDerivAt hd_pos.le (by positivity)
      hG_cont hG_deriv hG'_bd
    rw [hG0, sub_zero, sub_zero] at hm
    have hGd_eq : G d = f (s + δ) - 2 * f s + f (s - δ) := by
      dsimp only [G, d]
      rcases lt_or_gt_of_ne hδ with hneg | hpos
      · rw [abs_of_neg hneg]; ring_nf
      · rw [abs_of_pos hpos]; ring_nf
    rw [hGd_eq] at hm
    refine hm.trans_eq ?_
    dsimp only [d]; nlinarith [sq_abs δ]

/-- First-order central finite-difference remainder bound
$\|D_1^\delta f(s) - f_1(s)\| \le B \delta^2$ for $\delta \ne 0$ under three bounded interior
derivatives on $(s - |\delta|, s + |\delta|)$. -/
theorem norm_centralDiff1_sub_le_of_interior {f f₁ f₂ f₃ : ℝ → ℂ} {s δ B : ℝ}
    (hδ : δ ≠ 0) (hB : 0 ≤ B) (hcf : ContinuousOn f (Icc (s - |δ|) (s + |δ|)))
    (hdf : ∀ r ∈ Ioo (s - |δ|) (s + |δ|), HasDerivAt f (f₁ r) r)
    (hcf₁ : ContinuousOn f₁ (Icc (s - |δ|) (s + |δ|)))
    (hdf₁ : ∀ r ∈ Ioo (s - |δ|) (s + |δ|), HasDerivAt f₁ (f₂ r) r)
    (hcf₂ : ContinuousOn f₂ (Icc (s - |δ|) (s + |δ|)))
    (hdf₂ : ∀ r ∈ Ioo (s - |δ|) (s + |δ|), HasDerivAt f₂ (f₃ r) r)
    (hbf₃ : ∀ r ∈ Ioo (s - |δ|) (s + |δ|), ‖f₃ r‖ ≤ B) :
    ‖centralDiff1 f s δ - f₁ s‖ ≤ B * δ ^ 2 := by
  let d : ℝ := |δ|
  have hd_pos : 0 < d := abs_pos.mpr hδ
  let G : ℝ → ℂ := fun r ↦ f (s + r) - f (s - r) - ((2 * r : ℝ) : ℂ) * f₁ s
  let G' : ℝ → ℂ := fun r ↦ f₁ (s + r) - 2 * f₁ s + f₁ (s - r)
  have hG0 : G 0 = 0 := by
    dsimp only [G]
    simp only [add_zero, sub_zero, sub_self, mul_zero, Complex.ofReal_zero, zero_mul]
  have hG_cont : ContinuousOn G (Icc 0 d) :=
    ((hcf.comp (by fun_prop) fun _ hr ↦ ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩).sub
      (hcf.comp (by fun_prop) fun _ hr ↦
        ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩)).sub (by fun_prop)
  have hG_deriv : ∀ r ∈ Ioo 0 d, HasDerivAt G (G' r) r := fun r hr ↦ by
    have hadd := (hdf (s + r) ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩).comp_const_add
      s r
    have hsub := (hdf (s - r) ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩).comp_const_sub
      s r
    have hlin : HasDerivAt (fun u : ℝ ↦ ((2 * u : ℝ) : ℂ) * f₁ s) (2 * f₁ s) r := by
      have h3 : HasDerivAt (fun u : ℝ ↦ (2 : ℝ) * u) 2 r :=
        ((hasDerivAt_id' r).const_mul (2 : ℝ)).congr_deriv (mul_one (2 : ℝ))
      have h4 : HasDerivAt (fun u : ℝ ↦ ((2 * u : ℝ) : ℂ)) 2 r :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r h3).congr_deriv
          (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_ofNat])
      exact (h4.mul_const (f₁ s)).congr_deriv (by ring)
    refine ((hadd.sub hsub).sub hlin).congr_deriv ?_
    dsimp only [G']; ring
  have hG'_bd : ∀ r ∈ Ioo 0 d, ‖G' r‖ ≤ 2 * B * d ^ 2 := fun r hr ↦ by
    have hsub_icc : Icc (s - |r|) (s + |r|) ⊆ Icc (s - d) (s + d) :=
      Icc_subset_Icc (by linarith [abs_of_pos hr.1, hr.2]) (by linarith [abs_of_pos hr.1, hr.2])
    have hsub_ioo : Ioo (s - |r|) (s + |r|) ⊆ Ioo (s - d) (s + d) :=
      Ioo_subset_Ioo (by linarith [abs_of_pos hr.1, hr.2]) (by linarith [abs_of_pos hr.1, hr.2])
    have hst := norm_stencil2_le_of_interior (s := s) (δ := r) hB
      (hcf₁.mono hsub_icc) (fun x hx ↦ hdf₁ x (hsub_ioo hx))
      (hcf₂.mono hsub_icc) (fun x hx ↦ hdf₂ x (hsub_ioo hx))
      (fun x hx ↦ hbf₃ x (hsub_ioo hx))
    exact hst.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2.le 2) (by positivity))
  have hm := norm_sub_le_of_continuousOn_hasDerivAt hd_pos.le (by positivity)
    hG_cont hG_deriv hG'_bd
  rw [hG0, sub_zero, sub_zero] at hm
  have hquot_eq : ‖centralDiff1 f s δ - f₁ s‖ = ‖G d‖ / (2 * d) := by
    have h2dc : ((2 * δ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero hδ)
    rw [centralDiff1_apply, div_sub' h2dc, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos two_pos]
    congr 1; dsimp only [G, d]
    rcases lt_or_gt_of_ne hδ with hneg | hpos
    · rw [abs_of_neg hneg, ← norm_neg]; congr 1; push_cast; ring_nf
    · rw [abs_of_pos hpos]
  rw [hquot_eq]
  refine (div_le_div_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ 2 * d)).trans_eq ?_
  have hd_ne : d ≠ 0 := hd_pos.ne'
  field_simp [hd_ne]; nlinarith [sq_abs δ]

/-- Second-order central finite-difference remainder bound
$\|D_2^\delta f(s) - f_2(s)\| \le 2 B \delta^2$ for $\delta \ne 0$ under four bounded interior
derivatives on $(s - |\delta|, s + |\delta|)$. -/
theorem norm_centralDiff2_sub_le_of_interior {f f₁ f₂ f₃ f₄ : ℝ → ℂ} {s δ B : ℝ}
    (hδ : δ ≠ 0) (hB : 0 ≤ B) (hcf : ContinuousOn f (Icc (s - |δ|) (s + |δ|)))
    (hdf : ∀ r ∈ Ioo (s - |δ|) (s + |δ|), HasDerivAt f (f₁ r) r)
    (hcf₁ : ContinuousOn f₁ (Icc (s - |δ|) (s + |δ|)))
    (hdf₁ : ∀ r ∈ Ioo (s - |δ|) (s + |δ|), HasDerivAt f₁ (f₂ r) r)
    (hcf₂ : ContinuousOn f₂ (Icc (s - |δ|) (s + |δ|)))
    (hdf₂ : ∀ r ∈ Ioo (s - |δ|) (s + |δ|), HasDerivAt f₂ (f₃ r) r)
    (hcf₃ : ContinuousOn f₃ (Icc (s - |δ|) (s + |δ|)))
    (hdf₃ : ∀ r ∈ Ioo (s - |δ|) (s + |δ|), HasDerivAt f₃ (f₄ r) r)
    (hbf₄ : ∀ r ∈ Ioo (s - |δ|) (s + |δ|), ‖f₄ r‖ ≤ B) :
    ‖centralDiff2 f s δ - f₂ s‖ ≤ 2 * B * δ ^ 2 := by
  let d : ℝ := |δ|
  have hd_pos : 0 < d := abs_pos.mpr hδ
  let G : ℝ → ℂ := fun r ↦ f (s + r) - 2 * f s + f (s - r) - ((r ^ 2 : ℝ) : ℂ) * f₂ s
  let G' : ℝ → ℂ := fun r ↦ f₁ (s + r) - f₁ (s - r) - ((2 * r : ℝ) : ℂ) * f₂ s
  have hG0 : G 0 = 0 := by
    dsimp only [G]
    simp only [add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Complex.ofReal_zero, zero_mul]; ring
  have hG_cont : ContinuousOn G (Icc 0 d) :=
    (((hcf.comp (by fun_prop) fun _ hr ↦
      ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩).sub continuousOn_const).add
      (hcf.comp (by fun_prop) fun _ hr ↦
        ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩)).sub (by fun_prop)
  have hG_deriv : ∀ r ∈ Ioo 0 d, HasDerivAt G (G' r) r := fun r hr ↦ by
    have hadd := (hdf (s + r) ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩).comp_const_add
      s r
    have hsub := (hdf (s - r) ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩).comp_const_sub
      s r
    have hsq : HasDerivAt (fun u : ℝ ↦ ((u ^ 2 : ℝ) : ℂ) * f₂ s)
        (((2 * r : ℝ) : ℂ) * f₂ s) r := by
      have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * r) r :=
        (hasDerivAt_pow 2 r).congr_deriv (by ring)
      exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r h3).congr_deriv
        (by simp only [Complex.ofRealCLM_apply]) |>.mul_const (f₂ s))
    refine (((hadd.sub_const (2 * f s)).add hsub).sub hsq).congr_deriv ?_
    dsimp only [G']; ring
  have hG'_bd : ∀ r ∈ Ioo 0 d, ‖G' r‖ ≤ 2 * B * d ^ 3 := fun r hr ↦ by
    have hsub_icc : Icc (s - |r|) (s + |r|) ⊆ Icc (s - d) (s + d) :=
      Icc_subset_Icc (by linarith [abs_of_pos hr.1, hr.2]) (by linarith [abs_of_pos hr.1, hr.2])
    have hsub_ioo : Ioo (s - |r|) (s + |r|) ⊆ Ioo (s - d) (s + d) :=
      Ioo_subset_Ioo (by linarith [abs_of_pos hr.1, hr.2]) (by linarith [abs_of_pos hr.1, hr.2])
    have hd1 := norm_centralDiff1_sub_le_of_interior hr.1.ne' hB
      (hcf₁.mono hsub_icc) (fun x hx ↦ hdf₁ x (hsub_ioo hx))
      (hcf₂.mono hsub_icc) (fun x hx ↦ hdf₂ x (hsub_ioo hx))
      (hcf₃.mono hsub_icc) (fun x hx ↦ hdf₃ x (hsub_ioo hx))
      (fun x hx ↦ hbf₄ x (hsub_ioo hx))
    have hr_pos : 0 < r := hr.1
    have hGr : ‖G' r‖ = (2 * r) * ‖centralDiff1 f₁ s r - f₂ s‖ := by
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have heq : G' r = ((2 * r : ℝ) : ℂ) * (centralDiff1 f₁ s r - f₂ s) := by
        dsimp only [G']; rw [centralDiff1_apply]; push_cast; field_simp [hrc]
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hGr]
    calc
      (2 * r) * ‖centralDiff1 f₁ s r - f₂ s‖
          ≤ (2 * r) * (B * r ^ 2) := mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ = 2 * B * r ^ 3 := by ring
      _ ≤ 2 * B * d ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2.le 3) (by positivity)
  have hm := norm_sub_le_of_continuousOn_hasDerivAt hd_pos.le (by positivity)
    hG_cont hG_deriv hG'_bd
  rw [hG0, sub_zero, sub_zero] at hm
  have hquot_eq : ‖centralDiff2 f s δ - f₂ s‖ = ‖G d‖ / d ^ 2 := by
    have hd2c : ((δ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_ne_zero hδ).ne'
    rw [centralDiff2_apply, div_sub' hd2c, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg δ), ← sq_abs]
    congr 1; dsimp only [G, d]; rw [sq_abs]
    rcases lt_or_gt_of_ne hδ with hneg | hpos
    · rw [abs_of_neg hneg]; ring_nf
    · rw [abs_of_pos hpos]
  rw [hquot_eq]
  refine (div_le_div_of_nonneg_right hm (sq_nonneg d)).trans_eq ?_
  have hd_ne : d ≠ 0 := hd_pos.ne'
  field_simp [hd_ne]; nlinarith [sq_abs δ]

end CentralDifferenceOperatorsAndInteriorBounds

section BoundedInteriorDerivativesAndWitnesses

/-- Recursive predicate asserting that $f : \mathbb{R} \to \mathbb{C}$ is continuous on $[a, b]$,
bounded in norm by $B$ on $[a, b]$, and possesses $k$ successive interior derivatives on $(a, b)$
that each extend continuously to $[a, b]$ with uniform bound $B$. -/
def HasBoundedDerivsOn (a b : ℝ) : ℕ → ℝ → (ℝ → ℂ) → Prop
  | 0, B, f => ContinuousOn f (Icc a b) ∧ ∀ r ∈ Icc a b, ‖f r‖ ≤ B
  | k + 1, B, f => ContinuousOn f (Icc a b) ∧ (∀ r ∈ Icc a b, ‖f r‖ ≤ B) ∧
      ∃ f' : ℝ → ℂ, (∀ r ∈ Ioo a b, HasDerivAt f (f' r) r) ∧ HasBoundedDerivsOn a b k B f'

/-- Definitional unfolding of `CentralDifference.HasBoundedDerivsOn` by case analysis on $k$. -/
lemma hasBoundedDerivsOn_def (a b : ℝ) (k : ℕ) (B : ℝ) (f : ℝ → ℂ) :
    HasBoundedDerivsOn a b k B f = match k with
      | 0 => ContinuousOn f (Icc a b) ∧ ∀ r ∈ Icc a b, ‖f r‖ ≤ B
      | k' + 1 => ContinuousOn f (Icc a b) ∧ (∀ r ∈ Icc a b, ‖f r‖ ≤ B) ∧
          ∃ f' : ℝ → ℂ, (∀ r ∈ Ioo a b, HasDerivAt f (f' r) r) ∧ HasBoundedDerivsOn a b k' B f' :=
  by cases k <;> rfl

/-- Order-zero characterization of `CentralDifference.HasBoundedDerivsOn`. -/
@[grind =] theorem hasBoundedDerivsOn_zero_iff {a b B : ℝ} {f : ℝ → ℂ} :
    HasBoundedDerivsOn a b 0 B f ↔ ContinuousOn f (Icc a b) ∧ ∀ r ∈ Icc a b, ‖f r‖ ≤ B :=
  Iff.rfl

/-- Successor-order characterization of `CentralDifference.HasBoundedDerivsOn`. -/
@[grind =] theorem hasBoundedDerivsOn_succ_iff {a b B : ℝ} {k : ℕ} {f : ℝ → ℂ} :
    HasBoundedDerivsOn a b (k + 1) B f ↔
      ContinuousOn f (Icc a b) ∧ (∀ r ∈ Icc a b, ‖f r‖ ≤ B) ∧
        ∃ f' : ℝ → ℂ, (∀ r ∈ Ioo a b, HasDerivAt f (f' r) r) ∧ HasBoundedDerivsOn a b k B f' :=
  Iff.rfl

/-- Every function satisfying `CentralDifference.HasBoundedDerivsOn` is continuous on $[a, b]$. -/
theorem HasBoundedDerivsOn.continuousOn {a b B : ℝ} {k : ℕ} {f : ℝ → ℂ}
    (hf : HasBoundedDerivsOn a b k B f) : ContinuousOn f (Icc a b) := by
  cases k with
  | zero => exact (hasBoundedDerivsOn_zero_iff.mp hf).1
  | succ _ => exact (hasBoundedDerivsOn_succ_iff.mp hf).1

/-- Norm bound $\|f(r)\| \le B$ on $[a, b]$ from `CentralDifference.HasBoundedDerivsOn`. -/
theorem HasBoundedDerivsOn.norm_le {a b B : ℝ} {k : ℕ} {f : ℝ → ℂ}
    (hf : HasBoundedDerivsOn a b k B f) {r : ℝ} (hr : r ∈ Icc a b) : ‖f r‖ ≤ B := by
  cases k with
  | zero => exact hf.2 r hr
  | succ _ => exact hf.2.1 r hr

/-- Monotonicity of `CentralDifference.HasBoundedDerivsOn` in the bound parameter $B_1 \le B_2$. -/
theorem HasBoundedDerivsOn.mono_bound {a b : ℝ} :
    ∀ {k : ℕ} {B₁ B₂ : ℝ} {f : ℝ → ℂ},
      HasBoundedDerivsOn a b k B₁ f → B₁ ≤ B₂ → HasBoundedDerivsOn a b k B₂ f
  | 0, _, _, _, ⟨hc, hb⟩, hle => ⟨hc, fun r hr ↦ (hb r hr).trans hle⟩
  | _ + 1, _, _, _, ⟨hc, hb, f', hd, hf'⟩, hle =>
      ⟨hc, fun r hr ↦ (hb r hr).trans hle, f', hd, hf'.mono_bound hle⟩

/-- Downward monotonicity of `CentralDifference.HasBoundedDerivsOn` in the order $j \le k$. -/
theorem HasBoundedDerivsOn.of_le {a b B : ℝ} :
    ∀ {j k : ℕ} {f : ℝ → ℂ}, HasBoundedDerivsOn a b k B f → j ≤ k → HasBoundedDerivsOn a b j B f
  | 0, _, _, hf, _ => ⟨hf.continuousOn, fun _ hr ↦ hf.norm_le hr⟩
  | _ + 1, 0, _, _, hjk => absurd hjk (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, _, ⟨hc, hb, f', hd, hf'⟩, hjk =>
      ⟨hc, hb, f', hd, hf'.of_le (Nat.le_of_succ_le_succ hjk)⟩

/-- Invariance of `CentralDifference.HasBoundedDerivsOn` under pointwise equality on $[a, b]$. -/
theorem HasBoundedDerivsOn.congr_on {a b B : ℝ} :
    ∀ {k : ℕ} {f g : ℝ → ℂ},
      HasBoundedDerivsOn a b k B f → (∀ r ∈ Icc a b, f r = g r) → HasBoundedDerivsOn a b k B g
  | 0, _, _, ⟨hc, hb⟩, heq =>
      ⟨hc.congr fun r hr ↦ (heq r hr).symm, fun r hr ↦ heq r hr ▸ hb r hr⟩
  | _ + 1, _, _, ⟨hc, hb, f', hd, hf'⟩, heq =>
      ⟨hc.congr fun r hr ↦ (heq r hr).symm, fun r hr ↦ heq r hr ▸ hb r hr, f',
        fun r hr ↦ (hd r hr).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2)
            fun s hs ↦ (heq s (Ioo_subset_Icc_self hs)).symm),
        hf'⟩

/-- Restriction of `CentralDifference.HasBoundedDerivsOn` to $[a_2, b_2] \subseteq [a_1, b_1]$. -/
theorem HasBoundedDerivsOn.mono_interval {a₁ b₁ a₂ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    ∀ {k : ℕ} {B : ℝ} {f : ℝ → ℂ},
      HasBoundedDerivsOn a₁ b₁ k B f → HasBoundedDerivsOn a₂ b₂ k B f
  | 0, _, _, ⟨hc, hbd⟩ =>
      ⟨hc.mono (Icc_subset_Icc ha hb), fun r hr ↦ hbd r (Icc_subset_Icc ha hb hr)⟩
  | _ + 1, _, _, ⟨hc, hbd, f', hd, hf'⟩ =>
      ⟨hc.mono (Icc_subset_Icc ha hb), fun r hr ↦ hbd r (Icc_subset_Icc ha hb hr), f',
        fun r hr ↦ hd r (Ioo_subset_Ioo ha hb hr), hf'.mono_interval ha hb⟩

/-- Translation covariance of `CentralDifference.HasBoundedDerivsOn` under $z \mapsto f(x + z)$. -/
theorem HasBoundedDerivsOn.comp_add_left (x : ℝ) :
    ∀ {a b : ℝ} {k : ℕ} {B : ℝ} {f : ℝ → ℂ},
      HasBoundedDerivsOn (x + a) (x + b) k B f →
        HasBoundedDerivsOn a b k B (fun z ↦ f (x + z))
  | _, _, 0, _, _, ⟨hc, hb⟩ =>
      ⟨hc.comp (continuous_const.add continuous_id).continuousOn
        (fun _ hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩),
       fun _ hz ↦ hb _ ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
  | _, _, _ + 1, _, _, ⟨hc, hb, f', hd, hf'⟩ =>
      ⟨hc.comp (continuous_const.add continuous_id).continuousOn
        (fun _ hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩),
       fun _ hz ↦ hb _ ⟨by linarith [hz.1], by linarith [hz.2]⟩,
       fun z ↦ f' (x + z),
       fun z hz ↦ (hd (x + z) ⟨by linarith [hz.1], by linarith [hz.2]⟩).comp_const_add x z,
       HasBoundedDerivsOn.comp_add_left x hf'⟩

/-- Additive closure of `CentralDifference.HasBoundedDerivsOn` with summed bound $B_1 + B_2$. -/
theorem HasBoundedDerivsOn.add {a b : ℝ} :
    ∀ {k : ℕ} {B₁ B₂ : ℝ} {f g : ℝ → ℂ},
      HasBoundedDerivsOn a b k B₁ f → HasBoundedDerivsOn a b k B₂ g →
        HasBoundedDerivsOn a b k (B₁ + B₂) (fun r ↦ f r + g r)
  | 0, _, _, _, _, ⟨hcf, hbf⟩, ⟨hcg, hbg⟩ =>
      ⟨hcf.add hcg, fun r hr ↦ (norm_add_le _ _).trans (add_le_add (hbf r hr) (hbg r hr))⟩
  | _ + 1, _, _, _, _, ⟨hcf, hbf, f', hdf, hf'⟩, ⟨hcg, hbg, g', hdg, hg'⟩ =>
      ⟨hcf.add hcg, fun r hr ↦ (norm_add_le _ _).trans (add_le_add (hbf r hr) (hbg r hr)),
        fun r ↦ f' r + g' r, fun r hr ↦ (hdf r hr).add (hdg r hr), hf'.add hg'⟩

/-- Closure of `CentralDifference.HasBoundedDerivsOn` under pointwise negation. -/
theorem HasBoundedDerivsOn.neg {a b : ℝ} :
    ∀ {k : ℕ} {B : ℝ} {f : ℝ → ℂ},
      HasBoundedDerivsOn a b k B f → HasBoundedDerivsOn a b k B (fun r ↦ -f r)
  | 0, _, _, ⟨hc, hb⟩ => ⟨hc.neg, fun r hr ↦ (norm_neg _).le.trans (hb r hr)⟩
  | _ + 1, _, _, ⟨hc, hb, f', hd, hf'⟩ =>
      ⟨hc.neg, fun r hr ↦ (norm_neg _).le.trans (hb r hr), fun r ↦ -f' r,
        fun r hr ↦ (hd r hr).neg, hf'.neg⟩

/-- Subtractive closure of `CentralDifference.HasBoundedDerivsOn` with summed bound $B_1 + B_2$. -/
theorem HasBoundedDerivsOn.sub {a b : ℝ} {k : ℕ} {B₁ B₂ : ℝ} {f g : ℝ → ℂ}
    (hf : HasBoundedDerivsOn a b k B₁ f) (hg : HasBoundedDerivsOn a b k B₂ g) :
    HasBoundedDerivsOn a b k (B₁ + B₂) (fun r ↦ f r - g r) :=
  (hf.add hg.neg).congr_on fun r _ ↦ (sub_eq_add_neg (f r) (g r)).symm

/-- Closure of `CentralDifference.HasBoundedDerivsOn` under complex scalar multiplication
$r \mapsto c \, f(r)$. -/
theorem HasBoundedDerivsOn.const_mul {a b : ℝ} (c : ℂ) :
    ∀ {k : ℕ} {B : ℝ} {f : ℝ → ℂ},
      HasBoundedDerivsOn a b k B f → HasBoundedDerivsOn a b k (‖c‖ * B) (fun r ↦ c * f r)
  | 0, _, _, ⟨hc, hb⟩ =>
      ⟨continuousOn_const.mul hc,
        fun r hr ↦ (norm_mul c _).le.trans (mul_le_mul_of_nonneg_left (hb r hr) (norm_nonneg c))⟩
  | _ + 1, _, _, ⟨hc, hb, f', hd, hf'⟩ =>
      ⟨continuousOn_const.mul hc,
        fun r hr ↦ (norm_mul c _).le.trans (mul_le_mul_of_nonneg_left (hb r hr) (norm_nonneg c)),
        fun r ↦ c * f' r, fun r hr ↦ (hd r hr).const_mul c, hf'.const_mul c⟩

/-- Closure of `CentralDifference.HasBoundedDerivsOn` under pointwise complex conjugation. -/
theorem HasBoundedDerivsOn.conj {a b : ℝ} :
    ∀ {k : ℕ} {B : ℝ} {f : ℝ → ℂ},
      HasBoundedDerivsOn a b k B f → HasBoundedDerivsOn a b k B (fun r ↦ starRingEnd ℂ (f r))
  | 0, _, f, ⟨hc, hb⟩ =>
      ⟨Complex.continuous_conj.comp_continuousOn hc,
        fun r hr ↦ (Complex.norm_conj (f r)).le.trans (hb r hr)⟩
  | _ + 1, _, f, ⟨hc, hb, f', hd, hf'⟩ =>
      ⟨Complex.continuous_conj.comp_continuousOn hc,
        fun r hr ↦ (Complex.norm_conj (f r)).le.trans (hb r hr),
        fun r ↦ starRingEnd ℂ (f' r),
        fun r hr ↦ Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hd r hr),
        hf'.conj⟩

/-- Leibniz product rule for `CentralDifference.HasBoundedDerivsOn`: if $f$ and $g$ satisfy
order-$k$ bounds $B_1, B_2 \ge 0$, then $f \cdot g$ satisfies
`CentralDifference.HasBoundedDerivsOn` with bound $2^k B_1 B_2$. -/
theorem HasBoundedDerivsOn.mul {a b : ℝ} :
    ∀ {k : ℕ} {B₁ B₂ : ℝ} {f g : ℝ → ℂ},
      0 ≤ B₁ → 0 ≤ B₂ →
      HasBoundedDerivsOn a b k B₁ f → HasBoundedDerivsOn a b k B₂ g →
        HasBoundedDerivsOn a b k (2 ^ k * B₁ * B₂) (fun r ↦ f r * g r)
  | 0, _, _, f, g, hB₁, _, ⟨hcf, hbf⟩, ⟨hcg, hbg⟩ =>
      ⟨hcf.mul hcg, fun r hr ↦ by
        have hm := (norm_mul (f r) (g r)).le.trans
          (mul_le_mul (hbf r hr) (hbg r hr) (norm_nonneg _) hB₁)
        simpa only [pow_zero, one_mul, mul_assoc] using hm⟩
  | k + 1, B₁, B₂, f, g, hB₁, hB₂, ⟨hcf, hbf, f', hdf, hf'⟩, ⟨hcg, hbg, g', hdg, hg'⟩ => by
      have hf₀ : HasBoundedDerivsOn a b k B₁ f :=
        HasBoundedDerivsOn.of_le (k := k + 1) ⟨hcf, hbf, f', hdf, hf'⟩ (Nat.le_succ k)
      have hg₀ : HasBoundedDerivsOn a b k B₂ g :=
        HasBoundedDerivsOn.of_le (k := k + 1) ⟨hcg, hbg, g', hdg, hg'⟩ (Nat.le_succ k)
      have hprod_le : ∀ r ∈ Icc a b, ‖f r * g r‖ ≤ 2 ^ (k + 1) * B₁ * B₂ := fun r hr ↦ by
        have hpow : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have hfg : ‖f r * g r‖ ≤ B₁ * B₂ :=
          (norm_mul (f r) (g r)).le.trans (mul_le_mul (hbf r hr) (hbg r hr) (norm_nonneg _) hB₁)
        calc
          ‖f r * g r‖ ≤ 1 * (B₁ * B₂) := by linarith
          _ ≤ 2 ^ (k + 1) * (B₁ * B₂) := mul_le_mul_of_nonneg_right hpow (mul_nonneg hB₁ hB₂)
          _ = 2 ^ (k + 1) * B₁ * B₂ := by ring
      have hd_prod := (hf'.mul hB₁ hB₂ hg₀).add (hf₀.mul hB₁ hB₂ hg')
      have hB_eq : 2 ^ k * B₁ * B₂ + 2 ^ k * B₁ * B₂ = 2 ^ (k + 1) * B₁ * B₂ := by ring
      rw [hB_eq] at hd_prod
      exact ⟨hcf.mul hcg, hprod_le, fun r ↦ f' r * g r + f r * g' r,
        fun r hr ↦ (hdf r hr).mul (hdg r hr), hd_prod⟩

/-- Every oscillatory affine-phase exponential $r \mapsto \exp(\mathrm{i}(w r + \varphi_0))$
satisfies `CentralDifference.HasBoundedDerivsOn` of order $k$ and bound $(1 + |w|)^k$. -/
theorem HasBoundedDerivsOn.exp_phase (a b w φ₀ : ℝ) :
    ∀ (k : ℕ), HasBoundedDerivsOn a b k ((1 + |w|) ^ k)
      (fun r ↦ Complex.exp (Complex.I * ((w * r + φ₀ : ℝ) : ℂ)))
  | 0 => ⟨by fun_prop, fun r _ ↦ by
      dsimp only
      rw [pow_zero, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]⟩
  | k + 1 => by
      have h1 : (1 : ℝ) ≤ (1 + |w|) ^ (k + 1) := one_le_pow₀ (by linarith [abs_nonneg w])
      have hd : ∀ r ∈ Ioo a b, HasDerivAt
          (fun s ↦ Complex.exp (Complex.I * ((w * s + φ₀ : ℝ) : ℂ)))
          ((Complex.I * (w : ℂ)) * Complex.exp (Complex.I * ((w * r + φ₀ : ℝ) : ℂ))) r :=
        fun r _ ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ w * s + φ₀) w r :=
            (((hasDerivAt_id' r).const_mul w).add_const φ₀).congr_deriv (by ring)
          have hc : HasDerivAt (fun s : ℝ ↦ ((w * s + φ₀ : ℝ) : ℂ)) (w : ℂ) r :=
            (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hlin).congr_deriv
              (by simp only [Complex.ofRealCLM_apply])
          exact ((hc.const_mul Complex.I).cexp).congr_deriv (by ring)
      have hrec := (HasBoundedDerivsOn.exp_phase a b w φ₀ k).const_mul (Complex.I * (w : ℂ))
      have hle : ‖Complex.I * (w : ℂ)‖ * (1 + |w|) ^ k ≤ (1 + |w|) ^ (k + 1) := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, pow_succ']
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact ⟨by fun_prop, fun r _ ↦ by
        dsimp only; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; exact h1,
        _, hd, hrec.mono_bound hle⟩

/-- Concrete plane-wave witness $r \mapsto \exp(\mathrm{i} r)$ for
`CentralDifference.HasBoundedDerivsOn` on $[0, 1]$ at order $3$ and bound $8$. -/
theorem hasBoundedDerivsOn_exp_I :
    HasBoundedDerivsOn 0 1 3 8 (fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ))) := by
  have hexp := HasBoundedDerivsOn.exp_phase 0 1 1 0 3
  have hbound : (1 + |(1 : ℝ)|) ^ 3 ≤ 8 := by norm_num
  refine (hexp.mono_bound hbound).congr_on fun r _ ↦ ?_
  simp only [one_mul, add_zero]

/-- Distinctness of the plane wave $r \mapsto \exp(\mathrm{i} r)$ at the endpoints $0$ and $1$. -/
theorem exp_I_zero_ne_one :
    Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) ≠ Complex.exp (Complex.I * ((1 : ℝ) : ℂ)) := by
  intro h
  have him := congr_arg Complex.im h
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.one_im,
    mul_comm Complex.I, Complex.exp_ofReal_mul_I_im] at him
  linarith [Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])]

/-- Non-constant positive witness for `CentralDifference.HasBoundedDerivsOn`: there exists
$f : \mathbb{R} \to \mathbb{C}$ with $f(0) \ne f(1)$ satisfying
`CentralDifference.HasBoundedDerivsOn` on $[0, 1]$ at order $3$ and bound $8$. -/
theorem exists_hasBoundedDerivsOn :
    ∃ f : ℝ → ℂ, f 0 ≠ f 1 ∧ HasBoundedDerivsOn 0 1 3 8 f :=
  ⟨fun r ↦ Complex.exp (Complex.I * (r : ℂ)), exp_I_zero_ne_one, hasBoundedDerivsOn_exp_I⟩

/-- Negative witness demonstrating that `CentralDifference.HasBoundedDerivsOn` is non-tautological
at the exact parameter tuple $(0, 1, 3, 8)$. -/
theorem exists_not_hasBoundedDerivsOn :
    ∃ f : ℝ → ℂ, ¬ HasBoundedDerivsOn 0 1 3 8 f := by
  refine ⟨fun _ ↦ (9 : ℂ), fun h ↦ ?_⟩
  have h0 := h.norm_le (r := 0) ⟨le_rfl, zero_le_one⟩
  norm_num at h0

end BoundedInteriorDerivativesAndWitnesses

section TaylorRemainderEstimates

/-- First-order central finite-difference bound $\|D_1^\delta f(s)\| \le B$ for all
$\delta \in \mathbb{R}$ under `CentralDifference.HasBoundedDerivsOn` of order $1$ and bound
$B \ge 0$ on $[s - |\delta|, s + |\delta|]$. -/
theorem norm_centralDiff1_le_of_hasBoundedDerivsOn {f : ℝ → ℂ} {s δ B : ℝ}
    (hB : 0 ≤ B) (hf : HasBoundedDerivsOn (s - |δ|) (s + |δ|) 1 B f) :
    ‖centralDiff1 f s δ‖ ≤ B := by
  by_cases hδ : δ = 0
  · subst hδ
    simp only [centralDiff1_apply, add_zero, sub_zero, sub_self, mul_zero, Complex.ofReal_zero,
      div_zero, norm_zero, hB]
  · obtain ⟨hcf, _, f', hdf, hf'⟩ := hf
    exact norm_centralDiff1_le_of_interior hδ hcf hdf
      fun r hr ↦ hf'.norm_le (Ioo_subset_Icc_self hr)

/-- Second-order symmetric stencil bound $\|f(s + \delta) - 2 f(s) + f(s - \delta)\| \le 2 B
\delta^2$ under `CentralDifference.HasBoundedDerivsOn` of order $2$ and bound $B \ge 0$ on
$[s - |\delta|, s + |\delta|]$. -/
theorem norm_stencil2_le_of_hasBoundedDerivsOn {f : ℝ → ℂ} {s δ B : ℝ}
    (hB : 0 ≤ B) (hf : HasBoundedDerivsOn (s - |δ|) (s + |δ|) 2 B f) :
    ‖f (s + δ) - 2 * f s + f (s - δ)‖ ≤ 2 * B * δ ^ 2 := by
  obtain ⟨hcf, _, f₁, hdf, hcf₁, _, f₂, hdf₁, hf₂⟩ := hf
  exact norm_stencil2_le_of_interior hB hcf hdf hcf₁ hdf₁
    fun r hr ↦ hf₂.norm_le (Ioo_subset_Icc_self hr)

/-- Symmetric midpoint-average error bound
$\|\frac{1}{2}(f(s + \delta) + f(s - \delta)) - f(s)\| \le B \delta^2$ under
`CentralDifference.HasBoundedDerivsOn` of order $2$ and bound $B \ge 0$ on
$[s - |\delta|, s + |\delta|]$. -/
theorem norm_avg_sub_le_of_hasBoundedDerivsOn {f : ℝ → ℂ} {s δ B : ℝ}
    (hB : 0 ≤ B) (hf : HasBoundedDerivsOn (s - |δ|) (s + |δ|) 2 B f) :
    ‖(f (s + δ) + f (s - δ)) / 2 - f s‖ ≤ B * δ ^ 2 := by
  have hrew : (f (s + δ) + f (s - δ)) / 2 - f s = (f (s + δ) - 2 * f s + f (s - δ)) / 2 := by ring
  rw [hrew, norm_div, Complex.norm_ofNat]
  linarith [norm_stencil2_le_of_hasBoundedDerivsOn hB hf]

/-- First-order central difference remainder bound $\|D_1^\delta f(s) - f_1(s)\| \le B \delta^2$
when $f_1$ satisfies `CentralDifference.HasBoundedDerivsOn` of order $2$. -/
theorem norm_centralDiff1_sub_le_of_boundedDerivsOn {f f₁ : ℝ → ℂ} {s δ B : ℝ}
    (hδ : δ ≠ 0) (hB : 0 ≤ B) (hcf : ContinuousOn f (Icc (s - |δ|) (s + |δ|)))
    (hdf : ∀ r ∈ Ioo (s - |δ|) (s + |δ|), HasDerivAt f (f₁ r) r)
    (hf₁ : HasBoundedDerivsOn (s - |δ|) (s + |δ|) 2 B f₁) :
    ‖centralDiff1 f s δ - f₁ s‖ ≤ B * δ ^ 2 := by
  obtain ⟨hcf₁, _, f₂, hdf₁, hcf₂, _, f₃, hdf₂, hf₃⟩ := hf₁
  exact norm_centralDiff1_sub_le_of_interior hδ hB hcf hdf hcf₁ hdf₁ hcf₂ hdf₂
    fun r hr ↦ hf₃.norm_le (Ioo_subset_Icc_self hr)

/-- Second-order central difference remainder bound $\|D_2^\delta f(s) - f_2(s)\| \le 2 B \delta^2$
when $f_2$ satisfies `CentralDifference.HasBoundedDerivsOn` of order $2$. -/
theorem norm_centralDiff2_sub_le_of_boundedDerivsOn {f f₁ f₂ : ℝ → ℂ} {s δ B : ℝ}
    (hδ : δ ≠ 0) (hB : 0 ≤ B) (hcf : ContinuousOn f (Icc (s - |δ|) (s + |δ|)))
    (hdf : ∀ r ∈ Ioo (s - |δ|) (s + |δ|), HasDerivAt f (f₁ r) r)
    (hcf₁ : ContinuousOn f₁ (Icc (s - |δ|) (s + |δ|)))
    (hdf₁ : ∀ r ∈ Ioo (s - |δ|) (s + |δ|), HasDerivAt f₁ (f₂ r) r)
    (hf₂ : HasBoundedDerivsOn (s - |δ|) (s + |δ|) 2 B f₂) :
    ‖centralDiff2 f s δ - f₂ s‖ ≤ 2 * B * δ ^ 2 := by
  obtain ⟨hcf₂, _, f₃, hdf₂, hcf₃, _, f₄, hdf₃, hf₄⟩ := hf₂
  exact norm_centralDiff2_sub_le_of_interior hδ hB hcf hdf hcf₁ hdf₁ hcf₂ hdf₂ hcf₃ hdf₃
    fun r hr ↦ hf₄.norm_le (Ioo_subset_Icc_self hr)

/-- Order-$3$ `CentralDifference.HasBoundedDerivsOn` bound $\|D_1^\delta f(s) - v_1\| \le B
\delta^2$ whenever $f$ has derivative $v_1$ at $s$ via `HasDerivAt`. -/
theorem norm_centralDiff1_sub_of_order3 {f : ℝ → ℂ} {s δ B : ℝ} {v₁ : ℂ}
    (hδ : δ ≠ 0) (hB : 0 ≤ B) (hf : HasBoundedDerivsOn (s - |δ|) (s + |δ|) 3 B f)
    (hds : HasDerivAt f v₁ s) :
    ‖centralDiff1 f s δ - v₁‖ ≤ B * δ ^ 2 := by
  obtain ⟨hcf, _, f₁, hdf, hf₁⟩ := hf
  have hs : s ∈ Ioo (s - |δ|) (s + |δ|) :=
    ⟨by linarith [abs_pos.mpr hδ], by linarith [abs_pos.mpr hδ]⟩
  rw [← (hdf s hs).unique hds]
  exact norm_centralDiff1_sub_le_of_boundedDerivsOn hδ hB hcf hdf hf₁

/-- Order-$4$ `CentralDifference.HasBoundedDerivsOn` bound $\|D_2^\delta f(s) - v_2\| \le 2 B
\delta^2$ whenever $f$ has interior first derivative $g_1$ on $(s - |\delta|, s + |\delta|)$ and
$g_1$ has derivative $v_2$ at $s$ via `HasDerivAt`. -/
theorem norm_centralDiff2_sub_of_order4 {f g₁ : ℝ → ℂ} {s δ B : ℝ} {v₂ : ℂ}
    (hδ : δ ≠ 0) (hB : 0 ≤ B) (hf : HasBoundedDerivsOn (s - |δ|) (s + |δ|) 4 B f)
    (hd1 : ∀ r ∈ Ioo (s - |δ|) (s + |δ|), HasDerivAt f (g₁ r) r)
    (hd2s : HasDerivAt g₁ v₂ s) :
    ‖centralDiff2 f s δ - v₂‖ ≤ 2 * B * δ ^ 2 := by
  obtain ⟨hcf, _, f₁, hdf, hcf₁, _, f₂, hdf₁, hf₂⟩ := hf
  have hs : s ∈ Ioo (s - |δ|) (s + |δ|) :=
    ⟨by linarith [abs_pos.mpr hδ], by linarith [abs_pos.mpr hδ]⟩
  have hev : f₁ =ᶠ[𝓝 s] g₁ := Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2)
    fun r hr ↦ (hdf r hr).unique (hd1 r hr)
  have hd2_eq : f₂ s = v₂ := ((hdf₁ s hs).congr_of_eventuallyEq hev.symm).unique hd2s
  rw [← hd2_eq]
  exact norm_centralDiff2_sub_le_of_boundedDerivsOn hδ hB hcf hdf hcf₁ hdf₁ hf₂

/-- Second-order unfolding identity for `iteratedDeriv` on $\mathbb{R} \to \mathbb{C}$. -/
theorem iteratedDeriv_two_eq_deriv_deriv (g : ℝ → ℂ) (x : ℝ) :
    iteratedDeriv 2 g x = deriv (deriv g) x := by
  have h2 : (2 : ℕ) = 1 + 1 := rfl
  rw [h2, iteratedDeriv_succ, iteratedDeriv_one]

/-- Third-order unfolding identity for `iteratedDeriv` on $\mathbb{R} \to \mathbb{C}$. -/
theorem iteratedDeriv_three_eq_deriv_three (g : ℝ → ℂ) (x : ℝ) :
    iteratedDeriv 3 g x = deriv (deriv (deriv g)) x := by
  have h3 : (3 : ℕ) = 2 + 1 := rfl
  rw [h3, iteratedDeriv_succ, funext (iteratedDeriv_two_eq_deriv_deriv g)]

/-- Every globally $C^2$ function $\psi : \mathbb{R} \to \mathbb{C}$ whose zeroth, first, and
second derivatives are bounded by $M$ satisfies `CentralDifference.HasBoundedDerivsOn` of order $2$
and bound $M$. -/
theorem hasBoundedDerivsOn_two_of_contDiff_two {ψ : ℝ → ℂ} {a b M : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (h0 : ∀ y : ℝ, ‖ψ y‖ ≤ M)
    (h1 : ∀ y : ℝ, ‖deriv ψ y‖ ≤ M) (h2 : ∀ y : ℝ, ‖deriv (deriv ψ) y‖ ≤ M) :
    HasBoundedDerivsOn a b 2 M ψ := by
  have hc1 : ContDiff ℝ 1 ψ := hψ.of_le one_le_two
  have h2eq : (2 : WithTop ℕ∞) = 1 + 1 := rfl
  have hdc1 : ContDiff ℝ 1 (deriv ψ) := (h2eq ▸ hψ).deriv'
  have h1eq : (1 : WithTop ℕ∞) = 0 + 1 := rfl
  have hddc0 : ContDiff ℝ 0 (deriv (deriv ψ)) := (h1eq ▸ hdc1).deriv'
  exact ⟨hψ.continuous.continuousOn, fun y _ ↦ h0 y, deriv ψ,
    fun y _ ↦ (hc1.differentiable one_ne_zero y).hasDerivAt,
    hdc1.continuous.continuousOn, fun y _ ↦ h1 y, deriv (deriv ψ),
    fun y _ ↦ (hdc1.differentiable one_ne_zero y).hasDerivAt,
    hddc0.continuous.continuousOn, fun y _ ↦ h2 y⟩

/-- First-order central finite-difference bound $\|D_1^\delta g(s)\| \le B_1$ for $\delta \ne 0$
and $g \in C^1(\mathbb{R}; \mathbb{C})$ with $\|g'\| \le B_1$ on $[s - |\delta|, s + |\delta|]$. -/
theorem norm_centralDiff1_le {g : ℝ → ℂ} {s δ B₁ : ℝ} (hδ : δ ≠ 0)
    (hg : ContDiff ℝ 1 g) (hbound : ∀ r ∈ Icc (s - |δ|) (s + |δ|), ‖deriv g r‖ ≤ B₁) :
    ‖centralDiff1 g s δ‖ ≤ B₁ :=
  norm_centralDiff1_le_of_interior hδ hg.continuous.continuousOn
    (fun r _ ↦ (hg.differentiable one_ne_zero r).hasDerivAt)
    (fun r hr ↦ hbound r (Ioo_subset_Icc_self hr))

/-- Second-order symmetric stencil bound
$\|g(s + \delta) - 2 g(s) + g(s - \delta)\| \le 2 B_2 \delta^2$ for
$g \in C^2(\mathbb{R}; \mathbb{C})$ with $\|g''\| \le B_2$ ($B_2 \ge 0$) on
$[s - |\delta|, s + |\delta|]$. -/
theorem norm_sub_two_mul_add_le {g : ℝ → ℂ} {s δ B₂ : ℝ} (hB₂ : 0 ≤ B₂)
    (hg : ContDiff ℝ 2 g) (hbound : ∀ r ∈ Icc (s - |δ|) (s + |δ|), ‖deriv (deriv g) r‖ ≤ B₂) :
    ‖g (s + δ) - 2 * g s + g (s - δ)‖ ≤ 2 * B₂ * δ ^ 2 := by
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := rfl
  have hdg : ContDiff ℝ 1 (deriv g) := (h2 ▸ hg).deriv'
  exact norm_stencil2_le_of_interior hB₂ hg.continuous.continuousOn
    (fun r _ ↦ ((hg.of_le one_le_two).differentiable one_ne_zero r).hasDerivAt)
    hdg.continuous.continuousOn (fun r _ ↦ (hdg.differentiable one_ne_zero r).hasDerivAt)
    (fun r hr ↦ hbound r (Ioo_subset_Icc_self hr))

/-- Second-order central difference quotient bound $\|D_2^\delta g(s)\| \le 2 B_2$ for
$\delta \ne 0$ and $g \in C^2(\mathbb{R}; \mathbb{C})$. -/
theorem norm_centralDiff2_le {g : ℝ → ℂ} {s δ B₂ : ℝ} (hδ : δ ≠ 0) (hB₂ : 0 ≤ B₂)
    (hg : ContDiff ℝ 2 g) (hbound : ∀ r ∈ Icc (s - |δ|) (s + |δ|), ‖deriv (deriv g) r‖ ≤ B₂) :
    ‖centralDiff2 g s δ‖ ≤ 2 * B₂ := by
  rw [centralDiff2_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg δ)]
  exact (div_le_iff₀ (sq_pos_of_ne_zero hδ)).mpr (norm_sub_two_mul_add_le hB₂ hg hbound)

/-- First-order central difference remainder bound $\|R_1^\delta g(s)\| \le B_3 \delta^2$ for
$\delta \ne 0$ and $g \in C^3(\mathbb{R}; \mathbb{C})$ with $\|g'''\| \le B_3$ ($B_3 \ge 0$) on
$[s - |\delta|, s + |\delta|]$. -/
theorem norm_centralDiff1Rem_le {g : ℝ → ℂ} {s δ B₃ : ℝ} (hδ : δ ≠ 0) (hB₃ : 0 ≤ B₃)
    (hg : ContDiff ℝ 3 g)
    (hbound : ∀ r ∈ Icc (s - |δ|) (s + |δ|), ‖deriv (deriv (deriv g)) r‖ ≤ B₃) :
    ‖centralDiff1Rem g s δ‖ ≤ B₃ * δ ^ 2 := by
  have h3 : (3 : WithTop ℕ∞) = 2 + 1 := rfl
  have hdg : ContDiff ℝ 2 (deriv g) := (h3 ▸ hg).deriv'
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := rfl
  have hddg : ContDiff ℝ 1 (deriv (deriv g)) := (h2 ▸ hdg).deriv'
  rw [centralDiff1Rem_apply]
  exact norm_centralDiff1_sub_le_of_interior hδ hB₃ hg.continuous.continuousOn
    (fun r _ ↦ ((hg.of_le (by norm_num)).differentiable one_ne_zero r).hasDerivAt)
    hdg.continuous.continuousOn
    (fun r _ ↦ ((hdg.of_le one_le_two).differentiable one_ne_zero r).hasDerivAt)
    hddg.continuous.continuousOn (fun r _ ↦ (hddg.differentiable one_ne_zero r).hasDerivAt)
    (fun r hr ↦ hbound r (Ioo_subset_Icc_self hr))

end TaylorRemainderEstimates

section ParametricPartialsAndPeriodicStripBounds

/-- Right-shift `HasDerivAt` identity $(y \mapsto g(y + \delta))'(x) = g'(x + \delta)$ for
$g \in C^1(\mathbb{R}; \mathbb{C})$. -/
theorem hasDerivAt_shift_1D {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) (x δ : ℝ) :
    HasDerivAt (fun y ↦ g (y + δ)) (deriv g (x + δ)) x :=
  ((hg.differentiable one_ne_zero) (x + δ)).hasDerivAt.comp_add_const x δ

/-- Left-shift `HasDerivAt` identity $(y \mapsto g(y - \delta))'(x) = g'(x - \delta)$ for
$g \in C^1(\mathbb{R}; \mathbb{C})$. -/
theorem hasDerivAt_sub_shift_1D {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) (x δ : ℝ) :
    HasDerivAt (fun y ↦ g (y - δ)) (deriv g (x - δ)) x :=
  ((hg.differentiable one_ne_zero) (x - δ)).hasDerivAt.comp_sub_const x δ

/-- Partial differentiation in the first factor lowers $C^{n+1}$ regularity on
$\mathbb{R} \times E$ to $C^n$ for any real normed space $E$. -/
theorem contDiff_deriv_fst_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {F : ℝ × E → ℂ} (hF : ContDiff ℝ (((n + 1 : ℕ) : WithTop ℕ∞)) F) :
    ContDiff ℝ (n : WithTop ℕ∞) (fun p : ℝ × E ↦ deriv (fun s ↦ F (s, p.2)) p.1) := by
  have heq : (fun p : ℝ × E ↦ deriv (fun s ↦ F (s, p.2)) p.1) =
      fun p : ℝ × E ↦ fderiv ℝ F p (1, 0) := by
    ext ⟨t, e⟩
    have hdiff : DifferentiableAt ℝ F (t, e) :=
      (hF.of_le (by exact_mod_cast Nat.le_add_left 1 n)).differentiable one_ne_zero (t, e)
    have hcurve : HasDerivAt (fun s : ℝ ↦ (s, e)) ((1 : ℝ), (0 : E)) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t e)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt t hcurve).deriv
  rw [heq]
  have hfderiv : ContDiff ℝ (n : WithTop ℕ∞) (fderiv ℝ F) :=
    hF.fderiv_right (by exact_mod_cast le_rfl)
  exact (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : E))).contDiff.comp hfderiv

/-- Iterated partial differentiation of order $m$ in the first factor lowers $C^{m+n}$ regularity
on $\mathbb{R} \times E$ to $C^n$. -/
theorem contDiff_iteratedDeriv_fst_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (m n : ℕ) {F : ℝ × E → ℂ},
      ContDiff ℝ (((m + n : ℕ) : WithTop ℕ∞)) F →
        ContDiff ℝ (n : WithTop ℕ∞)
          (fun p : ℝ × E ↦ iteratedDeriv m (fun s ↦ F (s, p.2)) p.1)
  | 0, _, _, hF => by simpa only [iteratedDeriv_zero, zero_add, Prod.mk.eta] using hF
  | m + 1, n, F, hF => by
      have hm : ContDiff ℝ (((n + 1 : ℕ) : WithTop ℕ∞))
          (fun p : ℝ × E ↦ iteratedDeriv m (fun s ↦ F (s, p.2)) p.1) := by
        refine contDiff_iteratedDeriv_fst_param m (n + 1) ?_
        convert hF using 2; omega
      simpa only [iteratedDeriv_succ] using contDiff_deriv_fst_param hm

/-- Clairaut symmetry of mixed partial derivatives $\partial_x(\partial_t f) =
\partial_t(\partial_x f)$ for $f \in C^2(\mathbb{R}^2; E)$ valued in any real normed space $E$. -/
theorem deriv_snd_deriv_fst_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : ContDiff ℝ 2 (Function.uncurry f)) (t x : ℝ) :
    deriv (fun y ↦ deriv (fun s ↦ f s y) t) x = deriv (fun s ↦ deriv (f s) x) t := by
  let F : ℝ × ℝ → E := Function.uncurry f
  have h1_fst : ∀ y : ℝ, deriv (fun s ↦ f s y) t = fderiv ℝ F (t, y) (1, 0) := fun y ↦ by
    have hd : DifferentiableAt ℝ F (t, y) :=
      (hf.of_le one_le_two).differentiable one_ne_zero (t, y)
    have hc : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, 0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
    exact (hd.hasFDerivAt.comp_hasDerivAt t hc).deriv
  have h1_snd : ∀ s : ℝ, deriv (f s) x = fderiv ℝ F (s, x) (0, 1) := fun s ↦ by
    have hd : DifferentiableAt ℝ F (s, x) :=
      (hf.of_le one_le_two).differentiable one_ne_zero (s, x)
    have hc : HasDerivAt (fun y : ℝ ↦ (s, y)) (0, 1) x :=
      (hasDerivAt_const x s).prodMk (hasDerivAt_id' x)
    exact (hd.hasFDerivAt.comp_hasDerivAt x hc).deriv
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ F) := hf.fderiv_right (by norm_num)
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) (t, x) := hfderiv.differentiable one_ne_zero (t, x)
  have h2_lhs : deriv (fun y ↦ deriv (fun s ↦ f s y) t) x =
      fderiv ℝ (fderiv ℝ F) (t, x) (0, 1) (1, 0) := by
    rw [funext h1_fst]
    have hc : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id' x)
    have hcomp := ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (t, x)
      hdf.hasFDerivAt).comp_hasDerivAt x hc
    exact hcomp.deriv
  have h2_rhs : deriv (fun s ↦ deriv (f s) x) t =
      fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, 1) := by
    rw [funext h1_snd]
    have hc : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    have hcomp := ((ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (t, x)
      hdf.hasFDerivAt).comp_hasDerivAt t hc
    exact hcomp.deriv
  rw [h2_lhs, h2_rhs]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (1, 0)

/-- Preservation of $C^n$ regularity over $\mathbb{R}$ under complex-cast squared modulus
$p \mapsto (\|F(p)\|^2 : \mathbb{C})$. -/
theorem contDiff_normSq_complex_fn {n : WithTop ℕ∞} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℂ} (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (fun p : E ↦ ((‖F p‖ ^ 2 : ℝ) : ℂ)) := by
  have heq : (fun p : E ↦ ((‖F p‖ ^ 2 : ℝ) : ℂ)) =
      fun p : E ↦ Complex.ofRealCLM ((Complex.reCLM (F p)) ^ 2 + (Complex.imCLM (F p)) ^ 2) := by
    ext p
    simp only [Complex.ofRealCLM_apply, Complex.sq_norm, Complex.normSq_apply,
      Complex.reCLM_apply, Complex.imCLM_apply]
    congr 1; ring
  rw [heq]
  exact Complex.ofRealCLM.contDiff.comp
    (((Complex.reCLM.contDiff.comp hF).pow 2).add ((Complex.imCLM.contDiff.comp hF).pow 2))

/-- Uniform norm bound on $[t_1, t_2] \times \mathbb{R}$ for any jointly continuous field
$G : \mathbb{R} \to \mathbb{R} \to \mathbb{C}$ whose spatial slices $G(t, \cdot)$ are $L$-periodic
($L > 0$). -/
theorem exists_strip_bound_of_periodic_continuous {L : ℝ} (hL : 0 < L) (t₁ t₂ : ℝ)
    {G : ℝ → ℝ → ℂ} (hper : ∀ t : ℝ, Function.Periodic (G t) L)
    (hcont : Continuous (Function.uncurry G)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc t₁ t₂, ∀ x : ℝ, ‖G t x‖ ≤ B := by
  have hcomp : IsCompact (Icc t₁ t₂ ×ˢ Icc 0 L) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B₀, hB₀⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B₀ 0, le_max_right _ _, fun t ht x ↦ ?_⟩
  let m : ℤ := ⌊x / L⌋
  have hm_le : (m : ℝ) * L ≤ x := (le_div_iff₀ hL).mp (Int.floor_le (x / L))
  have hx_lt : x < ((m : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x / L))
  have hshift : G t x = G t (x - (m : ℝ) * L) := by
    have h1 := (hper t).int_mul m (x - (m : ℝ) * L)
    have h2 : x - (m : ℝ) * L + (m : ℝ) * L = x := by ring
    rwa [h2] at h1
  rw [hshift]
  have hmem : (t, x - (m : ℝ) * L) ∈ Icc t₁ t₂ ×ˢ Icc 0 L := ⟨ht, ⟨by linarith, by linarith⟩⟩
  exact (hB₀ (t, x - (m : ℝ) * L) hmem).trans (le_max_left _ _)

/-- Uniform norm bound on $[t_1, t_2] \times \mathbb{R}$ for any jointly continuous field
$G : \mathbb{R} \to \mathbb{R} \to \mathbb{C}$ whose spatial slices $G(t, \cdot)$ are
$2\pi$-periodic. -/
theorem exists_strip_bound_of_two_pi_periodic (t₁ t₂ : ℝ) {G : ℝ → ℝ → ℂ}
    (hper : ∀ t : ℝ, Function.Periodic (G t) (2 * Real.pi))
    (hcont : Continuous (Function.uncurry G)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc t₁ t₂, ∀ x : ℝ, ‖G t x‖ ≤ B :=
  exists_strip_bound_of_periodic_continuous Real.two_pi_pos t₁ t₂ hper hcont

/-- Spatial $L$-periodicity is preserved by iterated differentiation of any order $m$ with respect
to the first (temporal) variable. -/
theorem isPeriodic_iteratedDeriv_fst {L : ℝ} :
    ∀ (m : ℕ) {G : ℝ → ℝ → ℂ},
      (∀ t : ℝ, Function.Periodic (G t) L) →
      ∀ t : ℝ, Function.Periodic (fun x ↦ iteratedDeriv m (fun s ↦ G s x) t) L
  | 0, _, hper, t => fun x ↦ by simpa only [iteratedDeriv_zero] using hper t x
  | _ + 1, G, hper, _ => fun x ↦ by
      have hfun : (fun s ↦ G s (x + L)) = fun s ↦ G s x := funext fun s ↦ hper s x
      simp only [hfun]

end ParametricPartialsAndPeriodicStripBounds

end CentralDifference
