module

public import PaperLib.Analysis.EllipticGamma.HyperbolicBetaDifference
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Data.Fin.VecNotation

/-!
# Doubly-Periodic Liouville Constancy and Proportionality for the Hyperbolic Beta Integral

This module establishes the global proportionality theorem for the univariate hyperbolic beta
integral built from Ruijsenaars' continued hyperbolic gamma function
`EllipticGamma.hyperbolicGammaMer` in the modular region $\mathrm{Im}(\omega_1 / \omega_2) > 0$
with $\mathrm{Re}(\omega_1), \mathrm{Re}(\omega_2) > 0$.

Starting from the period difference equations and line holomorphicity proved in
`PaperLib.Analysis.EllipticGamma.HyperbolicBetaDifference`, we show that on a small admissible
polydisc the ratio of `hyperbolicBetaIntegralVal` to `hyperbolicBetaRHS` extends to a bounded
entire doubly-periodic function in the first variable, hence is constant by Liouville's theorem.
Combining permutation symmetry in all four parameters with the one-variable identity theorem along
complex affine lines yields a constant $C = C(\omega_1, \omega_2)$ such that
`hyperbolicBetaIntegralVal ω₁ ω₂ a = C * hyperbolicBetaRHS ω₁ ω₂ a` on the entire convergence
domain. All proofs use standard Lean axioms only.

## Main declarations

* `EllipticGamma.exists_const_hyperbolicBetaIntegralVal_eq_mul_rhs`: global proportionality on the
  convergence domain.
-/

public section

namespace EllipticGamma

open PaperLib.EllipticGamma
open Complex Filter Set
open scoped Topology Real

private theorem re_div_pos_of_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < (1 / w).re := by
  rw [one_div, Complex.inv_re]
  exact div_pos hw (Complex.normSq_pos.mpr fun h ↦ by simp [h] at hw)

private theorem prod_Ioi_fin4 (g : Fin 4 → Fin 4 → ℂ) :
    (∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, g j k) =
      g 0 1 * g 0 2 * g 0 3 * g 1 2 * g 1 3 * g 2 3 := by
  have h0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have h1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have h2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have h3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  rw [Fin.prod_univ_four, h0, h1, h2, h3]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Finset.prod_empty, mul_one, Fin.reduceEq, or_self, not_false_eq_true]
  ring

private theorem isOpen_lineDom (ω₁ ω₂ : ℂ) (b d : Fin 4 → ℂ) :
    IsOpen { ζ : ℂ | (∀ j : Fin 4, 0 < (b j + ζ * d j).re) ∧
      ((∑ j : Fin 4, (b j + ζ * d j) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0 } := by
  have h1 : IsOpen { ζ : ℂ | ∀ j : Fin 4, 0 < (b j + ζ * d j).re } := by
    rw [show { ζ : ℂ | ∀ j : Fin 4, 0 < (b j + ζ * d j).re } =
      ⋂ j : Fin 4, { ζ : ℂ | 0 < (b j + ζ * d j).re } by ext; simp]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (by fun_prop)
  have hφ : Continuous (fun ζ : ℂ ↦
      ((∑ j : Fin 4, (b j + ζ * d j) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re) := by
    simp only [Fin.sum_univ_four]; fun_prop
  exact h1.inter (isOpen_lt hφ continuous_const)

/-! ### Section 4: Doubly-Periodic Liouville Constancy and Global Proportionality -/

private theorem not_mem_hyperbolicGammaZeros_of_re_div_mul_lt {z ω₁ ω₂ : ℂ}
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re)
    (hz : (z / (ω₁ * ω₂)).re < ((ω₁ + ω₂) / (ω₁ * ω₂)).re) :
    z ∉ hyperbolicGammaZeros ω₁ ω₂ := by
  rw [mem_hyperbolicGammaZeros_iff]; rintro ⟨m, n, rfl⟩
  have hω₁_ne : ω₁ ≠ 0 := fun h ↦ by simp [h] at hω₁
  have hω₂_ne : ω₂ ≠ 0 := fun h ↦ by simp [h] at hω₂
  rw [show (((m + 1 : ℕ) : ℂ) * ω₁ + ((n + 1 : ℕ) : ℂ) * ω₂) / (ω₁ * ω₂) =
        (((m + 1 : ℕ) : ℝ) : ℂ) * (1 / ω₂) + (((n + 1 : ℕ) : ℝ) : ℂ) * (1 / ω₁) by
        push_cast; field_simp [hω₁_ne, hω₂_ne],
      show (ω₁ + ω₂) / (ω₁ * ω₂) = 1 / ω₂ + 1 / ω₁ by field_simp [hω₁_ne, hω₂_ne],
      Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hz
  have ha1 := re_div_pos_of_re_pos hω₂; have ha2 := re_div_pos_of_re_pos hω₁
  push_cast at hz; nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]

private noncomputable def smallDelta (ω₁ ω₂ : ℂ) : ℝ :=
  min (min (1 / ω₂).re (1 / ω₁).re)
    (ω₂.re / (ω₁.re / (1 / ω₂).re + ω₂.re / (1 / ω₁).re)) / 4

private theorem smallDelta_pos {ω₁ ω₂ : ℂ} (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) :
    0 < smallDelta ω₁ ω₂ := by
  have ha1 := re_div_pos_of_re_pos hω₂; have ha2 := re_div_pos_of_re_pos hω₁
  unfold smallDelta; positivity

private def smallBox (ω₁ ω₂ : ℂ) : Set ℂ :=
  { z : ℂ | 0 < z.re ∧ 0 < (z / (ω₁ * ω₂)).re ∧ (z / (ω₁ * ω₂)).re < smallDelta ω₁ ω₂ }

private def sliceDom (ω₁ ω₂ a₁ a₂ a₃ : ℂ) : Set ℂ :=
  { z : ℂ | 0 < z.re ∧ ((z + a₁ + a₂ + a₃ - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0 }

private theorem isOpen_smallBox (ω₁ ω₂ : ℂ) : IsOpen (smallBox ω₁ ω₂) := by
  have hc : Continuous (fun z : ℂ ↦ (z / (ω₁ * ω₂)).re) := by fun_prop
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const))

private theorem isOpen_sliceDom (ω₁ ω₂ a₁ a₂ a₃ : ℂ) : IsOpen (sliceDom ω₁ ω₂ a₁ a₂ a₃) := by
  have hc : Continuous (fun z : ℂ ↦ ((z + a₁ + a₂ + a₃ - (ω₁ + ω₂)) / (ω₁ * ω₂)).re) := by fun_prop
  exact (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt hc continuous_const)

private theorem convex_re_affine_pos (c d : ℂ) : Convex ℝ { z : ℂ | 0 < (c + z * d).re } := by
  intro x hx y hy r s hr hs hrs
  have hx' : 0 < (c + x * d).re := hx; have hy' : 0 < (c + y * d).re := hy
  have hrsC : (r : ℂ) + (s : ℂ) = 1 := by exact_mod_cast hrs
  have hlin : c + (r • x + s • y) * d = (r : ℂ) * (c + x * d) + (s : ℂ) * (c + y * d) := by
    simp only [Complex.real_smul]; linear_combination -c * hrsC
  change 0 < (c + (r • x + s • y) * d).re
  rw [hlin, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rcases eq_or_lt_of_le hr with rfl | hr'
  · simp only [zero_add] at hrs; subst hrs; simpa using hy'
  · nlinarith

private theorem convex_sliceDom (ω₁ ω₂ a₁ a₂ a₃ : ℂ) : Convex ℝ (sliceDom ω₁ ω₂ a₁ a₂ a₃) := by
  have h1 : { z : ℂ | 0 < z.re } = { z : ℂ | 0 < (0 + z * 1).re } := by ext; simp
  have h2 : { z : ℂ | ((z + a₁ + a₂ + a₃ - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0 } =
      { z : ℂ | 0 < (((ω₁ + ω₂ - (a₁ + a₂ + a₃)) / (ω₁ * ω₂)) + z * (-(ω₁ * ω₂)⁻¹)).re } := by
    ext z; simp only [Set.mem_ofPred_eq]
    rw [show ((ω₁ + ω₂ - (a₁ + a₂ + a₃)) / (ω₁ * ω₂)) + z * (-(ω₁ * ω₂)⁻¹) =
      -((z + a₁ + a₂ + a₃ - (ω₁ + ω₂)) / (ω₁ * ω₂)) by ring, Complex.neg_re, neg_pos]
  exact (h1 ▸ convex_re_affine_pos 0 1).inter (h2 ▸ convex_re_affine_pos _ _)

private theorem mem_smallBox_basePoint {ω₁ ω₂ : ℂ} (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) :
    ((smallDelta ω₁ ω₂ / (2 * ((1 / ω₂).re + (1 / ω₁).re)) : ℝ) : ℂ) * (ω₁ + ω₂) ∈
      smallBox ω₁ ω₂ := by
  have hω₁_ne : ω₁ ≠ 0 := fun h ↦ by simp [h] at hω₁
  have hω₂_ne : ω₂ ≠ 0 := fun h ↦ by simp [h] at hω₂
  have ha1 := re_div_pos_of_re_pos hω₂; have ha2 := re_div_pos_of_re_pos hω₁
  have hδ := smallDelta_pos hω₁ hω₂
  set c : ℝ := smallDelta ω₁ ω₂ / (2 * ((1 / ω₂).re + (1 / ω₁).re))
  have hc : 0 < c := by positivity
  have hdiv : ((c : ℂ) * (ω₁ + ω₂)) / (ω₁ * ω₂) = (c : ℂ) * (1 / ω₂ + 1 / ω₁) := by
    field_simp [hω₁_ne, hω₂_ne]
  refine ⟨by rw [Complex.re_ofReal_mul, Complex.add_re]; positivity,
    by rw [hdiv, Complex.re_ofReal_mul, Complex.add_re]; positivity, ?_⟩
  rw [hdiv, Complex.re_ofReal_mul, Complex.add_re]
  have hval : c * ((1 / ω₂).re + (1 / ω₁).re) = smallDelta ω₁ ω₂ / 2 := by
    dsimp only [c]; field_simp [show (1 / ω₂).re + (1 / ω₁).re ≠ 0 by linarith]
  linarith

private theorem hyperbolicBetaRHS_ne_zero_of_sliceDom {ω₁ ω₂ a₁ a₂ a₃ z : ℂ}
    (hω : 0 < (ω₁ / ω₂).im) (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re)
    (ha₁ : a₁ ∈ smallBox ω₁ ω₂) (ha₂ : a₂ ∈ smallBox ω₁ ω₂) (ha₃ : a₃ ∈ smallBox ω₁ ω₂)
    (hz : z ∈ sliceDom ω₁ ω₂ a₁ a₂ a₃) :
    hyperbolicBetaRHS ω₁ ω₂ ![z, a₁, a₂, a₃] ≠ 0 := by
  have ⟨hω₁_ne, hω₂_ne⟩ := ne_zero_of_div_im_pos hω
  have hδ_le : smallDelta ω₁ ω₂ ≤ min (1 / ω₂).re (1 / ω₁).re / 4 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hsum_ω : ((ω₁ + ω₂) / (ω₁ * ω₂)).re = (1 / ω₂).re + (1 / ω₁).re := by
    rw [show (ω₁ + ω₂) / (ω₁ * ω₂) = 1 / ω₂ + 1 / ω₁ by field_simp [hω₁_ne, hω₂_ne], Complex.add_re]
  have hsum_lt : ((z + a₁ + a₂ + a₃) / (ω₁ * ω₂)).re < ((ω₁ + ω₂) / (ω₁ * ω₂)).re := by
    have h := hz.2; rw [sub_div, Complex.sub_re] at h; linarith
  have hG : ∀ u : ℂ, 0 < u.re → (u / (ω₁ * ω₂)).re < ((ω₁ + ω₂) / (ω₁ * ω₂)).re →
      hyperbolicGammaMer u ω₁ ω₂ ≠ 0 := fun u hu1 hu2 ↦
    hyperbolicGammaMer_ne_zero hω (not_mem_hyperbolicGammaPoles_of_re_pos hω₁ hω₂ hu1)
      (not_mem_hyperbolicGammaZeros_of_re_div_mul_lt hω₁ hω₂ hu2)
  have hpair_z : ∀ {u v w : ℂ}, u + v + w = a₁ + a₂ + a₃ → 0 < u.re →
      0 < (v / (ω₁ * ω₂)).re → 0 < (w / (ω₁ * ω₂)).re → hyperbolicGammaMer (z + u) ω₁ ω₂ ≠ 0 :=
    fun {u v w} heq hu hv hw ↦ hG (z + u) (by rw [Complex.add_re]; linarith [hz.1]) (by
      have hsp : (z + a₁ + a₂ + a₃) / (ω₁ * ω₂) =
          (z + u) / (ω₁ * ω₂) + v / (ω₁ * ω₂) + w / (ω₁ * ω₂) := by
        rw [← add_div, ← add_div]; congr 1; linear_combination -heq
      rw [hsp, Complex.add_re, Complex.add_re] at hsum_lt; linarith)
  have hpair_a : ∀ {u v : ℂ}, u ∈ smallBox ω₁ ω₂ → v ∈ smallBox ω₁ ω₂ →
      hyperbolicGammaMer (u + v) ω₁ ω₂ ≠ 0 := fun hu hv ↦
    hG _ (by rw [Complex.add_re]; linarith [hu.1, hv.1]) (by
      rw [add_div, Complex.add_re, hsum_ω]
      linarith [hu.2.2, hv.2.2, min_le_left (1 / ω₂).re (1 / ω₁).re,
        min_le_right (1 / ω₂).re (1 / ω₁).re, re_div_pos_of_re_pos hω₂, re_div_pos_of_re_pos hω₁])
  have hlast : hyperbolicGammaMer (ω₁ + ω₂ - (z + a₁ + a₂ + a₃)) ω₁ ω₂ ≠ 0 :=
    hyperbolicGammaMer_ne_zero hω
      (not_mem_hyperbolicGammaPoles_of_re_div_mul_pos hω₁ hω₂ (by
        rw [show (ω₁ + ω₂ - (z + a₁ + a₂ + a₃)) / (ω₁ * ω₂) =
          -((z + a₁ + a₂ + a₃ - (ω₁ + ω₂)) / (ω₁ * ω₂)) by ring, Complex.neg_re]; linarith [hz.2]))
      (not_mem_hyperbolicGammaZeros_of_re_lt hω₁ hω₂ (by
        simp only [Complex.sub_re, Complex.add_re]; linarith [hz.1, ha₁.1, ha₂.1, ha₃.1]))
  simp only [hyperbolicBetaRHS_def, prod_Ioi_fin4, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (hpair_z rfl ha₁.1 ha₂.2.1 ha₃.2.1) (hpair_z (by ring) ha₂.1 ha₁.2.1 ha₃.2.1))
    (hpair_z (by ring) ha₃.1 ha₁.2.1 ha₂.2.1))
    (hpair_a ha₁ ha₂)) (hpair_a ha₁ ha₃)) (hpair_a ha₂ ha₃)) hlast

private theorem slice_differentiableOn {ω₁ ω₂ a₁ a₂ a₃ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re)
    (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) (ha₃ : 0 < a₃.re) :
    DifferentiableOn ℂ (fun z : ℂ ↦ hyperbolicBetaIntegralVal ω₁ ω₂ ![z, a₁, a₂, a₃])
        (sliceDom ω₁ ω₂ a₁ a₂ a₃) ∧
      DifferentiableOn ℂ (fun z : ℂ ↦ hyperbolicBetaRHS ω₁ ω₂ ![z, a₁, a₂, a₃])
        (sliceDom ω₁ ω₂ a₁ a₂ a₃) := by
  have hvec : ∀ z : ℂ, (![z, a₁, a₂, a₃] : Fin 4 → ℂ) =
      fun j ↦ (![0, a₁, a₂, a₃] : Fin 4 → ℂ) j + z * (![1, 0, 0, 0] : Fin 4 → ℂ) j := fun z ↦ by
    ext j; fin_cases j <;> simp
  have hsub : sliceDom ω₁ ω₂ a₁ a₂ a₃ ⊆
      { ζ : ℂ | (∀ j : Fin 4, 0 < ((![0, a₁, a₂, a₃] : Fin 4 → ℂ) j +
          ζ * (![1, 0, 0, 0] : Fin 4 → ℂ) j).re) ∧
        ((∑ j : Fin 4, ((![0, a₁, a₂, a₃] : Fin 4 → ℂ) j +
          ζ * (![1, 0, 0, 0] : Fin 4 → ℂ) j) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0 } := fun ζ hζ ↦
    ⟨fun j ↦ by fin_cases j <;> simp [hζ.1, ha₁, ha₂, ha₃], by
      simpa [Fin.sum_univ_four] using hζ.2⟩
  exact ⟨((differentiableOn_hyperbolicBetaIntegralVal_line hω hω₁ hω₂
      ![0, a₁, a₂, a₃] ![1, 0, 0, 0]).mono hsub).congr fun z _ ↦ by rw [hvec],
    ((differentiableOn_hyperbolicBetaRHS_line hω hω₁ hω₂
      ![0, a₁, a₂, a₃] ![1, 0, 0, 0]).mono hsub).congr fun z _ ↦ by rw [hvec]⟩

private theorem slice_quot_add_period {ω₁ ω₂ a₁ a₂ a₃ w w' : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) (hsum_w : w + w' = ω₁ + ω₂) (hw'_ne : w' ≠ 0)
    (ha₁ : a₁ ∈ smallBox ω₁ ω₂) (ha₂ : a₂ ∈ smallBox ω₁ ω₂) (ha₃ : a₃ ∈ smallBox ω₁ ω₂)
    (hI_shift : ∀ a : Fin 4 → ℂ, (∀ j, 0 < (a j).re) →
      ((∑ j : Fin 4, a j - w') / (ω₁ * ω₂)).re < 0 →
      2 * Complex.sin (Real.pi * (∑ j : Fin 4, a j) / w') *
          hyperbolicBetaIntegralVal ω₁ ω₂ (Function.update a 0 (a 0 + w)) =
        (2 * Complex.sin (Real.pi * (a 0 + a 1) / w')) *
          (2 * Complex.sin (Real.pi * (a 0 + a 2) / w')) *
          (2 * Complex.sin (Real.pi * (a 0 + a 3) / w')) *
          hyperbolicBetaIntegralVal ω₁ ω₂ a)
    (hR_shift : ∀ a : Fin 4 → ℂ, (∀ j, 0 < (a j).re) →
      ((∑ j : Fin 4, a j - w') / (ω₁ * ω₂)).re < 0 →
      2 * Complex.sin (Real.pi * (∑ j : Fin 4, a j) / w') *
          hyperbolicBetaRHS ω₁ ω₂ (Function.update a 0 (a 0 + w)) =
        (2 * Complex.sin (Real.pi * (a 0 + a 1) / w')) *
          (2 * Complex.sin (Real.pi * (a 0 + a 2) / w')) *
          (2 * Complex.sin (Real.pi * (a 0 + a 3) / w')) *
          hyperbolicBetaRHS ω₁ ω₂ a)
    {z : ℂ} (hz : z ∈ sliceDom ω₁ ω₂ a₁ a₂ a₃) (hzw : z + w ∈ sliceDom ω₁ ω₂ a₁ a₂ a₃) :
    hyperbolicBetaIntegralVal ω₁ ω₂ ![z + w, a₁, a₂, a₃] /
        hyperbolicBetaRHS ω₁ ω₂ ![z + w, a₁, a₂, a₃] =
      hyperbolicBetaIntegralVal ω₁ ω₂ ![z, a₁, a₂, a₃] /
        hyperbolicBetaRHS ω₁ ω₂ ![z, a₁, a₂, a₃] := by
  set D₀ := sliceDom ω₁ ω₂ a₁ a₂ a₃
  set W : Set ℂ := D₀ ∩ ((· + w) ⁻¹' D₀)
  have hW_open : IsOpen W := (isOpen_sliceDom _ _ _ _ _).inter
    ((isOpen_sliceDom _ _ _ _ _).preimage (continuous_id.add continuous_const))
  set g : ℂ → ℂ := fun u ↦
    hyperbolicBetaIntegralVal ω₁ ω₂ ![u + w, a₁, a₂, a₃] *
      hyperbolicBetaRHS ω₁ ω₂ ![u, a₁, a₂, a₃] -
    hyperbolicBetaIntegralVal ω₁ ω₂ ![u, a₁, a₂, a₃] *
      hyperbolicBetaRHS ω₁ ω₂ ![u + w, a₁, a₂, a₃]
  have ⟨hI_diff, hR_diff⟩ := slice_differentiableOn hω hω₁ hω₂ ha₁.1 ha₂.1 ha₃.1
  have hg_cont : ContinuousOn g W :=
    ((hI_diff.continuousOn.comp (continuous_id.add continuous_const).continuousOn
        (fun _ (h : _ ∈ W) ↦ h.2)).mul (hR_diff.continuousOn.mono Set.inter_subset_left)).sub
      ((hI_diff.continuousOn.mono Set.inter_subset_left).mul
        (hR_diff.continuousOn.comp (continuous_id.add continuous_const).continuousOn
          (fun _ (h : _ ∈ W) ↦ h.2)))
  have hprod_zero : ∀ u ∈ W, 2 * Complex.sin (Real.pi * (u + a₁ + a₂ + a₃) / w') * g u = 0 := by
    intro u hu
    set a : Fin 4 → ℂ := ![u, a₁, a₂, a₃]
    have ha_re : ∀ j : Fin 4, 0 < (a j).re := fun j ↦ by
      fin_cases j; exacts [hu.1.1, ha₁.1, ha₂.1, ha₃.1]
    have hsum_lt : ((∑ j : Fin 4, a j - w') / (ω₁ * ω₂)).re < 0 := by
      rw [show ∑ j : Fin 4, a j - w' = u + w + a₁ + a₂ + a₃ - (ω₁ + ω₂) by
        simp only [Fin.sum_univ_four, a, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; linear_combination -hsum_w]; exact hu.2.2
    have h1 := hI_shift a ha_re hsum_lt; have h2 := hR_shift a ha_re hsum_lt
    have hupd : Function.update a 0 (a 0 + w) = ![u + w, a₁, a₂, a₃] := by
      ext j; fin_cases j <;> simp [a]
    have hsum_a : ∑ j : Fin 4, a j = u + a₁ + a₂ + a₃ := by simp [Fin.sum_univ_four, a]
    rw [hupd, hsum_a] at h1 h2
    dsimp only [g]
    linear_combination hyperbolicBetaRHS ω₁ ω₂ a * h1 - hyperbolicBetaIntegralVal ω₁ ω₂ a * h2
  have hg_zero : g z = 0 := by
    by_cases hsin : 2 * Complex.sin (Real.pi * (z + a₁ + a₂ + a₃) / w') ≠ 0
    · exact (mul_eq_zero.mp (hprod_zero z ⟨hz, hzw⟩)).resolve_left hsin
    · push Not at hsin
      obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.mp ((mul_eq_zero.mp hsin).resolve_left two_ne_zero)
      obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hW_open z ⟨hz, hzw⟩
      set r : ℝ := min r₀ (‖w'‖ / 2)
      have hr : 0 < r := lt_min hr₀ (half_pos (norm_pos_iff.mpr hw'_ne))
      have hev : g =ᶠ[𝓝[≠] z] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{z}ᶜ ∩ Metric.ball z r, inter_mem_nhdsWithin {z}ᶜ (Metric.ball_mem_nhds z hr),
          fun u ⟨hu_ne, hu_ball⟩ ↦
            (mul_eq_zero.mp (hprod_zero u
              (hball (Metric.ball_subset_ball (min_le_left _ _) hu_ball)))).resolve_left
              fun hzero ↦ by
            obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp
              ((mul_eq_zero.mp hzero).resolve_left two_ne_zero)
            have hsub : Real.pi * (u - z) / w' = ((k - m : ℤ) : ℂ) * Real.pi := by
              push_cast; linear_combination hk - hm
            have hmul := congr_arg (· * w') hsub; rw [div_mul_cancel₀ _ hw'_ne] at hmul
            have hdiff : u - z = ((k - m : ℤ) : ℂ) * w' := mul_left_cancel₀
              (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by linear_combination hmul)
            have hkm_ne : (k - m : ℤ) ≠ 0 := fun h0 ↦
              hu_ne (sub_eq_zero.mp (by simpa [h0] using hdiff))
            have h1 : (1 : ℝ) ≤ |((k - m : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hkm_ne
            have hnorm_ge : ‖w'‖ ≤ ‖u - z‖ := by
              rw [hdiff, norm_mul, Complex.norm_intCast]; nlinarith [norm_nonneg w']
            have hlt := Metric.mem_ball.mp hu_ball; rw [dist_eq_norm] at hlt
            linarith [min_le_right r₀ (‖w'‖ / 2), norm_pos_iff.mpr hw'_ne]⟩
      exact tendsto_nhds_unique
        ((hg_cont.continuousAt (hW_open.mem_nhds ⟨hz, hzw⟩)).tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' hev.symm)
  rw [div_eq_div_iff (hyperbolicBetaRHS_ne_zero_of_sliceDom hω hω₁ hω₂ ha₁ ha₂ ha₃ hzw)
    (hyperbolicBetaRHS_ne_zero_of_sliceDom hω hω₁ hω₂ ha₁ ha₂ ha₃ hz)]
  linear_combination hg_zero

private theorem coord_decomp {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im) (z : ℂ) :
    ∃ s t : ℝ, (s : ℂ) * ω₁ + (t : ℂ) * ω₂ = z := by
  have hns : 0 < Complex.normSq ω₂ := Complex.normSq_pos.mpr (ne_zero_of_div_im_pos hω).2
  set Δ : ℝ := ω₁.im * ω₂.re - ω₁.re * ω₂.im
  have hΔ : 0 < Δ := (div_pos_iff_of_pos_right hns).mp (by
    have hdiv := Complex.div_im ω₁ ω₂; rw [← sub_div] at hdiv; linarith)
  refine ⟨(ω₂.re * z.im - ω₂.im * z.re) / Δ, (ω₁.im * z.re - ω₁.re * z.im) / Δ,
    Complex.ext ?_ ?_⟩
  · simp only [Complex.add_re, Complex.re_ofReal_mul]; field_simp [hΔ.ne']; ring
  · simp only [Complex.add_im, Complex.im_ofReal_mul]; field_simp [hΔ.ne']; ring

private theorem lin_re_div_mul {ω₁ ω₂ : ℂ} (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0) (s t : ℝ) :
    (((s : ℂ) * ω₁ + (t : ℂ) * ω₂) / (ω₁ * ω₂)).re = s * (1 / ω₂).re + t * (1 / ω₁).re := by
  rw [show ((s : ℂ) * ω₁ + (t : ℂ) * ω₂) / (ω₁ * ω₂) =
      (s : ℂ) * (1 / ω₂) + (t : ℂ) * (1 / ω₁) by field_simp [hω₁, hω₂],
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

private theorem smallBox_sum_bounds {ω₁ ω₂ a₁ a₂ a₃ : ℂ} (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re)
    (ha₁ : a₁ ∈ smallBox ω₁ ω₂) (ha₂ : a₂ ∈ smallBox ω₁ ω₂) (ha₃ : a₃ ∈ smallBox ω₁ ω₂) :
    ((a₁ + a₂ + a₃) / (ω₁ * ω₂)).re < (1 / ω₂).re ∧
      ((a₁ + a₂ + a₃) / (ω₁ * ω₂)).re < (1 / ω₁).re ∧
      ((a₁ + a₂ + a₃) / (ω₁ * ω₂)).re * (ω₁.re / (1 / ω₂).re + ω₂.re / (1 / ω₁).re) < ω₂.re := by
  have hα₁ := re_div_pos_of_re_pos hω₂; have hα₂ := re_div_pos_of_re_pos hω₁
  have hδ := smallDelta_pos hω₁ hω₂
  have hA_lt : ((a₁ + a₂ + a₃) / (ω₁ * ω₂)).re < 3 * smallDelta ω₁ ω₂ := by
    rw [show (a₁ + a₂ + a₃) / (ω₁ * ω₂) = a₁ / (ω₁ * ω₂) + a₂ / (ω₁ * ω₂) + a₃ / (ω₁ * ω₂) by ring,
      Complex.add_re, Complex.add_re]; linarith [ha₁.2.2, ha₂.2.2, ha₃.2.2]
  have h1 : smallDelta ω₁ ω₂ ≤ (1 / ω₂).re / 4 :=
    div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have h2 : smallDelta ω₁ ω₂ ≤ (1 / ω₁).re / 4 :=
    div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have h3 : smallDelta ω₁ ω₂ ≤ ω₂.re / (ω₁.re / (1 / ω₂).re + ω₂.re / (1 / ω₁).re) / 4 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  refine ⟨by linarith, by linarith, (lt_div_iff₀ (by positivity)).mp (by linarith)⟩

private theorem mem_sliceDom_coord_iff {ω₁ ω₂ a₁ a₂ a₃ : ℂ} (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0)
    (s t : ℝ) : (s : ℂ) * ω₁ + (t : ℂ) * ω₂ ∈ sliceDom ω₁ ω₂ a₁ a₂ a₃ ↔
      0 < s * ω₁.re + t * ω₂.re ∧
        s * (1 / ω₂).re + t * (1 / ω₁).re <
          (1 / ω₂).re + (1 / ω₁).re - ((a₁ + a₂ + a₃) / (ω₁ * ω₂)).re := by
  have h1 : ((s : ℂ) * ω₁ + (t : ℂ) * ω₂).re = s * ω₁.re + t * ω₂.re := by simp [Complex.add_re]
  have h2 : (((s : ℂ) * ω₁ + (t : ℂ) * ω₂ + a₁ + a₂ + a₃ - (ω₁ + ω₂)) / (ω₁ * ω₂)).re =
      s * (1 / ω₂).re + t * (1 / ω₁).re -
        ((1 / ω₂).re + (1 / ω₁).re - ((a₁ + a₂ + a₃) / (ω₁ * ω₂)).re) := by
    rw [show ((s : ℂ) * ω₁ + (t : ℂ) * ω₂ + a₁ + a₂ + a₃ - (ω₁ + ω₂)) / (ω₁ * ω₂) =
          ((s : ℂ) * ω₁ + (t : ℂ) * ω₂) / (ω₁ * ω₂) + (a₁ + a₂ + a₃) / (ω₁ * ω₂) -
            (1 / ω₂ + 1 / ω₁) by field_simp [hω₁, hω₂]; ring,
      Complex.sub_re, Complex.add_re, Complex.add_re, lin_re_div_mul hω₁ hω₂]; ring
  simp only [sliceDom, Set.mem_ofPred_eq, h1, h2, sub_lt_zero]

private theorem exists_int_shift_mem_sliceDom {ω₁ ω₂ a₁ a₂ a₃ : ℂ}
    (hω : 0 < (ω₁ / ω₂).im) (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re)
    (ha₁ : a₁ ∈ smallBox ω₁ ω₂) (ha₂ : a₂ ∈ smallBox ω₁ ω₂) (ha₃ : a₃ ∈ smallBox ω₁ ω₂)
    (z : ℂ) : ∃ m n : ℤ, z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂ ∈ sliceDom ω₁ ω₂ a₁ a₂ a₃ := by
  have ⟨hω₁_ne, hω₂_ne⟩ := ne_zero_of_div_im_pos hω
  set α₁ := (1 / ω₂).re; set α₂ := (1 / ω₁).re; set A := ((a₁ + a₂ + a₃) / (ω₁ * ω₂)).re
  have hα₁ := re_div_pos_of_re_pos hω₂; have hα₂ := re_div_pos_of_re_pos hω₁
  have ⟨hA_α₁, hA_α₂, hA_bal⟩ := smallBox_sum_bounds hω₁ hω₂ ha₁ ha₂ ha₃
  obtain ⟨s₀, t₀, hst⟩ := coord_decomp hω z
  set m₀ : ℤ := ⌊s₀⌋; set n₀ : ℤ := ⌊t₀⌋; set s : ℝ := s₀ - m₀; set t : ℝ := t₀ - n₀
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Int.floor_le s₀)
  have hs1 : s < 1 := by linarith [Int.lt_floor_add_one s₀]
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le t₀)
  have ht1 : t < 1 := by linarith [Int.lt_floor_add_one t₀]
  have hmem : ∀ (m n : ℤ) (s' t' : ℝ), s₀ + m = s' → t₀ + n = t' →
      0 < s' * ω₁.re + t' * ω₂.re → s' * α₁ + t' * α₂ < α₁ + α₂ - A →
      z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂ ∈ sliceDom ω₁ ω₂ a₁ a₂ a₃ := fun m n s' t' hs ht h1 h2 ↦ by
    rw [show z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂ = (s' : ℂ) * ω₁ + (t' : ℂ) * ω₂ by
      rw [← hs, ← ht, ← hst]; push_cast; ring, mem_sliceDom_coord_iff hω₁_ne hω₂_ne]
    exact ⟨h1, h2⟩
  by_cases h0 : s = 0 ∧ t = 0
  · exact ⟨1 - m₀, -n₀, hmem _ _ 1 0 (by push_cast; linarith [h0.1])
      (by push_cast; linarith [h0.2]) (by nlinarith) (by nlinarith)⟩
  · by_cases hlt : s * α₁ + t * α₂ < α₁ + α₂ - A
    · refine ⟨-m₀, -n₀, hmem _ _ s t (by push_cast; ring) (by push_cast; ring) ?_ hlt⟩
      rcases eq_or_lt_of_le hs0 with hse | _
      · have : 0 < t := lt_of_le_of_ne ht0 fun hte ↦ h0 ⟨hse.symm, hte.symm⟩; nlinarith
      · nlinarith
    · push Not at hlt
      refine ⟨-1 - m₀, -n₀, hmem _ _ (s - 1) t (by push_cast; ring) (by push_cast; ring) ?_
        (by nlinarith)⟩
      have h1s : 1 - s ≤ A / α₁ := (le_div_iff₀ hα₁).mpr (by nlinarith)
      have h1t : 1 - t ≤ A / α₂ := (le_div_iff₀ hα₂).mpr (by nlinarith)
      have hm1 : (1 - s) * ω₁.re ≤ A * (ω₁.re / α₁) := by
        calc _ ≤ (A / α₁) * ω₁.re := by gcongr
          _ = _ := by ring
      have hm2 : (1 - t) * ω₂.re ≤ A * (ω₂.re / α₂) := by
        calc _ ≤ (A / α₂) * ω₂.re := by gcongr
          _ = _ := by ring
      nlinarith

private theorem slice_quot_add_int_periods {ω₁ ω₂ a₁ a₂ a₃ : ℂ}
    (hω : 0 < (ω₁ / ω₂).im) (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re)
    (ha₁ : a₁ ∈ smallBox ω₁ ω₂) (ha₂ : a₂ ∈ smallBox ω₁ ω₂) (ha₃ : a₃ ∈ smallBox ω₁ ω₂) :
    ∀ (m n : ℤ) (z : ℂ), z ∈ sliceDom ω₁ ω₂ a₁ a₂ a₃ →
      z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂ ∈ sliceDom ω₁ ω₂ a₁ a₂ a₃ →
      hyperbolicBetaIntegralVal ω₁ ω₂ ![z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂, a₁, a₂, a₃] /
          hyperbolicBetaRHS ω₁ ω₂ ![z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂, a₁, a₂, a₃] =
        hyperbolicBetaIntegralVal ω₁ ω₂ ![z, a₁, a₂, a₃] /
          hyperbolicBetaRHS ω₁ ω₂ ![z, a₁, a₂, a₃] := by
  have ⟨hω₁_ne, hω₂_ne⟩ := ne_zero_of_div_im_pos hω
  set D₀ := sliceDom ω₁ ω₂ a₁ a₂ a₃
  set Q : ℂ → ℂ := fun z ↦
    hyperbolicBetaIntegralVal ω₁ ω₂ ![z, a₁, a₂, a₃] / hyperbolicBetaRHS ω₁ ω₂ ![z, a₁, a₂, a₃]
  have hQ_diff : DifferentiableOn ℂ Q D₀ := by
    have ⟨hI, hR⟩ := slice_differentiableOn hω hω₁ hω₂ ha₁.1 ha₂.1 ha₃.1
    exact hI.div hR fun z hz ↦ hyperbolicBetaRHS_ne_zero_of_sliceDom hω hω₁ hω₂ ha₁ ha₂ ha₃ hz
  have hQ_w1 : ∀ z ∈ D₀, z + ω₁ ∈ D₀ → Q (z + ω₁) = Q z := fun z hz hzw ↦
    slice_quot_add_period hω hω₁ hω₂ rfl hω₂_ne ha₁ ha₂ ha₃
      (fun a hr hs ↦ hyperbolicBetaIntegralVal_add_omega₁ hω hω₁ hω₂ hr hs)
      (fun a hr hs ↦ hyperbolicBetaRHS_add_omega₁ hω hω₁ hω₂ hr hs) hz hzw
  have hQ_w2 : ∀ z ∈ D₀, z + ω₂ ∈ D₀ → Q (z + ω₂) = Q z := fun z hz hzw ↦
    slice_quot_add_period hω hω₁ hω₂ (add_comm ω₂ ω₁) hω₁_ne ha₁ ha₂ ha₃
      (fun a hr hs ↦ hyperbolicBetaIntegralVal_add_omega₂ hω hω₁ hω₂ hr hs)
      (fun a hr hs ↦ hyperbolicBetaRHS_add_omega₂ hω hω₁ hω₂ hr hs) hz hzw
  have hQ_neg_w2 : ∀ z ∈ D₀, z - ω₂ ∈ D₀ → Q (z - ω₂) = Q z := fun z hz hzw ↦ by
    have := hQ_w2 (z - ω₂) hzw (by simpa using hz); simpa using this.symm
  have hstep : ∀ (m n : ℤ) (e : ℂ), (∀ u ∈ D₀, u + e ∈ D₀ → Q (u + e) = Q u) →
      (∀ v ∈ D₀, v + ((m : ℂ) * ω₁ + (n : ℂ) * ω₂ - e) ∈ D₀ →
        Q (v + ((m : ℂ) * ω₁ + (n : ℂ) * ω₂ - e)) = Q v) →
      (∃ z₀ ∈ D₀, z₀ + (m : ℂ) * ω₁ + (n : ℂ) * ω₂ ∈ D₀ ∧ z₀ + e ∈ D₀) →
      ∀ z ∈ D₀, z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂ ∈ D₀ →
        Q (z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂) = Q z := by
    intro m n e hQe hQrem ⟨z₀, hz₀, hz₀mn, hz₀e⟩ z hz hzmn
    set shift := (m : ℂ) * ω₁ + (n : ℂ) * ω₂
    set W : Set ℂ := D₀ ∩ ((· + shift) ⁻¹' D₀)
    have hW_open : IsOpen W := (isOpen_sliceDom _ _ _ _ _).inter
      ((isOpen_sliceDom _ _ _ _ _).preimage (continuous_id.add continuous_const))
    have hW_conv : Convex ℝ W := (convex_sliceDom _ _ _ _ _).inter fun x hx y hy r s hr hs hrs ↦ by
      have hrsC : (r : ℂ) + (s : ℂ) = 1 := by exact_mod_cast hrs
      change r • x + s • y + shift ∈ D₀
      rw [show r • x + s • y + shift = r • (x + shift) + s • (y + shift) by
        simp only [Complex.real_smul]; linear_combination -shift * hrsC]
      exact convex_sliceDom _ _ _ _ _ hx hy hr hs hrs
    have hh_anal : AnalyticOnNhd ℂ (fun u ↦ Q (u + shift) - Q u) W :=
      ((hQ_diff.comp (differentiableOn_id.add (differentiableOn_const _))
        (fun _ (h : _ ∈ W) ↦ h.2)).sub (hQ_diff.mono Set.inter_subset_left)).analyticOnNhd hW_open
    have hev : (fun u ↦ Q (u + shift) - Q u) =ᶠ[𝓝 z₀] 0 := Filter.eventually_of_mem
      ((hW_open.inter ((isOpen_sliceDom _ _ _ _ _).preimage
        (continuous_id.add continuous_const))).mem_nhds
        ⟨⟨hz₀, by simpa [shift, add_assoc] using hz₀mn⟩, hz₀e⟩)
      fun u ⟨⟨hu, humn⟩, hue⟩ ↦ sub_eq_zero.mpr (by
        have h2 := hQrem (u + e) hue (by simpa [shift, add_assoc] using humn)
        exact (by simpa [shift, add_assoc] using h2 : Q (u + shift) = Q (u + e)).trans
          (hQe u hu hue))
    have hzero := hh_anal.eqOn_zero_of_preconnected_of_eventuallyEq_zero hW_conv.isPreconnected
      ⟨hz₀, by simpa [shift, add_assoc] using hz₀mn⟩ hev
      ⟨hz, by simpa [shift, add_assoc] using hzmn⟩
    exact sub_eq_zero.mp (by simpa [shift, add_assoc] using hzero)
  set α₁ := (1 / ω₂).re; set α₂ := (1 / ω₁).re
  have hα₁ := re_div_pos_of_re_pos hω₂; have hα₂ := re_div_pos_of_re_pos hω₁
  set C := α₁ + α₂ - ((a₁ + a₂ + a₃) / (ω₁ * ω₂)).re
  have ⟨hA_α₁, hA_α₂, _⟩ := smallBox_sum_bounds hω₁ hω₂ ha₁ ha₂ ha₃
  have hmem_st := fun s t ↦
    mem_sliceDom_coord_iff (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) hω₁_ne hω₂_ne s t
  suffices hall : ∀ k : ℕ, ∀ m n : ℤ, m.natAbs + n.natAbs = k → ∀ z ∈ D₀,
      z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂ ∈ D₀ → Q (z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂) = Q z from
    fun m n z hz hzmn ↦ hall _ m n rfl z hz hzmn
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hpos : ∀ m n : ℤ, m.natAbs + n.natAbs = k → (0 < m ∨ (m = 0 ∧ 0 < n)) →
        ∀ z ∈ D₀, z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂ ∈ D₀ →
          Q (z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂) = Q z := by
      intro m n hmn hsign z hz hzmn
      obtain ⟨s, t, hst⟩ := coord_decomp hω z
      have hzt := (hmem_st s t).mp (by rwa [hst])
      have hzmn' := (hmem_st (s + m) (t + n)).mp (by
        rwa [show ((s + m : ℝ) : ℂ) * ω₁ + ((t + n : ℝ) : ℂ) * ω₂ =
          z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂ by rw [← hst]; push_cast; ring])
      have hred_m : 0 < m → (∃ z₀ ∈ D₀, z₀ + (m : ℂ) * ω₁ + (n : ℂ) * ω₂ ∈ D₀ ∧ z₀ + ω₁ ∈ D₀) →
          Q (z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂) = Q z := fun hm hw ↦
        hstep m n ω₁ hQ_w1 (fun w hw' hw'' ↦ by
          have := ih _ (by omega : (m - 1).natAbs + n.natAbs < k) (m - 1) n rfl w hw'
            (by convert hw'' using 1; push_cast; ring)
          convert this using 2; push_cast; ring) hw z hz hzmn
      have hred_neg_n : n < 0 → (∃ z₀ ∈ D₀, z₀ + (m : ℂ) * ω₁ + (n : ℂ) * ω₂ ∈ D₀ ∧
            z₀ + (-ω₂) ∈ D₀) → Q (z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂) = Q z := fun hn hw ↦
        hstep m n (-ω₂) (fun w hw' hwe ↦ hQ_neg_w2 w hw' (by simpa [sub_eq_add_neg] using hwe))
          (fun w hw' hw'' ↦ by
            have := ih _ (by omega : m.natAbs + (n + 1).natAbs < k) m (n + 1) rfl w hw'
              (by convert hw'' using 1; push_cast; ring)
            convert this using 2; push_cast; ring) hw z hz hzmn
      rcases hsign with hm_pos | ⟨rfl, hn_pos⟩
      · by_cases hn0 : 0 ≤ n
        · refine hred_m hm_pos ⟨z, hz, hzmn, ?_⟩
          rw [show z + ω₁ = ((s + 1 : ℝ) : ℂ) * ω₁ + (t : ℂ) * ω₂ by rw [← hst]; push_cast; ring,
            hmem_st]
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
          have : (0 : ℝ) ≤ n := by exact_mod_cast hn0
          exact ⟨by nlinarith, by nlinarith⟩
        · push Not at hn0
          by_cases hdet : ω₁.re * α₂ ≠ ω₂.re * α₁
          · have hDdet : ω₁.re * α₂ - ω₂.re * α₁ ≠ 0 := sub_ne_zero.mpr hdet
            set L₁mn : ℝ := (m : ℝ) * ω₁.re + (n : ℝ) * ω₂.re
            set L₂mn : ℝ := (m : ℝ) * α₁ + (n : ℝ) * α₂
            set u : ℝ := max 0 (-L₁mn) + ω₂.re + 1; set v : ℝ := min C (C - L₂mn) - 1
            set s' : ℝ := (u * α₂ - v * ω₂.re) / (ω₁.re * α₂ - ω₂.re * α₁)
            set t' : ℝ := (ω₁.re * v - α₁ * u) / (ω₁.re * α₂ - ω₂.re * α₁)
            have hL1 : s' * ω₁.re + t' * ω₂.re = u :=
              (show s' * ω₁.re + t' * ω₂.re = u * (ω₁.re * α₂ - ω₂.re * α₁) /
                (ω₁.re * α₂ - ω₂.re * α₁) by dsimp only [s', t']; ring).trans
                (mul_div_cancel_right₀ u hDdet)
            have hL2 : s' * α₁ + t' * α₂ = v :=
              (show s' * α₁ + t' * α₂ = v * (ω₁.re * α₂ - ω₂.re * α₁) /
                (ω₁.re * α₂ - ω₂.re * α₁) by dsimp only [s', t']; ring).trans
                (mul_div_cancel_right₀ v hDdet)
            refine hred_neg_n hn0 ⟨(s' : ℂ) * ω₁ + (t' : ℂ) * ω₂,
              (hmem_st s' t').mpr ⟨by linarith [le_max_left 0 (-L₁mn)],
                by linarith [min_le_left C (C - L₂mn)]⟩, ?_, ?_⟩
            · rw [show (s' : ℂ) * ω₁ + (t' : ℂ) * ω₂ + (m : ℂ) * ω₁ + (n : ℂ) * ω₂ =
                ((s' + m : ℝ) : ℂ) * ω₁ + ((t' + n : ℝ) : ℂ) * ω₂ by push_cast; ring, hmem_st]
              exact ⟨by linarith [le_max_right 0 (-L₁mn), hL1],
                by linarith [min_le_right C (C - L₂mn), hL2]⟩
            · rw [show (s' : ℂ) * ω₁ + (t' : ℂ) * ω₂ + (-ω₂) =
                (s' : ℂ) * ω₁ + ((t' - 1 : ℝ) : ℂ) * ω₂ by push_cast; ring, hmem_st]
              exact ⟨by linarith [le_max_left 0 (-L₁mn), hL1],
                by linarith [min_le_left C (C - L₂mn), hL2]⟩
          · push Not at hdet
            set W₀ : ℝ := C * ω₁.re / α₁
            have hstrip : ∀ u : ℂ, u ∈ D₀ ↔ 0 < u.re ∧ u.re < W₀ := fun u ↦ by
              obtain ⟨x, y, hxy⟩ := coord_decomp hω u
              have hre : u.re = x * ω₁.re + y * ω₂.re := by rw [← hxy]; simp [Complex.add_re]
              have hL2 : x * α₁ + y * α₂ = (α₁ / ω₁.re) * u.re := by
                rw [hre]; field_simp [hω₁.ne']; linear_combination y * hdet
              have hmem : u ∈ D₀ ↔ 0 < x * ω₁.re + y * ω₂.re ∧ x * α₁ + y * α₂ < C := by
                rw [← hxy]; exact hmem_st x y
              rw [hmem, ← hre, hL2, div_mul_eq_mul_div, div_lt_iff₀ hω₁, mul_comm α₁ u.re,
                ← lt_div_iff₀ hα₁]
            set ΔL : ℝ := ((m : ℂ) * ω₁ + (n : ℂ) * ω₂).re
            have hΔL_re : ∀ u : ℝ, ((u : ℂ) + (m : ℂ) * ω₁ + (n : ℂ) * ω₂).re = u + ΔL := fun u ↦ by
              simp [ΔL, Complex.add_re]; ring
            have hz_s := (hstrip z).mp hz; have hzmn_s := (hstrip _).mp hzmn
            have hre_mn : (z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂).re = z.re + ΔL := by
              simp [ΔL, Complex.add_re]; ring
            by_cases hΔL : 0 ≤ ΔL
            · have hω₁W : ω₁.re < W₀ := (lt_div_iff₀ hα₁).mpr (by dsimp only [C]; nlinarith)
              have hgap1 : 0 < W₀ - ΔL := by linarith [hz_s.1, hzmn_s.2]
              have hgap2 : 0 < W₀ - ω₁.re := by linarith
              set u : ℝ := min (W₀ - ΔL) (W₀ - ω₁.re) / 2
              have hu : 0 < u := by positivity
              have hu1 : u < W₀ - ΔL := by
                have := min_le_left (W₀ - ΔL) (W₀ - ω₁.re); dsimp only [u]; linarith
              have hu2 : u < W₀ - ω₁.re := by
                have := min_le_right (W₀ - ΔL) (W₀ - ω₁.re); dsimp only [u]; linarith
              exact hred_m hm_pos ⟨(u : ℂ), (hstrip _).mpr ⟨by simp; linarith, by simp; linarith⟩,
                (hstrip _).mpr ⟨by rw [hΔL_re]; linarith, by rw [hΔL_re]; linarith⟩,
                (hstrip _).mpr ⟨by simp [Complex.add_re]; linarith,
                  by simp [Complex.add_re]; linarith⟩⟩
            · push Not at hΔL
              have hnegΔ : -ΔL < W₀ := by linarith [hz_s.2, hzmn_s.1]
              have hω₂W : ω₂.re < W₀ := (lt_div_iff₀ hα₁).mpr (by dsimp only [C]; nlinarith)
              set u : ℝ := (max (-ΔL) ω₂.re + W₀) / 2
              have hu_lo : max (-ΔL) ω₂.re < u := by dsimp only [u]; linarith [max_lt hnegΔ hω₂W]
              have hu_hi : u < W₀ := by dsimp only [u]; linarith [max_lt hnegΔ hω₂W]
              have hu_p2 : ω₂.re < u := lt_of_le_of_lt (le_max_right _ _) hu_lo
              have hu_neg : -ΔL < u := lt_of_le_of_lt (le_max_left _ _) hu_lo
              exact hred_neg_n hn0 ⟨(u : ℂ), (hstrip _).mpr ⟨by simp; linarith, by simp; linarith⟩,
                (hstrip _).mpr ⟨by rw [hΔL_re]; linarith, by rw [hΔL_re]; linarith⟩,
                (hstrip _).mpr ⟨by simp [Complex.add_re]; linarith,
                  by simp [Complex.add_re]; linarith⟩⟩
      · have hzw : z + ω₂ ∈ D₀ := by
          rw [show z + ω₂ = (s : ℂ) * ω₁ + ((t + 1 : ℝ) : ℂ) * ω₂ by rw [← hst]; push_cast; ring,
            hmem_st]
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
          simp only [Int.cast_zero, add_zero] at hzmn'; exact ⟨by nlinarith, by nlinarith⟩
        have h1 := ih _ (by omega : (0 : ℤ).natAbs + (n - 1).natAbs < k) 0 (n - 1) rfl (z + ω₂)
          hzw (by convert hzmn using 1; push_cast; ring)
        rw [show z + ((0 : ℤ) : ℂ) * ω₁ + (n : ℂ) * ω₂ =
          z + ω₂ + ((0 : ℤ) : ℂ) * ω₁ + ((n - 1 : ℤ) : ℂ) * ω₂ by push_cast; ring, h1]
        exact hQ_w2 z hz hzw
    intro m n hmn z hz hzmn
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · have h1 := hpos (-m) (-n) (by simpa using hmn) (Or.inl (neg_pos.mpr hm_neg))
        (z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂) hzmn (by convert hz using 1; push_cast; ring)
      rw [show z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂ + ((-m : ℤ) : ℂ) * ω₁ + ((-n : ℤ) : ℂ) * ω₂ = z by
        push_cast; ring] at h1; exact h1.symm
    · rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
      · have h1 := hpos 0 (-n) (by simpa using hmn) (Or.inr ⟨rfl, neg_pos.mpr hn_neg⟩)
          (z + ((0 : ℤ) : ℂ) * ω₁ + (n : ℂ) * ω₂) hzmn (by convert hz using 1; push_cast; ring)
        rw [show z + ((0 : ℤ) : ℂ) * ω₁ + (n : ℂ) * ω₂ + ((0 : ℤ) : ℂ) * ω₁ +
          ((-n : ℤ) : ℂ) * ω₂ = z by push_cast; ring] at h1; exact h1.symm
      · simp
      · exact hpos 0 n hmn (Or.inr ⟨rfl, hn_pos⟩) z hz hzmn
    · exact hpos m n hmn (Or.inl hm_pos) z hz hzmn

private theorem slice_quot_const {ω₁ ω₂ a₁ a₂ a₃ : ℂ}
    (hω : 0 < (ω₁ / ω₂).im) (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re)
    (ha₁ : a₁ ∈ smallBox ω₁ ω₂) (ha₂ : a₂ ∈ smallBox ω₁ ω₂) (ha₃ : a₃ ∈ smallBox ω₁ ω₂)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ sliceDom ω₁ ω₂ a₁ a₂ a₃) (hz₂ : z₂ ∈ sliceDom ω₁ ω₂ a₁ a₂ a₃) :
    hyperbolicBetaIntegralVal ω₁ ω₂ ![z₁, a₁, a₂, a₃] /
        hyperbolicBetaRHS ω₁ ω₂ ![z₁, a₁, a₂, a₃] =
      hyperbolicBetaIntegralVal ω₁ ω₂ ![z₂, a₁, a₂, a₃] /
        hyperbolicBetaRHS ω₁ ω₂ ![z₂, a₁, a₂, a₃] := by
  classical
  set D₀ := sliceDom ω₁ ω₂ a₁ a₂ a₃
  set Q : ℂ → ℂ := fun z ↦
    hyperbolicBetaIntegralVal ω₁ ω₂ ![z, a₁, a₂, a₃] / hyperbolicBetaRHS ω₁ ω₂ ![z, a₁, a₂, a₃]
  have hQ_diff : DifferentiableOn ℂ Q D₀ := by
    have ⟨hI, hR⟩ := slice_differentiableOn hω hω₁ hω₂ ha₁.1 ha₂.1 ha₃.1
    exact hI.div hR fun z hz ↦ hyperbolicBetaRHS_ne_zero_of_sliceDom hω hω₁ hω₂ ha₁ ha₂ ha₃ hz
  have hQ_per := slice_quot_add_int_periods hω hω₁ hω₂ ha₁ ha₂ ha₃
  have hcov : ∀ z : ℂ, ∃ p : ℤ × ℤ, z + (p.1 : ℂ) * ω₁ + (p.2 : ℂ) * ω₂ ∈ D₀ := fun z ↦ by
    obtain ⟨m, n, hmn⟩ := exists_int_shift_mem_sliceDom hω hω₁ hω₂ ha₁ ha₂ ha₃ z
    exact ⟨(m, n), hmn⟩
  set Qhat : ℂ → ℂ := fun z ↦
    Q (z + ((Classical.choose (hcov z)).1 : ℂ) * ω₁ + ((Classical.choose (hcov z)).2 : ℂ) * ω₂)
  have hQhat_eq : ∀ (z : ℂ) (m n : ℤ), z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂ ∈ D₀ →
      Qhat z = Q (z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂) := fun z m n hmn ↦ by
    set p := Classical.choose (hcov z)
    have hdiff : z + (p.1 : ℂ) * ω₁ + (p.2 : ℂ) * ω₂ = (z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂) +
        ((p.1 - m : ℤ) : ℂ) * ω₁ + ((p.2 - n : ℤ) : ℂ) * ω₂ := by push_cast; ring
    dsimp only [Qhat]; rw [hdiff]
    exact hQ_per (p.1 - m) (p.2 - n) _ hmn (by rw [← hdiff]; exact Classical.choose_spec (hcov z))
  have hQhat_per : ∀ (z : ℂ) (m n : ℤ), Qhat (z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂) = Qhat z := by
    intro z m n
    obtain ⟨⟨m', n'⟩, hmem⟩ := hcov (z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂)
    rw [hQhat_eq _ m' n' hmem,
      hQhat_eq z (m + m') (n + n') (by convert hmem using 1; push_cast; ring)]
    congr 1; push_cast; ring
  have hQhat_diff : Differentiable ℂ Qhat := fun z₀ ↦ by
    obtain ⟨⟨m, n⟩, hmem⟩ := hcov z₀
    have hopen : IsOpen ((fun z : ℂ ↦ z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂) ⁻¹' D₀) :=
      (isOpen_sliceDom _ _ _ _ _).preimage (by fun_prop)
    have hev : Qhat =ᶠ[𝓝 z₀] fun z ↦ Q (z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂) :=
      Filter.eventually_of_mem (hopen.mem_nhds hmem) fun z hz ↦ hQhat_eq z m n hz
    exact (DifferentiableAt.comp (g := Q) (f := fun z : ℂ ↦ z + (m : ℂ) * ω₁ + (n : ℂ) * ω₂) z₀
      (hQ_diff.differentiableAt ((isOpen_sliceDom _ _ _ _ _).mem_nhds hmem))
      (by fun_prop)).congr_of_eventuallyEq hev
  have hQhat_bdd : Bornology.IsBounded (Set.range Qhat) := by
    refine ((((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image (f := fun p : ℝ × ℝ ↦
        (p.1 : ℂ) * ω₁ + (p.2 : ℂ) * ω₂) (by fun_prop)).image
      hQhat_diff.continuous).isBounded.subset ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨s, t, hst⟩ := coord_decomp hω z
    refine ⟨((s - ⌊s⌋ : ℝ) : ℂ) * ω₁ + ((t - ⌊t⌋ : ℝ) : ℂ) * ω₂,
      ⟨(s - ⌊s⌋, t - ⌊t⌋), ⟨⟨sub_nonneg.mpr (Int.floor_le s), by linarith [Int.lt_floor_add_one s]⟩,
        ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩⟩, rfl⟩, ?_⟩
    rw [show ((s - ⌊s⌋ : ℝ) : ℂ) * ω₁ + ((t - ⌊t⌋ : ℝ) : ℂ) * ω₂ =
      z + ((-⌊s⌋ : ℤ) : ℂ) * ω₁ + ((-⌊t⌋ : ℤ) : ℂ) * ω₂ by rw [← hst]; push_cast; ring, hQhat_per]
  have hconst := hQhat_diff.apply_eq_apply_of_bounded hQhat_bdd z₁ z₂
  have hD0 : ∀ z ∈ D₀, Qhat z = Q z := fun z hz ↦ by simpa using hQhat_eq z 0 0 (by simpa using hz)
  rwa [hD0 z₁ hz₁, hD0 z₂ hz₂] at hconst

private theorem box_mem_sliceDom {ω₁ ω₂ a₀ a₁ a₂ a₃ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hω₂ : 0 < ω₂.re)
    (h0 : a₀ ∈ smallBox ω₁ ω₂) (h1 : a₁ ∈ smallBox ω₁ ω₂)
    (h2 : a₂ ∈ smallBox ω₁ ω₂) (h3 : a₃ ∈ smallBox ω₁ ω₂) :
    a₀ ∈ sliceDom ω₁ ω₂ a₁ a₂ a₃ := by
  have ⟨hω₁_ne, hω₂_ne⟩ := ne_zero_of_div_im_pos hω
  have hδ_le : 4 * smallDelta ω₁ ω₂ ≤ min (1 / ω₂).re (1 / ω₁).re := by
    have := div_le_div_of_nonneg_right (min_le_left (min (1 / ω₂).re (1 / ω₁).re)
      (ω₂.re / (ω₁.re / (1 / ω₂).re + ω₂.re / (1 / ω₁).re))) (by norm_num : (0 : ℝ) ≤ 4)
    unfold smallDelta; linarith
  refine ⟨h0.1, ?_⟩
  rw [show (a₀ + a₁ + a₂ + a₃ - (ω₁ + ω₂)) / (ω₁ * ω₂) =
      a₀ / (ω₁ * ω₂) + a₁ / (ω₁ * ω₂) + a₂ / (ω₁ * ω₂) + a₃ / (ω₁ * ω₂) -
        (1 / ω₂ + 1 / ω₁) by field_simp [hω₁_ne, hω₂_ne],
    Complex.sub_re, Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re]
  linarith [h0.2.2, h1.2.2, h2.2.2, h3.2.2, min_le_right (1 / ω₂).re (1 / ω₁).re,
    re_div_pos_of_re_pos hω₂]

/-- **Global Proportionality Theorem for the Hyperbolic Beta Integral**: for periods `ω₁, ω₂` with
$\mathrm{Im}(\omega_1 / \omega_2) > 0$ and $\mathrm{Re}(\omega_1), \mathrm{Re}(\omega_2) > 0$,
there exists a constant $C = C(\omega_1, \omega_2)$ such that
`hyperbolicBetaIntegralVal ω₁ ω₂ a = C * hyperbolicBetaRHS ω₁ ω₂ a` for every parameter tuple `a`
in the convergence domain $\mathrm{Re}(a_j) > 0$,
$\mathrm{Re}((\sum_j a_j - \omega_1 - \omega_2)/(\omega_1 \omega_2)) < 0$. -/
theorem exists_const_hyperbolicBetaIntegralVal_eq_mul_rhs
    {ω₁ ω₂ : ℂ} (hω_im : 0 < (ω₁ / ω₂).im) (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re) :
    ∃ C : ℂ, ∀ a : Fin 4 → ℂ, (∀ j : Fin 4, 0 < (a j).re) →
      ((∑ j : Fin 4, a j - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0 →
      hyperbolicBetaIntegralVal ω₁ ω₂ a = C * hyperbolicBetaRHS ω₁ ω₂ a := by
  set z₀ : ℂ := ((smallDelta ω₁ ω₂ / (2 * ((1 / ω₂).re + (1 / ω₁).re)) : ℝ) : ℂ) * (ω₁ + ω₂)
  have hz₀ : z₀ ∈ smallBox ω₁ ω₂ := mem_smallBox_basePoint hω₁_re hω₂_re
  set b₀ : Fin 4 → ℂ := fun _ ↦ z₀
  set C : ℂ := hyperbolicBetaIntegralVal ω₁ ω₂ b₀ / hyperbolicBetaRHS ω₁ ω₂ b₀
  have hbox_eq : ∀ a : Fin 4 → ℂ, (∀ j : Fin 4, a j ∈ smallBox ω₁ ω₂) →
      hyperbolicBetaIntegralVal ω₁ ω₂ a = C * hyperbolicBetaRHS ω₁ ω₂ a := fun a ha ↦ by
    set Rq : (Fin 4 → ℂ) → ℂ := fun x ↦
      hyperbolicBetaIntegralVal ω₁ ω₂ x / hyperbolicBetaRHS ω₁ ω₂ x
    have hms := fun {x₀ x₁ x₂ x₃} h0 h1 h2 h3 ↦
      box_mem_sliceDom hω_im hω₂_re (a₀ := x₀) (a₁ := x₁) (a₂ := x₂) (a₃ := x₃) h0 h1 h2 h3
    have hswap : ∀ x k, Rq (x ∘ Equiv.swap 0 k) = Rq x := fun x k ↦ by
      simp only [Rq, hyperbolicBetaIntegralVal_comp_equiv, hyperbolicBetaRHS_comp_equiv]
    have hupd : ∀ (x : Fin 4 → ℂ) (k : Fin 4) (u : ℂ), (∀ j, x j ∈ smallBox ω₁ ω₂) →
        u ∈ smallBox ω₁ ω₂ → Rq (Function.update x k u) = Rq x := fun x k u hx hu ↦ by
      set y := x ∘ Equiv.swap 0 k
      have hy : ∀ j, y j ∈ smallBox ω₁ ω₂ := fun j ↦ hx _
      have hne : ∀ i : Fin 4, i ≠ 0 → Equiv.swap (0 : Fin 4) k i ≠ k := fun i hi h ↦
        hi ((Equiv.swap (0 : Fin 4) k).injective (h.trans (Equiv.swap_apply_left 0 k).symm))
      have h1 : Function.update x k u ∘ Equiv.swap 0 k = ![u, y 1, y 2, y 3] := by
        ext j; fin_cases j
        · simp
        · simp [y, Function.update_of_ne (hne 1 (by decide))]
        · simp [y, Function.update_of_ne (hne 2 (by decide))]
        · simp [y, Function.update_of_ne (hne 3 (by decide))]
      have h2 : x ∘ Equiv.swap 0 k = ![y 0, y 1, y 2, y 3] := by ext j; fin_cases j <;> rfl
      rw [← hswap (Function.update x k u) k, h1, ← hswap x k, h2]
      exact slice_quot_const hω_im hω₁_re hω₂_re (hy 1) (hy 2) (hy 3)
        (hms hu (hy 1) (hy 2) (hy 3)) (hms (hy 0) (hy 1) (hy 2) (hy 3))
    have hb_box : ∀ j, b₀ j ∈ smallBox ω₁ ω₂ := fun _ ↦ hz₀
    have h1 := hupd b₀ 0 (a 0) hb_box (ha 0)
    have h2 := hupd (Function.update b₀ 0 (a 0)) 1 (a 1)
      (fun j ↦ by by_cases h : j = 0 <;> simp [h, ha 0, hz₀, b₀]) (ha 1)
    have h3 := hupd (Function.update (Function.update b₀ 0 (a 0)) 1 (a 1)) 2 (a 2)
      (fun j ↦ by fin_cases j <;> simp [ha 0, ha 1, hz₀, b₀]) (ha 2)
    have h4 := hupd (Function.update (Function.update (Function.update b₀ 0 (a 0)) 1 (a 1)) 2 (a 2))
      3 (a 3) (fun j ↦ by fin_cases j <;> simp [ha 0, ha 1, ha 2, hz₀, b₀]) (ha 3)
    have hfin : Function.update (Function.update (Function.update (Function.update b₀ 0 (a 0))
        1 (a 1)) 2 (a 2)) 3 (a 3) = a := by ext j; fin_cases j <;> simp
    have hq : Rq a = C := by rw [← hfin, h4, h3, h2, h1]
    have hR_ne : hyperbolicBetaRHS ω₁ ω₂ a ≠ 0 := by
      rw [show a = ![a 0, a 1, a 2, a 3] by ext j; fin_cases j <;> rfl]
      exact hyperbolicBetaRHS_ne_zero_of_sliceDom hω_im hω₁_re hω₂_re (ha 1) (ha 2) (ha 3)
        (hms (ha 0) (ha 1) (ha 2) (ha 3))
    exact (div_eq_iff hR_ne).mp hq
  refine ⟨C, fun a ha_re ha_sum ↦ ?_⟩
  set d : Fin 4 → ℂ := fun j ↦ a j - b₀ j
  set U : Set ℂ := { ζ : ℂ | (∀ j : Fin 4, 0 < (b₀ j + ζ * d j).re) ∧
    ((∑ j : Fin 4, (b₀ j + ζ * d j) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0 }
  have hU_conv : Convex ℝ U := by
    have h1 : Convex ℝ { ζ : ℂ | ∀ j : Fin 4, 0 < (b₀ j + ζ * d j).re } := by
      rw [show { ζ : ℂ | ∀ j : Fin 4, 0 < (b₀ j + ζ * d j).re } =
        ⋂ j : Fin 4, { ζ : ℂ | 0 < (b₀ j + ζ * d j).re } by ext; simp]
      exact convex_iInter fun j ↦ convex_re_affine_pos (b₀ j) (d j)
    have h2 : Convex ℝ
        { ζ : ℂ | ((∑ j : Fin 4, (b₀ j + ζ * d j) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0 } := by
      have hset : { ζ : ℂ | ((∑ j : Fin 4, (b₀ j + ζ * d j) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0 } =
          { ζ : ℂ | 0 < (((ω₁ + ω₂ - ∑ j : Fin 4, b₀ j) / (ω₁ * ω₂)) +
            ζ * (-(∑ j : Fin 4, d j) / (ω₁ * ω₂))).re } := by
        ext ζ; simp only [Set.mem_ofPred_eq]
        rw [show ((ω₁ + ω₂ - ∑ j : Fin 4, b₀ j) / (ω₁ * ω₂)) +
            ζ * (-(∑ j : Fin 4, d j) / (ω₁ * ω₂)) =
            -((∑ j : Fin 4, (b₀ j + ζ * d j) - (ω₁ + ω₂)) / (ω₁ * ω₂)) by
          simp only [Fin.sum_univ_four]; ring, Complex.neg_re, neg_pos]
      rw [hset]; exact convex_re_affine_pos _ _
    exact h1.inter h2
  have h0U : (0 : ℂ) ∈ U := ⟨fun j ↦ by simpa [b₀] using hz₀.1, by
    simp only [Fin.sum_univ_four, b₀, zero_mul, add_zero]
    exact (box_mem_sliceDom hω_im hω₂_re hz₀ hz₀ hz₀ hz₀).2⟩
  have h1U : (1 : ℂ) ∈ U := ⟨fun j ↦ by simpa [d] using ha_re j, by simpa [d] using ha_sum⟩
  set g : ℂ → ℂ := fun ζ ↦ hyperbolicBetaIntegralVal ω₁ ω₂ (fun j ↦ b₀ j + ζ * d j) -
    C * hyperbolicBetaRHS ω₁ ω₂ (fun j ↦ b₀ j + ζ * d j)
  have hg_anal : AnalyticOnNhd ℂ g U :=
    ((differentiableOn_hyperbolicBetaIntegralVal_line hω_im hω₁_re hω₂_re b₀ d).sub
      ((differentiableOn_hyperbolicBetaRHS_line hω_im hω₁_re hω₂_re b₀ d).const_mul C)
    ).analyticOnNhd (isOpen_lineDom ω₁ ω₂ b₀ d)
  have hV_open : IsOpen { ζ : ℂ | ∀ j : Fin 4, b₀ j + ζ * d j ∈ smallBox ω₁ ω₂ } := by
    rw [show { ζ : ℂ | ∀ j : Fin 4, b₀ j + ζ * d j ∈ smallBox ω₁ ω₂ } =
      ⋂ j : Fin 4, (fun ζ ↦ b₀ j + ζ * d j) ⁻¹' smallBox ω₁ ω₂ by ext; simp]
    exact isOpen_iInter_of_finite fun j ↦ (isOpen_smallBox ω₁ ω₂).preimage (by fun_prop)
  have hev : g =ᶠ[𝓝 (0 : ℂ)] 0 := Filter.eventually_of_mem
    (hV_open.mem_nhds fun j ↦ by simpa [b₀] using hz₀) fun ζ hζ ↦ sub_eq_zero.mpr (hbox_eq _ hζ)
  have hzero := hg_anal.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conv.isPreconnected
    h0U hev h1U
  rw [Pi.zero_apply] at hzero; dsimp only [g] at hzero
  rwa [show (fun j : Fin 4 ↦ b₀ j + (1 : ℂ) * d j) = a by ext j; simp [d], sub_eq_zero] at hzero

end EllipticGamma
