/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Srivastava–Panda Multivariate Fox H-Function and Bivariate Meijer G-Function

This module develops the vertical-line Mellin–Barnes contour integral theory of the
Srivastava–Panda multivariate Fox $H$-function
$H_{p,q:p_1,q_1;\dots;p_r,q_r}^{0,n:m_1,n_1;\dots;m_r,n_r}(z_1,\dots,z_r)$ (with $m_0 = 0$) and its
unit-weight $r = 2$ specialization, the Agarwal–Shah bivariate Meijer $G$-function.

## Main declarations

* `PaperLib.Complex.foxHJointKernel`, `PaperLib.Complex.foxHMarginalKernel`,
  `PaperLib.Complex.foxHIntegrand`, `PaperLib.Complex.FoxHSeparates`,
  `PaperLib.Complex.multivariateFoxHAbscissa`, `PaperLib.Complex.multivariateFoxHLine`,
  `PaperLib.Complex.multivariateFoxH`, `PaperLib.Complex.bivariateMeijerGLine`,
  `PaperLib.Complex.bivariateMeijerG`: joint and marginal Gamma kernels, pole separation,
  canonical abscissae, and multivariate Fox $H$ / bivariate Meijer $G$ integrals.
* `PaperLib.Complex.foxHSeparates_nil_multivariateFoxHAbscissa`,
  `PaperLib.Complex.multivariateFoxHAbscissa_mem_Ioo`,
  `PaperLib.Complex.foxHSeparates_of_mem_Ioo`, `PaperLib.Complex.exists_foxHSeparates_within`,
  `PaperLib.Complex.convex_foxHSeparates`, `PaperLib.Complex.isOpen_foxHSeparates`:
  pole-separation criteria and convexity/openness of the separating region.
* `PaperLib.Complex.multivariateFoxHLine_nil_eq_prod`,
  `PaperLib.Complex.integrable_foxHIntegrand_nil_of_marginal`:
  exact product factorization for empty joint parameter lists.
* `PaperLib.Complex.foxHDecayMargin`, `PaperLib.Complex.exists_norm_foxHKernel_strip_bound`,
  `PaperLib.Complex.continuous_foxHIntegrand_line`,
  `PaperLib.Complex.integrable_foxHIntegrand_of_decayMargin`,
  `PaperLib.Complex.integrable_foxHIntegrand_of_arg_lt`:
  vertical Stirling domination and Bochner integrability.
* `PaperLib.Complex.multivariateFoxHLine_update_eq_of_separates`,
  `PaperLib.Complex.multivariateFoxHLine_eq_of_separates_box`,
  `PaperLib.Complex.multivariateFoxHLine_eq_of_separates`,
  `PaperLib.Complex.multivariateFoxH_eq_multivariateFoxHLine`:
  vertical Cauchy contour-shift invariance across arbitrary separating abscissa vectors.

## References

* H. M. Srivastava and R. Panda, *Some bilateral generating functions for a class of generalized
  hypergeometric polynomials*, J. Reine Angew. Math. **283/284** (1976), 265–274.
* H. M. Srivastava, K. C. Gupta, and S. P. Goyal, *The H-Functions of One and Two Variables with
  Applications*, South Asian Publishers, New Delhi, 1982.
* A. A. Kilbas and M. Saigo, *H-Transforms: Theory and Applications*, Chapman & Hall/CRC, 2004.
-/

public section

open Filter MeasureTheory Set Complex
open scoped Real Topology Interval

namespace PaperLib.Complex

/-! ### Definitions, pole separation, and canonical abscissa -/

section Definitions

/-- Joint Gamma quotient kernel of the Srivastava–Panda multivariate Fox $H$-function (with
$m_0 = 0$), taking numerator pairs `an` and denominator pairs `ap`, `bq` of `(a, w)` with
`a : ℂ` and weight vector `w : Fin r → ℝ`. -/
noncomputable def foxHJointKernel {r : ℕ} (an ap bq : List (ℂ × (Fin r → ℝ)))
    (ζ : Fin r → ℂ) : ℂ :=
  (an.map fun p ↦ Gamma (1 - p.1 + ∑ ℓ : Fin r, (p.2 ℓ : ℂ) * ζ ℓ)).prod /
    ((ap.map fun p ↦ Gamma (p.1 - ∑ ℓ : Fin r, (p.2 ℓ : ℂ) * ζ ℓ)).prod *
      (bq.map fun p ↦ Gamma (1 - p.1 + ∑ ℓ : Fin r, (p.2 ℓ : ℂ) * ζ ℓ)).prod)

/-- Definitional unfolding of `PaperLib.Complex.foxHJointKernel`. -/
theorem foxHJointKernel_def {r : ℕ} (an ap bq : List (ℂ × (Fin r → ℝ))) (ζ : Fin r → ℂ) :
    foxHJointKernel an ap bq ζ =
      (an.map fun p ↦ Gamma (1 - p.1 + ∑ ℓ : Fin r, (p.2 ℓ : ℂ) * ζ ℓ)).prod /
        ((ap.map fun p ↦ Gamma (p.1 - ∑ ℓ : Fin r, (p.2 ℓ : ℂ) * ζ ℓ)).prod *
          (bq.map fun p ↦ Gamma (1 - p.1 + ∑ ℓ : Fin r, (p.2 ℓ : ℂ) * ζ ℓ)).prod) := by rfl

@[simp]
theorem foxHJointKernel_nil {r : ℕ} (ζ : Fin r → ℂ) :
    foxHJointKernel ([] : List (ℂ × (Fin r → ℝ))) [] [] ζ = 1 := by simp [foxHJointKernel_def]

@[simp]
theorem foxHJointKernel_cons_an {r : ℕ} (p : ℂ × (Fin r → ℝ))
    (an ap bq : List (ℂ × (Fin r → ℝ))) (ζ : Fin r → ℂ) :
    foxHJointKernel (p :: an) ap bq ζ =
      Gamma (1 - p.1 + ∑ ℓ : Fin r, (p.2 ℓ : ℂ) * ζ ℓ) * foxHJointKernel an ap bq ζ := by
  simp [foxHJointKernel_def, mul_div_assoc]

@[simp]
theorem foxHJointKernel_cons_bq {r : ℕ} (p : ℂ × (Fin r → ℝ))
    (an ap bq : List (ℂ × (Fin r → ℝ))) (ζ : Fin r → ℂ) :
    foxHJointKernel an ap (p :: bq) ζ =
      foxHJointKernel an ap bq ζ / Gamma (1 - p.1 + ∑ ℓ : Fin r, (p.2 ℓ : ℂ) * ζ ℓ) := by
  simp only [foxHJointKernel_def, List.map_cons, List.prod_cons, div_eq_mul_inv, mul_inv]; ring

/-- One-variable marginal Gamma quotient kernel for a single coordinate of the multivariate Fox
$H$-function, with numerator parameter lists `cn`, `dm` and denominator lists `cp`, `dq`. -/
noncomputable def foxHMarginalKernel (cn cp dm dq : List (ℂ × ℝ)) (s : ℂ) : ℂ :=
  ((cn.map fun p ↦ Gamma (1 - p.1 + (p.2 : ℂ) * s)).prod *
      (dm.map fun p ↦ Gamma (p.1 - (p.2 : ℂ) * s)).prod) /
    ((cp.map fun p ↦ Gamma (p.1 - (p.2 : ℂ) * s)).prod *
      (dq.map fun p ↦ Gamma (1 - p.1 + (p.2 : ℂ) * s)).prod)

/-- Definitional unfolding of `PaperLib.Complex.foxHMarginalKernel`. -/
theorem foxHMarginalKernel_def (cn cp dm dq : List (ℂ × ℝ)) (s : ℂ) :
    foxHMarginalKernel cn cp dm dq s =
      ((cn.map fun p ↦ Gamma (1 - p.1 + (p.2 : ℂ) * s)).prod *
          (dm.map fun p ↦ Gamma (p.1 - (p.2 : ℂ) * s)).prod) /
        ((cp.map fun p ↦ Gamma (p.1 - (p.2 : ℂ) * s)).prod *
          (dq.map fun p ↦ Gamma (1 - p.1 + (p.2 : ℂ) * s)).prod) := by rfl

@[simp]
theorem foxHMarginalKernel_nil (s : ℂ) : foxHMarginalKernel [] [] [] [] s = 1 := by
  simp [foxHMarginalKernel_def]

/-- Full Mellin–Barnes integrand of the $r$-variate Fox $H$-function at argument `z : Fin r → ℂ`
and spectral variable `ζ : Fin r → ℂ`. -/
noncomputable def foxHIntegrand {r : ℕ} (an ap bq : List (ℂ × (Fin r → ℝ)))
    (cn cp dm dq : Fin r → List (ℂ × ℝ)) (z ζ : Fin r → ℂ) : ℂ :=
  foxHJointKernel an ap bq ζ *
    ∏ ℓ : Fin r, (foxHMarginalKernel (cn ℓ) (cp ℓ) (dm ℓ) (dq ℓ) (ζ ℓ) * (z ℓ) ^ (ζ ℓ))

/-- Definitional unfolding of `PaperLib.Complex.foxHIntegrand`. -/
theorem foxHIntegrand_def {r : ℕ} (an ap bq : List (ℂ × (Fin r → ℝ)))
    (cn cp dm dq : Fin r → List (ℂ × ℝ)) (z ζ : Fin r → ℂ) :
    foxHIntegrand an ap bq cn cp dm dq z ζ = foxHJointKernel an ap bq ζ *
      ∏ ℓ : Fin r, (foxHMarginalKernel (cn ℓ) (cp ℓ) (dm ℓ) (dq ℓ) (ζ ℓ) * (z ℓ) ^ (ζ ℓ)) := by rfl

/-- Pole-separation condition on a vertical contour abscissa `σ : Fin r → ℝ`: every joint
numerator Gamma argument in `an` and every marginal numerator Gamma argument in `cn ℓ` and `dm ℓ`
lies strictly in the open right half-plane `{w : ℂ | 0 < w.re}` along `ζ ℓ = σ ℓ + t ℓ * I`,
with strictly positive marginal weights in `cn ℓ` and `dm ℓ`. -/
def FoxHSeparates {r : ℕ} (an : List (ℂ × (Fin r → ℝ)))
    (cn dm : Fin r → List (ℂ × ℝ)) (σ : Fin r → ℝ) : Prop :=
  (∀ p ∈ an, p.1.re - 1 < ∑ ℓ : Fin r, p.2 ℓ * σ ℓ) ∧
    (∀ ℓ : Fin r, ∀ p ∈ cn ℓ, 0 < p.2 ∧ (p.1.re - 1) / p.2 < σ ℓ) ∧
    (∀ ℓ : Fin r, ∀ p ∈ dm ℓ, 0 < p.2 ∧ σ ℓ < p.1.re / p.2)

/-- Expanded characterization of `PaperLib.Complex.FoxHSeparates`. -/
theorem foxHSeparates_iff {r : ℕ} (an : List (ℂ × (Fin r → ℝ)))
    (cn dm : Fin r → List (ℂ × ℝ)) (σ : Fin r → ℝ) :
    FoxHSeparates an cn dm σ ↔
      (∀ p ∈ an, p.1.re - 1 < ∑ ℓ : Fin r, p.2 ℓ * σ ℓ) ∧
        (∀ ℓ : Fin r, ∀ p ∈ cn ℓ, 0 < p.2 ∧ (p.1.re - 1) / p.2 < σ ℓ) ∧
        (∀ ℓ : Fin r, ∀ p ∈ dm ℓ, 0 < p.2 ∧ σ ℓ < p.1.re / p.2) := Iff.rfl

/-- Multivariate Fox $H$-function contour integral along the vertical product plane
`ζ ℓ = σ ℓ + t ℓ * I` (`t : Fin r → ℝ`), normalized by `(2 * π) ^ (-r)`. Under Bochner
totalization, this evaluates to `0` when the integrand is not integrable. -/
noncomputable def multivariateFoxHLine {r : ℕ} (an ap bq : List (ℂ × (Fin r → ℝ)))
    (cn cp dm dq : Fin r → List (ℂ × ℝ)) (σ : Fin r → ℝ) (z : Fin r → ℂ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ r)⁻¹ *
    ∫ t : Fin r → ℝ,
      foxHIntegrand an ap bq cn cp dm dq z (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I)

/-- Definitional unfolding of `PaperLib.Complex.multivariateFoxHLine`. -/
theorem multivariateFoxHLine_def {r : ℕ} (an ap bq : List (ℂ × (Fin r → ℝ)))
    (cn cp dm dq : Fin r → List (ℂ × ℝ)) (σ : Fin r → ℝ) (z : Fin r → ℂ) :
    multivariateFoxHLine an ap bq cn cp dm dq σ z = ((2 * Real.pi : ℂ) ^ r)⁻¹ *
      ∫ t : Fin r → ℝ, foxHIntegrand an ap bq cn cp dm dq z
        (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I) := by rfl

/-- Constructive canonical abscissa vector `multivariateFoxHAbscissa cn dm : Fin r → ℝ`
determined by the marginal numerator parameter lists `cn` and `dm`. When both `cn ℓ` and `dm ℓ`
are nonempty with marginal lower bound `lo` and upper bound `hi`, it places `σ ℓ` at the canonical
midpoint `(lo + hi) / 2`. -/
noncomputable def multivariateFoxHAbscissa {r : ℕ} (cn dm : Fin r → List (ℂ × ℝ)) (ℓ : Fin r) : ℝ :=
  match cn ℓ, dm ℓ with
  | [], [] => 0
  | [], d :: ds => (ds.foldl (fun acc p ↦ min acc (p.1.re / p.2)) (d.1.re / d.2)) - 1
  | c :: cs, [] =>
      (cs.foldl (fun acc p ↦ max acc ((p.1.re - 1) / p.2)) ((c.1.re - 1) / c.2)) + 1
  | c :: cs, d :: ds =>
      let lo := cs.foldl (fun acc p ↦ max acc ((p.1.re - 1) / p.2)) ((c.1.re - 1) / c.2)
      let hi := ds.foldl (fun acc p ↦ min acc (p.1.re / p.2)) (d.1.re / d.2)
      (lo + hi) / 2

/-- Definitional unfolding of `PaperLib.Complex.multivariateFoxHAbscissa`. -/
theorem multivariateFoxHAbscissa_def {r : ℕ} (cn dm : Fin r → List (ℂ × ℝ)) (ℓ : Fin r) :
    multivariateFoxHAbscissa cn dm ℓ =
      match cn ℓ, dm ℓ with
      | [], [] => 0
      | [], d :: ds => (ds.foldl (fun acc p ↦ min acc (p.1.re / p.2)) (d.1.re / d.2)) - 1
      | c :: cs, [] =>
          (cs.foldl (fun acc p ↦ max acc ((p.1.re - 1) / p.2)) ((c.1.re - 1) / c.2)) + 1
      | c :: cs, d :: ds =>
          let lo := cs.foldl (fun acc p ↦ max acc ((p.1.re - 1) / p.2)) ((c.1.re - 1) / c.2)
          let hi := ds.foldl (fun acc p ↦ min acc (p.1.re / p.2)) (d.1.re / d.2)
          (lo + hi) / 2 := by rfl

private lemma foldl_max_rel (R : ℝ → ℝ → Prop) (hR : ∀ {x y z}, R x z → R y z → R (max x y) z)
    (f : ℂ × ℝ → ℝ) {init b : ℝ} (l : List (ℂ × ℝ)) (h₀ : R init b) (hl : ∀ p ∈ l, R (f p) b) :
    R (l.foldl (fun acc p ↦ max acc (f p)) init) b := by
  induction l generalizing init with
  | nil => exact h₀
  | cons hd tl ih =>
    exact ih (hR h₀ (hl hd List.mem_cons_self)) fun p hp ↦ hl p (List.mem_cons_of_mem hd hp)

private lemma rel_foldl_min (R : ℝ → ℝ → Prop) (hR : ∀ {x y z}, R x y → R x z → R x (min y z))
    (f : ℂ × ℝ → ℝ) {init a : ℝ} (l : List (ℂ × ℝ)) (h₀ : R a init) (hl : ∀ p ∈ l, R a (f p)) :
    R a (l.foldl (fun acc p ↦ min acc (f p)) init) := by
  induction l generalizing init with
  | nil => exact h₀
  | cons hd tl ih =>
    exact ih (hR h₀ (hl hd List.mem_cons_self)) fun p hp ↦ hl p (List.mem_cons_of_mem hd hp)

private lemma foldl_op_rel (R : ℝ → ℝ → Prop) (hrefl : ∀ x, R x x)
    (htrans : ∀ {x y z}, R x y → R y z → R x z) (op : ℝ → ℝ → ℝ)
    (h₁ : ∀ x y, R x (op x y)) (h₂ : ∀ x y, R y (op x y)) (f : ℂ × ℝ → ℝ) (c : ℂ × ℝ)
    (cs : List (ℂ × ℝ)) {p : ℂ × ℝ} (hp : p ∈ c :: cs) :
    R (f p) (cs.foldl (fun acc q ↦ op acc (f q)) (f c)) := by
  have haux : ∀ (init : ℝ) (l : List (ℂ × ℝ)), R init (l.foldl (fun acc q ↦ op acc (f q)) init) ∧
      ∀ q ∈ l, R (f q) (l.foldl (fun acc r ↦ op acc (f r)) init) := fun init l ↦ by
    induction l generalizing init with
    | nil => exact ⟨hrefl _, by simp⟩
    | cons hd _ ih =>
      obtain ⟨hl, hr⟩ := ih (op init (f hd))
      exact ⟨htrans (h₁ _ _) hl, fun q hq ↦ by
        rcases List.mem_cons.mp hq with rfl | hm <;> [exact htrans (h₂ _ _) hl; exact hr q hm]⟩
  rcases List.mem_cons.mp hp with rfl | hm; exacts [(haux _ cs).1, (haux _ cs).2 p hm]

private lemma mem_foldl_max_le (f : ℂ × ℝ → ℝ) (c : ℂ × ℝ) (cs : List (ℂ × ℝ))
    {p : ℂ × ℝ} (hp : p ∈ c :: cs) : f p ≤ cs.foldl (fun acc q ↦ max acc (f q)) (f c) :=
  foldl_op_rel (· ≤ ·) le_refl le_trans max le_max_left le_max_right f c cs hp

private lemma foldl_min_le_mem (f : ℂ × ℝ → ℝ) (d : ℂ × ℝ) (ds : List (ℂ × ℝ))
    {q : ℂ × ℝ} (hq : q ∈ d :: ds) : ds.foldl (fun acc p ↦ min acc (f p)) (f d) ≤ f q :=
  foldl_op_rel (· ≥ ·) (fun x ↦ le_refl x) (fun h1 h2 ↦ le_trans h2 h1) min min_le_left
    min_le_right f d ds hq

private lemma foldl_max_lt_foldl_min {r : ℕ} (cn dm : Fin r → List (ℂ × ℝ)) (ℓ : Fin r)
    (c : ℂ × ℝ) (cs : List (ℂ × ℝ)) (d : ℂ × ℝ) (ds : List (ℂ × ℝ))
    (h1 : cn ℓ = c :: cs) (h2 : dm ℓ = d :: ds)
    (hsep : ∀ p ∈ cn ℓ, ∀ q ∈ dm ℓ, (p.1.re - 1) / p.2 < q.1.re / q.2) :
    cs.foldl (fun acc p ↦ max acc ((p.1.re - 1) / p.2)) ((c.1.re - 1) / c.2) <
      ds.foldl (fun acc p ↦ min acc (p.1.re / p.2)) (d.1.re / d.2) :=
  foldl_max_rel (· < ·) max_lt _ cs
    (rel_foldl_min (· < ·) lt_min _ ds (hsep c (h1 ▸ List.mem_cons_self) d
        (h2 ▸ List.mem_cons_self)) fun y hy ↦ hsep c (h1 ▸ List.mem_cons_self) y
        (h2 ▸ List.mem_cons_of_mem d hy)) fun x hx ↦
    rel_foldl_min (· < ·) lt_min _ ds (hsep x (h1 ▸ List.mem_cons_of_mem c hx) d
        (h2 ▸ List.mem_cons_self)) fun y hy ↦ hsep x (h1 ▸ List.mem_cons_of_mem c hx) y
        (h2 ▸ List.mem_cons_of_mem d hy)

/-- Whenever all marginal numerator weights in `cn` and `dm` are positive and every left-pole
abscissa `(p.1.re - 1) / p.2` (`p ∈ cn ℓ`) lies strictly below every right-pole abscissa
`q.1.re / q.2` (`q ∈ dm ℓ`), the canonical abscissa `multivariateFoxHAbscissa cn dm` satisfies
`FoxHSeparates [] cn dm (multivariateFoxHAbscissa cn dm)`. -/
theorem foxHSeparates_nil_multivariateFoxHAbscissa {r : ℕ} (cn dm : Fin r → List (ℂ × ℝ))
    (hcn : ∀ ℓ, ∀ p ∈ cn ℓ, 0 < p.2) (hdm : ∀ ℓ, ∀ p ∈ dm ℓ, 0 < p.2)
    (hsep : ∀ ℓ, ∀ p ∈ cn ℓ, ∀ q ∈ dm ℓ, (p.1.re - 1) / p.2 < q.1.re / q.2) :
    FoxHSeparates [] cn dm (multivariateFoxHAbscissa cn dm) := by
  refine ⟨by simp, fun ℓ p hp ↦ ⟨hcn ℓ p hp, ?_⟩, fun ℓ q hq ↦ ⟨hdm ℓ q hq, ?_⟩⟩
  · cases h1 : cn ℓ with
    | nil => simp [h1] at hp
    | cons c cs =>
      set lo := cs.foldl (fun acc q ↦ max acc ((q.1.re - 1) / q.2)) ((c.1.re - 1) / c.2)
      have hle := mem_foldl_max_le (fun x ↦ (x.1.re - 1) / x.2) c cs (h1 ▸ hp)
      cases h2 : dm ℓ with
      | nil =>
        rw [multivariateFoxHAbscissa_def, h1, h2]; change (p.1.re - 1) / p.2 < lo + 1; linarith
      | cons d ds =>
        set hi := ds.foldl (fun acc q ↦ min acc (q.1.re / q.2)) (d.1.re / d.2)
        have hlt := foldl_max_lt_foldl_min cn dm ℓ c cs d ds h1 h2 (hsep ℓ)
        rw [multivariateFoxHAbscissa_def, h1, h2]; change (p.1.re - 1) / p.2 < (lo + hi) / 2
        linarith
  · cases h2 : dm ℓ with
    | nil => simp [h2] at hq
    | cons d ds =>
      set hi := ds.foldl (fun acc p ↦ min acc (p.1.re / p.2)) (d.1.re / d.2)
      have hge := foldl_min_le_mem (fun x ↦ x.1.re / x.2) d ds (h2 ▸ hq)
      cases h1 : cn ℓ with
      | nil => rw [multivariateFoxHAbscissa_def, h1, h2]; change hi - 1 < q.1.re / q.2; linarith
      | cons c cs =>
        set lo := cs.foldl (fun acc p ↦ max acc ((p.1.re - 1) / p.2)) ((c.1.re - 1) / c.2)
        have hlt := foldl_max_lt_foldl_min cn dm ℓ c cs d ds h1 h2 (hsep ℓ)
        rw [multivariateFoxHAbscissa_def, h1, h2]; change (lo + hi) / 2 < q.1.re / q.2; linarith

/-- If there exists any abscissa vector separating the uncoupled marginal poles `cn` and `dm`, then
the canonical midpoint abscissa `multivariateFoxHAbscissa cn dm` also separates them. -/
theorem foxHSeparates_nil_multivariateFoxHAbscissa_of_exists {r : ℕ}
    (cn dm : Fin r → List (ℂ × ℝ)) (h : ∃ σ, FoxHSeparates [] cn dm σ) :
    FoxHSeparates [] cn dm (multivariateFoxHAbscissa cn dm) := by
  obtain ⟨σ, hσ⟩ := h
  exact foxHSeparates_nil_multivariateFoxHAbscissa cn dm
    (fun ℓ p hp ↦ (hσ.2.1 ℓ p hp).1) (fun ℓ q hq ↦ (hσ.2.2 ℓ q hq).1)
    fun ℓ p hp q hq ↦ (hσ.2.1 ℓ p hp).2.trans (hσ.2.2 ℓ q hq).2

/-- Open-interval membership for the canonical midpoint abscissa: when both `cn ℓ` and `dm ℓ` are
nonempty, some left-pole abscissa lies at least `a` while all lie strictly below `b`, and all
right-pole abscissae lie strictly above `a` while some lies at most `b`, we have
`multivariateFoxHAbscissa cn dm ℓ ∈ Ioo a b`. -/
theorem multivariateFoxHAbscissa_mem_Ioo {r : ℕ} {cn dm : Fin r → List (ℂ × ℝ)} {ℓ : Fin r}
    {a b : ℝ} (hcn_ne : cn ℓ ≠ []) (hdm_ne : dm ℓ ≠ [])
    (hcn_ge : ∃ p ∈ cn ℓ, a ≤ (p.1.re - 1) / p.2)
    (hcn_lt : ∀ p ∈ cn ℓ, (p.1.re - 1) / p.2 < b)
    (hdm_gt : ∀ q ∈ dm ℓ, a < q.1.re / q.2)
    (hdm_le : ∃ q ∈ dm ℓ, q.1.re / q.2 ≤ b) :
    multivariateFoxHAbscissa cn dm ℓ ∈ Ioo a b := by
  cases h1 : cn ℓ with
  | nil => exact absurd h1 hcn_ne
  | cons c cs =>
    cases h2 : dm ℓ with
    | nil => exact absurd h2 hdm_ne
    | cons d ds =>
      obtain ⟨p₀, hp₀, hp₀_ge⟩ := hcn_ge; obtain ⟨q₀, hq₀, hq₀_le⟩ := hdm_le
      set lo := cs.foldl (fun acc p ↦ max acc ((p.1.re - 1) / p.2)) ((c.1.re - 1) / c.2)
      set hi := ds.foldl (fun acc p ↦ min acc (p.1.re / p.2)) (d.1.re / d.2)
      have hlo_ge : a ≤ lo :=
        hp₀_ge.trans (mem_foldl_max_le (fun p ↦ (p.1.re - 1) / p.2) c cs (h1 ▸ hp₀))
      have hlo_lt : lo < b := foldl_max_rel (· < ·) max_lt (fun p ↦ (p.1.re - 1) / p.2) cs
        (hcn_lt c (h1 ▸ List.mem_cons_self)) fun p hp ↦ hcn_lt p (h1 ▸ List.mem_cons_of_mem c hp)
      have hhi_le : hi ≤ b :=
        (foldl_min_le_mem (fun q ↦ q.1.re / q.2) d ds (h2 ▸ hq₀)).trans hq₀_le
      have hhi_gt : a < hi := rel_foldl_min (· < ·) lt_min (fun q ↦ q.1.re / q.2) ds
        (hdm_gt d (h2 ▸ List.mem_cons_self)) fun q hq ↦ hdm_gt q (h2 ▸ List.mem_cons_of_mem d hq)
      rw [multivariateFoxHAbscissa_def, h1, h2]; change (lo + hi) / 2 ∈ Ioo a b
      exact ⟨by linarith, by linarith⟩

/-- Exact midpoint formula for `multivariateFoxHAbscissa`: when `cn ℓ` and `dm ℓ` are nonempty,
all left-pole abscissae are `≤ lo` with equality attained, and all right-pole abscissae are `≥ hi`
with equality attained, `multivariateFoxHAbscissa cn dm ℓ = (lo + hi) / 2`. -/
theorem multivariateFoxHAbscissa_eq_midpoint {r : ℕ} {cn dm : Fin r → List (ℂ × ℝ)} {ℓ : Fin r}
    {lo hi : ℝ} (hcn_ne : cn ℓ ≠ []) (hdm_ne : dm ℓ ≠ [])
    (hcn_le : ∀ p ∈ cn ℓ, (p.1.re - 1) / p.2 ≤ lo)
    (hcn_eq : ∃ p ∈ cn ℓ, (p.1.re - 1) / p.2 = lo)
    (hdm_ge : ∀ q ∈ dm ℓ, hi ≤ q.1.re / q.2)
    (hdm_eq : ∃ q ∈ dm ℓ, q.1.re / q.2 = hi) :
    multivariateFoxHAbscissa cn dm ℓ = (lo + hi) / 2 := by
  cases h1 : cn ℓ with
  | nil => exact absurd h1 hcn_ne
  | cons c cs =>
    cases h2 : dm ℓ with
    | nil => exact absurd h2 hdm_ne
    | cons d ds =>
      obtain ⟨p₀, hp₀, hp₀_eq⟩ := hcn_eq; obtain ⟨q₀, hq₀, hq₀_eq⟩ := hdm_eq
      have hlo_eq := le_antisymm (foldl_max_rel (· ≤ ·) max_le (fun p ↦ (p.1.re - 1) / p.2) cs
          (hcn_le c (h1 ▸ List.mem_cons_self)) fun p hp ↦ hcn_le p (h1 ▸ List.mem_cons_of_mem c hp))
        (hp₀_eq.ge.trans (mem_foldl_max_le (fun p ↦ (p.1.re - 1) / p.2) c cs (h1 ▸ hp₀)))
      have hhi_eq := le_antisymm
        ((foldl_min_le_mem (fun q ↦ q.1.re / q.2) d ds (h2 ▸ hq₀)).trans hq₀_eq.le)
        (rel_foldl_min (· ≤ ·) le_min (fun q ↦ q.1.re / q.2) ds
          (hdm_ge d (h2 ▸ List.mem_cons_self)) fun q hq ↦ hdm_ge q (h2 ▸ List.mem_cons_of_mem d hq))
      rw [multivariateFoxHAbscissa_def, h1, h2]; dsimp only; rw [hlo_eq, hhi_eq]

/-- General box criterion for pole separation: any `σ` in the open coordinate box
`∏ ℓ, (lo ℓ, hi ℓ)` separates `(an, cn, dm)` whenever `cn ℓ` lies at most `lo ℓ`, `dm ℓ` lies at
least `hi ℓ`, and every `p ∈ an` satisfies `p.1.re - 1 < ∑ ℓ, min (p.2 ℓ * lo ℓ) (p.2 ℓ * hi ℓ)`.
-/
theorem foxHSeparates_of_mem_Ioo {r : ℕ}
    (an : List (ℂ × (Fin r → ℝ))) (cn dm : Fin r → List (ℂ × ℝ))
    {lo hi σ : Fin r → ℝ}
    (hσ : ∀ ℓ, σ ℓ ∈ Ioo (lo ℓ) (hi ℓ))
    (hcn : ∀ ℓ, ∀ p ∈ cn ℓ, 0 < p.2 ∧ (p.1.re - 1) / p.2 ≤ lo ℓ)
    (hdm : ∀ ℓ, ∀ q ∈ dm ℓ, 0 < q.2 ∧ hi ℓ ≤ q.1.re / q.2)
    (han : ∀ p ∈ an, p.1.re - 1 < ∑ ℓ : Fin r, min (p.2 ℓ * lo ℓ) (p.2 ℓ * hi ℓ)) :
    FoxHSeparates an cn dm σ := by
  refine ⟨fun p hp ↦ (han p hp).trans_le (Finset.sum_le_sum fun ℓ _ ↦ ?_),
    fun ℓ p hp ↦ ⟨(hcn ℓ p hp).1, (hcn ℓ p hp).2.trans_lt (hσ ℓ).1⟩,
    fun ℓ q hq ↦ ⟨(hdm ℓ q hq).1, (hσ ℓ).2.trans_le (hdm ℓ q hq).2⟩⟩
  rcases le_total 0 (p.2 ℓ) with hw | hw
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hσ ℓ).1.le hw)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hσ ℓ).2.le hw)

/-- General joint pole-separation criterion for the canonical midpoint abscissa
`multivariateFoxHAbscissa cn dm` over arbitrary marginal bounds `lo ℓ < hi ℓ`. -/
theorem foxHSeparates_multivariateFoxHAbscissa_of_bounds {r : ℕ}
    (an : List (ℂ × (Fin r → ℝ))) (cn dm : Fin r → List (ℂ × ℝ)) (lo hi : Fin r → ℝ)
    (hcn_ne : ∀ ℓ, cn ℓ ≠ []) (hdm_ne : ∀ ℓ, dm ℓ ≠ [])
    (hlo_hi : ∀ ℓ, lo ℓ < hi ℓ)
    (hcn_le : ∀ ℓ, ∀ p ∈ cn ℓ, 0 < p.2 ∧ (p.1.re - 1) / p.2 ≤ lo ℓ)
    (hcn_eq : ∀ ℓ, ∃ p ∈ cn ℓ, (p.1.re - 1) / p.2 = lo ℓ)
    (hdm_ge : ∀ ℓ, ∀ q ∈ dm ℓ, 0 < q.2 ∧ hi ℓ ≤ q.1.re / q.2)
    (hdm_eq : ∀ ℓ, ∃ q ∈ dm ℓ, q.1.re / q.2 = hi ℓ)
    (han : ∀ p ∈ an, p.1.re - 1 < ∑ ℓ : Fin r, min (p.2 ℓ * lo ℓ) (p.2 ℓ * hi ℓ)) :
    FoxHSeparates an cn dm (multivariateFoxHAbscissa cn dm) := by
  refine foxHSeparates_of_mem_Ioo an cn dm (fun ℓ ↦ ?_) hcn_le hdm_ge han
  rw [multivariateFoxHAbscissa_eq_midpoint (hcn_ne ℓ) (hdm_ne ℓ)
    (fun p hp ↦ (hcn_le ℓ p hp).2) (hcn_eq ℓ) (fun q hq ↦ (hdm_ge ℓ q hq).2) (hdm_eq ℓ)]
  exact ⟨by linarith [hlo_hi ℓ], by linarith [hlo_hi ℓ]⟩

private lemma exists_pos_margin_list {r : ℕ} (an : List (ℂ × (Fin r → ℝ))) (lo : Fin r → ℝ)
    (han : ∀ p ∈ an, p.1.re - 1 < ∑ ℓ : Fin r, p.2 ℓ * lo ℓ) :
    ∃ δ₀ > 0, ∀ p ∈ an, δ₀ * (∑ ℓ : Fin r, |p.2 ℓ| + 1) ≤
      (∑ ℓ : Fin r, p.2 ℓ * lo ℓ) - (p.1.re - 1) := by
  induction an with
  | nil => exact ⟨1, one_pos, fun _ hp ↦ False.elim (List.not_mem_nil hp)⟩
  | cons p ps ih =>
    obtain ⟨δ₂, hδ₂, hps⟩ := ih fun q hq ↦ han q (List.mem_cons_of_mem p hq)
    have hden : 0 < ∑ ℓ : Fin r, |p.2 ℓ| + 1 :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos
    refine ⟨min (((∑ ℓ : Fin r, p.2 ℓ * lo ℓ) - (p.1.re - 1)) / (∑ ℓ : Fin r, |p.2 ℓ| + 1)) δ₂,
      lt_min (div_pos (sub_pos.mpr (han p List.mem_cons_self)) hden) hδ₂, fun q hq ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hden.le).trans_eq
        (div_mul_cancel₀ _ hden.ne')
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (hps q hmem)

/-- Existence of a separating abscissa vector arbitrarily close to `lo`: whenever `lo ℓ < hi ℓ`,
the marginal poles lie outside `(lo ℓ, hi ℓ)`, and `p.1.re - 1 < ∑ ℓ, p.2 ℓ * lo ℓ` for all
`p ∈ an`, for every `ε > 0` there exists a separating `σ` with
`σ ℓ ∈ Ioo (lo ℓ) (min (hi ℓ) (lo ℓ + ε))`. -/
theorem exists_foxHSeparates_within {r : ℕ}
    (an : List (ℂ × (Fin r → ℝ))) (cn dm : Fin r → List (ℂ × ℝ))
    {lo hi : Fin r → ℝ} {ε : ℝ} (hlo_hi : ∀ ℓ, lo ℓ < hi ℓ)
    (hcn : ∀ ℓ, ∀ p ∈ cn ℓ, 0 < p.2 ∧ (p.1.re - 1) / p.2 ≤ lo ℓ)
    (hdm : ∀ ℓ, ∀ q ∈ dm ℓ, 0 < q.2 ∧ hi ℓ ≤ q.1.re / q.2)
    (han : ∀ p ∈ an, p.1.re - 1 < ∑ ℓ : Fin r, p.2 ℓ * lo ℓ) (hε : 0 < ε) :
    ∃ σ : Fin r → ℝ,
      (∀ ℓ, σ ℓ ∈ Ioo (lo ℓ) (min (hi ℓ) (lo ℓ + ε))) ∧ FoxHSeparates an cn dm σ := by
  obtain ⟨δ₀, hδ₀, hmargin⟩ := exists_pos_margin_list an lo han
  let d := fun ℓ ↦ min ((hi ℓ - lo ℓ) / 2) (min (ε / 2) δ₀); let σ := fun ℓ ↦ lo ℓ + d ℓ
  have hd_pos : ∀ ℓ, 0 < d ℓ := fun ℓ ↦
    lt_min (half_pos (sub_pos.mpr (hlo_hi ℓ))) (lt_min (half_pos hε) hδ₀)
  have hσ_mem : ∀ ℓ, σ ℓ ∈ Ioo (lo ℓ) (min (hi ℓ) (lo ℓ + ε)) := fun ℓ ↦
    ⟨lt_add_of_pos_right _ (hd_pos ℓ), lt_min
      (by linarith [min_le_left ((hi ℓ - lo ℓ) / 2) (min (ε / 2) δ₀), hlo_hi ℓ])
      (by linarith [(min_le_right ((hi ℓ - lo ℓ) / 2) (min (ε / 2) δ₀)).trans (min_le_left _ _)])⟩
  refine ⟨σ, hσ_mem, fun p hp ↦ ?_,
    fun ℓ p hp ↦ ⟨(hcn ℓ p hp).1, (hcn ℓ p hp).2.trans_lt (hσ_mem ℓ).1⟩,
    fun ℓ q hq ↦ ⟨(hdm ℓ q hq).1, ((hσ_mem ℓ).2.trans_le (min_le_left _ _)).trans_le
      (hdm ℓ q hq).2⟩⟩
  have hsum_bd : |∑ ℓ : Fin r, p.2 ℓ * d ℓ| ≤ δ₀ * ∑ ℓ : Fin r, |p.2 ℓ| :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun ℓ _ ↦ by
      rw [abs_mul, abs_of_pos (hd_pos ℓ), mul_comm]
      exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
        (abs_nonneg _)).trans_eq (Finset.mul_sum _ _ _).symm
  have hsplit : ∑ ℓ : Fin r, p.2 ℓ * σ ℓ = ∑ ℓ : Fin r, p.2 ℓ * lo ℓ + ∑ ℓ : Fin r, p.2 ℓ * d ℓ :=
    by simp only [σ, mul_add, Finset.sum_add_distrib]
  linarith [hmargin p hp, neg_abs_le (∑ ℓ : Fin r, p.2 ℓ * d ℓ)]

/-- The set of pole-separating abscissa vectors `{σ : Fin r → ℝ | FoxHSeparates an cn dm σ}` is
convex over `ℝ`. -/
theorem convex_foxHSeparates {r : ℕ}
    (an : List (ℂ × (Fin r → ℝ))) (cn dm : Fin r → List (ℂ × ℝ)) :
    Convex ℝ {σ : Fin r → ℝ | FoxHSeparates an cn dm σ} := by
  rw [convex_iff_forall_pos]; intro σ₁ h₁ σ₂ h₂ a b ha hb hab
  have hcomb : ∀ c x y : ℝ, c < x → c < y → c < a * x + b * y := fun c x y hx hy ↦ by
    have hlt := add_lt_add (mul_lt_mul_of_pos_left hx ha) (mul_lt_mul_of_pos_left hy hb)
    have hid : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  refine ⟨fun p hp ↦ ?_, fun ℓ p hp ↦ ⟨(h₁.2.1 ℓ p hp).1, hcomb _ _ _ (h₁.2.1 ℓ p hp).2
      (h₂.2.1 ℓ p hp).2⟩, fun ℓ q hq ↦ ⟨(h₁.2.2 ℓ q hq).1, ?_⟩⟩
  · rw [show ∑ ℓ : Fin r, p.2 ℓ * (a • σ₁ + b • σ₂) ℓ = a * (∑ ℓ : Fin r, p.2 ℓ * σ₁ ℓ) +
        b * (∑ ℓ : Fin r, p.2 ℓ * σ₂ ℓ) by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact hcomb _ _ _ (h₁.1 p hp) (h₂.1 p hp)
  · have hlt := hcomb (-(q.1.re / q.2)) (-(σ₁ ℓ)) (-(σ₂ ℓ)) (neg_lt_neg (h₁.2.2 ℓ q hq).2)
      (neg_lt_neg (h₂.2.2 ℓ q hq).2)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

/-- The set of pole-separating abscissa vectors `{σ : Fin r → ℝ | FoxHSeparates an cn dm σ}` is
open in `Fin r → ℝ`. -/
theorem isOpen_foxHSeparates {r : ℕ}
    (an : List (ℂ × (Fin r → ℝ))) (cn dm : Fin r → List (ℂ × ℝ)) :
    IsOpen {σ : Fin r → ℝ | FoxHSeparates an cn dm σ} := by
  rw [show {σ : Fin r → ℝ | FoxHSeparates an cn dm σ} =
      (⋂ p ∈ an, {σ : Fin r → ℝ | p.1.re - 1 < ∑ ℓ : Fin r, p.2 ℓ * σ ℓ}) ∩
      ((⋂ ℓ : Fin r, ⋂ p ∈ cn ℓ, {σ : Fin r → ℝ | 0 < p.2 ∧ (p.1.re - 1) / p.2 < σ ℓ}) ∩
       (⋂ ℓ : Fin r, ⋂ q ∈ dm ℓ, {σ : Fin r → ℝ | 0 < q.2 ∧ σ ℓ < q.1.re / q.2})) by
    ext σ; simp [FoxHSeparates] ]
  refine (an.finite_toSet.isOpen_biInter fun _ _ ↦ isOpen_lt continuous_const (by fun_prop)).inter
    ((isOpen_iInter_of_finite fun ℓ ↦ (cn ℓ).finite_toSet.isOpen_biInter fun _ _ ↦
        isOpen_const.inter (isOpen_lt continuous_const (continuous_apply ℓ))).inter
      (isOpen_iInter_of_finite fun ℓ ↦ (dm ℓ).finite_toSet.isOpen_biInter fun _ _ ↦
        isOpen_const.inter (isOpen_lt (continuous_apply ℓ) continuous_const)))

/-- Canonical Srivastava–Panda multivariate Fox $H$-function
$H_{p,q:p_1,q_1;\dots;p_r,q_r}^{0,n:m_1,n_1;\dots;m_r,n_r}(z_1,\dots,z_r)$: evaluates
`multivariateFoxHLine` at `multivariateFoxHAbscissa cn dm` whenever it separates poles, otherwise at
any separating abscissa `σ` if one exists, and `0` when no separating contour exists. -/
noncomputable def multivariateFoxH {r : ℕ} (an ap bq : List (ℂ × (Fin r → ℝ)))
    (cn cp dm dq : Fin r → List (ℂ × ℝ)) (z : Fin r → ℂ) : ℂ := by
  classical
  exact if FoxHSeparates an cn dm (multivariateFoxHAbscissa cn dm) then
    multivariateFoxHLine an ap bq cn cp dm dq (multivariateFoxHAbscissa cn dm) z
  else if h : ∃ σ, FoxHSeparates an cn dm σ then
    multivariateFoxHLine an ap bq cn cp dm dq (Classical.choose h) z
  else 0

/-- Definitional unfolding of `PaperLib.Complex.multivariateFoxH`. -/
theorem multivariateFoxH_def {r : ℕ} (an ap bq : List (ℂ × (Fin r → ℝ)))
    (cn cp dm dq : Fin r → List (ℂ × ℝ)) (z : Fin r → ℂ) :
    multivariateFoxH an ap bq cn cp dm dq z = by
      classical
      exact if FoxHSeparates an cn dm (multivariateFoxHAbscissa cn dm) then
        multivariateFoxHLine an ap bq cn cp dm dq (multivariateFoxHAbscissa cn dm) z
      else if h : ∃ σ, FoxHSeparates an cn dm σ then
        multivariateFoxHLine an ap bq cn cp dm dq (Classical.choose h) z
      else 0 := by
  rfl

/-- When the canonical abscissa `multivariateFoxHAbscissa cn dm` satisfies `FoxHSeparates`,
`multivariateFoxH` reduces directly to `multivariateFoxHLine` at `multivariateFoxHAbscissa cn dm`.
-/
theorem multivariateFoxH_eq_of_foxHSeparates_abscissa {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    (z : Fin r → ℂ) (h : FoxHSeparates an cn dm (multivariateFoxHAbscissa cn dm)) :
    multivariateFoxH an ap bq cn cp dm dq z =
      multivariateFoxHLine an ap bq cn cp dm dq (multivariateFoxHAbscissa cn dm) z := by
  rw [multivariateFoxH_def]
  classical
  exact ite_eq_left h

/-- Agarwal–Shah bivariate Meijer $G$-function along a fixed vertical product contour
$(\sigma_1 + i \mathbb{R}) \times (\sigma_2 + i \mathbb{R})$, obtained as the unit-weight $r = 2$
specialization of `multivariateFoxHLine`. -/
noncomputable def bivariateMeijerGLine (an ap bq : List ℂ)
    (cn₁ cp₁ dm₁ dq₁ cn₂ cp₂ dm₂ dq₂ : List ℂ) (σ₁ σ₂ : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  multivariateFoxHLine (an.map fun a ↦ (a, fun _ ↦ 1)) (ap.map fun a ↦ (a, fun _ ↦ 1))
    (bq.map fun b ↦ (b, fun _ ↦ 1)) ![cn₁.map (·, 1), cn₂.map (·, 1)]
    ![cp₁.map (·, 1), cp₂.map (·, 1)] ![dm₁.map (·, 1), dm₂.map (·, 1)]
    ![dq₁.map (·, 1), dq₂.map (·, 1)] ![σ₁, σ₂] ![z₁, z₂]

/-- Definitional unfolding of `PaperLib.Complex.bivariateMeijerGLine`. -/
theorem bivariateMeijerGLine_def (an ap bq : List ℂ)
    (cn₁ cp₁ dm₁ dq₁ cn₂ cp₂ dm₂ dq₂ : List ℂ) (σ₁ σ₂ : ℝ) (z₁ z₂ : ℂ) :
    bivariateMeijerGLine an ap bq cn₁ cp₁ dm₁ dq₁ cn₂ cp₂ dm₂ dq₂ σ₁ σ₂ z₁ z₂ =
      multivariateFoxHLine (an.map fun a ↦ (a, fun _ ↦ 1)) (ap.map fun a ↦ (a, fun _ ↦ 1))
        (bq.map fun b ↦ (b, fun _ ↦ 1)) ![cn₁.map (·, 1), cn₂.map (·, 1)]
        ![cp₁.map (·, 1), cp₂.map (·, 1)] ![dm₁.map (·, 1), dm₂.map (·, 1)]
        ![dq₁.map (·, 1), dq₂.map (·, 1)] ![σ₁, σ₂] ![z₁, z₂] := by rfl

/-- Canonical Agarwal–Shah bivariate Meijer $G$-function, obtained as the unit-weight $r = 2$
specialization of `multivariateFoxH`. -/
noncomputable def bivariateMeijerG (an ap bq : List ℂ)
    (cn₁ cp₁ dm₁ dq₁ cn₂ cp₂ dm₂ dq₂ : List ℂ) (z₁ z₂ : ℂ) : ℂ :=
  multivariateFoxH (an.map fun a ↦ (a, fun _ ↦ 1)) (ap.map fun a ↦ (a, fun _ ↦ 1))
    (bq.map fun b ↦ (b, fun _ ↦ 1)) ![cn₁.map (·, 1), cn₂.map (·, 1)]
    ![cp₁.map (·, 1), cp₂.map (·, 1)] ![dm₁.map (·, 1), dm₂.map (·, 1)]
    ![dq₁.map (·, 1), dq₂.map (·, 1)] ![z₁, z₂]

/-- Definitional unfolding of `PaperLib.Complex.bivariateMeijerG`. -/
theorem bivariateMeijerG_def (an ap bq : List ℂ)
    (cn₁ cp₁ dm₁ dq₁ cn₂ cp₂ dm₂ dq₂ : List ℂ) (z₁ z₂ : ℂ) :
    bivariateMeijerG an ap bq cn₁ cp₁ dm₁ dq₁ cn₂ cp₂ dm₂ dq₂ z₁ z₂ =
      multivariateFoxH (an.map fun a ↦ (a, fun _ ↦ 1)) (ap.map fun a ↦ (a, fun _ ↦ 1))
        (bq.map fun b ↦ (b, fun _ ↦ 1)) ![cn₁.map (·, 1), cn₂.map (·, 1)]
        ![cp₁.map (·, 1), cp₂.map (·, 1)] ![dm₁.map (·, 1), dm₂.map (·, 1)]
        ![dq₁.map (·, 1), dq₂.map (·, 1)] ![z₁, z₂] := by rfl

end Definitions

/-! ### Product factorization when joint parameters are empty -/

section ProductFactorization

private lemma integral_fintype_prod {r : ℕ} (f : Fin r → ℝ → ℂ) :
    (∫ t : Fin r → ℝ, ∏ ℓ : Fin r, f ℓ (t ℓ)) = ∏ ℓ : Fin r, ∫ s : ℝ, f ℓ s := by
  induction r with
  | zero => simp [Measure.real_def, volume_pi]
  | succ r ih =>
    rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) 0).symm.integral_comp',
      show (fun p : ℝ × (Fin r → ℝ) ↦ ∏ ℓ : Fin (r + 1), f ℓ ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (r + 1) ↦ ℝ) 0).symm p ℓ)) = fun p ↦ f 0 p.1 * ∏ j : Fin r,
        f j.succ (p.2 j) by ext ⟨x, y⟩; rw [Fin.prod_univ_succ]; simp,
      Measure.volume_eq_prod, integral_prod_mul (f 0) (fun q : Fin r → ℝ ↦ ∏ j : Fin r,
        f j.succ (q j)), ih (fun j ↦ f j.succ)]
    exact (Fin.prod_univ_succ (fun ℓ : Fin (r + 1) ↦ ∫ s : ℝ, f ℓ s)).symm

private lemma integrable_fintype_prod {𝕜 : Type*} [RCLike 𝕜] {r : ℕ} {f : Fin r → ℝ → 𝕜}
    (hf : ∀ ℓ, Integrable (f ℓ)) : Integrable fun t : Fin r → ℝ ↦ ∏ ℓ : Fin r, f ℓ (t ℓ) := by
  induction r with
  | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact integrable_const (1 : 𝕜)
  | succ r ih =>
    refine (((volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) 0).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).mpr (by
        rw [Measure.volume_eq_prod]; exact (hf 0).mul_prod (ih fun j ↦ hf j.succ))).congr
      (.of_forall fun t ↦ by dsimp only [Function.comp_apply]; rw [Fin.prod_univ_succ]
                             simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.tail])

/-- When all three joint parameter lists `an`, `ap`, `bq` are empty, `multivariateFoxHLine`
factors into the product of the $r$ univariate Mellin–Barnes integrals. When any coordinate fails
to be integrable, both sides evaluate to `0` under Bochner totalization. -/
theorem multivariateFoxHLine_nil_eq_prod {r : ℕ}
    (cn cp dm dq : Fin r → List (ℂ × ℝ)) (σ : Fin r → ℝ) (z : Fin r → ℂ) :
    multivariateFoxHLine [] [] [] cn cp dm dq σ z =
      ∏ ℓ : Fin r, ((2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ, foxHMarginalKernel (cn ℓ) (cp ℓ) (dm ℓ) (dq ℓ)
          ((σ ℓ : ℂ) + (t : ℂ) * I) * (z ℓ) ^ ((σ ℓ : ℂ) + (t : ℂ) * I)) := by
  simp only [multivariateFoxHLine_def, foxHIntegrand_def, foxHJointKernel_nil, one_mul]
  rw [integral_fintype_prod (fun ℓ s ↦ foxHMarginalKernel (cn ℓ) (cp ℓ) (dm ℓ) (dq ℓ)
      ((σ ℓ : ℂ) + (s : ℂ) * I) * (z ℓ) ^ ((σ ℓ : ℂ) + (s : ℂ) * I)),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, inv_pow]

/-- If each univariate marginal integrand is integrable on `ℝ`, then the uncoupled $r$-variate
integrand `foxHIntegrand [] [] [] cn cp dm dq z` is integrable on `Fin r → ℝ`. -/
theorem integrable_foxHIntegrand_nil_of_marginal {r : ℕ}
    (cn cp dm dq : Fin r → List (ℂ × ℝ)) (σ : Fin r → ℝ) (z : Fin r → ℂ)
    (hf : ∀ ℓ : Fin r, Integrable fun t : ℝ ↦
      foxHMarginalKernel (cn ℓ) (cp ℓ) (dm ℓ) (dq ℓ) ((σ ℓ : ℂ) + (t : ℂ) * I) *
        (z ℓ) ^ ((σ ℓ : ℂ) + (t : ℂ) * I)) :
    Integrable fun t : Fin r → ℝ ↦
      foxHIntegrand [] [] [] cn cp dm dq z (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I) := by
  simpa only [foxHIntegrand_def, foxHJointKernel_nil, one_mul] using integrable_fintype_prod hf

end ProductFactorization

/-! ### Vertical Stirling domination and integrability -/

section VerticalStirlingDomination

/-- Exponential convergence margin (in units of $\pi / 2$) of the multivariate Fox $H$ integrand
in coordinate `ℓ`: marginal numerator weights in `cn ℓ` and `dm ℓ` minus absolute marginal and
joint denominator weights in `cp ℓ`, `dq ℓ`, `ap`, and `bq`. -/
def foxHDecayMargin {r : ℕ} (ap bq : List (ℂ × (Fin r → ℝ)))
    (cn cp dm dq : Fin r → List (ℂ × ℝ)) (ℓ : Fin r) : ℝ :=
  ((cn ℓ).map Prod.snd).sum + ((dm ℓ).map Prod.snd).sum -
    (((cp ℓ).map fun p ↦ |p.2|).sum + ((dq ℓ).map fun p ↦ |p.2|).sum +
      (ap.map fun p ↦ |p.2 ℓ|).sum + (bq.map fun p ↦ |p.2 ℓ|).sum)

/-- Definitional unfolding of `PaperLib.Complex.foxHDecayMargin`. -/
theorem foxHDecayMargin_def {r : ℕ} (ap bq : List (ℂ × (Fin r → ℝ)))
    (cn cp dm dq : Fin r → List (ℂ × ℝ)) (ℓ : Fin r) :
    foxHDecayMargin ap bq cn cp dm dq ℓ =
      ((cn ℓ).map Prod.snd).sum + ((dm ℓ).map Prod.snd).sum -
        (((cp ℓ).map fun p ↦ |p.2|).sum + ((dq ℓ).map fun p ↦ |p.2|).sum +
          (ap.map fun p ↦ |p.2 ℓ|).sum + (bq.map fun p ↦ |p.2 ℓ|).sum) := by rfl

private lemma norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) : ‖Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs]; dsimp only [Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioi
    fun x hx ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]

private lemma list_prod_inv (l : List ℂ) : l.prod⁻¹ = (l.map Inv.inv).prod := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [List.prod_cons, mul_inv, ih, List.map_cons, List.prod_cons]

private lemma foxHJointKernel_eq_mul_inv {r : ℕ} (an ap bq : List (ℂ × (Fin r → ℝ)))
    (ζ : Fin r → ℂ) : foxHJointKernel an ap bq ζ =
      (an.map fun p ↦ Gamma (1 - p.1 + ∑ ℓ : Fin r, (p.2 ℓ : ℂ) * ζ ℓ)).prod *
        (ap.map fun p ↦ (Gamma (p.1 - ∑ ℓ : Fin r, (p.2 ℓ : ℂ) * ζ ℓ))⁻¹).prod *
        (bq.map fun p ↦ (Gamma (1 - p.1 + ∑ ℓ : Fin r, (p.2 ℓ : ℂ) * ζ ℓ))⁻¹).prod := by
  rw [foxHJointKernel_def, div_eq_mul_inv, mul_inv, list_prod_inv, list_prod_inv,
    List.map_map, List.map_map]; simp only [Function.comp_def]; ring

private lemma foxHMarginalKernel_eq_mul_inv (cn cp dm dq : List (ℂ × ℝ)) (s : ℂ) :
    foxHMarginalKernel cn cp dm dq s = (cn.map fun p ↦ Gamma (1 - p.1 + (p.2 : ℂ) * s)).prod *
      (dm.map fun p ↦ Gamma (p.1 - (p.2 : ℂ) * s)).prod *
      (cp.map fun p ↦ (Gamma (p.1 - (p.2 : ℂ) * s))⁻¹).prod *
      (dq.map fun p ↦ (Gamma (1 - p.1 + (p.2 : ℂ) * s))⁻¹).prod := by
  rw [foxHMarginalKernel_def, div_eq_mul_inv, mul_inv, list_prod_inv, list_prod_inv,
    List.map_map, List.map_map]; simp only [Function.comp_def]; ring

private lemma one_add_sum_le_prod {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) : 1 + ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 + u i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    have ha := hu a (Finset.mem_cons_self a s)
    have hs := Finset.sum_nonneg fun i hi ↦ hu i (Finset.mem_cons_of_mem hi)
    exact (show 1 + (u a + ∑ i ∈ s, u i) ≤ (1 + u a) * (1 + ∑ i ∈ s, u i) by nlinarith).trans
      (mul_le_mul_of_nonneg_left (ih fun i hi ↦ hu i (Finset.mem_cons_of_mem hi)) (by linarith))

private lemma pow_one_add_abs_le_exp {K : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ t : ℝ, (1 + |t|) ^ K ≤ C * Real.exp (δ * |t|) := by
  let α := δ / ((K : ℝ) + 1); have hα : 0 < α := div_pos hδ (by positivity)
  let M := max 1 (1 / α); have hM : 0 < M := lt_max_of_lt_left one_pos
  refine ⟨M ^ K, pow_pos hM K, fun t ↦ ?_⟩
  have h1 : 1 + |t| ≤ M * Real.exp (α * |t|) := (show 1 + |t| ≤ M * (1 + α * |t|) by
    have hmul : |t| ≤ M * (α * |t|) := (by field_simp [hα.ne'] : |t| = (1 / α) * (α * |t|)).trans_le
      (mul_le_mul_of_nonneg_right (le_max_right 1 (1 / α)) (by positivity))
    linarith [le_max_left (1 : ℝ) (1 / α)]).trans
    (mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp (α * |t|)) hM.le)
  exact ((pow_le_pow_left₀ (by positivity) h1 K).trans_eq
      (by rw [mul_pow, ← Real.exp_nat_mul])).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by
        dsimp only [α]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) K]) (abs_nonneg t)) (by positivity))

private lemma integrable_exp_neg_abs {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ Real.exp (-η * |t|)) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_exp_mul_Iic (a := η) hη 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic).union
    ((integrableOn_exp_mul_Ioi (a := -η) (neg_lt_zero.mpr hη) 0).congr_fun
      (fun t ht ↦ by simp only [abs_of_pos ht]) measurableSet_Ioi)

private lemma rpow_le_one_add_pow {b e : ℝ} (hb : 1 ≤ b) : b ^ e ≤ (1 + b) ^ ⌈|e|⌉₊ :=
  (Real.rpow_le_rpow_of_exponent_le hb (le_abs_self e)).trans <|
    (Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil |e|)).trans <|
      (Real.rpow_natCast b _).le.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)

private lemma sum_mul_mem_Icc {r : ℕ} (z₀ : ℝ) {w a₀ a₁ σ : Fin r → ℝ}
    (hσ : ∀ ℓ, σ ℓ ∈ Icc (a₀ ℓ) (a₁ ℓ)) : z₀ + ∑ ℓ : Fin r, w ℓ * σ ℓ ∈
      Icc (z₀ + ∑ ℓ : Fin r, min (w ℓ * a₀ ℓ) (w ℓ * a₁ ℓ))
        (z₀ + ∑ ℓ : Fin r, max (w ℓ * a₀ ℓ) (w ℓ * a₁ ℓ)) := by
  refine ⟨add_le_add_right (Finset.sum_le_sum fun ℓ _ ↦ ?_) _,
    add_le_add_right (Finset.sum_le_sum fun ℓ _ ↦ ?_) _⟩
  · rcases le_total 0 (w ℓ) with hw | hw <;>
      [exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hσ ℓ).1 hw);
       exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hσ ℓ).2 hw)]
  · rcases le_total 0 (w ℓ) with hw | hw <;>
      [exact (mul_le_mul_of_nonneg_left (hσ ℓ).2 hw).trans (le_max_right _ _);
       exact (mul_le_mul_of_nonpos_left (hσ ℓ).1 hw).trans (le_max_left _ _)]

private lemma abs_sub_le_max_of_mem_Icc {a u₀ u₁ c : ℝ} (ha : a ∈ Icc u₀ u₁) :
    |a - c| ≤ max |u₀ - c| |u₁ - c| :=
  abs_le.mpr ⟨by linarith [neg_abs_le (u₀ - c), ha.1, le_max_left |u₀ - c| |u₁ - c|],
    by linarith [le_abs_self (u₁ - c), ha.2, le_max_right |u₀ - c| |u₁ - c|]⟩

private lemma exists_inv_Gamma_sum_strip_bound {r : ℕ} (z : ℂ) (w a₀ a₁ : Fin r → ℝ) :
    ∃ C > 0, ∃ K : ℕ, ∀ σ : Fin r → ℝ, (∀ ℓ, σ ℓ ∈ Icc (a₀ ℓ) (a₁ ℓ)) → ∀ t : Fin r → ℝ,
      ‖(Gamma (z + ∑ ℓ : Fin r, (w ℓ : ℂ) * ((σ ℓ : ℂ) + (t ℓ : ℂ) * I)))⁻¹‖ ≤
        C * ∏ ℓ : Fin r, ((1 + |t ℓ|) ^ K * Real.exp (Real.pi * |w ℓ| * |t ℓ| / 2)) := by
  let u₀ := z.re + ∑ ℓ : Fin r, min (w ℓ * a₀ ℓ) (w ℓ * a₁ ℓ)
  let u₁ := z.re + ∑ ℓ : Fin r, max (w ℓ * a₀ ℓ) (w ℓ * a₁ ℓ)
  have hu_le : u₀ ≤ u₁ := add_le_add_right (Finset.sum_le_sum fun _ _ ↦ min_le_max) _
  obtain ⟨c₁, _, hc₁, _, hstrip⟩ := exists_vertical_strip_Gamma_bounds u₀ u₁
  let K := ⌈max |u₀ - 1 / 2| |u₁ - 1 / 2|⌉₊; let Q : Set (ℝ × ℝ) := Icc u₀ u₁ ×ˢ Icc (-1) 1
  obtain ⟨p_max, _, hp_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (⟨(u₀, 0), left_mem_Icc.mpr hu_le, by norm_num⟩ : Q.Nonempty)
    (Complex.differentiable_one_div_Gamma.continuous.comp ((Complex.continuous_ofReal.comp
      continuous_fst).add ((Complex.continuous_ofReal.comp continuous_snd).mul
        (continuous_const : Continuous fun _ : ℝ × ℝ ↦ I)))).norm.continuousOn
  let M₀ := max 1 (‖(Gamma ((p_max.1 : ℂ) + (p_max.2 : ℂ) * I))⁻¹‖ + c₁⁻¹)
  let W := (1 + |z.im|) * ∏ ℓ : Fin r, max 1 |w ℓ|
  refine ⟨M₀ * W ^ K * Real.exp (Real.pi * |z.im| / 2), by positivity, K, fun σ hσ t ↦ ?_⟩
  let a := z.re + ∑ ℓ : Fin r, w ℓ * σ ℓ; let b := z.im + ∑ ℓ : Fin r, w ℓ * t ℓ
  rw [show z + ∑ ℓ : Fin r, (w ℓ : ℂ) * ((σ ℓ : ℂ) + (t ℓ : ℂ) * I) = (a : ℂ) + (b : ℂ) * I by
    apply Complex.ext <;> simp [a, b] ]
  have ha_mem : a ∈ Icc u₀ u₁ := sum_mul_mem_Icc z.re hσ
  have hb_abs : |b| ≤ |z.im| + ∑ ℓ : Fin r, |w ℓ| * |t ℓ| := (abs_add_le _ _).trans
    (add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun ℓ _ ↦ abs_mul _ _)) _)
  have h1b : 1 + |b| ≤ W * ∏ ℓ : Fin r, (1 + |t ℓ|) :=
    calc 1 + |b| ≤ (1 + |z.im|) * (1 + ∑ ℓ : Fin r, |w ℓ| * |t ℓ|) := by
          have : 0 ≤ ∑ ℓ : Fin r, |w ℓ| * |t ℓ| := Finset.sum_nonneg fun _ _ ↦ by positivity
          nlinarith [abs_nonneg z.im]
      _ ≤ (1 + |z.im|) * ∏ ℓ : Fin r, (1 + |w ℓ| * |t ℓ|) := mul_le_mul_of_nonneg_left
          (one_add_sum_le_prod Finset.univ _ fun _ _ ↦ by positivity) (by positivity)
      _ ≤ (1 + |z.im|) * ∏ ℓ : Fin r, (max 1 |w ℓ| * (1 + |t ℓ|)) := mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun ℓ _ ↦ by
            nlinarith [le_max_left (1 : ℝ) |w ℓ|, le_max_right (1 : ℝ) |w ℓ|, abs_nonneg (t ℓ)])
          (by positivity)
      _ = W * ∏ ℓ : Fin r, (1 + |t ℓ|) := by rw [Finset.prod_mul_distrib, ← mul_assoc]
  have hexp_b : Real.exp (Real.pi * |b| / 2) ≤
      Real.exp (Real.pi * |z.im| / 2) * ∏ ℓ : Fin r, Real.exp (Real.pi * |w ℓ| * |t ℓ| / 2) := by
    rw [← Real.exp_sum, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    calc Real.pi * |b| / 2 ≤ Real.pi / 2 * (|z.im| + ∑ ℓ : Fin r, |w ℓ| * |t ℓ|) := by
          rw [show Real.pi * |b| / 2 = Real.pi / 2 * |b| by ring]
          exact mul_le_mul_of_nonneg_left hb_abs (by positivity)
      _ = Real.pi * |z.im| / 2 + ∑ ℓ : Fin r, Real.pi * |w ℓ| * |t ℓ| / 2 := by
          rw [mul_add, Finset.mul_sum]; congr 1
          · ring
          · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rcases le_or_gt 1 |b| with hb1 | hb1
  · have hb0 : 0 < |b| := lt_of_lt_of_le one_pos hb1
    have hinv : ‖(Gamma ((a : ℂ) + (b : ℂ) * I))⁻¹‖ ≤
        c₁⁻¹ * |b| ^ (1 / 2 - a) * Real.exp (Real.pi * |b| / 2) := by
      rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr (Gamma_add_mul_I_ne_zero (abs_pos.mp hb0)))
        (by positivity)]
      exact (show (c₁⁻¹ * |b| ^ (1 / 2 - a) * Real.exp (Real.pi * |b| / 2))⁻¹ = c₁ * |b| ^
        (a - 1 / 2) * Real.exp (-Real.pi * |b| / 2) by rw [mul_inv, mul_inv, inv_inv,
          ← Real.rpow_neg hb0.le, ← Real.exp_neg, neg_sub, show -(Real.pi * |b| / 2) =
            -Real.pi * |b| / 2 by ring]).trans_le (hstrip a ha_mem b hb1).1
    have hrpow : |b| ^ (1 / 2 - a) ≤ (1 + |b|) ^ K := (rpow_le_one_add_pow hb1).trans
      (pow_le_pow_right₀ (by linarith) (Nat.ceil_mono (by
        rw [← abs_neg, neg_sub]; exact abs_sub_le_max_of_mem_Icc ha_mem)))
    exact (hinv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by positivity))
      (by positivity))).trans <| (mul_le_mul (mul_le_mul ((le_add_of_nonneg_left
        (norm_nonneg _)).trans (le_max_right (1 : ℝ) _)) (pow_le_pow_left₀ (by positivity) h1b K)
        (by positivity) (by positivity)) hexp_b (by positivity) (by positivity)).trans_eq <| by
        rw [mul_pow, ← Finset.prod_pow, Finset.prod_mul_distrib]; ring
  · have hle_max : ‖(Gamma ((a : ℂ) + (b : ℂ) * I))⁻¹‖ ≤ M₀ :=
      ((hp_max (show (a, b) ∈ Q from ⟨ha_mem, abs_le.mp hb1.le⟩)).trans
        (le_add_of_nonneg_right (inv_nonneg.mpr hc₁.le))).trans (le_max_right (1 : ℝ) _)
    have hW1 : 1 ≤ W ^ K * Real.exp (Real.pi * |z.im| / 2) := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg z.im])
        (Finset.one_le_prod₀ fun _ _ ↦ le_max_left _ _))) (Real.one_le_exp (by positivity))
    have hprod1 : 1 ≤ ∏ ℓ : Fin r, ((1 + |t ℓ|) ^ K * Real.exp (Real.pi * |w ℓ| * |t ℓ| / 2)) :=
      Finset.one_le_prod₀ fun ℓ _ ↦ one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by linarith [abs_nonneg (t ℓ)])) (Real.one_le_exp (by positivity))
    exact (hle_max.trans (le_mul_of_one_le_right (by positivity) hW1)).trans
      ((le_mul_of_one_le_right (by positivity) hprod1).trans_eq (by ring))

private lemma exists_Gamma_strip_bound (z : ℂ) {w a₀ a₁ : ℝ} (ha : a₀ ≤ a₁)
    (hpos : ∀ σ ∈ Icc a₀ a₁, 0 < z.re + w * σ) :
    ∃ C > 0, ∃ K : ℕ, ∀ σ ∈ Icc a₀ a₁, ∀ t : ℝ,
      ‖Gamma (z + (w : ℂ) * ((σ : ℂ) + (t : ℂ) * I))‖ ≤
        C * (1 + |t|) ^ K * Real.exp (-Real.pi * |w| * |t| / 2) := by
  let u₀ := z.re + min (w * a₀) (w * a₁); let u₁ := z.re + max (w * a₀) (w * a₁)
  have hu₀_pos : 0 < u₀ := by
    rcases min_choice (w * a₀) (w * a₁) with hm | hm <;> dsimp only [u₀] <;> rw [hm] <;>
      [exact hpos a₀ (left_mem_Icc.mpr ha); exact hpos a₁ (right_mem_Icc.mpr ha)]
  obtain ⟨_, c₂, _, hc₂, hstrip⟩ := exists_vertical_strip_Gamma_bounds u₀ u₁
  let K := ⌈max |u₀ - 1 / 2| |u₁ - 1 / 2|⌉₊
  obtain ⟨x_max, hx_max_mem, hx_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨u₀, left_mem_Icc.mpr (add_le_add_right min_le_max _)⟩ fun x hx ↦
      (Real.differentiableAt_Gamma fun m hm ↦ by
        linarith [hu₀_pos, hx.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
  let M₀ := max 1 (Real.Gamma x_max * Real.exp (Real.pi * (1 + |z.im|) / 2) +
    c₂ * (1 + |z.im| + |w|) ^ K * Real.exp (Real.pi * |z.im| / 2))
  refine ⟨M₀, lt_max_of_lt_left one_pos, K, fun σ hσ t ↦ ?_⟩
  let a := z.re + w * σ; let b := z.im + w * t
  rw [show z + (w : ℂ) * ((σ : ℂ) + (t : ℂ) * I) = (a : ℂ) + (b : ℂ) * I by
    apply Complex.ext <;> simp [a, b] ]
  have ha_mem : a ∈ Icc u₀ u₁ := by
    simpa [u₀, u₁, a] using sum_mul_mem_Icc (r := 1) z.re
      (w := fun _ ↦ w) (a₀ := fun _ ↦ a₀) (a₁ := fun _ ↦ a₁) (σ := fun _ ↦ σ) fun _ ↦ hσ
  have hb_lo : |w| * |t| - |z.im| ≤ |b| := by
    have h1 := abs_sub_abs_le_abs_sub (w * t) (-z.im)
    rwa [abs_mul, abs_neg, sub_neg_eq_add, add_comm (w * t)] at h1
  rcases le_or_gt 1 |b| with hb1 | hb1
  · have h1b : 1 + |b| ≤ (1 + |z.im| + |w|) * (1 + |t|) := by
      have hb_up : |b| ≤ |z.im| + |w| * |t| := (abs_add_le _ _).trans (by rw [abs_mul])
      nlinarith [abs_nonneg z.im, abs_nonneg w, abs_nonneg t]
    have hcM : c₂ * (1 + |z.im| + |w|) ^ K * Real.exp (Real.pi * |z.im| / 2) ≤ M₀ :=
      (le_add_of_nonneg_left (mul_nonneg (Real.Gamma_pos_of_pos
        (hu₀_pos.trans_le hx_max_mem.1)).le (Real.exp_pos _).le)).trans (le_max_right _ _)
    have hexp : Real.exp (-Real.pi * |b| / 2) ≤
        Real.exp (Real.pi * |z.im| / 2) * Real.exp (-Real.pi * |w| * |t| / 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hb_lo])
    exact ((hstrip a ha_mem b hb1).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((rpow_le_one_add_pow hb1).trans (pow_le_pow_right₀ (by linarith)
        (Nat.ceil_mono (abs_sub_le_max_of_mem_Icc ha_mem)))) hc₂.le) (Real.exp_pos _).le)).trans <|
      ((mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1b K) hc₂.le)
        hexp (Real.exp_pos _).le (by positivity)).trans_eq (by rw [mul_pow]; ring)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcM (by positivity))
          (Real.exp_pos _).le)
  · have hexp_ge :
        1 ≤ Real.exp (Real.pi * (1 + |z.im|) / 2) * Real.exp (-Real.pi * |w| * |t| / 2) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [Real.pi_pos, hb_lo])
    have hg_pos : 0 < Real.Gamma x_max := Real.Gamma_pos_of_pos (hu₀_pos.trans_le hx_max_mem.1)
    have hcM : Real.Gamma x_max * Real.exp (Real.pi * (1 + |z.im|) / 2) ≤ M₀ :=
      (le_add_of_nonneg_right (by positivity)).trans (le_max_right (1 : ℝ) _)
    have hpow1 : Real.Gamma x_max ≤ Real.Gamma x_max * (1 + |t|) ^ K :=
      le_mul_of_one_le_right hg_pos.le (one_le_pow₀ (by linarith [abs_nonneg t]))
    exact (((norm_Gamma_le_Gamma_re (by simpa [a, b] using hu₀_pos.trans_le ha_mem.1)).trans
      (by simpa using hx_max ha_mem)).trans ((hpow1.trans (le_mul_of_one_le_right
        (mul_nonneg hg_pos.le (by positivity)) hexp_ge)).trans_eq (by ring))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcM (by positivity))
        (Real.exp_pos _).le)

private lemma exists_norm_prod_an_strip_bound {r : ℕ} (an : List (ℂ × (Fin r → ℝ)))
    {a₀ a₁ : Fin r → ℝ} (ha : ∀ ℓ, a₀ ℓ ≤ a₁ ℓ)
    (han : ∀ σ : Fin r → ℝ, (∀ ℓ, σ ℓ ∈ Icc (a₀ ℓ) (a₁ ℓ)) →
      ∀ p ∈ an, p.1.re - 1 < ∑ ℓ : Fin r, p.2 ℓ * σ ℓ) :
    ∃ C > 0, ∀ σ : Fin r → ℝ, (∀ ℓ, σ ℓ ∈ Icc (a₀ ℓ) (a₁ ℓ)) → ∀ t : Fin r → ℝ,
      ‖(an.map fun p ↦ Gamma (1 - p.1 + ∑ ℓ : Fin r, (p.2 ℓ : ℂ) *
        ((σ ℓ : ℂ) + (t ℓ : ℂ) * I))).prod‖ ≤ C := by
  induction an with
  | nil => exact ⟨1, one_pos, fun _ _ _ ↦ by simp⟩
  | cons p ps ih =>
    obtain ⟨C₂, hC₂, h₂⟩ := ih fun σ hσ q hq ↦ han σ hσ q (List.mem_cons_of_mem p hq)
    let σ_min := fun ℓ ↦ if 0 ≤ p.2 ℓ then a₀ ℓ else a₁ ℓ
    have hσ_min : ∀ ℓ, σ_min ℓ ∈ Icc (a₀ ℓ) (a₁ ℓ) := fun ℓ ↦ by
      dsimp only [σ_min]; split_ifs <;> [exact left_mem_Icc.mpr (ha ℓ);
        exact right_mem_Icc.mpr (ha ℓ)]
    let u₀ := 1 - p.1.re + ∑ ℓ : Fin r, min (p.2 ℓ * a₀ ℓ) (p.2 ℓ * a₁ ℓ)
    let u₁ := 1 - p.1.re + ∑ ℓ : Fin r, max (p.2 ℓ * a₀ ℓ) (p.2 ℓ * a₁ ℓ)
    have hu₀_pos : 0 < u₀ := by
      rw [show u₀ = 1 - p.1.re + ∑ ℓ : Fin r, p.2 ℓ * σ_min ℓ from
        congrArg (1 - p.1.re + ·) (Finset.sum_congr rfl fun ℓ _ ↦ by
          dsimp only [σ_min]; by_cases hw : 0 ≤ p.2 ℓ
          · rw [ite_eq_left hw, min_eq_left (mul_le_mul_of_nonneg_left (ha ℓ) hw)]
          · rw [ite_eq_right hw, min_eq_right (mul_le_mul_of_nonpos_left (ha ℓ)
              (not_le.mp hw).le)])]
      linarith [han σ_min hσ_min p List.mem_cons_self]
    obtain ⟨x_max, _, hx_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨u₀, left_mem_Icc.mpr (add_le_add_right (Finset.sum_le_sum fun _ _ ↦ min_le_max) _)⟩
      fun x hx ↦ (Real.differentiableAt_Gamma fun m hm ↦ by
        linarith [hu₀_pos, hx.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
    refine ⟨max 1 (Real.Gamma x_max) * C₂, mul_pos (lt_max_of_lt_left one_pos) hC₂, fun σ hσ t ↦ ?_⟩
    simp only [List.map_cons, List.prod_cons, norm_mul]
    set z : ℂ := 1 - p.1 + ∑ ℓ : Fin r, (p.2 ℓ : ℂ) * ((σ ℓ : ℂ) + (t ℓ : ℂ) * I)
    have hz_mem : z.re ∈ Icc u₀ u₁ := by
      rw [show z.re = 1 - p.1.re + ∑ ℓ : Fin r, p.2 ℓ * σ ℓ by simp [z] ]
      exact sum_mul_mem_Icc (1 - p.1.re) hσ
    exact mul_le_mul (((norm_Gamma_le_Gamma_re (hu₀_pos.trans_le hz_mem.1)).trans
      (hx_max hz_mem)).trans (le_max_right _ _)) (h₂ σ hσ t) (norm_nonneg _)
      (lt_max_of_lt_left one_pos).le

private lemma exists_norm_prod_inv_Gamma_sum_strip_bound {r : ℕ} {α : Type*}
    (l : List α) (z : α → ℂ) (w : α → Fin r → ℝ) (a₀ a₁ : Fin r → ℝ) :
    ∃ C > 0, ∃ K : ℕ, ∀ σ : Fin r → ℝ, (∀ ℓ, σ ℓ ∈ Icc (a₀ ℓ) (a₁ ℓ)) → ∀ t : Fin r → ℝ,
      ‖(l.map fun p ↦ (Gamma (z p + ∑ ℓ : Fin r, (w p ℓ : ℂ) *
        ((σ ℓ : ℂ) + (t ℓ : ℂ) * I)))⁻¹).prod‖ ≤
        C * ∏ ℓ : Fin r, ((1 + |t ℓ|) ^ K *
          Real.exp (Real.pi * (l.map fun q ↦ |w q ℓ|).sum * |t ℓ| / 2)) := by
  induction l with
  | nil => exact ⟨1, one_pos, 0, fun _ _ _ ↦ by simp⟩
  | cons p ps ih =>
    obtain ⟨C₁, hC₁, K₁, h₁⟩ := exists_inv_Gamma_sum_strip_bound (z p) (w p) a₀ a₁
    obtain ⟨C₂, hC₂, K₂, h₂⟩ := ih
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, K₁ + K₂, fun σ hσ t ↦ ?_⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons, norm_mul]
    refine (mul_le_mul (h₁ σ hσ t) (h₂ σ hσ t) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]; congr 1
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    rw [pow_add, show Real.pi * (|w p ℓ| + (ps.map fun q ↦ |w q ℓ|).sum) * |t ℓ| / 2 =
      Real.pi * |w p ℓ| * |t ℓ| / 2 + Real.pi * (ps.map fun q ↦ |w q ℓ|).sum * |t ℓ| / 2 by ring,
      Real.exp_add]; ring

private lemma exists_norm_prod_Gamma_line_strip_bound {α : Type*} (l : List α)
    (z : α → ℂ) (w : α → ℝ) {a₀ a₁ : ℝ} (ha : a₀ ≤ a₁)
    (hpos : ∀ σ ∈ Icc a₀ a₁, ∀ p ∈ l, 0 < (z p).re + w p * σ) :
    ∃ C > 0, ∃ K : ℕ, ∀ σ ∈ Icc a₀ a₁, ∀ t : ℝ,
      ‖(l.map fun p ↦ Gamma (z p + (w p : ℂ) * ((σ : ℂ) + (t : ℂ) * I))).prod‖ ≤
        C * (1 + |t|) ^ K * Real.exp (-Real.pi * (l.map fun p ↦ |w p|).sum * |t| / 2) := by
  induction l with
  | nil => exact ⟨1, one_pos, 0, fun _ _ _ ↦ by simp⟩
  | cons p ps ih =>
    obtain ⟨C₁, hC₁, K₁, h₁⟩ := exists_Gamma_strip_bound (z p) (w := w p) ha fun σ hσ ↦
      hpos σ hσ p List.mem_cons_self
    obtain ⟨C₂, hC₂, K₂, h₂⟩ := ih fun σ hσ q hq ↦ hpos σ hσ q (List.mem_cons_of_mem p hq)
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, K₁ + K₂, fun σ hσ t ↦ ?_⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons, norm_mul]
    refine (mul_le_mul (h₁ σ hσ t) (h₂ σ hσ t) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add, show -Real.pi * (|w p| + (ps.map fun q ↦ |w q|).sum) * |t| / 2 =
      (-Real.pi * |w p| * |t| / 2) + (-Real.pi * (ps.map fun q ↦ |w q|).sum * |t| / 2) by ring,
      Real.exp_add]; ring

private lemma exists_norm_foxHMarginalKernel_strip_bound (cn cp dm dq : List (ℂ × ℝ))
    {a₀ a₁ : ℝ} (ha : a₀ ≤ a₁)
    (hcn : ∀ σ ∈ Icc a₀ a₁, ∀ p ∈ cn, 0 < p.2 ∧ (p.1.re - 1) / p.2 < σ)
    (hdm : ∀ σ ∈ Icc a₀ a₁, ∀ q ∈ dm, 0 < q.2 ∧ σ < q.1.re / q.2) :
    ∃ C > 0, ∃ K : ℕ, ∀ σ ∈ Icc a₀ a₁, ∀ t : ℝ,
      ‖foxHMarginalKernel cn cp dm dq ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        C * (1 + |t|) ^ K * Real.exp (-(Real.pi / 2) *
          ((cn.map Prod.snd).sum + (dm.map Prod.snd).sum -
            ((cp.map fun p ↦ |p.2|).sum + (dq.map fun p ↦ |p.2|).sum)) * |t|) := by
  obtain ⟨C₁, _, K₁, h₁⟩ := exists_norm_prod_Gamma_line_strip_bound cn (fun p ↦ 1 - p.1)
    Prod.snd ha fun σ hσ p hp ↦ by
      have h1 : p.1.re - 1 < σ * p.2 := (div_lt_iff₀ (hcn σ hσ p hp).1).mp (hcn σ hσ p hp).2
      simp only [sub_re, one_re]; linarith
  obtain ⟨C₂, _, K₂, h₂⟩ := exists_norm_prod_Gamma_line_strip_bound dm Prod.fst (fun q ↦ -q.2)
    ha fun σ hσ q hq ↦ by
      have h1 : σ * q.2 < q.1.re := (lt_div_iff₀ (hdm σ hσ q hq).1).mp (hdm σ hσ q hq).2; linarith
  obtain ⟨C₃, _, K₃, h₃⟩ := exists_norm_prod_inv_Gamma_sum_strip_bound (r := 1) cp Prod.fst
    (fun p _ ↦ -p.2) (fun _ ↦ a₀) (fun _ ↦ a₁)
  obtain ⟨C₄, _, K₄, h₄⟩ := exists_norm_prod_inv_Gamma_sum_strip_bound (r := 1) dq
    (fun q ↦ 1 - q.1) (fun q _ ↦ q.2) (fun _ ↦ a₀) (fun _ ↦ a₁)
  refine ⟨C₁ * C₂ * C₃ * C₄, by positivity, K₁ + K₂ + K₃ + K₄, fun σ hσ t ↦ ?_⟩
  rw [foxHMarginalKernel_eq_mul_inv, norm_mul, norm_mul, norm_mul]
  have hb₁ := h₁ σ hσ t; rw [congrArg List.sum (List.map_congr_left fun p hp ↦
    abs_of_pos (hcn a₀ (left_mem_Icc.mpr ha) p hp).1)] at hb₁
  have hb₂ := h₂ σ hσ t; rw [congrArg List.sum (List.map_congr_left fun q hq ↦ by
    rw [abs_neg, abs_of_pos (hdm a₀ (left_mem_Icc.mpr ha) q hq).1])] at hb₂
  simp only [ofReal_neg, neg_mul, ← sub_eq_add_neg] at hb₂
  have hb₃ := h₃ (fun _ ↦ σ) (fun _ ↦ hσ) (fun _ ↦ t); have hb₄ := h₄ (fun _ ↦ σ) (fun _ ↦ hσ)
    (fun _ ↦ t)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_const,
    Finset.card_singleton, one_smul, ofReal_neg, neg_mul, ← sub_eq_add_neg, Finset.prod_const,
    pow_one, abs_neg] at hb₃ hb₄
  refine (mul_le_mul (mul_le_mul (mul_le_mul hb₁ hb₂ (norm_nonneg _) (by positivity))
    hb₃ (norm_nonneg _) (by positivity)) hb₄ (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add, pow_add, pow_add, show -(Real.pi / 2) * ((cn.map Prod.snd).sum +
      (dm.map Prod.snd).sum - ((cp.map fun p ↦ |p.2|).sum + (dq.map fun p ↦ |p.2|).sum)) * |t| =
    (-Real.pi * (cn.map Prod.snd).sum * |t| / 2 + -(Real.pi * (dm.map Prod.snd).sum * |t|) / 2) +
    (Real.pi * ((cp.map fun q ↦ |q.2|).sum * |t|) / 2 +
      Real.pi * ((dq.map fun p ↦ |p.2|).sum * |t|) / 2) by ring,
    Real.exp_add, Real.exp_add, Real.exp_add]; ring_nf

/-- Uniform vertical strip bound for the joint and marginal Gamma product kernel across any
compact box `∏ ℓ, [a₀ ℓ, a₁ ℓ]` on which `FoxHSeparates an cn dm` holds. For any exponent
vector `η` strictly below `(π / 2) * foxHDecayMargin ...`, the kernel is bounded uniformly by
`C * ∏ ℓ, exp (-η ℓ * |t ℓ|)`. -/
theorem exists_norm_foxHKernel_strip_bound {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    {a₀ a₁ η : Fin r → ℝ} (ha : ∀ ℓ, a₀ ℓ ≤ a₁ ℓ)
    (hsep : ∀ σ : Fin r → ℝ, (∀ ℓ, σ ℓ ∈ Icc (a₀ ℓ) (a₁ ℓ)) → FoxHSeparates an cn dm σ)
    (hη : ∀ ℓ, η ℓ < Real.pi / 2 * foxHDecayMargin ap bq cn cp dm dq ℓ) :
    ∃ C > 0, ∀ σ : Fin r → ℝ, (∀ ℓ, σ ℓ ∈ Icc (a₀ ℓ) (a₁ ℓ)) → ∀ t : Fin r → ℝ,
      ‖foxHJointKernel an ap bq (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I) *
        ∏ ℓ : Fin r, foxHMarginalKernel (cn ℓ) (cp ℓ) (dm ℓ) (dq ℓ)
          ((σ ℓ : ℂ) + (t ℓ : ℂ) * I)‖ ≤
        C * ∏ ℓ : Fin r, Real.exp (-η ℓ * |t ℓ|) := by
  obtain ⟨C_an, hC_an, h_an⟩ := exists_norm_prod_an_strip_bound an ha fun σ hσ ↦ (hsep σ hσ).1
  obtain ⟨C_ap, hC_ap, K_ap, h_ap⟩ := exists_norm_prod_inv_Gamma_sum_strip_bound ap Prod.fst
    (fun p ↦ -p.2) a₀ a₁
  obtain ⟨C_bq, hC_bq, K_bq, h_bq⟩ := exists_norm_prod_inv_Gamma_sum_strip_bound bq
    (fun p ↦ 1 - p.1) Prod.snd a₀ a₁
  have hbox : ∀ ℓ τ, τ ∈ Icc (a₀ ℓ) (a₁ ℓ) → ∀ j, Function.update a₀ ℓ τ j ∈ Icc (a₀ j) (a₁ j) :=
    fun ℓ τ hτ j ↦ by rcases eq_or_ne j ℓ with rfl | hne <;>
      [simpa using hτ; simpa [Function.update_of_ne hne] using left_mem_Icc.mpr (ha j)]
  have hM := fun ℓ ↦ exists_norm_foxHMarginalKernel_strip_bound (cn ℓ) (cp ℓ) (dm ℓ) (dq ℓ) (ha ℓ)
    (fun τ hτ ↦ by simpa [Function.update_self] using (hsep _ (hbox ℓ τ hτ)).2.1 ℓ)
    (fun τ hτ ↦ by simpa [Function.update_self] using (hsep _ (hbox ℓ τ hτ)).2.2 ℓ)
  let C_m := fun ℓ ↦ Classical.choose (hM ℓ)
  let K_m := fun ℓ ↦ Classical.choose (Classical.choose_spec (hM ℓ)).2
  have hP := fun ℓ ↦ pow_one_add_abs_le_exp (K := K_ap + K_bq + K_m ℓ) (sub_pos.mpr (hη ℓ))
  let C_p := fun ℓ ↦ Classical.choose (hP ℓ)
  refine ⟨C_an * C_ap * C_bq * ∏ ℓ : Fin r, (C_m ℓ * C_p ℓ), mul_pos (mul_pos (mul_pos hC_an hC_ap)
    hC_bq) (Finset.prod_pos fun ℓ _ ↦ mul_pos (Classical.choose_spec (hM ℓ)).1
      (Classical.choose_spec (hP ℓ)).1), fun σ hσ t ↦ ?_⟩
  rw [norm_mul, foxHJointKernel_eq_mul_inv, norm_mul, norm_mul, norm_prod]
  have hb_ap := h_ap σ hσ t; simp only [Pi.neg_apply, ofReal_neg, neg_mul, Finset.sum_neg_distrib,
    ← sub_eq_add_neg, abs_neg] at hb_ap
  have h1234 := mul_le_mul (mul_le_mul (mul_le_mul (h_an σ hσ t) hb_ap (norm_nonneg _) hC_an.le)
    (h_bq σ hσ t) (norm_nonneg _) (by positivity)) (Finset.prod_le_prod₀ (s := Finset.univ)
      (fun _ _ ↦ norm_nonneg _) fun ℓ _ ↦ (Classical.choose_spec (Classical.choose_spec
        (hM ℓ)).2) (σ ℓ) (hσ ℓ) (t ℓ)) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
  refine (h1234.trans_eq ?_).trans ((mul_le_mul_of_nonneg_left (a := C_an * C_ap * C_bq)
      (Finset.prod_le_prod₀ (f := fun ℓ ↦ C_m ℓ * (1 + |t ℓ|) ^ (K_ap + K_bq + K_m ℓ) *
        Real.exp (-(Real.pi / 2 * foxHDecayMargin ap bq cn cp dm dq ℓ) * |t ℓ|))
        (fun ℓ _ ↦ mul_nonneg (mul_nonneg (Classical.choose_spec (hM ℓ)).1.le (by positivity))
          (Real.exp_pos _).le) fun ℓ _ ↦ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((Classical.choose_spec (hP ℓ)).2 (t ℓ)) (Classical.choose_spec (hM ℓ)).1.le)
          (Real.exp_pos _).le).trans_eq (by
            calc _ = C_m ℓ * C_p ℓ * (Real.exp ((Real.pi / 2 * foxHDecayMargin ap bq cn cp dm dq ℓ -
                η ℓ) * |t ℓ|) * Real.exp (-(Real.pi / 2 * foxHDecayMargin ap bq cn cp dm dq ℓ) *
                |t ℓ|)) := by ring
              _ = C_m ℓ * C_p ℓ * Real.exp (-η ℓ * |t ℓ|) := by
                  rw [← Real.exp_add]; congr 2; ring)) (by positivity)).trans_eq
    (by rw [Finset.prod_mul_distrib]; ring))
  rw [show ∀ a b c P Q R : ℝ, (a * (b * P) * (c * Q)) * R = (a * b * c) * ((P * Q) * R) by
    intros; ring, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [pow_add, pow_add, show -(Real.pi / 2 * foxHDecayMargin ap bq cn cp dm dq ℓ) * |t ℓ| =
    (Real.pi * (ap.map fun q ↦ |q.2 ℓ|).sum * |t ℓ| / 2 + Real.pi *
      (bq.map fun q ↦ |q.2 ℓ|).sum * |t ℓ| / 2) + (-(Real.pi / 2) * (((cn ℓ).map Prod.snd).sum +
      ((dm ℓ).map Prod.snd).sum - (((cp ℓ).map fun p ↦ |p.2|).sum +
        ((dq ℓ).map fun p ↦ |p.2|).sum)) * |t ℓ|) by dsimp only [foxHDecayMargin]; ring,
    Real.exp_add, Real.exp_add]; ring

private lemma continuous_list_prod {α X : Type*} [TopologicalSpace X] (l : List α)
    (f : α → X → ℂ) (hf : ∀ a ∈ l, Continuous (f a)) :
    Continuous fun x ↦ (l.map fun a ↦ f a x).prod := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil]; exact continuous_const
  | cons hd _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hf hd List.mem_cons_self).mul (ih fun a ha ↦ hf a (List.mem_cons_of_mem hd ha))

private lemma continuous_Gamma_of_re_pos {X : Type*} [TopologicalSpace X] (g : X → ℂ)
    (hg : Continuous g) (hre : ∀ x, 0 < (g x).re) : Continuous fun x ↦ Gamma (g x) :=
  continuous_iff_continuousAt.mpr fun x ↦ (Complex.differentiableAt_Gamma (g x) fun m hm ↦ by
    have : (g x).re ≤ 0 := by rw [hm]; simp
    linarith [hre x]).continuousAt.comp hg.continuousAt

/-- Continuity of the vertical-line multivariate Fox $H$ integrand whenever `σ` separates poles
and every argument component `z ℓ` is nonzero. -/
theorem continuous_foxHIntegrand_line {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    {σ : Fin r → ℝ} {z : Fin r → ℂ} (hsep : FoxHSeparates an cn dm σ) (hz : ∀ ℓ, z ℓ ≠ 0) :
    Continuous fun t : Fin r → ℝ ↦
      foxHIntegrand an ap bq cn cp dm dq z (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I) := by
  have hζ : ∀ ℓ : Fin r, Continuous fun t : Fin r → ℝ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I :=
    fun ℓ ↦ continuous_const.add ((Complex.continuous_ofReal.comp (continuous_apply ℓ)).mul
      continuous_const)
  have hJ : Continuous fun t : Fin r → ℝ ↦
      foxHJointKernel an ap bq (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I) := by
    simp_rw [foxHJointKernel_eq_mul_inv]
    refine ((continuous_list_prod an _ fun p hp ↦ continuous_Gamma_of_re_pos (fun t : Fin r → ℝ ↦
      1 - p.1 + ∑ ℓ : Fin r, (p.2 ℓ : ℂ) * ((σ ℓ : ℂ) + (t ℓ : ℂ) * I)) (continuous_const.add
        (continuous_finsetSum _ fun ℓ _ ↦ continuous_const.mul (hζ ℓ))) fun t ↦ by
          have hre : (∑ ℓ : Fin r, (p.2 ℓ : ℂ) * ((σ ℓ : ℂ) + (t ℓ : ℂ) * I)).re =
              ∑ ℓ : Fin r, p.2 ℓ * σ ℓ := by
            rw [Complex.re_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by simp
          simp only [add_re, sub_re, one_re, hre]; linarith [hsep.1 p hp]).mul
      (continuous_list_prod ap _ fun p _ ↦ Complex.differentiable_one_div_Gamma.continuous.comp
        (continuous_const.sub (continuous_finsetSum _ fun ℓ _ ↦ continuous_const.mul (hζ ℓ))))).mul
      (continuous_list_prod bq _ fun p _ ↦ Complex.differentiable_one_div_Gamma.continuous.comp
        (continuous_const.add (continuous_finsetSum _ fun ℓ _ ↦ continuous_const.mul (hζ ℓ))))
  have hM : ∀ ℓ : Fin r, Continuous fun t : Fin r → ℝ ↦
      foxHMarginalKernel (cn ℓ) (cp ℓ) (dm ℓ) (dq ℓ) ((σ ℓ : ℂ) + (t ℓ : ℂ) * I) *
        (z ℓ) ^ ((σ ℓ : ℂ) + (t ℓ : ℂ) * I) := fun ℓ ↦ Continuous.mul (by
    simp_rw [foxHMarginalKernel_eq_mul_inv]
    refine (((continuous_list_prod (cn ℓ) _ fun p hp ↦ continuous_Gamma_of_re_pos _
        (continuous_const.add (continuous_const.mul (hζ ℓ))) fun t ↦ by
          have h1 := (div_lt_iff₀ (hsep.2.1 ℓ p hp).1).mp (hsep.2.1 ℓ p hp).2 |>.trans_eq
            (mul_comm _ _); simp; linarith).mul
      (continuous_list_prod (dm ℓ) _ fun q hq ↦ continuous_Gamma_of_re_pos _
        (continuous_const.sub (continuous_const.mul (hζ ℓ))) fun t ↦ by
          have h1 := (lt_div_iff₀ (hsep.2.2 ℓ q hq).1).mp (hsep.2.2 ℓ q hq).2 |>.trans_eq'
            (mul_comm _ _); simp; linarith)).mul
      (continuous_list_prod (cp ℓ) _ fun p _ ↦ Complex.differentiable_one_div_Gamma.continuous.comp
        (continuous_const.sub (continuous_const.mul (hζ ℓ))))).mul
      (continuous_list_prod (dq ℓ) _ fun q _ ↦ Complex.differentiable_one_div_Gamma.continuous.comp
        (continuous_const.add (continuous_const.mul (hζ ℓ))))) (by
    rw [show (fun t : Fin r → ℝ ↦ (z ℓ) ^ ((σ ℓ : ℂ) + (t ℓ : ℂ) * I)) = fun t : Fin r → ℝ ↦
      exp (log (z ℓ) * ((σ ℓ : ℂ) + (t ℓ : ℂ) * I)) from funext fun t ↦
        cpow_def_of_ne_zero (hz ℓ) _]
    exact Complex.continuous_exp.comp (continuous_const.mul (hζ ℓ)))
  rw [show (fun t : Fin r → ℝ ↦ foxHIntegrand an ap bq cn cp dm dq z (fun ℓ ↦ (σ ℓ : ℂ) +
      (t ℓ : ℂ) * I)) = fun t : Fin r → ℝ ↦ foxHJointKernel an ap bq (fun ℓ ↦ (σ ℓ : ℂ) +
      (t ℓ : ℂ) * I) * ∏ ℓ : Fin r, (foxHMarginalKernel (cn ℓ) (cp ℓ) (dm ℓ) (dq ℓ)
        ((σ ℓ : ℂ) + (t ℓ : ℂ) * I) * (z ℓ) ^ ((σ ℓ : ℂ) + (t ℓ : ℂ) * I)) from
    funext fun t ↦ foxHIntegrand_def an ap bq cn cp dm dq z _]
  exact hJ.mul (continuous_finsetProd _ fun ℓ _ ↦ hM ℓ)

/-- Sectorial Bochner integrability of the multivariate Fox $H$ integrand for nonzero complex
arguments `z : Fin r → ℂ` satisfying `|(z ℓ).arg| < (π / 2) * foxHDecayMargin ... ℓ`. -/
theorem integrable_foxHIntegrand_of_arg_lt {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    {σ : Fin r → ℝ} {z : Fin r → ℂ} (hsep : FoxHSeparates an cn dm σ) (hz : ∀ ℓ, z ℓ ≠ 0)
    (harg : ∀ ℓ : Fin r, |(z ℓ).arg| < Real.pi / 2 * foxHDecayMargin ap bq cn cp dm dq ℓ) :
    Integrable fun t : Fin r → ℝ ↦
      foxHIntegrand an ap bq cn cp dm dq z (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I) := by
  let η := fun ℓ ↦ (Real.pi / 2 * foxHDecayMargin ap bq cn cp dm dq ℓ + |(z ℓ).arg|) / 2
  let δ := fun ℓ ↦ (Real.pi / 2 * foxHDecayMargin ap bq cn cp dm dq ℓ - |(z ℓ).arg|) / 2
  obtain ⟨C, _, hbd⟩ := exists_norm_foxHKernel_strip_bound an ap bq cn cp dm dq (a₀ := σ) (a₁ := σ)
    (η := η) (fun _ ↦ le_rfl) (fun τ hτ ↦ by rwa [show τ = σ from funext fun ℓ ↦
      le_antisymm (hτ ℓ).2 (hτ ℓ).1]) fun ℓ ↦ by dsimp only [η]; linarith [harg ℓ]
  refine ((integrable_fintype_prod fun ℓ ↦ integrable_exp_neg_abs
      (half_pos (sub_pos.mpr (harg ℓ)))).const_mul (C * ∏ ℓ : Fin r, ‖z ℓ‖ ^ σ ℓ)).mono'
    (continuous_foxHIntegrand_line an ap bq cn cp dm dq hsep hz).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [foxHIntegrand_def, Finset.prod_mul_distrib, ← mul_assoc, norm_mul, norm_prod]
  have hpow : ∏ ℓ : Fin r, ‖(z ℓ) ^ ((σ ℓ : ℂ) + (t ℓ : ℂ) * I)‖ ≤
      ∏ ℓ : Fin r, (‖z ℓ‖ ^ σ ℓ * Real.exp (|(z ℓ).arg| * |t ℓ|)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ℓ _ ↦ by
      rw [cpow_def_of_ne_zero (hz ℓ), Complex.norm_exp, show (log (z ℓ) * ((σ ℓ : ℂ) +
        (t ℓ : ℂ) * I)).re = Real.log ‖z ℓ‖ * σ ℓ - (z ℓ).arg * t ℓ by
          simp [Complex.log_re, Complex.log_im], sub_eq_add_neg, Real.exp_add,
        ← Real.rpow_def_of_pos (norm_pos_iff.mpr (hz ℓ))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((neg_le_abs _).trans_eq (abs_mul _ _)))
        (Real.rpow_nonneg (norm_nonneg _) _)
  exact (mul_le_mul (hbd σ (fun _ ↦ ⟨le_rfl, le_rfl⟩) t) hpow (Finset.prod_nonneg fun _ _ ↦
      norm_nonneg _) (by positivity)).trans_eq <| by
    rw [Finset.prod_mul_distrib (g := fun ℓ ↦ Real.exp (|(z ℓ).arg| * |t ℓ|)),
      show (C * ∏ ℓ, Real.exp (-η ℓ * |t ℓ|)) * ((∏ ℓ, ‖z ℓ‖ ^ σ ℓ) * ∏ ℓ, Real.exp (|(z ℓ).arg| *
        |t ℓ|)) = (C * ∏ ℓ, ‖z ℓ‖ ^ σ ℓ) * ((∏ ℓ, Real.exp (-η ℓ * |t ℓ|)) *
        ∏ ℓ, Real.exp (|(z ℓ).arg| * |t ℓ|)) by ring, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    rw [← Real.exp_add]; congr 1; dsimp only [η, δ]; ring

/-- Full-space Bochner integrability of the multivariate Fox $H$ vertical-line integrand on
`Fin r → ℝ` for positive real arguments `x : Fin r → ℝ` whenever `σ` separates poles and every
coordinate has strictly positive decay margin `0 < foxHDecayMargin ap bq cn cp dm dq ℓ`. -/
theorem integrable_foxHIntegrand_of_decayMargin {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    {σ x : Fin r → ℝ} (hsep : FoxHSeparates an cn dm σ)
    (hdec : ∀ ℓ : Fin r, 0 < foxHDecayMargin ap bq cn cp dm dq ℓ) (hx : ∀ ℓ : Fin r, 0 < x ℓ) :
    Integrable fun t : Fin r → ℝ ↦ foxHIntegrand an ap bq cn cp dm dq (fun ℓ ↦ (x ℓ : ℂ))
      (fun ℓ ↦ (σ ℓ : ℂ) + (t ℓ : ℂ) * I) :=
  integrable_foxHIntegrand_of_arg_lt an ap bq cn cp dm dq hsep
    (fun ℓ ↦ ofReal_ne_zero.mpr (hx ℓ).ne') fun ℓ ↦ by
      rw [Complex.arg_ofReal_of_nonneg (hx ℓ).le, abs_zero]; exact mul_pos (by positivity) (hdec ℓ)

end VerticalStirlingDomination

/-! ### Vertical Cauchy contour-shift invariance -/

section ContourShift

private lemma exists_Ioo_foxHSeparates_update {r : ℕ}
    (an : List (ℂ × (Fin r → ℝ))) (cn dm : Fin r → List (ℂ × ℝ))
    {σ : Fin r → ℝ} (ℓ₀ : Fin r) {τ : ℝ}
    (h₁ : FoxHSeparates an cn dm σ) (h₂ : FoxHSeparates an cn dm (Function.update σ ℓ₀ τ)) :
    ∃ α β : ℝ, σ ℓ₀ ∈ Ioo α β ∧ τ ∈ Ioo α β ∧
      ∀ u ∈ Ioo α β, FoxHSeparates an cn dm (Function.update σ ℓ₀ u) := by
  let U : Set ℝ := {u | FoxHSeparates an cn dm (Function.update σ ℓ₀ u)}
  have hU_open : IsOpen U :=
    (isOpen_foxHSeparates an cn dm).preimage (continuous_const.update ℓ₀ continuous_id)
  have hσ_mem : σ ℓ₀ ∈ U := by simpa [U, Function.update_eq_self] using h₁
  have ha_mem : min (σ ℓ₀) τ ∈ U := by
    rcases min_cases (σ ℓ₀) τ with ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only [U] <;> rw [h] <;>
      [exact hσ_mem; exact h₂]
  have hb_mem : max (σ ℓ₀) τ ∈ U := by
    rcases max_cases (σ ℓ₀) τ with ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only [U] <;> rw [h] <;>
      [exact hσ_mem; exact h₂]
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hU_open _ ha_mem
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hU_open _ hb_mem
  refine ⟨min (σ ℓ₀) τ - min δ₁ δ₂, max (σ ℓ₀) τ + min δ₁ δ₂,
    ⟨by linarith [lt_min hδ₁ hδ₂, min_le_left (σ ℓ₀) τ],
      by linarith [lt_min hδ₁ hδ₂, le_max_left (σ ℓ₀) τ]⟩,
    ⟨by linarith [lt_min hδ₁ hδ₂, min_le_right (σ ℓ₀) τ],
      by linarith [lt_min hδ₁ hδ₂, le_max_right (σ ℓ₀) τ]⟩, fun u hu ↦ ?_⟩
  rcases le_or_gt u (min (σ ℓ₀) τ) with hu_lo | hu_lo
  · exact hball₁ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu_lo)]
      linarith [hu.1, min_le_left δ₁ δ₂])
  · rcases le_or_gt (max (σ ℓ₀) τ) u with hu_hi | hu_hi
    · exact hball₂ (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu_hi)]
        linarith [hu.2, min_le_right δ₁ δ₂])
    · have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
        change FoxHSeparates an cn dm (Function.update σ ℓ₀ (a • x + b • y))
        rw [show Function.update σ ℓ₀ (a • x + b • y) =
            a • Function.update σ ℓ₀ x + b • Function.update σ ℓ₀ y by
          ext ℓ; by_cases h : ℓ = ℓ₀ <;>
            simp [h, Function.update_of_ne, smul_eq_mul, ← add_mul, hab] ]
        exact convex_foxHSeparates an cn dm hx hy ha hb hab
      exact (hU_conv.ordConnected.out ha_mem hb_mem) ⟨hu_lo.le, hu_hi.le⟩

private lemma differentiableAt_list_prod {α : Type*} (l : List α) (f : α → ℂ → ℂ) {s : ℂ}
    (hf : ∀ x ∈ l, DifferentiableAt ℂ (f x) s) :
    DifferentiableAt ℂ (fun z ↦ (l.map fun x ↦ f x z).prod) s := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil]; exact differentiableAt_const (1 : ℂ)
  | cons x _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hf x List.mem_cons_self).mul (ih fun y hy ↦ hf y (List.mem_cons_of_mem x hy))

private lemma differentiableAt_Gamma_of_re_pos {g : ℂ → ℂ} {s : ℂ} (hg : DifferentiableAt ℂ g s)
    (hre : 0 < (g s).re) : DifferentiableAt ℂ (fun z ↦ Gamma (g z)) s :=
  (Complex.differentiableAt_Gamma (g s) fun m hm ↦ by
    have : (g s).re ≤ 0 := by rw [hm]; simp
    linarith).comp s hg

private lemma differentiableAt_sum_update {r : ℕ} (w : Fin r → ℝ) (ζ₀ : Fin r → ℂ)
    (ℓ₀ : Fin r) (s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ ↦ ∑ ℓ : Fin r, (w ℓ : ℂ) * Function.update ζ₀ ℓ₀ (-z) ℓ) s := by
  rw [show (fun z : ℂ ↦ ∑ ℓ : Fin r, (w ℓ : ℂ) * Function.update ζ₀ ℓ₀ (-z) ℓ) =
      fun z : ℂ ↦ (∑ ℓ : Fin r, (w ℓ : ℂ) * Function.update ζ₀ ℓ₀ 0 ℓ) + (w ℓ₀ : ℂ) * (-z) by
    ext z; simp_rw [fun ℓ ↦ show Function.update ζ₀ ℓ₀ (-z) ℓ =
        Function.update ζ₀ ℓ₀ 0 ℓ + if ℓ = ℓ₀ then -z else 0 by
        by_cases h : ℓ = ℓ₀ <;> simp [h, Function.update_of_ne],
      mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq']; simp]
  exact (differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id.neg)

private lemma differentiableOn_foxH_slice {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : List (ℂ × ℝ))
    (cn_all dm_all : Fin r → List (ℂ × ℝ)) (ℓ₀ : Fin r)
    (hcn_eq : cn = cn_all ℓ₀) (hdm_eq : dm = dm_all ℓ₀)
    {σ : Fin r → ℝ} (ζ₀ : Fin r → ℂ) (hζ₀ : ∀ ℓ, ℓ ≠ ℓ₀ → (ζ₀ ℓ).re = σ ℓ)
    {α β : ℝ} (hIoo : ∀ u ∈ Ioo α β, FoxHSeparates an cn_all dm_all (Function.update σ ℓ₀ u))
    (K : ℂ) : DifferentiableOn ℂ (fun w : ℂ ↦ foxHJointKernel an ap bq
      (Function.update ζ₀ ℓ₀ (-w)) * (foxHMarginalKernel cn cp dm dq (-w) * K))
      {w : ℂ | -β < w.re ∧ w.re < -α} := fun w hw ↦ by
  have hsep := hIoo (-w.re) ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have hre_upd : ∀ ℓ, (Function.update ζ₀ ℓ₀ (-w) ℓ).re = Function.update σ ℓ₀ (-w.re) ℓ :=
    fun ℓ ↦ by by_cases h : ℓ = ℓ₀ <;> simp [h, Function.update_of_ne, hζ₀]
  have hd_J :
      DifferentiableAt ℂ (fun z ↦ foxHJointKernel an ap bq (Function.update ζ₀ ℓ₀ (-z))) w :=
    (((differentiableAt_list_prod an _ fun p hp ↦ differentiableAt_Gamma_of_re_pos
      ((differentiableAt_const (1 - p.1)).add (differentiableAt_sum_update p.2 ζ₀ ℓ₀ w)) <| by
        have hsum_re : (∑ ℓ : Fin r, (p.2 ℓ : ℂ) * Function.update ζ₀ ℓ₀ (-w) ℓ).re =
            ∑ ℓ : Fin r, p.2 ℓ * Function.update σ ℓ₀ (-w.re) ℓ := by
          rw [Complex.re_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by simp [hre_upd ℓ]
        change 0 < ((1 - p.1) + ∑ ℓ : Fin r, (p.2 ℓ : ℂ) * Function.update ζ₀ ℓ₀ (-w) ℓ).re
        rw [Complex.add_re, Complex.sub_re, Complex.one_re, hsum_re]; linarith [hsep.1 p hp]).mul
      (differentiableAt_list_prod ap _ fun p _ ↦
        Complex.differentiable_one_div_Gamma.differentiableAt.comp w
          ((differentiableAt_const _).sub (differentiableAt_sum_update p.2 ζ₀ ℓ₀ w)))).mul
      (differentiableAt_list_prod bq _ fun p _ ↦
        Complex.differentiable_one_div_Gamma.differentiableAt.comp w
          ((differentiableAt_const _).add (differentiableAt_sum_update p.2 ζ₀ ℓ₀ w)))
      ).congr_of_eventuallyEq (.of_forall fun z ↦ foxHJointKernel_eq_mul_inv an ap bq _)
  have hd_M : DifferentiableAt ℂ (fun z ↦ foxHMarginalKernel cn cp dm dq (-z)) w :=
    ((((differentiableAt_list_prod cn _ fun p hp ↦ differentiableAt_Gamma_of_re_pos (by fun_prop) <|
        by have hp' := hsep.2.1 ℓ₀ p (hcn_eq ▸ hp); rw [Function.update_self] at hp'
           have h1 := ((div_lt_iff₀ hp'.1).mp hp'.2).trans_eq (mul_comm _ _); simp; linarith).mul
      (differentiableAt_list_prod dm _ fun q hq ↦ differentiableAt_Gamma_of_re_pos (by fun_prop) <|
        by have hq' := hsep.2.2 ℓ₀ q (hdm_eq ▸ hq); rw [Function.update_self] at hq'
           have h1 := ((lt_div_iff₀ hq'.1).mp hq'.2).trans_eq' (mul_comm _ _); simp; linarith)).mul
      (differentiableAt_list_prod cp _ fun _ _ ↦
        Complex.differentiable_one_div_Gamma.differentiableAt.comp w (by fun_prop))).mul
      (differentiableAt_list_prod dq _ fun _ _ ↦
        Complex.differentiable_one_div_Gamma.differentiableAt.comp w (by fun_prop))
      ).congr_of_eventuallyEq (.of_forall fun z ↦ foxHMarginalKernel_eq_mul_inv cn cp dm dq (-z))
  exact (hd_J.mul (hd_M.mul (differentiableAt_const K))).differentiableWithinAt

/-- Single-coordinate contour-shift invariance for `PaperLib.Complex.multivariateFoxHLine`: if
`σ` and `Function.update σ ℓ₀ τ` both satisfy `FoxHSeparates an cn dm`, every coordinate has
strictly positive decay margin `foxHDecayMargin`, and `∀ ℓ, 0 < x ℓ`, then shifting coordinate
`ℓ₀` from `σ ℓ₀` to `τ` leaves `multivariateFoxHLine` unchanged. -/
theorem multivariateFoxHLine_update_eq_of_separates {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    {σ x : Fin r → ℝ} (ℓ₀ : Fin r) (τ : ℝ)
    (h₁ : FoxHSeparates an cn dm σ) (h₂ : FoxHSeparates an cn dm (Function.update σ ℓ₀ τ))
    (hdec : ∀ ℓ : Fin r, 0 < foxHDecayMargin ap bq cn cp dm dq ℓ)
    (hx : ∀ ℓ : Fin r, 0 < x ℓ) :
    multivariateFoxHLine an ap bq cn cp dm dq σ (fun ℓ ↦ (x ℓ : ℂ)) =
      multivariateFoxHLine an ap bq cn cp dm dq (Function.update σ ℓ₀ τ)
        (fun ℓ ↦ (x ℓ : ℂ)) := by
  rcases r with _ | n
  · exact Fin.elim0 ℓ₀
  obtain ⟨α, β, hσ_mem, hτ_mem, hIoo⟩ := exists_Ioo_foxHSeparates_update an cn dm ℓ₀ h₁ h₂
  let a₀ := Function.update σ ℓ₀ (min (σ ℓ₀) τ); let a₁ := Function.update σ ℓ₀ (max (σ ℓ₀) τ)
  have hbox : ∀ σ' : Fin (n + 1) → ℝ, (∀ ℓ, σ' ℓ ∈ Icc (a₀ ℓ) (a₁ ℓ)) →
      FoxHSeparates an cn dm σ' := fun σ' hσ' ↦ by
    rw [show σ' = Function.update σ ℓ₀ (σ' ℓ₀) by
      ext ℓ; by_cases h : ℓ = ℓ₀; · simp [h]
      · have hm := hσ' ℓ; simp only [a₀, a₁, Function.update_of_ne h] at hm
        rw [Function.update_of_ne h]; exact le_antisymm hm.2 hm.1]
    have hm := hσ' ℓ₀; simp only [a₀, a₁, Function.update_self] at hm
    exact hIoo (σ' ℓ₀) ⟨(lt_min hσ_mem.1 hτ_mem.1).trans_le hm.1,
      hm.2.trans_lt (max_lt hσ_mem.2 hτ_mem.2)⟩
  let η := fun ℓ ↦ Real.pi / 4 * foxHDecayMargin ap bq cn cp dm dq ℓ
  have hη_pos : ∀ ℓ, 0 < η ℓ := fun ℓ ↦ mul_pos (by positivity) (hdec ℓ)
  obtain ⟨C, hC, hbd⟩ := exists_norm_foxHKernel_strip_bound an ap bq cn cp dm dq
    (fun ℓ ↦ by by_cases h : ℓ = ℓ₀ <;> simp [a₀, a₁, h, Function.update_of_ne]) hbox (η := η)
    fun ℓ ↦ by dsimp only [η]; nlinarith [Real.pi_pos, hdec ℓ]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) ℓ₀
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) ℓ₀
  have hint : ∀ {σ' : Fin (n + 1) → ℝ}, FoxHSeparates an cn dm σ' → Integrable (fun p : ℝ ×
      (Fin n → ℝ) ↦ foxHIntegrand an ap bq cn cp dm dq (fun ℓ ↦ (x ℓ : ℂ)) (fun ℓ ↦ (σ' ℓ : ℂ) +
        (e.symm p ℓ : ℂ) * I)) (volume.prod volume) := fun hsep' ↦ by
    rw [← Measure.volume_eq_prod]; exact (hmp.symm.integrable_comp_emb
      e.symm.measurableEmbedding).mpr (integrable_foxHIntegrand_of_decayMargin an ap bq cn cp dm dq
        hsep' hdec hx)
  rw [multivariateFoxHLine_def, multivariateFoxHLine_def]; congr 1
  rw [← hmp.symm.integral_comp', ← hmp.symm.integral_comp', Measure.volume_eq_prod,
    integral_prod_symm _ (hint h₁), integral_prod_symm _ (hint h₂)]
  refine integral_congr_ae (.of_forall fun t' ↦ ?_); dsimp only
  let ζ₀ : Fin (n + 1) → ℂ := fun ℓ ↦ if ℓ = ℓ₀ then 0 else (σ ℓ : ℂ) + (e.symm (0, t') ℓ : ℂ) * I
  let K := ∏ j : Fin n, (foxHMarginalKernel (cn (ℓ₀.succAbove j)) (cp (ℓ₀.succAbove j))
      (dm (ℓ₀.succAbove j)) (dq (ℓ₀.succAbove j)) ((σ (ℓ₀.succAbove j) : ℂ) + (t' j : ℂ) * I) *
      (x (ℓ₀.succAbove j) : ℂ) ^ ((σ (ℓ₀.succAbove j) : ℂ) + (t' j : ℂ) * I))
  let ψ : ℂ → ℂ := fun w ↦ foxHJointKernel an ap bq (Function.update ζ₀ ℓ₀ (-w)) *
    (foxHMarginalKernel (cn ℓ₀) (cp ℓ₀) (dm ℓ₀) (dq ℓ₀) (-w) * K)
  have hupd_eq : ∀ s₀ u : ℝ, (fun ℓ ↦ (Function.update σ ℓ₀ s₀ ℓ : ℂ) + (e.symm (u, t') ℓ : ℂ) *
      I) = Function.update ζ₀ ℓ₀ ((s₀ : ℂ) + (u : ℂ) * I) := fun s₀ u ↦ by
    ext ℓ; rcases eq_or_ne ℓ ℓ₀ with rfl | hne <;> [simp [e];
      (obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simp [ζ₀, e])]
  have hslice : ∀ s₀ : ℝ, (∫ u : ℝ, foxHIntegrand an ap bq cn cp dm dq (fun ℓ ↦ (x ℓ : ℂ))
        (fun ℓ ↦ (Function.update σ ℓ₀ s₀ ℓ : ℂ) + (e.symm (u, t') ℓ : ℂ) * I)) =
      (2 * Real.pi : ℂ) * mellinInv (-s₀) ψ (x ℓ₀) := fun s₀ ↦ by
    rw [mellinInv, Complex.real_smul, one_div, show (((2 * Real.pi)⁻¹ : ℝ) : ℂ) =
        (2 * Real.pi : ℂ)⁻¹ by push_cast; rfl, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero
          two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)), one_mul, ← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun u ↦ ?_); dsimp only [smul_eq_mul, ψ]
    rw [show -(((-s₀ : ℝ) : ℂ) + (u : ℂ) * I) = (s₀ : ℂ) + ((-u : ℝ) : ℂ) * I by push_cast; ring,
      hupd_eq s₀ (-u), foxHIntegrand_def, Fin.prod_univ_succAbove _ ℓ₀, Function.update_self]
    simp_rw [fun j : Fin n ↦ show Function.update ζ₀ ℓ₀ ((s₀ : ℂ) + ((-u : ℝ) : ℂ) * I)
        (ℓ₀.succAbove j) = (σ (ℓ₀.succAbove j) : ℂ) + (t' j : ℂ) * I by simp [ζ₀, e] ]
    dsimp only [K]; ring
  rw [show (∫ u : ℝ, foxHIntegrand an ap bq cn cp dm dq (fun ℓ ↦ (x ℓ : ℂ)) (fun ℓ ↦ (σ ℓ : ℂ) +
      (e.symm (u, t') ℓ : ℂ) * I)) = (2 * Real.pi : ℂ) * mellinInv (-(σ ℓ₀)) ψ (x ℓ₀) by
    simpa [Function.update_eq_self] using hslice (σ ℓ₀), hslice τ]; congr 1
  have hψ_bd : ∀ c ∈ Icc (min (-(σ ℓ₀)) (-τ)) (max (-(σ ℓ₀)) (-τ)), ∀ v : ℝ,
      ‖ψ ((c : ℂ) + (v : ℂ) * I)‖ ≤
        (C * ∏ j : Fin n, x (ℓ₀.succAbove j) ^ σ (ℓ₀.succAbove j)) * Real.exp (-η ℓ₀ * |v|) :=
    fun c hc v ↦ by
    let σ' := Function.update σ ℓ₀ (-c); let t_full := e.symm (-v, t')
    rw [show ψ ((c : ℂ) + (v : ℂ) * I) = (foxHJointKernel an ap bq (fun ℓ ↦ (σ' ℓ : ℂ) +
        (t_full ℓ : ℂ) * I) * ∏ ℓ : Fin (n + 1), foxHMarginalKernel (cn ℓ) (cp ℓ) (dm ℓ) (dq ℓ)
          ((σ' ℓ : ℂ) + (t_full ℓ : ℂ) * I)) *
        ∏ j : Fin n, (x (ℓ₀.succAbove j) : ℂ) ^ ((σ (ℓ₀.succAbove j) : ℂ) + (t' j : ℂ) * I) by
      dsimp only [ψ, K]; rw [show Function.update ζ₀ ℓ₀ (-((c : ℂ) + (v : ℂ) * I)) =
          fun ℓ ↦ (σ' ℓ : ℂ) + (t_full ℓ : ℂ) * I from (by rw [show -((c : ℂ) + (v : ℂ) * I) =
          ((-c : ℝ) : ℂ) + ((-v : ℝ) : ℂ) * I by push_cast; ring]; exact (hupd_eq (-c) (-v)).symm),
        Fin.prod_univ_succAbove _ ℓ₀, Finset.prod_mul_distrib, show -((c : ℂ) + (v : ℂ) * I) =
          (σ' ℓ₀ : ℂ) + (t_full ℓ₀ : ℂ) * I by simp [σ', t_full, e]; ring]
      simp_rw [fun j : Fin n ↦ show (σ' (ℓ₀.succAbove j) : ℂ) + (t_full (ℓ₀.succAbove j) : ℂ) * I =
          (σ (ℓ₀.succAbove j) : ℂ) + (t' j : ℂ) * I by simp [σ', t_full, e] ]; ring,
      norm_mul, norm_prod, show (∏ j : Fin n, ‖(x (ℓ₀.succAbove j) : ℂ) ^
        ((σ (ℓ₀.succAbove j) : ℂ) + (t' j : ℂ) * I)‖) = ∏ j : Fin n, x (ℓ₀.succAbove j) ^
          σ (ℓ₀.succAbove j) from Finset.prod_congr rfl fun j _ ↦ by
        rw [norm_cpow_eq_rpow_re_of_pos (hx _)]; simp]
    have hexp : (∏ ℓ : Fin (n + 1), Real.exp (-η ℓ * |t_full ℓ|)) ≤ Real.exp (-η ℓ₀ * |v|) := by
      rw [Fin.prod_univ_succAbove _ ℓ₀, show t_full ℓ₀ = -v by simp [t_full, e], abs_neg,
        ← Real.exp_sum]
      exact mul_le_of_le_one_right (Real.exp_pos _).le <| Real.exp_le_one_iff.mpr <|
        Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hη_pos _).le)
          (abs_nonneg _)
    have hxprod : 0 ≤ ∏ j : Fin n, x (ℓ₀.succAbove j) ^ σ (ℓ₀.succAbove j) :=
      Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hx _).le _
    refine (mul_le_mul_of_nonneg_right (hbd σ' (fun ℓ ↦ by
      by_cases h : ℓ = ℓ₀
      · rw [h]; simpa [σ', a₀, a₁] using show -c ∈ Icc (min (σ ℓ₀) τ) (max (σ ℓ₀) τ) from
          ⟨by linarith [hc.2, max_neg_neg (σ ℓ₀) τ], by linarith [hc.1, min_neg_neg (σ ℓ₀) τ]⟩
      · simp [σ', a₀, a₁, Function.update_of_ne h]) t_full) hxprod).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC.le) hxprod).trans_eq
        (by ring))
  have hdiff := differentiableOn_foxH_slice an ap bq (cn ℓ₀) (cp ℓ₀) (dm ℓ₀) (dq ℓ₀) cn dm ℓ₀
    rfl rfl ζ₀ (fun ℓ hne ↦ by simp [ζ₀, hne]) hIoo K
  have hvi : ∀ c ∈ Icc (min (-(σ ℓ₀)) (-τ)) (max (-(σ ℓ₀)) (-τ)), VerticalIntegrable ψ c :=
    fun c hc ↦ ((integrable_exp_neg_abs (hη_pos ℓ₀)).const_mul _).mono'
      (continuous_iff_continuousAt.mpr fun v ↦ (hdiff.differentiableAt (((isOpen_lt
        continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re
        continuous_const)).mem_nhds (by
          simpa [Complex.add_re, Complex.mul_re] using
            ⟨by linarith [hc.1, min_neg_neg (σ ℓ₀) τ, max_lt hσ_mem.2 hτ_mem.2],
             by linarith [hc.2, max_neg_neg (σ ℓ₀) τ, lt_min hσ_mem.1 hτ_mem.1]⟩))).continuousAt
        |>.comp (Continuous.continuousAt (by fun_prop))).aestronglyMeasurable
      (.of_forall (hψ_bd c hc))
  refine MeasureTheory.mellinInv_eq_of_differentiableOn_strip (a := -β) (b := -α)
    ⟨by linarith [hσ_mem.2], by linarith [hσ_mem.1]⟩ ⟨by linarith [hτ_mem.2],
      by linarith [hτ_mem.1]⟩ (hx ℓ₀) hdiff (hvi (-(σ ℓ₀)) ⟨min_le_left _ _, le_max_left _ _⟩)
    (hvi (-τ) ⟨min_le_right _ _, le_max_right _ _⟩) fun ε hε ↦ ?_
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp (show Tendsto (fun v : ℝ ↦ (C * ∏ j : Fin n,
      x (ℓ₀.succAbove j) ^ σ (ℓ₀.succAbove j)) * Real.exp (-η ℓ₀ * v)) atTop (𝓝 0) by
    simpa only [mul_zero, Function.comp_def, id_eq] using (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (hη_pos ℓ₀)))).const_mul _) ε hε
  refine ⟨max T₀ 0, fun v hv c hc ↦ (hψ_bd c hc v).trans ?_⟩
  have hdist := hT₀ |v| ((le_max_left T₀ 0).trans hv)
  rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC.le (Finset.prod_nonneg
    fun _ _ ↦ Real.rpow_nonneg (hx _).le _)) (Real.exp_pos _).le)] at hdist; exact hdist.le

/-- Box contour-shift invariance for `PaperLib.Complex.multivariateFoxHLine`: if
`FoxHSeparates an cn dm` holds on the entire closed box `∏ ℓ, [[σ₁ ℓ, σ₂ ℓ]]`, every coordinate
has positive decay margin, and `∀ ℓ, 0 < x ℓ`, then `multivariateFoxHLine` at `σ₁` equals
`multivariateFoxHLine` at `σ₂`. -/
theorem multivariateFoxHLine_eq_of_separates_box {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    {σ₁ σ₂ x : Fin r → ℝ}
    (hsep : ∀ σ : Fin r → ℝ, (∀ ℓ, σ ℓ ∈ [[σ₁ ℓ, σ₂ ℓ]]) → FoxHSeparates an cn dm σ)
    (hdec : ∀ ℓ : Fin r, 0 < foxHDecayMargin ap bq cn cp dm dq ℓ) (hx : ∀ ℓ : Fin r, 0 < x ℓ) :
    multivariateFoxHLine an ap bq cn cp dm dq σ₁ (fun ℓ ↦ (x ℓ : ℂ)) =
      multivariateFoxHLine an ap bq cn cp dm dq σ₂ (fun ℓ ↦ (x ℓ : ℂ)) := by
  let mix : ℕ → Fin r → ℝ := fun k ℓ ↦ if (ℓ : ℕ) < k then σ₂ ℓ else σ₁ ℓ
  have hmix : ∀ k ℓ, mix k ℓ ∈ [[σ₁ ℓ, σ₂ ℓ]] :=
    fun k ℓ ↦ by dsimp only [mix]; split_ifs <;> [exact right_mem_uIcc; exact left_mem_uIcc]
  have hstep : ∀ k ≤ r, multivariateFoxHLine an ap bq cn cp dm dq σ₁ (fun ℓ ↦ (x ℓ : ℂ)) =
      multivariateFoxHLine an ap bq cn cp dm dq (mix k) (fun ℓ ↦ (x ℓ : ℂ)) := by
    intro k hk; induction k with
    | zero => rw [show mix 0 = σ₁ by ext ℓ; simp [mix] ]
    | succ k ih =>
      have hupd : mix (k + 1) = Function.update (mix k) ⟨k, hk⟩ (σ₂ ⟨k, hk⟩) := by
        ext ℓ; rcases eq_or_ne ℓ ⟨k, hk⟩ with rfl | hne; · simp [mix]
        · have : (ℓ : ℕ) ≠ k := fun h ↦ hne (Fin.ext h)
          rw [Function.update_of_ne hne]; dsimp only [mix]; split_ifs <;> first | rfl | omega
      rw [ih (Nat.le_of_lt hk), hupd]
      exact multivariateFoxHLine_update_eq_of_separates an ap bq cn cp dm dq ⟨k, hk⟩ (σ₂ ⟨k, hk⟩)
        (hsep (mix k) (hmix k)) (hupd ▸ hsep (mix (k + 1)) (hmix (k + 1))) hdec hx
  rw [← show mix r = σ₂ by ext ℓ; simp [mix, ℓ.isLt] ]; exact hstep r le_rfl

/-- General Cauchy contour-shift invariance for `PaperLib.Complex.multivariateFoxHLine`: for any
two separating abscissa vectors `σ₁, σ₂ : Fin r → ℝ`, whenever every coordinate has positive decay
margin and `∀ ℓ, 0 < x ℓ`, `multivariateFoxHLine` at `σ₁` equals `multivariateFoxHLine` at
`σ₂`. -/
theorem multivariateFoxHLine_eq_of_separates {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    {σ₁ σ₂ x : Fin r → ℝ} (h₁ : FoxHSeparates an cn dm σ₁) (h₂ : FoxHSeparates an cn dm σ₂)
    (hdec : ∀ ℓ : Fin r, 0 < foxHDecayMargin ap bq cn cp dm dq ℓ) (hx : ∀ ℓ : Fin r, 0 < x ℓ) :
    multivariateFoxHLine an ap bq cn cp dm dq σ₁ (fun ℓ ↦ (x ℓ : ℂ)) =
      multivariateFoxHLine an ap bq cn cp dm dq σ₂ (fun ℓ ↦ (x ℓ : ℂ)) := by
  let γ : ℝ → (Fin r → ℝ) := fun t ↦ (1 - t) • σ₁ + t • σ₂
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_Icc.image (by fun_prop : Continuous γ)).exists_thickening_subset_open
      (isOpen_foxHSeparates an cn dm) (by rintro _ ⟨t, ht, rfl⟩; exact
        (convex_foxHSeparates an cn dm).segment_subset h₁ h₂ ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1,
          sub_add_cancel 1 t, rfl⟩)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (dist σ₁ σ₂ / δ)
  have hN_pos : 0 < N := by exact_mod_cast (div_nonneg dist_nonneg hδ.le).trans_lt hN_gt
  have hN_dist : dist σ₁ σ₂ / (N : ℝ) < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr
    ((div_lt_iff₀ hδ).mp hN_gt |>.trans_eq (mul_comm _ _))
  let s : ℕ → Fin r → ℝ := fun k ↦ γ ((k : ℝ) / (N : ℝ))
  have hstep : ∀ k ≤ N, multivariateFoxHLine an ap bq cn cp dm dq (s 0) (fun ℓ ↦ (x ℓ : ℂ)) =
      multivariateFoxHLine an ap bq cn cp dm dq (s k) (fun ℓ ↦ (x ℓ : ℂ)) := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih (Nat.le_of_lt hk)]
      refine multivariateFoxHLine_eq_of_separates_box an ap bq cn cp dm dq (fun τ hτ ↦ ?_) hdec hx
      refine hthick (Metric.mem_thickening_iff.mpr ⟨s k, ⟨(k : ℝ) / (N : ℝ), ⟨div_nonneg
        (Nat.cast_nonneg k) (Nat.cast_nonneg N), div_le_one_of_le₀ (Nat.cast_le.mpr
          (Nat.le_of_succ_le hk)) (Nat.cast_nonneg N)⟩, rfl⟩, (dist_pi_lt_iff hδ).mpr fun ℓ ↦ ?_⟩)
      have hseg : s (k + 1) ℓ - s k ℓ = (σ₂ ℓ - σ₁ ℓ) / (N : ℝ) := by
        simp only [s, γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
      have hdist_le : dist (τ ℓ) (s k ℓ) ≤ |s (k + 1) ℓ - s k ℓ| := by
        rw [Real.dist_eq, abs_le]; rcases le_total (s k ℓ) (s (k + 1) ℓ) with hsk | hsk
        · have hm := uIcc_of_le hsk ▸ hτ ℓ; rw [abs_of_nonneg (sub_nonneg.mpr hsk)]
          exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
        · have hm := uIcc_of_ge hsk ▸ hτ ℓ; rw [abs_of_nonpos (sub_nonpos.mpr hsk)]
          exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
      calc dist (τ ℓ) (s k ℓ) ≤ |s (k + 1) ℓ - s k ℓ| := hdist_le
        _ = |σ₂ ℓ - σ₁ ℓ| / (N : ℝ) := by
            rw [hseg, abs_div, abs_of_pos (Nat.cast_pos.mpr hN_pos : (0 : ℝ) < N)]
        _ ≤ dist σ₁ σ₂ / (N : ℝ) := div_le_div_of_nonneg_right (by
            rw [← Real.dist_eq, dist_comm]; exact dist_le_pi_dist σ₁ σ₂ ℓ) (Nat.cast_nonneg N)
        _ < δ := hN_dist
  simpa only [show s 0 = σ₁ by ext ℓ; simp [s, γ], show s N = σ₂ by
    ext ℓ; simp [s, γ, div_self (Nat.cast_ne_zero.mpr hN_pos.ne' : (N : ℝ) ≠ 0)] ] using
    hstep N le_rfl

/-- Bridge between canonical `PaperLib.Complex.multivariateFoxH` and
`PaperLib.Complex.multivariateFoxHLine`: for any separating abscissa `σ`, positive decay margins,
and `∀ ℓ, 0 < x ℓ`, `multivariateFoxH` equals `multivariateFoxHLine` at `σ`. -/
theorem multivariateFoxH_eq_multivariateFoxHLine {r : ℕ}
    (an ap bq : List (ℂ × (Fin r → ℝ))) (cn cp dm dq : Fin r → List (ℂ × ℝ))
    {σ x : Fin r → ℝ} (hsep : FoxHSeparates an cn dm σ)
    (hdec : ∀ ℓ : Fin r, 0 < foxHDecayMargin ap bq cn cp dm dq ℓ) (hx : ∀ ℓ : Fin r, 0 < x ℓ) :
    multivariateFoxH an ap bq cn cp dm dq (fun ℓ ↦ (x ℓ : ℂ)) =
      multivariateFoxHLine an ap bq cn cp dm dq σ (fun ℓ ↦ (x ℓ : ℂ)) := by
  rw [multivariateFoxH_def]; classical
  split_ifs with h0 h1
  · exact multivariateFoxHLine_eq_of_separates an ap bq cn cp dm dq h0 hsep hdec hx
  · exact multivariateFoxHLine_eq_of_separates an ap bq cn cp dm dq (Classical.choose_spec h1)
      hsep hdec hx
  · exact absurd ⟨σ, hsep⟩ h1

private example : ∃ (an : List (ℂ × (Fin 1 → ℝ))) (cn dm : Fin 1 → List (ℂ × ℝ)) (σ x : Fin 1 →
    ℝ), FoxHSeparates an cn dm σ ∧ (∀ ℓ, 0 < foxHDecayMargin [] [] cn (fun _ ↦ []) dm
      (fun _ ↦ []) ℓ) ∧ ∀ ℓ, 0 < x ℓ :=
  ⟨[(0, fun _ ↦ 1)], fun _ ↦ [(1, 1)], fun _ ↦ [(1, 1)], fun _ ↦ 1 / 2, fun _ ↦ 1,
    ⟨by norm_num, fun _ _ hp ↦ by rcases List.mem_singleton.mp hp with rfl; norm_num,
      fun _ _ hq ↦ by rcases List.mem_singleton.mp hq with rfl; norm_num⟩,
    fun _ ↦ by simp [foxHDecayMargin], fun _ ↦ one_pos⟩

end ContourShift
end PaperLib.Complex
