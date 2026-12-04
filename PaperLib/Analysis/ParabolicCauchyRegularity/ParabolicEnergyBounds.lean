/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.ParabolicCalculus
import PaperLib.Analysis.ParabolicCauchyRegularity.ParabolicDuality

/-!
# `L²` and `H¹` Energy and Difference Estimates for Parabolic Divergence Equations

This module establishes textbook-general `L²` and `H¹` energy dissipation bounds and two-solution
difference estimates on `[t₀, t₁] × ℝ^d` for classical rapidly decaying solutions of divergence-form
parabolic equations `∂_t u = div(A(t, ·) ∇u)` with time-space uniformly elliptic smooth diffusion
coefficients `A(t, x)`. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.ParabolicCauchyRegularity.IsDecayingParabolicDivSolution`: classical
  `⟨·⟩^{-(d+3)}`-decaying solutions of `∂_t u = div(A(t, ·) ∇u)` on `[t₀, t₁] × ℝ^d`.
* `PaperLib.Analysis.ParabolicCauchyRegularity.IsH1DecayingParabolicDivSolution`: `H¹`-regular
  `⟨·⟩^{-(d+3)}`-decaying solutions carrying continuous time derivatives of spatial partials.

## Main results

* `PaperLib.Analysis.ParabolicCauchyRegularity.l2_energy_le`: `L²` + `L²(H¹)` energy dissipation
  bound for a single decaying solution.
* `PaperLib.Analysis.ParabolicCauchyRegularity.l2_diff_le`: two-solution `L²` + `L²(H¹)`
  difference estimate controlled by initial `L²` discrepancy and `C⁰` diffusion differences.
* `PaperLib.Analysis.ParabolicCauchyRegularity.h1_energy_le`: `H¹` + `L²(H²)` energy estimate
  with exponential Gronwall factor depending only on `d`, `C_A`, and `lam`.
* `PaperLib.Analysis.ParabolicCauchyRegularity.h1_diff_le`: two-solution `H¹` + `L²(H²)`
  difference estimate controlled by initial `H¹` discrepancy and `C⁰`/`C¹` diffusion differences.

## References

* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasi-linear Equations
  of Parabolic Type*, American Mathematical Society, 1968, DOI:10.1090/mmono/023.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010,
  DOI:10.1090/gsm/019.
* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. I,
  Springer, 1972, DOI:10.1007/978-3-642-65161-8.
-/

open scoped Topology NNReal
open MeasureTheory Filter Set
open TauCeti.PDE PaperLib.Analysis.SpecialFunctions

noncomputable section

namespace PaperLib.Analysis.ParabolicCauchyRegularity

/-! ### Rapidly decaying parabolic solutions and energy helpers -/

/-- Classical rapidly decaying (`⟨·⟩^{-(d+3)}`) solution `(u, ut)` of the divergence-form
parabolic equation `∂_t u = div(A(t, ·) ∇u)` on `[t₀, t₁] × ℝ^d`. -/
public structure IsDecayingParabolicDivSolution {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t₀ t₁ : ℝ) (u ut : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Spatial `C²` regularity of `u s` for every `s ∈ [t₀, t₁]`. -/
  contDiff_u : ∀ s ∈ Icc t₀ t₁, ContDiff ℝ 2 (u s)
  /-- Spatial continuity of the time derivative `ut s` for every `s ∈ [t₀, t₁]`. -/
  continuous_ut : ∀ s ∈ Icc t₀ t₁, Continuous (ut s)
  /-- Temporal continuity of `s ↦ u s x` on `[t₀, t₁]` for each `x`. -/
  continuousOn_u : ∀ x, ContinuousOn (fun s ↦ u s x) (Icc t₀ t₁)
  /-- Temporal continuity of `s ↦ ∂_i u(s, x)` on `[t₀, t₁]` for each `i, x`. -/
  continuousOn_partialDeriv_u :
    ∀ i : Fin d, ∀ x, ContinuousOn (fun s ↦ partialDeriv i (u s) x) (Icc t₀ t₁)
  /-- Temporal continuity of `s ↦ ut s x` on `[t₀, t₁]` for each `x`. -/
  continuousOn_ut : ∀ x, ContinuousOn (fun s ↦ ut s x) (Icc t₀ t₁)
  /-- Pointwise time differentiability `∂_t u = ut` on `(t₀, t₁)`. -/
  hasDerivAt_u : ∀ x, ∀ s ∈ Ioo t₀ t₁, HasDerivAt (fun τ ↦ u τ x) (ut s x) s
  /-- Uniform `O(⟨x⟩^{-(d+3)})` decay on `[t₀, t₁]` for `u`, `ut`, and spatial partials up to
  second order. -/
  exists_decay_bound : ∃ C ≥ 0, ∀ s ∈ Icc t₀ t₁, ∀ x : EuclideanSpace ℝ (Fin d),
    |u s x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
    |ut s x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
    (∀ i : Fin d, |partialDeriv i (u s) x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
    (∀ i j : Fin d,
      |partialDeriv i (partialDeriv j (u s)) x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3)))
  /-- Divergence-form parabolic equation on `(t₀, t₁) × ℝ^d`. -/
  ut_eq_div : ∀ s ∈ Ioo t₀ t₁, ∀ x : EuclideanSpace ℝ (Fin d),
    ut s x = ∑ i : Fin d, partialDeriv i
      (fun w ↦ ∑ j : Fin d, A s w i j * partialDeriv j (u s) w) x

/-- Classical rapidly decaying `H¹` solution `(u, ut, dkt)` of `∂_t u = div(A(t, ·) ∇u)` on
`[t₀, t₁] × ℝ^d`, carrying the time derivatives `dkt k` of spatial partials `∂_k u` and uniform
`O(⟨x⟩^{-(d+3)})` decay up to third-order spatial derivatives. -/
public structure IsH1DecayingParabolicDivSolution {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t₀ t₁ : ℝ) (u ut : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (dkt : Fin d → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop extends
    IsDecayingParabolicDivSolution A t₀ t₁ u ut where
  /-- Spatial `C²` regularity of `∂_k u(s)` for every `k` and `s ∈ [t₀, t₁]`. -/
  contDiff_partialDeriv_u : ∀ k : Fin d, ∀ s ∈ Icc t₀ t₁, ContDiff ℝ 2 (partialDeriv k (u s))
  /-- Spatial continuity of `dkt k s` for every `k` and `s ∈ [t₀, t₁]`. -/
  continuous_dkt : ∀ k : Fin d, ∀ s ∈ Icc t₀ t₁, Continuous (dkt k s)
  /-- Temporal continuity of `s ↦ dkt k s x` on `[t₀, t₁]` for each `k, x`. -/
  continuousOn_dkt : ∀ k : Fin d, ∀ x, ContinuousOn (fun s ↦ dkt k s x) (Icc t₀ t₁)
  /-- Temporal continuity of `s ↦ ∂_i ∂_k u(s, x)` on `[t₀, t₁]` for each `i, k, x`. -/
  continuousOn_partialDeriv_partialDeriv_u :
    ∀ i k : Fin d, ∀ x,
      ContinuousOn (fun s ↦ partialDeriv i (partialDeriv k (u s)) x) (Icc t₀ t₁)
  /-- Pointwise time differentiability `∂_t (∂_k u) = dkt k` on `(t₀, t₁)`. -/
  hasDerivAt_partialDeriv_u :
    ∀ k : Fin d, ∀ x, ∀ s ∈ Ioo t₀ t₁, HasDerivAt (fun τ ↦ partialDeriv k (u τ) x) (dkt k s x) s
  /-- Uniform `O(⟨x⟩^{-(d+3)})` decay on `[t₀, t₁]` up to third-order spatial derivatives and
  `dkt`. -/
  exists_h1_decay_bound : ∃ C ≥ 0, ∀ s ∈ Icc t₀ t₁, ∀ x : EuclideanSpace ℝ (Fin d),
    |u s x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
    |ut s x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
    (∀ k : Fin d, |partialDeriv k (u s) x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
    (∀ k : Fin d, |dkt k s x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
    (∀ i j : Fin d,
      |partialDeriv i (partialDeriv j (u s)) x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
    (∀ i j k : Fin d,
      |partialDeriv i (partialDeriv j (partialDeriv k (u s))) x| ≤
        C * japaneseBracket x ^ (-((d : ℝ) + 3)))

section Helpers

private lemma continuous_partialDeriv_of_contDiff {d : ℕ} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (i : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f) :
    Continuous (partialDeriv i f) := by
  have hfn : partialDeriv i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) :=
    funext fun x ↦ partialDeriv_apply i f x
  rw [hfn]
  exact (hf.continuous_fderiv hn).clm_apply continuous_const

private lemma contDiff_one_partialDeriv_of_contDiff_two {d : ℕ} (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (partialDeriv i f) := by
  have hfn : partialDeriv i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) :=
    funext fun x ↦ partialDeriv_apply i f x
  rw [hfn]
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma differentiableAt_partialDeriv_of_contDiff_two {d : ℕ} (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (partialDeriv i f) x :=
  (contDiff_one_partialDeriv_of_contDiff_two i hf).differentiable one_ne_zero x

private lemma decay_rpow_le_bracket {d : ℕ} {a C : ℝ} (hC : 0 ≤ C)
    {x : EuclideanSpace ℝ (Fin d)} (ha : |a| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3))) :
    |a| ≤ C * japaneseBracket x :=
  ha.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x)
      (by linarith)).trans (one_le_japaneseBracket x)) hC)

private lemma integrable_mul_of_decay {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hf : Continuous f) (hg : Continuous g)
    (hbf : ∀ x, |f x| ≤ C₁ * japaneseBracket x ^ (-((d : ℝ) + 3)))
    (hbg : ∀ x, |g x| ≤ C₂ * japaneseBracket x ^ (-((d : ℝ) + 3))) :
    Integrable (fun x ↦ f x * g x) volume := by
  set M := max C₁ C₂
  have hM : 0 ≤ M := le_trans hC₁ (le_max_left _ _)
  exact ((integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 3) (by linarith)).const_mul
    (M ^ 2)).mono' (hf.mul hg).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ sq_abs_le_rpow_of_decay hM
      ((hbf x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (japaneseBracket_nonneg x) _)))
      ((hbg x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (japaneseBracket_nonneg x) _))))

private lemma integrable_sq_of_decay {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hf : Continuous f)
    (hbf : ∀ x, |f x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3))) :
    Integrable (fun x ↦ (f x) ^ 2) volume := by
  simpa only [sq] using integrable_mul_of_decay hC hf hf hbf hbf

private lemma integrable_sum_sq_of_decay {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, Continuous (f i))
    (hbf : ∀ i ∈ s, ∀ x, |f i x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3))) :
    Integrable (fun x ↦ ∑ i ∈ s, (f i x) ^ 2) volume :=
  integrable_finsetSum s fun i hi ↦ integrable_sq_of_decay hC (hf i hi) (hbf i hi)

private lemma continuousOn_integral_sq_of_decay_Icc {d : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hcont_x : ∀ s ∈ Icc t₀ t₁, Continuous (w s))
    (hcont_t : ∀ x, ContinuousOn (fun s ↦ w s x) (Icc t₀ t₁))
    (hbd : ∀ s ∈ Icc t₀ t₁, ∀ x, |w s x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3))) :
    ContinuousOn (fun s ↦ ∫ x, (w s x) ^ 2) (Icc t₀ t₁) := by
  let wExt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦ w (projIcc t₀ t₁ ht.le s) x
  have hcont := continuousOn_integral_sq_of_decay (t₀ := t₀) (t₁ := t₁) (w := wExt) hC
    (fun s _ ↦ hcont_x _ (Subtype.coe_prop _))
    (fun x ↦ (continuousOn_iff_continuous_domRestrict.mp (hcont_t x)).comp continuous_projIcc)
    (fun s _ x ↦ hbd _ (Subtype.coe_prop _) x)
  refine hcont.congr fun s hs ↦ ?_
  simp only [wExt, projIcc_of_mem ht.le hs]

private lemma continuousOn_integral_sum_sq_of_decay_Icc {d : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {ι : Type*} (S : Finset ι) {w : ι → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {c C : ℝ} (hC : 0 ≤ C)
    (hcont_x : ∀ i ∈ S, ∀ s ∈ Icc t₀ t₁, Continuous (w i s))
    (hcont_t : ∀ i ∈ S, ∀ x, ContinuousOn (fun s ↦ w i s x) (Icc t₀ t₁))
    (hbd : ∀ i ∈ S, ∀ s ∈ Icc t₀ t₁, ∀ x,
      |w i s x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3))) :
    ContinuousOn (fun s ↦ c * ∫ x, ∑ i ∈ S, (w i s x) ^ 2) (Icc t₀ t₁) := by
  have heq : EqOn (fun s ↦ c * ∫ x, ∑ i ∈ S, (w i s x) ^ 2)
      (fun s ↦ c * ∑ i ∈ S, ∫ x, (w i s x) ^ 2) (Icc t₀ t₁) := fun s hs ↦ by
    dsimp only; congr 1
    exact integral_finsetSum S fun i hi ↦
      integrable_sq_of_decay hC (hcont_x i hi s hs) (hbd i hi s hs)
  refine (continuousOn_const.mul (continuousOn_finsetSum S fun i hi ↦
    continuousOn_integral_sq_of_decay_Icc ht hC (hcont_x i hi) (hcont_t i hi)
      (hbd i hi))).congr heq

private lemma continuousOn_integral_double_sum_sq_of_decay_Icc {d : ℕ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    {w : ι → κ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {c C : ℝ} (hC : 0 ≤ C)
    (hcont_x : ∀ i ∈ S, ∀ j ∈ T, ∀ s ∈ Icc t₀ t₁, Continuous (w i j s))
    (hcont_t : ∀ i ∈ S, ∀ j ∈ T, ∀ x, ContinuousOn (fun s ↦ w i j s x) (Icc t₀ t₁))
    (hbd : ∀ i ∈ S, ∀ j ∈ T, ∀ s ∈ Icc t₀ t₁, ∀ x,
      |w i j s x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3))) :
    ContinuousOn (fun s ↦ c * ∫ x, ∑ i ∈ S, ∑ j ∈ T, (w i j s x) ^ 2) (Icc t₀ t₁) := by
  have heq : EqOn (fun s ↦ c * ∫ x, ∑ i ∈ S, ∑ j ∈ T, (w i j s x) ^ 2)
      (fun s ↦ c * ∑ i ∈ S, ∑ j ∈ T, ∫ x, (w i j s x) ^ 2) (Icc t₀ t₁) := fun s hs ↦ by
    dsimp only; congr 1
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun i hi ↦
        integral_finsetSum T fun j hj ↦
          integrable_sq_of_decay hC (hcont_x i hi j hj s hs) (hbd i hi j hj s hs)
    · exact fun i hi ↦ integrable_sum_sq_of_decay T hC (fun j hj ↦ hcont_x i hi j hj s hs)
        (fun j hj ↦ hbd i hi j hj s hs)
  refine (continuousOn_const.mul (continuousOn_finsetSum S fun i hi ↦
    continuousOn_finsetSum T fun j hj ↦
      continuousOn_integral_sq_of_decay_Icc ht hC (hcont_x i hi j hj)
        (hcont_t i hi j hj) (hbd i hi j hj))).congr heq

private lemma continuousOn_and_hasDerivAt_integral_sq_of_decay_Icc {d : ℕ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) {w wt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hcont_x : ∀ s ∈ Icc t₀ t₁, Continuous (w s))
    (hcont_xt : ∀ s ∈ Icc t₀ t₁, Continuous (wt s))
    (hcont_t : ∀ x, ContinuousOn (fun s ↦ w s x) (Icc t₀ t₁))
    (hcont_tt : ∀ x, ContinuousOn (fun s ↦ wt s x) (Icc t₀ t₁))
    (hderiv : ∀ x, ∀ s ∈ Ioo t₀ t₁, HasDerivAt (fun τ ↦ w τ x) (wt s x) s)
    (hbd : ∀ s ∈ Icc t₀ t₁, ∀ x,
      |w s x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      |wt s x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3))) :
    ContinuousOn (fun s ↦ ∫ x, (w s x) ^ 2) (Icc t₀ t₁) ∧
    ContinuousOn (fun s ↦ 2 * ∫ x, w s x * wt s x) (Icc t₀ t₁) ∧
    ∀ s ∈ Ioo t₀ t₁,
      HasDerivAt (fun τ ↦ ∫ x, (w τ x) ^ 2) (2 * ∫ x, w s x * wt s x) s := by
  let wExt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦ w (projIcc t₀ t₁ ht.le s) x
  let wtExt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦ wt (projIcc t₀ t₁ ht.le s) x
  have hExt := continuousOn_and_hasDerivAt_integral_sq_of_decay (t₀ := t₀) (t₁ := t₁)
    (w := wExt) (wt := wtExt) hC
    (fun s ↦ hcont_x _ (Subtype.coe_prop _))
    (fun s _ ↦ hcont_xt _ (Subtype.coe_prop _))
    (fun x ↦ (continuousOn_iff_continuous_domRestrict.mp (hcont_t x)).comp continuous_projIcc)
    (fun x ↦ (continuousOn_iff_continuous_domRestrict.mp (hcont_tt x)).comp continuous_projIcc)
    (fun x s hs ↦ by
      have hs_icc := Ioo_subset_Icc_self hs
      have heq : (fun τ ↦ wExt τ x) =ᶠ[𝓝 s] (fun τ ↦ w τ x) :=
        Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun τ hτ ↦ by
          simp only [wExt, projIcc_of_mem ht.le hτ]
      simpa only [wtExt, projIcc_of_mem ht.le hs_icc] using
        (hderiv x s hs).congr_of_eventuallyEq heq)
    (fun s _ x ↦ hbd _ (Subtype.coe_prop _) x)
  refine ⟨?_, ?_, ?_⟩
  · exact hExt.1.congr fun s hs ↦ by simp only [wExt, projIcc_of_mem ht.le hs]
  · exact hExt.2.1.congr fun s hs ↦ by simp only [wExt, wtExt, projIcc_of_mem ht.le hs]
  · intro s hs
    have hs_icc := Ioo_subset_Icc_self hs
    have heq : (fun τ ↦ ∫ x, (wExt τ x) ^ 2) =ᶠ[𝓝 s] (fun τ ↦ ∫ x, (w τ x) ^ 2) :=
      Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun τ hτ ↦ by
        simp only [wExt, projIcc_of_mem ht.le hτ]
    simpa only [wExt, wtExt, projIcc_of_mem ht.le hs_icc] using
      (hExt.2.2 s hs).congr_of_eventuallyEq heq.symm

private lemma diffusion_sum_partial_ge {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hM : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ inner ℝ ξ (M.toEuclideanLin ξ))
    (ξ : Fin d → ℝ) :
    lam * ∑ i : Fin d, (ξ i) ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, M i j * ξ i * ξ j := by
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ξ
  have hell := hM v
  have hnorm : ‖v‖ ^ 2 = ∑ i : Fin d, (ξ i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [v, Real.norm_eq_abs, sq_abs]
  have hinner : inner ℝ v (M.toEuclideanLin v) =
      ∑ i : Fin d, ∑ j : Fin d, M i j * ξ i * ξ j := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [v]; ring
  rw [hnorm, hinner] at hell
  exact hell

private lemma partialDeriv_flux_eq {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (i k : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (hA_cd : ∀ j : Fin d, ContDiff ℝ 2 (fun z ↦ A z i j))
    (hu_cd : ContDiff ℝ 2 u)
    (hdu_cd : ∀ j : Fin d, ContDiff ℝ 2 (partialDeriv j u)) :
    partialDeriv k (fun z ↦ ∑ j : Fin d, A z i j * partialDeriv j u z) x =
      ∑ j : Fin d, (A x i j * partialDeriv j (partialDeriv k u) x +
        partialDeriv k (fun w ↦ A w i j) x * partialDeriv j u x) := by
  rw [partialDeriv_sum Finset.univ k
    (f := fun j z ↦ A z i j * partialDeriv j u z) fun j _ ↦
    ((hA_cd j).differentiable (by simp) x).mul ((hdu_cd j).differentiable (by simp) x)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialDeriv_mul k ((hA_cd j).differentiable (by simp) x)
    ((hdu_cd j).differentiable (by simp) x), partialDeriv_comm hu_cd k j x]

private lemma flux_contDiff_one_and_decay {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {M Cu : ℝ} (hM : 0 ≤ M) (hCu : 0 ≤ Cu) (i : Fin d)
    (hA_cd : ∀ j : Fin d, ContDiff ℝ 1 (fun x ↦ A x i j))
    (hu_cd : ContDiff ℝ 2 u)
    (hA_bd : ∀ j : Fin d, ∀ x,
      |A x i j| ≤ M ∧ ∀ a : Fin d, |partialDeriv a (fun w ↦ A w i j) x| ≤ M)
    (hu_bd : ∀ x,
      (∀ j : Fin d, |partialDeriv j u x| ≤ Cu * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
      (∀ a j : Fin d,
        |partialDeriv a (partialDeriv j u) x| ≤ Cu * japaneseBracket x ^ (-((d : ℝ) + 3)))) :
    let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ j : Fin d, A x i j * partialDeriv j u x
    ContDiff ℝ 1 F ∧
    ∃ CF ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      |F x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      (∀ a : Fin d, |partialDeriv a F x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3))) := by
  intro F
  have hdu_cd : ∀ j : Fin d, ContDiff ℝ 1 (partialDeriv j u) := fun j ↦
    contDiff_one_partialDeriv_of_contDiff_two j hu_cd
  refine ⟨ContDiff.sum fun j _ ↦ (hA_cd j).mul (hdu_cd j), (d : ℝ) * (2 * M) * Cu,
    by positivity, fun x ↦ ?_⟩
  set W := japaneseBracket x ^ (-((d : ℝ) + 3))
  have hW : 0 ≤ W := Real.rpow_nonneg (japaneseBracket_nonneg x) _
  refine ⟨?_, fun a ↦ ?_⟩
  · calc |F x|
        ≤ ∑ j : Fin d, |A x i j * partialDeriv j u x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, (2 * M) * (Cu * W) := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          have h1 := mul_le_mul (hA_bd j x).1 ((hu_bd x).1 j) (abs_nonneg _) hM
          nlinarith [mul_nonneg hCu hW]
      _ = (d : ℝ) * (2 * M) * Cu * W := by simp [Finset.sum_const]; ring
  · have hs_eq : partialDeriv a F x =
        ∑ j : Fin d, (A x i j * partialDeriv a (partialDeriv j u) x +
          partialDeriv a (fun w ↦ A w i j) x * partialDeriv j u x) := by
      rw [partialDeriv_sum Finset.univ a (f := fun j w ↦ A w i j * partialDeriv j u w)
        fun j _ ↦ ((hA_cd j).differentiable one_ne_zero x).mul
          ((hdu_cd j).differentiable one_ne_zero x)]
      exact Finset.sum_congr rfl fun j _ ↦
        partialDeriv_mul a ((hA_cd j).differentiable one_ne_zero x)
          ((hdu_cd j).differentiable one_ne_zero x)
    rw [hs_eq]
    calc _ ≤ ∑ j : Fin d, |A x i j * partialDeriv a (partialDeriv j u) x +
            partialDeriv a (fun w ↦ A w i j) x * partialDeriv j u x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, (2 * M) * (Cu * W) := Finset.sum_le_sum fun j _ ↦
          (abs_add_le _ _).trans <| by
            rw [abs_mul, abs_mul]
            linarith [mul_le_mul (hA_bd j x).1 ((hu_bd x).2 a j) (abs_nonneg _) hM,
              mul_le_mul ((hA_bd j x).2 a) ((hu_bd x).1 j) (abs_nonneg _) hM]
      _ = (d : ℝ) * (2 * M) * Cu * W := by simp [Finset.sum_const]; ring

private lemma flux_contDiff_two_and_decay {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {M Cu : ℝ} (hM : 0 ≤ M) (hCu : 0 ≤ Cu) (i : Fin d)
    (hA_cd : ∀ j : Fin d, ContDiff ℝ 2 (fun x ↦ A x i j))
    (hdu_cd : ∀ j : Fin d, ContDiff ℝ 2 (partialDeriv j u))
    (hA_bd : ∀ j : Fin d, ∀ x,
      |A x i j| ≤ M ∧
      (∀ a : Fin d, |partialDeriv a (fun w ↦ A w i j) x| ≤ M) ∧
      (∀ a b : Fin d, |partialDeriv a (partialDeriv b (fun w ↦ A w i j)) x| ≤ M))
    (hu_bd : ∀ x,
      (∀ j : Fin d, |partialDeriv j u x| ≤ Cu * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
      (∀ a j : Fin d,
        |partialDeriv a (partialDeriv j u) x| ≤ Cu * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
      (∀ a b j : Fin d,
        |partialDeriv a (partialDeriv b (partialDeriv j u)) x| ≤
          Cu * japaneseBracket x ^ (-((d : ℝ) + 3)))) :
    let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ j : Fin d, A x i j * partialDeriv j u x
    ContDiff ℝ 2 F ∧
    ∃ CF ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      |F x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      (∀ a : Fin d, |partialDeriv a F x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
      (∀ a b : Fin d,
        |partialDeriv a (partialDeriv b F) x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3))) := by
  intro F
  refine ⟨ContDiff.sum fun j _ ↦ (hA_cd j).mul (hdu_cd j), (d : ℝ) * (4 * M) * Cu,
    by positivity, fun x ↦ ?_⟩
  set W := japaneseBracket x ^ (-((d : ℝ) + 3))
  have hW : 0 ≤ W := Real.rpow_nonneg (japaneseBracket_nonneg x) _
  have hd1_eq : ∀ b w, partialDeriv b F w =
      ∑ j : Fin d, (A w i j * partialDeriv b (partialDeriv j u) w +
        partialDeriv b (fun z ↦ A z i j) w * partialDeriv j u w) := fun b w ↦ by
    have hs_eq := partialDeriv_sum Finset.univ b
      (f := fun j z ↦ A z i j * partialDeriv j u z) (x := w) fun j _ ↦
      ((hA_cd j).differentiable (by simp) w).mul ((hdu_cd j).differentiable (by simp) w)
    rw [show partialDeriv b F w = _ from hs_eq]
    exact Finset.sum_congr rfl fun j _ ↦
      partialDeriv_mul b ((hA_cd j).differentiable (by simp) w)
        ((hdu_cd j).differentiable (by simp) w)
  refine ⟨?_, fun a ↦ ?_, fun a b ↦ ?_⟩
  · calc |F x|
        ≤ ∑ j : Fin d, |A x i j * partialDeriv j u x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, (4 * M) * (Cu * W) := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          have h1 := mul_le_mul (hA_bd j x).1 ((hu_bd x).1 j) (abs_nonneg _) hM
          nlinarith [mul_nonneg hCu hW]
      _ = (d : ℝ) * (4 * M) * Cu * W := by simp [Finset.sum_const]; ring
  · rw [hd1_eq a x]
    calc _ ≤ ∑ j : Fin d, |A x i j * partialDeriv a (partialDeriv j u) x +
            partialDeriv a (fun w ↦ A w i j) x * partialDeriv j u x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, (4 * M) * (Cu * W) := Finset.sum_le_sum fun j _ ↦
          (abs_add_le _ _).trans <| by
            rw [abs_mul, abs_mul]
            have ha := mul_le_mul (hA_bd j x).1 ((hu_bd x).2.1 a j) (abs_nonneg _) hM
            have hb := mul_le_mul ((hA_bd j x).2.1 a) ((hu_bd x).1 j) (abs_nonneg _) hM
            nlinarith [mul_nonneg hCu hW]
      _ = (d : ℝ) * (4 * M) * Cu * W := by simp [Finset.sum_const]; ring
  · have hdA : ∀ j, DifferentiableAt ℝ (partialDeriv b (fun z ↦ A z i j)) x := fun j ↦
      differentiableAt_partialDeriv_of_contDiff_two b (hA_cd j) x
    have hdu : ∀ j, DifferentiableAt ℝ (partialDeriv b (partialDeriv j u)) x := fun j ↦
      differentiableAt_partialDeriv_of_contDiff_two b (hdu_cd j) x
    have hfun : partialDeriv b F = fun w ↦ ∑ j : Fin d,
        (A w i j * partialDeriv b (partialDeriv j u) w +
          partialDeriv b (fun z ↦ A z i j) w * partialDeriv j u w) := funext (hd1_eq b)
    have hs_eq := partialDeriv_sum Finset.univ a
      (f := fun j w ↦ A w i j * partialDeriv b (partialDeriv j u) w +
        partialDeriv b (fun z ↦ A z i j) w * partialDeriv j u w) (x := x) fun j _ ↦
      (((hA_cd j).differentiable (by simp) x).mul (hdu j)).add
        ((hdA j).mul ((hdu_cd j).differentiable (by simp) x))
    rw [hfun, hs_eq]
    calc _ ≤ ∑ j : Fin d, |partialDeriv a (fun w ↦ A w i j * partialDeriv b (partialDeriv j u) w +
            partialDeriv b (fun z ↦ A z i j) w * partialDeriv j u w) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, (4 * M) * (Cu * W) := Finset.sum_le_sum fun j _ ↦ by
          have hadd := partialDeriv_add a
            (f := fun w ↦ A w i j * partialDeriv b (partialDeriv j u) w)
            (g := fun w ↦ partialDeriv b (fun z ↦ A z i j) w * partialDeriv j u w)
            (((hA_cd j).differentiable (by simp) x).mul (hdu j))
            ((hdA j).mul ((hdu_cd j).differentiable (by simp) x))
          rw [hadd, partialDeriv_mul a ((hA_cd j).differentiable (by simp) x) (hdu j),
            partialDeriv_mul a (hdA j) ((hdu_cd j).differentiable (by simp) x)]
          have t1 := mul_le_mul (hA_bd j x).1 ((hu_bd x).2.2 a b j) (abs_nonneg _) hM
          have t2 := mul_le_mul ((hA_bd j x).2.1 a) ((hu_bd x).2.1 b j) (abs_nonneg _) hM
          have t3 := mul_le_mul ((hA_bd j x).2.1 b) ((hu_bd x).2.1 a j) (abs_nonneg _) hM
          have t4 := mul_le_mul ((hA_bd j x).2.2 a b) ((hu_bd x).1 j) (abs_nonneg _) hM
          simp only [← abs_mul] at t1 t2 t3 t4
          linarith [abs_add_le
            (A x i j * partialDeriv a (partialDeriv b (partialDeriv j u)) x +
              partialDeriv a (fun z ↦ A z i j) x * partialDeriv b (partialDeriv j u) x)
            (partialDeriv b (fun z ↦ A z i j) x * partialDeriv a (partialDeriv j u) x +
              partialDeriv a (partialDeriv b (fun z ↦ A z i j)) x * partialDeriv j u x),
            abs_add_le (A x i j * partialDeriv a (partialDeriv b (partialDeriv j u)) x)
              (partialDeriv a (fun z ↦ A z i j) x * partialDeriv b (partialDeriv j u) x),
            abs_add_le (partialDeriv b (fun z ↦ A z i j) x * partialDeriv a (partialDeriv j u) x)
              (partialDeriv a (partialDeriv b (fun z ↦ A z i j)) x * partialDeriv j u x)]
      _ = (d : ℝ) * (4 * M) * Cu * W := by simp [Finset.sum_const]; ring

private lemma sub_contDiff_two_and_decay {d : ℕ} {F₁ F₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h1 : ContDiff ℝ 2 F₁ ∧ ∃ CF ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      |F₁ x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      (∀ a : Fin d, |partialDeriv a F₁ x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
      (∀ a b : Fin d,
        |partialDeriv a (partialDeriv b F₁) x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3))))
    (h2 : ContDiff ℝ 2 F₂ ∧ ∃ CF ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      |F₂ x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      (∀ a : Fin d, |partialDeriv a F₂ x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
      (∀ a b : Fin d,
        |partialDeriv a (partialDeriv b F₂) x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3)))) :
    ContDiff ℝ 2 (fun x ↦ F₁ x - F₂ x) ∧
    ∃ CF ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      |F₁ x - F₂ x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      (∀ a : Fin d,
        |partialDeriv a (fun z ↦ F₁ z - F₂ z) x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
      (∀ a b : Fin d, |partialDeriv a (partialDeriv b (fun z ↦ F₁ z - F₂ z)) x| ≤
        CF * japaneseBracket x ^ (-((d : ℝ) + 3))) := by
  obtain ⟨h1cd, CF₁, hCF₁, hb1⟩ := h1
  obtain ⟨h2cd, CF₂, hCF₂, hb2⟩ := h2
  refine ⟨h1cd.sub h2cd, CF₁ + CF₂, add_nonneg hCF₁ hCF₂, fun x ↦
    ⟨(abs_sub _ _).trans (by linarith [(hb1 x).1, (hb2 x).1]), fun a ↦ by
      rw [partialDeriv_sub a (h1cd.differentiable (by simp) x) (h2cd.differentiable (by simp) x)]
      exact (abs_sub _ _).trans (by linarith [(hb1 x).2.1 a, (hb2 x).2.1 a]), fun a b ↦ by
      rw [show partialDeriv b (fun z ↦ F₁ z - F₂ z) = fun z ↦ partialDeriv b F₁ z -
          partialDeriv b F₂ z from funext fun z ↦ partialDeriv_sub b
          (h1cd.differentiable (by simp) z) (h2cd.differentiable (by simp) z),
        partialDeriv_sub a (differentiableAt_partialDeriv_of_contDiff_two b h1cd x)
          (differentiableAt_partialDeriv_of_contDiff_two b h2cd x)]
      exact (abs_sub _ _).trans (by linarith [(hb1 x).2.2 a b, (hb2 x).2.2 a b])⟩⟩

private lemma integral_mul_dkt_eq_neg {d : ℕ} {t₀ t₁ : ℝ} (k : Fin d)
    {u ut dkt_k : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cd : ∀ s ∈ Icc t₀ t₁, ContDiff ℝ 2 (u s))
    (hut_cont : ∀ s ∈ Icc t₀ t₁, Continuous (ut s))
    (hdkt_cont : ∀ s ∈ Icc t₀ t₁, Continuous (dkt_k s))
    (hu_der : ∀ x, ∀ s ∈ Ioo t₀ t₁, HasDerivAt (fun τ ↦ u τ x) (ut s x) s)
    (hdu_der : ∀ x, ∀ s ∈ Ioo t₀ t₁, HasDerivAt (fun τ ↦ partialDeriv k (u τ) x) (dkt_k s x) s)
    {Cu : ℝ} (hbd : ∀ s ∈ Icc t₀ t₁, ∀ x,
      |u s x| ≤ Cu * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      |ut s x| ≤ Cu * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      |partialDeriv k (u s) x| ≤ Cu * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      |dkt_k s x| ≤ Cu * japaneseBracket x ^ (-((d : ℝ) + 3)))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ) {M : ℝ} (hM : 0 ≤ M)
    (hφ_bd : ∀ x, |φ x| ≤ M * japaneseBracket x)
    (hdφ_bd : ∀ x, |partialDeriv k φ x| ≤ M * japaneseBracket x)
    {t : ℝ} (htmem : t ∈ Ioo t₀ t₁) :
    ∫ x, φ x * dkt_k t x = -∫ x, partialDeriv k φ x * ut t x := by
  have ht_icc := Ioo_subset_Icc_self htmem
  have hbr_mul : ∀ x : EuclideanSpace ℝ (Fin d),
      japaneseBracket x * japaneseBracket x ^ (-((d : ℝ) + 3)) =
        japaneseBracket x ^ (-((d : ℝ) + 2)) := fun x ↦ by
    have hpos : 0 < japaneseBracket x := lt_of_lt_of_le zero_lt_one (one_le_japaneseBracket x)
    conv_lhs => arg 1; rw [← Real.rpow_one (japaneseBracket x)]
    rw [← Real.rpow_add hpos]; congr 1; ring
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      M * Cu * japaneseBracket x ^ (-((d : ℝ) + 2))) volume :=
    (integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 2) (by linarith)).const_mul (M * Cu)
  have hdφ_cont : Continuous (partialDeriv k φ) :=
    continuous_partialDeriv_of_contDiff one_ne_zero k hφ
  have hdu_cont : ∀ s ∈ Icc t₀ t₁, Continuous (partialDeriv k (u s)) := fun s hs ↦
    continuous_partialDeriv_of_contDiff (by simp) k (hu_cd s hs)
  have hprod_le : ∀ (a b : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      |a| ≤ M * japaneseBracket x → |b| ≤ Cu * japaneseBracket x ^ (-((d : ℝ) + 3)) →
      ‖a * b‖ ≤ M * Cu * japaneseBracket x ^ (-((d : ℝ) + 2)) := fun a b x ha hb ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hM (japaneseBracket_nonneg x))
    rw [show M * japaneseBracket x * (Cu * japaneseBracket x ^ (-((d : ℝ) + 3))) =
      M * Cu * japaneseBracket x ^ (-((d : ℝ) + 2)) by rw [← hbr_mul x]; ring] at h1
    exact h1
  have hd1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds htmem.1 htmem.2)
    (Filter.eventually_of_mem (Ioo_mem_nhds htmem.1 htmem.2) fun s hs ↦
      hφ.continuous.aestronglyMeasurable.mul
        ((hdu_cont s (Ioo_subset_Icc_self hs)).aestronglyMeasurable))
    (hdom.mono' (hφ.continuous.aestronglyMeasurable.mul
      ((hdu_cont t ht_icc).aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ hprod_le _ _ x (hφ_bd x) (hbd t ht_icc x).2.2.1))
    (hφ.continuous.aestronglyMeasurable.mul (hdkt_cont t ht_icc).aestronglyMeasurable)
    (Eventually.of_forall fun x s hs ↦
      hprod_le _ _ x (hφ_bd x) (hbd s (Ioo_subset_Icc_self hs) x).2.2.2) hdom
    (Eventually.of_forall fun x s hs ↦ (hdu_der x s hs).const_mul (φ x))).2
  have hd2 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds htmem.1 htmem.2)
    (Filter.eventually_of_mem (Ioo_mem_nhds htmem.1 htmem.2) fun s hs ↦
      hdφ_cont.aestronglyMeasurable.mul
        ((hu_cd s (Ioo_subset_Icc_self hs)).continuous.aestronglyMeasurable))
    (hdom.mono' (hdφ_cont.aestronglyMeasurable.mul
      ((hu_cd t ht_icc).continuous.aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ hprod_le _ _ x (hdφ_bd x) (hbd t ht_icc x).1))
    (hdφ_cont.aestronglyMeasurable.mul (hut_cont t ht_icc).aestronglyMeasurable)
    (Eventually.of_forall fun x s hs ↦
      hprod_le _ _ x (hdφ_bd x) (hbd s (Ioo_subset_Icc_self hs) x).2.1) hdom
    (Eventually.of_forall fun x s hs ↦ (hu_der x s hs).const_mul (partialDeriv k φ x))).2.neg
  have heq : (fun s ↦ ∫ x, φ x * partialDeriv k (u s) x) =ᶠ[𝓝 t]
      fun s ↦ -∫ x, partialDeriv k φ x * u s x := by
    filter_upwards [Ioo_mem_nhds htmem.1 htmem.2] with s hs
    have hs_icc := Ioo_subset_Icc_self hs
    exact integral_mul_partialDeriv_eq_neg k
      (hdom.mono' (hdφ_cont.aestronglyMeasurable.mul
        (hu_cd s hs_icc).continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ hprod_le _ _ x (hdφ_bd x) (hbd s hs_icc x).1))
      (hdom.mono' (hφ.continuous.aestronglyMeasurable.mul (hdu_cont s hs_icc).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ hprod_le _ _ x (hφ_bd x) (hbd s hs_icc x).2.2.1))
      (hdom.mono' (hφ.continuous.aestronglyMeasurable.mul
        (hu_cd s hs_icc).continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ hprod_le _ _ x (hφ_bd x) (hbd s hs_icc x).1))
      (fun x ↦ hφ.differentiable one_ne_zero x)
      (fun x ↦ (hu_cd s hs_icc).differentiable (by simp) x)
  exact (hd1.congr_of_eventuallyEq heq.symm).unique hd2

private lemma sub_contDiff_one_and_decay {d : ℕ} {F₁ F₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h1 : ContDiff ℝ 1 F₁ ∧ ∃ CF ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      |F₁ x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      (∀ a : Fin d, |partialDeriv a F₁ x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3))))
    (h2 : ContDiff ℝ 1 F₂ ∧ ∃ CF ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      |F₂ x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      (∀ a : Fin d, |partialDeriv a F₂ x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3)))) :
    ContDiff ℝ 1 (fun x ↦ F₁ x - F₂ x) ∧
    ∃ CF ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      |F₁ x - F₂ x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      (∀ a : Fin d,
        |partialDeriv a (fun z ↦ F₁ z - F₂ z) x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3))) := by
  obtain ⟨h1cd, CF₁, hCF₁, hb1⟩ := h1
  obtain ⟨h2cd, CF₂, hCF₂, hb2⟩ := h2
  refine ⟨h1cd.sub h2cd, CF₁ + CF₂, add_nonneg hCF₁ hCF₂, fun x ↦
    ⟨(abs_sub _ _).trans (by linarith [(hb1 x).1, (hb2 x).1]), fun a ↦ by
      rw [partialDeriv_sub a (h1cd.differentiable one_ne_zero x)
        (h2cd.differentiable one_ne_zero x)]
      exact (abs_sub _ _).trans (by linarith [(hb1 x).2 a, (hb2 x).2 a])⟩⟩

private lemma integrable_sum_matrix_mul_of_decay {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {f g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hB_cont : ∀ i j, Continuous (fun x ↦ B x i j))
    (hf_cont : ∀ i, Continuous (f i)) (hg_cont : ∀ j, Continuous (g j))
    (hB_bd : ∀ i j x, |B x i j| ≤ M)
    (hf_bd : ∀ i x, |f i x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3)))
    (hg_bd : ∀ j x, |g j x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3))) :
    Integrable (fun x ↦ ∑ i : Fin d, ∑ j : Fin d, B x i j * f i x * g j x) volume :=
  integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 3) (by linarith)).const_mul
      (C ^ 2)).const_mul M |>.mono'
      (((hB_cont i j).mul (hf_cont i)).mul (hg_cont j)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [mul_assoc, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hB_bd i j x) (sq_abs_le_rpow_of_decay hC (hf_bd i x) (hg_bd j x))
          (norm_nonneg _) hM)

private lemma integral_mul_sum_partialDeriv_eq_neg {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} {F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {Cw : ℝ} (hCw : 0 ≤ Cw) (hw : ContDiff ℝ 2 w)
    (hbw : ∀ x, |w x| ≤ Cw * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      ∀ i : Fin d, |partialDeriv i w x| ≤ Cw * japaneseBracket x ^ (-((d : ℝ) + 3)))
    (hF : ∀ i : Fin d, ContDiff ℝ 1 (F i) ∧ ∃ CF ≥ 0, ∀ x,
      |F i x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      ∀ a : Fin d, |partialDeriv a (F i) x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3))) :
    ∫ x, w x * ∑ i : Fin d, partialDeriv i (F i) x =
      -∫ x, ∑ i : Fin d, partialDeriv i w x * F i x := by
  have heq1 : (fun x ↦ w x * ∑ i : Fin d, partialDeriv i (F i) x) =
      fun x ↦ ∑ i : Fin d, w x * partialDeriv i (F i) x := funext fun x ↦ Finset.mul_sum _ _ _
  have hint_r : ∀ i, Integrable (fun x ↦ w x * partialDeriv i (F i) x) volume := fun i ↦ by
    obtain ⟨hF_cd, CF, _, hbF⟩ := hF i
    exact integrable_mul_of_decay hCw hw.continuous
      (continuous_partialDeriv_of_contDiff one_ne_zero i hF_cd)
      (fun x ↦ (hbw x).1) (fun x ↦ (hbF x).2 i)
  have hint_l : ∀ i, Integrable (fun x ↦ partialDeriv i w x * F i x) volume := fun i ↦ by
    obtain ⟨hF_cd, CF, _, hbF⟩ := hF i
    exact integrable_mul_of_decay hCw (continuous_partialDeriv_of_contDiff (by simp) i hw)
      hF_cd.continuous (fun x ↦ (hbw x).2 i) (fun x ↦ (hbF x).1)
  rw [heq1, integral_finsetSum _ fun i _ ↦ hint_r i]
  have hstep : ∑ i : Fin d, ∫ x, w x * partialDeriv i (F i) x =
      -∑ i : Fin d, ∫ x, partialDeriv i w x * F i x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨hF_cd, CF, _, hbF⟩ := hF i
    exact integral_mul_partialDeriv_eq_neg i (f := w) (g := F i) (hint_l i) (hint_r i)
      (integrable_mul_of_decay hCw hw.continuous hF_cd.continuous
        (fun x ↦ (hbw x).1) (fun x ↦ (hbF x).1))
      (fun x ↦ hw.differentiable (by simp) x) (fun x ↦ hF_cd.differentiable one_ne_zero x)
  rw [hstep, ← integral_finsetSum _ fun i _ ↦ hint_l i]

private lemma integral_partialDeriv2_mul_sum_div_eq {d : ℕ} (k : Fin d)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} {F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {Cw : ℝ} (hCw : 0 ≤ Cw) (hw : ContDiff ℝ 2 (partialDeriv k w))
    (hbw : ∀ x, |partialDeriv k w x| ≤ Cw * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      (∀ a, |partialDeriv a (partialDeriv k w) x| ≤ Cw * japaneseBracket x ^ (-((d : ℝ) + 3))))
    (hF : ∀ i : Fin d, ContDiff ℝ 2 (F i) ∧ ∃ CF ≥ 0, ∀ x,
      |F i x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      (∀ a, |partialDeriv a (F i) x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
      (∀ a b, |partialDeriv a (partialDeriv b (F i)) x| ≤
        CF * japaneseBracket x ^ (-((d : ℝ) + 3)))) :
    ∫ x, partialDeriv k (partialDeriv k w) x * ∑ i : Fin d, partialDeriv i (F i) x =
      ∑ i : Fin d, ∫ x, partialDeriv i (partialDeriv k w) x * partialDeriv k (F i) x := by
  have heq : (fun x ↦ partialDeriv k (partialDeriv k w) x * ∑ i : Fin d, partialDeriv i (F i) x) =
      fun x ↦ ∑ i : Fin d, partialDeriv k (partialDeriv k w) x * partialDeriv i (F i) x :=
    funext fun x ↦ Finset.mul_sum _ _ _
  rw [heq, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨hF_cd, _, _, hbF⟩ := hF i
    exact integral_partialDeriv_partialDeriv_mul_div_eq k i hw hF_cd hCw hbw hbF
  · intro i _
    obtain ⟨hF_cd, _, _, hbF⟩ := hF i
    exact integrable_mul_of_decay hCw (continuous_partialDeriv_of_contDiff (by simp) k hw)
      (continuous_partialDeriv_of_contDiff (by simp) i hF_cd)
      (fun x ↦ (hbw x).2 k) (fun x ↦ (hbF x).2.1 i)

end Helpers

/-! ### L² energy and difference estimates -/

section L2Energy

/-- `L²` + `L²(H¹)` energy dissipation bound for a classical rapidly decaying solution of
`∂_t u = div(A(t, ·) ∇u)` on `[t₀, t₁] × ℝ^d`:
`‖u(t)‖_{L²}² + 2 * lam * ∫_{t₀}^t ‖∇u(s)‖_{L²}² ds ≤ ‖u(t₀)‖_{L²}²`. -/
public theorem l2_energy_le {d : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (hA_ell : ∀ s ∈ Icc t₀ t₁, ∀ x (ξ : EuclideanSpace ℝ (Fin d)),
      lam * ‖ξ‖ ^ 2 ≤ inner ℝ ξ ((A s x).toEuclideanLin ξ))
    (hA_cd : ∀ s ∈ Icc t₀ t₁, ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ A s x i j))
    (hA_bd : ∃ M ≥ 0, ∀ s ∈ Icc t₀ t₁, ∀ i j : Fin d, ∀ x,
      |A s x i j| ≤ M ∧ ∀ a : Fin d, |partialDeriv a (fun w ↦ A s w i j) x| ≤ M)
    {u ut : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsDecayingParabolicDivSolution A t₀ t₁ u ut)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    (∫ x, (u t x) ^ 2) +
      2 * lam * ∫ s in t₀..t, ∫ x, ∑ i : Fin d, (partialDeriv i (u s) x) ^ 2 ≤
      ∫ x, (u t₀ x) ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := hsol.exists_decay_bound
  obtain ⟨M_A, hMA, hAbd⟩ := hA_bd
  have hdu_cont : ∀ i : Fin d, ∀ s ∈ Icc t₀ t₁, Continuous (partialDeriv i (u s)) := fun i s hs ↦
    continuous_partialDeriv_of_contDiff (by simp) i (hsol.contDiff_u s hs)
  have hE := continuousOn_and_hasDerivAt_integral_sq_of_decay_Icc ht hC
    (fun s hs ↦ (hsol.contDiff_u s hs).continuous)
    hsol.continuous_ut hsol.continuousOn_u hsol.continuousOn_ut hsol.hasDerivAt_u
    (fun s hs x ↦ ⟨(hbd s hs x).1, (hbd s hs x).2.1⟩)
  let D : ℝ → ℝ := fun s ↦ 2 * lam * ∫ x, ∑ i : Fin d, (partialDeriv i (u s) x) ^ 2
  have hD_cont : ContinuousOn D (Icc t₀ t₁) :=
    continuousOn_integral_sum_sq_of_decay_Icc ht Finset.univ hC
      (fun i _ s hs ↦ hdu_cont i s hs) (fun i _ ↦ hsol.continuousOn_partialDeriv_u i)
      (fun i _ s hs x ↦ (hbd s hs x).2.2.1 i)
  have hineq : ∀ s ∈ Ioo t₀ t₁,
      (2 * ∫ x, u s x * ut s x) + D s ≤ 0 * (∫ x, (u s x) ^ 2) + 0 := fun s hs ↦ by
    have hs_icc := Ioo_subset_Icc_self hs
    let F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
      ∑ j : Fin d, A s x i j * partialDeriv j (u s) x
    have hF_prop := fun i ↦ flux_contDiff_one_and_decay hMA hC i (hA_cd s hs_icc i)
      (hsol.contDiff_u s hs_icc) (fun j x ↦ hAbd s hs_icc i j x)
      (fun x ↦ ⟨(hbd s hs_icc x).2.2.1, fun a j ↦ (hbd s hs_icc x).2.2.2 a j⟩)
    have hibp : ∫ x, u s x * ut s x =
        -∫ x, ∑ i : Fin d, ∑ j : Fin d,
          A s x i j * partialDeriv i (u s) x * partialDeriv j (u s) x := by
      have heq_ut : (fun x ↦ u s x * ut s x) =
          fun x ↦ u s x * ∑ i : Fin d, partialDeriv i (F i) x :=
        funext fun x ↦ by rw [hsol.ut_eq_div s hs x]
      rw [heq_ut, integral_mul_sum_partialDeriv_eq_neg hC (hsol.contDiff_u s hs_icc)
        (fun x ↦ ⟨(hbd s hs_icc x).1, (hbd s hs_icc x).2.2.1⟩) hF_prop]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hquad : lam * ∫ x, ∑ i : Fin d, (partialDeriv i (u s) x) ^ 2 ≤
        ∫ x, ∑ i : Fin d, ∑ j : Fin d,
          A s x i j * partialDeriv i (u s) x * partialDeriv j (u s) x := by
      rw [← integral_const_mul]
      have hint_l := (integrable_sum_sq_of_decay Finset.univ hC (fun i _ ↦ hdu_cont i s hs_icc)
        (fun i _ x ↦ (hbd s hs_icc x).2.2.1 i)).const_mul lam
      have hint_r := integrable_sum_matrix_mul_of_decay hMA hC
        (fun i j ↦ (hA_cd s hs_icc i j).continuous)
        (fun i ↦ hdu_cont i s hs_icc) (fun j ↦ hdu_cont j s hs_icc)
        (fun i j x ↦ (hAbd s hs_icc i j x).1)
        (fun i x ↦ (hbd s hs_icc x).2.2.1 i) (fun j x ↦ (hbd s hs_icc x).2.2.1 j)
      exact integral_mono hint_l hint_r fun x ↦
        diffusion_sum_partial_ge (hA_ell s hs_icc x) (fun i ↦ partialDeriv i (u s) x)
    rw [hibp]; dsimp only [D]; linarith
  have hgron := gronwall_energy_le_of_hasDerivAt (t₀ := t₀) (t₁ := t₁) (C := 0) le_rfl
    hE.1 hE.2.2 (hE.2.1.intervalIntegrable_of_Icc ht.le)
    (hD_cont.intervalIntegrable_of_Icc ht.le) intervalIntegrable_const
    (fun s _ ↦ mul_nonneg (mul_nonneg zero_le_two hlam.le)
      (integral_nonneg fun x ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
    (fun _ _ ↦ le_rfl) hineq htmem
  simp only [zero_mul, Real.exp_zero, one_mul, intervalIntegral.integral_zero, add_zero,
    D, intervalIntegral.integral_const_mul] at hgron
  exact hgron

/-- Two-solution `L²` + `L²(H¹)` difference estimate with arbitrary initial data and diffusions
satisfying `|A₁ - A₂| ≤ Δ`. -/
public theorem l2_diff_le {d : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {A₁ A₂ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (hA₁_ell : ∀ s ∈ Icc t₀ t₁, ∀ x (ξ : EuclideanSpace ℝ (Fin d)),
      lam * ‖ξ‖ ^ 2 ≤ inner ℝ ξ ((A₁ s x).toEuclideanLin ξ))
    (hA₁_cd : ∀ s ∈ Icc t₀ t₁, ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ A₁ s x i j))
    (hA₂_cd : ∀ s ∈ Icc t₀ t₁, ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ A₂ s x i j))
    (hA₁_bd : ∃ M ≥ 0, ∀ s ∈ Icc t₀ t₁, ∀ i j : Fin d, ∀ x,
      |A₁ s x i j| ≤ M ∧ ∀ a : Fin d, |partialDeriv a (fun w ↦ A₁ s w i j) x| ≤ M)
    (hA₂_bd : ∃ M ≥ 0, ∀ s ∈ Icc t₀ t₁, ∀ i j : Fin d, ∀ x,
      |A₂ s x i j| ≤ M ∧ ∀ a : Fin d, |partialDeriv a (fun w ↦ A₂ s w i j) x| ≤ M)
    {u₁ ut₁ u₂ ut₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol₁ : IsDecayingParabolicDivSolution A₁ t₀ t₁ u₁ ut₁)
    (hsol₂ : IsDecayingParabolicDivSolution A₂ t₀ t₁ u₂ ut₂)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hAdiff : ∀ s ∈ Icc t₀ t₁, ∀ i j : Fin d, ∀ x, |A₁ s x i j - A₂ s x i j| ≤ Δ)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    (∫ x, (u₁ t x - u₂ t x) ^ 2) +
      lam * ∫ s in t₀..t, ∫ x, ∑ i : Fin d,
        (partialDeriv i (u₁ s) x - partialDeriv i (u₂ s) x) ^ 2 ≤
      (∫ x, (u₁ t₀ x - u₂ t₀ x) ^ 2) +
        ((d : ℝ) ^ 2 * Δ ^ 2 / lam) *
          ∫ s in t₀..t, ∫ x, ∑ j : Fin d, (partialDeriv j (u₂ s) x) ^ 2 := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := hsol₁.exists_decay_bound
  obtain ⟨C₂, hC₂, hbd₂⟩ := hsol₂.exists_decay_bound
  obtain ⟨M₁, hM₁, hAbd₁⟩ := hA₁_bd
  obtain ⟨M₂, hM₂, hAbd₂⟩ := hA₂_bd
  set C := C₁ + C₂
  have hC : 0 ≤ C := add_nonneg hC₁ hC₂
  have hdu₁_cont : ∀ i : Fin d, ∀ s ∈ Icc t₀ t₁, Continuous (partialDeriv i (u₁ s)) := fun i s hs ↦
    continuous_partialDeriv_of_contDiff (by simp) i (hsol₁.contDiff_u s hs)
  have hdu₂_cont : ∀ i : Fin d, ∀ s ∈ Icc t₀ t₁, Continuous (partialDeriv i (u₂ s)) := fun i s hs ↦
    continuous_partialDeriv_of_contDiff (by simp) i (hsol₂.contDiff_u s hs)
  let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦ u₁ s x - u₂ s x
  let wt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦ ut₁ s x - ut₂ s x
  have hbw : ∀ s ∈ Icc t₀ t₁, ∀ x,
      |w s x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      |wt s x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      (∀ i, |partialDeriv i (u₁ s) x - partialDeriv i (u₂ s) x| ≤
        C * japaneseBracket x ^ (-((d : ℝ) + 3))) := fun s hs x ↦
    ⟨(abs_sub _ _).trans (by linarith [(hbd₁ s hs x).1, (hbd₂ s hs x).1]),
     (abs_sub _ _).trans (by linarith [(hbd₁ s hs x).2.1, (hbd₂ s hs x).2.1]),
     fun i ↦ (abs_sub _ _).trans (by linarith [(hbd₁ s hs x).2.2.1 i, (hbd₂ s hs x).2.2.1 i])⟩
  have hE := continuousOn_and_hasDerivAt_integral_sq_of_decay_Icc ht (w := w) (wt := wt) hC
    (fun s hs ↦ (hsol₁.contDiff_u s hs).continuous.sub (hsol₂.contDiff_u s hs).continuous)
    (fun s hs ↦ (hsol₁.continuous_ut s hs).sub (hsol₂.continuous_ut s hs))
    (fun x ↦ (hsol₁.continuousOn_u x).sub (hsol₂.continuousOn_u x))
    (fun x ↦ (hsol₁.continuousOn_ut x).sub (hsol₂.continuousOn_ut x))
    (fun x s hs ↦ (hsol₁.hasDerivAt_u x s hs).sub (hsol₂.hasDerivAt_u x s hs))
    (fun s hs x ↦ ⟨(hbw s hs x).1, (hbw s hs x).2.1⟩)
  let D : ℝ → ℝ := fun s ↦ lam * ∫ x, ∑ i : Fin d,
    (partialDeriv i (u₁ s) x - partialDeriv i (u₂ s) x) ^ 2
  let R : ℝ → ℝ := fun s ↦ ((d : ℝ) ^ 2 * Δ ^ 2 / lam) *
    ∫ x, ∑ j : Fin d, (partialDeriv j (u₂ s) x) ^ 2
  have hD_cont : ContinuousOn D (Icc t₀ t₁) := continuousOn_integral_sum_sq_of_decay_Icc ht
    Finset.univ hC (fun i _ s hs ↦ (hdu₁_cont i s hs).sub (hdu₂_cont i s hs))
    (fun i _ x ↦ (hsol₁.continuousOn_partialDeriv_u i x).sub
      (hsol₂.continuousOn_partialDeriv_u i x)) (fun i _ s hs x ↦ (hbw s hs x).2.2 i)
  have hR_cont : ContinuousOn R (Icc t₀ t₁) := continuousOn_integral_sum_sq_of_decay_Icc ht
    Finset.univ hC₂ (fun j _ s hs ↦ hdu₂_cont j s hs)
    (fun j _ ↦ hsol₂.continuousOn_partialDeriv_u j) (fun j _ s hs x ↦ (hbd₂ s hs x).2.2.1 j)
  have hineq : ∀ s ∈ Ioo t₀ t₁,
      (2 * ∫ x, w s x * wt s x) + D s ≤ 0 * (∫ x, (w s x) ^ 2) + R s := fun s hs ↦ by
    have hs_icc := Ioo_subset_Icc_self hs
    let F₁ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
      ∑ j : Fin d, A₁ s x i j * partialDeriv j (u₁ s) x
    let F₂ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
      ∑ j : Fin d, A₂ s x i j * partialDeriv j (u₂ s) x
    let F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ F₁ i x - F₂ i x
    have hF1_prop := fun i ↦ flux_contDiff_one_and_decay hM₁ hC₁ i (hA₁_cd s hs_icc i)
      (hsol₁.contDiff_u s hs_icc) (fun j x ↦ hAbd₁ s hs_icc i j x)
      (fun x ↦ ⟨(hbd₁ s hs_icc x).2.2.1, fun a j ↦ (hbd₁ s hs_icc x).2.2.2 a j⟩)
    have hF2_prop := fun i ↦ flux_contDiff_one_and_decay hM₂ hC₂ i (hA₂_cd s hs_icc i)
      (hsol₂.contDiff_u s hs_icc) (fun j x ↦ hAbd₂ s hs_icc i j x)
      (fun x ↦ ⟨(hbd₂ s hs_icc x).2.2.1, fun a j ↦ (hbd₂ s hs_icc x).2.2.2 a j⟩)
    have hF_prop := fun i ↦ sub_contDiff_one_and_decay (hF1_prop i) (hF2_prop i)
    have hw_cd : ContDiff ℝ 2 (w s) :=
      (hsol₁.contDiff_u s hs_icc).sub (hsol₂.contDiff_u s hs_icc)
    have hpdw : ∀ i x, partialDeriv i (w s) x =
        partialDeriv i (u₁ s) x - partialDeriv i (u₂ s) x := fun i x ↦
      partialDeriv_sub i ((hsol₁.contDiff_u s hs_icc).differentiable (by simp) x)
        ((hsol₂.contDiff_u s hs_icc).differentiable (by simp) x)
    have hibp : ∫ x, w s x * wt s x =
        -∫ x, (∑ i : Fin d, ∑ j : Fin d, A₁ s x i j * (partialDeriv i (u₁ s) x -
            partialDeriv i (u₂ s) x) * (partialDeriv j (u₁ s) x - partialDeriv j (u₂ s) x) +
          ∑ i : Fin d, ∑ j : Fin d, (A₁ s x i j - A₂ s x i j) *
            (partialDeriv i (u₁ s) x - partialDeriv i (u₂ s) x) *
            partialDeriv j (u₂ s) x) := by
      have heq_wt : (fun x ↦ w s x * wt s x) =
          fun x ↦ w s x * ∑ i : Fin d, partialDeriv i (F i) x := funext fun x ↦ by
        congr 1; dsimp only [wt]
        rw [hsol₁.ut_eq_div s hs x, hsol₂.ut_eq_div s hs x, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (partialDeriv_sub i
          ((hF1_prop i).1.differentiable one_ne_zero x)
          ((hF2_prop i).1.differentiable one_ne_zero x)).symm
      rw [heq_wt, integral_mul_sum_partialDeriv_eq_neg hC hw_cd
        (fun x ↦ ⟨(hbw s hs_icc x).1, fun i ↦ by rw [hpdw i x]; exact (hbw s hs_icc x).2.2 i⟩)
        hF_prop]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hpdw i x]
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hpt : ∀ x,
        -2 * (∑ i : Fin d, ∑ j : Fin d, A₁ s x i j * (partialDeriv i (u₁ s) x -
            partialDeriv i (u₂ s) x) * (partialDeriv j (u₁ s) x - partialDeriv j (u₂ s) x) +
          ∑ i : Fin d, ∑ j : Fin d, (A₁ s x i j - A₂ s x i j) *
            (partialDeriv i (u₁ s) x - partialDeriv i (u₂ s) x) * partialDeriv j (u₂ s) x) +
        lam * ∑ i : Fin d, (partialDeriv i (u₁ s) x - partialDeriv i (u₂ s) x) ^ 2 ≤
        ((d : ℝ) ^ 2 * Δ ^ 2 / lam) * ∑ j : Fin d, (partialDeriv j (u₂ s) x) ^ 2 := fun x ↦ by
      have h1 := diffusion_sum_partial_ge (hA₁_ell s hs_icc x)
        (fun i ↦ partialDeriv i (u₁ s) x - partialDeriv i (u₂ s) x)
      have h2 := two_mul_abs_sum_mul_le (c := fun i j ↦ A₁ s x i j - A₂ s x i j)
        (a := fun i ↦ partialDeriv i (u₁ s) x - partialDeriv i (u₂ s) x)
        (b := fun j ↦ partialDeriv j (u₂ s) x) hΔ hlam (fun i j ↦ hAdiff s hs_icc i j x)
      linarith [neg_abs_le (∑ i : Fin d, ∑ j : Fin d, (A₁ s x i j - A₂ s x i j) *
        (partialDeriv i (u₁ s) x - partialDeriv i (u₂ s) x) * partialDeriv j (u₂ s) x)]
    have hint_A : Integrable (fun x ↦
        ∑ i : Fin d, ∑ j : Fin d, A₁ s x i j * (partialDeriv i (u₁ s) x -
            partialDeriv i (u₂ s) x) * (partialDeriv j (u₁ s) x - partialDeriv j (u₂ s) x) +
          ∑ i : Fin d, ∑ j : Fin d, (A₁ s x i j - A₂ s x i j) *
            (partialDeriv i (u₁ s) x - partialDeriv i (u₂ s) x) * partialDeriv j (u₂ s) x)
        volume :=
      (integrable_sum_matrix_mul_of_decay hM₁ hC (fun i j ↦ (hA₁_cd s hs_icc i j).continuous)
        (fun i ↦ (hdu₁_cont i s hs_icc).sub (hdu₂_cont i s hs_icc))
        (fun j ↦ (hdu₁_cont j s hs_icc).sub (hdu₂_cont j s hs_icc))
        (fun i j x ↦ (hAbd₁ s hs_icc i j x).1)
        (fun i x ↦ (hbw s hs_icc x).2.2 i) (fun j x ↦ (hbw s hs_icc x).2.2 j)).add
      (integrable_sum_matrix_mul_of_decay hΔ hC
        (fun i j ↦ (hA₁_cd s hs_icc i j).continuous.sub (hA₂_cd s hs_icc i j).continuous)
        (fun i ↦ (hdu₁_cont i s hs_icc).sub (hdu₂_cont i s hs_icc))
        (fun j ↦ hdu₂_cont j s hs_icc) (fun i j x ↦ hAdiff s hs_icc i j x)
        (fun i x ↦ (hbw s hs_icc x).2.2 i)
        (fun j x ↦ ((hbd₂ s hs_icc x).2.2.1 j).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hC₁) (Real.rpow_nonneg (japaneseBracket_nonneg x) _))))
    have hint_D : Integrable (fun x ↦ lam * ∑ i : Fin d,
        (partialDeriv i (u₁ s) x - partialDeriv i (u₂ s) x) ^ 2) volume :=
      (integrable_sum_sq_of_decay Finset.univ hC
        (fun i _ ↦ (hdu₁_cont i s hs_icc).sub (hdu₂_cont i s hs_icc))
        (fun i _ x ↦ (hbw s hs_icc x).2.2 i)).const_mul lam
    have hint_R : Integrable (fun x ↦ ((d : ℝ) ^ 2 * Δ ^ 2 / lam) *
        ∑ j : Fin d, (partialDeriv j (u₂ s) x) ^ 2) volume :=
      (integrable_sum_sq_of_decay Finset.univ hC₂ (fun j _ ↦ hdu₂_cont j s hs_icc)
        (fun j _ x ↦ (hbd₂ s hs_icc x).2.2.1 j)).const_mul _
    have hint_le := integral_mono ((hint_A.const_mul (-2)).add hint_D) hint_R hpt
    simp only [Pi.add_apply] at hint_le
    rw [integral_add (hint_A.const_mul (-2)) hint_D, integral_const_mul, integral_const_mul,
      integral_const_mul] at hint_le
    rw [hibp]; dsimp only [D, R]; linarith
  have hgron := gronwall_energy_le_of_hasDerivAt (t₀ := t₀) (t₁ := t₁) (C := 0) le_rfl
    hE.1 hE.2.2 (hE.2.1.intervalIntegrable_of_Icc ht.le)
    (hD_cont.intervalIntegrable_of_Icc ht.le) (hR_cont.intervalIntegrable_of_Icc ht.le)
    (fun s _ ↦ mul_nonneg hlam.le
      (integral_nonneg fun x ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
    (fun s _ ↦ mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hlam.le)
      (integral_nonneg fun x ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)) hineq htmem
  simp only [zero_mul, Real.exp_zero, one_mul, w, D, R,
    intervalIntegral.integral_const_mul] at hgron
  exact hgron

end L2Energy

/-! ### H¹ energy and difference estimates -/

section H1Energy

/-- `H¹` + `L²(H²)` energy estimate for a classical rapidly decaying `H¹` solution of
`∂_t u = div(A(t, ·) ∇u)` on `[t₀, t₁] × ℝ^d`, with exponential Gronwall factor
`exp((d³ * C_A² / lam) * (t - t₀))`. -/
public theorem h1_energy_le {d : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam C_A : ℝ} (hlam : 0 < lam) (hCA : 0 ≤ C_A)
    (hA_ell : ∀ s ∈ Icc t₀ t₁, ∀ x (ξ : EuclideanSpace ℝ (Fin d)),
      lam * ‖ξ‖ ^ 2 ≤ inner ℝ ξ ((A s x).toEuclideanLin ξ))
    (hA_cd : ∀ s ∈ Icc t₀ t₁, ∀ i j : Fin d, ContDiff ℝ 2 (fun x ↦ A s x i j))
    (hA_d1 : ∀ s ∈ Icc t₀ t₁, ∀ k i j : Fin d, ∀ x,
      |partialDeriv k (fun w ↦ A s w i j) x| ≤ C_A)
    (hA_bd : ∃ M ≥ 0, ∀ s ∈ Icc t₀ t₁, ∀ i j : Fin d, ∀ x,
      |A s x i j| ≤ M ∧ ∀ a b : Fin d, |partialDeriv a (partialDeriv b (fun w ↦ A s w i j)) x| ≤ M)
    {u ut : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {dkt : Fin d → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsH1DecayingParabolicDivSolution A t₀ t₁ u ut dkt)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    (∫ x, ∑ k : Fin d, (partialDeriv k (u t) x) ^ 2) +
      lam * ∫ s in t₀..t, ∫ x, ∑ k : Fin d, ∑ i : Fin d,
        (partialDeriv i (partialDeriv k (u s)) x) ^ 2 ≤
      Real.exp (((d : ℝ) ^ 3 * C_A ^ 2 / lam) * (t - t₀)) *
        ∫ x, ∑ k : Fin d, (partialDeriv k (u t₀) x) ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := hsol.exists_h1_decay_bound
  obtain ⟨M_A, hMA, hAbd⟩ := hA_bd
  set M_flux := max M_A C_A
  have hMflux : 0 ≤ M_flux := le_trans hMA (le_max_left _ _)
  have hdu_cont : ∀ k : Fin d, ∀ s ∈ Icc t₀ t₁, Continuous (partialDeriv k (u s)) := fun k s hs ↦
    continuous_partialDeriv_of_contDiff (by simp) k (hsol.contDiff_u s hs)
  have hddu_cont : ∀ i k : Fin d, ∀ s ∈ Icc t₀ t₁,
      Continuous (partialDeriv i (partialDeriv k (u s))) := fun i k s hs ↦
    continuous_partialDeriv_of_contDiff (by simp) i (hsol.contDiff_partialDeriv_u k s hs)
  have hEk : ∀ k : Fin d,
      ContinuousOn (fun s ↦ ∫ x, (partialDeriv k (u s) x) ^ 2) (Icc t₀ t₁) ∧
      ContinuousOn (fun s ↦ 2 * ∫ x, partialDeriv k (u s) x * dkt k s x) (Icc t₀ t₁) ∧
      ∀ s ∈ Ioo t₀ t₁, HasDerivAt (fun τ ↦ ∫ x, (partialDeriv k (u τ) x) ^ 2)
        (2 * ∫ x, partialDeriv k (u s) x * dkt k s x) s := fun k ↦
    continuousOn_and_hasDerivAt_integral_sq_of_decay_Icc ht hC
      (hdu_cont k) (hsol.continuous_dkt k) (hsol.continuousOn_partialDeriv_u k)
      (hsol.continuousOn_dkt k) (hsol.hasDerivAt_partialDeriv_u k)
      (fun s hs x ↦ ⟨(hbd s hs x).2.2.1 k, (hbd s hs x).2.2.2.1 k⟩)
  let E : ℝ → ℝ := fun s ↦ ∑ k : Fin d, ∫ x, (partialDeriv k (u s) x) ^ 2
  let E' : ℝ → ℝ := fun s ↦ ∑ k : Fin d, 2 * ∫ x, partialDeriv k (u s) x * dkt k s x
  let D : ℝ → ℝ := fun s ↦ lam * ∫ x, ∑ k : Fin d, ∑ i : Fin d,
    (partialDeriv i (partialDeriv k (u s)) x) ^ 2
  have hE_eq : ∀ s ∈ Icc t₀ t₁, E s = ∫ x, ∑ k : Fin d, (partialDeriv k (u s) x) ^ 2 :=
    fun s hs ↦ (integral_finsetSum _ fun k _ ↦
      integrable_sq_of_decay hC (hdu_cont k s hs) (fun x ↦ (hbd s hs x).2.2.1 k)).symm
  have hE_cont : ContinuousOn E (Icc t₀ t₁) := continuousOn_finsetSum _ fun k _ ↦ (hEk k).1
  have hE'_cont : ContinuousOn E' (Icc t₀ t₁) := continuousOn_finsetSum _ fun k _ ↦ (hEk k).2.1
  have hE_deriv : ∀ s ∈ Ioo t₀ t₁, HasDerivAt E (E' s) s := fun s hs ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hEk k).2.2 s hs
  have hD_cont : ContinuousOn D (Icc t₀ t₁) :=
    continuousOn_integral_double_sum_sq_of_decay_Icc ht Finset.univ Finset.univ hC
      (fun k _ i _ s hs ↦ hddu_cont i k s hs)
      (fun k _ i _ ↦ hsol.continuousOn_partialDeriv_partialDeriv_u i k)
      (fun k _ i _ s hs x ↦ (hbd s hs x).2.2.2.2.1 i k)
  have hineq : ∀ s ∈ Ioo t₀ t₁,
      E' s + D s ≤ ((d : ℝ) ^ 3 * C_A ^ 2 / lam) * E s + 0 := fun s hs ↦ by
    have hs_icc := Ioo_subset_Icc_self hs
    let F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
      ∑ j : Fin d, A s x i j * partialDeriv j (u s) x
    have hF_prop := fun i ↦ flux_contDiff_two_and_decay hMflux hC i (hA_cd s hs_icc i)
      (fun j ↦ hsol.contDiff_partialDeriv_u j s hs_icc)
      (fun j x ↦ ⟨(hAbd s hs_icc i j x).1.trans (le_max_left _ _),
        fun a ↦ (hA_d1 s hs_icc a i j x).trans (le_max_right _ _),
        fun a b ↦ ((hAbd s hs_icc i j x).2 a b).trans (le_max_left _ _)⟩)
      (fun x ↦ ⟨(hbd s hs_icc x).2.2.1, fun a j ↦ (hbd s hs_icc x).2.2.2.2.1 a j,
        fun a b j ↦ (hbd s hs_icc x).2.2.2.2.2 a b j⟩)
    have hdk_eq : ∀ k : Fin d, ∫ x, partialDeriv k (u s) x * dkt k s x =
        -∑ i : Fin d, ∫ x, partialDeriv i (partialDeriv k (u s)) x *
          partialDeriv k (F i) x := fun k ↦ by
      have h1 : ∫ x, partialDeriv k (u s) x * dkt k s x =
          -∫ x, partialDeriv k (partialDeriv k (u s)) x * ut s x :=
        integral_mul_dkt_eq_neg k hsol.contDiff_u hsol.continuous_ut (hsol.continuous_dkt k)
          hsol.hasDerivAt_u (hsol.hasDerivAt_partialDeriv_u k)
          (fun τ hτ x ↦ ⟨(hbd τ hτ x).1, (hbd τ hτ x).2.1,
            (hbd τ hτ x).2.2.1 k, (hbd τ hτ x).2.2.2.1 k⟩)
          ((hsol.contDiff_partialDeriv_u k s hs_icc).of_le (by simp)) hC
          (fun x ↦ decay_rpow_le_bracket hC ((hbd s hs_icc x).2.2.1 k))
          (fun x ↦ decay_rpow_le_bracket hC ((hbd s hs_icc x).2.2.2.2.1 k k)) hs
      rw [h1]; congr 1
      rw [show (fun x ↦ partialDeriv k (partialDeriv k (u s)) x * ut s x) =
          fun x ↦ partialDeriv k (partialDeriv k (u s)) x * ∑ i : Fin d, partialDeriv i (F i) x
        from funext fun x ↦ by rw [hsol.ut_eq_div s hs x]]
      exact integral_partialDeriv2_mul_sum_div_eq k hC (hsol.contDiff_partialDeriv_u k s hs_icc)
        (fun x ↦ ⟨(hbd s hs_icc x).2.2.1 k, fun a ↦ (hbd s hs_icc x).2.2.2.2.1 a k⟩) hF_prop
    have hpt_k : ∀ k x,
        -2 * (∑ i : Fin d, partialDeriv i (partialDeriv k (u s)) x * partialDeriv k (F i) x) +
        lam * ∑ i : Fin d, (partialDeriv i (partialDeriv k (u s)) x) ^ 2 ≤
        ((d : ℝ) ^ 2 * C_A ^ 2 / lam) * ∑ j : Fin d, (partialDeriv j (u s) x) ^ 2 := fun k x ↦ by
      have hsum_eq : ∑ i : Fin d, partialDeriv i (partialDeriv k (u s)) x *
          partialDeriv k (F i) x =
          (∑ i : Fin d, ∑ j : Fin d, A s x i j * partialDeriv i (partialDeriv k (u s)) x *
            partialDeriv j (partialDeriv k (u s)) x) +
          (∑ i : Fin d, ∑ j : Fin d, partialDeriv k (fun w ↦ A s w i j) x *
            partialDeriv i (partialDeriv k (u s)) x * partialDeriv j (u s) x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [partialDeriv_flux_eq i k x (hA_cd s hs_icc i) (hsol.contDiff_u s hs_icc)
          (fun j ↦ hsol.contDiff_partialDeriv_u j s hs_icc), Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_eq]
      have h1 := diffusion_sum_partial_ge (hA_ell s hs_icc x)
        (fun i ↦ partialDeriv i (partialDeriv k (u s)) x)
      have h2 := two_mul_abs_sum_mul_le (c := fun i j ↦ partialDeriv k (fun w ↦ A s w i j) x)
        (a := fun i ↦ partialDeriv i (partialDeriv k (u s)) x)
        (b := fun j ↦ partialDeriv j (u s) x) hCA hlam (fun i j ↦ hA_d1 s hs_icc k i j x)
      linarith [neg_abs_le (∑ i : Fin d, ∑ j : Fin d, partialDeriv k (fun w ↦ A s w i j) x *
        partialDeriv i (partialDeriv k (u s)) x * partialDeriv j (u s) x)]
    have hint_kF : ∀ k i, Integrable
        (fun x ↦ partialDeriv i (partialDeriv k (u s)) x * partialDeriv k (F i) x) volume :=
      fun k i ↦ by
        obtain ⟨hF_cd, _, _, hbF⟩ := hF_prop i
        exact integrable_mul_of_decay hC (hddu_cont i k s hs_icc)
          (continuous_partialDeriv_of_contDiff (by simp) k hF_cd)
          (fun x ↦ (hbd s hs_icc x).2.2.2.2.1 i k) (fun x ↦ (hbF x).2.1 k)
    have hint_D_k : ∀ k, Integrable (fun x ↦
        lam * ∑ i : Fin d, (partialDeriv i (partialDeriv k (u s)) x) ^ 2) volume := fun k ↦
      (integrable_sum_sq_of_decay Finset.univ hC (fun i _ ↦ hddu_cont i k s hs_icc)
        (fun i _ x ↦ (hbd s hs_icc x).2.2.2.2.1 i k)).const_mul lam
    have hint_E := integrable_sum_sq_of_decay Finset.univ hC (fun j _ ↦ hdu_cont j s hs_icc)
      (fun j _ x ↦ (hbd s hs_icc x).2.2.1 j)
    have hsum_k : ∀ k : Fin d,
        2 * (∫ x, partialDeriv k (u s) x * dkt k s x) +
        lam * (∫ x, ∑ i : Fin d, (partialDeriv i (partialDeriv k (u s)) x) ^ 2) ≤
        ((d : ℝ) ^ 2 * C_A ^ 2 / lam) * E s := fun k ↦ by
      have h1 := integral_mono
        (((integrable_finsetSum _ fun i _ ↦ hint_kF k i).const_mul (-2)).add (hint_D_k k))
        (hint_E.const_mul ((d : ℝ) ^ 2 * C_A ^ 2 / lam)) (hpt_k k)
      simp only [Pi.add_apply] at h1
      rw [integral_add ((integrable_finsetSum _ fun i _ ↦ hint_kF k i).const_mul (-2))
          (hint_D_k k), integral_const_mul, integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun i _ ↦ hint_kF k i, ← hE_eq s hs_icc] at h1
      rw [hdk_eq k]; linarith
    have htot := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hsum_k k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
    have hD_eq : D s = lam * ∑ k : Fin d,
        ∫ x, ∑ i : Fin d, (partialDeriv i (partialDeriv k (u s)) x) ^ 2 := by
      dsimp only [D]; congr 1
      exact integral_finsetSum _ fun k _ ↦
        integrable_sum_sq_of_decay Finset.univ hC (fun i _ ↦ hddu_cont i k s hs_icc)
          (fun i _ x ↦ (hbd s hs_icc x).2.2.2.2.1 i k)
    rw [show (d : ℝ) * ((d : ℝ) ^ 2 * C_A ^ 2 / lam * E s) =
      ((d : ℝ) ^ 3 * C_A ^ 2 / lam) * E s by ring] at htot
    rw [hD_eq]; dsimp only [E']; rw [← Finset.mul_sum]; linarith
  have hC_nn : 0 ≤ (d : ℝ) ^ 3 * C_A ^ 2 / lam :=
    div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg d) 3) (sq_nonneg C_A)) hlam.le
  have hgron := gronwall_energy_le_of_hasDerivAt (t₀ := t₀) (t₁ := t₁) hC_nn
    hE_cont hE_deriv (hE'_cont.intervalIntegrable_of_Icc ht.le)
    (hD_cont.intervalIntegrable_of_Icc ht.le) intervalIntegrable_const
    (fun s _ ↦ mul_nonneg hlam.le
      (integral_nonneg fun x ↦ Finset.sum_nonneg fun k _ ↦
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
    (fun _ _ ↦ le_rfl) hineq htmem
  rw [hE_eq t htmem, hE_eq t₀ (left_mem_Icc.2 ht.le), intervalIntegral.integral_zero,
    add_zero] at hgron
  simpa only [D, intervalIntegral.integral_const_mul] using hgron

/-- Two-solution `H¹` + `L²(H²)` difference estimate with arbitrary initial data and diffusions
satisfying `|A₁ - A₂| ≤ Δ₀` and `|∂_k A₁ - ∂_k A₂| ≤ Δ₁`. -/
public theorem h1_diff_le {d : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {A₁ A₂ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam C_A : ℝ} (hlam : 0 < lam) (hCA : 0 ≤ C_A)
    (hA₁_ell : ∀ s ∈ Icc t₀ t₁, ∀ x (ξ : EuclideanSpace ℝ (Fin d)),
      lam * ‖ξ‖ ^ 2 ≤ inner ℝ ξ ((A₁ s x).toEuclideanLin ξ))
    (hA₁_cd : ∀ s ∈ Icc t₀ t₁, ∀ i j : Fin d, ContDiff ℝ 2 (fun x ↦ A₁ s x i j))
    (hA₂_cd : ∀ s ∈ Icc t₀ t₁, ∀ i j : Fin d, ContDiff ℝ 2 (fun x ↦ A₂ s x i j))
    (hA₁_d1 : ∀ s ∈ Icc t₀ t₁, ∀ k i j : Fin d, ∀ x,
      |partialDeriv k (fun w ↦ A₁ s w i j) x| ≤ C_A)
    (hA₁_bd : ∃ M ≥ 0, ∀ s ∈ Icc t₀ t₁, ∀ i j : Fin d, ∀ x,
      |A₁ s x i j| ≤ M ∧ ∀ a b : Fin d,
        |partialDeriv a (partialDeriv b (fun w ↦ A₁ s w i j)) x| ≤ M)
    (hA₂_bd : ∃ M ≥ 0, ∀ s ∈ Icc t₀ t₁, ∀ i j : Fin d, ∀ x,
      |A₂ s x i j| ≤ M ∧ ∀ a : Fin d, |partialDeriv a (fun w ↦ A₂ s w i j) x| ≤ M ∧
        ∀ b : Fin d, |partialDeriv a (partialDeriv b (fun w ↦ A₂ s w i j)) x| ≤ M)
    {u₁ ut₁ u₂ ut₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {dkt₁ dkt₂ : Fin d → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol₁ : IsH1DecayingParabolicDivSolution A₁ t₀ t₁ u₁ ut₁ dkt₁)
    (hsol₂ : IsH1DecayingParabolicDivSolution A₂ t₀ t₁ u₂ ut₂ dkt₂)
    {Δ₀ Δ₁ : ℝ} (hΔ₀ : 0 ≤ Δ₀) (hΔ₁ : 0 ≤ Δ₁)
    (hAdiff0 : ∀ s ∈ Icc t₀ t₁, ∀ i j : Fin d, ∀ x, |A₁ s x i j - A₂ s x i j| ≤ Δ₀)
    (hAdiff1 : ∀ s ∈ Icc t₀ t₁, ∀ k i j : Fin d, ∀ x,
      |partialDeriv k (fun w ↦ A₁ s w i j) x - partialDeriv k (fun w ↦ A₂ s w i j) x| ≤ Δ₁)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    (∫ x, ∑ k : Fin d, (partialDeriv k (u₁ t) x - partialDeriv k (u₂ t) x) ^ 2) +
      lam * ∫ s in t₀..t, ∫ x, ∑ k : Fin d, ∑ i : Fin d,
        (partialDeriv i (partialDeriv k (u₁ s)) x -
          partialDeriv i (partialDeriv k (u₂ s)) x) ^ 2 ≤
      Real.exp (((3 * (d : ℝ) ^ 3 * C_A ^ 2) / lam) * (t - t₀)) *
        ((∫ x, ∑ k : Fin d, (partialDeriv k (u₁ t₀) x - partialDeriv k (u₂ t₀) x) ^ 2) +
          ((3 * (d : ℝ) ^ 2 * Δ₀ ^ 2 / lam) *
            ∫ s in t₀..t, ∫ x, ∑ k : Fin d, ∑ j : Fin d,
              (partialDeriv j (partialDeriv k (u₂ s)) x) ^ 2) +
          (3 * (d : ℝ) ^ 3 * Δ₁ ^ 2 / lam) *
            ∫ s in t₀..t, ∫ x, ∑ j : Fin d, (partialDeriv j (u₂ s) x) ^ 2) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := hsol₁.exists_h1_decay_bound
  obtain ⟨C₂, hC₂, hbd₂⟩ := hsol₂.exists_h1_decay_bound
  obtain ⟨M₁, hM₁, hAbd₁⟩ := hA₁_bd
  obtain ⟨M₂, hM₂, hAbd₂⟩ := hA₂_bd
  set M_flux₁ := max M₁ C_A
  have hMflux₁ : 0 ≤ M_flux₁ := le_trans hM₁ (le_max_left _ _)
  set C := C₁ + C₂
  have hC : 0 ≤ C := add_nonneg hC₁ hC₂
  have hdu₁_cont : ∀ k : Fin d, ∀ s ∈ Icc t₀ t₁, Continuous (partialDeriv k (u₁ s)) := fun k s hs ↦
    continuous_partialDeriv_of_contDiff (by simp) k (hsol₁.contDiff_u s hs)
  have hdu₂_cont : ∀ k : Fin d, ∀ s ∈ Icc t₀ t₁, Continuous (partialDeriv k (u₂ s)) := fun k s hs ↦
    continuous_partialDeriv_of_contDiff (by simp) k (hsol₂.contDiff_u s hs)
  have hddu₁_cont : ∀ i k : Fin d, ∀ s ∈ Icc t₀ t₁,
      Continuous (partialDeriv i (partialDeriv k (u₁ s))) := fun i k s hs ↦
    continuous_partialDeriv_of_contDiff (by simp) i (hsol₁.contDiff_partialDeriv_u k s hs)
  have hddu₂_cont : ∀ i k : Fin d, ∀ s ∈ Icc t₀ t₁,
      Continuous (partialDeriv i (partialDeriv k (u₂ s))) := fun i k s hs ↦
    continuous_partialDeriv_of_contDiff (by simp) i (hsol₂.contDiff_partialDeriv_u k s hs)
  let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦ u₁ s x - u₂ s x
  let wt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦ ut₁ s x - ut₂ s x
  let dk : Fin d → ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun k s x ↦ partialDeriv k (u₁ s) x - partialDeriv k (u₂ s) x
  let dkt : Fin d → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun k s x ↦ dkt₁ k s x - dkt₂ k s x
  have hdk_eq_pd : ∀ k s (hs : s ∈ Icc t₀ t₁) x, partialDeriv k (w s) x = dk k s x :=
    fun k s hs x ↦ partialDeriv_sub k ((hsol₁.contDiff_u s hs).differentiable (by simp) x)
      ((hsol₂.contDiff_u s hs).differentiable (by simp) x)
  have hddk_eq : ∀ i k s (hs : s ∈ Icc t₀ t₁) x, partialDeriv i (partialDeriv k (w s)) x =
      partialDeriv i (partialDeriv k (u₁ s)) x -
        partialDeriv i (partialDeriv k (u₂ s)) x := fun i k s hs x ↦ by
    rw [show partialDeriv k (w s) = fun z ↦ partialDeriv k (u₁ s) z - partialDeriv k (u₂ s) z
      from funext (hdk_eq_pd k s hs)]
    exact partialDeriv_sub i ((hsol₁.contDiff_partialDeriv_u k s hs).differentiable (by simp) x)
      ((hsol₂.contDiff_partialDeriv_u k s hs).differentiable (by simp) x)
  have hbd_w : ∀ s ∈ Icc t₀ t₁, ∀ x,
      (∀ k, |dk k s x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
      (∀ k, |dkt k s x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
      (∀ i k, |partialDeriv i (partialDeriv k (u₁ s)) x -
          partialDeriv i (partialDeriv k (u₂ s)) x| ≤
        C * japaneseBracket x ^ (-((d : ℝ) + 3))) := fun s hs x ↦
    ⟨fun k ↦ (abs_sub _ _).trans (by linarith [(hbd₁ s hs x).2.2.1 k, (hbd₂ s hs x).2.2.1 k]),
     fun k ↦ (abs_sub _ _).trans (by linarith [(hbd₁ s hs x).2.2.2.1 k, (hbd₂ s hs x).2.2.2.1 k]),
     fun i k ↦ (abs_sub _ _).trans
       (by linarith [(hbd₁ s hs x).2.2.2.2.1 i k, (hbd₂ s hs x).2.2.2.2.1 i k])⟩
  have hEk : ∀ k : Fin d, ContinuousOn (fun s ↦ ∫ x, (dk k s x) ^ 2) (Icc t₀ t₁) ∧
      ContinuousOn (fun s ↦ 2 * ∫ x, dk k s x * dkt k s x) (Icc t₀ t₁) ∧
      ∀ s ∈ Ioo t₀ t₁, HasDerivAt (fun τ ↦ ∫ x, (dk k τ x) ^ 2)
        (2 * ∫ x, dk k s x * dkt k s x) s := fun k ↦
    continuousOn_and_hasDerivAt_integral_sq_of_decay_Icc ht (w := dk k) (wt := dkt k) hC
      (fun s hs ↦ (hdu₁_cont k s hs).sub (hdu₂_cont k s hs))
      (fun s hs ↦ (hsol₁.continuous_dkt k s hs).sub (hsol₂.continuous_dkt k s hs))
      (fun x ↦ (hsol₁.continuousOn_partialDeriv_u k x).sub (hsol₂.continuousOn_partialDeriv_u k x))
      (fun x ↦ (hsol₁.continuousOn_dkt k x).sub (hsol₂.continuousOn_dkt k x))
      (fun x s hs ↦ (hsol₁.hasDerivAt_partialDeriv_u k x s hs).sub
        (hsol₂.hasDerivAt_partialDeriv_u k x s hs))
      (fun s hs x ↦ ⟨(hbd_w s hs x).1 k, (hbd_w s hs x).2.1 k⟩)
  let E : ℝ → ℝ := fun s ↦ ∑ k : Fin d, ∫ x, (dk k s x) ^ 2
  let E' : ℝ → ℝ := fun s ↦ ∑ k : Fin d, 2 * ∫ x, dk k s x * dkt k s x
  let D : ℝ → ℝ := fun s ↦ lam * ∫ x, ∑ k : Fin d, ∑ i : Fin d,
    (partialDeriv i (partialDeriv k (u₁ s)) x - partialDeriv i (partialDeriv k (u₂ s)) x) ^ 2
  let R1 : ℝ → ℝ := fun s ↦ (3 * (d : ℝ) ^ 2 * Δ₀ ^ 2 / lam) *
    ∫ x, ∑ k : Fin d, ∑ j : Fin d, (partialDeriv j (partialDeriv k (u₂ s)) x) ^ 2
  let R2 : ℝ → ℝ := fun s ↦ (3 * (d : ℝ) ^ 3 * Δ₁ ^ 2 / lam) *
    ∫ x, ∑ j : Fin d, (partialDeriv j (u₂ s) x) ^ 2
  let R : ℝ → ℝ := fun s ↦ R1 s + R2 s
  have hE_eq : ∀ s ∈ Icc t₀ t₁, E s = ∫ x, ∑ k : Fin d, (dk k s x) ^ 2 := fun s hs ↦
    (integral_finsetSum _ fun k _ ↦ integrable_sq_of_decay hC
      ((hdu₁_cont k s hs).sub (hdu₂_cont k s hs)) (fun x ↦ (hbd_w s hs x).1 k)).symm
  have hD_cont : ContinuousOn D (Icc t₀ t₁) :=
    continuousOn_integral_double_sum_sq_of_decay_Icc ht Finset.univ Finset.univ hC
      (fun k _ i _ s hs ↦ (hddu₁_cont i k s hs).sub (hddu₂_cont i k s hs))
      (fun k _ i _ x ↦ (hsol₁.continuousOn_partialDeriv_partialDeriv_u i k x).sub
        (hsol₂.continuousOn_partialDeriv_partialDeriv_u i k x))
      (fun k _ i _ s hs x ↦ (hbd_w s hs x).2.2 i k)
  have hR1_cont : ContinuousOn R1 (Icc t₀ t₁) :=
    continuousOn_integral_double_sum_sq_of_decay_Icc ht Finset.univ Finset.univ hC₂
      (fun k _ j _ s hs ↦ hddu₂_cont j k s hs)
      (fun k _ j _ ↦ hsol₂.continuousOn_partialDeriv_partialDeriv_u j k)
      (fun k _ j _ s hs x ↦ (hbd₂ s hs x).2.2.2.2.1 j k)
  have hR2_cont : ContinuousOn R2 (Icc t₀ t₁) :=
    continuousOn_integral_sum_sq_of_decay_Icc ht Finset.univ hC₂
      (fun j _ s hs ↦ hdu₂_cont j s hs) (fun j _ ↦ hsol₂.continuousOn_partialDeriv_u j)
      (fun j _ s hs x ↦ (hbd₂ s hs x).2.2.1 j)
  have hineq : ∀ s ∈ Ioo t₀ t₁,
      E' s + D s ≤ ((3 * (d : ℝ) ^ 3 * C_A ^ 2) / lam) * E s + R s := fun s hs ↦ by
    have hs_icc := Ioo_subset_Icc_self hs
    let F₁ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
      ∑ j : Fin d, A₁ s x i j * partialDeriv j (u₁ s) x
    let F₂ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
      ∑ j : Fin d, A₂ s x i j * partialDeriv j (u₂ s) x
    let F : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ F₁ i x - F₂ i x
    have hF1_prop := fun i ↦ flux_contDiff_two_and_decay hMflux₁ hC₁ i (hA₁_cd s hs_icc i)
      (fun j ↦ hsol₁.contDiff_partialDeriv_u j s hs_icc)
      (fun j x ↦ ⟨(hAbd₁ s hs_icc i j x).1.trans (le_max_left _ _),
        fun a ↦ (hA₁_d1 s hs_icc a i j x).trans (le_max_right _ _),
        fun a b ↦ ((hAbd₁ s hs_icc i j x).2 a b).trans (le_max_left _ _)⟩)
      (fun x ↦ ⟨(hbd₁ s hs_icc x).2.2.1, fun a j ↦ (hbd₁ s hs_icc x).2.2.2.2.1 a j,
        fun a b j ↦ (hbd₁ s hs_icc x).2.2.2.2.2 a b j⟩)
    have hF2_prop := fun i ↦ flux_contDiff_two_and_decay hM₂ hC₂ i (hA₂_cd s hs_icc i)
      (fun j ↦ hsol₂.contDiff_partialDeriv_u j s hs_icc)
      (fun j x ↦ ⟨(hAbd₂ s hs_icc i j x).1, fun a ↦ ((hAbd₂ s hs_icc i j x).2 a).1,
        fun a b ↦ ((hAbd₂ s hs_icc i j x).2 a).2 b⟩)
      (fun x ↦ ⟨(hbd₂ s hs_icc x).2.2.1, fun a j ↦ (hbd₂ s hs_icc x).2.2.2.2.1 a j,
        fun a b j ↦ (hbd₂ s hs_icc x).2.2.2.2.2 a b j⟩)
    have hF_prop := fun i ↦ sub_contDiff_two_and_decay (hF1_prop i) (hF2_prop i)
    have hdk_ibp : ∀ k : Fin d, ∫ x, dk k s x * dkt k s x =
        -∑ i : Fin d, ∫ x, partialDeriv i (partialDeriv k (w s)) x *
          partialDeriv k (F i) x := fun k ↦ by
      have hcd_dk : ContDiff ℝ 2 (dk k s) :=
        (hsol₁.contDiff_partialDeriv_u k s hs_icc).sub (hsol₂.contDiff_partialDeriv_u k s hs_icc)
      have hcd_pw : ContDiff ℝ 2 (partialDeriv k (w s)) := by
        rw [show partialDeriv k (w s) = dk k s from funext (hdk_eq_pd k s hs_icc)]; exact hcd_dk
      have hdk_br : ∀ x, |dk k s x| ≤ C * japaneseBracket x := fun x ↦
        decay_rpow_le_bracket hC ((hbd_w s hs_icc x).1 k)
      have hddk_br : ∀ x, |partialDeriv k (dk k s) x| ≤ C * japaneseBracket x := fun x ↦ by
        rw [partialDeriv_sub k
          ((hsol₁.contDiff_partialDeriv_u k s hs_icc).differentiable (by simp) x)
          ((hsol₂.contDiff_partialDeriv_u k s hs_icc).differentiable (by simp) x)]
        exact decay_rpow_le_bracket hC ((hbd_w s hs_icc x).2.2 k k)
      have h1 : ∫ x, dk k s x * dkt k s x =
          -∫ x, partialDeriv k (partialDeriv k (w s)) x * wt s x := by
        have hEq := integral_mul_dkt_eq_neg k (u := w) (ut := wt) (dkt_k := dkt k)
          (fun τ hτ ↦ (hsol₁.contDiff_u τ hτ).sub (hsol₂.contDiff_u τ hτ))
          (fun τ hτ ↦ (hsol₁.continuous_ut τ hτ).sub (hsol₂.continuous_ut τ hτ))
          (fun τ hτ ↦ (hsol₁.continuous_dkt k τ hτ).sub (hsol₂.continuous_dkt k τ hτ))
          (fun x τ hτ ↦ (hsol₁.hasDerivAt_u x τ hτ).sub (hsol₂.hasDerivAt_u x τ hτ))
          (fun x τ hτ ↦ ((hsol₁.hasDerivAt_partialDeriv_u k x τ hτ).sub
            (hsol₂.hasDerivAt_partialDeriv_u k x τ hτ)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Icc_mem_nhds hτ.1 hτ.2) fun r hr ↦ by
              simpa only [Pi.sub_apply] using hdk_eq_pd k r hr x))
          (fun τ hτ x ↦ ⟨(abs_sub _ _).trans (by linarith [(hbd₁ τ hτ x).1, (hbd₂ τ hτ x).1]),
            (abs_sub _ _).trans (by linarith [(hbd₁ τ hτ x).2.1, (hbd₂ τ hτ x).2.1]),
            by rw [hdk_eq_pd k τ hτ x]; exact (hbd_w τ hτ x).1 k, (hbd_w τ hτ x).2.1 k⟩)
          (hcd_dk.of_le (by simp)) hC hdk_br hddk_br hs
        simpa only [show partialDeriv k (w s) = dk k s from funext (hdk_eq_pd k s hs_icc)] using hEq
      rw [h1]; congr 1
      rw [show (fun x ↦ partialDeriv k (partialDeriv k (w s)) x * wt s x) =
          fun x ↦ partialDeriv k (partialDeriv k (w s)) x * ∑ i : Fin d, partialDeriv i (F i) x
        from funext fun x ↦ by
          congr 1; dsimp only [wt]
          rw [hsol₁.ut_eq_div s hs x, hsol₂.ut_eq_div s hs x, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (partialDeriv_sub i
            ((hF1_prop i).1.differentiable (by simp) x)
            ((hF2_prop i).1.differentiable (by simp) x)).symm]
      exact integral_partialDeriv2_mul_sum_div_eq k hC hcd_pw
        (fun x ↦ ⟨by rw [hdk_eq_pd k s hs_icc x]; exact (hbd_w s hs_icc x).1 k,
          fun a ↦ by rw [hddk_eq a k s hs_icc x]; exact (hbd_w s hs_icc x).2.2 a k⟩) hF_prop
    have hdF_expand : ∀ i k x, partialDeriv k (F i) x =
        ∑ j : Fin d, (A₁ s x i j *
            (partialDeriv j (partialDeriv k (u₁ s)) x -
              partialDeriv j (partialDeriv k (u₂ s)) x) +
          partialDeriv k (fun w ↦ A₁ s w i j) x * dk j s x +
          (A₁ s x i j - A₂ s x i j) * partialDeriv j (partialDeriv k (u₂ s)) x +
          (partialDeriv k (fun w ↦ A₁ s w i j) x -
            partialDeriv k (fun w ↦ A₂ s w i j) x) * partialDeriv j (u₂ s) x) := fun i k x ↦ by
      rw [partialDeriv_sub k ((hF1_prop i).1.differentiable (by simp) x)
        ((hF2_prop i).1.differentiable (by simp) x),
        partialDeriv_flux_eq i k x (hA₁_cd s hs_icc i) (hsol₁.contDiff_u s hs_icc)
          (fun j ↦ hsol₁.contDiff_partialDeriv_u j s hs_icc),
        partialDeriv_flux_eq i k x (hA₂_cd s hs_icc i) (hsol₂.contDiff_u s hs_icc)
          (fun j ↦ hsol₂.contDiff_partialDeriv_u j s hs_icc), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [dk]; ring
    have hpt_k : ∀ k x,
        -2 * (∑ i : Fin d, partialDeriv i (partialDeriv k (w s)) x * partialDeriv k (F i) x) +
        lam * ∑ i : Fin d, (partialDeriv i (partialDeriv k (u₁ s)) x -
            partialDeriv i (partialDeriv k (u₂ s)) x) ^ 2 ≤
        (3 * (d : ℝ) ^ 2 * C_A ^ 2 / lam) * ∑ j : Fin d, (dk j s x) ^ 2 +
        (3 * (d : ℝ) ^ 2 * Δ₀ ^ 2 / lam) *
          ∑ j : Fin d, (partialDeriv j (partialDeriv k (u₂ s)) x) ^ 2 +
        (3 * (d : ℝ) ^ 2 * Δ₁ ^ 2 / lam) *
          ∑ j : Fin d, (partialDeriv j (u₂ s) x) ^ 2 := fun k x ↦ by
      let a : Fin d → ℝ := fun i ↦
        partialDeriv i (partialDeriv k (u₁ s)) x - partialDeriv i (partialDeriv k (u₂ s)) x
      have hsum_eq : ∑ i : Fin d, partialDeriv i (partialDeriv k (w s)) x *
          partialDeriv k (F i) x =
          (∑ i : Fin d, ∑ j : Fin d, A₁ s x i j * a i * a j) +
          (∑ i : Fin d, ∑ j : Fin d,
            partialDeriv k (fun w ↦ A₁ s w i j) x * a i * dk j s x) +
          (∑ i : Fin d, ∑ j : Fin d,
            (A₁ s x i j - A₂ s x i j) * a i * partialDeriv j (partialDeriv k (u₂ s)) x) +
          (∑ i : Fin d, ∑ j : Fin d,
            (partialDeriv k (fun w ↦ A₁ s w i j) x - partialDeriv k (fun w ↦ A₂ s w i j) x) *
              a i * partialDeriv j (u₂ s) x) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hddk_eq i k s hs_icc x, hdF_expand i k x, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [a]; ring
      rw [hsum_eq]
      have hlam3 : 0 < lam / 3 := by linarith
      have h1 := diffusion_sum_partial_ge (hA₁_ell s hs_icc x) a
      have h2 := two_mul_abs_sum_mul_le (c := fun i j ↦ partialDeriv k (fun w ↦ A₁ s w i j) x)
        (a := a) (b := fun j ↦ dk j s x) hCA hlam3 (fun i j ↦ hA₁_d1 s hs_icc k i j x)
      have h3 := two_mul_abs_sum_mul_le (c := fun i j ↦ A₁ s x i j - A₂ s x i j)
        (a := a) (b := fun j ↦ partialDeriv j (partialDeriv k (u₂ s)) x) hΔ₀ hlam3
        (fun i j ↦ hAdiff0 s hs_icc i j x)
      have h4 := two_mul_abs_sum_mul_le (c := fun i j ↦
          partialDeriv k (fun w ↦ A₁ s w i j) x - partialDeriv k (fun w ↦ A₂ s w i j) x)
        (a := a) (b := fun j ↦ partialDeriv j (u₂ s) x) hΔ₁ hlam3
        (fun i j ↦ hAdiff1 s hs_icc k i j x)
      rw [show (d : ℝ) ^ 2 * C_A ^ 2 / (lam / 3) = 3 * (d : ℝ) ^ 2 * C_A ^ 2 / lam by ring] at h2
      rw [show (d : ℝ) ^ 2 * Δ₀ ^ 2 / (lam / 3) = 3 * (d : ℝ) ^ 2 * Δ₀ ^ 2 / lam by ring] at h3
      rw [show (d : ℝ) ^ 2 * Δ₁ ^ 2 / (lam / 3) = 3 * (d : ℝ) ^ 2 * Δ₁ ^ 2 / lam by ring] at h4
      linarith [neg_abs_le (∑ i : Fin d, ∑ j : Fin d,
          partialDeriv k (fun w ↦ A₁ s w i j) x * a i * dk j s x),
        neg_abs_le (∑ i : Fin d, ∑ j : Fin d,
          (A₁ s x i j - A₂ s x i j) * a i * partialDeriv j (partialDeriv k (u₂ s)) x),
        neg_abs_le (∑ i : Fin d, ∑ j : Fin d,
          (partialDeriv k (fun w ↦ A₁ s w i j) x - partialDeriv k (fun w ↦ A₂ s w i j) x) *
            a i * partialDeriv j (u₂ s) x)]
    have hint_kF : ∀ k i, Integrable
        (fun x ↦ partialDeriv i (partialDeriv k (w s)) x * partialDeriv k (F i) x) volume :=
      fun k i ↦ by
        obtain ⟨hF_cd, _, _, hbF⟩ := hF_prop i
        have hddw_c : Continuous (partialDeriv i (partialDeriv k (w s))) := by
          rw [show partialDeriv i (partialDeriv k (w s)) = fun x ↦
              partialDeriv i (partialDeriv k (u₁ s)) x -
                partialDeriv i (partialDeriv k (u₂ s)) x from funext (hddk_eq i k s hs_icc)]
          exact (hddu₁_cont i k s hs_icc).sub (hddu₂_cont i k s hs_icc)
        exact integrable_mul_of_decay hC hddw_c
          (continuous_partialDeriv_of_contDiff (by simp) k hF_cd)
          (fun x ↦ by rw [hddk_eq i k s hs_icc x]; exact (hbd_w s hs_icc x).2.2 i k)
          (fun x ↦ (hbF x).2.1 k)
    have hint_D_k : ∀ k, Integrable (fun x ↦ lam * ∑ i : Fin d,
        (partialDeriv i (partialDeriv k (u₁ s)) x -
          partialDeriv i (partialDeriv k (u₂ s)) x) ^ 2) volume := fun k ↦
      (integrable_sum_sq_of_decay Finset.univ hC
        (fun i _ ↦ (hddu₁_cont i k s hs_icc).sub (hddu₂_cont i k s hs_icc))
        (fun i _ x ↦ (hbd_w s hs_icc x).2.2 i k)).const_mul lam
    have hint_E : Integrable (fun x ↦ ∑ j : Fin d, (dk j s x) ^ 2) volume :=
      integrable_sum_sq_of_decay Finset.univ hC
        (fun j _ ↦ (hdu₁_cont j s hs_icc).sub (hdu₂_cont j s hs_icc))
        (fun j _ x ↦ (hbd_w s hs_icc x).1 j)
    have hint_u2_2 : ∀ k, Integrable (fun x ↦
        ∑ j : Fin d, (partialDeriv j (partialDeriv k (u₂ s)) x) ^ 2) volume := fun k ↦
      integrable_sum_sq_of_decay Finset.univ hC₂ (fun j _ ↦ hddu₂_cont j k s hs_icc)
        (fun j _ x ↦ (hbd₂ s hs_icc x).2.2.2.2.1 j k)
    have hint_u2_1 : Integrable (fun x ↦ ∑ j : Fin d, (partialDeriv j (u₂ s) x) ^ 2) volume :=
      integrable_sum_sq_of_decay Finset.univ hC₂
        (fun j _ ↦ hdu₂_cont j s hs_icc) (fun j _ x ↦ (hbd₂ s hs_icc x).2.2.1 j)
    have hsum_k : ∀ k : Fin d,
        2 * (∫ x, dk k s x * dkt k s x) +
        lam * (∫ x, ∑ i : Fin d, (partialDeriv i (partialDeriv k (u₁ s)) x -
            partialDeriv i (partialDeriv k (u₂ s)) x) ^ 2) ≤
        (3 * (d : ℝ) ^ 2 * C_A ^ 2 / lam) * E s +
        (3 * (d : ℝ) ^ 2 * Δ₀ ^ 2 / lam) *
          (∫ x, ∑ j : Fin d, (partialDeriv j (partialDeriv k (u₂ s)) x) ^ 2) +
        (3 * (d : ℝ) ^ 2 * Δ₁ ^ 2 / lam) *
          (∫ x, ∑ j : Fin d, (partialDeriv j (u₂ s) x) ^ 2) := fun k ↦ by
      have h12 : Integrable (fun x ↦
          3 * (d : ℝ) ^ 2 * C_A ^ 2 / lam * ∑ j : Fin d, (dk j s x) ^ 2 +
            3 * (d : ℝ) ^ 2 * Δ₀ ^ 2 / lam *
              ∑ j : Fin d, (partialDeriv j (partialDeriv k (u₂ s)) x) ^ 2) volume :=
        (hint_E.const_mul (3 * (d : ℝ) ^ 2 * C_A ^ 2 / lam)).add
          ((hint_u2_2 k).const_mul (3 * (d : ℝ) ^ 2 * Δ₀ ^ 2 / lam))
      have h1 := integral_mono
        (((integrable_finsetSum _ fun i _ ↦ hint_kF k i).const_mul (-2)).add (hint_D_k k))
        (h12.add (hint_u2_1.const_mul (3 * (d : ℝ) ^ 2 * Δ₁ ^ 2 / lam))) (hpt_k k)
      simp only [Pi.add_apply] at h1
      rw [integral_add ((integrable_finsetSum _ fun i _ ↦ hint_kF k i).const_mul (-2))
          (hint_D_k k), integral_add h12 (hint_u2_1.const_mul _),
        integral_add (hint_E.const_mul _) ((hint_u2_2 k).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_kF k i, ← hE_eq s hs_icc] at h1
      rw [hdk_ibp k]; linarith
    have htot := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hsum_k k
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul] at htot
    have hD_eq : D s = lam * ∑ k : Fin d, ∫ x, ∑ i : Fin d,
        (partialDeriv i (partialDeriv k (u₁ s)) x -
          partialDeriv i (partialDeriv k (u₂ s)) x) ^ 2 := by
      dsimp only [D]; congr 1
      exact integral_finsetSum _ fun k _ ↦ integrable_sum_sq_of_decay Finset.univ hC
        (fun i _ ↦ (hddu₁_cont i k s hs_icc).sub (hddu₂_cont i k s hs_icc))
        (fun i _ x ↦ (hbd_w s hs_icc x).2.2 i k)
    have hR1_eq : R1 s = (3 * (d : ℝ) ^ 2 * Δ₀ ^ 2 / lam) * ∑ k : Fin d,
        ∫ x, ∑ j : Fin d, (partialDeriv j (partialDeriv k (u₂ s)) x) ^ 2 := by
      dsimp only [R1]; congr 1; exact integral_finsetSum _ fun k _ ↦ hint_u2_2 k
    rw [show 3 * (d : ℝ) ^ 2 * C_A ^ 2 / lam * ((d : ℝ) * E s) =
        (3 * (d : ℝ) ^ 3 * C_A ^ 2 / lam) * E s by ring,
      show (d : ℝ) * (3 * (d : ℝ) ^ 2 * Δ₁ ^ 2 / lam *
        ∫ x, ∑ j : Fin d, (partialDeriv j (u₂ s) x) ^ 2) = R2 s by dsimp only [R2]; ring,
      ← hR1_eq] at htot
    rw [hD_eq]; dsimp only [E', R]; rw [← Finset.mul_sum]; linarith
  have hC_nn : 0 ≤ 3 * (d : ℝ) ^ 3 * C_A ^ 2 / lam := div_nonneg (mul_nonneg
    (mul_nonneg (by positivity) (pow_nonneg (Nat.cast_nonneg d) 3)) (sq_nonneg C_A)) hlam.le
  have hgron := gronwall_energy_le_of_hasDerivAt (t₀ := t₀) (t₁ := t₁)
    (E := E) (E' := E') (D := D) (R := R) hC_nn
    (continuousOn_finsetSum _ fun k _ ↦ (hEk k).1)
    (fun s hs ↦ HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hEk k).2.2 s hs)
    ((continuousOn_finsetSum _ fun k _ ↦ (hEk k).2.1).intervalIntegrable_of_Icc ht.le)
    (hD_cont.intervalIntegrable_of_Icc ht.le)
    ((hR1_cont.add hR2_cont).intervalIntegrable_of_Icc ht.le)
    (fun s _ ↦ mul_nonneg hlam.le (integral_nonneg fun x ↦
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
    (fun s _ ↦ add_nonneg
      (mul_nonneg (div_nonneg (by positivity) hlam.le) (integral_nonneg fun x ↦
        Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
      (mul_nonneg (div_nonneg (by positivity) hlam.le) (integral_nonneg fun x ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg _)))
    hineq htmem
  rw [hE_eq t htmem, hE_eq t₀ (left_mem_Icc.2 ht.le), intervalIntegral.integral_add
    ((hR1_cont.mono (Icc_subset_Icc_right htmem.2)).intervalIntegrable_of_Icc htmem.1)
    ((hR2_cont.mono (Icc_subset_Icc_right htmem.2)).intervalIntegrable_of_Icc htmem.1)] at hgron
  simp only [dk, D, R1, R2, intervalIntegral.integral_const_mul] at hgron
  simpa only [add_assoc] using hgron

end H1Energy

/-! ### Non-vacuity witness -/

section NonVacuity

private theorem exists_nontrivial_parabolicEnergyBounds_witness :
    ∃ (u ut : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (dkt : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
      let A : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
      u 0 0 ≠ 0 ∧ IsH1DecayingParabolicDivSolution A 0 1 u ut dkt ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x (ξ : EuclideanSpace ℝ (Fin 1)),
        (1 : ℝ) * ‖ξ‖ ^ 2 ≤ inner ℝ ξ ((A s x).toEuclideanLin ξ)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ i j : Fin 1, ContDiff ℝ 2 (fun x ↦ A s x i j)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ k i j : Fin 1, ∀ x,
        |partialDeriv k (fun w ↦ A s w i j) x| ≤ (0 : ℝ)) ∧
      (∃ M ≥ 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j : Fin 1, ∀ x,
        |A s x i j| ≤ M ∧ ∀ a : Fin 1, |partialDeriv a (fun w ↦ A s w i j) x| ≤ M ∧
          ∀ b : Fin 1, |partialDeriv a (partialDeriv b (fun w ↦ A s w i j)) x| ≤ M) := by
  let A_param : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ _ ↦ 1
  have hell_const : ∀ z v (ξ : EuclideanSpace ℝ (Fin 1)),
      (1 : ℝ) * ‖ξ‖ ^ 2 ≤ inner ℝ ξ ((A_param z v).toEuclideanLin ξ) ∧
      inner ℝ ξ ((A_param z v).toEuclideanLin ξ) ≤ (1 : ℝ) * ‖ξ‖ ^ 2 := fun _ _ ξ ↦ by
    have h1 : (A_param 0 0).toEuclideanLin ξ = ξ := by ext i; simp [A_param]
    have hlin : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin ξ = ξ := h1
    rw [hlin, real_inner_self_eq_norm_sq, one_mul]; exact ⟨le_rfl, le_rfl⟩
  have hB : PaperLib.PDE.DiffusionBoundsOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      ({0} : Set (EuclideanSpace ℝ (Fin 1))) A_param 1 1 0 :=
    { isElliptic := ⟨fun _ _ _ ↦ Matrix.isSymm_one, fun _ _ ↦ contDiffOn_const,
        fun _ _ _ ↦ ⟨1, 1, one_pos, le_rfl, fun z _ v ξ ↦ hell_const z v ξ⟩,
        fun _ _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ ↦ ⟨by simp [A_param], by simp [A_param],
          by simp [A_param, iteratedFDeriv_const_of_ne (by norm_num : 2 ≠ 0)]⟩⟩⟩
      subset := Set.subset_univ _, isCompact := isCompact_singleton, convex := convex_singleton _
      lam_pos := one_pos, lam_le_Lam := le_rfl, C_A_nonneg := le_rfl
      elliptic := fun z _ v ξ ↦ hell_const z v ξ
      deriv_bounds := fun _ _ _ _ _ ↦ ⟨by simp [A_param], by simp [A_param],
        by simp [A_param, iteratedFDeriv_const_of_ne (by norm_num : 2 ≠ 0)]⟩ }
  let g : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) := PaperLib.PDE.mollifierBump 1 one_pos
  obtain ⟨sol⟩ := exists_decayingForwardSolution hB isOpen_univ (t₀ := 0) (t₁ := 1) zero_lt_one
    (y := fun _ ↦ 0) (L_y := 0) le_rfl (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ by simp) one_pos
    g.contDiff g.hasCompactSupport
  have hmoll : ∀ (i j : Fin 1) (w : EuclideanSpace ℝ (Fin 1)),
      PaperLib.PDE.mollifyDiffusionEntry (PaperLib.PDE.mollifierBump 1 one_pos)
        (A_param 0) i j w = (1 : Matrix (Fin 1) (Fin 1) ℝ) i j := fun i j w ↦ by
    have happrox := hB.mollifyDiffusionEntry_approx_le
      (PaperLib.PDE.mollifierBump 1 one_pos) rfl i j w
    simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at happrox; exact happrox
  refine ⟨sol.u, sol.ut, sol.dkt, ?_, ?_, fun _ _ _ ξ ↦ (hell_const 0 0 ξ).1,
    fun _ _ _ _ ↦ contDiff_const, fun _ _ _ _ _ _ ↦ by simp [partialDeriv_apply],
    ⟨1, zero_le_one, fun _ _ i j _ ↦ ⟨by fin_cases i; fin_cases j; simp,
      fun _ ↦ ⟨by simp [partialDeriv_apply], fun b ↦ by
        rw [show partialDeriv b (fun _ : EuclideanSpace ℝ (Fin 1) ↦
            (1 : Matrix (Fin 1) (Fin 1) ℝ) i j) = fun _ ↦ 0 from funext fun _ ↦ by
          simp [partialDeriv_apply]]
        simp [partialDeriv_apply]⟩⟩⟩⟩
  · rw [sol.u_init]
    have hg0 : g 0 = 1 := g.one_of_mem_closedBall (Metric.mem_closedBall_self g.rIn_pos.le)
    simp [hg0]
  · refine
      { contDiff_u := fun s _ ↦ sol.contDiff_u s, continuous_ut := fun s _ ↦ continuous_ut sol s
        continuousOn_u := fun x ↦ (sol.continuous_time_fields x).1.continuousOn
        continuousOn_partialDeriv_u := fun i x ↦
          ((sol.continuous_time_fields x).2.2.1 i).continuousOn
        continuousOn_ut := fun x ↦ (sol.continuous_time_fields x).2.1.continuousOn
        hasDerivAt_u := fun x s hs ↦ sol.hasDerivAt_u x hs
        exists_decay_bound := by
          obtain ⟨C, hC, hbd⟩ := sol.exists_decay_bound
          exact ⟨C, hC, fun s hs x ↦ ⟨(hbd s hs x).1, (hbd s hs x).2.1,
            (hbd s hs x).2.2.1, (hbd s hs x).2.2.2.2.1⟩⟩
        ut_eq_div := fun s hs x ↦ by
          rw [sol.ut_eq_div hB (Ioo_subset_Icc_self hs) rfl x]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1; ext w; exact Finset.sum_congr rfl fun j _ ↦ by rw [hmoll i j w]
        contDiff_partialDeriv_u := fun k s _ ↦ sol.contDiff_partialDeriv_u k s
        continuous_dkt := fun k s _ ↦ continuous_dkt sol k s
        continuousOn_dkt := fun k x ↦ ((sol.continuous_time_fields x).2.2.2.1 k).continuousOn
        continuousOn_partialDeriv_partialDeriv_u := fun i k x ↦
          ((sol.continuous_time_fields x).2.2.2.2 i k).continuousOn
        hasDerivAt_partialDeriv_u := fun k x s hs ↦ sol.hasDerivAt_partialDeriv_u k x hs
        exists_h1_decay_bound := sol.exists_decay_bound }

end NonVacuity

end PaperLib.Analysis.ParabolicCauchyRegularity
