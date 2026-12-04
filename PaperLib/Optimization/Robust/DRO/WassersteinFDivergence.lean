/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.Divergence.Bregman.Generators
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.Finset.Max
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.StdSimplex
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Ben-Tal–den Hertog $f$-Divergence and Wasserstein Distributionally Robust Optimization

Static robust linear constraint reformulations and distributionally robust optimization (DRO)
strong duality under $f$-divergence and Kantorovich–Wasserstein ambiguity sets, proved under
standard Lean axioms.

## Main declarations

- Static constraints: `robustLinearConstraint_dualNorm_equiv`,
  `robustLinearConstraint_ellipsoid_equiv`, `robustLinearConstraint_polyhedron_equiv`.
- $f$-Divergence DRO: `fDivergenceFinite`, `fDivergenceFinite_nonneg`, `fenchelConjugateReal`,
  `fDivergenceDRO_weakDuality`, `fDivergenceDRO_strongDuality`.
- KL & CVaR: `fenchelConjugateReal_klGen` (on `InformationTheory.klGen`),
  `klDRO_logSumExp_duality`, `cvarGenerator`, `fenchelConjugateReal_cvarGenerator_of_le_one`,
  `cvarDRO_regularized_duality`, `cvarDRO_duality`.
- Wasserstein DRO & $W_1$: `wassersteinDRO_kantorovich_strongDuality`,
  `integral_le_of_wassersteinEDist_one_le`, `wassersteinOne_lipschitzLoss_regularization_eq`,
  `wassersteinOne_innerLinearLoss_regularization_eq`.

## Source correspondence

- `\label{sec:wasserstein_f_div}`: overview; `\label{thm:wasserstein_f_div_dual_norm}`,
  `\label{thm:wasserstein_f_div_ellipsoid}`, `\label{thm:wasserstein_f_div_polyhedron}`: static.
- `\label{def:wasserstein_f_div_fdiv}`, `\label{lem:wasserstein_f_div_basic}`,
  `\label{thm:wasserstein_f_div_fdiv_duality}`: $f$-divergence DRO duality.
- `\label{def:wasserstein_f_div_generators}`, `\label{thm:wasserstein_f_div_kl_cvar}`: KL/CVaR.
- `\label{thm:wasserstein_f_div_kantorovich}`, `\label{thm:wasserstein_f_div_w1_lip}`,
  `\label{prop:wasserstein_f_div_witnesses}`: Wasserstein duality, $W_1$ regularization, examples.
-/

public section

namespace Optimization.Robust.DRO

open PaperLib
open scoped BigOperators InnerProductSpace ENNReal Matrix

/-! ### 1. Static Robust Linear Constraints & Tractable Reformulations -/

/-- **Dual-norm ball robust linear constraint reformulation (Ben-Tal–Nemirovski).** Over any real
normed space `E`, a linear constraint `(a + u) x ≤ b` holds for all dual perturbations `u` with
`‖u‖ ≤ ρ` (`ρ ≥ 0`) if and only if `a x + ρ * ‖x‖ ≤ b`. -/
theorem robustLinearConstraint_dualNorm_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : StrongDual ℝ E) (x : E) {ρ : ℝ} (hρ : 0 ≤ ρ) (b : ℝ) :
    (∀ u : StrongDual ℝ E, ‖u‖ ≤ ρ → (a + u) x ≤ b) ↔ a x + ρ * ‖x‖ ≤ b := by
  refine ⟨fun h ↦ ?_, fun hb u hu ↦ ?_⟩
  · by_cases hx : ‖x‖ = 0
    · simpa [hx] using h 0 (by simpa using hρ)
    · obtain ⟨g, hg_norm, hg_apply⟩ := exists_dual_vector ℝ x hx
      have hu_norm : ‖ρ • g‖ ≤ ρ := by rw [norm_smul, Real.norm_of_nonneg hρ, hg_norm, mul_one]
      simpa [add_apply, smul_apply, smul_eq_mul, hg_apply] using h (ρ • g) hu_norm
  · have hux : u x ≤ ρ * ‖x‖ := (Real.le_norm_self (u x)).trans
      ((u.le_opNorm x).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg x)))
    change a x + u x ≤ b; linarith

/-- **Ellipsoidal robust linear constraint / SOCP reformulation.** In a real Hilbert space `H`,
`⟪a + sigmaSqrt u, x⟫_ℝ ≤ b` holds for all `u` in the closed ball `‖u‖ ≤ ρ` (`ρ ≥ 0`) if and only if
the second-order cone inequality `⟪a, x⟫_ℝ + ρ * ‖sigmaSqrt.adjoint x‖ ≤ b` holds. -/
theorem robustLinearConstraint_ellipsoid_equiv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (a : H) (sigmaSqrt : H →L[ℝ] H) (x : H) {ρ : ℝ} (hρ : 0 ≤ ρ) (b : ℝ) :
    (∀ u : H, ‖u‖ ≤ ρ → ⟪a + sigmaSqrt u, x⟫_ℝ ≤ b) ↔
      ⟪a, x⟫_ℝ + ρ * ‖sigmaSqrt.adjoint x‖ ≤ b := by
  simp_rw [inner_add_left, ← ContinuousLinearMap.adjoint_inner_right sigmaSqrt]
  refine ⟨fun h ↦ ?_, fun hb u hu ↦ by
    linarith [(real_inner_le_norm u (sigmaSqrt.adjoint x)).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _))]⟩
  set y : H := sigmaSqrt.adjoint x
  by_cases hy : y = 0
  · simpa [y, hy] using h 0 (by simpa using hρ)
  · have hy_norm : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hu_norm : ‖(ρ / ‖y‖) • y‖ ≤ ρ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ hy_norm.le), div_mul_cancel₀ _ hy_norm.ne']
    have hu_inner : ⟪(ρ / ‖y‖) • y, y⟫_ℝ = ρ * ‖y‖ := by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ hy_norm.ne']
    linarith [h ((ρ / ‖y‖) • y) hu_norm]

/-- **Polyhedral robust linear constraint / LP dual reformulation.** When the polyhedral
uncertainty set `Matrix.matrixPolyhedron G g` is nonempty, `(a + u) ⬝ᵥ x ≤ b` holds for all
`u ∈ Matrix.matrixPolyhedron G g` if and only if there exists `μ ≥ 0` with `Gᵀ *ᵥ μ = x` and
`a ⬝ᵥ x + μ ⬝ᵥ g ≤ b`. -/
theorem robustLinearConstraint_polyhedron_equiv {l n : Type*} [Fintype l] [Fintype n]
    {G : Matrix l n ℝ} {g : l → ℝ} (hne : (Matrix.matrixPolyhedron G g).Nonempty)
    (a x : n → ℝ) (b : ℝ) :
    (∀ u ∈ Matrix.matrixPolyhedron G g, (a + u) ⬝ᵥ x ≤ b) ↔
      ∃ μ : l → ℝ, 0 ≤ μ ∧ Gᵀ *ᵥ μ = x ∧ a ⬝ᵥ x + μ ⬝ᵥ g ≤ b := by
  have hrewrite : (∀ u ∈ Matrix.matrixPolyhedron G g, (a + u) ⬝ᵥ x ≤ b) ↔
      ∀ u ∈ Matrix.matrixPolyhedron G g, x ⬝ᵥ u ≤ b - a ⬝ᵥ x :=
    forall₂_congr fun u _ ↦ by
      rw [add_dotProduct, dotProduct_comm u x]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hrewrite, Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff hne x (b - a ⬝ᵥ x)]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### 2. Ben-Tal–den Hertog $f$-Divergence DRO Strong Duality -/

/-- Discrete $f$-divergence $D_f(q \| p) = \sum_i p_i f(q_i / p_i)$ on a finite index type `ι`. -/
@[expose] noncomputable def fDivergenceFinite {ι : Type*} [Fintype ι] (f : ℝ → ℝ)
    (q p : ι → ℝ) : ℝ := ∑ i, p i * f (q i / p i)

/-- Definitional equality for `fDivergenceFinite`. -/
theorem fDivergenceFinite_def {ι : Type*} [Fintype ι] (f : ℝ → ℝ) (q p : ι → ℝ) :
    fDivergenceFinite f q p = ∑ i, p i * f (q i / p i) := rfl

/-- Self-divergence vanishes whenever `f 1 = 0`. -/
@[simp] theorem fDivergenceFinite_self {ι : Type*} [Fintype ι] {f : ℝ → ℝ} (hf1 : f 1 = 0)
    (p : ι → ℝ) : fDivergenceFinite f p p = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by by_cases hpi : p i = 0 <;> simp [hpi, hf1]

/-- **Nonnegativity of finite $f$-divergence (Jensen's inequality).** If `f` is convex on `[0, ∞)`
with `f 1 = 0`, `p, q` are probability vectors, and `p i = 0 → q i = 0`, then `0 ≤ D_f(q ‖ p)`. -/
theorem fDivergenceFinite_nonneg {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    {q p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (hq_sum : ∑ i, q i = 1)
    (hqp : ∀ i, p i = 0 → q i = 0) : 0 ≤ fDivergenceFinite f q p := by
  classical
  let s : Finset ι := Finset.univ.filter (fun i ↦ 0 < p i)
  have hzero : ∀ i, i ∉ s → p i = 0 := fun i hi ↦
    le_antisymm (not_lt.mp (by simpa [s] using hi)) (hp i)
  have hp_s : ∑ i ∈ s, p i = 1 :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ hzero i hi).trans hp_sum
  have hconv_sum : ∑ i ∈ s, p i * (q i / p i) = 1 :=
    (Finset.sum_congr rfl fun i hi ↦ mul_div_cancel₀ _ (Finset.mem_filter.mp hi).2.ne').trans
      ((Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ hqp i (hzero i hi)).trans hq_sum)
  have hjensen := hf.map_sum_le (t := s) (w := p) (p := fun i ↦ q i / p i)
    (fun i _ ↦ hp i) hp_s (fun i _ ↦ div_nonneg (hq i) (hp i))
  simp only [smul_eq_mul, hconv_sum, hf1] at hjensen
  exact hjensen.trans_eq
    (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by simp [hzero i hi])

/-- Nonnegativity of finite $f$-divergence when `∀ i, 0 < p i`. -/
theorem fDivergenceFinite_nonneg_of_pos {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    {q p : ι → ℝ} (hp : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (hq_sum : ∑ i, q i = 1) : 0 ≤ fDivergenceFinite f q p :=
  fDivergenceFinite_nonneg hf hf1 (fun i ↦ (hp i).le) hp_sum hq hq_sum
    fun i hpi ↦ absurd hpi (hp i).ne'

/-- Real-valued Fenchel conjugate $f^*(y) = \sup_{t \ge 0} (t y - f(t))$ on `[0, ∞)`. -/
@[expose] noncomputable def fenchelConjugateReal (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  sSup {t * y - f t | t ≥ 0}

/-- Definitional equality for `fenchelConjugateReal`. -/
theorem fenchelConjugateReal_def (f : ℝ → ℝ) (y : ℝ) :
    fenchelConjugateReal f y = sSup {t * y - f t | t ≥ 0} := rfl

/-- Fenchel–Young upper bound on `[0, ∞)` when the conjugate set is bounded above. -/
theorem sub_le_fenchelConjugateReal {f : ℝ → ℝ} {y t : ℝ}
    (hbdd : BddAbove {s * y - f s | s ≥ 0}) (ht : 0 ≤ t) :
    t * y - f t ≤ fenchelConjugateReal f y := le_csSup hbdd ⟨t, ht, rfl⟩

/-- Nonnegativity of `fenchelConjugateReal f y` when `f 0 ≤ 0` and bounded above. -/
theorem fenchelConjugateReal_nonneg_of_zero_le {f : ℝ → ℝ} {y : ℝ}
    (hf0 : f 0 ≤ 0) (hbdd : BddAbove {t * y - f t | t ≥ 0}) : 0 ≤ fenchelConjugateReal f y := by
  linarith [sub_le_fenchelConjugateReal hbdd (le_refl (0 : ℝ))]

/-- Nonnegativity of `fenchelConjugateReal f y` when `f 1 = 0`, `0 ≤ y`, and bounded above. -/
theorem fenchelConjugateReal_nonneg {f : ℝ → ℝ} {y : ℝ}
    (hf1 : f 1 = 0) (hy : 0 ≤ y) (hbdd : BddAbove {t * y - f t | t ≥ 0}) :
    0 ≤ fenchelConjugateReal f y := by
  linarith [sub_le_fenchelConjugateReal hbdd zero_le_one]

/-- **Weak duality for Ben-Tal–den Hertog $f$-divergence DRO.** For any feasible probability vector
`q` with `fDivergenceFinite f q p ≤ ρ` and any dual pair `(lam, μ)` with `0 < lam` and finite
conjugate values at `(loss i - μ) / lam`, the worst-case expected loss is bounded above by the
Fenchel dual objective. -/
theorem fDivergenceDRO_weakDuality {ι : Type*} [Fintype ι] (f : ℝ → ℝ)
    {p : ι → ℝ} (hp : ∀ i, 0 < p i) (loss : ι → ℝ) {ρ : ℝ}
    {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hq_sum : ∑ i, q i = 1)
    (hdiv : fDivergenceFinite f q p ≤ ρ) {lam μ : ℝ} (hlam : 0 < lam)
    (hbdd : ∀ i, BddAbove {t * ((loss i - μ) / lam) - f t | t ≥ 0}) :
    ∑ i, q i * loss i ≤
      μ + lam * ρ + lam * ∑ i, p i * fenchelConjugateReal f ((loss i - μ) / lam) := by
  have hsum : ∑ i, q i * (loss i - μ) ≤ ∑ i, (lam * (p i * f (q i / p i)) +
      lam * (p i * fenchelConjugateReal f ((loss i - μ) / lam))) :=
    Finset.sum_le_sum fun i _ ↦ by
      have hmul := mul_le_mul_of_nonneg_left
        (sub_le_fenchelConjugateReal (hbdd i) (div_nonneg (hq i) (hp i).le))
        (mul_pos hlam (hp i)).le
      rw [show lam * p i * ((q i / p i) * ((loss i - μ) / lam) - f (q i / p i)) =
          q i * (loss i - μ) - lam * (p i * f (q i / p i)) by
        field_simp [hlam.ne', (hp i).ne']] at hmul
      linarith [show lam * p i * fenchelConjugateReal f ((loss i - μ) / lam) =
        lam * (p i * fenchelConjugateReal f ((loss i - μ) / lam)) by ring]
  rw [show ∑ i, q i * (loss i - μ) = ∑ i, q i * loss i - μ by
      simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum],
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hrho := mul_le_mul_of_nonneg_left hdiv hlam.le
  rw [fDivergenceFinite_def] at hrho; linarith

section FDivergenceStrongDuality

open Filter Topology

private lemma isCompact_stdSimplexRange (ι : Type*) [Finite ι] :
    IsCompact (Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ))) := by
  have := Fintype.ofFinite ι
  have h1 : IsClosed {q : ι → ℝ | ∀ i, 0 ≤ q i} := by
    rw [show {q : ι → ℝ | ∀ i, 0 ≤ q i} = ⋂ i : ι, {q | 0 ≤ q i} by ext q; simp]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  rw [show Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)) =
      {q : ι → ℝ | ∀ i, 0 ≤ q i} ∩ {q : ι → ℝ | ∑ i, q i = 1} from
    Set.ext fun _ ↦ Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (h1.inter (isClosed_eq (by fun_prop) continuous_const)) fun q ⟨hq0, hq1⟩ i _ ↦
      ⟨hq0 i, (Finset.single_le_sum (fun j _ ↦ hq0 j) (Finset.mem_univ i)).trans_eq hq1⟩

private lemma continuousOn_finset_sum' {α X : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} {t : Set X} (hf : ∀ a ∈ s, ContinuousOn (f a) t) :
    ContinuousOn (fun x ↦ ∑ a ∈ s, f a x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; exact (hf a (by simp)).add (ih fun b hb ↦ hf b (by simp [hb]))

private lemma tendsto_finset_sum' {α β : Type*} {l : Filter β} (s : Finset α)
    {f : α → β → ℝ} {g : α → ℝ} (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun x ↦ ∑ a ∈ s, f a x) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; exact (hf a (by simp)).add (ih fun b hb ↦ hf b (by simp [hb]))

private lemma iInf_ereal_eq_bot_of_forall_le {α : Type*} (g : α → ℝ)
    (h : ∀ r : ℝ, ∃ a : α, g a ≤ r) : (⨅ a : α, (g a : EReal)) = ⊥ := by
  rw [eq_bot_iff]; by_contra hnot; push Not at hnot; obtain ⟨a₀, ha₀⟩ := h 0
  have hne_top : (⨅ a : α, (g a : EReal)) ≠ ⊤ :=
    (lt_of_le_of_lt ((iInf_le _ a₀).trans (EReal.coe_le_coe_iff.mpr ha₀)) (EReal.coe_lt_top 0)).ne
  obtain ⟨a₁, ha₁⟩ := h ((⨅ a : α, (g a : EReal)).toReal - 1)
  linarith [EReal.coe_le_coe_iff.mp ((EReal.coe_toReal hne_top (ne_of_gt hnot)).trans_le
    ((iInf_le _ a₁).trans (EReal.coe_le_coe_iff.mpr ha₁)))]

private lemma iInf_ereal_univ_add_mul_eq_bot {c d : ℝ} (hd : d ≠ 0) :
    (⨅ μ ∈ (Set.univ : Set ℝ), ((c + μ * d : ℝ) : EReal)) = ⊥ := by
  simpa using iInf_ereal_eq_bot_of_forall_le (fun μ ↦ c + μ * d) fun r ↦
    ⟨(r - c) / d, by rw [div_mul_cancel₀ _ hd]; linarith⟩

private lemma iInf_ereal_ici_add_mul_eq_bot {c d : ℝ} (hd : d < 0) :
    (⨅ lam ∈ Set.Ici (0 : ℝ), ((c + lam * d : ℝ) : EReal)) = ⊥ := by
  rw [show (⨅ lam ∈ Set.Ici (0 : ℝ), ((c + lam * d : ℝ) : EReal)) =
      ⨅ x : Set.Ici (0 : ℝ), ((c + x.1 * d : ℝ) : EReal) by simp [iInf_subtype]]
  refine iInf_ereal_eq_bot_of_forall_le (fun x : Set.Ici (0 : ℝ) ↦ c + x.1 * d) fun r ↦
    ⟨⟨max 0 ((c - r) / (-d)), le_max_left _ _⟩, ?_⟩
  have h2 := (div_le_iff₀ (neg_pos.mpr hd)).mp (le_max_right (0 : ℝ) ((c - r) / (-d)))
  change c + max 0 ((c - r) / (-d)) * d ≤ r; linarith

private lemma exists_forall_le_of_iInf₂_iSup₂_le {α β : Type*} {X : Set α} {Y : Set β}
    {L : α → β → ℝ} {a b : ℝ} (h : (⨅ x ∈ X, ⨆ y ∈ Y, (L x y : EReal)) ≤ (a : EReal))
    (hab : a < b) : ∃ x ∈ X, ∀ y ∈ Y, L x y ≤ b := by
  obtain ⟨x, hx⟩ := iInf_lt_iff.mp (lt_of_le_of_lt h (EReal.coe_lt_coe_iff.mpr hab))
  obtain ⟨hxX, hx⟩ := iInf_lt_iff.mp hx
  exact ⟨x, hxX, fun y hy ↦ EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le y hy le_rfl).trans hx.le)⟩

private lemma convexOn_affine_real {s : Set ℝ} (hs : Convex ℝ s) (c d : ℝ) :
    ConvexOn ℝ s (fun x : ℝ ↦ c + x * d) :=
  ⟨hs, fun _ _ _ _ _ _ _ _ h ↦ le_of_eq (by simp only [smul_eq_mul]; linear_combination -c * h)⟩

private lemma exists_mem_scaled_csSup_sub_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) {S : ι → Set ℝ} (hS : ∀ i, (S i).Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : ι → ℝ, (∀ i, x i ∈ S i) ∧ ∑ i, w i * sSup (S i) - δ ≤ ∑ i, w i * x i := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hex : ∀ i, ∃ y ∈ S i, w i * sSup (S i) - δ / Fintype.card ι ≤ w i * y := fun i ↦ by
    obtain ⟨y, hy, hlt⟩ := exists_lt_of_lt_csSup (hS i)
      (sub_lt_self _ (div_pos hδ (mul_pos hcard (hw i))))
    have hmul := mul_le_mul_of_nonneg_left hlt.le (hw i).le
    rw [show w i * (sSup (S i) - δ / (Fintype.card ι * w i)) =
      w i * sSup (S i) - δ / Fintype.card ι by field_simp [(hw i).ne', hcard.ne']] at hmul
    exact ⟨y, hy, hmul⟩
  choose x hx hge using hex; refine ⟨x, hx, ?_⟩
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hge i
  rwa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ hcard.ne'] at hsum

private lemma convexOn_ici_linear_lower_bound {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t → -K * (t + 1) ≤ f t := by
  set K : ℝ := |f 0| + |f 2| + 1; refine ⟨K, by positivity, fun t ht ↦ ?_⟩
  by_cases ht1 : 1 ≤ t
  · have ht0 : (0 : ℝ) < t := by linarith
    have hsec := hf.2 ht le_rfl (div_nonneg zero_le_one ht0.le)
      (div_nonneg (show 0 ≤ t - 1 by linarith) ht0.le)
      (by rw [← add_div, div_eq_iff ht0.ne']; ring)
    simp only [smul_eq_mul, show 1 / t * t + (t - 1) / t * 0 = 1 by field_simp [ht0.ne']; ring,
      hf1] at hsec
    have h1 := mul_le_mul_of_nonneg_left hsec ht0.le
    rw [mul_zero, show t * (1 / t * f t + (t - 1) / t * f 0) = f t + (t - 1) * f 0 by
      field_simp [ht0.ne']] at h1
    nlinarith [mul_le_mul_of_nonneg_left (by linarith [le_abs_self (f 0), abs_nonneg (f 2)] :
      f 0 ≤ K) (by linarith : 0 ≤ t - 1), abs_nonneg (f 0), abs_nonneg (f 2)]
  · push Not at ht1; have hden : (0 : ℝ) < 2 - t := by linarith
    have hsec := hf.2 ht (by norm_num : (2 : ℝ) ∈ Set.Ici 0) (div_nonneg zero_le_one hden.le)
      (div_nonneg (show 0 ≤ 1 - t by linarith) hden.le)
      (by rw [← add_div, div_eq_iff hden.ne']; ring)
    simp only [smul_eq_mul, show 1 / (2 - t) * t + (1 - t) / (2 - t) * 2 = 1 by
      field_simp [hden.ne']; ring, hf1] at hsec
    have h1 := mul_le_mul_of_nonneg_left hsec hden.le
    rw [mul_zero, show (2 - t) * (1 / (2 - t) * f t + (1 - t) / (2 - t) * f 2) =
      f t + (1 - t) * f 2 by field_simp [hden.ne']] at h1
    nlinarith [mul_le_mul_of_nonneg_left (by linarith [le_abs_self (f 2), abs_nonneg (f 0)] :
      f 2 ≤ K) (by linarith : 0 ≤ 1 - t), abs_nonneg (f 0), abs_nonneg (f 2)]

private lemma convexOn_ici_exists_rightCont_hull {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) :
    ∃ fBar : ℝ → ℝ, ConvexOn ℝ (Set.Ici 0) fBar ∧ ContinuousOn fBar (Set.Ici 0) ∧ fBar 1 = 0 ∧
      (∀ t : ℝ, 0 < t → fBar t = f t) ∧ (∀ t : ℝ, 0 ≤ t → fBar t ≤ f t) ∧
      (∀ y : ℝ, BddAbove {t * y - f t | t ≥ 0} ↔ BddAbove {t * y - fBar t | t ≥ 0}) ∧
      (∀ y : ℝ, fenchelConjugateReal fBar y = fenchelConjugateReal f y) := by
  classical
  let g : ℝ → ℝ := fun t ↦ (f 1 - f t) / (1 - t)
  have hg_mono : MonotoneOn g (Set.Ioo (0 : ℝ) 1) := fun s hs t ht hst ↦ by
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2; have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hsec := hf.2 (by norm_num : (1 : ℝ) ∈ Set.Ici 0) hs.1.le
      (div_nonneg (sub_nonneg.mpr hst) h1s.le) (div_nonneg h1t.le h1s.le)
      (by rw [← add_div, div_eq_iff h1s.ne']; ring)
    simp only [smul_eq_mul, show (t - s) / (1 - s) * 1 + (1 - t) / (1 - s) * s = t by
      field_simp [h1s.ne']; ring] at hsec
    have hmul := mul_le_mul_of_nonneg_left hsec h1s.le
    rw [show (1 - s) * ((t - s) / (1 - s) * f 1 + (1 - t) / (1 - s) * f s) =
      (t - s) * f 1 + (1 - t) * f s by field_simp [h1s.ne']] at hmul
    rw [div_le_div_iff₀ h1s h1t]; nlinarith
  have hg_lb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f 1 - f 0 ≤ g t := fun t ht ↦ by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hsec := hf.2 le_rfl zero_le_one h1t.le ht.1.le (by ring)
    simp only [smul_eq_mul, show (1 - t) * 0 + t * 1 = t by ring] at hsec
    rw [le_div_iff₀ h1t]; nlinarith
  let S₀ : ℝ := sInf (g '' Set.Ioo (0 : ℝ) 1)
  have hS_ne : (g '' Set.Ioo (0 : ℝ) 1).Nonempty := ⟨g (1 / 2), 1 / 2, by norm_num, rfl⟩
  have hS_bdd : BddBelow (g '' Set.Ioo (0 : ℝ) 1) :=
    ⟨f 1 - f 0, by rintro _ ⟨t, ht, rfl⟩; exact hg_lb t ht⟩
  have hS_ge : f 1 - f 0 ≤ S₀ := le_csInf hS_ne (by rintro _ ⟨t, ht, rfl⟩; exact hg_lb t ht)
  have hg_tend : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 S₀) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, ht₀_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right S₀ hε)
    refine ⟨t₀, ht₀.1, fun t ht_pos ht_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_pos, ht_dist.trans ht₀.2⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd ⟨t, ht_mem, rfl⟩))]
    linarith [hg_mono ht_mem ht₀ ht_dist.le]
  let L₀ : ℝ := f 1 - S₀; let fBar : ℝ → ℝ := fun t ↦ if t = 0 then L₀ else f t
  have hf_tend : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L₀) := by
    have h1t : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (continuous_id.tendsto (0 : ℝ)))
    refine (by simpa [L₀] using (tendsto_const_nhds (x := f 1)).sub (h1t.mul hg_tend) :
      Tendsto (fun t : ℝ ↦ f 1 - (1 - t) * g t) (𝓝[>] (0 : ℝ)) (𝓝 L₀)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    simp only [g]; field_simp [(sub_pos.mpr ht.2).ne']; ring
  have hfBar_pos : ∀ t : ℝ, 0 < t → fBar t = f t := fun t ht ↦ by simp [fBar, ht.ne']
  have hfBar_le : ∀ t : ℝ, 0 ≤ t → fBar t ≤ f t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simp only [fBar, ↓reduceIte, L₀]; linarith
    · rw [hfBar_pos t hpos]
  have hf_cont_ioi : ContinuousOn f (Set.Ioi 0) :=
    (hf.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi
  have hfBar_cont : ContinuousOn fBar (Set.Ici 0) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf_tend ε hε
      refine ⟨δ, hδ, fun y hy_ici hy_dist ↦ ?_⟩
      rcases eq_or_lt_of_le hy_ici with rfl | hy_pos
      · simpa [fBar] using hε
      · simpa [fBar, hy_pos.ne'] using hδ_prop hy_pos hy_dist
    · exact ((hf_cont_ioi.continuousAt (isOpen_Ioi.mem_nhds hx_pos)).congr (by
        filter_upwards [isOpen_Ioi.mem_nhds hx_pos] with y hy; exact (hfBar_pos y hy).symm)
        ).continuousWithinAt
  have hfBar_conv : ConvexOn ℝ (Set.Ici 0) fBar := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
    have haux : ∀ u v c d : ℝ, 0 ≤ u → 0 < v → 0 ≤ c → 0 ≤ d → c + d = 1 →
        fBar (c * u + d * v) ≤ c * fBar u + d * fBar v := fun u v c d hu hv hc hd hcd ↦ by
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · rcases eq_or_lt_of_le hd with rfl | hd_pos
        · simp [show c = 1 by linarith]
        · have hdv : 0 < d * v := mul_pos hd_pos hv
          have hlin : Tendsto (fun t : ℝ ↦ c * t + d * v) (𝓝[>] (0 : ℝ)) (𝓝 (d * v)) := by
            simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
              ((by fun_prop : Continuous fun t : ℝ ↦ c * t + d * v).continuousAt (x := 0)).tendsto
          simpa [fBar, hdv.ne', hv.ne'] using le_of_tendsto_of_tendsto
            ((hf_cont_ioi.continuousAt (isOpen_Ioi.mem_nhds hdv)).tendsto.comp hlin)
            (((tendsto_const_nhds (x := c)).mul hf_tend).add (tendsto_const_nhds (x := d * f v)))
            (by filter_upwards [self_mem_nhdsWithin] with t ht
                simpa [smul_eq_mul] using hf.2 ht.le hv.le hc hd hcd)
      · have hpos : 0 < c * u + d * v := by
          rcases eq_or_lt_of_le hc with rfl | hc_pos
          · simpa [show d = 1 by linarith] using hv
          · linarith [mul_pos hc_pos hu_pos, mul_nonneg hd hv.le]
        simpa [hfBar_pos _ hpos, hfBar_pos _ hu_pos, hfBar_pos _ hv, smul_eq_mul] using
          hf.2 hu_pos.le hv.le hc hd hcd
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp only [mul_zero, add_zero]
        linarith [show (a + b) * fBar 0 = fBar 0 by rw [hab, one_mul]]
      · simpa [add_comm] using haux 0 x b a le_rfl hx_pos hb ha (by linarith)
    · exact haux x y a b hx hy_pos ha hb hab
  have hub_iff : ∀ y B : ℝ,
      (∀ z ∈ {t * y - f t | t ≥ 0}, z ≤ B) ↔ (∀ z ∈ {t * y - fBar t | t ≥ 0}, z ≤ B) :=
    fun y B ↦ ⟨fun hB ↦ by
      rintro _ ⟨t, ht, rfl⟩; rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simpa [fBar] using le_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds
          ((by fun_prop : Continuous (fun s : ℝ ↦ s * y)).continuousAt (x := 0)).tendsto).sub
          hf_tend)
          (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hB _ ⟨s, hs.le, rfl⟩)
      · rw [hfBar_pos t ht_pos]; exact hB _ ⟨t, ht_pos.le, rfl⟩,
    fun hB _ ⟨t, ht, h⟩ ↦ h ▸ (sub_le_sub_left (hfBar_le t ht) _).trans (hB _ ⟨t, ht, rfl⟩)⟩
  refine ⟨fBar, hfBar_conv, hfBar_cont, by rw [hfBar_pos 1 zero_lt_one, hf1], hfBar_pos, hfBar_le,
    fun y ↦ ⟨fun ⟨B, hB⟩ ↦ ⟨B, (hub_iff y B).mp hB⟩, fun ⟨B, hB⟩ ↦ ⟨B, (hub_iff y B).mpr hB⟩⟩,
    fun y ↦ ?_⟩
  by_cases hbdd : BddAbove {t * y - f t | t ≥ 0}
  · obtain ⟨B, hB⟩ := hbdd; rw [fenchelConjugateReal_def, fenchelConjugateReal_def]
    exact le_antisymm
      (csSup_le ⟨-fBar 0, 0, le_rfl, by simp⟩ ((hub_iff y _).mp fun _ hz ↦ le_csSup ⟨B, hB⟩ hz))
      (csSup_le ⟨-f 0, 0, le_rfl, by simp⟩
        ((hub_iff y _).mpr fun _ hz ↦ le_csSup ⟨B, (hub_iff y B).mp hB⟩ hz))
  · have hnb : ¬ BddAbove {t * y - fBar t | t ≥ 0} := fun ⟨B, hB⟩ ↦ hbdd ⟨B, (hub_iff y B).mpr hB⟩
    rw [fenchelConjugateReal_def, fenchelConjugateReal_def,
      Real.sSup_of_not_bddAbove hnb, Real.sSup_of_not_bddAbove hbdd]

private lemma fDivergenceFinite_convexOn {ι : Type*} [Fintype ι]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    {s : Set (ι → ℝ)} (hs_conv : Convex ℝ s) (hs_nonneg : ∀ q ∈ s, ∀ i, 0 ≤ q i) :
    ConvexOn ℝ s (fun q : ι → ℝ ↦ fDivergenceFinite f q p) :=
  ⟨hs_conv, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ by
    simp only [fDivergenceFinite_def, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show (a * q₁ i + b * q₂ i) / p i = a * (q₁ i / p i) + b * (q₂ i / p i) by ring]
    have hf_ineq := hf.2 (div_nonneg (hs_nonneg q₁ hq₁ i) (hp i).le)
      (div_nonneg (hs_nonneg q₂ hq₂ i) (hp i).le) ha hb hab
    simp only [smul_eq_mul] at hf_ineq
    exact (mul_le_mul_of_nonneg_left hf_ineq (hp i).le).trans_eq (by ring)⟩

private lemma fDivergenceFinite_continuousOn {ι : Type*} [Fintype ι]
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0)) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    {s : Set (ι → ℝ)} (hs_nonneg : ∀ q ∈ s, ∀ i, 0 ≤ q i) :
    ContinuousOn (fun q : ι → ℝ ↦ fDivergenceFinite f q p) s :=
  continuousOn_finset_sum' Finset.univ fun i _ ↦ continuousOn_const.mul
    (hf_cont.comp (((continuous_apply i).div_const (p i)).continuousOn (s := s))
      (fun q hq ↦ div_nonneg (hs_nonneg q hq i) (hp i).le))

private lemma bddAbove_image_icc_of_convexOn {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (y R : ℝ) :
    BddAbove ((fun t : ℝ ↦ t * y - f t) '' Set.Icc (0 : ℝ) R) := by
  obtain ⟨K, _, hlb⟩ := convexOn_ici_linear_lower_bound hf hf1
  exact ⟨R * |y| + K * (R + 1), by
    rintro _ ⟨t, ⟨ht0, htR⟩, rfl⟩
    nlinarith [(mul_le_mul_of_nonneg_left (le_abs_self y) ht0).trans
      (mul_le_mul_of_nonneg_right htR (abs_nonneg y)), hlb t ht0]⟩

private lemma sum_mul_loss_le_sum_abs {ι : Type*} [Fintype ι] {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hq_sum : ∑ i, q i = 1) (loss : ι → ℝ) :
    ∑ i, q i * loss i ≤ ∑ i, |loss i| :=
  Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_left (le_abs_self _) (hq i)).trans
    ((mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun j _ ↦ hq j)
      (Finset.mem_univ i)).trans_eq hq_sum) (abs_nonneg _)).trans_eq (one_mul _))

private lemma bddAbove_probLossSet {ι : Type*} [Fintype ι] (loss : ι → ℝ)
    (P : (ι → ℝ) → Prop) :
    BddAbove {∑ i, q i * loss i | (q : ι → ℝ) (_ : (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ P q)} :=
  ⟨∑ i, |loss i|, fun _ ⟨_, ⟨hq, hq_sum, _⟩, h⟩ ↦ h ▸ sum_mul_loss_le_sum_abs hq hq_sum loss⟩

private lemma exists_dual_mu_bddAbove {ι : Type*} [Finite ι] [Nonempty ι] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (loss : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ μ₀ : ℝ, ∀ i, BddAbove {t * ((loss i - μ₀) / lam) - f t | t ≥ 0} := by
  have := Fintype.ofFinite ι; obtain ⟨K, _, hlb⟩ := convexOn_ici_linear_lower_bound hf hf1
  refine ⟨Finset.univ.sup' Finset.univ_nonempty loss + lam * K, fun i ↦ ⟨K, ?_⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  have hy : (loss i - (Finset.univ.sup' Finset.univ_nonempty loss + lam * K)) / lam ≤ -K := by
    rw [div_le_iff₀ hlam]; linarith [Finset.le_sup' loss (Finset.mem_univ i)]
  nlinarith [hlb t ht]

private lemma nonempty_of_sum_eq_one {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp_sum : ∑ i, p i = 1) : Nonempty ι := by
  by_contra hemp; have : IsEmpty ι := not_nonempty_iff.mp hemp; simp at hp_sum

private lemma fDivergence_inner_duality {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf_cont : ContinuousOn f (Set.Ici 0)) (hf1 : f 1 = 0)
    {p : ι → ℝ} (hp : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1) (loss : ι → ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    sSup {∑ i, q i * loss i - lam * fDivergenceFinite f q p |
        q ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ))} =
      sInf {μ + lam * ∑ i, p i * fenchelConjugateReal f ((loss i - μ) / lam) |
        (μ : ℝ) (_ : ∀ i, BddAbove {t * ((loss i - μ) / lam) - f t | t ≥ 0})} := by
  classical
  have := nonempty_of_sum_eq_one hp_sum
  let Δ : Set (ι → ℝ) := Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ))
  have hmem_iff : ∀ q : ι → ℝ, q ∈ Δ ↔ (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 :=
    fun _ ↦ Convexity.StdSimplex.mem_range_toFun_comp_weights_iff
  let primSet : Set ℝ := {∑ i, q i * loss i - lam * fDivergenceFinite f q p | q ∈ Δ}
  let dualSet : Set ℝ := {μ + lam * ∑ i, p i * fenchelConjugateReal f ((loss i - μ) / lam) |
    (μ : ℝ) (_ : ∀ i, BddAbove {t * ((loss i - μ) / lam) - f t | t ≥ 0})}
  have hprim_bdd : BddAbove primSet := ⟨∑ i, |loss i|, fun _ ⟨q, hq, h⟩ ↦ h ▸ by
    have ⟨hq0, hq1⟩ := (hmem_iff q).mp hq
    linarith [sum_mul_loss_le_sum_abs hq0 hq1 loss,
      mul_nonneg hlam.le (fDivergenceFinite_nonneg_of_pos hf hf1 hp hp_sum hq0 hq1)]⟩
  have hweak : ∀ d ∈ dualSet, sSup primSet ≤ d := by
    rintro _ ⟨μ, hbdd_μ, rfl⟩
    refine csSup_le ⟨_, p, (hmem_iff p).mpr ⟨fun i ↦ (hp i).le, hp_sum⟩, rfl⟩ fun _ ⟨q, hq, h⟩ ↦
      h ▸ by
      have ⟨hq0, hq1⟩ := (hmem_iff q).mp hq
      linarith [fDivergenceDRO_weakDuality f hp loss hq0 hq1
        (ρ := fDivergenceFinite f q p) le_rfl hlam hbdd_μ]
  have happrox : ∀ (M : ℕ) (ε : ℝ), 2 ≤ M → 0 < ε → ∃ μ_M : ℝ,
      μ_M + ∑ i, lam * p i * sSup ((fun t : ℝ ↦ t * ((loss i - μ_M) / lam) - f t) ''
        Set.Icc (0 : ℝ) ((M : ℝ) / p i)) ≤ sSup primSet + ε := fun M ε _ hε ↦ by
    let B : Set (ι → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) (M : ℝ)
    have hB_conv : Convex ℝ B := convex_pi fun _ _ ↦ convex_Icc 0 (M : ℝ)
    let G : ℝ → (ι → ℝ) → ℝ := fun μ q ↦
      ∑ i, q i * loss i - lam * fDivergenceFinite f q p + μ * (1 - ∑ i, q i)
    have hdiv_cont := fDivergenceFinite_continuousOn hf_cont hp (s := B)
      fun _ hq i ↦ (hq i trivial).1
    have hdiv_conv := fDivergenceFinite_convexOn hf hp hB_conv fun _ hq i ↦ (hq i trivial).1
    obtain ⟨qStar, hqStar_B, hqStar_eq⟩ :=
      Optimization.exists_iInf_eq_iInf_iSup_of_convexOn_concaveOn (L := G) (Y := B)
        ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, Nat.cast_nonneg M⟩⟩ hB_conv
        (isCompact_univ_pi fun _ ↦ isCompact_Icc) (fun q _ ↦ by unfold G; fun_prop)
        (fun q _ ↦ convexOn_affine_real convex_univ _ _)
        (fun _ _ ↦ (((by fun_prop : ContinuousOn (fun q : ι → ℝ ↦ ∑ i, q i * loss i) B).sub
          (continuousOn_const.mul hdiv_cont)).add (by fun_prop)))
        fun μ _ ↦ ⟨hB_conv, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ by
          simp only [G, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
          have hlin : ∑ i, (a * q₁ i + b * q₂ i) * loss i + μ * (1 - ∑ i, (a * q₁ i + b * q₂ i)) =
              a * (∑ i, q₁ i * loss i + μ * (1 - ∑ i, q₁ i)) +
                b * (∑ i, q₂ i * loss i + μ * (1 - ∑ i, q₂ i)) := by
            simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
            linear_combination -μ * hab
          have hdiv_ineq := hdiv_conv.2 hq₁ hq₂ ha hb hab
          simp only [smul_eq_mul] at hdiv_ineq; nlinarith [hlam.le]⟩
    have hsup_inf_le : (⨅ μ ∈ (Set.univ : Set ℝ), ⨆ q ∈ B, (G μ q : EReal)) ≤
        ((sSup primSet : ℝ) : EReal) := by
      rw [← hqStar_eq]
      by_cases hsum1 : ∑ i, qStar i = 1
      · exact (iInf₂_le_of_le (0 : ℝ) trivial (by simp [G, hsum1])).trans (EReal.coe_le_coe_iff.mpr
          (le_csSup hprim_bdd ⟨qStar, (hmem_iff qStar).mpr ⟨fun i ↦ (hqStar_B i trivial).1, hsum1⟩,
            rfl⟩))
      · rw [iInf_ereal_univ_add_mul_eq_bot (sub_ne_zero.mpr (Ne.symm hsum1))]; exact bot_le
    obtain ⟨μ_M, _, hG_le⟩ := exists_forall_le_of_iInf₂_iSup₂_le hsup_inf_le
      (by linarith : sSup primSet < sSup primSet + ε / 2)
    refine ⟨μ_M, ?_⟩
    obtain ⟨x, hx_mem, hsum_ge⟩ := exists_mem_scaled_csSup_sub_le (w := fun i ↦ lam * p i)
      (fun i ↦ mul_pos hlam (hp i))
      (S := fun i ↦ (fun t : ℝ ↦ t * ((loss i - μ_M) / lam) - f t) '' Set.Icc 0 ((M : ℝ) / p i))
      (fun i ↦ ⟨_, 0, ⟨le_rfl, div_nonneg (Nat.cast_nonneg M) (hp i).le⟩, rfl⟩) (half_pos hε)
    choose t ht_mem ht_eq using hx_mem
    let q : ι → ℝ := fun i ↦ p i * t i
    have hq_B : q ∈ B := fun i _ ↦ ⟨mul_nonneg (hp i).le (ht_mem i).1,
      (mul_le_mul_of_nonneg_left (ht_mem i).2 (hp i).le).trans_eq (mul_div_cancel₀ _ (hp i).ne')⟩
    have hG_q : G μ_M q = μ_M + ∑ i, lam * p i * x i := by
      simp_rw [← ht_eq]
      simp only [G, fDivergenceFinite_def, q, show ∀ i, p i * t i / p i = t i from
        fun i ↦ mul_div_cancel_left₀ _ (hp i).ne']
      rw [show μ_M * (1 - ∑ i, p i * t i) = ∑ i, μ_M * (p i - p i * t i) by
          rw [← hp_sum, ← Finset.sum_sub_distrib, Finset.mul_sum],
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun i _ ↦ (by field_simp [hlam.ne']; ring :
          p i * t i * loss i - lam * (p i * f (t i)) + μ_M * (p i - p i * t i) =
            lam * p i * (t i * ((loss i - μ_M) / lam) - f (t i)) + μ_M * p i),
        Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, mul_one]; ring
    linarith [hG_le q hq_B]
  obtain ⟨μ₀, hμ₀⟩ := exists_dual_mu_bddAbove hf hf1 loss hlam
  refine le_antisymm (le_csInf ⟨_, ⟨μ₀, hμ₀, rfl⟩⟩ fun d hd ↦ hweak d hd)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  choose μSeq hμSeq using fun k : ℕ ↦ happrox (k + 2) ε (by omega) hε
  have hμ_bounds : ∀ k : ℕ, μSeq k ∈
      Set.Icc (2 * ∑ i, p i * loss i - lam * f 2 - (sSup primSet + ε))
        (sSup primSet + ε + lam * f 0) := fun k ↦ by
    have hsum0 : -lam * f 0 ≤ ∑ i, lam * p i * sSup ((fun t : ℝ ↦
        t * ((loss i - μSeq k) / lam) - f t) '' Set.Icc (0 : ℝ) (((k + 2 : ℕ) : ℝ) / p i)) := by
      rw [show -lam * f 0 = ∑ i, lam * p i * (-f 0) by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hp_sum]; ring]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
        simpa only [zero_mul, zero_sub] using le_csSup (bddAbove_image_icc_of_convexOn hf hf1 _ _)
          ⟨0, ⟨le_rfl, div_nonneg (Nat.cast_nonneg _) (hp i).le⟩, rfl⟩) (mul_pos hlam (hp i)).le
    have hsum2 : 2 * ∑ i, p i * loss i - lam * f 2 - 2 * μSeq k ≤ ∑ i, lam * p i *
        sSup ((fun t : ℝ ↦ t * ((loss i - μSeq k) / lam) - f t) ''
          Set.Icc (0 : ℝ) (((k + 2 : ℕ) : ℝ) / p i)) := by
      rw [show 2 * ∑ i, p i * loss i - lam * f 2 - 2 * μSeq k =
          ∑ i, lam * p i * (2 * ((loss i - μSeq k) / lam) - f 2) by
        rw [Finset.sum_congr rfl fun i _ ↦ (by field_simp [hlam.ne']; ring :
          lam * p i * (2 * ((loss i - μSeq k) / lam) - f 2) =
            2 * (p i * loss i) - lam * f 2 * p i - 2 * μSeq k * p i),
          Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum, hp_sum]; ring]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (mul_pos hlam (hp i)).le
      have hpi1 : p i ≤ 1 :=
        (Finset.single_le_sum (fun j _ ↦ (hp j).le) (Finset.mem_univ i)).trans_eq hp_sum
      have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      exact le_csSup (bddAbove_image_icc_of_convexOn hf hf1 _ _)
        ⟨2, ⟨by norm_num, by rw [le_div_iff₀ (hp i)]; nlinarith⟩, rfl⟩
    have := hμSeq k; exact ⟨by linarith, by linarith⟩
  obtain ⟨μStar, _, φ, hφ_mono, hφ_tendsto⟩ := isCompact_Icc.tendsto_subseq hμ_bounds
  have hpointwise : ∀ t : ι → ℝ, (∀ i, 0 ≤ t i) →
      μStar + ∑ i, lam * p i * (t i * ((loss i - μStar) / lam) - f (t i)) ≤
        sSup primSet + ε := fun t ht ↦ by
    let M₀ : ℕ := ⌈Finset.univ.sup' Finset.univ_nonempty (fun i ↦ t i * p i)⌉₊
    refine le_of_tendsto_of_tendsto (hφ_tendsto.add (tendsto_finset_sum' Finset.univ fun i _ ↦
      tendsto_const_nhds.mul ((tendsto_const_nhds.mul
        ((tendsto_const_nhds.sub hφ_tendsto).div_const lam)).sub tendsto_const_nhds)))
      tendsto_const_nhds ?_
    filter_upwards [Filter.eventually_ge_atTop M₀] with m hm
    have hm_ge : ∀ i, t i ≤ (((φ m + 2 : ℕ) : ℝ) / p i) := fun i ↦ by
      rw [le_div_iff₀ (hp i)]
      linarith [(Finset.le_sup' (fun j ↦ t j * p j) (Finset.mem_univ i)).trans (Nat.le_ceil _),
        (Nat.cast_le.mpr (hm.trans ((hφ_mono.id_le m).trans (Nat.le_add_right _ 2))) :
          (M₀ : ℝ) ≤ ((φ m + 2 : ℕ) : ℝ))]
    have hsum_le : ∑ i, lam * p i * (t i * ((loss i - μSeq (φ m)) / lam) - f (t i)) ≤
        ∑ i, lam * p i * sSup ((fun s : ℝ ↦ s * ((loss i - μSeq (φ m)) / lam) - f s) ''
          Set.Icc (0 : ℝ) (((φ m + 2 : ℕ) : ℝ) / p i)) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (le_csSup (bddAbove_image_icc_of_convexOn hf hf1 _ _) ⟨t i, ⟨ht i, hm_ge i⟩, rfl⟩)
        (mul_pos hlam (hp i)).le
    dsimp only [Function.comp_apply]; linarith [hμSeq (φ m)]
  have hbdd_star : ∀ i, BddAbove {s * ((loss i - μStar) / lam) - f s | s ≥ 0} := fun i ↦ by
    refine ⟨(sSup primSet + ε - μStar + ∑ j ∈ Finset.univ.erase i, lam * p j * f 0) /
      (lam * p i), fun _ ⟨s, hs, h⟩ ↦ h ▸ ?_⟩
    have hpt := hpointwise (Function.update 0 i s) fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using hs
      · simp [hji]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
      show ∑ j ∈ Finset.univ.erase i, lam * p j * (Function.update (0 : ι → ℝ) i s j *
          ((loss j - μStar) / lam) - f (Function.update (0 : ι → ℝ) i s j)) =
          -(∑ j ∈ Finset.univ.erase i, lam * p j * f 0) by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]] at hpt
    rw [le_div_iff₀ (mul_pos hlam (hp i))]; linarith
  refine (csInf_le ⟨sSup primSet, fun d hd ↦ hweak d hd⟩ ⟨μStar, hbdd_star, rfl⟩).trans
    (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  obtain ⟨x, hx_mem, hsum_s⟩ := exists_mem_scaled_csSup_sub_le (w := fun i ↦ lam * p i)
    (fun i ↦ mul_pos hlam (hp i)) (S := fun i ↦ {s * ((loss i - μStar) / lam) - f s | s ≥ 0})
    (fun i ↦ ⟨-f 0, 0, le_rfl, by simp⟩) hδ
  choose s hs0 hs_eq using hx_mem; have hpt_s := hpointwise s hs0; simp_rw [hs_eq] at hpt_s
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ (by rw [fenchelConjugateReal_def]; ring :
    lam * (p i * fenchelConjugateReal f ((loss i - μStar) / lam)) =
      lam * p i * sSup {s * ((loss i - μStar) / lam) - f s | s ≥ 0})]
  linarith

/-- **Ben-Tal–den Hertog $f$-divergence DRO strong duality.** On a finite probability space `(ι, p)`
with `∀ i, 0 < p i`, `∑ i, p i = 1`, convex `f : ℝ → ℝ` on `[0, ∞)` with `f 1 = 0`, and radius
`ρ > 0` (Slater point `q = p`), the worst-case expected loss over the $f$-divergence ball equals
the infimum of the Fenchel dual objective over `lam > 0` and `μ : ℝ`. -/
theorem fDivergenceDRO_strongDuality {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    {p : ι → ℝ} (hp : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    (loss : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    sSup {∑ i, q i * loss i | (q : ι → ℝ)
      (_ : (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ fDivergenceFinite f q p ≤ ρ)} =
      sInf {μ + lam * ρ + lam * ∑ i, p i * fenchelConjugateReal f ((loss i - μ) / lam) |
        (lam : ℝ) (μ : ℝ) (_ : 0 < lam)
          (_ : ∀ i, BddAbove {t * ((loss i - μ) / lam) - f t | t ≥ 0})} := by
  obtain ⟨fBar, hfBar_conv, hfBar_cont, hfBar1, hfBar_pos, hfBar_le, hbdd_iff, hconj_eq⟩ :=
    convexOn_ici_exists_rightCont_hull hf hf1
  let S := {∑ i, q i * loss i | (q : ι → ℝ)
    (_ : (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ fDivergenceFinite f q p ≤ ρ)}
  let SBar := {∑ i, q i * loss i | (q : ι → ℝ)
    (_ : (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ fDivergenceFinite fBar q p ≤ ρ)}
  let DBar : Set ℝ :=
    {μ + lam * ρ + lam * ∑ i, p i * fenchelConjugateReal fBar ((loss i - μ) / lam) |
      (lam : ℝ) (μ : ℝ) (_ : 0 < lam)
        (_ : ∀ i, BddAbove {t * ((loss i - μ) / lam) - fBar t | t ≥ 0})}
  have hSBar_ne : SBar.Nonempty :=
    ⟨∑ i, p i * loss i, p, ⟨fun i ↦ (hp i).le, hp_sum, by simp [hfBar1, hρ.le]⟩, rfl⟩
  have hSBar_bdd : BddAbove SBar := bddAbove_probLossSet loss _
  let Δ : Set (ι → ℝ) := Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ))
  have hmem_iff : ∀ q : ι → ℝ, q ∈ Δ ↔ (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 :=
    fun _ ↦ Convexity.StdSimplex.mem_range_toFun_comp_weights_iff
  have hΔ_conv : Convex ℝ Δ := Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ ι
  have hdiv_conv :=
    fDivergenceFinite_convexOn hfBar_conv hp hΔ_conv fun q hq ↦ ((hmem_iff q).mp hq).1
  have hprim_eq : sSup S = sSup SBar := by
    refine le_antisymm (csSup_le ⟨_, p, ⟨fun i ↦ (hp i).le, hp_sum, by simp [hf1, hρ.le]⟩, rfl⟩
      fun _ ⟨q, ⟨hq, hq_sum, hdiv⟩, h⟩ ↦ h ▸ le_csSup hSBar_bdd ⟨q, ⟨hq, hq_sum,
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (hfBar_le _ (div_nonneg (hq i) (hp i).le)) (hp i).le).trans hdiv⟩, rfl⟩)
      (csSup_le hSBar_ne ?_)
    rintro _ ⟨q, ⟨hq, hq_sum, hdiv_bar⟩, rfl⟩
    have hcont_θ : Continuous fun θ : ℝ ↦
        (1 - θ) * ∑ i, q i * loss i + θ * ∑ i, p i * loss i := by fun_prop
    have htend_θ : Tendsto (fun θ : ℝ ↦ (1 - θ) * ∑ i, q i * loss i + θ * ∑ i, p i * loss i)
        (𝓝[>] (0 : ℝ)) (𝓝 (∑ i, q i * loss i)) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
        (hcont_θ.continuousAt (x := 0)).tendsto
    refine le_of_tendsto htend_θ ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
    let qθ : ι → ℝ := (1 - θ) • q + θ • p
    have hqθ_pos : ∀ i, 0 < qθ i := fun i ↦ by
      simp only [qθ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_nonneg (sub_pos.mpr hθ.2).le (hq i), mul_pos hθ.1 (hp i)]
    have hqθ_sum : ∑ i, qθ i = 1 := by
      simp only [qθ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hq_sum, hp_sum]; ring
    have hdiv_le : fDivergenceFinite f qθ p ≤ ρ := by
      rw [show fDivergenceFinite f qθ p = fDivergenceFinite fBar qθ p from
        Finset.sum_congr rfl fun i _ ↦ by rw [hfBar_pos _ (div_pos (hqθ_pos i) (hp i))]]
      have hconv := hdiv_conv.2 ((hmem_iff q).mpr ⟨hq, hq_sum⟩)
        ((hmem_iff p).mpr ⟨fun i ↦ (hp i).le, hp_sum⟩)
        (sub_pos.mpr hθ.2).le hθ.1.le (by ring)
      simp only [smul_eq_mul, fDivergenceFinite_self hfBar1] at hconv; nlinarith [hθ.1, hθ.2]
    rw [show (1 - θ) * ∑ i, q i * loss i + θ * ∑ i, p i * loss i = ∑ i, qθ i * loss i by
      simp only [qθ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]]
    exact le_csSup (bddAbove_probLossSet loss _) ⟨qθ, ⟨fun i ↦ (hqθ_pos i).le, hqθ_sum, hdiv_le⟩,
      rfl⟩
  have hdual_eq : DBar =
      {μ + lam * ρ + lam * ∑ i, p i * fenchelConjugateReal f ((loss i - μ) / lam) |
        (lam : ℝ) (μ : ℝ) (_ : 0 < lam)
          (_ : ∀ i, BddAbove {t * ((loss i - μ) / lam) - f t | t ≥ 0})} := by
    ext v; simp only [DBar, Set.mem_ofPred_eq]
    exact ⟨fun ⟨l, μ, hl, hb, h⟩ ↦
        ⟨l, μ, hl, fun i ↦ (hbdd_iff _).mpr (hb i), by simpa [hconj_eq] using h⟩,
      fun ⟨l, μ, hl, hb, h⟩ ↦
        ⟨l, μ, hl, fun i ↦ (hbdd_iff _).mp (hb i), by simpa [hconj_eq] using h⟩⟩
  change sSup S = _; rw [hprim_eq, ← hdual_eq]
  have hweak : ∀ d ∈ DBar, sSup SBar ≤ d := by
    rintro _ ⟨lam, μ, hlam, hbdd_μ, rfl⟩
    exact csSup_le hSBar_ne fun _ ⟨q, ⟨hq, hq_sum, hdiv⟩, h⟩ ↦
      h ▸ fDivergenceDRO_weakDuality fBar hp loss hq hq_sum hdiv hlam hbdd_μ
  have := nonempty_of_sum_eq_one hp_sum
  obtain ⟨μ₀, hμ₀⟩ := exists_dual_mu_bddAbove hfBar_conv hfBar1 loss zero_lt_one
  let L : ℝ → (ι → ℝ) → ℝ := fun lam q ↦ ∑ i, q i * loss i + lam * (ρ - fDivergenceFinite fBar q p)
  have hdiv_cont := fDivergenceFinite_continuousOn hfBar_cont hp (s := Δ)
    fun q hq ↦ ((hmem_iff q).mp hq).1
  obtain ⟨qStar, hqStar_mem, hqStar_eq⟩ :=
    Optimization.exists_iInf_eq_iInf_iSup_of_convexOn_concaveOn (L := L) (Y := Δ)
      ⟨p, (hmem_iff p).mpr ⟨fun i ↦ (hp i).le, hp_sum⟩⟩ hΔ_conv (isCompact_stdSimplexRange ι)
      (fun q _ ↦ by unfold L; fun_prop) (fun q _ ↦ convexOn_affine_real (convex_Ici 0) _ _)
      (fun _ _ ↦ (by fun_prop : ContinuousOn (fun q : ι → ℝ ↦ ∑ i, q i * loss i) _).add
        (continuousOn_const.mul (continuousOn_const.sub hdiv_cont)))
      fun lam hlam ↦ ⟨hΔ_conv, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ by
        simp only [L, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
        have hsum_lin : ∑ i, (a * q₁ i + b * q₂ i) * loss i + lam * ρ =
            a * (∑ i, q₁ i * loss i + lam * ρ) + b * (∑ i, q₂ i * loss i + lam * ρ) := by
          simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
          linear_combination -(lam * ρ) * hab
        have hdiv_ineq := hdiv_conv.2 hq₁ hq₂ ha hb hab
        simp only [smul_eq_mul] at hdiv_ineq; nlinarith [show 0 ≤ lam from hlam]⟩
  have hminimax_le : (⨅ lam ∈ Set.Ici (0 : ℝ), ⨆ q ∈ Δ, (L lam q : EReal)) ≤
      ((sSup SBar : ℝ) : EReal) := by
    rw [← hqStar_eq]
    by_cases hfeas : fDivergenceFinite fBar qStar p ≤ ρ
    · have ⟨hqStar0, hqStar1⟩ := (hmem_iff qStar).mp hqStar_mem
      exact (iInf₂_le_of_le (0 : ℝ) le_rfl (by simp [L])).trans (EReal.coe_le_coe_iff.mpr
        (le_csSup hSBar_bdd ⟨qStar, ⟨hqStar0, hqStar1, hfeas⟩, rfl⟩))
    · push Not at hfeas; rw [iInf_ereal_ici_add_mul_eq_bot (sub_neg.mpr hfeas)]; exact bot_le
  refine le_antisymm (le_csInf ⟨_, 1, μ₀, zero_lt_one, hμ₀, rfl⟩ fun d hd ↦ hweak d hd)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨lam₀, hlam₀_ge, hL₀⟩ := exists_forall_le_of_iInf₂_iSup₂_le hminimax_le
    (by linarith : sSup SBar < sSup SBar + ε / 3)
  let lam₁ : ℝ := max lam₀ (ε / (3 * ρ))
  have hlam₁_pos : 0 < lam₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hL_lam₁ : ∀ q ∈ Δ, L lam₁ q ≤ sSup SBar + 2 * ε / 3 := fun q hq ↦ by
    have ⟨hq0, hq1⟩ := (hmem_iff q).mp hq
    have hdiv_nonneg := fDivergenceFinite_nonneg_of_pos hfBar_conv hfBar1 hp hp_sum hq0 hq1
    by_cases hcmp : lam₀ ≤ ε / (3 * ρ)
    · have hlam₁_eq : lam₁ = ε / (3 * ρ) := max_eq_right hcmp
      have hstep : (lam₁ - lam₀) * (ρ - fDivergenceFinite fBar q p) ≤ ε / 3 :=
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith [hlam₁_eq])).trans
          ((mul_le_mul_of_nonneg_right (by linarith [hlam₁_eq, show 0 ≤ lam₀ from hlam₀_ge])
            hρ.le).trans_eq (by field_simp [hρ.ne']))
      linarith [hL₀ q hq, show L lam₁ q = L lam₀ q + (lam₁ - lam₀) *
        (ρ - fDivergenceFinite fBar q p) by simp only [L]; ring]
    · push Not at hcmp; simp only [lam₁, max_eq_left hcmp.le]; linarith [hL₀ q hq]
  have hinner_le : sSup {∑ i, q i * loss i - lam₁ * fDivergenceFinite fBar q p |
      q ∈ Δ} ≤ sSup SBar + 2 * ε / 3 - lam₁ * ρ := by
    refine csSup_le ⟨_, p, (hmem_iff p).mpr ⟨fun i ↦ (hp i).le, hp_sum⟩, rfl⟩ ?_
    rintro _ ⟨q, hq, rfl⟩; have := hL_lam₁ q hq; simp only [L] at this; linarith
  rw [fDivergence_inner_duality hfBar_conv hfBar_cont hfBar1 hp hp_sum loss hlam₁_pos] at hinner_le
  obtain ⟨μ₁, hμ₁⟩ := exists_dual_mu_bddAbove hfBar_conv hfBar1 loss hlam₁_pos
  obtain ⟨_, ⟨μStar, hbddStar, rfl⟩, hμ_lt⟩ := exists_lt_of_csInf_lt
    (s := {μ + lam₁ * ∑ i, p i * fenchelConjugateReal fBar ((loss i - μ) / lam₁) |
      (μ : ℝ) (_ : ∀ i, BddAbove {t * ((loss i - μ) / lam₁) - fBar t | t ≥ 0})})
    ⟨_, μ₁, hμ₁, rfl⟩ (by linarith : sInf _ < sSup SBar + ε - lam₁ * ρ)
  exact (csInf_le ⟨sSup SBar, fun d hd ↦ hweak d hd⟩
    ⟨lam₁, μStar, hlam₁_pos, hbddStar, rfl⟩).trans (by linarith)

end FDivergenceStrongDuality

/-! ### 2a. Specializations: Kullback–Leibler and CVaR DRO -/

private lemma klGen_mul_sub_le (y t : ℝ) (ht : 0 ≤ t) :
    t * y - InformationTheory.klGen t ≤ Real.exp y - 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [InformationTheory.klGen_zero, zero_mul, zero_sub]; linarith [Real.exp_pos y]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos y) ht_pos)
    rw [Real.log_div (Real.exp_ne_zero y) ht_pos.ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ht_pos.le
    rw [show t * (Real.exp y / t - 1) = Real.exp y - t by field_simp [ht_pos.ne']] at hmul
    rw [InformationTheory.klGen_def]; linarith

/-- Fenchel conjugate of `InformationTheory.klGen`: $\phi_{\mathrm{KL}}^*(y) = e^y - 1$ for all
`y : ℝ`. -/
@[simp]
theorem fenchelConjugateReal_klGen (y : ℝ) :
    fenchelConjugateReal InformationTheory.klGen y = Real.exp y - 1 := by
  rw [fenchelConjugateReal_def]
  exact le_antisymm (csSup_le ⟨-1, 0, le_rfl, by simp [InformationTheory.klGen_zero]⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact klGen_mul_sub_le y t ht))
    (le_csSup ⟨Real.exp y - 1, by rintro _ ⟨t, ht, rfl⟩; exact klGen_mul_sub_le y t ht⟩
      ⟨Real.exp y, (Real.exp_pos y).le, by simp [InformationTheory.klGen_def]; ring⟩)

/-- **Kullback–Leibler DRO entropic / log-sum-exp strong duality.** On a finite probability space
`(ι, p)` with `∀ i, 0 < p i`, `∑ i, p i = 1`, and radius `ρ > 0`, the worst-case expected loss over
the KL divergence ball (using `InformationTheory.klGen`) equals the entropic risk / log-sum-exp
dual `sInf {lam * ρ + lam * Real.log (∑ i, p i * Real.exp (loss i / lam)) | lam > 0}`. -/
theorem klDRO_logSumExp_duality {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1) (loss : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    sSup {∑ i, q i * loss i | (q : ι → ℝ)
      (_ : (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
        fDivergenceFinite InformationTheory.klGen q p ≤ ρ)} =
      sInf {lam * ρ + lam * Real.log (∑ i, p i * Real.exp (loss i / lam)) | lam > 0} := by
  have := nonempty_of_sum_eq_one hp_sum
  rw [fDivergenceDRO_strongDuality
    InformationTheory.isStrictBregmanGenerator_klGen.isBregmanGenerator.1
    InformationTheory.klGen_one hp hp_sum loss hρ]
  let S1 : Set ℝ :=
    {μ + lam * ρ + lam * ∑ i, p i * fenchelConjugateReal InformationTheory.klGen
      ((loss i - μ) / lam) |
      (lam : ℝ) (μ : ℝ) (_ : 0 < lam)
        (_ : ∀ i, BddAbove {t * ((loss i - μ) / lam) - InformationTheory.klGen t | t ≥ 0})}
  let S2 : Set ℝ := {lam * ρ + lam * Real.log (∑ i, p i * Real.exp (loss i / lam)) | lam > 0}
  have hS1_bdd : BddBelow S1 := ⟨∑ i, p i * loss i, fun _ ⟨lam, μ, hlam, hbdd, h⟩ ↦
    h ▸ fDivergenceDRO_weakDuality InformationTheory.klGen hp loss (fun i ↦ (hp i).le) hp_sum
      (by simp [InformationTheory.klGen_one, hρ.le]) hlam hbdd⟩
  have hS2_ne : S2.Nonempty := ⟨_, 1, zero_lt_one, rfl⟩
  have hS2_sub : S2 ⊆ S1 := by
    rintro _ ⟨lam, hlam, rfl⟩
    let S : ℝ := ∑ i, p i * Real.exp (loss i / lam)
    have hS_pos : 0 < S := Finset.sum_pos (fun i _ ↦ mul_pos (hp i) (Real.exp_pos _))
      Finset.univ_nonempty
    let μStar : ℝ := lam * Real.log S
    refine ⟨lam, μStar, hlam, fun i ↦ ⟨Real.exp ((loss i - μStar) / lam) - 1,
      fun _ ⟨t, ht, h⟩ ↦ h ▸ klGen_mul_sub_le _ t ht⟩, ?_⟩
    simp only [fenchelConjugateReal_klGen]
    rw [Finset.sum_congr rfl fun i _ ↦ (by
        rw [show (loss i - μStar) / lam = -Real.log S + loss i / lam by
            simp only [μStar]; field_simp [hlam.ne']; ring,
          Real.exp_add, Real.exp_neg, Real.exp_log hS_pos]; ring :
        p i * (Real.exp ((loss i - μStar) / lam) - 1) =
          S⁻¹ * (p i * Real.exp (loss i / lam)) - p i),
      Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, inv_mul_cancel₀ hS_pos.ne', sub_self,
      mul_zero]; linarith
  refine le_antisymm (csInf_le_csInf hS1_bdd hS2_ne hS2_sub) (le_csInf (hS2_ne.mono hS2_sub) ?_)
  rintro _ ⟨lam, μ, hlam, _, rfl⟩; simp only [fenchelConjugateReal_klGen]
  let S : ℝ := ∑ i, p i * Real.exp (loss i / lam)
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ ↦ mul_pos (hp i) (Real.exp_pos _))
    Finset.univ_nonempty
  have hlog := Real.log_le_sub_one_of_pos (mul_pos (Real.exp_pos (-μ / lam)) hS_pos)
  rw [Real.log_mul (Real.exp_ne_zero _) hS_pos.ne', Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hlam.le
  rw [show lam * (-μ / lam + Real.log S) = -μ + lam * Real.log S by field_simp [hlam.ne']] at hmul
  have hsum_eq : ∑ i, p i * (Real.exp ((loss i - μ) / lam) - 1) = Real.exp (-μ / lam) * S - 1 := by
    rw [Finset.sum_congr rfl fun i _ ↦ (by
      rw [show (loss i - μ) / lam = -μ / lam + loss i / lam by ring, Real.exp_add]; ring :
      p i * (Real.exp ((loss i - μ) / lam) - 1) =
        Real.exp (-μ / lam) * (p i * Real.exp (loss i / lam)) - p i),
      Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum]
  exact (csInf_le (hS1_bdd.mono hS2_sub) ⟨lam, hlam, rfl⟩).trans (by rw [hsum_eq]; linarith)

/-- CVaR divergence generator $\phi_{\mathrm{CVaR},\alpha}(t) = \max(0, t - (1 - \alpha)^{-1})$. -/
@[expose] noncomputable def cvarGenerator (α t : ℝ) : ℝ := max 0 (t - (1 - α)⁻¹)

/-- Definitional equality for `cvarGenerator`. -/
theorem cvarGenerator_def (α t : ℝ) : cvarGenerator α t = max 0 (t - (1 - α)⁻¹) := rfl

@[simp] theorem cvarGenerator_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : cvarGenerator α 1 = 0 := by
  rw [cvarGenerator_def, max_eq_left_iff]
  linarith [(one_lt_inv₀ (by linarith)).mpr (by linarith : 1 - α < 1)]

/-- Convexity of `cvarGenerator α` on `[0, ∞)`. -/
theorem convexOn_cvarGenerator (α : ℝ) : ConvexOn ℝ (Set.Ici 0) (cvarGenerator α) :=
  ((convexOn_const 0 (convex_Ici 0)).sup
    ((convexOn_id (convex_Ici (0 : ℝ))).add_const (-(1 - α)⁻¹))).congr
    fun _ _ ↦ by simp [cvarGenerator_def, sub_eq_add_neg]

private lemma cvarGenerator_mul_sub_le {α y : ℝ} (hy : y ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    t * y - cvarGenerator α t ≤ (1 - α)⁻¹ * max y 0 := by
  rw [cvarGenerator_def]
  by_cases hy0 : y ≤ 0
  · rw [max_eq_right hy0, mul_zero]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht hy0, le_max_left (0 : ℝ) (t - (1 - α)⁻¹)]
  · push Not at hy0; rw [max_eq_left hy0.le]
    by_cases htc : t ≤ (1 - α)⁻¹
    · linarith [mul_le_mul_of_nonneg_right htc hy0.le, le_max_left (0 : ℝ) (t - (1 - α)⁻¹)]
    · push Not at htc
      linarith [le_max_right (0 : ℝ) (t - (1 - α)⁻¹),
        mul_le_mul_of_nonneg_right htc.le (by linarith : 0 ≤ 1 - y)]

/-- Fenchel conjugate of `cvarGenerator α` when `α < 1` and `y ≤ 1`. -/
theorem fenchelConjugateReal_cvarGenerator_of_le_one {α y : ℝ} (hα1 : α < 1) (hy : y ≤ 1) :
    fenchelConjugateReal (cvarGenerator α) y = (1 - α)⁻¹ * max y 0 := by
  have hc_pos : 0 < (1 - α)⁻¹ := inv_pos.mpr (by linarith)
  have hbdd : BddAbove {t * y - cvarGenerator α t | t ≥ 0} :=
    ⟨(1 - α)⁻¹ * max y 0, fun _ ⟨t, ht, h⟩ ↦ h ▸ cvarGenerator_mul_sub_le hy t ht⟩
  have h0 : (0 : ℝ) ∈ {t * y - cvarGenerator α t | t ≥ 0} :=
    ⟨0, le_rfl, by rw [cvarGenerator_def, max_eq_left (by linarith)]; ring⟩
  rw [fenchelConjugateReal_def]
  refine le_antisymm (csSup_le ⟨0, h0⟩ fun _ ⟨t, ht, h⟩ ↦ h ▸ cvarGenerator_mul_sub_le hy t ht) ?_
  by_cases hy0 : y ≤ 0
  · rw [max_eq_right hy0, mul_zero]; exact le_csSup hbdd h0
  · push Not at hy0; rw [max_eq_left hy0.le]
    exact le_csSup hbdd ⟨(1 - α)⁻¹, hc_pos.le, by simp [cvarGenerator_def]⟩

private lemma bddAbove_cvarGenerator_iff {α y : ℝ} (hα1 : α < 1) :
    BddAbove {t * y - cvarGenerator α t | t ≥ 0} ↔ y ≤ 1 := by
  have hc_pos : 0 < (1 - α)⁻¹ := inv_pos.mpr (by linarith)
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun hy ↦
    ⟨(1 - α)⁻¹ * max y 0, fun _ ⟨t, ht, h⟩ ↦ h ▸ cvarGenerator_mul_sub_le hy t ht⟩⟩
  by_contra hy; push Not at hy
  set t : ℝ := max (1 - α)⁻¹ ((B + 1 - (1 - α)⁻¹) / (y - 1))
  have htc : (1 - α)⁻¹ ≤ t := le_max_left _ _
  have ht_eval : t * y - cvarGenerator α t = t * (y - 1) + (1 - α)⁻¹ := by
    rw [cvarGenerator_def, max_eq_right (by linarith)]; ring
  have h2 := (div_le_iff₀ (sub_pos.mpr hy)).mp (le_max_right _ _ : _ ≤ t)
  exact not_lt_of_ge (hB ⟨t, hc_pos.le.trans htc, rfl⟩) (by linarith)

/-- **Regularized CVaR $f$-divergence DRO strong duality.** For `0 < α < 1` and `0 < ρ`, the
worst-case expected loss over the `cvarGenerator α` divergence ball equals the infimum over
`lam > 0` and `μ : ℝ` with `∀ i, loss i - μ ≤ lam` of
`μ + lam * ρ + (1 - α)⁻¹ * ∑ i, p i * max (loss i - μ) 0`. -/
theorem cvarDRO_regularized_duality {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1) (loss : ι → ℝ)
    {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) :
    sSup {∑ i, q i * loss i | (q : ι → ℝ)
      (_ : (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ fDivergenceFinite (cvarGenerator α) q p ≤ ρ)} =
      sInf {μ + lam * ρ + (1 - α)⁻¹ * ∑ i, p i * max (loss i - μ) 0 |
        (lam : ℝ) (μ : ℝ) (_ : 0 < lam) (_ : ∀ i, loss i - μ ≤ lam)} := by
  rw [fDivergenceDRO_strongDuality (convexOn_cvarGenerator α)
    (cvarGenerator_one hα0 hα1) hp hp_sum loss hρ]
  have hsum_eq : ∀ (lam μ : ℝ), 0 < lam → (∀ i, loss i - μ ≤ lam) →
      lam * ∑ i, p i * fenchelConjugateReal (cvarGenerator α) ((loss i - μ) / lam) =
        (1 - α)⁻¹ * ∑ i, p i * max (loss i - μ) 0 := fun lam μ hlam hy_le ↦ by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fenchelConjugateReal_cvarGenerator_of_le_one hα1 ((div_le_one hlam).mpr (hy_le i)),
      show max ((loss i - μ) / lam) 0 = max (loss i - μ) 0 / lam by
        rcases le_or_gt (loss i - μ) 0 with hle | hgt
        · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hle hlam.le), max_eq_right hle, zero_div]
        · rw [max_eq_left (div_pos hgt hlam).le, max_eq_left hgt.le]]
    field_simp [hlam.ne']
  congr 1; ext val; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨lam, μ, hlam, hbdd, h⟩ ↦
      have hy_le := fun i ↦ (div_le_one hlam).mp ((bddAbove_cvarGenerator_iff hα1).mp (hbdd i))
      ⟨lam, μ, hlam, hy_le, by rw [← hsum_eq lam μ hlam hy_le, h]⟩,
    fun ⟨lam, μ, hlam, hy_le, h⟩ ↦
      ⟨lam, μ, hlam, fun i ↦ (bddAbove_cvarGenerator_iff hα1).mpr ((div_le_one hlam).mpr (hy_le i)),
        by rw [hsum_eq lam μ hlam hy_le, h]⟩⟩

/-- **Rockafellar–Uryasev CVaR dual representation.** For confidence level `0 < α < 1` on a finite
probability space `(ι, p)` (`∀ i, 0 ≤ p i`, `∑ i, p i = 1`), the worst-case expected loss over the
CVaR likelihood-ratio ambiguity set
`{q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∀ i, q i ≤ (1 - α)⁻¹ * p i}` (generated by the indicator
divergence of `[0, (1 - α)⁻¹]`) equals
`sInf {μ + (1 - α)⁻¹ * ∑ i, p i * max (loss i - μ) 0 | μ : ℝ}`. -/
theorem cvarDRO_duality {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (loss : ι → ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    sSup {∑ i, q i * loss i | (q : ι → ℝ)
      (_ : (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∀ i, q i ≤ (1 - α)⁻¹ * p i)} =
      sInf {μ + (1 - α)⁻¹ * ∑ i, p i * max (loss i - μ) 0 | μ : ℝ} := by
  have hc_gt1 : 1 < (1 - α)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
  have hc_pos : 0 < (1 - α)⁻¹ := zero_lt_one.trans hc_gt1
  let primSet : Set ℝ := {∑ i, q i * loss i | (q : ι → ℝ)
    (_ : (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∀ i, q i ≤ (1 - α)⁻¹ * p i)}
  let dualSet : Set ℝ := {μ + (1 - α)⁻¹ * ∑ i, p i * max (loss i - μ) 0 | μ : ℝ}
  have hweak : ∀ d ∈ dualSet, sSup primSet ≤ d := by
    rintro _ ⟨μ, rfl⟩
    refine csSup_le ⟨∑ i, p i * loss i, p, ⟨hp, hp_sum, fun i ↦ by nlinarith [hp i]⟩, rfl⟩
      fun _ ⟨q, ⟨hq, hq_sum, hq_cap⟩, h⟩ ↦ h ▸ ?_
    have hsum : ∑ i, q i * (loss i - μ) ≤ ∑ i, (1 - α)⁻¹ * p i * max (loss i - μ) 0 :=
      Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_left (le_max_left _ _) (hq i)).trans
        (mul_le_mul_of_nonneg_right (hq_cap i) (le_max_right _ _))
    rw [show ∑ i, q i * (loss i - μ) = ∑ i, q i * loss i - μ by
        simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum],
      show ∑ i, (1 - α)⁻¹ * p i * max (loss i - μ) 0 =
        ∑ i, (1 - α)⁻¹ * (p i * max (loss i - μ) 0) from Finset.sum_congr rfl fun _ _ ↦ by ring,
      ← Finset.mul_sum] at hsum; linarith
  let B : Set (ι → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (0 : ℝ) ((1 - α)⁻¹ * p i)
  have hB_conv : Convex ℝ B := convex_pi fun _ _ ↦ convex_Icc _ _
  let G : ℝ → (ι → ℝ) → ℝ := fun μ q ↦ ∑ i, q i * loss i + μ * (1 - ∑ i, q i)
  obtain ⟨qStar, hqStar_B, hqStar_eq⟩ :=
    Optimization.exists_iInf_eq_iInf_iSup_of_convexOn_concaveOn (L := G) (Y := B)
      ⟨fun _ ↦ 0, fun i _ ↦ ⟨le_rfl, mul_nonneg hc_pos.le (hp i)⟩⟩ hB_conv
      (isCompact_univ_pi fun _ ↦ isCompact_Icc) (fun q _ ↦ by unfold G; fun_prop)
      (fun q _ ↦ convexOn_affine_real convex_univ _ _) (fun μ _ ↦ by unfold G; fun_prop)
      fun μ _ ↦ ⟨hB_conv, fun _ _ _ _ _ _ _ _ hab ↦ by
        simp only [G, smul_eq_mul, Pi.add_apply, Pi.smul_apply, add_mul, mul_assoc,
          Finset.sum_add_distrib, ← Finset.mul_sum]; exact le_of_eq (by linear_combination μ * hab)⟩
  have hminimax_le : (⨅ μ ∈ (Set.univ : Set ℝ), ⨆ q ∈ B, (G μ q : EReal)) ≤
      ((sSup primSet : ℝ) : EReal) := by
    rw [← hqStar_eq]
    by_cases hsum1 : ∑ i, qStar i = 1
    · exact (iInf₂_le_of_le (0 : ℝ) trivial (by simp [G])).trans (EReal.coe_le_coe_iff.mpr
        (le_csSup (bddAbove_probLossSet loss _) ⟨qStar, ⟨fun i ↦ (hqStar_B i trivial).1, hsum1,
          fun i ↦ (hqStar_B i trivial).2⟩, rfl⟩))
    · rw [iInf_ereal_univ_add_mul_eq_bot (sub_ne_zero.mpr (Ne.symm hsum1))]; exact bot_le
  refine le_antisymm (le_csInf ⟨_, ⟨0, rfl⟩⟩ fun d hd ↦ hweak d hd)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨μStar, _, hG_le⟩ := exists_forall_le_of_iInf₂_iSup₂_le hminimax_le
    (by linarith : sSup primSet < sSup primSet + ε)
  let qOpt : ι → ℝ := fun i ↦ if 0 ≤ loss i - μStar then (1 - α)⁻¹ * p i else 0
  have hqOpt_eval : G μStar qOpt = μStar + (1 - α)⁻¹ * ∑ i, p i * max (loss i - μStar) 0 := by
    rw [show G μStar qOpt = μStar + ∑ i, qOpt i * (loss i - μStar) by
      simp only [G, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring,
      Finset.sum_congr rfl fun i _ ↦ (by
        dsimp only [qOpt]; split_ifs with hpos
        · rw [max_eq_left hpos]; ring
        · push Not at hpos; rw [max_eq_right hpos.le]; ring :
        qOpt i * (loss i - μStar) = (1 - α)⁻¹ * (p i * max (loss i - μStar) 0)),
      ← Finset.mul_sum]
  exact (csInf_le ⟨sSup primSet, fun d hd ↦ hweak d hd⟩ ⟨μStar, rfl⟩).trans
    (hqOpt_eval ▸ hG_le qOpt fun i _ ↦ by
      dsimp only [qOpt]; split_ifs
      · exact ⟨mul_nonneg hc_pos.le (hp i), le_rfl⟩
      · exact ⟨le_rfl, mul_nonneg hc_pos.le (hp i)⟩)

/-! ### 3. Kantorovich–Wasserstein DRO Strong Duality & Lipschitz Regularization -/

/-- **Kantorovich–Wasserstein DRO strong duality on finite support.** Given an empirical sample
`ξ : Fin n → Z` (`0 < n`) on a nonempty finite ground space `Z`, a ground cost `c` vanishing on the
diagonal (nonnegativity is not required), a loss function `loss : Z → ℝ`, and radius `ε ≥ 0`, the
worst-case expected loss over the Wasserstein ambiguity set coincides with the Kantorovich dual
infimum over `lam ≥ 0`. -/
theorem wassersteinDRO_kantorovich_strongDuality
    {Z : Type*} [Fintype Z] [Nonempty Z] {n : ℕ} [NeZero n]
    (ξ : Fin n → Z) (c : Z → Z → ℝ) (hc_diag : ∀ z, c z z = 0)
    (loss : Z → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    sSup {∑ z, q z * loss z | (q : Z → ℝ)
      (_ : (∀ z, 0 ≤ q z) ∧ ∑ z, q z = 1 ∧
        ∃ π : Z × Fin n → ℝ, (∀ z i, 0 ≤ π (z, i)) ∧ (∀ z, ∑ i, π (z, i) = q z) ∧
          (∀ i, ∑ z, π (z, i) = (n : ℝ)⁻¹) ∧ ∑ z, ∑ i, π (z, i) * c z (ξ i) ≤ ε)} =
      sInf {lam * ε + (n : ℝ)⁻¹ * ∑ i : Fin n,
        Finset.univ.sup' Finset.univ_nonempty (fun z ↦ loss z - lam * c z (ξ i)) | lam ≥ 0} := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let primSet : Set ℝ := {∑ z, q z * loss z | (q : Z → ℝ)
    (_ : (∀ z, 0 ≤ q z) ∧ ∑ z, q z = 1 ∧
      ∃ π : Z × Fin n → ℝ, (∀ z i, 0 ≤ π (z, i)) ∧ (∀ z, ∑ i, π (z, i) = q z) ∧
        (∀ i, ∑ z, π (z, i) = (n : ℝ)⁻¹) ∧ ∑ z, ∑ i, π (z, i) * c z (ξ i) ≤ ε)}
  let dualSet : Set ℝ := {lam * ε + (n : ℝ)⁻¹ * ∑ i : Fin n,
    Finset.univ.sup' Finset.univ_nonempty (fun z ↦ loss z - lam * c z (ξ i)) | lam ≥ 0}
  have hsum_split : ∀ (lam : ℝ) (π : Z × Fin n → ℝ),
      ∑ i : Fin n, ∑ z : Z, π (z, i) * (loss z - lam * c z (ξ i)) =
        ∑ z, ∑ i, π (z, i) * loss z - lam * ∑ z, ∑ i, π (z, i) * c z (ξ i) := fun lam π ↦ by
    rw [Finset.sum_comm (f := fun z i ↦ π (z, i) * loss z),
      Finset.sum_comm (f := fun z i ↦ π (z, i) * c z (ξ i)), Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun z _ ↦ by ring
  let π₀ : Z × Fin n → ℝ := fun p ↦ if p.1 = ξ p.2 then (n : ℝ)⁻¹ else 0
  have hπ₀_nonneg : ∀ z i, 0 ≤ π₀ (z, i) := fun z i ↦ by dsimp [π₀]; split_ifs <;> positivity
  have hπ₀_col : ∀ i, ∑ z, π₀ (z, i) = (n : ℝ)⁻¹ := fun i ↦ by simp [π₀]
  have hprim_ne : primSet.Nonempty := ⟨_, fun z ↦ ∑ i, π₀ (z, i),
    ⟨fun z ↦ Finset.sum_nonneg fun i _ ↦ hπ₀_nonneg z i,
      by rw [Finset.sum_comm]; simp_rw [hπ₀_col]; simp [mul_inv_cancel₀ hn_pos.ne'],
      π₀, hπ₀_nonneg, fun _ ↦ rfl, hπ₀_col, by
        rw [Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun i _ ↦ by
          dsimp [π₀]; split_ifs with hzi
          · subst hzi; simp [hc_diag]
          · simp]; exact hε⟩, rfl⟩
  have hweak : ∀ d ∈ dualSet, sSup primSet ≤ d := by
    rintro _ ⟨lam, hlam, rfl⟩; refine csSup_le hprim_ne ?_
    rintro _ ⟨q, ⟨_, _, π, hπ_nonneg, hπ_row, hπ_col, hπ_cost⟩, rfl⟩
    have hsum_bound : ∑ i : Fin n, ∑ z : Z, π (z, i) * (loss z - lam * c z (ξ i)) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          Finset.univ.sup' Finset.univ_nonempty (fun w ↦ loss w - lam * c w (ξ i)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      set M_i := Finset.univ.sup' Finset.univ_nonempty (fun w ↦ loss w - lam * c w (ξ i))
      have hi : ∑ z : Z, π (z, i) * (loss z - lam * c z (ξ i)) ≤ ∑ z : Z, π (z, i) * M_i :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (f := fun w ↦ loss w - lam * c w (ξ i)) (Finset.mem_univ z))
          (hπ_nonneg z i)
      rwa [← Finset.sum_mul, hπ_col i] at hi
    have hq_eq : ∑ z, q z * loss z = ∑ z, ∑ i, π (z, i) * loss z := by
      simp_rw [← hπ_row, Finset.sum_mul]
    linarith [hsum_split lam π, mul_le_mul_of_nonneg_left hπ_cost hlam]
  let transpSet : Set (Z × Fin n → ℝ) :=
    {π | (∀ z i, 0 ≤ π (z, i)) ∧ ∀ i, ∑ z, π (z, i) = (n : ℝ)⁻¹}
  have htransp_conv : Convex ℝ transpSet := by
    rintro π₁ ⟨h1a, h1b⟩ π₂ ⟨h2a, h2b⟩ a b ha hb hab
    refine ⟨fun z i ↦ add_nonneg (mul_nonneg ha (h1a z i)) (mul_nonneg hb (h2a z i)), fun i ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h1b i, h2b i]; linear_combination hab * (n : ℝ)⁻¹
  have htransp_comp : IsCompact transpSet := by
    have hcl1 : IsClosed {π : Z × Fin n → ℝ | ∀ z i, 0 ≤ π (z, i)} := by
      rw [show {π : Z × Fin n → ℝ | ∀ z i, 0 ≤ π (z, i)} =
        ⋂ p : Z × Fin n, {π | 0 ≤ π p} by ext π; simp]
      exact isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p)
    have hcl2 : IsClosed {π : Z × Fin n → ℝ | ∀ i, ∑ z, π (z, i) = (n : ℝ)⁻¹} := by
      rw [show {π : Z × Fin n → ℝ | ∀ i, ∑ z, π (z, i) = (n : ℝ)⁻¹} =
        ⋂ i : Fin n, {π | ∑ z, π (z, i) = (n : ℝ)⁻¹} by ext π; simp]
      exact isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) continuous_const
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      (hcl1.inter hcl2) fun π ⟨hnn, hcol⟩ ⟨z, i⟩ _ ↦
        ⟨hnn z i, ((Finset.single_le_sum (fun w _ ↦ hnn w i) (Finset.mem_univ z)).trans_eq
          (hcol i)).trans (inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.one_le))⟩
  let L : ℝ → (Z × Fin n → ℝ) → ℝ := fun lam π ↦
    ∑ z, ∑ i, π (z, i) * loss z + lam * (ε - ∑ z, ∑ i, π (z, i) * c z (ξ i))
  obtain ⟨πStar, hπStar_mem, hπStar_eq⟩ :=
    Optimization.exists_iInf_eq_iInf_iSup_of_convexOn_concaveOn (L := L) (Y := transpSet)
      ⟨π₀, hπ₀_nonneg, hπ₀_col⟩ htransp_conv htransp_comp (fun π _ ↦ by unfold L; fun_prop)
      (fun π _ ↦ convexOn_affine_real (convex_Ici 0) _ _) (fun lam _ ↦ by unfold L; fun_prop)
      fun lam _ ↦ ⟨htransp_conv, fun _ _ _ _ _ _ _ _ hab ↦ by
        simp only [L, smul_eq_mul, Pi.add_apply, Pi.smul_apply, add_mul, mul_assoc,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        exact le_of_eq (by linear_combination (lam * ε) * hab)⟩
  have hminimax_le : (⨅ lam ∈ Set.Ici (0 : ℝ), ⨆ π ∈ transpSet, (L lam π : EReal)) ≤
      ((sSup primSet : ℝ) : EReal) := by
    rw [← hπStar_eq]
    by_cases hcost : ∑ z, ∑ i, πStar (z, i) * c z (ξ i) ≤ ε
    · exact (iInf₂_le_of_le (0 : ℝ) le_rfl (by simp [L, Finset.sum_mul])).trans
        (EReal.coe_le_coe_iff.mpr (le_csSup (bddAbove_probLossSet loss _)
          ⟨fun z ↦ ∑ i, πStar (z, i), ⟨fun z ↦ Finset.sum_nonneg fun i _ ↦ hπStar_mem.1 z i,
            by rw [Finset.sum_comm]; simp_rw [hπStar_mem.2]; simp [mul_inv_cancel₀ hn_pos.ne'],
            πStar, hπStar_mem.1, fun _ ↦ rfl, hπStar_mem.2, hcost⟩, rfl⟩))
    · push Not at hcost; rw [iInf_ereal_ici_add_mul_eq_bot (sub_neg.mpr hcost)]; exact bot_le
  refine le_antisymm (le_csInf ⟨_, ⟨0, le_rfl, rfl⟩⟩ fun d hd ↦ hweak d hd)
    (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  obtain ⟨lamStar, hlamStar_ge, hL_le⟩ := exists_forall_le_of_iInf₂_iSup₂_le hminimax_le
    (by linarith : sSup primSet < sSup primSet + δ)
  choose zOpt hzOpt_mem hzOpt_max using fun i : Fin n ↦
    Finset.exists_max_image Finset.univ (fun z ↦ loss z - lamStar * c z (ξ i)) Finset.univ_nonempty
  let πOpt : Z × Fin n → ℝ := fun p ↦ if p.1 = zOpt p.2 then (n : ℝ)⁻¹ else 0
  have hπOpt_eval : L lamStar πOpt = lamStar * ε + (n : ℝ)⁻¹ * ∑ i : Fin n,
      Finset.univ.sup' Finset.univ_nonempty (fun z ↦ loss z - lamStar * c z (ξ i)) := by
    rw [show L lamStar πOpt = lamStar * ε +
        ∑ i : Fin n, ∑ z : Z, πOpt (z, i) * (loss z - lamStar * c z (ξ i)) by
      have := hsum_split lamStar πOpt; simp only [L]; linarith, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (fun z ↦ loss z - lamStar * c z (ξ i)) =
        loss (zOpt i) - lamStar * c (zOpt i) (ξ i) :=
      le_antisymm (Finset.sup'_le _ _ fun z hz ↦ hzOpt_max i z hz)
        (Finset.le_sup' (f := fun z ↦ loss z - lamStar * c z (ξ i)) (hzOpt_mem i))
    simp [πOpt, hsup_eq]
  exact (csInf_le ⟨sSup primSet, fun d hd ↦ hweak d hd⟩ ⟨lamStar, hlamStar_ge, rfl⟩).trans
    (hπOpt_eval ▸ hL_le πOpt ⟨fun z i ↦ by dsimp [πOpt]; split_ifs <;> positivity,
      fun i ↦ by simp [πOpt]⟩)

/-- **1-Wasserstein Lipschitz loss weak duality.** On any metric space `X`, for any probability
measures `P` and `Q` with finite first moments (`TauCeti.HasFiniteMoment 1`) satisfying
`TauCeti.wassersteinEDist 1 Q P ≤ ENNReal.ofReal ε` (`0 ≤ ε`), and any `L`-Lipschitz loss
function `loss : X → ℝ`, the expected loss under `Q` is bounded above by `∫ z, loss z ∂P + L * ε`.
-/
theorem integral_le_of_wassersteinEDist_one_le
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P Q : MeasureTheory.Measure X}
    [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q]
    (hP : TauCeti.HasFiniteMoment 1 P) (hQ : TauCeti.HasFiniteMoment 1 Q)
    {ε : ℝ} (hε : 0 ≤ ε) (hW : TauCeti.wassersteinEDist 1 Q P ≤ ENNReal.ofReal ε)
    {L : NNReal} {loss : X → ℝ} (hL : LipschitzWith L loss) :
    ∫ z, loss z ∂Q ≤ ∫ z, loss z ∂P + (L : ℝ) * ε := by
  by_cases hL0 : L = 0
  · subst hL0
    have hconst : ∀ x y : X, loss x = loss y := fun x y ↦ by
      have h0 := hL.dist_le_mul x y
      simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at h0; exact h0
    have : Nonempty X := MeasureTheory.Measure.nonempty_of_neZero Q
    simp_rw [hconst _ (Classical.arbitrary X)]; simp
  · have hL_pos : (0 : ℝ) < L := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL0)
    have hg_lip : LipschitzWith 1 (fun z ↦ (L : ℝ)⁻¹ * loss z) := by
      rw [lipschitzWith_iff_dist_le_mul]; intro x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hL_pos)]
      exact (mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hL.dist_le_mul x y)
        (inv_nonneg.mpr hL_pos.le)).trans_eq (inv_mul_cancel_left₀ hL_pos.ne' _)
    have hsub := (ENNReal.ofReal_le_ofReal_iff hε).mp
      ((TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip
        (hQ.integrable_of_lipschitzWith hg_lip) (hP.integrable_of_lipschitzWith hg_lip)).trans hW)
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hsub
    have hmul := mul_le_mul_of_nonneg_left hsub hL_pos.le
    rw [show (L : ℝ) * ((L : ℝ)⁻¹ * ∫ z, loss z ∂Q - (L : ℝ)⁻¹ * ∫ z, loss z ∂P) =
        ∫ z, loss z ∂Q - ∫ z, loss z ∂P by field_simp [hL_pos.ne']] at hmul
    linarith

/-- **1-Wasserstein Lipschitz regularization identity on metric spaces.** On any second-countable
metric space `X`, for any probability measure `P` with `TauCeti.HasFiniteMoment 1 P`, radius
`ε ≥ 0`, and `L`-Lipschitz loss function `loss : X → ℝ` admitting an unbounded slope-`L` ascent ray
from a basepoint `x₀ : X` (`∀ R > 0, ∃ x₁, R ≤ dist x₁ x₀ ∧ loss x₁ - loss x₀ = L * dist x₁ x₀`),
the worst-case expected loss over the 1-Wasserstein ball of radius `ε` equals
`∫ z, loss z ∂P + L * ε`. -/
theorem wassersteinOne_lipschitzLoss_regularization_eq
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 1 P) {ε : ℝ} (hε : 0 ≤ ε)
    {L : NNReal} {loss : X → ℝ} (hL : LipschitzWith L loss)
    (hascent : ∃ x₀ : X, ∀ R : ℝ, 0 < R →
      ∃ x₁ : X, R ≤ dist x₁ x₀ ∧ loss x₁ - loss x₀ = (L : ℝ) * dist x₁ x₀) :
    sSup {∫ z, loss z ∂Q |
      (Q : MeasureTheory.Measure X) (_ : MeasureTheory.IsProbabilityMeasure Q)
        (_ : TauCeti.HasFiniteMoment 1 Q)
        (_ : TauCeti.wassersteinEDist 1 Q P ≤ ENNReal.ofReal ε)} =
      ∫ z, loss z ∂P + (L : ℝ) * ε := by
  let ambSet : Set ℝ := {∫ z, loss z ∂Q |
    (Q : MeasureTheory.Measure X) (_ : MeasureTheory.IsProbabilityMeasure Q)
      (_ : TauCeti.HasFiniteMoment 1 Q)
      (_ : TauCeti.wassersteinEDist 1 Q P ≤ ENNReal.ofReal ε)}
  have hP_self : TauCeti.wassersteinEDist 1 P P ≤ ENNReal.ofReal ε := by
    rw [TauCeti.wassersteinEDist_self_of_measurable_edist continuous_edist.measurable]; exact bot_le
  have hamb_bdd : BddAbove ambSet := ⟨∫ z, loss z ∂P + (L : ℝ) * ε, by
    rintro _ ⟨Q, _, hQmom, hQW, rfl⟩
    exact integral_le_of_wassersteinEDist_one_le hP hQmom hε hQW hL⟩
  refine le_antisymm (csSup_le ⟨∫ z, loss z ∂P, P, inferInstance, hP, hP_self, rfl⟩
    fun _ ⟨Q, _, hQmom, hQW, hQeq⟩ ↦
      hQeq ▸ integral_le_of_wassersteinEDist_one_le hP hQmom hε hQW hL) ?_
  by_cases hL0 : L = 0
  · subst hL0; simp only [NNReal.coe_zero, zero_mul, add_zero]
    exact le_csSup hamb_bdd ⟨P, inferInstance, hP, hP_self, rfl⟩
  by_cases hε0 : ε = 0
  · subst hε0; simp only [mul_zero, add_zero]
    exact le_csSup hamb_bdd ⟨P, inferInstance, hP, hP_self, rfl⟩
  have hL_pos : (0 : ℝ) < L := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL0)
  have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
  obtain ⟨x₀, hx₀⟩ := hascent
  have hM0_lt_top : ∫⁻ y, edist x₀ y ∂P ≠ ⊤ := by
    simpa [ENNReal.toReal_one] using
      (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top
        x₀ P).mp hP
  let M0 : ℝ := (∫⁻ y, edist x₀ y ∂P).toReal; have hM0_nonneg : 0 ≤ M0 := ENNReal.toReal_nonneg
  let C0 : ℝ := |loss x₀ - ∫ z, loss z ∂P|
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨x₁, hx₁_dist, hx₁_slope⟩ := hx₀
    (max (2 * ε) (((L : ℝ) * ε * M0 + ε * C0 + η) / η))
    (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  set d : ℝ := dist x₁ x₀; set t : ℝ := ε / (d + M0)
  have hd_pos : 0 < d := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (le_max_left _ _)) hx₁_dist
  have ht_pos : 0 < t := div_pos hε_pos (by linarith)
  have ht_lt_one : t < 1 := by
    rw [div_lt_one (by linarith)]; linarith [(le_max_left (2 * ε) _).trans hx₁_dist]
  let σ : MeasureTheory.Measure X := ENNReal.ofReal (1 - t) • P
  let τ : MeasureTheory.Measure X := ENNReal.ofReal t • P
  let Q_t : MeasureTheory.Measure X := σ + ENNReal.ofReal t • MeasureTheory.Measure.dirac x₁
  have hQt_prob : MeasureTheory.IsProbabilityMeasure Q_t := ⟨by
    simp only [Q_t, σ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      MeasureTheory.measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht_lt_one.le) ht_pos.le]; simp⟩
  have hdirac_fin :
      MeasureTheory.IsFiniteMeasure (ENNReal.ofReal t • MeasureTheory.Measure.dirac x₁) := ⟨by simp⟩
  have hQt_mom : TauCeti.HasFiniteMoment 1 Q_t :=
    (hP.smul_measure ENNReal.ofReal_ne_top).add_measure
      ((TauCeti.hasFiniteMoment_dirac 1 x₁).smul_measure ENNReal.ofReal_ne_top)
  have hQt_W : TauCeti.wassersteinEDist 1 Q_t P ≤ ENNReal.ofReal ε := by
    rw [TauCeti.wassersteinEDist_comm continuous_edist.measurable]
    have hP_eq : σ + τ = P := by
      simp only [σ, τ, ← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr ht_lt_one.le) ht_pos.le]
      simp
    rw [← hP_eq, show Q_t = σ + τ Set.univ • MeasureTheory.Measure.dirac x₁ by simp [Q_t, τ]]
    refine (TauCeti.wassersteinEDist_add_smul_dirac_le
      continuous_edist.measurable 1 σ τ x₁).trans ?_
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun x : X ↦ edist x x₁) τ :=
      (continuous_id.edist continuous_const).measurable.aestronglyMeasurable
    rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm hmeas]
    change ∫⁻ x, edist x x₁ ∂τ ≤ ENNReal.ofReal ε
    simp only [τ, MeasureTheory.lintegral_smul_measure, smul_eq_mul]
    have hint_le : ∫⁻ x, edist x x₁ ∂P ≤ ENNReal.ofReal (d + M0) := calc
      ∫⁻ x, edist x x₁ ∂P ≤ ∫⁻ x, (edist x₁ x₀ + edist x₀ x) ∂P :=
        MeasureTheory.lintegral_mono fun x ↦ by rw [edist_comm x x₁]; exact edist_triangle x₁ x₀ x
      _ = edist x₁ x₀ + ∫⁻ x, edist x₀ x ∂P := by
        rw [MeasureTheory.lintegral_add_left measurable_const]; simp
      _ = ENNReal.ofReal (d + M0) := by
        rw [edist_dist, ← ENNReal.ofReal_toReal hM0_lt_top,
          ← ENNReal.ofReal_add hd_pos.le hM0_nonneg]
    calc ENNReal.ofReal t * ∫⁻ x, edist x x₁ ∂P ≤ ENNReal.ofReal t * ENNReal.ofReal (d + M0) := by
          gcongr
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_mul ht_pos.le]
          simp [t, div_mul_cancel₀ _ (by linarith : d + M0 ≠ 0)]
  have hQt_int : ∫ z, loss z ∂Q_t = (1 - t) * ∫ z, loss z ∂P + t * loss x₁ := by
    simp only [Q_t, σ]
    rw [MeasureTheory.integral_add_measure
        ((hP.integrable_of_lipschitzWith hL).smul_measure ENNReal.ofReal_ne_top)
        ((MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_dirac]
    simp [ENNReal.toReal_ofReal (sub_nonneg.mpr ht_lt_one.le), ENNReal.toReal_ofReal ht_pos.le]
  have hgap : ∫ z, loss z ∂P + (L : ℝ) * ε - η ≤ ∫ z, loss z ∂Q_t := by
    rw [hQt_int, show loss x₁ = loss x₀ + (L : ℝ) * d by linarith]
    have hdiff : (1 - t) * ∫ z, loss z ∂P + t * (loss x₀ + (L : ℝ) * d) -
        (∫ z, loss z ∂P + (L : ℝ) * ε) =
        t * (loss x₀ - ∫ z, loss z ∂P) - (L : ℝ) * ε * M0 / (d + M0) := by
      simp only [t]; field_simp [show d + M0 ≠ 0 by linarith]; ring
    have hR2 : (L : ℝ) * ε * M0 + ε * C0 + η ≤ d * η :=
      (div_le_iff₀ hη).mp ((le_max_right _ _).trans hx₁_dist)
    have hfinal : ((L : ℝ) * ε * M0 + ε * C0) / (d + M0) ≤ η := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hcombine : t * C0 + (L : ℝ) * ε * M0 / (d + M0) =
        ((L : ℝ) * ε * M0 + ε * C0) / (d + M0) := by
      simp only [t]; field_simp [show d + M0 ≠ 0 by linarith]; ring
    nlinarith [neg_abs_le (loss x₀ - ∫ z, loss z ∂P)]
  linarith [le_csSup hamb_bdd ⟨Q_t, hQt_prob, hQt_mom, hQt_W, rfl⟩]

/-- **1-Wasserstein linear loss regularization on Hilbert spaces.** On any separable real Hilbert
space `H`, for any probability measure `P` with `TauCeti.HasFiniteMoment 1 P`, radius `ε ≥ 0`, and
weight `w : H`, the worst-case expected loss `z ↦ ⟪w, z⟫_ℝ` over the 1-Wasserstein ball of radius
`ε` equals `∫ z, ⟪w, z⟫_ℝ ∂P + ‖w‖ * ε`. -/
theorem wassersteinOne_innerLinearLoss_regularization_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SecondCountableTopology H]
    [MeasurableSpace H] [OpensMeasurableSpace H]
    {P : MeasureTheory.Measure H} [MeasureTheory.IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 1 P) {ε : ℝ} (hε : 0 ≤ ε) (w : H) :
    sSup {∫ z, ⟪w, z⟫_ℝ ∂Q |
      (Q : MeasureTheory.Measure H) (_ : MeasureTheory.IsProbabilityMeasure Q)
        (_ : TauCeti.HasFiniteMoment 1 Q)
        (_ : TauCeti.wassersteinEDist 1 Q P ≤ ENNReal.ofReal ε)} =
      ∫ z, ⟪w, z⟫_ℝ ∂P + ‖w‖ * ε := by
  by_cases hw : w = 0
  · subst hw
    have hP_self : TauCeti.wassersteinEDist 1 P P ≤ ENNReal.ofReal ε := by
      rw [TauCeti.wassersteinEDist_self_of_measurable_edist continuous_edist.measurable]
      exact bot_le
    simp only [inner_zero_left, MeasureTheory.integral_zero, norm_zero, zero_mul, add_zero]
    exact le_antisymm
      (csSup_le ⟨0, P, inferInstance, hP, hP_self, by simp⟩
        fun _ ⟨_, _, _, _, h⟩ ↦ by simpa using h.symm.le)
      (le_csSup ⟨0, fun _ ⟨_, _, _, _, h⟩ ↦ by simpa using h.symm.le⟩
        ⟨P, inferInstance, hP, hP_self, by simp⟩)
  · have hw_norm : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hLip : LipschitzWith ‖w‖₊ (fun z : H ↦ ⟪w, z⟫_ℝ) := by
      rw [lipschitzWith_iff_dist_le_mul]; intro x y
      rw [Real.dist_eq, coe_nnNorm, ← inner_sub_right]
      exact (abs_real_inner_le_norm w (x - y)).trans_eq (by rw [dist_eq_norm])
    have hascent : ∃ x₀ : H, ∀ R : ℝ, 0 < R →
        ∃ x₁ : H, R ≤ dist x₁ x₀ ∧ ⟪w, x₁⟫_ℝ - ⟪w, x₀⟫_ℝ = (‖w‖₊ : ℝ) * dist x₁ x₀ :=
      ⟨0, fun R hR ↦ ⟨(R / ‖w‖) • w,
        by rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hw_norm.le),
            div_mul_cancel₀ _ hw_norm.ne'],
        by rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hw_norm.le),
            div_mul_cancel₀ _ hw_norm.ne', inner_zero_right, sub_zero, inner_smul_right,
            real_inner_self_eq_norm_sq, coe_nnNorm, sq, ← mul_assoc,
            div_mul_cancel₀ _ hw_norm.ne']; ring⟩⟩
    simpa using wassersteinOne_lipschitzLoss_regularization_eq hP hε hLip hascent

/-! ### 4. Non-Vacuity & Sharpness Witnesses -/

/-- **Non-vacuity witness for dual-norm ball robust linear constraint on `Fin 2`.** -/
theorem exists_robustLinearConstraint_dualNorm_fin_two_witness :
    ∃ (a : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) (ρ b : ℝ),
      0 < ρ ∧ x ≠ 0 ∧
      (∀ u : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)), ‖u‖ ≤ ρ → (a + u) x ≤ b) ∧
      a x + ρ * ‖x‖ = b := by
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hx : ‖x‖ = 1 := by simp [x]
  refine ⟨0, x, 2, 2, by norm_num, fun h ↦ by simp [h] at hx, ?_, by simp [hx]⟩
  rw [robustLinearConstraint_dualNorm_equiv 0 x (by norm_num) 2]; simp [hx]

/-- **Non-vacuity witness for ellipsoidal SOCP robust linear constraint on `ℝ²`.** -/
theorem exists_robustLinearConstraint_ellipsoid_hilbert_witness :
    ∃ (a x : EuclideanSpace ℝ (Fin 2))
      (sigmaSqrt : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (ρ b : ℝ),
      0 < ρ ∧ sigmaSqrt.adjoint x ≠ 0 ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ ρ → ⟪a + sigmaSqrt u, x⟫_ℝ ≤ b) ∧
      ⟪a, x⟫_ℝ + ρ * ‖sigmaSqrt.adjoint x‖ = b := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let sigmaSqrt : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (3 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hax : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  have hadj : ‖sigmaSqrt.adjoint e₀‖ = 3 := by
    simp [sigmaSqrt, e₀, ContinuousLinearMap.adjoint_id, norm_smul]
  refine ⟨e₀, e₀, sigmaSqrt, 2, 7, by norm_num, fun h ↦ by simp [h] at hadj, ?_, by linarith⟩
  rw [robustLinearConstraint_ellipsoid_equiv e₀ sigmaSqrt e₀ (by norm_num) 7]; linarith

/-- **Non-vacuity witness for polyhedral robust linear constraint on `Fin 2`.** -/
theorem exists_robustLinearConstraint_polyhedron_fin_two_witness :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (g a x : Fin 2 → ℝ) (b : ℝ),
      (Matrix.matrixPolyhedron G g).Nonempty ∧ x ≠ 0 ∧
      (∀ u ∈ Matrix.matrixPolyhedron G g, (a + u) ⬝ᵥ x ≤ b) ∧
      ∃ μ : Fin 2 → ℝ, 0 ≤ μ ∧ Gᵀ *ᵥ μ = x ∧ a ⬝ᵥ x + μ ⬝ᵥ g = b := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1
  let g : Fin 2 → ℝ := ![1, 2]; let a : Fin 2 → ℝ := ![3, 0]; let x : Fin 2 → ℝ := ![1, 0]
  have hne : (Matrix.matrixPolyhedron G g).Nonempty := ⟨0, fun i ↦ by fin_cases i <;> simp [G, g]⟩
  have hμ0 : (0 : Fin 2 → ℝ) ≤ ![1, 0] := fun i ↦ by fin_cases i <;> simp
  have hGμ : Gᵀ *ᵥ (![1, 0] : Fin 2 → ℝ) = x := by ext i; fin_cases i <;> simp [G, x]
  have heq : a ⬝ᵥ x + (![1, 0] : Fin 2 → ℝ) ⬝ᵥ g = 4 := by
    simp [a, x, g, dotProduct, Fin.sum_univ_two]; norm_num
  refine ⟨G, g, a, x, 4, hne, fun h ↦ by have := congr_fun h 0; simp [x] at this, ?_, ![1, 0],
    hμ0, hGμ, heq⟩
  rw [robustLinearConstraint_polyhedron_equiv hne a x 4]; exact ⟨![1, 0], hμ0, hGμ, heq.le⟩

/-- **Non-vacuity witness for KL $f$-divergence DRO strong duality on `Fin 2`.** -/
theorem exists_fDivergenceDRO_kl_fin_two_witness :
    ∃ (p loss : Fin 2 → ℝ) (ρ : ℝ),
      (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ 0 < ρ ∧ loss 0 ≠ loss 1 ∧
      sSup {∑ i, q i * loss i | (q : Fin 2 → ℝ)
        (_ : (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
          fDivergenceFinite InformationTheory.klGen q p ≤ ρ)} =
        sInf {lam * ρ + lam * Real.log (∑ i, p i * Real.exp (loss i / lam)) | lam > 0} := by
  have hp : ∀ i : Fin 2, (0 : ℝ) < (![1 / 2, 1 / 2] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hp_sum : ∑ i : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 1 := by
    simp [Fin.sum_univ_two]; norm_num
  exact ⟨![1 / 2, 1 / 2], ![0, 1], 1 / 4, hp, hp_sum, by norm_num, by norm_num,
    klDRO_logSumExp_duality hp hp_sum ![0, 1] (by norm_num)⟩

/-- **Non-vacuity witness for Rockafellar–Uryasev CVaR duality on `Fin 2`.** -/
theorem exists_fDivergenceDRO_cvar_fin_two_witness :
    ∃ (p loss : Fin 2 → ℝ) (α : ℝ),
      0 < α ∧ α < 1 ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ loss 0 ≠ loss 1 ∧
      sSup {∑ i, q i * loss i | (q : Fin 2 → ℝ)
        (_ : (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∀ i, q i ≤ (1 - α)⁻¹ * p i)} =
        sInf {μ + (1 - α)⁻¹ * ∑ i, p i * max (loss i - μ) 0 | μ : ℝ} := by
  have hp : ∀ i : Fin 2, (0 : ℝ) ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hp_sum : ∑ i : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 1 := by
    simp [Fin.sum_univ_two]; norm_num
  exact ⟨![1 / 2, 1 / 2], ![0, 2], 1 / 2, by norm_num, by norm_num, hp, hp_sum, by norm_num,
    cvarDRO_duality hp hp_sum ![0, 2] (by norm_num) (by norm_num)⟩

/-- **Non-vacuity witness for Kantorovich–Wasserstein DRO strong duality on `Fin 2`.** -/
theorem exists_wassersteinDRO_fin_two_witness :
    ∃ (ξ : Fin 2 → Fin 2) (c : Fin 2 → Fin 2 → ℝ) (loss : Fin 2 → ℝ) (ε : ℝ),
      (∀ z₁ z₂, 0 ≤ c z₁ z₂) ∧ (∀ z, c z z = 0) ∧ 0 < c 0 1 ∧ loss 0 ≠ loss 1 ∧ 0 < ε ∧
      sSup {∑ z, q z * loss z | (q : Fin 2 → ℝ)
        (_ : (∀ z, 0 ≤ q z) ∧ ∑ z, q z = 1 ∧
          ∃ π : Fin 2 × Fin 2 → ℝ, (∀ z i, 0 ≤ π (z, i)) ∧ (∀ z, ∑ i, π (z, i) = q z) ∧
            (∀ i, ∑ z, π (z, i) = (2 : ℝ)⁻¹) ∧ ∑ z, ∑ i, π (z, i) * c z (ξ i) ≤ ε)} =
        sInf {lam * ε + (2 : ℝ)⁻¹ * ∑ i : Fin 2,
          Finset.univ.sup' Finset.univ_nonempty (fun z ↦ loss z - lam * c z (ξ i)) | lam ≥ 0} := by
  let c : Fin 2 → Fin 2 → ℝ := fun z₁ z₂ ↦ |(z₁ : ℝ) - (z₂ : ℝ)|
  have hcd : ∀ z : Fin 2, c z z = 0 := fun _ ↦ by simp [c]
  have hdual := wassersteinDRO_kantorovich_strongDuality (Z := Fin 2) (n := 2)
    (![0, 1] : Fin 2 → Fin 2) c hcd (![0, 1] : Fin 2 → ℝ) (ε := (1 : ℝ) / 4) (by norm_num)
  simp only [Nat.cast_ofNat] at hdual
  exact ⟨![0, 1], c, ![0, 1], 1 / 4, fun _ _ ↦ abs_nonneg _, hcd, by norm_num [c], by norm_num,
    by norm_num, hdual⟩

/-- **Non-vacuity witness for 1-Wasserstein linear loss regularization on `ℝ`.** -/
theorem exists_wassersteinOne_real_linearLoss_witness :
    ∃ (P : MeasureTheory.Measure ℝ) (w ε : ℝ),
      MeasureTheory.IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment 1 P ∧
      w ≠ 0 ∧ P {0} ≠ 1 ∧ 0 < ε ∧
      sSup {∫ z, ⟪w, z⟫_ℝ ∂Q |
        (Q : MeasureTheory.Measure ℝ) (_ : MeasureTheory.IsProbabilityMeasure Q)
          (_ : TauCeti.HasFiniteMoment 1 Q)
          (_ : TauCeti.wassersteinEDist 1 Q P ≤ ENNReal.ofReal ε)} =
        ∫ z, ⟪w, z⟫_ℝ ∂P + ‖w‖ * ε := by
  have hmom : TauCeti.HasFiniteMoment 1 TauCeti.Probability.rademacherMeasure := by
    rw [TauCeti.Probability.rademacherMeasure_eq]
    have hfin : MeasureTheory.IsFiniteMeasure
        (((1 / 2 : NNReal) : ℝ≥0∞) • MeasureTheory.Measure.dirac (1 : ℝ)) := ⟨by simp⟩
    exact ((TauCeti.hasFiniteMoment_dirac 1 (-1 : ℝ)).smul_measure ENNReal.coe_ne_top).add_measure
      ((TauCeti.hasFiniteMoment_dirac 1 (1 : ℝ)).smul_measure ENNReal.coe_ne_top)
  exact ⟨TauCeti.Probability.rademacherMeasure, 2, 3, inferInstance, hmom, by norm_num,
    by rw [TauCeti.Probability.rademacherMeasure_singleton]; norm_num, by norm_num,
    wassersteinOne_innerLinearLoss_regularization_eq hmom (by norm_num) 2⟩

end Optimization.Robust.DRO

end
