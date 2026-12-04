/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.StochasticApproximation.ProjectedODE
public import PaperLib.Analysis.ODE.DifferentialInclusion
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Sard.OutermostStratum

/-!
# Box-Constrained Projected Gradient ODEs, Morse–Sard Face Analysis, and Convergence

Projected gradient dynamical systems on compact coordinate hyperrectangles $[a, b] \subset
\mathbb{R}^d$, characterizing stationary points via coordinatewise normal-cone conditions,
establishing exact Lyapunov energy dissipation along Carathéodory projected box solutions, proving
that critical objective values across all $3^d$ coordinate faces have Lebesgue measure zero and
empty interior by the Morse–Sard theorem, and deducing deterministic and almost-sure convergence
of box-projected stochastic gradient descent to chain-recurrent equilibria.

## Main declarations

- `ProbabilityTheory.boxEquilibria`, `ProbabilityTheory.boxEquilibria_def`,
  `ProbabilityTheory.mem_boxEquilibria_iff`, `ProbabilityTheory.mem_boxEquilibria_iff_coord`,
  `ProbabilityTheory.isClosed_boxEquilibria`, `ProbabilityTheory.isCompact_boxEquilibria`:
  projected box equilibria $\{x \in [a, b] \mid \Pi_{T_{[a,b]}(x)}(h(x)) = 0\}$, their coordinate
  sign characterization, closedness, and compactness.
- `ProbabilityTheory.boxChainRecurrentEquilibria`,
  `ProbabilityTheory.boxChainRecurrentEquilibria_def`,
  `ProbabilityTheory.mem_boxChainRecurrentEquilibria_iff`,
  `ProbabilityTheory.boxChainRecurrentEquilibria_subset_boxEquilibria`,
  `ProbabilityTheory.isInternallyChainTransitive_subset_boxChainRecurrentEquilibria`:
  chain-recurrent projected box equilibria for `ProbabilityTheory.projectedBoxFlow`.
- `ProbabilityTheory.grad_sub_of_isProjectedBoxSol_eq_neg_integral`,
  `ProbabilityTheory.grad_projectedBoxFlow_le`,
  `ProbabilityTheory.mem_boxEquilibria_of_grad_projectedBoxFlow_eq`:
  exact integral gradient dissipation
  $F(z(t)) - F(z(0)) = -\int_0^t \|\Pi_{T_{[a,b]}(z(s))}(-\nabla F(z(s)))\|^2\,\mathrm{d}s$,
  monotone descent along `projectedBoxFlow`, and equilibrium characterization of constant-energy
  orbits.
- `ProbabilityTheory.volume_image_boxEquilibria_eq_zero_of_contDiff`,
  `ProbabilityTheory.interior_image_boxEquilibria_eq_empty_of_contDiff`:
  Morse–Sard face theorem showing that $F(\text{boxEquilibria}(a, b, -\nabla F))$ has Lebesgue
  measure zero and empty interior when $F$ is $C^n$ with $n \ge \max(d, 1)$.
- `ProbabilityTheory.tendsto_infDist_of_projectedGradientSA`,
  `ProbabilityTheory.tendsto_infDist_of_projectedGradientSA_contDiff`,
  `ProbabilityTheory.ae_tendsto_infDist_of_projectedGradientSA`,
  `ProbabilityTheory.ae_tendsto_infDist_of_projectedGradientSA_contDiff`:
  deterministic and almost-sure convergence of box-projected gradient stochastic approximation to
  `ProbabilityTheory.boxChainRecurrentEquilibria`.
- `ProbabilityTheory.exists_boundary_boxEquilibrium_witness`:
  explicit two-dimensional boundary-equilibrium witness on $[0, 1]^2$ where $\nabla F(x^*) \ne 0$
  yet $x^* \in \text{boxEquilibria}(a, b, -\nabla F)$ and projected gradient descent converges.
-/

namespace ProbabilityTheory

public section

open Filter Finset intervalIntegral MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

/-! ### 1. Projected Box Equilibria and Chain-Recurrent Equilibria -/

section BoxEquilibria

/-- The set of projected box equilibria of a vector field `h` on `boxSet a b`: points
`x ∈ boxSet a b` where the tangent-cone projection `boxTangentProj a b x (h x)` vanishes. -/
@[expose] def boxEquilibria {d : ℕ} (a b : Fin d → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ boxSet a b | boxTangentProj a b x (h x) = 0}

/-- Definitional equality for `ProbabilityTheory.boxEquilibria`. -/
lemma boxEquilibria_def {d : ℕ} (a b : Fin d → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    boxEquilibria a b h = {x ∈ boxSet a b | boxTangentProj a b x (h x) = 0} := rfl

/-- Membership characterization for `ProbabilityTheory.boxEquilibria`. -/
@[simp, grind =]
lemma mem_boxEquilibria_iff {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ boxEquilibria a b h ↔ x ∈ boxSet a b ∧ boxTangentProj a b x (h x) = 0 := Iff.rfl

/-- Coordinatewise sign characterization of `ProbabilityTheory.boxEquilibria`: `x ∈ boxSet a b` is
a projected box equilibrium for `h` if and only if on every nondegenerate coordinate `a i < b i`,
`h x i ≤ 0` at `x i = a i`, `0 ≤ h x i` at `x i = b i`, and `h x i = 0` when `a i < x i < b i`. -/
theorem mem_boxEquilibria_iff_coord {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ boxEquilibria a b h ↔
      x ∈ boxSet a b ∧ ∀ i : Fin d, a i < b i →
        (x i = a i → h x i ≤ 0) ∧
        (x i = b i → 0 ≤ h x i) ∧
        (a i < x i → x i < b i → h x i = 0) := by
  rw [mem_boxEquilibria_iff]
  refine and_congr_right fun hx ↦ ?_
  rw [PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  obtain ⟨hax, hxb⟩ := mem_boxSet_iff.mp hx i
  rw [boxTangentProj_apply]
  by_cases hab : a i < b i
  · simp only [hab, ↓reduceIte, PiLp.zero_apply, true_implies]
    rcases eq_or_lt_of_le hax with hax_eq | hax_lt
    · simp only [← hax_eq, le_rfl, ↓reduceIte, max_eq_left_iff]
      refine ⟨fun h0 ↦ ⟨fun _ ↦ h0, fun heq ↦ absurd heq hab.ne,
        fun hlt _ ↦ absurd hlt (lt_irrefl _)⟩, fun ⟨h1, _, _⟩ ↦ h1 trivial⟩
    · simp only [not_le.mpr hax_lt, ↓reduceIte]
      rcases eq_or_lt_of_le hxb with hxb_eq | hxb_lt
      · simp only [hxb_eq, le_rfl, ↓reduceIte, min_eq_left_iff]
        refine ⟨fun h0 ↦ ⟨fun heq ↦ absurd heq hab.ne', fun _ ↦ h0,
          fun _ hlt ↦ absurd hlt (lt_irrefl _)⟩, fun ⟨_, h2, _⟩ ↦ h2 trivial⟩
      · simp only [not_le.mpr hxb_lt, ↓reduceIte]
        refine ⟨fun h0 ↦ ⟨fun heq ↦ absurd heq hax_lt.ne', fun heq ↦ absurd heq hxb_lt.ne,
          fun _ _ ↦ h0⟩, fun ⟨_, _, h3⟩ ↦ h3 hax_lt hxb_lt⟩
  · simp only [hab, ↓reduceIte, PiLp.zero_apply, IsEmpty.forall_iff]

/-- Whenever `h` is continuous on `boxSet a b`, the equilibrium locus `boxEquilibria a b h` is
closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_boxEquilibria {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hh : ContinuousOn h (boxSet a b)) :
    IsClosed (boxEquilibria a b h) := by
  have heq : boxEquilibria a b h =
      boxSet a b ∩ ⋂ y ∈ boxSet a b,
        (boxSet a b ∩ {x : EuclideanSpace ℝ (Fin d) | ⟪h x, y - x⟫_ℝ ≤ 0}) := by
    ext x
    simp only [mem_boxEquilibria_iff, mem_inter_iff, mem_iInter]
    exact ⟨fun ⟨hx, h0⟩ ↦ ⟨hx, fun y hy ↦ ⟨hx, (boxTangentProj_eq_zero_iff hx (h x)).mp h0 y hy⟩⟩,
      fun ⟨hx, hall⟩ ↦ ⟨hx, (boxTangentProj_eq_zero_iff hx (h x)).mpr fun y hy ↦ (hall y hy).2⟩⟩
  rw [heq]
  refine (isClosed_boxSet a b).inter (isClosed_biInter fun y _ ↦ ?_)
  have hcont_inner : ContinuousOn (fun x ↦ ⟪h x, y - x⟫_ℝ) (boxSet a b) :=
    hh.inner (continuousOn_const.sub continuousOn_id)
  exact hcont_inner.preimage_isClosed_of_isClosed (isClosed_boxSet a b) isClosed_Iic

/-- Whenever `h` is continuous on `boxSet a b`, `boxEquilibria a b h` is compact. -/
theorem isCompact_boxEquilibria {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hh : ContinuousOn h (boxSet a b)) :
    IsCompact (boxEquilibria a b h) :=
  (isCompact_boxSet a b).of_isClosed_subset (isClosed_boxEquilibria hh) fun _ hx ↦ hx.1

/-- The set of chain-recurrent projected box equilibria: equilibria in `boxEquilibria a b h` that
lie in some internally chain transitive subset `L ⊆ boxSet a b` for `projectedBoxFlow a b h`. -/
@[expose] def boxChainRecurrentEquilibria {d : ℕ} (a b : Fin d → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ boxEquilibria a b h | ∃ L : Set (EuclideanSpace ℝ (Fin d)),
    L ⊆ boxSet a b ∧ Dynamics.Semigroup.IsInternallyChainTransitive (projectedBoxFlow a b h) L ∧
      x ∈ L}

/-- Definitional equality for `ProbabilityTheory.boxChainRecurrentEquilibria`. -/
lemma boxChainRecurrentEquilibria_def {d : ℕ} (a b : Fin d → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    boxChainRecurrentEquilibria a b h =
      {x ∈ boxEquilibria a b h | ∃ L : Set (EuclideanSpace ℝ (Fin d)),
        L ⊆ boxSet a b ∧
          Dynamics.Semigroup.IsInternallyChainTransitive (projectedBoxFlow a b h) L ∧ x ∈ L} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.boxChainRecurrentEquilibria`. -/
@[simp, grind =]
lemma mem_boxChainRecurrentEquilibria_iff {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ boxChainRecurrentEquilibria a b h ↔
      x ∈ boxEquilibria a b h ∧ ∃ L : Set (EuclideanSpace ℝ (Fin d)),
        L ⊆ boxSet a b ∧
          Dynamics.Semigroup.IsInternallyChainTransitive (projectedBoxFlow a b h) L ∧ x ∈ L :=
  Iff.rfl

/-- Every chain-recurrent projected box equilibrium is a projected box equilibrium. -/
lemma boxChainRecurrentEquilibria_subset_boxEquilibria {d : ℕ} (a b : Fin d → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    boxChainRecurrentEquilibria a b h ⊆ boxEquilibria a b h :=
  fun _ hx ↦ hx.1

/-- Any internally chain transitive subset `L ⊆ boxSet a b` consisting of projected box equilibria
is contained in `boxChainRecurrentEquilibria a b h`. -/
theorem isInternallyChainTransitive_subset_boxChainRecurrentEquilibria {d : ℕ} {a b : Fin d → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : Set (EuclideanSpace ℝ (Fin d))} (hL_box : L ⊆ boxSet a b)
    (hL_ict : Dynamics.Semigroup.IsInternallyChainTransitive (projectedBoxFlow a b h) L)
    (hL_eq : L ⊆ boxEquilibria a b h) :
    L ⊆ boxChainRecurrentEquilibria a b h :=
  fun _ hx ↦ ⟨hL_eq hx, L, hL_box, hL_ict, hx⟩

end BoxEquilibria

/-! ### 2. Gradient Lyapunov Dissipation on Coordinate Boxes -/

section GradientDissipation

private lemma lipschitzOnWith_neg_of_lipschitzOnWith {E F : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] {s : Set E} {L : ℝ≥0} {g : E → F} (hg : LipschitzOnWith L g s) :
    LipschitzOnWith L (fun x ↦ -g x) s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simpa only [dist_neg_neg] using lipschitzOnWith_iff_dist_le_mul.mp hg x hx y hy

/-- **Exact gradient Lyapunov dissipation** along a Carathéodory projected box solution: if `F`
has continuous gradient `gradF` on `boxSet a b` and `z` is a Carathéodory projected box solution
for `-gradF`, then for every `t ≥ 0`,
`F (z t) - F (z 0) = - ∫ s in (0 : ℝ)..t, ‖boxTangentProj a b (z s) (-gradF (z s))‖ ^ 2`. -/
theorem grad_sub_of_isProjectedBoxSol_eq_neg_integral {d : ℕ} {a b : Fin d → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ x ∈ boxSet a b, HasGradientAt F (gradF x) x)
    (hcont : ContinuousOn gradF (boxSet a b))
    {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsProjectedBoxSol a b (fun x ↦ -gradF x) z)
    {t : ℝ} (ht : 0 ≤ t) :
    F (z t) - F (z 0) =
      - ∫ s in (0 : ℝ)..t, ‖boxTangentProj a b (z s) (-gradF (z s))‖ ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | _
  · simp
  · have hflow : PaperLib.Optimization.IsProjectedFlowSol (boxSet a b) (fun x ↦ -gradF x) z :=
      (isProjectedBoxSol_iff_isProjectedFlowSol hcont.neg).mp hz
    obtain ⟨Mz, hMz⟩ := hflow.lipschitzOnWith_Icc (convex_boxSet a b) hcont.neg ht
    obtain ⟨Mg₀, hMg₀⟩ :=
      ((isCompact_boxSet a b).image_of_continuousOn hcont).isBounded.exists_norm_le
    let Mg : ℝ≥0 := ⟨max 0 Mg₀, le_max_left 0 Mg₀⟩
    have hF_lip : LipschitzOnWith Mg F (boxSet a b) :=
      (convex_boxSet a b).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun x hx ↦ (hgrad x hx).hasFDerivAt.hasFDerivWithinAt) fun x hx ↦ by
          change ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (gradF x)‖ ≤ Mg
          rw [LinearIsometryEquiv.norm_map]
          exact (hMg₀ (gradF x) ⟨x, hx, rfl⟩).trans (le_max_right 0 Mg₀)
    have hcomp_lip : LipschitzOnWith (Mg * Mz) (F ∘ z) (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht]
      exact hF_lip.comp hMz fun s hs ↦ hz.1 s hs.1
    have hac : AbsolutelyContinuousOnInterval (F ∘ z) 0 t :=
      hcomp_lip.absolutelyContinuousOnInterval
    have hae_deriv : ∀ᵐ s ∂(volume.restrict (Set.uIoc 0 t)),
        deriv (F ∘ z) s = -‖boxTangentProj a b (z s) (-gradF (z s))‖ ^ 2 := by
      rw [Set.uIoc_of_le ht]
      refine ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self ?_
      refine ae_restrict_of_ae_restrict_of_subset
        (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0) ?_
      filter_upwards [hflow.2.2, ae_restrict_mem measurableSet_Ici] with s hds hs0
      have hds' : HasDerivAt z (boxTangentProj a b (z s) (-gradF (z s))) s := by
        rwa [boxTangentProj_eq_vectorFieldProj (hz.1 s hs0)]
      have hchain : HasDerivAt (F ∘ z)
          ⟪gradF (z s), boxTangentProj a b (z s) (-gradF (z s))⟫_ℝ s := by
        simpa only [InnerProductSpace.toDual_apply_apply] using
          (hgrad (z s) (hz.1 s hs0)).hasFDerivAt.comp_hasDerivAt s hds'
      rw [hchain.deriv, inner_boxTangentProj_neg_eq_neg_norm_sq (hz.1 s hs0)]
    calc F (z t) - F (z 0) = ∫ s in (0 : ℝ)..t, deriv (F ∘ z) s := hac.integral_deriv_eq_sub.symm
      _ = ∫ s in (0 : ℝ)..t, -‖boxTangentProj a b (z s) (-gradF (z s))‖ ^ 2 :=
          intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae_deriv)
      _ = - ∫ s in (0 : ℝ)..t, ‖boxTangentProj a b (z s) (-gradF (z s))‖ ^ 2 :=
          intervalIntegral.integral_neg

/-- Monotone descent of `F` along `projectedBoxFlow a b (fun y ↦ -gradF y)` on `boxSet a b`. -/
theorem grad_projectedBoxFlow_le {d : ℕ} {a b : Fin d → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ x ∈ boxSet a b, HasGradientAt F (gradF x) x)
    {L : ℝ≥0} (hlip : LipschitzOnWith L gradF (boxSet a b))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ boxSet a b)
    {t : ℝ} (ht : 0 ≤ t) :
    F (projectedBoxFlow a b (fun y ↦ -gradF y) t x) ≤ F x := by
  have hz := isProjectedBoxSol_projectedBoxFlow (lipschitzOnWith_neg_of_lipschitzOnWith hlip) hx
  have hdiss := grad_sub_of_isProjectedBoxSol_eq_neg_integral hgrad hlip.continuousOn hz ht
  rw [projectedBoxFlow_zero] at hdiss
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
      ‖boxTangentProj a b (projectedBoxFlow a b (fun y ↦ -gradF y) s x)
        (-gradF (projectedBoxFlow a b (fun y ↦ -gradF y) s x))‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  linarith

private lemma exists_pos_lower_bound_norm_boxTangentProj_sq {d : ℕ} {a b : Fin d → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv_cont : ContinuousOn v (boxSet a b))
    {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz_box : ∀ s ≥ 0, z s ∈ boxSet a b)
    (hz_cont : ContinuousOn z (Set.Ici 0))
    (hnot0 : boxTangentProj a b (z 0) (v (z 0)) ≠ 0) :
    ∃ δ c : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < c ∧
      ∀ s ∈ Set.Icc 0 δ, c ≤ ‖boxTangentProj a b (z s) (v (z s))‖ ^ 2 := by
  have hex_i : ∃ i : Fin d, boxTangentProj a b (z 0) (v (z 0)) i ≠ 0 := by
    by_contra! hall
    exact hnot0 (PiLp.ext hall)
  obtain ⟨i, hi⟩ := hex_i
  obtain ⟨hax₀, hxb₀⟩ := mem_boxSet_iff.mp (hz_box 0 le_rfl) i
  have hab : a i < b i := by
    by_contra! hle
    rw [boxTangentProj_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hle)] at hi
    exact hi rfl
  have hz_i_cont : ContinuousOn (fun s ↦ z s i) (Set.Ici 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_continuousOn hz_cont
  have hv_i_cont : ContinuousOn (fun s ↦ v (z s) i) (Set.Ici 0) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_continuousOn hv_cont).comp
      hz_cont hz_box
  have hnorm_ge : ∀ s : ℝ, |boxTangentProj a b (z s) (v (z s)) i| ^ 2 ≤
      ‖boxTangentProj a b (z s) (v (z s))‖ ^ 2 := fun s ↦ by
    have h1 := PiLp.norm_apply_le (boxTangentProj a b (z s) (v (z s))) i
    rw [Real.norm_eq_abs] at h1
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  by_cases hxa : z 0 i ≤ a i
  · have hpos : 0 < v (z 0) i := by
      rw [boxTangentProj_apply, ite_eq_left hab, ite_eq_left hxa] at hi
      by_contra! hle
      rw [max_eq_left hle] at hi
      exact hi rfl
    obtain ⟨δ₁, hδ₁, hbd₁⟩ := Metric.continuousWithinAt_iff.mp
      (hz_i_cont 0 (Set.mem_Ici.mpr le_rfl)) ((b i - a i) / 2) (by linarith)
    obtain ⟨δ₂, hδ₂, hbd₂⟩ := Metric.continuousWithinAt_iff.mp
      (hv_i_cont 0 (Set.mem_Ici.mpr le_rfl)) (v (z 0) i / 2) (half_pos hpos)
    let δ : ℝ := min (min δ₁ δ₂) (1 / 2) / 2
    have hδ_pos : 0 < δ := half_pos (lt_min (lt_min hδ₁ hδ₂) (by norm_num))
    refine ⟨δ, (v (z 0) i / 2) ^ 2, hδ_pos,
      (half_lt_self (lt_min (lt_min hδ₁ hδ₂) (by norm_num))).trans
        ((min_le_right _ _).trans_lt (by norm_num)), by positivity, fun s hs ↦ ?_⟩
    have hs_lt_min : s < min (min δ₁ δ₂) (1 / 2) :=
      hs.2.trans_lt (half_lt_self (lt_min (lt_min hδ₁ hδ₂) (by norm_num)))
    have hs_dist₁ : dist s 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs_lt_min.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hs_dist₂ : dist s 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs_lt_min.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hz_lt_b : z s i < b i := by
      have h1 := hbd₁ hs.1 hs_dist₁
      rw [Real.dist_eq, abs_lt] at h1
      linarith [le_antisymm hxa hax₀]
    have hv_ge : v (z 0) i / 2 ≤ v (z s) i := by
      have h1 := hbd₂ hs.1 hs_dist₂
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    have hproj_ge : v (z 0) i / 2 ≤ boxTangentProj a b (z s) (v (z s)) i := by
      rw [boxTangentProj_apply, ite_eq_left hab]
      split_ifs with h1 h2
      · exact hv_ge.trans (le_max_right 0 _)
      · exact absurd h2 (not_le.mpr hz_lt_b)
      · exact hv_ge
    refine (pow_le_pow_left₀ (by positivity) (hproj_ge.trans (le_abs_self _)) 2).trans ?_
    exact hnorm_ge s
  · by_cases hbx : b i ≤ z 0 i
    · have hneg : v (z 0) i < 0 := by
        rw [boxTangentProj_apply, ite_eq_left hab, ite_eq_right hxa, ite_eq_left hbx] at hi
        by_contra! hge
        rw [min_eq_left hge] at hi
        exact hi rfl
      obtain ⟨δ₁, hδ₁, hbd₁⟩ := Metric.continuousWithinAt_iff.mp
        (hz_i_cont 0 (Set.mem_Ici.mpr le_rfl)) ((b i - a i) / 2) (by linarith)
      obtain ⟨δ₂, hδ₂, hbd₂⟩ := Metric.continuousWithinAt_iff.mp
        (hv_i_cont 0 (Set.mem_Ici.mpr le_rfl)) (-v (z 0) i / 2) (by linarith)
      let δ : ℝ := min (min δ₁ δ₂) (1 / 2) / 2
      have hδ_pos : 0 < δ := half_pos (lt_min (lt_min hδ₁ hδ₂) (by norm_num))
      refine ⟨δ, (-v (z 0) i / 2) ^ 2, hδ_pos,
        (half_lt_self (lt_min (lt_min hδ₁ hδ₂) (by norm_num))).trans
          ((min_le_right _ _).trans_lt (by norm_num)),
        sq_pos_of_pos (by linarith), fun s hs ↦ ?_⟩
      have hs_lt_min : s < min (min δ₁ δ₂) (1 / 2) :=
        hs.2.trans_lt (half_lt_self (lt_min (lt_min hδ₁ hδ₂) (by norm_num)))
      have hs_dist₁ : dist s 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact hs_lt_min.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hs_dist₂ : dist s 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact hs_lt_min.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have ha_lt_z : a i < z s i := by
        have h1 := hbd₁ hs.1 hs_dist₁
        rw [Real.dist_eq, abs_lt] at h1
        linarith [le_antisymm hxb₀ hbx]
      have hv_le : v (z s) i ≤ v (z 0) i / 2 := by
        have h1 := hbd₂ hs.1 hs_dist₂
        rw [Real.dist_eq, abs_lt] at h1
        linarith
      have hproj_le : boxTangentProj a b (z s) (v (z s)) i ≤ v (z 0) i / 2 := by
        rw [boxTangentProj_apply, ite_eq_left hab, ite_eq_right (not_le.mpr ha_lt_z)]
        split_ifs with h2
        · exact (min_le_right 0 _).trans hv_le
        · exact hv_le
      refine (pow_le_pow_left₀ (by linarith)
        ((by linarith : -v (z 0) i / 2 ≤ -boxTangentProj a b (z s) (v (z s)) i).trans
          (neg_le_abs _)) 2).trans ?_
      exact hnorm_ge s
    · have hne : v (z 0) i ≠ 0 := by
        rw [boxTangentProj_apply, ite_eq_left hab, ite_eq_right hxa, ite_eq_right hbx] at hi
        exact hi
      have habs_pos : 0 < |v (z 0) i| := abs_pos.mpr hne
      obtain ⟨δ₁, hδ₁, hbd₁⟩ := Metric.continuousWithinAt_iff.mp
        (hz_i_cont 0 (Set.mem_Ici.mpr le_rfl))
        (min (z 0 i - a i) (b i - z 0 i) / 2)
        (half_pos (lt_min (sub_pos.mpr (not_le.mp hxa)) (sub_pos.mpr (not_le.mp hbx))))
      obtain ⟨δ₂, hδ₂, hbd₂⟩ := Metric.continuousWithinAt_iff.mp
        (hv_i_cont 0 (Set.mem_Ici.mpr le_rfl)) (|v (z 0) i| / 2) (half_pos habs_pos)
      let δ : ℝ := min (min δ₁ δ₂) (1 / 2) / 2
      have hδ_pos : 0 < δ := half_pos (lt_min (lt_min hδ₁ hδ₂) (by norm_num))
      refine ⟨δ, (|v (z 0) i| / 2) ^ 2, hδ_pos,
        (half_lt_self (lt_min (lt_min hδ₁ hδ₂) (by norm_num))).trans
          ((min_le_right _ _).trans_lt (by norm_num)), by positivity, fun s hs ↦ ?_⟩
      have hs_lt_min : s < min (min δ₁ δ₂) (1 / 2) :=
        hs.2.trans_lt (half_lt_self (lt_min (lt_min hδ₁ hδ₂) (by norm_num)))
      have hs_dist₁ : dist s 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact hs_lt_min.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hs_dist₂ : dist s 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact hs_lt_min.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hz_in : a i < z s i ∧ z s i < b i := by
        have h1 := hbd₁ hs.1 hs_dist₁
        rw [Real.dist_eq, abs_lt] at h1
        exact ⟨by linarith [min_le_left (z 0 i - a i) (b i - z 0 i)],
          by linarith [min_le_right (z 0 i - a i) (b i - z 0 i)]⟩
      have hv_ge : |v (z 0) i| / 2 ≤ |v (z s) i| := by
        have h1 : |v (z s) i - v (z 0) i| < |v (z 0) i| / 2 := by
          rw [← Real.dist_eq]
          exact hbd₂ hs.1 hs_dist₂
        have htri : |v (z 0) i| - |v (z s) i| ≤ |v (z s) i - v (z 0) i| := by
          rw [abs_sub_comm]
          exact abs_sub_abs_le_abs_sub (v (z 0) i) (v (z s) i)
        linarith
      have hproj_eq : boxTangentProj a b (z s) (v (z s)) i = v (z s) i := by
        rw [boxTangentProj_apply, ite_eq_left hab, ite_eq_right (not_le.mpr hz_in.1),
          ite_eq_right (not_le.mpr hz_in.2)]
      exact ((pow_le_pow_left₀ (by positivity) hv_ge 2).trans_eq (by rw [← hproj_eq])).trans
        (hnorm_ge s)

/-- If the objective `F` is constant along the forward projected gradient trajectory starting at
`x ∈ boxSet a b`, then `x` is a projected box equilibrium for `-gradF`. -/
theorem mem_boxEquilibria_of_grad_projectedBoxFlow_eq {d : ℕ} {a b : Fin d → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ x ∈ boxSet a b, HasGradientAt F (gradF x) x)
    {L : ℝ≥0} (hlip : LipschitzOnWith L gradF (boxSet a b))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ boxSet a b)
    (heq : ∀ t ≥ 0, F (projectedBoxFlow a b (fun y ↦ -gradF y) t x) = F x) :
    x ∈ boxEquilibria a b (fun y ↦ -gradF y) := by
  by_contra hx_not
  let v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ -gradF y
  let z : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ projectedBoxFlow a b v s x
  have hv_lip : LipschitzOnWith L v (boxSet a b) := lipschitzOnWith_neg_of_lipschitzOnWith hlip
  have hz : IsProjectedBoxSol a b v z := isProjectedBoxSol_projectedBoxFlow hv_lip hx
  have hz0 : z 0 = x := projectedBoxFlow_zero a b v x
  have hnot0 : boxTangentProj a b (z 0) (v (z 0)) ≠ 0 := by
    rw [hz0]
    exact fun h0 ↦ hx_not ⟨hx, h0⟩
  obtain ⟨δ, c, hδ_pos, hδ_lt1, hc_pos, hlow⟩ :=
    exists_pos_lower_bound_norm_boxTangentProj_sq hv_lip.continuousOn hz.1 hz.2.1 hnot0
  have hdiss := grad_sub_of_isProjectedBoxSol_eq_neg_integral hgrad hlip.continuousOn hz zero_le_one
  have hint_zero : ∫ s in (0 : ℝ)..1, ‖boxTangentProj a b (z s) (v (z s))‖ ^ 2 = 0 := by
    have h1 := heq 1 zero_le_one
    have h0 := heq 0 le_rfl
    change F (z 1) = F x at h1
    change F (z 0) = F x at h0
    linarith
  let φ : ℝ → ℝ := fun s ↦ ‖boxTangentProj a b (z s) (v (z s))‖ ^ 2
  have hg_int : IntervalIntegrable
      (fun s ↦ boxTangentProj a b (z s) (v (z s))) volume 0 1 :=
    intervalIntegrable_boxTangentProj hv_lip.continuousOn zero_le_one
      (fun s hs ↦ hz.1 s hs.1) (hz.2.1.mono Set.Icc_subset_Ici_self)
  obtain ⟨M₀, hM₀⟩ :=
    ((isCompact_boxSet a b).image_of_continuousOn hv_lip.continuousOn).isBounded.exists_norm_le
  let M : ℝ := max 0 M₀
  have hφ_int : IntervalIntegrable φ volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (integrableOn_const (C := M ^ 2) (hs := measure_Ioc_lt_top.ne)).mono'
      (hg_int.1.aestronglyMeasurable.norm.pow 2) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hns : ‖boxTangentProj a b (z s) (v (z s))‖ ≤ M :=
      (norm_boxTangentProj_le a b (z s) (v (z s))).trans
        ((hM₀ (v (z s)) ⟨z s, hz.1 s hs.1.le, rfl⟩).trans (le_max_right 0 M₀))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hns 2
  have hsplit : ∫ s in (0 : ℝ)..1, φ s =
      (∫ s in (0 : ℝ)..δ, φ s) + ∫ s in δ..1, φ s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hφ_int.mono_set (by
        rw [Set.uIcc_of_le hδ_pos.le, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_right hδ_lt1.le))
      (hφ_int.mono_set (by
        rw [Set.uIcc_of_le hδ_lt1.le, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_left hδ_pos.le))).symm
  have hpart1 : c * δ ≤ ∫ s in (0 : ℝ)..δ, φ s := by
    have hconst : ∫ _s in (0 : ℝ)..δ, c = c * δ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hδ_pos.le intervalIntegrable_const
      (hφ_int.mono_set (by
        rw [Set.uIcc_of_le hδ_pos.le, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_right hδ_lt1.le))
      hlow
  have hpart2 : 0 ≤ ∫ s in δ..1, φ s :=
    intervalIntegral.integral_nonneg hδ_lt1.le fun _ _ ↦ sq_nonneg _
  have hpos_int : 0 < ∫ s in (0 : ℝ)..1, φ s := by
    have hcd : 0 < c * δ := mul_pos hc_pos hδ_pos
    linarith
  exact hpos_int.ne' hint_zero

end GradientDissipation

/-! ### 3. Morse–Sard Theorem Across All Coordinate Faces -/

section MorseSardFaces

private noncomputable def faceLinearMap {d : ℕ} (I : Finset (Fin d)) :
    EuclideanSpace ℝ (Fin I.card) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun u := WithLp.toLp 2 fun i : Fin d ↦
    if hi : i ∈ I then u (I.equivFin ⟨i, hi⟩) else 0
  map_add' u v := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c u := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

private noncomputable def faceLin {d : ℕ} (I : Finset (Fin d)) :
    EuclideanSpace ℝ (Fin I.card) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap (faceLinearMap I)

private lemma faceLin_apply {d : ℕ} (I : Finset (Fin d))
    (u : EuclideanSpace ℝ (Fin I.card)) (i : Fin d) :
    faceLin I u i = if hi : i ∈ I then u (I.equivFin ⟨i, hi⟩) else 0 := rfl

private noncomputable def faceBase {d : ℕ} (a b : Fin d → ℝ) (I : Finset (Fin d))
    (σ : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ if i ∈ I then 0 else if σ i then b i else a i

private noncomputable def faceEmbed {d : ℕ} (a b : Fin d → ℝ) (I : Finset (Fin d))
    (σ : Fin d → Bool) (u : EuclideanSpace ℝ (Fin I.card)) : EuclideanSpace ℝ (Fin d) :=
  faceBase a b I σ + faceLin I u

private lemma faceEmbed_apply {d : ℕ} (a b : Fin d → ℝ) (I : Finset (Fin d))
    (σ : Fin d → Bool) (u : EuclideanSpace ℝ (Fin I.card)) (i : Fin d) :
    faceEmbed a b I σ u i =
      if hi : i ∈ I then u (I.equivFin ⟨i, hi⟩) else if σ i then b i else a i := by
  simp only [faceEmbed, faceBase, PiLp.add_apply, faceLin_apply]
  by_cases hi : i ∈ I <;> simp [hi]

private lemma hasFDerivAt_faceEmbed {d : ℕ} (a b : Fin d → ℝ) (I : Finset (Fin d))
    (σ : Fin d → Bool) (u : EuclideanSpace ℝ (Fin I.card)) :
    HasFDerivAt (faceEmbed a b I σ) (faceLin I) u :=
  (faceLin I).hasFDerivAt.const_add (faceBase a b I σ)

private lemma contDiff_faceEmbed {d : ℕ} (a b : Fin d → ℝ) (I : Finset (Fin d))
    (σ : Fin d → Bool) (n : ℕ∞ω) :
    ContDiff ℝ n (faceEmbed a b I σ) :=
  (contDiff_const.add (faceLin I).contDiff).of_le le_top

private noncomputable def faceOpenDom {d : ℕ} (a b : Fin d → ℝ) (I : Finset (Fin d))
    (σ : Fin d → Bool) (U : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin I.card)) :=
  (faceEmbed a b I σ ⁻¹' U) ∩
    {u : EuclideanSpace ℝ (Fin I.card) | ∀ j : Fin I.card,
      a (I.equivFin.symm j).1 < u j ∧ u j < b (I.equivFin.symm j).1}

private lemma isOpen_faceOpenDom {d : ℕ} (a b : Fin d → ℝ) (I : Finset (Fin d))
    (σ : Fin d → Bool) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) :
    IsOpen (faceOpenDom a b I σ U) := by
  refine (hU.preimage (contDiff_faceEmbed a b I σ ⊤).continuous).inter ?_
  have heq : {u : EuclideanSpace ℝ (Fin I.card) | ∀ j : Fin I.card,
      a (I.equivFin.symm j).1 < u j ∧ u j < b (I.equivFin.symm j).1} =
      ⋂ j : Fin I.card, (fun u : EuclideanSpace ℝ (Fin I.card) ↦ u j) ⁻¹'
        Set.Ioo (a (I.equivFin.symm j).1) (b (I.equivFin.symm j).1) := by
    ext u
    simp [Set.mem_Ioo]
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin I.card ↦ ℝ) j)

private lemma boxEquilibria_subset_iUnion_faces {d : ℕ} {a b : Fin d → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hCU : boxSet a b ⊆ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {n : ℕ∞ω}
    (hF : ∀ x ∈ U, ContDiffAt ℝ n F x) (hn : ((max d 1 : ℕ) : ℕ∞ω) ≤ n) :
    F '' boxEquilibria a b (fun x ↦ -gradient F x) ⊆
      ⋃ (I : Finset (Fin d)) (σ : Fin d → Bool),
        (F ∘ faceEmbed a b I σ) '' (faceOpenDom a b I σ U ∩
          {u | ¬ Function.Surjective (fderiv ℝ (F ∘ faceEmbed a b I σ) u)}) := by
  classical
  rintro _ ⟨x, hx_eq, rfl⟩
  have hx_box : x ∈ boxSet a b := hx_eq.1
  let I : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ a i < x i ∧ x i < b i
  let σ : Fin d → Bool := fun i : Fin d ↦ decide (x i = b i)
  let u : EuclideanSpace ℝ (Fin I.card) := WithLp.toLp 2 fun j : Fin I.card ↦
    x (I.equivFin.symm j).1
  have hu_embed : faceEmbed a b I σ u = x := by
    ext i
    rw [faceEmbed_apply]
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceDIte]
      change x (I.equivFin.symm (I.equivFin ⟨i, hi⟩)).1 = x i
      rw [Equiv.symm_apply_apply]
    · simp only [hi, ↓reduceDIte]
      have hnot : ¬ (a i < x i ∧ x i < b i) :=
        fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      obtain ⟨hax, hxb⟩ := mem_boxSet_iff.mp hx_box i
      by_cases hxb_eq : x i = b i
      · simp [σ, hxb_eq]
      · have hxa_eq : x i = a i := by
          rcases eq_or_lt_of_le hax with h | h
          · exact h.symm
          · exact absurd ⟨h, lt_of_le_of_ne hxb hxb_eq⟩ hnot
        have hab_ne : a i ≠ b i := fun h ↦ hxb_eq (hxa_eq.trans h)
        simp [σ, hxa_eq, hab_ne]
  have hu_dom : u ∈ faceOpenDom a b I σ U := by
    refine ⟨?_, fun j ↦ ?_⟩
    · change faceEmbed a b I σ u ∈ U
      rw [hu_embed]
      exact hCU hx_box
    · have hjI : (I.equivFin.symm j).1 ∈ I := (I.equivFin.symm j).2
      exact (Finset.mem_filter.mp hjI).2
  have hn_ne0 : n ≠ 0 := by
    intro h0
    rw [h0] at hn
    have hpos : 0 < max d 1 := lt_of_lt_of_le zero_lt_one (le_max_right d 1)
    exact not_le_of_gt (Nat.cast_pos.mpr hpos : (0 : ℕ∞ω) < ((max d 1 : ℕ) : ℕ∞ω)) hn
  have hFx_diff : DifferentiableAt ℝ F x := (hF x (hCU hx_box)).differentiableAt hn_ne0
  have hcomp_fderiv : HasFDerivAt (F ∘ faceEmbed a b I σ)
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (gradient F x)).comp
        (faceLin I)) u := by
    have h1 : HasFDerivAt F
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (gradient F x))
        (faceEmbed a b I σ u) := by
      rw [hu_embed]
      exact hFx_diff.hasGradientAt.hasFDerivAt
    exact h1.comp u (hasFDerivAt_faceEmbed a b I σ u)
  have hfderiv_zero : fderiv ℝ (F ∘ faceEmbed a b I σ) u = 0 := by
    rw [hcomp_fderiv.fderiv]
    ext v
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      zero_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [faceLin_apply]
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceDIte]
      obtain ⟨hax_lt, hxb_lt⟩ := (Finset.mem_filter.mp hi).2
      have hcoord := ((mem_boxEquilibria_iff_coord.mp hx_eq).2 i (hax_lt.trans hxb_lt)).2.2
        hax_lt hxb_lt
      change (-gradient F x) i = 0 at hcoord
      simp only [PiLp.neg_apply, neg_eq_zero] at hcoord
      rw [hcoord, mul_zero]
    · simp [hi]
  have hnot_surj : ¬ Function.Surjective (fderiv ℝ (F ∘ faceEmbed a b I σ) u) := by
    rw [hfderiv_zero]
    intro hsurj
    obtain ⟨w, hw⟩ := hsurj (1 : ℝ)
    simp at hw
  refine mem_iUnion.mpr ⟨I, mem_iUnion.mpr ⟨σ, ⟨u, ⟨hu_dom, hnot_surj⟩, ?_⟩⟩⟩
  simp [hu_embed]

/-- **Morse–Sard face measure-zero theorem**: if `F` is `C^n` on an open neighborhood `U` of
`boxSet a b` with `n ≥ max d 1`, then the image `F '' boxEquilibria a b (fun x ↦ -gradient F x)`
has one-dimensional Lebesgue measure zero. -/
theorem volume_image_boxEquilibria_eq_zero_of_contDiff {d : ℕ} {a b : Fin d → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hCU : boxSet a b ⊆ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {n : ℕ∞ω}
    (hF : ∀ x ∈ U, ContDiffAt ℝ n F x) (hn : ((max d 1 : ℕ) : ℕ∞ω) ≤ n) :
    MeasureTheory.volume (F '' boxEquilibria a b (fun x ↦ -gradient F x)) = 0 := by
  refine measure_mono_null (boxEquilibria_subset_iUnion_faces hCU hF hn) ?_
  refine measure_iUnion_null fun I ↦ measure_iUnion_null fun σ ↦ ?_
  have hdom_open : IsOpen (faceOpenDom a b I σ U) := isOpen_faceOpenDom a b I σ hU
  rcases I.eq_empty_or_nonempty with rfl | hI_ne
  · have hsub : Subsingleton (EuclideanSpace ℝ (Fin (∅ : Finset (Fin d)).card)) := by
      simp only [Finset.card_empty]
      infer_instance
    exact (Set.subsingleton_of_subsingleton.image _).measure_zero volume
  · have hcomp_smooth : ∀ u ∈ faceOpenDom a b I σ U,
        ContDiffAt ℝ n (F ∘ faceEmbed a b I σ) u := fun u hu ↦
      (hF (faceEmbed a b I σ u) hu.1).comp u (contDiff_faceEmbed a b I σ n).contDiffAt
    have hdim : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin I.card)) -
        Module.finrank ℝ ℝ + 1 : ℕ) : ℕ∞ω) ≤ n := by
      rw [finrank_euclideanSpace_fin, Module.finrank_self]
      have hcard_pos : 1 ≤ I.card := Finset.one_le_card.mpr hI_ne
      have hcard_le : I.card ≤ d := by
        simpa using Finset.card_le_univ I
      have hnat : I.card - 1 + 1 ≤ max d 1 := by omega
      exact (Nat.cast_le.mpr hnat).trans hn
    exact TauCeti.addHaar_image_criticalPoints_eq_zero volume hcomp_smooth hdim

/-- **Morse–Sard face empty-interior theorem**: if `F` is `C^n` on an open neighborhood `U` of
`boxSet a b` with `n ≥ max d 1`, then `F '' boxEquilibria a b (fun x ↦ -gradient F x)` has empty
interior in `ℝ`. -/
theorem interior_image_boxEquilibria_eq_empty_of_contDiff {d : ℕ} {a b : Fin d → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hCU : boxSet a b ⊆ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {n : ℕ∞ω}
    (hF : ∀ x ∈ U, ContDiffAt ℝ n F x) (hn : ((max d 1 : ℕ) : ℕ∞ω) ≤ n) :
    interior (F '' boxEquilibria a b (fun x ↦ -gradient F x)) = ∅ :=
  MeasureTheory.Measure.interior_eq_empty_of_null
    (volume_image_boxEquilibria_eq_zero_of_contDiff hU hCU hF hn)

end MorseSardFaces

/-! ### 4. Projected Gradient Stochastic Approximation Convergence Theorems -/

section ProjectedGradientSA

/-- **Projected gradient stochastic approximation convergence (deterministic formulation)**:
under a Lipschitz gradient field `gradF` of `F` on `boxSet a b` whose equilibrium image has empty
interior, non-summable vanishing positive step sizes `aStep`, Kushner–Clark noise `ξ`, and
vanishing bias `β → 0`, the chain-recurrent equilibrium set
`Hbar := boxChainRecurrentEquilibria a b (fun x ↦ -gradF x)` is nonempty, both the continuous
interpolation `interpolatedPath aStep X` and the discrete iterates `X` converge to `Hbar` in
`Metric.infDist`, and `aptOmegaLimit (interpolatedPath aStep X) ⊆ Hbar`. -/
theorem tendsto_infDist_of_projectedGradientSA {d : ℕ} {a b : Fin d → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ x ∈ boxSet a b, HasGradientAt F (gradF x) x)
    (hF_cont : ContinuousOn F (boxSet a b))
    {L : ℝ≥0} (hlip : LipschitzOnWith L gradF (boxSet a b))
    (h_empty : interior (F '' boxEquilibria a b (fun x ↦ -gradF x)) = ∅)
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n) (ha_div : ¬ Summable aStep)
    (ha_zero : Tendsto aStep atTop (𝓝 0))
    {X ξ β : ℕ → EuclideanSpace ℝ (Fin d)} (hX0 : X 0 ∈ boxSet a b)
    (hrec : ∀ n, X (n + 1) = boxProj a b (X n + aStep n • (-gradF (X n) + ξ n + β n)))
    (hξ : IsKushnerClarkNoise aStep ξ) (hβ : Tendsto β atTop (𝓝 0)) :
    let Hbar := boxChainRecurrentEquilibria a b (fun x ↦ -gradF x)
    Hbar.Nonempty ∧
      Tendsto (fun t ↦ Metric.infDist (interpolatedPath aStep X t) Hbar) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Metric.infDist (X n) Hbar) atTop (𝓝 0) ∧
      aptOmegaLimit (interpolatedPath aStep X) ⊆ Hbar := by
  intro Hbar
  have hab : ∀ i, a i ≤ b i := nonempty_boxSet_iff.mp ⟨X 0, hX0⟩
  have hX_box : ∀ n, X n ∈ boxSet a b := by
    intro n
    induction n with
    | zero => exact hX0
    | succ k _ => rw [hrec k]; exact boxProj_mem hab _
  have hpath_box : ∀ t ≥ 0, interpolatedPath aStep X t ∈ boxSet a b := fun t _ ↦
    interpolatedPath_mem_of_convex ha_pos ha_div (convex_boxSet a b) hX_box t
  have hv_lip : LipschitzOnWith L (fun x ↦ -gradF x) (boxSet a b) :=
    lipschitzOnWith_neg_of_lipschitzOnWith hlip
  have hS := isContinuousSemigroup_projectedBoxFlow hab hv_lip
  have hS_cont := continuousOn_uncurry_projectedBoxFlow hv_lip
  have hAPT := isAsymptoticPseudotrajectory_projectedBoxSA hv_lip ha_pos ha_div ha_zero
    hX0 hrec hξ hβ
  obtain ⟨_, hICT, homega_ne, homega_eq, _, _, _⟩ :=
    hAPT.aptOmegaLimit_subset_of_setLyapunov hS hS_cont (isCompact_boxSet a b) hpath_box
      hF_cont (fun x hx _ ht ↦ grad_projectedBoxFlow_le hgrad hlip hx ht)
      (fun x hx heq ↦ mem_boxEquilibria_of_grad_projectedBoxFlow_eq hgrad hlip hx
        fun t ht ↦ heq ht)
      h_empty
  obtain ⟨_, homega_box, _⟩ :=
    aptOmegaLimit_nonempty_and_subset_of_isCompact (isCompact_boxSet a b)
      (eventually_atTop.mpr ⟨0, fun t ht ↦ hpath_box t ht⟩)
  have homega_Hbar : aptOmegaLimit (interpolatedPath aStep X) ⊆ Hbar :=
    isInternallyChainTransitive_subset_boxChainRecurrentEquilibria homega_box hICT homega_eq
  obtain ⟨hHbar_ne, _, htend_path⟩ :=
    tendsto_infDist_of_aptOmegaLimit_subset (isCompact_boxSet a b) hpath_box homega_Hbar
  have hτ_top : Tendsto (stepClock aStep) atTop atTop :=
    (tendsto_stepClock_atTop_iff_not_summable fun n ↦ (ha_pos n).le).mpr ha_div
  have htend_iter : Tendsto (fun n ↦ Metric.infDist (X n) Hbar) atTop (𝓝 0) :=
    (htend_path.comp hτ_top).congr fun n ↦ by
      rw [Function.comp_apply, interpolatedPath_stepClock ha_pos]
  exact ⟨hHbar_ne, htend_path, htend_iter, homega_Hbar⟩

/-- **Unconditional `C^n` projected gradient stochastic approximation convergence**: for any
`F` of class `C^n` (`n ≥ max d 2`) on an open neighborhood `U` of `boxSet a b`, projected gradient
stochastic approximation converges deterministically to
`boxChainRecurrentEquilibria a b (fun x ↦ -gradient F x)`. -/
theorem tendsto_infDist_of_projectedGradientSA_contDiff {d : ℕ} {a b : Fin d → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hCU : boxSet a b ⊆ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {n : ℕ∞ω}
    (hF : ∀ x ∈ U, ContDiffAt ℝ n F x) (hn : ((max d 2 : ℕ) : ℕ∞ω) ≤ n)
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n) (ha_div : ¬ Summable aStep)
    (ha_zero : Tendsto aStep atTop (𝓝 0))
    {X ξ β : ℕ → EuclideanSpace ℝ (Fin d)} (hX0 : X 0 ∈ boxSet a b)
    (hrec : ∀ n, X (n + 1) = boxProj a b (X n + aStep n • (-gradient F (X n) + ξ n + β n)))
    (hξ : IsKushnerClarkNoise aStep ξ) (hβ : Tendsto β atTop (𝓝 0)) :
    let Hbar := boxChainRecurrentEquilibria a b (fun x ↦ -gradient F x)
    Hbar.Nonempty ∧
      Tendsto (fun t ↦ Metric.infDist (interpolatedPath aStep X t) Hbar) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Metric.infDist (X n) Hbar) atTop (𝓝 0) ∧
      aptOmegaLimit (interpolatedPath aStep X) ⊆ Hbar := by
  have hn2 : (2 : ℕ∞ω) ≤ n := by
    have h2 : ((2 : ℕ) : ℕ∞ω) ≤ ((max d 2 : ℕ) : ℕ∞ω) := Nat.cast_le.mpr (le_max_right d 2)
    simpa using h2.trans hn
  have hn1 : ((max d 1 : ℕ) : ℕ∞ω) ≤ n :=
    (Nat.cast_le.mpr (by omega : max d 1 ≤ max d 2)).trans hn
  have hn_ne0 : n ≠ 0 := by
    intro h0
    rw [h0] at hn2
    exact not_le_of_gt (by norm_num : (0 : ℕ∞ω) < 2) hn2
  have hgrad : ∀ x ∈ boxSet a b, HasGradientAt F (gradient F x) x := fun x hx ↦
    ((hF x (hCU hx)).differentiableAt hn_ne0).hasGradientAt
  have hF_cont : ContinuousOn F (boxSet a b) := fun x hx ↦
    (hF x (hCU hx)).continuousAt.continuousWithinAt
  have hgrad_cd : ∀ x ∈ boxSet a b, ContDiffAt ℝ 1 (gradient F) x := fun x hx ↦ by
    have h1 : ContDiffAt ℝ 2 F x := (hF x (hCU hx)).of_le hn2
    have h1' : ContDiffAt ℝ ((1 : ℕ) + 1) F x := by norm_num at h1 ⊢; exact h1
    exact h1'.gradient_right le_rfl
  have hfderiv_cont : ContinuousOn (fun x ↦ ‖fderiv ℝ (gradient F) x‖) (boxSet a b) := fun x hx ↦
    ((hgrad_cd x hx).continuousAt_fderiv one_ne_zero).norm.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ :=
    ((isCompact_boxSet a b).image_of_continuousOn hfderiv_cont).isBounded.exists_norm_le
  let L : ℝ≥0 := ⟨max 0 M₀, le_max_left 0 M₀⟩
  have hlip : LipschitzOnWith L (gradient F) (boxSet a b) :=
    (convex_boxSet a b).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hgrad_cd x hx).differentiableAt one_ne_zero)
      fun x hx ↦ by
        change ‖fderiv ℝ (gradient F) x‖ ≤ (L : ℝ)
        have h1 := hM₀ ‖fderiv ℝ (gradient F) x‖ ⟨x, hx, rfl⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_right 0 M₀)
  exact tendsto_infDist_of_projectedGradientSA hgrad hF_cont hlip
    (interior_image_boxEquilibria_eq_empty_of_contDiff hU hCU hF hn1)
    ha_pos ha_div ha_zero hX0 hrec hξ hβ

/-- **Almost-sure projected gradient stochastic approximation convergence**: on a measure space
`(Ω, μ)`, if the box-projected gradient stochastic approximation hypotheses hold `μ`-almost
surely, then `μ`-almost surely `Metric.infDist (X n ω₀) Hbar → 0` and
`aptOmegaLimit (interpolatedPath aStep (fun n ↦ X n ω₀)) ⊆ Hbar`. -/
theorem ae_tendsto_infDist_of_projectedGradientSA {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {a b : Fin d → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ x ∈ boxSet a b, HasGradientAt F (gradF x) x)
    (hF_cont : ContinuousOn F (boxSet a b))
    {L : ℝ≥0} (hlip : LipschitzOnWith L gradF (boxSet a b))
    (h_empty : interior (F '' boxEquilibria a b (fun x ↦ -gradF x)) = ∅)
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n) (ha_div : ¬ Summable aStep)
    (ha_zero : Tendsto aStep atTop (𝓝 0))
    {X ξ β : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX0 : ∀ᵐ ω₀ ∂μ, X 0 ω₀ ∈ boxSet a b)
    (hrec : ∀ᵐ ω₀ ∂μ, ∀ n,
      X (n + 1) ω₀ = boxProj a b (X n ω₀ + aStep n • (-gradF (X n ω₀) + ξ n ω₀ + β n ω₀)))
    (hξ : ∀ᵐ ω₀ ∂μ, IsKushnerClarkNoise aStep (fun n ↦ ξ n ω₀))
    (hβ : ∀ᵐ ω₀ ∂μ, Tendsto (fun n ↦ β n ω₀) atTop (𝓝 0)) :
    let Hbar := boxChainRecurrentEquilibria a b (fun x ↦ -gradF x)
    ∀ᵐ ω₀ ∂μ, Tendsto (fun n ↦ Metric.infDist (X n ω₀) Hbar) atTop (𝓝 0) ∧
      aptOmegaLimit (interpolatedPath aStep (fun n ↦ X n ω₀)) ⊆ Hbar := by
  intro Hbar
  filter_upwards [hX0, hrec, hξ, hβ] with ω₀ hX0_ω hrec_ω hξ_ω hβ_ω
  obtain ⟨-, -, htend_iter, homega⟩ := tendsto_infDist_of_projectedGradientSA
    (X := fun n ↦ X n ω₀) (ξ := fun n ↦ ξ n ω₀) (β := fun n ↦ β n ω₀)
    hgrad hF_cont hlip h_empty ha_pos ha_div ha_zero hX0_ω hrec_ω hξ_ω hβ_ω
  exact ⟨htend_iter, homega⟩

/-- **Unconditional `C^n` almost-sure projected gradient stochastic approximation convergence**:
on a measure space `(Ω, μ)`, for `F` of class `C^n` (`n ≥ max d 2`) on an open neighborhood `U` of
`boxSet a b`, `μ`-almost surely `Metric.infDist (X n ω₀) Hbar → 0` and
`aptOmegaLimit (interpolatedPath aStep (fun n ↦ X n ω₀)) ⊆ Hbar`. -/
theorem ae_tendsto_infDist_of_projectedGradientSA_contDiff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {a b : Fin d → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hCU : boxSet a b ⊆ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {n : ℕ∞ω}
    (hF : ∀ x ∈ U, ContDiffAt ℝ n F x) (hn : ((max d 2 : ℕ) : ℕ∞ω) ≤ n)
    {aStep : ℕ → ℝ} (ha_pos : ∀ n, 0 < aStep n) (ha_div : ¬ Summable aStep)
    (ha_zero : Tendsto aStep atTop (𝓝 0))
    {X ξ β : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX0 : ∀ᵐ ω₀ ∂μ, X 0 ω₀ ∈ boxSet a b)
    (hrec : ∀ᵐ ω₀ ∂μ, ∀ n,
      X (n + 1) ω₀ = boxProj a b (X n ω₀ + aStep n • (-gradient F (X n ω₀) + ξ n ω₀ + β n ω₀)))
    (hξ : ∀ᵐ ω₀ ∂μ, IsKushnerClarkNoise aStep (fun n ↦ ξ n ω₀))
    (hβ : ∀ᵐ ω₀ ∂μ, Tendsto (fun n ↦ β n ω₀) atTop (𝓝 0)) :
    let Hbar := boxChainRecurrentEquilibria a b (fun x ↦ -gradient F x)
    ∀ᵐ ω₀ ∂μ, Tendsto (fun n ↦ Metric.infDist (X n ω₀) Hbar) atTop (𝓝 0) ∧
      aptOmegaLimit (interpolatedPath aStep (fun n ↦ X n ω₀)) ⊆ Hbar := by
  intro Hbar
  filter_upwards [hX0, hrec, hξ, hβ] with ω₀ hX0_ω hrec_ω hξ_ω hβ_ω
  obtain ⟨-, -, htend_iter, homega⟩ := tendsto_infDist_of_projectedGradientSA_contDiff
    (X := fun n ↦ X n ω₀) (ξ := fun n ↦ ξ n ω₀) (β := fun n ↦ β n ω₀)
    hU hCU hF hn ha_pos ha_div ha_zero hX0_ω hrec_ω hξ_ω hβ_ω
  exact ⟨htend_iter, homega⟩

end ProjectedGradientSA

/-! ### 5. Concrete Two-Dimensional Boundary-Equilibrium Witness -/

section BoundaryWitness

private noncomputable def witnessObj2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 + (x 1 - 1 / 2) ^ 2

private lemma hasGradientAt_witnessObj2D (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt witnessObj2D (WithLp.toLp 2 (![(1 : ℝ), 2 * (x 1 - 1 / 2)])) x := by
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1 - 1 / 2) ^ 2)
      ((2 * (x 1 - 1 / 2)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x := by
    have hbase : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 - 1 / 2)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.sub_const (1 / 2 : ℝ)
    convert hbase.pow 2 using 1
    ext w
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one,
      EuclideanSpace.proj, PiLp.proj_apply]
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + (y 1 - 1 / 2) ^ 2) _ x
  refine (hd0.add hd1).congr_fderiv ?_
  ext w
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.proj,
    PiLp.proj_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma gradient_witnessObj2D (x : EuclideanSpace ℝ (Fin 2)) :
    gradient witnessObj2D x = WithLp.toLp 2 (![(1 : ℝ), 2 * (x 1 - 1 / 2)]) :=
  (hasGradientAt_witnessObj2D x).gradient

private lemma contDiff_witnessObj2D : ContDiff ℝ ⊤ witnessObj2D := by
  have hc0 : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1 - 1 / 2) ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2
  exact hc0.add hc1

/-- **Concrete `Fin 2` boundary-equilibrium witness**: on `[0, 1]^2` with objective
`F x = x 0 + (x 1 - 1 / 2) ^ 2`, the boundary point `xStar = (0, 1 / 2)` is the unique
projected box equilibrium (`boxEquilibria a b (fun x ↦ -gradient F x) = {xStar}`) even though
`gradient F xStar ≠ 0`, and the projected gradient iteration `X (n + 1) = boxProj a b ...` with
`aStep n = 1 / (n + 1)` starting from `X 0 = (1, 1) ≠ xStar` converges to `xStar`. -/
theorem exists_boundary_boxEquilibrium_witness :
    ∃ (a b : Fin 2 → ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
      (xStar : EuclideanSpace ℝ (Fin 2)) (aStep : ℕ → ℝ)
      (X : ℕ → EuclideanSpace ℝ (Fin 2)),
      a = ![0, 0] ∧ b = ![1, 1] ∧
      (∀ x, ContDiffAt ℝ ⊤ F x) ∧
      xStar ∈ boxSet a b ∧
      gradient F xStar ≠ 0 ∧
      boxEquilibria a b (fun x ↦ -gradient F x) = {xStar} ∧
      boxChainRecurrentEquilibria a b (fun x ↦ -gradient F x) = {xStar} ∧
      aStep = (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∧
      X 0 = WithLp.toLp 2 (![(1 : ℝ), 1]) ∧
      X 0 ∈ boxSet a b ∧ X 0 ≠ xStar ∧
      (∀ n, X (n + 1) = boxProj a b (X n + aStep n • (-gradient F (X n)))) ∧
      Tendsto X atTop (𝓝 xStar) := by
  let a : Fin 2 → ℝ := ![0, 0]
  let b : Fin 2 → ℝ := ![1, 1]
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![(0 : ℝ), 1 / 2])
  let aStep : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let X : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec (WithLp.toLp 2 (![(1 : ℝ), 1]))
    fun n x ↦ boxProj a b (x + aStep n • (-gradient witnessObj2D x))
  have hxStar_box : xStar ∈ boxSet a b := by
    rw [mem_boxSet_iff]
    intro i
    fin_cases i <;> simp [a, b, xStar]
    norm_num
  have hgrad_ne : gradient witnessObj2D xStar ≠ 0 := by
    intro h0
    have h0' := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [gradient_witnessObj2D, xStar] at h0'
  have hxStar_eq : xStar ∈ boxEquilibria a b (fun x ↦ -gradient witnessObj2D x) := by
    rw [mem_boxEquilibria_iff_coord]
    refine ⟨hxStar_box, fun i _ ↦ ?_⟩
    fin_cases i
    · change (xStar 0 = a 0 → (-gradient witnessObj2D xStar) 0 ≤ 0) ∧
        (xStar 0 = b 0 → 0 ≤ (-gradient witnessObj2D xStar) 0) ∧
        (a 0 < xStar 0 → xStar 0 < b 0 → (-gradient witnessObj2D xStar) 0 = 0)
      have hc0 : (-gradient witnessObj2D xStar) 0 = -1 := by
        simp [gradient_witnessObj2D]
      rw [hc0]
      refine ⟨fun _ ↦ by norm_num, fun h ↦ by simp [xStar, b] at h,
        fun h _ ↦ by simp [xStar, a] at h⟩
    · change (xStar 1 = a 1 → (-gradient witnessObj2D xStar) 1 ≤ 0) ∧
        (xStar 1 = b 1 → 0 ≤ (-gradient witnessObj2D xStar) 1) ∧
        (a 1 < xStar 1 → xStar 1 < b 1 → (-gradient witnessObj2D xStar) 1 = 0)
      have hc1 : (-gradient witnessObj2D xStar) 1 = 0 := by
        simp [gradient_witnessObj2D, xStar]
      rw [hc1]
      refine ⟨fun h ↦ by simp [xStar, a] at h,
        fun h ↦ by simp [xStar, b] at h, fun _ _ ↦ rfl⟩
  have heq_sub : boxEquilibria a b (fun x ↦ -gradient witnessObj2D x) ⊆ {xStar} := by
    intro x hx
    rw [mem_singleton_iff]
    rw [mem_boxEquilibria_iff_coord] at hx
    obtain ⟨hx_box, hcoord⟩ := hx
    have hx0_le : 0 ≤ x 0 ∧ x 0 ≤ 1 := by simpa [a, b] using mem_boxSet_iff.mp hx_box 0
    have hx1_le : 0 ≤ x 1 ∧ x 1 ≤ 1 := by simpa [a, b] using mem_boxSet_iff.mp hx_box 1
    have hc0 := hcoord 0 (by simp [a, b])
    have hc1 := hcoord 1 (by simp [a, b])
    have hg0 : (-gradient witnessObj2D x) 0 = -1 := by simp [gradient_witnessObj2D]
    have hg1 : (-gradient witnessObj2D x) 1 = -(2 * (x 1 - 1 / 2)) := by
      simp [gradient_witnessObj2D]
    rw [hg0] at hc0
    rw [hg1] at hc1
    have hx0 : x 0 = 0 := by
      rcases eq_or_lt_of_le hx0_le.1 with h0 | h0
      · exact h0.symm
      · rcases eq_or_lt_of_le hx0_le.2 with h1 | h1
        · linarith [hc0.2.1 h1]
        · linarith [hc0.2.2 h0 h1]
    have hx1 : x 1 = 1 / 2 := by
      rcases eq_or_lt_of_le hx1_le.1 with h0 | h0
      · linarith [hc1.1 h0.symm]
      · rcases eq_or_lt_of_le hx1_le.2 with h1 | h1
        · linarith [hc1.2.1 h1]
        · linarith [hc1.2.2 h0 h1]
    ext i
    fin_cases i <;> simp [xStar, hx0, hx1]
  have heq_eq : boxEquilibria a b (fun x ↦ -gradient witnessObj2D x) = {xStar} :=
    Set.Subset.antisymm heq_sub (Set.singleton_subset_iff.mpr hxStar_eq)
  have hX0_box : X 0 ∈ boxSet a b := by
    rw [mem_boxSet_iff]; intro i; fin_cases i <;> simp [X, a, b]
  have hX0_ne : X 0 ≠ xStar := by
    intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [X, xStar] at h0
  have ha_pos : ∀ n, 0 < aStep n := fun n ↦ by dsimp [aStep]; positivity
  have hrec : ∀ n, X (n + 1) =
      boxProj a b (X n + aStep n • (-gradient witnessObj2D (X n) + 0 + 0)) := fun n ↦ by
    rw [add_zero, add_zero]
  obtain ⟨hHbar_ne, _, htend_iter, _⟩ := tendsto_infDist_of_projectedGradientSA_contDiff
    isOpen_univ (Set.subset_univ _) (fun x _ ↦ contDiff_witnessObj2D.contDiffAt) le_top
    ha_pos isRobbinsMonroStepSize_one_div_succ.not_summable
    isRobbinsMonroStepSize_one_div_succ.tendsto_zero hX0_box
    hrec (isKushnerClarkNoise_of_tendsto (s := 0) (by simp)) tendsto_const_nhds
  obtain ⟨y, hy⟩ := hHbar_ne
  have hy_eq : y = xStar := mem_singleton_iff.mp
    (heq_sub (boxChainRecurrentEquilibria_subset_boxEquilibria a b _ hy))
  subst hy_eq
  have hHbar_eq : boxChainRecurrentEquilibria a b (fun x ↦ -gradient witnessObj2D x) = {xStar} :=
    Set.Subset.antisymm
      ((boxChainRecurrentEquilibria_subset_boxEquilibria a b _).trans heq_sub)
      (Set.singleton_subset_iff.mpr hy)
  have htend_xStar : Tendsto X atTop (𝓝 xStar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine htend_iter.congr fun n ↦ ?_
    rw [hHbar_eq, Metric.infDist_singleton]
  exact ⟨a, b, witnessObj2D, xStar, aStep, X, rfl, rfl,
    fun _ ↦ contDiff_witnessObj2D.contDiffAt, hxStar_box, hgrad_ne, heq_eq, hHbar_eq,
    rfl, rfl, hX0_box, hX0_ne, fun _ ↦ rfl, htend_xStar⟩

end BoundaryWitness

end

end ProbabilityTheory

