module

public import PaperLib.Analysis.PDE.OverdeterminedBallDefect
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

import PaperLib.Analysis.PDE.SerrinSoap.ParallelStability
import PaperLib.Analysis.PDE.SerrinSoap.SerrinStability
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Quantitative Stability for Classical Serrin and Parallel-Surface Overdetermined PDEs

This module formalizes the classical second-order elliptic quantitative stability pillars for
Serrin's overdetermined Neumann problem and the parallel-surface overdetermined problem on
connected bounded `C^{2,α}` domains in `ℝᵈ` (`d ≥ 2`), together with standard-Lean-axiom base cases
on round balls and a genuine `C^∞` disconnected two-ball counterexample proving the sharpness of the
connectedness hypothesis `IsPreconnected Ω` in the local problem:

1. **Aftalion–Busca–Reichel Logarithmic Serrin Stability**
   (`TauCeti.PDE.aftalion_busca_reichel_serrin_stability`): Aftalion, Busca, and Reichel (1999),
   *Advances in Differential Equations* **4**, no. 6, 907–932, Theorem 1.
2. **Ciraolo–Magnanini–Sakaguchi Linear Parallel-Surface Stability**
   (`TauCeti.PDE.ciraolo_magnanini_sakaguchi_parallel_surface_stability`): Ciraolo, Magnanini, and
   Sakaguchi (2016), *Journal d'Analyse Mathématique* **128**, 337–353, Theorem 1.1.
3. **Standard-Lean-axiom Minkowski ball identity, parallel-surface zero-defect base case, and
   disconnected two-ball sharpness counterexample** (`TauCeti.PDE.minkowskiSum_balls_eq_ball`,
   `TauCeti.PDE.classicalBallTorsion_parallel_surface_zero_defect`,
   `TauCeti.PDE.exists_disconnected_two_balls_constant_neumann`).

## Main declarations

* `TauCeti.PDE.aftalion_busca_reichel_serrin_stability`
* `TauCeti.PDE.ciraolo_magnanini_sakaguchi_parallel_surface_stability`
* `TauCeti.PDE.minkowskiSum_balls_eq_ball`
* `TauCeti.PDE.classicalBallTorsion_parallel_surface_zero_defect`
* `TauCeti.PDE.exists_disconnected_two_balls_constant_neumann`
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Pointwise RealInnerProductSpace

namespace TauCeti.PDE

section PublishedPillars

/-- **Aftalion–Busca–Reichel Quantitative Stability for Serrin's Overdetermined Problem**
(Aftalion, Busca, and Reichel, *Advances in Differential Equations* **4** (1999), no. 6, 907–932,
Theorem 1): for `d ≥ 2`, `α ∈ (0, 1)`, and uniform `C^{2,α}` boundary, diameter, supremum,
Lipschitz, and boundary-slope bounds `(r₀, M_bdry, D_max, U_max, L_f, d₀)`, there exist
`ε ∈ (0, 1)` and `C > 0` such that for every connected nonempty bounded `C^{2,α}` domain `Ω ⊆ ℝᵈ`
with outward unit normal `ν` and every positive `C²` solution `u` of `-Δ u = f(u)` in `Ω`, `u = 0`
on `∂Ω`, `|∂_ν u| ≥ d₀` on `∂Ω`, if the `C¹(∂Ω)` Neumann defect
`η = uniformNormOn (∂Ω) (∂_ν u - c) + lipSeminormOn (∂Ω) (∂_ν u - c)` satisfies `η < ε`, then
`ballDefect Ω ≤ C * |log η| ^ (-1 / d)`. -/
theorem aftalion_busca_reichel_serrin_stability {d : ℕ} (hd : 2 ≤ d)
    {α r₀ M_bdry D_max U_max L_f d₀ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hr₀ : 0 < r₀) (hM_bdry : 0 < M_bdry)
    (hD : 0 < D_max) (hU : 0 < U_max) (hLf : 0 ≤ L_f) (hd₀ : 0 < d₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin d)))
        (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (f : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ),
        IsPreconnected Ω →
        Ω.Nonempty →
        Bornology.IsBounded Ω →
        HasCkHolderBoundary 2 α r₀ M_bdry Ω →
        Metric.diam Ω ≤ D_max →
        (∀ x ∈ frontier Ω, HasOutwardUnitNormalAt Ω (ν x) x) →
        ContDiffOn ℝ 1 ν (frontier Ω) →
        LocallyLipschitz f →
        0 ≤ f 0 →
        LipschitzOnWith ⟨L_f, hLf⟩ f (Icc 0 U_max) →
        (∀ t ∈ Icc 0 U_max, |f t| ≤ L_f) →
        (∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x) →
        (∀ x ∈ Ω, -(Δ u x) = f (u x)) →
        (∀ x ∈ Ω, 0 < u x) →
        (∀ x ∈ Ω, u x ≤ U_max) →
        (∀ x ∈ frontier Ω, u x = 0) →
        (∀ x ∈ frontier Ω, d₀ ≤ |@inner ℝ _ _ (gradient u x) (ν x)|) →
        BddAbove (PaperLib.Metric.lipQuotientSetOn (frontier Ω)
          (fun x ↦ @inner ℝ _ _ (gradient u x) (ν x) - c)) →
        PaperLib.Metric.uniformNormOn (frontier Ω)
            (fun x ↦ @inner ℝ _ _ (gradient u x) (ν x) - c) +
          PaperLib.Metric.lipSeminormOn (frontier Ω)
            (fun x ↦ @inner ℝ _ _ (gradient u x) (ν x) - c) < ε →
        Metric.ballDefect Ω ≤ C *
          |Real.log (PaperLib.Metric.uniformNormOn (frontier Ω)
              (fun x ↦ @inner ℝ _ _ (gradient u x) (ν x) - c) +
            PaperLib.Metric.lipSeminormOn (frontier Ω)
              (fun x ↦ @inner ℝ _ _ (gradient u x) (ν x) - c))| ^ (-(1 : ℝ) / (d : ℝ)) :=
  aftalion_busca_reichel_serrin_stability_aux hd hα₀ hα₁ hr₀ hM_bdry hD hU hLf hd₀

/-- **Ciraolo–Magnanini–Sakaguchi Quantitative Stability for the Parallel-Surface Problem**
(Ciraolo, Magnanini, and Sakaguchi, *Journal d'Analyse Mathématique* **128** (2016), 337–353,
Theorem 1.1): for `d ≥ 2`, `α ∈ (0, 1)`, `R > 0`, and uniform bounds
`(r₀, M_bdry, D_max, U_max, M_c2, L_f, d₀)` with `R < (1 / 2) * d₀ * M_c2⁻¹`, there exist `ε > 0`
and `C > 0` such that for every connected nonempty bounded `C^{2,α}` domain `G ⊆ ℝᵈ`, parallel
domain `Ω = G + B_R(0)`, and positive solution `u` of `-Δ u = f(u)` in `Ω`, `u = 0` on `∂Ω`,
`-∂_ν u ≥ d₀` on `∂Ω` with `C²` norm on `closure Ω` bounded by `M_c2`, if
`lipSeminormOn (∂G) u < ε`, then `ballDefect Ω ≤ C * lipSeminormOn (∂G) u`. -/
theorem ciraolo_magnanini_sakaguchi_parallel_surface_stability {d : ℕ} (hd : 2 ≤ d)
    {α R r₀ M_bdry D_max U_max M_c2 L_f d₀ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hr₀ : 0 < r₀) (hM_bdry : 0 < M_bdry)
    (hD : 0 < D_max) (hU : 0 < U_max) (hMc2 : 0 < M_c2) (hLf : 0 ≤ L_f) (hd₀ : 0 < d₀)
    (hR_small : R < (1 / 2 : ℝ) * d₀ * M_c2⁻¹) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (G : Set (EuclideanSpace ℝ (Fin d)))
        (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (f : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsPreconnected G →
        G.Nonempty →
        Bornology.IsBounded G →
        HasCkHolderBoundary 2 α r₀ M_bdry G →
        Metric.diam G ≤ D_max →
        (∀ x ∈ frontier (G + ball 0 R), HasOutwardUnitNormalAt (G + ball 0 R) (ν x) x) →
        LocallyLipschitz f →
        LipschitzOnWith ⟨L_f, hLf⟩ f (Icc 0 U_max) →
        (∀ t ∈ Icc 0 U_max, |f t| ≤ L_f) →
        (∀ x ∈ closure (G + ball 0 R), ContDiffAt ℝ 2 u x) →
        (∀ x ∈ closure (G + ball 0 R),
          |u x| + ‖gradient u x‖ + ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M_c2) →
        (∀ x ∈ G + ball 0 R, -(Δ u x) = f (u x)) →
        (∀ x ∈ G + ball 0 R, 0 < u x) →
        (∀ x ∈ G + ball 0 R, u x ≤ U_max) →
        (∀ x ∈ frontier (G + ball 0 R), u x = 0) →
        (∀ x ∈ frontier (G + ball 0 R), d₀ ≤ -(@inner ℝ _ _ (gradient u x) (ν x))) →
        BddAbove (PaperLib.Metric.lipQuotientSetOn (frontier G) u) →
        PaperLib.Metric.lipSeminormOn (frontier G) u < ε →
        Metric.ballDefect (G + ball 0 R) ≤ C * PaperLib.Metric.lipSeminormOn (frontier G) u :=
  ciraolo_magnanini_sakaguchi_parallel_surface_stability_aux
    hd hα₀ hα₁ hR hr₀ hM_bdry hD hU hMc2 hLf hd₀ hR_small

end PublishedPillars

section BaseCasesAndSharpness

/-- In any real normed space `E` (in particular `ℝᵈ`), the Minkowski sum of an open ball
`ball x₀ r` (`0 < r`) and `ball 0 R` (`0 < R`) equals `ball x₀ (r + R)`. -/
theorem minkowskiSum_balls_eq_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ball x₀ r + ball (0 : E) R = ball x₀ (r + R) := by
  ext y
  simp only [Set.mem_add, mem_ball_iff_norm, sub_zero]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    calc ‖a + b - x₀‖ = ‖(a - x₀) + b‖ := by abel_nf
      _ ≤ ‖a - x₀‖ + ‖b‖ := norm_add_le _ _
      _ < r + R := add_lt_add ha hb
  · intro hy
    by_cases hyx : y = x₀
    · subst hyx
      exact ⟨y, by simp [hr], 0, by simp [hR], add_zero _⟩
    · have hnorm_pos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      have hrR_pos : 0 < r + R := add_pos hr hR
      let a : E := x₀ + (r / (r + R)) • (y - x₀)
      let b : E := (R / (r + R)) • (y - x₀)
      refine ⟨a, ?_, b, ?_, ?_⟩
      · have hda : a - x₀ = (r / (r + R)) • (y - x₀) := add_sub_cancel_left _ _
        rw [hda, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hrR_pos)]
        calc (r / (r + R)) * ‖y - x₀‖ < (r / (r + R)) * (r + R) :=
            mul_lt_mul_of_pos_left hy (div_pos hr hrR_pos)
          _ = r := div_mul_cancel₀ r hrR_pos.ne'
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hrR_pos)]
        calc (R / (r + R)) * ‖y - x₀‖ < (R / (r + R)) * (r + R) :=
            mul_lt_mul_of_pos_left hy (div_pos hR hrR_pos)
          _ = R := div_mul_cancel₀ R hrR_pos.ne'
      · dsimp [a, b]
        rw [add_assoc, ← add_smul, ← add_div, div_self hrR_pos.ne', one_smul, add_sub_cancel]

/-- Base case under standard Lean axioms: for `x₀ ∈ ℝᵈ`, `0 < r`, and `0 < R`, setting
`G = ball x₀ r` and `Ω = G + ball 0 R`, the classical torsion profile
`u = classicalBallTorsion x₀ (r + R)` is constant along `frontier G` (`lipSeminormOn (∂G) u = 0`)
and `ballDefect Ω = 0`. -/
theorem classicalBallTorsion_parallel_surface_zero_defect {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    PaperLib.Metric.lipSeminormOn (frontier (ball x₀ r)) (classicalBallTorsion x₀ (r + R)) = 0 ∧
      Metric.ballDefect (ball x₀ r + ball (0 : EuclideanSpace ℝ (Fin d)) R) = 0 := by
  have hsum : ball x₀ r + ball (0 : EuclideanSpace ℝ (Fin d)) R = ball x₀ (r + R) :=
    minkowskiSum_balls_eq_ball x₀ hr hR
  constructor
  · have hconst : ∀ x ∈ frontier (ball x₀ r),
        classicalBallTorsion x₀ (r + R) x = ((r + R) ^ 2 - r ^ 2) / (2 * (d : ℝ)) := by
      intro x hx
      rw [frontier_ball x₀ hr.ne', mem_sphere_iff_norm] at hx
      rw [classicalBallTorsion_def, hx]
    have hq_empty : PaperLib.Metric.lipQuotientSetOn (frontier (ball x₀ r))
        (classicalBallTorsion x₀ (r + R)) ⊆ {0} := by
      rw [PaperLib.Metric.lipQuotientSetOn_def]
      rintro q ⟨x, hx, y, hy, _, rfl⟩
      rw [mem_singleton_iff, hconst x hx, hconst y hy, sub_self, abs_zero, zero_div]
    apply le_antisymm _ (PaperLib.Metric.lipSeminormOn_nonneg _ _)
    rw [PaperLib.Metric.lipSeminormOn_def]
    have hsub : insert (0 : ℝ) (PaperLib.Metric.lipQuotientSetOn (frontier (ball x₀ r))
        (classicalBallTorsion x₀ (r + R))) = {0} := by
      ext z
      simp only [mem_insert_iff, mem_singleton_iff]
      exact ⟨fun hz ↦ hz.elim id (fun hm ↦ hq_empty hm), Or.inl⟩
    rw [hsub, csSup_singleton]
  · rw [hsum]
    exact Metric.ballDefect_ball_eq_zero x₀ (add_pos hr hR)

/-- Hypothesis-sharpness counterexample under standard Lean axioms (`IsPreconnected Ω` cannot be
dropped in the local Serrin overdetermined problem): for every `d ≥ 1`, there exist a nonempty
bounded smooth open set `Ω ⊆ ℝᵈ` (the union of two separated unit balls), an outward unit normal
field `ν`, and a `C^∞` function `u : ℝᵈ → ℝ` solving `-(Δ u) = 1` and `u > 0` in `Ω`, `u = 0` on
`∂Ω`, and `∂_ν u = -1 / d` (identically constant!) everywhere on `∂Ω`, while `6 ≤ ballDefect Ω`
(so `Ω` is not a ball). -/
theorem exists_disconnected_two_balls_constant_neumann (d : ℕ) [NeZero d] :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (u : EuclideanSpace ℝ (Fin d) → ℝ),
      IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
      ContDiff ℝ (⊤ : ℕ∞) u ∧
      (∀ x ∈ Ω, -(Δ u x) = 1 ∧ 0 < u x) ∧
      (∀ x ∈ frontier Ω, u x = 0 ∧ HasOutwardUnitNormalAt Ω (ν x) x ∧
        @inner ℝ _ _ (gradient u x) (ν x) = -1 / (d : ℝ)) ∧
      6 ≤ Metric.ballDefect Ω := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let c₁ : EuclideanSpace ℝ (Fin d) := (-3 : ℝ) • e₀
  let c₂ : EuclideanSpace ℝ (Fin d) := (3 : ℝ) • e₀
  have hc_dist : ‖c₁ - c₂‖ = 6 := by
    have hsub : c₁ - c₂ = (-6 : ℝ) • e₀ := by dsimp [c₁, c₂]; module
    rw [hsub, norm_smul, he₀, mul_one, Real.norm_eq_abs]
    norm_num
  let Ω : Set (EuclideanSpace ℝ (Fin d)) := ball c₁ 1 ∪ ball c₂ 1
  let B : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    B (x - c₁) * classicalBallTorsion c₁ 1 x + B (x - c₂) * classicalBallTorsion c₂ 1 x
  let ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
    if x 0 ≤ 0 then x - c₁ else x - c₂
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) u := by
    dsimp [u]
    exact ((B.contDiff.comp (contDiff_id.sub contDiff_const)).mul
        (contDiff_classicalBallTorsion c₁ 1)).add
      ((B.contDiff.comp (contDiff_id.sub contDiff_const)).mul
        (contDiff_classicalBallTorsion c₂ 1))
  -- On `ball c₁ (3 / 2)`, `u` coincides with `classicalBallTorsion c₁ 1`
  have hu_eq₁ : ∀ x ∈ ball c₁ (3 / 2), u x = classicalBallTorsion c₁ 1 x := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    have hb1 : B (x - c₁) = 1 :=
      B.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx.le)
    have hfar : 2 ≤ dist (x - c₂) 0 := by
      rw [dist_zero_right]
      have htri : ‖c₁ - c₂‖ ≤ ‖x - c₁‖ + ‖x - c₂‖ := by
        calc ‖c₁ - c₂‖ = ‖(x - c₂) - (x - c₁)‖ := by abel_nf
          _ ≤ ‖x - c₂‖ + ‖x - c₁‖ := norm_sub_le _ _
          _ = ‖x - c₁‖ + ‖x - c₂‖ := add_comm _ _
      linarith
    have hb2 : B (x - c₂) = 0 := B.zero_of_le_dist hfar
    simp [u, hb1, hb2]
  -- On `ball c₂ (3 / 2)`, `u` coincides with `classicalBallTorsion c₂ 1`
  have hu_eq₂ : ∀ x ∈ ball c₂ (3 / 2), u x = classicalBallTorsion c₂ 1 x := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    have hb2 : B (x - c₂) = 1 :=
      B.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx.le)
    have hfar : 2 ≤ dist (x - c₁) 0 := by
      rw [dist_zero_right]
      have htri : ‖c₁ - c₂‖ ≤ ‖x - c₁‖ + ‖x - c₂‖ := by
        calc ‖c₁ - c₂‖ = ‖(x - c₂) - (x - c₁)‖ := by abel_nf
          _ ≤ ‖x - c₂‖ + ‖x - c₁‖ := norm_sub_le _ _
          _ = ‖x - c₁‖ + ‖x - c₂‖ := add_comm _ _
      linarith
    have hb1 : B (x - c₁) = 0 := B.zero_of_le_dist hfar
    simp [u, hb1, hb2]
  have hcl_disj : Disjoint (closedBall c₁ 1) (closedBall c₂ 1) := by
    refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    rw [mem_closedBall_iff_norm] at hz1 hz2
    have htri : ‖c₁ - c₂‖ ≤ ‖z - c₁‖ + ‖z - c₂‖ := by
      calc ‖c₁ - c₂‖ = ‖(z - c₂) - (z - c₁)‖ := by abel_nf
        _ ≤ ‖z - c₂‖ + ‖z - c₁‖ := norm_sub_le _ _
        _ = ‖z - c₁‖ + ‖z - c₂‖ := add_comm _ _
    linarith
  have hfr_eq : frontier Ω = sphere c₁ 1 ∪ sphere c₂ 1 := by
    have hcl_Ω : closure Ω = closedBall c₁ 1 ∪ closedBall c₂ 1 := by
      dsimp [Ω]
      rw [closure_union, closure_ball c₁ one_ne_zero, closure_ball c₂ one_ne_zero]
    have hint_Ω : interior Ω = Ω := (isOpen_ball.union isOpen_ball).interior_eq
    change closure Ω \ interior Ω = sphere c₁ 1 ∪ sphere c₂ 1
    rw [hcl_Ω, hint_Ω]
    ext z
    simp only [Ω, Set.mem_sdiff, mem_union, mem_closedBall_iff_norm, mem_ball_iff_norm,
      mem_sphere_iff_norm]
    constructor
    · rintro ⟨hz_cl, hz_not⟩
      push Not at hz_not
      rcases hz_cl with h1 | h2
      · exact Or.inl (le_antisymm h1 hz_not.1)
      · exact Or.inr (le_antisymm h2 hz_not.2)
    · rintro (h1 | h2)
      · refine ⟨Or.inl h1.le, ?_⟩
        rintro (hb1 | hb2)
        · linarith
        · exact Set.disjoint_left.mp hcl_disj (mem_closedBall_iff_norm.mpr h1.le)
            (mem_closedBall_iff_norm.mpr hb2.le)
      · refine ⟨Or.inr h2.le, ?_⟩
        rintro (hb1 | hb2)
        · exact Set.disjoint_left.mp hcl_disj (mem_closedBall_iff_norm.mpr hb1.le)
            (mem_closedBall_iff_norm.mpr h2.le)
        · linarith
  refine ⟨Ω, ν, u, isOpen_ball.union isOpen_ball,
    Or.inl (mem_ball_self zero_lt_one) |> fun h ↦ ⟨c₁, h⟩,
    isBounded_ball.union isBounded_ball, hu_cd, ?_, ?_, ?_⟩
  · rintro x (hx1 | hx2)
    · have hnhds : u =ᶠ[𝓝 x] classicalBallTorsion c₁ 1 := by
        have hx32 : x ∈ ball c₁ (3 / 2) :=
          ball_subset_ball (by norm_num) hx1
        exact Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨ball c₁ (3 / 2), isOpen_ball.mem_nhds hx32, hu_eq₁⟩
      have hlap : Δ u x = Δ (classicalBallTorsion c₁ 1) x := by
        rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hnhds.fderiv.fderiv_eq]
      rw [hlap]
      exact ⟨neg_laplacian_classicalBallTorsion c₁ 1 x,
        by rw [hnhds.self_of_nhds]; exact classicalBallTorsion_pos c₁ zero_lt_one hx1⟩
    · have hnhds : u =ᶠ[𝓝 x] classicalBallTorsion c₂ 1 := by
        have hx32 : x ∈ ball c₂ (3 / 2) :=
          ball_subset_ball (by norm_num) hx2
        exact Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨ball c₂ (3 / 2), isOpen_ball.mem_nhds hx32, hu_eq₂⟩
      have hlap : Δ u x = Δ (classicalBallTorsion c₂ 1) x := by
        rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hnhds.fderiv.fderiv_eq]
      rw [hlap]
      exact ⟨neg_laplacian_classicalBallTorsion c₂ 1 x,
        by rw [hnhds.self_of_nhds]; exact classicalBallTorsion_pos c₂ zero_lt_one hx2⟩
  · intro x hx
    rw [hfr_eq] at hx
    rcases hx with hx1 | hx2
    · have hx0_le : x 0 ≤ 0 := by
        have h1 : |x 0 - c₁ 0| ≤ ‖x - c₁‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - c₁) 0
        rw [mem_sphere_iff_norm] at hx1
        have hc10 : c₁ 0 = -3 := by simp [c₁, e₀]
        have habs := (abs_le.mp (h1.trans_eq hx1)).2
        simp only [hc10] at habs
        linarith
      have hνx : ν x = x - c₁ := by simp [ν, hx0_le]
      have hx32 : x ∈ ball c₁ (3 / 2) := by
        rw [mem_ball_iff_norm]; rw [mem_sphere_iff_norm] at hx1; linarith
      have hnhds : u =ᶠ[𝓝 x] classicalBallTorsion c₁ 1 :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨ball c₁ (3 / 2), isOpen_ball.mem_nhds hx32, hu_eq₁⟩
      have hgrad_eq : gradient u x = gradient (classicalBallTorsion c₁ 1) x := by
        have hfd : fderiv ℝ u x = fderiv ℝ (classicalBallTorsion c₁ 1) x := hnhds.fderiv_eq
        simp only [gradient, hfd]
      have hout_ball : HasOutwardUnitNormalAt (ball c₁ 1) (x - c₁) x := by
        simpa using hasOutwardUnitNormalAt_ball c₁ zero_lt_one
          (by rwa [frontier_ball c₁ one_ne_zero])
      -- Lift `HasOutwardUnitNormalAt` from `ball c₁ 1` to `Ω` via neighborhood `ball c₁ 2`
      have hout_Ω : HasOutwardUnitNormalAt Ω (x - c₁) x := by
        obtain ⟨hin_b, ε_out, hε_out, hray_out⟩ := hasOutwardUnitNormalAt_iff.mp hout_ball
        obtain ⟨_, hnorm_ν, ⟨ε_in, hε_in, hray_in⟩, htan⟩ := hasInwardUnitNormalAt_iff.mp hin_b
        have hx_frΩ : x ∈ frontier Ω := by rw [hfr_eq]; exact Or.inl hx1
        refine hasOutwardUnitNormalAt_iff.mpr
          ⟨hasInwardUnitNormalAt_iff.mpr ⟨hx_frΩ, hnorm_ν,
            ⟨ε_in, hε_in, fun r hr ↦ Or.inl (hray_in r hr)⟩, fun τ hτ ↦ ?_⟩,
            min ε_out 1, lt_min hε_out zero_lt_one, fun r hr ↦ ?_⟩
        · obtain ⟨γ, hγ0, hγd, hγev⟩ := htan τ hτ
          refine ⟨γ, hγ0, hγd, hγev.mono fun r hγr ↦ ?_⟩
          rw [frontier_ball c₁ one_ne_zero] at hγr
          rw [hfr_eq]; exact Or.inl hγr
        · intro hmem_cl
          have hcl_Ω : closure Ω = closedBall c₁ 1 ∪ closedBall c₂ 1 := by
            dsimp [Ω]
            rw [closure_union, closure_ball c₁ one_ne_zero, closure_ball c₂ one_ne_zero]
          rw [hcl_Ω] at hmem_cl
          rcases hmem_cl with hcb1 | hcb2
          · exact hray_out r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
              (by rwa [closure_ball c₁ one_ne_zero])
          · rw [mem_closedBall_iff_norm] at hcb2
            rw [mem_sphere_iff_norm] at hx1
            have hr_lt1 : r < 1 := hr.2.trans_le (min_le_right _ _)
            have htri : ‖c₁ - c₂‖ ≤ ‖x - c₁‖ + ‖r • (x - c₁)‖ + ‖x + r • (x - c₁) - c₂‖ := by
              calc ‖c₁ - c₂‖ = ‖(x + r • (x - c₁) - c₂) - (x - c₁) - r • (x - c₁)‖ := by abel_nf
                _ ≤ ‖(x + r • (x - c₁) - c₂) - (x - c₁)‖ + ‖r • (x - c₁)‖ := norm_sub_le _ _
                _ ≤ ‖x + r • (x - c₁) - c₂‖ + ‖x - c₁‖ + ‖r • (x - c₁)‖ := by
                  linarith [norm_sub_le (x + r • (x - c₁) - c₂) (x - c₁)]
                _ = ‖x - c₁‖ + ‖r • (x - c₁)‖ + ‖x + r • (x - c₁) - c₂‖ := by ring
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hx1, mul_one] at htri
            linarith
      refine ⟨by rw [hnhds.self_of_nhds, classicalBallTorsion_eq_zero_of_mem_sphere c₁ hx1],
        hνx ▸ hout_Ω, ?_⟩
      rw [hgrad_eq, hνx]
      simpa using outwardNormalDeriv_classicalBallTorsion_sphere c₁ zero_lt_one hx1
    · have hx0_gt : ¬ x 0 ≤ 0 := by
        have h1 : |x 0 - c₂ 0| ≤ ‖x - c₂‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - c₂) 0
        rw [mem_sphere_iff_norm] at hx2
        have hc20 : c₂ 0 = 3 := by simp [c₂, e₀]
        have habs := (abs_le.mp (h1.trans_eq hx2)).1
        simp only [hc20] at habs
        linarith
      have hνx : ν x = x - c₂ := by simp [ν, hx0_gt]
      have hx32 : x ∈ ball c₂ (3 / 2) := by
        rw [mem_ball_iff_norm]; rw [mem_sphere_iff_norm] at hx2; linarith
      have hnhds : u =ᶠ[𝓝 x] classicalBallTorsion c₂ 1 :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨ball c₂ (3 / 2), isOpen_ball.mem_nhds hx32, hu_eq₂⟩
      have hgrad_eq : gradient u x = gradient (classicalBallTorsion c₂ 1) x := by
        have hfd : fderiv ℝ u x = fderiv ℝ (classicalBallTorsion c₂ 1) x := hnhds.fderiv_eq
        simp only [gradient, hfd]
      have hout_ball : HasOutwardUnitNormalAt (ball c₂ 1) (x - c₂) x := by
        simpa using hasOutwardUnitNormalAt_ball c₂ zero_lt_one
          (by rwa [frontier_ball c₂ one_ne_zero])
      have hout_Ω : HasOutwardUnitNormalAt Ω (x - c₂) x := by
        obtain ⟨hin_b, ε_out, hε_out, hray_out⟩ := hasOutwardUnitNormalAt_iff.mp hout_ball
        obtain ⟨_, hnorm_ν, ⟨ε_in, hε_in, hray_in⟩, htan⟩ := hasInwardUnitNormalAt_iff.mp hin_b
        have hx_frΩ : x ∈ frontier Ω := by rw [hfr_eq]; exact Or.inr hx2
        refine hasOutwardUnitNormalAt_iff.mpr
          ⟨hasInwardUnitNormalAt_iff.mpr ⟨hx_frΩ, hnorm_ν,
            ⟨ε_in, hε_in, fun r hr ↦ Or.inr (hray_in r hr)⟩, fun τ hτ ↦ ?_⟩,
            min ε_out 1, lt_min hε_out zero_lt_one, fun r hr ↦ ?_⟩
        · obtain ⟨γ, hγ0, hγd, hγev⟩ := htan τ hτ
          refine ⟨γ, hγ0, hγd, hγev.mono fun r hγr ↦ ?_⟩
          rw [frontier_ball c₂ one_ne_zero] at hγr
          rw [hfr_eq]; exact Or.inr hγr
        · intro hmem_cl
          have hcl_Ω : closure Ω = closedBall c₁ 1 ∪ closedBall c₂ 1 := by
            dsimp [Ω]
            rw [closure_union, closure_ball c₁ one_ne_zero, closure_ball c₂ one_ne_zero]
          rw [hcl_Ω] at hmem_cl
          rcases hmem_cl with hcb1 | hcb2
          · rw [mem_closedBall_iff_norm] at hcb1
            rw [mem_sphere_iff_norm] at hx2
            have hr_lt1 : r < 1 := hr.2.trans_le (min_le_right _ _)
            have htri : ‖c₁ - c₂‖ ≤ ‖x - c₂‖ + ‖r • (x - c₂)‖ + ‖x + r • (x - c₂) - c₁‖ := by
              calc ‖c₁ - c₂‖ = ‖(x - c₂) + r • (x - c₂) - (x + r • (x - c₂) - c₁)‖ := by abel_nf
                _ ≤ ‖(x - c₂) + r • (x - c₂)‖ + ‖x + r • (x - c₂) - c₁‖ := norm_sub_le _ _
                _ ≤ ‖x - c₂‖ + ‖r • (x - c₂)‖ + ‖x + r • (x - c₂) - c₁‖ := by
                  linarith [norm_add_le (x - c₂) (r • (x - c₂))]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hx2, mul_one] at htri
            linarith
          · exact hray_out r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
              (by rwa [closure_ball c₂ one_ne_zero])
      refine ⟨by rw [hnhds.self_of_nhds, classicalBallTorsion_eq_zero_of_mem_sphere c₂ hx2],
        hνx ▸ hout_Ω, ?_⟩
      rw [hgrad_eq, hνx]
      simpa using outwardNormalDeriv_classicalBallTorsion_sphere c₂ zero_lt_one hx2
  · have hbound := Metric.norm_sub_le_ballDefect_union_balls (c₁ := c₁) (c₂ := c₂) zero_lt_one
      (by linarith)
    linarith

end BaseCasesAndSharpness

end TauCeti.PDE
