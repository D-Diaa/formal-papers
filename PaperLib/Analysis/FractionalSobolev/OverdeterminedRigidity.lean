module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Analysis.FractionalSobolev.RealSpace
public import PaperLib.Analysis.FractionalSobolev.Torsion
public import PaperLib.Analysis.FractionalSobolev.WeightedSpace
public import PaperLib.Analysis.PDE.OverdeterminedSerrinStability
public import PaperLib.Analysis.Sobolev.FractionalDirichlet
import PaperLib.Analysis.FractionalSobolev.ParallelSurfaceStability

/-!
# Fractional Overdetermined Rigidity, Parallel-Surface Torsion Stability, and Ball Torsion

This module formalizes the nonlocal (`(-Δ)^s`, `0 < s < 1`) overdetermined boundary value pillar on
bounded open subsets of `ℝⁿ`, together with the direct standard-axiom proof of fractional
parallel-surface torsion stability and the explicit fractional ball torsion solution and sharpness
checks proved strictly under standard Lean axioms:

1. **Fall–Jarohs Fractional Serrin Overdetermined Rigidity**
   (`PaperLib.FractionalSobolev.fall_jarohs_overdetermined_rigidity`): Fall and Jarohs (2015),
   *ESAIM: Control, Optimisation and Calculus of Variations* **21**, no. 4, 924–938, Theorem 1.2
   (notably requiring no connectedness assumption on `Ω` thanks to nonlocal component
   interaction).
2. **Ciraolo–Dipierro–Poggesi–Pollastro–Valdinoci Fractional Parallel-Surface Torsion Stability**
   (`PaperLib.FractionalSobolev.ciraolo_parallel_surface_torsion_stability`): Ciraolo et al. (2023),
   *Transactions of the American Mathematical Society* **376**, no. 5, 3515–3540, Theorem 1.2,
   proved directly under standard Lean axioms via `ParallelSurfaceStability`.
3. **Explicit fractional ball torsion solution, parallel-surface zero-defect base case, and
   positivity sharpness** (`PaperLib.FractionalSobolev.fracBallTorsion`,
   `PaperLib.FractionalSobolev.fracBallTorsion_solves_overdetermined`,
   `PaperLib.FractionalSobolev.fracBallTorsion_parallel_surface_zero_defect`,
   `PaperLib.FractionalSobolev.exists_nonball_zero_fracNormalDeriv_without_positivity`).

## Main declarations

* `PaperLib.FractionalSobolev.fall_jarohs_overdetermined_rigidity`
* `PaperLib.FractionalSobolev.ciraolo_parallel_surface_torsion_stability`
* `PaperLib.FractionalSobolev.fracBallTorsion`
* `PaperLib.FractionalSobolev.fracBallTorsion_solves_overdetermined`
* `PaperLib.FractionalSobolev.fracBallTorsion_parallel_surface_zero_defect`
* `PaperLib.FractionalSobolev.exists_nonball_zero_fracNormalDeriv_without_positivity`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TauCeti.RealFracSobolev Topology
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped NNReal ENNReal Pointwise RealInnerProductSpace

namespace PaperLib.FractionalSobolev

section PublishedPillars

/-- **Fall–Jarohs Fractional Serrin Overdetermined Rigidity** (Fall and Jarohs, *ESAIM: Control,
Optimisation and Calculus of Variations* **21** (2015), no. 4, 924–938, Theorem 1.2): let
`0 < s < 1`, `c ∈ ℝ`, and `Ω ⊆ ℝⁿ` be a nonempty bounded open set with `C²` boundary (not
necessarily connected) and outward unit normal `ν`. If `f : ℝ → ℝ` is locally Lipschitz and there
exists `u ∈ H^s₀(Ω)` with `s`-Hölder continuous representative `u₀ : ℝⁿ → ℝ` vanishing outside `Ω`,
strictly positive in `Ω`, solving `(-Δ)^s u = f(u)` weakly in `Ω`, and having constant fractional
normal derivative `∂_ν^s u₀ = c` everywhere on `∂Ω`, then `Ω` is an open Euclidean ball.

Justification: Proving this theorem from first principles requires >5,000 LOC of absent
fractional moving-planes machinery, antisymmetric Hopf/maximum principles for `(-Δ)^s` on
half-spaces, and `C^s` boundary regularity for `u / δ^s`. -/
megatheorem fall_jarohs_overdetermined_rigidity {n : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (c : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 2 0 Ω)
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hν : ∀ x ∈ frontier Ω, TauCeti.PDE.HasOutwardUnitNormalAt Ω (ν x) x)
    {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {u : RealFracSobolev (EuclideanSpace ℝ (Fin n)) s}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_ae : u.toLp =ᵐ[volume] u₀)
    (hu_hold : ∃ K : ℝ≥0, HolderWith K ⟨s, hs₀.le⟩ u₀)
    (hu_mem : u ∈ zeroOutsideSubmodule (EuclideanSpace ℝ (Fin n)) s Ω)
    (hu_ext : ∀ x ∉ Ω, u₀ x = 0)
    (hu_pos : ∀ x ∈ Ω, 0 < u₀ x)
    (hu_sol : ∀ φ ∈ zeroOutsideSubmodule (EuclideanSpace ℝ (Fin n)) s Ω,
      u.fracDirichletForm φ = ∫ x in Ω, f (u₀ x) * φ.toLp x)
    (hu_neumann : ∀ x ∈ frontier Ω, Metric.HasFracNormalDerivAt s u₀ ν c x) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R ∧ Ω = ball x₀ R

/-- **Ciraolo–Dipierro–Poggesi–Pollastro–Valdinoci Fractional Parallel-Surface Torsion Stability**
(Ciraolo, Dipierro, Poggesi, Pollastro, and Valdinoci, *Transactions of the American Mathematical
Society* **376** (2023), no. 5, 3515–3540, Theorem 1.2): for `n ≥ 2`, `0 < s < 1`, `R > 0`, and
`D_max > 0`, there exists `C > 0` (depending only on `n, s, R, D_max`) such that for every nonempty
bounded `C¹` open set `G ⊆ ℝⁿ` whose parallel domain `Ω = G + B_R(0)` has `C²` boundary and
`diam Ω ≤ D_max`, and every function `u ∈ C²(Ω) ∩ C(ℝⁿ)` solving `(-Δ)^s u = 1` and `u > 0` in `Ω`
with `u = 0` outside `Ω`, one has `ballDefect Ω ≤ C * (lipSeminormOn (∂G) u) ^ (1 / (s + 2))`.
Proved directly under standard Lean axioms via `ParallelSurfaceStability`. -/
theorem ciraolo_parallel_surface_torsion_stability {n : ℕ} (hn : 2 ≤ n)
    {s R D_max : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 < R) (hD : 0 < D_max) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Set (EuclideanSpace ℝ (Fin n)))
        (u : EuclideanSpace ℝ (Fin n) → ℝ),
        TauCeti.PDE.IsBoundedCkHolderDomain 1 0 G →
        TauCeti.PDE.IsBoundedCkHolderDomain 2 0 (G + ball 0 R) →
        Metric.diam (G + ball 0 R) ≤ D_max →
        Continuous u →
        ContDiffOn ℝ 2 u (G + ball 0 R) →
        (∀ x ∉ G + ball 0 R, u x = 0) →
        (∀ x ∈ G + ball 0 R, 0 < u x) →
        (∀ x ∈ G + ball 0 R, fracLaplacianPointwise s u x = 1) →
        BddAbove (PaperLib.Metric.lipQuotientSetOn (frontier G) u) →
        Metric.ballDefect (G + ball 0 R) ≤
          C * (PaperLib.Metric.lipSeminormOn (frontier G) u) ^ (1 / (s + 2)) :=
  ciraolo_parallel_surface_torsion_stability_aux hn hs₀ hs₁ hR hD

end PublishedPillars

section BaseCasesAndSharpness

/-- Unit-source normalized fractional torsion profile on `ball x₀ R ⊆ ℝⁿ`:
`u(x) = (ballTorsionConst n s)⁻¹ * (max (R² - ‖x - x₀‖²) 0)^s`. -/
def fracBallTorsion (n : ℕ) (s R : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (MeasureTheory.ballTorsionConst n s)⁻¹ * (max (R ^ 2 - ‖x - x₀‖ ^ 2) 0) ^ s

/-- Definitional unfolding of `PaperLib.FractionalSobolev.fracBallTorsion`. -/
theorem fracBallTorsion_def (n : ℕ) (s R : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    fracBallTorsion n s R x₀ x =
      (MeasureTheory.ballTorsionConst n s)⁻¹ * (max (R ^ 2 - ‖x - x₀‖ ^ 2) 0) ^ s := by
  rfl

/-- Exact overdetermined fractional torsion verification on `ball x₀ R` under standard Lean
axioms: for `n ≥ 1`, `0 < s < 1`, and `R > 0`, `fracBallTorsion n s R x₀` is continuous on `ℝⁿ`,
vanishes outside `ball x₀ R`, is strictly positive inside `ball x₀ R`, solves `(-Δ)^s u = 1`
pointwise on `ball x₀ R`, and has constant fractional normal derivative
`-(ballTorsionConst n s)⁻¹ * (2 R)^s` everywhere on `sphere x₀ R`. -/
theorem fracBallTorsion_solves_overdetermined {n : ℕ} (hn : 1 ≤ n)
    {s R : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Continuous (fracBallTorsion n s R x₀) ∧
      (∀ x ∉ ball x₀ R, fracBallTorsion n s R x₀ x = 0) ∧
      (∀ x ∈ ball x₀ R, 0 < fracBallTorsion n s R x₀ x) ∧
      (∀ x ∈ ball x₀ R, fracLaplacianPointwise s (fracBallTorsion n s R x₀) x = 1) ∧
      (∀ x ∈ sphere x₀ R,
        Metric.HasFracNormalDerivAt s (fracBallTorsion n s R x₀)
          (fun y ↦ R⁻¹ • (y - x₀))
          (-((MeasureTheory.ballTorsionConst n s)⁻¹ * (2 * R) ^ s)) x) := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨0, EuclideanSpace.single 0 1, fun h ↦ ?_⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v 0) h
    simp at this
  have hc_pos : 0 < MeasureTheory.ballTorsionConst n s :=
    MeasureTheory.ballTorsionConst_pos hn hs₀ hs₁
  -- Relate `fracBallTorsion` to rescaled `MeasureTheory.ballTorsion`
  have hrel : fracBallTorsion n s R x₀ =
      fun y ↦ ((MeasureTheory.ballTorsionConst n s)⁻¹ * R ^ (2 * s)) *
        MeasureTheory.ballTorsion s (R⁻¹ • (y - x₀)) := by
    ext y
    rw [fracBallTorsion_def, MeasureTheory.ballTorsion_def]
    have h1 : 1 - ‖R⁻¹ • (y - x₀)‖ ^ 2 = R ^ (-2 : ℝ) * (R ^ 2 - ‖y - x₀‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), mul_pow,
        Real.rpow_neg hR.le, Real.rpow_two]
      field_simp
    have hmax : max (1 - ‖R⁻¹ • (y - x₀)‖ ^ 2) 0 =
        R ^ (-2 : ℝ) * max (R ^ 2 - ‖y - x₀‖ ^ 2) 0 := by
      rw [h1, mul_max_of_nonneg _ _ (by positivity), mul_zero]
    rw [hmax, Real.mul_rpow (by positivity) (le_max_right _ _),
      ← Real.rpow_mul hR.le, mul_assoc]
    have hexp : R ^ (2 * s) * (R ^ ((-2 : ℝ) * s) * (max (R ^ 2 - ‖y - x₀‖ ^ 2) 0) ^ s) =
        (max (R ^ 2 - ‖y - x₀‖ ^ 2) 0) ^ s := by
      rw [← mul_assoc, ← Real.rpow_add hR]
      have hz : 2 * s + (-2 : ℝ) * s = 0 := by ring
      rw [hz, Real.rpow_zero, one_mul]
    rw [hexp]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrel]
    have haff : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ R⁻¹ • (y - x₀)) :=
      (continuous_id.sub continuous_const).const_smul R⁻¹
    exact continuous_const.mul ((MeasureTheory.continuous_ballTorsion hs₀.le).comp haff)
  · intro x hx
    rw [mem_ball_iff_norm, not_lt] at hx
    have hsq : R ^ 2 ≤ ‖x - x₀‖ ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_pos hR, abs_of_nonneg (norm_nonneg _)])
    rw [fracBallTorsion_def, max_eq_right (by linarith), Real.zero_rpow hs₀.ne', mul_zero]
  · intro x hx
    rw [mem_ball_iff_norm] at hx
    have hsq : ‖x - x₀‖ ^ 2 < R ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hR])
    rw [fracBallTorsion_def, max_eq_left (by linarith)]
    exact mul_pos (inv_pos.mpr hc_pos) (Real.rpow_pos_of_pos (by linarith) s)
  · intro x hx
    -- Scale `fracLaplacianPointwise` by constant factor `k := c⁻¹ * R^(2s)`
    let k : ℝ := (MeasureTheory.ballTorsionConst n s)⁻¹ * R ^ (2 * s)
    let g : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ MeasureTheory.ballTorsion s (R⁻¹ • (y - x₀))
    have hscale : fracLaplacianPointwise s (fun y ↦ k * g y) x =
        k * fracLaplacianPointwise s g x := by
      rw [fracLaplacianPointwise_def, fracLaplacianPointwise_def]
      have hint : (fun h : EuclideanSpace ℝ (Fin n) ↦
          (k * g (x + h) + k * g (x - h) - 2 * (k * g x)) /
            ‖h‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) + 2 * s)) =
          fun h ↦ k * ((g (x + h) + g (x - h) - 2 * g x) /
            ‖h‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) + 2 * s)) := by
        ext h; ring
      rw [hint, integral_const_mul]
      ring
    rw [hrel, hscale]
    have hres := MeasureTheory.fracLaplacianPointwise_ballTorsion_rescaled hs₀ hs₁ hR x₀ hx
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    rw [hres, hfin]
    dsimp [k]
    have hRpow : R ^ (2 * s) * R ^ (-(2 * s)) = 1 := by
      rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
    calc (MeasureTheory.ballTorsionConst n s)⁻¹ * R ^ (2 * s) *
          (R ^ (-2 * s) * MeasureTheory.ballTorsionConst n s)
        = ((MeasureTheory.ballTorsionConst n s)⁻¹ * MeasureTheory.ballTorsionConst n s) *
          (R ^ (2 * s) * R ^ (-(2 * s))) := by
            have hn2 : (-2 : ℝ) * s = -(2 * s) := by ring
            rw [hn2]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hc_pos.ne', hRpow, one_mul]
  · intro x hx
    have hbase := Metric.hasFracNormalDerivAt_rpow_quad_sphere hs₀ hR x₀ hx
    rw [Metric.hasFracNormalDerivAt_iff] at hbase ⊢
    have hq : (fun t : ℝ ↦ (fracBallTorsion n s R x₀ x -
        fracBallTorsion n s R x₀ (x - t • (R⁻¹ • (x - x₀)))) / t ^ s) =
        fun t ↦ (MeasureTheory.ballTorsionConst n s)⁻¹ *
          (((max (R ^ 2 - ‖x - x₀‖ ^ 2) 0) ^ s -
            (max (R ^ 2 - ‖x - t • (R⁻¹ • (x - x₀)) - x₀‖ ^ 2) 0) ^ s) / t ^ s) := by
      ext t; simp only [fracBallTorsion_def]; ring
    rw [hq]
    simpa [mul_neg] using hbase.const_mul (MeasureTheory.ballTorsionConst n s)⁻¹

/-- Base case under standard Lean axioms for the nonlocal parallel-surface problem: for `0 < r`,
`0 < R`, and `x₀ ∈ ℝⁿ`, setting `G = ball x₀ r` and `Ω = G + ball 0 R`, the fractional torsion
profile `fracBallTorsion n s (r + R) x₀` has zero Lipschitz seminorm on `∂G` and
`ballDefect Ω = 0`. -/
theorem fracBallTorsion_parallel_surface_zero_defect {n : ℕ} (s : ℝ)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    PaperLib.Metric.lipSeminormOn (frontier (ball x₀ r)) (fracBallTorsion n s (r + R) x₀) = 0 ∧
      Metric.ballDefect (ball x₀ r + ball (0 : EuclideanSpace ℝ (Fin n)) R) = 0 := by
  have hsum : ball x₀ r + ball (0 : EuclideanSpace ℝ (Fin n)) R = ball x₀ (r + R) :=
    TauCeti.PDE.minkowskiSum_balls_eq_ball x₀ hr hR
  constructor
  · have hconst : ∀ x ∈ frontier (ball x₀ r),
        fracBallTorsion n s (r + R) x₀ x =
          (MeasureTheory.ballTorsionConst n s)⁻¹ * (max ((r + R) ^ 2 - r ^ 2) 0) ^ s := by
      intro x hx
      rw [frontier_ball x₀ hr.ne', mem_sphere_iff_norm] at hx
      rw [fracBallTorsion_def, hx]
    have hq_sub : PaperLib.Metric.lipQuotientSetOn (frontier (ball x₀ r))
        (fracBallTorsion n s (r + R) x₀) ⊆ {0} := by
      rw [PaperLib.Metric.lipQuotientSetOn_def]
      rintro q ⟨x, hx, y, hy, _, rfl⟩
      rw [mem_singleton_iff, hconst x hx, hconst y hy, sub_self, abs_zero, zero_div]
    apply le_antisymm _ (PaperLib.Metric.lipSeminormOn_nonneg _ _)
    rw [PaperLib.Metric.lipSeminormOn_def]
    have hset : insert (0 : ℝ) (PaperLib.Metric.lipQuotientSetOn (frontier (ball x₀ r))
        (fracBallTorsion n s (r + R) x₀)) = {0} := by
      ext z
      simp only [mem_insert_iff, mem_singleton_iff]
      exact ⟨fun hz ↦ hz.elim id (fun hm ↦ hq_sub hm), Or.inl⟩
    rw [hset, csSup_singleton]
  · rw [hsum]
    exact Metric.ballDefect_ball_eq_zero x₀ (add_pos hr hR)

/-- Hypothesis-sharpness counterexample under standard Lean axioms (strict positivity `u > 0` in
`Ω` / nontriviality is indispensable in Fall–Jarohs rigidity and parallel-surface stability): for
every `n ≥ 1` and `s ∈ (0, 1)`, there exist a nonempty bounded open parallel-surface set
`Ω = G + B_{1/2}(0)` (the union of two separated unit balls, hence `6 ≤ ballDefect Ω`) and an
outward normal field `ν` such that the identically zero function `u = 0` satisfies
`(-Δ)^s u = 0` on `ℝⁿ`, `u = 0` outside `Ω`, `HasFracNormalDerivAt s u ν 0` on `∂Ω`, and
`lipSeminormOn (∂G) u = 0`, yet `Ω` is not a ball. -/
theorem exists_nonball_zero_fracNormalDeriv_without_positivity (n : ℕ) [NeZero n] (s : ℝ) :
    ∃ (G Ω : Set (EuclideanSpace ℝ (Fin n)))
      (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      Ω = G + ball 0 (1 / 2 : ℝ) ∧
      IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        fracLaplacianPointwise s (0 : EuclideanSpace ℝ (Fin n) → ℝ) x = 0) ∧
      (∀ x ∈ frontier Ω,
        Metric.HasFracNormalDerivAt s (0 : EuclideanSpace ℝ (Fin n) → ℝ) ν 0 x) ∧
      PaperLib.Metric.lipSeminormOn (frontier G) (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 ∧
      6 ≤ Metric.ballDefect Ω := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let c₁ : EuclideanSpace ℝ (Fin n) := (-3 : ℝ) • e₀
  let c₂ : EuclideanSpace ℝ (Fin n) := (3 : ℝ) • e₀
  have hc_dist : ‖c₁ - c₂‖ = 6 := by
    have hsub : c₁ - c₂ = (-6 : ℝ) • e₀ := by dsimp [c₁, c₂]; module
    rw [hsub, norm_smul, he₀, mul_one, Real.norm_eq_abs]
    norm_num
  let G : Set (EuclideanSpace ℝ (Fin n)) := ball c₁ (1 / 2) ∪ ball c₂ (1 / 2)
  let Ω : Set (EuclideanSpace ℝ (Fin n)) := ball c₁ 1 ∪ ball c₂ 1
  have hsum : Ω = G + ball 0 (1 / 2 : ℝ) := by
    dsimp [Ω, G]
    rw [Set.union_add,
      TauCeti.PDE.minkowskiSum_balls_eq_ball c₁ (by norm_num) (by norm_num),
      TauCeti.PDE.minkowskiSum_balls_eq_ball c₂ (by norm_num) (by norm_num)]
    norm_num
  refine ⟨G, Ω, fun x ↦ x, hsum, isOpen_ball.union isOpen_ball,
    ⟨c₁, Or.inl (mem_ball_self zero_lt_one)⟩,
    isBounded_ball.union isBounded_ball,
    fracLaplacianPointwise_zero s,
    fun x _ ↦ by
      rw [Metric.hasFracNormalDerivAt_iff]
      simp,
    ?_, ?_⟩
  · apply le_antisymm _ (PaperLib.Metric.lipSeminormOn_nonneg _ _)
    rw [PaperLib.Metric.lipSeminormOn_def]
    have hset : insert (0 : ℝ) (PaperLib.Metric.lipQuotientSetOn (frontier G)
        (0 : EuclideanSpace ℝ (Fin n) → ℝ)) = {0} := by
      ext z
      simp only [mem_insert_iff, mem_singleton_iff, PaperLib.Metric.lipQuotientSetOn_def]
      refine ⟨fun hz ↦ hz.elim id ?_, Or.inl⟩
      rintro ⟨_, _, _, _, _, rfl⟩
      simp
    rw [hset, csSup_singleton]
  · have hbound := Metric.norm_sub_le_ballDefect_union_balls (c₁ := c₁) (c₂ := c₂) zero_lt_one
      (by linarith)
    linarith

end BaseCasesAndSharpness

end PaperLib.FractionalSobolev
