module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.FractionalSobolev.Torsion
public import PaperLib.Analysis.Holder.LipschitzEnvelope.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Convex.Topology

/-!
# Ball Defect Functional, Fractional Normal Derivatives, and Classical Ball Torsion

This module develops shared geometric and analytic carriers for local and nonlocal Serrin-type
overdetermined boundary value problems:

1. **Concentric ball-annulus defect (`Metric.ballDefect`)**: measures how close a subset `Ω ⊆ E` is
   to a metric ball via `ρ(Ω) = inf {R - r | 0 ≤ r ≤ R, ∃ x ∈ Ω, ball x r ⊆ Ω ⊆ ball x R}`, proving
   nonnegativity, vanishing on nonempty open balls, the diameter upper bound `ρ(Ω) ≤ diam Ω`, the
   rigidity equivalence `ρ(Ω) = 0 ↔ ∃ x₀ R, 0 < R ∧ Ω = ball x₀ R` for nonempty bounded open sets
   in nontrivial proper normed spaces, and the exact lower bound `‖c₁ - c₂‖ ≤ ρ(B_r(c₁) ∪ B_r(c₂))`
   on separated two-ball unions.
2. **Fractional normal derivative (`Metric.fracNormalDeriv`, `Metric.HasFracNormalDerivAt`)**:
   formalizes the boundary limit `∂_ν^s u(x) = lim_{t → 0⁺} (u(x) - u(x - t ν(x))) / t^s` alongside
   its convergence predicate and evaluates it explicitly on the unit-normalized ball torsion profile
   `(max (R² - ‖x - x₀‖²) 0)^s` along `sphere x₀ R`.
3. **Outward unit normals & classical ball torsion (`TauCeti.PDE.HasOutwardUnitNormalAt`,
   `TauCeti.PDE.classicalBallTorsion`)**: pairs `HasInwardUnitNormalAt Ω (-ν) x` with exterior ray
   separation, verifies round-ball outward normals, and proves that
   `u(x) = (R² - ‖x - x₀‖²) / (2 n)` solves `-Δ u = 1` in `B_R(x₀)`, `u = 0` on `∂B_R(x₀)`, `u > 0`
   in `B_R(x₀)`, and `-∂_ν u = R / n` on `∂B_R(x₀)`.

## Main declarations

* `Metric.ballDefect`
* `Metric.ballDefect_nonneg`
* `Metric.ballDefect_ball_eq_zero`
* `Metric.ballDefect_le_diam`
* `Metric.ballDefect_eq_zero_iff_exists_ball`
* `Metric.norm_sub_le_ballDefect_union_balls`
* `Metric.fracNormalDeriv`
* `Metric.HasFracNormalDerivAt`
* `Metric.hasFracNormalDerivAt_rpow_quad_sphere`
* `TauCeti.PDE.HasOutwardUnitNormalAt`
* `TauCeti.PDE.hasOutwardUnitNormalAt_ball`
* `TauCeti.PDE.classicalBallTorsion`
* `TauCeti.PDE.neg_laplacian_classicalBallTorsion`
* `TauCeti.PDE.outwardNormalDeriv_classicalBallTorsion_sphere`
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace Metric

section PseudoMetric

variable {E : Type*} [PseudoMetricSpace E]

/-- Concentric ball-annulus shape defect
`ρ(Ω) = inf {R - r | ∃ x ∈ Ω, 0 ≤ r ≤ R, ball x r ⊆ Ω ∧ Ω ⊆ ball x R}` measuring how close `Ω` is
to a metric ball in the uniform Hausdorff/annular sense. -/
def ballDefect (Ω : Set E) : ℝ :=
  sInf {d : ℝ | ∃ (x : E) (r R : ℝ),
    x ∈ Ω ∧ 0 ≤ r ∧ r ≤ R ∧ ball x r ⊆ Ω ∧ Ω ⊆ ball x R ∧ d = R - r}

/-- Definitional unfolding of `Metric.ballDefect`. -/
theorem ballDefect_def (Ω : Set E) :
    ballDefect Ω =
      sInf {d : ℝ | ∃ (x : E) (r R : ℝ),
        x ∈ Ω ∧ 0 ≤ r ∧ r ≤ R ∧ ball x r ⊆ Ω ∧ Ω ⊆ ball x R ∧ d = R - r} := by
  rfl

private theorem bddBelow_ballDefectSet (Ω : Set E) :
    BddBelow {d : ℝ | ∃ (x : E) (r R : ℝ),
      x ∈ Ω ∧ 0 ≤ r ∧ r ≤ R ∧ ball x r ⊆ Ω ∧ Ω ⊆ ball x R ∧ d = R - r} := by
  refine ⟨0, ?_⟩
  rintro d ⟨_, _, _, _, _, hrR, _, _, rfl⟩
  linarith

/-- The concentric ball defect `ballDefect Ω` is always nonnegative. -/
theorem ballDefect_nonneg (Ω : Set E) : 0 ≤ ballDefect Ω := by
  rw [ballDefect_def]
  apply Real.sInf_nonneg
  rintro d ⟨_, _, _, _, _, hrR, _, _, rfl⟩
  linarith

/-- Any concentric ball sandwich `ball x r ⊆ Ω ⊆ ball x R` centered at `x ∈ Ω` with `0 ≤ r ≤ R`
bounds `ballDefect Ω` above by `R - r`. -/
theorem ballDefect_le_of_concentric_balls {Ω : Set E} {x : E} {r R : ℝ}
    (hx : x ∈ Ω) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hsub : ball x r ⊆ Ω) (hsup : Ω ⊆ ball x R) :
    ballDefect Ω ≤ R - r := by
  rw [ballDefect_def]
  exact csInf_le (bddBelow_ballDefectSet Ω) ⟨x, r, R, hx, hr, hrR, hsub, hsup, rfl⟩

/-- Every open metric ball of positive radius has zero ball defect. -/
theorem ballDefect_ball_eq_zero (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ballDefect (ball x₀ r) = 0 := by
  apply le_antisymm ?_ (ballDefect_nonneg (ball x₀ r))
  have h := ballDefect_le_of_concentric_balls (Ω := ball x₀ r)
    (mem_ball_self hr) hr.le le_rfl Subset.rfl Subset.rfl
  simpa using h

/-- For any nonempty bounded set `Ω`, `ballDefect Ω ≤ diam Ω`. -/
theorem ballDefect_le_diam {Ω : Set E} (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) :
    ballDefect Ω ≤ diam Ω := by
  obtain ⟨x, hx⟩ := hne
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hsub : ball x 0 ⊆ Ω := by simp
  have hsup : Ω ⊆ ball x (diam Ω + ε / 2) := by
    intro y hy
    rw [mem_ball]
    exact lt_of_le_of_lt (dist_le_diam_of_mem hbdd hy hx) (by linarith)
  have hle := ballDefect_le_of_concentric_balls hx le_rfl
    (by linarith [diam_nonneg (s := Ω)]) hsub hsup
  linarith

end PseudoMetric

section NormedRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rigidity characterization of `ballDefect`: in a nontrivial proper real normed space, a nonempty
bounded open set `Ω` has `ballDefect Ω = 0` if and only if `Ω` is an open ball of positive
radius. -/
theorem ballDefect_eq_zero_iff_exists_ball [ProperSpace E] [Nontrivial E] {Ω : Set E}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) :
    ballDefect Ω = 0 ↔ ∃ (x₀ : E) (R : ℝ), 0 < R ∧ Ω = ball x₀ R := by
  constructor
  · intro hzero
    have hset_ne : {d : ℝ | ∃ (x : E) (r R : ℝ),
        x ∈ Ω ∧ 0 ≤ r ∧ r ≤ R ∧ ball x r ⊆ Ω ∧ Ω ⊆ ball x R ∧ d = R - r}.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      refine ⟨diam Ω + 1, x, 0, diam Ω + 1, hx, le_rfl, by positivity, by simp, ?_, by ring⟩
      intro y hy
      rw [mem_ball]
      exact lt_of_le_of_lt (dist_le_diam_of_mem hbdd hy hx) (by linarith)
    have hex_seq : ∀ k : ℕ, ∃ (x : E) (r R : ℝ),
        x ∈ Ω ∧ 0 ≤ r ∧ r ≤ R ∧ ball x r ⊆ Ω ∧ Ω ⊆ ball x R ∧ R - r < 1 / ((k : ℝ) + 1) := by
      intro k
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      rw [ballDefect_def] at hzero
      obtain ⟨d, ⟨x, r, R, hx, hr, hrR, hsub, hsup, rfl⟩, hd⟩ :=
        exists_lt_of_csInf_lt hset_ne (by linarith : sInf _ < 1 / ((k : ℝ) + 1))
      exact ⟨x, r, R, hx, hr, hrR, hsub, hsup, hd⟩
    choose xs rs Rs hxs hrs hrRs hsubs hsups hdiffs using hex_seq
    have hR_bdd : ∀ k : ℕ, Rs k ≤ diam Ω + 1 := by
      intro k
      have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
        have hk_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        exact div_le_one_of_le₀ hk_ge (by positivity)
      by_cases hk0 : rs k = 0
      · linarith [hdiffs k, diam_nonneg (s := Ω)]
      · have hr_pos : 0 < rs k := lt_of_le_of_ne (hrs k) (Ne.symm hk0)
        obtain ⟨v, hv⟩ := exists_ne (0 : E)
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hr_le : rs k ≤ diam Ω := by
          apply le_of_forall_pos_lt_add
          intro ε hε
          let δ := min (rs k / 2) (ε / 3)
          have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
          have hδ_lt : rs k - δ < rs k := by linarith
          have hδ_nn : 0 < rs k - δ := by
            have : δ ≤ rs k / 2 := min_le_left _ _
            linarith
          let y₁ : E := xs k + ((rs k - δ) / ‖v‖) • v
          let y₂ : E := xs k - ((rs k - δ) / ‖v‖) • v
          have hy₁ : y₁ ∈ Ω := hsubs k <| by
            rw [mem_ball_iff_norm]
            have hd1 : y₁ - xs k = ((rs k - δ) / ‖v‖) • v := add_sub_cancel_left _ _
            rw [hd1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
              div_mul_cancel₀ _ hv_pos.ne']
            exact hδ_lt
          have hy₂ : y₂ ∈ Ω := hsubs k <| by
            rw [mem_ball_iff_norm]
            have hd2 : y₂ - xs k = -(((rs k - δ) / ‖v‖) • v) := sub_sub_cancel_left _ _
            rw [hd2, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
              div_mul_cancel₀ _ hv_pos.ne']
            exact hδ_lt
          have hdiam12 : dist y₁ y₂ ≤ diam Ω := dist_le_diam_of_mem hbdd hy₁ hy₂
          have hdist12 : dist y₁ y₂ = 2 * (rs k - δ) := by
            rw [dist_eq_norm]
            have hsub12 : y₁ - y₂ = (2 * ((rs k - δ) / ‖v‖)) • v := by
              dsimp [y₁, y₂]
              module
            rw [hsub12, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
              mul_assoc, div_mul_cancel₀ _ hv_pos.ne']
          have hδ_le_ε : δ ≤ ε / 3 := min_le_right _ _
          linarith
        linarith [hdiffs k]
    have hcpt_x : IsCompact (closure Ω) := hbdd.isCompact_closure
    obtain ⟨x₀, _, φ, hφ_mono, hφ_x⟩ := hcpt_x.tendsto_subseq fun k ↦ subset_closure (hxs k)
    have hcpt_r : IsCompact (Icc (0 : ℝ) (diam Ω + 1)) := isCompact_Icc
    obtain ⟨R₀, _, ψ, hψ_mono, hψ_R⟩ := hcpt_r.tendsto_subseq fun k ↦
      (⟨(hrs (φ k)).trans (hrRs (φ k)), hR_bdd (φ k)⟩ : Rs (φ k) ∈ Icc 0 (diam Ω + 1))
    have h_inv_tendsto : Tendsto (fun k : ℕ ↦ 1 / (((φ (ψ k) : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
      have hsub_mono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hsub_mono.tendsto_atTop
    have hdiff_tendsto : Tendsto (fun k ↦ Rs (φ (ψ k)) - rs (φ (ψ k))) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ sub_nonneg.mpr (hrRs (φ (ψ k))))
        (fun k ↦ (hdiffs (φ (ψ k))).le) h_inv_tendsto
    have hψ_r : Tendsto (fun k ↦ rs (φ (ψ k))) atTop (𝓝 R₀) := by
      simpa using hψ_R.sub hdiff_tendsto
    obtain ⟨p, hp⟩ := hne
    obtain ⟨δp, hδp_pos, hball_p⟩ := Metric.isOpen_iff.mp hopen p hp
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let q : E := p + ((δp / 2) / ‖v‖) • v
    have hq_mem : q ∈ Ω := hball_p <| by
      rw [mem_ball_iff_norm]
      have hdq : q - p = ((δp / 2) / ‖v‖) • v := add_sub_cancel_left _ _
      rw [hdq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_mul_cancel₀ _ hv_pos.ne']
      linarith
    have hpq_dist : ‖q - p‖ = δp / 2 := by
      have hdq : q - p = ((δp / 2) / ‖v‖) • v := add_sub_cancel_left _ _
      rw [hdq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_mul_cancel₀ _ hv_pos.ne']
    have hR₀_pos : 0 < R₀ := by
      have hle_R : ∀ k, δp / 2 ≤ 2 * Rs (φ (ψ k)) := by
        intro k
        have hp_b : ‖p - xs (φ (ψ k))‖ < Rs (φ (ψ k)) := mem_ball_iff_norm.mp (hsups _ hp)
        have hq_b : ‖q - xs (φ (ψ k))‖ < Rs (φ (ψ k)) := mem_ball_iff_norm.mp (hsups _ hq_mem)
        have htri : ‖q - p‖ ≤ ‖q - xs (φ (ψ k))‖ + ‖p - xs (φ (ψ k))‖ := by
          calc ‖q - p‖ = ‖(q - xs (φ (ψ k))) - (p - xs (φ (ψ k)))‖ := by abel_nf
            _ ≤ ‖q - xs (φ (ψ k))‖ + ‖p - xs (φ (ψ k))‖ := norm_sub_le _ _
        linarith
      have hlim : δp / 2 ≤ 2 * R₀ :=
        le_of_tendsto_of_tendsto tendsto_const_nhds (hψ_R.const_mul 2) (Eventually.of_forall hle_R)
      linarith
    refine ⟨x₀, R₀, hR₀_pos, Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_)⟩
    · obtain ⟨ε, hε_pos, hball_y⟩ := Metric.isOpen_iff.mp hopen y hy
      by_cases hyx : y = x₀
      · subst hyx
        exact mem_ball_self hR₀_pos
      · set w : E := y - x₀
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
        let z' : E := y + ((ε / 2) / ‖w‖) • w
        have hz'_mem : z' ∈ Ω := hball_y <| by
          rw [mem_ball_iff_norm]
          have hdz : z' - y = ((ε / 2) / ‖w‖) • w := add_sub_cancel_left _ _
          rw [hdz, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
            div_mul_cancel₀ _ hw_pos.ne']
          linarith
        have hz'_le : ‖z' - x₀‖ ≤ R₀ := by
          have hseq_le : ∀ k, ‖z' - xs (φ (ψ k))‖ ≤ Rs (φ (ψ k)) := fun k ↦
            (mem_ball_iff_norm.mp (hsups _ hz'_mem)).le
          have htend_lhs : Tendsto (fun k ↦ ‖z' - xs (φ (ψ k))‖) atTop (𝓝 ‖z' - x₀‖) :=
            (tendsto_const_nhds.sub (hφ_x.comp hψ_mono.tendsto_atTop)).norm
          exact le_of_tendsto_of_tendsto htend_lhs hψ_R (Eventually.of_forall hseq_le)
        have hz'_norm : ‖z' - x₀‖ = ‖w‖ + ε / 2 := by
          have heq : z' - x₀ = (1 + (ε / 2) / ‖w‖) • w := by
            dsimp [z', w]
            rw [add_smul, one_smul]
            abel
          rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
            add_mul, one_mul, div_mul_cancel₀ _ hw_pos.ne']
        rw [mem_ball_iff_norm]
        linarith
    · rw [mem_ball_iff_norm] at hy
      have hgap : 0 < R₀ - ‖y - x₀‖ := sub_pos.mpr hy
      have htend : Tendsto (fun k ↦ rs (φ (ψ k)) - ‖y - xs (φ (ψ k))‖) atTop
          (𝓝 (R₀ - ‖y - x₀‖)) :=
        hψ_r.sub ((tendsto_const_nhds.sub (hφ_x.comp hψ_mono.tendsto_atTop)).norm)
      obtain ⟨k, hk⟩ := (htend.eventually (Ioi_mem_nhds hgap)).exists
      apply hsubs (φ (ψ k))
      rw [mem_ball_iff_norm]
      linarith
  · rintro ⟨x₀, R, hR, rfl⟩
    exact ballDefect_ball_eq_zero x₀ hR

end NormedRigidity

section InnerProductSharpness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact lower bound on the ball defect of two separated balls: if `0 < r` and
`2 * r < ‖c₁ - c₂‖`, then `‖c₁ - c₂‖ ≤ ballDefect (ball c₁ r ∪ ball c₂ r)` (in particular, a
disconnected union of two disjoint balls has strictly positive ball defect). -/
theorem norm_sub_le_ballDefect_union_balls {c₁ c₂ : E} {r : ℝ}
    (hr : 0 < r) (hsep : 2 * r < ‖c₁ - c₂‖) :
    ‖c₁ - c₂‖ ≤ ballDefect (ball c₁ r ∪ ball c₂ r) := by
  rw [ballDefect_def]
  apply le_csInf
  · refine ⟨‖c₁ - c₂‖ + 2 * r, c₁, 0, ‖c₁ - c₂‖ + 2 * r, Or.inl (mem_ball_self hr),
      le_rfl, by positivity, by simp, ?_, by ring⟩
    rintro y (hy | hy)
    · rw [mem_ball_iff_norm] at hy ⊢
      linarith [norm_nonneg (c₁ - c₂)]
    · rw [mem_ball_iff_norm] at hy ⊢
      calc ‖y - c₁‖ = ‖(y - c₂) - (c₁ - c₂)‖ := by abel_nf
        _ ≤ ‖y - c₂‖ + ‖c₁ - c₂‖ := norm_sub_le _ _
        _ < ‖c₁ - c₂‖ + 2 * r := by linarith
  · rintro d ⟨x, r₀, R₀, hx, hr₀, hrR₀, hsub, hsup, rfl⟩
    have hdisj : Disjoint (ball c₁ r) (ball c₂ r) := by
      refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
      rw [mem_ball_iff_norm] at hz1 hz2
      have htri : ‖c₁ - c₂‖ ≤ ‖z - c₁‖ + ‖z - c₂‖ := by
        calc ‖c₁ - c₂‖ = ‖(z - c₂) - (z - c₁)‖ := by abel_nf
          _ ≤ ‖z - c₂‖ + ‖z - c₁‖ := norm_sub_le _ _
          _ = ‖z - c₁‖ + ‖z - c₂‖ := add_comm _ _
      linarith
    have haux : ∀ (a b : E), 2 * r < ‖a - b‖ → x ∈ ball a r →
        ball x r₀ ⊆ ball a r ∪ ball b r → ball b r ⊆ ball x R₀ →
        Disjoint (ball a r) (ball b r) → ‖a - b‖ ≤ R₀ - r₀ := by
      intro a b hab hx_a hsub_ab hsup_b hdisj_ab
      have hab_pos : 0 < ‖a - b‖ := by linarith
      let e : E := ‖a - b‖⁻¹ • (a - b)
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hab_pos),
          inv_mul_cancel₀ hab_pos.ne']
      have hab_eq : a - b = ‖a - b‖ • e := by
        dsimp [e]; rw [smul_smul, mul_inv_cancel₀ hab_pos.ne', one_smul]
      by_cases hr₀_zero : r₀ = 0
      · subst hr₀_zero
        rw [sub_zero]
        apply le_of_forall_pos_lt_add
        intro ε hε
        let δ := min (r / 2) (ε / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        have hrδ_pos : 0 < r - δ := by
          have : δ ≤ r / 2 := min_le_left _ _
          linarith
        let y : E := b - (r - δ) • e
        have hy_b : y ∈ ball b r := by
          rw [mem_ball_iff_norm]
          have hdy : y - b = -((r - δ) • e) := sub_sub_cancel_left _ _
          rw [hdy, norm_neg, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_pos hrδ_pos]
          linarith
        have hy_R : ‖x - y‖ < R₀ := by
          rw [norm_sub_rev]
          exact mem_ball_iff_norm.mp (hsup_b hy_b)
        have hx_norm : ‖x - a‖ < r := mem_ball_iff_norm.mp hx_a
        have hxy : x - y = (x - a) + (‖a - b‖ + (r - δ)) • e := by
          dsimp [y]; rw [add_smul, ← hab_eq]; abel
        have hcs : |@inner ℝ _ _ (x - a) e| ≤ ‖x - a‖ := by
          simpa [he_norm] using abs_real_inner_le_norm (x - a) e
        have hinner : @inner ℝ _ _ (x - y) e = @inner ℝ _ _ (x - a) e + (‖a - b‖ + (r - δ)) := by
          rw [hxy, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he_norm]
          simp
        have hle_norm : @inner ℝ _ _ (x - y) e ≤ ‖x - y‖ := by
          simpa [he_norm] using real_inner_le_norm (x - y) e
        have hxa_ge : -r < @inner ℝ _ _ (x - a) e := by linarith [(abs_le.mp hcs).1]
        have hδ_ε : δ ≤ ε / 2 := min_le_right _ _
        linarith
      · have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀ (Ne.symm hr₀_zero)
        apply le_of_forall_pos_lt_add
        intro ε hε
        let δ := min (min (r / 2) (r₀ / 2)) (ε / 3)
        have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
        have hrδ_pos : 0 < r - δ := by
          have : δ ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
          linarith
        have hr₀δ_pos : 0 < r₀ - δ := by
          have : δ ≤ r₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
          linarith
        let w : E := x - (r₀ - δ) • e
        have hw_ball : w ∈ ball x r₀ := by
          rw [mem_ball_iff_norm]
          have hdw : w - x = -((r₀ - δ) • e) := sub_sub_cancel_left _ _
          rw [hdw, norm_neg, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_pos hr₀δ_pos]
          linarith
        have hw_a : w ∈ ball a r := by
          have hpre : IsPreconnected (ball x r₀) := (convex_ball x r₀).isPreconnected
          rcases hpre.subset_or_subset isOpen_ball isOpen_ball hdisj_ab hsub_ab with ha | hb
          · exact ha hw_ball
          · exact False.elim (Set.disjoint_left.mp hdisj_ab hx_a (hb (mem_ball_self hr₀_pos)))
        have hw_norm : ‖w - a‖ < r := mem_ball_iff_norm.mp hw_a
        have hwa_inner : @inner ℝ _ _ (a - w) e ≤ ‖w - a‖ := by
          rw [← norm_neg, neg_sub]
          simpa [he_norm] using real_inner_le_norm (a - w) e
        have hwa_eq : a - w = (a - x) + (r₀ - δ) • e := by dsimp [w]; abel
        have hxa_gt : r₀ - δ - r < @inner ℝ _ _ (x - a) e := by
          have h1 : @inner ℝ _ _ (a - w) e = -(@inner ℝ _ _ (x - a) e) + (r₀ - δ) := by
            rw [hwa_eq, inner_add_left, show a - x = -(x - a) by abel, inner_neg_left,
              inner_smul_left, real_inner_self_eq_norm_sq, he_norm]
            simp
          linarith
        let y : E := b - (r - δ) • e
        have hy_b : y ∈ ball b r := by
          rw [mem_ball_iff_norm]
          have hdy : y - b = -((r - δ) • e) := sub_sub_cancel_left _ _
          rw [hdy, norm_neg, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_pos hrδ_pos]
          linarith
        have hy_R : ‖x - y‖ < R₀ := by
          rw [norm_sub_rev]
          exact mem_ball_iff_norm.mp (hsup_b hy_b)
        have hxy : x - y = (x - a) + (‖a - b‖ + (r - δ)) • e := by
          dsimp [y]; rw [add_smul, ← hab_eq]; abel
        have hinner : @inner ℝ _ _ (x - y) e = @inner ℝ _ _ (x - a) e + (‖a - b‖ + (r - δ)) := by
          rw [hxy, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he_norm]
          simp
        have hle_norm : @inner ℝ _ _ (x - y) e ≤ ‖x - y‖ := by
          simpa [he_norm] using real_inner_le_norm (x - y) e
        have hδ_ε : δ ≤ ε / 3 := min_le_right _ _
        linarith
    rcases hx with hxc1 | hxc2
    · exact haux c₁ c₂ hsep hxc1 hsub (Subset.trans subset_union_right hsup) hdisj
    · rw [norm_sub_rev]
      refine haux c₂ c₁ (by rwa [norm_sub_rev]) hxc2 ?_
        (Subset.trans subset_union_left hsup) hdisj.symm
      rwa [union_comm]

end InnerProductSharpness

section FracNormalDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fractional outward normal derivative
`∂_ν^s u(x) = lim_{t → 0⁺} (u(x) - u(x - t ν(x))) / t^s` at `x ∈ E` along direction field `ν`. -/
def fracNormalDeriv (s : ℝ) (u : E → ℝ) (ν : E → E) (x : E) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun t ↦ (u x - u (x - t • ν x)) / t ^ s)

/-- Definitional unfolding of `Metric.fracNormalDeriv`. -/
theorem fracNormalDeriv_def (s : ℝ) (u : E → ℝ) (ν : E → E) (x : E) :
    fracNormalDeriv s u ν x =
      limUnder (𝓝[>] (0 : ℝ)) (fun t ↦ (u x - u (x - t • ν x)) / t ^ s) := by
  rfl

/-- Convergence predicate stating that the fractional normal difference quotient of `u` at `x`
along `ν` converges to `c` as `t → 0⁺`. -/
def HasFracNormalDerivAt (s : ℝ) (u : E → ℝ) (ν : E → E) (c : ℝ) (x : E) : Prop :=
  Tendsto (fun t : ℝ ↦ (u x - u (x - t • ν x)) / t ^ s) (𝓝[>] 0) (𝓝 c)

/-- Equivalence unfolding of `Metric.HasFracNormalDerivAt`. -/
@[simp, grind =]
theorem hasFracNormalDerivAt_iff {s : ℝ} {u : E → ℝ} {ν : E → E} {c : ℝ} {x : E} :
    HasFracNormalDerivAt s u ν c x ↔
      Tendsto (fun t : ℝ ↦ (u x - u (x - t • ν x)) / t ^ s) (𝓝[>] 0) (𝓝 c) := by
  rfl

/-- When `HasFracNormalDerivAt s u ν c x` holds, `fracNormalDeriv s u ν x = c`. -/
theorem HasFracNormalDerivAt.fracNormalDeriv_eq {s : ℝ} {u : E → ℝ} {ν : E → E} {c : ℝ} {x : E}
    (h : HasFracNormalDerivAt s u ν c x) :
    fracNormalDeriv s u ν x = c :=
  h.limUnder_eq

/-- Exact evaluation of the fractional normal derivative of `(max (R² - ‖y - x₀‖²) 0)^s` along
`sphere x₀ R` with outward unit normal `ν(y) = R⁻¹ • (y - x₀)`: at every `x ∈ sphere x₀ R`, the
limit equals `-(2 * R) ^ s`. -/
theorem hasFracNormalDerivAt_rpow_quad_sphere {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    (x₀ : E) {x : E} (hx : x ∈ sphere x₀ R) :
    HasFracNormalDerivAt s (fun y ↦ (max (R ^ 2 - ‖y - x₀‖ ^ 2) 0) ^ s)
      (fun y ↦ R⁻¹ • (y - x₀)) (-(2 * R) ^ s) x := by
  rw [hasFracNormalDerivAt_iff]
  rw [mem_sphere_iff_norm] at hx
  have hx_val : (max (R ^ 2 - ‖x - x₀‖ ^ 2) 0) ^ s = 0 := by
    rw [hx, sub_self, max_self, Real.zero_rpow hs.ne']
  have hev : (fun t : ℝ ↦ ((max (R ^ 2 - ‖x - x₀‖ ^ 2) 0) ^ s -
      (max (R ^ 2 - ‖x - t • (R⁻¹ • (x - x₀)) - x₀‖ ^ 2) 0) ^ s) / t ^ s)
      =ᶠ[𝓝[>] 0] fun t : ℝ ↦ -(2 * R - t) ^ s := by
    filter_upwards [Ioo_mem_nhdsGT hR] with t ht
    have ht_pos : 0 < t := ht.1
    have ht_lt : t < R := ht.2
    rw [hx_val, zero_sub]
    have hdiff : x - t • (R⁻¹ • (x - x₀)) - x₀ = (1 - t * R⁻¹) • (x - x₀) := by
      rw [smul_smul, sub_smul, one_smul]; abel
    have h1 : 0 < 1 - t * R⁻¹ := sub_pos.mpr ((mul_inv_lt_iff₀ hR).mpr (by linarith))
    have hnorm : ‖x - t • (R⁻¹ • (x - x₀)) - x₀‖ = R - t := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos h1, hx]
      field_simp
    have hquad : R ^ 2 - (R - t) ^ 2 = t * (2 * R - t) := by ring
    have h2Rt : 0 < 2 * R - t := by linarith
    rw [hnorm, hquad, max_eq_left (mul_pos ht_pos h2Rt).le,
      Real.mul_rpow ht_pos.le h2Rt.le, neg_div,
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ht_pos s).ne']
  refine Tendsto.congr' hev.symm ?_
  have hcont : ContinuousAt (fun t : ℝ ↦ -((2 * R - t) ^ s)) 0 := by
    have hbase : ContinuousAt (fun t : ℝ ↦ 2 * R - t) 0 :=
      continuousAt_const.sub continuousAt_id
    exact (hbase.rpow_const (Or.inl (by linarith))).neg
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

end FracNormalDeriv

end Metric

namespace TauCeti.PDE

section OutwardNormalAndClassicalTorsion

variable {n : ℕ}

/-- `ν` is the geometric outward unit normal to `Ω ⊆ ℝⁿ` at `x₀ ∈ ∂Ω` if `-ν` is an inward unit
normal to `Ω` at `x₀` (including boundary tangent curves in every direction orthogonal to `ν`) and
the outward ray `x₀ + r • ν` lies outside `closure Ω` for small `r > 0`. -/
def HasOutwardUnitNormalAt (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ν x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  HasInwardUnitNormalAt Ω (-ν) x₀ ∧
    ∃ ε > 0, ∀ r ∈ Set.Ioo (0 : ℝ) ε, x₀ + r • ν ∉ closure Ω

/-- Equivalence unfolding of `TauCeti.PDE.HasOutwardUnitNormalAt`. -/
@[simp, grind =]
theorem hasOutwardUnitNormalAt_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ν x₀ : EuclideanSpace ℝ (Fin n)} :
    HasOutwardUnitNormalAt Ω ν x₀ ↔
      HasInwardUnitNormalAt Ω (-ν) x₀ ∧
        ∃ ε > 0, ∀ r ∈ Set.Ioo (0 : ℝ) ε, x₀ + r • ν ∉ closure Ω := by
  rfl

/-- If `ν` is a geometric outward unit normal field at every boundary point of `Ω`, then `ν`
satisfies `IsBoundaryOutwardNormal Ω ν`. -/
theorem isBoundaryOutwardNormal_of_forall_hasOutwardUnitNormalAt
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : ∀ x ∈ frontier Ω, HasOutwardUnitNormalAt Ω (ν x) x) :
    IsBoundaryOutwardNormal Ω ν := by
  rw [isBoundaryOutwardNormal_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hin := (h x hx).1
    simpa using (hasInwardUnitNormalAt_iff.mp hin).2.1
  · obtain ⟨hin, ε₂, hε₂, hout⟩ := h x hx
    obtain ⟨_, _, ⟨ε₁, hε₁, hin_ray⟩, _⟩ := hasInwardUnitNormalAt_iff.mp hin
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht ↦
      ⟨?_, hout t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩⟩⟩
    have ht₁ : t ∈ Ioo 0 ε₁ := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    simpa [sub_eq_add_neg] using hin_ray t ht₁

/-- On any open Euclidean ball `ball x₀ R` (`R > 0`), `R⁻¹ • (x - x₀)` is the geometric outward
unit normal at every boundary point `x ∈ frontier (ball x₀ R)`. -/
theorem hasOutwardUnitNormalAt_ball (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (ball x₀ R)) :
    HasOutwardUnitNormalAt (ball x₀ R) (R⁻¹ • (x - x₀)) x := by
  have hx_sph : ‖x - x₀‖ = R := by
    rwa [frontier_ball x₀ hR.ne', mem_sphere_iff_norm] at hx
  set e : EuclideanSpace ℝ (Fin n) := R⁻¹ • (x - x₀) with he_def
  have he_norm : ‖e‖ = 1 := by
    rw [he_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), hx_sph,
      inv_mul_cancel₀ hR.ne']
  have hx_eq : x - x₀ = R • e := by
    rw [he_def, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  rw [hasOutwardUnitNormalAt_iff]
  refine ⟨hasInwardUnitNormalAt_iff.mpr ⟨hx, by rw [norm_neg]; exact he_norm, ?_, ?_⟩,
    R, hR, fun r hr ↦ ?_⟩
  · refine ⟨R, hR, fun r hr ↦ ?_⟩
    rw [mem_ball_iff_norm]
    have hsub : x + r • (-e) - x₀ = (R - r) • e := by
      calc x + r • (-e) - x₀ = (x - x₀) - r • e := by rw [smul_neg]; abel
        _ = R • e - r • e := by rw [hx_eq]
        _ = (R - r) • e := (sub_smul R r e).symm
    rw [hsub, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr.2)]
    linarith [hr.1]
  · intro τ hτ
    have horth : @inner ℝ _ _ τ e = 0 := by
      have : -@inner ℝ _ _ τ e = 0 := by simpa [inner_neg_right] using hτ
      linarith
    let s : ℝ → ℝ := fun r ↦ (Real.sqrt (R ^ 2 + (r * ‖τ‖) ^ 2))⁻¹ * R
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ x₀ + (s r) • (R • e + r • τ)
    have hs0 : s 0 = 1 := by
      dsimp [s]
      rw [zero_mul, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hR.le, inv_mul_cancel₀ hR.ne']
    have hsderiv : HasDerivAt s 0 0 := by
      have hlin : HasDerivAt (fun r : ℝ ↦ r * ‖τ‖) ‖τ‖ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const ‖τ‖
      have h1 : HasDerivAt (fun r : ℝ ↦ R ^ 2 + (r * ‖τ‖) ^ 2) 0 0 := by
        simpa using (hlin.pow 2).const_add (R ^ 2)
      have hne0 : R ^ 2 + ((0 : ℝ) * ‖τ‖) ^ 2 ≠ 0 := by positivity
      have h2 : HasDerivAt (fun r : ℝ ↦ Real.sqrt (R ^ 2 + (r * ‖τ‖) ^ 2)) 0 0 := by
        simpa using h1.sqrt hne0
      have hne : Real.sqrt (R ^ 2 + ((0 : ℝ) * ‖τ‖) ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      simpa using ((hasDerivAt_inv hne).comp 0 h2).mul_const R
    have hvec : HasDerivAt (fun r : ℝ ↦ R • e + r • τ) τ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const τ).const_add (R • e)
    have hγderiv : HasDerivAt γ τ 0 := by
      simpa [γ, hs0] using (hsderiv.smul hvec).const_add x₀
    have hγ0 : γ 0 = x := by
      dsimp [γ]
      rw [hs0, one_smul, zero_smul, add_zero, ← hx_eq, add_sub_cancel]
    refine ⟨γ, hγ0, hγderiv, Eventually.of_forall fun r ↦ ?_⟩
    rw [frontier_ball x₀ hR.ne', mem_sphere_iff_norm]
    have hsub : γ r - x₀ = (s r) • (R • e + r • τ) := add_sub_cancel_left _ _
    have hsq : ‖R • e + r • τ‖ ^ 2 = R ^ 2 + (r * ‖τ‖) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, he_norm, mul_one, Real.norm_eq_abs, sq_abs,
        inner_smul_left, inner_smul_right, real_inner_comm, horth,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp only [conj_trivial, mul_zero, add_zero]
      ring
    have hsqrt_pos : 0 < Real.sqrt (R ^ 2 + (r * ‖τ‖) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hs_pos : 0 < s r := mul_pos (inv_pos.mpr hsqrt_pos) hR
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos,
      ← Real.sqrt_sq (norm_nonneg (R • e + r • τ)), hsq]
    dsimp [s]
    rw [mul_right_comm, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  · rw [closure_ball x₀ hR.ne', mem_closedBall_iff_norm]
    have hadd : x + r • e - x₀ = (R + r) • e := by
      calc x + r • e - x₀ = (x - x₀) + r • e := by abel
        _ = R • e + r • e := by rw [hx_eq]
        _ = (R + r) • e := (add_smul R r e).symm
    rw [hadd, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [hr.1]),
      not_le]
    linarith [hr.1]

/-- Explicit classical Serrin torsion solution
`u(x) = (R² - ‖x - x₀‖²) / (2 n)` on the Euclidean ball `ball x₀ R ⊆ ℝⁿ`. -/
def classicalBallTorsion (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (R ^ 2 - ‖x - x₀‖ ^ 2) / (2 * (n : ℝ))

/-- Definitional unfolding of `TauCeti.PDE.classicalBallTorsion`. -/
theorem classicalBallTorsion_def (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    classicalBallTorsion x₀ R x = (R ^ 2 - ‖x - x₀‖ ^ 2) / (2 * (n : ℝ)) := by
  rfl

/-- `classicalBallTorsion x₀ R` is smooth (`C^∞`) on `ℝⁿ`. -/
theorem contDiff_classicalBallTorsion (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (classicalBallTorsion x₀ R) := by
  unfold classicalBallTorsion
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact (contDiff_const.sub hsq).div_const _

/-- `classicalBallTorsion x₀ R` is strictly positive on `ball x₀ R` for `n ≥ 1` and `R > 0`. -/
theorem classicalBallTorsion_pos [NeZero n] (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball x₀ R) :
    0 < classicalBallTorsion x₀ R x := by
  rw [classicalBallTorsion_def]
  rw [mem_ball_iff_norm] at hx
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsq : ‖x - x₀‖ ^ 2 < R ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hR])
  exact div_pos (sub_pos.mpr hsq) (by positivity)

/-- `classicalBallTorsion x₀ R` vanishes on `sphere x₀ R`. -/
theorem classicalBallTorsion_eq_zero_of_mem_sphere (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sphere x₀ R) :
    classicalBallTorsion x₀ R x = 0 := by
  rw [mem_sphere_iff_norm] at hx
  rw [classicalBallTorsion_def, hx, sub_self, zero_div]

/-- Exact PDE `-(Δ (classicalBallTorsion x₀ R) x) = 1` at every `x ∈ ℝⁿ` (`n ≥ 1`). -/
theorem neg_laplacian_classicalBallTorsion [NeZero n] (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    -(Δ (classicalBallTorsion x₀ R) x) = 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hshift : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2) =
      fun y ↦ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) (y + (-x₀)) := by
    ext y; simp [sub_eq_add_neg]
  have hlap_sq : Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2) x = 2 * (n : ℝ) := by
    have htr := congrFun (TauCeti.laplacian_comp_add_right
      (f := fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) (-x₀)) x
    rw [hshift, htr]
    simp [TauCeti.laplacian_norm_sq]
  let c₀ : ℝ := (2 * (n : ℝ))⁻¹ * R ^ 2
  let c₁ : ℝ := -((2 * (n : ℝ))⁻¹)
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ c₀
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y - x₀‖ ^ 2
  have hcd_const : ContDiffAt ℝ 2 f₀ x := contDiffAt_const
  have hcd_base : ContDiffAt ℝ 2 f₁ x :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
  have hcd_smul : ContDiffAt ℝ 2 (c₁ • f₁) x := hcd_base.const_smul c₁
  have hfun : classicalBallTorsion x₀ R = f₀ + c₁ • f₁ := by
    ext y
    rw [classicalBallTorsion_def]
    simp [f₀, f₁, c₀, c₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun, hcd_const.laplacian_add hcd_smul,
    InnerProductSpace.laplacian_const, Pi.zero_apply, zero_add,
    InnerProductSpace.laplacian_smul c₁ hcd_base, hlap_sq, smul_eq_mul]
  dsimp [c₁]
  field_simp

/-- Exact outward normal derivative of `classicalBallTorsion x₀ R` on `sphere x₀ R`: for `n ≥ 1`
and `R > 0`, `⟪gradient (classicalBallTorsion x₀ R) x, R⁻¹ • (x - x₀)⟫_ℝ = -R / n`. -/
theorem outwardNormalDeriv_classicalBallTorsion_sphere [NeZero n]
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sphere x₀ R) :
    @inner ℝ _ _ (gradient (classicalBallTorsion x₀ R) x) (R⁻¹ • (x - x₀)) = -R / (n : ℝ) := by
  rw [mem_sphere_iff_norm] at hx
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let c₀ : ℝ := (2 * (n : ℝ))⁻¹ * R ^ 2
  let c₁ : ℝ := -((2 * (n : ℝ))⁻¹)
  have hgrad_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((2 : ℝ) • (x - x₀))) x :=
    hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub x₀ x)
  have hgrad : HasGradientAt (classicalBallTorsion x₀ R) (c₁ • ((2 : ℝ) • (x - x₀))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfun : classicalBallTorsion x₀ R =
        (fun _ ↦ c₀) + c₁ • (fun y ↦ ‖y - x₀‖ ^ 2) := by
      ext y; rw [classicalBallTorsion_def]
      simp [c₀, c₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfun]
    have hsum := (hasFDerivAt_const c₀ x).add (hgrad_sq.const_smul c₁)
    rwa [zero_add, ← map_smul] at hsum
  rw [hgrad.gradient, inner_smul_left, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, hx]
  simp only [c₁, conj_trivial]
  field_simp

end OutwardNormalAndClassicalTorsion

end TauCeti.PDE
