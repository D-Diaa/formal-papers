module

public import PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallDomain
public import PaperLib.Analysis.ParabolicInverseSource.StrongH21

import PaperLib.Analysis.ParabolicInverseSource.MorsePhase
import PaperLib.Analysis.ParabolicInverseSource.SmoothBoundary
import PaperLib.Analysis.ParabolicInverseSource.StrongCarleman
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Global Fursikov--Imanuvilov Parabolic Carleman Estimates and Inverse Source Stability

This module establishes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
the global parabolic Carleman estimate and Bukhgeim--Klibanov inverse source stability and
uniqueness theory on arbitrary smooth bounded connected domains $\Omega \subset \mathbb{R}^n$
($n \ge 1$) with lateral Neumann observations on an arbitrary nonempty relatively open boundary
patch $\Gamma \subseteq \partial\Omega$, in `IsParabolicStrongH21Dirichlet` and with
$L^2_t L^\infty_x$ zero-order potentials:

1. **Morse Phase Sharpness Counterexamples**:
   `not_exists_morse_carleman_phase_empty_observation` (sharpness of `Γ.Nonempty`) and
   `not_exists_morse_carleman_phase_disconnected` (sharpness of `IsSmoothConnectedDomain Ω`).
2. **Unit-Ball Spherical-Cap Base Cases**:
   `parabolic_carleman_estimate_unitBall_cap` and
   `parabolic_inverse_source_holder_stability_unitBall_cap` on $B(0, 1) \subset \mathbb{R}^n$
   ($n \ge 2$) via the exterior center $x_{\mathrm{ext}} = -2 e_0$.
3. **Global Fursikov--Imanuvilov Parabolic Carleman Estimate**:
   `fursikov_imanuvilov_global_carleman` proves the Fursikov--Imanuvilov (1996, Ch. 1, Lemma 1.1
   & Theorem 1.1) / Imanuvilov (1995, *Sb. Math.* 186(6)) boundary-adapted Morse phase and global
   strong $H^{2,1}$ parabolic Carleman estimate by combining `exists_fursikov_imanuvilov_morsePhase`
   with `parabolic_carleman_estimate_strongH21`.
4. **Global Perturbed Carleman, H\"older Stability, and Uniqueness**:
   `global_parabolic_carleman_estimate_perturbed` (absorbing $L^\infty$ drift and
   $L^2_t L^\infty_x$ potential), `global_parabolic_carleman_estimate_perturbed_const`,
   `global_parabolic_inverse_source_holder_stability` ($\overline{\Omega_0} \subseteq \Omega \cup
   \Gamma$), `global_parabolic_inverse_source_uniqueness`, and
   `global_parabolic_inverse_source_uniqueness_full`.

## Main declarations

* `TauCeti.PDE.not_exists_morse_carleman_phase_empty_observation`,
  `TauCeti.PDE.not_exists_morse_carleman_phase_disconnected`
* `TauCeti.PDE.parabolic_carleman_estimate_unitBall_cap`,
  `TauCeti.PDE.parabolic_inverse_source_holder_stability_unitBall_cap`
* `TauCeti.PDE.fursikov_imanuvilov_global_carleman`
* `TauCeti.PDE.global_parabolic_carleman_estimate_perturbed`,
  `TauCeti.PDE.global_parabolic_carleman_estimate_perturbed_const`,
  `TauCeti.PDE.global_parabolic_inverse_source_holder_stability`,
  `TauCeti.PDE.global_parabolic_inverse_source_uniqueness`,
  `TauCeti.PDE.global_parabolic_inverse_source_uniqueness_full` -/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Topology

namespace TauCeti.PDE

/-! ### Morse Phase Sharpness Counterexamples -/

section MorsePhaseSharpness

/-- **Sharpness of nonempty lateral observation (`Γ.Nonempty`) for Morse Carleman phases.**
On any nonempty smooth bounded domain $\Omega \subset \mathbb{R}^n$, there is no $C^1$ function $d :
\mathbb{R}^n \to \mathbb{R}$ satisfying $d > 0$ on $\Omega$, $d = 0$ on $\partial\Omega$, and
$\nabla d \ne 0$ on $\overline{\Omega}$, because $d$ attains an interior maximum on $\Omega$ where
its gradient vanishes. -/
theorem not_exists_morse_carleman_phase_empty_observation {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothBoundedDomain Ω) (hΩ_ne : Ω.Nonempty) :
    ¬ ∃ d : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 1 d ∧
        (∀ x ∈ Ω, 0 < d x) ∧
        (∀ x ∈ frontier Ω, d x = 0) ∧
        (∀ x ∈ closure Ω, gradient d x ≠ 0) := by
  rintro ⟨d, hd_cd, hd_pos, hd_fr, hd_grad⟩
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨x_m, hx_m_cl, hx_m_max⟩ := hΩ.isBounded.isCompact_closure.exists_isMaxOn
    ⟨x₀, subset_closure hx₀⟩ hd_cd.continuous.continuousOn
  have hx_m_in : x_m ∈ Ω := by
    by_contra hx_not
    have hx_fr : x_m ∈ frontier Ω := by
      rw [hΩ.isOpen.frontier_eq]; exact ⟨hx_m_cl, hx_not⟩
    have hle : d x₀ ≤ d x_m := hx_m_max (subset_closure hx₀)
    linarith [hd_pos x₀ hx₀, hd_fr x_m hx_fr]
  have hloc : IsLocalMax d x_m :=
    hx_m_max.isLocalMax (Filter.mem_of_superset (hΩ.isOpen.mem_nhds hx_m_in) subset_closure)
  have hg0 : gradient d x_m = 0 := by
    rw [gradient, hloc.fderiv_eq_zero, map_zero]
  exact hd_grad x_m hx_m_cl hg0

/-- **Sharpness of domain connectedness (`IsSmoothConnectedDomain`) for Morse Carleman phases.**
For every $n \ge 1$, on the disconnected smooth bounded domain $\Omega = B(-2 e_0, 1) \cup B(2 e_0,
1) \subset \mathbb{R}^n$ with nonempty relatively open observation patch $\Gamma = \partial B(2 e_0,
1)$, all smoothness and boundary-patch hypotheses of `fursikov_imanuvilov_global_carleman` hold
except connectedness of $\Omega$, and no $C^1$ phase $d : \mathbb{R}^n \to \mathbb{R}$ satisfies $d
> 0$ on $\Omega$, $d = 0$ on
$\partial\Omega \setminus \Gamma$, and $\nabla d \ne 0$ on $\overline{\Omega}$. -/
theorem not_exists_morse_carleman_phase_disconnected {n : ℕ} (hn : 1 ≤ n) :
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    let Ω : Set (EuclideanSpace ℝ (Fin n)) :=
      Metric.ball ((-2 : ℝ) • e₀) 1 ∪ Metric.ball ((2 : ℝ) • e₀) 1
    let Γ : Set (EuclideanSpace ℝ (Fin n)) := frontier (Metric.ball ((2 : ℝ) • e₀) 1)
    IsSmoothBoundedDomain Ω ∧ Γ.Nonempty ∧
      (∃ U_Γ : Set (EuclideanSpace ℝ (Fin n)), IsOpen U_Γ ∧ Γ = U_Γ ∩ frontier Ω) ∧
      ¬ ∃ d : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ 1 d ∧
          (∀ x ∈ Ω, 0 < d x) ∧
          (∀ x ∈ frontier Ω \ Γ, d x = 0) ∧
          (∀ x ∈ closure Ω, gradient d x ≠ 0) := by
  intro e₀ Ω Γ
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨0, e₀, fun h ↦ by have := congr_arg norm h.symm; simp [he₀] at this⟩
  let c₁ : EuclideanSpace ℝ (Fin n) := (-2 : ℝ) • e₀
  let c₂ : EuclideanSpace ℝ (Fin n) := (2 : ℝ) • e₀
  have hc_dist : dist c₁ c₂ = 4 := by
    rw [dist_eq_norm, show c₁ - c₂ = (-4 : ℝ) • e₀ by dsimp [c₁, c₂]; module,
      norm_smul, Real.norm_eq_abs, he₀]
    norm_num
  have hdisj : Disjoint (closure (Metric.ball c₁ 1)) (closure (Metric.ball c₂ 1)) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 : dist x c₁ ≤ 1 := Metric.closure_ball_subset_closedBall hx₁
    have h2 : dist x c₂ ≤ 1 := Metric.closure_ball_subset_closedBall hx₂
    have htri := dist_triangle c₁ x c₂
    rw [dist_comm c₁ x] at htri
    linarith
  have hΩ_sm : IsSmoothBoundedDomain Ω :=
    isSmoothBoundedDomain_union_of_disjoint_closures
      (isSmoothBoundedDomain_ball c₁ zero_lt_one)
      (isSmoothBoundedDomain_ball c₂ zero_lt_one) hdisj
  have hΓ_eq : Γ = Metric.sphere c₂ 1 := frontier_ball c₂ one_ne_zero
  have hcl_Ω : closure Ω = Metric.closedBall c₁ 1 ∪ Metric.closedBall c₂ 1 := by
    rw [closure_union, closure_ball c₁ one_ne_zero, closure_ball c₂ one_ne_zero]
  have hfr_Ω : frontier Ω = closure Ω \ Ω := hΩ_sm.isOpen.frontier_eq
  refine ⟨hΩ_sm, ?_, ?_, ?_⟩
  · refine ⟨(3 : ℝ) • e₀, ?_⟩
    rw [hΓ_eq, mem_sphere, dist_eq_norm,
      show (3 : ℝ) • e₀ - c₂ = (1 : ℝ) • e₀ by dsimp [c₂]; module,
      one_smul, he₀]
  · refine ⟨Metric.ball c₂ 2, isOpen_ball, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      rw [hΓ_eq, mem_sphere] at hx
      refine ⟨by rw [mem_ball]; linarith, ?_⟩
      rw [hfr_Ω, hcl_Ω]
      refine ⟨Or.inr (by rw [mem_closedBall]; linarith), ?_⟩
      rintro (hx₁ | hx₂)
      · rw [mem_ball] at hx₁
        have htri := dist_triangle c₁ x c₂
        rw [dist_comm c₁ x] at htri
        linarith
      · rw [mem_ball] at hx₂; linarith
    · rintro x ⟨hx_b2, hx_fr⟩
      rw [mem_ball] at hx_b2
      rw [hfr_Ω, hcl_Ω] at hx_fr
      rcases hx_fr with ⟨hx₁ | hx₂, hx_not⟩
      · rw [mem_closedBall] at hx₁
        have htri := dist_triangle c₁ x c₂
        rw [dist_comm c₁ x] at htri
        linarith
      · rw [mem_closedBall] at hx₂
        have hx_ge : 1 ≤ dist x c₂ := not_lt.mp fun hlt ↦ hx_not (Or.inr hlt)
        rw [hΓ_eq, mem_sphere]; linarith
  · rintro ⟨d, hd_cd, hd_pos, hd_zero, hd_grad⟩
    obtain ⟨x_m, hx_m_cb, hx_m_max⟩ := (isCompact_closedBall c₁ 1).exists_isMaxOn
      ⟨c₁, mem_closedBall_self zero_le_one⟩ hd_cd.continuous.continuousOn
    have hx_m_ball : x_m ∈ Metric.ball c₁ 1 := by
      rw [mem_closedBall] at hx_m_cb
      rcases hx_m_cb.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have htri := dist_triangle c₁ x_m c₂
        rw [dist_comm c₁ x_m] at htri
        have hx_m_fr : x_m ∈ frontier Ω \ Γ := by
          refine ⟨?_, ?_⟩
          · rw [hfr_Ω, hcl_Ω]
            refine ⟨Or.inl (by rw [mem_closedBall]; linarith), ?_⟩
            rintro (h1 | h2) <;> rw [mem_ball] at * <;> linarith
          · rw [hΓ_eq, mem_sphere]; linarith
        have hc₁_pos : 0 < d c₁ := hd_pos c₁ (Or.inl (mem_ball_self zero_lt_one))
        have hle : d c₁ ≤ d x_m := hx_m_max (mem_closedBall_self zero_le_one)
        linarith [hd_zero x_m hx_m_fr]
    have hloc : IsLocalMax d x_m := hx_m_max.isLocalMax
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hx_m_ball) ball_subset_closedBall)
    have hg0 : gradient d x_m = 0 := by
      rw [gradient, hloc.fderiv_eq_zero, map_zero]
    exact hd_grad x_m (by rw [hcl_Ω]; exact Or.inl hx_m_cb) hg0

end MorsePhaseSharpness

/-! ### Unit-Ball Spherical-Cap Base Cases (under standard Lean axioms)-/

section UnitBallCapBaseCase

private lemma unitBall_cap_exterior_geometry {n : ℕ} (hn : 2 ≤ n) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
    let D : GaussGreenBundle n := unitBallNeumannDomain n
    let U_Γ : Set (EuclideanSpace ℝ (Fin n)) := {x | (-1 / 2 : ℝ) < x i₀}
    let Γ : Set (EuclideanSpace ℝ (Fin n)) := U_Γ ∩ frontier Ω
    let x_ext : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (-2 : ℝ)
    IsSmoothConnectedDomain Ω ∧ IsGaussGreenBoundaryDomain Ω D ∧
      IsOpen U_Γ ∧ Γ.Nonempty ∧ Γ ⊆ frontier Ω ∧ MeasurableSet Γ ∧
      x_ext ∉ closure Ω ∧
      (∀ x ∈ frontier Ω \ Γ, ⟪x - x_ext, D.outwardNormal x⟫_ℝ ≤ 0) := by
  intro i₀ Ω D U_Γ Γ x_ext
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨0, e₀, fun h ↦ by have := congr_arg norm h.symm; simp [he₀] at this⟩
  have hfr : frontier Ω = Metric.sphere 0 1 := frontier_ball 0 one_ne_zero
  have hcl : closure Ω = Metric.closedBall 0 1 := closure_ball 0 one_ne_zero
  have hU_open : IsOpen U_Γ := isOpen_lt continuous_const (EuclideanSpace.proj i₀).continuous
  have hGG : IsGaussGreenBoundaryDomain Ω D := by
    rw [show D = ballGaussGreenBundle 0 1 from unitBallNeumannDomain_def n]
    exact isGaussGreenBoundaryDomain_ball hn 0 zero_lt_one
  refine ⟨isSmoothConnectedDomain_ball 0 zero_lt_one, hGG, hU_open, ?_, inter_subset_right,
    hU_open.measurableSet.inter isClosed_frontier.measurableSet, ?_, ?_⟩
  · refine ⟨e₀, ?_, ?_⟩
    · change (-1 / 2 : ℝ) < e₀ i₀
      simp [e₀]
      norm_num
    · rw [hfr, mem_sphere_zero_iff_norm, he₀]
  · rw [hcl, mem_closedBall_zero_iff]
    have hx_norm : ‖x_ext‖ = 2 := by simp [x_ext]
    linarith
  · intro x ⟨hx_fr, hx_not⟩
    have hx_norm : ‖x‖ = 1 := by rwa [hfr, mem_sphere_zero_iff_norm] at hx_fr
    have hx_le : x i₀ ≤ -1 / 2 := not_lt.mp fun hlt ↦ hx_not ⟨hlt, hx_fr⟩
    have hν : D.outwardNormal x = x := by
      rw [show D.outwardNormal x = ‖x‖⁻¹ • x from
          congrFun (unitBallNeumannDomain_outwardNormal n) x,
        hx_norm, inv_one, one_smul]
    rw [hν, inner_sub_left, real_inner_self_eq_norm_sq, hx_norm]
    have hsingle : ⟪x_ext, x⟫_ℝ = (-2 : ℝ) * x i₀ := by
      simp [x_ext, EuclideanSpace.inner_single_left]
    linarith

/-- **Global parabolic Carleman estimate on the unit ball from a spherical cap.**
In dimension $n \ge 2$, the open unit ball $\Omega = B(0, 1) \subset \mathbb{R}^n$ equipped with
`unitBallNeumannDomain n` and open spherical cap $\Gamma = \{x \in \partial B(0, 1) \mid -1/2 <
x_0\}$ satisfies all hypotheses of `fursikov_imanuvilov_global_carleman` and admits a global
perturbed parabolic Carleman estimate under standard Lean axioms via $x_{\mathrm{ext}} = -2 e_0$. -/
theorem parabolic_carleman_estimate_unitBall_cap {n : ℕ} (hn : 2 ≤ n)
    {β δ t₀ B C₀ : ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hδ : 0 < δ) (hb_meas : Measurable b) (hc_meas : Measurable c)
    (hb_bd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B)
    (hc_bd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ C₀) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
    let D : GaussGreenBundle n := unitBallNeumannDomain n
    let Γ : Set (EuclideanSpace ℝ (Fin n)) := {x | (-1 / 2 : ℝ) < x i₀} ∩ frontier Ω
    let x_ext : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (-2 : ℝ)
    IsSmoothConnectedDomain Ω ∧ IsGaussGreenBoundaryDomain Ω D ∧ Γ.Nonempty ∧
      (∃ U_Γ : Set (EuclideanSpace ℝ (Fin n)), IsOpen U_Γ ∧ Γ = U_Γ ∩ frontier Ω) ∧
      ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∃ s₁ > 0, ∃ C' > 0, ∀ s ≥ s₁,
        ∀ Φ_end : ℝ,
          (∀ x ∈ closure Ω,
            carlemanPhi (exteriorRadialWeight x_ext) lam β t₀ x (t₀ + δ) ≤ Φ_end) →
        ∀ z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, ContDiff ℝ 2 z →
          (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ frontier Ω, z (x, t) = 0) →
          (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
              ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
                s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) *
              carlemanWeight (exteriorRadialWeight x_ext) lam β t₀ s x t) ≤
            C' * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
                parabolicLinearOp b c z x t ^ 2 *
                carlemanWeight (exteriorRadialWeight x_ext) lam β t₀ s x t) +
              C' * s * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
                  ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
                  carlemanWeight (exteriorRadialWeight x_ext) lam β t₀ s x t ∂D.boundaryMeasure) +
              C' * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
                (carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ)) := by
  obtain ⟨hΩ_conn, hGG, hU_open, hΓ_ne, hΓ_sub, hΓ_meas, hx_ext, hsign⟩ :=
    unitBall_cap_exterior_geometry hn
  refine ⟨hΩ_conn, hGG, hΓ_ne, ⟨_, hU_open, rfl⟩,
    parabolic_carleman_estimate_exteriorCenter hΩ_conn.isSmoothBoundedDomain hGG hΓ_sub hΓ_meas
      hx_ext (Eventually.of_forall hsign) hδ hb_meas hc_meas hb_bd hc_bd⟩

/-- **Conditional H\"older inverse-source stability on the unit ball from a spherical cap.**
In dimension $n \ge 2$, on $\Omega = B(0, 1) \subset \mathbb{R}^n$ with lateral Neumann
observations on $\Gamma = \{x \in \partial B(0, 1) \mid -1/2 < x_0\}$, conditional H\"older source
stability holds under standard Lean axioms on every measurable subdomain $\Omega_0 \subseteq B(0,
1)$ (including $\Omega_0 = B(0, 1)$ touching $\Gamma$). -/
theorem parabolic_inverse_source_holder_stability_unitBall_cap {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {δ t₀ B C₀ M_R r₀ : ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hΩ₀_sub : Ω₀ ⊆ Metric.ball 0 1) (hΩ₀_meas : MeasurableSet Ω₀)
    (hδ : 0 < δ) (hb_meas : Measurable b) (hc_meas : Measurable c)
    (hb_bd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B)
    (hc_bd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ C₀) (hr₀ : 0 < r₀) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
    let D : GaussGreenBundle n := unitBallNeumannDomain n
    let Γ : Set (EuclideanSpace ℝ (Fin n)) := {x | (-1 / 2 : ℝ) < x i₀} ∩ frontier Ω
    ∃ κ ∈ Set.Ioo (0 : ℝ) 1, ∃ C_stab > 0,
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (R_t : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
        (ρ : ℝ → ℝ) (g₀ : EuclideanSpace ℝ (Fin n) → ℝ)
        (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (M D_Γ D₀ : ℝ),
        0 ≤ M → 0 ≤ D_Γ → 0 ≤ D₀ →
        Measurable f → IntegrableOn (fun x ↦ f x ^ 2) Ω volume → Measurable R_t →
        IntervalIntegrable (fun t ↦ ρ t ^ 2) volume (t₀ - δ) (t₀ + δ) →
        (∫ t in (t₀ - δ)..(t₀ + δ), ρ t ^ 2) ≤ M_R ^ 2 →
        (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |R_t (x, t)| ≤ ρ t) →
        Measurable g₀ → IntegrableOn (fun x ↦ g₀ x ^ 2) Ω volume →
        (∫ x in Ω, g₀ x ^ 2) ≤ D₀ ^ 2 → ContDiff ℝ 2 z →
        (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ frontier Ω, z (x, t) = 0) →
        (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), parabolicLinearOp b c z x t = R_t (x, t) * f x) →
        (∀ x ∈ Ω, r₀ * |f x| ≤ |z (x, t₀)| + |g₀ x|) →
        carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ) ≤ M ^ 2 →
        (∫ x in Ω₀, f x ^ 2) ≤ M ^ 2 →
        (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
          ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) ≤ D_Γ ^ 2 →
        Real.sqrt (∫ x in Ω₀, f x ^ 2) ≤ C_stab * M ^ (1 - κ) * (D_Γ + D₀) ^ κ := by
  obtain ⟨hΩ_conn, hGG, _, _, hΓ_sub, hΓ_meas, hx_ext, hsign⟩ :=
    unitBall_cap_exterior_geometry hn
  exact parabolic_inverse_source_holder_stability_exteriorCenter (M_R := M_R)
    hΩ_conn.isSmoothBoundedDomain hGG hΓ_sub hΓ_meas hΩ₀_sub hΩ₀_meas hx_ext
    (Eventually.of_forall hsign) hδ hb_meas hc_meas hb_bd hc_bd hr₀

end UnitBallCapBaseCase

/-! ### Global Fursikov--Imanuvilov Parabolic Carleman Estimate -/

section FursikovImanuvilovGlobal

/-- **Fursikov--Imanuvilov global parabolic Carleman estimate on smooth connected domains**
(Fursikov--Imanuvilov 1996, *Controllability of Evolution Equations*, Lecture Notes Series 34, Seoul
National University, Ch. 1, Lemma 1.1 & Theorem 1.1; Imanuvilov 1995, *Sb. Math.* 186(6), 879--900).

For every dimension $n \ge 1$, smooth bounded connected domain $\Omega \subset \mathbb{R}^n$,
Gauss--Green boundary bundle $D$, nonempty relatively open boundary patch $\Gamma \subseteq
\partial\Omega$, and compact subset $K \subseteq \Omega \cup \Gamma$, constructs
a boundary-adapted $C^4$ Morse weight $d : \mathbb{R}^n \to \mathbb{R}$ with uniform gradient lower
bound $\|\nabla d(x)\| \ge c_d > 0$ on $\overline{\Omega}$, strict positivity $d > 0$ on $\Omega
\cup K$, and Dirichlet boundary vanishing $d = 0$ on $\partial\Omega \setminus \Gamma$
(hence $\langle \nabla d, \nu \rangle \le 0$ on $\partial\Omega \setminus \Gamma$), and derives
the global parabolic Carleman estimate for all strong $H^{2,1}$ homogeneous Dirichlet functions
`IsParabolicStrongH21Dirichlet Ω D (t₀ - δ) (t₀ + δ) z` under standard Lean axioms. -/
theorem fursikov_imanuvilov_global_carleman
    {n : ℕ} (hn : 1 ≤ n)
    {Ω Γ K : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hΩ : IsSmoothConnectedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_ne : Γ.Nonempty)
    (hΓ_open : ∃ U_Γ : Set (EuclideanSpace ℝ (Fin n)), IsOpen U_Γ ∧ Γ = U_Γ ∩ frontier Ω)
    (hK_compact : IsCompact K) (hK_sub : K ⊆ Ω ∪ Γ) :
    ∃ (d : EuclideanSpace ℝ (Fin n) → ℝ) (c_d : ℝ),
      ContDiff ℝ 4 d ∧ 0 < c_d ∧
      (∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖) ∧
      (∀ x ∈ Ω ∪ K, 0 < d x) ∧
      (∀ x ∈ frontier Ω \ Γ, d x = 0) ∧
      ∀ (β δ t₀ : ℝ), 0 < δ →
        ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∃ s₁ > 0, ∃ C₀ > 0, ∀ s ≥ s₁,
          ∀ Φ_end : ℝ, (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x (t₀ + δ) ≤ Φ_end) →
          ∀ z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
            IsParabolicStrongH21Dirichlet Ω D (t₀ - δ) (t₀ + δ) z →
            (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
                ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
                  s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) *
                carlemanWeight d lam β t₀ s x t) ≤
              C₀ * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
                  heatOp z x t ^ 2 * carlemanWeight d lam β t₀ s x t) +
                C₀ * s * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
                    ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
                    carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) +
                C₀ * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
                  (carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ)) := by
  rcases hΓ_open with ⟨U_Γ, hU_Γ_open, rfl⟩
  obtain ⟨d, c_d, hd_cd, hc_d, hgrad_d, hd_pos, hd_zero⟩ :=
    ParabolicInverseSource.exists_fursikov_imanuvilov_morsePhase
      hn hΩ hΓ_ne ⟨U_Γ, hU_Γ_open, rfl⟩ hK_compact hK_sub
  have hΓ_meas : MeasurableSet (U_Γ ∩ frontier Ω) :=
    hU_Γ_open.measurableSet.inter isClosed_frontier.measurableSet
  have hΓ_sign : ∀ᵐ x ∂D.boundaryMeasure, x ∈ frontier Ω \ (U_Γ ∩ frontier Ω) →
      ⟪gradient d x, D.outwardNormal x⟫_ℝ ≤ 0 := by
    filter_upwards [smoothNormalBundle_outwardNormal_ae_eq hΩ.isSmoothBoundedDomain hGG] with
      x hnu hx
    rw [← hnu]
    exact inner_gradient_smoothNormalBundle_nonpos_of_eq_zero hΩ.isSmoothBoundedDomain D
      hx.1 (hd_cd.differentiable (by simp) x) (hd_zero x hx)
      fun y hy ↦ (hd_pos y (Or.inl hy)).le
  exact ⟨d, c_d, hd_cd, hc_d, hgrad_d, hd_pos, hd_zero, fun β δ t₀ hδ ↦
    ParabolicInverseSource.parabolic_carleman_estimate_strongH21 hn hΩ hGG inter_subset_right
      hΓ_meas hd_cd hc_d hgrad_d hΓ_sign hδ⟩

end FursikovImanuvilovGlobal

/-! ### Global Perturbed Carleman, H\"older Stability, and Uniqueness Corollaries -/

section GlobalCarlemanCorollaries

variable {n : ℕ}

private lemma exists_nonneg_bound_on_compact_gc {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) {f : α → ℝ} (hf : Continuous f) :
    ∃ M ≥ 0, ∀ p ∈ K, |f p| ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | h_ne
  · exact ⟨0, le_rfl, fun _ hp ↦ hp.elim⟩
  · obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn h_ne hf.abs.continuousOn
    exact ⟨|f p₀|, abs_nonneg _, fun p hp ↦ hp₀ hp⟩

private lemma integrableOn_sq_mul_weight_gc {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {lam β t₀ s Φ_max : ℝ}
    (hΩ_open : IsOpen Ω) (hd : Continuous d) (hs : 0 ≤ s)
    (hΦ_max : ∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x t₀ ≤ Φ_max)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : Measurable g) (hg_int : IntegrableOn (fun x ↦ g x ^ 2) Ω volume) :
    IntegrableOn (fun x ↦ g x ^ 2 * carlemanWeight d lam β t₀ s x t₀) Ω volume :=
  (hg_int.const_mul (Real.exp (2 * s * Φ_max))).mono'
    ((hg_meas.pow_const 2).mul
      ((continuous_carlemanWeight hd lam β t₀ s).comp
        (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable
    ((ae_restrict_iff' hΩ_open.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (carlemanWeight_pos ..).le)]
      have hw : carlemanWeight d lam β t₀ s x t₀ ≤ Real.exp (2 * s * Φ_max) := by
        rw [carlemanWeight_apply]
        exact Real.exp_le_exp.mpr (by nlinarith [hΦ_max x (subset_closure hx)])
      linarith [mul_le_mul_of_nonneg_left hw (sq_nonneg (g x))]))

private lemma integral_bdry_weight_le_of_strongH21 {Ω Γ : Set (EuclideanSpace ℝ (Fin n))}
    {D : GaussGreenBundle n} {d : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam β δ t₀ s Φ_max : ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hGG : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_sub : Γ ⊆ frontier Ω) (hΓ_meas : MeasurableSet Γ)
    (hd : Continuous d) (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hδ : 0 < δ) (hs : 0 ≤ s)
    (hΦ_max : ∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x t₀ ≤ Φ_max)
    (hz : IsParabolicStrongH21Dirichlet Ω D (t₀ - δ) (t₀ + δ) z) :
    (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
        ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
          carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) ≤
      Real.exp (2 * s * Φ_max) * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
        ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) := by
  obtain ⟨_, _, _, hfin_bd, _, hmeas_ν, _, _⟩ := isGaussGreenBoundaryDomain_iff.mp hGG
  rcases isParabolicStrongH21Dirichlet_iff.mp hz with
    ⟨_, _, hgz_meas, _, _, _, hbdry_int, _, _, _⟩
  have hab : t₀ - δ ≤ t₀ + δ := by linarith
  have hw_cont := continuous_carlemanWeight hd lam β t₀ s
  have hw_le_max : ∀ x ∈ closure Ω, ∀ t : ℝ,
      carlemanWeight d lam β t₀ s x t ≤ Real.exp (2 * s * Φ_max) := fun x hx t ↦ by
    rw [carlemanWeight_apply]
    exact Real.exp_le_exp.mpr (by
      have := (carlemanPhi_le_at_center (d := d) (t₀ := t₀) hlam hβ x t).trans (hΦ_max x hx)
      nlinarith)
  let μ_I := volume.restrict (Ioc (t₀ - δ) (t₀ + δ))
  let μ_Γ := D.boundaryMeasure.restrict Γ
  have : IsFiniteMeasure D.boundaryMeasure := hfin_bd
  have : IsFiniteMeasure μ_Γ := inferInstance
  have : IsFiniteMeasure μ_I := ⟨by simp [μ_I]⟩
  let g₀_fn : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
    ⟪gradient (fun y ↦ z (y, q.1)) q.2, D.outwardNormal q.2⟫_ℝ ^ 2
  let gw_fn : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
    g₀_fn q * carlemanWeight d lam β t₀ s q.2 q.1
  have hg₀_meas : Measurable g₀_fn :=
    (continuous_inner.measurable.comp
      ((hgz_meas.comp measurable_swap).prodMk (hmeas_ν.comp measurable_snd))).pow_const 2
  have hgw_meas : Measurable gw_fn := hg₀_meas.mul (hw_cont.measurable.comp measurable_swap)
  have hg₀_prod : Integrable g₀_fn (μ_I.prod μ_Γ) := by
    have hsub : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ⟪gradient (fun y ↦ z (y, p.2)) p.1, D.outwardNormal p.1⟫_ℝ ^ 2)
        (Γ ×ˢ Ioc (t₀ - δ) (t₀ + δ)) (D.boundaryMeasure.prod volume) :=
      hbdry_int.mono_set (prod_mono hΓ_sub Ioc_subset_Icc_self)
    have hsw := hsub.swap
    rwa [IntegrableOn, ← Measure.prod_restrict] at hsw
  have hgw_prod : Integrable gw_fn (μ_I.prod μ_Γ) := by
    rw [Measure.prod_restrict]
    have hg₀_on : IntegrableOn g₀_fn (Ioc (t₀ - δ) (t₀ + δ) ×ˢ Γ)
        (volume.prod D.boundaryMeasure) := by
      rwa [IntegrableOn, ← Measure.prod_restrict]
    refine (hg₀_on.const_mul (Real.exp (2 * s * Φ_max))).mono' hgw_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' (measurableSet_Ioc.prod hΓ_meas)).mpr
      (Eventually.of_forall fun ⟨t, x⟩ ⟨_, hxΓ⟩ ↦ ?_)
    dsimp only [gw_fn, g₀_fn]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (carlemanWeight_pos ..).le)]
    exact (mul_le_mul_of_nonneg_left (hw_le_max x (frontier_subset_closure (hΓ_sub hxΓ)) t)
      (sq_nonneg _)).trans_eq (mul_comm _ _)
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← MeasureTheory.integral_prod gw_fn hgw_prod,
    ← MeasureTheory.integral_prod g₀_fn hg₀_prod, ← integral_const_mul]
  refine integral_mono_ae hgw_prod (hg₀_prod.const_mul _) ?_
  rw [Measure.prod_restrict]
  refine (ae_restrict_iff' (measurableSet_Ioc.prod hΓ_meas)).mpr
    (Eventually.of_forall fun ⟨t, x⟩ ⟨_, hxΓ⟩ ↦ ?_)
  dsimp only [gw_fn, g₀_fn]
  exact (mul_le_mul_of_nonneg_left
    (hw_le_max x (frontier_subset_closure (hΓ_sub hxΓ)) t) (sq_nonneg _)).trans_eq (mul_comm _ _)

private lemma integral_bulk_source_weight_le_gc {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {lam β δ t₀ s M_R : ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {R_t z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {ρ : ℝ → ℝ}
    (hΩ_open : IsOpen Ω) (hd : Continuous d) (hlam : 0 ≤ lam) (hβ : 0 ≤ β)
    (hδ : 0 < δ) (hs : 0 ≤ s) (hf_meas : Measurable f)
    (hf_w_int : IntegrableOn (fun x ↦ f x ^ 2 * carlemanWeight d lam β t₀ s x t₀) Ω volume)
    (hR_meas : Measurable R_t)
    (hρ_int : IntervalIntegrable (fun t ↦ ρ t ^ 2) volume (t₀ - δ) (t₀ + δ))
    (hρ_bd : (∫ t in (t₀ - δ)..(t₀ + δ), ρ t ^ 2) ≤ M_R ^ 2)
    (hR_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |R_t (x, t)| ≤ ρ t)
    (hpde : ∀ᵐ p ∂(volume.restrict (Ω ×ˢ Ioo (t₀ - δ) (t₀ + δ))),
      parabolicLinearOp b c z p.1 p.2 = R_t p * f p.1) :
    (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
        parabolicLinearOp b c z x t ^ 2 * carlemanWeight d lam β t₀ s x t) ≤
      M_R ^ 2 * (∫ x in Ω, f x ^ 2 * carlemanWeight d lam β t₀ s x t₀) := by
  have hab : t₀ - δ ≤ t₀ + δ := by linarith
  have hw_cont := continuous_carlemanWeight hd lam β t₀ s
  have hw_le_t₀ : ∀ x t, carlemanWeight d lam β t₀ s x t ≤ carlemanWeight d lam β t₀ s x t₀ :=
    fun x t ↦ by
      rw [carlemanWeight_apply, carlemanWeight_apply]
      exact Real.exp_le_exp.mpr
        (by nlinarith [carlemanPhi_le_at_center (d := d) (t₀ := t₀) hlam hβ x t])
  have hpt : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      (R_t (x, t) * f x) ^ 2 * carlemanWeight d lam β t₀ s x t ≤
        ρ t ^ 2 * (f x ^ 2 * carlemanWeight d lam β t₀ s x t₀) := fun x hx t ht ↦ by
    have hR2 : R_t (x, t) ^ 2 ≤ ρ t ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hR_bd x hx t ht) 2
    have h1 : (R_t (x, t) * f x) ^ 2 ≤ ρ t ^ 2 * f x ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hR2 (sq_nonneg _)
    exact (mul_le_mul h1 (hw_le_t₀ x t) (carlemanWeight_pos ..).le (by positivity)).trans_eq
      (mul_assoc _ _ _)
  have hρ_Ioc : IntegrableOn (fun t ↦ ρ t ^ 2) (Ioc (t₀ - δ) (t₀ + δ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hρ_int
  let μ_I := volume.restrict (Ioc (t₀ - δ) (t₀ + δ))
  let μ_Ω := volume.restrict Ω
  have hdom : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ρ q.1 ^ 2 * (f q.2 ^ 2 * carlemanWeight d lam β t₀ s q.2 t₀)) (μ_I.prod μ_Ω) :=
    hρ_Ioc.mul_prod hf_w_int
  let Rf_fn : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
    (R_t (q.2, q.1) * f q.2) ^ 2 * carlemanWeight d lam β t₀ s q.2 q.1
  have hRf_prod : Integrable Rf_fn (μ_I.prod μ_Ω) := by
    rw [Measure.prod_restrict] at hdom ⊢
    refine hdom.mono'
      ((((hR_meas.comp measurable_swap).mul (hf_meas.comp measurable_snd)).pow_const 2).mul
        (hw_cont.measurable.comp measurable_swap)).aestronglyMeasurable
      ((ae_restrict_iff' (measurableSet_Ioc.prod hΩ_open.measurableSet)).mpr
        (Eventually.of_forall fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ by
          dsimp only [Rf_fn]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
            (carlemanWeight_pos d lam β t₀ s x t).le)]
          exact hpt x hx t (Ioc_subset_Icc_self ht)))
  let P_fn : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
    parabolicLinearOp b c z q.2 q.1 ^ 2 * carlemanWeight d lam β t₀ s q.2 q.1
  have hae_P : P_fn =ᵐ[μ_I.prod μ_Ω] Rf_fn := by
    dsimp only [μ_I]; rw [Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm]
    have hpde' : ∀ᵐ p ∂(μ_Ω.prod (volume.restrict (Ioo (t₀ - δ) (t₀ + δ)))),
        parabolicLinearOp b c z p.1 p.2 = R_t p * f p.1 := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [(Measure.measurePreserving_swap
      (μ := volume.restrict (Ioo (t₀ - δ) (t₀ + δ))) (ν := μ_Ω)).quasiMeasurePreserving.ae hpde']
      with ⟨t, x⟩ hq
    dsimp only [P_fn, Rf_fn, Prod.swap_prod_mk] at hq ⊢; rw [hq]
  have hle : (∫ q, Rf_fn q ∂(μ_I.prod μ_Ω)) ≤
      ∫ q, ρ q.1 ^ 2 * (f q.2 ^ 2 * carlemanWeight d lam β t₀ s q.2 t₀) ∂(μ_I.prod μ_Ω) := by
    refine integral_mono_ae hRf_prod hdom ?_; rw [Measure.prod_restrict]
    exact (ae_restrict_iff' (measurableSet_Ioc.prod hΩ_open.measurableSet)).mpr
      (Eventually.of_forall fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ hpt x hx t (Ioc_subset_Icc_self ht))
  rw [intervalIntegral.integral_of_le hab,
    (MeasureTheory.integral_prod P_fn (hRf_prod.congr hae_P.symm)).symm.trans
      (integral_congr_ae hae_P)]
  rw [MeasureTheory.integral_prod _ hdom] at hle
  simp only [integral_const_mul, integral_mul_const] at hle
  rw [← intervalIntegral.integral_of_le hab] at hle
  have hIf_nn : 0 ≤ ∫ x in Ω, f x ^ 2 * carlemanWeight d lam β t₀ s x t₀ :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun x ↦ by
      have := carlemanWeight_pos d lam β t₀ s x t₀; positivity)
  exact hle.trans (mul_le_mul_of_nonneg_right hρ_bd hIf_nn)

private lemma perturbed_pointwise_bound_gc {C₀ s B H P D2 G Z bv cz w : ℝ}
    (hC₀ : 0 < C₀) (hs : 0 < s) (hs_B : 12 * C₀ * B ^ 2 ≤ s) (hD2 : 0 ≤ D2) (hw : 0 ≤ w)
    (hH_eq : H = P + bv + cz) (hbv : bv ^ 2 ≤ B ^ 2 * G ^ 2) :
    C₀ * (H ^ 2 * w) ≤
      3 * C₀ * (P ^ 2 * w) +
        (1 / 4) * (((1 / s) * D2 + s * G ^ 2 + s ^ 3 * Z ^ 2) * w) +
        3 * C₀ * (cz ^ 2 * w) := by
  have h3 : H ^ 2 ≤ 3 * P ^ 2 + 3 * B ^ 2 * G ^ 2 + 3 * cz ^ 2 := by
    rw [hH_eq]
    nlinarith [sq_nonneg (P - bv), sq_nonneg (P - cz), sq_nonneg (bv - cz), hbv]
  have hnn : 0 ≤ (1 / s) * D2 + s ^ 3 * Z ^ 2 := by positivity
  have hcore : C₀ * H ^ 2 ≤ 3 * C₀ * P ^ 2 +
      (1 / 4) * ((1 / s) * D2 + s * G ^ 2 + s ^ 3 * Z ^ 2) + 3 * C₀ * cz ^ 2 := by
    nlinarith [sq_nonneg G]
  calc C₀ * (H ^ 2 * w) = (C₀ * H ^ 2) * w := by ring
    _ ≤ (3 * C₀ * P ^ 2 + (1 / 4) * ((1 / s) * D2 + s * G ^ 2 + s ^ 3 * Z ^ 2) +
          3 * C₀ * cz ^ 2) * w := mul_le_mul_of_nonneg_right hcore hw
    _ = 3 * C₀ * (P ^ 2 * w) + (1 / 4) * (((1 / s) * D2 + s * G ^ 2 + s ^ 3 * Z ^ 2) * w) +
          3 * C₀ * (cz ^ 2 * w) := by ring

private lemma perturbed_integral_absorption_gc
    {C₀ s M_γ K_t Φ_end J IH IP IC IΓ E1 E2 : ℝ}
    (hC₀ : 0 < C₀) (hs : 1 ≤ s)
    (hs_γ : 12 * C₀ * M_γ ^ 2 * (1 + 2 * K_t) ≤ s)
    (hJ_nn : 0 ≤ J) (hIP_nn : 0 ≤ IP) (hIΓ_nn : 0 ≤ IΓ) (hE1_nn : 0 ≤ E1) (hE2_nn : 0 ≤ E2)
    (hcar : J ≤ C₀ * IH + C₀ * s * IΓ +
      C₀ * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) * (E1 + E2))
    (hIH : C₀ * IH ≤ 3 * C₀ * IP + (1 / 4) * J + 3 * C₀ * IC)
    (hIC : IC ≤ M_γ ^ 2 * (((1 + 2 * K_t) / s) * J + Real.exp (2 * s * Φ_end) * E1)) :
    J ≤ (2 * C₀ * (3 + 3 * M_γ ^ 2)) * IP +
      (2 * C₀ * (3 + 3 * M_γ ^ 2)) * s * IΓ +
      (2 * C₀ * (3 + 3 * M_γ ^ 2)) * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) * (E1 + E2) := by
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hIC3 : 3 * C₀ * IC ≤ 3 * C₀ * (M_γ ^ 2 *
      (((1 + 2 * K_t) / s) * J + Real.exp (2 * s * Φ_end) * E1)) :=
    mul_le_mul_of_nonneg_left hIC (by positivity)
  have hcoeff : 3 * C₀ * M_γ ^ 2 * ((1 + 2 * K_t) / s) ≤ 1 / 4 := by
    rw [show 3 * C₀ * M_γ ^ 2 * ((1 + 2 * K_t) / s) =
        (3 * C₀ * M_γ ^ 2 * (1 + 2 * K_t)) / s by ring,
      div_le_div_iff₀ hs_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have h1 := mul_le_mul_of_nonneg_right hcoeff hJ_nn
  have hexp_nn := (Real.exp_pos (2 * s * Φ_end)).le
  have hE_le : E1 ≤ (1 + s ^ 2) * (E1 + E2) := by nlinarith [sq_nonneg s]
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hE_le hexp_nn) (by positivity : 0 ≤ 3 * C₀ * M_γ ^ 2)
  have hhalf : (1 / 2) * J ≤ 3 * C₀ * IP + C₀ * s * IΓ +
      C₀ * (1 + 3 * M_γ ^ 2) * ((1 + s ^ 2) * Real.exp (2 * s * Φ_end) * (E1 + E2)) := by
    linarith
  let C' : ℝ := 2 * C₀ * (3 + 3 * M_γ ^ 2)
  have hc1 : 6 * C₀ ≤ C' := by dsimp [C']; nlinarith [sq_nonneg M_γ]
  have hc2 : 2 * C₀ ≤ C' := by dsimp [C']; nlinarith [sq_nonneg M_γ]
  have hc3 : 2 * C₀ * (1 + 3 * M_γ ^ 2) ≤ C' := by dsimp [C']; nlinarith [sq_nonneg M_γ]
  have hm1 := mul_le_mul_of_nonneg_right hc1 hIP_nn
  have hm2 := mul_le_mul_of_nonneg_right hc2 (mul_nonneg hs_pos.le hIΓ_nn)
  have hm3 := mul_le_mul_of_nonneg_right hc3
    (by positivity : 0 ≤ (1 + s ^ 2) * Real.exp (2 * s * Φ_end) * (E1 + E2))
  dsimp [C'] at hm1 hm2 hm3
  linarith

/-- **Global perturbed parabolic Carleman estimate with $L^2_t L^\infty_x$ zero-order potential.**
Extends `fursikov_imanuvilov_global_carleman` to general second-order parabolic operators
`parabolicLinearOp b c z = ∂_t z - Δz - b · ∇z - c z` on strong $H^{2,1}$ Dirichlet functions,
allowing $L^\infty$ drift $\|b(x, t)\| \le B$ and an $L^2_t L^\infty_x$ zero-order potential $|c(x,
t)| \le \gamma_c(t)$ with $\int_{t_0-\delta}^{t_0+\delta} \gamma_c(t)^2\,dt \le M_\gamma^2$,
absorbed via the strong $H^{2,1}$ uniform slice estimate
`integral_sq_mul_carlemanWeight_slice_le_of_strongH21`. -/
theorem global_parabolic_carleman_estimate_perturbed (hn : 1 ≤ n)
    {Ω Γ K : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hΩ : IsSmoothConnectedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D) (hΓ_ne : Γ.Nonempty)
    (hΓ_open : ∃ U_Γ : Set (EuclideanSpace ℝ (Fin n)), IsOpen U_Γ ∧ Γ = U_Γ ∩ frontier Ω)
    (hK_compact : IsCompact K) (hK_sub : K ⊆ Ω ∪ Γ) :
    ∃ (d : EuclideanSpace ℝ (Fin n) → ℝ) (c_d : ℝ), ContDiff ℝ 4 d ∧ 0 < c_d ∧
      (∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖) ∧ (∀ x ∈ Ω ∪ K, 0 < d x) ∧
      (∀ x ∈ frontier Ω \ Γ, d x = 0) ∧
      ∀ (β δ t₀ B M_γ : ℝ), 0 < δ →
        ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∃ s₁ > 0, ∃ C' > 0, ∀ s ≥ s₁,
          ∀ Φ_end : ℝ, (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x (t₀ + δ) ≤ Φ_end) →
          ∀ (b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
            (c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (γ_c : ℝ → ℝ)
            (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
            Measurable b → Measurable c →
            (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B) →
            IntervalIntegrable (fun t ↦ γ_c t ^ 2) volume (t₀ - δ) (t₀ + δ) →
            (∫ t in (t₀ - δ)..(t₀ + δ), γ_c t ^ 2) ≤ M_γ ^ 2 →
            (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ γ_c t) →
            IsParabolicStrongH21Dirichlet Ω D (t₀ - δ) (t₀ + δ) z →
            (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
                ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
                  s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) *
                carlemanWeight d lam β t₀ s x t) ≤
              C' * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
                  parabolicLinearOp b c z x t ^ 2 * carlemanWeight d lam β t₀ s x t) +
                C' * s * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
                    ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
                    carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) +
                C' * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
                  (carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ)) := by
  obtain ⟨d, c_d, hd, hc_d, hgrad_d, hd_pos, hd_zero, hfi⟩ :=
    fursikov_imanuvilov_global_carleman hn hΩ hGG hΓ_ne hΓ_open hK_compact hK_sub
  refine ⟨d, c_d, hd, hc_d, hgrad_d, hd_pos, hd_zero, fun β δ t₀ B M_γ hδ ↦ ?_⟩
  obtain ⟨lam₀, hlam₀, hlam_all⟩ := hfi β δ t₀ hδ
  refine ⟨lam₀, hlam₀, fun lam hlam ↦ ?_⟩
  obtain ⟨s₀, _, C₀, hC₀_pos, hcar⟩ := hlam_all lam hlam
  obtain ⟨K_t, hK_t, hslice⟩ := integral_sq_mul_carlemanWeight_slice_le_of_strongH21
    (D := D) (lam := lam) (β := β) (t₀ := t₀) hΩ.isOpen hΩ.isBounded hd.continuous hδ
  let s₁ : ℝ := max (max s₀ 1) (max (12 * C₀ * B ^ 2) (12 * C₀ * M_γ ^ 2 * (1 + 2 * K_t)))
  have hs₁_ge1 : 1 ≤ s₁ := (le_max_right _ _).trans (le_max_left _ _)
  let C' : ℝ := 2 * C₀ * (3 + 3 * M_γ ^ 2)
  refine ⟨s₁, lt_of_lt_of_le zero_lt_one hs₁_ge1, C', by positivity,
    fun s hs Φ_end hΦ_end b c γ_c z hb_meas hc_meas hb_bd hγ_int hγ_bd hc_bd hz ↦ ?_⟩
  have hs1 : 1 ≤ s := hs₁_ge1.trans hs
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hab : t₀ - δ ≤ t₀ + δ := by linarith
  have hcar_s := hcar s (((le_max_left _ _).trans (le_max_left _ _)).trans hs) Φ_end hΦ_end z hz
  rcases isParabolicStrongH21Dirichlet_iff.mp hz with
    ⟨hz_meas, hdtz_meas, hgz_meas, hΔz_meas, hslice_int, hbulk_int, _, _, _, _⟩
  have hw_cont := continuous_carlemanWeight hd.continuous lam β t₀ s
  obtain ⟨M_w, _, hMw_bd⟩ := exists_nonneg_bound_on_compact_gc
    (hΩ.isBounded.isCompact_closure.prod isCompact_Icc) hw_cont
  let μ_I := volume.restrict (Ioc (t₀ - δ) (t₀ + δ))
  let μ_Ω := volume.restrict Ω
  have : IsFiniteMeasure μ_Ω := hΩ.isFiniteMeasure_restrict
  have : IsFiniteMeasure μ_I := ⟨by simp [μ_I]⟩
  let L_fn : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
    ((1 / s) * (deriv (fun τ ↦ z (q.2, τ)) q.1 ^ 2 + Δ (fun y ↦ z (y, q.1)) q.2 ^ 2) +
      s * ‖gradient (fun y ↦ z (y, q.1)) q.2‖ ^ 2 + s ^ 3 * z (q.2, q.1) ^ 2) *
      carlemanWeight d lam β t₀ s q.2 q.1
  let H_fn : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
    heatOp z q.2 q.1 ^ 2 * carlemanWeight d lam β t₀ s q.2 q.1
  let B_fn : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
    ⟪b (q.2, q.1), gradient (fun y ↦ z (y, q.1)) q.2⟫_ℝ ^ 2 * carlemanWeight d lam β t₀ s q.2 q.1
  let C_fn : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
    (c (q.2, q.1) * z (q.2, q.1)) ^ 2 * carlemanWeight d lam β t₀ s q.2 q.1
  let P_fn : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
    parabolicLinearOp b c z q.2 q.1 ^ 2 * carlemanWeight d lam β t₀ s q.2 q.1
  have hbulk_sw : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      z (q.2, q.1) ^ 2 + ‖gradient (fun y ↦ z (y, q.1)) q.2‖ ^ 2 +
        deriv (fun τ ↦ z (q.2, τ)) q.1 ^ 2 + Δ (fun y ↦ z (y, q.1)) q.2 ^ 2)
      (μ_I.prod μ_Ω) := by
    have hsub := hbulk_int.mono_set (prod_mono Subset.rfl Ioc_subset_Icc_self)
    have hsw := hsub.swap
    rwa [IntegrableOn, ← Measure.prod_restrict] at hsw
  have hL_meas : Measurable L_fn :=
    ((((measurable_const.mul (((hdtz_meas.comp measurable_swap).pow_const 2).add
      ((hΔz_meas.comp measurable_swap).pow_const 2))).add
      (measurable_const.mul ((hgz_meas.comp measurable_swap).norm.pow_const 2))).add
      (measurable_const.mul ((hz_meas.comp measurable_swap).pow_const 2))).mul
      (hw_cont.measurable.comp measurable_swap))
  have hH_meas : Measurable H_fn := by
    have hh : H_fn = fun q ↦
        (deriv (fun τ ↦ z (q.2, τ)) q.1 - Δ (fun y ↦ z (y, q.1)) q.2) ^ 2 *
          carlemanWeight d lam β t₀ s q.2 q.1 :=
      funext fun q ↦ by dsimp only [H_fn]; rw [heatOp_apply]
    rw [hh]
    exact (((hdtz_meas.comp measurable_swap).sub (hΔz_meas.comp measurable_swap)).pow_const 2).mul
      (hw_cont.measurable.comp measurable_swap)
  have hB_meas : Measurable B_fn :=
    ((continuous_inner.measurable.comp
      ((hb_meas.comp measurable_swap).prodMk (hgz_meas.comp measurable_swap))).pow_const 2).mul
      (hw_cont.measurable.comp measurable_swap)
  have hC_meas : Measurable C_fn :=
    (((hc_meas.comp measurable_swap).mul (hz_meas.comp measurable_swap)).pow_const 2).mul
      (hw_cont.measurable.comp measurable_swap)
  have hP_meas : Measurable P_fn := by
    have hp : P_fn = fun q ↦
        ((deriv (fun τ ↦ z (q.2, τ)) q.1 - Δ (fun y ↦ z (y, q.1)) q.2) -
          ⟪b (q.2, q.1), gradient (fun y ↦ z (y, q.1)) q.2⟫_ℝ -
          c (q.2, q.1) * z (q.2, q.1)) ^ 2 * carlemanWeight d lam β t₀ s q.2 q.1 :=
      funext fun q ↦ by dsimp only [P_fn]; rw [parabolicLinearOp_apply, heatOp_apply]
    rw [hp]
    exact (((((hdtz_meas.comp measurable_swap).sub (hΔz_meas.comp measurable_swap)).sub
      (continuous_inner.measurable.comp
        ((hb_meas.comp measurable_swap).prodMk (hgz_meas.comp measurable_swap)))).sub
      ((hc_meas.comp measurable_swap).mul (hz_meas.comp measurable_swap))).pow_const 2).mul
      (hw_cont.measurable.comp measurable_swap)
  have hL_prod : Integrable L_fn (μ_I.prod μ_Ω) := by
    rw [Measure.prod_restrict] at hbulk_sw ⊢
    refine (hbulk_sw.const_mul ((1 / s + s + s ^ 3) * M_w)).mono' hL_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' (measurableSet_Ioc.prod hΩ.isOpen.measurableSet)).mpr
      (Eventually.of_forall fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ?_)
    have hw_nn := (carlemanWeight_pos d lam β t₀ s x t).le
    have hw_le : carlemanWeight d lam β t₀ s x t ≤ M_w :=
      (le_abs_self _).trans (hMw_bd ⟨x, t⟩ ⟨subset_closure hx, Ioc_subset_Icc_self ht⟩)
    dsimp only [L_fn]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hextra : 0 ≤
        (s + s ^ 3) * (deriv (fun u ↦ z (x, u)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
          (1 / s + s ^ 3) * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 +
          (1 / s + s) * z (x, t) ^ 2 := by positivity
    have hdom_l : (1 / s) * (deriv (fun u ↦ z (x, u)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
          s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2 ≤
        (1 / s + s + s ^ 3) * (z (x, t) ^ 2 + ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 +
          deriv (fun u ↦ z (x, u)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) := by
      linarith only [hextra]
    exact (mul_le_mul hdom_l hw_le hw_nn (by positivity)).trans_eq (by ring)
  have hH_prod : Integrable H_fn (μ_I.prod μ_Ω) := by
    rw [Measure.prod_restrict] at hbulk_sw ⊢
    refine (hbulk_sw.const_mul (2 * M_w)).mono' hH_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' (measurableSet_Ioc.prod hΩ.isOpen.measurableSet)).mpr
      (Eventually.of_forall fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ?_)
    have hw_nn := (carlemanWeight_pos d lam β t₀ s x t).le
    have hw_le : carlemanWeight d lam β t₀ s x t ≤ M_w :=
      (le_abs_self _).trans (hMw_bd ⟨x, t⟩ ⟨subset_closure hx, Ioc_subset_Icc_self ht⟩)
    dsimp only [H_fn]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hw_nn), heatOp_apply]
    have h2 : (deriv (fun τ ↦ z (x, τ)) t - Δ (fun y ↦ z (y, t)) x) ^ 2 ≤
        2 * (z (x, t) ^ 2 + ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 +
          deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) := by
      nlinarith only [sq_nonneg (deriv (fun τ ↦ z (x, τ)) t + Δ (fun y ↦ z (y, t)) x),
        sq_nonneg (z (x, t)), sq_nonneg ‖gradient (fun y ↦ z (y, t)) x‖]
    exact (mul_le_mul h2 hw_le hw_nn (by positivity)).trans_eq (by ring)
  have hB_prod : Integrable B_fn (μ_I.prod μ_Ω) := by
    rw [Measure.prod_restrict] at hbulk_sw ⊢
    refine (hbulk_sw.const_mul (B ^ 2 * M_w)).mono' hB_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' (measurableSet_Ioc.prod hΩ.isOpen.measurableSet)).mpr
      (Eventually.of_forall fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ?_)
    have hw_nn := (carlemanWeight_pos d lam β t₀ s x t).le
    have hw_le : carlemanWeight d lam β t₀ s x t ≤ M_w :=
      (le_abs_self _).trans (hMw_bd ⟨x, t⟩ ⟨subset_closure hx, Ioc_subset_Icc_self ht⟩)
    have h1 : |⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ| ≤
        B * ‖gradient (fun y ↦ z (y, t)) x‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hb_bd x hx t (Ioc_subset_Icc_self ht)) (norm_nonneg _))
    have h2 : ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ ^ 2 ≤
        B ^ 2 * (z (x, t) ^ 2 + ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 +
          deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) := by
      have hsq : ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ ^ 2 ≤
          (B * ‖gradient (fun y ↦ z (y, t)) x‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith only [hsq, sq_nonneg B, sq_nonneg (z (x, t)),
        sq_nonneg (deriv (fun τ ↦ z (x, τ)) t), sq_nonneg (Δ (fun y ↦ z (y, t)) x)]
    dsimp only [B_fn]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hw_nn)]
    exact (mul_le_mul h2 hw_le hw_nn (by positivity)).trans_eq (by ring)
  let J_z : ℝ := ∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω, L_fn (t, x)
  have hJz_nn : 0 ≤ J_z :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ setIntegral_nonneg_of_ae
      (Eventually.of_forall fun x ↦ by
        dsimp only [L_fn]; have := carlemanWeight_pos d lam β t₀ s x t; positivity)
  let U_z : ℝ := ((1 + 2 * K_t) / s) * J_z +
    Real.exp (2 * s * Φ_end) * carlemanSliceEnergy z Ω (t₀ - δ)
  have hUz_nn : 0 ≤ U_z := by
    have := carlemanSliceEnergy_nonneg z Ω (t₀ - δ); positivity
  have hC_slice_int : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      Integrable (fun x ↦ C_fn (t, x)) μ_Ω ∧
      (∫ x, C_fn (t, x) ∂μ_Ω) ≤ γ_c t ^ 2 * U_z := fun t ht ↦ by
    have hzw_int : IntegrableOn (fun x ↦ z (x, t) ^ 2 * carlemanWeight d lam β t₀ s x t)
        Ω volume := by
      refine ((hslice_int t ht).1.mul_const M_w).mono'
        (((hz_meas.comp (measurable_id.prodMk measurable_const)).pow_const 2).mul
          (hw_cont.comp (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable ?_
      refine (ae_restrict_iff' hΩ.isOpen.measurableSet).mpr (Eventually.of_forall fun x hx ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (carlemanWeight_pos ..).le)]
      exact mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hMw_bd ⟨x, t⟩ ⟨subset_closure hx, ht⟩)) (sq_nonneg _)
    have hpt_c : ∀ x ∈ Ω,
        C_fn (t, x) ≤ γ_c t ^ 2 * (z (x, t) ^ 2 * carlemanWeight d lam β t₀ s x t) :=
      fun x hx ↦ by
        dsimp only [C_fn]
        have hc2 : (c (x, t) * z (x, t)) ^ 2 ≤ γ_c t ^ 2 * z (x, t) ^ 2 := by
          rw [mul_pow, ← sq_abs (c (x, t))]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (hc_bd x hx t ht) 2) (sq_nonneg _)
        exact (mul_le_mul_of_nonneg_right hc2 (carlemanWeight_pos d lam β t₀ s x t).le).trans_eq
          (mul_assoc _ _ _)
    have hC_t_int : IntegrableOn (fun x ↦ C_fn (t, x)) Ω volume := by
      refine (hzw_int.const_mul (γ_c t ^ 2)).mono'
        (hC_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      refine (ae_restrict_iff' hΩ.isOpen.measurableSet).mpr (Eventually.of_forall fun x hx ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        dsimp only [C_fn]; exact mul_nonneg (sq_nonneg _) (carlemanWeight_pos ..).le)]
      exact hpt_c x hx
    refine ⟨hC_t_int, ?_⟩
    have hmono := setIntegral_mono_on hC_t_int (hzw_int.const_mul (γ_c t ^ 2))
      hΩ.isOpen.measurableSet hpt_c
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left
      (hslice s hs1 Φ_end hΦ_end z hz t ht) (sq_nonneg (γ_c t)))
  have hγ_Ioc : Integrable (fun t ↦ γ_c t ^ 2) μ_I :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hγ_int
  have hC_prod : Integrable C_fn (μ_I.prod μ_Ω) := by
    rw [integrable_prod_iff hC_meas.aestronglyMeasurable]
    refine ⟨(ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦
      (hC_slice_int t (Ioc_subset_Icc_self ht)).1), ?_⟩
    refine (hγ_Ioc.mul_const U_z).mono'
      hC_meas.aestronglyMeasurable.norm.integral_prod_right' ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦ ?_)
    have hnorm_eq : (∫ x, ‖C_fn (t, x)‖ ∂μ_Ω) = ∫ x, C_fn (t, x) ∂μ_Ω :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [C_fn]
        exact Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (carlemanWeight_pos ..).le))
    rw [Real.norm_eq_abs, hnorm_eq, abs_of_nonneg (integral_nonneg fun x ↦ by
      dsimp only [C_fn]; exact mul_nonneg (sq_nonneg _) (carlemanWeight_pos ..).le)]
    exact (hC_slice_int t (Ioc_subset_Icc_self ht)).2
  have hP_prod : Integrable P_fn (μ_I.prod μ_Ω) := by
    have hsum_int : Integrable (fun q ↦ 3 * H_fn q + 3 * B_fn q + 3 * C_fn q) (μ_I.prod μ_Ω) :=
      ((hH_prod.const_mul 3).add (hB_prod.const_mul 3)).add (hC_prod.const_mul 3)
    rw [Measure.prod_restrict] at hsum_int ⊢
    refine hsum_int.mono' hP_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' (measurableSet_Ioc.prod hΩ.isOpen.measurableSet)).mpr
      (Eventually.of_forall fun ⟨t, x⟩ _ ↦ ?_)
    dsimp only [P_fn, H_fn, B_fn, C_fn]
    have hw_nn := (carlemanWeight_pos d lam β t₀ s x t).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hw_nn), parabolicLinearOp_apply]
    have h3 : (heatOp z x t - ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ -
          c (x, t) * z (x, t)) ^ 2 ≤
        3 * heatOp z x t ^ 2 + 3 * ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ ^ 2 +
          3 * (c (x, t) * z (x, t)) ^ 2 := by
      nlinarith only [sq_nonneg (heatOp z x t + ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ),
        sq_nonneg (heatOp z x t + c (x, t) * z (x, t)),
        sq_nonneg (⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ - c (x, t) * z (x, t))]
    exact (mul_le_mul_of_nonneg_right h3 hw_nn).trans_eq (by ring)
  have hC_int_bd : (∫ q, C_fn q ∂(μ_I.prod μ_Ω)) ≤ M_γ ^ 2 * U_z := by
    rw [MeasureTheory.integral_prod C_fn hC_prod, ← intervalIntegral.integral_of_le hab]
    have hle := intervalIntegral.integral_mono_on hab
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hC_prod.integral_prod_left)
      (hγ_int.mul_const U_z) fun t ht ↦ (hC_slice_int t ht).2
    rw [intervalIntegral.integral_mul_const] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right hγ_bd hUz_nn)
  have hH_le : C₀ * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω, H_fn (t, x)) ≤
      3 * C₀ * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω, P_fn (t, x)) +
        (1 / 4) * J_z + 3 * C₀ * (∫ q, C_fn q ∂(μ_I.prod μ_Ω)) := by
    have hs_B : 12 * C₀ * B ^ 2 ≤ s :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hs
    have hpt_prod : (∫ q, C₀ * H_fn q ∂(μ_I.prod μ_Ω)) ≤
        ∫ q, (3 * C₀ * P_fn q + (1 / 4) * L_fn q + 3 * C₀ * C_fn q) ∂(μ_I.prod μ_Ω) := by
      refine integral_mono_ae (hH_prod.const_mul C₀)
        (((hP_prod.const_mul (3 * C₀)).add (hL_prod.const_mul (1 / 4))).add
          (hC_prod.const_mul (3 * C₀))) ?_
      rw [Measure.prod_restrict]
      refine (ae_restrict_iff' (measurableSet_Ioc.prod hΩ.isOpen.measurableSet)).mpr
        (Eventually.of_forall fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ?_)
      dsimp only [H_fn, P_fn, L_fn, C_fn]
      have hb2 : ⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ ^ 2 ≤
          B ^ 2 * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 := by
        have h1 : |⟪b (x, t), gradient (fun y ↦ z (y, t)) x⟫_ℝ| ≤
            B * ‖gradient (fun y ↦ z (y, t)) x‖ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hb_bd x hx t (Ioc_subset_Icc_self ht)) (norm_nonneg _))
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      exact perturbed_pointwise_bound_gc hC₀_pos hs_pos hs_B
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (carlemanWeight_pos d lam β t₀ s x t).le
        (by rw [parabolicLinearOp_apply]; ring) hb2
    have hPL_int : Integrable (fun q ↦ 3 * C₀ * P_fn q + (1 / 4) * L_fn q) (μ_I.prod μ_Ω) :=
      (hP_prod.const_mul (3 * C₀)).add (hL_prod.const_mul (1 / 4))
    rw [integral_const_mul, integral_add hPL_int (hC_prod.const_mul (3 * C₀)),
      integral_add (hP_prod.const_mul (3 * C₀)) (hL_prod.const_mul (1 / 4)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      MeasureTheory.integral_prod H_fn hH_prod, MeasureTheory.integral_prod P_fn hP_prod,
      MeasureTheory.integral_prod L_fn hL_prod,
      ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le hab] at hpt_prod
    exact hpt_prod
  have hs_γ : 12 * C₀ * M_γ ^ 2 * (1 + 2 * K_t) ≤ s :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hIP_nn : 0 ≤ ∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω, P_fn (t, x) :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ setIntegral_nonneg_of_ae
      (Eventually.of_forall fun x ↦ by
        dsimp only [P_fn]; exact mul_nonneg (sq_nonneg _) (carlemanWeight_pos ..).le)
  have hIΓ_nn : 0 ≤ ∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
      ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
        carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ setIntegral_nonneg_of_ae
      (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (carlemanWeight_pos ..).le)
  exact perturbed_integral_absorption_gc hC₀_pos hs1 hs_γ hJz_nn hIP_nn hIΓ_nn
    (carlemanSliceEnergy_nonneg z Ω (t₀ - δ)) (carlemanSliceEnergy_nonneg z Ω (t₀ + δ))
    hcar_s hH_le hC_int_bd

/-- **Uniform-potential convenience specialization of
`global_parabolic_carleman_estimate_perturbed`.** Specializes
`global_parabolic_carleman_estimate_perturbed` to uniformly bounded zero-order
potentials $|c(x, t)| \le C_0$ on $\Omega \times [t_0 - \delta, t_0 + \delta]$. -/
theorem global_parabolic_carleman_estimate_perturbed_const (hn : 1 ≤ n)
    {Ω Γ K : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hΩ : IsSmoothConnectedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D) (hΓ_ne : Γ.Nonempty)
    (hΓ_open : ∃ U_Γ : Set (EuclideanSpace ℝ (Fin n)), IsOpen U_Γ ∧ Γ = U_Γ ∩ frontier Ω)
    (hK_compact : IsCompact K) (hK_sub : K ⊆ Ω ∪ Γ) :
    ∃ (d : EuclideanSpace ℝ (Fin n) → ℝ) (c_d : ℝ), ContDiff ℝ 4 d ∧ 0 < c_d ∧
      (∀ x ∈ closure Ω, c_d ≤ ‖gradient d x‖) ∧ (∀ x ∈ Ω ∪ K, 0 < d x) ∧
      (∀ x ∈ frontier Ω \ Γ, d x = 0) ∧
      ∀ (β δ t₀ B C_0 : ℝ), 0 < δ →
        ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∃ s₁ > 0, ∃ C' > 0, ∀ s ≥ s₁,
          ∀ Φ_end : ℝ, (∀ x ∈ closure Ω, carlemanPhi d lam β t₀ x (t₀ + δ) ≤ Φ_end) →
          ∀ (b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
            (c z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ), Measurable b → Measurable c →
            (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B) →
            (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ C_0) →
            IsParabolicStrongH21Dirichlet Ω D (t₀ - δ) (t₀ + δ) z →
            (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
                ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
                  s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) *
                carlemanWeight d lam β t₀ s x t) ≤
              C' * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
                  parabolicLinearOp b c z x t ^ 2 * carlemanWeight d lam β t₀ s x t) +
                C' * s * (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
                    ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 *
                    carlemanWeight d lam β t₀ s x t ∂D.boundaryMeasure) +
                C' * (1 + s ^ 2) * Real.exp (2 * s * Φ_end) *
                  (carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ)) := by
  obtain ⟨d, c_d, hd, hc_d, hgrad_d, hd_pos, hd_zero, hpert⟩ :=
    global_parabolic_carleman_estimate_perturbed hn hΩ hGG hΓ_ne hΓ_open hK_compact hK_sub
  refine ⟨d, c_d, hd, hc_d, hgrad_d, hd_pos, hd_zero, fun β δ t₀ B C_0 hδ ↦ ?_⟩
  let C_pos : ℝ := max C_0 0
  let M_γ : ℝ := C_pos * Real.sqrt (2 * δ)
  have hγ_bd : (∫ _ in (t₀ - δ)..(t₀ + δ), C_pos ^ 2) ≤ M_γ ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, show (t₀ + δ) - (t₀ - δ) = 2 * δ by ring]
    dsimp only [M_γ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
  obtain ⟨lam₀, hlam₀, hlam_all⟩ := hpert β δ t₀ B M_γ hδ
  refine ⟨lam₀, hlam₀, fun lam hlam ↦ ?_⟩
  obtain ⟨s₁, hs₁, C', hC', hcar⟩ := hlam_all lam hlam
  exact ⟨s₁, hs₁, C', hC', fun s hs Φ_end hΦ_end b c z hb_m hc_m hb_bd hc_bd hz ↦
    hcar s hs Φ_end hΦ_end b c (fun _ ↦ C_pos) z hb_m hc_m hb_bd intervalIntegrable_const hγ_bd
      (fun x hx t ht ↦ (hc_bd x hx t ht).trans (le_max_left _ _)) hz⟩

private lemma holder_tradeoff_algebra_gc
    {r₀ C_bk C' M_R s Φ_act Φ_mid Φ₀ Φ_max A M D_Γ D₀ J If Iz IΓ Ig E1 E2 : ℝ}
    (hr₀ : 0 < r₀) (hC_bk : 0 < C_bk) (hC' : 0 < C') (hs1 : 1 ≤ s)
    (hs_abs : 4 * C_bk * C' * M_R ^ 2 / r₀ ^ 2 ≤ s)
    (hΦ_act_mid : Φ_act < Φ_mid)
    (hIf_nn : 0 ≤ If) (hIΓ_nn : 0 ≤ IΓ) (hIg_nn : 0 ≤ Ig)
    (hE1_nn : 0 ≤ E1) (hE2_nn : 0 ≤ E2) (hDΓ : 0 ≤ D_Γ) (hD₀ : 0 ≤ D₀)
    (hstep1 : r₀ ^ 2 * If ≤ 2 * Iz + 2 * Real.exp (2 * s * Φ_max) * Ig)
    (hslice_t0 : Iz ≤ Real.exp (2 * s * Φ_act) * E1 + (C_bk / s) * J)
    (hJ_comb : J ≤ C' * (M_R ^ 2 * If) + C' * s * (Real.exp (2 * s * Φ_max) * IΓ) +
      C' * (1 + s ^ 2) * Real.exp (2 * s * Φ_act) * (E1 + E2))
    (hlow : Real.exp (2 * s * Φ₀) * A ^ 2 ≤ If)
    (hIΓ_bd : IΓ ≤ D_Γ ^ 2) (hIg_bd : Ig ≤ D₀ ^ 2) (hSE_bd : E1 + E2 ≤ M ^ 2) :
    A ^ 2 ≤ ((2 / r₀ ^ 2) * (2 + 2 * C_bk * C') * (1 + 1 / (2 * (Φ_mid - Φ_act)))) *
      (Real.exp (2 * s * (Φ_max - Φ₀)) * (D_Γ + D₀) ^ 2 +
        Real.exp (-(2 * s * (Φ₀ - Φ_mid))) * M ^ 2) := by
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  let C_w : ℝ := (2 / r₀ ^ 2) * (2 + 2 * C_bk * C')
  have hCw_pos : 0 < C_w := by positivity
  let C_poly : ℝ := 1 + 1 / (2 * (Φ_mid - Φ_act))
  have hε_pos : 0 < Φ_mid - Φ_act := sub_pos.mpr hΦ_act_mid
  have hCpoly_ge1 : 1 ≤ C_poly := by
    dsimp [C_poly]; linarith [div_pos one_pos (mul_pos two_pos hε_pos)]
  have hIf_bound : If ≤ C_w * (Real.exp (2 * s * Φ_max) * (IΓ + Ig) +
      (1 + s) * Real.exp (2 * s * Φ_act) * (E1 + E2)) := by
    let W_m := Real.exp (2 * s * Φ_max)
    let W_a := Real.exp (2 * s * Φ_act)
    have hcoeff : (2 * C_bk / s) * (C' * M_R ^ 2) ≤ r₀ ^ 2 / 2 := by
      rw [show (2 * C_bk / s) * (C' * M_R ^ 2) = (2 * C_bk * C' * M_R ^ 2) / s by ring,
        div_le_div_iff₀ hs_pos two_pos]
      have h1 := (div_le_iff₀ (sq_pos_of_pos hr₀)).mp hs_abs
      linarith only [h1]
    have hp : (1 + s ^ 2) / s ≤ 1 + s := (div_le_iff₀ hs_pos).mpr (by nlinarith only [hs1])
    have hJ2 : (2 * C_bk / s) * J ≤ (r₀ ^ 2 / 2) * If + 2 * C_bk * C' * (W_m * IΓ) +
        2 * C_bk * C' * ((1 + s) * W_a * (E1 + E2)) := calc
      (2 * C_bk / s) * J ≤ (2 * C_bk / s) * (C' * (M_R ^ 2 * If) + C' * s * (W_m * IΓ) +
            C' * (1 + s ^ 2) * W_a * (E1 + E2)) :=
          mul_le_mul_of_nonneg_left hJ_comb (by positivity)
      _ = ((2 * C_bk / s) * (C' * M_R ^ 2)) * If + 2 * C_bk * C' * (W_m * IΓ) +
            2 * C_bk * C' * ((1 + s ^ 2) / s) * (W_a * (E1 + E2)) := by field_simp
      _ ≤ (r₀ ^ 2 / 2) * If + 2 * C_bk * C' * (W_m * IΓ) +
            2 * C_bk * C' * (1 + s) * (W_a * (E1 + E2)) := by gcongr
      _ = (r₀ ^ 2 / 2) * If + 2 * C_bk * C' * (W_m * IΓ) +
            2 * C_bk * C' * ((1 + s) * W_a * (E1 + E2)) := by ring
    have hE1_le : 2 * (W_a * E1) ≤ 2 * ((1 + s) * W_a * (E1 + E2)) := by
      have h0 : E1 ≤ (1 + s) * (E1 + E2) := by nlinarith only [hs1, hE1_nn, hE2_nn]
      calc 2 * (W_a * E1) = (2 * W_a) * E1 := by ring
        _ ≤ (2 * W_a) * ((1 + s) * (E1 + E2)) := mul_le_mul_of_nonneg_left h0 (by positivity)
        _ = 2 * ((1 + s) * W_a * (E1 + E2)) := by ring
    have hIz2 : 2 * Iz ≤ 2 * (W_a * E1) + (2 * C_bk / s) * J := by
      have h0 := mul_le_mul_of_nonneg_left hslice_t0 zero_le_two
      have h1 : 2 * (W_a * E1 + C_bk / s * J) = 2 * (W_a * E1) + (2 * C_bk / s) * J := by ring
      dsimp only [W_a] at h0 h1 ⊢; linarith only [h0, h1]
    have hK1 : 2 * C_bk * C' * (W_m * IΓ) ≤ (2 + 2 * C_bk * C') * (W_m * IΓ) :=
      mul_le_mul_of_nonneg_right (by linarith only : 2 * C_bk * C' ≤ 2 + 2 * C_bk * C')
        (mul_nonneg (Real.exp_pos (2 * s * Φ_max)).le hIΓ_nn)
    have hK2 : 2 * W_m * Ig ≤ (2 + 2 * C_bk * C') * (W_m * Ig) := by
      have h0 : 2 ≤ 2 + 2 * C_bk * C' := by nlinarith only [hC_bk, hC']
      calc 2 * W_m * Ig = 2 * (W_m * Ig) := by ring
        _ ≤ (2 + 2 * C_bk * C') * (W_m * Ig) :=
          mul_le_mul_of_nonneg_right h0 (mul_nonneg (Real.exp_pos (2 * s * Φ_max)).le hIg_nn)
    have hcomb : (r₀ ^ 2 / 2) * If ≤ (2 + 2 * C_bk * C') *
        (W_m * (IΓ + Ig) + (1 + s) * W_a * (E1 + E2)) := by
      have hr : (2 + 2 * C_bk * C') * (W_m * (IΓ + Ig) + (1 + s) * W_a * (E1 + E2)) =
          (2 + 2 * C_bk * C') * (W_m * IΓ) + (2 + 2 * C_bk * C') * (W_m * Ig) +
            2 * ((1 + s) * W_a * (E1 + E2)) +
            2 * C_bk * C' * ((1 + s) * W_a * (E1 + E2)) := by ring
      have hl : r₀ ^ 2 * If - (r₀ ^ 2 / 2) * If = (r₀ ^ 2 / 2) * If := by ring
      dsimp only [W_m, W_a] at hJ2 hE1_le hIz2 hK1 hK2 hr ⊢
      linarith only [hstep1, hIz2, hJ2, hE1_le, hK1, hK2, hr, hl]
    calc If = (2 / r₀ ^ 2) * ((r₀ ^ 2 / 2) * If) := by field_simp
      _ ≤ (2 / r₀ ^ 2) * ((2 + 2 * C_bk * C') *
            (W_m * (IΓ + Ig) + (1 + s) * W_a * (E1 + E2))) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = C_w * (W_m * (IΓ + Ig) + (1 + s) * W_a * (E1 + E2)) := by dsimp only [C_w]; ring
  have hpoly : (1 + s) * Real.exp (2 * s * Φ_act) ≤ C_poly * Real.exp (2 * s * Φ_mid) := by
    have h1 : 1 + 2 * s * (Φ_mid - Φ_act) ≤ Real.exp (2 * s * (Φ_mid - Φ_act)) := by
      linarith [Real.add_one_le_exp (2 * s * (Φ_mid - Φ_act))]
    have hC1 : 1 + s ≤ C_poly * (1 + 2 * s * (Φ_mid - Φ_act)) := by
      have hrew : C_poly * (1 + 2 * s * (Φ_mid - Φ_act)) =
          1 + s + 1 / (2 * (Φ_mid - Φ_act)) + 2 * s * (Φ_mid - Φ_act) := by
        dsimp only [C_poly]; field_simp; ring
      have : 0 ≤ 1 / (2 * (Φ_mid - Φ_act)) + 2 * s * (Φ_mid - Φ_act) := by positivity
      linarith
    have h2 := hC1.trans
      (mul_le_mul_of_nonneg_left h1 (lt_of_lt_of_le zero_lt_one hCpoly_ge1).le)
    calc (1 + s) * Real.exp (2 * s * Φ_act)
        ≤ C_poly * Real.exp (2 * s * (Φ_mid - Φ_act)) * Real.exp (2 * s * Φ_act) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = C_poly * Real.exp (2 * s * Φ_mid) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hD_term : Real.exp (2 * s * Φ_max) * (IΓ + Ig) ≤
      C_poly * (Real.exp (2 * s * Φ_max) * (D_Γ + D₀) ^ 2) := by
    have hD_sq : IΓ + Ig ≤ (D_Γ + D₀) ^ 2 := by nlinarith
    have ha := mul_le_mul_of_nonneg_left hD_sq (Real.exp_pos (2 * s * Φ_max)).le
    have hb := mul_le_mul_of_nonneg_right hCpoly_ge1
      (mul_nonneg (Real.exp_pos (2 * s * Φ_max)).le (sq_nonneg (D_Γ + D₀)))
    linarith
  have hM_term : (1 + s) * Real.exp (2 * s * Φ_act) * (E1 + E2) ≤
      C_poly * (Real.exp (2 * s * Φ_mid) * M ^ 2) :=
    (mul_le_mul hpoly hSE_bd (add_nonneg hE1_nn hE2_nn)
      (mul_nonneg (lt_of_lt_of_le zero_lt_one hCpoly_ge1).le (Real.exp_pos _).le)).trans_eq
      (mul_assoc _ _ _)
  have htot : Real.exp (2 * s * Φ₀) * A ^ 2 ≤
      (C_w * C_poly) * (Real.exp (2 * s * Φ_max) * (D_Γ + D₀) ^ 2 +
        Real.exp (2 * s * Φ_mid) * M ^ 2) := by
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hD_term hM_term) hCw_pos.le
    linarith
  have hdiv := mul_le_mul_of_nonneg_left htot (Real.exp_pos (-(2 * s * Φ₀))).le
  have hlhs : Real.exp (-(2 * s * Φ₀)) * (Real.exp (2 * s * Φ₀) * A ^ 2) = A ^ 2 := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hrhs1 : Real.exp (-(2 * s * Φ₀)) * Real.exp (2 * s * Φ_max) =
      Real.exp (2 * s * (Φ_max - Φ₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hrhs2 : Real.exp (-(2 * s * Φ₀)) * Real.exp (2 * s * Φ_mid) =
      Real.exp (-(2 * s * (Φ₀ - Φ_mid))) := by
    rw [← Real.exp_add]; congr 1; ring
  calc A ^ 2 = Real.exp (-(2 * s * Φ₀)) * (Real.exp (2 * s * Φ₀) * A ^ 2) := hlhs.symm
    _ ≤ Real.exp (-(2 * s * Φ₀)) * ((C_w * C_poly) *
          (Real.exp (2 * s * Φ_max) * (D_Γ + D₀) ^ 2 +
            Real.exp (2 * s * Φ_mid) * M ^ 2)) := hdiv
    _ = (C_w * C_poly) * (Real.exp (2 * s * (Φ_max - Φ₀)) * (D_Γ + D₀) ^ 2 +
          Real.exp (-(2 * s * (Φ₀ - Φ_mid))) * M ^ 2) := by rw [← hrhs1, ← hrhs2]; ring

/-- **Global conditional H\"older stability for parabolic inverse source problems on smooth
connected domains.** For any smooth bounded connected domain $\Omega \subset \mathbb{R}^n$ ($n \ge
1$), nonempty relatively open lateral observation patch $\Gamma \subseteq \partial\Omega$, and
measurable subdomain $\Omega_0 \subseteq \Omega$ with $\overline{\Omega_0} \subseteq \Omega \cup
\Gamma$ (allowing $\Omega_0$ to touch $\Gamma$), strong $H^{2,1}$ Dirichlet solutions of
$L_{b,c} z = R_t f$ with $L^\infty$ drift and $L^2_t L^\infty_x$ zero-order potential satisfy
$\|f\|_{L^2(\Omega_0)} \le C_{\mathrm{stab}} M^{1 - \kappa} (D_\Gamma + D_0)^\kappa$ with
$\kappa \in (0, 1)$. -/
theorem global_parabolic_inverse_source_holder_stability (hn : 1 ≤ n)
    {Ω Ω₀ Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n} {δ t₀ B M_γ M_R r₀ : ℝ}
    (hΩ : IsSmoothConnectedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D) (hΓ_ne : Γ.Nonempty)
    (hΓ_open : ∃ U_Γ : Set (EuclideanSpace ℝ (Fin n)), IsOpen U_Γ ∧ Γ = U_Γ ∩ frontier Ω)
    (hΩ₀_sub : Ω₀ ⊆ Ω) (hΩ₀_meas : MeasurableSet Ω₀) (hΩ₀_cl : closure Ω₀ ⊆ Ω ∪ Γ)
    (hδ : 0 < δ) (hr₀ : 0 < r₀) :
    ∃ κ ∈ Set.Ioo (0 : ℝ) 1, ∃ C_stab > 0,
      ∀ (b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
        (c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (γ_c : ℝ → ℝ)
        (f : EuclideanSpace ℝ (Fin n) → ℝ) (R_t : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
        (ρ : ℝ → ℝ) (g₀ : EuclideanSpace ℝ (Fin n) → ℝ)
        (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (M D_Γ D₀ : ℝ),
        Measurable b → Measurable c →
        (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B) →
        IntervalIntegrable (fun t ↦ γ_c t ^ 2) volume (t₀ - δ) (t₀ + δ) →
        (∫ t in (t₀ - δ)..(t₀ + δ), γ_c t ^ 2) ≤ M_γ ^ 2 →
        (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ γ_c t) →
        0 ≤ M → 0 ≤ D_Γ → 0 ≤ D₀ →
        Measurable f → IntegrableOn (fun x ↦ f x ^ 2) Ω volume → Measurable R_t →
        IntervalIntegrable (fun t ↦ ρ t ^ 2) volume (t₀ - δ) (t₀ + δ) →
        (∫ t in (t₀ - δ)..(t₀ + δ), ρ t ^ 2) ≤ M_R ^ 2 →
        (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |R_t (x, t)| ≤ ρ t) →
        Measurable g₀ → IntegrableOn (fun x ↦ g₀ x ^ 2) Ω volume → (∫ x in Ω, g₀ x ^ 2) ≤ D₀ ^ 2 →
        IsParabolicStrongH21Dirichlet Ω D (t₀ - δ) (t₀ + δ) z →
        (∀ᵐ p ∂(volume.restrict (Ω ×ˢ Ioo (t₀ - δ) (t₀ + δ))),
          parabolicLinearOp b c z p.1 p.2 = R_t p * f p.1) →
        (∀ x ∈ Ω, r₀ * |f x| ≤ |z (x, t₀)| + |g₀ x|) →
        carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ) ≤ M ^ 2 →
        (∫ x in Ω₀, f x ^ 2) ≤ M ^ 2 →
        (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
          ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) ≤ D_Γ ^ 2 →
        Real.sqrt (∫ x in Ω₀, f x ^ 2) ≤ C_stab * M ^ (1 - κ) * (D_Γ + D₀) ^ κ := by
  rcases hΓ_open with ⟨U_Γ, hU_Γ_open, hΓ_eq⟩
  have hΓ_sub : Γ ⊆ frontier Ω := hΓ_eq ▸ inter_subset_right
  have hΓ_meas : MeasurableSet Γ :=
    hΓ_eq ▸ hU_Γ_open.measurableSet.inter isClosed_frontier.measurableSet
  have hK₀_compact : IsCompact (closure Ω₀) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono hΩ₀_sub)
  obtain ⟨d, _, hd, _, _, hd_pos, _, hpert⟩ :=
    global_parabolic_carleman_estimate_perturbed hn hΩ hGG hΓ_ne ⟨U_Γ, hU_Γ_open, hΓ_eq⟩
      hK₀_compact hΩ₀_cl
  obtain ⟨M_d0, _, hMd0_bd⟩ :=
    exists_nonneg_bound_on_compact_gc hΩ.isBounded.isCompact_closure hd.continuous
  obtain ⟨m_d, hm_d_pos, hm_d_bd⟩ : ∃ m_d > 0, ∀ x ∈ closure Ω₀, m_d ≤ d x := by
    rcases (closure Ω₀).eq_empty_or_nonempty with h_emp | h_ne
    · exact ⟨1, zero_lt_one, fun _ hx ↦ (h_emp ▸ hx).elim⟩
    · obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
        hK₀_compact.exists_isMinOn h_ne hd.continuous.continuousOn
      exact ⟨d x_min, hd_pos x_min (Or.inr hx_min_mem), fun x hx ↦ hx_min hx⟩
  let M_d : ℝ := max M_d0 (m_d + 1)
  have hM_d_gt : m_d < M_d := (lt_add_one m_d).trans_le (le_max_right _ _)
  have hd_le_Md : ∀ x ∈ closure Ω, d x ≤ M_d := fun x hx ↦
    ((le_abs_self _).trans (hMd0_bd x hx)).trans (le_max_left _ _)
  let β : ℝ := (M_d + 1) / δ ^ 2
  have hβ_pos : 0 < β := by positivity
  obtain ⟨lam₀, hlam₀_pos, hlam_all⟩ := hpert β δ t₀ B M_γ hδ
  obtain ⟨s₁, _, C', hC'_pos, hcar⟩ := hlam_all lam₀ le_rfl
  obtain ⟨K_t, hK_t, hslice⟩ := integral_sq_mul_carlemanWeight_slice_le_of_strongH21
    (D := D) (lam := lam₀) (β := β) (t₀ := t₀) hΩ.isOpen hΩ.isBounded hd.continuous hδ
  let C_bk : ℝ := 1 + 2 * K_t
  have hC_bk_pos : 0 < C_bk := by positivity
  let Φ_act : ℝ := Real.exp (-lam₀)
  let Φ_mid : ℝ := Real.exp (-lam₀ / 2)
  let Φ₀ : ℝ := Real.exp (lam₀ * m_d)
  let Φ_max : ℝ := Real.exp (lam₀ * M_d)
  have hΦ_act_end : ∀ x ∈ closure Ω, carlemanPhi d lam₀ β t₀ x (t₀ + δ) ≤ Φ_act := fun x hx ↦ by
    rw [carlemanPhi_apply]
    have h1 : β * (t₀ + δ - t₀) ^ 2 = M_d + 1 := by
      dsimp only [β]; have hδ2 : δ ^ 2 ≠ 0 := (sq_pos_of_pos hδ).ne'
      rw [show t₀ + δ - t₀ = δ by ring]; field_simp
    exact Real.exp_le_exp.mpr (by nlinarith only [hlam₀_pos, h1, hd_le_Md x hx])
  have hΦ₀_low : ∀ x ∈ Ω₀, Φ₀ ≤ carlemanPhi d lam₀ β t₀ x t₀ := fun x hx ↦ by
    rw [carlemanPhi_apply, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero]
    exact Real.exp_le_exp.mpr (by nlinarith only [hlam₀_pos, hm_d_bd x (subset_closure hx)])
  have hΦ_max_up : ∀ x ∈ closure Ω, carlemanPhi d lam₀ β t₀ x t₀ ≤ Φ_max := fun x hx ↦ by
    rw [carlemanPhi_apply, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero]
    exact Real.exp_le_exp.mpr (by nlinarith only [hlam₀_pos, hd_le_Md x hx])
  have hΦ_act_lt_mid : Φ_act < Φ_mid := Real.exp_lt_exp.mpr (by linarith only [hlam₀_pos])
  have hΦ_mid_lt_0 : Φ_mid < Φ₀ := Real.exp_lt_exp.mpr (by nlinarith only [hlam₀_pos, hm_d_pos])
  have hΦ₀_lt_max : Φ₀ < Φ_max := Real.exp_lt_exp.mpr (by nlinarith only [hlam₀_pos, hM_d_gt])
  let α : ℝ := Φ_max - Φ₀
  let γ : ℝ := Φ₀ - Φ_mid
  have hα_pos : 0 < α := sub_pos.mpr hΦ₀_lt_max
  have hγ_pos : 0 < γ := sub_pos.mpr hΦ_mid_lt_0
  let κ : ℝ := γ / (α + γ)
  have hκ_mem : κ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hγ_pos (add_pos hα_pos hγ_pos),
    (div_lt_one (add_pos hα_pos hγ_pos)).mpr (by linarith only [hα_pos])⟩
  let s₂ : ℝ := max s₁ (max 1 (4 * C_bk * C' * M_R ^ 2 / r₀ ^ 2))
  have hs₂_ge1 : 1 ≤ s₂ := (le_max_left _ _).trans (le_max_right _ _)
  let C_tr : ℝ := ((2 / r₀ ^ 2) * (2 + 2 * C_bk * C')) * (1 + 1 / (2 * (Φ_mid - Φ_act)))
  have hCtr_pos : 0 < C_tr :=
    have : 0 < Φ_mid - Φ_act := sub_pos.mpr hΦ_act_lt_mid
    by dsimp only [C_tr]; positivity
  refine ⟨κ, hκ_mem, max (Real.sqrt (2 * C_tr)) (Real.exp (s₂ * γ)),
    lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _),
    fun b c γ_c f R_t ρ g₀ z M D_Γ D₀ hb_meas hc_meas hb_bd hγ_int hγ_bd hc_bd
      hM hDΓ hD₀ hf_meas hf_int hR_meas hρ_int hρ_bd hR_bd
      hg₀_meas hg₀_int hg₀_bd hz hpde hinit hSE_bd hf_M hΓ_bd ↦ ?_⟩
  let A : ℝ := Real.sqrt (∫ x in Ω₀, f x ^ 2)
  have hf₀_nn : 0 ≤ ∫ x in Ω₀, f x ^ 2 :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hAM : A ≤ M := by rw [← Real.sqrt_sq hM]; exact Real.sqrt_le_sqrt hf_M
  have hab : t₀ - δ ≤ t₀ + δ := by linarith only [hδ]
  have ht₀_mem : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith only [hδ], by linarith only [hδ]⟩
  rcases isParabolicStrongH21Dirichlet_iff.mp hz with ⟨hz_meas, _, _, _, hslice_int, _, _, _, _, _⟩
  have htrade : ∀ s ≥ s₂,
      A ^ 2 ≤ C_tr * (Real.exp (2 * s * α) * (D_Γ + D₀) ^ 2 +
        Real.exp (-(2 * s * γ)) * M ^ 2) := fun s hs ↦ by
    have hs1 : 1 ≤ s := hs₂_ge1.trans hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    have hf_w_int := integrableOn_sq_mul_weight_gc hΩ.isOpen hd.continuous hs_pos.le
      hΦ_max_up hf_meas hf_int
    have hg₀_w_int := integrableOn_sq_mul_weight_gc hΩ.isOpen hd.continuous hs_pos.le
      hΦ_max_up hg₀_meas hg₀_int
    have hz_w_int := integrableOn_sq_mul_weight_gc (g := fun x ↦ z (x, t₀))
      hΩ.isOpen hd.continuous hs_pos.le hΦ_max_up
      (hz_meas.comp (measurable_id.prodMk measurable_const)) (hslice_int t₀ ht₀_mem).1
    have hstep1 : r₀ ^ 2 * (∫ x in Ω, f x ^ 2 * carlemanWeight d lam₀ β t₀ s x t₀) ≤
        2 * (∫ x in Ω, z (x, t₀) ^ 2 * carlemanWeight d lam₀ β t₀ s x t₀) +
          2 * Real.exp (2 * s * Φ_max) * (∫ x in Ω, g₀ x ^ 2) := by
      have hmono := setIntegral_mono_on (hf_w_int.const_mul (r₀ ^ 2))
        ((hz_w_int.const_mul 2).add (hg₀_w_int.const_mul 2)) hΩ.isOpen.measurableSet fun x hx ↦ by
        have h1 : (r₀ * |f x|) ^ 2 ≤ (|z (x, t₀)| + |g₀ x|) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hinit x hx) 2
        rw [mul_pow, sq_abs] at h1
        have h2 : r₀ ^ 2 * f x ^ 2 ≤ 2 * z (x, t₀) ^ 2 + 2 * g₀ x ^ 2 := by
          nlinarith only [h1, sq_nonneg (|z (x, t₀)| - |g₀ x|), sq_abs (z (x, t₀)), sq_abs (g₀ x)]
        dsimp only [Pi.add_apply]
        let w₀ := carlemanWeight d lam₀ β t₀ s x t₀
        calc r₀ ^ 2 * (f x ^ 2 * w₀) = (r₀ ^ 2 * f x ^ 2) * w₀ := by ring
          _ ≤ (2 * z (x, t₀) ^ 2 + 2 * g₀ x ^ 2) * w₀ :=
              mul_le_mul_of_nonneg_right h2 (carlemanWeight_pos d lam₀ β t₀ s x t₀).le
          _ = 2 * (z (x, t₀) ^ 2 * w₀) + 2 * (g₀ x ^ 2 * w₀) := by ring
      dsimp only [Pi.add_apply] at hmono
      rw [integral_const_mul, integral_add (hz_w_int.const_mul 2) (hg₀_w_int.const_mul 2),
        integral_const_mul, integral_const_mul] at hmono
      have hg₀_le : (∫ x in Ω, g₀ x ^ 2 * carlemanWeight d lam₀ β t₀ s x t₀) ≤
          Real.exp (2 * s * Φ_max) * (∫ x in Ω, g₀ x ^ 2) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hg₀_w_int (hg₀_int.const_mul _)
          hΩ.isOpen.measurableSet fun x hx ↦ ?_
        have hw : carlemanWeight d lam₀ β t₀ s x t₀ ≤ Real.exp (2 * s * Φ_max) := by
          rw [carlemanWeight_apply]
          exact Real.exp_le_exp.mpr (by nlinarith only [hs_pos, hΦ_max_up x (subset_closure hx)])
        exact (mul_le_mul_of_nonneg_left hw (sq_nonneg (g₀ x))).trans_eq (mul_comm _ _)
      linarith only [hmono, hg₀_le]
    have hbulk_le := integral_bulk_source_weight_le_gc hΩ.isOpen hd.continuous hlam₀_pos.le
      hβ_pos.le hδ hs_pos.le hf_meas hf_w_int hR_meas hρ_int hρ_bd hR_bd hpde
    have hΓ_le := integral_bdry_weight_le_of_strongH21 hGG hΓ_sub hΓ_meas hd.continuous
      hlam₀_pos.le hβ_pos.le hδ hs_pos.le hΦ_max_up hz
    have hcar_s := hcar s ((le_max_left _ _).trans hs) Φ_act hΦ_act_end b c γ_c z
      hb_meas hc_meas hb_bd hγ_int hγ_bd hc_bd hz
    let J := ∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Ω,
      ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
        s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) *
        carlemanWeight d lam₀ β t₀ s x t
    let If := ∫ x in Ω, f x ^ 2 * carlemanWeight d lam₀ β t₀ s x t₀
    let Iz := ∫ x in Ω, z (x, t₀) ^ 2 * carlemanWeight d lam₀ β t₀ s x t₀
    let IΓ := ∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
      ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure
    let Ig := ∫ x in Ω, g₀ x ^ 2
    let E1 := carlemanSliceEnergy z Ω (t₀ - δ)
    let E2 := carlemanSliceEnergy z Ω (t₀ + δ)
    have hIf_nn : 0 ≤ If := setIntegral_nonneg_of_ae (Eventually.of_forall fun x ↦ by
      have := carlemanWeight_pos d lam₀ β t₀ s x t₀; positivity)
    have hIΓ_nn : 0 ≤ IΓ := intervalIntegral.integral_nonneg hab fun _ _ ↦
      setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hIg_nn : 0 ≤ Ig := setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hJ_comb : J ≤ C' * (M_R ^ 2 * If) + C' * s * (Real.exp (2 * s * Φ_max) * IΓ) +
        C' * (1 + s ^ 2) * Real.exp (2 * s * Φ_act) * (E1 + E2) := by
      have h1 := mul_le_mul_of_nonneg_left hbulk_le hC'_pos.le
      have h2 := mul_le_mul_of_nonneg_left hΓ_le (by positivity : 0 ≤ C' * s)
      dsimp only [J, If, IΓ, E1, E2]; linarith only [hcar_s, h1, h2]
    have hslice_t0 : Iz ≤ Real.exp (2 * s * Φ_act) * E1 + (C_bk / s) * J := by
      have hs0 := hslice s hs1 Φ_act hΦ_act_end z hz t₀ ht₀_mem
      dsimp only [Iz, E1, C_bk, J] at hs0 ⊢; linarith only [hs0]
    have hs_abs : 4 * C_bk * C' * M_R ^ 2 / r₀ ^ 2 ≤ s :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hs
    have hlow : Real.exp (2 * s * Φ₀) * A ^ 2 ≤ If := by
      rw [Real.sq_sqrt hf₀_nn]
      have hlow1 : Real.exp (2 * s * Φ₀) * (∫ x in Ω₀, f x ^ 2) ≤
          ∫ x in Ω₀, f x ^ 2 * carlemanWeight d lam₀ β t₀ s x t₀ := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on ((hf_int.mono_set hΩ₀_sub).const_mul _)
          (hf_w_int.mono_set hΩ₀_sub) hΩ₀_meas fun x hx ↦ ?_
        have hle : Real.exp (2 * s * Φ₀) ≤ carlemanWeight d lam₀ β t₀ s x t₀ := by
          rw [carlemanWeight_apply]
          exact Real.exp_le_exp.mpr (by nlinarith only [hs_pos, hΦ₀_low x hx])
        exact (mul_le_mul_of_nonneg_right hle (sq_nonneg (f x))).trans_eq (mul_comm _ (f x ^ 2))
      exact hlow1.trans (setIntegral_mono_set hf_w_int
        (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (carlemanWeight_pos ..).le)
        hΩ₀_sub.eventuallySubset)
    exact holder_tradeoff_algebra_gc hr₀ hC_bk_pos hC'_pos hs1 hs_abs hΦ_act_lt_mid
      hIf_nn hIΓ_nn hIg_nn (carlemanSliceEnergy_nonneg ..) (carlemanSliceEnergy_nonneg ..)
      hDΓ hD₀ hstep1 hslice_t0 hJ_comb hlow hΓ_bd hg₀_bd hSE_bd
  exact conditional_holder_stability_of_exponential_tradeoff (Real.sqrt_nonneg _)
    (add_nonneg hDΓ hD₀) hM hCtr_pos hα_pos hγ_pos hAM htrade

/-- **Global subdomain uniqueness for parabolic inverse source problems
($\overline{\Omega_0} \subseteq \Omega \cup \Gamma$).** Vanishing lateral Neumann data on $\Gamma$
and vanishing slice error $g_0$ imply $\int_{\Omega_0} f(x)^2\,dx = 0$ on every measurable
$\Omega_0 \subseteq \Omega$ with $\overline{\Omega_0} \subseteq \Omega \cup \Gamma$. -/
theorem global_parabolic_inverse_source_uniqueness (hn : 1 ≤ n)
    {Ω Ω₀ Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n} {δ t₀ B M_γ M_R r₀ : ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {γ_c : ℝ → ℝ}
    (hΩ : IsSmoothConnectedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D) (hΓ_ne : Γ.Nonempty)
    (hΓ_open : ∃ U_Γ : Set (EuclideanSpace ℝ (Fin n)), IsOpen U_Γ ∧ Γ = U_Γ ∩ frontier Ω)
    (hΩ₀_sub : Ω₀ ⊆ Ω) (hΩ₀_meas : MeasurableSet Ω₀) (hΩ₀_cl : closure Ω₀ ⊆ Ω ∪ Γ)
    (hδ : 0 < δ) (hb_meas : Measurable b) (hc_meas : Measurable c)
    (hb_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B)
    (hγ_int : IntervalIntegrable (fun t ↦ γ_c t ^ 2) volume (t₀ - δ) (t₀ + δ))
    (hγ_bd : (∫ t in (t₀ - δ)..(t₀ + δ), γ_c t ^ 2) ≤ M_γ ^ 2)
    (hc_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ γ_c t) (hr₀ : 0 < r₀) :
    ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (R_t : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
      (ρ : ℝ → ℝ) (g₀ : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
      Measurable f → IntegrableOn (fun x ↦ f x ^ 2) Ω volume → Measurable R_t →
      IntervalIntegrable (fun t ↦ ρ t ^ 2) volume (t₀ - δ) (t₀ + δ) →
      (∫ t in (t₀ - δ)..(t₀ + δ), ρ t ^ 2) ≤ M_R ^ 2 →
      (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |R_t (x, t)| ≤ ρ t) →
      Measurable g₀ → IntegrableOn (fun x ↦ g₀ x ^ 2) Ω volume → (∫ x in Ω, g₀ x ^ 2) = 0 →
      IsParabolicStrongH21Dirichlet Ω D (t₀ - δ) (t₀ + δ) z →
      (∀ᵐ p ∂(volume.restrict (Ω ×ˢ Ioo (t₀ - δ) (t₀ + δ))),
        parabolicLinearOp b c z p.1 p.2 = R_t p * f p.1) →
      (∀ x ∈ Ω, r₀ * |f x| ≤ |z (x, t₀)| + |g₀ x|) →
      (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
        ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) = 0 →
      (∫ x in Ω₀, f x ^ 2) = 0 := by
  obtain ⟨κ, hκ, _, _, hstab⟩ :=
    global_parabolic_inverse_source_holder_stability (B := B) (M_γ := M_γ) (M_R := M_R)
      hn hΩ hGG hΓ_ne hΓ_open hΩ₀_sub hΩ₀_meas hΩ₀_cl hδ hr₀
  intro f R_t ρ g₀ z hf_m hf_i hR_m hρ_i hρ_b hR_b hg₀_m hg₀_i hg₀_z hz hpde hinit hΓ_z
  let E_tot : ℝ := carlemanSliceEnergy z Ω (t₀ - δ) + carlemanSliceEnergy z Ω (t₀ + δ) +
    ∫ x in Ω₀, f x ^ 2
  have hf₀_nn : 0 ≤ ∫ x in Ω₀, f x ^ 2 := setIntegral_nonneg hΩ₀_meas fun x _ ↦ sq_nonneg (f x)
  have hE_nn : 0 ≤ E_tot := add_nonneg (add_nonneg
    (carlemanSliceEnergy_nonneg z Ω (t₀ - δ)) (carlemanSliceEnergy_nonneg z Ω (t₀ + δ))) hf₀_nn
  let M : ℝ := Real.sqrt E_tot
  have hM_sq : M ^ 2 = E_tot := Real.sq_sqrt hE_nn
  have hle := hstab b c γ_c f R_t ρ g₀ z M 0 0 hb_meas hc_meas hb_bd hγ_int hγ_bd hc_bd
    (Real.sqrt_nonneg _) le_rfl le_rfl
    hf_m hf_i hR_m hρ_i hρ_b hR_b hg₀_m hg₀_i (by linarith only [hg₀_z]) hz hpde hinit
    (by linarith only [hM_sq, hf₀_nn])
    (by linarith only [hM_sq, carlemanSliceEnergy_nonneg z Ω (t₀ - δ),
      carlemanSliceEnergy_nonneg z Ω (t₀ + δ)])
    (by linarith only [hΓ_z])
  rw [add_zero, Real.zero_rpow hκ.1.ne', mul_zero] at hle
  exact (Real.sqrt_eq_zero hf₀_nn).mp (le_antisymm hle (Real.sqrt_nonneg _))

/-- **Full-domain global uniqueness for parabolic inverse source problems on smooth connected
domains.** Exhausting $\Omega$ by interior open sets
$\Omega_k = \{x \in \Omega \mid (k + 1)^{-1} < \mathrm{dist}(x, \Omega^c)\}$ whose closures lie in
$\Omega \subseteq \Omega \cup \Gamma$, vanishing lateral Neumann data on any nonempty relatively
open patch $\Gamma \subseteq \partial\Omega$ implies $\int_\Omega f(x)^2\,dx = 0$ globally on all
of $\Omega$. -/
theorem global_parabolic_inverse_source_uniqueness_full (hn : 1 ≤ n)
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n} {δ t₀ B M_γ M_R r₀ : ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {γ_c : ℝ → ℝ}
    (hΩ : IsSmoothConnectedDomain Ω) (hGG : IsGaussGreenBoundaryDomain Ω D) (hΓ_ne : Γ.Nonempty)
    (hΓ_open : ∃ U_Γ : Set (EuclideanSpace ℝ (Fin n)), IsOpen U_Γ ∧ Γ = U_Γ ∩ frontier Ω)
    (hδ : 0 < δ) (hb_meas : Measurable b) (hc_meas : Measurable c)
    (hb_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖b (x, t)‖ ≤ B)
    (hγ_int : IntervalIntegrable (fun t ↦ γ_c t ^ 2) volume (t₀ - δ) (t₀ + δ))
    (hγ_bd : (∫ t in (t₀ - δ)..(t₀ + δ), γ_c t ^ 2) ≤ M_γ ^ 2)
    (hc_bd : ∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |c (x, t)| ≤ γ_c t) (hr₀ : 0 < r₀) :
    ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (R_t : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
      (ρ : ℝ → ℝ) (g₀ : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
      Measurable f → IntegrableOn (fun x ↦ f x ^ 2) Ω volume → Measurable R_t →
      IntervalIntegrable (fun t ↦ ρ t ^ 2) volume (t₀ - δ) (t₀ + δ) →
      (∫ t in (t₀ - δ)..(t₀ + δ), ρ t ^ 2) ≤ M_R ^ 2 →
      (∀ x ∈ Ω, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), |R_t (x, t)| ≤ ρ t) →
      Measurable g₀ → IntegrableOn (fun x ↦ g₀ x ^ 2) Ω volume → (∫ x in Ω, g₀ x ^ 2) = 0 →
      IsParabolicStrongH21Dirichlet Ω D (t₀ - δ) (t₀ + δ) z →
      (∀ᵐ p ∂(volume.restrict (Ω ×ˢ Ioo (t₀ - δ) (t₀ + δ))),
        parabolicLinearOp b c z p.1 p.2 = R_t p * f p.1) →
      (∀ x ∈ Ω, r₀ * |f x| ≤ |z (x, t₀)| + |g₀ x|) →
      (∫ t in (t₀ - δ)..(t₀ + δ), ∫ x in Γ,
        ⟪gradient (fun y ↦ z (y, t)) x, D.outwardNormal x⟫_ℝ ^ 2 ∂D.boundaryMeasure) = 0 →
      (∫ x in Ω, f x ^ 2) = 0 := by
  intro f R_t ρ g₀ z hf_m hf_i hR_m hρ_i hρ_b hR_b hg₀_m hg₀_i hg₀_z hz hpde hinit hΓ_z
  have hcompl_ne : Ωᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let y : EuclideanSpace ℝ (Fin n) := (max R 0 + 1) • e₀
    refine ⟨y, fun hy ↦ ?_⟩
    have hy_le : ‖y‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hy
    have hy_norm : ‖y‖ = max R 0 + 1 := by
      rw [norm_smul, Real.norm_eq_abs, he₀, mul_one, abs_of_pos (by positivity)]
    linarith [le_max_left R 0]
  let Ωk : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ {x | 1 / ((k : ℝ) + 1) < Metric.infDist x Ωᶜ} ∩ Ω
  have hΩk_open : ∀ k, IsOpen (Ωk k) := fun k ↦
    (isOpen_lt continuous_const (Metric.continuous_infDist_pt Ωᶜ)).inter hΩ.isOpen
  have hΩk_cl : ∀ k, closure (Ωk k) ⊆ Ω := fun k x hx ↦ by
    have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin n) |
        1 / ((k : ℝ) + 1) ≤ Metric.infDist y Ωᶜ} :=
      isClosed_le continuous_const (Metric.continuous_infDist_pt Ωᶜ)
    have hle : 1 / ((k : ℝ) + 1) ≤ Metric.infDist x Ωᶜ :=
      closure_minimal (fun y (hy : y ∈ Ωk k) ↦ Set.mem_ofPred.mpr hy.1.le) hclosed hx
    by_contra hx_not
    have h0 : Metric.infDist x Ωᶜ = 0 := Metric.infDist_zero_of_mem hx_not
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith only [hle, h0, hpos]
  have hΩk_zero : ∀ k, ∀ᵐ x ∂(volume.restrict (Ωk k)), f x ^ 2 = 0 := fun k ↦ by
    have hint0 := global_parabolic_inverse_source_uniqueness (M_R := M_R) hn hΩ hGG hΓ_ne hΓ_open
      inter_subset_right (hΩk_open k).measurableSet ((hΩk_cl k).trans subset_union_left)
      hδ hb_meas hc_meas hb_bd hγ_int hγ_bd hc_bd hr₀
      f R_t ρ g₀ z hf_m hf_i hR_m hρ_i hρ_b hR_b hg₀_m hg₀_i hg₀_z hz hpde hinit hΓ_z
    exact (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (hf_i.mono_set inter_subset_right)).mp hint0
  have hΩ_eq : Ω = ⋃ k : ℕ, Ωk k := by
    apply Set.Subset.antisymm _ (iUnion_subset fun _ ↦ inter_subset_right)
    intro x hx
    have hx_pos : 0 < Metric.infDist x Ωᶜ :=
      (hΩ.isOpen.isClosed_compl.notMem_iff_infDist_pos hcompl_ne).mp (not_not.mpr hx)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx_pos
    exact mem_iUnion.mpr ⟨k, hk, hx⟩
  have hae_union : ∀ᵐ x ∂(volume.restrict Ω), f x ^ 2 = 0 := by
    rw [hΩ_eq, ae_iff,
      Measure.restrict_apply' (MeasurableSet.iUnion fun k ↦ (hΩk_open k).measurableSet)]
    have hsub : {a | ¬f a ^ 2 = 0} ∩ ⋃ k, Ωk k = ⋃ k, ({a | ¬f a ^ 2 = 0} ∩ Ωk k) :=
      inter_iUnion _ _
    rw [hsub]
    refine measure_iUnion_null fun k ↦ ?_
    have hk := hΩk_zero k
    rwa [ae_iff, Measure.restrict_apply' (hΩk_open k).measurableSet] at hk
  exact integral_eq_zero_of_ae hae_union

end GlobalCarlemanCorollaries

end TauCeti.PDE
