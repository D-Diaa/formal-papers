/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hamiltonian.ActionAngle
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Dimension-Indexed Nekhoroshev Steepness and Subspace Restrictions

Finite-dimensional dimension-indexed Nekhoroshev steepness, pointwise subspace steepness,
gradient restriction identities along affine subspaces, equivalence with the max-min sphere
formulation, compatibility with `Dynamics.IsSteepOn`, and positive and negative witnesses,
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Dynamics.IsSteepWithIndicesOn`: dimension-indexed Nekhoroshev steepness on an open ball
  `Metric.ball I₀ R` with dimension-indexed constants $C(m)$ and exponents $\alpha(m)$ for
  $1 \le m < \dim V$.
- `Dynamics.IsSteepAtOnSubspace`: pointwise subspace steepness at a point $I_0$ along a
  nontrivial orthogonal subspace $\Gamma$.
- `Dynamics.degenerateLinearQuad3D`: three-dimensional degenerate linear-plus-quadratic model
  Hamiltonian.

## Main results

- `Dynamics.isSteepWithIndicesOn_def`, `Dynamics.isSteepWithIndicesOn_iff`,
  `Dynamics.isSteepAtOnSubspace_def`, `Dynamics.isSteepAtOnSubspace_iff`,
  `Dynamics.degenerateLinearQuad3D_def`, `Dynamics.degenerateLinearQuad3D_apply`:
  definitional and characterization equations.
- `Dynamics.exists_pos_forall_le_norm_gradient_iff_pos_sInf`,
  `Dynamics.exists_sphere_lt_norm_starProjection_iff_lt_sSup_sInf`,
  `Dynamics.isSteepWithIndicesOn_iff_sSup_sInf`: equivalence between existential sphere bounds
  and the classical $\sup_{\eta \in [0, \xi]} \inf_{\|u\| = \eta}$ formulation via compactness of
  spheres in finite-dimensional subspaces.
- `Dynamics.IsSteepWithIndicesOn.isSteepAtOnSubspace`: restriction from
  `Dynamics.IsSteepWithIndicesOn` to `Dynamics.IsSteepAtOnSubspace`.
- `Dynamics.gradient_restrict_subspace_eq`, `Dynamics.norm_gradient_restrict_subspace_eq`:
  identification of the orthogonal projection $\Pi_\Gamma \nabla h(I + u)$ with the intrinsic
  gradient of the restricted map $x \mapsto h(I + x)$ on $\Gamma$.
- `Dynamics.IsSteepWithIndicesOn.isSteepOn_of_bounds`, `Dynamics.IsSteepWithIndicesOn.isSteepOn`,
  `Dynamics.IsSteepWithIndicesOn.exists_isSteepOn`: bridge to uniform Nekhoroshev steepness
  `Dynamics.IsSteepOn`.
- `Dynamics.isSteepWithIndicesOn_kineticHamiltonian`,
  `Dynamics.not_isSteepAtOnSubspace_degenerateLinearQuad3D`,
  `Dynamics.not_isSteepWithIndicesOn_degenerateLinearQuad3D`,
  `Dynamics.isSteepAtOnSubspace_degenerateLinearQuad3D_zero`: positive and negative witnesses
  for dimension-indexed and pointwise subspace steepness.

## References

- N. N. Nekhoroshev, *An exponential estimate of the time of stability of nearly-integrable
  Hamiltonian systems*, Russian Math. Surveys **32** (1977), no. 6, 1–65.
-/

public section

namespace Dynamics

open Set
open scoped InnerProductSpace

/-! ### Dimension-indexed Nekhoroshev steepness -/

section SteepWithIndices

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Dimension-indexed Nekhoroshev steepness of $h : V \to \mathbb{R}$ on $B(I_0, R)$ with
radial buffer $\delta > 0$, constants $C(m) > 0$, and steepness indices $\alpha(m) \ge 1$ for
$1 \le m < \dim V$: $h$ is $C^2$ on $B(I_0, R + 2\delta)$, $\|\nabla h(I)\| \ge g_0 > 0$
uniformly on $B(I_0, R)$, and for every $I \in B(I_0, R)$, every $m$-dimensional subspace
$\Gamma \subset V$ orthogonal to $\nabla h(I)$, and every $\xi \in (0, \delta]$, there exists a
sphere radius $\eta \in [0, \xi]$ on which $\|\Pi_\Gamma \nabla h(I + u)\| > C(m) \xi^{\alpha(m)}$
for all $u \in \Gamma$ with $\|u\| = \eta$. -/
@[expose] def IsSteepWithIndicesOn (h : V → ℝ) (I₀ : V) (R δ : ℝ) (C α : ℕ → ℝ) : Prop :=
  0 < R ∧ 0 < δ ∧
    ContDiffOn ℝ 2 h (Metric.ball I₀ (R + 2 * δ)) ∧
    (∀ m : ℕ, 1 ≤ m → m < Module.finrank ℝ V → 0 < C m ∧ 1 ≤ α m) ∧
    (∃ g₀ > 0, ∀ I ∈ Metric.ball I₀ R, g₀ ≤ ‖gradient h I‖) ∧
    ∀ I ∈ Metric.ball I₀ R, ∀ (m : ℕ), 1 ≤ m → m < Module.finrank ℝ V →
      ∀ (Γ : Submodule ℝ V), Module.finrank ℝ Γ = m →
        (∀ u ∈ Γ, ⟪gradient h I, u⟫_ℝ = 0) →
        ∀ ξ ∈ Set.Ioc 0 δ, ∃ η ∈ Set.Icc 0 ξ,
          ∀ u ∈ Γ, ‖u‖ = η → C m * ξ ^ (α m) < ‖Γ.starProjection (gradient h (I + u))‖

/-- Definitional equation for `Dynamics.IsSteepWithIndicesOn`. -/
theorem isSteepWithIndicesOn_def (h : V → ℝ) (I₀ : V) (R δ : ℝ) (C α : ℕ → ℝ) :
    IsSteepWithIndicesOn h I₀ R δ C α =
      (0 < R ∧ 0 < δ ∧
        ContDiffOn ℝ 2 h (Metric.ball I₀ (R + 2 * δ)) ∧
        (∀ m : ℕ, 1 ≤ m → m < Module.finrank ℝ V → 0 < C m ∧ 1 ≤ α m) ∧
        (∃ g₀ > 0, ∀ I ∈ Metric.ball I₀ R, g₀ ≤ ‖gradient h I‖) ∧
        ∀ I ∈ Metric.ball I₀ R, ∀ (m : ℕ), 1 ≤ m → m < Module.finrank ℝ V →
          ∀ (Γ : Submodule ℝ V), Module.finrank ℝ Γ = m →
            (∀ u ∈ Γ, ⟪gradient h I, u⟫_ℝ = 0) →
            ∀ ξ ∈ Set.Ioc 0 δ, ∃ η ∈ Set.Icc 0 ξ,
              ∀ u ∈ Γ, ‖u‖ = η → C m * ξ ^ (α m) < ‖Γ.starProjection (gradient h (I + u))‖) := by
  rfl

/-- Characterization of `Dynamics.IsSteepWithIndicesOn`. -/
theorem isSteepWithIndicesOn_iff {h : V → ℝ} {I₀ : V} {R δ : ℝ} {C α : ℕ → ℝ} :
    IsSteepWithIndicesOn h I₀ R δ C α ↔
      0 < R ∧ 0 < δ ∧
        ContDiffOn ℝ 2 h (Metric.ball I₀ (R + 2 * δ)) ∧
        (∀ m : ℕ, 1 ≤ m → m < Module.finrank ℝ V → 0 < C m ∧ 1 ≤ α m) ∧
        (∃ g₀ > 0, ∀ I ∈ Metric.ball I₀ R, g₀ ≤ ‖gradient h I‖) ∧
        ∀ I ∈ Metric.ball I₀ R, ∀ (m : ℕ), 1 ≤ m → m < Module.finrank ℝ V →
          ∀ (Γ : Submodule ℝ V), Module.finrank ℝ Γ = m →
            (∀ u ∈ Γ, ⟪gradient h I, u⟫_ℝ = 0) →
            ∀ ξ ∈ Set.Ioc 0 δ, ∃ η ∈ Set.Icc 0 ξ,
              ∀ u ∈ Γ, ‖u‖ = η → C m * ξ ^ (α m) < ‖Γ.starProjection (gradient h (I + u))‖ := by
  rfl

end SteepWithIndices

section Equivalences

/-- Uniform positive lower bound on $\|\nabla h\|$ over a nonempty ball $B(I_0, R)$ ($R > 0$) is
equivalent to positivity of the infimum $\inf_{I \in B(I_0, R)} \|\nabla h(I)\|$. -/
theorem exists_pos_forall_le_norm_gradient_iff_pos_sInf {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] (h : V → ℝ) {I₀ : V}
    {R : ℝ} (hR : 0 < R) :
    (∃ g₀ > 0, ∀ I ∈ Metric.ball I₀ R, g₀ ≤ ‖gradient h I‖) ↔
      0 < sInf ((fun I ↦ ‖gradient h I‖) '' Metric.ball I₀ R) := by
  let S : Set ℝ := (fun I ↦ ‖gradient h I‖) '' Metric.ball I₀ R
  have hne : S.Nonempty := ⟨‖gradient h I₀‖, I₀, Metric.mem_ball_self hR, rfl⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨I, _, rfl⟩; exact norm_nonneg _⟩
  constructor
  · rintro ⟨g₀, hg₀, hle⟩
    refine lt_of_lt_of_le hg₀ (le_csInf hne ?_)
    rintro _ ⟨I, hI, rfl⟩
    exact hle I hI
  · intro hs
    refine ⟨sInf S, hs, fun I hI ↦ csInf_le hbdd ⟨I, hI, rfl⟩⟩

private lemma exists_mem_submodule_norm_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Γ : Submodule ℝ V)
    (hΓ : 1 ≤ Module.finrank ℝ Γ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ u ∈ Γ, ‖u‖ = η := by
  have hpos : 0 < Module.finrank ℝ Γ := hΓ
  have hnt : Nontrivial Γ := Module.finrank_pos_iff.mp hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : Γ)
  have hv_ne : (v : V) ≠ 0 := fun h0 ↦ hv (Subtype.ext h0)
  have hv_pos : 0 < ‖(v : V)‖ := norm_pos_iff.mpr hv_ne
  refine ⟨(η / ‖(v : V)‖) • (v : V), Γ.smul_mem _ v.2, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hη hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']

private lemma isCompact_submodule_sphere {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Γ : Submodule ℝ V) (η : ℝ) :
    IsCompact {u : V | u ∈ Γ ∧ ‖u‖ = η} := by
  have heq : {u : V | u ∈ Γ ∧ ‖u‖ = η} = Metric.sphere (0 : V) η ∩ (Γ : Set V) := by
    ext u
    simp [and_comm]
  rw [heq]
  exact (isCompact_sphere (0 : V) η).inter_right Γ.isClosed_of_finiteDimensional

private lemma continuousOn_gradient_of_contDiffOn_ball {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {h : V → ℝ} {I₀ I : V} {R δ ξ : ℝ}
    (hδ : 0 < δ) (hI : I ∈ Metric.ball I₀ R) (hξ : ξ ≤ δ)
    (hcont : ContDiffOn ℝ 2 h (Metric.ball I₀ (R + 2 * δ))) :
    ContinuousOn (gradient h) (Metric.closedBall I ξ) := by
  intro y hy
  have hy_ball : y ∈ Metric.ball I₀ (R + 2 * δ) := by
    rw [Metric.mem_ball]
    have hyI : dist y I ≤ ξ := Metric.mem_closedBall.mp hy
    have hI0 : dist I I₀ < R := Metric.mem_ball.mp hI
    linarith [dist_triangle y I I₀]
  have hca : ContDiffAt ℝ 2 h y := hcont.contDiffAt (Metric.isOpen_ball.mem_nhds hy_ball)
  have hgrad : ContDiffAt ℝ 0 (gradient h) y :=
    hca.gradient_right (m := 0) (by norm_num)
  exact hgrad.continuousAt.continuousWithinAt

/-- Equivalence between finding a sphere radius $\eta \in [0, \xi]$ where
$\|\Pi_\Gamma \nabla h(I + u)\| > a$ for all $u \in \Gamma$ with $\|u\| = \eta$ and the strict
max-min inequality $a < \sup_{\eta \in [0, \xi]} \inf_{u \in \Gamma, \|u\| = \eta}
\|\Pi_\Gamma \nabla h(I + u)\|$ when $1 \le \dim \Gamma$, $\xi > 0$, and $\nabla h$ is
continuous on $\overline{B}(I, \xi)$. -/
theorem exists_sphere_lt_norm_starProjection_iff_lt_sSup_sInf {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Γ : Submodule ℝ V) (hΓ : 1 ≤ Module.finrank ℝ Γ) {h : V → ℝ} {I : V} {ξ : ℝ}
    (hξ : 0 < ξ) (hcont : ContinuousOn (gradient h) (Metric.closedBall I ξ)) (a : ℝ) :
    (∃ η ∈ Set.Icc 0 ξ, ∀ u ∈ Γ, ‖u‖ = η →
        a < ‖Γ.starProjection (gradient h (I + u))‖) ↔
      a < sSup ((fun η ↦ sInf ((fun u ↦ ‖Γ.starProjection (gradient h (I + u))‖) ''
        {u : V | u ∈ Γ ∧ ‖u‖ = η})) '' Set.Icc 0 ξ) := by
  let φ : V → ℝ := fun u ↦ ‖Γ.starProjection (gradient h (I + u))‖
  let S : ℝ → Set V := fun η ↦ {u : V | u ∈ Γ ∧ ‖u‖ = η}
  let f : ℝ → ℝ := fun η ↦ sInf (φ '' S η)
  have hφ_cont : ContinuousOn φ (Metric.closedBall (0 : V) ξ) := by
    have hadd : ContinuousOn (fun u : V ↦ I + u) (Metric.closedBall (0 : V) ξ) :=
      (continuous_const.add continuous_id).continuousOn
    have hmaps : Set.MapsTo (fun u : V ↦ I + u) (Metric.closedBall (0 : V) ξ)
        (Metric.closedBall I ξ) := fun u hu ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    exact continuous_norm.comp_continuousOn
      (Γ.starProjection.continuous.comp_continuousOn (hcont.comp hadd hmaps))
  have hS_ne : ∀ {η : ℝ}, 0 ≤ η → (S η).Nonempty := fun hη ↦
    exists_mem_submodule_norm_eq Γ hΓ hη
  have hφ_bddBelow : ∀ η : ℝ, BddBelow (φ '' S η) := fun η ↦
    ⟨0, by rintro _ ⟨u, _, rfl⟩; exact norm_nonneg _⟩
  have hmax : ∃ u_max ∈ Metric.closedBall (0 : V) ξ,
      ∀ u ∈ Metric.closedBall (0 : V) ξ, φ u ≤ φ u_max :=
    (isCompact_closedBall (0 : V) ξ).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hξ.le⟩ hφ_cont
  rcases hmax with ⟨u_max, _, hu_max⟩
  have hbddAbove : BddAbove (f '' Set.Icc 0 ξ) := by
    refine ⟨φ u_max, ?_⟩
    rintro _ ⟨η, hη, rfl⟩
    obtain ⟨u₀, hu₀⟩ := hS_ne hη.1
    have hu₀_cb : u₀ ∈ Metric.closedBall (0 : V) ξ := by
      rw [Metric.mem_closedBall, dist_zero_right, hu₀.2]; exact hη.2
    exact (csInf_le (hφ_bddBelow η) ⟨u₀, hu₀, rfl⟩).trans (hu_max u₀ hu₀_cb)
  have hf_ne : (f '' Set.Icc 0 ξ).Nonempty := ⟨f 0, 0, ⟨le_rfl, hξ.le⟩, rfl⟩
  constructor
  · rintro ⟨η, hη, hgt⟩
    have hS_sub : S η ⊆ Metric.closedBall (0 : V) ξ := fun u hu ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, hu.2]; exact hη.2
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_submodule_sphere Γ η).exists_isMinOn
      (hS_ne hη.1) (hφ_cont.mono hS_sub)
    have hle_f : φ u₀ ≤ f η := by
      refine le_csInf ⟨φ u₀, u₀, hu₀_mem, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hu₀_min hu
    have ha_lt_f : a < f η := lt_of_lt_of_le (hgt u₀ hu₀_mem.1 hu₀_mem.2) hle_f
    exact lt_of_lt_of_le ha_lt_f (le_csSup hbddAbove ⟨η, hη, rfl⟩)
  · intro hsup
    obtain ⟨y, ⟨η, hη, rfl⟩, ha_lt⟩ := (lt_csSup_iff hbddAbove hf_ne).mp hsup
    refine ⟨η, hη, fun u huΓ hunorm ↦ ?_⟩
    exact lt_of_lt_of_le ha_lt (csInf_le (hφ_bddBelow η) ⟨u, ⟨huΓ, hunorm⟩, rfl⟩)

/-- Equivalence between `Dynamics.IsSteepWithIndicesOn` and the $\sup$–$\inf$ formulation of
dimension-indexed Nekhoroshev steepness. -/
theorem isSteepWithIndicesOn_iff_sSup_sInf {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (h : V → ℝ) (I₀ : V) (R δ : ℝ)
    (C α : ℕ → ℝ) :
    IsSteepWithIndicesOn h I₀ R δ C α ↔
      0 < R ∧ 0 < δ ∧
      ContDiffOn ℝ 2 h (Metric.ball I₀ (R + 2 * δ)) ∧
      (∀ m : ℕ, 1 ≤ m → m < Module.finrank ℝ V → 0 < C m ∧ 1 ≤ α m) ∧
      0 < sInf ((fun I ↦ ‖gradient h I‖) '' Metric.ball I₀ R) ∧
      ∀ I ∈ Metric.ball I₀ R, ∀ (m : ℕ), 1 ≤ m → m < Module.finrank ℝ V →
        ∀ (Γ : Submodule ℝ V), Module.finrank ℝ Γ = m →
          (∀ u ∈ Γ, ⟪gradient h I, u⟫_ℝ = 0) →
          ∀ ξ ∈ Set.Ioc 0 δ,
            C m * ξ ^ (α m) < sSup ((fun η ↦ sInf ((fun u ↦
              ‖Γ.starProjection (gradient h (I + u))‖) ''
                {u : V | u ∈ Γ ∧ ‖u‖ = η})) '' Set.Icc 0 ξ) := by
  rw [isSteepWithIndicesOn_iff]
  constructor
  · rintro ⟨hR, hδ, hcont, hCα, hg₀, hsteep⟩
    refine ⟨hR, hδ, hcont, hCα,
      (exists_pos_forall_le_norm_gradient_iff_pos_sInf h hR).mp hg₀, ?_⟩
    intro I hI m hm hmn Γ hΓ horth ξ hξ
    have hcont_grad : ContinuousOn (gradient h) (Metric.closedBall I ξ) :=
      continuousOn_gradient_of_contDiffOn_ball hδ hI hξ.2 hcont
    exact (exists_sphere_lt_norm_starProjection_iff_lt_sSup_sInf Γ (hΓ ▸ hm) hξ.1
      hcont_grad (C m * ξ ^ (α m))).mp (hsteep I hI m hm hmn Γ hΓ horth ξ hξ)
  · rintro ⟨hR, hδ, hcont, hCα, hsInf, hsteep⟩
    refine ⟨hR, hδ, hcont, hCα,
      (exists_pos_forall_le_norm_gradient_iff_pos_sInf h hR).mpr hsInf, ?_⟩
    intro I hI m hm hmn Γ hΓ horth ξ hξ
    have hcont_grad : ContinuousOn (gradient h) (Metric.closedBall I ξ) :=
      continuousOn_gradient_of_contDiffOn_ball hδ hI hξ.2 hcont
    exact (exists_sphere_lt_norm_starProjection_iff_lt_sSup_sInf Γ (hΓ ▸ hm) hξ.1
      hcont_grad (C m * ξ ^ (α m))).mpr (hsteep I hI m hm hmn Γ hΓ horth ξ hξ)

end Equivalences

/-! ### Pointwise subspace steepness -/

section SubspaceSteepness

/-- Pointwise steepness of $h : V \to \mathbb{R}$ at $I_0 \in V$ along a nontrivial subspace
$\Gamma \subseteq V$ with parameters $(C, \delta, \alpha)$: $C, \delta > 0$, $\alpha \ge 1$,
$\Gamma \ne \{0\}$, $\nabla h(I_0) \ne 0$, $\Gamma \perp \nabla h(I_0)$, $h$ is $C^2$ on
$B(I_0, 2\delta)$, and for every $\xi \in (0, \delta]$ there is $\eta \in [0, \xi]$ such that
$\|\Pi_\Gamma \nabla h(I_0 + u)\| > C \xi^\alpha$ for all $u \in \Gamma$ with $\|u\| = \eta$. -/
@[expose] def IsSteepAtOnSubspace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (h : V → ℝ) (I₀ : V) (Γ : Submodule ℝ V)
    [Γ.HasOrthogonalProjection] (C δ α : ℝ) : Prop :=
  0 < C ∧ 0 < δ ∧ 1 ≤ α ∧ Γ ≠ ⊥ ∧ gradient h I₀ ≠ 0 ∧
    (∀ u ∈ Γ, ⟪gradient h I₀, u⟫_ℝ = 0) ∧
    ContDiffOn ℝ 2 h (Metric.ball I₀ (2 * δ)) ∧
    ∀ ξ ∈ Set.Ioc 0 δ, ∃ η ∈ Set.Icc 0 ξ, ∀ u ∈ Γ, ‖u‖ = η →
      C * ξ ^ α < ‖Γ.starProjection (gradient h (I₀ + u))‖

/-- Definitional equation for `Dynamics.IsSteepAtOnSubspace`. -/
theorem isSteepAtOnSubspace_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (h : V → ℝ) (I₀ : V) (Γ : Submodule ℝ V)
    [Γ.HasOrthogonalProjection] (C δ α : ℝ) :
    IsSteepAtOnSubspace h I₀ Γ C δ α =
      (0 < C ∧ 0 < δ ∧ 1 ≤ α ∧ Γ ≠ ⊥ ∧ gradient h I₀ ≠ 0 ∧
        (∀ u ∈ Γ, ⟪gradient h I₀, u⟫_ℝ = 0) ∧
        ContDiffOn ℝ 2 h (Metric.ball I₀ (2 * δ)) ∧
        ∀ ξ ∈ Set.Ioc 0 δ, ∃ η ∈ Set.Icc 0 ξ, ∀ u ∈ Γ, ‖u‖ = η →
          C * ξ ^ α < ‖Γ.starProjection (gradient h (I₀ + u))‖) := by
  rfl

/-- Characterization of `Dynamics.IsSteepAtOnSubspace`. -/
theorem isSteepAtOnSubspace_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {h : V → ℝ} {I₀ : V} {Γ : Submodule ℝ V}
    [Γ.HasOrthogonalProjection] {C δ α : ℝ} :
    IsSteepAtOnSubspace h I₀ Γ C δ α ↔
      0 < C ∧ 0 < δ ∧ 1 ≤ α ∧ Γ ≠ ⊥ ∧ gradient h I₀ ≠ 0 ∧
        (∀ u ∈ Γ, ⟪gradient h I₀, u⟫_ℝ = 0) ∧
        ContDiffOn ℝ 2 h (Metric.ball I₀ (2 * δ)) ∧
        ∀ ξ ∈ Set.Ioc 0 δ, ∃ η ∈ Set.Icc 0 ξ, ∀ u ∈ Γ, ‖u‖ = η →
          C * ξ ^ α < ‖Γ.starProjection (gradient h (I₀ + u))‖ := by
  rfl

/-- Restriction of dimension-indexed steepness on $B(I_0, R)$ to pointwise subspace steepness at
any point $I \in B(I_0, R)$ and any subspace $\Gamma \perp \nabla h(I)$ with
$1 \le \dim \Gamma < \dim V$. -/
theorem IsSteepWithIndicesOn.isSteepAtOnSubspace {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {h : V → ℝ} {I₀ I : V} {R δ : ℝ}
    {C α : ℕ → ℝ} (hs : IsSteepWithIndicesOn h I₀ R δ C α) (hI : I ∈ Metric.ball I₀ R)
    (Γ : Submodule ℝ V) (hΓ_ge : 1 ≤ Module.finrank ℝ Γ)
    (hΓ_lt : Module.finrank ℝ Γ < Module.finrank ℝ V)
    (horth : ∀ u ∈ Γ, ⟪gradient h I, u⟫_ℝ = 0) :
    IsSteepAtOnSubspace h I Γ (C (Module.finrank ℝ Γ)) δ (α (Module.finrank ℝ Γ)) := by
  rcases (isSteepWithIndicesOn_iff.mp hs) with ⟨_, hδ, hcont, hCα, ⟨g₀, hg₀, hgrad⟩, hsteep⟩
  obtain ⟨hCm, hαm⟩ := hCα (Module.finrank ℝ Γ) hΓ_ge hΓ_lt
  have hΓ_pos : 0 < Module.finrank ℝ Γ := hΓ_ge
  have hΓ_ne : Γ ≠ ⊥ :=
    Submodule.nontrivial_iff_ne_bot.mp (Module.finrank_pos_iff.mp hΓ_pos)
  have hgrad_ne : gradient h I ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le hg₀ (hgrad I hI))
  have hsub : Metric.ball I (2 * δ) ⊆ Metric.ball I₀ (R + 2 * δ) := fun y hy ↦ by
    rw [Metric.mem_ball] at hy ⊢
    have hI0 : dist I I₀ < R := Metric.mem_ball.mp hI
    linarith [dist_triangle y I I₀]
  exact isSteepAtOnSubspace_iff.mpr ⟨hCm, hδ, hαm, hΓ_ne, hgrad_ne, horth, hcont.mono hsub,
    hsteep I hI (Module.finrank ℝ Γ) hΓ_ge hΓ_lt Γ rfl horth⟩

end SubspaceSteepness

/-! ### Gradient restriction along subspaces -/

section GradientRestrict

/-- The orthogonal projection of $\nabla h(I + u)$ onto a finite-dimensional subspace $\Gamma$
coincides with the intrinsic gradient of the affine restriction $x \mapsto h(I + x)$ on $\Gamma$
whenever $h$ is differentiable at $I + u$. -/
theorem gradient_restrict_subspace_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Γ : Submodule ℝ V)
    (h : V → ℝ) (I : V) (u : Γ) (hd : DifferentiableAt ℝ h (I + (u : V))) :
    Γ.starProjection (gradient h (I + (u : V))) =
      ((gradient (fun x : Γ ↦ h (I + (x : V))) u : Γ) : V) := by
  let g : Γ → ℝ := fun x ↦ h (I + (x : V))
  let p : Γ := ⟨Γ.starProjection (gradient h (I + (u : V))), Submodule.starProjection_apply_mem _ _⟩
  have haff : HasFDerivAt (fun x : Γ ↦ I + (x : V)) Γ.subtypeL u := by
    simpa using (Γ.subtypeL.hasFDerivAt (x := u)).const_add I
  have hd_fderiv : HasFDerivAt h (innerSL ℝ (gradient h (I + (u : V)))) (I + (u : V)) :=
    hd.hasGradientAt.hasFDerivAt
  have hg_fderiv : HasFDerivAt g ((innerSL ℝ (gradient h (I + (u : V)))).comp Γ.subtypeL) u :=
    hd_fderiv.comp u haff
  have hinner_eq : innerSL ℝ p = (innerSL ℝ (gradient h (I + (u : V)))).comp Γ.subtypeL := by
    ext v
    simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, Submodule.coe_inner]
    have horth := Submodule.starProjection_inner_eq_zero (K := Γ)
      (gradient h (I + (u : V))) (v : V) v.2
    rw [inner_sub_left, sub_eq_zero] at horth
    exact horth.symm
  have hp_grad : HasGradientAt g p u :=
    (hasGradientAt_iff_hasFDerivAt ..).2 (hinner_eq ▸ hg_fderiv)
  have hgrad_eq : gradient g u = p := hp_grad.gradient
  rw [hgrad_eq]

/-- Norm identity corresponding to `Dynamics.gradient_restrict_subspace_eq`:
$\|\Pi_\Gamma \nabla h(I + u)\| = \|\nabla_{\Gamma}(x \mapsto h(I + x))(u)\|$. -/
theorem norm_gradient_restrict_subspace_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Γ : Submodule ℝ V)
    (h : V → ℝ) (I : V) (u : Γ) (hd : DifferentiableAt ℝ h (I + (u : V))) :
    ‖Γ.starProjection (gradient h (I + (u : V)))‖ =
      ‖gradient (fun x : Γ ↦ h (I + (x : V))) u‖ := by
  rw [gradient_restrict_subspace_eq Γ h I u hd]; rfl

end GradientRestrict

/-! ### Bridge to `Dynamics.IsSteepOn` -/

section SteepOnBridge

/-- Bridge from dimension-indexed steepness `Dynamics.IsSteepWithIndicesOn` to uniform
Nekhoroshev steepness `Dynamics.IsSteepOn` given uniform bounds $(g_0, C', \delta', \alpha')$
with $\delta' \le \min(\delta, 1)$, $C' \le C(m)$, and $\alpha(m) \le \alpha'$ for all
$1 \le m < \dim V$. -/
theorem IsSteepWithIndicesOn.isSteepOn_of_bounds {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {h : V → ℝ} {I₀ : V} {R δ : ℝ}
    {C α : ℕ → ℝ} (hs : IsSteepWithIndicesOn h I₀ R δ C α) {K : Set V}
    (hK : K ⊆ Metric.ball I₀ R) {g₀ C' δ' α' : ℝ}
    (hg₀_pos : 0 < g₀) (hg₀ : ∀ I ∈ K, g₀ ≤ ‖gradient h I‖)
    (hδ'_pos : 0 < δ') (hδ'_le : δ' ≤ δ) (hδ'_one : δ' ≤ 1)
    (hC'_pos : 0 < C') (hC'_le : ∀ m, 1 ≤ m → m < Module.finrank ℝ V → C' ≤ C m)
    (hα'_ge : 1 ≤ α') (hα'_le : ∀ m, 1 ≤ m → m < Module.finrank ℝ V → α m ≤ α') :
    IsSteepOn h (Metric.ball I₀ (R + 2 * δ)) K g₀ C' δ' α' := by
  rcases (isSteepWithIndicesOn_iff.mp hs) with ⟨_, _, hcont, _, _, hsteep⟩
  refine isSteepOn_iff.mpr ⟨hg₀_pos, hC'_pos, hδ'_pos, hα'_ge, ?_, ?_⟩
  · intro I hI
    have hcb : Metric.closedBall I δ' ⊆ Metric.ball I₀ (R + 2 * δ) := fun y hy ↦ by
      rw [Metric.mem_closedBall] at hy
      rw [Metric.mem_ball]
      have hI0 : dist I I₀ < R := Metric.mem_ball.mp (hK hI)
      linarith [dist_triangle y I I₀]
    refine ⟨hg₀ I hI, hcb, fun y hy ↦ ?_⟩
    exact (hcont.contDiffAt (Metric.isOpen_ball.mem_nhds (hcb hy))).differentiableAt
      (by norm_num)
  · intro I hI Λ hΛ_bot hΛ_top horth η hη
    have hm_ge : 1 ≤ Module.finrank ℝ Λ := by
      rw [Nat.succ_le_iff]
      exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hΛ_bot)
    have hm_lt : Module.finrank ℝ Λ < Module.finrank ℝ V :=
      Submodule.finrank_lt hΛ_top
    have hη_δ : η ∈ Set.Ioc 0 δ := ⟨hη.1, hη.2.trans hδ'_le⟩
    obtain ⟨ξ, hξ, hbound⟩ := hsteep I (hK hI) (Module.finrank ℝ Λ) hm_ge hm_lt
      Λ rfl horth η hη_δ
    refine ⟨ξ, hξ, fun w hw hwnorm ↦ ?_⟩
    have hlt := hbound w hw hwnorm
    have hη_le_one : η ≤ 1 := hη.2.trans hδ'_one
    have hrpow : η ^ α' ≤ η ^ (α (Module.finrank ℝ Λ)) :=
      Real.rpow_le_rpow_of_exponent_ge hη.1 hη_le_one (hα'_le _ hm_ge hm_lt)
    have hC_mul : C' * η ^ α' ≤ C (Module.finrank ℝ Λ) * η ^ (α (Module.finrank ℝ Λ)) :=
      mul_le_mul (hC'_le _ hm_ge hm_lt) hrpow (Real.rpow_nonneg hη.1.le _)
        (le_trans hC'_pos.le (hC'_le _ hm_ge hm_lt))
    exact hC_mul.trans hlt.le

/-- Canonical bridge from `Dynamics.IsSteepWithIndicesOn` to `Dynamics.IsSteepOn` using the
infimal gradient norm on $B(I_0, R)$, $\delta' = \min(\delta, 1)$,
$C' = \min_{1 \le m < \dim V} C(m)$ (or $1$ if $\dim V \le 1$), and
$\alpha' = \max_{1 \le m < \dim V} \alpha(m)$ (or $1$ if $\dim V \le 1$). -/
theorem IsSteepWithIndicesOn.isSteepOn {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {h : V → ℝ} {I₀ : V} {R δ : ℝ}
    {C α : ℕ → ℝ} (hs : IsSteepWithIndicesOn h I₀ R δ C α) {K : Set V}
    (hK : K ⊆ Metric.ball I₀ R) :
    IsSteepOn h (Metric.ball I₀ (R + 2 * δ)) K
      (sInf ((fun I ↦ ‖gradient h I‖) '' Metric.ball I₀ R))
      (if hne : (Finset.Ico 1 (Module.finrank ℝ V)).Nonempty then
        (Finset.Ico 1 (Module.finrank ℝ V)).inf' hne C else 1)
      (min δ 1)
      (if hne : (Finset.Ico 1 (Module.finrank ℝ V)).Nonempty then
        (Finset.Ico 1 (Module.finrank ℝ V)).sup' hne α else 1) := by
  rcases (isSteepWithIndicesOn_iff.mp hs) with ⟨hR, hδ, _, hCα, hg₀, _⟩
  let S : Set ℝ := (fun I ↦ ‖gradient h I‖) '' Metric.ball I₀ R
  have hg₀_pos : 0 < sInf S :=
    (exists_pos_forall_le_norm_gradient_iff_pos_sInf h hR).mp hg₀
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨I, _, rfl⟩; exact norm_nonneg _⟩
  have hg₀_le : ∀ I ∈ K, sInf S ≤ ‖gradient h I‖ := fun I hI ↦
    csInf_le hbdd ⟨I, hK hI, rfl⟩
  let s : Finset ℕ := Finset.Ico 1 (Module.finrank ℝ V)
  have hC'_pos : 0 < if hne : s.Nonempty then s.inf' hne C else 1 := by
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro m hm
      rw [Finset.mem_Ico] at hm
      exact (hCα m hm.1 hm.2).1
    · exact zero_lt_one
  have hC'_le : ∀ m, 1 ≤ m → m < Module.finrank ℝ V →
      (if hne : s.Nonempty then s.inf' hne C else 1) ≤ C m := by
    intro m hm1 hm2
    have hmem : m ∈ s := Finset.mem_Ico.mpr ⟨hm1, hm2⟩
    split_ifs with hne
    · exact Finset.inf'_le C hmem
    · exact False.elim (hne ⟨m, hmem⟩)
  have hα'_ge : 1 ≤ if hne : s.Nonempty then s.sup' hne α else 1 := by
    split_ifs with hne
    · obtain ⟨m, hm⟩ := hne
      have hm_ico := Finset.mem_Ico.mp hm
      exact (hCα m hm_ico.1 hm_ico.2).2.trans (Finset.le_sup' α hm)
    · exact le_rfl
  have hα'_le : ∀ m, 1 ≤ m → m < Module.finrank ℝ V →
      α m ≤ if hne : s.Nonempty then s.sup' hne α else 1 := by
    intro m hm1 hm2
    have hmem : m ∈ s := Finset.mem_Ico.mpr ⟨hm1, hm2⟩
    split_ifs with hne
    · exact Finset.le_sup' α hmem
    · exact False.elim (hne ⟨m, hmem⟩)
  exact hs.isSteepOn_of_bounds hK hg₀_pos hg₀_le (lt_min hδ zero_lt_one)
    (min_le_left _ _) (min_le_right _ _) hC'_pos hC'_le hα'_ge hα'_le

/-- Existential form of `Dynamics.IsSteepWithIndicesOn.isSteepOn`. -/
theorem IsSteepWithIndicesOn.exists_isSteepOn {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {h : V → ℝ} {I₀ : V} {R δ : ℝ}
    {C α : ℕ → ℝ} (hs : IsSteepWithIndicesOn h I₀ R δ C α) {K : Set V}
    (hK : K ⊆ Metric.ball I₀ R) :
    ∃ g₀ C' δ' α', IsSteepOn h (Metric.ball I₀ (R + 2 * δ)) K g₀ C' δ' α' :=
  ⟨_, _, _, _, hs.isSteepOn hK⟩

end SteepOnBridge

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Positive witness for `Dynamics.IsSteepWithIndicesOn`: `Dynamics.kineticHamiltonian` on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$ around $e_0 = (1, 0)$ with
$R = \frac{1}{2}$, $\delta = \frac{1}{4}$, $C \equiv \frac{1}{2}$, and $\alpha \equiv 1$. -/
theorem isSteepWithIndicesOn_kineticHamiltonian :
    IsSteepWithIndicesOn (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single (0 : Fin 2) 1) (1 / 2) (1 / 4) (fun _ ↦ 1 / 2) (fun _ ↦ 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e₀, EuclideanSpace.single]
    nlinarith [norm_nonneg e₀]
  refine isSteepWithIndicesOn_iff.mpr ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_kineticHamiltonian.of_le (by norm_num)).contDiffOn
  · intro _ _ _; exact ⟨by norm_num, le_rfl⟩
  · refine ⟨1 / 2, by norm_num, fun I hI ↦ ?_⟩
    rw [gradient_kineticHamiltonian]
    have hdist : ‖I - e₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm, e₀] using hI
    have htri : ‖e₀‖ - ‖I - e₀‖ ≤ ‖I‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le e₀ (e₀ - I)
    linarith
  · intro I _ m _ _ Γ _ horth ξ hξ
    refine ⟨ξ, ⟨hξ.1.le, le_rfl⟩, fun u huΓ hunorm ↦ ?_⟩
    rw [gradient_kineticHamiltonian, map_add, Real.rpow_one]
    have hI_proj : Γ.starProjection I = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff]
      intro v hv
      rw [real_inner_comm]
      simpa [gradient_kineticHamiltonian] using horth v hv
    have hu_proj : Γ.starProjection u = u := Submodule.starProjection_eq_self_iff.mpr huΓ
    rw [hI_proj, zero_add, hu_proj, hunorm]
    linarith [hξ.1]

/-- Three-dimensional degenerate linear-plus-quadratic model Hamiltonian
$h_\lambda(I_0, I_1, I_2) = \frac{1}{2}(I_0 + (1 + \lambda) I_1)^2 + I_2$. -/
@[expose] noncomputable def degenerateLinearQuad3D (lam : ℝ) (I : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (I.ofLp 0 + (1 + lam) * I.ofLp 1) ^ 2 / 2 + I.ofLp 2

/-- Definitional equation for `Dynamics.degenerateLinearQuad3D`. -/
theorem degenerateLinearQuad3D_def (lam : ℝ) :
    degenerateLinearQuad3D lam =
      fun I ↦ (I.ofLp 0 + (1 + lam) * I.ofLp 1) ^ 2 / 2 + I.ofLp 2 := by
  rfl

/-- Evaluation of `Dynamics.degenerateLinearQuad3D` at $(I_0, I_1, I_2)$. -/
@[simp, grind =]
theorem degenerateLinearQuad3D_apply (lam : ℝ) (I : EuclideanSpace ℝ (Fin 3)) :
    degenerateLinearQuad3D lam I = (I.ofLp 0 + (1 + lam) * I.ofLp 1) ^ 2 / 2 + I.ofLp 2 := by
  rfl

private theorem hasFDerivAt_degenerateLinearQuad3D (lam : ℝ)
    (I : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (degenerateLinearQuad3D lam)
      (innerSL ℝ (WithLp.toLp 2
        ![I.ofLp 0 + (1 + lam) * I.ofLp 1,
          (1 + lam) * (I.ofLp 0 + (1 + lam) * I.ofLp 1), 1])) I := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p₂ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hL : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0 + (1 + lam) * x.ofLp 1)
      (p₀ + (1 + lam) • p₁) I :=
    (p₀.hasFDerivAt (x := I)).add ((p₁.hasFDerivAt (x := I)).const_mul (1 + lam))
  have hsq : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * (x.ofLp 0 + (1 + lam) * x.ofLp 1) ^ 2)
      ((I.ofLp 0 + (1 + lam) * I.ofLp 1) • (p₀ + (1 + lam) • p₁)) I := by
    have hp := (hL.pow 2).const_mul (1 / 2 : ℝ)
    convert hp using 1
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, add_apply,
      p₀, p₁, EuclideanSpace.proj, PiLp.proj_apply]
    ring
  have hp₂ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 2) p₂ I :=
    p₂.hasFDerivAt (x := I)
  have hsum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * (x.ofLp 0 + (1 + lam) * x.ofLp 1) ^ 2 + x.ofLp 2)
      ((I.ofLp 0 + (1 + lam) * I.ofLp 1) • (p₀ + (1 + lam) • p₁) + p₂) I :=
    hsq.add hp₂
  have heq : degenerateLinearQuad3D lam = fun x : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * (x.ofLp 0 + (1 + lam) * x.ofLp 1) ^ 2 + x.ofLp 2 := by
    ext x
    simp only [degenerateLinearQuad3D_apply]
    ring
  rw [heq]
  convert hsum using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    RCLike.inner_apply, conj_trivial, p₀, p₁, p₂, EuclideanSpace.proj, PiLp.proj_apply]
  ring

private theorem gradient_degenerateLinearQuad3D (lam : ℝ) (I : EuclideanSpace ℝ (Fin 3)) :
    gradient (degenerateLinearQuad3D lam) I =
      WithLp.toLp 2 ![I.ofLp 0 + (1 + lam) * I.ofLp 1,
        (1 + lam) * (I.ofLp 0 + (1 + lam) * I.ofLp 1), 1] := by
  refine HasGradientAt.gradient ((hasGradientAt_iff_hasFDerivAt ..).2 ?_)
  convert hasFDerivAt_degenerateLinearQuad3D lam I using 1
  exact ContinuousLinearMap.ext fun v ↦ by simp

private theorem contDiff_degenerateLinearQuad3D (lam : ℝ) :
    ContDiff ℝ (2 : WithTop ℕ∞) (degenerateLinearQuad3D lam) := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p₂ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have heq : degenerateLinearQuad3D lam =
      fun x ↦ (1 / 2 : ℝ) * ((p₀ + (1 + lam) • p₁) x) ^ 2 + p₂ x := by
    ext x
    simp only [degenerateLinearQuad3D_apply, add_apply, smul_apply, smul_eq_mul,
      p₀, p₁, p₂, EuclideanSpace.proj, PiLp.proj_apply]
    ring
  rw [heq]
  have hL : ContDiff ℝ (2 : WithTop ℕ∞) (p₀ + (1 + lam) • p₁) :=
    ContinuousLinearMap.contDiff _
  have hp₂ : ContDiff ℝ (2 : WithTop ℕ∞) p₂ := ContinuousLinearMap.contDiff _
  exact (ContDiff.mul contDiff_const (hL.pow 2)).add hp₂

private lemma toLp_ne_zero_of_snd_neg_one (a : ℝ) :
    (WithLp.toLp 2 ![a, -1, 0] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 1) h0
  norm_num at h

/-- Negative pointwise witness: `Dynamics.degenerateLinearQuad3D lam` fails steepness at $0$
along the degenerate line $\mathrm{span}\{(1 + \lambda, -1, 0)\}$ for every $(C, \delta, \alpha)$.
At $\lambda = 0$ this exhibits the bad $1$-dimensional subspace $\Gamma^1_{\mathrm{bad}}$. -/
theorem not_isSteepAtOnSubspace_degenerateLinearQuad3D (lam C δ α : ℝ) :
    ¬ IsSteepAtOnSubspace (degenerateLinearQuad3D lam) 0
      (Submodule.span ℝ {WithLp.toLp 2 ![1 + lam, -1, 0]}) C δ α := by
  intro hsteep
  rcases isSteepAtOnSubspace_iff.mp hsteep with ⟨hC, hδ, _, _, _, _, _, hbound⟩
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 + lam, -1, 0]
  let Γ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {v}
  have hv_mem : v ∈ Γ := Submodule.subset_span (Set.mem_singleton v)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (toLp_ne_zero_of_snd_neg_one (1 + lam))
  obtain ⟨η, hη, hη_bound⟩ := hbound δ ⟨hδ, le_rfl⟩
  let u : EuclideanSpace ℝ (Fin 3) := (η / ‖v‖) • v
  have hu_mem : u ∈ Γ := Γ.smul_mem _ hv_mem
  have hu_norm : ‖u‖ = η := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hη.1 hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
  have hgrad_u : gradient (degenerateLinearQuad3D lam) (0 + u) =
      WithLp.toLp 2 ![0, 0, 1] := by
    ext i
    rw [zero_add, gradient_degenerateLinearQuad3D]
    have h01 : u.ofLp 0 + (1 + lam) * u.ofLp 1 = 0 := by
      simp only [u, v, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    fin_cases i <;> simp [h01]
  have hproj_zero : Γ.starProjection (gradient (degenerateLinearQuad3D lam) (0 + u)) = 0 := by
    rw [hgrad_u, Submodule.starProjection_apply_eq_zero_iff]
    intro w hw
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [inner_smul_left, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num [v]
  have hlt := hη_bound u hu_mem hu_norm
  rw [hproj_zero, norm_zero] at hlt
  linarith [mul_pos hC (Real.rpow_pos_of_pos hδ α)]

/-- Negative dimension-indexed witness: `Dynamics.degenerateLinearQuad3D lam` is not
dimension-indexed steep on any ball $B(0, R)$ for any parameters $(R, \delta, C, \alpha)$. -/
theorem not_isSteepWithIndicesOn_degenerateLinearQuad3D (lam R δ : ℝ) (C α : ℕ → ℝ) :
    ¬ IsSteepWithIndicesOn (degenerateLinearQuad3D lam) 0 R δ C α := by
  intro hs
  have hR : 0 < R := (isSteepWithIndicesOn_iff.mp hs).1
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 + lam, -1, 0]
  let Γ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {v}
  have hfin_Γ : Module.finrank ℝ Γ = 1 :=
    finrank_span_singleton (toLp_ne_zero_of_snd_neg_one (1 + lam))
  have hfin_V : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by
    simp
  have horth : ∀ u ∈ Γ, ⟪gradient (degenerateLinearQuad3D lam) 0, u⟫_ℝ = 0 := by
    intro u hu
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [gradient_degenerateLinearQuad3D, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num [v]
  have hsub := hs.isSteepAtOnSubspace (Metric.mem_ball_self hR) Γ
    (by omega) (by omega) horth
  exact not_isSteepAtOnSubspace_degenerateLinearQuad3D lam _ _ _ hsub

/-- Positive pointwise witness: for $\lambda = 0$ and any $\varepsilon \ne 0$,
`Dynamics.degenerateLinearQuad3D 0` is steep at $0$ along
$\mathrm{span}\{(1 + \varepsilon, -1, 0)\}$ with constant
$C = \frac{\varepsilon^2}{2((1 + \varepsilon)^2 + 1)}$, arbitrary radius $\delta > 0$,
and exponent $\alpha = 1$. -/
theorem isSteepAtOnSubspace_degenerateLinearQuad3D_zero {ε δ : ℝ} (hε : ε ≠ 0) (hδ : 0 < δ) :
    IsSteepAtOnSubspace (degenerateLinearQuad3D 0) 0
      (Submodule.span ℝ {WithLp.toLp 2 ![1 + ε, -1, 0]})
      (ε ^ 2 / (2 * ((1 + ε) ^ 2 + 1))) δ 1 := by
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 + ε, -1, 0]
  let Γ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {v}
  have hv_sq : ‖v‖ ^ 2 = (1 + ε) ^ 2 + 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num [v]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (toLp_ne_zero_of_snd_neg_one (1 + ε))
  have hden_pos : 0 < (1 + ε) ^ 2 + 1 := by positivity
  have hC_pos : 0 < ε ^ 2 / (2 * ((1 + ε) ^ 2 + 1)) := by positivity
  have hgrad0 : gradient (degenerateLinearQuad3D 0) 0 = WithLp.toLp 2 ![0, 0, 1] := by
    ext i
    rw [gradient_degenerateLinearQuad3D]
    fin_cases i <;> norm_num
  have hgrad0_ne : gradient (degenerateLinearQuad3D 0) 0 ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 2) h0
    rw [hgrad0] at h
    norm_num at h
  have horth : ∀ u ∈ Γ, ⟪gradient (degenerateLinearQuad3D 0) 0, u⟫_ℝ = 0 := by
    intro u hu
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [hgrad0, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num [v]
  have hΓ_pos : 0 < Module.finrank ℝ Γ := by
    have hfin_Γ : Module.finrank ℝ Γ = 1 :=
      finrank_span_singleton (toLp_ne_zero_of_snd_neg_one (1 + ε))
    rw [hfin_Γ]
    exact Nat.zero_lt_one
  have hΓ_ne : Γ ≠ ⊥ :=
    Submodule.nontrivial_iff_ne_bot.mp (Module.finrank_pos_iff.mp hΓ_pos)
  refine isSteepAtOnSubspace_iff.mpr
    ⟨hC_pos, hδ, le_rfl, hΓ_ne, hgrad0_ne, horth,
      (contDiff_degenerateLinearQuad3D 0).contDiffOn, ?_⟩
  intro ξ hξ
  refine ⟨ξ, ⟨hξ.1.le, le_rfl⟩, fun u huΓ hunorm ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp huΓ
  have ht_abs : |t| * ‖v‖ = ξ := by simpa [norm_smul] using hunorm
  have hv_mem : v ∈ Γ := Submodule.subset_span (Set.mem_singleton v)
  have hinner_proj :
      ⟪Γ.starProjection (gradient (degenerateLinearQuad3D 0) (0 + t • v)), v⟫_ℝ =
        t * ε ^ 2 := by
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hv_mem, zero_add,
      gradient_degenerateLinearQuad3D, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num [v]
    ring
  have hcs :
      |⟪Γ.starProjection (gradient (degenerateLinearQuad3D 0) (0 + t • v)), v⟫_ℝ| ≤
        ‖Γ.starProjection (gradient (degenerateLinearQuad3D 0) (0 + t • v))‖ * ‖v‖ :=
    abs_real_inner_le_norm _ _
  rw [hinner_proj, abs_mul, abs_sq] at hcs
  have hmul : ε ^ 2 / ((1 + ε) ^ 2 + 1) * ξ ≤
      ‖Γ.starProjection (gradient (degenerateLinearQuad3D 0) (0 + t • v))‖ := by
    have hstep : |t| * ε ^ 2 * ‖v‖ ≤
        ‖Γ.starProjection (gradient (degenerateLinearQuad3D 0) (0 + t • v))‖ * ‖v‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hcs hv_pos.le
      simpa [sq, mul_assoc] using h1
    have hstep2 : ε ^ 2 * ξ ≤
        ‖Γ.starProjection (gradient (degenerateLinearQuad3D 0) (0 + t • v))‖ *
          ((1 + ε) ^ 2 + 1) := by
      rw [← hv_sq]
      calc
        ε ^ 2 * ξ = ε ^ 2 * (|t| * ‖v‖) := by rw [ht_abs]
        _ = |t| * ε ^ 2 * ‖v‖ := by ring
        _ ≤ ‖Γ.starProjection (gradient (degenerateLinearQuad3D 0) (0 + t • v))‖ *
              ‖v‖ ^ 2 := hstep
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    exact hstep2
  have hstrict : ε ^ 2 / (2 * ((1 + ε) ^ 2 + 1)) * ξ ^ (1 : ℝ) <
      ε ^ 2 / ((1 + ε) ^ 2 + 1) * ξ := by
    rw [Real.rpow_one]
    have h2 : ε ^ 2 / (2 * ((1 + ε) ^ 2 + 1)) < ε ^ 2 / ((1 + ε) ^ 2 + 1) := by
      have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
      rw [div_lt_div_iff₀ (by positivity) hden_pos]
      nlinarith
    exact mul_lt_mul_of_pos_right h2 hξ.1
  exact lt_of_lt_of_le hstrict hmul

end Witnesses

end Dynamics
