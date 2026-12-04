/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.TubularCollar.CmDomain

import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Topological Obstructions to Globally Continuous Collar Reflections

Topological obstruction results ruling out globally continuous boundary-collar reflections across
$\partial\Omega$, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Boundary exclusion for open exterior images**
   (`EuclideanGeometry.not_frontier_subset_open_compl`): for any open set
   $\Omega \subseteq \mathbb{R}^n$ with $\partial\Omega \ne \emptyset$, no open subset
   $V \subseteq \Omega^c$ can contain $\partial\Omega$.
2. **Nonexistence of continuous global collar reflections on Euclidean balls**
   (`EuclideanGeometry.not_exists_continuous_global_collarReflection_ball`): for $n \ge 1$,
   $c \in \mathbb{R}^n$, and $\rho > 0$, no continuous map $\Phi \colon B_\rho(c) \to \mathbb{R}^n$
   can send $B_\rho(c)$ into $(\overline{B_\rho(c)})^c$ while restricting to a homeomorphism from an
   interior collar $B_\epsilon(\partial B_\rho(c)) \cap B_\rho(c)$ onto an open exterior set $V$
   covering an exterior collar $B_{\epsilon'}(\partial B_\rho(c)) \cap (\overline{B_\rho(c)})^c$,
   via Brouwer's no-retraction theorem (`TauCeti.noRetraction_diskBoundary`).

## Main results

- `EuclideanGeometry.not_frontier_subset_open_compl`: no open subset of $\Omega^c$ contains
  $\partial\Omega$ when $\Omega$ is open and $\partial\Omega \ne \emptyset$.
- `EuclideanGeometry.not_exists_continuous_global_collarReflection_ball`: nonexistence of a
  globally continuous map on $B_\rho(c)$ mapping into $(\overline{B_\rho(c)})^c$ and restricting
  to a homeomorphism between interior and exterior boundary collars.

## References

- [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Section 2.1 (Corollary 2.15), ISBN 0-521-79540-0, Zbl 1044.55001.
- [R. Engelking, *General topology*][engelking1989] (1989), 2nd ed., Sigma Series in Pure
  Mathematics **6**, Heldermann Verlag, Berlin, ISBN 3-88538-006-4, MR1039321.
- [J. Lee, *Introduction to Smooth Manifolds*][lee2012] (2012), 2nd ed. (2013), Springer New York,
  doi:10.1007/978-1-4419-9982-5.

## Tags

tubular neighborhood, collar reflection, boundary exclusion, Brouwer no-retraction, Euclidean ball
-/

public section

open Filter Metric Set Topology
open scoped Topology

namespace EuclideanGeometry

section Obstructions

/-- **Boundary exclusion for open exterior images.** For any open set
$\Omega \subseteq \mathbb{R}^n$ with $\partial\Omega \ne \emptyset$, no open subset
$V \subseteq \Omega^c$ can contain $\partial\Omega$. -/
theorem not_frontier_subset_open_compl {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (_hΩ : IsOpen Ω) (hne : (frontier Ω).Nonempty)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_sub : V ⊆ Ωᶜ) :
    ¬ frontier Ω ⊆ V := by
  intro hsub
  obtain ⟨ξ, hξ⟩ := hne
  obtain ⟨x, hxV, hxΩ⟩ := mem_closure_iff.mp (frontier_subset_closure hξ) V hV (hsub hξ)
  exact hV_sub hxV hxΩ

private lemma norm_coe_sphere {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    ‖(u : E)‖ = 1 := by
  have hu := u.2
  simp only [Metric.mem_sphere, dist_zero_right] at hu
  exact hu

private noncomputable def unitSphereDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (hv : v ≠ 0) : Metric.sphere (0 : E) 1 :=
  ⟨‖v‖⁻¹ • v, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

private lemma coe_unitSphereDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (hv : v ≠ 0) : (unitSphereDir v hv : E) = ‖v‖⁻¹ • v :=
  rfl

private lemma continuous_unitSphereDir {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} (hf : Continuous f)
    (hne : ∀ x, f x ≠ 0) :
    Continuous (fun x ↦ unitSphereDir (f x) (hne x)) :=
  Continuous.subtype_mk
    (((Continuous.norm hf).inv₀ fun x ↦ norm_ne_zero_iff.mpr (hne x)).smul hf) _

private noncomputable def collarExtensionMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : E) (r₁ : ℝ)
    (z : Metric.sphere (0 : E) 1 → E)
    (h : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    (w : Metric.closedBall (0 : E) 1) : E :=
  let _ := Classical.decEq E
  if hw : (w : E) = 0 then c
  else if ‖(w : E)‖ ≤ 1 / 2 then
    c + (2 * ‖(w : E)‖ * r₁) • (h (unitSphereDir (w : E) hw) : E)
  else
    (2 * ‖(w : E)‖ - 1) • z (unitSphereDir (w : E) hw) +
      (2 * (1 - ‖(w : E)‖)) • (c + r₁ • (h (unitSphereDir (w : E) hw) : E))

private lemma collarExtensionMap_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (r₁ : ℝ) (z : Metric.sphere (0 : E) 1 → E)
    (h : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    {w : Metric.closedBall (0 : E) 1} (hw : (w : E) = 0) :
    collarExtensionMap c r₁ z h w = c := by
  dsimp only [collarExtensionMap]
  exact dite_eq_left hw

private lemma collarExtensionMap_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (r₁ : ℝ) (z : Metric.sphere (0 : E) 1 → E)
    (h : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    {w : Metric.closedBall (0 : E) 1} (hw : (w : E) ≠ 0) (hle : ‖(w : E)‖ ≤ 1 / 2) :
    collarExtensionMap c r₁ z h w =
      c + (2 * ‖(w : E)‖ * r₁) • (h (unitSphereDir (w : E) hw) : E) := by
  dsimp only [collarExtensionMap]
  rw [dite_eq_right hw, ite_eq_left hle]

private lemma collarExtensionMap_of_half_lt_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : E) (r₁ : ℝ) (z : Metric.sphere (0 : E) 1 → E)
    (h : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    {w : Metric.closedBall (0 : E) 1} (hw : (w : E) ≠ 0) (hgt : ¬ ‖(w : E)‖ ≤ 1 / 2) :
    collarExtensionMap c r₁ z h w =
      (2 * ‖(w : E)‖ - 1) • z (unitSphereDir (w : E) hw) +
        (2 * (1 - ‖(w : E)‖)) • (c + r₁ • (h (unitSphereDir (w : E) hw) : E)) := by
  dsimp only [collarExtensionMap]
  rw [dite_eq_right hw, ite_eq_right hgt]

private lemma continuous_collarExtensionMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) {r₁ : ℝ} (hr₁ : 0 ≤ r₁) {z : Metric.sphere (0 : E) 1 → E}
    {h : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    (hz : Continuous z) (hh : Continuous h) :
    Continuous (collarExtensionMap c r₁ z h) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  by_cases hw₀ : (w₀ : E) = 0
  · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, collarExtensionMap_zero c r₁ z h hw₀]
    have hbound : ∀ᶠ w in 𝓝 w₀,
        ‖collarExtensionMap c r₁ z h w - c‖ ≤ 2 * r₁ * ‖(w : E)‖ := by
      have hnhds : {w : Metric.closedBall (0 : E) 1 | ‖(w : E)‖ < 1 / 2} ∈ 𝓝 w₀ :=
        (isOpen_lt (Continuous.norm continuous_subtype_val) continuous_const).mem_nhds
          (by simp [hw₀])
      filter_upwards [hnhds] with w hw
      by_cases hw_zero : (w : E) = 0
      · rw [collarExtensionMap_zero c r₁ z h hw_zero, sub_self, norm_zero, hw_zero,
          norm_zero, mul_zero]
      · rw [collarExtensionMap_of_norm_le c r₁ z h hw_zero hw.le, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          norm_coe_sphere (h _), mul_one]
        linarith
    have htend0 : Tendsto (fun w : Metric.closedBall (0 : E) 1 ↦ 2 * r₁ * ‖(w : E)‖)
        (𝓝 w₀) (𝓝 0) := by
      have hc : Continuous (fun w : Metric.closedBall (0 : E) 1 ↦ 2 * r₁ * ‖(w : E)‖) := by
        fun_prop
      simpa [hw₀] using hc.continuousAt (x := w₀) |>.tendsto
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound htend0
  · let NZ : Set (Metric.closedBall (0 : E) 1) := {w | (w : E) ≠ 0}
    have hNZ_open : IsOpen NZ := isOpen_ne.preimage continuous_subtype_val
    have hw₀_NZ : w₀ ∈ NZ := hw₀
    let uNZ : NZ → Metric.sphere (0 : E) 1 := fun w ↦ unitSphereDir (w.1 : E) w.2
    have huNZ_cont : Continuous uNZ :=
      continuous_unitSphereDir (by fun_prop) fun w ↦ w.2
    have hval : Continuous (fun w : NZ ↦ (w.1 : E)) := by fun_prop
    have hz1 : Continuous (fun w : NZ ↦ z (uNZ w)) := hz.comp huNZ_cont
    have hh1 : Continuous (fun w : NZ ↦ (h (uNZ w) : E)) :=
      continuous_subtype_val.comp (hh.comp huNZ_cont)
    let q₁ : NZ → E := fun w ↦ c + (2 * ‖(w.1 : E)‖ * r₁) • (h (uNZ w) : E)
    let q₂ : NZ → E := fun w ↦
      (2 * ‖(w.1 : E)‖ - 1) • z (uNZ w) +
        (2 * (1 - ‖(w.1 : E)‖)) • (c + r₁ • (h (uNZ w) : E))
    have hq₁_cont : Continuous q₁ := by dsimp [q₁]; fun_prop
    have hq₂_cont : Continuous q₂ := by dsimp [q₂]; fun_prop
    have hif_cont : Continuous (fun w : NZ ↦
        if ‖(w.1 : E)‖ ≤ (1 / 2 : ℝ) then q₁ w else q₂ w) := by
      refine Continuous.if_le hq₁_cont hq₂_cont
        (Continuous.norm hval) continuous_const ?_
      intro w hw
      dsimp [q₁, q₂]
      rw [hw]
      norm_num
    have heq_NZ : (fun w : NZ ↦ collarExtensionMap c r₁ z h w.1) =
        (fun w : NZ ↦ if ‖(w.1 : E)‖ ≤ (1 / 2 : ℝ) then q₁ w else q₂ w) := by
      ext w
      by_cases hle : ‖(w.1 : E)‖ ≤ 1 / 2
      · rw [ite_eq_left hle, collarExtensionMap_of_norm_le c r₁ z h w.2 hle]
      · rw [ite_eq_right hle, collarExtensionMap_of_half_lt_norm c r₁ z h w.2 hle]
    have hcomp_at : ContinuousAt (fun w : NZ ↦ collarExtensionMap c r₁ z h w.1)
        ⟨w₀, hw₀_NZ⟩ := by
      rw [heq_NZ]
      exact hif_cont.continuousAt
    rw [Metric.continuousAt_iff] at hcomp_at ⊢
    intro ε' hε'_pos
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hNZ_open w₀ hw₀_NZ
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hcomp_at ε' hε'_pos
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun w hw ↦ ?_⟩
    have hw_NZ : w ∈ NZ := hδ₁_sub (lt_of_lt_of_le hw (min_le_left _ _))
    have hdist_sub : dist (⟨w, hw_NZ⟩ : NZ) ⟨w₀, hw₀_NZ⟩ < δ₂ :=
      lt_of_lt_of_le hw (min_le_right _ _)
    exact hδ₂ hdist_sub

private lemma collarExtensionMap_mem_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) {ρ r₁ : ℝ} (hρ : 0 < ρ) (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < ρ)
    {z : Metric.sphere (0 : E) 1 → E}
    (h : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    (hz_ball : ∀ u, z u ∈ Metric.ball c ρ) (w : Metric.closedBall (0 : E) 1) :
    collarExtensionMap c r₁ z h w ∈ Metric.ball c ρ := by
  have hw_le1 : ‖(w : E)‖ ≤ 1 := by
    have hw_mem : (w : E) ∈ Metric.closedBall (0 : E) 1 := w.2
    rwa [Metric.mem_closedBall, dist_zero_right] at hw_mem
  by_cases hw0 : (w : E) = 0
  · rw [collarExtensionMap_zero c r₁ z h hw0]; exact Metric.mem_ball_self hρ
  · by_cases hw_half : ‖(w : E)‖ ≤ 1 / 2
    · rw [collarExtensionMap_of_norm_le c r₁ z h hw0 hw_half, Metric.mem_ball, dist_eq_norm,
        add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        norm_coe_sphere (h _), mul_one]
      nlinarith
    · rw [collarExtensionMap_of_half_lt_norm c r₁ z h hw0 hw_half]
      push Not at hw_half
      have hp_ball : c + r₁ • (h (unitSphereDir (w : E) hw0) : E) ∈ Metric.ball c ρ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos hr₁_pos, norm_coe_sphere (h _), mul_one]
        exact hr₁_lt
      exact (convex_ball c ρ) (hz_ball _) hp_ball (by linarith) (by linarith) (by ring)

private lemma collarExtensionMap_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : E) (r₁ : ℝ) (z : Metric.sphere (0 : E) 1 → E)
    (h : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    {w : Metric.closedBall (0 : E) 1} (hw_norm : ‖(w : E)‖ = 1) (hw_ne : (w : E) ≠ 0) :
    collarExtensionMap c r₁ z h w = z (unitSphereDir (w : E) hw_ne) := by
  rw [collarExtensionMap_of_half_lt_norm c r₁ z h hw_ne (by rw [hw_norm]; norm_num)]
  simp only [hw_norm]
  norm_num

/-- **Nonexistence of continuous global collar reflections on Euclidean balls.** For $n \ge 1$,
$c \in \mathbb{R}^n$, and $\rho > 0$, there do not exist $\epsilon, \epsilon' > 0$, an open set
$V \subseteq (\overline{B_\rho(c)})^c$, and a map $\Phi$ continuous on $B_\rho(c)$ sending
$B_\rho(c)$ into $(\overline{B_\rho(c)})^c$ and restricting to a homeomorphism between
$B_\epsilon(\partial B_\rho(c)) \cap B_\rho(c)$ and $V$ with
$B_{\epsilon'}(\partial B_\rho(c)) \cap (\overline{B_\rho(c)})^c \subseteq V$. -/
theorem not_exists_continuous_global_collarReflection_ball {n : ℕ} (_hn : 1 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ ∃ (ε ε' : ℝ) (V : Set (EuclideanSpace ℝ (Fin n)))
        (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      0 < ε ∧ 0 < ε' ∧ IsOpen V ∧ V ⊆ (closure (Metric.ball c ρ))ᶜ ∧
      ContinuousOn Φ (Metric.ball c ρ) ∧
      Φ '' Metric.ball c ρ ⊆ (closure (Metric.ball c ρ))ᶜ ∧
      ∃ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        ContinuousOn Ψ V ∧
        MapsTo Ψ V (tubularNeighborhood (frontier (Metric.ball c ρ)) ε ∩ Metric.ball c ρ) ∧
        LeftInvOn Ψ Φ (tubularNeighborhood (frontier (Metric.ball c ρ)) ε ∩ Metric.ball c ρ) ∧
        RightInvOn Ψ Φ V ∧
        tubularNeighborhood (frontier (Metric.ball c ρ)) ε' ∩ (closure (Metric.ball c ρ))ᶜ ⊆ V := by
  rintro ⟨ε, ε', V, Φ, hε, hε', _hV_open, _hV_sub, hΦ_cont, hΦ_img,
    Ψ, hΨ_cont, hΨ_maps, _hLeft, hRight, h_ext_sub⟩
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let B1 := Metric.closedBall (0 : E) 1
  let U_ε := tubularNeighborhood (frontier (Metric.ball c ρ)) ε ∩ Metric.ball c ρ
  have hcl_ball : closure (Metric.ball c ρ) = Metric.closedBall c ρ := closure_ball c hρ.ne'
  have hfr_ball : frontier (Metric.ball c ρ) = Metric.sphere c ρ := frontier_ball c hρ.ne'
  -- Step 1: Positive exterior gap δ₁ on the compact interior ball D = closedBall c (ρ - η).
  let η : ℝ := min ε ρ / 2
  have hη_pos : 0 < η := half_pos (lt_min hε hρ)
  have hη_lt_ρ : η < ρ := (half_lt_self (lt_min hε hρ)).trans_le (min_le_right ε ρ)
  let D : Set E := Metric.closedBall c (ρ - η)
  have hD_comp : IsCompact D := isCompact_closedBall c (ρ - η)
  have hD_ne : D.Nonempty := ⟨c, Metric.mem_closedBall_self (by linarith)⟩
  have hD_sub : D ⊆ Metric.ball c ρ := fun x hx ↦ by
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    linarith
  have hgap_cont : ContinuousOn (fun x : E ↦ dist (Φ x) c - ρ) D := by
    have h1 : ContinuousOn (fun x : E ↦ ‖Φ x - c‖ - ρ) D :=
      (ContinuousOn.norm ((hΦ_cont.mono hD_sub).sub continuousOn_const)).sub continuousOn_const
    simpa only [dist_eq_norm] using h1
  obtain ⟨x₀, hx₀D, hx₀_min⟩ := hD_comp.exists_isMinOn hD_ne hgap_cont
  have hx₀_out : Φ x₀ ∈ (closure (Metric.ball c ρ))ᶜ := hΦ_img (mem_image_of_mem Φ (hD_sub hx₀D))
  rw [hcl_ball, Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hx₀_out
  let δ₁ : ℝ := dist (Φ x₀) c - ρ
  have hδ₁_pos : 0 < δ₁ := sub_pos.mpr hx₀_out
  -- Step 2: Exterior sphere y_map, collar pullbacks z_map, and normalized radial direction h.
  let δ' : ℝ := min ε' δ₁ / 2
  have hδ'_pos : 0 < δ' := half_pos (lt_min hε' hδ₁_pos)
  have hδ'_lt_ε' : δ' < ε' := (half_lt_self (lt_min hε' hδ₁_pos)).trans_le (min_le_left ε' δ₁)
  have hδ'_lt_δ₁ : δ' < δ₁ := (half_lt_self (lt_min hε' hδ₁_pos)).trans_le (min_le_right ε' δ₁)
  let y_map : S → E := fun u ↦ c + (ρ + δ') • (u : E)
  have hy_cont : Continuous y_map := by dsimp [y_map]; fun_prop
  have hy_mem_V : ∀ u : S, y_map u ∈ V := by
    intro u
    have hu_norm : ‖(u : E)‖ = 1 := by simp [S]
    refine h_ext_sub ⟨?_, ?_⟩
    · rw [mem_tubularNeighborhood_iff, hfr_ball]
      have hp_mem : c + ρ • (u : E) ∈ Metric.sphere c ρ := by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos hρ, hu_norm, mul_one]
      have hdist_le : Metric.infDist (y_map u) (Metric.sphere c ρ) ≤
          dist (y_map u) (c + ρ • (u : E)) := Metric.infDist_le_dist_of_mem hp_mem
      have hdiff : y_map u - (c + ρ • (u : E)) = δ' • (u : E) := by
        dsimp [y_map]; rw [add_smul]; abel
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hδ'_pos,
        hu_norm, mul_one] at hdist_le
      exact hdist_le.trans_lt hδ'_lt_ε'
    · rw [hcl_ball, Set.mem_compl_iff, Metric.mem_closedBall, not_le, dist_eq_norm]
      dsimp [y_map]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        hu_norm, mul_one]
      linarith
  let z_map : S → E := fun u ↦ Ψ (y_map u)
  have hz_cont : Continuous z_map := hΨ_cont.comp_continuous hy_cont hy_mem_V
  have hz_mem_U : ∀ u : S, z_map u ∈ U_ε := fun u ↦ hΨ_maps (hy_mem_V u)
  have hΦ_z : ∀ u : S, Φ (z_map u) = y_map u := fun u ↦ hRight (hy_mem_V u)
  have hz_not_D : ∀ u : S, z_map u ∉ D := by
    intro u hzD
    have hle : δ₁ ≤ dist (Φ (z_map u)) c - ρ := hx₀_min hzD
    rw [hΦ_z u] at hle
    have hu_norm : ‖(u : E)‖ = 1 := by simp [S]
    have hdist_y : dist (y_map u) c = ρ + δ' := by
      dsimp [y_map]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith), hu_norm, mul_one]
    linarith
  have hz_sub_ne : ∀ u : S, z_map u - c ≠ 0 := by
    intro u h0
    apply hz_not_D u
    rw [Metric.mem_closedBall, dist_eq_norm, h0, norm_zero]
    linarith
  let h : S → S := fun u ↦ unitSphereDir (z_map u - c) (hz_sub_ne u)
  have hh_cont : Continuous h := continuous_unitSphereDir (hz_cont.sub continuous_const) hz_sub_ne
  -- Step 3: Continuous radial extension q : B1 → ball c ρ interpolating 0 ↦ c and S → z_map.
  let r₁ : ℝ := ρ - η / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt_ρ : r₁ < ρ := by dsimp [r₁]; linarith
  let q : B1 → E := collarExtensionMap c r₁ z_map h
  have hq_cont : Continuous q := continuous_collarExtensionMap c hr₁_pos.le hz_cont hh_cont
  have hq_ball : ∀ w : B1, q w ∈ Metric.ball c ρ :=
    collarExtensionMap_mem_ball c hρ hr₁_pos hr₁_lt_ρ h fun u ↦ (hz_mem_U u).2
  -- Step 4: Normalized radial retraction R : B1 → S contradicting Brouwer's no-retraction theorem.
  have hΦq_cont : Continuous (fun w : B1 ↦ Φ (q w)) := hΦ_cont.comp_continuous hq_cont hq_ball
  have hΦq_out : ∀ w : B1, ρ < dist (Φ (q w)) c := by
    intro w
    have hmem : Φ (q w) ∈ (closure (Metric.ball c ρ))ᶜ :=
      hΦ_img (mem_image_of_mem Φ (hq_ball w))
    rwa [hcl_ball, Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hmem
  have hΦq_sub_ne : ∀ w : B1, Φ (q w) - c ≠ 0 := fun w h0 ↦ by
    have hlt := hΦq_out w
    rw [dist_eq_norm, h0, norm_zero] at hlt
    linarith
  let R : C(B1, S) :=
    ⟨fun w ↦ unitSphereDir (Φ (q w) - c) (hΦq_sub_ne w),
      continuous_unitSphereDir (hΦq_cont.sub continuous_const) hΦq_sub_ne⟩
  let e : TopCat.disk.{0} n ≃ₜ B1 := Homeomorph.ulift
  let eS : TopCat.diskBoundary.{0} n ≃ₜ S := Homeomorph.ulift
  let r_disk : C(TopCat.disk.{0} n, TopCat.diskBoundary.{0} n) :=
    (eS.symm : C(S, TopCat.diskBoundary.{0} n)).comp (R.comp e)
  refine (TauCeti.noRetraction_diskBoundary.{0} n).false
    ⟨TopCat.diskBoundaryInclusion n, TopCat.ofHom r_disk, ?_⟩
  ext s
  change eS.symm (R (e (TopCat.diskBoundaryInclusion n s))) = s
  rw [eS.symm_apply_eq]
  have hs_val : (e (TopCat.diskBoundaryInclusion n s) : E) = eS s := rfl
  have hs_norm : ‖(eS s : E)‖ = 1 := by simp [S]
  have hs_ne : (eS s : E) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hs_norm; norm_num at hs_norm
  have he_ne : (e (TopCat.diskBoundaryInclusion n s) : E) ≠ 0 := by
    rw [hs_val]; exact hs_ne
  have hu_eq : unitSphereDir (e (TopCat.diskBoundaryInclusion n s) : E) he_ne = eS s :=
    Subtype.ext (by rw [coe_unitSphereDir, hs_val, hs_norm, inv_one, one_smul])
  have hq_s : q (e (TopCat.diskBoundaryInclusion n s)) = z_map (eS s) := by
    dsimp only [q]
    rw [collarExtensionMap_of_norm_eq_one c r₁ z_map h (by rw [hs_val, hs_norm]) he_ne, hu_eq]
  apply Subtype.ext
  change (unitSphereDir (Φ (q (e (TopCat.diskBoundaryInclusion n s))) - c)
    (hΦq_sub_ne _) : E) = (eS s : E)
  rw [coe_unitSphereDir, hq_s, hΦ_z (eS s)]
  dsimp [y_map]
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
    hs_norm, mul_one, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]

end Obstructions

end EuclideanGeometry
