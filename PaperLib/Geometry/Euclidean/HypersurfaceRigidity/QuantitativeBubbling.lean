module

public import PaperLib.Geometry.HypersurfaceRigidity.TorsionDeficit
public import PaperLib.Meta.Megatheorem
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Ciraolo–Maggi Quantitative Bubbling and Near-Tangency

Quantitative multi-bubble stability, graphical away-from-necks decomposition, quantitative
near-tangency of multi-bubble arrays, connectedness sharpness, and exterior volume density
collapse to a single ball for almost constant mean curvature domains in
`EuclideanSpace ℝ (Fin (n + 1))`.

## Main declarations

* `PaperLib.HypersurfaceRigidity.unitBallUnion`, `PaperLib.HypersurfaceRigidity.unitBallUnion_def`,
  `PaperLib.HypersurfaceRigidity.mem_unitBallUnion_iff`,
  `PaperLib.HypersurfaceRigidity.isOpen_unitBallUnion`,
  `PaperLib.HypersurfaceRigidity.isBounded_unitBallUnion`,
  `PaperLib.HypersurfaceRigidity.disjoint_unitBall_iff_two_le_dist`,
  `PaperLib.HypersurfaceRigidity.frontier_unitBallUnion_subset`,
  `PaperLib.HypersurfaceRigidity.euclideanVolume_unitBallUnion_eq`,
  `PaperLib.HypersurfaceRigidity.euclideanPerimeter_unitBallUnion_eq`,
  `PaperLib.HypersurfaceRigidity.bubblingRatio_unitBallUnion_eq`:
  finite unions of unit balls, disjointness/frontier characterizations, and volume, perimeter,
  and bubbling-ratio evaluations.
* `PaperLib.HypersurfaceRigidity.IsSphericalCap`,
  `PaperLib.HypersurfaceRigidity.isSphericalCap_iff`,
  `PaperLib.HypersurfaceRigidity.isSphericalCap_sphere_inter_closedBall`,
  `PaperLib.HypersurfaceRigidity.not_isSphericalCap_empty`,
  `PaperLib.HypersurfaceRigidity.normalGraphMap`,
  `PaperLib.HypersurfaceRigidity.normalGraphMap_def`,
  `PaperLib.HypersurfaceRigidity.normalGraphMap_apply`,
  `PaperLib.HypersurfaceRigidity.normalGraphMap_zero`: spherical caps and normal graph
  parameterizations.
* `PaperLib.HypersurfaceRigidity.CiraoloMaggiBubblingConclusion`,
  `PaperLib.HypersurfaceRigidity.ciraoloMaggiBubblingConclusion_iff`,
  `PaperLib.HypersurfaceRigidity.ciraoloMaggiBubblingConclusion_unitBall`,
  `PaperLib.HypersurfaceRigidity.not_ciraoloMaggiBubblingConclusion_empty`,
  `PaperLib.HypersurfaceRigidity.exists_smoothPortion_two_tangent_balls`:
  seven-estimate multi-bubble stability conclusion with componentwise `C^{1, γ}` tangential-gradient
  Hölder bounds on each spherical piece `S₀ ∩ ∂B₁(z)` (`z ∈ J`), with unit-ball and two-ball
  witnesses.
* `PaperLib.HypersurfaceRigidity.HasExteriorDensity`,
  `PaperLib.HypersurfaceRigidity.hasExteriorDensity_iff`,
  `PaperLib.HypersurfaceRigidity.hasExteriorDensity_unitBall`,
  `PaperLib.HypersurfaceRigidity.not_hasExteriorDensity_unitBall_of_one_lt`,
  `PaperLib.HypersurfaceRigidity.near_tangency_two_tangent_balls`,
  `PaperLib.HypersurfaceRigidity.exists_near_tangent_center_of_connected`,
  `PaperLib.HypersurfaceRigidity.near_tangency_of_bubblingConclusion`,
  `PaperLib.HypersurfaceRigidity.card_eq_one_of_exterior_density`,
  `PaperLib.HypersurfaceRigidity.proposition_2_2_part_ii`,
  `PaperLib.HypersurfaceRigidity.two_separated_balls_not_near_tangent`:
  standard Lean axioms near-tangency, exterior-density collapse, and disconnected sharpness
  counterexample.
* `PaperLib.HypersurfaceRigidity.ciraolo_maggi_bubbling`,
  `PaperLib.HypersurfaceRigidity.ciraolo_maggi_multi_bubble`,
  `PaperLib.HypersurfaceRigidity.ciraolo_maggi_exterior_density_single_ball`:
  canonical Ciraolo–Maggi megatheorem and tagged multi-bubble / exterior-density corollaries.
-/

public section

open HypersurfaceRigidity

namespace PaperLib.HypersurfaceRigidity

open MeasureTheory Metric Set
open scoped Pointwise Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### Auxiliary topological and measure-theoretic lemmas -/

private lemma frontier_biUnion_finset_subset {ι X : Type*} [TopologicalSpace X]
    (J : Finset ι) (S : ι → Set X) :
    frontier (⋃ j ∈ J, S j) ⊆ ⋃ j ∈ J, frontier (S j) := fun _ hx ↦ by
  rcases mem_iUnion₂.mp ((Set.Finite.closure_biUnion J.finite_toSet S) ▸ hx.1) with ⟨j, hj, hxj⟩
  exact mem_iUnion₂.mpr ⟨j, hj, hxj, fun hin ↦ hx.2 (interior_mono (subset_biUnion_of_mem hj) hin)⟩

private lemma diam_unitBall_pos (n : ℕ) : 0 < diam (ball (0 : Euc[n + 1]) 1) := by
  have hd : (1 / 2 : ℝ) ≤ diam (ball (0 : Euc[n + 1]) 1) := by
    have h2 := dist_le_diam_of_mem isBounded_ball (mem_ball_self zero_lt_one)
      (y := (1 / 2 : ℝ) • e[(0 : Fin (n + 1))]) (by
        rw [mem_ball, dist_zero_right, norm_smul, PiLp.norm_single]; norm_num)
    simpa [dist_zero_left, norm_smul, PiLp.norm_single] using h2
  linarith

private lemma subset_of_isPreconnected_disjoint_frontier {X : Type*} [TopologicalSpace X]
    {B Ω : Set X} {y₀ : X} (hB : IsPreconnected B) (hyB : y₀ ∈ B) (hyΩ : y₀ ∈ Ω)
    (hdisj : Disjoint B (frontier Ω)) : B ⊆ Ω := fun x hx ↦ by
  have hsub : B ⊆ interior Ω ∪ (closure Ω)ᶜ := fun z hz ↦ (em (z ∈ closure Ω)).elim
    (fun hcl ↦ Or.inl (by_contra fun hni ↦ Set.disjoint_left.mp hdisj hz ⟨hcl, hni⟩)) Or.inr
  rcases hsub hx with hin | hnc
  · exact interior_subset hin
  · have hy_int : y₀ ∈ interior Ω :=
      by_contra fun hni ↦ Set.disjoint_left.mp hdisj hyB ⟨subset_closure hyΩ, hni⟩
    rcases hB _ _ isOpen_interior isClosed_closure.isOpen_compl hsub
      ⟨y₀, hyB, hy_int⟩ ⟨x, hx, hnc⟩ with ⟨_, _, hz1, hz2⟩
    exact absurd (subset_closure (interior_subset hz1)) hz2

private lemma volume_lt_top_of_isBounded {n : ℕ} {S : Set Euc[n + 1]}
    (hS : Bornology.IsBounded S) : volume S ≠ ⊤ :=
  let ⟨_, hR⟩ := hS.subset_closedBall 0
  ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hR)

private lemma frontier_nonempty_of_nonempty_isBounded {n : ℕ} {S : Set Euc[n + 1]}
    (hne : S.Nonempty) (hbdd : Bornology.IsBounded S) : (frontier S).Nonempty := by
  rcases hne with ⟨x₀, hx₀⟩; rcases hbdd.subset_closedBall x₀ with ⟨R, hR⟩
  let y₀ := x₀ + (max R 0 + 1) • e[(0 : Fin (n + 1))]
  have hy₀ : y₀ ∉ S := fun hyS ↦ by
    have hmem := hR hyS
    simp only [y₀, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single,
      Real.norm_eq_abs, abs_one, mul_one, abs_of_pos (by positivity : 0 < max R 0 + 1)] at hmem
    linarith [le_max_left R 0]
  by_contra hfr; rw [Set.not_nonempty_iff_eq_empty] at hfr
  exact hy₀ (subset_of_isPreconnected_disjoint_frontier isPreconnected_univ
    (mem_univ x₀) hx₀ (by simp [hfr]) (mem_univ y₀))

/-! ### Section 1: Finite unit ball unions, spherical caps, and normal graph maps -/

section UnitBallUnion
variable {n : ℕ}

/-- The union `⋃ z ∈ J, B(z, 1)` of open unit balls centered at a finite set `J`. -/
@[expose] noncomputable def unitBallUnion (J : Finset Euc[n + 1]) : Set Euc[n + 1] :=
  ⋃ z ∈ J, ball z 1

/-- Definitional unfolding of `unitBallUnion`. -/
lemma unitBallUnion_def (J : Finset Euc[n + 1]) : unitBallUnion J = ⋃ z ∈ J, ball z 1 := rfl

/-- Membership characterization for `unitBallUnion`. -/
lemma mem_unitBallUnion_iff (J : Finset Euc[n + 1]) (x : Euc[n + 1]) :
    x ∈ unitBallUnion J ↔ ∃ z ∈ J, dist x z < 1 := by simp [unitBallUnion]

/-- A finite union of open unit balls is open. -/
theorem isOpen_unitBallUnion (J : Finset Euc[n + 1]) : IsOpen (unitBallUnion J) :=
  isOpen_biUnion fun _ _ ↦ isOpen_ball

/-- A finite union of open unit balls is bounded. -/
theorem isBounded_unitBallUnion (J : Finset Euc[n + 1]) : Bornology.IsBounded (unitBallUnion J) :=
  (Bornology.isBounded_biUnion_finset J).mpr fun _ _ ↦ isBounded_ball

/-- Two open unit balls are disjoint iff the distance between their centers is `≥ 2`. -/
theorem disjoint_unitBall_iff_two_le_dist (z₁ z₂ : Euc[n + 1]) :
    Disjoint (ball z₁ 1) (ball z₂ 1) ↔ 2 ≤ dist z₁ z₂ := by
  refine ⟨fun hdisj ↦ by_contra fun hlt ↦ ?_, fun hle ↦ Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_⟩
  · push Not at hlt
    have hmid : ∀ a b : Euc[n + 1], dist ((2 : ℝ)⁻¹ • (a + b)) a = dist a b / 2 := fun a b ↦ by
      rw [dist_eq_norm, show (2 : ℝ)⁻¹ • (a + b) - a = (2 : ℝ)⁻¹ • (b - a) by module, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ← dist_eq_norm, dist_comm,
        div_eq_inv_mul]
    exact Set.disjoint_left.mp hdisj (by rw [mem_ball, hmid z₁ z₂]; linarith)
      (by rw [mem_ball, add_comm z₁ z₂, hmid z₂ z₁, dist_comm]; linarith)
  · rw [mem_ball] at hy₁ hy₂; linarith [dist_comm z₁ y ▸ dist_triangle z₁ y z₂]

/-- The frontier of `unitBallUnion J` is contained in the union of the unit spheres over `J`. -/
theorem frontier_unitBallUnion_subset (J : Finset Euc[n + 1]) :
    frontier (unitBallUnion J) ⊆ ⋃ z ∈ J, sphere z 1 :=
  (frontier_biUnion_finset_subset J fun z ↦ ball z 1).trans
    (iUnion₂_mono fun z _ ↦ (frontier_ball z one_ne_zero).subset)

private lemma pairwise_disjoint_closure_unitBall (J : Finset Euc[n + 1])
    (hsep : (J : Set Euc[n + 1]).Pairwise fun z₁ z₂ ↦ 2 < dist z₁ z₂) :
    (J : Set Euc[n + 1]).Pairwise (Function.onFun Disjoint fun z ↦ closure (ball z 1)) := by
  intro z₁ hz₁ z₂ hz₂ hne; change Disjoint (closure (ball z₁ 1)) (closure (ball z₂ 1))
  rw [closure_ball z₁ one_ne_zero, closure_ball z₂ one_ne_zero, Set.disjoint_left]
  intro y hy₁ hy₂; rw [mem_closedBall] at hy₁ hy₂
  linarith [hsep hz₁ hz₂ hne, dist_comm z₁ y ▸ dist_triangle z₁ y z₂]

/-- When centers in `J` are pairwise at distance `> 2`, `frontier (unitBallUnion J)` equals the
union of the corresponding unit spheres. -/
theorem frontier_unitBallUnion_eq_of_strictly_separated (J : Finset Euc[n + 1])
    (hsep : (J : Set Euc[n + 1]).Pairwise fun z₁ z₂ ↦ 2 < dist z₁ z₂) :
    frontier (unitBallUnion J) = ⋃ z ∈ J, sphere z 1 := by
  rw [unitBallUnion_def, frontier_biUnion_of_disjoint_closure J _
    (pairwise_disjoint_closure_unitBall J hsep)]
  exact iUnion₂_congr fun z _ ↦ frontier_ball z one_ne_zero

/-- Volume of a pairwise disjoint union of `J.card` unit balls is `J.card * unitBallVolume n`. -/
theorem euclideanVolume_unitBallUnion_eq (J : Finset Euc[n + 1])
    (hdisj : (J : Set Euc[n + 1]).Pairwise (Function.onFun Disjoint fun z ↦ ball z 1)) :
    euclideanVolume n (unitBallUnion J) = (J.card : ℝ) * unitBallVolume n := by
  rw [unitBallUnion_def, euclideanVolume_biUnion_of_disjoint n J _ hdisj
    (fun _ _ ↦ measurableSet_ball) (fun _ _ ↦ measure_ball_lt_top.ne)]
  simp [euclideanVolume_ball_eq n _ zero_lt_one]

/-- Perimeter of a strictly separated union of `J.card` unit balls equals
`J.card * unitBallPerimeter n`. -/
theorem euclideanPerimeter_unitBallUnion_eq (J : Finset Euc[n + 1])
    (hsep : (J : Set Euc[n + 1]).Pairwise fun z₁ z₂ ↦ 2 < dist z₁ z₂) :
    euclideanPerimeter n (unitBallUnion J) = (J.card : ℝ) * unitBallPerimeter n := by
  rw [unitBallUnion_def, euclideanPerimeter_biUnion_of_disjoint_closure n J _
    (pairwise_disjoint_closure_unitBall J hsep)
    (fun z _ ↦ measure_frontier_ball_ne_top n z zero_lt_one)]
  simp [euclideanPerimeter_ball_eq n _ zero_lt_one]

/-- A nonempty strictly separated union of `J.card` unit balls has bubbling ratio `J.card`. -/
theorem bubblingRatio_unitBallUnion_eq (J : Finset Euc[n + 1]) (hJ : J.Nonempty)
    (hsep : (J : Set Euc[n + 1]).Pairwise fun z₁ z₂ ↦ 2 < dist z₁ z₂) :
    bubblingRatio n (unitBallUnion J) = (J.card : ℝ) := by
  rw [unitBallUnion_def]
  exact bubblingRatio_disjoint_equal_balls n J id hJ zero_lt_one (by simpa using hsep)

end UnitBallUnion

/-- A spherical cap on a unit sphere in `ℝ^{n+1}` is `sphere z 1 ∩ closedBall x₀ ρ` with
`x₀ ∈ sphere z 1` and `ρ > 0`. -/
@[expose] def IsSphericalCap (n : ℕ) (S : Set Euc[n + 1]) : Prop :=
  ∃ z : Euc[n + 1], ∃ x₀ ∈ sphere z 1, ∃ ρ > 0, S = sphere z 1 ∩ closedBall x₀ ρ

/-- Definitional unfolding of `IsSphericalCap`. -/
lemma isSphericalCap_iff (n : ℕ) (S : Set Euc[n + 1]) : IsSphericalCap n S ↔
    ∃ z : Euc[n + 1], ∃ x₀ ∈ sphere z 1, ∃ ρ > 0, S = sphere z 1 ∩ closedBall x₀ ρ := Iff.rfl

/-- `sphere z 1 ∩ closedBall x₀ ρ` (`x₀ ∈ sphere z 1`, `ρ > 0`) is a spherical cap. -/
theorem isSphericalCap_sphere_inter_closedBall (n : ℕ) (z : Euc[n + 1]) {x₀ : Euc[n + 1]}
    (hx₀ : x₀ ∈ sphere z 1) {ρ : ℝ} (hρ : 0 < ρ) :
    IsSphericalCap n (sphere z 1 ∩ closedBall x₀ ρ) := ⟨z, x₀, hx₀, ρ, hρ, rfl⟩

/-- Every unit sphere in `ℝ^{n+1}` is itself a spherical cap (taking `ρ = 2`). -/
theorem isSphericalCap_sphere (n : ℕ) (z : Euc[n + 1]) : IsSphericalCap n (sphere z 1) := by
  let x₀ := z + e[(0 : Fin (n + 1))]
  have hx₀s : x₀ ∈ sphere z 1 := by rw [mem_sphere_iff_norm]; simp [x₀, PiLp.norm_single]
  have heq : sphere z 1 = sphere z 1 ∩ closedBall x₀ 2 := by
    refine Subset.antisymm (fun x hx ↦ ⟨hx, mem_closedBall.mpr ?_⟩) inter_subset_left
    have hx₀ : dist z x₀ = 1 := by rw [dist_comm]; exact mem_sphere.mp hx₀s
    linarith [dist_triangle x z x₀, mem_sphere.mp hx]
  exact heq.symm ▸ isSphericalCap_sphere_inter_closedBall n z hx₀s two_pos

/-- The empty set is not a spherical cap. -/
theorem not_isSphericalCap_empty (n : ℕ) : ¬ IsSphericalCap n ∅ := by
  rintro ⟨_, x₀, hx₀, _, hρ, h⟩; exact (h ▸ ⟨hx₀, mem_closedBall_self hρ.le⟩ : x₀ ∈ (∅ : Set _))

/-- The normal graph parameterization map `x ↦ x + ψ(x) ν(x)` over a hypersurface. -/
@[expose] def normalGraphMap {n : ℕ} (ψ : Euc[n + 1] → ℝ) (ν : Euc[n + 1] → Euc[n + 1])
    (x : Euc[n + 1]) : Euc[n + 1] := x + ψ x • ν x

/-- Definitional unfolding of `normalGraphMap`. -/
lemma normalGraphMap_def {n : ℕ} (ψ : Euc[n + 1] → ℝ) (ν : Euc[n + 1] → Euc[n + 1]) :
    normalGraphMap ψ ν = fun x ↦ x + ψ x • ν x := rfl

/-- Pointwise evaluation of `normalGraphMap`. -/
@[simp] lemma normalGraphMap_apply {n : ℕ} (ψ : Euc[n + 1] → ℝ) (ν : Euc[n + 1] → Euc[n + 1])
    (x : Euc[n + 1]) : normalGraphMap ψ ν x = x + ψ x • ν x := rfl

/-- The normal graph map of the zero function is the identity. -/
lemma normalGraphMap_zero {n : ℕ} (ν : Euc[n + 1] → Euc[n + 1]) (x : Euc[n + 1]) :
    normalGraphMap (fun _ ↦ (0 : ℝ)) ν x = x := by simp [normalGraphMap_apply]

/-! ### Section 2: Quantitative bubbling conclusion and witnesses (under standard Lean axioms) -/

/-- Seven-estimate quantitative bubbling conclusion for `Ω ⊆ ℝ^{n+1}` approximated by a disjoint
union `G = unitBallUnion J` of at most `L` unit balls, with componentwise `C^{1, γ}`
tangential-gradient Hölder seminorm `≤ Cγ γ` on each spherical piece `S₀ ∩ sphere z 1` (`z ∈ J`). -/
@[expose] def CiraoloMaggiBubblingConclusion (n L : ℕ) (α C : ℝ) (Cγ : ℝ → ℝ)
    (Ω : Set Euc[n + 1]) (H : Euc[n + 1] → ℝ) (J : Finset Euc[n + 1]) : Prop :=
  let G := unitBallUnion J; let δ := cmcDeficit n Ω H
  0 < euclideanVolume n Ω ∧ 0 < euclideanPerimeter n Ω ∧ 0 < diam Ω ∧
    hausdorffEDist (frontier Ω) (frontier G) ≠ ⊤ ∧
    (J : Set Euc[n + 1]).Pairwise (Function.onFun Disjoint fun z ↦ ball z 1) ∧
    J.card ≤ L ∧
    euclideanVolume n (symmDiff Ω G) / euclideanVolume n Ω ≤ C * (L : ℝ) ^ 2 * δ ^ α ∧
    |euclideanPerimeter n Ω - (J.card : ℝ) * unitBallPerimeter n| / euclideanPerimeter n Ω ≤
      C * (L : ℝ) ^ 2 * δ ^ α ∧
    (∀ x ∈ frontier G, infDist x (frontier Ω) / diam Ω ≤ C * (L : ℝ) * δ ^ α) ∧
    hausdorffDist (frontier Ω) (frontier G) / diam Ω ≤
      C * (L : ℝ) ^ ((3 : ℝ) / n) * δ ^ (α / (4 * (n : ℝ) ^ 2 * (n + 1))) ∧
    ∃ S₀, (∃ U, IsOpen U ∧ S₀ = U ∩ frontier G) ∧
      ∃ caps : Finset (Set Euc[n + 1]),
        (∀ S ∈ caps, IsSphericalCap n S ∧ diam S ≤ C * δ ^ (α / (4 * (n + 1 : ℝ)))) ∧
        frontier G \ S₀ ⊆ ⋃ S ∈ caps, S ∧ (caps.card : ℝ) ≤ C * (L : ℝ) ∧
      ∃ ψ, (∃ W, IsOpen W ∧ S₀ ⊆ W ∧ ContDiffOn ℝ 1 ψ W) ∧
        ∃ νG, (∀ x ∈ S₀, ∃! z ∈ J, x ∈ sphere z 1) ∧
          (∀ x ∈ S₀, ∀ z ∈ J, x ∈ sphere z 1 → νG x = x - z) ∧
          normalGraphMap ψ νG '' S₀ ⊆ frontier Ω ∧
          (∀ γ ∈ Ioo (0 : ℝ) 1,
            (∀ x ∈ S₀, |ψ x| ≤ Cγ γ ∧ ‖tangentialGrad νG ψ x‖ ≤ Cγ γ) ∧
            ∀ z ∈ J, ∀ x ∈ S₀ ∩ sphere z 1, ∀ y ∈ S₀ ∩ sphere z 1,
              ‖tangentialGrad νG ψ x - tangentialGrad νG ψ y‖ ≤
                Cγ γ * dist x y ^ γ) ∧
          (∀ x ∈ S₀, |ψ x| / diam Ω ≤ C * (L : ℝ) * δ ^ α) ∧
          (∀ x ∈ S₀, ‖tangentialGrad νG ψ x‖ ≤
            C * (L : ℝ) ^ ((2 : ℝ) / n) * δ ^ (α / (8 * (n : ℝ) * (n + 1)))) ∧
          μHE[n] (frontier Ω \ normalGraphMap ψ νG '' S₀) ≠ ⊤ ∧
          (μHE[n] (frontier Ω \ normalGraphMap ψ νG '' S₀)).toReal / euclideanPerimeter n Ω ≤
            C * (L : ℝ) ^ ((4 : ℝ) / n) * δ ^ (α / (4 * (n : ℝ) * (n + 1)))

/-- Definitional unfolding of `CiraoloMaggiBubblingConclusion`. -/
lemma ciraoloMaggiBubblingConclusion_iff (n L : ℕ) (α C : ℝ) (Cγ : ℝ → ℝ)
    (Ω : Set Euc[n + 1]) (H : Euc[n + 1] → ℝ) (J : Finset Euc[n + 1]) :
    CiraoloMaggiBubblingConclusion n L α C Cγ Ω H J ↔
      let G := unitBallUnion J; let δ := cmcDeficit n Ω H
      0 < euclideanVolume n Ω ∧ 0 < euclideanPerimeter n Ω ∧ 0 < diam Ω ∧
        hausdorffEDist (frontier Ω) (frontier G) ≠ ⊤ ∧
        (J : Set Euc[n + 1]).Pairwise (Function.onFun Disjoint fun z ↦ ball z 1) ∧
        J.card ≤ L ∧
        euclideanVolume n (symmDiff Ω G) / euclideanVolume n Ω ≤ C * (L : ℝ) ^ 2 * δ ^ α ∧
        |euclideanPerimeter n Ω - (J.card : ℝ) * unitBallPerimeter n| / euclideanPerimeter n Ω ≤
          C * (L : ℝ) ^ 2 * δ ^ α ∧
        (∀ x ∈ frontier G, infDist x (frontier Ω) / diam Ω ≤ C * (L : ℝ) * δ ^ α) ∧
        hausdorffDist (frontier Ω) (frontier G) / diam Ω ≤
          C * (L : ℝ) ^ ((3 : ℝ) / n) * δ ^ (α / (4 * (n : ℝ) ^ 2 * (n + 1))) ∧
        ∃ S₀, (∃ U, IsOpen U ∧ S₀ = U ∩ frontier G) ∧
          ∃ caps : Finset (Set Euc[n + 1]),
            (∀ S ∈ caps, IsSphericalCap n S ∧ diam S ≤ C * δ ^ (α / (4 * (n + 1 : ℝ)))) ∧
            frontier G \ S₀ ⊆ ⋃ S ∈ caps, S ∧ (caps.card : ℝ) ≤ C * (L : ℝ) ∧
          ∃ ψ, (∃ W, IsOpen W ∧ S₀ ⊆ W ∧ ContDiffOn ℝ 1 ψ W) ∧
            ∃ νG, (∀ x ∈ S₀, ∃! z ∈ J, x ∈ sphere z 1) ∧
              (∀ x ∈ S₀, ∀ z ∈ J, x ∈ sphere z 1 → νG x = x - z) ∧
              normalGraphMap ψ νG '' S₀ ⊆ frontier Ω ∧
              (∀ γ ∈ Ioo (0 : ℝ) 1,
                (∀ x ∈ S₀, |ψ x| ≤ Cγ γ ∧ ‖tangentialGrad νG ψ x‖ ≤ Cγ γ) ∧
                ∀ z ∈ J, ∀ x ∈ S₀ ∩ sphere z 1, ∀ y ∈ S₀ ∩ sphere z 1,
                  ‖tangentialGrad νG ψ x - tangentialGrad νG ψ y‖ ≤
                    Cγ γ * dist x y ^ γ) ∧
              (∀ x ∈ S₀, |ψ x| / diam Ω ≤ C * (L : ℝ) * δ ^ α) ∧
              (∀ x ∈ S₀, ‖tangentialGrad νG ψ x‖ ≤
                C * (L : ℝ) ^ ((2 : ℝ) / n) * δ ^ (α / (8 * (n : ℝ) * (n + 1)))) ∧
              μHE[n] (frontier Ω \ normalGraphMap ψ νG '' S₀) ≠ ⊤ ∧
              (μHE[n] (frontier Ω \ normalGraphMap ψ νG '' S₀)).toReal / euclideanPerimeter n Ω ≤
                C * (L : ℝ) ^ ((4 : ℝ) / n) * δ ^ (α / (4 * (n : ℝ) * (n + 1))) := Iff.rfl

/-- `Metric.ball 0 1` satisfies `CiraoloMaggiBubblingConclusion` with `J = {0}` and `ψ = 0`. -/
theorem ciraoloMaggiBubblingConclusion_unitBall (n L : ℕ) (hL : 1 ≤ L) {α C : ℝ} {Cγ : ℝ → ℝ}
    (hC : 0 < C) (hCγ : ∀ γ ∈ Ioo (0 : ℝ) 1, 0 ≤ Cγ γ) (H : Euc[n + 1] → ℝ) :
    CiraoloMaggiBubblingConclusion n L α C Cγ (ball (0 : Euc[n + 1]) 1) H {0} := by
  have hδ := cmcDeficit_nonneg n (ball (0 : Euc[n + 1]) 1) H
  have himg : normalGraphMap (fun _ ↦ (0 : ℝ)) (fun x ↦ x) '' frontier (ball (0 : Euc[n + 1]) 1) =
      frontier (ball (0 : Euc[n + 1]) 1) := by ext y; simp
  rw [ciraoloMaggiBubblingConclusion_iff]; dsimp only
  rw [show unitBallUnion ({0} : Finset Euc[n + 1]) = ball 0 1 by simp [unitBallUnion_def]]
  refine ⟨euclideanVolume_ball_pos n 0 zero_lt_one, euclideanPerimeter_ball_pos n 0 zero_lt_one,
    diam_unitBall_pos n, by simp, by simp, by simpa using hL, ?_, ?_, ?_, ?_,
    frontier (ball 0 1), ⟨univ, isOpen_univ, by simp⟩, ∅,
    by simp, by simp, by simpa using mul_nonneg hC.le (Nat.cast_nonneg L),
    fun _ ↦ 0, ⟨univ, isOpen_univ, subset_univ _, contDiff_const.contDiffOn⟩,
    fun x ↦ x, ?_, fun _ _ z hz _ ↦ by rw [Finset.mem_singleton.mp hz, sub_zero],
    fun _ ⟨x, hx, h⟩ ↦ h ▸ by simpa [normalGraphMap_zero] using hx, ?_,
    fun _ _ ↦ by rw [abs_zero, zero_div]; positivity,
    fun _ _ ↦ by rw [tangentialGrad_const, norm_zero]; positivity,
    by rw [himg, Set.sdiff_self, measure_empty]; exact ENNReal.zero_ne_top,
    by rw [himg, Set.sdiff_self, measure_empty, ENNReal.toReal_zero, zero_div]; positivity⟩
  · rw [show euclideanVolume n (symmDiff (ball (0 : Euc[n + 1]) 1) (ball 0 1)) = 0
      by simp [euclideanVolume_def], zero_div]; positivity
  · rw [Finset.card_singleton, Nat.cast_one, one_mul, ← unitBallPerimeter_def, sub_self, abs_zero,
      zero_div]; positivity
  · intro x hx; rw [infDist_zero_of_mem hx, zero_div]; positivity
  · rw [hausdorffDist_self_zero, zero_div]; positivity
  · intro x hx; rw [frontier_ball (0 : Euc[n + 1]) one_ne_zero] at hx
    exact ⟨0, ⟨Finset.mem_singleton_self 0, hx⟩, fun z hz ↦ Finset.mem_singleton.mp hz.1⟩
  · intro γ hγ; have hγ0 : 0 ≤ Cγ γ := hCγ γ hγ
    refine ⟨fun _ _ ↦ ⟨by simpa using hγ0, by simp [hγ0]⟩, fun _ _ _ _ _ _ ↦ ?_⟩
    simp only [tangentialGrad_const, sub_self, norm_zero]
    exact mul_nonneg hγ0 (Real.rpow_nonneg dist_nonneg _)

/-- The empty domain cannot satisfy `CiraoloMaggiBubblingConclusion` (it has zero volume). -/
theorem not_ciraoloMaggiBubblingConclusion_empty (n L : ℕ) (α C : ℝ) (Cγ : ℝ → ℝ)
    (H : Euc[n + 1] → ℝ) (J : Finset Euc[n + 1]) :
    ¬ CiraoloMaggiBubblingConclusion n L α C Cγ ∅ H J := fun h ↦ by
  have h0 : euclideanVolume n (∅ : Set Euc[n + 1]) = 0 := by simp [euclideanVolume_def]
  linarith [h.1]

private lemma twoTangentBalls_props (n : ℕ) :
    let e₀ : Euc[n + 1] := e[(0 : Fin (n + 1))]
    let J : Finset Euc[n + 1] := {0, (2 : ℝ) • e₀}
    ‖e₀‖ = 1 ∧ dist (0 : Euc[n + 1]) ((2 : ℝ) • e₀) = 2 ∧
      (0 : Euc[n + 1]) ≠ (2 : ℝ) • e₀ ∧ 2 ≤ J.card ∧
      (J : Set Euc[n + 1]).Pairwise (Function.onFun Disjoint fun z ↦ ball z 1) := by
  dsimp only; set e₀ : Euc[n + 1] := e[(0 : Fin (n + 1))]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hd : dist (0 : Euc[n + 1]) ((2 : ℝ) • e₀) = 2 := by
    rw [dist_zero_left, norm_smul, he₀]; norm_num
  have hne : (0 : Euc[n + 1]) ≠ (2 : ℝ) • e₀ := fun h0 ↦ by rw [h0, dist_self] at hd; norm_num at hd
  refine ⟨he₀, hd, hne, by rw [Finset.card_pair hne], fun z₁ hz₁ z₂ hz₂ h12 ↦ ?_⟩
  change Disjoint (ball z₁ 1) (ball z₂ 1); rw [disjoint_unitBall_iff_two_le_dist]
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
  rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl <;>
    first | exact absurd rfl h12 | exact hd.ge | (rw [dist_comm]; exact hd.ge)

/-- Two tangent disjoint unit balls `B(0, 1)` and `B(2 e₀, 1)` with a spherical-cap excision of
radius `r ∈ (0, 2)` around `e₀` admit a nonempty relatively open smooth portion `S₀ ⊆ frontier G`
carrying the exact outward unit-sphere normal while `frontier G \ S₀` is covered by two caps. -/
theorem exists_smoothPortion_two_tangent_balls (n : ℕ) {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    let e₀ : Euc[n + 1] := e[(0 : Fin (n + 1))]
    let J : Finset Euc[n + 1] := {0, (2 : ℝ) • e₀}
    let G := unitBallUnion J
    (J : Set Euc[n + 1]).Pairwise (Function.onFun Disjoint fun z ↦ ball z 1) ∧
    dist (0 : Euc[n + 1]) ((2 : ℝ) • e₀) = 2 ∧
    ∃ S₀ : Set Euc[n + 1], S₀.Nonempty ∧ (∃ U, IsOpen U ∧ S₀ = U ∩ frontier G) ∧
      (∃ caps : Finset (Set Euc[n + 1]),
        (∀ S ∈ caps, IsSphericalCap n S) ∧ frontier G \ S₀ ⊆ ⋃ S ∈ caps, S) ∧
      ∃ νG : Euc[n + 1] → Euc[n + 1], (∀ x ∈ S₀, ∃! z ∈ J, x ∈ sphere z 1) ∧
        (∀ x ∈ S₀, ∀ z ∈ J, x ∈ sphere z 1 → νG x = x - z) := by
  classical
  dsimp only
  set e₀ : Euc[n + 1] := e[(0 : Fin (n + 1))]; set c₂ := (2 : ℝ) • e₀
  set J : Finset Euc[n + 1] := {0, c₂}; set G := unitBallUnion J
  obtain ⟨he₀, hdist02, _, _, hdisj⟩ := twoTangentBalls_props n
  have huniq : ∀ x, x ∈ sphere 0 1 → x ∈ sphere c₂ 1 → x = e₀ := by
    intro x hx0 hx2; rw [mem_sphere_zero_iff_norm] at hx0; rw [mem_sphere_iff_norm] at hx2
    have hsq2 := norm_sub_sq_real x c₂
    rw [hx0, hx2, show ‖c₂‖ = 2 by simpa [dist_zero_left] using hdist02,
      show inner ℝ x c₂ = 2 * inner ℝ x e₀ by simp [c₂, real_inner_smul_right]] at hsq2
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by rw [norm_sub_sq_real, hx0, he₀]; linarith)))
  set U := (closedBall e₀ r)ᶜ; set S₀ := U ∩ frontier G
  have hneS₀ : S₀.Nonempty := ⟨-e₀, by
      rw [mem_compl_iff, mem_closedBall, not_le, dist_eq_norm,
        show -e₀ - e₀ = (-2 : ℝ) • e₀ by module, norm_smul, he₀]; norm_num; exact hr2,
    closure_mono (subset_biUnion_of_mem (u := fun z ↦ ball z 1) (Finset.mem_insert_self _ _))
      (by rw [closure_ball _ one_ne_zero, mem_closedBall, dist_zero_right, norm_neg, he₀]),
    by rw [(isOpen_unitBallUnion J).interior_eq]; intro hmem
       rcases (mem_unitBallUnion_iff J (-e₀)).mp hmem with ⟨z, hz, hdz⟩
       rcases Finset.mem_insert.mp hz with rfl | hz
       · rw [dist_zero_right, norm_neg, he₀] at hdz; linarith
       · rw [Finset.mem_singleton.mp hz, dist_eq_norm,
           show -e₀ - c₂ = (-3 : ℝ) • e₀ by simp only [c₂]; module,
           norm_smul, he₀] at hdz; norm_num at hdz⟩
  set cap₁ := sphere (0 : Euc[n + 1]) 1 ∩ closedBall e₀ r; set cap₂ := sphere c₂ 1 ∩ closedBall e₀ r
  refine ⟨hdisj, hdist02, S₀, hneS₀, ⟨U, isClosed_closedBall.isOpen_compl, rfl⟩,
    ⟨{cap₁, cap₂}, fun S hS ↦ ?_, fun x ⟨hxfr, hxnS₀⟩ ↦ ?_⟩,
    fun x ↦ if dist x 0 = 1 then x else x - c₂,
    fun x ⟨hxU, hxfr⟩ ↦ ?_, fun x ⟨hxU, _⟩ z hz hxz ↦ ?_⟩
  · rcases Finset.mem_insert.mp hS with rfl | hS
    · exact isSphericalCap_sphere_inter_closedBall n 0
        (by rw [mem_sphere_zero_iff_norm]; exact he₀) hr0
    · rw [Finset.mem_singleton.mp hS]; exact isSphericalCap_sphere_inter_closedBall n c₂
        (by rw [mem_sphere_iff_norm, show e₀ - c₂ = -e₀ by simp only [c₂]; module, norm_neg]
            exact he₀) hr0
  · have hxball : x ∈ closedBall e₀ r := by_contra fun hnot ↦ hxnS₀ ⟨hnot, hxfr⟩
    rcases mem_iUnion₂.mp (frontier_unitBallUnion_subset J hxfr) with ⟨z, hz, hxz⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact mem_iUnion₂.mpr ⟨cap₁, Finset.mem_insert_self _ _, hxz, hxball⟩
    · exact mem_iUnion₂.mpr ⟨cap₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        Finset.mem_singleton.mp hz ▸ hxz, hxball⟩
  · have hxne : x ≠ e₀ := fun heq ↦ hxU (heq ▸ mem_closedBall_self hr0.le)
    rcases mem_iUnion₂.mp (frontier_unitBallUnion_subset J hxfr) with ⟨z, hz, hxz⟩
    refine ⟨z, ⟨hz, hxz⟩, fun w ⟨hwJ, hxw⟩ ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, J] at hz hwJ
    rcases hz with rfl | rfl <;> rcases hwJ with rfl | rfl <;>
      first | rfl | exact absurd (huniq x hxz hxw) hxne | exact absurd (huniq x hxw hxz) hxne
  · have hxne : x ≠ e₀ := fun heq ↦ hxU (heq ▸ mem_closedBall_self hr0.le)
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp [mem_sphere.mp hxz]
    · rw [Finset.mem_singleton.mp hz] at hxz ⊢
      have hnot0 : ‖x‖ ≠ 1 := fun h0 ↦ hxne (huniq x (mem_sphere_zero_iff_norm.mpr h0) hxz)
      simp [hnot0]

/-! ### Section 3: Standard Lean axioms near-tangency, sharpness, and exterior-density collapse -/

private lemma euclideanVolume_mono_of_ne_top {n : ℕ} {A B : Set Euc[n + 1]}
    (hAB : A ⊆ B) (hB : volume B ≠ ⊤) : euclideanVolume n A ≤ euclideanVolume n B := by
  rw [euclideanVolume_def, euclideanVolume_def]; exact ENNReal.toReal_mono hB (measure_mono hAB)

private lemma mul_rpow_le_of_le_rpow_inv {A δ t α : ℝ} (hA : 0 < A) (hδ : 0 ≤ δ)
    (ht : 0 < t) (hα : 0 < α) (h : δ ≤ (t / A) ^ α⁻¹) : A * δ ^ α ≤ t := by
  have h2 := Real.rpow_le_rpow hδ h hα.le
  rw [← Real.rpow_mul (div_nonneg ht.le hA.le), inv_mul_cancel₀ hα.ne', Real.rpow_one] at h2
  exact (le_div_iff₀' hA).mp h2

private lemma frontier_unitBallUnion_nonempty {n : ℕ} {J : Finset Euc[n + 1]} (hJ : J.Nonempty) :
    (frontier (unitBallUnion J)).Nonempty :=
  let ⟨z₀, hz₀⟩ := hJ
  frontier_nonempty_of_nonempty_isBounded
    ⟨z₀, (mem_unitBallUnion_iff J z₀).mpr ⟨z₀, hz₀, by simp⟩⟩ (isBounded_unitBallUnion J)

private lemma volume_symmDiff_unitBallUnion_ne_top {n : ℕ} {Ω : Set Euc[n + 1]}
    {J : Finset Euc[n + 1]} (hbdd : Bornology.IsBounded Ω) :
    volume (symmDiff Ω (unitBallUnion J)) ≠ ⊤ :=
  volume_lt_top_of_isBounded ((hbdd.union (isBounded_unitBallUnion J)).subset symmDiff_subset_union)

/-- Uniform exterior volume density: for every `x ∈ frontier Ω` and `0 < r < κ`,
`|B(x, r) \ Ω| ≥ κ |B_1| r^{n+1}`. -/
@[expose] def HasExteriorDensity (n : ℕ) (Ω : Set Euc[n + 1]) (κ : ℝ) : Prop :=
  ∀ x ∈ frontier Ω, ∀ r : ℝ, 0 < r → r < κ →
    κ * unitBallVolume n * r ^ (n + 1) ≤ euclideanVolume n (ball x r \ Ω)

/-- Definitional unfolding of `HasExteriorDensity`. -/
lemma hasExteriorDensity_iff (n : ℕ) (Ω : Set Euc[n + 1]) (κ : ℝ) : HasExteriorDensity n Ω κ ↔
    ∀ x ∈ frontier Ω, ∀ r : ℝ, 0 < r → r < κ →
      κ * unitBallVolume n * r ^ (n + 1) ≤ euclideanVolume n (ball x r \ Ω) := Iff.rfl

/-- `Metric.ball 0 1` satisfies the uniform exterior density bound with `κ = (1 / 2) ^ (n + 1)`. -/
theorem hasExteriorDensity_unitBall (n : ℕ) :
    HasExteriorDensity n (ball (0 : Euc[n + 1]) 1) ((1 / 2 : ℝ) ^ (n + 1)) := fun x hx r hr _ ↦ by
  rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hx
  let y := (1 + r / 2) • x
  have hsub : ball y (r / 2) ⊆ ball x r \ ball (0 : Euc[n + 1]) 1 := fun w hw ↦ by
    rw [mem_ball] at hw
    have hdyx : dist y x = r / 2 := by
      rw [dist_eq_norm, show y - x = (r / 2) • x by simp only [y]; module, norm_smul,
        Real.norm_eq_abs, abs_of_pos (half_pos hr), hx, mul_one]
    have hdy0 : dist y 0 = 1 + r / 2 := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hx, mul_one]
    exact ⟨by rw [mem_ball]; linarith [dist_triangle w y x],
      by rw [mem_ball, not_lt]; linarith [dist_comm y w ▸ dist_triangle y w 0]⟩
  calc (1 / 2 : ℝ) ^ (n + 1) * unitBallVolume n * r ^ (n + 1)
      = euclideanVolume n (ball y (r / 2)) := by
        rw [euclideanVolume_ball_eq n y (half_pos hr), div_eq_mul_inv, mul_pow]; ring
    _ ≤ euclideanVolume n (ball x r \ ball 0 1) :=
        euclideanVolume_mono_of_ne_top hsub
          (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.sdiff_subset))

/-- No unit ball can satisfy an exterior volume density bound with `κ > 1`. -/
theorem not_hasExteriorDensity_unitBall_of_one_lt (n : ℕ) {κ : ℝ} (hκ : 1 < κ) :
    ¬ HasExteriorDensity n (ball (0 : Euc[n + 1]) 1) κ := by
  intro h; let x : Euc[n + 1] := e[(0 : Fin (n + 1))]
  have hx : x ∈ frontier (ball (0 : Euc[n + 1]) 1) := by
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm]; simp [x, PiLp.norm_single]
  have h1 := h x hx 1 zero_lt_one hκ; simp only [one_pow, mul_one] at h1
  have hle := euclideanVolume_mono_of_ne_top (n := n)
    (Set.sdiff_subset : ball x 1 \ ball 0 1 ⊆ _) measure_ball_lt_top.ne
  rw [euclideanVolume_ball_eq n x zero_lt_one, one_pow, one_mul] at hle
  nlinarith [unitBallVolume_pos n]

/-- Two tangent disjoint unit balls `J = {0, 2 • e₀}` satisfy `2 ≤ J.card`, `dist z₁ z₂ - 2 = 0`,
and the quantitative near-tangency bound for any `C > 0`. -/
theorem near_tangency_two_tangent_balls (n : ℕ) {α C : ℝ} (hC : 0 < C)
    (Ω : Set Euc[n + 1]) (H : Euc[n + 1] → ℝ) :
    let e₀ : Euc[n + 1] := e[(0 : Fin (n + 1))]
    let J : Finset Euc[n + 1] := {0, (2 : ℝ) • e₀}
    2 ≤ J.card ∧ (J : Set Euc[n + 1]).Pairwise (Function.onFun Disjoint fun z ↦ ball z 1) ∧
    ∀ z₁ ∈ J, ∃ z₂ ∈ J, z₂ ≠ z₁ ∧ dist z₁ z₂ - 2 = 0 ∧
      (dist z₁ z₂ - 2) / diam Ω ≤ C * cmcDeficit n Ω H ^ (α / (4 * (n + 1 : ℝ))) := by
  dsimp only; set c₂ : Euc[n + 1] := (2 : ℝ) • e[(0 : Fin (n + 1))]
  obtain ⟨_, hdist02, hne02, hcard, hdisj⟩ := twoTangentBalls_props n
  have hrhs : 0 ≤ C * cmcDeficit n Ω H ^ (α / (4 * (n + 1 : ℝ))) :=
    mul_nonneg hC.le (Real.rpow_nonneg (cmcDeficit_nonneg n Ω H) _)
  refine ⟨hcard, hdisj, fun z₁ hz₁ ↦ ?_⟩
  rcases Finset.mem_insert.mp hz₁ with rfl | hz₁
  · exact ⟨c₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne02.symm,
      by rw [hdist02, sub_self], by rw [hdist02, sub_self, zero_div]; exact hrhs⟩
  · rw [Finset.mem_singleton.mp hz₁]
    exact ⟨0, Finset.mem_insert_self _ _, hne02, by rw [dist_comm, hdist02, sub_self],
      by rw [dist_comm, hdist02, sub_self, zero_div]; exact hrhs⟩

/-- Sharpness of connectedness for near-tangency: for `n ≥ 1`, the disconnected union
`Ω = unitBallUnion J` of two separated unit balls `J = {0, 5 • e₀}` satisfies
`IsC2BoundedOpen n Ω`, `referenceMeanCurvature n Ω = n`, `cmcDeficit n Ω (fun _ ↦ n) = 0`, and
`2 ≤ J.card`, yet every distinct pair in `J` has `dist z₁ z₂ - 2 = 3 > 0`, refuting quantitative
near-tangency when `IsPreconnected Ω` is dropped. -/
theorem two_separated_balls_not_near_tangent {n : ℕ} (hn : 1 ≤ n) :
    let e₀ : Euc[n + 1] := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
    let J : Finset Euc[n + 1] := {0, (5 : ℝ) • e₀}
    let Ω : Set Euc[n + 1] := unitBallUnion J
    IsC2BoundedOpen n Ω ∧ ¬ IsPreconnected Ω ∧
      (∃ ν, HasMeanCurvature Ω ν (fun _ ↦ (n : ℝ))) ∧
      referenceMeanCurvature n Ω = (n : ℝ) ∧
      cmcDeficit n Ω (fun _ ↦ (n : ℝ)) = 0 ∧
      2 ≤ J.card ∧
      (∀ z₁ ∈ J, ∀ z₂ ∈ J, z₂ ≠ z₁ → dist z₁ z₂ - 2 = 3) ∧
      ∀ {α : ℝ}, 0 < α → ∀ C : ℝ,
        ¬ (∀ z₁ ∈ J, ∃ z₂ ∈ J, z₂ ≠ z₁ ∧
          (dist z₁ z₂ - 2) / diam Ω ≤
            C * cmcDeficit n Ω (fun _ ↦ (n : ℝ)) ^ (α / (4 * (n + 1 : ℝ)))) := by
  classical
  dsimp only
  set e₀ : Euc[n + 1] := e[(0 : Fin (n + 1))]; set c₂ : Euc[n + 1] := (5 : ℝ) • e₀
  set J : Finset Euc[n + 1] := {0, c₂}; set Ω : Set Euc[n + 1] := unitBallUnion J
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hdist05 : dist (0 : Euc[n + 1]) c₂ = 5 := by rw [dist_zero_left, norm_smul, he₀]; norm_num
  have hne05 : (0 : Euc[n + 1]) ≠ c₂ := fun h ↦ by rw [h, dist_self] at hdist05; norm_num at hdist05
  have hcard : J.card = 2 := Finset.card_pair hne05
  have hpair_dist : ∀ z₁ ∈ J, ∀ z₂ ∈ J, z₂ ≠ z₁ → dist z₁ z₂ = 5 := fun z₁ hz₁ z₂ hz₂ hne ↦ by
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl <;>
      first | exact absurd rfl hne.symm | exact hdist05 | (rw [dist_comm]; exact hdist05)
  have hsep : (J : Set Euc[n + 1]).Pairwise fun z₁ z₂ ↦ 2 < dist z₁ z₂ :=
    fun z₁ hz₁ z₂ hz₂ hne ↦ by linarith [hpair_dist z₁ hz₁ z₂ hz₂ hne.symm]
  have hdisj : (J : Set Euc[n + 1]).Pairwise (Function.onFun Disjoint fun z ↦ ball z 1) :=
    fun z₁ hz₁ z₂ hz₂ hne ↦ (disjoint_unitBall_iff_two_le_dist z₁ z₂).mpr (hsep hz₁ hz₂ hne).le
  have hΩ_eq : Ω = ball 0 1 ∪ ball c₂ 1 := by ext x; simp [Ω, J, unitBallUnion_def]
  have hfr_eq : frontier Ω = ⋃ z ∈ J, sphere z 1 :=
    frontier_unitBallUnion_eq_of_strictly_separated J hsep
  have hloc_Ω : ∀ z ∈ J, ∀ y ∈ ball z 2, y ∈ Ω ↔ y ∈ ball z 1 :=
    fun z hz y hy ↦ (mem_unitBallUnion_iff J y).trans
      ⟨fun ⟨w, hw, hyw⟩ ↦ (by_contra fun hne : w ≠ z ↦ by
          rw [mem_ball] at hy
          linarith [hpair_dist z hz w hw hne, dist_comm z y ▸ dist_triangle z y w]) ▸ hyw,
        fun hyz ↦ ⟨z, hz, hyz⟩⟩
  have hloc_fr : ∀ z ∈ J, ∀ y ∈ ball z 2, y ∈ frontier Ω ↔ y ∈ frontier (ball z 1) :=
    fun z hz y hy ↦ by
      rw [hfr_eq, frontier_ball z one_ne_zero]
      refine ⟨fun hyfr ↦ ?_, fun hyz ↦ mem_iUnion₂.mpr ⟨z, hz, hyz⟩⟩
      rcases mem_iUnion₂.mp hyfr with ⟨w, hw, hyw⟩
      exact (by_contra fun hne : w ≠ z ↦ by
        rw [mem_ball] at hy; rw [mem_sphere] at hyw
        linarith [hpair_dist z hz w hw hne, dist_comm z y ▸ dist_triangle z y w]) ▸ hyw
  have hc2 : IsC2BoundedOpen n Ω := by
    rw [isC2BoundedOpen_iff]
    refine ⟨isOpen_unitBallUnion J, isBounded_unitBallUnion J,
      ⟨0, by rw [hΩ_eq]; exact Or.inl (mem_ball_self zero_lt_one)⟩, fun x hx ↦ ?_⟩
    rcases mem_iUnion₂.mp (hfr_eq ▸ hx) with ⟨z, hz, hxz⟩
    have hxfrz : x ∈ frontier (ball z 1) := by rwa [frontier_ball z one_ne_zero]
    rcases ball_defining_fn z zero_lt_one hxfrz with ⟨hcd, hball_iff, hfr_iff, hg_ne⟩
    exact ⟨ball z 2, isOpen_ball, by rw [mem_ball, mem_sphere.mp hxz]; norm_num,
      fun y ↦ ‖y - z‖ ^ 2 - 1 ^ 2, hcd.mono (subset_univ _),
      fun y hy ↦ (hloc_Ω z hz y hy).trans (hball_iff y (mem_univ y)),
      fun y hy ↦ (hloc_fr z hz y hy).trans (hfr_iff y (mem_univ y)), hg_ne⟩
  have hmc : ∃ ν, HasMeanCurvature Ω ν (fun _ ↦ (n : ℝ)) := by
    let ν : Euc[n + 1] → Euc[n + 1] := fun y ↦ if y ∈ ball (0 : Euc[n + 1]) 2 then y else y - c₂
    have hν_loc : ∀ z ∈ J, ∀ y ∈ ball z 2, ν y = (1 : ℝ)⁻¹ • (y - z) := fun z hz y hy ↦ by
      simp only [inv_one, one_smul]
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simp only [ν, hy, ↓reduceIte, sub_zero]
      · rw [Finset.mem_singleton.mp hz] at hy ⊢
        have hy0 : y ∉ ball (0 : Euc[n + 1]) 2 := fun h0 ↦ by
          rw [mem_ball] at hy h0
          linarith [hdist05, dist_comm (0 : Euc[n + 1]) y ▸ dist_triangle (0 : Euc[n + 1]) y c₂]
        simp only [ν, hy0, ↓reduceIte]
    refine ⟨ν, (hasMeanCurvature_iff Ω ν _).mpr ⟨(isOutwardUnitNormal_iff Ω ν).mpr fun x hx ↦ ?_,
      fun x hx ↦ ?_⟩⟩
    · rcases mem_iUnion₂.mp (hfr_eq ▸ hx) with ⟨z, hz, hxz⟩
      have hx2 : x ∈ ball z 2 := by rw [mem_ball, mem_sphere.mp hxz]; norm_num
      have hxfrz : x ∈ frontier (ball z 1) := by rwa [frontier_ball z one_ne_zero]
      rcases (hasMeanCurvature_ball n z zero_lt_one).1 x hxfrz with
        ⟨hnorm, U, hU, hxU, φ, hcd, hφΩ, hφfr, hg, hνeq⟩
      exact ⟨(hν_loc z hz x hx2).symm ▸ hnorm, U ∩ ball z 2, hU.inter isOpen_ball, ⟨hxU, hx2⟩,
        φ, hcd.mono inter_subset_left, fun y hy ↦ (hloc_Ω z hz y hy.2).trans (hφΩ y hy.1),
        fun y hy ↦ (hloc_fr z hz y hy.2).trans (hφfr y hy.1), hg, (hν_loc z hz x hx2).trans hνeq⟩
    · rcases mem_iUnion₂.mp (hfr_eq ▸ hx) with ⟨z, hz, hxz⟩
      have hx2 : x ∈ ball z 2 := by rw [mem_ball, mem_sphere.mp hxz]; norm_num
      have hxfrz : x ∈ frontier (ball z 1) := by rwa [frontier_ball z one_ne_zero]
      rcases (hasMeanCurvature_ball n z zero_lt_one).2 x hxfrz with
        ⟨U, hU, hxU, νExt, hcd, hag, hHeq⟩
      exact ⟨U ∩ ball z 2, hU.inter isOpen_ball, ⟨hxU, hx2⟩, νExt, hcd.mono inter_subset_left,
        fun y ⟨⟨hyU, hy2⟩, hyfr⟩ ↦
          (hag y ⟨hyU, (hloc_fr z hz y hy2).mp hyfr⟩).trans (hν_loc z hz y hy2).symm,
        by rw [hν_loc z hz x hx2]; simpa [div_one] using hHeq⟩
  have hnot_conn : ¬ IsPreconnected Ω := fun hconn ↦
    not_isC2BoundedDomain_two_disjoint_balls n zero_lt_one (c₁ := 0) (c₂ := c₂)
      (by linarith [hdist05])
      (hΩ_eq ▸ (isC2BoundedDomain_iff n Ω).mpr ⟨hc2.1, hc2.2.1, hc2.2.2.1, hconn, hc2.2.2.2⟩)
  have hH₀ : referenceMeanCurvature n Ω = (n : ℝ) := by
    rw [referenceMeanCurvature_def, euclideanPerimeter_unitBallUnion_eq J hsep,
      euclideanVolume_unitBallUnion_eq J hdisj, hcard, unitBallPerimeter_eq_succ_mul_unitBallVolume]
    have hV := (unitBallVolume_pos n).ne'; have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  have hδ0 : cmcDeficit n Ω (fun _ ↦ (n : ℝ)) = 0 :=
    (cmcDeficit_eq_zero_iff n hc2.isCompact_frontier hc2.frontier_nonempty continuousOn_const
      (hc2.referenceMeanCurvature_pos hn).ne').mpr fun _ _ ↦ hH₀.symm
  have hsub2 : ∀ z₁ ∈ J, ∀ z₂ ∈ J, z₂ ≠ z₁ → dist z₁ z₂ - 2 = 3 :=
    fun z₁ hz₁ z₂ hz₂ hne ↦ by rw [hpair_dist z₁ hz₁ z₂ hz₂ hne]; norm_num
  refine ⟨hc2, hnot_conn, hmc, hH₀, hδ0, by omega, hsub2, fun {α} hα C hnear ↦ ?_⟩
  rcases hnear 0 (Finset.mem_insert_self _ _) with ⟨z₂, hz₂, hne, hle⟩
  have hd_pos : 0 < diam Ω := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 5)
    (hdist05 ▸ dist_le_diam_of_mem hc2.2.1
      (by rw [hΩ_eq]; exact Or.inl (mem_ball_self zero_lt_one))
      (by rw [hΩ_eq]; exact Or.inr (mem_ball_self zero_lt_one)))
  rw [hsub2 0 (Finset.mem_insert_self _ _) z₂ hz₂ hne, hδ0,
    Real.zero_rpow (by positivity), mul_zero] at hle
  linarith [div_pos (by norm_num : (0 : ℝ) < 3) hd_pos]

/-- For a connected bounded domain `Ω` approximated by at least two unit balls `J`, every center
`z₁ ∈ J` lies close to another center `z₂ ∈ J` in terms of `r_hd` and `|Ω Δ G|`. -/
theorem exists_near_tangent_center_of_connected {n : ℕ} {Ω : Set Euc[n + 1]}
    {J : Finset Euc[n + 1]} {r_hd : ℝ} (hconn : IsPreconnected Ω) (hbdd : Bornology.IsBounded Ω)
    (hcard : 2 ≤ J.card) (hvol_lt : euclideanVolume n (symmDiff Ω (unitBallUnion J)) <
      unitBallVolume n) (hr : 0 ≤ r_hd)
    (hfr : ∀ x ∈ frontier Ω, infDist x (frontier (unitBallUnion J)) ≤ r_hd)
    {z₁ : Euc[n + 1]} (hz₁ : z₁ ∈ J) :
    ∃ z₂ ∈ J, z₂ ≠ z₁ ∧ dist z₁ z₂ - 2 ≤ 2 * r_hd +
      2 * (euclideanVolume n (symmDiff Ω (unitBallUnion J)) / unitBallVolume n) ^
        ((1 : ℝ) / (n + 1 : ℝ)) := by
  classical
  set G := unitBallUnion J; have hVpos := unitBallVolume_pos n
  set v := (euclideanVolume n (symmDiff Ω G) / unitBallVolume n) ^ ((1 : ℝ) / (n + 1 : ℝ))
  have hsymm_fin := volume_symmDiff_unitBallUnion_ne_top (J := J) hbdd
  have hv0 : 0 ≤ v := Real.rpow_nonneg (div_nonneg (euclideanVolume_nonneg n _) hVpos.le) _
  have hmeet : ∀ z ∈ J, (Ω ∩ ball z 1).Nonempty := fun z hz ↦ by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hle := euclideanVolume_mono_of_ne_top (n := n) (fun w hw ↦
      Or.inr ⟨(mem_unitBallUnion_iff J w).mpr ⟨z, hz, hw⟩,
        fun hwΩ ↦ (hemp ▸ ⟨hwΩ, hw⟩ : w ∈ (∅ : Set _))⟩) hsymm_fin
    rw [euclideanVolume_ball_eq n z zero_lt_one, one_pow, one_mul] at hle; linarith
  by_contra hnot; push Not at hnot
  have herase_ne : (J.erase z₁).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    have hce := Finset.card_erase_of_mem hz₁; rw [hemp, Finset.card_empty] at hce; omega
  set m := (J.erase z₁).inf' herase_ne (fun z₂ ↦ dist z₁ z₂)
  have hm_gt : 2 + 2 * r_hd + 2 * v < m := (Finset.lt_inf'_iff _).mpr fun z₂ hz₂ ↦ by
    linarith [hnot z₂ (Finset.mem_of_mem_erase hz₂) (Finset.ne_of_mem_erase hz₂)]
  set s := (v + (m - 2 - 2 * r_hd) / 2) / 2; have hvs : v < s := by simp only [s]; linarith
  have hs_pos : 0 < s := lt_of_le_of_lt hv0 hvs
  have hsep : ∀ z₂ ∈ J, z₂ ≠ z₁ → 2 + 2 * r_hd + 2 * s < dist z₁ z₂ := fun z₂ hz₂ hne ↦ by
    have hle_m := Finset.inf'_le (f := fun z ↦ dist z₁ z) (Finset.mem_erase.mpr ⟨hne, hz₂⟩)
    simp only [s, m] at *; linarith
  set R := 1 + r_hd + s
  have hΩ_sph : (Ω ∩ sphere z₁ R).Nonempty := by_contra fun hemp ↦ by
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Ω ⊆ ball z₁ R ∪ (closedBall z₁ R)ᶜ := fun w hwΩ ↦
      if hlt : dist w z₁ < R then Or.inl hlt else Or.inr fun hle ↦
        (hemp ▸ ⟨hwΩ, le_antisymm hle (not_lt.mp hlt)⟩ : w ∈ (∅ : Set _))
    rcases hmeet z₁ hz₁ with ⟨w₁, hw₁Ω, hw₁B⟩; rcases herase_ne with ⟨z₂, hz₂⟩
    rcases hmeet z₂ (Finset.mem_of_mem_erase hz₂) with ⟨w₂, hw₂Ω, hw₂B⟩
    have hw₂out : w₂ ∈ (closedBall z₁ R)ᶜ := by
      rw [mem_compl_iff, mem_closedBall, not_le]
      have hsep₂ := hsep z₂ (Finset.mem_of_mem_erase hz₂) (Finset.ne_of_mem_erase hz₂)
      rw [mem_ball] at hw₂B; simp only [R]; linarith [dist_comm z₁ w₂ ▸ dist_triangle z₁ w₂ z₂]
    rcases hconn _ _ isOpen_ball isClosed_closedBall.isOpen_compl hsub
        ⟨w₁, hw₁Ω, ball_subset_ball (by simp only [R]; linarith) hw₁B⟩
        ⟨w₂, hw₂Ω, hw₂out⟩ with ⟨w, _, hw1, hw2⟩
    exact hw2 (ball_subset_closedBall hw1)
  rcases hΩ_sph with ⟨y₀, hy₀Ω, hy₀S⟩; rw [mem_sphere] at hy₀S
  have hdist_ge : ∀ w ∈ ball y₀ s, ∀ z ∈ J, 1 + r_hd + (s - dist w y₀) ≤ dist w z :=
    fun w hw z hz ↦ by
      rw [mem_ball] at hw; by_cases hzz : z = z₁
      · subst hzz; simp only [R] at hy₀S; linarith [dist_comm y₀ w ▸ dist_triangle y₀ w z]
      · have hsep_z := hsep z hz hzz; simp only [R] at hy₀S
        linarith [dist_comm z₁ y₀ ▸ dist_triangle z₁ y₀ z, dist_comm y₀ w ▸ dist_triangle y₀ w z]
  have hdisj_fr : Disjoint (ball y₀ s) (frontier Ω) :=
    Set.disjoint_left.mpr fun w hw hwfr ↦ by
      have hle_inf : r_hd + (s - dist w y₀) ≤ infDist w (frontier G) :=
        (le_infDist (frontier_unitBallUnion_nonempty ⟨z₁, hz₁⟩)).mpr fun p hp ↦ by
          rcases mem_iUnion₂.mp (frontier_unitBallUnion_subset J hp) with ⟨z, hz, hpz⟩
          rw [mem_sphere] at hpz; linarith [hdist_ge w hw z hz, dist_triangle w p z]
      linarith [hfr w hwfr, sub_pos.mpr (mem_ball.mp hw)]
  have hvol_le := euclideanVolume_mono_of_ne_top (n := n) (fun w hw ↦
    Or.inl ⟨subset_of_isPreconnected_disjoint_frontier (convex_ball y₀ s).isPreconnected
      (mem_ball_self hs_pos) hy₀Ω hdisj_fr hw, fun hwG ↦ by
        rcases (mem_unitBallUnion_iff J w).mp hwG with ⟨z, hz, hwz⟩
        have hd_ge := hdist_ge w hw z hz; rw [mem_ball] at hw; linarith⟩) hsymm_fin
  rw [euclideanVolume_ball_eq n y₀ hs_pos] at hvol_le
  have hs_pow_le := (le_div_iff₀ hVpos).mpr hvol_le
  have hv_pow : v ^ (n + 1) = euclideanVolume n (symmDiff Ω G) / unitBallVolume n := by
    rw [← Real.rpow_natCast, show v = _ from rfl,
      ← Real.rpow_mul (div_nonneg (euclideanVolume_nonneg n _) hVpos.le)]
    simp [(by positivity : (n + 1 : ℝ) ≠ 0)]
  linarith [pow_lt_pow_left₀ hvs hv0 (by omega : n + 1 ≠ 0)]

/-- Standard Lean axioms Euclidean deduction of near-tangency from `CiraoloMaggiBubblingConclusion`
  with the
Hausdorff-distance exponent `α / (4 * n^2 * (n + 1))`. -/
theorem near_tangency_of_bubblingConclusion {n L : ℕ} {α C : ℝ} {Cγ : ℝ → ℝ}
    {Ω : Set Euc[n + 1]} {H : Euc[n + 1] → ℝ} {J : Finset Euc[n + 1]}
    (hΩ : IsC2BoundedDomain n Ω) (hbub : CiraoloMaggiBubblingConclusion n L α C Cγ Ω H J)
    (hcard : 2 ≤ J.card)
    (hsmall : C * (L : ℝ) ^ 2 * cmcDeficit n Ω H ^ α * euclideanVolume n Ω < unitBallVolume n)
    {z₁ : Euc[n + 1]} (hz₁ : z₁ ∈ J) :
    ∃ z₂ ∈ J, z₂ ≠ z₁ ∧ (dist z₁ z₂ - 2) / diam Ω ≤
      2 * (C * (L : ℝ) ^ ((3 : ℝ) / n) * cmcDeficit n Ω H ^ (α / (4 * (n : ℝ) ^ 2 * (n + 1)))) +
        2 * (C * (L : ℝ) ^ 2 * cmcDeficit n Ω H ^ α * euclideanVolume n Ω /
          unitBallVolume n) ^ ((1 : ℝ) / (n + 1 : ℝ)) / diam Ω := by
  have hΩ_def := (isC2BoundedDomain_iff n Ω).mp hΩ
  rcases (ciraoloMaggiBubblingConclusion_iff n L α C Cγ Ω H J).mp hbub with
    ⟨hV, _, hD, hed, _, _, hsymm_le, _, _, hhd_le, _⟩
  have hvol_le := (div_le_iff₀ hV).mp hsymm_le
  rcases exists_near_tangent_center_of_connected hΩ_def.2.2.2.1 hΩ_def.2.1 hcard
      (lt_of_le_of_lt hvol_le hsmall) hausdorffDist_nonneg
      (fun x hx ↦ infDist_le_hausdorffDist_of_mem hx hed) hz₁ with ⟨z₂, hz₂, hne, hdist⟩
  refine ⟨z₂, hz₂, hne, (div_le_iff₀ hD).mpr ?_⟩
  have hVpos := unitBallVolume_pos n
  have hrpow_le := Real.rpow_le_rpow (div_nonneg (euclideanVolume_nonneg n _) hVpos.le)
    (div_le_div_of_nonneg_right hvol_le hVpos.le) (by positivity : (0 : ℝ) ≤ 1 / (n + 1))
  have hhd_mul := (div_le_iff₀ hD).mp hhd_le
  rw [add_mul, div_mul_cancel₀ _ hD.ne']; linarith

private lemma euclideanVolume_ball_inter_slab_le {n : ℕ} (m u : Euc[n + 1]) (hu : ‖u‖ = 1)
    {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    euclideanVolume n {w : Euc[n + 1] | ‖w - m‖ < R ∧ |inner ℝ (w - m) u| ≤ t} ≤
      2 * t * (2 * R) ^ n := by
  let e₀ : Euc[n + 1] := e[(0 : Fin (n + 1))]
  let ref : Euc[n + 1] ≃ₗᵢ[ℝ] Euc[n + 1] := (ℝ ∙ (u - e₀))ᗮ.reflection
  have href_u : ref u = e₀ := Submodule.reflection_sub (hu.trans (by simp [e₀, PiLp.norm_single]))
  let S : Set Euc[n + 1] := {w | ‖w - m‖ < R ∧ |inner ℝ (w - m) u| ≤ t}
  let I : Fin (n + 1) → Set ℝ := fun i ↦ if i = 0 then Icc (-t) t else Icc (-R) R
  let box := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm ⁻¹' (univ.pi I)
  have hsub : (-m) +ᵥ S ⊆ ref ⁻¹' box := by
    rintro _ ⟨w, hw, rfl⟩ i _; change (ref ((-m) +ᵥ w)) i ∈ I i
    rw [congrArg ref (show (-m) +ᵥ w = w - m by rw [vadd_eq_add]; abel)]
    by_cases hi : i = 0
    · subst hi; simp only [I, ↓reduceIte, mem_Icc]
      rw [show (ref (w - m)) 0 = inner ℝ (w - m) u by
        rw [show (ref (w - m)) 0 = inner ℝ (ref (w - m)) e₀ by
          simp [e₀, EuclideanSpace.inner_single_right], ← href_u, ref.inner_map_map]]
      exact abs_le.mp hw.2
    · simp only [I, hi, ↓reduceIte, mem_Icc]
      exact abs_le.mp (calc |(ref (w - m)) i| = ‖(ref (w - m)) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ref (w - m)‖ := PiLp.norm_apply_le _ i
        _ = ‖w - m‖ := ref.norm_map _
        _ ≤ R := hw.1.le)
  have hbox_meas : MeasurableSet box :=
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.measurable
      (MeasurableSet.univ_pi fun i ↦ by dsimp only [I]; split_ifs <;> exact measurableSet_Icc)
  have hbox_vol : volume box = ENNReal.ofReal (2 * t * (2 * R) ^ n) := by
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))
    rw [show box = _ from rfl, hmp.measure_preimage_equiv, volume_pi_pi, Fin.prod_univ_succ]
    simp only [I, ↓reduceIte, Fin.succ_ne_zero, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by linarith)]
  rw [euclideanVolume_def]
  refine (ENNReal.toReal_mono (hbox_vol ▸ ENNReal.ofReal_ne_top) ?_).trans_eq
    (by rw [hbox_vol, ENNReal.toReal_ofReal (by positivity)])
  rw [← measure_vadd volume (-m) S,
    ← ref.measurePreserving.measure_preimage hbox_meas.nullMeasurableSet]
  exact measure_mono hsub

private lemma euclideanVolume_ball_sdiff_two_unit_balls_le {n : ℕ} {z₁ z₂ : Euc[n + 1]}
    (hsep : 2 ≤ dist z₁ z₂) {R : ℝ} (hR : 0 < R) :
    euclideanVolume n (ball ((2 : ℝ)⁻¹ • (z₁ + z₂)) R \ (ball z₁ 1 ∪ ball z₂ 1)) ≤
      (R ^ 2 + (dist z₁ z₂ - 2)) * (2 * R) ^ n := by
  set m := (2 : ℝ)⁻¹ • (z₁ + z₂); set d := dist z₁ z₂ / 2
  set η := dist z₁ z₂ - 2; have hd_ge : 1 ≤ d := by simp only [d]; linarith
  have hnorm_pos : 0 < ‖z₂ - z₁‖ := by rw [← dist_eq_norm, dist_comm]; linarith
  set u := ‖z₂ - z₁‖⁻¹ • (z₂ - z₁)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hz₂m : z₂ - m = d • u := by
    rw [show z₂ - m = (2 : ℝ)⁻¹ • (z₂ - z₁) by simp only [m]; module,
      show d = 2⁻¹ * ‖z₂ - z₁‖ by simp only [d, dist_comm z₁ z₂, dist_eq_norm]; ring,
      show u = ‖z₂ - z₁‖⁻¹ • (z₂ - z₁) from rfl, smul_smul, mul_assoc,
      mul_inv_cancel₀ hnorm_pos.ne', mul_one]
  have hz₁m : z₁ - m = -(d • u) := by rw [show z₁ - m = -(z₂ - m) by simp only [m]; module, hz₂m]
  have hsub : ball m R \ (ball z₁ 1 ∪ ball z₂ 1) ⊆
      {w | ‖w - m‖ < R ∧ |inner ℝ (w - m) u| ≤ (R ^ 2 + η) / 2} := by
    intro w ⟨hwB, hwnot⟩; rw [mem_ball, dist_eq_norm] at hwB; refine ⟨hwB, ?_⟩
    set y := w - m
    have hdu : ‖d • u‖ = d := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu, mul_one]
    have h1 : (1 : ℝ) ^ 2 ≤ ‖y + d • u‖ ^ 2 := by
      rw [show y + d • u = w - z₁ by rw [← neg_neg (d • u), ← hz₁m]; simp only [y]; abel]
      have hge1 : 1 ≤ ‖w - z₁‖ := by rw [← dist_eq_norm]; exact not_lt.mp fun h ↦ hwnot (Or.inl h)
      nlinarith
    have h2 : (1 : ℝ) ^ 2 ≤ ‖y - d • u‖ ^ 2 := by
      rw [show y - d • u = w - z₂ by rw [← hz₂m]; simp only [y]; abel]
      have hge2 : 1 ≤ ‖w - z₂‖ := by rw [← dist_eq_norm]; exact not_lt.mp fun h ↦ hwnot (Or.inr h)
      nlinarith
    rw [norm_add_sq_real, hdu, real_inner_smul_right] at h1
    rw [norm_sub_sq_real, hdu, real_inner_smul_right] at h2
    have hd_sq : d ^ 2 - 1 ≤ d * η := by
      rw [show η = 2 * (d - 1) by simp only [η, d]; ring]; nlinarith
    exact abs_le.mpr ⟨by nlinarith [norm_nonneg y], by nlinarith [norm_nonneg y]⟩
  calc euclideanVolume n (ball m R \ (ball z₁ 1 ∪ ball z₂ 1))
      ≤ euclideanVolume n {w | ‖w - m‖ < R ∧ |inner ℝ (w - m) u| ≤ (R ^ 2 + η) / 2} :=
        euclideanVolume_mono_of_ne_top hsub
          (ne_top_of_le_ne_top (measure_ball_lt_top (x := m) (r := R)).ne
            (measure_mono fun _ hw ↦ by rw [mem_ball, dist_eq_norm]; exact hw.1))
    _ ≤ 2 * ((R ^ 2 + η) / 2) * (2 * R) ^ n :=
        euclideanVolume_ball_inter_slab_le m u hu hR.le (by simp only [η]; nlinarith)
    _ = (R ^ 2 + η) * (2 * R) ^ n := by ring

/-- Under `HasExteriorDensity n Ω κ` and quantitative smallness of `r_hd` and `|Ω Δ G|`, a
connected bounded domain approximated by disjoint unit balls `unitBallUnion J` has `J.card = 1`. -/
theorem card_eq_one_of_exterior_density {n : ℕ} {Ω : Set Euc[n + 1]} {J : Finset Euc[n + 1]}
    {κ r_hd : ℝ} (hconn : IsPreconnected Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hκ : 0 < κ) (hdens : HasExteriorDensity n Ω κ)
    (hdisj : (J : Set Euc[n + 1]).Pairwise (Function.onFun Disjoint fun z ↦ ball z 1))
    (hr : 0 ≤ r_hd) (hfr_Ω : ∀ x ∈ frontier Ω, infDist x (frontier (unitBallUnion J)) ≤ r_hd)
    (hfr_G : ∀ y ∈ frontier (unitBallUnion J), infDist y (frontier Ω) ≤ r_hd)
    (hvol_Ω : euclideanVolume n (symmDiff Ω (unitBallUnion J)) < euclideanVolume n Ω)
    (hvol_B : euclideanVolume n (symmDiff Ω (unitBallUnion J)) < unitBallVolume n)
    (hsmall_dist : 2 * r_hd + (euclideanVolume n (symmDiff Ω (unitBallUnion J)) /
        unitBallVolume n) ^ ((1 : ℝ) / (n + 1 : ℝ)) ≤
      min (κ / 2) (κ * unitBallVolume n / (16 * (4 : ℝ) ^ n)))
    (hsmall_eta : 2 * r_hd + 2 * (euclideanVolume n (symmDiff Ω (unitBallUnion J)) /
        unitBallVolume n) ^ ((1 : ℝ) / (n + 1 : ℝ)) ≤
      (min (κ / 2) (κ * unitBallVolume n / (16 * (4 : ℝ) ^ n))) ^ 2)
    (hsmall_vol : euclideanVolume n (symmDiff Ω (unitBallUnion J)) <
      (κ / 2) * unitBallVolume n *
        (min (κ / 2) (κ * unitBallVolume n / (16 * (4 : ℝ) ^ n))) ^ (n + 1)) :
    J.card = 1 := by
  set G := unitBallUnion J
  have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    rw [show G = ∅ by simp [G, unitBallUnion_def, hemp],
      show symmDiff Ω ∅ = Ω by simp] at hvol_Ω; exact lt_irrefl _ hvol_Ω
  by_contra hne1; have hcard2 : 2 ≤ J.card := by have hpos := hJne.card_pos; omega
  rcases hJne with ⟨z₁, hz₁⟩
  rcases exists_near_tangent_center_of_connected hconn hbdd hcard2 hvol_B hr hfr_Ω hz₁ with
    ⟨z₂, hz₂, hne12, hη_le⟩
  have hsep : 2 ≤ dist z₁ z₂ :=
    (disjoint_unitBall_iff_two_le_dist z₁ z₂).mp (hdisj hz₁ hz₂ hne12.symm)
  set η := dist z₁ z₂ - 2; have hη0 : 0 ≤ η := by simp only [η]; linarith
  set r := min (κ / 2) (κ * unitBallVolume n / (16 * (4 : ℝ) ^ n))
  have hVpos := unitBallVolume_pos n
  have hr_pos : 0 < r := lt_min (half_pos hκ) (div_pos (mul_pos hκ hVpos) (by positivity))
  have hr_lt_κ : r < κ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hκ)
  have hnorm_pos : 0 < ‖z₂ - z₁‖ := by rw [← dist_eq_norm, dist_comm]; linarith
  set u := ‖z₂ - z₁‖⁻¹ • (z₂ - z₁); set p := z₁ + u; set m := (2 : ℝ)⁻¹ • (z₁ + z₂)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hp_frG : p ∈ frontier G :=
    ⟨closure_mono (subset_biUnion_of_mem (u := fun z ↦ ball z 1) hz₁)
      (by rw [closure_ball z₁ one_ne_zero, mem_closedBall, dist_eq_norm]; simp [p, hu]),
    by rw [(isOpen_unitBallUnion J).interior_eq]; intro hpG
       rcases (mem_unitBallUnion_iff J p).mp hpG with ⟨z, hz, hpz⟩
       by_cases hzz : z = z₁
       · subst hzz; rw [dist_eq_norm] at hpz; simp [p, hu] at hpz
       · have hd2 := (disjoint_unitBall_iff_two_le_dist z₁ z).mp (hdisj hz₁ hz (Ne.symm hzz))
         have hdp1 : dist z₁ p = 1 := by rw [dist_comm, dist_eq_norm]; simp [p, hu]
         linarith [dist_triangle z₁ p z]⟩
  rcases isClosed_frontier.exists_infDist_eq_dist
      (frontier_nonempty_of_nonempty_isBounded hne hbdd) p with ⟨x₀, hx₀, hx₀_eq⟩
  have hdx₀p : dist x₀ p ≤ r_hd := by rw [dist_comm, ← hx₀_eq]; exact hfr_G p hp_frG
  have hdpm : dist p m = η / 2 := by
    have hvec : m - p = (η / 2) • u := by
      have h2 : (2 : ℝ)⁻¹ • (z₂ - z₁) = (dist z₁ z₂ / 2) • u := by
        have hnz : dist z₁ z₂ = ‖z₂ - z₁‖ := by rw [dist_comm, dist_eq_norm]
        simp only [u, smul_smul, hnz]; rw [show ‖z₂ - z₁‖ / 2 * ‖z₂ - z₁‖⁻¹ = 2⁻¹ by field_simp]
      rw [show m - p = (2 : ℝ)⁻¹ • (z₂ - z₁) - u by simp only [m, p]; module, h2,
        show (dist z₁ z₂ / 2) • u - u = (dist z₁ z₂ / 2 - 1) • u by module,
        show dist z₁ z₂ / 2 - 1 = η / 2 by simp only [η]; ring]
    rw [dist_comm, dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hη0 zero_le_two), hu, mul_one]
  set R := r + r_hd + η / 2; have hR_pos : 0 < R := by simp only [R]; linarith
  have hR_le_2r : R ≤ 2 * r := by simp only [R]; linarith
  have hsdiff_sub : ball x₀ r \ Ω ⊆ (ball m R \ (ball z₁ 1 ∪ ball z₂ 1)) ∪ symmDiff Ω G := by
    rintro w ⟨hwB, hwΩ⟩; by_cases h12 : w ∈ ball z₁ 1 ∪ ball z₂ 1
    · exact Or.inr (Or.inr
        ⟨h12.elim (fun h1 ↦ (mem_unitBallUnion_iff J w).mpr ⟨z₁, hz₁, h1⟩)
          (fun h2 ↦ (mem_unitBallUnion_iff J w).mpr ⟨z₂, hz₂, h2⟩), hwΩ⟩)
    · refine Or.inl ⟨?_, h12⟩; rw [mem_ball] at hwB ⊢
      simp only [R]; linarith [dist_triangle w x₀ m, dist_triangle x₀ p m]
  have hvol_union : euclideanVolume n (ball x₀ r \ Ω) ≤
      euclideanVolume n (ball m R \ (ball z₁ 1 ∪ ball z₂ 1)) +
        euclideanVolume n (symmDiff Ω G) := by
    have hfin1 : volume (ball m R \ (ball z₁ 1 ∪ ball z₂ 1)) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.sdiff_subset)
    have hfin2 := volume_symmDiff_unitBallUnion_ne_top (J := J) hbdd
    rw [euclideanVolume_def, euclideanVolume_def, euclideanVolume_def,
      ← ENNReal.toReal_add hfin1 hfin2]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
      ((measure_mono hsdiff_sub).trans (measure_union_le _ _))
  have hslab_bd : euclideanVolume n (ball m R \ (ball z₁ 1 ∪ ball z₂ 1)) ≤
      (5 / 16) * κ * unitBallVolume n * r ^ (n + 1) := by
    have hmul : r * (16 * (4 : ℝ) ^ n) ≤ κ * unitBallVolume n :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (4 : ℝ) ^ n)).mp (min_le_right _ _)
    calc _ ≤ (R ^ 2 + η) * (2 * R) ^ n := euclideanVolume_ball_sdiff_two_unit_balls_le hsep hR_pos
      _ ≤ (5 * r ^ 2) * ((4 : ℝ) ^ n * r ^ n) := mul_le_mul (by nlinarith)
          ((pow_le_pow_left₀ (by positivity) (by linarith) n).trans_eq (mul_pow 4 r n))
          (by positivity) (by positivity)
      _ = (5 * (4 : ℝ) ^ n * r) * r ^ (n + 1) := by rw [pow_succ]; ring
      _ ≤ (5 / 16 * κ * unitBallVolume n) * r ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith [hdens x₀ hx₀ r hr_pos hr_lt_κ, (by positivity : 0 < κ * unitBallVolume n * r ^ (n + 1))]

private lemma diam_le_two_mul_card_mul_of_isPreconnected_subset_biUnion_closedBall
    {X : Type*} [PseudoMetricSpace X] {S : Set X} {J : Finset X} {R : ℝ}
    (hconn : IsPreconnected S) (hR : 0 ≤ R) (hcov : S ⊆ ⋃ z ∈ J, closedBall z R) :
    diam S ≤ 2 * (J.card : ℝ) * R := by
  classical
  refine diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  have hstep : ∀ m : ℕ, ∀ A ⊆ J, J.card - A.card ≤ m → x ∈ ⋃ z ∈ A, closedBall z R →
      (∀ z ∈ A, ∀ w ∈ closedBall z R, dist x w ≤ 2 * (A.card : ℝ) * R) →
      dist x y ≤ 2 * (J.card : ℝ) * R := fun m ↦ by
    induction m with
    | zero =>
      intro A hAJ hdiff _ hbd
      have hceq : A.card = J.card := le_antisymm (Finset.card_le_card hAJ) (by omega)
      rcases mem_iUnion₂.mp (hcov hy) with ⟨z, hzJ, hyz⟩
      exact (hbd z ((Finset.eq_of_subset_of_card_le hAJ hceq.ge) ▸ hzJ) y hyz).trans_eq
        (by rw [hceq])
    | succ m ih =>
      intro A hAJ hdiff hxA hbd
      set U := ⋃ z ∈ A, closedBall z R; set V := ⋃ z ∈ J \ A, closedBall z R
      by_cases hyU : y ∈ U
      · rcases mem_iUnion₂.mp hyU with ⟨z, hzA, hyz⟩
        have hle_c : (A.card : ℝ) ≤ (J.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAJ)
        exact (hbd z hzA y hyz).trans (by nlinarith)
      · have hUV : S ⊆ U ∪ V := fun w hw ↦ by
          rcases mem_iUnion₂.mp (hcov hw) with ⟨z, hzJ, hwz⟩
          exact if hzA : z ∈ A then Or.inl (mem_iUnion₂.mpr ⟨z, hzA, hwz⟩)
            else Or.inr (mem_iUnion₂.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hzJ, hzA⟩, hwz⟩)
        rcases (isPreconnected_closed_iff.mp hconn) U V
            (isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall)
            (isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall) hUV
            ⟨x, hx, hxA⟩ ⟨y, hy, (hUV hy).resolve_left hyU⟩ with ⟨p, _, hpU, hpV⟩
        rcases mem_iUnion₂.mp hpU with ⟨z₁, hz₁A, hpz₁⟩
        rcases mem_iUnion₂.mp hpV with ⟨z₂, hz₂sd, hpz₂⟩
        rcases Finset.mem_sdiff.mp hz₂sd with ⟨hz₂J, hz₂nA⟩
        have hci : (insert z₂ A).card = A.card + 1 := Finset.card_insert_of_notMem hz₂nA
        have hsub' : insert z₂ A ⊆ J := Finset.insert_subset hz₂J hAJ
        have hcard_ins : A.card + 1 ≤ J.card := hci ▸ Finset.card_le_card hsub'
        refine ih (insert z₂ A) hsub' (by omega)
          (by rcases mem_iUnion₂.mp hxA with ⟨z, hz, hxz⟩
              exact mem_iUnion₂.mpr ⟨z, Finset.mem_insert_of_mem hz, hxz⟩) fun z hz w hw ↦ ?_
        rw [hci, Nat.cast_add, Nat.cast_one]
        rcases Finset.mem_insert.mp hz with rfl | hzA
        · have hxp := hbd z₁ hz₁A p hpz₁; rw [mem_closedBall] at hpz₂ hw
          linarith [dist_triangle x p w, dist_comm z w ▸ dist_triangle p z w]
        · exact (hbd z hzA w hw).trans (by linarith)
  rcases mem_iUnion₂.mp (hcov hx) with ⟨z₀, hz₀J, hxz₀⟩
  refine hstep J.card {z₀} (Finset.singleton_subset_iff.mpr hz₀J) (Nat.sub_le _ _)
    (mem_iUnion₂.mpr ⟨z₀, Finset.mem_singleton_self z₀, hxz₀⟩) fun z hz w hw ↦ ?_
  rw [Finset.mem_singleton.mp hz] at hw; rw [Finset.card_singleton, Nat.cast_one]
  rw [mem_closedBall] at hxz₀ hw; linarith [dist_comm z₀ w ▸ dist_triangle x z₀ w]

private lemma diam_le_eight_mul_of_approximating_balls {n L : ℕ} {Ω : Set Euc[n + 1]}
    {J : Finset Euc[n + 1]} {η : ℝ} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (hconn : IsPreconnected Ω) (hJne : J.Nonempty) (hcardL : J.card ≤ L)
    (hvol_B : euclideanVolume n (symmDiff Ω (unitBallUnion J)) < unitBallVolume n)
    (hed : hausdorffEDist (frontier Ω) (frontier (unitBallUnion J)) ≠ ⊤) (hη0 : 0 ≤ η)
    (hhd : hausdorffDist (frontier Ω) (frontier (unitBallUnion J)) ≤ η * diam Ω)
    (hη_small : 2 * (L : ℝ) * η ≤ 1 / 2) : diam Ω ≤ 8 * (L : ℝ) := by
  set G := unitBallUnion J; set d := diam Ω; set R := 2 + η * d; set F := frontier Ω ∪ closure G
  have hd0 : 0 ≤ d := diam_nonneg; have hR0 : 0 ≤ R := by simp only [R]; positivity
  have hclG : closure G = ⋃ z ∈ J, closedBall z 1 :=
    (Set.Finite.closure_biUnion J.finite_toSet (fun z ↦ ball z 1)).trans
      (iUnion₂_congr fun z _ ↦ closure_ball z one_ne_zero)
  have hnear_F : ∀ p ∈ F, ∃ z ∈ J, dist p z ≤ 1 + η * d := fun p hp ↦ by
    rcases hp with hpfr | hpclG
    · rcases isClosed_frontier.exists_infDist_eq_dist (frontier_unitBallUnion_nonempty hJne) p
        with ⟨y, hyfrG, hpy⟩
      rcases mem_iUnion₂.mp (frontier_unitBallUnion_subset J hyfrG) with ⟨z, hzJ, hyz⟩
      rw [mem_sphere] at hyz; have hinf_le := (infDist_le_hausdorffDist_of_mem hpfr hed).trans hhd
      exact ⟨z, hzJ, by linarith [dist_triangle p y z]⟩
    · rcases mem_iUnion₂.mp (hclG ▸ hpclG) with ⟨z, hzJ, hpz⟩
      exact ⟨z, hzJ, by rw [mem_closedBall] at hpz; nlinarith⟩
  have hcov : closure Ω ⊆ ⋃ z ∈ J, closedBall z R := fun x hx ↦ by
    by_cases hxF : x ∈ F
    · rcases hnear_F x hxF with ⟨z, hzJ, hxz⟩
      exact mem_iUnion₂.mpr ⟨z, hzJ, mem_closedBall.mpr (by simp only [R]; linarith)⟩
    · have hxΩ : x ∈ Ω := by_contra fun hxnot ↦
        (not_or.mp hxF).1 (by rw [frontier, hopen.interior_eq]; exact ⟨hx, hxnot⟩)
      rcases (isClosed_frontier.union isClosed_closure).exists_infDist_eq_dist
          ((frontier_nonempty_of_nonempty_isBounded hne hbdd).mono subset_union_left) x with
        ⟨p, hpF, hxp⟩
      set t := infDist x F
      have ht_pos : 0 < t := by rw [show t = dist x p from hxp, dist_pos]; rintro rfl; exact hxF hpF
      have hdisj_F : Disjoint (ball x t) F := Set.disjoint_left.mpr fun w hw hwF ↦ by
        have hinf := infDist_le_dist_of_mem (x := x) (s := F) hwF
        rw [mem_ball, dist_comm] at hw; linarith
      have hvol_le := euclideanVolume_mono_of_ne_top (n := n) (fun w hw ↦
        Or.inl ⟨subset_of_isPreconnected_disjoint_frontier (convex_ball x t).isPreconnected
          (mem_ball_self ht_pos) hxΩ (hdisj_F.mono_right subset_union_left) hw,
          Set.disjoint_left.mp (hdisj_F.mono_right (subset_closure.trans subset_union_right)) hw⟩)
        (volume_symmDiff_unitBallUnion_ne_top hbdd)
      rw [euclideanVolume_ball_eq n x ht_pos] at hvol_le
      have ht_le : t ≤ 1 := by_contra fun hgt ↦ by
        have h1 : (1 : ℝ) ^ (n + 1) < t ^ (n + 1) :=
          pow_lt_pow_left₀ (not_le.mp hgt) zero_le_one (Nat.succ_ne_zero n)
        rw [one_pow] at h1; nlinarith [unitBallVolume_pos n]
      rcases hnear_F p hpF with ⟨z, hzJ, hpz⟩
      exact mem_iUnion₂.mpr
        ⟨z, hzJ, mem_closedBall.mpr (by simp only [R]; linarith [dist_triangle x p z])⟩
  have hdiam_cl : d ≤ 2 * (J.card : ℝ) * R := by
    rw [show d = diam (closure Ω) from (diam_closure Ω).symm]
    exact diam_le_two_mul_card_mul_of_isPreconnected_subset_biUnion_closedBall
      hconn.closure hR0 hcov
  have hcard_le : (J.card : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hcardL
  nlinarith [show d ≤ 2 * (L : ℝ) * (2 + η * d) from hdiam_cl.trans (by nlinarith)]

/-- Standard Lean axioms exterior-density single-ball collapse: for `n ≥ 1`, `L ≥ 1`, `α > 0`, `C >
  0`, and
`κ > 0`, there exists `c > 0` such that every `C^2` bounded domain normalized by `H_0(Ω) = n` and
`P(Ω) ≤ (L + 1 - a) P(B_1)` satisfying `CiraoloMaggiBubblingConclusion`, `HasExteriorDensity n Ω κ`,
and `cmcDeficit n Ω H ≤ c` collapses to `J.card = 1`. -/
theorem proposition_2_2_part_ii {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) {α C κ : ℝ} {Cγ : ℝ → ℝ}
    (hα : 0 < α) (hC : 0 < C) (hκ : 0 < κ) :
    ∃ c > 0, ∀ a ∈ Ioc (0 : ℝ) 1, ∀ (Ω : Set Euc[n + 1]) (H : Euc[n + 1] → ℝ)
      (J : Finset Euc[n + 1]), IsC2BoundedDomain n Ω → HasExteriorDensity n Ω κ →
      referenceMeanCurvature n Ω = (n : ℝ) →
      euclideanPerimeter n Ω ≤ ((L : ℝ) + 1 - a) * unitBallPerimeter n →
      CiraoloMaggiBubblingConclusion n L α C Cγ Ω H J →
      cmcDeficit n Ω H ≤ c → J.card = 1 := by
  have hVpos := unitBallVolume_pos n
  set V := ((L : ℝ) + 1) * unitBallVolume n; have hV : 0 < V := by positivity
  set D := 8 * (L : ℝ); set r := min (κ / 2) (κ * unitBallVolume n / (16 * (4 : ℝ) ^ n))
  have hr_pos : 0 < r := lt_min (half_pos hκ) (div_pos (mul_pos hκ hVpos) (by positivity))
  set s₀ := min (r / 4) (r ^ 2 / 4); set β := α / (4 * (n : ℝ) ^ 2 * (n + 1))
  have hs₀ : 0 < s₀ := lt_min (by positivity) (by positivity)
  have hβ_pos : 0 < β := div_pos hα (by positivity)
  set A₁ := C * (L : ℝ) ^ 2; set A₂ := C * (L : ℝ) ^ ((3 : ℝ) / n) * D
  have hA₁_pos : 0 < A₁ := mul_pos hC (pow_pos (Nat.cast_pos.mpr hL) 2)
  have hA₂_pos : 0 < A₂ := mul_pos (mul_pos hC (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hL) _))
    (mul_pos (by norm_num) (Nat.cast_pos.mpr hL))
  set t_vol := min (1 / 2) (min (unitBallVolume n / (2 * V))
    (min ((κ / 4) * unitBallVolume n * r ^ (n + 1) / V) (s₀ ^ (n + 1) * unitBallVolume n / V)))
  have ht_vol_pos : 0 < t_vol :=
    lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  set t_hd := min 2 s₀; have ht_hd_pos : 0 < t_hd := lt_min two_pos hs₀
  refine ⟨min ((t_vol / A₁) ^ α⁻¹) ((t_hd / A₂) ^ β⁻¹),
    lt_min (Real.rpow_pos_of_pos (div_pos ht_vol_pos hA₁_pos) _)
      (Real.rpow_pos_of_pos (div_pos ht_hd_pos hA₂_pos) _),
    fun a ha Ω H J hΩ hdens hH₀ hP_le hbub hδc ↦ ?_⟩
  have hΩ_def := (isC2BoundedDomain_iff n Ω).mp hΩ
  rcases (ciraoloMaggiBubblingConclusion_iff n L α C Cγ Ω H J).mp hbub with
    ⟨hVΩ, _, hDΩ, hed, hdisj, hcardL, hsymm_div, _, _, hhd_div, _⟩
  have hVle : euclideanVolume n Ω ≤ V := by
    rw [referenceMeanCurvature_def] at hH₀
    have hPeq := (div_eq_iff (by positivity : (n + 1 : ℝ) * euclideanVolume n Ω ≠ 0)).mp hH₀
    have hPle' : euclideanPerimeter n Ω ≤ ((L : ℝ) + 1) * unitBallPerimeter n :=
      hP_le.trans (mul_le_mul_of_nonneg_right (by linarith [ha.1]) (unitBallPerimeter_pos n).le)
    rw [unitBallPerimeter_eq_succ_mul_unitBallVolume n] at hPle'
    nlinarith [Nat.cast_pos (α := ℝ).mpr hn, (by positivity : (0 : ℝ) < n + 1)]
  set δ := cmcDeficit n Ω H; have hδ0 : 0 ≤ δ := cmcDeficit_nonneg n Ω H
  have hδα := mul_rpow_le_of_le_rpow_inv hA₁_pos hδ0 ht_vol_pos hα (hδc.trans (min_le_left _ _))
  have hδβ := mul_rpow_le_of_le_rpow_inv hA₂_pos hδ0 ht_hd_pos hβ_pos (hδc.trans (min_le_right _ _))
  have hsymm_le_tV : euclideanVolume n (symmDiff Ω (unitBallUnion J)) ≤ t_vol * V :=
    ((div_le_iff₀ hVΩ).mp hsymm_div).trans (mul_le_mul hδα hVle hVΩ.le ht_vol_pos.le)
  have hvol_Ω : euclideanVolume n (symmDiff Ω (unitBallUnion J)) < euclideanVolume n Ω := by
    have hle_half := hδα.trans (min_le_left _ _); nlinarith [(div_le_iff₀ hVΩ).mp hsymm_div]
  have hvol_B : euclideanVolume n (symmDiff Ω (unitBallUnion J)) < unitBallVolume n := by
    have h2 : t_vol * (2 * V) ≤ unitBallVolume n :=
      (le_div_iff₀ (by positivity : 0 < 2 * V)).mp ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    rw [show unitBallUnion J = ∅ by simp [unitBallUnion_def, hemp],
      show symmDiff Ω ∅ = Ω by simp] at hvol_Ω; exact lt_irrefl _ hvol_Ω
  set η := C * (L : ℝ) ^ ((3 : ℝ) / n) * δ ^ β
  have hη0 : 0 ≤ η := mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg L) _))
    (Real.rpow_nonneg hδ0 _)
  have hDle : diam Ω ≤ D :=
    diam_le_eight_mul_of_approximating_balls hΩ_def.1 hΩ_def.2.1 hΩ_def.2.2.1 hΩ_def.2.2.2.1
      hJne hcardL hvol_B hed hη0 ((div_le_iff₀ hDΩ).mp hhd_div) (by
        have hle2 : A₂ * δ ^ β ≤ 2 := hδβ.trans (min_le_left _ _)
        have hA₂_eq : A₂ * δ ^ β = 4 * (2 * (L : ℝ) * η) := by simp only [A₂, D, η]; ring
        linarith)
  set r_hd := hausdorffDist (frontier Ω) (frontier (unitBallUnion J))
  have hr_hd_s₀ : r_hd ≤ s₀ :=
    ((((div_le_iff₀ hDΩ).mp hhd_div).trans
      ((mul_le_mul_of_nonneg_left hDle hη0).trans_eq (by simp only [A₂, η]; ring))).trans
        hδβ).trans (min_le_right _ _)
  have hsmall_vol : euclideanVolume n (symmDiff Ω (unitBallUnion J)) <
      (κ / 2) * unitBallVolume n * r ^ (n + 1) := by
    have h2 : t_vol * V ≤ (κ / 4) * unitBallVolume n * r ^ (n + 1) := (le_div_iff₀ hV).mp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith [(by positivity : 0 < κ * unitBallVolume n * r ^ (n + 1))]
  have hv_le_s₀ : (euclideanVolume n (symmDiff Ω (unitBallUnion J)) / unitBallVolume n) ^
      ((1 : ℝ) / (n + 1 : ℝ)) ≤ s₀ := by
    have h2 := (div_le_iff₀ hVpos).mpr (hsymm_le_tV.trans ((le_div_iff₀ hV).mp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)) :
        t_vol ≤ s₀ ^ (n + 1) * unitBallVolume n / V)))
    calc _ ≤ (s₀ ^ (n + 1)) ^ ((1 : ℝ) / (n + 1 : ℝ)) :=
          Real.rpow_le_rpow (div_nonneg (euclideanVolume_nonneg n _) hVpos.le) h2 (by positivity)
      _ = s₀ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hs₀.le]; simp [Nat.cast_add_one_ne_zero]
  have hs₀_r4 : s₀ ≤ r / 4 := min_le_left _ _
  have hs₀_r24 : s₀ ≤ r ^ 2 / 4 := min_le_right _ _
  exact card_eq_one_of_exterior_density hΩ_def.2.2.2.1 hΩ_def.2.1 hΩ_def.2.2.1 hκ hdens hdisj
    hausdorffDist_nonneg (fun x hx ↦ infDist_le_hausdorffDist_of_mem hx hed)
    (fun y hy ↦ by
      rw [hausdorffDist_comm]
      exact infDist_le_hausdorffDist_of_mem hy (by rwa [hausdorffEDist_comm]))
    hvol_Ω hvol_B (by linarith) (by linarith) hsmall_vol

/-! ### Section 4: Ciraolo–Maggi quantitative bubbling megatheorem and corollaries -/

/-- **Ciraolo–Maggi Quantitative Multi-Bubble Stability and Near-Tangency Theorem**
(Ciraolo–Maggi 2017, *Comm. Pure Appl. Math.* 70, no. 4, 665–716). -/
megatheorem ciraolo_maggi_bubbling {n : ℕ} (hn : 2 ≤ n) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ Cγ : ℝ → ℝ,
      (∀ γ ∈ Set.Ioo (0 : ℝ) 1, 0 < Cγ γ) ∧
      ∀ (L : ℕ), 1 ≤ L → ∀ a ∈ Set.Ioc (0 : ℝ) 1,
        ∃ c > 0,
          ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
            (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
            (H : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
            IsC2BoundedDomain n Ω →
            HasMeanCurvature Ω ν H →
            (∀ x ∈ frontier Ω, 0 < H x) →
            referenceMeanCurvature n Ω = (n : ℝ) →
            euclideanPerimeter n Ω ≤ ((L : ℝ) + 1 - a) * unitBallPerimeter n →
            cmcDeficit n Ω H ≤ c →
            ∃ J, CiraoloMaggiBubblingConclusion n L α C Cγ Ω H J ∧
              (2 ≤ J.card → ∀ z₁ ∈ J, ∃ z₂ ∈ J, z₂ ≠ z₁ ∧
                (dist z₁ z₂ - 2) / Metric.diam Ω ≤
                  C * cmcDeficit n Ω H ^ (α / (4 * (n + 1 : ℝ))))

/-- Multi-bubble stability projection of `ciraolo_maggi_bubbling`, retaining the full seven-estimate
`CiraoloMaggiBubblingConclusion` under the Ciraolo–Maggi multi-bubble hypotheses. -/
@[megatheorem_corollary]
theorem ciraolo_maggi_multi_bubble {n : ℕ} (hn : 2 ≤ n) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ Cγ : ℝ → ℝ,
      (∀ γ ∈ Set.Ioo (0 : ℝ) 1, 0 < Cγ γ) ∧
      ∀ (L : ℕ), 1 ≤ L → ∀ a ∈ Set.Ioc (0 : ℝ) 1,
        ∃ c > 0,
          ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
            (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
            (H : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
            IsC2BoundedDomain n Ω →
            HasMeanCurvature Ω ν H →
            (∀ x ∈ frontier Ω, 0 < H x) →
            referenceMeanCurvature n Ω = (n : ℝ) →
            euclideanPerimeter n Ω ≤ ((L : ℝ) + 1 - a) * unitBallPerimeter n →
            cmcDeficit n Ω H ≤ c →
            ∃ J, CiraoloMaggiBubblingConclusion n L α C Cγ Ω H J := by
  obtain ⟨α, hα, C, hC, Cγ, hCγ, hCM⟩ := ciraolo_maggi_bubbling hn
  refine ⟨α, hα, C, hC, Cγ, hCγ, fun L hL a ha ↦ ?_⟩
  obtain ⟨c, hc, hΩJ⟩ := hCM L hL a ha
  exact ⟨c, hc, fun Ω ν H hΩ hH hHpos hH₀ hP hδ ↦
    let ⟨J, hbub, _⟩ := hΩJ Ω ν H hΩ hH hHpos hH₀ hP hδ
    ⟨J, hbub⟩⟩

/-- **Exterior-Density Single-Ball Collapse** (Ciraolo–Maggi 2017): combining
`ciraolo_maggi_bubbling` with the standard Lean axioms geometric deduction `proposition_2_2_part_ii`
yields
single-ball collapse (`J.card = 1`) under uniform exterior density `HasExteriorDensity n Ω κ`. -/
@[megatheorem_corollary]
theorem ciraolo_maggi_exterior_density_single_ball {n : ℕ} (hn : 2 ≤ n) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ Cγ : ℝ → ℝ,
      (∀ γ ∈ Set.Ioo (0 : ℝ) 1, 0 < Cγ γ) ∧
      ∀ (L : ℕ), 1 ≤ L → ∀ a ∈ Set.Ioc (0 : ℝ) 1, ∀ κ ∈ Set.Ioo (0 : ℝ) 1,
        ∃ c > 0,
          ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
            (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
            (H : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
            IsC2BoundedDomain n Ω →
            HasMeanCurvature Ω ν H →
            (∀ x ∈ frontier Ω, 0 < H x) →
            HasExteriorDensity n Ω κ →
            referenceMeanCurvature n Ω = (n : ℝ) →
            euclideanPerimeter n Ω ≤ ((L : ℝ) + 1 - a) * unitBallPerimeter n →
            cmcDeficit n Ω H ≤ c →
            ∃ J, J.card = 1 ∧ CiraoloMaggiBubblingConclusion n L α C Cγ Ω H J := by
  obtain ⟨α, hα, C, hC, Cγ, hCγ, hCM⟩ := ciraolo_maggi_bubbling hn
  refine ⟨α, hα, C, hC, Cγ, hCγ, fun L hL a ha κ hκ ↦ ?_⟩
  obtain ⟨c₁, hc₁, hCM_c₁⟩ := hCM L hL a ha
  obtain ⟨c₂, hc₂, hprop⟩ :=
    proposition_2_2_part_ii (Cγ := Cγ) (by omega : 1 ≤ n) hL hα.1 hC hκ.1
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun Ω ν H hΩ hH hHpos hdens hH₀ hP hδ ↦ ?_⟩
  obtain ⟨J, hbub, _⟩ := hCM_c₁ Ω ν H hΩ hH hHpos hH₀ hP (hδ.trans (min_le_left c₁ c₂))
  exact ⟨J, hprop a ha Ω H J hΩ hdens hH₀ hP hbub (hδ.trans (min_le_right c₁ c₂)), hbub⟩

end PaperLib.HypersurfaceRigidity
