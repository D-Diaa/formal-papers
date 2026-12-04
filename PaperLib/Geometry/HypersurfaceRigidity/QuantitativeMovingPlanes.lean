module

public import PaperLib.Geometry.HypersurfaceRigidity.MovingPlaneGeometry
public import PaperLib.Geometry.HypersurfaceRigidity.TorsionDeficit
public import PaperLib.Meta.Megatheorem
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Geometry.HypersurfaceRigidity.DirectionalStability
import PaperLib.Geometry.Euclidean.HypersurfaceRigidity.EuclideanPrincipalCurvatures
import PaperLib.Geometry.Euclidean.HypersurfaceRigidity.SpaceFormBridge
import PaperLib.Geometry.Euclidean.HypersurfaceRigidity.SpaceFormStability
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Quantitative Moving-Plane Stability in Euclidean Space

Euclidean quantitative Alexandrov stability via the method of moving planes (Ciraolo–Vezzoni),
normalized mean curvature continuity and oscillation guards, directional approximate reflection
symmetry across critical moving hyperplanes, standard Lean axioms synthesis of approximate central
point inversion about the coordinate critical center, concentric-annulus Hausdorff proximity to the
midpoint sphere, standard Lean axioms disconnected two-ball sharpness counterexamples, and
`@[megatheorem_corollary]` consequences derived from `ciraolo_roncoroni_vezzoni_spaceForm_linear`.

## Main declarations

* `HypersurfaceRigidity.HasNormalizedMeanCurvature.isOutwardUnitNormal`,
  `HypersurfaceRigidity.HasNormalizedMeanCurvature.eqOn_frontier`,
  `HypersurfaceRigidity.HasNormalizedMeanCurvature.continuousOn_frontier`,
  `HypersurfaceRigidity.HasNormalizedMeanCurvature.bddAbove_image_frontier`,
  `HypersurfaceRigidity.HasNormalizedMeanCurvature.bddBelow_image_frontier`,
  `HypersurfaceRigidity.HasNormalizedMeanCurvature.oscillationOn_frontier_nonneg`,
  `HypersurfaceRigidity.oscillationOn_normalized_eq`:
  normalized mean curvature uniqueness, boundary continuity, compactness boundedness guards, and
  unnormalized-to-normalized oscillation scaling.
* `HypersurfaceRigidity.DirectionalApproxSymmetry`,
  `HypersurfaceRigidity.directionalApproxSymmetry_iff`,
  `HypersurfaceRigidity.directionalApproxSymmetry_ball`,
  `HypersurfaceRigidity.not_directionalApproxSymmetry_neg_const`,
  `HypersurfaceRigidity.not_directionalApproxSymmetry_const_normal_ball`,
  `HypersurfaceRigidity.central_approx_symmetry_of_directional`:
  directional approximate reflection symmetry across critical moving hyperplanes and standard Lean
  axioms iterated synthesis of central point-inversion symmetry about `coordCenter`.
* `HypersurfaceRigidity.CiraoloVezzoniStabilityConclusion`,
  `HypersurfaceRigidity.ciraoloVezzoniStabilityConclusion_iff`,
  `HypersurfaceRigidity.ciraoloVezzoniStabilityConclusion_ball`,
  `HypersurfaceRigidity.not_ciraoloVezzoniStabilityConclusion_empty`,
  `HypersurfaceRigidity.exists_sphere_nonempty_homeomorph_of_ciraoloVezzoniStabilityConclusion`,
  `HypersurfaceRigidity.frontier_subset_annulus_of_concentric_balls`,
  `HypersurfaceRigidity.hausdorffDist_frontier_sphere_le_of_concentric_balls`,
  `HypersurfaceRigidity.hausdorffDist_frontier_innerSphere_le_of_concentric_balls`,
  `HypersurfaceRigidity.hausdorffDist_frontier_midSphere_le_of_concentric_balls`,
  `HypersurfaceRigidity.exists_sphere_hausdorffDist_le_of_ciraoloVezzoniStabilityConclusion`,
  `HypersurfaceRigidity.not_ciraoloVezzoniStabilityConclusion_of_disjoint_balls`,
  `HypersurfaceRigidity.not_ciraoloVezzoniStabilityConclusion_two_disjoint_balls`,
  `HypersurfaceRigidity.ciraolo_vezzoni_joint_hypotheses_ball`:
  concentric-ball and linear `C^1` radial-graph stability conclusion, midpoint-sphere Hausdorff
  bounds, standard Lean axioms disconnected two-ball sharpness counterexamples, and joint
  intended-domain ball hypothesis verification.
* `HypersurfaceRigidity.ciraolo_vezzoni_directional`,
  `HypersurfaceRigidity.ciraolo_vezzoni_euclidean`,
  `HypersurfaceRigidity.ciraolo_vezzoni_central_symmetry`,
  `HypersurfaceRigidity.ciraolo_vezzoni_hausdorff_midSphere`,
  `HypersurfaceRigidity.ciraolo_vezzoni_unnormalized`:
  `@[megatheorem_corollary]` quantitative moving-plane directional reflection symmetry, sharp
  Euclidean stability, central-inversion, midpoint-sphere Hausdorff, and unnormalized mean
  curvature corollaries derived from `ciraolo_roncoroni_vezzoni_spaceForm_linear`.
-/

@[expose] public section

namespace HypersurfaceRigidity

open Metric Set
open scoped Pointwise Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### Auxiliary Euclidean sphere and disjoint-union helpers -/

private lemma norm_single_unit {d : ℕ} (i : Fin d) : ‖(e[i] : Euc[d])‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i

private lemma nonempty_sphere_euc {n : ℕ} (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) :
    (sphere c r).Nonempty := by
  refine ⟨c + r • e[(0 : Fin (n + 1))], ?_⟩
  rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, norm_single_unit, mul_one]

private lemma nonempty_frontier_ball_euc {n : ℕ} (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) :
    (frontier (ball c r)).Nonempty :=
  frontier_ball c hr.ne' ▸ nonempty_sphere_euc c hr

private lemma frontier_union_of_disjoint_closure {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (hdisj : Disjoint (closure A) (closure B)) :
    frontier (A ∪ B) = frontier A ∪ frontier B := by
  ext x
  simp only [frontier, (hA.union hB).interior_eq, hA.interior_eq, hB.interior_eq,
    closure_union, Set.mem_sdiff, mem_union]
  refine ⟨fun ⟨h, hnot⟩ ↦ h.elim (fun hxA ↦ Or.inl ⟨hxA, fun h' ↦ hnot (Or.inl h')⟩)
      (fun hxB ↦ Or.inr ⟨hxB, fun h' ↦ hnot (Or.inr h')⟩), ?_⟩
  rintro (⟨hxA, hnotA⟩ | ⟨hxB, hnotB⟩)
  · exact ⟨Or.inl hxA, fun h ↦ h.elim hnotA fun hxB ↦
      Set.disjoint_left.mp hdisj hxA (subset_closure hxB)⟩
  · exact ⟨Or.inr hxB, fun h ↦ h.elim (fun hxA ↦
      Set.disjoint_left.mp hdisj (subset_closure hxA) hxB) hnotB⟩

private lemma isC2BoundedOpen_union_of_disjoint_closure {n : ℕ} {A B : Set Euc[n + 1]}
    (hA : IsC2BoundedOpen n A) (hB : IsC2BoundedOpen n B)
    (hdisj : Disjoint (closure A) (closure B)) :
    IsC2BoundedOpen n (A ∪ B) := by
  rcases (isC2BoundedOpen_iff n A).mp hA with ⟨hAopen, hAbdd, hAne, hAreg⟩
  rcases (isC2BoundedOpen_iff n B).mp hB with ⟨hBopen, hBbdd, -, hBreg⟩
  have hfr := frontier_union_of_disjoint_closure hAopen hBopen hdisj
  have hbranch : ∀ {P Q : Set Euc[n + 1]} {x : Euc[n + 1]},
      P ∪ Q = A ∪ B → frontier (A ∪ B) = frontier P ∪ frontier Q →
      Disjoint (closure P) (closure Q) → x ∈ frontier P →
      (∀ z ∈ frontier P, ∃ U, IsOpen U ∧ z ∈ U ∧ ∃ φ : Euc[n + 1] → ℝ,
        ContDiffOn ℝ 2 φ U ∧ (∀ y ∈ U, y ∈ P ↔ φ y < 0) ∧
        (∀ y ∈ U, y ∈ frontier P ↔ φ y = 0) ∧ gradient φ z ≠ 0) →
      ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ φ : Euc[n + 1] → ℝ,
        ContDiffOn ℝ 2 φ U ∧ (∀ y ∈ U, y ∈ A ∪ B ↔ φ y < 0) ∧
        (∀ y ∈ U, y ∈ frontier (A ∪ B) ↔ φ y = 0) ∧ gradient φ x ≠ 0 := by
    intro P Q x hPQ hfrPQ hdisjPQ hx hPreg
    have hxnotQ : x ∉ closure Q :=
      fun h ↦ Set.disjoint_left.mp hdisjPQ (frontier_subset_closure hx) h
    rcases hPreg x hx with ⟨U, hUopen, hxU, φ, hφcd, hφP, hφfr, hg⟩
    refine ⟨U ∩ (closure Q)ᶜ, hUopen.inter isClosed_closure.isOpen_compl, ⟨hxU, hxnotQ⟩, φ,
      hφcd.mono inter_subset_left, fun y hy ↦ ?_, fun y hy ↦ ?_, hg⟩
    · rw [← hPQ]
      exact ⟨fun h ↦ (hφP y hy.1).mp (h.resolve_right fun hQy ↦ hy.2 (subset_closure hQy)),
        fun h ↦ Or.inl ((hφP y hy.1).mpr h)⟩
    · rw [hfrPQ]
      exact ⟨fun h ↦ (hφfr y hy.1).mp (h.resolve_right fun hQy ↦
          hy.2 (frontier_subset_closure hQy)),
        fun h ↦ Or.inl ((hφfr y hy.1).mpr h)⟩
  refine (isC2BoundedOpen_iff n (A ∪ B)).mpr
    ⟨hAopen.union hBopen, hAbdd.union hBbdd, hAne.mono subset_union_left, fun x hx ↦ ?_⟩
  exact (hfr ▸ hx).elim (fun hxA ↦ hbranch rfl hfr hdisj hxA hAreg)
    (fun hxB ↦ hbranch (union_comm B A) (hfr.trans (union_comm _ _)) hdisj.symm hxB hBreg)

private lemma hasMeanCurvature_union_of_disjoint_closure {n : ℕ} {A B : Set Euc[n + 1]}
    {ν₁ ν₂ : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hA : IsOpen A) (hB : IsOpen B) (hdisj : Disjoint (closure A) (closure B))
    (h1 : HasMeanCurvature A ν₁ H) (h2 : HasMeanCurvature B ν₂ H) :
    ∃ ν, HasMeanCurvature (A ∪ B) ν H := by
  classical
  let ν : Euc[n + 1] → Euc[n + 1] := fun x ↦ if x ∈ closure A then ν₁ x else ν₂ x
  have hfr := frontier_union_of_disjoint_closure hA hB hdisj
  have hloc : ∀ {P Q : Set Euc[n + 1]} {νP : Euc[n + 1] → Euc[n + 1]} {x : Euc[n + 1]},
      P ∪ Q = A ∪ B → frontier (A ∪ B) = frontier P ∪ frontier Q →
      Disjoint (closure P) (closure Q) → x ∈ frontier P →
      (∀ y ∈ frontier P, ν y = νP y) → HasMeanCurvature P νP H →
      (‖ν x‖ = 1 ∧ ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ φ : Euc[n + 1] → ℝ,
        ContDiffOn ℝ 2 φ U ∧ (∀ y ∈ U, y ∈ A ∪ B ↔ φ y < 0) ∧
        (∀ y ∈ U, y ∈ frontier (A ∪ B) ↔ φ y = 0) ∧
        gradient φ x ≠ 0 ∧ ν x = ‖gradient φ x‖⁻¹ • gradient φ x) ∧
      (∃ U, IsOpen U ∧ x ∈ U ∧ ∃ νExt : Euc[n + 1] → Euc[n + 1],
        ContDiffOn ℝ 1 νExt U ∧ (∀ y ∈ U ∩ frontier (A ∪ B), νExt y = ν y) ∧
        H x = (∑ i : Fin (n + 1), inner ℝ (fderiv ℝ νExt x e[i]) e[i]) -
          inner ℝ (fderiv ℝ νExt x (ν x)) (ν x)) := by
    intro P Q νP x hPQ hfrPQ hdisjPQ hx hνP hP
    have hP' := (hasMeanCurvature_iff _ _ _).mp hP
    have hxnotQ : x ∉ closure Q :=
      fun h ↦ Set.disjoint_left.mp hdisjPQ (frontier_subset_closure hx) h
    rcases (isOutwardUnitNormal_iff _ _).mp hP'.1 x hx with
      ⟨hnorm, U, hUopen, hxU, φ, hφcd, hφP, hφfr, hgrad, hνeq⟩
    rcases hP'.2 x hx with ⟨V, hVopen, hxV, νExt, hνcd, hνagree, hHeq⟩
    refine ⟨⟨hνP x hx ▸ hnorm, U ∩ (closure Q)ᶜ, hUopen.inter isClosed_closure.isOpen_compl,
      ⟨hxU, hxnotQ⟩, φ, hφcd.mono inter_subset_left, fun y hy ↦ ?_, fun y hy ↦ ?_, hgrad,
      (hνP x hx).trans hνeq⟩,
      V ∩ (closure Q)ᶜ, hVopen.inter isClosed_closure.isOpen_compl, ⟨hxV, hxnotQ⟩, νExt,
      hνcd.mono inter_subset_left, fun y hy ↦ ?_, (hνP x hx).symm ▸ hHeq⟩
    · rw [← hPQ]
      exact ⟨fun h ↦ (hφP y hy.1).mp (h.resolve_right fun hQ ↦ hy.2 (subset_closure hQ)),
        fun h ↦ Or.inl ((hφP y hy.1).mpr h)⟩
    · rw [hfrPQ]
      exact ⟨fun h ↦ (hφfr y hy.1).mp (h.resolve_right fun hQ ↦ hy.2 (frontier_subset_closure hQ)),
        fun h ↦ Or.inl ((hφfr y hy.1).mpr h)⟩
    · have hyP : y ∈ frontier P :=
        (hfrPQ ▸ hy.2).resolve_right fun hQ ↦ hy.1.2 (frontier_subset_closure hQ)
      exact (hνagree y ⟨hy.1.1, hyP⟩).trans (hνP y hyP).symm
  have hνA : ∀ y ∈ frontier A, ν y = ν₁ y := fun y hy ↦ by simp [ν, frontier_subset_closure hy]
  have hνB : ∀ y ∈ frontier B, ν y = ν₂ y := fun y hy ↦ by
    have hnot : y ∉ closure A := fun h ↦ Set.disjoint_left.mp hdisj h (frontier_subset_closure hy)
    simp [ν, hnot]
  refine ⟨ν, (hasMeanCurvature_iff _ _ _).mpr ⟨(isOutwardUnitNormal_iff _ _).mpr fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩⟩
  · exact (hfr ▸ hx).elim (fun hxA ↦ (hloc rfl hfr hdisj hxA hνA h1).1)
      (fun hxB ↦ (hloc (union_comm B A) (hfr.trans (union_comm _ _)) hdisj.symm hxB hνB h2).1)
  · exact (hfr ▸ hx).elim (fun hxA ↦ (hloc rfl hfr hdisj hxA hνA h1).2)
      (fun hxB ↦ (hloc (union_comm B A) (hfr.trans (union_comm _ _)) hdisj.symm hxB hνB h2).2)

/-! ### 1. Normalized Mean Curvature Continuity, Boundedness, and Oscillation Guards -/

section NormalizedMeanCurvature

/-- Any pair `(ν, H)` satisfying `HasNormalizedMeanCurvature n Ω ν H` furnishes an outward unit
normal `ν` to `Ω`. -/
theorem HasNormalizedMeanCurvature.isOutwardUnitNormal {n : ℕ} {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hH : HasNormalizedMeanCurvature n Ω ν H) : IsOutwardUnitNormal Ω ν :=
  ((hasMeanCurvature_iff _ _ _).mp ((hasNormalizedMeanCurvature_iff n Ω ν H).mp hH)).1

/-- For `n ≥ 1`, any two normalized mean curvature functions associated with `Ω` agree everywhere
on `frontier Ω`. -/
theorem HasNormalizedMeanCurvature.eqOn_frontier {n : ℕ} (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    {ν₁ ν₂ : Euc[n + 1] → Euc[n + 1]} {H₁ H₂ : Euc[n + 1] → ℝ}
    (hH₁ : HasNormalizedMeanCurvature n Ω ν₁ H₁)
    (hH₂ : HasNormalizedMeanCurvature n Ω ν₂ H₂) :
    EqOn H₁ H₂ (frontier Ω) := fun _ hx ↦
  mul_left_cancel₀ (Nat.cast_pos (α := ℝ).mpr hn).ne'
    (((hasNormalizedMeanCurvature_iff n Ω ν₁ H₁).mp hH₁).eqOn_frontier
      ((hasNormalizedMeanCurvature_iff n Ω ν₂ H₂).mp hH₂) hx)

/-- On any `C^2` bounded open set `Ω ⊆ ℝ^{n+1}` with `n ≥ 1`, every normalized mean curvature
function `H` satisfying `HasNormalizedMeanCurvature n Ω ν H` is continuous on `frontier Ω`. -/
theorem HasNormalizedMeanCurvature.continuousOn_frontier {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set Euc[n + 1]} {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedOpen n Ω) (hH : HasNormalizedMeanCurvature n Ω ν H) :
    ContinuousOn H (frontier Ω) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hmul : ContinuousOn (fun x ↦ (n : ℝ) * H x) (frontier Ω) :=
    ((hasNormalizedMeanCurvature_iff n Ω ν H).mp hH).continuousOn_frontier hΩ
  have heq : H = fun x ↦ (n : ℝ)⁻¹ * ((n : ℝ) * H x) :=
    funext fun x ↦ (inv_mul_cancel_left₀ hn0 (H x)).symm
  exact heq ▸ continuousOn_const.mul hmul

/-- On any `C^2` bounded open set `Ω ⊆ ℝ^{n+1}` with `n ≥ 1`, the boundary image `H '' frontier Ω`
of a normalized mean curvature function is bounded above. -/
theorem HasNormalizedMeanCurvature.bddAbove_image_frontier {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set Euc[n + 1]} {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedOpen n Ω) (hH : HasNormalizedMeanCurvature n Ω ν H) :
    BddAbove (H '' frontier Ω) :=
  (hΩ.isCompact_frontier.image_of_continuousOn (hH.continuousOn_frontier hn hΩ)).bddAbove

/-- On any `C^2` bounded open set `Ω ⊆ ℝ^{n+1}` with `n ≥ 1`, the boundary image `H '' frontier Ω`
of a normalized mean curvature function is bounded below. -/
theorem HasNormalizedMeanCurvature.bddBelow_image_frontier {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set Euc[n + 1]} {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedOpen n Ω) (hH : HasNormalizedMeanCurvature n Ω ν H) :
    BddBelow (H '' frontier Ω) :=
  (hΩ.isCompact_frontier.image_of_continuousOn (hH.continuousOn_frontier hn hΩ)).bddBelow

/-- On any `C^2` bounded open set `Ω ⊆ ℝ^{n+1}` with `n ≥ 1`, the boundary oscillation
`oscillationOn H (frontier Ω)` of a normalized mean curvature function is nonnegative. -/
theorem HasNormalizedMeanCurvature.oscillationOn_frontier_nonneg {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set Euc[n + 1]} {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedOpen n Ω) (hH : HasNormalizedMeanCurvature n Ω ν H) :
    0 ≤ oscillationOn H (frontier Ω) :=
  oscillationOn_nonneg hΩ.frontier_nonempty
    (hH.bddAbove_image_frontier hn hΩ) (hH.bddBelow_image_frontier hn hΩ)

/-- Oscillation scales by `n` between unnormalized mean curvature `H_unnorm = n · H_norm` and
normalized mean curvature `H_norm` on any set `S`. -/
theorem oscillationOn_normalized_eq (n : ℕ) {α : Type*} {H_unnorm H_norm : α → ℝ} {S : Set α}
    (h : ∀ x ∈ S, H_unnorm x = (n : ℝ) * H_norm x) :
    oscillationOn H_unnorm S = (n : ℝ) * oscillationOn H_norm S := by
  have himg : H_unnorm '' S = (fun x ↦ (n : ℝ) * H_norm x) '' S := Set.image_congr h
  rw [oscillationOn_def, himg, ← oscillationOn_def, oscillationOn_const_mul,
    abs_of_nonneg (Nat.cast_nonneg n)]

end NormalizedMeanCurvature

/-! ### 2. Directional Approximate Reflection Symmetry and Central Inversion Synthesis -/

section DirectionalSymmetry

/-- Directional approximate reflection symmetry of `frontier Ω` with normal field `ν` across its
critical moving hyperplane in direction `ω`: every `p ∈ frontier Ω` reflects to within position and
normal error `C * oscillationOn H (frontier Ω)` of some `q ∈ frontier Ω`. -/
def DirectionalApproxSymmetry {n : ℕ} (C : ℝ) (Ω : Set Euc[n + 1])
    (ν : Euc[n + 1] → Euc[n + 1]) (H : Euc[n + 1] → ℝ) (ω : Euc[n + 1]) : Prop :=
  ∀ p ∈ frontier Ω, ∃ q ∈ frontier Ω,
    ‖reflectHyperplane ω (criticalMovingParam Ω ω) p - q‖ +
      ‖reflectLinear ω (ν p) - ν q‖ ≤ C * oscillationOn H (frontier Ω)

@[simp, grind =]
theorem directionalApproxSymmetry_iff {n : ℕ} (C : ℝ) (Ω : Set Euc[n + 1])
    (ν : Euc[n + 1] → Euc[n + 1]) (H : Euc[n + 1] → ℝ) (ω : Euc[n + 1]) :
    DirectionalApproxSymmetry C Ω ν H ω ↔
      ∀ p ∈ frontier Ω, ∃ q ∈ frontier Ω,
        ‖reflectHyperplane ω (criticalMovingParam Ω ω) p - q‖ +
          ‖reflectLinear ω (ν p) - ν q‖ ≤ C * oscillationOn H (frontier Ω) := Iff.rfl

/-- Every open Euclidean ball `Metric.ball c r` (`r > 0`) with its outward unit normal and constant
normalized mean curvature `r⁻¹` satisfies `DirectionalApproxSymmetry` in every unit direction `ω`
with exact zero reflection error. -/
theorem directionalApproxSymmetry_ball {n : ℕ} (C : ℝ) (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r)
    {ω : Euc[n + 1]} (hω : ‖ω‖ = 1) :
    DirectionalApproxSymmetry C (ball c r) (fun x ↦ r⁻¹ • (x - c)) (fun _ ↦ r⁻¹) ω := by
  intro p hp
  have hcrit : criticalMovingParam (ball c r) ω = inner ℝ c ω :=
    criticalMovingParam_ball c hr hω
  have hosc : oscillationOn (fun _ ↦ r⁻¹) (frontier (ball c r)) = 0 :=
    oscillationOn_const r⁻¹ (nonempty_frontier_ball_euc c hr)
  have hfix : reflectHyperplane ω (inner ℝ c ω) c = c :=
    (reflectHyperplane_eq_self_iff hω (inner ℝ c ω) c).mpr rfl
  let p' : Euc[n + 1] := reflectHyperplane ω (inner ℝ c ω) p
  have hsub_eq : p' - c = reflectLinear ω (p - c) := by
    calc p' - c = reflectHyperplane ω (inner ℝ c ω) p - reflectHyperplane ω (inner ℝ c ω) c := by
          rw [hfix]
      _ = reflectLinear ω (p - c) := reflectHyperplane_sub_eq_reflectLinear ω (inner ℝ c ω) p c
  have hp'_mem : p' ∈ frontier (ball c r) := by
    rw [frontier_ball c hr.ne', mem_sphere, dist_eq_norm, hsub_eq, norm_reflectLinear hω]
    rwa [frontier_ball c hr.ne', mem_sphere, dist_eq_norm] at hp
  have hν_eq : reflectLinear ω (r⁻¹ • (p - c)) = r⁻¹ • (p' - c) := by
    rw [reflectLinear_smul, hsub_eq]
  refine ⟨p', hp'_mem, ?_⟩
  simp [hcrit, hosc, hν_eq, p']

/-- Whenever `H` has strictly positive oscillation on `frontier Ω` and `C < 0`,
`DirectionalApproxSymmetry C Ω ν H ω` fails for every vector field `ν` and direction `ω`. -/
theorem not_directionalApproxSymmetry_neg_const {n : ℕ} {C : ℝ} {Ω : Set Euc[n + 1]}
    (ν : Euc[n + 1] → Euc[n + 1]) {H : Euc[n + 1] → ℝ} (ω : Euc[n + 1])
    (hosc : 0 < oscillationOn H (frontier Ω)) (hC : C < 0) :
    ¬ DirectionalApproxSymmetry C Ω ν H ω := by
  intro hsym
  have hne : (frontier Ω).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [oscillationOn_def, hemp, Set.image_empty, Real.sSup_empty, Real.sInf_empty,
      sub_self] at hosc
    exact lt_irrefl 0 hosc
  rcases hne with ⟨p, hp⟩
  rcases hsym p hp with ⟨q, -, hle⟩
  have hneg : C * oscillationOn H (frontier Ω) < 0 := mul_neg_of_neg_of_pos hC hosc
  linarith [norm_nonneg (reflectHyperplane ω (criticalMovingParam Ω ω) p - q),
    norm_nonneg (reflectLinear ω (ν p) - ν q)]

/-- Replacing the outward radial normal on `Metric.ball c r` (`r > 0`) by the constant coordinate
vector field `e[0]` violates `DirectionalApproxSymmetry` in direction `e[0]` for every `C : ℝ`. -/
theorem not_directionalApproxSymmetry_const_normal_ball {n : ℕ} (C : ℝ) (c : Euc[n + 1])
    {r : ℝ} (hr : 0 < r) :
    ¬ DirectionalApproxSymmetry C (ball c r) (fun _ ↦ e[(0 : Fin (n + 1))]) (fun _ ↦ r⁻¹)
        e[(0 : Fin (n + 1))] := by
  intro hsym
  set e₀ : Euc[n + 1] := e[(0 : Fin (n + 1))]
  have he₀ : ‖e₀‖ = 1 := norm_single_unit 0
  rcases nonempty_frontier_ball_euc c hr with ⟨p, hp⟩
  rcases hsym p hp with ⟨q, -, hle⟩
  have hosc : oscillationOn (fun _ ↦ r⁻¹) (frontier (ball c r)) = 0 :=
    oscillationOn_const r⁻¹ ⟨p, hp⟩
  have hrefl : reflectLinear e₀ e₀ = -e₀ := by
    rw [reflectLinear_def, real_inner_self_eq_norm_sq, he₀]
    norm_num
    module
  have hnorm_ν : ‖reflectLinear e₀ e₀ - e₀‖ = 2 := by
    rw [hrefl, show -e₀ - e₀ = (-2 : ℝ) • e₀ by module, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos two_pos, he₀, mul_one]
  rw [hosc, mul_zero, hnorm_ν] at hle
  linarith [norm_nonneg (reflectHyperplane e₀ (criticalMovingParam (ball c r) e₀) p - q)]

/-- Standard Lean axioms central inversion synthesis: if `Ω ⊆ ℝ^{n+1}` satisfies
  `DirectionalApproxSymmetry` in
every standard coordinate direction `e[i]`, then composing the `n + 1` coordinate critical
reflections produces approximate central point-inversion symmetry about the coordinate critical
center `c = coordCenter (fun i ↦ criticalMovingParam Ω e[i])` with error factor `n + 1`. -/
theorem central_approx_symmetry_of_directional {n : ℕ} {C : ℝ} {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hdir : ∀ i : Fin (n + 1),
      DirectionalApproxSymmetry C Ω ν H (EuclideanSpace.single i 1)) :
    let c : Euc[n + 1] :=
      coordCenter (fun i : Fin (n + 1) ↦ criticalMovingParam Ω (EuclideanSpace.single i 1))
    ∀ p ∈ frontier Ω, ∃ q ∈ frontier Ω,
      ‖((2 : ℝ) • c - p) - q‖ + ‖(-ν p) - ν q‖ ≤
        (n + 1 : ℝ) * (C * oscillationOn H (frontier Ω)) := by
  intro c p hp
  let l : Fin (n + 1) → ℝ := fun i ↦ criticalMovingParam Ω (EuclideanSpace.single i 1)
  have hdir' : ∀ i : Fin (n + 1), ∀ x ∈ frontier Ω, ∃ y ∈ frontier Ω,
      dist (reflectHyperplane (EuclideanSpace.single i 1) (l i) x) y +
        dist (reflectLinear (EuclideanSpace.single i 1) (ν x)) (ν y) ≤
          C * oscillationOn H (frontier Ω) := by
    intro i x hx
    rcases hdir i x hx with ⟨y, hy, hbd⟩
    exact ⟨y, hy, by simpa only [dist_eq_norm] using hbd⟩
  obtain ⟨q, hq, hbd⟩ := approximate_central_symmetry_of_coord_reflections (frontier Ω) ν l
    (C * oscillationOn H (frontier Ω)) hdir' hp
  refine ⟨q, hq, ?_⟩
  rw [coordReflectionComp_eq_pointReflection, dist_comm (ν q) (-ν p),
    dist_eq_norm, dist_eq_norm] at hbd
  simpa only [c, l, Nat.cast_add, Nat.cast_one] using hbd

end DirectionalSymmetry

/-! ### 3. Concentric-Ball Stability, Midpoint-Sphere Hausdorff Bound, and Sharpness -/

section StabilityAndSharpness

/-- Quantitative Alexandrov stability conclusion (Ciraolo–Vezzoni): `Ω ⊆ ℝ^{n+1}` is trapped
between two concentric open balls `Metric.ball c r ⊆ Ω ⊆ Metric.ball c R` (`0 < r ≤ R`) with
`R - r ≤ C * oscillationOn H (frontier Ω)`, and `frontier Ω` is parametrized over
`Metric.sphere c r` via a `C^1` radial normal-graph diffeomorphism
`x ↦ x + Ψ x • (r⁻¹ • (x - c))` whose height and tangential gradient satisfy
`|Ψ x| + ‖tangentialGrad (fun y ↦ r⁻¹ • (y - c)) Ψ x‖ ≤ C * oscillationOn H (frontier Ω)`. -/
def CiraoloVezzoniStabilityConclusion (n : ℕ) (C : ℝ) (Ω : Set Euc[n + 1])
    (H : Euc[n + 1] → ℝ) : Prop :=
  ∃ (c : Euc[n + 1]) (r R : ℝ),
    0 < r ∧ r ≤ R ∧
      (ball c r ⊆ Ω ∧ Ω ⊆ ball c R) ∧
      R - r ≤ C * oscillationOn H (frontier Ω) ∧
      ∃ (Ψ : Euc[n + 1] → ℝ),
        (∃ W : Set Euc[n + 1], IsOpen W ∧ sphere c r ⊆ W ∧ ContDiffOn ℝ 1 Ψ W) ∧
        IsHypersurfaceDiffeo 1 (sphere c r) (frontier Ω)
          (fun x ↦ x + Ψ x • (r⁻¹ • (x - c))) ∧
        ∀ x ∈ sphere c r,
          |Ψ x| + ‖tangentialGrad (fun y ↦ r⁻¹ • (y - c)) Ψ x‖ ≤
            C * oscillationOn H (frontier Ω)

@[simp, grind =]
theorem ciraoloVezzoniStabilityConclusion_iff (n : ℕ) (C : ℝ) (Ω : Set Euc[n + 1])
    (H : Euc[n + 1] → ℝ) :
    CiraoloVezzoniStabilityConclusion n C Ω H ↔
      ∃ (c : Euc[n + 1]) (r R : ℝ),
        0 < r ∧ r ≤ R ∧
          (ball c r ⊆ Ω ∧ Ω ⊆ ball c R) ∧
          R - r ≤ C * oscillationOn H (frontier Ω) ∧
          ∃ (Ψ : Euc[n + 1] → ℝ),
            (∃ W : Set Euc[n + 1], IsOpen W ∧ sphere c r ⊆ W ∧ ContDiffOn ℝ 1 Ψ W) ∧
            IsHypersurfaceDiffeo 1 (sphere c r) (frontier Ω)
              (fun x ↦ x + Ψ x • (r⁻¹ • (x - c))) ∧
            ∀ x ∈ sphere c r,
              |Ψ x| + ‖tangentialGrad (fun y ↦ r⁻¹ • (y - c)) Ψ x‖ ≤
                C * oscillationOn H (frontier Ω) := Iff.rfl

/-- Every open Euclidean ball `Metric.ball c r` (`r > 0`) with constant normalized mean curvature
`r⁻¹` satisfies `CiraoloVezzoniStabilityConclusion` with `R = r` and `Ψ = 0`. -/
theorem ciraoloVezzoniStabilityConclusion_ball (n : ℕ) (C : ℝ) (c : Euc[n + 1]) {r : ℝ}
    (hr : 0 < r) :
    CiraoloVezzoniStabilityConclusion n C (ball c r) (fun _ ↦ r⁻¹) := by
  have hosc : oscillationOn (fun _ ↦ r⁻¹) (frontier (ball c r)) = 0 :=
    oscillationOn_const r⁻¹ (nonempty_frontier_ball_euc c hr)
  refine ⟨c, r, r, hr, le_rfl, ⟨Subset.rfl, Subset.rfl⟩, by simp [hosc], 0,
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩, ?_, fun _ _ ↦ by simp [hosc]⟩
  rw [frontier_ball c hr.ne']
  convert isHypersurfaceDiffeo_id 1 (sphere c r) using 1
  ext x
  simp

/-- The empty set does not satisfy `CiraoloVezzoniStabilityConclusion` for any `C` and `H`. -/
theorem not_ciraoloVezzoniStabilityConclusion_empty (n : ℕ) (C : ℝ) (H : Euc[n + 1] → ℝ) :
    ¬ CiraoloVezzoniStabilityConclusion n C ∅ H := by
  rintro ⟨c, r, -, hr, -, ⟨hsub, -⟩, -⟩
  exact hsub (mem_ball_self hr)

/-- Every set satisfying `CiraoloVezzoniStabilityConclusion` has boundary homeomorphic to a
Euclidean sphere of positive radius. -/
theorem exists_sphere_nonempty_homeomorph_of_ciraoloVezzoniStabilityConclusion
    {n : ℕ} {C : ℝ} {Ω : Set Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (h : CiraoloVezzoniStabilityConclusion n C Ω H) :
    ∃ (c : Euc[n + 1]) (r : ℝ), 0 < r ∧ Nonempty (sphere c r ≃ₜ frontier Ω) := by
  rcases h with ⟨c, r, _, hr, -, -, -, _, _, hdiffeo, -⟩
  exact ⟨c, r, hr, hdiffeo.nonempty_homeomorph⟩

/-- Any subset `Ω ⊆ ℝ^{n+1}` trapped between concentric open balls `Metric.ball c r ⊆ Ω` and
`Ω ⊆ Metric.ball c R` has frontier contained in the closed annulus
`Metric.closedBall c R \ Metric.ball c r`. -/
theorem frontier_subset_annulus_of_concentric_balls {n : ℕ} {c : Euc[n + 1]} {r R : ℝ}
    {Ω : Set Euc[n + 1]} (hsub : ball c r ⊆ Ω) (hsup : Ω ⊆ ball c R) :
    frontier Ω ⊆ closedBall c R \ ball c r := by
  intro x hx
  refine ⟨closure_ball_subset_closedBall (closure_mono hsup hx.1), fun hxr ↦ hx.2 ?_⟩
  have hint : interior (ball c r) = ball c r := isOpen_ball.interior_eq
  exact interior_mono hsub (hint.symm ▸ hxr)

private theorem exists_ray_mem_frontier_of_concentric_balls {n : ℕ}
    {c u : Euc[n + 1]} {r R : ℝ} {Ω : Set Euc[n + 1]}
    (hr : 0 < r) (hrR : r ≤ R) (hsub : ball c r ⊆ Ω) (hsup : Ω ⊆ ball c R)
    (hu : ‖u‖ = 1) : ∃ t ∈ Icc r R, c + t • u ∈ frontier Ω := by
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) R | c + t • u ∈ Ω}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hr.le.trans hrR⟩, hsub (by simpa [mem_ball] using hr)⟩
  have hba : BddAbove S := ⟨R, fun _ ht ↦ ht.1.2⟩
  set t₀ : ℝ := sSup S
  have ht₀_le : t₀ ≤ R := csSup_le ⟨0, h0S⟩ fun _ ht ↦ ht.1.2
  have hr_le : r ≤ t₀ := by
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    set t : ℝ := max 0 a
    have ht_nonneg : 0 ≤ t := le_max_left 0 a
    have ht_lt : t < r := max_lt hr ha
    have htS : t ∈ S := by
      refine ⟨⟨ht_nonneg, ht_lt.le.trans hrR⟩, hsub ?_⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht_nonneg, hu, mul_one]
      exact ht_lt
    exact (le_max_right 0 a).trans (le_csSup hba htS)
  refine ⟨t₀, ⟨hr_le, ht₀_le⟩, ?_, ?_⟩
  · refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨t, htS, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (sub_lt_self t₀ hε)
    have htle : t ≤ t₀ := le_csSup hba htS
    refine ⟨c + t • u, htS.2, ?_⟩
    rw [dist_eq_norm, show c + t₀ • u - (c + t • u) = (t₀ - t) • u by module, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htle), hu, mul_one]
    linarith
  · intro hint
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (c + t₀ • u) hint
    rcases eq_or_lt_of_le ht₀_le with hEq | hLt
    · have hmem : c + R • u ∈ ball c R := hsup (interior_subset (hEq ▸ hint))
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hr.trans_le hrR), hu, mul_one] at hmem
      exact lt_irrefl R hmem
    · set δ : ℝ := min (ε / 2) ((R - t₀) / 2)
      have hδpos : 0 < δ := lt_min (half_pos hεpos) (half_pos (sub_pos.mpr hLt))
      have htS : t₀ + δ ∈ S := by
        refine ⟨⟨by linarith, by linarith [min_le_right (ε / 2) ((R - t₀) / 2)]⟩,
          interior_subset (hball ?_)⟩
        rw [mem_ball, dist_eq_norm, show c + (t₀ + δ) • u - (c + t₀ • u) = δ • u by module,
          norm_smul, Real.norm_eq_abs, abs_of_pos hδpos, hu, mul_one]
        linarith [min_le_left (ε / 2) ((R - t₀) / 2)]
      linarith [le_csSup hba htS]

/-- If `Metric.ball c r ⊆ Ω ⊆ Metric.ball c R` in `ℝ^{n+1}` with `0 < r ≤ ρ ≤ R`, then the
Hausdorff distance between `frontier Ω` and the concentric sphere `Metric.sphere c ρ` is at most
`max (ρ - r) (R - ρ)`. -/
theorem hausdorffDist_frontier_sphere_le_of_concentric_balls {n : ℕ}
    {c : Euc[n + 1]} {r ρ R : ℝ} {Ω : Set Euc[n + 1]}
    (hr : 0 < r) (hrρ : r ≤ ρ) (hρR : ρ ≤ R)
    (hsub : ball c r ⊆ Ω) (hsup : Ω ⊆ ball c R) :
    hausdorffDist (frontier Ω) (sphere c ρ) ≤ max (ρ - r) (R - ρ) := by
  have hρpos : 0 < ρ := hr.trans_le hrρ
  have hhr : r ≤ R := hrρ.trans hρR
  refine hausdorffDist_le_of_mem_dist (le_trans (sub_nonneg.mpr hrρ) (le_max_left _ _))
    (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · have hann := frontier_subset_annulus_of_concentric_balls hsub hsup hx
    have hleR : ‖x - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hann.1
    have hger : r ≤ ‖x - c‖ := le_of_not_gt (by simpa [mem_ball, dist_eq_norm] using hann.2)
    have hnpos : 0 < ‖x - c‖ := hr.trans_le hger
    let y : Euc[n + 1] := c + (ρ / ‖x - c‖) • (x - c)
    refine ⟨y, ?_, ?_⟩
    · rw [mem_sphere, dist_eq_norm, show y - c = (ρ / ‖x - c‖) • (x - c) by dsimp [y]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρpos hnpos),
        div_mul_cancel₀ ρ hnpos.ne']
    · have hdiff : x - y = (1 - ρ / ‖x - c‖) • (x - c) := by dsimp [y]; module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        show (1 - ρ / ‖x - c‖) = (‖x - c‖ - ρ) / ‖x - c‖ by field_simp [hnpos.ne'], abs_div,
        abs_of_pos hnpos, div_mul_cancel₀ _ hnpos.ne']
      exact abs_le.mpr ⟨by linarith [le_max_left (ρ - r) (R - ρ)],
        by linarith [le_max_right (ρ - r) (R - ρ)]⟩
  · have hynorm : ‖y - c‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hy
    let u : Euc[n + 1] := ρ⁻¹ • (y - c)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρpos), hynorm,
        inv_mul_cancel₀ hρpos.ne']
    obtain ⟨t, ⟨htr, htR⟩, htfr⟩ :=
      exists_ray_mem_frontier_of_concentric_balls hr hhr hsub hsup hu
    refine ⟨c + t • u, htfr, ?_⟩
    have hy_eq : y = c + ρ • u := by
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hρpos.ne', one_smul, add_sub_cancel]
    rw [dist_eq_norm, hy_eq, show c + ρ • u - (c + t • u) = (ρ - t) • u by module, norm_smul,
      Real.norm_eq_abs, hu, mul_one]
    exact abs_le.mpr ⟨by linarith [le_max_right (ρ - r) (R - ρ)],
      by linarith [le_max_left (ρ - r) (R - ρ)]⟩

/-- Concentric-ball Hausdorff distance bound against the inner sphere `Metric.sphere c r`. -/
theorem hausdorffDist_frontier_innerSphere_le_of_concentric_balls {n : ℕ}
    {c : Euc[n + 1]} {r R : ℝ} {Ω : Set Euc[n + 1]}
    (hr : 0 < r) (hrR : r ≤ R) (hsub : ball c r ⊆ Ω) (hsup : Ω ⊆ ball c R) :
    hausdorffDist (frontier Ω) (sphere c r) ≤ R - r := by
  have h := hausdorffDist_frontier_sphere_le_of_concentric_balls hr le_rfl hrR hsub hsup
  simpa [sub_self, max_eq_right (sub_nonneg.mpr hrR)] using h

/-- Concentric-annulus Hausdorff proximity to the midpoint sphere: for `0 < r ≤ R` and any
`Ω ⊆ ℝ^{n+1}` satisfying `Metric.ball c r ⊆ Ω ⊆ Metric.ball c R`, the Hausdorff distance between
`frontier Ω` and `Metric.sphere c ((r + R) / 2)` is at most `(R - r) / 2`. -/
theorem hausdorffDist_frontier_midSphere_le_of_concentric_balls {n : ℕ}
    {c : Euc[n + 1]} {r R : ℝ} {Ω : Set Euc[n + 1]}
    (hr : 0 < r) (hrR : r ≤ R) (hsub : ball c r ⊆ Ω) (hsup : Ω ⊆ ball c R) :
    hausdorffDist (frontier Ω) (sphere c ((r + R) / 2)) ≤ (R - r) / 2 := by
  have h := hausdorffDist_frontier_sphere_le_of_concentric_balls (ρ := (r + R) / 2) hr
    (by linarith) (by linarith) hsub hsup
  have h1 : (r + R) / 2 - r = (R - r) / 2 := by ring
  have h2 : R - (r + R) / 2 = (R - r) / 2 := by ring
  rw [h1, h2, max_self] at h
  exact h

/-- Any set satisfying `CiraoloVezzoniStabilityConclusion n C Ω H` has boundary within Hausdorff
distance `(C / 2) * oscillationOn H (frontier Ω)` of the concentric midpoint sphere. -/
theorem exists_sphere_hausdorffDist_le_of_ciraoloVezzoniStabilityConclusion
    {n : ℕ} {C : ℝ} {Ω : Set Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (h : CiraoloVezzoniStabilityConclusion n C Ω H) :
    ∃ (c : Euc[n + 1]) (r R : ℝ),
      0 < r ∧ r ≤ R ∧
        (ball c r ⊆ Ω ∧ Ω ⊆ ball c R) ∧
        hausdorffDist (frontier Ω) (sphere c ((r + R) / 2)) ≤
          (C / 2) * oscillationOn H (frontier Ω) := by
  rcases h with ⟨c, r, R, hr, hrR, hballs, hosc, -⟩
  exact ⟨c, r, R, hr, hrR, hballs,
    (hausdorffDist_frontier_midSphere_le_of_concentric_balls hr hrR hballs.1 hballs.2).trans
      (by linarith)⟩

/-- Two strictly separated open balls `Metric.ball c₁ r ∪ Metric.ball c₂ r` (`r > 0`,
`2 * r < dist c₁ c₂`) cannot satisfy `CiraoloVezzoniStabilityConclusion` for constant curvature
`r⁻¹` and any constant `C : ℝ`. -/
theorem not_ciraoloVezzoniStabilityConclusion_of_disjoint_balls (n : ℕ) (C : ℝ)
    {c₁ c₂ : Euc[n + 1]} {r : ℝ} (hr : 0 < r) (hdist : 2 * r < dist c₁ c₂) :
    ¬ CiraoloVezzoniStabilityConclusion n C (ball c₁ r ∪ ball c₂ r) (fun _ ↦ r⁻¹) := by
  rintro ⟨c, r₀, R₀, hr₀, hr₀R₀, ⟨hsub, hsup⟩, hosc, -⟩
  obtain ⟨t, -, ht⟩ := exists_ray_mem_frontier_of_concentric_balls hr₀ hr₀R₀ hsub hsup
    (norm_single_unit (0 : Fin (n + 1)))
  have hzero : oscillationOn (fun _ ↦ r⁻¹) (frontier (ball c₁ r ∪ ball c₂ r)) = 0 :=
    oscillationOn_const r⁻¹ ⟨c + t • e[(0 : Fin (n + 1))], ht⟩
  rw [hzero, mul_zero] at hosc
  have hEq : R₀ = r₀ := le_antisymm (by linarith) hr₀R₀
  have hΩ : ball c₁ r ∪ ball c₂ r = ball c r₀ := Subset.antisymm (hEq ▸ hsup) hsub
  exact not_isC2BoundedDomain_two_disjoint_balls n hr hdist (hΩ ▸ isC2BoundedDomain_ball n c hr₀)

private lemma hasTouchingBallCondition_union_unitBalls {n : ℕ} {c₁ c₂ : Euc[n + 1]}
    (hdist : 4 ≤ dist c₁ c₂) :
    HasTouchingBallCondition (ball c₁ 1 ∪ ball c₂ 1) 1 := by
  have hdisj_cl : Disjoint (closure (ball c₁ 1)) (closure (ball c₂ 1)) := by
    rw [closure_ball _ one_ne_zero, closure_ball _ one_ne_zero, Set.disjoint_left]
    intro y hy₁ hy₂; rw [mem_closedBall] at hy₁ hy₂
    linarith [dist_comm c₁ y ▸ dist_triangle c₁ y c₂]
  have hfr : frontier (ball c₁ 1 ∪ ball c₂ 1) = sphere c₁ 1 ∪ sphere c₂ 1 := by
    rw [frontier_union_of_disjoint_closure isOpen_ball isOpen_ball hdisj_cl,
      frontier_ball _ one_ne_zero, frontier_ball _ one_ne_zero]
  have hside : ∀ {a b x : Euc[n + 1]}, 4 ≤ dist a b → x ∈ sphere a 1 →
      (∃ c_in, ball c_in 1 ⊆ ball a 1 ∪ ball b 1 ∧ x ∈ sphere c_in 1) ∧
      (∃ c_out, Disjoint (ball c_out 1) (ball a 1 ∪ ball b 1) ∧ x ∈ sphere c_out 1) := by
    intro a b x hab hx
    have hxa : ‖x - a‖ = 1 := mem_sphere_iff_norm.mp hx
    let c_out : Euc[n + 1] := (2 : ℝ) • x - a
    have hca : dist c_out a = 2 := by
      rw [dist_eq_norm, show c_out - a = (2 : ℝ) • (x - a) by dsimp [c_out]; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, hxa, mul_one]
    have hcb : 2 ≤ dist c_out b := by linarith [dist_comm a c_out ▸ dist_triangle a c_out b]
    have hdisj_a : Disjoint (ball c_out 1) (ball a 1) :=
      Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
        rw [mem_ball] at hy₁ hy₂
        linarith [dist_comm y c_out ▸ dist_triangle c_out y a]
    have hdisj_b : Disjoint (ball c_out 1) (ball b 1) :=
      Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
        rw [mem_ball] at hy₁ hy₂
        linarith [dist_comm y c_out ▸ dist_triangle c_out y b]
    refine ⟨⟨a, subset_union_left, hx⟩, ⟨c_out, hdisj_a.union_right hdisj_b, ?_⟩⟩
    rw [mem_sphere, dist_eq_norm, show x - c_out = -(x - a) by dsimp [c_out]; module,
      norm_neg, hxa]
  refine (hasTouchingBallCondition_iff).mpr ⟨one_pos, fun x hx ↦ ?_⟩
  rcases hfr ▸ hx with hx₁ | hx₂
  · exact hside hdist hx₁
  · obtain ⟨⟨c_in, hin, hxin⟩, ⟨c_out, hout, hxout⟩⟩ := hside (dist_comm c₁ c₂ ▸ hdist) hx₂
    exact ⟨⟨c_in, hin.trans (union_comm _ _).subset, hxin⟩,
      ⟨c_out, hout.mono_right (union_comm _ _).subset, hxout⟩⟩

/-- Connectedness sharpness counterexample for Ciraolo–Vezzoni stability: for `R > 2`, the union
`Ω = B_1(-R e_0) ∪ B_1(R e_0) ⊆ ℝ^{n+1}` of two strictly separated unit balls is a `C^2` bounded
open set satisfying the uniform touching-ball condition of radius `1` and constant normalized mean
curvature `1` (`oscillationOn (fun _ ↦ 1) (frontier Ω) = 0`), while both `Ω` and `frontier Ω` are
disconnected and `CiraoloVezzoniStabilityConclusion n C Ω (fun _ ↦ 1)` fails for every `C : ℝ`. -/
theorem not_ciraoloVezzoniStabilityConclusion_two_disjoint_balls (n : ℕ) {R : ℝ} (hR : 2 < R) :
    let e₀ : Euc[n + 1] := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
    let Ω : Set Euc[n + 1] := ball (-R • e₀) 1 ∪ ball (R • e₀) 1
    IsC2BoundedOpen n Ω ∧
      HasTouchingBallCondition Ω 1 ∧
      (∃ ν, HasNormalizedMeanCurvature n Ω ν (fun _ ↦ (1 : ℝ))) ∧
      oscillationOn (fun _ ↦ (1 : ℝ)) (frontier Ω) = 0 ∧
      ¬ IsPreconnected Ω ∧
      ¬ IsPreconnected (frontier Ω) ∧
      ∀ C : ℝ, ¬ CiraoloVezzoniStabilityConclusion n C Ω (fun _ ↦ (1 : ℝ)) := by
  intro e₀ Ω
  let c₁ : Euc[n + 1] := -R • e₀
  let c₂ : Euc[n + 1] := R • e₀
  have he₀ : ‖e₀‖ = 1 := norm_single_unit 0
  have hRpos : 0 < R := two_pos.trans hR
  have hc_dist : dist c₁ c₂ = 2 * R := by
    rw [dist_eq_norm, show c₁ - c₂ = (-(2 * R)) • e₀ by dsimp [c₁, c₂]; module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), he₀, mul_one]
  have hdist4 : 4 < dist c₁ c₂ := by linarith
  have hdisj_cl : Disjoint (closure (ball c₁ 1)) (closure (ball c₂ 1)) := by
    rw [closure_ball _ one_ne_zero, closure_ball _ one_ne_zero, Set.disjoint_left]
    intro y hy₁ hy₂; rw [mem_closedBall] at hy₁ hy₂
    linarith [dist_comm c₁ y ▸ dist_triangle c₁ y c₂]
  have hc2 : IsC2BoundedOpen n Ω := isC2BoundedOpen_union_of_disjoint_closure
    (isC2BoundedOpen_ball n c₁ one_pos) (isC2BoundedOpen_ball n c₂ one_pos) hdisj_cl
  have htouch : HasTouchingBallCondition Ω 1 :=
    hasTouchingBallCondition_union_unitBalls hdist4.le
  have hmc : ∃ ν, HasNormalizedMeanCurvature n Ω ν (fun _ ↦ (1 : ℝ)) := by
    obtain ⟨ν, hν⟩ := hasMeanCurvature_union_of_disjoint_closure isOpen_ball isOpen_ball hdisj_cl
      ((hasNormalizedMeanCurvature_iff n (ball c₁ 1) _ _).mp
        (hasNormalizedMeanCurvature_unitBall n c₁))
      ((hasNormalizedMeanCurvature_iff n (ball c₂ 1) _ _).mp
        (hasNormalizedMeanCurvature_unitBall n c₂))
    exact ⟨ν, (hasNormalizedMeanCurvature_iff n Ω ν _).mpr hν⟩
  have hosc : oscillationOn (fun _ ↦ (1 : ℝ)) (frontier Ω) = 0 :=
    oscillationOn_const 1 hc2.frontier_nonempty
  have hnot_conn_Ω : ¬ IsPreconnected Ω := fun hconn ↦ by
    rcases hconn (ball c₁ 1) (ball c₂ 1) isOpen_ball isOpen_ball Subset.rfl
      ⟨c₁, Or.inl (mem_ball_self one_pos), mem_ball_self one_pos⟩
      ⟨c₂, Or.inr (mem_ball_self one_pos), mem_ball_self one_pos⟩ with ⟨y, -, hy₁, hy₂⟩
    exact Set.disjoint_left.mp hdisj_cl (subset_closure hy₁) (subset_closure hy₂)
  have hnot_conn_fr : ¬ IsPreconnected (frontier Ω) := fun hconn ↦ by
    have hfr : frontier Ω = sphere c₁ 1 ∪ sphere c₂ 1 := by
      dsimp [Ω]
      rw [frontier_union_of_disjoint_closure isOpen_ball isOpen_ball hdisj_cl,
        frontier_ball _ one_ne_zero, frontier_ball _ one_ne_zero]
    have hsub : frontier Ω ⊆ ball c₁ 2 ∪ ball c₂ 2 := by
      rw [hfr]
      exact union_subset_union (sphere_subset_ball one_lt_two) (sphere_subset_ball one_lt_two)
    have hp₁ : c₁ + e₀ ∈ frontier Ω ∩ ball c₁ 2 := by
      have hs : c₁ + e₀ ∈ sphere c₁ 1 := by
        rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, he₀]
      exact ⟨hfr ▸ Or.inl hs, sphere_subset_ball one_lt_two hs⟩
    have hp₂ : c₂ + e₀ ∈ frontier Ω ∩ ball c₂ 2 := by
      have hs : c₂ + e₀ ∈ sphere c₂ 1 := by
        rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, he₀]
      exact ⟨hfr ▸ Or.inr hs, sphere_subset_ball one_lt_two hs⟩
    rcases hconn (ball c₁ 2) (ball c₂ 2) isOpen_ball isOpen_ball hsub
      ⟨c₁ + e₀, hp₁⟩ ⟨c₂ + e₀, hp₂⟩ with ⟨y, -, hy₁, hy₂⟩
    rw [mem_ball] at hy₁ hy₂
    linarith [dist_comm c₁ y ▸ dist_triangle c₁ y c₂]
  refine ⟨hc2, htouch, hmc, hosc, hnot_conn_Ω, hnot_conn_fr, fun C ↦ ?_⟩
  simpa only [Ω, c₁, c₂, inv_one] using
    not_ciraoloVezzoniStabilityConclusion_of_disjoint_balls n C one_pos
      (by linarith : 2 * 1 < dist c₁ c₂)

/-- Joint intended-domain non-vacuity witness: for every `n ≥ 1`, center `c ∈ ℝ^{n+1}`, radius
`r > 0`, and threshold `ε ≥ 0`, the Euclidean ball `Metric.ball c r` simultaneously satisfies all
domain, boundary-connectedness, curvature, touching-ball, perimeter, and oscillation hypotheses of
Ciraolo–Vezzoni quantitative moving-plane stability. -/
theorem ciraolo_vezzoni_joint_hypotheses_ball {n : ℕ} (hn : 1 ≤ n) (c : Euc[n + 1])
    {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) :
    0 < r⁻¹ ∧
      0 < euclideanPerimeter n (ball c r) ∧
      IsC2BoundedDomain n (ball c r) ∧
      IsPreconnected (frontier (ball c r)) ∧
      HasNormalizedMeanCurvature n (ball c r) (fun x ↦ r⁻¹ • (x - c)) (fun _ ↦ r⁻¹) ∧
      HasTouchingBallCondition (ball c r) r ∧
      oscillationOn (fun _ ↦ r⁻¹) (frontier (ball c r)) ≤ ε ∧
      ∃ ω : Euc[n + 1], ‖ω‖ = 1 := by
  have hrank : 1 < Module.rank ℝ Euc[n + 1] := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.succ_lt_succ hn
  refine ⟨inv_pos.mpr hr, euclideanPerimeter_ball_pos n c hr, isC2BoundedDomain_ball n c hr, ?_,
    hasNormalizedMeanCurvature_ball n c hr, hasTouchingBallCondition_ball c hr le_rfl, ?_,
    e[(0 : Fin (n + 1))], norm_single_unit 0⟩
  · rw [frontier_ball c hr.ne']
    exact isPreconnected_sphere hrank c r
  · rw [oscillationOn_const r⁻¹ (nonempty_frontier_ball_euc c hr)]
    exact hε

end StabilityAndSharpness

/-! ### 4. Canonical Ciraolo–Vezzoni Megatheorems and Corollaries -/

section Megatheorems

/-- **Ciraolo–Vezzoni Quantitative Directional Reflection Symmetry**
(Ciraolo–Vezzoni 2018, *J. Eur. Math. Soc.* 20, 261–299): for `n ≥ 1` and positive bounds
`M_invρ, M_area > 0`, there exist `ε, C > 0` depending only on `n`, `M_invρ`, and `M_area` such
that every `C^2` bounded domain `Ω ⊆ ℝ^{n+1}` with connected boundary `frontier Ω`, normalized
mean curvature `H`, uniform touching-ball radius `ρ` satisfying `ρ⁻¹ ≤ M_invρ`,
`euclideanPerimeter n Ω ≤ M_area`, and `oscillationOn H (frontier Ω) ≤ ε` satisfies
`DirectionalApproxSymmetry C Ω ν H ω` in every unit direction `ω`. Derived under standard Lean
axioms from `ciraolo_roncoroni_vezzoni_spaceForm_linear`. -/
@[megatheorem_corollary]
theorem ciraolo_vezzoni_directional {n : ℕ} (hn : 1 ≤ n)
    {M_invρ M_area : ℝ} (hM1 : 0 < M_invρ) (hM2 : 0 < M_area) :
    ∃ ε > 0, ∃ C > 0,
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
        (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
        (H : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (ρ : ℝ),
        IsC2BoundedDomain n Ω →
        IsPreconnected (frontier Ω) →
        HasNormalizedMeanCurvature n Ω ν H →
        HasTouchingBallCondition Ω ρ →
        ρ⁻¹ ≤ M_invρ →
        euclideanPerimeter n Ω ≤ M_area →
        oscillationOn H (frontier Ω) ≤ ε →
        ∀ ω : EuclideanSpace ℝ (Fin (n + 1)), ‖ω‖ = 1 →
          DirectionalApproxSymmetry C Ω ν H ω := by
  obtain ⟨ε₁, hε₁, C₁, hC₁, hlin⟩ :=
    PaperLib.HypersurfaceRigidity.ciraolo_roncoroni_vezzoni_spaceForm_linear .euclidean
      (n := n + 1) (by omega) hM1 hM2
      (isAdmissibleCurvatureFun_normalizedMeanCurvatureFun hn)
  obtain ⟨ε, hε, hε_le, C, hC, hbridge⟩ :=
    PaperLib.HypersurfaceRigidity.exists_directionalApproxSymmetry_of_spaceFormLinear
      (M_area := M_area) hn hM1 hε₁ hC₁
  refine ⟨ε, hε, C, hC, fun Ω ν H ρ hΩ hconn hH hρ hinv hP hosc ω hω ↦ ?_⟩
  obtain ⟨κ, hκ, hκH⟩ :=
    PaperLib.HypersurfaceRigidity.exists_hasSpaceFormPrincipalCurvatures_euclidean hn hΩ hconn hH
  have hosc_eq :
      oscillationOn (fun p : SpaceForm .euclidean (n + 1) ↦
          normalizedMeanCurvatureFun ((n + 1) - 1) (κ p)) (frontier Ω) =
        oscillationOn H (frontier Ω) := by
    change sSup ((fun p : Euc[n + 1] ↦ normalizedMeanCurvatureFun n (κ p)) '' frontier Ω) -
        sInf ((fun p : Euc[n + 1] ↦ normalizedMeanCurvatureFun n (κ p)) '' frontier Ω) =
      sSup (H '' frontier Ω) - sInf (H '' frontier Ω)
    rw [Set.image_congr hκH]
  have hA : spaceFormHypersurfaceArea .euclidean (n + 1) (frontier Ω) ≤ M_area := by
    have h1 : spaceFormHypersurfaceArea .euclidean (n + 1) (frontier Ω) =
        euclideanPerimeter n Ω :=
      (spaceFormHypersurfaceArea_euclidean (n := n + 1) (frontier Ω)).trans
        (euclideanPerimeter_def n Ω).symm
    exact h1.trans_le hP
  have hf_adm := isAdmissibleCurvatureFun_normalizedMeanCurvatureFun (m := (n + 1) - 1) hn
  have hΓ : IsAdmissibleCurvatureTypeI ((n + 1) - 1)
      (normalizedMeanCurvatureFun ((n + 1) - 1)) ∨
      ∀ p ∈ frontier Ω,
        κ p ∈ gardingPositiveComponent ((n + 1) - 1)
          (normalizedMeanCurvatureFun ((n + 1) - 1)) :=
    Or.inl (isAdmissibleCurvatureTypeI_iff.mpr ⟨hn, rfl⟩)
  have hlinΩ : PaperLib.HypersurfaceRigidity.SpaceFormLinearStabilityConclusion .euclidean (n + 1)
      C₁ Ω (oscillationOn H (frontier Ω)) :=
    hosc_eq ▸ hlin Ω ν κ ρ hκ hΓ
      (hasSpaceFormTouchingBallCondition_euclidean_iff.mpr hρ)
      hinv hA (hκ.bddAbove_image_frontier hf_adm hΓ) (hκ.bddBelow_image_frontier hf_adm hΓ)
      (hosc_eq ▸ hosc.trans hε_le)
  exact (directionalApproxSymmetry_iff C Ω ν H ω).mpr
    (hbridge Ω ν H ρ hΩ hH hρ hinv hP
      (hH.oscillationOn_frontier_nonneg hn (isC2BoundedOpen_of_isC2BoundedDomain hΩ))
      hosc hlinΩ ω hω)

/-- **Ciraolo–Vezzoni Sharp Euclidean Quantitative Alexandrov Stability**
(Ciraolo–Vezzoni 2018, *J. Eur. Math. Soc.* 20, 261–299): for `n ≥ 1` and positive bounds
`M_invρ, M_area > 0`, there exist `ε, C > 0` depending only on `n`, `M_invρ`, and `M_area` such
that every `C^2` bounded domain `Ω ⊆ ℝ^{n+1}` with connected boundary `frontier Ω`, normalized
mean curvature `H`, uniform touching-ball radius `ρ` satisfying `ρ⁻¹ ≤ M_invρ`,
`euclideanPerimeter n Ω ≤ M_area`, and `oscillationOn H (frontier Ω) ≤ ε` satisfies the concentric
ball and linear `C^1` radial-graph stability conclusion `CiraoloVezzoniStabilityConclusion n C Ω H`,
derived under standard Lean axioms from `ciraolo_vezzoni_directional`. -/
@[megatheorem_corollary]
theorem ciraolo_vezzoni_euclidean {n : ℕ} (hn : 1 ≤ n)
    {M_invρ M_area : ℝ} (hM1 : 0 < M_invρ) (hM2 : 0 < M_area) :
    ∃ ε > 0, ∃ C > 0,
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
        (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
        (H : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (ρ : ℝ),
        IsC2BoundedDomain n Ω →
        IsPreconnected (frontier Ω) →
        HasNormalizedMeanCurvature n Ω ν H →
        HasTouchingBallCondition Ω ρ →
        ρ⁻¹ ≤ M_invρ →
        euclideanPerimeter n Ω ≤ M_area →
        oscillationOn H (frontier Ω) ≤ ε →
        CiraoloVezzoniStabilityConclusion n C Ω H := by
  obtain ⟨ε₁, hε₁, C₁, hC₁, hdir⟩ := ciraolo_vezzoni_directional hn hM1 hM2
  obtain ⟨ε, hε, hε_le, C, hC, hsyn⟩ :=
    exists_concentric_radial_graph_of_directional_symmetry hn hM1 hM2 hε₁ hC₁
  refine ⟨ε, hε, C, hC, fun Ω ν H ρ hΩ hconn hH hρ hinv hP hosc ↦ ?_⟩
  rw [ciraoloVezzoniStabilityConclusion_iff]
  exact hsyn Ω ν H ρ hΩ hconn hH.isOutwardUnitNormal
    (hH.oscillationOn_frontier_nonneg hn (isC2BoundedOpen_of_isC2BoundedDomain hΩ))
    hρ hinv hP hosc fun ω hω p hp ↦
      (directionalApproxSymmetry_iff C₁ Ω ν H ω).mp
        (hdir Ω ν H ρ hΩ hconn hH hρ hinv hP (hosc.trans hε_le) ω hω) p hp

/-- Quantitative approximate central point-inversion symmetry about the coordinate critical center
`coordCenter (fun i ↦ criticalMovingParam Ω (EuclideanSpace.single i 1))`, derived from
`ciraolo_vezzoni_directional` and standard Lean axioms `central_approx_symmetry_of_directional`. -/
@[megatheorem_corollary]
theorem ciraolo_vezzoni_central_symmetry {n : ℕ} (hn : 1 ≤ n)
    {M_invρ M_area : ℝ} (hM1 : 0 < M_invρ) (hM2 : 0 < M_area) :
    ∃ ε > 0, ∃ C > 0,
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
        (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
        (H : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (ρ : ℝ),
        IsC2BoundedDomain n Ω →
        IsPreconnected (frontier Ω) →
        HasNormalizedMeanCurvature n Ω ν H →
        HasTouchingBallCondition Ω ρ →
        ρ⁻¹ ≤ M_invρ →
        euclideanPerimeter n Ω ≤ M_area →
        oscillationOn H (frontier Ω) ≤ ε →
        let c := coordCenter
          (fun i : Fin (n + 1) ↦ criticalMovingParam Ω (EuclideanSpace.single i 1))
        ∀ p ∈ frontier Ω, ∃ q ∈ frontier Ω,
          ‖((2 : ℝ) • c - p) - q‖ + ‖(-ν p) - ν q‖ ≤
            (n + 1 : ℝ) * (C * oscillationOn H (frontier Ω)) := by
  obtain ⟨ε, hε, C, hC, hdir⟩ := ciraolo_vezzoni_directional hn hM1 hM2
  refine ⟨ε, hε, C, hC, fun Ω ν H ρ hΩ hconn hH hρ hinv hP hosc ↦ ?_⟩
  exact central_approx_symmetry_of_directional fun i ↦
    hdir Ω ν H ρ hΩ hconn hH hρ hinv hP hosc (EuclideanSpace.single i 1) (norm_single_unit i)

/-- Concentric midpoint-sphere Hausdorff stability bound
`Metric.hausdorffDist (frontier Ω) (Metric.sphere c ((r + R) / 2)) ≤`
`(C / 2) * oscillationOn H (frontier Ω)`, derived from `ciraolo_vezzoni_euclidean` and standard Lean
axioms
`hausdorffDist_frontier_midSphere_le_of_concentric_balls`. -/
@[megatheorem_corollary]
theorem ciraolo_vezzoni_hausdorff_midSphere {n : ℕ} (hn : 1 ≤ n)
    {M_invρ M_area : ℝ} (hM1 : 0 < M_invρ) (hM2 : 0 < M_area) :
    ∃ ε > 0, ∃ C > 0,
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
        (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
        (H : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (ρ : ℝ),
        IsC2BoundedDomain n Ω →
        IsPreconnected (frontier Ω) →
        HasNormalizedMeanCurvature n Ω ν H →
        HasTouchingBallCondition Ω ρ →
        ρ⁻¹ ≤ M_invρ →
        euclideanPerimeter n Ω ≤ M_area →
        oscillationOn H (frontier Ω) ≤ ε →
        ∃ (c : EuclideanSpace ℝ (Fin (n + 1))) (r R : ℝ),
          0 < r ∧ r ≤ R ∧
            (ball c r ⊆ Ω ∧ Ω ⊆ ball c R) ∧
            R - r ≤ C * oscillationOn H (frontier Ω) ∧
            hausdorffDist (frontier Ω) (sphere c ((r + R) / 2)) ≤
              (C / 2) * oscillationOn H (frontier Ω) := by
  obtain ⟨ε, hε, C, hC, hCV⟩ := ciraolo_vezzoni_euclidean hn hM1 hM2
  refine ⟨ε, hε, C, hC, fun Ω ν H ρ hΩ hconn hH hρ hinv hP hosc ↦ ?_⟩
  rcases (ciraoloVezzoniStabilityConclusion_iff n C Ω H).mp
    (hCV Ω ν H ρ hΩ hconn hH hρ hinv hP hosc) with ⟨c, r, R, hr, hrR, hballs, hRr, -⟩
  exact ⟨c, r, R, hr, hrR, hballs, hRr,
    (hausdorffDist_frontier_midSphere_le_of_concentric_balls hr hrR hballs.1 hballs.2).trans
      (by linarith)⟩

/-- Unnormalized mean curvature form of `ciraolo_vezzoni_euclidean`, taking
`HasMeanCurvature Ω ν H_unnorm` and `oscillationOn H_unnorm (frontier Ω) ≤ ε`. -/
@[megatheorem_corollary]
theorem ciraolo_vezzoni_unnormalized {n : ℕ} (hn : 1 ≤ n)
    {M_invρ M_area : ℝ} (hM1 : 0 < M_invρ) (hM2 : 0 < M_area) :
    ∃ ε > 0, ∃ C > 0,
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
        (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
        (H_unnorm : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (ρ : ℝ),
        IsC2BoundedDomain n Ω →
        IsPreconnected (frontier Ω) →
        HasMeanCurvature Ω ν H_unnorm →
        HasTouchingBallCondition Ω ρ →
        ρ⁻¹ ≤ M_invρ →
        euclideanPerimeter n Ω ≤ M_area →
        oscillationOn H_unnorm (frontier Ω) ≤ ε →
        CiraoloVezzoniStabilityConclusion n C Ω H_unnorm := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨ε, hε, C, hC, hCV⟩ := ciraolo_vezzoni_euclidean hn hM1 hM2
  refine ⟨(n : ℝ) * ε, mul_pos hn_pos hε, C / (n : ℝ), div_pos hC hn_pos,
    fun Ω ν H_unnorm ρ hΩ hconn hHun hρ hinv hP hosc ↦ ?_⟩
  let H_norm : Euc[n + 1] → ℝ := fun x ↦ (n : ℝ)⁻¹ * H_unnorm x
  have hmul : (fun x ↦ (n : ℝ) * H_norm x) = H_unnorm :=
    funext fun x ↦ mul_inv_cancel_left₀ hn_pos.ne' (H_unnorm x)
  have hHnorm : HasNormalizedMeanCurvature n Ω ν H_norm :=
    (hasNormalizedMeanCurvature_iff n Ω ν H_norm).mpr (hmul.symm ▸ hHun)
  have hosc_eq : oscillationOn H_unnorm (frontier Ω) =
      (n : ℝ) * oscillationOn H_norm (frontier Ω) :=
    oscillationOn_normalized_eq n fun x _ ↦ (congrFun hmul x).symm
  have hosc_norm : oscillationOn H_norm (frontier Ω) ≤ ε :=
    le_of_mul_le_mul_left (hosc_eq ▸ hosc) hn_pos
  have hstab := hCV Ω ν H_norm ρ hΩ hconn hHnorm hρ hinv hP hosc_norm
  have hprod : C / (n : ℝ) * oscillationOn H_unnorm (frontier Ω) =
      C * oscillationOn H_norm (frontier Ω) := by
    rw [hosc_eq]
    field_simp [hn_pos.ne']
  rw [ciraoloVezzoniStabilityConclusion_iff, hprod, ← ciraoloVezzoniStabilityConclusion_iff]
  exact hstab

end Megatheorems

end HypersurfaceRigidity
