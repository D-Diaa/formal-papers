module

public import PaperLib.Geometry.HypersurfaceRigidity.SpaceFormHypersurface

import PaperLib.Geometry.HypersurfaceRigidity.SpaceFormBalls
import PaperLib.Meta.Megatheorem

/-!
# Nonlinear Curvature Quantitative Stability in Space Forms `ℝⁿ`, `ℍⁿ`, and `𝕊ⁿ₊`

Space-form parallel-transport hypersurface proximity `SpaceFormParallelApproxSymmetry`, geodesic
concentric-ball and normal-graph `C²` stability (`SpaceFormStabilityConclusion` and its sharp
linear `C¹` refinement `SpaceFormLinearStabilityConclusion`), joint non-vacuity witnesses proved
under standard Lean axioms across all three space forms (`ℝⁿ`, `ℍⁿ`, `𝕊ⁿ₊`), sharpness
counterexamples, and the canonical linear `C¹` space-form nonlinear curvature stability
`megatheorem` (`ciraolo_roncoroni_vezzoni_spaceForm_linear`) with its `@[megatheorem_corollary]`
consequences (`ciraolo_roncoroni_vezzoni_spaceForm`, mean-curvature stability,
scalar-curvature-root stability, and exact nonlinear Alexandrov geodesic-ball rigidity).

## Main definitions

* `PaperLib.HypersurfaceRigidity.SpaceFormParallelApproxSymmetry`: geodesic parallel-transport `C¹`
  proximity between hypersurfaces in `SpaceForm k n`.
* `PaperLib.HypersurfaceRigidity.SpaceFormStabilityConclusion`: concentric geodesic-ball pinching
  and `C²` normal-exponential-graph diffeomorphism conclusion with `osc^{1/2}` `C¹` bounds.
* `PaperLib.HypersurfaceRigidity.SpaceFormLinearStabilityConclusion`: sharp linear `C¹` concentric
  geodesic-ball pinching and `C²` normal-exponential-graph stability conclusion.

## Main results

* `PaperLib.HypersurfaceRigidity.spaceFormParallelApproxSymmetry_iff`,
  `PaperLib.HypersurfaceRigidity.spaceFormParallelApproxSymmetry_self`,
  `PaperLib.HypersurfaceRigidity.not_spaceFormParallelApproxSymmetry_empty`: characterization,
  reflexivity, and empty-target refutation for `SpaceFormParallelApproxSymmetry`.
* `PaperLib.HypersurfaceRigidity.spaceFormStabilityConclusion_iff`,
  `PaperLib.HypersurfaceRigidity.spaceFormStabilityConclusion_sphere`,
  `PaperLib.HypersurfaceRigidity.not_spaceFormStabilityConclusion_empty`,
  `PaperLib.HypersurfaceRigidity.frontier_subset_annulus_of_spaceFormBalls`,
  `PaperLib.HypersurfaceRigidity.eq_spaceFormBall_of_spaceFormStabilityConclusion_zero`:
  characterization, sphere realization, empty-set refutation, annulus containment, and
  zero-oscillation rigidity.
* `PaperLib.HypersurfaceRigidity.spaceFormLinearStabilityConclusion_iff`,
  `PaperLib.HypersurfaceRigidity.spaceFormLinearStabilityConclusion_sphere`,
  `PaperLib.HypersurfaceRigidity.not_spaceFormLinearStabilityConclusion_empty`,
  `PaperLib.HypersurfaceRigidity.SpaceFormLinearStabilityConclusion.toSpaceFormStabilityConclusion`:
  characterization, sphere realization, empty-set refutation, and deduction of
  `SpaceFormStabilityConclusion` for `0 ≤ osc ≤ 1`.
* `PaperLib.HypersurfaceRigidity.spaceForm_joint_hypotheses_euclidean_ball`,
  `PaperLib.HypersurfaceRigidity.spaceForm_joint_hypotheses_hyperbolic_ball`,
  `PaperLib.HypersurfaceRigidity.spaceForm_joint_hypotheses_openHemisphere_ball`,
  `PaperLib.HypersurfaceRigidity.openBall_not_homeomorphic_sphere`,
  `PaperLib.HypersurfaceRigidity.const_one_satisfies_unrepaired_typeII`,
  `PaperLib.HypersurfaceRigidity.without_ellipticity_forces_every_domain_is_ball`: joint
  intended-domain witnesses in all three space forms and sharpness counterexamples under standard
  Lean axioms.
* `PaperLib.HypersurfaceRigidity.ciraolo_roncoroni_vezzoni_spaceForm_linear`,
  `PaperLib.HypersurfaceRigidity.ciraolo_roncoroni_vezzoni_spaceForm`,
  `PaperLib.HypersurfaceRigidity.ciraolo_roncoroni_vezzoni_mean_curvature`,
  `PaperLib.HypersurfaceRigidity.ciraolo_roncoroni_vezzoni_scalar_curvature_root`,
  `PaperLib.HypersurfaceRigidity.spaceForm_alexandrov_rigidity`: canonical sharp linear `C¹`
  space-form stability megatheorem and corollaries.

## References

* G. Ciraolo, A. Roncoroni, and L. Vezzoni, *Quantitative stability for hypersurfaces with almost
  constant curvature in space forms*, *Ann. Mat. Pura Appl. (4)* **200** (2021), 2085–2122,
  DOI: `10.1007/s10231-021-01069-7`, Theorem 1.1.
* G. Ciraolo and L. Vezzoni, *A sharp quantitative version of Alexandrov's theorem via the method
  of moving planes*, *J. Eur. Math. Soc.* **20** (2018), no. 2, 261–299,
  DOI: `10.4171/jems/766`, Theorem 1.1.
* G. Ciraolo and L. Vezzoni, *Quantitative stability for hypersurfaces with almost constant mean
  curvature in the hyperbolic space*, *Indiana Univ. Math. J.* **69** (2020), no. 4, 1105–1153,
  DOI: `10.1512/iumj.2020.69.7952`.
* L. A. Caffarelli, *Interior a priori estimates for solutions of fully nonlinear equations*,
  *Ann. of Math. (2)* **130** (1989), no. 1, 189–213, DOI: `10.2307/1971480`, Theorem 1.
* L. A. Caffarelli and X. Cabré, *Fully Nonlinear Elliptic Equations*, Amer. Math. Soc. Colloq.
  Publ. **43**, Amer. Math. Soc., Providence, RI, 1995, DOI: `10.1090/coll/043`, Theorem 7.1.
* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 2nd ed., Grad. Texts in Math. **149**,
  Springer, 2006, DOI: `10.1007/978-0-387-47322-2`.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Grad. Texts in Math. **176**,
  Springer, 2018, DOI: `10.1007/978-3-319-91755-9`.
-/

public section

open HypersurfaceRigidity

namespace PaperLib.HypersurfaceRigidity

open Metric Set
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Geodesic Parallel-Transport Proximity Between Hypersurfaces -/

/-- Parallel-transport `C¹` proximity between hypersurfaces `(S, N)` and `(Shat, N)` in
`SpaceForm k n`: `N` is tangent along both `S` and `Shat`, and for every `p ∈ S` there exists
`q ∈ Shat` with `d(p, q) + ‖N(p) - τ_q^p(N(q))‖_p ≤ C * oscH`. -/
@[expose] def SpaceFormParallelApproxSymmetry (k : SpaceFormKind) (n : ℕ) (C : ℝ)
    (S Shat : Set (SpaceForm k n)) (N : SpaceForm k n → SpaceFormAmbient k n)
    (oscH : ℝ) : Prop :=
  (∀ p ∈ S, IsSpaceFormTangent p (N p)) ∧
    (∀ q ∈ Shat, IsSpaceFormTangent q (N q)) ∧
    ∀ p ∈ S, ∃ q ∈ Shat,
      spaceFormDist p q +
        spaceFormTangentNorm k n (N p - spaceFormParallelTransport q p (N q)) ≤ C * oscH

/-- Unfolded characterization of `SpaceFormParallelApproxSymmetry`. -/
theorem spaceFormParallelApproxSymmetry_iff (k : SpaceFormKind) (n : ℕ) (C : ℝ)
    (S Shat : Set (SpaceForm k n)) (N : SpaceForm k n → SpaceFormAmbient k n) (oscH : ℝ) :
    SpaceFormParallelApproxSymmetry k n C S Shat N oscH ↔
      (∀ p ∈ S, IsSpaceFormTangent p (N p)) ∧
        (∀ q ∈ Shat, IsSpaceFormTangent q (N q)) ∧
        ∀ p ∈ S, ∃ q ∈ Shat,
          spaceFormDist p q +
            spaceFormTangentNorm k n (N p - spaceFormParallelTransport q p (N q)) ≤
              C * oscH := Iff.rfl

/-- Reflexivity witness across all three space forms: every hypersurface `(S, N)` with tangent
normal field `N` satisfies `SpaceFormParallelApproxSymmetry` against itself for `C, oscH ≥ 0`. -/
theorem spaceFormParallelApproxSymmetry_self {k : SpaceFormKind} {n : ℕ} {C oscH : ℝ}
    (hC : 0 ≤ C) (hosc : 0 ≤ oscH) (S : Set (SpaceForm k n))
    (N : SpaceForm k n → SpaceFormAmbient k n) (hN : ∀ p ∈ S, IsSpaceFormTangent p (N p)) :
    SpaceFormParallelApproxSymmetry k n C S S N oscH := by
  refine ⟨hN, hN, fun p hp ↦ ⟨p, hp, ?_⟩⟩
  rw [spaceFormDist_self, spaceFormParallelTransport_self (hN p hp), sub_self,
    spaceFormTangentNorm_zero, add_zero]
  exact mul_nonneg hC hosc

/-- A nonempty hypersurface never satisfies `SpaceFormParallelApproxSymmetry` against `∅`. -/
@[simp] theorem not_spaceFormParallelApproxSymmetry_empty {k : SpaceFormKind} {n : ℕ}
    {C oscH : ℝ} {S : Set (SpaceForm k n)} (hS : S.Nonempty)
    (N : SpaceForm k n → SpaceFormAmbient k n) :
    ¬ SpaceFormParallelApproxSymmetry k n C S ∅ N oscH := by
  intro h; rcases hS with ⟨p, hp⟩; rcases h.2.2 p hp with ⟨_, hq, _⟩; exact hq

/-! ### 2. Concentric Geodesic-Ball Pinching and `C²` Normal-Graph Stability Conclusion -/

/-- Quantitative Alexandrov stability conclusion in `SpaceForm k n`: `Ω` is trapped between
concentric geodesic balls `spaceFormBall c r ⊆ Ω ⊆ spaceFormBall c R` with linear pinching
`R - r ≤ C * osc`, and `frontier Ω` is parametrized over `spaceFormSphere c r` by an ambient
`C²` normal-exponential-graph diffeomorphism `p ↦ exp_p(Ψ(p) N_{∂B_r^d(c)}(p))` with
`|Ψ| ≤ C * osc ^ (1/2)` and `‖∇_τ Ψ‖_p ≤ C * osc ^ (1/2)`. -/
@[expose] def SpaceFormStabilityConclusion (k : SpaceFormKind) (n : ℕ) (C : ℝ)
    (Ω : Set (SpaceForm k n)) (osc : ℝ) : Prop :=
  ∃ (c : SpaceForm k n) (r R : ℝ),
    0 < r ∧ r ≤ R ∧
      spaceFormBall c r ⊆ Ω ∧ Ω ⊆ spaceFormBall c R ∧
      R - r ≤ C * osc ∧
      ∃ (Ψ : SpaceFormAmbient k n → ℝ) (W₁ W₂ : Set (SpaceFormAmbient k n))
        (F_amb G_amb : SpaceFormAmbient k n → SpaceFormAmbient k n),
        IsOpen W₁ ∧ spaceFormVal '' spaceFormSphere c r ⊆ W₁ ∧
        ContDiffOn ℝ 2 Ψ W₁ ∧
        IsOpen W₂ ∧ spaceFormVal '' frontier Ω ⊆ W₂ ∧
        ContDiffOn ℝ 2 F_amb W₁ ∧ ContDiffOn ℝ 2 G_amb W₂ ∧
        (∀ p ∈ spaceFormSphere c r,
          F_amb (spaceFormVal p) =
            spaceFormExp k n p (Ψ (spaceFormVal p) • spaceFormSphereOutwardNormal k n c r p)) ∧
        Set.MapsTo F_amb (spaceFormVal '' spaceFormSphere c r) (spaceFormVal '' frontier Ω) ∧
        Set.MapsTo G_amb (spaceFormVal '' frontier Ω) (spaceFormVal '' spaceFormSphere c r) ∧
        Set.LeftInvOn G_amb F_amb (spaceFormVal '' spaceFormSphere c r) ∧
        Set.RightInvOn G_amb F_amb (spaceFormVal '' frontier Ω) ∧
        ∀ p ∈ spaceFormSphere c r,
          |Ψ (spaceFormVal p)| ≤ C * osc ^ ((1 : ℝ) / 2) ∧
          spaceFormTangentNorm k n (spaceFormSphereTangentialGrad k n c r p Ψ) ≤
            C * osc ^ ((1 : ℝ) / 2)

/-- Unfolded characterization of `SpaceFormStabilityConclusion`. -/
theorem spaceFormStabilityConclusion_iff (k : SpaceFormKind) (n : ℕ) (C : ℝ)
    (Ω : Set (SpaceForm k n)) (osc : ℝ) :
    SpaceFormStabilityConclusion k n C Ω osc ↔
      ∃ (c : SpaceForm k n) (r R : ℝ),
        0 < r ∧ r ≤ R ∧
          spaceFormBall c r ⊆ Ω ∧ Ω ⊆ spaceFormBall c R ∧
          R - r ≤ C * osc ∧
          ∃ (Ψ : SpaceFormAmbient k n → ℝ) (W₁ W₂ : Set (SpaceFormAmbient k n))
            (F_amb G_amb : SpaceFormAmbient k n → SpaceFormAmbient k n),
            IsOpen W₁ ∧ spaceFormVal '' spaceFormSphere c r ⊆ W₁ ∧
            ContDiffOn ℝ 2 Ψ W₁ ∧
            IsOpen W₂ ∧ spaceFormVal '' frontier Ω ⊆ W₂ ∧
            ContDiffOn ℝ 2 F_amb W₁ ∧ ContDiffOn ℝ 2 G_amb W₂ ∧
            (∀ p ∈ spaceFormSphere c r,
              F_amb (spaceFormVal p) =
                spaceFormExp k n p
                  (Ψ (spaceFormVal p) • spaceFormSphereOutwardNormal k n c r p)) ∧
            Set.MapsTo F_amb (spaceFormVal '' spaceFormSphere c r) (spaceFormVal '' frontier Ω) ∧
            Set.MapsTo G_amb (spaceFormVal '' frontier Ω) (spaceFormVal '' spaceFormSphere c r) ∧
            Set.LeftInvOn G_amb F_amb (spaceFormVal '' spaceFormSphere c r) ∧
            Set.RightInvOn G_amb F_amb (spaceFormVal '' frontier Ω) ∧
            ∀ p ∈ spaceFormSphere c r,
              |Ψ (spaceFormVal p)| ≤ C * osc ^ ((1 : ℝ) / 2) ∧
              spaceFormTangentNorm k n (spaceFormSphereTangentialGrad k n c r p Ψ) ≤
                C * osc ^ ((1 : ℝ) / 2) := Iff.rfl

/-- Every open geodesic ball `spaceFormBall c r` (`r > 0`) whose frontier equals
`spaceFormSphere c r` satisfies `SpaceFormStabilityConclusion` with `R = r`, `Ψ = 0`, and
`F_amb = G_amb = id`. -/
theorem spaceFormStabilityConclusion_sphere (k : SpaceFormKind) (n : ℕ)
    (c : SpaceForm k n) {r C osc : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hosc : 0 ≤ osc)
    (hfr : frontier (spaceFormBall c r) = spaceFormSphere c r) :
    SpaceFormStabilityConclusion k n C (spaceFormBall c r) osc := by
  have hlin : 0 ≤ C * osc := mul_nonneg hC hosc
  have hnonneg : 0 ≤ C * osc ^ ((1 : ℝ) / 2) := mul_nonneg hC (Real.rpow_nonneg hosc _)
  refine ⟨c, r, r, hr, le_rfl, Subset.rfl, Subset.rfl, by rwa [sub_self],
    0, Set.univ, Set.univ, id, id,
    isOpen_univ, subset_univ _, contDiffOn_const, isOpen_univ, subset_univ _,
    contDiff_id.contDiffOn, contDiff_id.contDiffOn, fun p _ ↦ ?_, ?_, ?_,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun p _ ↦ ?_⟩
  · simp [spaceFormExp_zero]
  · rw [hfr]; exact mapsTo_id _
  · rw [hfr]; exact mapsTo_id _
  · exact ⟨by simpa using hnonneg, by simpa using hnonneg⟩

/-- The empty set never satisfies `SpaceFormStabilityConclusion` when `SpaceForm k n` is nonempty
(and in fact in every `SpaceForm k n` since `spaceFormBall c r` contains `c` for `r > 0`). -/
@[simp] theorem not_spaceFormStabilityConclusion_empty (k : SpaceFormKind) (n : ℕ) (C osc : ℝ) :
    ¬ SpaceFormStabilityConclusion k n C ∅ osc := by
  rintro ⟨c, r, _, hr, _, hsub, _⟩
  exact hsub (by rw [mem_spaceFormBall_iff, spaceFormDist_self]; exact hr)

/-- If `spaceFormBall c r ⊆ Ω ⊆ spaceFormBall c R` where `spaceFormBall c r` is open and
`spaceFormClosedBall c R` is closed, then
`frontier Ω ⊆ spaceFormClosedBall c R \ spaceFormBall c r`. -/
theorem frontier_subset_annulus_of_spaceFormBalls {k : SpaceFormKind} {n : ℕ}
    {c : SpaceForm k n} {r R : ℝ} {Ω : Set (SpaceForm k n)}
    (hopen_r : IsOpen (spaceFormBall c r)) (hclosed_R : IsClosed (spaceFormClosedBall c R))
    (hsub : spaceFormBall c r ⊆ Ω) (hsup : Ω ⊆ spaceFormBall c R) :
    frontier Ω ⊆ spaceFormClosedBall c R \ spaceFormBall c r := fun _ hp ↦
  ⟨closure_minimal (hsup.trans fun _ hq ↦
      mem_spaceFormClosedBall_iff.mpr (le_of_lt (mem_spaceFormBall_iff.mp hq))) hclosed_R hp.1,
    fun hpr ↦ hp.2 (interior_maximal hsub hopen_r hpr)⟩

/-- At zero oscillation (`osc = 0`), `SpaceFormStabilityConclusion k n C Ω 0` forces `Ω` to be an
exact open geodesic ball `spaceFormBall c r` (`r > 0`). -/
theorem eq_spaceFormBall_of_spaceFormStabilityConclusion_zero {k : SpaceFormKind} {n : ℕ}
    {C : ℝ} {Ω : Set (SpaceForm k n)} (h : SpaceFormStabilityConclusion k n C Ω 0) :
    ∃ c : SpaceForm k n, ∃ r > 0, Ω = spaceFormBall c r := by
  rcases h with ⟨c, r, R, hr, hrR, hsub, hsup, hRr, -⟩
  rw [mul_zero] at hRr
  have heq : R = r := le_antisymm (by linarith) hrR
  exact ⟨c, r, hr, Subset.antisymm (heq ▸ hsup) hsub⟩

/-- Sharp linear `C¹` quantitative Alexandrov stability conclusion in `SpaceForm k n`: `Ω` is
trapped between concentric geodesic balls `spaceFormBall c r ⊆ Ω ⊆ spaceFormBall c R` with linear
pinching `R - r ≤ C * osc`, and `frontier Ω` is parametrized over `spaceFormSphere c r` by an
ambient `C²` normal-exponential-graph diffeomorphism `p ↦ exp_p(Ψ(p) N_{∂B_r^d(c)}(p))` with
sharp linear `C¹` bounds `|Ψ| ≤ C * osc` and `‖∇_τ Ψ‖_p ≤ C * osc`. -/
@[expose] def SpaceFormLinearStabilityConclusion (k : SpaceFormKind) (n : ℕ) (C : ℝ)
    (Ω : Set (SpaceForm k n)) (osc : ℝ) : Prop :=
  ∃ (c : SpaceForm k n) (r R : ℝ),
    0 < r ∧ r ≤ R ∧
      spaceFormBall c r ⊆ Ω ∧ Ω ⊆ spaceFormBall c R ∧
      R - r ≤ C * osc ∧
      ∃ (Ψ : SpaceFormAmbient k n → ℝ) (W₁ W₂ : Set (SpaceFormAmbient k n))
        (F_amb G_amb : SpaceFormAmbient k n → SpaceFormAmbient k n),
        IsOpen W₁ ∧ spaceFormVal '' spaceFormSphere c r ⊆ W₁ ∧
        ContDiffOn ℝ 2 Ψ W₁ ∧
        IsOpen W₂ ∧ spaceFormVal '' frontier Ω ⊆ W₂ ∧
        ContDiffOn ℝ 2 F_amb W₁ ∧ ContDiffOn ℝ 2 G_amb W₂ ∧
        (∀ p ∈ spaceFormSphere c r,
          F_amb (spaceFormVal p) =
            spaceFormExp k n p (Ψ (spaceFormVal p) • spaceFormSphereOutwardNormal k n c r p)) ∧
        Set.MapsTo F_amb (spaceFormVal '' spaceFormSphere c r) (spaceFormVal '' frontier Ω) ∧
        Set.MapsTo G_amb (spaceFormVal '' frontier Ω) (spaceFormVal '' spaceFormSphere c r) ∧
        Set.LeftInvOn G_amb F_amb (spaceFormVal '' spaceFormSphere c r) ∧
        Set.RightInvOn G_amb F_amb (spaceFormVal '' frontier Ω) ∧
        ∀ p ∈ spaceFormSphere c r,
          |Ψ (spaceFormVal p)| ≤ C * osc ∧
          spaceFormTangentNorm k n (spaceFormSphereTangentialGrad k n c r p Ψ) ≤ C * osc

/-- Unfolded characterization of `SpaceFormLinearStabilityConclusion`. -/
theorem spaceFormLinearStabilityConclusion_iff (k : SpaceFormKind) (n : ℕ) (C : ℝ)
    (Ω : Set (SpaceForm k n)) (osc : ℝ) :
    SpaceFormLinearStabilityConclusion k n C Ω osc ↔
      ∃ (c : SpaceForm k n) (r R : ℝ),
        0 < r ∧ r ≤ R ∧
          spaceFormBall c r ⊆ Ω ∧ Ω ⊆ spaceFormBall c R ∧
          R - r ≤ C * osc ∧
          ∃ (Ψ : SpaceFormAmbient k n → ℝ) (W₁ W₂ : Set (SpaceFormAmbient k n))
            (F_amb G_amb : SpaceFormAmbient k n → SpaceFormAmbient k n),
            IsOpen W₁ ∧ spaceFormVal '' spaceFormSphere c r ⊆ W₁ ∧
            ContDiffOn ℝ 2 Ψ W₁ ∧
            IsOpen W₂ ∧ spaceFormVal '' frontier Ω ⊆ W₂ ∧
            ContDiffOn ℝ 2 F_amb W₁ ∧ ContDiffOn ℝ 2 G_amb W₂ ∧
            (∀ p ∈ spaceFormSphere c r,
              F_amb (spaceFormVal p) =
                spaceFormExp k n p
                  (Ψ (spaceFormVal p) • spaceFormSphereOutwardNormal k n c r p)) ∧
            Set.MapsTo F_amb (spaceFormVal '' spaceFormSphere c r) (spaceFormVal '' frontier Ω) ∧
            Set.MapsTo G_amb (spaceFormVal '' frontier Ω) (spaceFormVal '' spaceFormSphere c r) ∧
            Set.LeftInvOn G_amb F_amb (spaceFormVal '' spaceFormSphere c r) ∧
            Set.RightInvOn G_amb F_amb (spaceFormVal '' frontier Ω) ∧
            ∀ p ∈ spaceFormSphere c r,
              |Ψ (spaceFormVal p)| ≤ C * osc ∧
              spaceFormTangentNorm k n (spaceFormSphereTangentialGrad k n c r p Ψ) ≤
                C * osc := Iff.rfl

/-- Every open geodesic ball `spaceFormBall c r` (`r > 0`) whose frontier equals
`spaceFormSphere c r` satisfies `SpaceFormLinearStabilityConclusion` with `R = r`, `Ψ = 0`, and
`F_amb = G_amb = id`. -/
theorem spaceFormLinearStabilityConclusion_sphere (k : SpaceFormKind) (n : ℕ)
    (c : SpaceForm k n) {r C osc : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hosc : 0 ≤ osc)
    (hfr : frontier (spaceFormBall c r) = spaceFormSphere c r) :
    SpaceFormLinearStabilityConclusion k n C (spaceFormBall c r) osc := by
  have hlin : 0 ≤ C * osc := mul_nonneg hC hosc
  refine ⟨c, r, r, hr, le_rfl, Subset.rfl, Subset.rfl, by rwa [sub_self],
    0, Set.univ, Set.univ, id, id,
    isOpen_univ, subset_univ _, contDiffOn_const, isOpen_univ, subset_univ _,
    contDiff_id.contDiffOn, contDiff_id.contDiffOn, fun p _ ↦ ?_, ?_, ?_,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun p _ ↦ ?_⟩
  · simp [spaceFormExp_zero]
  · rw [hfr]; exact mapsTo_id _
  · rw [hfr]; exact mapsTo_id _
  · exact ⟨by simpa using hlin, by simpa using hlin⟩

/-- The empty set never satisfies `SpaceFormLinearStabilityConclusion`. -/
@[simp] theorem not_spaceFormLinearStabilityConclusion_empty (k : SpaceFormKind) (n : ℕ)
    (C osc : ℝ) :
    ¬ SpaceFormLinearStabilityConclusion k n C ∅ osc := by
  rintro ⟨c, r, _, hr, _, hsub, _⟩
  exact hsub (by rw [mem_spaceFormBall_iff, spaceFormDist_self]; exact hr)

/-- For `C ≥ 0` and `0 ≤ osc ≤ 1`, the sharp linear `C¹` stability conclusion implies the
`osc^{1/2}` space-form stability conclusion `SpaceFormStabilityConclusion`. -/
theorem SpaceFormLinearStabilityConclusion.toSpaceFormStabilityConclusion
    {k : SpaceFormKind} {n : ℕ} {C osc : ℝ} {Ω : Set (SpaceForm k n)}
    (hC : 0 ≤ C) (hosc0 : 0 ≤ osc) (hosc1 : osc ≤ 1)
    (h : SpaceFormLinearStabilityConclusion k n C Ω osc) :
    SpaceFormStabilityConclusion k n C Ω osc := by
  have hpow : osc ≤ osc ^ ((1 : ℝ) / 2) := by
    have hsq : osc ^ 2 ≤ osc := by nlinarith
    calc
      osc = Real.sqrt (osc ^ 2) := (Real.sqrt_sq hosc0).symm
      _ ≤ Real.sqrt osc := Real.sqrt_le_sqrt hsq
      _ = osc ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow osc
  have hmul : C * osc ≤ C * osc ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hpow hC
  rcases h with ⟨c, r, R, hr, hrR, hsub, hsup, hRr, Ψ, W₁, W₂, F_amb, G_amb,
    hW₁, hS₁, hΨ, hW₂, hS₂, hF, hG, hFeq, hFmap, hGmap, hL, hR, hbd⟩
  exact ⟨c, r, R, hr, hrR, hsub, hsup, hRr, Ψ, W₁, W₂, F_amb, G_amb,
    hW₁, hS₁, hΨ, hW₂, hS₂, hF, hG, hFeq, hFmap, hGmap, hL, hR,
    fun p hp ↦ ⟨(hbd p hp).1.trans hmul, (hbd p hp).2.trans hmul⟩⟩

/-! ### 3. Joint Intended-Domain Witnesses and Sharpness Counterexamples (standard Lean axioms) -/

private lemma const_pos_mem_gardingPositiveComponent {m : ℕ} {f : Euc[m] → ℝ}
    (hf : ∀ x ∈ positiveOrthant m, 0 < f x) {a : ℝ} (ha : 0 < a) :
    WithLp.toLp 2 (fun _ : Fin m ↦ a) ∈ gardingPositiveComponent m f :=
  positiveOrthant_subset_gardingPositiveComponent hf (mem_positiveOrthant_iff.mpr fun _ ↦ ha)

/-- Joint intended-domain witness in Euclidean space `ℝⁿ` (`2 ≤ n`, under standard Lean axioms):
for every `r > 0`, `0 < ρ ≤ r`, and admissible curvature operator `f`, the geodesic ball
`spaceFormBall c r` satisfies every hypothesis of `ciraolo_roncoroni_vezzoni_spaceForm`
simultaneously with zero curvature oscillation. -/
theorem spaceForm_joint_hypotheses_euclidean_ball {n : ℕ} (hn : 2 ≤ n) (c : Euc[n])
    {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    {f : Euc[n - 1] → ℝ} (hf : IsAdmissibleCurvatureFun (n - 1) f) :
    let Ω : Set (SpaceForm .euclidean n) := spaceFormBall (k := .euclidean) c r
    let N := spaceFormSphereOutwardNormal .euclidean n c r
    let κ : SpaceForm .euclidean n → Euc[n - 1] :=
      fun _ ↦ WithLp.toLp 2 fun _ : Fin (n - 1) ↦ r⁻¹
    HasSpaceFormPrincipalCurvatures .euclidean n Ω N κ ∧
      (IsAdmissibleCurvatureTypeI (n - 1) f ∨
        ∀ p ∈ frontier Ω, κ p ∈ gardingPositiveComponent (n - 1) f) ∧
      HasSpaceFormTouchingBallCondition .euclidean n Ω ρ ∧
      0 < spaceFormHypersurfaceArea .euclidean n (frontier Ω) ∧
      oscillationOn (fun p ↦ f (κ p)) (frontier Ω) = 0 := by
  intro Ω N κ
  have hr : 0 < r := lt_of_lt_of_le hρ hρr
  have hPC := hasSpaceFormPrincipalCurvatures_euclidean_ball hn c hr
  have hΓ : IsAdmissibleCurvatureTypeI (n - 1) f ∨
      ∀ p ∈ frontier Ω, κ p ∈ gardingPositiveComponent (n - 1) f := by
    rcases isAdmissibleCurvatureFun_iff.mp hf with hfI | hfII
    · exact Or.inl hfI
    · exact Or.inr fun _ _ ↦ const_pos_mem_gardingPositiveComponent
        (isAdmissibleCurvatureTypeII_iff.mp hfII).2.2.1 (inv_pos.mpr hr)
  refine ⟨hPC, hΓ, hasSpaceFormTouchingBallCondition_euclidean_ball c hρ hρr, ?_,
    oscillationOn_const (f (WithLp.toLp 2 fun _ : Fin (n - 1) ↦ r⁻¹))
      (hPC.frontier_nonempty (by omega))⟩
  rw [frontier_spaceFormBall_euclidean c hr]
  exact spaceFormHypersurfaceArea_euclidean_sphere_pos (by omega) c hr

/-- Joint intended-domain witness in hyperbolic space `ℍⁿ` (`2 ≤ n`, under standard Lean axioms):
for every `r > 0`, `0 < ρ ≤ r`, and admissible curvature operator `f`,
`spaceFormBall (hypOrigin n) r` satisfies every hypothesis of `ciraolo_roncoroni_vezzoni_spaceForm`
simultaneously with zero curvature oscillation. -/
theorem spaceForm_joint_hypotheses_hyperbolic_ball {n : ℕ} (hn : 2 ≤ n)
    {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    {f : Euc[n - 1] → ℝ} (hf : IsAdmissibleCurvatureFun (n - 1) f) :
    let Ω : Set (SpaceForm .hyperbolic n) := spaceFormBall (k := .hyperbolic) (hypOrigin n) r
    let N := spaceFormSphereOutwardNormal .hyperbolic n (hypOrigin n) r
    let κ : SpaceForm .hyperbolic n → Euc[n - 1] :=
      fun _ ↦ WithLp.toLp 2 fun _ : Fin (n - 1) ↦ Real.cosh r / Real.sinh r
    HasSpaceFormPrincipalCurvatures .hyperbolic n Ω N κ ∧
      (IsAdmissibleCurvatureTypeI (n - 1) f ∨
        ∀ p ∈ frontier Ω, κ p ∈ gardingPositiveComponent (n - 1) f) ∧
      HasSpaceFormTouchingBallCondition .hyperbolic n Ω ρ ∧
      0 < spaceFormHypersurfaceArea .hyperbolic n (frontier Ω) ∧
      oscillationOn (fun p ↦ f (κ p)) (frontier Ω) = 0 := by
  intro Ω N κ
  have hr : 0 < r := lt_of_lt_of_le hρ hρr
  have hPC := hasSpaceFormPrincipalCurvatures_hyperbolic_ball hn hr
  have hcoth : 0 < Real.cosh r / Real.sinh r :=
    div_pos (Real.cosh_pos r) (Real.sinh_pos_iff.mpr hr)
  have hΓ : IsAdmissibleCurvatureTypeI (n - 1) f ∨
      ∀ p ∈ frontier Ω, κ p ∈ gardingPositiveComponent (n - 1) f := by
    rcases isAdmissibleCurvatureFun_iff.mp hf with hfI | hfII
    · exact Or.inl hfI
    · exact Or.inr fun _ _ ↦ const_pos_mem_gardingPositiveComponent
        (isAdmissibleCurvatureTypeII_iff.mp hfII).2.2.1 hcoth
  refine ⟨hPC, hΓ, hasSpaceFormTouchingBallCondition_hyperbolic_ball hρ hρr, ?_,
    oscillationOn_const (f (WithLp.toLp 2 fun _ : Fin (n - 1) ↦ Real.cosh r / Real.sinh r))
      (hPC.frontier_nonempty (by omega))⟩
  rw [show frontier Ω = spaceFormSphere (k := .hyperbolic) (hypOrigin n) r from
    frontier_spaceFormBall_hyperbolic_origin hr]
  exact spaceFormHypersurfaceArea_hyperbolic_sphere_pos (by omega) hr

/-- Joint intended-domain witness in the open hemisphere `𝕊ⁿ_+` (`2 ≤ n`, under standard Lean
axioms): for every `0 < ρ ≤ r` with `r + 2 * ρ < π / 2` and every admissible curvature operator
`f`, `spaceFormBall (hemisphereNorthPole n) r` satisfies every hypothesis of
`ciraolo_roncoroni_vezzoni_spaceForm` simultaneously with zero curvature oscillation. -/
theorem spaceForm_joint_hypotheses_openHemisphere_ball {n : ℕ} (hn : 2 ≤ n)
    {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) (hrπ : r + 2 * ρ < Real.pi / 2)
    {f : Euc[n - 1] → ℝ} (hf : IsAdmissibleCurvatureFun (n - 1) f) :
    let Ω : Set (SpaceForm .openHemisphere n) :=
      spaceFormBall (k := .openHemisphere) (hemisphereNorthPole n) r
    let N := spaceFormSphereOutwardNormal .openHemisphere n (hemisphereNorthPole n) r
    let κ : SpaceForm .openHemisphere n → Euc[n - 1] :=
      fun _ ↦ WithLp.toLp 2 fun _ : Fin (n - 1) ↦ Real.cos r / Real.sin r
    HasSpaceFormPrincipalCurvatures .openHemisphere n Ω N κ ∧
      (IsAdmissibleCurvatureTypeI (n - 1) f ∨
        ∀ p ∈ frontier Ω, κ p ∈ gardingPositiveComponent (n - 1) f) ∧
      HasSpaceFormTouchingBallCondition .openHemisphere n Ω ρ ∧
      0 < spaceFormHypersurfaceArea .openHemisphere n (frontier Ω) ∧
      oscillationOn (fun p ↦ f (κ p)) (frontier Ω) = 0 := by
  intro Ω N κ
  have hr0 : 0 < r := lt_of_lt_of_le hρ hρr
  have hr_lt : r < Real.pi / 2 := by linarith
  have hPC := hasSpaceFormPrincipalCurvatures_openHemisphere_ball hn hr0 hr_lt
  have hcot : 0 < Real.cos r / Real.sin r :=
    div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr_lt⟩)
      (Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_pos]))
  have hΓ : IsAdmissibleCurvatureTypeI (n - 1) f ∨
      ∀ p ∈ frontier Ω, κ p ∈ gardingPositiveComponent (n - 1) f := by
    rcases isAdmissibleCurvatureFun_iff.mp hf with hfI | hfII
    · exact Or.inl hfI
    · exact Or.inr fun _ _ ↦ const_pos_mem_gardingPositiveComponent
        (isAdmissibleCurvatureTypeII_iff.mp hfII).2.2.1 hcot
  refine ⟨hPC, hΓ, hasSpaceFormTouchingBallCondition_openHemisphere_ball hρ hρr hrπ, ?_,
    oscillationOn_const (f (WithLp.toLp 2 fun _ : Fin (n - 1) ↦ Real.cos r / Real.sin r))
      (hPC.frontier_nonempty (by omega))⟩
  rw [show frontier Ω = spaceFormSphere (k := .openHemisphere) (hemisphereNorthPole n) r from
    frontier_spaceFormBall_openHemisphere_northPole hr0 hr_lt]
  exact spaceFormHypersurfaceArea_openHemisphere_sphere_pos (by omega) hr0 hr_lt

/-- Topological sharpness witness (under standard Lean axioms): for `r > 0`, the open Euclidean
ball `B_r(0)` in `ℝ^{n+1}` is never homeomorphic to the compact sphere `∂B_r(0)`. -/
theorem openBall_not_homeomorphic_sphere {n : ℕ} {r : ℝ} (hr : 0 < r) :
    IsEmpty (Metric.ball (0 : Euc[n + 1]) r ≃ₜ Metric.sphere (0 : Euc[n + 1]) r) := by
  refine ⟨fun e ↦ ?_⟩
  have : CompactSpace (Metric.sphere (0 : Euc[n + 1]) r) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 r)
  have hBallCompact : IsCompact (Metric.ball (0 : Euc[n + 1]) r) :=
    isCompact_iff_compactSpace.mpr e.symm.compactSpace
  have hcl : closure (Metric.ball (0 : Euc[n + 1]) r) = Metric.closedBall (0 : Euc[n + 1]) r :=
    closure_ball 0 hr.ne'
  rw [hBallCompact.isClosed.closure_eq] at hcl
  set v : Euc[n + 1] := r • EuclideanSpace.single 0 (1 : ℝ)
  have hv_norm : ‖v‖ = r := by simp [v, norm_smul, Real.norm_of_nonneg hr.le]
  have hv_ball : v ∈ Metric.ball (0 : Euc[n + 1]) r := by
    rw [hcl]; simp [Metric.mem_closedBall, dist_zero_right, hv_norm]
  simp only [Metric.mem_ball, dist_zero_right, hv_norm] at hv_ball
  exact lt_irrefl r hv_ball

/-- Ellipticity sharpness witness (under standard Lean axioms): the constant function `f ≡ 1` is
`C²`, strictly positive on `ℝ_+^m`, and concave on `Γ(f) = ℝ^m`, yet is rejected by
`IsAdmissibleCurvatureFun m` because it violates strict ellipticity `∂_{x_i} f > 0`. -/
theorem const_one_satisfies_unrepaired_typeII (m : ℕ) :
    let f : Euc[m] → ℝ := fun _ ↦ 1
    ContDiffOn ℝ 2 f (gardingPositiveComponent m f) ∧
      (∀ x ∈ positiveOrthant m, 0 < f x) ∧
      ConcaveOn ℝ (gardingPositiveComponent m f) f ∧
      ¬ IsAdmissibleCurvatureFun m f := by
  have hcomp : gardingPositiveComponent m (fun _ : Euc[m] ↦ (1 : ℝ)) = Set.univ := by
    have hset : {_x : Euc[m] | (0 : ℝ) < 1} = Set.univ := by ext _; simp
    rw [gardingPositiveComponent_def, hset]
    exact convex_univ.isPreconnected.connectedComponentIn (Set.mem_univ _)
  exact ⟨contDiffOn_const, fun _ _ ↦ zero_lt_one,
    by rw [hcomp]; exact concaveOn_const 1 convex_univ,
    not_isAdmissibleCurvatureFun_const m 1⟩

/-- Ellipticity necessity (under standard Lean axioms): if `ciraolo_roncoroni_vezzoni_spaceForm`
held without strict ellipticity on `Γ(f)`, instantiating at `f ≡ 1` would force every admissible
domain `Ω` (such as non-spherical ellipsoids) to be an exact geodesic ball `spaceFormBall c r`. -/
theorem without_ellipticity_forces_every_domain_is_ball
    {k : SpaceFormKind} {n : ℕ} {M_invρ M_area : ℝ}
    (hUnrepaired : 2 ≤ n → 0 < M_invρ → 0 < M_area →
      ∀ f : Euc[n - 1] → ℝ,
        (ContDiffOn ℝ 2 f (gardingPositiveComponent (n - 1) f) ∧
          (∀ x ∈ positiveOrthant (n - 1), 0 < f x) ∧
          ConcaveOn ℝ (gardingPositiveComponent (n - 1) f) f) →
        ∃ ε > 0, ∃ C > 0,
          ∀ (Ω : Set (SpaceForm k n))
            (N : SpaceForm k n → SpaceFormAmbient k n)
            (κ : SpaceForm k n → Euc[n - 1]) (ρ : ℝ),
            HasSpaceFormPrincipalCurvatures k n Ω N κ →
            (∀ p ∈ frontier Ω, κ p ∈ gardingPositiveComponent (n - 1) f) →
            HasSpaceFormTouchingBallCondition k n Ω ρ →
            ρ⁻¹ ≤ M_invρ →
            spaceFormHypersurfaceArea k n (frontier Ω) ≤ M_area →
            oscillationOn (fun p ↦ f (κ p)) (frontier Ω) ≤ ε →
            SpaceFormStabilityConclusion k n C Ω
              (oscillationOn (fun p ↦ f (κ p)) (frontier Ω)))
    (hn : 2 ≤ n) (hM1 : 0 < M_invρ) (hM2 : 0 < M_area)
    {Ω : Set (SpaceForm k n)} {N : SpaceForm k n → SpaceFormAmbient k n}
    {κ : SpaceForm k n → Euc[n - 1]} {ρ : ℝ}
    (hκ : HasSpaceFormPrincipalCurvatures k n Ω N κ)
    (hTB : HasSpaceFormTouchingBallCondition k n Ω ρ)
    (hρ : ρ⁻¹ ≤ M_invρ)
    (hA1 : spaceFormHypersurfaceArea k n (frontier Ω) ≤ M_area) :
    ∃ c : SpaceForm k n, ∃ r > 0, Ω = spaceFormBall c r := by
  have hunrep := const_one_satisfies_unrepaired_typeII (n - 1)
  obtain ⟨ε, hε, C, _, hmain⟩ := hUnrepaired hn hM1 hM2 (fun _ ↦ (1 : ℝ))
    ⟨hunrep.1, hunrep.2.1, hunrep.2.2.1⟩
  have hcomp : gardingPositiveComponent (n - 1) (fun _ : Euc[n - 1] ↦ (1 : ℝ)) = Set.univ := by
    have hset : {_x : Euc[n - 1] | (0 : ℝ) < 1} = Set.univ := by ext _; simp
    rw [gardingPositiveComponent_def, hset]
    exact convex_univ.isPreconnected.connectedComponentIn (Set.mem_univ _)
  have hosc : oscillationOn (fun _ : SpaceForm k n ↦ (1 : ℝ)) (frontier Ω) = 0 :=
    oscillationOn_const 1 (hκ.frontier_nonempty (by omega))
  have hconc := hmain Ω N κ ρ hκ (fun _ _ ↦ by rw [hcomp]; exact mem_univ _) hTB hρ hA1
    (by rw [hosc]; exact hε.le)
  rw [hosc] at hconc
  exact eq_spaceFormBall_of_spaceFormStabilityConclusion_zero hconc

/-! ### 4. Canonical Space-Form Nonlinear Curvature Stability Megatheorem & Corollaries -/

/-- **Sharp linear `C¹` space-form nonlinear curvature quantitative stability** (G. Ciraolo,
A. Roncoroni, and L. Vezzoni, *Quantitative stability for hypersurfaces with almost constant
curvature in space forms*, *Ann. Mat. Pura Appl. (4)* **200** (2021), 2085–2122, Theorem 1.1,
DOI: `10.1007/s10231-021-01069-7`; G. Ciraolo and L. Vezzoni, *A sharp quantitative version of
Alexandrov's theorem via the method of moving planes*, *J. Eur. Math. Soc.* **20** (2018), no. 2,
261–299, Theorem 1.1, DOI: `10.4171/jems/766`; G. Ciraolo and L. Vezzoni, *Quantitative stability
for hypersurfaces with almost constant mean curvature in the hyperbolic space*, *Indiana Univ.
Math. J.* **69** (2020), no. 4, 1105–1153, DOI: `10.1512/iumj.2020.69.7952`; combined with the
interior `W^{2,p}` estimate for concave uniformly elliptic equations of L. A. Caffarelli,
*Ann. of Math. (2)* **130** (1989), no. 1, 189–213, Theorem 1, DOI: `10.2307/1971480`, and
L. A. Caffarelli and X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS Colloq. Publ. **43**,
1995, Theorem 7.1, DOI: `10.1090/coll/043`): in any of the three model space forms `SpaceForm k n`
(`ℝⁿ`, `ℍⁿ`, `𝕊ⁿ₊`, `2 ≤ n`), for upper bounds `M_invρ, M_area > 0` and any Gårding-admissible
curvature operator `f`, sufficiently small boundary oscillation `osc_{∂Ω}(f ∘ κ) ≤ ε` implies
concentric geodesic-ball pinching with `R - r ≤ C * osc_{∂Ω}(f ∘ κ)` and a `C²`
normal-exponential-graph diffeomorphism over `∂B_r^d(c)` with sharp linear `C¹` bounds
`|Ψ| ≤ C * osc_{∂Ω}(f ∘ κ)` and `‖∇_τ Ψ‖_p ≤ C * osc_{∂Ω}(f ∘ κ)`. -/
megatheorem ciraolo_roncoroni_vezzoni_spaceForm_linear
    (k : SpaceFormKind) {n : ℕ} (hn : 2 ≤ n)
    {M_invρ M_area : ℝ} (hM_invρ : 0 < M_invρ) (hM_area : 0 < M_area)
    {f : Euc[n - 1] → ℝ} (hf : IsAdmissibleCurvatureFun (n - 1) f) :
    ∃ ε > 0, ∃ C > 0,
      ∀ (Ω : Set (SpaceForm k n))
        (N : SpaceForm k n → SpaceFormAmbient k n)
        (κ : SpaceForm k n → Euc[n - 1]) (ρ : ℝ),
        HasSpaceFormPrincipalCurvatures k n Ω N κ →
        (IsAdmissibleCurvatureTypeI (n - 1) f ∨
          ∀ p ∈ frontier Ω, κ p ∈ gardingPositiveComponent (n - 1) f) →
        HasSpaceFormTouchingBallCondition k n Ω ρ →
        ρ⁻¹ ≤ M_invρ →
        spaceFormHypersurfaceArea k n (frontier Ω) ≤ M_area →
        BddAbove ((fun p ↦ f (κ p)) '' frontier Ω) →
        BddBelow ((fun p ↦ f (κ p)) '' frontier Ω) →
        oscillationOn (fun p ↦ f (κ p)) (frontier Ω) ≤ ε →
        SpaceFormLinearStabilityConclusion k n C Ω
          (oscillationOn (fun p ↦ f (κ p)) (frontier Ω))

/-- **Space-form nonlinear curvature quantitative stability** (G. Ciraolo, A. Roncoroni, and
L. Vezzoni, *Quantitative stability for hypersurfaces with almost constant curvature in space
forms*, *Ann. Mat. Pura Appl. (4)* **200** (2021), 2085–2122, Theorem 1.1,
DOI: `10.1007/s10231-021-01069-7`; see also G. Ciraolo and L. Vezzoni, *Indiana Univ. Math. J.*
**69** (2020), no. 4, 1105–1153 for the hyperbolic mean-curvature case): in any of the three model
space forms `SpaceForm k n` (`ℝⁿ`, `ℍⁿ`, `𝕊ⁿ₊`, `2 ≤ n`), for upper bounds `M_invρ, M_area > 0`
and any Gårding-admissible curvature operator `f`, sufficiently small boundary oscillation
`osc_{∂Ω}(f ∘ κ) ≤ ε` implies concentric geodesic-ball pinching with
`R - r ≤ C * osc_{∂Ω}(f ∘ κ)` and a `C²` normal-exponential-graph diffeomorphism over `∂B_r^d(c)`
bounded in `C¹` by `C * osc_{∂Ω}(f ∘ κ) ^ (1/2)`. Derived from
`ciraolo_roncoroni_vezzoni_spaceForm_linear`. -/
@[megatheorem_corollary]
theorem ciraolo_roncoroni_vezzoni_spaceForm
    (k : SpaceFormKind) {n : ℕ} (hn : 2 ≤ n)
    {M_invρ M_area : ℝ} (hM_invρ : 0 < M_invρ) (hM_area : 0 < M_area)
    {f : Euc[n - 1] → ℝ} (hf : IsAdmissibleCurvatureFun (n - 1) f) :
    ∃ ε > 0, ∃ C > 0,
      ∀ (Ω : Set (SpaceForm k n))
        (N : SpaceForm k n → SpaceFormAmbient k n)
        (κ : SpaceForm k n → Euc[n - 1]) (ρ : ℝ),
        HasSpaceFormPrincipalCurvatures k n Ω N κ →
        (IsAdmissibleCurvatureTypeI (n - 1) f ∨
          ∀ p ∈ frontier Ω, κ p ∈ gardingPositiveComponent (n - 1) f) →
        HasSpaceFormTouchingBallCondition k n Ω ρ →
        ρ⁻¹ ≤ M_invρ →
        spaceFormHypersurfaceArea k n (frontier Ω) ≤ M_area →
        oscillationOn (fun p ↦ f (κ p)) (frontier Ω) ≤ ε →
        SpaceFormStabilityConclusion k n C Ω
          (oscillationOn (fun p ↦ f (κ p)) (frontier Ω)) := by
  obtain ⟨ε, hε, C, hC, hlin⟩ :=
    ciraolo_roncoroni_vezzoni_spaceForm_linear k hn hM_invρ hM_area hf
  refine ⟨min ε 1, lt_min hε zero_lt_one, C, hC,
    fun Ω N κ ρ hκ hΓ hTB hρ hA hosc ↦ ?_⟩
  have hba := hκ.bddAbove_image_frontier hf hΓ
  have hbb := hκ.bddBelow_image_frontier hf hΓ
  have hosc0 : 0 ≤ oscillationOn (fun p ↦ f (κ p)) (frontier Ω) :=
    oscillationOn_nonneg (hκ.frontier_nonempty (by omega)) hba hbb
  exact (hlin Ω N κ ρ hκ hΓ hTB hρ hA hba hbb
    (hosc.trans (min_le_left _ _))).toSpaceFormStabilityConclusion
    hC.le hosc0 (hosc.trans (min_le_right _ _))

/-- Space-form quantitative mean-curvature stability across `ℝⁿ`, `ℍⁿ`, and `𝕊ⁿ_+` (`2 ≤ n`),
specializing `ciraolo_roncoroni_vezzoni_spaceForm` to normalized mean curvature
`normalizedMeanCurvatureFun (n - 1)` without cone restrictions on `κ`. -/
@[megatheorem_corollary]
theorem ciraolo_roncoroni_vezzoni_mean_curvature
    (k : SpaceFormKind) {n : ℕ} (hn : 2 ≤ n)
    {M_invρ M_area : ℝ} (hM_invρ : 0 < M_invρ) (hM_area : 0 < M_area) :
    ∃ ε > 0, ∃ C > 0,
      ∀ (Ω : Set (SpaceForm k n))
        (N : SpaceForm k n → SpaceFormAmbient k n)
        (κ : SpaceForm k n → Euc[n - 1]) (ρ : ℝ),
        HasSpaceFormPrincipalCurvatures k n Ω N κ →
        HasSpaceFormTouchingBallCondition k n Ω ρ →
        ρ⁻¹ ≤ M_invρ →
        spaceFormHypersurfaceArea k n (frontier Ω) ≤ M_area →
        oscillationOn (fun p ↦ normalizedMeanCurvatureFun (n - 1) (κ p)) (frontier Ω) ≤ ε →
        SpaceFormStabilityConclusion k n C Ω
          (oscillationOn (fun p ↦ normalizedMeanCurvatureFun (n - 1) (κ p)) (frontier Ω)) := by
  obtain ⟨ε, hε, C, hC, hmain⟩ := ciraolo_roncoroni_vezzoni_spaceForm k hn hM_invρ hM_area
    (isAdmissibleCurvatureFun_normalizedMeanCurvatureFun (by omega))
  exact ⟨ε, hε, C, hC, fun Ω N κ ρ hκ hTB hρ hA hosc ↦
    hmain Ω N κ ρ hκ (Or.inl (isAdmissibleCurvatureTypeI_iff.mpr ⟨by omega, rfl⟩)) hTB hρ hA hosc⟩

/-- Space-form quantitative scalar-curvature-root (`H₂^{1/2}`) stability across `ℝⁿ`, `ℍⁿ`, and
`𝕊ⁿ_+` (`3 ≤ n`) for hypersurfaces whose principal curvatures lie in the forward Lorentz cone
`lorentzCone (n - 1)`. -/
@[megatheorem_corollary]
theorem ciraolo_roncoroni_vezzoni_scalar_curvature_root
    (k : SpaceFormKind) {n : ℕ} (hn : 3 ≤ n)
    {M_invρ M_area : ℝ} (hM_invρ : 0 < M_invρ) (hM_area : 0 < M_area) :
    ∃ ε > 0, ∃ C > 0,
      ∀ (Ω : Set (SpaceForm k n))
        (N : SpaceForm k n → SpaceFormAmbient k n)
        (κ : SpaceForm k n → Euc[n - 1]) (ρ : ℝ),
        HasSpaceFormPrincipalCurvatures k n Ω N κ →
        (∀ p ∈ frontier Ω, κ p ∈ lorentzCone (n - 1)) →
        HasSpaceFormTouchingBallCondition k n Ω ρ →
        ρ⁻¹ ≤ M_invρ →
        spaceFormHypersurfaceArea k n (frontier Ω) ≤ M_area →
        oscillationOn (fun p ↦ higherOrderCurvatureRoot (n - 1) 2 (κ p)) (frontier Ω) ≤ ε →
        SpaceFormStabilityConclusion k n C Ω
          (oscillationOn (fun p ↦ higherOrderCurvatureRoot (n - 1) 2 (κ p)) (frontier Ω)) := by
  have hm : 2 ≤ n - 1 := by omega
  obtain ⟨ε, hε, C, hC, hmain⟩ := ciraolo_roncoroni_vezzoni_spaceForm k (by omega) hM_invρ hM_area
    (isAdmissibleCurvatureFun_higherOrderCurvatureRoot_two hm)
  refine ⟨ε, hε, C, hC, fun Ω N κ ρ hκ hL hTB hρ hA hosc ↦
    hmain Ω N κ ρ hκ (Or.inr fun p hp ↦ ?_) hTB hρ hA hosc⟩
  rw [← lorentzCone_eq_gardingPositiveComponent hm]
  exact hL p hp

/-- Exact nonlinear Alexandrov geodesic-ball rigidity in `SpaceForm k n` (`2 ≤ n`): if `Ω`
satisfies `HasSpaceFormPrincipalCurvatures`, `HasSpaceFormTouchingBallCondition`, and `f (κ p)` is
constant along `frontier Ω` for an admissible curvature operator `f`, then `Ω` is an open geodesic
ball `spaceFormBall c r` (`r > 0`). -/
@[megatheorem_corollary]
theorem spaceForm_alexandrov_rigidity
    (k : SpaceFormKind) {n : ℕ} (hn : 2 ≤ n)
    {f : Euc[n - 1] → ℝ} (hf : IsAdmissibleCurvatureFun (n - 1) f)
    {Ω : Set (SpaceForm k n)} {N : SpaceForm k n → SpaceFormAmbient k n}
    {κ : SpaceForm k n → Euc[n - 1]} {ρ f₀ : ℝ}
    (hκ : HasSpaceFormPrincipalCurvatures k n Ω N κ)
    (hΓ : IsAdmissibleCurvatureTypeI (n - 1) f ∨
      ∀ p ∈ frontier Ω, κ p ∈ gardingPositiveComponent (n - 1) f)
    (hTB : HasSpaceFormTouchingBallCondition k n Ω ρ)
    (hconst : ∀ p ∈ frontier Ω, f (κ p) = f₀) :
    ∃ c : SpaceForm k n, ∃ r > 0, Ω = spaceFormBall c r := by
  have hρ_pos : 0 < ρ := (hasSpaceFormTouchingBallCondition_iff k n Ω ρ).mp hTB |>.1
  have hM1 : 0 < ρ⁻¹ + 1 := by positivity
  have hM2 : 0 < spaceFormHypersurfaceArea k n (frontier Ω) + 1 :=
    add_pos_of_nonneg_of_pos (spaceFormHypersurfaceArea_nonneg k n _) zero_lt_one
  obtain ⟨ε, hε, C, _, hmain⟩ := ciraolo_roncoroni_vezzoni_spaceForm k hn hM1 hM2 hf
  have hosc : oscillationOn (fun p ↦ f (κ p)) (frontier Ω) = 0 :=
    (oscillationOn_eq_zero_iff (hκ.frontier_nonempty (by omega))
      (hκ.bddAbove_image_frontier hf hΓ) (hκ.bddBelow_image_frontier hf hΓ)).mpr ⟨f₀, hconst⟩
  have hconc := hmain Ω N κ ρ hκ hΓ hTB (by linarith) (by linarith) (by rw [hosc]; exact hε.le)
  rw [hosc] at hconc
  exact eq_spaceFormBall_of_spaceFormStabilityConclusion_zero hconc

private theorem spaceForm_concrete_ground_witness :
    let Ω_euc : Set (SpaceForm .euclidean 2) := spaceFormBall (k := .euclidean) (0 : Euc[2]) 1
    let N_euc := spaceFormSphereOutwardNormal .euclidean 2 (0 : Euc[2]) 1
    let κ_euc : SpaceForm .euclidean 2 → Euc[1] :=
      fun _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)⁻¹
    let Ω_hyp : Set (SpaceForm .hyperbolic 3) := spaceFormBall (k := .hyperbolic) (hypOrigin 3) 1
    let N_hyp := spaceFormSphereOutwardNormal .hyperbolic 3 (hypOrigin 3) 1
    let κ_hyp : SpaceForm .hyperbolic 3 → Euc[2] :=
      fun _ ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ Real.cosh 1 / Real.sinh 1
    let Ω_hem : Set (SpaceForm .openHemisphere 2) :=
      spaceFormBall (k := .openHemisphere) (hemisphereNorthPole 2) (1 / 4)
    let N_hem := spaceFormSphereOutwardNormal .openHemisphere 2 (hemisphereNorthPole 2) (1 / 4)
    let κ_hem : SpaceForm .openHemisphere 2 → Euc[1] :=
      fun _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ Real.cos (1 / 4) / Real.sin (1 / 4)
    (HasSpaceFormPrincipalCurvatures .euclidean 2 Ω_euc N_euc κ_euc ∧
      IsAdmissibleCurvatureFun 1 (normalizedMeanCurvatureFun 1) ∧
      HasSpaceFormTouchingBallCondition .euclidean 2 Ω_euc (1 / 2) ∧
      (1 / 2 : ℝ)⁻¹ ≤ 2 ∧
      0 < spaceFormHypersurfaceArea .euclidean 2 (frontier Ω_euc) ∧
      oscillationOn (fun p ↦ normalizedMeanCurvatureFun 1 (κ_euc p)) (frontier Ω_euc) = 0) ∧
    (HasSpaceFormPrincipalCurvatures .hyperbolic 3 Ω_hyp N_hyp κ_hyp ∧
      IsAdmissibleCurvatureFun 2 (higherOrderCurvatureRoot 2 2) ∧
      (∀ p ∈ frontier Ω_hyp,
        κ_hyp p ∈ gardingPositiveComponent 2 (higherOrderCurvatureRoot 2 2)) ∧
      HasSpaceFormTouchingBallCondition .hyperbolic 3 Ω_hyp (1 / 2) ∧
      (1 / 2 : ℝ)⁻¹ ≤ 2 ∧
      0 < spaceFormHypersurfaceArea .hyperbolic 3 (frontier Ω_hyp) ∧
      oscillationOn (fun p ↦ higherOrderCurvatureRoot 2 2 (κ_hyp p)) (frontier Ω_hyp) = 0) ∧
    (HasSpaceFormPrincipalCurvatures .openHemisphere 2 Ω_hem N_hem κ_hem ∧
      IsAdmissibleCurvatureFun 1 (normalizedMeanCurvatureFun 1) ∧
      HasSpaceFormTouchingBallCondition .openHemisphere 2 Ω_hem (1 / 8) ∧
      (1 / 8 : ℝ)⁻¹ ≤ 8 ∧
      0 < spaceFormHypersurfaceArea .openHemisphere 2 (frontier Ω_hem) ∧
      oscillationOn (fun p ↦ normalizedMeanCurvatureFun 1 (κ_hem p))
        (frontier Ω_hem) = 0) := by
  have heuc := spaceForm_joint_hypotheses_euclidean_ball (n := 2) le_rfl (0 : Euc[2])
    (r := 1) (ρ := 1 / 2) (by norm_num) (by norm_num)
    (isAdmissibleCurvatureFun_normalizedMeanCurvatureFun le_rfl)
  have hhyp := spaceForm_joint_hypotheses_hyperbolic_ball (n := 3) (by omega)
    (r := 1) (ρ := 1 / 2) (by norm_num) (by norm_num)
    (isAdmissibleCurvatureFun_higherOrderCurvatureRoot_two le_rfl)
  have hΓ_hyp : ∀ p ∈ frontier (spaceFormBall (k := .hyperbolic) (hypOrigin 3) 1),
      (WithLp.toLp 2 (fun _ : Fin 2 ↦ Real.cosh 1 / Real.sinh 1) : Euc[2]) ∈
        gardingPositiveComponent 2 (higherOrderCurvatureRoot 2 2) := fun _ _ ↦
    const_pos_mem_gardingPositiveComponent
      (fun _ hx ↦ higherOrderCurvatureRoot_pos_of_mem_positiveOrthant (by omega) le_rfl hx)
      (div_pos (Real.cosh_pos 1) (Real.sinh_pos_iff.mpr one_pos))
  have hrπ : (1 / 4 : ℝ) + 2 * (1 / 8) < Real.pi / 2 := by linarith [Real.two_le_pi]
  have hhem := spaceForm_joint_hypotheses_openHemisphere_ball (n := 2) le_rfl
    (r := 1 / 4) (ρ := 1 / 8) (by norm_num) (by norm_num) hrπ
    (isAdmissibleCurvatureFun_normalizedMeanCurvatureFun le_rfl)
  refine ⟨⟨heuc.1, isAdmissibleCurvatureFun_normalizedMeanCurvatureFun le_rfl,
      heuc.2.2.1, by norm_num, heuc.2.2.2.1, heuc.2.2.2.2⟩,
    ⟨hhyp.1, isAdmissibleCurvatureFun_higherOrderCurvatureRoot_two le_rfl,
      hΓ_hyp, hhyp.2.2.1, by norm_num, hhyp.2.2.2.1, hhyp.2.2.2.2⟩,
    ⟨hhem.1, isAdmissibleCurvatureFun_normalizedMeanCurvatureFun le_rfl,
      hhem.2.2.1, by norm_num, hhem.2.2.2.1, hhem.2.2.2.2⟩⟩

@[megatheorem_corollary]
private theorem spaceForm_concrete_megatheorem_instantiation :
    ∃ C > 0,
      SpaceFormStabilityConclusion .hyperbolic 3 C
        (spaceFormBall (k := .hyperbolic) (hypOrigin 3) 1) 0 := by
  have hw := spaceForm_concrete_ground_witness.2.1
  let Ω : Set (SpaceForm .hyperbolic 3) := spaceFormBall (k := .hyperbolic) (hypOrigin 3) 1
  let M_area : ℝ := spaceFormHypersurfaceArea .hyperbolic 3 (frontier Ω) + 1
  have hM_area : 0 < M_area := by linarith [hw.2.2.2.2.2.1]
  obtain ⟨ε, hε, C, hC, hmain⟩ := ciraolo_roncoroni_vezzoni_spaceForm .hyperbolic (n := 3)
    (by omega) (by norm_num : (0 : ℝ) < 2) hM_area hw.2.1
  have hconc := hmain Ω _ _ (1 / 2) hw.1 (Or.inr hw.2.2.1) hw.2.2.2.1 hw.2.2.2.2.1
    (by linarith) (by rw [hw.2.2.2.2.2.2]; exact hε.le)
  rw [hw.2.2.2.2.2.2] at hconc
  exact ⟨C, hC, hconc⟩

end PaperLib.HypersurfaceRigidity
