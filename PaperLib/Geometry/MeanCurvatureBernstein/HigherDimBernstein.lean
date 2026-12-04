module

public import PaperLib.Geometry.MeanCurvatureBernstein.SimonsCone
public import PaperLib.Meta.Megatheorem

import PaperLib.Geometry.MeanCurvatureBernstein.ClassicalBernstein
import PaperLib.Geometry.MeanCurvatureBernstein.ConstantMeanCurvature
import PaperLib.Geometry.MeanCurvatureBernstein.HigherLimit
import PaperLib.Geometry.MeanCurvatureBernstein.SimonsConeRigidity

/-!
# Higher-Dimensional Bernstein Theorem (`n ≤ 7`) and Bombieri–De Giorgi–Giusti Counterexample

Canonical missing-pillar megatheorems resolving the higher-dimensional Bernstein problem for entire
`C²` graphical minimal hypersurfaces `X_u(x) = (x, u(x))` in `ℝ^{n+1}` (`namespace TauCeti`),
together with their proved corollaries and (under standard Lean axioms) low-dimensional and
Simons-cone witnesses.

For `n ≤ 7`, the Fleming–De Giorgi–Almgren–Simons theorem forces every entire `C²` graphical
minimal hypersurface over `ℝⁿ` to be globally affine, yielding five-way `TFAE` equivalences,
orthogonal-frame tilted minimal hyperplane rigidity, and (via Heinz–Chern vanishing) entire
constant-mean-curvature hyperplane rigidity. For `n = 8`, the Bombieri–De Giorgi–Giusti theorem
constructs a smooth non-affine entire minimal graph on `ℝ⁸`, which cylindrical lifting extends to
all `n ≥ 8` to establish the exact dimension dichotomy `Bernstein(n) ↔ n ≤ 7`.

## Main declarations
- Canonical megatheorem pillars:
  - `TauCeti.simons_bernstein_minimal_graph`: Fleming–De Giorgi–Almgren–Simons higher-dimensional
    Bernstein theorem (`n ≤ 7`).
  - `TauCeti.bombieriDeGiorgiGiusti_exists_nonAffine_minimal_graph_fin_eight`:
    Bombieri–De Giorgi–Giusti non-affine entire `C^∞` minimal graph on `ℝ⁸`.
- Dimension `n ≤ 7` rigidity and CMC corollaries (`@[megatheorem_corollary]`):
  - `TauCeti.bernstein_minimal_graph_tfae_of_le_seven`,
    `TauCeti.graphMeanCurvature_eq_zero_iff_isAffineGraphFun_of_le_seven`,
    `TauCeti.isMinimalAt_graphImmersion_iff_isAffineGraphFun_of_le_seven`,
    `TauCeti.range_graphImmersion_eq_affineHyperplane_of_graphMeanCurvature_eq_zero_of_le_seven`.
  - `TauCeti.isAffineGraphFun_of_isMinimalAt_tiltedGraphImmersion_of_le_seven`,
    `TauCeti.range_tiltedGraphImmersion_eq_affineHyperplane_of_isMinimalAt_of_le_seven`,
    `TauCeti.exists_hyperplane_range_tiltedGraphImmersion_of_isMinimalAt_of_le_seven`.
  - `TauCeti.isAffineGraphFun_of_graphMeanCurvature_eq_const_of_le_seven`,
    `TauCeti.eq_zero_and_isAffineGraphFun_of_graphMeanCurvature_eq_const_of_le_seven`.
- Dimension `n ≥ 8` lifting and sharp threshold corollaries (`@[megatheorem_corollary]`):
  - `TauCeti.exists_nonAffine_minimal_graph_of_eight_le`,
    `TauCeti.not_forall_isAffineGraphFun_of_eight_le`,
    `TauCeti.bernstein_minimal_graph_iff_le_seven`,
    `TauCeti.bernstein_isMinimalAt_iff_le_seven`.
- Base-case (under standard Lean axioms) and Simons-cone witnesses (zero megatheorem axioms):
  - `TauCeti.bernstein_minimal_graph_pure_zfc_of_le_two`,
    `TauCeti.not_exists_nonAffine_minimal_graph_pure_zfc_of_le_two`,
    `TauCeti.exists_simonsCone_minimal_graph_fin_seven_and_stability_eight`.
-/

public section

open InnerProductSpace
open scoped ContDiff Gradient Matrix RealInnerProductSpace

namespace TauCeti

/-! ### Part 1: Canonical Megatheorem Pillar — Higher-Dimensional Bernstein Theorem (`n ≤ 7`) -/

/-- **Higher-Dimensional Bernstein Theorem** (Bernstein 1915; Fleming 1962; De Giorgi 1965;
Almgren 1966; Simons 1968, *Ann. of Math.* 88, 62–105): in every dimension `n ≤ 7`, every entire
`C²` graphical minimal hypersurface `u : ℝⁿ → ℝ` (`H_u ≡ 0`) in `ℝ^{n+1}` is globally affine. -/
theorem simons_bernstein_minimal_graph {n : ℕ} (hn : n ≤ 7)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (hH : ∀ x : EuclideanSpace ℝ (Fin n), graphMeanCurvature u x = 0) :
    IsAffineGraphFun u :=
  simons_bernstein_minimal_graph_proof hn hu hH

/-! ### Part 2: Canonical Megatheorem Pillar — Bombieri–De Giorgi–Giusti Counterexample (`n = 8`) -/

/-- **Bombieri–De Giorgi–Giusti Counterexample Theorem** (Bombieri–De Giorgi–Giusti 1969,
*Invent. Math.* 7, 243–268, Theorem B): on `ℝ⁸`, there exists an entire smooth (`C^∞`) minimal
height function `u : ℝ⁸ → ℝ` (`H_u ≡ 0`) that is not globally affine. -/
theorem bombieriDeGiorgiGiusti_exists_nonAffine_minimal_graph_fin_eight :
    ∃ u : EuclideanSpace ℝ (Fin 8) → ℝ,
      ContDiff ℝ ∞ u ∧
      (∀ x : EuclideanSpace ℝ (Fin 8), graphMeanCurvature u x = 0) ∧
      ¬ IsAffineGraphFun u :=
  exists_nonAffine_entire_minimal_graph_fin_eight

/-! ### Part 3: Dimension `n ≤ 7` Rigidity, Tilted Graph, and CMC Corollaries -/

section HigherDimRigidityCorollaries

private theorem inner_graphUpwardNormal_origin_graphImmersion {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪graphUpwardNormal u 0, graphImmersion u x⟫_ℝ =
      (graphAreaElement u 0)⁻¹ * (u x - ⟪∇ u 0, x⟫_ℝ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, graphUpwardNormal_castSucc, graphUpwardNormal_last,
    graphImmersion_castSucc, graphImmersion_last]
  rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm, mul_comm (u x)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

section MinimalGraphTFAE
variable {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Five-way `List.TFAE` equivalence for entire `C²` height functions on `ℝⁿ` (`n ≤ 7`) uniting
extrinsic minimality, vanishing graphical mean curvature, the non-divergence minimal surface PDE,
global affineness, and affine-hyperplane graphical image. -/
theorem bernstein_minimal_graph_tfae_of_le_seven (hn : n ≤ 7) (hu : ContDiff ℝ 2 u) :
    List.TFAE [
      ∀ x, IsMinimalAt (graphImmersion u) x,
      ∀ x, graphMeanCurvature u x = 0,
      ∀ x, PDE.nonDivergenceOp (fun y ↦ invGraphMetricMatrix (∇ u y)) 0 0 u x = 0,
      IsAffineGraphFun u,
      Set.range (graphImmersion u) =
        affineHyperplane (graphUpwardNormal u 0)
          ⟪graphUpwardNormal u 0, graphImmersion u 0⟫_ℝ] := by
  have hdiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  tfae_have 1 ↔ 2 := forall_congr' fun x ↦ isMinimalAt_graphImmersion_iff (hdiff x)
  tfae_have 2 ↔ 3 := forall_congr' fun x ↦ by
    rw [graphMeanCurvature_eq_nonDivergenceOp hu.contDiffAt, mul_eq_zero,
      or_iff_right (inv_ne_zero (graphAreaElement_ne_zero u x))]
  tfae_have 2 → 4 := simons_bernstein_minimal_graph hn hu
  tfae_have 4 → 2 := fun h x ↦ h.graphMeanCurvature_eq_zero x
  tfae_have 4 → 5 := range_graphImmersion_eq_affineHyperplane
  tfae_have 5 → 4 := by
    intro hrange
    rw [isAffineGraphFun_iff_eq_origin_add_inner_gradient]
    intro x
    have hmem : graphImmersion u x ∈ affineHyperplane (graphUpwardNormal u 0)
        ⟪graphUpwardNormal u 0, graphImmersion u 0⟫_ℝ := hrange ▸ Set.mem_range_self x
    rw [mem_affineHyperplane_iff, inner_graphUpwardNormal_origin_graphImmersion,
      inner_graphUpwardNormal_origin_graphImmersion, inner_zero_right, sub_zero] at hmem
    linarith [mul_left_cancel₀ (inv_ne_zero (graphAreaElement_ne_zero u 0)) hmem]
  tfae_finish

/-- For entire `C²` height functions on `ℝⁿ` (`n ≤ 7`), `graphMeanCurvature u ≡ 0` iff
`IsAffineGraphFun u`. -/
theorem graphMeanCurvature_eq_zero_iff_isAffineGraphFun_of_le_seven (hn : n ≤ 7)
    (hu : ContDiff ℝ 2 u) :
    (∀ x, graphMeanCurvature u x = 0) ↔ IsAffineGraphFun u :=
  (bernstein_minimal_graph_tfae_of_le_seven hn hu).out 2 4

/-- For entire `C²` height functions on `ℝⁿ` (`n ≤ 7`), `graphImmersion u` is minimal everywhere
iff `IsAffineGraphFun u`. -/
theorem isMinimalAt_graphImmersion_iff_isAffineGraphFun_of_le_seven (hn : n ≤ 7)
    (hu : ContDiff ℝ 2 u) :
    (∀ x, IsMinimalAt (graphImmersion u) x) ↔ IsAffineGraphFun u :=
  (bernstein_minimal_graph_tfae_of_le_seven hn hu).out 1 4

/-- Every entire `C²` minimal graph over `ℝⁿ` (`n ≤ 7`) has image equal to the affine hyperplane
through `graphImmersion u 0` orthogonal to `graphUpwardNormal u 0`. -/
theorem range_graphImmersion_eq_affineHyperplane_of_graphMeanCurvature_eq_zero_of_le_seven
    (hn : n ≤ 7) (hu : ContDiff ℝ 2 u) (hH : ∀ x, graphMeanCurvature u x = 0) :
    Set.range (graphImmersion u) =
      affineHyperplane (graphUpwardNormal u 0) ⟪graphUpwardNormal u 0, graphImmersion u 0⟫_ℝ :=
  ((bernstein_minimal_graph_tfae_of_le_seven hn hu).out 2 5).mp hH

end MinimalGraphTFAE

section TiltedGraphs
variable {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Every entire `C²` orthogonal-frame tilted minimal graph `ψ_{M, u}` in `ℝ^{n+1}` (`n ≤ 7`,
`M ∈ O(n + 1)`) has globally affine height function `u`. -/
theorem isAffineGraphFun_of_isMinimalAt_tiltedGraphImmersion_of_le_seven (hn : n ≤ 7)
    (hM : M ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (hu : ContDiff ℝ 2 u)
    (hmin : ∀ x, IsMinimalAt (tiltedGraphImmersion M u) x) :
    IsAffineGraphFun u :=
  simons_bernstein_minimal_graph hn hu fun x ↦
    (isMinimalAt_tiltedGraphImmersion_iff hM (hu.differentiable (by norm_num) x)).mp (hmin x)

/-- Every entire `C²` orthogonal-frame tilted minimal graph `ψ_{M, u}` in `ℝ^{n+1}` (`n ≤ 7`,
`M ∈ O(n + 1)`) has image equal to the affine hyperplane orthogonal to
`tiltedGraphUpwardNormal M u 0` through `tiltedGraphImmersion M u 0`. -/
theorem range_tiltedGraphImmersion_eq_affineHyperplane_of_isMinimalAt_of_le_seven (hn : n ≤ 7)
    (hM : M ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (hu : ContDiff ℝ 2 u)
    (hmin : ∀ x, IsMinimalAt (tiltedGraphImmersion M u) x) :
    Set.range (tiltedGraphImmersion M u) =
      affineHyperplane (tiltedGraphUpwardNormal M u 0)
        ⟪tiltedGraphUpwardNormal M u 0, tiltedGraphImmersion M u 0⟫_ℝ :=
  range_tiltedGraphImmersion_eq_affineHyperplane hM
    (isAffineGraphFun_of_isMinimalAt_tiltedGraphImmersion_of_le_seven hn hM hu hmin)

/-- Existential affine-hyperplane image form of the higher-dimensional Bernstein theorem for
orthogonal-frame tilted minimal graphs in `ℝ^{n+1}` (`n ≤ 7`, `M ∈ O(n + 1)`). -/
theorem exists_hyperplane_range_tiltedGraphImmersion_of_isMinimalAt_of_le_seven (hn : n ≤ 7)
    (hM : M ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (hu : ContDiff ℝ 2 u)
    (hmin : ∀ x, IsMinimalAt (tiltedGraphImmersion M u) x) :
    ∃ (n₀ : EuclideanSpace ℝ (Fin (n + 1))) (d₀ : ℝ),
      ‖n₀‖ = 1 ∧ Set.range (tiltedGraphImmersion M u) = affineHyperplane n₀ d₀ :=
  ⟨tiltedGraphUpwardNormal M u 0,
    ⟪tiltedGraphUpwardNormal M u 0, tiltedGraphImmersion M u 0⟫_ℝ,
    norm_tiltedGraphUpwardNormal_eq_one hM u 0,
    range_tiltedGraphImmersion_eq_affineHyperplane_of_isMinimalAt_of_le_seven hn hM hu hmin⟩

end TiltedGraphs

section ConstantMeanCurvatureRigidity
variable {n : ℕ} [NeZero n] {u : EuclideanSpace ℝ (Fin n) → ℝ} {H₀ : ℝ}

/-- **Heinz–Chern + Simons Bernstein theorem (`1 ≤ n ≤ 7`)**: every entire `C²` graph of constant
mean curvature over `ℝⁿ` (`1 ≤ n ≤ 7`) is globally affine. -/
theorem isAffineGraphFun_of_graphMeanCurvature_eq_const_of_le_seven (hn : n ≤ 7)
    (hu : ContDiff ℝ 2 u) (hH : ∀ x, graphMeanCurvature u x = H₀) :
    IsAffineGraphFun u :=
  simons_bernstein_minimal_graph hn hu fun x ↦
    (hH x).trans (eq_zero_of_graphMeanCurvature_eq_const hu hH)

/-- Combined Heinz–Chern + Simons Bernstein rigidity for entire `C²` constant-mean-curvature graphs
over `ℝⁿ` (`1 ≤ n ≤ 7`): the constant mean curvature vanishes, `u` is globally affine, and
`graphImmersion u` sweeps out an affine hyperplane in `ℝ^{n+1}`. -/
theorem eq_zero_and_isAffineGraphFun_of_graphMeanCurvature_eq_const_of_le_seven (hn : n ≤ 7)
    (hu : ContDiff ℝ 2 u) (hH : ∀ x, graphMeanCurvature u x = H₀) :
    H₀ = 0 ∧ IsAffineGraphFun u ∧
      Set.range (graphImmersion u) =
        affineHyperplane (graphUpwardNormal u 0)
          ⟪graphUpwardNormal u 0, graphImmersion u 0⟫_ℝ := by
  have hzero := eq_zero_of_graphMeanCurvature_eq_const hu hH
  have haff := simons_bernstein_minimal_graph hn hu fun x ↦ (hH x).trans hzero
  exact ⟨hzero, haff, range_graphImmersion_eq_affineHyperplane haff⟩

end ConstantMeanCurvatureRigidity
end HigherDimRigidityCorollaries

/-! ### Part 4: Dimension `n ≥ 8` Cylindrical Lifting and Exact Sharp Threshold -/

section SharpDimensionThreshold

/-- For every dimension `n ≥ 8`, cylindrical lifting of the Bombieri–De Giorgi–Giusti graph on
`ℝ⁸` yields an entire smooth (`C^∞`) minimal graph `u : ℝⁿ → ℝ` that is not globally affine. -/
theorem exists_nonAffine_minimal_graph_of_eight_le {n : ℕ} (hn : 8 ≤ n) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ u ∧
      (∀ x : EuclideanSpace ℝ (Fin n), graphMeanCurvature u x = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), IsMinimalAt (graphImmersion u) x) ∧
      ¬ IsAffineGraphFun u := by
  obtain ⟨u₀, hu₀_smooth, hu₀_H, hu₀_notAff⟩ :=
    bombieriDeGiorgiGiusti_exists_nonAffine_minimal_graph_fin_eight
  have hu₀_c2 : ContDiff ℝ 2 u₀ := hu₀_smooth.of_le (by simp)
  refine ⟨cylindricalGraphLift hn u₀, contDiff_cylindricalGraphLift hn hu₀_smooth,
    fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · rw [graphMeanCurvature_cylindricalGraphLift hn hu₀_c2.contDiffAt, hu₀_H]
  · refine (isMinimalAt_graphImmersion_iff
      ((contDiff_cylindricalGraphLift hn hu₀_c2).differentiable (by norm_num) x)).mpr ?_
    rw [graphMeanCurvature_cylindricalGraphLift hn hu₀_c2.contDiffAt, hu₀_H]
  · rwa [isAffineGraphFun_cylindricalGraphLift_iff]

/-- Refutation of the Bernstein property in every dimension `n ≥ 8`: not every entire `C²` minimal
graph `u : ℝⁿ → ℝ` (`H_u ≡ 0`) is globally affine. -/
theorem not_forall_isAffineGraphFun_of_eight_le {n : ℕ} (hn : 8 ≤ n) :
    ¬ (∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 u →
        (∀ x : EuclideanSpace ℝ (Fin n), graphMeanCurvature u x = 0) → IsAffineGraphFun u) := by
  intro hbern
  obtain ⟨u, hu_smooth, hu_H, -, hu_notAff⟩ := exists_nonAffine_minimal_graph_of_eight_le hn
  exact hu_notAff (hbern u (hu_smooth.of_le (by simp)) hu_H)

/-- **Exact Sharp Dimension Dichotomy for the Bernstein Problem**: every entire `C²` graphical
minimal hypersurface `u : ℝⁿ → ℝ` (`H_u ≡ 0`) is globally affine if and only if `n ≤ 7`. -/
theorem bernstein_minimal_graph_iff_le_seven (n : ℕ) :
    (∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 u →
        (∀ x : EuclideanSpace ℝ (Fin n), graphMeanCurvature u x = 0) → IsAffineGraphFun u) ↔
      n ≤ 7 := by
  refine ⟨fun hbern ↦ ?_, fun hn _ hu hH ↦ simons_bernstein_minimal_graph hn hu hH⟩
  by_contra hlt
  exact not_forall_isAffineGraphFun_of_eight_le (by omega) hbern

/-- **Exact Sharp Dimension Dichotomy (extrinsic minimality form)**: every entire `C²` height
function `u : ℝⁿ → ℝ` whose graphical immersion `X_u` is minimal everywhere is globally affine if
and only if `n ≤ 7`. -/
theorem bernstein_isMinimalAt_iff_le_seven (n : ℕ) :
    (∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 u →
        (∀ x : EuclideanSpace ℝ (Fin n), IsMinimalAt (graphImmersion u) x) →
        IsAffineGraphFun u) ↔
      n ≤ 7 := by
  refine Iff.trans ?_ (bernstein_minimal_graph_iff_le_seven n)
  refine forall_congr' fun u ↦ imp_congr_right fun hu ↦ imp_congr_left ?_
  have hdiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  exact forall_congr' fun x ↦ isMinimalAt_graphImmersion_iff (hdiff x)

end SharpDimensionThreshold

/-! ### Part 5: Base-Case (under standard Lean axioms), Sharpness, and Simons-Cone Witnesses -/

section StandardAxiomsWitnesses

/-- **Under standard Lean axioms, low-dimensional base cases (`n ≤ 2`)**: without invoking any
megatheorem axiom,
every entire `C²` minimal graph `u : ℝⁿ → ℝ` (`H_u ≡ 0`) in dimension `n ≤ 2` is globally affine
(combining the `n = 0`, `n = 1`, and classical Bernstein `n = 2` theorems). -/
theorem bernstein_minimal_graph_pure_zfc_of_le_two {n : ℕ} (hn : n ≤ 2)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (hH : ∀ x : EuclideanSpace ℝ (Fin n), graphMeanCurvature u x = 0) :
    IsAffineGraphFun u := by
  match n with
  | 0 => exact isAffineGraphFun_fin_zero u
  | 1 => exact isAffineGraphFun_of_graphMeanCurvature_eq_zero_fin_one hu hH
  | 2 => exact isAffineGraphFun_of_graphMeanCurvature_eq_zero_fin_two hu hH
  | _ + 3 => omega

/-- **Sharpness (under standard Lean axioms) refutation for `n ≤ 2`**: without invoking any
megatheorem axiom, no
entire `C²` minimal graph on `ℝⁿ` (`n ≤ 2`) fails to be globally affine, showing that the
dimension hypothesis `8 ≤ n` in the Bombieri–De Giorgi–Giusti counterexample cannot be lowered to
`n ≤ 2`. -/
theorem not_exists_nonAffine_minimal_graph_pure_zfc_of_le_two {n : ℕ} (hn : n ≤ 2) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 2 u ∧
      (∀ x : EuclideanSpace ℝ (Fin n), graphMeanCurvature u x = 0) ∧
      ¬ IsAffineGraphFun u := by
  rintro ⟨u, hu, hH, hnotAff⟩
  exact hnotAff (bernstein_minimal_graph_pure_zfc_of_le_two hn hu hH)

/-- **standard Lean axioms Simons cone and Hardy stability threshold witness (`C_{4, 4} ⊂
ℝ⁸`)**:
unconditionally under standard Lean axioms, there exist an open nonempty positively conical domain
`Ω ⊂ ℝ⁷` and
a positively 1-homogeneous `C^∞` minimal height function `u : ℝ⁷ → ℝ` whose graph lies in
`TauCeti.simonsCone 4`, is not affine on `Ω`, and sits at the exact Hardy stability threshold
`2 k ≤ ((2 k - 1) / 2)² ↔ 3 ≤ k ↔ 8 ≤ 2 (k + 1)` (first satisfied at `k = 3`, ambient dimension
`2 * (3 + 1) = 8`). -/
theorem exists_simonsCone_minimal_graph_fin_seven_and_stability_eight :
    (∃ (Ω : Set (EuclideanSpace ℝ (Fin 7))) (u : EuclideanSpace ℝ (Fin 7) → ℝ),
      IsOpen Ω ∧ Ω.Nonempty ∧ (∀ t > (0 : ℝ), ∀ z ∈ Ω, t • z ∈ Ω) ∧ ContDiffOn ℝ ∞ u Ω ∧
        (∀ t ≥ (0 : ℝ), ∀ z, u (t • z) = t * u z) ∧
        (∀ z ∈ Ω, graphImmersion u z ∈ simonsCone 4) ∧
        (∀ z ∈ Ω, IsMinimalAt (graphImmersion u) z) ∧ ¬ IsAffineGraphFunOn Ω u) ∧
    (∀ k : ℕ, 1 ≤ k →
      ((2 * k : ℝ) ≤ (((2 * k + 1 : ℝ) - 2) / 2) ^ 2 ↔ 3 ≤ k) ∧
      ((2 * k : ℝ) ≤ (((2 * k + 1 : ℝ) - 2) / 2) ^ 2 ↔ 8 ≤ 2 * (k + 1))) :=
  ⟨exists_open_nonempty_minimal_conical_not_isAffineGraphFunOn_fin_seven,
    fun _ hk ↦ ⟨simonsCone_hardyStabilityThreshold_iff hk,
      simonsCone_hardyStabilityThreshold_ambient_iff hk⟩⟩

end StandardAxiomsWitnesses

end TauCeti
