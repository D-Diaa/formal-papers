module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Geometry.HypersurfaceRigidity.ImmersedCMC
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import PaperLib.Geometry.HypersurfaceRigidity.UmbilicCovering
import PaperLib.Geometry.MinimalSurface.WenteTorus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Geometry.Sphere.Circle

/-!
# Wente's Torus and Immersed Constant-Mean-Curvature Sphere Rigidity

Formalizes immersed constant-mean-curvature rigidity and counterexamples in Euclidean space:
1. **Carriers, active witnesses, and sharpness counterexamples (under standard Lean axioms)**:
   - The two-torus `Torus2 = S¹ × S¹` with its compact connected Hausdorff Borel topology and
     proof (under standard Lean axioms) that neither `S¹` nor `Torus2` is simply connected;
   - Active positive witness on `Metric.sphere (0 : ℝ³) r` (`r > 0`) jointly satisfying
     `CompactSpace`, `T2Space`, `SimplyConnectedSpace`, constant mean curvature `2 / r`, and
     `IsEmbeddedSphereImage`;
   - Proof (under standard Lean axioms) (`not_isVolumePreservingStableImmersion_planarDoubleCircle`)
     that the planar
     double-covering circle `(planarDoubleCircle, planarDoubleCircle) : S¹ → ℝ²` is
     volume-preserving unstable against every Borel measure `μ` under the mean-zero coordinate
     variation `ζ(x₀, x₁) = x₀`, together with compactness and simple-connectivity sharpness
     witnesses (`not_hopf_without_simplyConnected_dim_one`,
     `not_barbosa_do_carmo_without_compact`).
2. **Wente's torus and Barbosa–do Carmo sphere rigidity (under standard Lean axioms), canonical
   missing-pillar megatheorem, and `@[megatheorem_corollary]` consequences**:
   - Wente's immersed constant-mean-curvature torus (`wente_immersed_torus`) proved under standard
     Lean axioms via Abresch's planar curvature-line family, and its corollaries refuting Hopf's
     question in dimension `2` (`wente_immersed_torus_not_isEmbeddedSphereImage`,
     `not_hopfQuestionFor_two`);
   - Hopf's sphere rigidity theorem for compact simply connected constant-mean-curvature surfaces
     in `ℝ³` (`hopf_simply_connected`, `hopf_simply_connected_injective`,
     `hopf_simply_connected_isSphere_range`);
   - Barbosa–do Carmo sphere rigidity proved under standard Lean axioms for compact connected
     volume-preserving stable constant-mean-curvature immersions in `ℝ^{n+1}`
     (`barbosa_do_carmo_stable`, `barbosa_do_carmo_stable_injective`,
     `barbosa_do_carmo_stable_isSphere_range`, and
     `wente_immersed_torus_not_volumePreservingStable`).

## Main declarations

* `PaperLib.HypersurfaceRigidity.Torus2`, `PaperLib.HypersurfaceRigidity.torus2Homeomorph`,
  `PaperLib.HypersurfaceRigidity.not_simplyConnectedSpace_unitCircle`,
  `PaperLib.HypersurfaceRigidity.not_simplyConnectedSpace_torus2`:
  the compact connected Hausdorff two-torus `S¹ × S¹` and proofs (under standard Lean axioms) that
  `S¹` and `Torus2`
  are not simply connected.
* `PaperLib.HypersurfaceRigidity.simplyConnectedSpace_euclideanSphere`,
  `PaperLib.HypersurfaceRigidity.simplyConnectedSpace_sphere_two`:
  simple connectivity of Euclidean spheres `S^n` (`n ≥ 2`) and the round two-sphere in `ℝ³`.
* `PaperLib.HypersurfaceRigidity.range_planarDoubleCircle`,
  `PaperLib.HypersurfaceRigidity.hasImmersionGradSq_planarDoubleCircle_coord_zero`,
  `PaperLib.HypersurfaceRigidity.not_isVolumePreservingStableImmersion_planarDoubleCircle`,
  `PaperLib.HypersurfaceRigidity.not_hopf_without_simplyConnected_dim_one`,
  `PaperLib.HypersurfaceRigidity.not_barbosa_do_carmo_without_compact`:
  standard Lean axioms Jacobi instability of `planarDoubleCircle` and hypothesis-sharpness
  counterexamples.
* `PaperLib.HypersurfaceRigidity.wente_immersed_torus`,
  `PaperLib.HypersurfaceRigidity.wente_immersed_torus_not_isEmbeddedSphereImage`,
  `PaperLib.HypersurfaceRigidity.not_hopfQuestionFor_two`,
  `PaperLib.HypersurfaceRigidity.wente_immersed_torus_not_volumePreservingStable`:
  Wente's (1986) immersed constant-mean-curvature torus and its negative resolution of Hopf's
  question in dimension `2` and volume-preserving instability, proved under standard Lean axioms.
* `PaperLib.HypersurfaceRigidity.barbosa_do_carmo_stable`,
  `PaperLib.HypersurfaceRigidity.barbosa_do_carmo_stable_injective`,
  `PaperLib.HypersurfaceRigidity.barbosa_do_carmo_stable_isSphere_range`:
  Barbosa–do Carmo (1984) sphere rigidity proved under standard Lean axioms.
* `PaperLib.HypersurfaceRigidity.hopf_simply_connected`,
  `PaperLib.HypersurfaceRigidity.hopf_simply_connected_injective`,
  `PaperLib.HypersurfaceRigidity.hopf_simply_connected_isSphere_range`:
  canonical missing-pillar `megatheorem` of Hopf (1951) and its `@[megatheorem_corollary]`
  consequences.
-/

public section

open HypersurfaceRigidity

namespace PaperLib.HypersurfaceRigidity

open MeasureTheory Metric Set
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### Section 1: The Two-Torus `Torus2` and Simply Connected Sphere Witnesses (standard Lean
  axioms only) -/

/-- The standard two-torus `S¹ × S¹`, realized as the product of two Euclidean unit circles
`Metric.sphere (0 : ℝ²) 1`. -/
@[expose] def Torus2 : Type := sphere (0 : Euc[2]) 1 × sphere (0 : Euc[2]) 1

lemma torus2_def : Torus2 = (sphere (0 : Euc[2]) 1 × sphere (0 : Euc[2]) 1) := rfl

/-- Product topology on the two-torus `Torus2 = S¹ × S¹`. -/
instance instTopologicalSpaceTorus2 : TopologicalSpace Torus2 := instTopologicalSpaceProd
/-- The two-torus `Torus2 = S¹ × S¹` is a Hausdorff (`T2Space`) topological space. -/
instance instT2SpaceTorus2 : T2Space Torus2 :=
  inferInstanceAs (T2Space (sphere (0 : Euc[2]) 1 × sphere (0 : Euc[2]) 1))
/-- The two-torus `Torus2 = S¹ × S¹` is compact. -/
instance instCompactSpaceTorus2 : CompactSpace Torus2 := by
  let _ : CompactSpace (sphere (0 : Euc[2]) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact inferInstanceAs (CompactSpace (sphere (0 : Euc[2]) 1 × sphere (0 : Euc[2]) 1))
/-- The two-torus `Torus2 = S¹ × S¹` is connected. -/
instance instConnectedSpaceTorus2 : ConnectedSpace Torus2 := by
  let _ : ConnectedSpace (sphere (0 : Euc[2]) 1) := connectedSpace_unitCircle
  exact inferInstanceAs (ConnectedSpace (sphere (0 : Euc[2]) 1 × sphere (0 : Euc[2]) 1))
/-- The two-torus `Torus2 = S¹ × S¹` is nonempty. -/
instance instNonemptyTorus2 : Nonempty Torus2 :=
  ⟨(⟨e[0], by rw [mem_sphere_zero_iff_norm]; simp [PiLp.norm_single]⟩,
    ⟨e[0], by rw [mem_sphere_zero_iff_norm]; simp [PiLp.norm_single]⟩)⟩
/-- Product measurable space structure on the two-torus `Torus2`. -/
instance instMeasurableSpaceTorus2 : MeasurableSpace Torus2 := Prod.instMeasurableSpace
/-- The product measurable space on `Torus2` is the Borel σ-algebra of its topology. -/
instance instBorelSpaceTorus2 : BorelSpace Torus2 := Prod.borelSpace

/-- Canonical homeomorphism identifying `Torus2` with `S¹ × S¹`. -/
@[expose] def torus2Homeomorph : Torus2 ≃ₜ sphere (0 : Euc[2]) 1 × sphere (0 : Euc[2]) 1 :=
  Homeomorph.refl _
lemma torus2Homeomorph_def :
    torus2Homeomorph = Homeomorph.refl (sphere (0 : Euc[2]) 1 × sphere (0 : Euc[2]) 1) := rfl

/-- The Euclidean unit circle `Metric.sphere (0 : ℝ²) 1` is not simply connected. -/
theorem not_simplyConnectedSpace_unitCircle :
    ¬ SimplyConnectedSpace (sphere (0 : Euc[2]) 1) := fun h ↦
  Circle.not_simplyConnectedSpace
    (TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm.toHomotopyEquiv.simplyConnectedSpace
      (hY := h))

/-- The two-torus `Torus2 = S¹ × S¹` is not simply connected. -/
theorem not_simplyConnectedSpace_torus2 : ¬ SimplyConnectedSpace Torus2 := by
  intro hsc
  apply not_simplyConnectedSpace_unitCircle
  let p₀ : sphere (0 : Euc[2]) 1 :=
    ⟨e[0], by rw [mem_sphere_zero_iff_norm]; simp [PiLp.norm_single]⟩
  let iMap : sphere (0 : Euc[2]) 1 → Torus2 := fun x ↦ (x, p₀)
  let rMap : Torus2 → sphere (0 : Euc[2]) 1 := fun q ↦ q.1
  have hi : Continuous iMap := Continuous.prodMk continuous_id continuous_const
  have hr : Continuous rMap := continuous_fst
  have hpc : PathConnectedSpace (sphere (0 : Euc[2]) 1) :=
    { nonempty := ⟨p₀⟩
      joined := fun x y ↦
        (PathConnectedSpace.joined (iMap x) (iMap y)).map hr }
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨hpc, fun x γ ↦ ?_⟩
  let rCont : C(Torus2, sphere (0 : Euc[2]) 1) := ⟨rMap, hr⟩
  have hhom : Path.Homotopic (X := sphere (0 : Euc[2]) 1) (x₀ := x) (x₁ := x)
      ((γ.map hi).map rCont.continuous) ((Path.refl (iMap x)).map rCont.continuous) :=
    (SimplyConnectedSpace.paths_homotopic (γ.map hi) (Path.refl (iMap x))).map rCont
  have h1 : (γ.map hi).map rCont.continuous = γ := by ext t; rfl
  have h2 : (Path.refl (iMap x)).map rCont.continuous = Path.refl x := by ext t; rfl
  rwa [h1, h2] at hhom

/-- Every Euclidean sphere `Metric.sphere c r` (`r ≥ 0`) in `ℝ^{n+1}` with `n ≥ 2` is simply
connected. -/
theorem simplyConnectedSpace_euclideanSphere {n : ℕ} (hn : 2 ≤ n) (c : Euc[n + 1]) {r : ℝ}
    (hr : 0 ≤ r) : SimplyConnectedSpace (sphere c r) := by
  refine TauCeti.simplyConnectedSpace_sphere ?_ c hr
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (by omega : 2 < n + 1)

/-- Every Euclidean two-sphere `Metric.sphere c r` (`r ≥ 0`) in `ℝ³` is simply connected. -/
theorem simplyConnectedSpace_sphere_two (c : Euc[3]) {r : ℝ} (hr : 0 ≤ r) :
    SimplyConnectedSpace (sphere c r) :=
  simplyConnectedSpace_euclideanSphere le_rfl c hr

/-- Standard Lean axioms active sphere witness in `ℝ³`: for every `r > 0`, the round two-sphere
`Metric.sphere (0 : ℝ³) r` is compact, Hausdorff, and simply connected, and its canonical outward
unit-normal inclusion has constant mean curvature `2 / r` and is an embedded sphere image. -/
private theorem sphere_two_simplyConnected_cmc_witness {r : ℝ} (hr : 0 < r) :
    CompactSpace (sphere (0 : Euc[3]) r) ∧
      T2Space (sphere (0 : Euc[3]) r) ∧
      SimplyConnectedSpace (sphere (0 : Euc[3]) r) ∧
      HasImmersionMeanCurvature 2
        (Subtype.val : sphere (0 : Euc[3]) r → Euc[3])
        (fun x ↦ r⁻¹ • x.1) (fun _ ↦ 2 / r) ∧
      IsEmbeddedSphereImage (Subtype.val : sphere (0 : Euc[3]) r → Euc[3]) :=
  ⟨isCompact_iff_compactSpace.mp (isCompact_sphere 0 r),
    inferInstance,
    simplyConnectedSpace_sphere_two 0 hr.le,
    by simpa using hasImmersionMeanCurvature_sphere 2 hr,
    isEmbeddedSphereImage_sphere_subtype 0 hr⟩

/-! ### Section 2: Standard Lean axioms Instability of the Planar Double Circle and Sharpness
  Witnesses -/

private lemma norm_sq_euc2 (x : Euc[2]) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma inner_euc2 (x y : Euc[2]) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma euc1_eq_smul (v : Euc[1]) : v = (v 0) • e[0] := by ext i; fin_cases i; simp

private noncomputable def angleCurve (θ : ℝ) : Euc[2] := Real.cos θ • e[0] + Real.sin θ • e[1]
private lemma angleCurve_apply_zero (θ : ℝ) : angleCurve θ 0 = Real.cos θ := by simp [angleCurve]
private lemma angleCurve_apply_one (θ : ℝ) : angleCurve θ 1 = Real.sin θ := by simp [angleCurve]

private lemma norm_angleCurve (θ : ℝ) : ‖angleCurve θ‖ = 1 := by
  have hsq : ‖angleCurve θ‖ ^ 2 = 1 := by
    rw [norm_sq_euc2, angleCurve_apply_zero, angleCurve_apply_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (angleCurve θ)]

private noncomputable def angleToSphere (θ : ℝ) : sphere (0 : Euc[2]) 1 :=
  ⟨angleCurve θ, mem_sphere_zero_iff_norm.mpr (norm_angleCurve θ)⟩

private lemma continuous_angleCurve : Continuous angleCurve :=
  (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

private lemma continuous_angleToSphere : Continuous angleToSphere :=
  Topology.IsInducing.subtypeVal.continuous_iff.mpr continuous_angleCurve

private def negSphere (p : sphere (0 : Euc[2]) 1) : sphere (0 : Euc[2]) 1 :=
  ⟨-p.1, by rw [mem_sphere_zero_iff_norm, norm_neg, mem_sphere_zero_iff_norm.mp p.2]⟩

private lemma continuous_negSphere : Continuous negSphere :=
  Topology.IsInducing.subtypeVal.continuous_iff.mpr continuous_subtype_val.neg

private lemma negSphere_negSphere (p : sphere (0 : Euc[2]) 1) : negSphere (negSphere p) = p := by
  ext i; simp [negSphere]

private lemma planarDoubleCircle_negSphere (p : sphere (0 : Euc[2]) 1) :
    planarDoubleCircle (negSphere p) = planarDoubleCircle p := by
  ext i; fin_cases i
  · change planarDoubleCircle (negSphere p) 0 = planarDoubleCircle p 0
    rw [planarDoubleCircle_apply_zero, planarDoubleCircle_apply_zero]; dsimp [negSphere]; ring
  · change planarDoubleCircle (negSphere p) 1 = planarDoubleCircle p 1
    rw [planarDoubleCircle_apply_one, planarDoubleCircle_apply_one]; dsimp [negSphere]; ring

private lemma planarDoubleCircle_angleToSphere (θ : ℝ) :
    planarDoubleCircle (angleToSphere θ) = angleCurve (2 * θ) := by
  ext i; fin_cases i
  · change planarDoubleCircle (angleToSphere θ) 0 = angleCurve (2 * θ) 0
    rw [planarDoubleCircle_apply_zero, angleCurve_apply_zero]
    change angleCurve θ 0 ^ 2 - angleCurve θ 1 ^ 2 = Real.cos (2 * θ)
    rw [angleCurve_apply_zero, angleCurve_apply_one]; exact (Real.cos_two_mul' θ).symm
  · change planarDoubleCircle (angleToSphere θ) 1 = angleCurve (2 * θ) 1
    rw [planarDoubleCircle_apply_one, angleCurve_apply_one, Real.sin_two_mul]
    change 2 * angleCurve θ 0 * angleCurve θ 1 = 2 * Real.sin θ * Real.cos θ
    rw [angleCurve_apply_zero, angleCurve_apply_one]; ring

private lemma angleToSphere_add_pi (θ : ℝ) :
    angleToSphere (θ + Real.pi) = negSphere (angleToSphere θ) := by
  apply Subtype.ext; ext i; fin_cases i <;>
    simp [angleToSphere, negSphere, angleCurve, Real.cos_add_pi, Real.sin_add_pi]

private def euc2ToComplex (x : Euc[2]) : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I

private lemma continuous_euc2ToComplex : Continuous euc2ToComplex :=
  (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).add
    ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)).mul continuous_const)

private lemma euc2ToComplex_re (x : Euc[2]) : (euc2ToComplex x).re = x 0 := by simp [euc2ToComplex]
private lemma euc2ToComplex_im (x : Euc[2]) : (euc2ToComplex x).im = x 1 := by simp [euc2ToComplex]

private lemma norm_euc2ToComplex_of_mem_sphere (p : sphere (0 : Euc[2]) 1) :
    ‖euc2ToComplex p.1‖ = 1 := by
  have hp : p.1 0 ^ 2 + p.1 1 ^ 2 = 1 := by
    rw [← norm_sq_euc2, mem_sphere_zero_iff_norm.mp p.2, one_pow]
  rw [Complex.norm_def, Complex.normSq_apply, euc2ToComplex_re, euc2ToComplex_im,
    show p.1 0 * p.1 0 + p.1 1 * p.1 1 = 1 by linear_combination hp, Real.sqrt_one]

/-- The planar double-covering map `planarDoubleCircle` maps the unit circle `S¹` surjectively
onto `Metric.sphere (0 : ℝ²) 1`. -/
@[simp] theorem range_planarDoubleCircle :
    Set.range planarDoubleCircle = sphere (0 : Euc[2]) 1 := by
  ext y; refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ mem_sphere_zero_iff_norm.mpr (norm_planarDoubleCircle p), ?_⟩
  intro hy
  let θ : ℝ := Complex.arg (euc2ToComplex y) / 2
  have hnorm : ‖euc2ToComplex y‖ = 1 := norm_euc2ToComplex_of_mem_sphere ⟨y, hy⟩
  refine ⟨angleToSphere θ, ?_⟩
  rw [planarDoubleCircle_angleToSphere, show 2 * θ = Complex.arg (euc2ToComplex y) by ring]
  ext i; fin_cases i
  · change angleCurve (Complex.arg (euc2ToComplex y)) 0 = y 0
    have hc := Complex.norm_mul_cos_arg (euc2ToComplex y)
    rwa [angleCurve_apply_zero, ← euc2ToComplex_re y, ← one_mul (Real.cos _), ← hnorm]
  · change angleCurve (Complex.arg (euc2ToComplex y)) 1 = y 1
    have hs := Complex.norm_mul_sin_arg (euc2ToComplex y)
    rwa [angleCurve_apply_one, ← euc2ToComplex_im y, ← one_mul (Real.sin _), ← hnorm]

private noncomputable def sphereWest : sphere (0 : Euc[2]) 1 :=
  ⟨-e[0], by rw [mem_sphere_zero_iff_norm, norm_neg]; simp [PiLp.norm_single]⟩
private def angleChartDom : Set Euc[1] := {u : Euc[1] | u 0 ∈ Ioo (-Real.pi) Real.pi}
private noncomputable def angleChartPhi1 (u : Euc[1]) : sphere (0 : Euc[2]) 1 := angleToSphere (u 0)
private noncomputable def angleChartPsi1 (p : sphere (0 : Euc[2]) 1) : Euc[1] :=
  Complex.arg (euc2ToComplex p.1) • e[(0 : Fin 1)]
private lemma angleChartPsi1_apply_zero (p : sphere (0 : Euc[2]) 1) :
    angleChartPsi1 p 0 = Complex.arg (euc2ToComplex p.1) := by simp [angleChartPsi1]

private lemma mem_compl_sphereWest_iff_slitPlane (p : sphere (0 : Euc[2]) 1) :
    p ∈ ({sphereWest}ᶜ : Set (sphere (0 : Euc[2]) 1)) ↔
      euc2ToComplex p.1 ∈ Complex.slitPlane := by
  rw [mem_compl_singleton_iff, Complex.mem_slitPlane_iff, euc2ToComplex_re, euc2ToComplex_im]
  refine ⟨fun hne ↦ ?_, fun h heq ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have hp : p.1 0 ^ 2 + p.1 1 ^ 2 = 1 := by
      rw [← norm_sq_euc2, mem_sphere_zero_iff_norm.mp p.2, one_pow]
    have hx0 : p.1 0 = -1 := by nlinarith [hnot.1, hnot.2]
    apply hne
    apply Subtype.ext; ext i; fin_cases i
    · simp [sphereWest, hx0]
    · simp [sphereWest, hnot.2]
  · subst heq
    rcases h with h0 | h1
    · simp [sphereWest] at h0; linarith
    · simp [sphereWest] at h1

private lemma hasFDerivAt_planarDoubleCircle_comp_angleChartPhi1 (u : Euc[1]) :
    HasFDerivAt (planarDoubleCircle ∘ angleChartPhi1)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
        ((-2 * Real.sin (2 * u 0)) • e[(0 : Fin 2)] +
          (2 * Real.cos (2 * u 0)) • e[(1 : Fin 2)])) u := by
  let π₀ : Euc[1] →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hcomp : planarDoubleCircle ∘ angleChartPhi1 =
      fun w : Euc[1] ↦ Real.cos (2 * π₀ w) • e[(0 : Fin 2)] +
        Real.sin (2 * π₀ w) • e[(1 : Fin 2)] := by
    ext w i
    exact congrArg (fun z : Euc[2] ↦ z i) (planarDoubleCircle_angleToSphere (w 0))
  rw [hcomp]
  have hd_inner : HasFDerivAt (fun w : Euc[1] ↦ 2 * π₀ w) ((2 : ℝ) • π₀) u :=
    π₀.hasFDerivAt.const_mul 2
  have hd_cos := ((Real.hasDerivAt_cos (2 * π₀ u)).comp_hasFDerivAt u hd_inner).smul_const
    e[(0 : Fin 2)]
  have hd_sin := ((Real.hasDerivAt_sin (2 * π₀ u)).comp_hasFDerivAt u hd_inner).smul_const
    e[(1 : Fin 2)]
  refine (hd_cos.add hd_sin).congr_fderiv ?_
  ext v i; fin_cases i
  · simp [π₀]; ring
  · simp [π₀]; ring

private lemma isC2ImmersionChart_angle1 :
    IsC2ImmersionChart 1 planarDoubleCircle planarDoubleCircle
      angleChartDom ({sphereWest}ᶜ) angleChartPhi1 angleChartPsi1 := by
  let π₀ : Euc[1] →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hU : IsOpen angleChartDom := isOpen_Ioo.preimage π₀.continuous
  have hV : IsOpen ({sphereWest}ᶜ : Set (sphere (0 : Euc[2]) 1)) :=
    isClosed_singleton.isOpen_compl
  have hmaps_φ : MapsTo angleChartPhi1 angleChartDom ({sphereWest}ᶜ) := fun u hu heq ↦ by
    rw [mem_singleton_iff] at heq
    have hc : Real.cos (u 0) = -1 := by
      have h0 := congrArg (fun q : sphere (0 : Euc[2]) 1 ↦ q.1 0) heq
      simpa [angleChartPhi1, angleToSphere, angleCurve, sphereWest] using h0
    have hs : Real.sin (u 0) = 0 := by
      have h1 := congrArg (fun q : sphere (0 : Euc[2]) 1 ↦ q.1 1) heq
      simpa [angleChartPhi1, angleToSphere, angleCurve, sphereWest] using h1
    have harg := Complex.arg_cos_add_sin_mul_I (θ := u 0) ⟨hu.1, hu.2.le⟩
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, Complex.arg_neg_one] at harg
    exact hu.2.ne harg.symm
  have hright : RightInvOn angleChartPsi1 angleChartPhi1 ({sphereWest}ᶜ) := fun p _ ↦ by
    have hnorm := norm_euc2ToComplex_of_mem_sphere p
    apply Subtype.ext; ext i; fin_cases i
    · change angleCurve (angleChartPsi1 p 0) 0 = p.1 0
      rw [angleChartPsi1_apply_zero, angleCurve_apply_zero]
      have hc := Complex.norm_mul_cos_arg (euc2ToComplex p.1)
      rwa [hnorm, one_mul, euc2ToComplex_re] at hc
    · change angleCurve (angleChartPsi1 p 0) 1 = p.1 1
      rw [angleChartPsi1_apply_zero, angleCurve_apply_one]
      have hs := Complex.norm_mul_sin_arg (euc2ToComplex p.1)
      rwa [hnorm, one_mul, euc2ToComplex_im] at hs
  have hmaps_ψ : MapsTo angleChartPsi1 ({sphereWest}ᶜ) angleChartDom := fun p hp ↦ by
    change angleChartPsi1 p 0 ∈ Ioo (-Real.pi) Real.pi
    rw [angleChartPsi1_apply_zero]
    refine ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) fun hpi ↦ hp ?_⟩
    rw [mem_singleton_iff, ← hright hp]
    apply Subtype.ext; ext i; fin_cases i
    · change angleCurve (angleChartPsi1 p 0) 0 = sphereWest.1 0
      rw [angleChartPsi1_apply_zero, hpi, angleCurve_apply_zero, Real.cos_pi]
      simp [sphereWest]
    · change angleCurve (angleChartPsi1 p 0) 1 = sphereWest.1 1
      rw [angleChartPsi1_apply_zero, hpi, angleCurve_apply_one, Real.sin_pi]
      simp [sphereWest]
  have hleft : LeftInvOn angleChartPsi1 angleChartPhi1 angleChartDom := fun u hu ↦ by
    ext i; fin_cases i
    change angleChartPsi1 (angleChartPhi1 u) 0 = u 0
    rw [angleChartPsi1_apply_zero]
    simp only [angleChartPhi1, angleToSphere, euc2ToComplex, angleCurve_apply_zero,
      angleCurve_apply_one, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_cos_add_sin_mul_I ⟨hu.1, hu.2.le⟩
  have hcont_φ : Continuous angleChartPhi1 := continuous_angleToSphere.comp π₀.continuous
  have hcont_ψ : ContinuousOn angleChartPsi1 ({sphereWest}ᶜ) := by
    have harg_cont : ContinuousOn (fun p : sphere (0 : Euc[2]) 1 ↦
        Complex.arg (euc2ToComplex p.1)) ({sphereWest}ᶜ) :=
      Complex.continuousOn_arg.comp
        (continuous_euc2ToComplex.comp continuous_subtype_val).continuousOn
        fun p hp ↦ (mem_compl_sphereWest_iff_slitPlane p).mp hp
    exact harg_cont.smul continuousOn_const
  have hcd : ContDiff ℝ 2 (planarDoubleCircle ∘ angleChartPhi1) := by
    have hcomp : planarDoubleCircle ∘ angleChartPhi1 =
        fun u : Euc[1] ↦ angleCurve (2 * π₀ u) := by
      ext u i; exact congrArg (fun z : Euc[2] ↦ z i) (planarDoubleCircle_angleToSphere (u 0))
    rw [hcomp]
    have hlin : ContDiff ℝ 2 (fun u : Euc[1] ↦ 2 * π₀ u) := contDiff_const.mul π₀.contDiff
    exact (((Real.contDiff_cos.comp hlin).smul contDiff_const).add
      ((Real.contDiff_sin.comp hlin).smul contDiff_const))
  rw [isC2ImmersionChart_iff]
  refine ⟨hU, hV, hmaps_φ, hmaps_ψ, hleft, hright, hcont_φ.continuousOn, hcont_ψ,
    hcd.contDiffOn, hcd.contDiffOn.of_le one_le_two, fun u _ v₁ v₂ hv ↦ ?_, fun u _ v ↦ ?_⟩
  · have hv' : fderiv ℝ (planarDoubleCircle ∘ angleChartPhi1) u (v₁ - v₂) = 0 := by
      rw [map_sub, hv, sub_self]
    rw [(hasFDerivAt_planarDoubleCircle_comp_angleChartPhi1 u).fderiv] at hv'
    have hc0 := congrArg (fun z : Euc[2] ↦ z 0) hv'
    have hc1 := congrArg (fun z : Euc[2] ↦ z 1) hv'
    simp only [ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hc0 hc1
    have heq0 : v₁ 0 = v₂ 0 := by
      by_contra hne
      have hsub_ne : v₁ 0 - v₂ 0 ≠ 0 := sub_ne_zero.mpr hne
      have hs0 : Real.sin (2 * u 0) = 0 := by simpa [hsub_ne] using hc0
      have hc0' : Real.cos (2 * u 0) = 0 := by simpa [hsub_ne] using hc1
      have h1 := Real.sin_sq_add_cos_sq (2 * u 0)
      rw [hs0, hc0'] at h1
      norm_num at h1
    ext i; fin_cases i
    exact heq0
  · rw [(hasFDerivAt_planarDoubleCircle_comp_angleChartPhi1 u).fderiv]
    change inner ℝ (planarDoubleCircle (angleToSphere (u 0))) _ = 0
    rw [planarDoubleCircle_angleToSphere, inner_euc2]
    simp [angleCurve]; ring

private lemma isC2ImmersionChart_angle2 :
    IsC2ImmersionChart 1 planarDoubleCircle planarDoubleCircle
      angleChartDom ({negSphere sphereWest}ᶜ)
      (negSphere ∘ angleChartPhi1) (angleChartPsi1 ∘ negSphere) := by
  have hc1 := isC2ImmersionChart_angle1
  rw [isC2ImmersionChart_iff] at hc1 ⊢
  have hcomp_eq : planarDoubleCircle ∘ (negSphere ∘ angleChartPhi1) =
      planarDoubleCircle ∘ angleChartPhi1 := by
    ext u i; simp [Function.comp_apply, planarDoubleCircle_negSphere]
  have hmem_iff : ∀ p : sphere (0 : Euc[2]) 1,
      p ∈ ({negSphere sphereWest}ᶜ : Set _) ↔ negSphere p ∈ ({sphereWest}ᶜ : Set _) := by
    intro p
    simp only [mem_compl_singleton_iff]
    exact ⟨fun h heq ↦ h (by rw [← negSphere_negSphere p, heq]),
      fun h heq ↦ h (by rw [heq, negSphere_negSphere])⟩
  refine ⟨hc1.1, isClosed_singleton.isOpen_compl,
    fun u hu ↦ (hmem_iff _).mpr (by
      simpa [Function.comp_apply, negSphere_negSphere] using hc1.2.2.1 hu),
    fun p hp ↦ hc1.2.2.2.1 ((hmem_iff p).mp hp),
    fun u hu ↦ by simp [Function.comp_apply, negSphere_negSphere, hc1.2.2.2.2.1 hu],
    fun p hp ↦ by
      simp [Function.comp_apply, hc1.2.2.2.2.2.1 ((hmem_iff p).mp hp), negSphere_negSphere],
    continuous_negSphere.comp_continuousOn hc1.2.2.2.2.2.2.1,
    hc1.2.2.2.2.2.2.2.1.comp continuous_negSphere.continuousOn fun p hp ↦ (hmem_iff p).mp hp,
    hcomp_eq ▸ hc1.2.2.2.2.2.2.2.2.1,
    hcomp_eq ▸ hc1.2.2.2.2.2.2.2.2.2.1,
    fun u hu ↦ by rw [hcomp_eq]; exact hc1.2.2.2.2.2.2.2.2.2.2.1 u hu,
    fun u hu v ↦ ?_⟩
  rw [hcomp_eq, Function.comp_apply, planarDoubleCircle_negSphere]
  exact hc1.2.2.2.2.2.2.2.2.2.2.2 u hu v

private lemma chartAreaDensity_planarDoubleCircle_angle1 (u : Euc[1]) :
    chartAreaDensity (planarDoubleCircle ∘ angleChartPhi1) u = 2 := by
  rw [chartAreaDensity_def, Matrix.det_fin_one, chartGramMatrix_apply,
    (hasFDerivAt_planarDoubleCircle_comp_angleChartPhi1 u).fderiv, inner_euc2]
  let w : Euc[2] := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
    ((-2 * Real.sin (2 * u 0)) • e[(0 : Fin 2)] +
      (2 * Real.cos (2 * u 0)) • e[(1 : Fin 2)])) e[(0 : Fin 1)]
  have hw0 : w 0 = -2 * Real.sin (2 * u 0) := by simp [w]
  have hw1 : w 1 = 2 * Real.cos (2 * u 0) := by simp [w]
  change Real.sqrt (w 0 * w 0 + w 1 * w 1) = 2
  rw [hw0, hw1, show (-2 * Real.sin (2 * u 0)) * (-2 * Real.sin (2 * u 0)) +
      2 * Real.cos (2 * u 0) * (2 * Real.cos (2 * u 0)) =
      4 * (Real.sin (2 * u 0) ^ 2 + Real.cos (2 * u 0) ^ 2) by ring,
    Real.sin_sq_add_cos_sq, mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private lemma setIntegral_angleChartDom_eq_intervalIntegral {G : ℝ → ℝ} :
    ∫ u in angleChartDom, G (u 0) = ∫ θ in (-Real.pi)..Real.pi, G θ := by
  let e1 : Euc[1] ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving e1 volume volume :=
    (PiLp.volume_preserving_ofLp (ι := Fin 1)).trans (volume_preserving_funUnique (Fin 1) ℝ)
  have he1 : ∀ u : Euc[1], e1 u = u 0 := fun _ ↦ rfl
  have hdom : angleChartDom = e1 ⁻¹' Ioo (-Real.pi) Real.pi := rfl
  rw [hdom, show (fun u : Euc[1] ↦ G (u 0)) = fun u ↦ G (e1 u) from rfl,
    hmp.setIntegral_preimage_emb e1.measurableEmbedding G (Ioo (-Real.pi) Real.pi),
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

private noncomputable def partWeight1 (p : sphere (0 : Euc[2]) 1) : ℝ :=
  max 0 (p.1 0 + 1 / 2)

private lemma continuous_partWeight1 : Continuous partWeight1 :=
  continuous_const.max (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).add
    continuous_const)

private lemma partWeight1_sum_pos (p : sphere (0 : Euc[2]) 1) :
    0 < partWeight1 p + partWeight1 (negSphere p) := by
  have h1 : p.1 0 + 1 / 2 ≤ partWeight1 p := le_max_right _ _
  have h2 : -p.1 0 + 1 / 2 ≤ partWeight1 (negSphere p) := le_max_right _ _
  linarith

private noncomputable def partRho1 (p : sphere (0 : Euc[2]) 1) : ℝ :=
  partWeight1 p / (partWeight1 p + partWeight1 (negSphere p))

private lemma continuous_partRho1 : Continuous partRho1 :=
  continuous_partWeight1.div
    (continuous_partWeight1.add (continuous_partWeight1.comp continuous_negSphere))
    fun p ↦ (partWeight1_sum_pos p).ne'

private lemma partRho1_add_negSphere (p : sphere (0 : Euc[2]) 1) :
    partRho1 p + partRho1 (negSphere p) = 1 := by
  dsimp [partRho1]
  rw [negSphere_negSphere, add_comm (partWeight1 (negSphere p)) (partWeight1 p), ← add_div,
    div_self (partWeight1_sum_pos p).ne']

private lemma partRho1_sphereWest : partRho1 sphereWest = 0 := by
  have hw0 : partWeight1 sphereWest = 0 := max_eq_left (by simp [sphereWest]; norm_num)
  simp [partRho1, hw0]

private lemma tsupport_partRho1_subset :
    tsupport partRho1 ⊆ ({sphereWest}ᶜ : Set (sphere (0 : Euc[2]) 1)) := by
  let K₁ : Set (sphere (0 : Euc[2]) 1) := {p | -1 / 2 ≤ p.1 0}
  have hK₁ : IsClosed K₁ :=
    isClosed_le continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  refine (closure_minimal (fun p hp ↦ ?_) hK₁).trans fun p hp heq ↦ ?_
  · by_contra hlt
    change ¬ (-1 / 2 ≤ p.1 0) at hlt
    push Not at hlt
    have hw0 : partWeight1 p = 0 := max_eq_left (by linarith)
    exact hp (by simp [partRho1, hw0])
  · rw [mem_singleton_iff] at heq; subst heq
    change (-1 : ℝ) / 2 ≤ sphereWest.1 0 at hp
    simp [sphereWest] at hp; linarith

private lemma integral_weighted_angleChart {μ : Measure (sphere (0 : Euc[2]) 1)}
    (harea : IsImmersionAreaMeasure 1 planarDoubleCircle planarDoubleCircle μ)
    {p₀ : sphere (0 : Euc[2]) 1} {φ : Euc[1] → sphere (0 : Euc[2]) 1}
    {ψ : sphere (0 : Euc[2]) 1 → Euc[1]}
    (hchart : IsC2ImmersionChart 1 planarDoubleCircle planarDoubleCircle
      angleChartDom ({p₀}ᶜ) φ ψ)
    (hdens : ∀ u, chartAreaDensity (planarDoubleCircle ∘ φ) u = 2)
    {ρ h : sphere (0 : Euc[2]) 1 → ℝ} (hρ : Continuous ρ) (hh : Continuous h)
    (hρ0 : ρ p₀ = 0) (hsupp : tsupport ρ ⊆ ({p₀}ᶜ : Set (sphere (0 : Euc[2]) 1))) :
    Integrable (fun p ↦ ρ p * h p) μ ∧
      ∫ p, ρ p * h p ∂μ =
        ∫ u in angleChartDom, ρ (φ u) * h (φ u) * 2 := by
  have _ : CompactSpace (sphere (0 : Euc[2]) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  rw [isImmersionAreaMeasure_iff] at harea
  rcases harea.2 _ _ _ _ hchart (fun p ↦ ρ p * h p) (hρ.mul hh)
      (HasCompactSupport.of_compactSpace _) (tsupport_mul_subset_left.trans hsupp) with
    ⟨hint_on, heq⟩
  have hind : ({p₀}ᶜ : Set (sphere (0 : Euc[2]) 1)).indicator (fun p ↦ ρ p * h p) =
      fun p ↦ ρ p * h p := by
    ext p; by_cases hp : p ∈ ({p₀}ᶜ : Set _)
    · simp [hp]
    · rw [indicator_of_notMem hp, show p = p₀ by simpa using hp, hρ0, zero_mul]
  have hmeas : MeasurableSet ({p₀}ᶜ : Set (sphere (0 : Euc[2]) 1)) :=
    isClosed_singleton.isOpen_compl.measurableSet
  refine ⟨by rw [← hind]; exact (integrable_indicator_iff hmeas).mpr hint_on, ?_⟩
  rw [← hind, integral_indicator hmeas, heq]
  simp_rw [hdens]

private lemma integral_planarDoubleCircle_areaMeasure {μ : Measure (sphere (0 : Euc[2]) 1)}
    (harea : IsImmersionAreaMeasure 1 planarDoubleCircle planarDoubleCircle μ)
    {h : sphere (0 : Euc[2]) 1 → ℝ} (hh : Continuous h) :
    Integrable h μ ∧ ∫ p, h p ∂μ = ∫ θ in (-Real.pi)..Real.pi, 2 * h (angleToSphere θ) := by
  let ρ₂ : sphere (0 : Euc[2]) 1 → ℝ := partRho1 ∘ negSphere
  have hρ₂_cont : Continuous ρ₂ := continuous_partRho1.comp continuous_negSphere
  have hsupp₂ : tsupport ρ₂ ⊆ ({negSphere sphereWest}ᶜ : Set (sphere (0 : Euc[2]) 1)) := by
    refine (tsupport_comp_subset_preimage partRho1 continuous_negSphere).trans fun p hp heq ↦ ?_
    rw [mem_singleton_iff] at heq
    exact tsupport_partRho1_subset hp (by simp [heq, negSphere_negSphere])
  have hdens₂ : ∀ u, chartAreaDensity (planarDoubleCircle ∘ (negSphere ∘ angleChartPhi1)) u = 2 :=
    fun u ↦ by
      rw [show planarDoubleCircle ∘ (negSphere ∘ angleChartPhi1) =
          planarDoubleCircle ∘ angleChartPhi1 by
        ext w i; simp [Function.comp_apply, planarDoubleCircle_negSphere]]
      exact chartAreaDensity_planarDoubleCircle_angle1 u
  rcases integral_weighted_angleChart harea isC2ImmersionChart_angle1
      chartAreaDensity_planarDoubleCircle_angle1 continuous_partRho1 hh partRho1_sphereWest
      tsupport_partRho1_subset with ⟨hint₁, heq₁⟩
  rcases integral_weighted_angleChart harea isC2ImmersionChart_angle2 hdens₂ hρ₂_cont hh
      (by simp [ρ₂, negSphere_negSphere, partRho1_sphereWest]) hsupp₂ with ⟨hint₂, heq₂⟩
  have hpart : h = fun p ↦ partRho1 p * h p + ρ₂ p * h p := by
    ext p; dsimp [ρ₂]; rw [← add_mul, partRho1_add_negSphere p, one_mul]
  refine ⟨by rw [hpart]; exact hint₁.add hint₂, ?_⟩
  have hint_eq₁ : ∫ p, partRho1 p * h p ∂μ =
      ∫ θ in (-Real.pi)..Real.pi, partRho1 (angleToSphere θ) * h (angleToSphere θ) * 2 := by
    rw [heq₁]; exact setIntegral_angleChartDom_eq_intervalIntegral (G := fun θ ↦
      partRho1 (angleToSphere θ) * h (angleToSphere θ) * 2)
  have hint_eq₂ : ∫ p, ρ₂ p * h p ∂μ =
      ∫ θ in (-Real.pi)..Real.pi, ρ₂ (angleToSphere θ) * h (angleToSphere θ) * 2 := by
    rw [heq₂]
    simp_rw [Function.comp_apply, angleChartPhi1]
    rw [setIntegral_angleChartDom_eq_intervalIntegral (G := fun θ ↦
      ρ₂ (negSphere (angleToSphere θ)) * h (negSphere (angleToSphere θ)) * 2)]
    let F : ℝ → ℝ := fun θ ↦ ρ₂ (angleToSphere θ) * h (angleToSphere θ) * 2
    have hF_cont : Continuous F :=
      ((hρ₂_cont.comp continuous_angleToSphere).mul (hh.comp continuous_angleToSphere)).mul
        continuous_const
    have hF_shift : Continuous (fun θ : ℝ ↦ F (θ + Real.pi)) :=
      hF_cont.comp (continuous_id.add continuous_const)
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hF_shift.intervalIntegrable (μ := volume) (-Real.pi) 0)
      (hF_shift.intervalIntegrable (μ := volume) 0 Real.pi)).symm
    have hrew : (fun θ ↦ ρ₂ (negSphere (angleToSphere θ)) *
        h (negSphere (angleToSphere θ)) * 2) = fun θ ↦ F (θ + Real.pi) := by
      ext θ; simp [F, angleToSphere_add_pi]
    have hper : ∀ θ : ℝ, F (θ + 2 * Real.pi) = F θ := fun θ ↦ by
      have ha : angleToSphere (θ + 2 * Real.pi) = angleToSphere θ := by
        rw [show θ + 2 * Real.pi = (θ + Real.pi) + Real.pi by ring,
          angleToSphere_add_pi, angleToSphere_add_pi, negSphere_negSphere]
      simp [F, ha]
    rw [hrew, hsplit1, intervalIntegral.integral_comp_add_right F Real.pi,
      show -Real.pi + Real.pi = 0 by ring, zero_add]
    have hshift : ∫ θ in (0 : ℝ)..Real.pi, F (θ + Real.pi) = ∫ θ in (-Real.pi)..0, F θ := by
      rw [intervalIntegral.integral_congr (g := fun θ ↦ F (θ - Real.pi + 2 * Real.pi))
        fun θ _ ↦ by congr 1; ring]
      simp_rw [hper]
      rw [intervalIntegral.integral_comp_sub_right F Real.pi, zero_sub, sub_self]
    rw [hshift, add_comm, intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) (-Real.pi) 0)
      (hF_cont.intervalIntegrable (μ := volume) 0 Real.pi)]
  have hi₁ : IntervalIntegrable
      (fun θ ↦ partRho1 (angleToSphere θ) * h (angleToSphere θ) * 2) volume (-Real.pi) Real.pi :=
    (((continuous_partRho1.comp continuous_angleToSphere).fun_mul
      (hh.comp continuous_angleToSphere)).fun_mul continuous_const).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable
      (fun θ ↦ ρ₂ (angleToSphere θ) * h (angleToSphere θ) * 2) volume (-Real.pi) Real.pi :=
    (((hρ₂_cont.comp continuous_angleToSphere).fun_mul
      (hh.comp continuous_angleToSphere)).fun_mul continuous_const).intervalIntegrable _ _
  calc ∫ p, h p ∂μ
      = ∫ p, (partRho1 p * h p + ρ₂ p * h p) ∂μ := by rw [← hpart]
    _ = (∫ p, partRho1 p * h p ∂μ) + ∫ p, ρ₂ p * h p ∂μ := integral_add hint₁ hint₂
    _ = ∫ θ in (-Real.pi)..Real.pi,
          (partRho1 (angleToSphere θ) * h (angleToSphere θ) * 2 +
            ρ₂ (angleToSphere θ) * h (angleToSphere θ) * 2) := by
        rw [hint_eq₁, hint_eq₂]
        exact (intervalIntegral.integral_add hi₁ hi₂).symm
    _ = ∫ θ in (-Real.pi)..Real.pi, 2 * h (angleToSphere θ) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        dsimp [ρ₂]
        linear_combination 2 * h (angleToSphere θ) * partRho1_add_negSphere (angleToSphere θ)

private lemma contDiffAt_pair_of_sq_sub_and_prod {u₀ : Euc[1]} {U : Set Euc[1]} (hU : IsOpen U)
    (hu₀ : u₀ ∈ U) {X Y A B : Euc[1] → ℝ}
    (hX_cont : ContinuousOn X U) (hA : ContDiffOn ℝ 2 A U) (hB : ContDiffOn ℝ 2 B U)
    (hsq : ∀ u, X u ^ 2 + Y u ^ 2 = 1) (hsub : ∀ u, X u ^ 2 - Y u ^ 2 = A u)
    (hprod : ∀ u, 2 * X u * Y u = B u) (hX0 : X u₀ ≠ 0) :
    ContDiffAt ℝ 2 X u₀ ∧ ContDiffAt ℝ 2 Y u₀ := by
  let s : ℝ := if 0 < X u₀ then 1 else -1
  have hs_pos : 0 < s * X u₀ := by
    by_cases h : 0 < X u₀
    · simp [s, h]
    · have hneg : X u₀ < 0 := lt_of_le_of_ne (le_of_not_gt h) hX0
      simp [s, h]; linarith
  have hs2 : s ^ 2 = 1 := by by_cases h : 0 < X u₀ <;> simp [s, h]
  have hX_contAt : ContinuousAt X u₀ := hX_cont.continuousAt (hU.mem_nhds hu₀)
  have hev_pos : ∀ᶠ u in 𝓝 u₀, 0 < s * X u :=
    (continuousAt_const.mul hX_contAt).eventually (lt_mem_nhds hs_pos)
  have hA_at : ContDiffAt ℝ 2 A u₀ := hA.contDiffAt (hU.mem_nhds hu₀)
  have hB_at : ContDiffAt ℝ 2 B u₀ := hB.contDiffAt (hU.mem_nhds hu₀)
  have h1A_eq : ∀ u, (1 + A u) / 2 = X u ^ 2 := fun u ↦ by linarith [hsq u, hsub u]
  have h1A_pos : (1 + A u₀) / 2 ≠ 0 := by rw [h1A_eq]; exact pow_ne_zero 2 hX0
  have hsqrt_cd : ContDiffAt ℝ 2 (fun u ↦ s * Real.sqrt ((1 + A u) / 2)) u₀ :=
    contDiffAt_const.mul ((Real.contDiffAt_sqrt h1A_pos).comp u₀
      ((contDiffAt_const.add hA_at).div_const 2))
  have hX_ev : (fun u ↦ s * Real.sqrt ((1 + A u) / 2)) =ᶠ[𝓝 u₀] X := by
    filter_upwards [hev_pos] with u hu
    rw [h1A_eq u, Real.sqrt_sq_eq_abs]
    by_cases h : 0 < X u₀
    · simp only [s, h, ↓reduceIte, one_mul] at hu ⊢; exact abs_of_pos hu
    · simp only [s, h, ↓reduceIte, neg_one_mul] at hu ⊢; rw [abs_of_neg (by linarith)]; ring
  have hX_cd : ContDiffAt ℝ 2 X u₀ := hsqrt_cd.congr_of_eventuallyEq hX_ev.symm
  have hY_ev : (fun u ↦ B u / (2 * X u)) =ᶠ[𝓝 u₀] Y := by
    filter_upwards [hev_pos] with u hu
    have hXu_ne : X u ≠ 0 := fun h0 ↦ by simp [h0] at hu
    rw [← hprod u]; field_simp [hXu_ne]
  have hY_cd : ContDiffAt ℝ 2 Y u₀ :=
    (hB_at.div (contDiffAt_const.mul hX_cd) (mul_ne_zero two_ne_zero hX0)).congr_of_eventuallyEq
      hY_ev.symm
  exact ⟨hX_cd, hY_cd⟩

private lemma contDiffOn_coords_of_planarDoubleCircle_chart {U : Set Euc[1]}
    {V : Set (sphere (0 : Euc[2]) 1)} {φ : Euc[1] → sphere (0 : Euc[2]) 1}
    {ψ : sphere (0 : Euc[2]) 1 → Euc[1]}
    (hchart : IsC2ImmersionChart 1 planarDoubleCircle planarDoubleCircle U V φ ψ) :
    ContDiffOn ℝ 2 (fun u ↦ (φ u).1 0) U ∧ ContDiffOn ℝ 2 (fun u ↦ (φ u).1 1) U := by
  rw [isC2ImmersionChart_iff] at hchart
  have hU : IsOpen U := hchart.1
  have hφ_cont : ContinuousOn φ U := hchart.2.2.2.2.2.2.1
  have hf_cd : ContDiffOn ℝ 2 (planarDoubleCircle ∘ φ) U := hchart.2.2.2.2.2.2.2.2.1
  let X : Euc[1] → ℝ := fun u ↦ (φ u).1 0
  let Y : Euc[1] → ℝ := fun u ↦ (φ u).1 1
  let A : Euc[1] → ℝ := fun u ↦ (planarDoubleCircle (φ u)) 0
  let B : Euc[1] → ℝ := fun u ↦ (planarDoubleCircle (φ u)) 1
  have hX_cont : ContinuousOn X U :=
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).comp_continuousOn hφ_cont
  have hY_cont : ContinuousOn Y U :=
    ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).comp_continuousOn hφ_cont
  have hA_cd : ContDiffOn ℝ 2 A U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hf_cd
  have hB_cd : ContDiffOn ℝ 2 B U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hf_cd
  have hsq : ∀ u, X u ^ 2 + Y u ^ 2 = 1 := fun u ↦ by
    dsimp [X, Y]; rw [← norm_sq_euc2, mem_sphere_zero_iff_norm.mp (φ u).2, one_pow]
  have hsub : ∀ u, X u ^ 2 - Y u ^ 2 = A u := fun u ↦ rfl
  have hprod : ∀ u, 2 * X u * Y u = B u := fun u ↦ rfl
  have hat : ∀ u₀ ∈ U, ContDiffAt ℝ 2 X u₀ ∧ ContDiffAt ℝ 2 Y u₀ := fun u₀ hu₀ ↦ by
    by_cases hX0 : X u₀ ≠ 0
    · exact contDiffAt_pair_of_sq_sub_and_prod hU hu₀ hX_cont hA_cd hB_cd hsq hsub hprod hX0
    · push Not at hX0
      have hY0 : Y u₀ ≠ 0 := fun h0 ↦ by
        have h1 := hsq u₀; rw [hX0, h0] at h1; norm_num at h1
      have hswap := contDiffAt_pair_of_sq_sub_and_prod (X := Y) (Y := X)
        (A := fun u ↦ -A u) (B := B) hU hu₀ hY_cont hA_cd.neg hB_cd
        (fun u ↦ by linarith [hsq u]) (fun u ↦ by linarith [hsub u])
        (fun u ↦ by linear_combination hprod u) hY0
      exact ⟨hswap.2, hswap.1⟩
  exact ⟨fun u hu ↦ (hat u hu).1.contDiffWithinAt, fun u hu ↦ (hat u hu).2.contDiffWithinAt⟩

/-- On the planar double-covering immersion `(planarDoubleCircle, planarDoubleCircle) : S¹ → ℝ²`,
the first ambient coordinate function `ζ(x₀, x₁) = x₀` has intrinsic squared gradient
`|∇_{S¹} ζ|²(x₀, x₁) = x₁² / 4`. -/
theorem hasImmersionGradSq_planarDoubleCircle_coord_zero :
    HasImmersionGradSq 1 planarDoubleCircle planarDoubleCircle
      (fun p ↦ p.1 0) (fun p ↦ (p.1 1) ^ 2 / 4) := by
  rw [hasImmersionGradSq_iff]
  intro U V φ ψ hchart
  rcases contDiffOn_coords_of_planarDoubleCircle_chart hchart with ⟨hX_cd, hY_cd⟩
  rw [isC2ImmersionChart_iff] at hchart
  have hU : IsOpen U := hchart.1
  let X : Euc[1] → ℝ := fun u ↦ (φ u).1 0
  let Y : Euc[1] → ℝ := fun u ↦ (φ u).1 1
  refine ⟨hX_cd.of_le one_le_two, fun u hu ↦ ?_⟩
  have hX_diff : DifferentiableAt ℝ X u :=
    (hX_cd.contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num)
  have hY_diff : DifferentiableAt ℝ Y u :=
    (hY_cd.contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num)
  let X' : ℝ := fderiv ℝ X u e[(0 : Fin 1)]
  let Y' : ℝ := fderiv ℝ Y u e[(0 : Fin 1)]
  have hunit : X u ^ 2 + Y u ^ 2 = 1 := by
    dsimp [X, Y]; rw [← norm_sq_euc2, mem_sphere_zero_iff_norm.mp (φ u).2, one_pow]
  have horth_XY : X u * X' + Y u * Y' = 0 := by
    have hd_sum : HasFDerivAt (fun w ↦ X w ^ 2 + Y w ^ 2)
        (((2 : ℕ) • X u ^ 1) • fderiv ℝ X u + ((2 : ℕ) • Y u ^ 1) • fderiv ℝ Y u) u :=
      (hX_diff.hasFDerivAt.pow 2).add (hY_diff.hasFDerivAt.pow 2)
    have hconst : HasFDerivAt (fun _ : Euc[1] ↦ (1 : ℝ)) (0 : Euc[1] →L[ℝ] ℝ) u :=
      hasFDerivAt_const (1 : ℝ) u
    have heq_fn : (fun w ↦ X w ^ 2 + Y w ^ 2) = fun _ ↦ (1 : ℝ) := funext fun w ↦ by
      dsimp [X, Y]; rw [← norm_sq_euc2, mem_sphere_zero_iff_norm.mp (φ w).2, one_pow]
    have h0 := congrArg (fun M : Euc[1] →L[ℝ] ℝ ↦ M e[(0 : Fin 1)])
      (hd_sum.unique (heq_fn ▸ hconst))
    simp only [add_apply, smul_apply, zero_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      pow_one] at h0
    dsimp [X', Y']
    linarith
  have hf_eq : planarDoubleCircle ∘ φ =
      fun w ↦ (X w ^ 2 - Y w ^ 2) • e[(0 : Fin 2)] + (2 * X w * Y w) • e[(1 : Fin 2)] := by
    ext w i; fin_cases i <;> simp [X, Y]
  have hdf : HasFDerivAt (planarDoubleCircle ∘ φ)
      (((((2 : ℕ) • X u ^ 1) • fderiv ℝ X u -
          ((2 : ℕ) • Y u ^ 1) • fderiv ℝ Y u).smulRight e[(0 : Fin 2)]) +
        (((2 * X u) • fderiv ℝ Y u +
          Y u • ((2 : ℝ) • fderiv ℝ X u)).smulRight e[(1 : Fin 2)])) u := by
    rw [hf_eq]
    exact (((hX_diff.hasFDerivAt.pow 2).sub (hY_diff.hasFDerivAt.pow 2)).smul_const
      e[(0 : Fin 2)]).add
      (((hX_diff.hasFDerivAt.const_mul 2).fun_mul hY_diff.hasFDerivAt).smul_const e[(1 : Fin 2)])
  let L : Euc[1] →L[ℝ] Euc[2] := fderiv ℝ (planarDoubleCircle ∘ φ) u
  let w₀ : Euc[2] := L e[(0 : Fin 1)]
  have hw₀_coords : w₀ 0 = 2 * X u * X' - 2 * Y u * Y' ∧
      w₀ 1 = 2 * Y u * X' + 2 * X u * Y' := by
    dsimp [w₀, L, X', Y']
    rw [hdf.fderiv]
    constructor
    · simp
    · simp; ring
  have hw₀_norm_sq : ‖w₀‖ ^ 2 = 4 * (X' ^ 2 + Y' ^ 2) := by
    rw [norm_sq_euc2, hw₀_coords.1, hw₀_coords.2]
    linear_combination 4 * (X' ^ 2 + Y' ^ 2) * hunit
  have he0_ne : (e[(0 : Fin 1)] : Euc[1]) ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun z : Euc[1] ↦ z 0) h0; simp at h
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦
    he0_ne (hchart.2.2.2.2.2.2.2.2.2.2.1 u hu (by simpa [w₀, L] using h0))
  have hw₀_pos : 0 < ‖w₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw₀_ne)
  have hXY'_pos : 0 < X' ^ 2 + Y' ^ 2 := by linarith
  have hX'_sq : X' ^ 2 = Y u ^ 2 * (X' ^ 2 + Y' ^ 2) := by
    linear_combination -X' ^ 2 * hunit + (X u * X' - Y u * Y') * horth_XY
  refine ⟨(X' / ‖w₀‖ ^ 2) • e[(0 : Fin 1)], fun v ↦ ?_, ?_⟩
  · conv_rhs => rw [euc1_eq_smul v]
    conv_lhs => rw [euc1_eq_smul v]
    change inner ℝ (L ((X' / ‖w₀‖ ^ 2) • e[(0 : Fin 1)])) (L ((v 0) • e[(0 : Fin 1)])) =
      fderiv ℝ X u ((v 0) • e[(0 : Fin 1)])
    rw [map_smul, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
      show L e[(0 : Fin 1)] = w₀ from rfl, real_inner_self_eq_norm_sq, smul_eq_mul]
    change X' / ‖w₀‖ ^ 2 * (v 0 * ‖w₀‖ ^ 2) = v 0 * X'
    field_simp [hw₀_pos.ne']
  · change Y u ^ 2 / 4 = ‖L ((X' / ‖w₀‖ ^ 2) • e[(0 : Fin 1)])‖ ^ 2
    rw [map_smul, show L e[(0 : Fin 1)] = w₀ from rfl, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    have halg : (X' / ‖w₀‖ ^ 2) ^ 2 * ‖w₀‖ ^ 2 = X' ^ 2 / ‖w₀‖ ^ 2 := by
      field_simp [hw₀_pos.ne']
    rw [halg, hX'_sq, hw₀_norm_sq]
    field_simp [hXY'_pos.ne']

/-- **Volume-Preserving Instability of the Planar Double Circle (under standard Lean axioms)**: for
  every Borel
measure `μ` on the unit circle `S¹ = Metric.sphere (0 : ℝ²) 1`, the planar double-covering
immersion `(planarDoubleCircle, planarDoubleCircle)` with `H ≡ 1` and `|A|² ≡ 1` is **not**
volume-preserving stable (`IsVolumePreservingStableImmersion`). -/
theorem not_isVolumePreservingStableImmersion_planarDoubleCircle
    (μ : Measure (sphere (0 : Euc[2]) 1)) :
    ¬ IsVolumePreservingStableImmersion 1 planarDoubleCircle planarDoubleCircle
        (fun _ ↦ 1) (fun _ ↦ 1) μ := by
  intro hstab
  rw [isVolumePreservingStableImmersion_iff] at hstab
  rcases hstab with ⟨-, harea, hjac⟩
  let ζ : sphere (0 : Euc[2]) 1 → ℝ := fun p ↦ p.1 0
  let g2 : sphere (0 : Euc[2]) 1 → ℝ := fun p ↦ (p.1 1) ^ 2 / 4
  have hζ_cont : Continuous ζ := (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
  have hg2_cont : Continuous g2 :=
    (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).pow 2).div_const 4
  rcases integral_planarDoubleCircle_areaMeasure harea hζ_cont with ⟨hint_ζ, heq_ζ⟩
  rcases integral_planarDoubleCircle_areaMeasure harea hg2_cont with ⟨hint_g2, -⟩
  have hA2ζ_cont : Continuous (fun p : sphere (0 : Euc[2]) 1 ↦ (1 : ℝ) * (ζ p) ^ 2) :=
    continuous_const.fun_mul (hζ_cont.pow 2)
  rcases integral_planarDoubleCircle_areaMeasure harea hA2ζ_cont with ⟨hint_A2ζ, -⟩
  have hdiff_cont : Continuous (fun p : sphere (0 : Euc[2]) 1 ↦ g2 p - (1 : ℝ) * (ζ p) ^ 2) :=
    hg2_cont.sub hA2ζ_cont
  rcases integral_planarDoubleCircle_areaMeasure harea hdiff_cont with ⟨-, heq_diff⟩
  have hmean_zero : ∫ p, ζ p ∂μ = 0 := by
    rw [heq_ζ]
    have hcongr : (fun θ : ℝ ↦ 2 * ζ (angleToSphere θ)) = fun θ ↦ 2 * Real.cos θ := by
      ext θ; simp [ζ, angleToSphere, angleCurve]
    rw [hcongr]
    have hd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t ↦ 2 * Real.sin t) (2 * Real.cos θ) θ :=
      fun θ _ ↦ (Real.hasDerivAt_sin θ).const_mul 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul Real.continuous_cos).intervalIntegrable _ _)]
    simp [Real.sin_pi]
  have hnonneg := hjac ζ g2 hasImmersionGradSq_planarDoubleCircle_coord_zero
    hint_ζ hint_g2 hint_A2ζ hmean_zero
  have hval : ∫ p, (g2 p - 1 * (ζ p) ^ 2) ∂μ = -3 * Real.pi / 2 := by
    rw [heq_diff]
    let F : ℝ → ℝ := fun θ ↦ (-3 / 4) * θ - (5 / 8) * Real.sin (2 * θ)
    let f' : ℝ → ℝ := fun θ ↦ 2 * (g2 (angleToSphere θ) - 1 * (ζ (angleToSphere θ)) ^ 2)
    have hf'_eq : ∀ θ : ℝ, f' θ = -3 / 4 - (5 / 4) * Real.cos (2 * θ) := fun θ ↦ by
      have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have h2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
      change 2 * (angleCurve θ 1 ^ 2 / 4 - 1 * angleCurve θ 0 ^ 2) =
        -3 / 4 - (5 / 4) * Real.cos (2 * θ)
      rw [angleCurve_apply_one, angleCurve_apply_zero, h2]
      linarith [h1]
    have hd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt F (f' θ) θ := fun θ _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ (-3 / 4) * t) (-3 / 4) θ :=
        ((hasDerivAt_id θ).const_mul (-3 / 4)).congr_deriv (mul_one _)
      have hd2 : HasDerivAt (fun t : ℝ ↦ (5 / 8) * Real.sin (2 * t))
          ((5 / 4) * Real.cos (2 * θ)) θ := by
        have hsin := (Real.hasDerivAt_sin (2 * θ)).comp θ
          (((hasDerivAt_id θ).const_mul 2).congr_deriv (mul_one _))
        exact (hsin.const_mul (5 / 8)).congr_deriv (by ring)
      exact (hd1.sub hd2).congr_deriv (hf'_eq θ).symm
    have hint_f' : IntervalIntegrable f' volume (-Real.pi) Real.pi :=
      (continuous_const.mul ((hg2_cont.comp continuous_angleToSphere).sub
        (continuous_const.mul ((hζ_cont.comp continuous_angleToSphere).pow 2)))).intervalIntegrable
        (-Real.pi) Real.pi
    change ∫ θ in (-Real.pi)..Real.pi, f' θ = -3 * Real.pi / 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_f']
    have hs2π : Real.sin (2 * Real.pi) = 0 := by simp
    have hs_neg : Real.sin (2 * (-Real.pi)) = 0 := by
      rw [show 2 * (-Real.pi) = -(2 * Real.pi) by ring, Real.sin_neg, hs2π, neg_zero]
    dsimp [F]
    rw [hs2π, hs_neg]
    ring
  rw [hval] at hnonneg
  linarith [Real.pi_pos]

/-- Sharpness (under standard Lean axioms) of simple connectivity in dimension `1`: `S¹` is compact,
  connected, and
Hausdorff (but not simply connected), and `(planarDoubleCircle, planarDoubleCircle)` has constant
mean curvature `1` and spherical image `Metric.sphere (0 : ℝ²) 1`, yet fails to be an injective
embedded sphere image. -/
theorem not_hopf_without_simplyConnected_dim_one :
    CompactSpace (sphere (0 : Euc[2]) 1) ∧ ConnectedSpace (sphere (0 : Euc[2]) 1) ∧
      T2Space (sphere (0 : Euc[2]) 1) ∧ ¬ SimplyConnectedSpace (sphere (0 : Euc[2]) 1) ∧
      HasImmersionMeanCurvature 1 planarDoubleCircle planarDoubleCircle (fun _ ↦ 1) ∧
      Set.range planarDoubleCircle = sphere (0 : Euc[2]) 1 ∧
      ¬ IsEmbeddedSphereImage planarDoubleCircle :=
  ⟨isCompact_iff_compactSpace.mp (isCompact_sphere 0 1), connectedSpace_unitCircle, inferInstance,
    not_simplyConnectedSpace_unitCircle, hasImmersionMeanCurvature_planarDoubleCircle,
    range_planarDoubleCircle, not_isEmbeddedSphereImage_planarDoubleCircle⟩

/-- Sharpness (under standard Lean axioms) of compactness in Barbosa–do Carmo rigidity: for every
  `n`, the flat
coordinate hyperplane `ℝ^n → ℝ^{n+1}` is Hausdorff, connected, and volume-preserving stable with
constant mean curvature `0`, yet its image is unbounded and hence not a Euclidean sphere. -/
theorem not_barbosa_do_carmo_without_compact (n : ℕ) :
    T2Space Euc[n] ∧ ConnectedSpace Euc[n] ∧
      IsVolumePreservingStableImmersion n
        (fun x : Euc[n] ↦ (WithLp.toLp 2 (Fin.cons (0 : ℝ) x.ofLp) : Euc[n + 1]))
        (fun _ ↦ e[0]) (fun _ ↦ 0) (fun _ ↦ 0) volume ∧
      ¬ IsEmbeddedSphereImage
        (fun x : Euc[n] ↦ (WithLp.toLp 2 (Fin.cons (0 : ℝ) x.ofLp) : Euc[n + 1])) := by
  refine ⟨inferInstance, inferInstance, isVolumePreservingStableImmersion_hyperplane n, ?_⟩
  rintro ⟨_, c, r, hr, hrange⟩
  by_cases hn : n = 0
  · subst hn
    have hpPos : c + r • e[(0 : Fin 1)] ∈ sphere c r := by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr]; simp [PiLp.norm_single]
    have hpNeg : c - r • e[(0 : Fin 1)] ∈ sphere c r := by
      rw [mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr]; simp [PiLp.norm_single]
    rw [← hrange] at hpPos hpNeg
    rcases hpPos with ⟨x₁, hx₁⟩; rcases hpNeg with ⟨x₂, hx₂⟩
    rw [Subsingleton.elim x₁ x₂, hx₂] at hx₁
    have h0 := congrArg (fun z : Euc[1] ↦ z 0) hx₁; simp at h0; linarith
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let R : ℝ := ‖c‖ + r + 1
    let x : Euc[n] := R • e[⟨0, hn_pos⟩]
    let y : Euc[n + 1] := WithLp.toLp 2 (Fin.cons (0 : ℝ) x.ofLp)
    have hy_mem : y ∈ sphere c r := hrange ▸ ⟨x, rfl⟩
    have hy_norm : ‖y‖ ≥ R := by
      have hsq : R ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        let j : Fin n := ⟨0, hn_pos⟩
        have hle := Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ ‖y i‖ ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j.succ)
        have hyj : y j.succ = x j := by simp [y]
        have hy1 : ‖y j.succ‖ ^ 2 = R ^ 2 := by rw [hyj]; simp [x, j, Real.norm_eq_abs, sq_abs]
        linarith
      nlinarith [norm_nonneg y, norm_nonneg c]
    have hdist : ‖y‖ ≤ ‖c‖ + r := by
      calc ‖y‖ = ‖(y - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
        _ = ‖c‖ + r := by rw [mem_sphere_iff_norm.mp hy_mem, add_comm]
    linarith

/-! ### Section 3: Wente's Torus, Barbosa–do Carmo Rigidity, and Hopf's Theorem -/

/-- **Wente's Immersed Constant-Mean-Curvature Torus** (Wente 1986, *Pacific J. Math.* 121,
193–243): there exists a `C^2` oriented immersion `(ι, N)` of the two-torus `Torus2 = S¹ × S¹`
into `ℝ³` with constant unnormalized mean curvature `H ≡ 1` whose image is not a round Euclidean
sphere. -/
theorem wente_immersed_torus :
    ∃ (ι N : Torus2 → Euc[3]),
      HasImmersionMeanCurvature 2 ι N (fun _ ↦ 1) ∧ ¬ IsSphere (Set.range ι) :=
  PaperLib.MinimalSurface.wente_immersed_torus_core

/-- **Hopf's Theorem for Simply Connected Surfaces** (Hopf 1951, *Math. Nachr.* 4, 232–249):
every `C^2` oriented constant-mean-curvature immersion `(ι, N) : M → ℝ³` of a compact, Hausdorff,
simply connected topological space `M` is an injective embedding onto a round Euclidean sphere. -/
megatheorem hopf_simply_connected {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [SimplyConnectedSpace M] {ι N : M → Euc[3]} {H : M → ℝ}
    (hH : HasImmersionMeanCurvature 2 ι N H) (hconst : ∃ c : ℝ, ∀ p : M, H p = c) :
    IsEmbeddedSphereImage ι

/-- **Barbosa–do Carmo Rigidity of Stable Constant-Mean-Curvature Immersions** (Barbosa–do Carmo
1984, *Math. Z.* 185, 339–350): for `n ≥ 1`, every volume-preserving stable `C^2` oriented
constant-mean-curvature immersion `(ι, N) : M → ℝ^{n+1}` of a compact, connected, Hausdorff space
`M` is an injective embedding onto a round Euclidean sphere. -/
theorem barbosa_do_carmo_stable {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] {ι N : M → Euc[n + 1]} {H A2 : M → ℝ} {μ : Measure M}
    (hstab : IsVolumePreservingStableImmersion n ι N H A2 μ)
    (hconst : ∃ c : ℝ, ∀ p : M, H p = c) :
    IsEmbeddedSphereImage ι :=
  isEmbeddedSphereImage_of_isVolumePreservingStableImmersion hn hstab hconst

/-! ### Section 4: Consequences and `@[megatheorem_corollary]` Deductions -/

/-- Wente's immersed constant-mean-curvature torus is in particular not an injective embedded
Euclidean sphere image. -/
theorem wente_immersed_torus_not_isEmbeddedSphereImage :
    ∃ (ι N : Torus2 → Euc[3]),
      HasImmersionMeanCurvature 2 ι N (fun _ ↦ 1) ∧ ¬ IsEmbeddedSphereImage ι := by
  rcases wente_immersed_torus with ⟨ι, N, hH, hnotS⟩
  exact ⟨ι, N, hH, fun hE ↦ hnotS hE.2⟩

/-- Negative resolution of Hopf's question in dimension `2` (`¬ HopfQuestionFor 2`), deduced from
Wente's immersed constant-mean-curvature torus. -/
theorem not_hopfQuestionFor_two : ¬ HopfQuestionFor 2 := by
  intro hHopf
  rcases wente_immersed_torus with ⟨ι, N, hH, hnotS⟩
  exact hnotS (hHopf Torus2 ι N (fun _ ↦ 1) hH ⟨1, one_ne_zero, fun _ ↦ rfl⟩).2

/-- Injectivity of any `C^2` oriented constant-mean-curvature immersion of a compact, Hausdorff,
simply connected surface into `ℝ³`. -/
@[megatheorem_corollary]
theorem hopf_simply_connected_injective {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [SimplyConnectedSpace M] {ι N : M → Euc[3]} {H : M → ℝ}
    (hH : HasImmersionMeanCurvature 2 ι N H) (hconst : ∃ c : ℝ, ∀ p : M, H p = c) :
    Function.Injective ι :=
  (hopf_simply_connected hH hconst).1

/-- Spherical-range consequence of Hopf's theorem: the image of any `C^2` oriented
constant-mean-curvature immersion of a compact, Hausdorff, simply connected surface into `ℝ³` is
a round Euclidean sphere. -/
@[megatheorem_corollary]
theorem hopf_simply_connected_isSphere_range {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [SimplyConnectedSpace M] {ι N : M → Euc[3]} {H : M → ℝ}
    (hH : HasImmersionMeanCurvature 2 ι N H) (hconst : ∃ c : ℝ, ∀ p : M, H p = c) :
    IsSphere (Set.range ι) :=
  (hopf_simply_connected hH hconst).2

/-- Injectivity of any volume-preserving stable `C^2` oriented constant-mean-curvature immersion
of a compact, connected, Hausdorff space into `ℝ^{n+1}` (`n ≥ 1`). -/
theorem barbosa_do_carmo_stable_injective {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] {ι N : M → Euc[n + 1]} {H A2 : M → ℝ} {μ : Measure M}
    (hstab : IsVolumePreservingStableImmersion n ι N H A2 μ)
    (hconst : ∃ c : ℝ, ∀ p : M, H p = c) :
    Function.Injective ι :=
  (barbosa_do_carmo_stable hn hstab hconst).1

/-- Spherical-range consequence of Barbosa–do Carmo rigidity: for `n ≥ 1`, the image of any
volume-preserving stable `C^2` oriented constant-mean-curvature immersion of a compact, connected,
Hausdorff space into `ℝ^{n+1}` is a round Euclidean sphere. -/
theorem barbosa_do_carmo_stable_isSphere_range {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] {ι N : M → Euc[n + 1]} {H A2 : M → ℝ} {μ : Measure M}
    (hstab : IsVolumePreservingStableImmersion n ι N H A2 μ)
    (hconst : ∃ c : ℝ, ∀ p : M, H p = c) :
    IsSphere (Set.range ι) :=
  (barbosa_do_carmo_stable hn hstab hconst).2

/-- Combining Wente's theorem with Barbosa–do Carmo rigidity yields a `C^2` oriented immersion of
`Torus2` into `ℝ³` with constant mean curvature `1` that is volume-preserving unstable for every
squared second fundamental form function `A2` and Borel measure `μ`. -/
theorem wente_immersed_torus_not_volumePreservingStable :
    ∃ (ι N : Torus2 → Euc[3]), HasImmersionMeanCurvature 2 ι N (fun _ ↦ 1) ∧
      ∀ (A2 : Torus2 → ℝ) (μ : Measure Torus2),
        ¬ IsVolumePreservingStableImmersion 2 ι N (fun _ ↦ 1) A2 μ := by
  rcases wente_immersed_torus with ⟨ι, N, hH, hnotS⟩
  exact ⟨ι, N, hH, fun A2 μ hstab ↦
    hnotS (barbosa_do_carmo_stable_isSphere_range (by omega) hstab ⟨1, fun _ ↦ rfl⟩)⟩

end PaperLib.HypersurfaceRigidity
