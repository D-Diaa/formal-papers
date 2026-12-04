module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_9.Defs
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Locally Euclidean Topological Spaces and Topological Groups

This module defines `TopologicalSpace.IsLocallyEuclideanOfDim` and
`TopologicalSpace.IsLocallyEuclidean` for arbitrary topological spaces, proves their basic
characterizations (via open neighborhoods homeomorphic to $\mathbb{R}^d$, `ChartedSpace`,
homeomorphism invariance, local connectedness, identity-neighborhood criteria, and open-subgroup
transfer), and establishes locally Euclidean instances for Euclidean spaces, unit tori, discrete
spaces, finite products, and canonical model elementary abelian Lie groups.

## Main declarations

* `TopologicalSpace.IsLocallyEuclideanOfDim`, `TopologicalSpace.isLocallyEuclideanOfDim_def`,
  `TopologicalSpace.isLocallyEuclideanOfDim_iff`: predicate asserting that every point admits an
  open neighborhood homeomorphic to an open subset of $\mathbb{R}^d$.
* `TopologicalSpace.IsLocallyEuclidean`, `TopologicalSpace.isLocallyEuclidean_def`,
  `TopologicalSpace.isLocallyEuclidean_iff`: existential dimension form of local Euclideanity.
* `Homeomorph.metricBallUniv`, `Homeomorph.metricBallUniv_apply`,
  `Homeomorph.metricBallUniv_symm_apply`: radial homeomorphism `Metric.ball c r ≃ₜ E` from any
  nonempty open metric ball in a real normed space onto the ambient space.
* `TopologicalSpace.isLocallyEuclideanOfDim_iff_homeomorph_euclideanSpace`,
  `TopologicalSpace.isLocallyEuclideanOfDim_iff_nonempty_chartedSpace`: characterizations via
  open neighborhoods homeomorphic to $\mathbb{R}^d$ and via
  `ChartedSpace (EuclideanSpace ℝ (Fin d))`.
* `TopologicalSpace.IsLocallyEuclideanOfDim.of_homeomorph`,
  `TopologicalSpace.isLocallyEuclideanOfDim_congr`,
  `TopologicalSpace.IsLocallyEuclidean.of_homeomorph`,
  `TopologicalSpace.isLocallyEuclidean_congr`: homeomorphism invariance.
* `TopologicalSpace.IsLocallyEuclideanOfDim.locallyConnectedSpace`,
  `TopologicalSpace.IsLocallyEuclidean.locallyConnectedSpace`: local connectedness of locally
  Euclidean spaces.
* `TopologicalGroup.isLocallyEuclideanOfDim_iff_nhds_one`,
  `TopologicalGroup.IsLocallyEuclideanOfDim.openSubgroup`,
  `TopologicalGroup.IsLocallyEuclideanOfDim.of_openSubgroup`,
  `TopologicalGroup.IsLocallyEuclidean.openSubgroup`,
  `TopologicalGroup.IsLocallyEuclidean.of_openSubgroup`: neighborhood-of-identity and open-subgroup
  criteria for topological groups.
* `TopologicalSpace.isLocallyEuclideanOfDim_euclideanSpace`,
  `TopologicalSpace.isLocallyEuclideanOfDim_unitAddTorus`,
  `TopologicalSpace.isLocallyEuclideanOfDim_of_discreteTopology`,
  `TopologicalSpace.isLocallyEuclidean_of_discreteTopology`,
  `TopologicalSpace.IsLocallyEuclideanOfDim.prod`,
  `TopologicalSpace.IsLocallyEuclideanOfDim.prod_discrete`,
  `TopologicalSpace.IsLocallyEuclidean.prod`,
  `TopologicalSpace.IsLocallyEuclidean.prod_discrete`,
  `SchwartzBruhat.isLocallyEuclidean_multiplicative_elementaryAbelianGroup`: model instances and
  concrete non-vacuity and sharpness witnesses (`TopologicalSpace.isLocallyEuclidean_circle`,
  `TopologicalSpace.not_isLocallyEuclideanOfDim_zero_real`).
-/

public section

noncomputable section

open Filter Function Set TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise Topology

/-! ### Section 1: Locally Euclidean Definitions and Radial Ball Homeomorphism -/

namespace TopologicalSpace

/-- A topological space $X$ is **locally Euclidean of dimension $d$** if every point $x \in X$
admits an open neighborhood homeomorphic to an open subset of $\mathbb{R}^d$. -/
@[expose] def IsLocallyEuclideanOfDim (d : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ (U : Set X) (V : Set (EuclideanSpace ℝ (Fin d))),
    IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V)

/-- Definitional characterization of `IsLocallyEuclideanOfDim`. -/
lemma isLocallyEuclideanOfDim_def (d : ℕ) (X : Type*) [TopologicalSpace X] :
    IsLocallyEuclideanOfDim d X =
      (∀ x : X, ∃ (U : Set X) (V : Set (EuclideanSpace ℝ (Fin d))),
        IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V)) :=
  rfl

@[simp, grind =]
theorem isLocallyEuclideanOfDim_iff (d : ℕ) (X : Type*) [TopologicalSpace X] :
    IsLocallyEuclideanOfDim d X ↔
      ∀ x : X, ∃ (U : Set X) (V : Set (EuclideanSpace ℝ (Fin d))),
        IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V) :=
  Iff.rfl

/-- A topological space $X$ is **locally Euclidean** if it is locally Euclidean of dimension $d$
for some $d \in \mathbb{N}$. -/
@[expose] def IsLocallyEuclidean (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ d : ℕ, IsLocallyEuclideanOfDim d X

/-- Definitional characterization of `IsLocallyEuclidean`. -/
lemma isLocallyEuclidean_def (X : Type*) [TopologicalSpace X] :
    IsLocallyEuclidean X = ∃ d : ℕ, IsLocallyEuclideanOfDim d X :=
  rfl

@[simp, grind =]
theorem isLocallyEuclidean_iff (X : Type*) [TopologicalSpace X] :
    IsLocallyEuclidean X ↔ ∃ d : ℕ, IsLocallyEuclideanOfDim d X :=
  Iff.rfl

end TopologicalSpace

namespace Homeomorph

/-- Radial homeomorphism `Metric.ball c r ≃ₜ E` from the open metric ball of radius `r > 0`
centered at `c` in a real normed space `E` onto `E`, given by
`v ↦ (r - ‖v - c‖)⁻¹ • (v - c)` with inverse `w ↦ c + (r / (1 + ‖w‖)) • w`. -/
@[expose] def metricBallUniv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) {r : ℝ} (hr : 0 < r) : Metric.ball c r ≃ₜ E where
  toFun v := (r - ‖v.1 - c‖)⁻¹ • (v.1 - c)
  invFun w := ⟨c + (r / (1 + ‖w‖)) • w, by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr (by positivity))]
    have h1 : 0 < 1 + ‖w‖ := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ h1]
    nlinarith [norm_nonneg w]⟩
  left_inv v := by
    apply Subtype.ext
    dsimp only
    have hv : ‖v.1 - c‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp v.2
    have hpos : 0 < r - ‖v.1 - c‖ := sub_pos.mpr hv
    have hnorm : ‖(r - ‖v.1 - c‖)⁻¹ • (v.1 - c)‖ = (r - ‖v.1 - c‖)⁻¹ * ‖v.1 - c‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    have hdenom : 1 + (r - ‖v.1 - c‖)⁻¹ * ‖v.1 - c‖ = r / (r - ‖v.1 - c‖) := by
      field_simp [hpos.ne']; ring
    have hcoeff : r / (1 + ‖(r - ‖v.1 - c‖)⁻¹ • (v.1 - c)‖) = r - ‖v.1 - c‖ := by
      rw [hnorm, hdenom]; field_simp [hr.ne', hpos.ne']
    rw [hcoeff, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]
  right_inv w := by
    dsimp only
    have h1 : 0 < 1 + ‖w‖ := by positivity
    have hdiv_pos : 0 < r / (1 + ‖w‖) := div_pos hr h1
    have hnorm : ‖(r / (1 + ‖w‖)) • w‖ = (r / (1 + ‖w‖)) * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdiv_pos]
    have hrad : r - ‖(r / (1 + ‖w‖)) • w‖ = r / (1 + ‖w‖) := by
      rw [hnorm]; field_simp [h1.ne']; ring
    rw [add_sub_cancel_left, hrad, smul_smul, inv_mul_cancel₀ hdiv_pos.ne', one_smul]
  continuous_toFun := by
    refine Continuous.smul ?_ (continuous_subtype_val.sub continuous_const)
    refine Continuous.inv₀
      (continuous_const.sub (continuous_subtype_val.sub continuous_const).norm) fun v ↦ ?_
    exact (sub_pos.mpr (by rw [← dist_eq_norm]; exact Metric.mem_ball.mp v.2)).ne'
  continuous_invFun := Continuous.subtype_mk
    (continuous_const.add (Continuous.smul
      (continuous_const.div (continuous_const.add continuous_norm)
        (fun w ↦ (by positivity : (0 : ℝ) < 1 + ‖w‖).ne'))
      continuous_id)) _

@[simp, grind =]
theorem metricBallUniv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) {r : ℝ} (hr : 0 < r) (v : Metric.ball c r) :
    metricBallUniv c hr v = (r - ‖v.1 - c‖)⁻¹ • (v.1 - c) :=
  rfl

@[simp, grind =]
theorem metricBallUniv_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) {r : ℝ} (hr : 0 < r) (w : E) :
    ((metricBallUniv c hr).symm w : E) = c + (r / (1 + ‖w‖)) • w :=
  rfl

end Homeomorph

/-! ### Section 2: General Space Characterizations and Local Connectedness -/

private def homeomorphMultiplicative (X : Type*) [TopologicalSpace X] : Multiplicative X ≃ₜ X where
  toFun := Multiplicative.toAdd
  invFun := Multiplicative.ofAdd
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_toAdd
  continuous_invFun := continuous_ofAdd

namespace TopologicalSpace

private def homeomorphSetImage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (s : Set X) : s ≃ₜ (e '' s : Set Y) :=
  have hinv : ∀ y : (e '' s : Set Y), e.symm y.1 ∈ s := fun y ↦ by
    rcases y.2 with ⟨x, hx, hxy⟩; simpa [← hxy] using hx
  { toFun x := ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
    invFun y := ⟨e.symm y.1, hinv y⟩
    left_inv x := Subtype.ext (e.symm_apply_apply x.1)
    right_inv y := Subtype.ext (e.apply_symm_apply y.1)
    continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk hinv }

private def homeomorphSubtypeSubset {X : Type*} [TopologicalSpace X] {U W : Set X}
    (hWU : W ⊆ U) : (Subtype.val ⁻¹' W : Set U) ≃ₜ W where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, hWU y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private def homeomorphSubtypeImage {X : Type*} [TopologicalSpace X] {U : Set X}
    (W : Set U) : W ≃ₜ (((↑) : U → X) '' W : Set X) :=
  have hmem : ∀ z : (((↑) : U → X) '' W : Set X), z.1 ∈ U := fun z ↦ by
    rcases z.2 with ⟨u, _, huz⟩; exact huz ▸ u.2
  { toFun w := ⟨w.1.1, ⟨w.1, w.2, rfl⟩⟩
    invFun z := ⟨⟨z.1, hmem z⟩, by
      rcases z.2 with ⟨u, hu, huz⟩
      exact (Subtype.ext huz.symm : (⟨z.1, hmem z⟩ : U) = u) ▸ hu⟩
    left_inv _ := Subtype.ext (Subtype.ext rfl)
    right_inv _ := Subtype.ext rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk hmem).subtype_mk _ }

private def homeomorphSetUnivPi {ι : Type*} {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    (S : ∀ i, Set (Y i)) : (Set.pi Set.univ S) ≃ₜ (∀ i, S i) where
  toFun u i := ⟨u.1 i, u.2 i trivial⟩
  invFun v := ⟨fun i ↦ (v i).1, fun i _ ↦ (v i).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ ↦ Subtype.ext rfl
  continuous_toFun := continuous_pi fun i ↦
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_pi fun i ↦
    continuous_subtype_val.comp (continuous_apply i)).subtype_mk _

/-- A topological space is locally Euclidean of dimension `d` if and only if every point admits
an open neighborhood homeomorphic to the entire space `EuclideanSpace ℝ (Fin d)`. -/
theorem isLocallyEuclideanOfDim_iff_homeomorph_euclideanSpace (d : ℕ) (X : Type*)
    [TopologicalSpace X] :
    IsLocallyEuclideanOfDim d X ↔
      ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin d)) := by
  constructor
  · intro hX x
    obtain ⟨U, V, hU, hxU, hV, ⟨φ⟩⟩ := hX x
    let y : V := φ ⟨x, hxU⟩
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hV y.1 y.2
    let BV : Set V := ((↑) : V → EuclideanSpace ℝ (Fin d)) ⁻¹' Metric.ball y.1 r
    let W₀ : Set U := φ ⁻¹' BV
    have hW₀_inv : ∀ b : BV, φ.symm b.1 ∈ W₀ := fun b ↦ by
      change φ (φ.symm b.1) ∈ BV; rw [φ.apply_symm_apply]; exact b.2
    let eW₀ : W₀ ≃ₜ BV :=
      { toFun u := ⟨φ u.1, u.2⟩
        invFun b := ⟨φ.symm b.1, hW₀_inv b⟩
        left_inv u := Subtype.ext (φ.symm_apply_apply u.1)
        right_inv b := Subtype.ext (φ.apply_symm_apply b.1)
        continuous_toFun := (φ.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (φ.symm.continuous.comp continuous_subtype_val).subtype_mk hW₀_inv }
    exact ⟨((↑) : U → X) '' W₀,
      hU.isOpenMap_subtype_val W₀ ((Metric.isOpen_ball.preimage continuous_subtype_val).preimage
        φ.continuous),
      ⟨⟨x, hxU⟩, by change y.1 ∈ Metric.ball y.1 r; exact Metric.mem_ball_self hr, rfl⟩,
      ⟨(homeomorphSubtypeImage W₀).symm.trans
        (eW₀.trans ((homeomorphSubtypeSubset hr_sub).trans (Homeomorph.metricBallUniv y.1 hr)))⟩⟩
  · intro hX x
    obtain ⟨U, hU, hxU, ⟨φ⟩⟩ := hX x
    exact ⟨U, Set.univ, hU, hxU, isOpen_univ, ⟨φ.trans (Homeomorph.Set.univ _).symm⟩⟩

/-- A topological space is locally Euclidean of dimension `d` if and only if it admits a
`ChartedSpace (EuclideanSpace ℝ (Fin d))` structure. -/
theorem isLocallyEuclideanOfDim_iff_nonempty_chartedSpace (d : ℕ) (X : Type*)
    [TopologicalSpace X] :
    IsLocallyEuclideanOfDim d X ↔ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) X) := by
  constructor
  · intro hX
    rw [isLocallyEuclideanOfDim_iff_homeomorph_euclideanSpace] at hX
    choose U hU hxU hne using hX
    let chart : X → OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin d)) := fun x ↦
      (hne x).some.toOpenPartialHomeomorph.lift_openEmbedding (hU x).isOpenEmbedding_subtypeVal
    refine ⟨{
      atlas := Set.range chart
      chartAt := chart
      mem_chart_source := fun x ↦ by
        dsimp only [chart]
        rw [OpenPartialHomeomorph.lift_openEmbedding_source,
          Homeomorph.toOpenPartialHomeomorph_source, Set.image_univ, Subtype.range_coe_subtype,
          Set.ofPred_mem_eq]
        exact hxU x
      chart_mem_atlas := fun x ↦ ⟨x, rfl⟩
    }⟩
  · rintro ⟨cs⟩ x
    let c := cs.chartAt x
    exact ⟨c.source, c.target, c.open_source, cs.mem_chart_source x, c.open_target,
      ⟨c.toHomeomorphSourceTarget⟩⟩

/-- Transporting `IsLocallyEuclideanOfDim d` along a homeomorphism `e : X ≃ₜ Y`. -/
theorem IsLocallyEuclideanOfDim.of_homeomorph {d : ℕ} {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (hX : IsLocallyEuclideanOfDim d X) :
    IsLocallyEuclideanOfDim d Y := by
  intro y
  obtain ⟨U, V, hU, hxU, hV, ⟨φ⟩⟩ := hX (e.symm y)
  refine ⟨e '' U, V, e.isOpenMap U hU, ⟨e.symm y, hxU, e.apply_symm_apply y⟩, hV,
    ⟨(homeomorphSetImage e U).symm.trans φ⟩⟩

/-- Invariance of `IsLocallyEuclideanOfDim d` under homeomorphisms. -/
theorem isLocallyEuclideanOfDim_congr {d : ℕ} {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsLocallyEuclideanOfDim d X ↔ IsLocallyEuclideanOfDim d Y :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

/-- Transporting `IsLocallyEuclidean` along a homeomorphism `e : X ≃ₜ Y`. -/
theorem IsLocallyEuclidean.of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (hX : IsLocallyEuclidean X) :
    IsLocallyEuclidean Y := by
  obtain ⟨d, hd⟩ := hX
  exact ⟨d, hd.of_homeomorph e⟩

/-- Invariance of `IsLocallyEuclidean` under homeomorphisms. -/
theorem isLocallyEuclidean_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    IsLocallyEuclidean X ↔ IsLocallyEuclidean Y :=
  exists_congr fun _ ↦ isLocallyEuclideanOfDim_congr e

/-- Every space that is locally Euclidean of dimension `d` is locally connected. -/
theorem IsLocallyEuclideanOfDim.locallyConnectedSpace {d : ℕ} {X : Type*} [TopologicalSpace X]
    (hX : IsLocallyEuclideanOfDim d X) : LocallyConnectedSpace X := by
  obtain ⟨cs⟩ := (isLocallyEuclideanOfDim_iff_nonempty_chartedSpace d X).mp hX
  exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin d)) X

/-- Every locally Euclidean space is locally connected. -/
theorem IsLocallyEuclidean.locallyConnectedSpace {X : Type*} [TopologicalSpace X]
    (hX : IsLocallyEuclidean X) : LocallyConnectedSpace X := by
  obtain ⟨d, hd⟩ := hX
  exact IsLocallyEuclideanOfDim.locallyConnectedSpace hd

private theorem isLocallyEuclideanOfDim_opens {d : ℕ} {X : Type*} [TopologicalSpace X]
    (hX : IsLocallyEuclideanOfDim d X) (U : TopologicalSpace.Opens X) :
    IsLocallyEuclideanOfDim d U := by
  intro x
  obtain ⟨W, V, hW, hxW, hV, ⟨φ⟩⟩ := hX x.1
  let WU : Set W := ((↑) : W → X) ⁻¹' (W ∩ (U : Set X))
  let U' : Set U := ((↑) : U → X) ⁻¹' (W ∩ (U : Set X))
  let eU'_WU : U' ≃ₜ WU :=
    { toFun z := ⟨⟨z.1.1, z.2.1⟩, z.2⟩
      invFun w := ⟨⟨w.1.1, w.2.2⟩, w.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  exact ⟨U', ((↑) : V → EuclideanSpace ℝ (Fin d)) '' (φ '' WU),
    (hW.inter U.isOpen).preimage continuous_subtype_val, ⟨hxW, x.2⟩,
    hV.isOpenMap_subtype_val (φ '' WU)
      (φ.isOpenMap WU ((hW.inter U.isOpen).preimage continuous_subtype_val)),
    ⟨eU'_WU.trans ((homeomorphSetImage φ WU).trans (homeomorphSubtypeImage (φ '' WU)))⟩⟩

end TopologicalSpace

/-! ### Section 3: Topological Group Criteria and Model Instances -/

namespace TopologicalGroup

open TopologicalSpace

/-- A topological group is locally Euclidean of dimension `d` if and only if the identity element
admits an open neighborhood homeomorphic to an open subset of `EuclideanSpace ℝ (Fin d)`. -/
theorem isLocallyEuclideanOfDim_iff_nhds_one {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    IsLocallyEuclideanOfDim d G ↔
      ∃ (U : Set G) (V : Set (EuclideanSpace ℝ (Fin d))),
        IsOpen U ∧ (1 : G) ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  refine ⟨fun hG ↦ hG 1, fun ⟨U, V, hU, h1U, hV, ⟨φ⟩⟩ g ↦ ?_⟩
  let Lg : G ≃ₜ G := Homeomorph.mulLeft g
  exact ⟨Lg '' U, V, Lg.isOpenMap U hU, ⟨1, h1U, mul_one g⟩, hV,
    ⟨(homeomorphSetImage Lg U).symm.trans φ⟩⟩

/-- Every open subgroup of a locally Euclidean topological group of dimension `d` is locally
Euclidean of dimension `d`. -/
theorem IsLocallyEuclideanOfDim.openSubgroup {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsLocallyEuclideanOfDim d G) (U : OpenSubgroup G) :
    IsLocallyEuclideanOfDim d U :=
  (TopologicalSpace.isLocallyEuclideanOfDim_opens hG ⟨(U : Set G), U.isOpen⟩).of_homeomorph
    (openSubgroupToOpensHomeomorph U).symm

/-- A topological group containing an open subgroup that is locally Euclidean of dimension `d` is
itself locally Euclidean of dimension `d`. -/
theorem IsLocallyEuclideanOfDim.of_openSubgroup {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : OpenSubgroup G} (hU : IsLocallyEuclideanOfDim d U) :
    IsLocallyEuclideanOfDim d G := by
  rw [isLocallyEuclideanOfDim_iff_nhds_one]
  obtain ⟨W, V, hW, h1W, hV, ⟨φ⟩⟩ := hU 1
  exact ⟨((↑) : U → G) '' W, V, U.isOpen.isOpenMap_subtype_val W hW, ⟨1, h1W, rfl⟩, hV,
    ⟨(homeomorphSubtypeImage W).symm.trans φ⟩⟩

/-- Every open subgroup of a locally Euclidean topological group is locally Euclidean. -/
theorem IsLocallyEuclidean.openSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsLocallyEuclidean G) (U : OpenSubgroup G) :
    IsLocallyEuclidean U := by
  rcases hG with ⟨d, hd⟩
  exact ⟨d, IsLocallyEuclideanOfDim.openSubgroup hd U⟩

/-- A topological group containing an open subgroup that is locally Euclidean is itself locally
Euclidean. -/
theorem IsLocallyEuclidean.of_openSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : OpenSubgroup G} (hU : IsLocallyEuclidean U) :
    IsLocallyEuclidean G := by
  rcases hU with ⟨d, hd⟩
  exact ⟨d, IsLocallyEuclideanOfDim.of_openSubgroup hd⟩

end TopologicalGroup

namespace TopologicalSpace

/-- `EuclideanSpace ℝ (Fin d)` is locally Euclidean of dimension `d`. -/
theorem isLocallyEuclideanOfDim_euclideanSpace (d : ℕ) :
    IsLocallyEuclideanOfDim d (EuclideanSpace ℝ (Fin d)) := fun x ↦
  ⟨Set.univ, Set.univ, isOpen_univ, Set.mem_univ x, isOpen_univ, ⟨Homeomorph.refl _⟩⟩

/-- The `n`-dimensional unit additive torus `UnitAddTorus (Fin n)` is locally Euclidean of
dimension `n`. -/
theorem isLocallyEuclideanOfDim_unitAddTorus (n : ℕ) :
    IsLocallyEuclideanOfDim n (UnitAddTorus (Fin n)) := by
  intro z
  choose t ht using fun i : Fin n ↦ QuotientAddGroup.mk_surjective (z i)
  let c : ∀ i : Fin n, OpenPartialHomeomorph ℝ UnitAddCircle :=
    fun i ↦ AddCircle.openPartialHomeomorphCoe (1 : ℝ) (t i - 1 / 2)
  let U : Set (UnitAddTorus (Fin n)) := Set.pi Set.univ fun i ↦ (c i).target
  let W : Set (Fin n → ℝ) := Set.pi Set.univ fun i ↦ (c i).source
  let eLp : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearEquiv.toHomeomorph
  let V : Set (EuclideanSpace ℝ (Fin n)) := eLp ⁻¹' W
  let eUW : U ≃ₜ W :=
    ((homeomorphSetUnivPi _).trans
      (Homeomorph.piCongrRight fun i ↦ (c i).toHomeomorphSourceTarget.symm)).trans
      (homeomorphSetUnivPi _).symm
  have hWV_mem : ∀ w : W, eLp.symm w.1 ∈ V := fun w ↦ by
    change eLp (eLp.symm w.1) ∈ W; rw [eLp.apply_symm_apply]; exact w.2
  let eWV : W ≃ₜ V :=
    { toFun w := ⟨eLp.symm w.1, hWV_mem w⟩
      invFun v := ⟨eLp v.1, v.2⟩
      left_inv w := Subtype.ext (eLp.apply_symm_apply w.1)
      right_inv v := Subtype.ext (eLp.symm_apply_apply v.1)
      continuous_toFun := (eLp.symm.continuous.comp continuous_subtype_val).subtype_mk hWV_mem
      continuous_invFun := (eLp.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨U, V, isOpen_set_pi Set.finite_univ fun i _ ↦ (c i).open_target,
    fun i _ ↦ by
      rw [← ht i]
      exact (c i).map_source (by
        simp only [c, AddCircle.openPartialHomeomorphCoe_source, Set.mem_Ioo]
        constructor <;> linarith),
    (isOpen_set_pi Set.finite_univ fun i _ ↦ (c i).open_source).preimage eLp.continuous,
    ⟨eUW.trans eWV⟩⟩

/-- Every discrete topological space is locally Euclidean of dimension `0`. -/
theorem isLocallyEuclideanOfDim_of_discreteTopology (D : Type*) [TopologicalSpace D]
    [DiscreteTopology D] :
    IsLocallyEuclideanOfDim 0 D := by
  intro a
  let e : ({a} : Set D) ≃ₜ (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) :=
    { toFun _ := ⟨0, Set.mem_univ _⟩
      invFun _ := ⟨a, rfl⟩
      left_inv x := Subtype.ext x.2.symm
      right_inv y := Subtype.ext (Subsingleton.elim _ _)
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact ⟨{a}, Set.univ, isOpen_discrete {a}, rfl, isOpen_univ, ⟨e⟩⟩

/-- Every discrete topological space is locally Euclidean. -/
theorem isLocallyEuclidean_of_discreteTopology (D : Type*) [TopologicalSpace D]
    [DiscreteTopology D] :
    IsLocallyEuclidean D :=
  ⟨0, isLocallyEuclideanOfDim_of_discreteTopology D⟩

/-- The product of two locally Euclidean spaces of dimensions `d₁` and `d₂` is locally Euclidean
of dimension `d₁ + d₂`. -/
theorem IsLocallyEuclideanOfDim.prod {d₁ d₂ : ℕ} {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsLocallyEuclideanOfDim d₁ X) (hY : IsLocallyEuclideanOfDim d₂ Y) :
    IsLocallyEuclideanOfDim (d₁ + d₂) (X × Y) := by
  rintro ⟨x, y⟩
  obtain ⟨U₁, V₁, hU₁, hxU₁, hV₁, ⟨φ₁⟩⟩ := hX x
  obtain ⟨U₂, V₂, hU₂, hyU₂, hV₂, ⟨φ₂⟩⟩ := hY y
  let eProd : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ≃ₜ
      EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).symm.toContinuousLinearEquiv.toHomeomorph
  exact ⟨U₁ ×ˢ U₂, eProd '' (V₁ ×ˢ V₂), hU₁.prod hU₂, ⟨hxU₁, hyU₂⟩,
    eProd.isOpenMap _ (hV₁.prod hV₂),
    ⟨(Homeomorph.Set.prod U₁ U₂).trans
      ((φ₁.prodCongr φ₂).trans
        ((Homeomorph.Set.prod V₁ V₂).symm.trans (homeomorphSetImage eProd (V₁ ×ˢ V₂))))⟩⟩

/-- The product of two locally Euclidean spaces is locally Euclidean. -/
theorem IsLocallyEuclidean.prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsLocallyEuclidean X) (hY : IsLocallyEuclidean Y) :
    IsLocallyEuclidean (X × Y) := by
  obtain ⟨d₁, hd₁⟩ := hX
  obtain ⟨d₂, hd₂⟩ := hY
  exact ⟨d₁ + d₂, hd₁.prod hd₂⟩

/-- The product of a locally Euclidean space of dimension `d` with a discrete space is locally
Euclidean of dimension `d`. -/
theorem IsLocallyEuclideanOfDim.prod_discrete {d : ℕ} {X D : Type*} [TopologicalSpace X]
    [TopologicalSpace D] [DiscreteTopology D] (hX : IsLocallyEuclideanOfDim d X) :
    IsLocallyEuclideanOfDim d (X × D) := by
  rintro ⟨x, a⟩
  obtain ⟨U₁, V₁, hU₁, hxU₁, hV₁, ⟨φ₁⟩⟩ := hX x
  let eU : (U₁ ×ˢ ({a} : Set D) : Set (X × D)) ≃ₜ U₁ :=
    { toFun z := ⟨z.1.1, z.2.1⟩
      invFun u := ⟨(u.1, a), ⟨u.2, rfl⟩⟩
      left_inv z := Subtype.ext (Prod.ext rfl z.2.2.symm)
      right_inv _ := rfl
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _ }
  exact ⟨U₁ ×ˢ ({a} : Set D), V₁, hU₁.prod (isOpen_discrete {a}), ⟨hxU₁, rfl⟩, hV₁,
    ⟨eU.trans φ₁⟩⟩

/-- The product of a locally Euclidean space with a discrete space is locally Euclidean. -/
theorem IsLocallyEuclidean.prod_discrete {X D : Type*} [TopologicalSpace X] [TopologicalSpace D]
    [DiscreteTopology D] (hX : IsLocallyEuclidean X) :
    IsLocallyEuclidean (X × D) := by
  obtain ⟨d, hd⟩ := hX
  exact ⟨d, hd.prod_discrete⟩

end TopologicalSpace

namespace SchwartzBruhat

/-- Every multiplicative model elementary abelian Lie group
`Multiplicative (ElementaryAbelianGroup sig)` is locally Euclidean. -/
theorem isLocallyEuclidean_multiplicative_elementaryAbelianGroup (sig : ElementaryLieSignature) :
    TopologicalSpace.IsLocallyEuclidean (Multiplicative (ElementaryAbelianGroup sig)) :=
  ⟨sig.realDim + sig.torusDim,
    ((TopologicalSpace.isLocallyEuclideanOfDim_euclideanSpace sig.realDim).prod
      (TopologicalSpace.isLocallyEuclideanOfDim_unitAddTorus sig.torusDim).prod_discrete
      ).of_homeomorph (homeomorphMultiplicative _).symm⟩

end SchwartzBruhat

/-! ### Section 4: Concrete Positive and Sharpness Witnesses -/

namespace TopologicalSpace

/-- Positive witness: `Circle` is locally Euclidean of dimension `1`. -/
theorem isLocallyEuclidean_circle : IsLocallyEuclidean Circle := by
  let e : UnitAddTorus (Fin 1) ≃ₜ Circle :=
    (Homeomorph.funUnique (Fin 1) UnitAddCircle).trans
      (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0))
  exact ⟨1, (isLocallyEuclideanOfDim_unitAddTorus 1).of_homeomorph e⟩

/-- Sharpness witness: `ℝ` is not locally Euclidean of dimension `0`. -/
theorem not_isLocallyEuclideanOfDim_zero_real : ¬ IsLocallyEuclideanOfDim 0 ℝ := by
  intro h0
  obtain ⟨U, _, hU_open, h0U, _, ⟨φ⟩⟩ := h0 0
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  have heq : (⟨0, h0U⟩ : U) = ⟨r / 2, hr_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
      exact half_lt_self hr)⟩ :=
    φ.injective (Subtype.ext (Subsingleton.elim _ _))
  linarith [congrArg Subtype.val heq]

end TopologicalSpace

end
