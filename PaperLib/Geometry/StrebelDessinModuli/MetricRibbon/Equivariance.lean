module

public import PaperLib.Geometry.StrebelDessinModuli.MetricRibbon.Defs
public import Mathlib.Algebra.Module.Equiv.Defs

import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic.Linarith

/-!
# Metric Dessins, Tutte Subdivision, and Isomorphism Equivariance

Metric dessin weights on `TauCeti.BipartiteRibbonGraph`, Tutte half-edge subdivision compatibility
with uncolored metric ribbon graphs (`PaperLib.RibbonGraph`), and bundled linear-equivalence
equivariance along `PaperLib.RibbonGraph.Iso` (all proved under standard Lean axioms):

1. **Metric dessins**: `PaperLib.BipartiteRibbonGraph.IsMetricDessin`,
   `PaperLib.BipartiteRibbonGraph.totalDessinLength`,
   `PaperLib.BipartiteRibbonGraph.dessinFacePerimeterLinearMap` (with alternating-edge boundary
   formulations `dessinFacePerimeterLinearMap_apply` and `dessinFacePerimeterLinearMap_apply_rotB`),
   double-length conservation (`sum_dessinFacePerimeterLinearMap`), and positivity of bipartite
   face perimeters.
2. **Tutte clean subdivision compatibility**: `PaperLib.RibbonGraph.subdivideWeight` preserves
   strict positivity (`isMetricDessin_subdivideWeight_iff`), total length
   (`totalDessinLength_subdivideWeight`), and face perimeters
   (`dessinFacePerimeter_subdivideWeight`).
3. **Isomorphism equivariance**: `PaperLib.RibbonGraph.Iso.edgeWeightLinearEquiv`,
   `PaperLib.RibbonGraph.Iso.vertexWeightLinearEquiv`, and
   `PaperLib.RibbonGraph.Iso.faceWeightLinearEquiv` intertwine
   `PaperLib.RibbonGraph.facePerimeterLinearMap` and
     `PaperLib.RibbonGraph.vertexPerimeterLinearMap`,
   preserve `PaperLib.RibbonGraph.totalLength` and `PaperLib.RibbonGraph.IsMetric`, and map
   `PaperLib.RibbonGraph.metricCone` onto `PaperLib.RibbonGraph.metricCone`.

## Main declarations

* `PaperLib.BipartiteRibbonGraph.IsMetricDessin`,
  `PaperLib.BipartiteRibbonGraph.totalDessinLength`,
  `PaperLib.BipartiteRibbonGraph.dessinFacePerimeterLinearMap`,
  `PaperLib.BipartiteRibbonGraph.dessinFacePerimeterLinearMap_apply_rotB`,
  `PaperLib.BipartiteRibbonGraph.sum_dessinFacePerimeterLinearMap`: metric dessins and bipartite
  face perimeters.
* `PaperLib.RibbonGraph.subdivideWeight`, `PaperLib.RibbonGraph.isMetricDessin_subdivideWeight_iff`,
  `PaperLib.RibbonGraph.totalDessinLength_subdivideWeight`,
  `PaperLib.RibbonGraph.dessinFacePerimeter_subdivideWeight`: Tutte half-edge subdivision weights.
* `PaperLib.RibbonGraph.Iso.edgeWeightLinearEquiv`,
  `PaperLib.RibbonGraph.Iso.vertexWeightLinearEquiv`,
  `PaperLib.RibbonGraph.Iso.faceWeightLinearEquiv`, `PaperLib.RibbonGraph.Iso.image_metricCone`:
  bundled weight-space linear equivalences and equivariance laws.

## References

* M. Mulase and M. Penkava, "Ribbon graphs, quadratic differentials on Riemann surfaces, and
  algebraic curves defined over Q-bar", *Asian Journal of Mathematics* **2** (1998), 875–920.
  DOI: `10.4310/ajm.1998.v2.n4.a11`.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Springer, 2004.
  DOI: `10.1007/978-3-540-38361-1`.
* G. A. Jones and D. Singerman, "Theory of maps on orientable surfaces", *Proc. London Math. Soc.*
  (3) **37** (1978), 273–307. DOI: `10.1112/plms/s3-37.2.273`.
-/

public section

namespace PaperLib

open TauCeti

universe u

/-! ### Metric dessins and Tutte clean subdivision compatibility -/

namespace BipartiteRibbonGraph

section MetricDessin

variable (Γ : TauCeti.BipartiteRibbonGraph.{u})

/-- A metric dessin on a finite bipartite ribbon graph `Γ` is a strictly positive edge-length
assignment `w : Γ.E → ℝ`. -/
def IsMetricDessin (w : Γ.E → ℝ) : Prop := ∀ e : Γ.E, 0 < w e

/-- Characterization of `PaperLib.BipartiteRibbonGraph.IsMetricDessin`. -/
@[grind =]
theorem isMetricDessin_iff (w : Γ.E → ℝ) :
    IsMetricDessin Γ w ↔ ∀ e : Γ.E, 0 < w e := Iff.rfl

/-- Total length `∑ e : Γ.E, w e` of a real edge-weight assignment on a bipartite ribbon graph. -/
def totalDessinLength (w : Γ.E → ℝ) : ℝ := ∑ e : Γ.E, w e

/-- Definitional characterization of `PaperLib.BipartiteRibbonGraph.totalDessinLength`. -/
theorem totalDessinLength_def (w : Γ.E → ℝ) :
    totalDessinLength Γ w = ∑ e : Γ.E, w e := (rfl)

/-- Total dessin length is additive in the edge-weight function. -/
@[simp, grind =]
theorem totalDessinLength_add (w₁ w₂ : Γ.E → ℝ) :
    totalDessinLength Γ (w₁ + w₂) = totalDessinLength Γ w₁ + totalDessinLength Γ w₂ := by
  simp only [totalDessinLength_def, Pi.add_apply, Finset.sum_add_distrib]

/-- Total dessin length is homogeneous under real scalar multiplication. -/
@[simp, grind =]
theorem totalDessinLength_smul (c : ℝ) (w : Γ.E → ℝ) :
    totalDessinLength Γ (c • w) = c * totalDessinLength Γ w := by
  simp only [totalDessinLength_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- The `ℝ`-linear bipartite face perimeter operator `per_Γ` sending `w : Γ.E → ℝ` to
`f ↦ ∑ e with Γ.faceOf e = f, (w e + w (Γ.rotW⁻¹ e))`. Matching
`Γ.facePerm = (Γ.rotW * Γ.rotB)⁻¹`, traversing a face boundary steps along `e` from black to
white, turns at the white vertex via `Γ.rotW⁻¹` to walk back along `Γ.rotW⁻¹ e` from white to
black, and then turns at the black vertex via `Γ.rotB⁻¹` to `Γ.facePerm e`. -/
def dessinFacePerimeterLinearMap : (Γ.E → ℝ) →ₗ[ℝ] (Γ.Face → ℝ) where
  toFun w f :=
    ∑ e ∈ Finset.univ.filter (fun e : Γ.E ↦ Γ.faceOf e = f), (w e + w (Γ.rotW⁻¹ e))
  map_add' w₁ w₂ := by
    ext f
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c w := by
    ext f
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_add, ← Finset.mul_sum]

/-- Evaluation of `PaperLib.BipartiteRibbonGraph.dessinFacePerimeterLinearMap` at an edge weight
`w` and face `f`. -/
@[simp, grind =]
theorem dessinFacePerimeterLinearMap_apply (w : Γ.E → ℝ) (f : Γ.Face) :
    dessinFacePerimeterLinearMap Γ w f =
      ∑ e ∈ Finset.univ.filter (fun e : Γ.E ↦ Γ.faceOf e = f), (w e + w (Γ.rotW⁻¹ e)) := (rfl)

/-- Equivalent `rotB`-paired formulation of `dessinFacePerimeterLinearMap`: since
`Γ.rotB (Γ.facePerm e) = Γ.rotW⁻¹ e` and `Γ.facePerm` permutes each face fiber, summing
`w e + w (Γ.rotW⁻¹ e)` over `f` equals summing `w e + w (Γ.rotB e)` over `f`. -/
theorem dessinFacePerimeterLinearMap_apply_rotB (w : Γ.E → ℝ) (f : Γ.Face) :
    dessinFacePerimeterLinearMap Γ w f =
      ∑ e ∈ Finset.univ.filter (fun e : Γ.E ↦ Γ.faceOf e = f), (w e + w (Γ.rotB e)) := by
  have hrot : ∀ e : Γ.E, Γ.rotB (Γ.facePerm e) = Γ.rotW⁻¹ e := fun e ↦ by
    rw [← Equiv.Perm.mul_apply, Γ.facePerm_def, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [dessinFacePerimeterLinearMap_apply, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_equiv Γ.facePerm (fun e ↦ ?_) (fun e _ ↦ congrArg w (hrot e).symm)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Γ.faceOf_facePerm]

/-- Summing bipartite face perimeters over all faces yields twice the total dessin length. -/
theorem sum_dessinFacePerimeterLinearMap (w : Γ.E → ℝ) :
    ∑ f : Γ.Face, dessinFacePerimeterLinearMap Γ w f = 2 * totalDessinLength Γ w := by
  simp only [dessinFacePerimeterLinearMap_apply, totalDessinLength_def]
  rw [Finset.sum_fiberwise_of_maps_to (g := Γ.faceOf) (fun e _ ↦ Finset.mem_univ (Γ.faceOf e))
    (fun e ↦ w e + w (Γ.rotW⁻¹ e)), Finset.sum_add_distrib]
  have hrot : ∑ e : Γ.E, w (Γ.rotW⁻¹ e) = ∑ e : Γ.E, w e :=
    Fintype.sum_equiv Γ.rotW⁻¹ _ _ fun _ ↦ rfl
  rw [hrot, ← two_mul]

/-- Under a metric dessin `w > 0`, every face of `Γ` has strictly positive bipartite perimeter. -/
theorem IsMetricDessin.dessinFacePerimeter_pos {Γ : TauCeti.BipartiteRibbonGraph.{u}}
    {w : Γ.E → ℝ} (hw : IsMetricDessin Γ w) (f : Γ.Face) :
    0 < dessinFacePerimeterLinearMap Γ w f := by
  obtain ⟨e, rfl⟩ := Γ.faceOf_surjective f
  rw [dessinFacePerimeterLinearMap_apply]
  exact Finset.sum_pos (fun x _ ↦ add_pos (hw x) (hw (Γ.rotW⁻¹ x)))
    ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩

-- Non-vacuity and separation witness: on `s3Dessin.swap01` (`rotW = finRotate 3`,
-- `facePerm = swap 0 2`), the bigon face `{1}` has perimeter `w 1 + w 0 = 101` (rather than
-- `w 1 + w 2 = 1100` from `rotW` or `2 * w 1 = 200`), and the outer face `{0, 2}` has
-- perimeter `(w 0 + w 2) + (w 2 + w 1) = 2101`.
example :
    let Γ := TauCeti.BipartiteRibbonGraph.s3Dessin.swap01
    let w : Γ.E → ℝ := fun i : Fin 3 ↦ match i with | 0 => (1 : ℝ) | 1 => 100 | 2 => 1000
    dessinFacePerimeterLinearMap Γ w (Γ.faceOf (1 : Fin 3)) = 101 ∧
      dessinFacePerimeterLinearMap Γ w (Γ.faceOf (0 : Fin 3)) = 2101 := by
  intro Γ w
  have hfp : Γ.facePerm = (Equiv.swap (0 : Fin 3) 2 : Equiv.Perm (Fin 3)) := by
    rw [TauCeti.BipartiteRibbonGraph.facePerm_swap01,
      TauCeti.BipartiteRibbonGraph.facePerm_def]
    ext i
    revert i
    decide
  have hmem : ∀ i j : Fin 3,
      (Γ.faceOf (i : Fin 3) = Γ.faceOf (j : Fin 3)) ↔
        (Equiv.swap (0 : Fin 3) 2).SameCycle i j := fun i j ↦ by
    let i' : Γ.E := i
    let j' : Γ.E := j
    exact (Γ.faceOf_eq_faceOf_iff (e := i') (e' := j')).trans
      (Iff.of_eq (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ.SameCycle i j) hfp))
  have hm01 : Γ.faceOf (0 : Fin 3) ≠ Γ.faceOf (1 : Fin 3) := (hmem 0 1).not.mpr (by decide)
  have hm10 : Γ.faceOf (1 : Fin 3) ≠ Γ.faceOf (0 : Fin 3) := (hmem 1 0).not.mpr (by decide)
  have hm20 : Γ.faceOf (2 : Fin 3) = Γ.faceOf (0 : Fin 3) := (hmem 2 0).mpr (by decide)
  have hrot0 : Γ.rotW⁻¹ (0 : Fin 3) = (2 : Fin 3) := rfl
  have hrot1 : Γ.rotW⁻¹ (1 : Fin 3) = (0 : Fin 3) := rfl
  have hrot2 : Γ.rotW⁻¹ (2 : Fin 3) = (1 : Fin 3) := rfl
  rw [dessinFacePerimeterLinearMap_apply, dessinFacePerimeterLinearMap_apply,
    Finset.sum_filter, Finset.sum_filter]
  change (∑ e : Fin 3,
        if Γ.faceOf e = Γ.faceOf (1 : Fin 3) then w e + w (Γ.rotW⁻¹ e) else 0) = 101 ∧
      (∑ e : Fin 3,
        if Γ.faceOf e = Γ.faceOf (0 : Fin 3) then w e + w (Γ.rotW⁻¹ e) else 0) = 2101
  simp only [Fin.sum_univ_three, hm01, hm10, hm20, ite_true, ite_false, hrot0, hrot1, hrot2, w]
  constructor <;> ring

end MetricDessin

end BipartiteRibbonGraph

namespace RibbonGraph

section Subdivision

variable (M : PaperLib.RibbonGraph.{u})

/-- Tutte's half-edge weight assignment on the clean bipartite subdivision `M.toBipartite`,
assigning to each dart `d : M.toBipartite.E` half the weight of its underlying edge
`M.edgeOf d`. -/
noncomputable def subdivideWeight (w : M.Edge → ℝ) : M.toBipartite.E → ℝ :=
  fun d ↦ (1 / 2 : ℝ) * M.dartWeight w d

/-- Definitional characterization of `PaperLib.RibbonGraph.subdivideWeight`. -/
theorem subdivideWeight_def (w : M.Edge → ℝ) :
    subdivideWeight M w = fun d ↦ (1 / 2 : ℝ) * M.dartWeight w d := (rfl)

/-- Evaluation of `PaperLib.RibbonGraph.subdivideWeight` at an edge weight `w` and dart `d`. -/
@[simp, grind =]
theorem subdivideWeight_apply (w : M.Edge → ℝ) (d : M.D) :
    subdivideWeight M w d = (1 / 2 : ℝ) * M.dartWeight w d := (rfl)

/-- Half-edge subdivision preserves strict positivity: `subdivideWeight M ℓ` is a metric dessin
on `M.toBipartite` if and only if `ℓ` is a metric on `M`. -/
@[grind =]
theorem isMetricDessin_subdivideWeight_iff (ℓ : M.Edge → ℝ) :
    BipartiteRibbonGraph.IsMetricDessin M.toBipartite (subdivideWeight M ℓ) ↔ M.IsMetric ℓ := by
  rw [BipartiteRibbonGraph.isMetricDessin_iff, M.isMetric_iff]
  refine ⟨fun h e ↦ ?_, fun h d ↦ ?_⟩
  · obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    have hd : 0 < (1 / 2 : ℝ) * ℓ (M.edgeOf d) := by
      simpa [subdivideWeight_apply, PaperLib.RibbonGraph.dartWeight_def] using h d
    linarith
  · let d' : M.D := d
    have hd : 0 < ℓ (M.edgeOf d') := h (M.edgeOf d')
    have h1 : subdivideWeight M ℓ d' = (1 / 2 : ℝ) * ℓ (M.edgeOf d') := by
      rw [subdivideWeight_apply, PaperLib.RibbonGraph.dartWeight_def]
    change 0 < subdivideWeight M ℓ d'
    linarith

/-- Tutte's half-edge subdivision preserves total length:
`L_tot(M.toBipartite, subdivideWeight M w) = L_tot(M, w)`. -/
@[simp, grind =]
theorem totalDessinLength_subdivideWeight (w : M.Edge → ℝ) :
    BipartiteRibbonGraph.totalDessinLength M.toBipartite (subdivideWeight M w) =
      M.totalLength w := by
  rw [BipartiteRibbonGraph.totalDessinLength_def]
  change (∑ d : M.D, (1 / 2 : ℝ) * M.dartWeight w d) = M.totalLength w
  rw [← Finset.mul_sum, M.sum_dartWeight w]
  ring

/-- Tutte's half-edge subdivision intertwines bipartite and uncolored face perimeters:
`per_{M.toBipartite}(subdivideWeight M w) = Π_M w`. -/
@[simp, grind =]
theorem dessinFacePerimeter_subdivideWeight (w : M.Edge → ℝ) :
    BipartiteRibbonGraph.dessinFacePerimeterLinearMap M.toBipartite (subdivideWeight M w) =
      M.facePerimeterLinearMap w := by
  ext f
  let f' : M.Face := f
  change BipartiteRibbonGraph.dessinFacePerimeterLinearMap M.toBipartite
      (subdivideWeight M w) f =
    M.facePerimeterLinearMap w f'
  rw [BipartiteRibbonGraph.dessinFacePerimeterLinearMap_apply,
    PaperLib.RibbonGraph.facePerimeterLinearMap_apply]
  refine Finset.sum_equiv (Equiv.refl M.D : M.toBipartite.E ≃ M.D) (fun d ↦ ?_) (fun d _ ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact Iff.of_eq (congrArg (fun x : M.Face ↦ x = f') (M.toBipartite.faceOf_def d))
  · let d' : M.D := d
    have hrot : M.toBipartite.rotW⁻¹ d = M.edgeRev d' := by
      have h1 : (M.toBipartite.rotW⁻¹ : Equiv.Perm M.toBipartite.E) =
          (M.edgeRev⁻¹ : Equiv.Perm M.D) :=
        congrArg Inv.inv M.rotW_toBipartite
      exact congrArg (fun σ : Equiv.Perm M.D ↦ σ d') (h1.trans M.edgeRev_inv)
    have h1 : subdivideWeight M w d = (1 / 2 : ℝ) * M.dartWeight w d' :=
      subdivideWeight_apply M w d'
    have h2 : subdivideWeight M w (M.toBipartite.rotW⁻¹ d) =
        (1 / 2 : ℝ) * M.dartWeight w (M.edgeRev d') :=
      (congrArg (subdivideWeight M w) hrot).trans (subdivideWeight_apply M w (M.edgeRev d'))
    change subdivideWeight M w d + subdivideWeight M w (M.toBipartite.rotW⁻¹ d) =
      M.dartWeight w d'
    rw [h1, h2, M.dartWeight_edgeRev]
    ring

end Subdivision

namespace Iso

variable {M N P : PaperLib.RibbonGraph.{u}}

/-- Pushforward linear equivalence `(M.Edge → ℝ) ≃ₗ[ℝ] (N.Edge → ℝ)` induced by a ribbon-graph
isomorphism `φ : M.Iso N`. -/
def edgeWeightLinearEquiv (φ : M.Iso N) : (M.Edge → ℝ) ≃ₗ[ℝ] (N.Edge → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ φ.edgeEquiv.symm

/-- Evaluation of `Iso.edgeWeightLinearEquiv` at an edge weight `w` and target edge `e`. -/
@[simp, grind =]
theorem edgeWeightLinearEquiv_apply (φ : M.Iso N) (w : M.Edge → ℝ) (e : N.Edge) :
    edgeWeightLinearEquiv φ w e = w (φ.edgeEquiv.symm e) := (rfl)

/-- Evaluation of `(Iso.edgeWeightLinearEquiv φ).symm` at an edge weight `w` and source edge
`e`. -/
@[simp, grind =]
theorem edgeWeightLinearEquiv_symm_apply (φ : M.Iso N) (w : N.Edge → ℝ) (e : M.Edge) :
    (edgeWeightLinearEquiv φ).symm w e = w (φ.edgeEquiv e) := (rfl)

/-- The identity ribbon-graph isomorphism induces the identity linear equivalence on edge
weights. -/
@[simp]
theorem edgeWeightLinearEquiv_refl (M : PaperLib.RibbonGraph.{u}) :
    edgeWeightLinearEquiv (PaperLib.RibbonGraph.Iso.refl M) =
      LinearEquiv.refl ℝ (M.Edge → ℝ) := by
  ext w e
  rw [edgeWeightLinearEquiv_apply, PaperLib.RibbonGraph.Iso.edgeEquiv_refl,
    Equiv.refl_symm, Equiv.refl_apply, LinearEquiv.refl_apply]

/-- Functoriality of `edgeWeightLinearEquiv` under composition of ribbon-graph isomorphisms. -/
theorem edgeWeightLinearEquiv_trans (φ : M.Iso N) (ψ : N.Iso P) :
    edgeWeightLinearEquiv (φ.trans ψ) =
      (edgeWeightLinearEquiv φ).trans (edgeWeightLinearEquiv ψ) := by
  ext w e
  rw [edgeWeightLinearEquiv_apply, PaperLib.RibbonGraph.Iso.edgeEquiv_trans,
    Equiv.symm_trans_apply, LinearEquiv.trans_apply,
    edgeWeightLinearEquiv_apply, edgeWeightLinearEquiv_apply]

/-- Pushforward linear equivalence `(M.Vertex → ℝ) ≃ₗ[ℝ] (N.Vertex → ℝ)` induced by a ribbon-graph
isomorphism `φ : M.Iso N`. -/
def vertexWeightLinearEquiv (φ : M.Iso N) : (M.Vertex → ℝ) ≃ₗ[ℝ] (N.Vertex → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ φ.vertexEquiv.symm

/-- Evaluation of `Iso.vertexWeightLinearEquiv` at a vertex weight `u` and target vertex `v`. -/
@[simp, grind =]
theorem vertexWeightLinearEquiv_apply (φ : M.Iso N) (u : M.Vertex → ℝ) (v : N.Vertex) :
    vertexWeightLinearEquiv φ u v = u (φ.vertexEquiv.symm v) := (rfl)

/-- Evaluation of `(Iso.vertexWeightLinearEquiv φ).symm` at a vertex weight `u` and source vertex
`v`. -/
@[simp, grind =]
theorem vertexWeightLinearEquiv_symm_apply (φ : M.Iso N) (u : N.Vertex → ℝ) (v : M.Vertex) :
    (vertexWeightLinearEquiv φ).symm u v = u (φ.vertexEquiv v) := (rfl)

/-- The identity ribbon-graph isomorphism induces the identity linear equivalence on vertex
weights. -/
@[simp]
theorem vertexWeightLinearEquiv_refl (M : PaperLib.RibbonGraph.{u}) :
    vertexWeightLinearEquiv (PaperLib.RibbonGraph.Iso.refl M) =
      LinearEquiv.refl ℝ (M.Vertex → ℝ) := by
  ext u v
  rw [vertexWeightLinearEquiv_apply, PaperLib.RibbonGraph.Iso.vertexEquiv_refl,
    Equiv.refl_symm, Equiv.refl_apply, LinearEquiv.refl_apply]

/-- Functoriality of `vertexWeightLinearEquiv` under composition of ribbon-graph isomorphisms. -/
theorem vertexWeightLinearEquiv_trans (φ : M.Iso N) (ψ : N.Iso P) :
    vertexWeightLinearEquiv (φ.trans ψ) =
      (vertexWeightLinearEquiv φ).trans (vertexWeightLinearEquiv ψ) := by
  ext u v
  rw [vertexWeightLinearEquiv_apply, PaperLib.RibbonGraph.Iso.vertexEquiv_trans,
    Equiv.symm_trans_apply, LinearEquiv.trans_apply,
    vertexWeightLinearEquiv_apply, vertexWeightLinearEquiv_apply]

/-- Pushforward linear equivalence `(M.Face → ℝ) ≃ₗ[ℝ] (N.Face → ℝ)` induced by a ribbon-graph
isomorphism `φ : M.Iso N`. -/
def faceWeightLinearEquiv (φ : M.Iso N) : (M.Face → ℝ) ≃ₗ[ℝ] (N.Face → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ φ.faceEquiv.symm

/-- Evaluation of `Iso.faceWeightLinearEquiv` at a face weight `u` and target face `f`. -/
@[simp, grind =]
theorem faceWeightLinearEquiv_apply (φ : M.Iso N) (u : M.Face → ℝ) (f : N.Face) :
    faceWeightLinearEquiv φ u f = u (φ.faceEquiv.symm f) := (rfl)

/-- Evaluation of `(Iso.faceWeightLinearEquiv φ).symm` at a face weight `u` and source face
`f`. -/
@[simp, grind =]
theorem faceWeightLinearEquiv_symm_apply (φ : M.Iso N) (u : N.Face → ℝ) (f : M.Face) :
    (faceWeightLinearEquiv φ).symm u f = u (φ.faceEquiv f) := (rfl)

/-- The identity ribbon-graph isomorphism induces the identity linear equivalence on face
weights. -/
@[simp]
theorem faceWeightLinearEquiv_refl (M : PaperLib.RibbonGraph.{u}) :
    faceWeightLinearEquiv (PaperLib.RibbonGraph.Iso.refl M) =
      LinearEquiv.refl ℝ (M.Face → ℝ) := by
  ext u f
  rw [faceWeightLinearEquiv_apply, PaperLib.RibbonGraph.Iso.faceEquiv_refl,
    Equiv.refl_symm, Equiv.refl_apply, LinearEquiv.refl_apply]

/-- Functoriality of `faceWeightLinearEquiv` under composition of ribbon-graph isomorphisms. -/
theorem faceWeightLinearEquiv_trans (φ : M.Iso N) (ψ : N.Iso P) :
    faceWeightLinearEquiv (φ.trans ψ) =
      (faceWeightLinearEquiv φ).trans (faceWeightLinearEquiv ψ) := by
  ext u f
  rw [faceWeightLinearEquiv_apply, PaperLib.RibbonGraph.Iso.faceEquiv_trans,
    Equiv.symm_trans_apply, LinearEquiv.trans_apply,
    faceWeightLinearEquiv_apply, faceWeightLinearEquiv_apply]

/-- Pushforward along a ribbon-graph isomorphism intertwines the face perimeter operators `Π_M` and
`Π_N`. -/
@[simp]
theorem facePerimeterLinearMap_edgeWeightLinearEquiv (φ : M.Iso N) (w : M.Edge → ℝ) :
    N.facePerimeterLinearMap (edgeWeightLinearEquiv φ w) =
      faceWeightLinearEquiv φ (M.facePerimeterLinearMap w) := by
  ext f
  rw [PaperLib.RibbonGraph.facePerimeterLinearMap_apply, faceWeightLinearEquiv_apply,
    PaperLib.RibbonGraph.facePerimeterLinearMap_apply]
  symm
  refine Finset.sum_equiv φ.dart (fun d ↦ ?_) (fun d _ ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rw [← φ.faceEquiv_faceOf, Equiv.eq_symm_apply]
  · rw [PaperLib.RibbonGraph.dartWeight_def, PaperLib.RibbonGraph.dartWeight_def,
      edgeWeightLinearEquiv_apply, ← φ.edgeEquiv_edgeOf, φ.edgeEquiv.symm_apply_apply]

/-- Pushforward along a ribbon-graph isomorphism intertwines vertex incident-weight operators. -/
@[simp]
theorem vertexPerimeterLinearMap_edgeWeightLinearEquiv (φ : M.Iso N) (w : M.Edge → ℝ) :
    N.vertexPerimeterLinearMap (edgeWeightLinearEquiv φ w) =
      vertexWeightLinearEquiv φ (M.vertexPerimeterLinearMap w) := by
  ext v
  rw [PaperLib.RibbonGraph.vertexPerimeterLinearMap_apply, vertexWeightLinearEquiv_apply,
    PaperLib.RibbonGraph.vertexPerimeterLinearMap_apply]
  symm
  refine Finset.sum_equiv φ.dart (fun d ↦ ?_) (fun d _ ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rw [← φ.vertexEquiv_vertexOf, Equiv.eq_symm_apply]
  · rw [PaperLib.RibbonGraph.dartWeight_def, PaperLib.RibbonGraph.dartWeight_def,
      edgeWeightLinearEquiv_apply, ← φ.edgeEquiv_edgeOf, φ.edgeEquiv.symm_apply_apply]

/-- Pushforward along a ribbon-graph isomorphism preserves total edge length. -/
@[simp]
theorem totalLength_edgeWeightLinearEquiv (φ : M.Iso N) (w : M.Edge → ℝ) :
    N.totalLength (edgeWeightLinearEquiv φ w) = M.totalLength w := by
  rw [PaperLib.RibbonGraph.totalLength_def, PaperLib.RibbonGraph.totalLength_def]
  exact (Fintype.sum_equiv φ.edgeEquiv _ _ fun e ↦ by
    rw [edgeWeightLinearEquiv_apply, φ.edgeEquiv.symm_apply_apply]).symm

/-- Pushforward along a ribbon-graph isomorphism preserves the `IsMetric` predicate. -/
@[grind =]
theorem isMetric_edgeWeightLinearEquiv_iff (φ : M.Iso N) (ℓ : M.Edge → ℝ) :
    N.IsMetric (edgeWeightLinearEquiv φ ℓ) ↔ M.IsMetric ℓ := by
  rw [N.isMetric_iff, M.isMetric_iff]
  refine ⟨fun h e ↦ ?_, fun h e ↦ ?_⟩
  · have h' := h (φ.edgeEquiv e)
    rwa [edgeWeightLinearEquiv_apply, φ.edgeEquiv.symm_apply_apply] at h'
  · rw [edgeWeightLinearEquiv_apply]
    exact h (φ.edgeEquiv.symm e)

/-- Pushforward along a ribbon-graph isomorphism maps the open metric cone of `M` onto that of
`N`. -/
@[simp]
theorem image_metricCone (φ : M.Iso N) :
    edgeWeightLinearEquiv φ '' M.metricCone = N.metricCone := by
  ext ℓ
  refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun hℓ ↦ ?_⟩
  · rw [← h, PaperLib.RibbonGraph.mem_metricCone_iff, isMetric_edgeWeightLinearEquiv_iff φ]
    exact (M.mem_metricCone_iff w).mp hw
  · refine ⟨(edgeWeightLinearEquiv φ).symm ℓ, ?_,
      (edgeWeightLinearEquiv φ).apply_symm_apply ℓ⟩
    rw [PaperLib.RibbonGraph.mem_metricCone_iff, ← isMetric_edgeWeightLinearEquiv_iff φ,
      (edgeWeightLinearEquiv φ).apply_symm_apply]
    exact (N.mem_metricCone_iff ℓ).mp hℓ

end Iso

end RibbonGraph

end PaperLib
