module

public import PaperLib.AlgebraicGeometry.AnalyticSpace.AnalyticSpaces
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.SmoothComparison

/-!
# Analytic Subsets and the Analytic Zariski Topology on Complex Analytic Spaces

This module defines analytic subsets (`IsAnalyticSubset`) of a complex analytic space, establishes
their closedness and stability under finite unions, finite intersections, and holomorphic preimages
under standard Lean axioms, and constructs the analytic Zariski topology (`analyticZariskiTopology`)
together with strict coarseness relative to the Euclidean topology on `ℂ`.

## Main declarations
* `AlgebraicGeometry.ComplexAnalyticSpace.IsAnalyticSubset`, `isAnalyticSubset_empty`,
  `isAnalyticSubset_univ`, `IsAnalyticSubset.isClosed`, `IsAnalyticSubset.inter`,
  `IsAnalyticSubset.union`, `IsAnalyticSubset.preimage`: analytic subsets and closure operations.
* `AlgebraicGeometry.ComplexAnalyticSpace.analyticZariskiTopology`,
  `IsAnalyticSubset.isClosed_analyticZariskiTopology`, `le_analyticZariskiTopology`,
  `continuous_analyticZariskiTopology`: analytic Zariski topology and functoriality.
* `AlgebraicGeometry.ComplexAnalyticSpace.not_isOpen_analyticZariskiTopology_unitBall`,
  `carrier_lt_analyticZariskiTopology_complex`: strict coarseness on `ℂ^an`.
-/

public noncomputable section
open CategoryTheory Limits TopologicalSpace Opposite Filter
open scoped Topology ContDiff Manifold

namespace AlgebraicGeometry
namespace ComplexAnalyticSpace

section AnalyticZariskiTopology
/-- A subset `S ⊆ X` of a complex analytic space is an **analytic subset** if around every point
it is cut out as the common zero set of finitely many holomorphic sections. -/
def IsAnalyticSubset (X : ComplexAnalyticSpace) (S : Set X) : Prop :=
  ∀ x : X, ∃ (U : Opens X.carrier) (_ : x ∈ U) (m : ℕ) (f : Fin m → X.presheaf.obj (op U)),
    ∀ (y : X) (hy : y ∈ U), y ∈ S ↔ ∀ i : Fin m, X.evalAt U y hy (f i) = 0

/-- Definitional unfolding of `ComplexAnalyticSpace.IsAnalyticSubset`. -/
theorem isAnalyticSubset_def (X : ComplexAnalyticSpace) (S : Set X) : X.IsAnalyticSubset S ↔
    ∀ x : X, ∃ (U : Opens X.carrier) (_ : x ∈ U) (m : ℕ) (f : Fin m → X.presheaf.obj (op U)),
      ∀ (y : X) (hy : y ∈ U), y ∈ S ↔ ∀ i : Fin m, X.evalAt U y hy (f i) = 0 := Iff.rfl

/-- Characterization of `ComplexAnalyticSpace.IsAnalyticSubset`. -/
@[grind =] theorem isAnalyticSubset_iff (X : ComplexAnalyticSpace) (S : Set X) :
    X.IsAnalyticSubset S ↔
      ∀ x : X, ∃ (U : Opens X.carrier) (_ : x ∈ U) (m : ℕ) (f : Fin m → X.presheaf.obj (op U)),
        ∀ (y : X) (hy : y ∈ U), y ∈ S ↔ ∀ i : Fin m, X.evalAt U y hy (f i) = 0 := Iff.rfl

/-- The empty subset of a complex analytic space is an analytic subset. -/
@[simp] theorem isAnalyticSubset_empty (X : ComplexAnalyticSpace) : X.IsAnalyticSubset ∅ :=
  fun x ↦ ⟨⊤, Opens.mem_top x, 1, fun _ ↦ 1, fun _ _ ↦ by simp⟩

/-- The whole space `Set.univ` of a complex analytic space is an analytic subset. -/
@[simp] theorem isAnalyticSubset_univ (X : ComplexAnalyticSpace) : X.IsAnalyticSubset Set.univ :=
  fun x ↦ ⟨⊤, Opens.mem_top x, 0, Fin.elim0, fun _ _ ↦ by simp⟩

/-- Every analytic subset of a complex analytic space is closed in the underlying topology. -/
theorem IsAnalyticSubset.isClosed {X : ComplexAnalyticSpace} {S : Set X}
    (hS : X.IsAnalyticSubset S) : IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hxS
  obtain ⟨U, hxU, m, f, hf⟩ := hS x
  have hnot : ¬ ∀ i : Fin m, X.evalAt U x hxU (f i) = 0 := mt (hf x hxU).mpr hxS
  push Not at hnot; obtain ⟨i, hi⟩ := hnot
  have hunit : IsUnit (X.presheaf.germ U x hxU (f i)) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← X.ker_stalkEval x, RingHom.mem_ker,
      ← X.evalAt_apply]
    exact hi
  obtain ⟨u, hu⟩ := hunit.exists_right_inv
  obtain ⟨V, hxV, g, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf u
  have hxUV : x ∈ U ⊓ V := ⟨hxU, hxV⟩
  have hfg : X.presheaf.germ (U ⊓ V) x hxUV
      (X.presheaf.map (homOfLE inf_le_left).op (f i) *
        X.presheaf.map (homOfLE inf_le_right).op g) =
      X.presheaf.germ (U ⊓ V) x hxUV 1 := by
    rw [map_mul, map_one, X.presheaf.germ_res_apply, X.presheaf.germ_res_apply, hu]
  obtain ⟨W, hxW, i₁, i₂, hW_eq⟩ := TopCat.Presheaf.germ_eq X.presheaf x hxUV hxUV _ 1 hfg
  refine ⟨W, fun y hyW hyS ↦ ?_, W.isOpen, hxW⟩
  have hyU : y ∈ U := (i₁.le.trans inf_le_left) hyW
  have hev := congrArg (X.evalAt W y hyW) hW_eq
  rw [X.evalAt_res, map_mul, X.evalAt_res, X.evalAt_res, X.evalAt_res, map_one,
    (hf y hyU).mp hyS i, zero_mul] at hev
  exact zero_ne_one hev

/-- The intersection of two analytic subsets of `X` is an analytic subset. -/
theorem IsAnalyticSubset.inter {X : ComplexAnalyticSpace} {S₁ S₂ : Set X}
    (h₁ : X.IsAnalyticSubset S₁) (h₂ : X.IsAnalyticSubset S₂) :
    X.IsAnalyticSubset (S₁ ∩ S₂) := fun x ↦ by
  obtain ⟨U₁, hx₁, m₁, f₁, hf₁⟩ := h₁ x
  obtain ⟨U₂, hx₂, m₂, f₂, hf₂⟩ := h₂ x
  refine ⟨U₁ ⊓ U₂, ⟨hx₁, hx₂⟩, m₁ + m₂,
    Fin.addCases (fun i ↦ X.presheaf.map (homOfLE inf_le_left).op (f₁ i))
      (fun j ↦ X.presheaf.map (homOfLE inf_le_right).op (f₂ j)), fun y hy ↦ ?_⟩
  rw [Set.mem_inter_iff, hf₁ y hy.1, hf₂ y hy.2]
  refine ⟨fun ⟨hL, hR⟩ r ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r, fun h ↦
    ⟨fun i ↦ by simpa [Fin.addCases_left] using h (Fin.castAdd m₂ i),
      fun j ↦ by simpa [Fin.addCases_right] using h (Fin.natAdd m₁ j)⟩⟩
  · simpa [Fin.addCases_left] using hL i
  · simpa [Fin.addCases_right] using hR j

/-- The union of two analytic subsets of `X` is an analytic subset. -/
theorem IsAnalyticSubset.union {X : ComplexAnalyticSpace} {S₁ S₂ : Set X}
    (h₁ : X.IsAnalyticSubset S₁) (h₂ : X.IsAnalyticSubset S₂) :
    X.IsAnalyticSubset (S₁ ∪ S₂) := fun x ↦ by
  obtain ⟨U₁, hx₁, m₁, f₁, hf₁⟩ := h₁ x
  obtain ⟨U₂, hx₂, m₂, f₂, hf₂⟩ := h₂ x
  refine ⟨U₁ ⊓ U₂, ⟨hx₁, hx₂⟩, m₁ * m₂, fun k ↦
    X.presheaf.map (homOfLE inf_le_left).op (f₁ (finProdFinEquiv.symm k).1) *
      X.presheaf.map (homOfLE inf_le_right).op (f₂ (finProdFinEquiv.symm k).2), fun y hy ↦ ?_⟩
  rw [Set.mem_union, hf₁ y hy.1, hf₂ y hy.2]
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · rw [map_mul, X.evalAt_res, X.evalAt_res]
    rcases h with hL | hR
    · rw [hL, zero_mul]
    · rw [hR, mul_zero]
  · by_contra! hne; obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hne
    have hk := h (finProdFinEquiv (i, j)); dsimp only at hk
    rw [Equiv.symm_apply_apply, map_mul, X.evalAt_res, X.evalAt_res] at hk
    exact mul_ne_zero hi hj hk

/-- Analytic subsets pull back to analytic subsets along any holomorphic morphism `φ : X ⟶ Y`. -/
theorem IsAnalyticSubset.preimage {X Y : ComplexAnalyticSpace} (φ : X ⟶ Y) {S : Set Y}
    (hS : Y.IsAnalyticSubset S) : X.IsAnalyticSubset (φ.toLRSHom.base ⁻¹' S) := fun x ↦ by
  obtain ⟨V, hxV, m, g, hg⟩ := hS (φ.toLRSHom.base x)
  refine ⟨(Opens.map φ.toLRSHom.base).obj V, hxV, m, fun i ↦ φ.toLRSHom.c.app (op V) (g i),
    fun y hy ↦ ?_⟩
  simp only [Set.mem_preimage, hg (φ.toLRSHom.base y) hy, X.evalAt_c_app φ V y hy]

/-- The **analytic Zariski topology** on `X`, generated by complements of analytic subsets. -/
@[instance_reducible]
def analyticZariskiTopology (X : ComplexAnalyticSpace) : TopologicalSpace X :=
  TopologicalSpace.generateFrom { W : Set X | X.IsAnalyticSubset Wᶜ }

/-- Definitional unfolding of `ComplexAnalyticSpace.analyticZariskiTopology`. -/
theorem analyticZariskiTopology_def (X : ComplexAnalyticSpace) :
    X.analyticZariskiTopology =
      TopologicalSpace.generateFrom { W : Set X | X.IsAnalyticSubset Wᶜ } := by rfl

/-- Every analytic subset of `X` is closed in the analytic Zariski topology. -/
theorem IsAnalyticSubset.isClosed_analyticZariskiTopology {X : ComplexAnalyticSpace} {S : Set X}
    (hS : X.IsAnalyticSubset S) : @IsClosed X X.analyticZariskiTopology S :=
  (@isOpen_compl_iff X S X.analyticZariskiTopology).mp <|
    TopologicalSpace.isOpen_generateFrom_of_mem
      (by change X.IsAnalyticSubset Sᶜᶜ; rwa [compl_compl])

/-- The underlying analytic topology of `X` is finer than the analytic Zariski topology. -/
theorem le_analyticZariskiTopology (X : ComplexAnalyticSpace) :
    X.carrier.str ≤ X.analyticZariskiTopology :=
  TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr fun W hW ↦
    compl_compl W ▸ hW.isClosed.isOpen_compl

/-- Every holomorphic morphism `f : X ⟶ Y` is continuous for the analytic Zariski topologies. -/
theorem continuous_analyticZariskiTopology {X Y : ComplexAnalyticSpace} (f : X ⟶ Y) :
    @Continuous X Y X.analyticZariskiTopology Y.analyticZariskiTopology f.toLRSHom.base :=
  (continuous_generateFrom_iff (t := X.analyticZariskiTopology)
    (b := { W : Set Y | Y.IsAnalyticSubset Wᶜ })).mpr fun W hW ↦
      TopologicalSpace.isOpen_generateFrom_of_mem <| by
        change X.IsAnalyticSubset (f.toLRSHom.base ⁻¹' W)ᶜ
        rw [← Set.preimage_compl]; exact IsAnalyticSubset.preimage f hW

/-- On the complex affine line `ℂ^an`, the Euclidean open unit disk `B(0, 1)` is not open in the
analytic Zariski topology. -/
theorem not_isOpen_analyticZariskiTopology_unitBall :
    ¬ @IsOpen (ofManifold ℂ ℂ) (ofManifold ℂ ℂ).analyticZariskiTopology
      (Metric.ball (0 : ℂ) 1 : Set ℂ) := by
  classical
  let B : Set (Set ℂ) := { W : Set ℂ | (ofManifold ℂ ℂ).IsAnalyticSubset Wᶜ }
  have hU_mem : (Set.univ : Set ℂ) ∈ B := by
    change (ofManifold ℂ ℂ).IsAnalyticSubset Set.univᶜ
    rw [Set.compl_univ]; exact isAnalyticSubset_empty _
  have hBasis : @TopologicalSpace.IsTopologicalBasis ℂ (ofManifold ℂ ℂ).analyticZariskiTopology
      B := by
    rw [← Set.insert_eq_of_mem hU_mem]
    exact @TopologicalSpace.isTopologicalBasis_of_subbasis_of_inter ℂ
      (ofManifold ℂ ℂ).analyticZariskiTopology B rfl fun W₁ h₁ W₂ h₂ ↦ by
        change (ofManifold ℂ ℂ).IsAnalyticSubset (W₁ ∩ W₂)ᶜ
        rw [Set.compl_inter]; exact h₁.union h₂
  intro hOpen
  obtain ⟨W, hWB, h0W, hW_sub⟩ := (@TopologicalSpace.IsTopologicalBasis.isOpen_iff ℂ
    (ofManifold ℂ ℂ).analyticZariskiTopology (Metric.ball (0 : ℂ) 1) B hBasis).mp hOpen (0 : ℂ)
    (Metric.mem_ball_self zero_lt_one)
  let S : Set ℂ := Wᶜ
  have hS : (ofManifold ℂ ℂ).IsAnalyticSubset S := hWB
  have h0S : (0 : ℂ) ∉ S := fun h0 ↦ h0 h0W
  have hcompl : (Metric.ball (0 : ℂ) 1 : Set ℂ)ᶜ ⊆ S := fun _ hz hW ↦ hz (hW_sub hW)
  have hIntClosed : IsClosed (interior S) := closure_subset_iff_isClosed.mp fun p hp ↦ by
    obtain ⟨U, hpU, m, f, hf⟩ := hS p
    let U₀ : Opens ℂ := U
    obtain ⟨r, hr, hballU⟩ := Metric.isOpen_iff.mp U₀.isOpen p hpU
    obtain ⟨q, hq_ball, hq_int⟩ :=
      mem_closure_iff_nhds.mp hp (Metric.ball p r) (Metric.ball_mem_nhds p hr)
    refine mem_interior.mpr ⟨Metric.ball p r, fun z hz ↦ (hf z (hballU hz)).mpr fun i ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self hr⟩
    let F (w : ℂ) : ℂ := if hw : w ∈ U₀ then (f i : U₀ → ℂ) ⟨w, hw⟩ else 0
    have hFU : (fun u : U₀ ↦ F u.1) = (f i).1 := funext fun u ↦ by simp [F]
    have hF_an : AnalyticOnNhd ℂ F (Metric.ball p r) :=
      DifferentiableOn.analyticOnNhd (fun w hw ↦ (contMDiffAt_iff_contDiffAt.mp <|
        (contMDiffAt_subtype_iff (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ)) (n := ∞) (U := U₀) (f := F)
          (x := ⟨w, hballU hw⟩)).mp (by rw [hFU]; exact (f i).2 ⟨w, hballU hw⟩)).differentiableAt
            (by simp) |>.differentiableWithinAt) Metric.isOpen_ball
    have hF_ev : F =ᶠ[𝓝 q] 0 := by
      filter_upwards [(Metric.isOpen_ball.inter isOpen_interior).mem_nhds ⟨hq_ball, hq_int⟩]
        with w ⟨hw_ball, hw_int⟩
      have hwU : w ∈ U₀ := hballU hw_ball
      simp only [F, hwU, ↓reduceDIte, Pi.zero_apply]
      exact (evalAt_ofManifold ℂ ℂ U₀ w hwU (f i)).symm.trans
        ((hf w hwU).mp (interior_subset hw_int) i)
    have hFz : F z = 0 := hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball p r).isPreconnected hq_ball hF_ev hz
    have hzU : z ∈ U₀ := hballU hz
    exact (evalAt_ofManifold ℂ ℂ U₀ z hzU (f i)).trans
      (by simpa only [F, hzU, ↓reduceDIte] using hFz)
  have h2 : (2 : ℂ) ∈ interior S := mem_interior.mpr ⟨Metric.ball 2 (1 / 2), fun z hz ↦
    hcompl fun hz0 ↦ by
      have htri := dist_triangle (2 : ℂ) z 0
      rw [dist_zero_right, Complex.norm_ofNat] at htri
      rw [Metric.mem_ball, dist_comm] at hz; rw [Metric.mem_ball] at hz0; linarith,
    Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩
  have hUniv : interior S = Set.univ := IsClopen.eq_univ ⟨hIntClosed, isOpen_interior⟩ ⟨2, h2⟩
  exact h0S (interior_subset (hUniv ▸ Set.mem_univ (0 : ℂ)))

/-- On the complex affine line `ℂ^an`, the Euclidean topology is strictly finer than the analytic
Zariski topology. -/
theorem carrier_lt_analyticZariskiTopology_complex :
    (ofManifold ℂ ℂ).carrier.str < (ofManifold ℂ ℂ).analyticZariskiTopology :=
  lt_of_le_of_ne (le_analyticZariskiTopology _) fun h ↦
    not_isOpen_analyticZariskiTopology_unitBall
      (h ▸ (Metric.isOpen_ball : IsOpen (Metric.ball (0 : ℂ) 1)))
end AnalyticZariskiTopology

end ComplexAnalyticSpace
end AlgebraicGeometry
