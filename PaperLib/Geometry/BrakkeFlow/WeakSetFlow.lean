module

public import PaperLib.Geometry.BrakkeFlow.ParabolicGeometry
public import PaperLib.Geometry.DifferentialGeometry.MeanCurvature
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Boundary.Basic
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Classical Mean Curvature Flow, Weak Set Flow, and Level Set Flow

Canonical spacetime slice operations, classical mean curvature flow of compact hypersurfaces
(possibly with boundary) and their parabolic heat boundaries, Ilmanen–White weak set flows,
maximal level set flows, non-fattening, and shrinking-sphere witnesses in `ℝ^{n+1} × ℝ`
(`namespace MeasureTheory`).

## Main declarations

- **Spacetime time projection and slices**: `MeasureTheory.spacetimeTime`,
  `MeasureTheory.spacetimeSlice`, and their algebraic, order, topological, and parabolic-ball API.
- **Classical mean curvature flow**: `MeasureTheory.manifoldMeanCurvatureVector`,
  `MeasureTheory.IsClassicalMCFParam`, `MeasureTheory.classicalMCFTrack`,
  `MeasureTheory.classicalMCFHeatBoundary`, `MeasureTheory.IsClassicalMCF`.
- **Weak set flow and level set flow**: `MeasureTheory.IsWeakSetFlow`,
  `MeasureTheory.levelSetFlowComplementSeq`, `MeasureTheory.levelSetFlow`,
  `MeasureTheory.levelSetFlowSlice`, `MeasureTheory.IsNonFatteningLevelSetFlow`,
  `MeasureTheory.levelSetFlow_slice_zero`, `MeasureTheory.subset_levelSetFlow_of_isWeakSetFlow`.
- **Shrinking-sphere and separating witnesses**: `MeasureTheory.shrinkingSphereFlow`,
  `MeasureTheory.isClassicalMCFParam_shrinkingSphere`,
  `MeasureTheory.isClassicalMCF_shrinkingSphere`, `MeasureTheory.exists_isClassicalMCF`,
  `MeasureTheory.not_isClassicalMCF_singleton`, `MeasureTheory.not_isClassicalMCF_stationarySphere`,
  `MeasureTheory.levelSetFlow_empty_eq_empty`,
  `MeasureTheory.isNonFatteningLevelSetFlow_singleton`,
  `MeasureTheory.not_isNonFatteningLevelSetFlow_ball`.
-/

public section

open Filter Function Manifold Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold

namespace MeasureTheory

/-! ### Spacetime time projection and time slices -/

section SpacetimeSlices

variable {E : Type*}

/-- The temporal coordinate `t` of a spacetime point `X = (x, t) : E × ℝ`. -/
def spacetimeTime (X : E × ℝ) : ℝ := X.2

/-- Definitional unfolding of `MeasureTheory.spacetimeTime`. -/
theorem spacetimeTime_def (X : E × ℝ) : spacetimeTime X = X.2 := by simp [spacetimeTime]

/-- Evaluation of `MeasureTheory.spacetimeTime` on a pair `(x, t)`. -/
@[simp, grind =]
theorem spacetimeTime_apply (x : E) (t : ℝ) : spacetimeTime (x, t) = t := by
  simp [spacetimeTime]

/-- The time-`t` spatial slice `{x ∈ E | (x, t) ∈ S}` of a spacetime subset `S ⊆ E × ℝ`. -/
def spacetimeSlice (S : Set (E × ℝ)) (t : ℝ) : Set E := {x | (x, t) ∈ S}

/-- Definitional unfolding of `MeasureTheory.spacetimeSlice`. -/
theorem spacetimeSlice_def (S : Set (E × ℝ)) (t : ℝ) :
    spacetimeSlice S t = {x | (x, t) ∈ S} := by simp [spacetimeSlice]

/-- Characterization of membership in `MeasureTheory.spacetimeSlice`. -/
@[simp, grind =]
theorem mem_spacetimeSlice_iff (S : Set (E × ℝ)) (t : ℝ) (x : E) :
    x ∈ spacetimeSlice S t ↔ (x, t) ∈ S := by simp [spacetimeSlice]

/-- The time slice of the empty spacetime set is empty. -/
@[simp] theorem spacetimeSlice_empty (t : ℝ) : spacetimeSlice (∅ : Set (E × ℝ)) t = ∅ := by
  ext x; simp

/-- The time slice of the full spacetime is the full space. -/
@[simp] theorem spacetimeSlice_univ (t : ℝ) :
    spacetimeSlice (Set.univ : Set (E × ℝ)) t = Set.univ := by ext x; simp

/-- Time slices distribute over unions. -/
@[simp] theorem spacetimeSlice_union (S₁ S₂ : Set (E × ℝ)) (t : ℝ) :
    spacetimeSlice (S₁ ∪ S₂) t = spacetimeSlice S₁ t ∪ spacetimeSlice S₂ t := by ext x; simp

/-- Time slices distribute over intersections. -/
@[simp] theorem spacetimeSlice_inter (S₁ S₂ : Set (E × ℝ)) (t : ℝ) :
    spacetimeSlice (S₁ ∩ S₂) t = spacetimeSlice S₁ t ∩ spacetimeSlice S₂ t := by ext x; simp

/-- Time slices commute with complements. -/
@[simp] theorem spacetimeSlice_compl (S : Set (E × ℝ)) (t : ℝ) :
    spacetimeSlice Sᶜ t = (spacetimeSlice S t)ᶜ := by ext x; simp

/-- Time slices distribute over set differences. -/
@[simp] theorem spacetimeSlice_sdiff (S₁ S₂ : Set (E × ℝ)) (t : ℝ) :
    spacetimeSlice (S₁ \ S₂) t = spacetimeSlice S₁ t \ spacetimeSlice S₂ t := by ext x; simp

/-- Time slices commute with arbitrary unions. -/
@[simp] theorem spacetimeSlice_iUnion {ι : Sort*} (S : ι → Set (E × ℝ)) (t : ℝ) :
    spacetimeSlice (⋃ i, S i) t = ⋃ i, spacetimeSlice (S i) t := by ext x; simp

/-- Time slices commute with arbitrary intersections. -/
@[simp] theorem spacetimeSlice_iInter {ι : Sort*} (S : ι → Set (E × ℝ)) (t : ℝ) :
    spacetimeSlice (⋂ i, S i) t = ⋂ i, spacetimeSlice (S i) t := by ext x; simp

/-- Time slice of a Cartesian product `A ×ˢ B`. -/
@[simp] theorem spacetimeSlice_prod (A : Set E) (B : Set ℝ) (t : ℝ) :
    spacetimeSlice (A ×ˢ B) t = @ite (Set E) (t ∈ B) (Classical.propDecidable _) A ∅ := by
  ext x; by_cases ht : t ∈ B <;> simp [ht]

/-- Time slices are monotone in the spacetime set. -/
theorem spacetimeSlice_mono {S₁ S₂ : Set (E × ℝ)} (h : S₁ ⊆ S₂) (t : ℝ) :
    spacetimeSlice S₁ t ⊆ spacetimeSlice S₂ t := fun _ hx ↦ h hx

/-- Two spacetime subsets with identical time slices at all times are equal. -/
theorem ext_of_spacetimeSlice_eq {S₁ S₂ : Set (E × ℝ)}
    (h : ∀ t : ℝ, spacetimeSlice S₁ t = spacetimeSlice S₂ t) : S₁ = S₂ := by
  ext ⟨x, t⟩; exact Set.ext_iff.mp (h t) x

/-- Disjointness of spacetime sets is equivalent to disjointness of all time slices. -/
theorem disjoint_iff_spacetimeSlice (S₁ S₂ : Set (E × ℝ)) :
    Disjoint S₁ S₂ ↔ ∀ t : ℝ, Disjoint (spacetimeSlice S₁ t) (spacetimeSlice S₂ t) := by
  simp only [Set.disjoint_left, mem_spacetimeSlice_iff]
  exact ⟨fun h t x hx₁ hx₂ ↦ h hx₁ hx₂, fun h ⟨x, t⟩ hx₁ hx₂ ↦ h t hx₁ hx₂⟩

/-- Every time slice of a closed spacetime set is closed. -/
theorem isClosed_spacetimeSlice [TopologicalSpace E] {S : Set (E × ℝ)} (hS : IsClosed S)
    (t : ℝ) : IsClosed (spacetimeSlice S t) :=
  hS.preimage (continuous_id.prodMk continuous_const)

/-- Every time slice of an open spacetime set is open. -/
theorem isOpen_spacetimeSlice [TopologicalSpace E] {S : Set (E × ℝ)} (hS : IsOpen S)
    (t : ℝ) : IsOpen (spacetimeSlice S t) :=
  hS.preimage (continuous_id.prodMk continuous_const)

/-- Time slice of a parabolic ball `parabolicBall X r`. -/
theorem spacetimeSlice_parabolicBall [PseudoMetricSpace E] (X : E × ℝ) (r t : ℝ) :
    spacetimeSlice (parabolicBall X r) t =
      if t ∈ Set.Ioo (X.2 - r ^ 2) (X.2 + r ^ 2) then Metric.ball X.1 r else ∅ := by
  ext x; simp only [mem_spacetimeSlice_iff, mem_parabolicBall_iff, Set.mem_Ioo]
  split_ifs with ht <;> tauto

/-- Time slice of a parabolic ball at a time inside its temporal interval. -/
theorem spacetimeSlice_parabolicBall_of_mem [PseudoMetricSpace E] {X : E × ℝ} {r t : ℝ}
    (ht : t ∈ Set.Ioo (X.2 - r ^ 2) (X.2 + r ^ 2)) :
    spacetimeSlice (parabolicBall X r) t = Metric.ball X.1 r := by
  ext x; simp only [mem_spacetimeSlice_iff, mem_parabolicBall_iff, Metric.mem_ball]
  simp only [Set.mem_Ioo] at ht; tauto

/-- Time slice of a parabolic ball at a time outside its temporal interval. -/
theorem spacetimeSlice_parabolicBall_of_notMem [PseudoMetricSpace E] {X : E × ℝ} {r t : ℝ}
    (ht : t ∉ Set.Ioo (X.2 - r ^ 2) (X.2 + r ^ 2)) :
    spacetimeSlice (parabolicBall X r) t = ∅ := by
  ext x; simp only [mem_spacetimeSlice_iff, mem_parabolicBall_iff, Set.mem_empty_iff_false]
  simp only [Set.mem_Ioo] at ht; tauto

end SpacetimeSlices

/-! ### Classical mean curvature flow and parabolic heat boundary -/

section ClassicalMCF

private theorem meanCurvatureVector_const_add {V F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (c : F) (φ : V → F) (x : V) :
    TauCeti.meanCurvatureVector (fun u ↦ c + φ u) x = TauCeti.meanCurvatureVector φ x := by
  classical
  have hfderiv : fderiv ℝ (fun u ↦ c + φ u) = fderiv ℝ φ := by
    ext u v; simp [fderiv_const_add]
  by_cases hinj : Injective (fderiv ℝ φ x)
  · have hinj' : Injective (fderiv ℝ (fun u ↦ c + φ u) x) := by simpa [hfderiv] using hinj
    refine TauCeti.eq_meanCurvatureVector_iff.2 fun ν ↦ ?_
    rw [TauCeti.inner_meanCurvatureVector]
    have hs : TauCeti.shapeOperator (fun u ↦ c + φ u) x ν = TauCeti.shapeOperator φ x ν := by
      refine (TauCeti.eq_shapeOperator_iff hinj).2 fun v w ↦ ?_
      rw [← hfderiv, TauCeti.inner_fderiv_shapeOperator_apply hinj']
      simp [TauCeti.secondFundamentalForm_apply, hfderiv]
    rw [hs]
  · have hinj' : ¬ Injective (fderiv ℝ (fun u ↦ c + φ u) x) := by simpa [hfderiv] using hinj
    rw [TauCeti.meanCurvatureVector_of_not_injective hinj',
      TauCeti.meanCurvatureVector_of_not_injective hinj]

/-- The extrinsic mean curvature vector of `g : M → EuclideanSpace ℝ (Fin (n + 1))` at `p : M`,
computed in the preferred extended chart `extChartAt I p` via `TauCeti.meanCurvatureVector`. -/
noncomputable def manifoldMeanCurvatureVector {n : ℕ} {H M : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) [TopologicalSpace M]
    [ChartedSpace H M] (g : M → EuclideanSpace ℝ (Fin (n + 1))) (p : M) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  TauCeti.meanCurvatureVector
    (fun u : EuclideanSpace ℝ (Fin n) ↦ g ((extChartAt I p).symm u)) (extChartAt I p p)

/-- Definitional unfolding of `MeasureTheory.manifoldMeanCurvatureVector`. -/
theorem manifoldMeanCurvatureVector_def {n : ℕ} {H M : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) [TopologicalSpace M]
    [ChartedSpace H M] (g : M → EuclideanSpace ℝ (Fin (n + 1))) (p : M) :
    manifoldMeanCurvatureVector I g p =
      TauCeti.meanCurvatureVector
        (fun u : EuclideanSpace ℝ (Fin n) ↦ g ((extChartAt I p).symm u))
        (extChartAt I p p) := by simp [manifoldMeanCurvatureVector]

/-- At an interior point `p ∈ I.interior M` where `g` is `C¹`, `manifoldMeanCurvatureVector I g p`
lies in the normal space `(LinearMap.range (mfderiv I _ g p).toLinearMap)ᗮ`. -/
theorem manifoldMeanCurvatureVector_mem_orthogonal {n : ℕ} {H M : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M]
    {g : M → EuclideanSpace ℝ (Fin (n + 1))} {p : M} (hp : p ∈ I.interior M)
    (hg : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1 g p) :
    manifoldMeanCurvatureVector I g p ∈
      (LinearMap.range
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) g p).toLinearMap)ᗮ := by
  rw [manifoldMeanCurvatureVector_def, Submodule.mem_orthogonal']
  have hdiff : DifferentiableAt ℝ
      (fun u : EuclideanSpace ℝ (Fin n) ↦ g ((extChartAt I p).symm u)) (extChartAt I p p) :=
    (hg.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hp).differentiableAt one_ne_zero
  have hmf := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) (f := g)
    (mem_extChartAt_source p) hdiff
  rintro _ ⟨v, rfl⟩
  have hv := DFunLike.congr_fun hmf v
  rw [real_inner_comm]
  exact (TauCeti.meanCurvatureVector_mem_orthogonal _ _) _ ⟨_, hv.symm⟩

/-- Adding a constant ambient vector does not change `manifoldMeanCurvatureVector`. -/
theorem manifoldMeanCurvatureVector_add_const {n : ℕ} {H M : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) [TopologicalSpace M]
    [ChartedSpace H M] (c : EuclideanSpace ℝ (Fin (n + 1)))
    (g : M → EuclideanSpace ℝ (Fin (n + 1))) (p : M) :
    manifoldMeanCurvatureVector I (fun q ↦ c + g q) p =
      manifoldMeanCurvatureVector I g p := by
  simp only [manifoldMeanCurvatureVector_def]
  exact meanCurvatureVector_const_add c _ _

/-- A map `f : M × ℝ → EuclideanSpace ℝ (Fin (n + 1))` on a compact `n`-manifold `M` (possibly
with boundary) is a **classical mean curvature flow parametrization** on `[a, b]` if `a < b`, `f`
is continuous on `M × [a, b]` and smooth on `I.interior M × (a, b]`, each time slice `f(·, t)` is
injective on `M` and an immersion on `I.interior M`, and at every `(p, t) ∈ I.interior M × (a, b]`,
the normal projection of `∂ₜ f(p, t)` equals `manifoldMeanCurvatureVector I (fun q ↦ f (q, t)) p`.
-/
def IsClassicalMCFParam {n : ℕ} {H M : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) [TopologicalSpace M]
    [ChartedSpace H M]
    (a b : ℝ) (f : M × ℝ → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  a < b ∧ ContinuousOn f (Set.univ ×ˢ Set.Icc a b) ∧
    ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ f
      (I.interior M ×ˢ Set.Ioc a b) ∧
    (∀ t ∈ Set.Icc a b, Function.Injective (fun p : M ↦ f (p, t))) ∧
    (∀ t ∈ Set.Ioc a b, ∀ p ∈ I.interior M,
      Function.Injective
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (fun q ↦ f (q, t)) p)) ∧
    (∀ t ∈ Set.Ioc a b, ∀ p ∈ I.interior M,
      (LinearMap.range
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          (fun q ↦ f (q, t)) p).toLinearMap)ᗮ.starProjection
        (deriv (fun s ↦ f (p, s)) t) =
      manifoldMeanCurvatureVector I (fun q ↦ f (q, t)) p)

/-- Definitional unfolding of `MeasureTheory.IsClassicalMCFParam`. -/
theorem isClassicalMCFParam_def {n : ℕ} {H M : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) [TopologicalSpace M]
    [ChartedSpace H M]
    (a b : ℝ) (f : M × ℝ → EuclideanSpace ℝ (Fin (n + 1))) :
    IsClassicalMCFParam I a b f ↔
      a < b ∧ ContinuousOn f (Set.univ ×ˢ Set.Icc a b) ∧
      ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ f
        (I.interior M ×ˢ Set.Ioc a b) ∧
      (∀ t ∈ Set.Icc a b, Function.Injective (fun p : M ↦ f (p, t))) ∧
      (∀ t ∈ Set.Ioc a b, ∀ p ∈ I.interior M,
        Function.Injective
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (fun q ↦ f (q, t)) p)) ∧
      (∀ t ∈ Set.Ioc a b, ∀ p ∈ I.interior M,
        (LinearMap.range
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
            (fun q ↦ f (q, t)) p).toLinearMap)ᗮ.starProjection
          (deriv (fun s ↦ f (p, s)) t) =
        manifoldMeanCurvatureVector I (fun q ↦ f (q, t)) p) := by simp [IsClassicalMCFParam]

/-- The spacetime track `{(f(p, t), t) | p ∈ M, t ∈ [a, b]}` of a parametrized flow `f`. -/
def classicalMCFTrack {n : ℕ} {M : Type*} (a b : ℝ)
    (f : M × ℝ → EuclideanSpace ℝ (Fin (n + 1))) :
    Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :=
  {X | X.2 ∈ Set.Icc a b ∧ ∃ p : M, f (p, X.2) = X.1}

/-- Definitional unfolding of `MeasureTheory.classicalMCFTrack`. -/
theorem classicalMCFTrack_def {n : ℕ} {M : Type*} (a b : ℝ)
    (f : M × ℝ → EuclideanSpace ℝ (Fin (n + 1))) :
    classicalMCFTrack a b f = {X | X.2 ∈ Set.Icc a b ∧ ∃ p : M, f (p, X.2) = X.1} := by
  simp [classicalMCFTrack]

/-- Characterization of membership in `MeasureTheory.classicalMCFTrack`. -/
@[simp, grind =]
theorem mem_classicalMCFTrack_iff {n : ℕ} {M : Type*} (a b : ℝ)
    (f : M × ℝ → EuclideanSpace ℝ (Fin (n + 1)))
    (X : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :
    X ∈ classicalMCFTrack a b f ↔ X.2 ∈ Set.Icc a b ∧ ∃ p : M, f (p, X.2) = X.1 := by
  simp [classicalMCFTrack]

/-- Time slice of `MeasureTheory.classicalMCFTrack`. -/
theorem spacetimeSlice_classicalMCFTrack {n : ℕ} {M : Type*} (a b : ℝ)
    (f : M × ℝ → EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    spacetimeSlice (classicalMCFTrack a b f) t =
      if t ∈ Set.Icc a b then Set.range (fun p : M ↦ f (p, t)) else ∅ := by
  ext x; by_cases ht : t ∈ Set.Icc a b <;> simp [ht]

/-- The spacetime track of a continuous flow on a compact manifold over `[a, b]` is compact. -/
theorem isCompact_classicalMCFTrack {n : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {a b : ℝ} {f : M × ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ContinuousOn f (Set.univ ×ˢ Set.Icc a b)) : IsCompact (classicalMCFTrack a b f) := by
  have himg : classicalMCFTrack a b f =
      (fun q : M × ℝ ↦ (f q, q.2)) '' (Set.univ ×ˢ Set.Icc a b) := by
    ext ⟨x, t⟩
    simp only [mem_classicalMCFTrack_iff, Set.mem_image, Set.mem_prod, Set.mem_univ,
      true_and, Prod.mk.injEq]
    exact ⟨fun ⟨ht, p, hp⟩ ↦ ⟨(p, t), ht, hp, rfl⟩,
      fun ⟨⟨p, s⟩, hs, hp, hst⟩ ↦ ⟨hst ▸ hs, p, hst ▸ hp⟩⟩
  rw [himg]
  exact (isCompact_univ.prod isCompact_Icc).image_of_continuousOn (hf.prodMk continuousOn_snd)

/-- The spacetime track of a continuous flow on a compact manifold over `[a, b]` is closed. -/
theorem isClosed_classicalMCFTrack {n : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {a b : ℝ} {f : M × ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ContinuousOn f (Set.univ ×ˢ Set.Icc a b)) : IsClosed (classicalMCFTrack a b f) :=
  (isCompact_classicalMCFTrack hf).isClosed

/-- The parabolic heat boundary
`(f(M, a) × {a}) ∪ {(f(p, t), t) | p ∈ ∂M, t ∈ [a, b]}` of a flow `f` on `M × [a, b]`. -/
def classicalMCFHeatBoundary {n : ℕ} {H M : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) [TopologicalSpace M]
    [ChartedSpace H M] (a b : ℝ) (f : M × ℝ → EuclideanSpace ℝ (Fin (n + 1))) :
    Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :=
  {X | (X.2 = a ∧ ∃ p : M, f (p, a) = X.1) ∨
    (X.2 ∈ Set.Icc a b ∧ ∃ p ∈ I.boundary M, f (p, X.2) = X.1)}

/-- Definitional unfolding of `MeasureTheory.classicalMCFHeatBoundary`. -/
theorem classicalMCFHeatBoundary_def {n : ℕ} {H M : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) [TopologicalSpace M]
    [ChartedSpace H M] (a b : ℝ) (f : M × ℝ → EuclideanSpace ℝ (Fin (n + 1))) :
    classicalMCFHeatBoundary I a b f =
      {X | (X.2 = a ∧ ∃ p : M, f (p, a) = X.1) ∨
        (X.2 ∈ Set.Icc a b ∧ ∃ p ∈ I.boundary M, f (p, X.2) = X.1)} := by
  simp [classicalMCFHeatBoundary]

/-- Characterization of membership in `MeasureTheory.classicalMCFHeatBoundary`. -/
@[simp, grind =]
theorem mem_classicalMCFHeatBoundary_iff {n : ℕ} {H M : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) [TopologicalSpace M]
    [ChartedSpace H M] (a b : ℝ) (f : M × ℝ → EuclideanSpace ℝ (Fin (n + 1)))
    (X : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :
    X ∈ classicalMCFHeatBoundary I a b f ↔
      (X.2 = a ∧ ∃ p : M, f (p, a) = X.1) ∨
        (X.2 ∈ Set.Icc a b ∧ ∃ p ∈ I.boundary M, f (p, X.2) = X.1) := by
  simp [classicalMCFHeatBoundary]

/-- The parabolic heat boundary is contained in the spacetime track whenever `a ≤ b`. -/
theorem classicalMCFHeatBoundary_subset_classicalMCFTrack {n : ℕ} {H M : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
    [TopologicalSpace M] [ChartedSpace H M] {a b : ℝ} (hab : a ≤ b)
    (f : M × ℝ → EuclideanSpace ℝ (Fin (n + 1))) :
    classicalMCFHeatBoundary I a b f ⊆ classicalMCFTrack a b f := by
  rintro ⟨x, t⟩ (⟨rfl, p, hp⟩ | ⟨ht, p, _, hp⟩)
  · exact ⟨⟨le_rfl, hab⟩, p, hp⟩
  · exact ⟨ht, p, hp⟩

/-- For a boundaryless manifold, the parabolic heat boundary reduces to the initial time slice. -/
theorem classicalMCFHeatBoundary_of_boundaryless {n : ℕ} {H M : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) [TopologicalSpace M]
    [ChartedSpace H M] [BoundarylessManifold I M] (a b : ℝ)
    (f : M × ℝ → EuclideanSpace ℝ (Fin (n + 1))) :
    classicalMCFHeatBoundary I a b f = {X | X.2 = a ∧ ∃ p : M, f (p, a) = X.1} := by
  ext X; simp [ModelWithCorners.Boundaryless.boundary_eq_empty]

/-- The parabolic heat boundary of a continuous flow on a compact smooth manifold over `[a, b]`
with `a ≤ b` is compact. -/
theorem isCompact_classicalMCFHeatBoundary {n : ℕ} {H M : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) [TopologicalSpace M]
    [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
    (a b : ℝ) (hab : a ≤ b) {f : M × ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ContinuousOn f (Set.univ ×ˢ Set.Icc a b)) :
    IsCompact (classicalMCFHeatBoundary I a b f) := by
  have heq : classicalMCFHeatBoundary I a b f =
      ((fun q : M × ℝ ↦ (f q, q.2)) '' (Set.univ ×ˢ {a})) ∪
      ((fun q : M × ℝ ↦ (f q, q.2)) '' (I.boundary M ×ˢ Set.Icc a b)) := by
    ext ⟨x, t⟩
    simp only [mem_classicalMCFHeatBoundary_iff, Set.mem_union, Set.mem_image, Set.mem_prod,
      Set.mem_univ, Set.mem_singleton_iff, true_and, Prod.mk.injEq]
    constructor
    · rintro (⟨ht, p, hp⟩ | ⟨ht, p, hpB, hp⟩)
      · exact Or.inl ⟨(p, t), ht, ht ▸ hp, rfl⟩
      · exact Or.inr ⟨(p, t), ⟨hpB, ht⟩, hp, rfl⟩
    · rintro (⟨⟨p, s⟩, hs, hp, rfl⟩ | ⟨⟨p, s⟩, ⟨hpB, hs⟩, hp, rfl⟩)
      · exact Or.inl ⟨hs, p, hs ▸ hp⟩
      · exact Or.inr ⟨hs, p, hpB, hp⟩
  rw [heq]
  have h1 : IsCompact ((fun q : M × ℝ ↦ (f q, q.2)) '' (Set.univ ×ˢ {a})) :=
    (isCompact_univ.prod isCompact_singleton).image_of_continuousOn
      ((hf.mono (Set.prod_mono_right (Set.singleton_subset_iff.2 ⟨le_rfl, hab⟩))).prodMk
        continuousOn_snd)
  have hB : IsClosed (I.boundary M) := by
    rw [← ModelWithCorners.compl_interior, isClosed_compl_iff]
    exact I.isOpen_interior (n := ∞) (by simp)
  have h2 : IsCompact ((fun q : M × ℝ ↦ (f q, q.2)) '' (I.boundary M ×ˢ Set.Icc a b)) :=
    (hB.isCompact.prod isCompact_Icc).image_of_continuousOn
      ((hf.mono (Set.prod_mono_left (Set.subset_univ _))).prodMk continuousOn_snd)
  exact h1.union h2

/-- The parabolic heat boundary of a continuous flow on a compact smooth manifold over `[a, b]`
with `a ≤ b` is closed. -/
theorem isClosed_classicalMCFHeatBoundary {n : ℕ} {H M : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) [TopologicalSpace M]
    [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
    (a b : ℝ) (hab : a ≤ b) {f : M × ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ContinuousOn f (Set.univ ×ˢ Set.Icc a b)) :
    IsClosed (classicalMCFHeatBoundary I a b f) :=
  (isCompact_classicalMCFHeatBoundary I a b hab hf).isClosed

/-- A pair `(M_track, B_track)` of spacetime sets in `ℝ^{n+1} × ℝ` is a **classical mean
curvature flow** (track and parabolic heat boundary) if there exist a compact `n`-manifold `M`
(possibly with boundary) and a classical MCF parametrization `f` on `[a, b]` with track `M_track`
and heat boundary `B_track`. -/
def IsClassicalMCF {n : ℕ} (M_track B_track : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) :
    Prop :=
  ∃ (H M : Type) (_ : TopologicalSpace H)
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
    (_ : TopologicalSpace M) (_ : ChartedSpace H M) (_ : CompactSpace M)
    (_ : IsManifold I ∞ M) (a b : ℝ) (f : M × ℝ → EuclideanSpace ℝ (Fin (n + 1))),
    IsClassicalMCFParam I a b f ∧
      M_track = classicalMCFTrack a b f ∧ B_track = classicalMCFHeatBoundary I a b f

/-- Definitional unfolding of `MeasureTheory.IsClassicalMCF`. -/
theorem isClassicalMCF_def {n : ℕ}
    (M_track B_track : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) :
    IsClassicalMCF M_track B_track ↔
      ∃ (H M : Type) (_ : TopologicalSpace H)
        (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
        (_ : TopologicalSpace M) (_ : ChartedSpace H M) (_ : CompactSpace M)
        (_ : IsManifold I ∞ M) (a b : ℝ) (f : M × ℝ → EuclideanSpace ℝ (Fin (n + 1))),
        IsClassicalMCFParam I a b f ∧
          M_track = classicalMCFTrack a b f ∧ B_track = classicalMCFHeatBoundary I a b f := by
  simp [IsClassicalMCF]

/-- The heat boundary of a classical mean curvature flow is contained in its spacetime track. -/
theorem IsClassicalMCF.heatBoundary_subset {n : ℕ}
    {M_track B_track : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)}
    (h : IsClassicalMCF M_track B_track) : B_track ⊆ M_track := by
  rcases (isClassicalMCF_def M_track B_track).1 h with
    ⟨H, M, _, I, _, _, _, _, a, b, f, hf, rfl, rfl⟩
  exact classicalMCFHeatBoundary_subset_classicalMCFTrack I hf.1.le f

/-- The spacetime track of a classical mean curvature flow is compact. -/
theorem IsClassicalMCF.isCompact_track {n : ℕ}
    {M_track B_track : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)}
    (h : IsClassicalMCF M_track B_track) : IsCompact M_track := by
  rcases (isClassicalMCF_def M_track B_track).1 h with
    ⟨H, M, _, I, _, _, _, _, a, b, f, hf, rfl, rfl⟩
  exact isCompact_classicalMCFTrack hf.2.1

/-- The spacetime track of a classical mean curvature flow is closed. -/
theorem IsClassicalMCF.isClosed_track {n : ℕ}
    {M_track B_track : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)}
    (h : IsClassicalMCF M_track B_track) : IsClosed M_track :=
  h.isCompact_track.isClosed

/-- The parabolic heat boundary of a classical mean curvature flow is compact. -/
theorem IsClassicalMCF.isCompact_heatBoundary {n : ℕ}
    {M_track B_track : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)}
    (h : IsClassicalMCF M_track B_track) : IsCompact B_track := by
  rcases (isClassicalMCF_def M_track B_track).1 h with
    ⟨H, M, _, I, _, _, _, _, a, b, f, hf, rfl, rfl⟩
  exact isCompact_classicalMCFHeatBoundary I a b hf.1.le hf.2.1

/-- The parabolic heat boundary of a classical mean curvature flow is closed. -/
theorem IsClassicalMCF.isClosed_heatBoundary {n : ℕ}
    {M_track B_track : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)}
    (h : IsClassicalMCF M_track B_track) : IsClosed B_track :=
  h.isCompact_heatBoundary.isClosed

end ClassicalMCF

/-! ### Weak set flow, level set flow, and non-fattening -/

section WeakAndLevelSetFlow

/-- A spacetime subset `M ⊆ ℝ^{n+1} × ℝ` is a **weak set flow** generated by `Γ` if its time-`0`
slice equals `spacetimeSlice Γ 0` and it avoids every classical mean curvature flow `M'` whose
parabolic heat boundary `B'` is disjoint from `M` and whose track `M'` is disjoint from `Γ`. -/
def IsWeakSetFlow {n : ℕ} (Γ M : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) : Prop :=
  spacetimeSlice M 0 = spacetimeSlice Γ 0 ∧
    ∀ (M' B' : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)),
      IsClassicalMCF M' B' → Disjoint B' M → Disjoint M' Γ → Disjoint M' M

/-- Definitional unfolding of `MeasureTheory.IsWeakSetFlow`. -/
theorem isWeakSetFlow_def {n : ℕ} (Γ M : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) :
    IsWeakSetFlow Γ M ↔
      spacetimeSlice M 0 = spacetimeSlice Γ 0 ∧
        ∀ (M' B' : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)),
          IsClassicalMCF M' B' → Disjoint B' M → Disjoint M' Γ → Disjoint M' M := by
  simp [IsWeakSetFlow]

/-- A weak set flow matches the initial time-`0` slice of its generator. -/
theorem IsWeakSetFlow.slice_zero {n : ℕ}
    {Γ M : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)} (h : IsWeakSetFlow Γ M) :
    spacetimeSlice M 0 = spacetimeSlice Γ 0 := h.1

/-- Avoidance principle for a weak set flow against classical mean curvature flows. -/
theorem IsWeakSetFlow.avoid {n : ℕ}
    {Γ M : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)} (h : IsWeakSetFlow Γ M)
    {M' B' : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)}
    (hMCF : IsClassicalMCF M' B') (hBM : Disjoint B' M) (hMG : Disjoint M' Γ) :
    Disjoint M' M := h.2 M' B' hMCF hBM hMG

/-- The empty spacetime set is a weak set flow generated by `∅`. -/
theorem isWeakSetFlow_empty (n : ℕ) :
    IsWeakSetFlow (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) ∅ :=
  ⟨rfl, fun _ _ _ _ _ ↦ disjoint_bot_right⟩

/-- The full spacetime is a weak set flow generated by `Set.univ`. -/
theorem isWeakSetFlow_univ (n : ℕ) :
    IsWeakSetFlow (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) Set.univ :=
  ⟨rfl, fun _ _ _ _ hMG ↦ by simpa using hMG⟩

/-- The time-`0` slice `spacetimeSlice Γ 0 ×ˢ {0}` is always a weak set flow generated by `Γ`. -/
theorem isWeakSetFlow_slice_zero_prod_singleton {n : ℕ}
    (Γ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) :
    IsWeakSetFlow Γ (spacetimeSlice Γ 0 ×ˢ {(0 : ℝ)}) := by
  refine ⟨by ext x; simp, fun M' B' _ _ hMG ↦ ?_⟩
  rw [Set.disjoint_left]
  rintro ⟨x, t⟩ hxM' ⟨hx0, rfl⟩
  exact Set.disjoint_left.1 hMG hxM' hx0

/-- The upper half-spacetime `Set.univ ×ˢ Set.Ici 0` is a weak set flow generated by
`Set.univ ×ˢ {0}`. -/
theorem isWeakSetFlow_univ_prod_Ici (n : ℕ) :
    IsWeakSetFlow
      (Set.univ ×ˢ {(0 : ℝ)} : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ))
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
  refine ⟨by ext x; simp, fun M' B' hMCF hBM hMG ↦ ?_⟩
  rcases (isClassicalMCF_def M' B').1 hMCF with
    ⟨H, M, _, I, _, _, _, _, a, b, f, hf, rfl, rfl⟩
  rw [Set.disjoint_left]
  rintro ⟨x, t⟩ ⟨⟨hab_t, ht_b⟩, p, _⟩ ⟨_, ht0⟩
  rcases lt_or_ge 0 a with ha | ha
  · exact Set.disjoint_left.1 hBM
      ((mem_classicalMCFHeatBoundary_iff I a b f (f (p, a), a)).2 (Or.inl ⟨rfl, p, rfl⟩))
      ⟨Set.mem_univ _, ha.le⟩
  · exact Set.disjoint_left.1 hMG
      ((mem_classicalMCFTrack_iff a b f (f (p, 0), 0)).2 ⟨⟨ha, ht0.trans ht_b⟩, p, rfl⟩)
      ⟨Set.mem_univ _, rfl⟩

/-- The union of two weak set flows is a weak set flow generated by the union of their
generators. -/
theorem IsWeakSetFlow.union {n : ℕ}
    {Γ₁ Γ₂ M₁ M₂ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)}
    (h₁ : IsWeakSetFlow Γ₁ M₁) (h₂ : IsWeakSetFlow Γ₂ M₂) :
    IsWeakSetFlow (Γ₁ ∪ Γ₂) (M₁ ∪ M₂) := by
  refine ⟨?_, fun M' B' hMCF hBM hMG ↦ ?_⟩
  · rw [spacetimeSlice_union, spacetimeSlice_union, h₁.slice_zero, h₂.slice_zero]
  · rw [disjoint_union_right] at hBM hMG ⊢
    exact ⟨h₁.avoid hMCF hBM.1 hMG.1, h₂.avoid hMCF hBM.2 hMG.2⟩

/-- The inductive complement sequence `W_k(Γ)` defining the maximal level set flow of `Γ`. -/
def levelSetFlowComplementSeq {n : ℕ}
    (Γ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) :
    ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)
  | 0 => {X | X.2 = 0 ∧ X ∉ Γ}
  | k + 1 => levelSetFlowComplementSeq Γ k ∪
      ⋃ (M' : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ))
        (B' : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ))
        (_ : IsClassicalMCF M' B' ∧ Disjoint M' Γ ∧ B' ⊆ levelSetFlowComplementSeq Γ k),
        M'

/-- Base case `k = 0` of `MeasureTheory.levelSetFlowComplementSeq`. -/
@[simp] theorem levelSetFlowComplementSeq_zero {n : ℕ}
    (Γ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) :
    levelSetFlowComplementSeq Γ 0 = {X | X.2 = 0 ∧ X ∉ Γ} := by
  simp [levelSetFlowComplementSeq]

/-- Inductive step of `MeasureTheory.levelSetFlowComplementSeq`. -/
theorem levelSetFlowComplementSeq_succ {n : ℕ}
    (Γ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) (k : ℕ) :
    levelSetFlowComplementSeq Γ (k + 1) =
      levelSetFlowComplementSeq Γ k ∪
        ⋃ (M' : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ))
          (B' : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ))
          (_ : IsClassicalMCF M' B' ∧ Disjoint M' Γ ∧ B' ⊆ levelSetFlowComplementSeq Γ k),
          M' := by simp [levelSetFlowComplementSeq]

/-- `levelSetFlowComplementSeq Γ` is monotone in the step index `k`. -/
theorem levelSetFlowComplementSeq_mono {n : ℕ}
    (Γ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) {k m : ℕ} (hkm : k ≤ m) :
    levelSetFlowComplementSeq Γ k ⊆ levelSetFlowComplementSeq Γ m := by
  induction hkm with
  | refl => exact Subset.rfl
  | @step m _ ih =>
    intro X hX; rw [levelSetFlowComplementSeq_succ]; exact Or.inl (ih hX)

/-- `levelSetFlowComplementSeq` is antitone in the spacetime generator `Γ`. -/
theorem levelSetFlowComplementSeq_antitone_set {n : ℕ}
    {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)} (hΓ : Γ₁ ⊆ Γ₂) (k : ℕ) :
    levelSetFlowComplementSeq Γ₂ k ⊆ levelSetFlowComplementSeq Γ₁ k := by
  induction k with
  | zero => rintro X ⟨h0, hnot⟩; exact ⟨h0, fun h ↦ hnot (hΓ h)⟩
  | succ k ih =>
    intro X hX; rw [levelSetFlowComplementSeq_succ] at hX ⊢
    rcases hX with hX | hX
    · exact Or.inl (ih hX)
    · simp only [Set.mem_iUnion, exists_prop] at hX
      rcases hX with ⟨M', B', ⟨hMCF, hMG, hBW⟩, hXM'⟩
      exact Or.inr (Set.mem_iUnion.2 ⟨M', Set.mem_iUnion.2 ⟨B',
        Set.mem_iUnion.2 ⟨⟨hMCF, hMG.mono_right hΓ, hBW.trans ih⟩, hXM'⟩⟩⟩)

/-- Every weak set flow `M` generated by `Γ` is disjoint from every `levelSetFlowComplementSeq Γ k`.
-/
theorem disjoint_levelSetFlowComplementSeq_of_isWeakSetFlow {n : ℕ}
    {Γ M : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)} (hM : IsWeakSetFlow Γ M) (k : ℕ) :
    Disjoint (levelSetFlowComplementSeq Γ k) M := by
  induction k with
  | zero =>
    rw [levelSetFlowComplementSeq_zero, Set.disjoint_left]
    rintro ⟨x, t⟩ ⟨rfl, hxΓ⟩ hxM
    have hx0 : x ∈ spacetimeSlice M 0 := hxM
    rw [hM.slice_zero] at hx0; exact hxΓ hx0
  | succ k ih =>
    rw [levelSetFlowComplementSeq_succ, disjoint_union_left]
    refine ⟨ih, ?_⟩
    simp only [Set.disjoint_iUnion_left]
    rintro M' B' ⟨hMCF, hMG, hBW⟩
    exact hM.avoid hMCF (Disjoint.mono_left hBW ih) hMG

/-- The **level set flow** generated by `Γ ⊆ ℝ^{n+1} × ℝ`: the complement in `ℝ^{n+1} × [0, ∞)`
of `⋃ k : ℕ, levelSetFlowComplementSeq Γ k`. -/
def levelSetFlow {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) :
    Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :=
  (Set.univ ×ˢ Set.Ici (0 : ℝ)) \ ⋃ k : ℕ, levelSetFlowComplementSeq Γ k

/-- Definitional unfolding of `MeasureTheory.levelSetFlow`. -/
theorem levelSetFlow_def {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) :
    levelSetFlow Γ =
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) \ ⋃ k : ℕ, levelSetFlowComplementSeq Γ k := by
  simp [levelSetFlow]

/-- Characterization of membership in `MeasureTheory.levelSetFlow`. -/
@[simp, grind =]
theorem mem_levelSetFlow_iff {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ))
    (X : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :
    X ∈ levelSetFlow Γ ↔ 0 ≤ X.2 ∧ ∀ k : ℕ, X ∉ levelSetFlowComplementSeq Γ k := by
  simp [levelSetFlow, Set.mem_prod, Set.mem_Ici, Set.mem_iUnion]

/-- `levelSetFlow Γ` is contained in the upper half-spacetime `Set.univ ×ˢ Set.Ici 0`. -/
theorem levelSetFlow_subset_univ_Ici {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) :
    levelSetFlow Γ ⊆ Set.univ ×ˢ Set.Ici (0 : ℝ) := fun X hX ↦
  ⟨Set.mem_univ _, ((mem_levelSetFlow_iff Γ X).1 hX).1⟩

/-- `levelSetFlow` is monotone in the spacetime generator `Γ`. -/
theorem levelSetFlow_mono {n : ℕ}
    {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)} (hΓ : Γ₁ ⊆ Γ₂) :
    levelSetFlow Γ₁ ⊆ levelSetFlow Γ₂ := fun X hX ↦ by
  rw [mem_levelSetFlow_iff] at hX ⊢
  exact ⟨hX.1, fun k hk ↦ hX.2 k (levelSetFlowComplementSeq_antitone_set hΓ k hk)⟩

private theorem disjoint_levelSetFlowComplementSeq_slice_zero {n : ℕ}
    (Γ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) (k : ℕ) :
    Disjoint (levelSetFlowComplementSeq Γ k) {X | X.2 = 0 ∧ X ∈ Γ} := by
  induction k with
  | zero =>
    rw [levelSetFlowComplementSeq_zero, Set.disjoint_left]
    rintro X ⟨_, hnot⟩ ⟨_, hmem⟩
    exact hnot hmem
  | succ k ih =>
    rw [levelSetFlowComplementSeq_succ, disjoint_union_left]
    refine ⟨ih, ?_⟩
    simp only [Set.disjoint_iUnion_left]
    rintro M' B' ⟨_, hMG, _⟩; exact hMG.mono_right fun _ h ↦ h.2

/-- The time-`0` slice of `levelSetFlow Γ` equals `spacetimeSlice Γ 0`. -/
theorem levelSetFlow_slice_zero {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) :
    spacetimeSlice (levelSetFlow Γ) 0 = spacetimeSlice Γ 0 := by
  ext x
  simp only [mem_spacetimeSlice_iff, mem_levelSetFlow_iff, le_refl, true_and]
  exact ⟨fun h ↦ by by_contra hx; exact h 0 ⟨rfl, hx⟩,
    fun hx k hk ↦ Set.disjoint_left.1 (disjoint_levelSetFlowComplementSeq_slice_zero Γ k)
      hk ⟨rfl, hx⟩⟩

/-- Every weak set flow contained in `ℝ^{n+1} × [0, ∞)` is contained in `levelSetFlow Γ`:
`levelSetFlow Γ` is the largest weak set flow in `ℝ^{n+1} × [0, ∞)`. -/
theorem subset_levelSetFlow_of_isWeakSetFlow {n : ℕ}
    {Γ M : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)}
    (hsub : M ⊆ Set.univ ×ˢ Set.Ici (0 : ℝ)) (hM : IsWeakSetFlow Γ M) :
    M ⊆ levelSetFlow Γ := fun X hX ↦
  (mem_levelSetFlow_iff Γ X).2 ⟨(hsub hX).2, fun k hk ↦
    Set.disjoint_left.1 (disjoint_levelSetFlowComplementSeq_of_isWeakSetFlow hM k) hk hX⟩

/-- A classical MCF disjoint from `Γ` whose heat boundary lies in `levelSetFlowComplementSeq Γ k`
is disjoint from `levelSetFlow Γ`. -/
theorem disjoint_levelSetFlow_of_isClassicalMCF {n : ℕ}
    {Γ M' B' : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)}
    (hMCF : IsClassicalMCF M' B') (hMG : Disjoint M' Γ)
    (hBW : ∃ k : ℕ, B' ⊆ levelSetFlowComplementSeq Γ k) :
    Disjoint M' (levelSetFlow Γ) := by
  rcases hBW with ⟨k, hk⟩
  rw [Set.disjoint_left]
  intro X hXM' hXL
  apply ((mem_levelSetFlow_iff Γ X).1 hXL).2 (k + 1)
  rw [levelSetFlowComplementSeq_succ]
  exact Or.inr (Set.mem_iUnion.2 ⟨M', Set.mem_iUnion.2 ⟨B',
    Set.mem_iUnion.2 ⟨⟨hMCF, hMG, hk⟩, hXM'⟩⟩⟩)

/-- The time-`t` slice of the level set flow starting from `Γ₀ ⊆ ℝ^{n+1}` at `t = 0`. -/
def levelSetFlowSlice {n : ℕ} (Γ₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  spacetimeSlice (levelSetFlow (Γ₀ ×ˢ {(0 : ℝ)})) t

/-- Definitional unfolding of `MeasureTheory.levelSetFlowSlice`. -/
theorem levelSetFlowSlice_def {n : ℕ} (Γ₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) (t : ℝ) :
    levelSetFlowSlice Γ₀ t = spacetimeSlice (levelSetFlow (Γ₀ ×ˢ {(0 : ℝ)})) t := by
  simp [levelSetFlowSlice]

/-- Characterization of membership in `MeasureTheory.levelSetFlowSlice`. -/
@[simp, grind =]
theorem mem_levelSetFlowSlice_iff {n : ℕ} (Γ₀ : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x ∈ levelSetFlowSlice Γ₀ t ↔ (x, t) ∈ levelSetFlow (Γ₀ ×ˢ {(0 : ℝ)}) := by
  simp [levelSetFlowSlice]

/-- `levelSetFlowSlice` is monotone in the initial set `Γ₀`. -/
theorem levelSetFlowSlice_mono {n : ℕ}
    {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΓ : Γ₁ ⊆ Γ₂) (t : ℝ) :
    levelSetFlowSlice Γ₁ t ⊆ levelSetFlowSlice Γ₂ t :=
  spacetimeSlice_mono (levelSetFlow_mono (Set.prod_mono_left hΓ)) t

/-- For `t < 0`, `levelSetFlowSlice Γ₀ t` is empty. -/
theorem levelSetFlowSlice_eq_empty_of_neg {n : ℕ}
    (Γ₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) {t : ℝ} (ht : t < 0) :
    levelSetFlowSlice Γ₀ t = ∅ := by
  ext x; simp only [mem_levelSetFlowSlice_iff, mem_levelSetFlow_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  exact fun h0 ↦ False.elim (not_le_of_gt ht h0)

/-- At `t = 0`, `levelSetFlowSlice Γ₀ 0` equals `Γ₀`. -/
@[simp] theorem levelSetFlowSlice_zero {n : ℕ} (Γ₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    levelSetFlowSlice Γ₀ 0 = Γ₀ := by
  rw [levelSetFlowSlice_def, levelSetFlow_slice_zero]; ext x; simp

/-- For `Γ₀ = Set.univ`, `levelSetFlowSlice Set.univ t = Set.univ` for all `0 ≤ t`. -/
theorem levelSetFlowSlice_univ {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    levelSetFlowSlice (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) t = Set.univ := by
  ext x; simp only [mem_levelSetFlowSlice_iff, Set.mem_univ, iff_true]
  exact subset_levelSetFlow_of_isWeakSetFlow Subset.rfl (isWeakSetFlow_univ_prod_Ici n)
    ⟨Set.mem_univ x, ht⟩

/-- An initial set `Γ₀ ⊆ ℝ^{n+1}` has a **non-fattening level set flow** if
`interior (levelSetFlowSlice Γ₀ t) = ∅` for every `t ≥ 0`. -/
def IsNonFatteningLevelSetFlow {n : ℕ} (Γ₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ∀ t : ℝ, 0 ≤ t → interior (levelSetFlowSlice Γ₀ t) = ∅

/-- Definitional unfolding of `MeasureTheory.IsNonFatteningLevelSetFlow`. -/
theorem isNonFatteningLevelSetFlow_def {n : ℕ}
    (Γ₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsNonFatteningLevelSetFlow Γ₀ ↔
      ∀ t : ℝ, 0 ≤ t → interior (levelSetFlowSlice Γ₀ t) = ∅ := by
  simp [IsNonFatteningLevelSetFlow]

/-- Any initial set `Γ₀` with nonempty interior fails `IsNonFatteningLevelSetFlow`. -/
theorem not_isNonFatteningLevelSetFlow_of_interior_nonempty {n : ℕ}
    {Γ₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : (interior Γ₀).Nonempty) :
    ¬ IsNonFatteningLevelSetFlow Γ₀ := fun hnf ↦
  h.ne_empty (by simpa using hnf 0 le_rfl)

end WeakAndLevelSetFlow

/-! ### Shrinking sphere classical MCF and positive/negative witnesses -/

section Witnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private theorem eq_zero_of_finrank_eq_one_of_inner_eq_zero {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [Module.Finite ℝ W] (hdim : Module.finrank ℝ W = 1) {z w : W}
    (hz : z ≠ 0) (hzw : inner ℝ z w = 0) : w = 0 := by
  by_contra hw
  have hli : LinearIndependent ℝ ![z, w] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun j ↦ ?_) (fun j k hjk ↦ ?_)
    · fin_cases j <;> assumption
    · fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · exact hzw
      · rw [real_inner_comm]; exact hzw
      · exact absurd rfl hjk
  have h2le : 2 ≤ Module.finrank ℝ W := by simpa using hli.fintype_card_le_finrank
  omega

private theorem meanCurvatureVector_eq_of_mem_sphere_zero {n : ℕ}
    {i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hi : ContDiffAt ℝ 2 i x) (hinj : Injective (fderiv ℝ i x))
    (hsphere : ∀ᶠ u in 𝓝 x, ‖i u‖ = r) :
    TauCeti.meanCurvatureVector i x = (-(n : ℝ) / r ^ 2) • i x := by
  have hsq : (fun u ↦ inner ℝ (i u) (i u)) =ᶠ[𝓝 x] fun _ ↦ r ^ 2 :=
    hsphere.mono fun u hu ↦ by dsimp only; rw [real_inner_self_eq_norm_sq, hu]
  have hcont2 : ∀ᶠ u in 𝓝 x, ContDiffAt ℝ 2 i u := hi.eventually (by simp)
  have horth_nhds : ∀ w : EuclideanSpace ℝ (Fin n),
      (fun u ↦ inner ℝ (i u) (fderiv ℝ i u w)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    intro w
    filter_upwards [hcont2, hsq.fderiv (𝕜 := ℝ)] with u hu hderiv
    have hdu : DifferentiableAt ℝ i u := hu.differentiableAt (by norm_num)
    have hinner := hdu.hasFDerivAt.inner ℝ hdu.hasFDerivAt
    have h0 : fderiv ℝ (fun y ↦ inner ℝ (i y) (i y)) u = 0 := by
      rw [hderiv]; exact fderiv_const_apply (E := EuclideanSpace ℝ (Fin n)) (r ^ 2)
    have hw0 := DFunLike.congr_fun (hinner.fderiv.symm.trans h0) w
    simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
      zero_apply] at hw0
    rw [real_inner_comm (i u) (fderiv ℝ i u w)] at hw0
    linarith
  have hix_orth : i x ∈ (fderiv ℝ i x).rangeᗮ := by
    rw [Submodule.mem_orthogonal']; rintro _ ⟨w, rfl⟩
    simpa [real_inner_comm] using (horth_nhds w).self_of_nhds
  have h2nd : ∀ v w : EuclideanSpace ℝ (Fin n),
      inner ℝ (i x) (TauCeti.secondFundamentalForm ℝ i x v w) =
        -inner ℝ (fderiv ℝ i x v) (fderiv ℝ i x w) := by
    intro v w
    rw [TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hix_orth v w]
    have hdi : DifferentiableAt ℝ i x := hi.differentiableAt (by norm_num)
    have hd2i : DifferentiableAt ℝ (fderiv ℝ i) x :=
      (hi.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hinner := hdi.hasFDerivAt.inner ℝ (hd2i.clm_apply (differentiableAt_const w)).hasFDerivAt
    have h0 : fderiv ℝ (fun u ↦ inner ℝ (i u) (fderiv ℝ i u w)) x = 0 := by
      rw [(horth_nhds w).fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    have hv0 := DFunLike.congr_fun (hinner.fderiv.symm.trans h0) v
    simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
      fderiv_clm_apply hd2i (differentiableAt_const w), fderiv_const_apply,
      ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply, zero_apply] at hv0
    exact eq_neg_of_add_eq_zero_left hv0
  let b := stdOrthonormalBasis ℝ (fderiv ℝ i x).range
  let e := fun k ↦
    (LinearEquiv.ofInjective (fderiv ℝ i x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (n + 1))) hinj).symm (b k)
  have he (k) : fderiv ℝ i x (e k) = b k :=
    LinearEquiv.ofInjective_symm_apply
      (f := (fderiv ℝ i x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
      (h := hinj) (b k)
  have hrank : Module.finrank ℝ (fderiv ℝ i x).range = n := by
    rw [← LinearEquiv.finrank_eq
      (LinearEquiv.ofInjective (fderiv ℝ i x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))) hinj), finrank_euclideanSpace_fin]
  have hinner_H : inner ℝ (i x) (TauCeti.meanCurvatureVector i x) = -(n : ℝ) := by
    rw [TauCeti.meanCurvatureVector_def hinj, inner_sum]
    have hterm (k) : inner ℝ (i x) (TauCeti.secondFundamentalForm ℝ i x (e k) (e k)) = -1 := by
      rw [h2nd, he k, ← Submodule.coe_inner, real_inner_self_eq_norm_sq,
        b.orthonormal.norm_eq_one k, one_pow]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hrank, nsmul_eq_mul, mul_neg_one]
  let W := (fderiv ℝ i x).rangeᗮ
  have hdimW : Module.finrank ℝ W = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (fderiv ℝ i x).range
    change Module.finrank ℝ (fderiv ℝ i x).range + Module.finrank ℝ W =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) at hsum
    rw [hrank, finrank_euclideanSpace_fin] at hsum; omega
  let z : W := ⟨i x, hix_orth⟩
  let w : W := ⟨TauCeti.meanCurvatureVector i x, TauCeti.meanCurvatureVector_mem_orthogonal i x⟩
  have hzz : inner ℝ z z = r ^ 2 := hsq.self_of_nhds
  have hzne : z ≠ 0 := fun hz0 ↦ by
    have : (0 : ℝ) = r ^ 2 := by simpa [hz0] using hzz
    linarith [sq_pos_of_pos hr]
  have horth_zw : inner ℝ z (w - (-(n : ℝ) / r ^ 2) • z) = 0 := by
    have hzz' : inner ℝ (z : EuclideanSpace ℝ (Fin (n + 1))) z = r ^ 2 := hzz
    rw [inner_sub_right, real_inner_smul_right, Submodule.coe_inner, Submodule.coe_inner,
      hinner_H, hzz']
    field_simp; ring
  exact congrArg Subtype.val
    (sub_eq_zero.1 (eq_zero_of_finrank_eq_one_of_inner_eq_zero hdimW hzne horth_zw))

private theorem meanCurvatureVector_eq_of_mem_sphere {n : ℕ}
    {i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin n)} (c : EuclideanSpace ℝ (Fin (n + 1)))
    {r : ℝ} (hr : 0 < r) (hi : ContDiffAt ℝ 2 i x) (hinj : Injective (fderiv ℝ i x))
    (hsphere : ∀ᶠ u in 𝓝 x, ‖i u - c‖ = r) :
    TauCeti.meanCurvatureVector i x = (-(n : ℝ) / r ^ 2) • (i x - c) := by
  have hg : ContDiffAt ℝ 2 (fun u ↦ i u - c) x := hi.sub contDiffAt_const
  have hinjg : Injective (fderiv ℝ (fun u ↦ i u - c) x) := by
    have : fderiv ℝ (fun u ↦ i u - c) = fderiv ℝ i := by ext u v; simp [fderiv_sub_const]
    simpa [this] using hinj
  have hmain := meanCurvatureVector_eq_of_mem_sphere_zero hr hg hinjg hsphere
  have heq : TauCeti.meanCurvatureVector i x =
      TauCeti.meanCurvatureVector (fun u ↦ i u - c) x := by
    have hfun : i = fun u ↦ c + (i u - c) := by ext u; simp
    conv_lhs => rw [hfun]
    exact meanCurvatureVector_const_add c (fun u ↦ i u - c) x
  exact heq.trans hmain

private theorem shrinkingSphere_slice_immersion (n : ℕ)
    (c : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      EuclideanSpace ℝ (Fin (n + 1)) := fun q ↦ c + r • (q : EuclideanSpace ℝ (Fin (n + 1)))
    Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) g p) ∧
      manifoldMeanCurvatureVector (𝓡 n) g p =
        (-(n : ℝ) / r) • (p : EuclideanSpace ℝ (Fin (n + 1))) := by
  intro g
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let i₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    ((↑) : S → EuclideanSpace ℝ (Fin (n + 1))) ∘ (stereographic' n (-p)).symm
  let i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun u ↦ g ((extChartAt (𝓡 n) p).symm u)
  have hi_eq : i = fun u ↦ c + r • i₀ u := by
    ext u; simp [i, g, i₀, TauCeti.chartAt_sphere]
  have hcd_i₀ : ContDiff ℝ 2 i₀ := TauCeti.contDiff_coe_comp_stereographic'_symm (-p) (k := 2)
  have hdi₀ : DifferentiableAt ℝ i₀ (extChartAt (𝓡 n) p p) :=
    hcd_i₀.differentiable (by norm_num) (extChartAt (𝓡 n) p p)
  have hdiff : DifferentiableAt ℝ i (extChartAt (𝓡 n) p p) := by
    rw [hi_eq]; exact (hdi₀.const_smul r).const_add c
  have hfderiv : fderiv ℝ i (extChartAt (𝓡 n) p p) =
      r • fderiv ℝ i₀ (extChartAt (𝓡 n) p p) := by
    rw [hi_eq, fderiv_const_add]
    exact fderiv_const_smul hdi₀ r
  have hinj_i : Injective (fderiv ℝ i (extChartAt (𝓡 n) p p)) := by
    rw [hfderiv]
    exact fun v w hvw ↦ TauCeti.injective_fderiv_coe_comp_stereographic'_symm (-p)
      (extChartAt (𝓡 n) p p) (smul_right_injective _ hr.ne' hvw)
  refine ⟨?_, ?_⟩
  · have hmf := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := 𝓡 n) (f := g)
      (mem_extChartAt_source p) hdiff
    have hinj_chart : Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (extChartAt (𝓡 n) p) p) := by
      rw [TauCeti.mfderiv_extChartAt_eq_id p]; exact Function.injective_id
    rw [hmf]
    exact hinj_i.comp hinj_chart
  · rw [manifoldMeanCurvatureVector_def]
    have hcd_i : ContDiffAt ℝ 2 i (extChartAt (𝓡 n) p p) := by
      rw [hi_eq]; exact contDiffAt_const.add (hcd_i₀.contDiffAt.const_smul r)
    have hsphere : ∀ᶠ u in 𝓝 (extChartAt (𝓡 n) p p), ‖i u - c‖ = r := by
      refine Eventually.of_forall fun u ↦ ?_
      rw [hi_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      dsimp only [i₀, Function.comp_apply]
      rw [mem_sphere_zero_iff_norm.1 ((stereographic' n (-p)).symm u).2, mul_one]
    have hmc := meanCurvatureVector_eq_of_mem_sphere c hr hcd_i hinj_i hsphere
    have hself : i (extChartAt (𝓡 n) p p) - c = r • (p : EuclideanSpace ℝ (Fin (n + 1))) := by
      simp [i, g]
    rw [hmc, hself, smul_smul]
    congr 1; have hr0 : r ≠ 0 := hr.ne'; field_simp

/-- The shrinking sphere flow `f(p, t) = c + √(R² - 2nt) • p` on `S^n × ℝ`. -/
noncomputable def shrinkingSphereFlow (n : ℕ) (c : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  c + Real.sqrt (R ^ 2 - 2 * (n : ℝ) * q.2) • (q.1 : EuclideanSpace ℝ (Fin (n + 1)))

/-- Definitional unfolding of `MeasureTheory.shrinkingSphereFlow`. -/
theorem shrinkingSphereFlow_def (n : ℕ) (c : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ) :
    shrinkingSphereFlow n c R q =
      c + Real.sqrt (R ^ 2 - 2 * (n : ℝ) * q.2) •
        (q.1 : EuclideanSpace ℝ (Fin (n + 1))) := by simp [shrinkingSphereFlow]

/-- Evaluation of `MeasureTheory.shrinkingSphereFlow` on `(p, t)`. -/
@[simp, grind =]
theorem shrinkingSphereFlow_apply (n : ℕ) (c : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (t : ℝ) :
    shrinkingSphereFlow n c R (p, t) =
      c + Real.sqrt (R ^ 2 - 2 * (n : ℝ) * t) • (p : EuclideanSpace ℝ (Fin (n + 1))) := by
  simp [shrinkingSphereFlow]

/-- For `a < b` and `2nb < R²`, the shrinking sphere `shrinkingSphereFlow n c R` is a classical
mean curvature flow parametrization on `[a, b]`. -/
theorem isClassicalMCFParam_shrinkingSphere (n : ℕ) (c : EuclideanSpace ℝ (Fin (n + 1)))
    {R a b : ℝ} (hab : a < b) (hR : 2 * (n : ℝ) * b < R ^ 2) :
    IsClassicalMCFParam (𝓡 n) a b (shrinkingSphereFlow n c R) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let tmax : ℝ := b + (R ^ 2 - 2 * (n : ℝ) * b) / (2 * ((n : ℝ) + 1))
  have hpos_on : ∀ t ∈ Set.Iio tmax, 0 < R ^ 2 - 2 * (n : ℝ) * t := by
    intro t ht; rw [Set.mem_Iio] at ht
    have hmul : 2 * (n : ℝ) * t ≤ 2 * (n : ℝ) * tmax :=
      mul_le_mul_of_nonneg_left ht.le (by positivity)
    have hlt : 2 * (n : ℝ) * tmax < R ^ 2 := by
      have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
      have h1 : 2 * (n : ℝ) * ((R ^ 2 - 2 * (n : ℝ) * b) / (2 * ((n : ℝ) + 1))) <
          R ^ 2 - 2 * (n : ℝ) * b := by rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith
      linarith
    linarith
  have hIcc_sub : Set.Icc a b ⊆ Set.Iio tmax := fun t ht ↦ by
    rw [Set.mem_Iio]
    have hδ : 0 < (R ^ 2 - 2 * (n : ℝ) * b) / (2 * ((n : ℝ) + 1)) :=
      div_pos (sub_pos.mpr hR) (by positivity)
    linarith [ht.2]
  have hsqrt_cd : ContDiffOn ℝ ∞ (fun t : ℝ ↦ Real.sqrt (R ^ 2 - 2 * (n : ℝ) * t))
      (Set.Iio tmax) :=
    ContDiffOn.sqrt (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffOn
      fun t ht ↦ (hpos_on t ht).ne'
  have hflow_cd : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (shrinkingSphereFlow n c R) (Set.univ ×ˢ Set.Iio tmax) := by
    refine contMDiffOn_const.add ((hsqrt_cd.contMDiffOn.comp contMDiff_snd.contMDiffOn
      fun _ hq ↦ (Set.mem_prod.1 hq).2).smul ?_)
    exact ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).comp
      contMDiff_fst).contMDiffOn
  refine ⟨hab, hflow_cd.continuousOn.mono (Set.prod_mono_right hIcc_sub),
    hflow_cd.mono (Set.prod_mono (Set.subset_univ _) (Set.Ioc_subset_Icc_self.trans hIcc_sub)),
    ?_, ?_, ?_⟩
  · intro t ht p q hpq
    have hrpos : 0 < Real.sqrt (R ^ 2 - 2 * (n : ℝ) * t) :=
      Real.sqrt_pos.2 (hpos_on t (hIcc_sub ht))
    simp only [shrinkingSphereFlow_apply, add_right_inj] at hpq
    exact Subtype.ext (smul_right_injective _ hrpos.ne' hpq)
  · intro t ht p _
    have hrpos : 0 < Real.sqrt (R ^ 2 - 2 * (n : ℝ) * t) :=
      Real.sqrt_pos.2 (hpos_on t (hIcc_sub (Set.Ioc_subset_Icc_self ht)))
    exact (shrinkingSphere_slice_immersion n c hrpos p).1
  · intro t ht p hp
    have hrad_pos : 0 < R ^ 2 - 2 * (n : ℝ) * t :=
      hpos_on t (hIcc_sub (Set.Ioc_subset_Icc_self ht))
    set r : ℝ := Real.sqrt (R ^ 2 - 2 * (n : ℝ) * t)
    have hrpos : 0 < r := Real.sqrt_pos.2 hrad_pos
    have hrad : HasDerivAt (fun s : ℝ ↦ R ^ 2 - 2 * (n : ℝ) * s) (-2 * (n : ℝ)) t :=
      ((hasDerivAt_const t (R ^ 2)).sub ((hasDerivAt_id t).const_mul (2 * (n : ℝ)))).congr_deriv
        (by ring)
    have hderiv_r : HasDerivAt (fun s : ℝ ↦ Real.sqrt (R ^ 2 - 2 * (n : ℝ) * s))
        (-(n : ℝ) / r) t := (hrad.sqrt hrad_pos.ne').congr_deriv (by ring)
    have hderiv_f : HasDerivAt (fun s : ℝ ↦ shrinkingSphereFlow n c R (p, s))
        ((-(n : ℝ) / r) • (p : EuclideanSpace ℝ (Fin (n + 1)))) t := by
      refine (((hasDerivAt_const t c).add
        (hderiv_r.smul_const (p : EuclideanSpace ℝ (Fin (n + 1))))).congr_deriv
        (zero_add _)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      simp [shrinkingSphereFlow_apply]
    have hH := (shrinkingSphere_slice_immersion n c hrpos p).2
    have hg_cd : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1
        (fun q : S ↦ shrinkingSphereFlow n c R (q, t)) p :=
      ((hflow_cd.contMDiffAt ((isOpen_univ.prod isOpen_Iio).mem_nhds
        ⟨Set.mem_univ p, hIcc_sub (Set.Ioc_subset_Icc_self ht)⟩)).of_le (by simp)).comp p
        (contMDiffAt_id.prodMk contMDiffAt_const)
    rw [hderiv_f.deriv, ← hH]
    exact Submodule.starProjection_mem_subspace_eq_self
      ⟨_, manifoldMeanCurvatureVector_mem_orthogonal (𝓡 n) hp hg_cd⟩

/-- The shrinking sphere `(classicalMCFTrack a b f, classicalMCFHeatBoundary (𝓡 n) a b f)`
satisfies `IsClassicalMCF` whenever `a < b` and `2nb < R²`. -/
theorem isClassicalMCF_shrinkingSphere (n : ℕ) (c : EuclideanSpace ℝ (Fin (n + 1)))
    {R a b : ℝ} (hab : a < b) (hR : 2 * (n : ℝ) * b < R ^ 2) :
    IsClassicalMCF
      (classicalMCFTrack a b (shrinkingSphereFlow n c R))
      (classicalMCFHeatBoundary (𝓡 n) a b (shrinkingSphereFlow n c R)) :=
  ⟨EuclideanSpace ℝ (Fin n), Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
    inferInstance, 𝓡 n, inferInstance, inferInstance, inferInstance, inferInstance,
    a, b, shrinkingSphereFlow n c R, isClassicalMCFParam_shrinkingSphere n c hab hR, rfl, rfl⟩

/-- Non-degenerate positive witness for `MeasureTheory.IsClassicalMCF` in every dimension `n`. -/
theorem exists_isClassicalMCF (n : ℕ) :
    ∃ M_track B_track : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ),
      M_track.Nonempty ∧ B_track.Nonempty ∧ IsClassicalMCF M_track B_track := by
  let b : ℝ := 1 / (2 * ((n : ℝ) + 1))
  have hb : 0 < b := by positivity
  have hR : 2 * (n : ℝ) * b < (1 : ℝ) ^ 2 := by
    have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    simp only [b, one_pow]; rw [mul_div_assoc', div_lt_one hden]; linarith
  obtain ⟨p⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let f := shrinkingSphereFlow n 0 1
  exact ⟨classicalMCFTrack 0 b f, classicalMCFHeatBoundary (𝓡 n) 0 b f,
    ⟨(f (p, 0), 0), ⟨le_rfl, hb.le⟩, p, rfl⟩,
    ⟨(f (p, 0), 0), Or.inl ⟨rfl, p, rfl⟩⟩,
    isClassicalMCF_shrinkingSphere n 0 hb hR⟩

/-- For `Γ = ∅`, `levelSetFlow ∅ = ∅` in every dimension `n`. -/
@[simp] theorem levelSetFlow_empty_eq_empty (n : ℕ) :
    levelSetFlow (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) = ∅ := by
  ext ⟨x, t⟩
  simp only [mem_levelSetFlow_iff, Set.mem_empty_iff_false, iff_false, not_and, not_forall,
    not_not]
  intro ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact ⟨0, rfl, Set.notMem_empty _⟩
  · obtain ⟨p₀⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    let c : EuclideanSpace ℝ (Fin (n + 1)) := x - (p₀ : EuclideanSpace ℝ (Fin (n + 1)))
    let R : ℝ := Real.sqrt (2 * (n : ℝ) * t + 1)
    have hR2 : R ^ 2 = 2 * (n : ℝ) * t + 1 := Real.sq_sqrt (by positivity)
    let f := shrinkingSphereFlow n c R
    refine ⟨1, ?_⟩
    rw [levelSetFlowComplementSeq_succ]
    refine Or.inr (Set.mem_iUnion.2 ⟨classicalMCFTrack 0 t f, Set.mem_iUnion.2
      ⟨classicalMCFHeatBoundary (𝓡 n) 0 t f, Set.mem_iUnion.2
        ⟨⟨isClassicalMCF_shrinkingSphere n c ht_pos (by linarith), disjoint_bot_right, ?_⟩,
          ⟨ht_pos.le, le_rfl⟩, p₀, by simp [f, shrinkingSphereFlow_apply, c, hR2]⟩⟩⟩)
    intro Y hY; rw [classicalMCFHeatBoundary_of_boundaryless] at hY
    exact ⟨hY.1, Set.notMem_empty _⟩

/-- At `t = 0`, `levelSetFlowSlice ∅ t = ∅` for all `t`. -/
@[simp] theorem levelSetFlowSlice_empty (n : ℕ) (t : ℝ) :
    levelSetFlowSlice (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) t = ∅ := by
  rw [levelSetFlowSlice_def, Set.empty_prod, levelSetFlow_empty_eq_empty, spacetimeSlice_empty]

/-- Any weak set flow in `ℝ^{n+1} × [0, ∞)` generated by `∅` is empty. -/
theorem eq_empty_of_isWeakSetFlow_empty {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)}
    (hsub : M ⊆ Set.univ ×ˢ Set.Ici (0 : ℝ))
    (hM : IsWeakSetFlow (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) M) : M = ∅ :=
  Set.eq_empty_of_subset (subset_levelSetFlow_of_isWeakSetFlow hsub hM)
    (levelSetFlow_empty_eq_empty n)

/-- `levelSetFlow ∅` is a weak set flow generated by `∅`. -/
theorem isWeakSetFlow_levelSetFlow_empty (n : ℕ) :
    IsWeakSetFlow (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) (levelSetFlow ∅) := by
  rw [levelSetFlow_empty_eq_empty]; exact isWeakSetFlow_empty n

/-- Negative witness for `IsClassicalMCF`: a singleton spacetime point is never a classical MCF
track. -/
theorem not_isClassicalMCF_singleton (n : ℕ)
    (B_track : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) :
    ¬ IsClassicalMCF
      ({((0 : EuclideanSpace ℝ (Fin (n + 1))), (0 : ℝ))} :
        Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) B_track := by
  intro h
  rcases (isClassicalMCF_def _ _).1 h with ⟨H, M, _, I, _, _, _, _, a, b, f, hf, hM, _⟩
  have hmem : ((0 : EuclideanSpace ℝ (Fin (n + 1))), (0 : ℝ)) ∈ classicalMCFTrack a b f := by
    rw [← hM]; exact Set.mem_singleton _
  rcases hmem with ⟨_, p, _⟩
  have ha : (f (p, a), a) ∈ classicalMCFTrack a b f := ⟨⟨le_rfl, hf.1.le⟩, p, rfl⟩
  have hb : (f (p, b), b) ∈ classicalMCFTrack a b f := ⟨⟨hf.1.le, le_rfl⟩, p, rfl⟩
  rw [← hM, Set.mem_singleton_iff, Prod.mk.injEq] at ha hb
  linarith [hf.1, ha.2, hb.2]

private theorem exists_isInteriorPoint_of_nonempty {n : ℕ} {H M : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (q₀ : M) : (I.interior M).Nonempty := by
  let e := chartAt H q₀
  have hq₀e : q₀ ∈ e.source := mem_chart_source H q₀
  let U : Set (EuclideanSpace ℝ (Fin (n + 1))) := I.symm ⁻¹' e.target
  have hU_open : IsOpen U := e.open_target.preimage I.continuous_invFun
  have hq₀U : I (e q₀) ∈ U ∩ closure (interior (Set.range I)) :=
    ⟨by simp [U, e.map_source hq₀e],
      by rw [← ModelWithCorners.range_eq_closure_interior]; exact Set.mem_range_self _⟩
  obtain ⟨y, hyU, hy_int⟩ := mem_closure_iff_nhds.1 hq₀U.2 U (hU_open.mem_nhds hq₀U.1)
  have hy_target : y ∈ (e.extend I).target := by
    rw [OpenPartialHomeomorph.extend_target]; exact ⟨hyU, interior_subset hy_int⟩
  have hy_int_target : y ∈ interior ((e.extend I).target) := by
    refine mem_interior.2 ⟨U ∩ interior (Set.range I), ?_, hU_open.inter isOpen_interior,
      ⟨hyU, hy_int⟩⟩
    intro z ⟨hzU, hz_int⟩
    rw [OpenPartialHomeomorph.extend_target]; exact ⟨hzU, interior_subset hz_int⟩
  refine ⟨(e.extend I).symm y, ?_⟩
  have hp_src : (e.extend I).symm y ∈ e.source := by
    rw [← OpenPartialHomeomorph.extend_source (I := I)]; exact (e.extend I).map_target hy_target
  rw [ModelWithCorners.interior, Set.mem_ofPred_eq,
    I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H q₀) hp_src,
    (e.extend I).right_inv hy_target]
  exact hy_int_target

/-- Negative witness for `IsClassicalMCF`: a stationary unit `(n+1)`-sphere `S^{n+1} × [0, 1]`
satisfies every smoothness and immersion property yet violates the MCF PDE. -/
theorem not_isClassicalMCF_stationarySphere (n : ℕ)
    (B_track : Set (EuclideanSpace ℝ (Fin (n + 2)) × ℝ)) :
    ¬ IsClassicalMCF
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ×ˢ Set.Icc (0 : ℝ) 1) B_track := by
  intro h
  rcases (isClassicalMCF_def _ _).1 h with ⟨H, M, _, I, _, _, _, _, a, b, f, hf, hM, _⟩
  let u₀ : EuclideanSpace ℝ (Fin (n + 2)) := EuclideanSpace.single 0 1
  have hu₀ : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := by simp [u₀]
  have h0_mem : (u₀, (0 : ℝ)) ∈ classicalMCFTrack a b f := by
    rw [← hM]; exact ⟨hu₀, left_mem_Icc.2 zero_le_one⟩
  have h1_mem : (u₀, (1 : ℝ)) ∈ classicalMCFTrack a b f := by
    rw [← hM]; exact ⟨hu₀, right_mem_Icc.2 zero_le_one⟩
  rcases h0_mem with ⟨⟨ha0, _⟩, q₀, _⟩
  rcases h1_mem with ⟨⟨_, hb1⟩, _⟩
  dsimp at ha0 hb1
  obtain ⟨p, hp⟩ := exists_isInteriorPoint_of_nonempty I q₀
  obtain ⟨t₀, ht₀_eq⟩ : ∃ t₀ : ℝ, t₀ = 1 / 2 := ⟨1 / 2, rfl⟩
  have ht₀_Icc : t₀ ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have ht₀_Ioc : t₀ ∈ Set.Ioc a b := ⟨by linarith, by linarith⟩
  let g : M → EuclideanSpace ℝ (Fin (n + 2)) := fun q ↦ f (q, t₀)
  have hg_norm : ∀ q : M, ‖g q‖ = 1 := fun q ↦ by
    have hq : (f (q, t₀), t₀) ∈ classicalMCFTrack a b f := ⟨ht₀_Icc, q, rfl⟩
    rw [← hM] at hq; exact mem_sphere_zero_iff_norm.1 hq.1
  have hpt₀_nhds : I.interior M ×ˢ Set.Ioc a b ∈ 𝓝 (p, t₀) :=
    Filter.mem_of_superset ((I.isOpen_interior (n := ∞) (by simp)).prod isOpen_Ioo |>.mem_nhds
      ⟨hp, by linarith, by linarith⟩) (Set.prod_mono_right Set.Ioo_subset_Ioc_self)
  have hf_pt₀ : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2))) ∞ f (p, t₀) :=
    hf.2.2.1.contMDiffAt hpt₀_nhds
  have hds : DifferentiableAt ℝ (fun s ↦ f (p, s)) t₀ :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((hf_pt₀.comp t₀ (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp))
  have hdt_orth : inner ℝ (g p) (deriv (fun s ↦ f (p, s)) t₀) = 0 := by
    have hsq : (fun s ↦ inner ℝ (f (p, s)) (f (p, s))) =ᶠ[𝓝 t₀] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : t₀ ∈ Set.Ioo a b)]
        with s hs
      have hps : (f (p, s), s) ∈ classicalMCFTrack a b f := ⟨Set.Ioo_subset_Icc_self hs, p, rfl⟩
      rw [← hM] at hps
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 hps.1, one_pow]
    have hinner := hds.hasDerivAt.inner ℝ hds.hasDerivAt
    have h0 : deriv (fun s ↦ inner ℝ (f (p, s)) (f (p, s))) t₀ = 0 := by
      rw [hsq.deriv_eq]; simp
    have hval := hinner.deriv.symm.trans h0
    rw [real_inner_comm] at hval ⊢
    dsimp only [g]; linarith
  have hg_cd : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2))) ∞ g p :=
    hf_pt₀.comp p (contMDiffAt_id.prodMk contMDiffAt_const)
  let i : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 2)) :=
    fun u ↦ g ((extChartAt I p).symm u)
  let x₀ := extChartAt I p p
  have hi_cd : ContDiffAt ℝ 2 i x₀ :=
    (hg_cd.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hp).of_le (by simp)
  let df : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2))) g p
  have hinj_i : Injective (fderiv ℝ i x₀) :=
    TauCeti.fderiv_comp_extChartAt_symm_injective (mem_extChartAt_source p)
      (hi_cd.differentiableAt (by norm_num)) (hf.2.2.2.2.1 t₀ ht₀_Ioc p hp)
  have hH : manifoldMeanCurvatureVector I g p = -((n + 1 : ℝ)) • g p := by
    rw [manifoldMeanCurvatureVector_def]
    have hmc := meanCurvatureVector_eq_of_mem_sphere 0 zero_lt_one hi_cd hinj_i
      (Eventually.of_forall fun u ↦ by simpa using hg_norm _)
    have hself : i x₀ = g p := by simp [i, x₀]
    rw [hmc, hself]; simp
  have hmf := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) (f := g)
    (mem_extChartAt_source p) (hi_cd.differentiableAt (by norm_num))
  have hgp_orth : g p ∈ (LinearMap.range df.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨v, rfl⟩
    let w₀ : EuclideanSpace ℝ (Fin (n + 1)) :=
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (extChartAt I p) p v
    have hv : (df : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 2))) v =
        fderiv ℝ i x₀ w₀ := DFunLike.congr_fun hmf v
    have hsq_u : (fun u ↦ inner ℝ (i u) (i u)) = fun _ ↦ (1 : ℝ) := by
      ext u; rw [real_inner_self_eq_norm_sq, hg_norm, one_pow]
    have hinner_u := (hi_cd.differentiableAt (by norm_num)).hasFDerivAt.inner ℝ
      (hi_cd.differentiableAt (by norm_num)).hasFDerivAt
    have h0_u : fderiv ℝ (fun u ↦ inner ℝ (i u) (i u)) x₀ = 0 := by rw [hsq_u]; simp
    have hw0 := DFunLike.congr_fun (hinner_u.fderiv.symm.trans h0_u) w₀
    simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
      zero_apply] at hw0
    rw [real_inner_comm (i x₀) (fderiv ℝ i x₀ w₀)] at hw0
    have hself : i x₀ = g p := by simp [i, x₀]
    change inner ℝ (g p) ((df : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 2))) v) = 0
    rw [hv, ← hself]
    linarith
  have hpde := congrArg (inner ℝ (g p)) (hf.2.2.2.2.2 t₀ ht₀_Ioc p hp)
  change inner ℝ (g p) ((LinearMap.range df.toLinearMap)ᗮ.starProjection
    (deriv (fun s ↦ f (p, s)) t₀)) = inner ℝ (g p) (manifoldMeanCurvatureVector I g p) at hpde
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_mem_subspace_eq_self ⟨g p, hgp_orth⟩, hdt_orth, hH,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hg_norm p, one_pow, mul_one] at hpde
  linarith [show (0 : ℝ) < (n + 1 : ℝ) by positivity]

/-- Negative witness for `IsWeakSetFlow`: `Set.univ` is not a weak set flow generated by `∅`. -/
theorem not_isWeakSetFlow_empty_univ (n : ℕ) :
    ¬ IsWeakSetFlow (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) Set.univ := fun h ↦
  (Set.univ_nonempty (α := EuclideanSpace ℝ (Fin (n + 1)))).ne_empty (by simpa using h.slice_zero)

/-- Negative witness separating the avoidance condition of `IsWeakSetFlow` from the initial
slice condition: `{(x, t)}` with `t > 0` matches `spacetimeSlice ∅ 0 = ∅` yet fails
`IsWeakSetFlow ∅ {(x, t)}`. -/
theorem not_isWeakSetFlow_empty_singleton_pos {n : ℕ}
    (x : EuclideanSpace ℝ (Fin (n + 1))) {t : ℝ} (ht : 0 < t) :
    ¬ IsWeakSetFlow (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) {(x, t)} := by
  intro h
  obtain ⟨p₀⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let c : EuclideanSpace ℝ (Fin (n + 1)) := x - (p₀ : EuclideanSpace ℝ (Fin (n + 1)))
  let R : ℝ := Real.sqrt (2 * (n : ℝ) * t + 1)
  have hR2 : R ^ 2 = 2 * (n : ℝ) * t + 1 := Real.sq_sqrt (by positivity)
  let f := shrinkingSphereFlow n c R
  have hBM : Disjoint (classicalMCFHeatBoundary (𝓡 n) 0 t f) {(x, t)} := by
    rw [classicalMCFHeatBoundary_of_boundaryless, Set.disjoint_singleton_right]
    rintro ⟨ht0, _⟩; linarith
  have hdisj := h.avoid (isClassicalMCF_shrinkingSphere n c ht (by linarith)) hBM disjoint_bot_right
  rw [Set.disjoint_singleton_right] at hdisj
  exact hdisj ⟨⟨ht.le, le_rfl⟩, p₀, by simp [shrinkingSphereFlow_apply, c, hR2]⟩

/-- Positive witness for `IsNonFatteningLevelSetFlow`: the empty set is non-fattening. -/
theorem isNonFatteningLevelSetFlow_empty (n : ℕ) :
    IsNonFatteningLevelSetFlow (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := fun t _ ↦ by simp

/-- Positive witness for `IsNonFatteningLevelSetFlow`: `{0}` in `ℝ^{n+1}` is non-fattening. -/
theorem isNonFatteningLevelSetFlow_singleton (n : ℕ) :
    IsNonFatteningLevelSetFlow ({(0 : EuclideanSpace ℝ (Fin (n + 1)))} :
      Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [levelSetFlowSlice_zero]; exact interior_singleton _
  · have hsub : levelSetFlowSlice ({(0 : EuclideanSpace ℝ (Fin (n + 1)))} :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) t ⊆ {(0 : EuclideanSpace ℝ (Fin (n + 1)))} := by
      intro x hx
      rw [Set.mem_singleton_iff]; by_contra hx0
      rw [mem_levelSetFlowSlice_iff, mem_levelSetFlow_iff] at hx
      let r : ℝ := ‖x‖
      have hr : 0 < r := norm_pos_iff.2 hx0
      let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
        ⟨r⁻¹ • x, by simp [norm_smul, r, inv_mul_cancel₀ hr.ne']⟩
      let R : ℝ := Real.sqrt (2 * (n : ℝ) * t + r ^ 2)
      have hR2 : R ^ 2 = 2 * (n : ℝ) * t + r ^ 2 := Real.sq_sqrt (by positivity)
      have hRpos : 0 < R := Real.sqrt_pos.2 (by positivity)
      let f := shrinkingSphereFlow n 0 R
      have hf0 : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ‖f (p, 0)‖ = R :=
        fun p ↦ by
          simp [f, shrinkingSphereFlow_apply, Real.sqrt_sq hRpos.le, norm_smul,
            Real.norm_of_nonneg hRpos.le, mem_sphere_zero_iff_norm.1 p.2]
      apply hx.2 1
      rw [levelSetFlowComplementSeq_succ]
      refine Or.inr (Set.mem_iUnion.2 ⟨classicalMCFTrack 0 t f, Set.mem_iUnion.2
        ⟨classicalMCFHeatBoundary (𝓡 n) 0 t f, Set.mem_iUnion.2
          ⟨⟨isClassicalMCF_shrinkingSphere n 0 ht_pos (by nlinarith [sq_pos_of_pos hr]), ?_, ?_⟩,
            ⟨ht_pos.le, le_rfl⟩, p₀, ?_⟩⟩⟩)
      · rw [Set.disjoint_left]
        rintro ⟨y, s⟩ ⟨_, p, hhp⟩ ⟨hy0, hs_eq⟩
        simp only [Set.mem_singleton_iff] at hy0 hs_eq
        rw [hs_eq] at hhp
        have hnorm : ‖f (p, 0)‖ = 0 := by rw [hhp, hy0, norm_zero]
        linarith [hf0 p]
      · intro Y hY
        rw [classicalMCFHeatBoundary_of_boundaryless] at hY
        rcases hY with ⟨hY0, p, hp⟩
        refine ⟨hY0, ?_⟩
        rintro ⟨hy0, _⟩
        simp only [Set.mem_singleton_iff] at hy0
        have hnorm : ‖f (p, 0)‖ = 0 := by rw [hp, hy0, norm_zero]
        linarith [hf0 p]
      · have hrr : Real.sqrt (R ^ 2 - 2 * (n : ℝ) * t) = r := by
          have : R ^ 2 - 2 * (n : ℝ) * t = r ^ 2 := by linarith
          rw [this, Real.sqrt_sq hr.le]
        simp [f, shrinkingSphereFlow_apply, hrr, p₀, smul_smul, mul_inv_cancel₀ hr.ne']
    exact Set.eq_empty_of_subset (interior_mono hsub) (interior_singleton 0)

/-- Negative witness for `IsNonFatteningLevelSetFlow`: `Set.univ` fattens. -/
theorem not_isNonFatteningLevelSetFlow_univ (n : ℕ) :
    ¬ IsNonFatteningLevelSetFlow (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  not_isNonFatteningLevelSetFlow_of_interior_nonempty ⟨0, by simp⟩

/-- Negative witness for `IsNonFatteningLevelSetFlow`: any open ball of positive radius fails
non-fattening. -/
theorem not_isNonFatteningLevelSetFlow_ball (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ¬ IsNonFatteningLevelSetFlow (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r) :=
  not_isNonFatteningLevelSetFlow_of_interior_nonempty
    ⟨0, by simp [isOpen_ball.interior_eq, hr]⟩

end Witnesses

end MeasureTheory
