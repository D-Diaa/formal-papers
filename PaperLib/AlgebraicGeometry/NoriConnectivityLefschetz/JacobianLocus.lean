module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.UniversalIncidence
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization

import all PaperLib.AlgebraicGeometry.Analytification.Projective
import all PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RingHom.Locally
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Dehomogenization
import TauCeti.RingTheory.Nullstellensatz
import TauCeti.RingTheory.Smooth.Jacobian

/-!
# Jacobian Criterion and Openness of the Smooth Complete Intersection Locus

Characterizes `AlgebraicGeometry.smoothCompleteIntersectionLocus N d` over `ℂ` by full rank of the
homogeneous Jacobian at every nonzero common zero, proves nonemptiness of complete intersections of
codimension `h ≤ N` in `ℙ^N_ℂ`, and establishes closedness of the singular incidence locus and
openness of `smoothCompleteIntersectionLocus N d`.

## Main declarations

* `AlgebraicGeometry.projPointOfVec`, `AlgebraicGeometry.projPointOfVec_eq_chartEmbedding`,
  `AlgebraicGeometry.insertNth_one_ne_zero`, `AlgebraicGeometry.projPointOfVec_insertNth`,
  `AlgebraicGeometry.projPointOfVec_eq_iff`, `AlgebraicGeometry.projPointOfVec_smul`,
  `AlgebraicGeometry.exists_projPointOfVec_eq`, `AlgebraicGeometry.continuous_projPointOfVec`,
  `AlgebraicGeometry.projectiveSpaceChartEmbedding_mem_projectiveZeroLocus_iff`,
  `AlgebraicGeometry.projPointOfVec_mem_projectiveZeroLocus_iff`: homogeneous-coordinate lift and
  analytic zero-locus characterization in `(ℙ^N_ℂ)^{an}`.
* `AlgebraicGeometry.homogTupleJacobian`, `AlgebraicGeometry.homogTupleJacobian_apply`,
  `AlgebraicGeometry.affineTupleJacobian`, `AlgebraicGeometry.rank_homogTupleJacobian_smul`,
  `AlgebraicGeometry.rank_homogTupleJacobian_insertNth_eq_affine`,
  `AlgebraicGeometry.locally_isStandardSmoothOfRelativeDimension_quotient_of_rank`: homogeneous and
  affine Jacobian matrices and local standard smoothness equivalence.
* `AlgebraicGeometry.exists_nonzero_common_zero_of_homogTuple`,
  `AlgebraicGeometry.nonempty_homogTupleSubscheme`,
  `AlgebraicGeometry.mem_smoothCompleteIntersectionLocus_iff_jacobian`: Krull-height nonemptiness
  and full-rank Jacobian criterion for smooth complete intersections.
* `AlgebraicGeometry.isSingularAt`, `AlgebraicGeometry.isSingularAt_projPointOfVec_iff`,
  `AlgebraicGeometry.isSingularAt_zeroTuple`,
  `AlgebraicGeometry.mem_smoothCompleteIntersectionLocus_iff_not_exists_isSingularAt`,
  `AlgebraicGeometry.isClosed_singularIncidence`,
  `AlgebraicGeometry.isOpen_smoothCompleteIntersectionLocus`: pointwise singularity predicate,
  non-vacuity witness, closedness of the singular incidence locus, and openness of the smooth locus.
-/

public section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Limits MvPolynomial Opposite
  TopologicalSpace Topology
open scoped Matrix

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

/-! ### Projective points from homogeneous coordinates and zero loci -/

section ProjPointOfVec

/-- Canonical point `[z₀ : … : z_N]` of `(projectiveSpace ℂ N).Analytification ℂ` attached to a
nonzero vector `z : Fin (N + 1) → ℂ`. -/
noncomputable def projPointOfVec {N : ℕ} (z : Fin (N + 1) → ℂ) (hz : z ≠ 0) :
    (projectiveSpace ℂ N).Analytification ℂ :=
  let i : Fin (N + 1) := Classical.choose (Function.ne_iff.mp hz)
  projectiveSpaceChartEmbedding ℂ N i (fun j ↦ z (i.succAbove j) / z i)

/-- On any standard chart where `z i ≠ 0`, `projPointOfVec z hz` is given by the `i`-th chart
ratios `z (i.succAbove j) / z i`. -/
theorem projPointOfVec_eq_chartEmbedding {N : ℕ} (z : Fin (N + 1) → ℂ) (hz : z ≠ 0)
    (i : Fin (N + 1)) (hi : z i ≠ 0) :
    projPointOfVec z hz =
      projectiveSpaceChartEmbedding ℂ N i (fun j ↦ z (i.succAbove j) / z i) := by
  let k : Fin (N + 1) := Classical.choose (Function.ne_iff.mp hz)
  have hk : z k ≠ 0 := by
    simpa only [Pi.zero_apply] using Classical.choose_spec (Function.ne_iff.mp hz)
  change projectiveSpaceChartEmbedding ℂ N k (fun j ↦ z (k.succAbove j) / z k) = _
  refine projectiveSpaceChartEmbedding_eq_iff.mpr
    ⟨z i / z k, div_ne_zero hi hk, funext fun r ↦ ?_⟩
  have h1 : Fin.insertNth (α := fun _ ↦ ℂ) k 1 (fun j ↦ z (k.succAbove j) / z k) r =
      z r / z k := by
    refine Fin.succAboveCases k ?_ (fun j ↦ ?_) r
    · simp [div_self hk]
    · simp
  have h2 : Fin.insertNth (α := fun _ ↦ ℂ) i 1 (fun j ↦ z (i.succAbove j) / z i) r =
      z r / z i := by
    refine Fin.succAboveCases i ?_ (fun j ↦ ?_) r
    · simp [div_self hi]
    · simp
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  field_simp [hi, hk]

/-- Inserting `1` at coordinate `i` into any vector `w : Fin N → ℂ` yields a nonzero vector in
`Fin (N + 1) → ℂ`. -/
theorem insertNth_one_ne_zero {N : ℕ} (i : Fin (N + 1)) (w : Fin N → ℂ) :
    Fin.insertNth (α := fun _ ↦ ℂ) i 1 w ≠ 0 := fun h ↦
  (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h i)

/-- Applying `projPointOfVec` to `Fin.insertNth i 1 w` recovers the `i`-th standard affine chart
embedding `projectiveSpaceChartEmbedding ℂ N i w`. -/
@[simp]
theorem projPointOfVec_insertNth {N : ℕ} (i : Fin (N + 1)) (w : Fin N → ℂ) :
    projPointOfVec (Fin.insertNth (α := fun _ ↦ ℂ) i 1 w) (insertNth_one_ne_zero i w) =
      projectiveSpaceChartEmbedding ℂ N i w := by
  rw [projPointOfVec_eq_chartEmbedding _ _ i (by simp)]
  congr 1
  ext j
  simp

/-- Two nonzero vectors define the same point in `(ℙ^N_ℂ)^{an}` iff they differ by a nonzero
complex scalar. -/
theorem projPointOfVec_eq_iff {N : ℕ} {z w : Fin (N + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPointOfVec z hz = projPointOfVec w hw ↔ ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
  simp only [Pi.zero_apply] at hi hk
  rw [projPointOfVec_eq_chartEmbedding z hz i hi, projPointOfVec_eq_chartEmbedding w hw k hk,
    projectiveSpaceChartEmbedding_eq_iff]
  have hzi (r : Fin (N + 1)) :
      Fin.insertNth (α := fun _ ↦ ℂ) i 1 (fun j ↦ z (i.succAbove j) / z i) r = z r / z i := by
    refine Fin.succAboveCases i ?_ (fun j ↦ ?_) r <;> simp [div_self hi]
  have hwk (r : Fin (N + 1)) :
      Fin.insertNth (α := fun _ ↦ ℂ) k 1 (fun j ↦ w (k.succAbove j) / w k) r = w r / w k := by
    refine Fin.succAboveCases k ?_ (fun j ↦ ?_) r <;> simp [div_self hk]
  constructor
  · rintro ⟨c, hc, hrel⟩
    refine ⟨c * z i / w k, div_ne_zero (mul_ne_zero hc hi) hk, funext fun r ↦ ?_⟩
    have hr := congrFun hrel r
    rw [hzi, Pi.smul_apply, smul_eq_mul, hwk] at hr
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_eq_iff hi] at hr
    rw [hr]
    field_simp [hk]
  · rintro ⟨c, hc, rfl⟩
    have hci : (c • w) i ≠ 0 := hi
    refine ⟨c * w k / ((c • w) i), div_ne_zero (mul_ne_zero hc hk) hci, funext fun r ↦ ?_⟩
    rw [hzi]
    simp only [Pi.smul_apply, smul_eq_mul] at hci ⊢
    rw [hwk]
    field_simp [hci, hk]

/-- Scaling a nonzero homogeneous coordinate vector `z : Fin (N + 1) → ℂ` by a nonzero scalar
`c : ℂ` leaves `projPointOfVec z hz` unchanged. -/
theorem projPointOfVec_smul {N : ℕ} {z : Fin (N + 1) → ℂ} (hz : z ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    projPointOfVec (c • z) (smul_ne_zero hc hz) = projPointOfVec z hz :=
  (projPointOfVec_eq_iff _ _).mpr ⟨c, hc, rfl⟩

/-- Every point of `(projectiveSpace ℂ N).Analytification ℂ` is represented by a nonzero vector. -/
theorem exists_projPointOfVec_eq {N : ℕ} (p : (projectiveSpace ℂ N).Analytification ℂ) :
    ∃ (z : Fin (N + 1) → ℂ) (hz : z ≠ 0), projPointOfVec z hz = p := by
  have hmem : p ∈ ⋃ i : Fin (N + 1), Set.range (projectiveSpaceChartEmbedding ℂ N i) := by
    rw [iUnion_range_projectiveSpaceChartEmbedding ℂ N]
    exact Set.mem_univ p
  obtain ⟨i, w, rfl⟩ := Set.mem_iUnion.mp hmem
  exact ⟨Fin.insertNth (α := fun _ ↦ ℂ) i 1 w, insertNth_one_ne_zero i w,
    projPointOfVec_insertNth i w⟩

/-- The projection `ℂ^{N+1} \ {0} → (ℙ^N_ℂ)^{an}` is continuous. -/
theorem continuous_projPointOfVec {N : ℕ} :
    Continuous (fun z : { z : Fin (N + 1) → ℂ // z ≠ 0 } ↦ projPointOfVec z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨i, hi⟩ := Function.ne_iff.mp z.2
  simp only [Pi.zero_apply] at hi
  have hopen : IsOpen { u : { z : Fin (N + 1) → ℂ // z ≠ 0 } | u.1 i ≠ 0 } :=
    isOpen_ne.preimage ((continuous_apply i).comp continuous_subtype_val)
  have hcont : ContinuousOn
      (fun u : { z : Fin (N + 1) → ℂ // z ≠ 0 } ↦
        projectiveSpaceChartEmbedding ℂ N i (fun j ↦ u.1 (i.succAbove j) / u.1 i))
      { u | u.1 i ≠ 0 } := by
    refine (continuous_projectiveSpaceChartEmbedding ℂ N i).comp_continuousOn ?_
    refine continuousOn_pi.mpr fun j ↦ ContinuousOn.div ?_ ?_ fun u hu ↦ hu
    · exact ((continuous_apply (i.succAbove j)).comp continuous_subtype_val).continuousOn
    · exact ((continuous_apply i).comp continuous_subtype_val).continuousOn
  refine (hcont.continuousAt (hopen.mem_nhds hi)).congr ?_
  filter_upwards [hopen.mem_nhds hi] with u hu
  exact (projPointOfVec_eq_chartEmbedding u.1 u.2 i hu).symm

/-- A chart point `projectiveSpaceChartEmbedding ℂ N i w` belongs to `projectiveZeroLocus F` iff
all polynomials in `F` vanish at `Fin.insertNth i 1 w`. -/
theorem projectiveSpaceChartEmbedding_mem_projectiveZeroLocus_iff {N h : ℕ} {d : Fin h → ℕ}
    (F : HomogTupleSpace N d) (i : Fin (N + 1)) (w : Fin N → ℂ) :
    projectiveSpaceChartEmbedding ℂ N i w ∈ projectiveZeroLocus F ↔
      ∀ j : Fin h, MvPolynomial.aeval (Fin.insertNth (α := fun _ ↦ ℂ) i 1 w)
        (F.component j).1 = 0 := by
  let I := homogTupleIdeal F
  let B := (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))
  let jI : Spec (.of (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i)))) ⟶
      homogTupleSubscheme F :=
    Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
      (I.mk_X_mem_quotientGrading i) Nat.one_pos
  have : IsOpenImmersion jI := inferInstanceAs (IsOpenImmersion (Proj.awayι _ _ _ _))
  have : Scheme.Hom.IsOver jI (Spec (.of ℂ)) := ⟨by
    change Proj.awayι _ _ _ _ ≫ Proj.toSpecCoeff I.quotientGrading = _
    rw [Proj.awayι_toSpecCoeff, specOverSpec_over]⟩
  let jB : Spec (.of (Away B.quotientGrading (Ideal.Quotient.mk B.toIdeal (X i)))) ⟶
      projectiveSpace ℂ N :=
    Proj.awayι B.quotientGrading (Ideal.Quotient.mk B.toIdeal (X i))
      (B.mk_X_mem_quotientGrading i) Nat.one_pos
  have : Mono jB := inferInstanceAs (Mono (Proj.awayι _ _ _ _))
  let awayMap : Away B.quotientGrading (Ideal.Quotient.mk B.toIdeal (X i)) →+*
      Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i)) :=
    Away.map (quotientBotToQuotientGradedHom I) (Ideal.Quotient.mk B.toIdeal (X i))
  have hsq : jI ≫ homogTupleSubschemeι F = Spec.map (CommRingCat.ofHom awayMap) ≫ jB := by
    change Proj.awayι _ _ _ _ ≫ Proj.map (quotientBotToQuotientGradedHom I) _ = _
    exact Proj.awayι_comp_map (quotientBotToQuotientGradedHom I) _ Nat.one_pos
      (Ideal.Quotient.mk B.toIdeal (X i)) (B.mk_X_mem_quotientGrading i)
  have hsq_proj :
      Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
        (I.mk_X_mem_quotientGrading i) Nat.one_pos ≫ projQuotientGradingι I =
      Spec.map (CommRingCat.ofHom awayMap) ≫ jB :=
    Proj.awayι_comp_map (quotientBotToQuotientGradedHom I) _ Nat.one_pos
      (Ideal.Quotient.mk B.toIdeal (X i)) (B.mk_X_mem_quotientGrading i)
  let z : Fin (N + 1) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) i 1 w
  let evB : Away B.quotientGrading (Ideal.Quotient.mk B.toIdeal (X i)) →+* ℂ :=
    Away.lift B.quotientGrading (quotientEvalRingHom ℂ N z)
      (isUnit_quotientEvalRingHom_self ℂ N i w)
  have hu1 : (isUnit_quotientEvalRingHom_self ℂ N i w).unit = 1 :=
    Units.ext (by
      rw [IsUnit.unit_spec, quotientEvalRingHom_mk, aeval_X, Fin.insertNth_apply_same,
        Units.val_one])
  rw [mem_projectiveZeroLocus_iff]
  constructor
  · rintro ⟨q, hq⟩ j
    have hqOpen : q.toScheme ∈ Proj.basicOpen I.quotientGrading
        (Ideal.Quotient.mk I.toIdeal (X i)) := by
      rw [← projQuotientGradingι_preimage_projectiveSpaceBasicOpen (K := ℂ) I i]
      have hmem : (homogTupleSubschemeι F).analytificationMap q ∈
          Set.range (projectiveSpaceChartEmbedding ℂ N i) := ⟨w, hq.symm⟩
      rw [range_projectiveSpaceChartEmbedding] at hmem
      exact hmem
    have hqRange : q ∈ Set.range (jI.analytificationMap (K := ℂ)) := by
      rw [jI.range_analytificationMap_of_isOpenImmersion]
      have hop : jI.opensRange =
          Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i)) := by
        change (Proj.awayι _ _ _ _).opensRange = _
        rw [Proj.opensRange_awayι]
      rwa [hop]
    obtain ⟨q₀, rfl⟩ := hqRange
    let ψ : Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i)) →ₐ[ℂ] ℂ :=
      Spec.analytificationEquivAlgHom q₀
    have hhom : Spec.map (CommRingCat.ofHom (ψ.toRingHom.comp awayMap)) ≫ jB =
        Spec.map (CommRingCat.ofHom evB) ≫ jB := by
      have h1 : (Spec.map (CommRingCat.ofHom (ψ.toRingHom.comp awayMap))) ≫ jB =
          ((homogTupleSubschemeι F).analytificationMap (jI.analytificationMap q₀)).hom := by
        rw [Scheme.Hom.analytificationMap_hom, Scheme.Hom.analytificationMap_hom, Category.assoc,
          hsq, ← Category.assoc, CommRingCat.ofHom_comp, Spec.map_comp]
        congr 1
        rw [← Spec.analytificationEquivAlgHom_symm_hom (φ := ψ), Equiv.symm_apply_apply]
      rw [h1, hq, projectiveSpaceChartEmbedding_hom]
      rfl
    have hspec : Spec.map (CommRingCat.ofHom (ψ.toRingHom.comp awayMap)) =
        Spec.map (CommRingCat.ofHom evB) := (cancel_mono jB).mp hhom
    have hring : ψ.toRingHom.comp awayMap = evB := by
      have := Spec.map_injective hspec
      exact congrArg CommRingCat.Hom.hom this
    let p := (F.component j).1
    have hpB : Ideal.Quotient.mk B.toIdeal p ∈ B.quotientGrading (d j • 1) := by
      simpa only [smul_eq_mul, mul_one] using
        TauCeti.GradedAlgebra.mk_mem_quotientPiece _ B.toIdeal (F.component j).2
    let a : Away B.quotientGrading (Ideal.Quotient.mk B.toIdeal (X i)) :=
      Away.mk B.quotientGrading (B.mk_X_mem_quotientGrading i) (d j)
        (Ideal.Quotient.mk B.toIdeal p) hpB
    have h0 : awayMap a = 0 := by
      change Away.map (quotientBotToQuotientGradedHom I) _ (Away.mk _ _ _ _ _) = 0
      rw [Away.map_mk]
      have hp0 : (quotientBotToQuotientGradedHom I) (Ideal.Quotient.mk B.toIdeal p) = 0 := by
        rw [quotientBotToQuotientGradedHom_mk]
        have hpI : p ∈ I.toIdeal := by
          rw [show I.toIdeal = Ideal.span (Set.range fun j : Fin h ↦ (F.component j).1) from
            homogTupleIdeal_toIdeal F]
          exact Ideal.subset_span ⟨j, rfl⟩
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hpI
      ext
      simp only [Away.val_mk, hp0, Localization.mk_zero, HomogeneousLocalization.val_zero]
    have hev : evB a = aeval z p := by
      change Away.lift B.quotientGrading (quotientEvalRingHom ℂ N z)
        (isUnit_quotientEvalRingHom_self ℂ N i w) (Away.mk _ _ _ _ _) = _
      rw [Away.lift_mk, quotientEvalRingHom_mk, hu1, one_pow, inv_one, Units.val_one, mul_one]
    have hval := RingHom.congr_fun hring a
    rw [RingHom.comp_apply, h0, map_zero, hev] at hval
    exact hval.symm
  · intro hw
    have hI : ∀ p ∈ I.toIdeal, aeval z p = 0 := fun p hp ↦ by
      have hspan : p ∈ Ideal.span (Set.range fun j : Fin h ↦ (F.component j).1) :=
        homogTupleIdeal_toIdeal F ▸ hp
      refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by simp only [map_add, hx, hy, add_zero])
        (fun a x _ hx ↦ by simp only [smul_eq_mul, map_mul, hx, mul_zero]) hspan
      obtain ⟨j, rfl⟩ := hx
      exact hw j
    refine ⟨projQuotientChartPoint I i w hI, ?_⟩
    ext1
    change ((projQuotientChartPoint I i w hI).hom) ≫ projQuotientGradingι I =
      (projectiveSpaceChartEmbedding ℂ N i w).hom
    rw [projQuotientChartPoint, Scheme.Hom.analytificationMap_hom, Category.assoc, hsq_proj,
      ← Category.assoc, Spec.analytificationEquivAlgHom_symm_hom, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, projectiveSpaceChartEmbedding_hom]
    congr 2
    apply CommRingCat.hom_ext
    ext x
    obtain ⟨m, b, hb, rfl⟩ := Away.mk_surjective _ (B.mk_X_mem_quotientGrading i) x
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hb
    have hIdeh : ∀ a ∈ Ideal.map (TauCeti.dehomogenize i) I.toIdeal, aeval w a = 0 := fun a ha ↦
      RingHom.mem_ker.mp ((Ideal.map_le_iff_le_comap.mpr fun p hp ↦ by
        change aeval w (TauCeti.dehomogenize i p) = 0
        rw [TauCeti.aeval_dehomogenize]
        exact hI p hp) ha)
    change Ideal.Quotient.liftₐ _ (aeval w) hIdeh
        (I.awayEquivDehomogenize i (awayMap (Away.mk _ _ _ _ _))) = evB (Away.mk _ _ _ _ _)
    have hmap : awayMap (Away.mk B.quotientGrading (B.mk_X_mem_quotientGrading i) m
        (Ideal.Quotient.mk B.toIdeal p) hb) =
        Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading i) m
          (Ideal.Quotient.mk I.toIdeal p)
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I.toIdeal hp) := by
      have hp1 : (quotientBotToQuotientGradedHom I) (Ideal.Quotient.mk B.toIdeal p) =
          Ideal.Quotient.mk I.toIdeal p := quotientBotToQuotientGradedHom_mk I p
      have hX1 : (quotientBotToQuotientGradedHom I) (Ideal.Quotient.mk B.toIdeal (X i)) =
          Ideal.Quotient.mk I.toIdeal (X i) := quotientBotToQuotientGradedHom_mk I (X i)
      change Away.map (quotientBotToQuotientGradedHom I) _ (Away.mk _ _ _ _ _) = _
      rw [Away.map_mk]
      ext
      change Localization.mk _ _ = Localization.mk _ _
      simp only [hp1, hX1]
    rw [hmap, HomogeneousIdeal.awayEquivDehomogenize_mk]
    have hlift : Ideal.Quotient.liftₐ (Ideal.map (TauCeti.dehomogenize i) I.toIdeal)
        (aeval w) hIdeh
        (Ideal.Quotient.mk (Ideal.map (TauCeti.dehomogenize i) I.toIdeal)
          (TauCeti.dehomogenize i p)) = aeval z p := by
      have hc := AlgHom.congr_fun
        (Ideal.Quotient.liftₐ_comp (Ideal.map (TauCeti.dehomogenize i) I.toIdeal)
          (aeval w) hIdeh) (TauCeti.dehomogenize i p)
      exact hc.trans (TauCeti.aeval_dehomogenize i p w)
    rw [hlift]
    change aeval z p = Away.lift B.quotientGrading (quotientEvalRingHom ℂ N z)
      (isUnit_quotientEvalRingHom_self ℂ N i w) (Away.mk _ _ _ _ _)
    rw [Away.lift_mk, quotientEvalRingHom_mk, hu1, one_pow, inv_one, Units.val_one, mul_one]

/-- A projective point `projPointOfVec z hz` lies in `projectiveZeroLocus F` iff all polynomials
in `F` vanish at `z`. -/
theorem projPointOfVec_mem_projectiveZeroLocus_iff {N h : ℕ} {d : Fin h → ℕ}
    (F : HomogTupleSpace N d) {z : Fin (N + 1) → ℂ} (hz : z ≠ 0) :
    projPointOfVec z hz ∈ projectiveZeroLocus F ↔
      ∀ j : Fin h, MvPolynomial.aeval z (F.component j).1 = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  simp only [Pi.zero_apply] at hi
  rw [projPointOfVec_eq_chartEmbedding z hz i hi,
    projectiveSpaceChartEmbedding_mem_projectiveZeroLocus_iff]
  have hrel : Fin.insertNth (α := fun _ ↦ ℂ) i 1 (fun k ↦ z (i.succAbove k) / z i) =
      (z i)⁻¹ • z := funext fun r ↦ by
    refine Fin.succAboveCases i ?_ (fun k ↦ ?_) r
    · simp [inv_mul_cancel₀ hi]
    · simp [inv_mul_eq_div]
  simp only [hrel]
  refine forall_congr' fun j ↦ ?_
  have hhom := (MvPolynomial.mem_homogeneousSubmodule (d j) _).mp (F.component j).2
  rw [hhom.aeval_smul, smul_eq_mul, mul_eq_zero, pow_eq_zero_iff', inv_eq_zero]
  simp [hi]

end ProjPointOfVec

/-! ### Homogeneous and affine Jacobian matrices -/

section JacobianMatrices

/-- The `h × (N + 1)` homogeneous Jacobian matrix `(∂_k F_j(z))`. -/
noncomputable def homogTupleJacobian {N h : ℕ} {d : Fin h → ℕ} (F : HomogTupleSpace N d)
    (z : Fin (N + 1) → ℂ) : Matrix (Fin h) (Fin (N + 1)) ℂ :=
  Matrix.of fun j k ↦ MvPolynomial.aeval z (MvPolynomial.pderiv k (F.component j).1)

/-- Entry `(j, k)` of `homogTupleJacobian F z` is the `k`-th partial derivative of the `j`-th
homogeneous component of `F` evaluated at `z`. -/
@[simp]
theorem homogTupleJacobian_apply {N h : ℕ} {d : Fin h → ℕ} (F : HomogTupleSpace N d)
    (z : Fin (N + 1) → ℂ) (j : Fin h) (k : Fin (N + 1)) :
    homogTupleJacobian F z j k =
      MvPolynomial.aeval z (MvPolynomial.pderiv k (F.component j).1) := by
  rfl

/-- The `h × N` affine Jacobian matrix `(∂_k g_j(a))`. -/
noncomputable def affineTupleJacobian {N h : ℕ} (g : Fin h → MvPolynomial (Fin N) ℂ)
    (a : Fin N → ℂ) : Matrix (Fin h) (Fin N) ℂ :=
  Matrix.of fun j k ↦ MvPolynomial.aeval a (MvPolynomial.pderiv k (g j))

private theorem pderiv_isHomogeneous {N k : ℕ} {p : MvPolynomial (Fin (N + 1)) ℂ}
    (hp : p.IsHomogeneous k) (r : Fin (N + 1)) :
    (MvPolynomial.pderiv r p).IsHomogeneous (k - 1) := by
  classical
  have hsum : p = ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s) := p.as_sum
  rw [hsum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [MvPolynomial.pderiv_monomial]
  have hdeg : s.degree = k := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hs)
  by_cases hsr : s r = 0
  · simp [hsr, MvPolynomial.isHomogeneous_zero]
  · refine MvPolynomial.isHomogeneous_monomial _ ?_
    have hsub : (s - Finsupp.single r 1).degree = s.degree - 1 := by
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
      have hle : Finsupp.single r 1 ≤ s :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hsr)
      have hadd := add_tsub_cancel_of_le hle
      have hsum1 : ∑ i : Fin (N + 1),
            (Finsupp.single r 1 + (s - Finsupp.single r 1) : Fin (N + 1) →₀ ℕ) i =
          1 + ∑ i : Fin (N + 1), (s - Finsupp.single r 1 : Fin (N + 1) →₀ ℕ) i := by
        simp only [Finsupp.add_apply, Finset.sum_add_distrib]
        congr 1
        simp [Finsupp.single_apply]
      rw [hadd] at hsum1
      omega
    rw [hsub, hdeg]

/-- Scaling `z` by a nonzero scalar preserves the rank of `homogTupleJacobian F z`. -/
theorem rank_homogTupleJacobian_smul {N h : ℕ} {d : Fin h → ℕ} (F : HomogTupleSpace N d)
    (z : Fin (N + 1) → ℂ) {c : ℂ} (hc : c ≠ 0) :
    (homogTupleJacobian F (c • z)).rank = (homogTupleJacobian F z).rank := by
  let D : Matrix (Fin h) (Fin h) ℂ := Matrix.diagonal fun j ↦ c ^ (d j - 1)
  have hmul : homogTupleJacobian F (c • z) = D * homogTupleJacobian F z := by
    ext j k
    simp only [homogTupleJacobian, Matrix.of_apply, Matrix.diagonal_mul, D]
    have hhom := pderiv_isHomogeneous ((MvPolynomial.mem_homogeneousSubmodule (d j) _).mp
      (F.component j).2) k
    rw [hhom.aeval_smul, smul_eq_mul]
  rw [hmul]
  refine Matrix.rank_mul_eq_right_of_det_ne_zero D (homogTupleJacobian F z) ?_
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ hc

/-- At a common zero `i.insertNth 1 a` of `F`, Euler's identity shows the homogeneous Jacobian and
the `i`-th affine chart Jacobian have the same rank. -/
theorem rank_homogTupleJacobian_insertNth_eq_affine {N h : ℕ} {d : Fin h → ℕ}
    (F : HomogTupleSpace N d) (i : Fin (N + 1)) (a : Fin N → ℂ)
    (ha : ∀ j : Fin h, MvPolynomial.aeval (Fin.insertNth (α := fun _ ↦ ℂ) i 1 a)
      (F.component j).1 = 0) :
    (homogTupleJacobian F (Fin.insertNth (α := fun _ ↦ ℂ) i 1 a)).rank =
      (affineTupleJacobian (fun j ↦ TauCeti.dehomogenize i (F.component j).1) a).rank := by
  let J := homogTupleJacobian F (Fin.insertNth (α := fun _ ↦ ℂ) i 1 a)
  let A := affineTupleJacobian (fun j ↦ TauCeti.dehomogenize i (F.component j).1) a
  have hcol (k : Fin N) : J.col (i.succAbove k) = A.col k := funext fun j ↦ by
    change MvPolynomial.aeval (Fin.insertNth (α := fun _ ↦ ℂ) i 1 a)
        (MvPolynomial.pderiv (i.succAbove k) (F.component j).1) =
      MvPolynomial.aeval a (MvPolynomial.pderiv k (TauCeti.dehomogenize i (F.component j).1))
    rw [TauCeti.pderiv_dehomogenize, TauCeti.aeval_dehomogenize]
  have heuler : J.col i = -∑ k : Fin N, a k • A.col k := funext fun j ↦ by
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hhom := (MvPolynomial.mem_homogeneousSubmodule (d j) _).mp (F.component j).2
    have h0 : MvPolynomial.eval a (TauCeti.dehomogenize i (F.component j).1) = 0 := by
      rw [TauCeti.eval_dehomogenize]
      exact ha j
    have he := TauCeti.eval_pderiv_add_sum_dehomogenize i hhom a h0
    exact eq_neg_of_add_eq_zero_left he
  have hspan : Submodule.span ℂ (Set.range J.col) = Submodule.span ℂ (Set.range A.col) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      refine Fin.succAboveCases i ?_ (fun k ↦ ?_) r
      · rw [heuler]
        exact neg_mem (Submodule.sum_mem _ fun k _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
      · rw [hcol k]
        exact Submodule.subset_span ⟨k, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      rw [← hcol k]
      exact Submodule.subset_span ⟨i.succAbove k, rfl⟩
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, hspan]

end JacobianMatrices

/-! ### Multi-relation affine Jacobian smoothness equivalence -/

section AffineSmoothEquiv

private theorem exists_injective_submatrix_det_ne_zero {h N : ℕ} (M : Matrix (Fin h) (Fin N) ℂ)
    (hrank : M.rank = h) :
    ∃ (σ : Fin h → Fin N), Function.Injective σ ∧
      (Matrix.of fun r c : Fin h ↦ M c (σ r)).det ≠ 0 := by
  have hspan : Submodule.span ℂ (Set.range M.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun]
  obtain ⟨s, hs_sub, hs_basis⟩ := exists_linearIndependent ℂ (Set.range M.col)
  have htop : Submodule.span ℂ s = ⊤ := by rw [hs_basis.1, hspan]
  let b : Module.Basis s ℂ (Fin h → ℂ) :=
    Module.Basis.mk hs_basis.2 (by rw [Subtype.range_coe, htop])
  have hfin : Finite s := Module.Finite.finite_basis b
  let : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = h := by
    have := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let e : Fin h ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hchoose (r : Fin h) : ∃ k : Fin N, M.col k = (e r).1 := hs_sub (e r).2
  let σ : Fin h → Fin N := fun r ↦ Classical.choose (hchoose r)
  have hσ_eq (r : Fin h) : M.col (σ r) = (e r).1 := Classical.choose_spec (hchoose r)
  have hσ_inj : Function.Injective σ := fun r₁ r₂ h ↦ by
    apply e.injective
    apply Subtype.ext
    rw [← hσ_eq r₁, ← hσ_eq r₂, h]
  refine ⟨σ, hσ_inj, ?_⟩
  let B : Matrix (Fin h) (Fin h) ℂ := Matrix.of fun r c : Fin h ↦ M c (σ r)
  have hlin : LinearIndependent ℂ B.row := by
    have hrow : B.row = fun r ↦ (e r).1 := funext fun r ↦ funext fun c ↦ by
      change M c (σ r) = (e r).1 c
      rw [← hσ_eq r]
      rfl
    rw [hrow]
    exact hs_basis.2.comp e e.injective
  rw [← Matrix.det_transpose]
  have hcol : LinearIndependent ℂ Bᵀ.col := by simpa [Matrix.col_transpose] using hlin
  by_contra hdet
  have hker : LinearMap.ker Bᵀ.mulVecLin ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective Bᵀ.mulVecLin := LinearMap.ker_eq_bot.mp hbot
    have hsurj : Function.Surjective Bᵀ.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hinj
    let f : (Fin h → ℂ) ≃ₗ[ℂ] (Fin h → ℂ) := LinearEquiv.ofBijective Bᵀ.mulVecLin ⟨hinj, hsurj⟩
    have hinv : Bᵀ * LinearMap.toMatrix' f.symm.toLinearMap = 1 := by
      ext i j
      calc (Bᵀ * LinearMap.toMatrix' f.symm.toLinearMap) i j
          = ∑ k, Bᵀ i k * (f.symm (Pi.single j 1)) k := by
            simp only [Matrix.mul_apply, LinearMap.toMatrix'_apply, LinearEquiv.coe_toLinearMap]
        _ = (f (f.symm (Pi.single j 1))) i := rfl
        _ = (Pi.single j (1 : ℂ) : Fin h → ℂ) i := by rw [f.apply_symm_apply]
        _ = (1 : Matrix (Fin h) (Fin h) ℂ) i j := by simp [Matrix.one_apply, Pi.single_apply]
    exact Matrix.det_ne_zero_of_right_inverse hinv hdet
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hv_sum : ∑ i : Fin h, v i • Bᵀ.col i = 0 := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv_mem
    ext j
    have hj := congrFun hv_mem j
    simpa [Matrix.mulVec, dotProduct, Matrix.col, mul_comm] using hj
  have hv0 : ∀ i, v i = 0 := (Fintype.linearIndependent_iff.mp hcol) v hv_sum
  exact hv_ne (funext hv0)

/-- Multi-relation affine Jacobian sufficiency: if the `h × N` Jacobian of `g` has rank `h` at every
common zero of `g` in `ℂ^N`, then `ℂ[X₀, …, X_{N-1}] ⧸ (g)` is locally standard smooth of relative
dimension `N - h`. -/
theorem locally_isStandardSmoothOfRelativeDimension_quotient_of_rank {h N : ℕ}
    (g : Fin h → MvPolynomial (Fin N) ℂ)
    (hsm : ∀ a : Fin N → ℂ, (∀ j, MvPolynomial.aeval a (g j) = 0) →
      (affineTupleJacobian g a).rank = h) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (N - h))
      (algebraMap ℂ (MvPolynomial (Fin N) ℂ ⧸ Ideal.span (Set.range g))) := by
  let Inj := { σ : Fin h → Fin N // Function.Injective σ }
  let detPoly (σ : Inj) : MvPolynomial (Fin N) ℂ :=
    (Matrix.of fun r c : Fin h ↦ MvPolynomial.pderiv (σ.1 r) (g c)).det
  have hS : Ideal.span (Set.range g ∪ Set.range detPoly) = ⊤ := by
    rw [MvPolynomial.span_eq_top_iff_forall_exists_aeval_ne_zero (K := ℂ)]
    intro a
    by_cases ha : ∀ j, MvPolynomial.aeval a (g j) = 0
    · obtain ⟨σ, hσ_inj, hdet⟩ := exists_injective_submatrix_det_ne_zero _ (hsm a ha)
      refine ⟨detPoly ⟨σ, hσ_inj⟩, Or.inr ⟨⟨σ, hσ_inj⟩, rfl⟩, ?_⟩
      change MvPolynomial.aeval a
        (Matrix.of fun r c : Fin h ↦ MvPolynomial.pderiv (σ r) (g c)).det ≠ 0
      rw [AlgHom.map_det]
      exact hdet
    · push Not at ha
      obtain ⟨j, hj⟩ := ha
      exact ⟨g j, Or.inl ⟨j, rfl⟩, hj⟩
  have hspan : Ideal.span (Set.range fun σ : Inj ↦
      Ideal.Quotient.mk (Ideal.span (Set.range g)) (detPoly σ)) = ⊤ := by
    have hmap := congrArg (Ideal.map (Ideal.Quotient.mk (Ideal.span (Set.range g)))) hS
    rw [Ideal.map_top, Ideal.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp] at hmap
    have hg0 : (Ideal.Quotient.mk (Ideal.span (Set.range g)) ∘ g) = 0 := funext fun j ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
    rw [hg0] at hmap
    refine eq_top_iff.mpr (hmap ▸ Ideal.span_le.mpr ?_)
    rintro x (⟨j, rfl⟩ | hx)
    · exact zero_mem _
    · exact Ideal.subset_span hx
  refine RingHom.locally_of_exists RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ _
    hspan (fun σ : Inj ↦ Localization.Away
      (Ideal.Quotient.mk (Ideal.span (Set.range g)) (detPoly σ))) fun σ ↦ ?_
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  let P := Algebra.PreSubmersivePresentation.naive (v := g) σ.1 σ.2
  have hJ : P.jacobian = Ideal.Quotient.mk (Ideal.span (Set.range g)) (detPoly σ) := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    have hmat : P.jacobiMatrix =
        Matrix.of fun r c : Fin h ↦ MvPolynomial.pderiv (σ.1 r) (g c) := by
      ext r c
      simp only [P, Algebra.PreSubmersivePresentation.jacobiMatrix_naive, Matrix.of_apply]
    rw [hmat]
    rfl
  have : IsLocalization.Away P.jacobian
      (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range g)) (detPoly σ))) := by
    rw [hJ]
    infer_instance
  simpa [Algebra.Presentation.dimension] using
    P.isStandardSmoothOfRelativeDimension_localizationAway
      (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range g)) (detPoly σ)))

/-- Converts a `ℂ`-derivation `D : Derivation ℂ A ℂ` (along an algebra map `φ : A →ₐ[ℂ] ℂ`) into
a `ℂ`-algebra homomorphism `A →ₐ[ℂ] TrivSqZeroExt ℂ ℂ`. -/
private noncomputable def derivationToDualAlgHom {A : Type*} [CommRing A] [Algebra ℂ A]
    (φ : A →ₐ[ℂ] ℂ) [Algebra A ℂ] (hφ : ∀ x : A, algebraMap A ℂ x = φ x)
    (D : Derivation ℂ A ℂ) : A →ₐ[ℂ] TrivSqZeroExt ℂ ℂ where
  toFun x := TrivSqZeroExt.inl (φ x) + TrivSqZeroExt.inr (D x)
  map_one' := by simp
  map_mul' x y := by
    have h1 (a : A) (b : ℂ) : a • b = φ a * b := by
      rw [Algebra.smul_def, hφ]
    apply TrivSqZeroExt.ext
    · simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        add_zero, Derivation.leibniz, h1, smul_eq_mul, op_smul_eq_smul]
  map_zero' := by simp
  map_add' x y := by
    apply TrivSqZeroExt.ext <;> simp
  commutes' c := by
    simp only [AlgHom.commutes, Derivation.map_algebraMap, TrivSqZeroExt.inr_zero, add_zero]
    rfl

private theorem rank_affineTupleJacobian_of_locally_isStandardSmooth {h N : ℕ} (hN : h ≤ N)
    (g : Fin h → MvPolynomial (Fin N) ℂ)
    (hloc : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (N - h))
      (algebraMap ℂ (MvPolynomial (Fin N) ℂ ⧸ Ideal.span (Set.range g))))
    (a : Fin N → ℂ) (ha : ∀ j, MvPolynomial.aeval a (g j) = 0) :
    (affineTupleJacobian g a).rank = h := by
  let I : Ideal (MvPolynomial (Fin N) ℂ) := Ideal.span (Set.range g)
  let A := MvPolynomial (Fin N) ℂ ⧸ I
  have hker : I ≤ RingHom.ker (MvPolynomial.aeval a).toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact ha j
  let φ : A →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ I (MvPolynomial.aeval a) fun p hp ↦
    RingHom.mem_ker.mp (hker hp)
  have hspan := hloc.span_eq_top
  have hex : ∃ s : A, φ s ≠ 0 ∧
      Algebra.IsStandardSmoothOfRelativeDimension (N - h) ℂ (Localization.Away s) := by
    by_contra hnone
    push Not at hnone
    have hle : Ideal.span { s : A | RingHom.IsStandardSmoothOfRelativeDimension (N - h)
        ((algebraMap A (Localization.Away s)).comp (algebraMap ℂ A)) } ≤
        RingHom.ker φ.toRingHom := by
      rw [Ideal.span_le]
      intro s hs
      change φ s = 0
      by_contra hne
      change RingHom.IsStandardSmoothOfRelativeDimension (N - h)
        ((algebraMap A (Localization.Away s)).comp (algebraMap ℂ A)) at hs
      rw [← IsScalarTower.algebraMap_eq,
        RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at hs
      exact hnone s hne hs
    rw [hspan] at hle
    have h1 : (1 : A) ∈ RingHom.ker φ.toRingHom := hle trivial
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨s, hs_ne, hsmL⟩ := hex
  let L := Localization.Away s
  have hunit : IsUnit (φ s) := isUnit_iff_ne_zero.mpr hs_ne
  let φL : L →ₐ[ℂ] ℂ := IsLocalization.liftAlgHom (M := Submonoid.powers s) (f := φ) (by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact hunit.pow n)
  have hφL_comp (x : A) : φL (algebraMap A L x) = φ x := by
    change IsLocalization.lift (M := Submonoid.powers s) (g := φ.toRingHom) _ (algebraMap A L x) = _
    exact IsLocalization.lift_eq _ x
  have hNontrivL : Nontrivial L := by
    refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
    have := congrArg φL h01
    simp only [map_zero, map_one] at this
    exact zero_ne_one this
  let _ : Algebra L ℂ := φL.toRingHom.toAlgebra
  let _ : Algebra A ℂ := φ.toRingHom.toAlgebra
  have htowerAL : IsScalarTower A L ℂ := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change φ x = φL (algebraMap A L x)
    exact (hφL_comp x).symm
  have htowerℂL : IsScalarTower ℂ L ℂ := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change c = φL (algebraMap ℂ L c)
    exact (φL.commutes c).symm
  have htowerℂA : IsScalarTower ℂ A ℂ := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change c = φ (algebraMap ℂ A c)
    exact (φ.commutes c).symm
  -- Step 1: `finrank ℂ (Derivation ℂ L ℂ) = N - h`.
  have : Algebra.IsStandardSmooth ℂ L :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (N - h)
  have hfree : Module.Free L (KaehlerDifferential ℂ L) := inferInstance
  have hrankΩ : Module.rank L (KaehlerDifferential ℂ L) = N - h :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (N - h)
  let bΩ := Module.Free.chooseBasis L (KaehlerDifferential ℂ L)
  have hcardΩ :
      Cardinal.mk (Module.Free.ChooseBasisIndex L (KaehlerDifferential ℂ L)) = N - h := by
    rw [bΩ.mk_eq_rank'', hrankΩ]
  have hfinΩ : Finite (Module.Free.ChooseBasisIndex L (KaehlerDifferential ℂ L)) := by
    rw [← Cardinal.lt_aleph0_iff_finite, hcardΩ]
    exact Cardinal.natCast_lt_aleph0
  let : Fintype (Module.Free.ChooseBasisIndex L (KaehlerDifferential ℂ L)) := Fintype.ofFinite _
  have hcardΩ_nat : Fintype.card (Module.Free.ChooseBasisIndex L (KaehlerDifferential ℂ L)) =
      N - h := by
    apply Nat.cast_injective (R := Cardinal)
    rw [← Cardinal.mk_fintype, hcardΩ]
  let eDerΩ : (KaehlerDifferential ℂ L →ₗ[L] ℂ) ≃ₗ[ℂ]
      (Module.Free.ChooseBasisIndex L (KaehlerDifferential ℂ L) → ℂ) :=
    { toFun := fun f idx ↦ f (bΩ idx)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦ bΩ.constr ℤ v
      left_inv := fun f ↦ bΩ.ext fun idx ↦ by simp
      right_inv := fun v ↦ funext fun idx ↦ by simp }
  let eDerL : Derivation ℂ L ℂ ≃ₗ[ℂ] (KaehlerDifferential ℂ L →ₗ[L] ℂ) :=
    ((KaehlerDifferential.linearMapEquivDerivation (R := ℂ) (S := L)
      (M := ℂ)).restrictScalars ℂ).symm
  have hfinDerL : Module.finrank ℂ (Derivation ℂ L ℂ) = N - h := by
    rw [(eDerL.trans eDerΩ).finrank_eq, Module.finrank_fintype_fun_eq_card, hcardΩ_nat]
  -- Step 2: `Derivation ℂ L ℂ ≃ₗ[ℂ] Derivation ℂ A ℂ` via `TrivSqZeroExt ℂ ℂ`.
  let resDer : Derivation ℂ L ℂ →ₗ[ℂ] Derivation ℂ A ℂ :=
    { toFun := fun D ↦
        { toFun := fun x ↦ D (algebraMap A L x)
          map_add' := fun x y ↦ by rw [map_add (algebraMap A L), D.map_add]
          map_smul' := fun c x ↦ by
            rw [Algebra.smul_def, map_mul (algebraMap A L), ← IsScalarTower.algebraMap_apply,
              ← Algebra.smul_def, D.map_smul]
            rfl
          map_one_eq_zero' := by
            change D (algebraMap A L 1) = 0
            rw [map_one (algebraMap A L), D.map_one_eq_zero]
          leibniz' := fun x y ↦ by
            change D (algebraMap A L (x * y)) =
              x • D (algebraMap A L y) + y • D (algebraMap A L x)
            rw [map_mul (algebraMap A L), D.leibniz]
            change φL (algebraMap A L x) * D (algebraMap A L y) +
                φL (algebraMap A L y) * D (algebraMap A L x) =
              φ x * D (algebraMap A L y) + φ y * D (algebraMap A L x)
            rw [hφL_comp, hφL_comp] }
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  have hres_bij : Function.Bijective resDer := by
    constructor
    · intro D₁ D₂ hD
      let ψ₁ := derivationToDualAlgHom φL (fun _ ↦ rfl) D₁
      let ψ₂ := derivationToDualAlgHom φL (fun _ ↦ rfl) D₂
      have hcomp : ψ₁.toRingHom.comp (algebraMap A L) = ψ₂.toRingHom.comp (algebraMap A L) := by
        apply RingHom.ext
        intro x
        have hx : D₁ (algebraMap A L x) = D₂ (algebraMap A L x) :=
          congrArg (fun D : Derivation ℂ A ℂ ↦ D x) hD
        change TrivSqZeroExt.inl (φL (algebraMap A L x)) +
            TrivSqZeroExt.inr (D₁ (algebraMap A L x)) =
          TrivSqZeroExt.inl (φL (algebraMap A L x)) +
            TrivSqZeroExt.inr (D₂ (algebraMap A L x))
        rw [hx]
      have hψ : ψ₁.toRingHom = ψ₂.toRingHom :=
        IsLocalization.ringHom_ext (Submonoid.powers s) hcomp
      ext y
      have hy := congrArg TrivSqZeroExt.snd (RingHom.congr_fun hψ y)
      simpa [ψ₁, ψ₂, derivationToDualAlgHom] using hy
    · intro D
      let ψA := derivationToDualAlgHom φ (fun _ ↦ rfl) D
      have hunitDual : IsUnit (ψA s) := by
        rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
        simpa [ψA, derivationToDualAlgHom] using hunit
      let ψL : L →ₐ[ℂ] TrivSqZeroExt ℂ ℂ :=
        IsLocalization.liftAlgHom (M := Submonoid.powers s) (f := ψA) (by
          rintro ⟨_, n, rfl⟩
          rw [map_pow]
          exact hunitDual.pow n)
      have hfst : ∀ y : L, (ψL y).fst = φL y := by
        have hrf : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.comp ψL.toRingHom = φL.toRingHom := by
          apply IsLocalization.ringHom_ext (Submonoid.powers s)
          apply RingHom.ext
          intro x
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          dsimp only [ψL]
          rw [IsLocalization.liftAlgHom_apply, hφL_comp]
          simp [ψA, derivationToDualAlgHom]
        exact fun y ↦ RingHom.congr_fun hrf y
      let DL : Derivation ℂ L ℂ :=
        { toFun := fun y ↦ (ψL y).snd
          map_add' := fun x y ↦ by simp [map_add]
          map_smul' := fun c y ↦ by
            change (ψL (c • y)).snd = c • (ψL y).snd
            rw [map_smul]
            rfl
          map_one_eq_zero' := by simp
          leibniz' := fun x y ↦ by
            have hmul := congrArg TrivSqZeroExt.snd (map_mul ψL x y)
            simp only [TrivSqZeroExt.snd_mul, hfst, smul_eq_mul, op_smul_eq_smul] at hmul
            change (ψL (x * y)).snd = φL x * (ψL y).snd + φL y * (ψL x).snd
            rw [hmul] }
      refine ⟨DL, ?_⟩
      ext x
      change (ψL (algebraMap A L x)).snd = D x
      dsimp only [ψL]
      rw [IsLocalization.liftAlgHom_apply]
      simp [ψA, derivationToDualAlgHom]
  have hfinDerA : Module.finrank ℂ (Derivation ℂ A ℂ) = N - h := by
    rw [← (LinearEquiv.ofBijective resDer hres_bij).finrank_eq, hfinDerL]
  -- Step 3: `Derivation ℂ A ℂ ≃ₗ[ℂ] ker (affineTupleJacobian g a).mulVecLin`.
  have hder_poly (D : Derivation ℂ A ℂ) (p : MvPolynomial (Fin N) ℂ) :
      D (Ideal.Quotient.mk I p) =
        ∑ k : Fin N, MvPolynomial.aeval a (MvPolynomial.pderiv k p) *
          D (Ideal.Quotient.mk I (X k)) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk I (C c) = algebraMap ℂ A c := rfl
      rw [this, Derivation.map_algebraMap]
      simp
    | add p q hp hq =>
      simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
    | mul_X p k hp =>
      have hmk : Ideal.Quotient.mk I (p * X k) =
          Ideal.Quotient.mk I p * Ideal.Quotient.mk I (X k) := map_mul _ _ _
      have hsmul (q : MvPolynomial (Fin N) ℂ) (c : ℂ) :
          (Ideal.Quotient.mk I q) • c = MvPolynomial.aeval a q * c := rfl
      have hpderiv (j : Fin N) :
          MvPolynomial.aeval a (MvPolynomial.pderiv j (p * X k)) =
            MvPolynomial.aeval a (MvPolynomial.pderiv j p) * a k +
              if j = k then MvPolynomial.aeval a p else 0 := by
        rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          MvPolynomial.aeval_X, MvPolynomial.pderiv_X, Pi.single_apply]
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, map_one, mul_one]
          ring
        · simp only [hjk, Ne.symm hjk, ↓reduceIte, map_zero, mul_zero, zero_add, add_zero]
          ring
      rw [hmk, Derivation.leibniz, hsmul, hsmul, hp, MvPolynomial.aeval_X]
      simp only [hpderiv, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      have hsum : ∑ x : Fin N, a k * (MvPolynomial.aeval a (MvPolynomial.pderiv x p) *
            D (Ideal.Quotient.mk I (X x))) =
          ∑ x : Fin N, MvPolynomial.aeval a (MvPolynomial.pderiv x p) * a k *
            D (Ideal.Quotient.mk I (X x)) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum]
      ring
  let toKer : Derivation ℂ A ℂ →ₗ[ℂ]
      LinearMap.ker (affineTupleJacobian g a).mulVecLin :=
    { toFun := fun D ↦ ⟨fun k ↦ D (Ideal.Quotient.mk I (X k)), by
        rw [LinearMap.mem_ker]
        ext j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, affineTupleJacobian,
          Matrix.of_apply, Pi.zero_apply]
        have h0 : Ideal.Quotient.mk I (g j) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
        have hd := hder_poly D (g j)
        rw [h0, map_zero] at hd
        exact hd.symm⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have htoKer_bij : Function.Bijective toKer := by
    constructor
    · intro D₁ D₂ h
      ext x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [hder_poly D₁ p, hder_poly D₂ p]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : D₁ (Ideal.Quotient.mk I (X k)) = D₂ (Ideal.Quotient.mk I (X k)) :=
        congrFun (congrArg Subtype.val h) k
      rw [hk]
    · rintro ⟨v, hv⟩
      let dPoly (p : MvPolynomial (Fin N) ℂ) : ℂ :=
        ∑ k : Fin N, MvPolynomial.aeval a (MvPolynomial.pderiv k p) * v k
      have hdPoly_add (p q) : dPoly (p + q) = dPoly p + dPoly q := by
        simp [dPoly, add_mul, Finset.sum_add_distrib]
      have hdPoly_mul (p q) :
          dPoly (p * q) = MvPolynomial.aeval a p * dPoly q + MvPolynomial.aeval a q * dPoly p := by
        simp only [dPoly, Derivation.leibniz, map_add, map_mul, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum]
        ring_nf
      have hdPoly_I : ∀ p ∈ I, dPoly p = 0 := fun p hp ↦ by
        refine Submodule.span_induction (fun x hx ↦ ?_) (by simp [dPoly])
          (fun x y _ _ hx hy ↦ by rw [hdPoly_add, hx, hy, add_zero])
          (fun q x hxI hx ↦ ?_) hp
        · obtain ⟨j, rfl⟩ := hx
          have hj := congrFun (LinearMap.mem_ker.mp hv) j
          simpa [dPoly, Matrix.mulVec, dotProduct, affineTupleJacobian] using hj
        · rw [smul_eq_mul, hdPoly_mul, hx, mul_zero, zero_add]
          have hx0 : MvPolynomial.aeval a x = 0 := RingHom.mem_ker.mp (hker hxI)
          rw [hx0, zero_mul]
      let fQuot : A → ℂ := Quotient.lift dPoly fun p q hpq ↦ by
        have hsub : p - q ∈ I :=
          (Ideal.Quotient.mk_eq_mk_iff_sub_mem p q).mp (Quotient.sound hpq)
        have h0 := hdPoly_I (p - q) hsub
        have hlin : dPoly (p - q) = dPoly p - dPoly q := by
          simp [dPoly, sub_mul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mp (hlin ▸ h0)
      let D : Derivation ℂ A ℂ :=
        { toFun := fQuot
          map_add' := fun x y ↦ by
            obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
            exact hdPoly_add p q
          map_smul' := fun c x ↦ by
            obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
            change dPoly (c • p) = c * dPoly p
            simp [dPoly, Finset.mul_sum, mul_assoc]
          map_one_eq_zero' := by change dPoly 1 = 0; simp [dPoly]
          leibniz' := fun x y ↦ by
            obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
            exact hdPoly_mul p q }
      refine ⟨D, Subtype.ext (funext fun k ↦ ?_)⟩
      change dPoly (X k) = v k
      simp [dPoly, MvPolynomial.pderiv_X, Pi.single_apply]
  have hfinKer : Module.finrank ℂ (LinearMap.ker (affineTupleJacobian g a).mulVecLin) = N - h := by
    rw [← (LinearEquiv.ofBijective toKer htoKer_bij).finrank_eq, hfinDerA]
  have hrn := LinearMap.finrank_range_add_finrank_ker (affineTupleJacobian g a).mulVecLin
  rw [Module.finrank_fin_fun, hfinKer] at hrn
  change Module.finrank ℂ (LinearMap.range (affineTupleJacobian g a).mulVecLin) = h
  omega

end AffineSmoothEquiv

/-! ### Nonemptiness of complete intersections via Krull's height theorem -/

section Nonemptiness

private theorem mem_originIdeal_iff_eval_zero {N : ℕ} (p : MvPolynomial (Fin (N + 1)) ℂ) :
    p ∈ Ideal.span (Set.range (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℂ)) ↔
      MvPolynomial.eval (0 : Fin (N + 1) → ℂ) p = 0 := by
  constructor
  · intro hp
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by simp only [map_add, hx, hy, add_zero])
      (fun a x _ hx ↦ by simp only [smul_eq_mul, map_mul, hx, mul_zero]) hp
    obtain ⟨i, rfl⟩ := hx
    simp
  · intro hp
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun m _ ↦ ?_
    by_cases hm0 : m = 0
    · subst hm0
      have hc0 : p.coeff 0 = 0 := by
        rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
        exact hp
      simp [hc0]
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
      have hmul : MvPolynomial.monomial m (p.coeff m) =
          MvPolynomial.monomial (m - Finsupp.single i 1) (p.coeff m) * MvPolynomial.X i := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))]
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- In `ℂ[X₀, …, X_N]`, the homogeneous maximal ideal `(X₀, …, X_N)` has height at least `N + 1`. -/
private theorem le_height_originIdeal (N : ℕ) :
    ((N + 1 : ℕ) : ℕ∞) ≤
      (Ideal.span (Set.range (MvPolynomial.X :
        Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℂ))).height := by
  let P (k : Fin (N + 2)) : Ideal (MvPolynomial (Fin (N + 1)) ℂ) :=
    RingHom.ker (MvPolynomial.aeval (R := ℂ) (S₁ := MvPolynomial (Fin (N + 1)) ℂ)
      (fun i : Fin (N + 1) ↦ if (i : ℕ) < k then 0 else MvPolynomial.X i)).toRingHom
  have hPrime (k : Fin (N + 2)) : (P k).IsPrime := by
    have : IsDomain (MvPolynomial (Fin (N + 1)) ℂ) := inferInstance
    exact RingHom.ker_isPrime _
  have hlt (k : Fin (N + 1)) : P k.castSucc < P k.succ := by
    refine lt_of_le_of_ne ?_ ?_
    · intro p hp
      rw [RingHom.mem_ker] at hp ⊢
      let f1 := MvPolynomial.aeval (R := ℂ) (S₁ := MvPolynomial (Fin (N + 1)) ℂ)
        (fun i : Fin (N + 1) ↦ if (i : ℕ) < k.castSucc then 0 else MvPolynomial.X i)
      let f2 := MvPolynomial.aeval (R := ℂ) (S₁ := MvPolynomial (Fin (N + 1)) ℂ)
        (fun i : Fin (N + 1) ↦ if (i : ℕ) < k.succ then 0 else MvPolynomial.X i)
      have hcomp : f2.comp f1 = f2 := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, f1, f2, MvPolynomial.aeval_X]
        by_cases h1 : (i : ℕ) < k.castSucc
        · have h2 : (i : ℕ) < k.succ := by
            simp only [Fin.val_castSucc, Fin.val_succ] at h1 ⊢; omega
          simp only [h1, h2, ↓reduceIte, map_zero]
        · simp only [h1, ↓reduceIte, MvPolynomial.aeval_X]
      have h0 : f1 p = 0 := hp
      calc f2 p = f2 (f1 p) := (AlgHom.congr_fun hcomp p).symm
        _ = 0 := by rw [h0, map_zero]
    · intro heq
      have hmem : MvPolynomial.X k ∈ P k.succ := by
        simp [P]
      rw [← heq] at hmem
      simp [P] at hmem
  let s : LTSeries (PrimeSpectrum (MvPolynomial (Fin (N + 1)) ℂ)) :=
    { length := N + 1
      toFun := fun k ↦ ⟨P k, hPrime k⟩
      step := fun k ↦ hlt k }
  have hlast : s.last.asIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℂ)) := by
    intro p hp
    rw [mem_originIdeal_iff_eval_zero]
    have h0 : MvPolynomial.aeval (fun i : Fin (N + 1) ↦
        if (i : ℕ) < N + 1 then (0 : MvPolynomial (Fin (N + 1)) ℂ) else X i) p = 0 := hp
    have hfun : (fun i : Fin (N + 1) ↦
        if (i : ℕ) < N + 1 then (0 : MvPolynomial (Fin (N + 1)) ℂ) else X i) = 0 :=
      funext fun i ↦ by simp [i.isLt]
    rw [hfun] at h0
    have hC := congrArg (MvPolynomial.eval (0 : Fin (N + 1) → ℂ)) h0
    have hcomp : (MvPolynomial.aeval (0 : Fin (N + 1) → ℂ)).comp
        (MvPolynomial.aeval (0 : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℂ)) =
        MvPolynomial.aeval (0 : Fin (N + 1) → ℂ) := by
      apply MvPolynomial.algHom_ext; intro i; simp
    simpa [AlgHom.comp_apply] using (AlgHom.congr_fun hcomp p).symm.trans (by simpa using hC)
  have hmPrime : (Ideal.span (Set.range (MvPolynomial.X :
      Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℂ))).IsPrime := by
    have heq : Ideal.span (Set.range (MvPolynomial.X :
        Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℂ)) =
        RingHom.ker (MvPolynomial.eval (0 : Fin (N + 1) → ℂ)) :=
      Ideal.ext fun p ↦ mem_originIdeal_iff_eval_zero p
    rw [heq]
    exact RingHom.ker_isPrime _
  let mSpec : PrimeSpectrum (MvPolynomial (Fin (N + 1)) ℂ) := ⟨_, hmPrime⟩
  have hlen : (s.length : ℕ∞) ≤ Order.height mSpec := Order.length_le_height hlast
  rw [← PrimeSpectrum.height_eq_orderHeight] at hlen
  simpa [s, mSpec] using hlen

/-- Any `h ≤ N` homogeneous complex polynomials of positive degrees in `N + 1` variables have a
common nonzero zero in `ℂ^{N+1}`. -/
theorem exists_nonzero_common_zero_of_homogTuple {N h : ℕ} {d : Fin h → ℕ}
    (hN : h ≤ N) (hd : ∀ j, 1 ≤ d j) (F : HomogTupleSpace N d) :
    ∃ z : Fin (N + 1) → ℂ, z ≠ 0 ∧ ∀ j : Fin h, MvPolynomial.aeval z (F.component j).1 = 0 := by
  let I : Ideal (MvPolynomial (Fin (N + 1)) ℂ) :=
    Ideal.span (Set.range fun j : Fin h ↦ (F.component j).1)
  let m₀ : Ideal (MvPolynomial (Fin (N + 1)) ℂ) :=
    Ideal.span (Set.range (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℂ))
  have hm₀_prime : m₀.IsPrime := by
    have : m₀ = RingHom.ker (MvPolynomial.eval (0 : Fin (N + 1) → ℂ)) :=
      Ideal.ext fun p ↦ mem_originIdeal_iff_eval_zero p
    rw [this]
    exact RingHom.ker_isPrime _
  have hIm₀ : I ≤ m₀ := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    change (F.component j).1 ∈ Ideal.span (Set.range MvPolynomial.X)
    rw [mem_originIdeal_iff_eval_zero]
    have hhom := (MvPolynomial.mem_homogeneousSubmodule (d j) _).mp (F.component j).2
    have h0 := hhom.eval_smul (0 : ℂ) (0 : Fin (N + 1) → ℂ)
    simp only [smul_zero, zero_pow (Nat.ne_of_gt (hd j)), zero_mul] at h0
    exact h0
  obtain ⟨P, hPmin, hPm₀⟩ := Ideal.exists_minimalPrimes_le hIm₀
  have hPprime : P.IsPrime := hPmin.1.1
  have hPheight : P.height ≤ h := by
    let s : Finset (MvPolynomial (Fin (N + 1)) ℂ) :=
      Finset.univ.image fun j : Fin h ↦ (F.component j).1
    have hs : (s : Set (MvPolynomial (Fin (N + 1)) ℂ)) =
        Set.range fun j : Fin h ↦ (F.component j).1 := by
      simp [s]
    have hPmin' : P ∈ (Ideal.span (s : Set (MvPolynomial (Fin (N + 1)) ℂ))).minimalPrimes := by
      rwa [hs]
    exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hPmin').trans
      (Nat.cast_le.mpr (Finset.card_image_le.trans (by simp)))
  have hPne : P ≠ m₀ := by
    intro heq
    have hge : ((N + 1 : ℕ) : ℕ∞) ≤ m₀.height := le_height_originIdeal N
    rw [← heq] at hge
    have hle : ((N + 1 : ℕ) : ℕ∞) ≤ (h : ℕ∞) := hge.trans hPheight
    rw [Nat.cast_le] at hle
    omega
  have hnotle : ¬ m₀ ≤ P := fun hle ↦ hPne (le_antisymm hPm₀ hle)
  have hzero : ∃ z ∈ MvPolynomial.zeroLocus ℂ P, z ≠ 0 := by
    by_contra hall
    push Not at hall
    have hle : m₀ ≤ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ P) := by
      intro p hp z hz
      rw [hall z hz]
      exact (mem_originIdeal_iff_eval_zero p).mp hp
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P] at hle
    exact hnotle hle
  obtain ⟨z, hzP, hz0⟩ := hzero
  refine ⟨z, hz0, fun j ↦ ?_⟩
  exact hzP (F.component j).1 (hPmin.1.2 (Ideal.subset_span ⟨j, rfl⟩))

/-- For `h ≤ N` and positive degrees, `homogTupleSubscheme F` is always nonempty. -/
theorem nonempty_homogTupleSubscheme {N h : ℕ} {d : Fin h → ℕ}
    (hN : h ≤ N) (hd : ∀ j, 1 ≤ d j) (F : HomogTupleSpace N d) :
    Nonempty (homogTupleSubscheme F) := by
  obtain ⟨z, hz0, hz⟩ := exists_nonzero_common_zero_of_homogTuple hN hd F
  have hmem : projPointOfVec z hz0 ∈ projectiveZeroLocus F :=
    (projPointOfVec_mem_projectiveZeroLocus_iff F hz0).mpr hz
  rw [mem_projectiveZeroLocus_iff] at hmem
  obtain ⟨q, -⟩ := hmem
  exact ⟨q.toScheme⟩

end Nonemptiness

/-! ### Main Jacobian criterion and openness of the smooth locus -/

section MainJacobianCriterion

/-- **Jacobian criterion for smooth complete intersections in `ℙ^N_ℂ`**: for `h ≤ N` and positive
multidegree `d`, `F ∈ smoothCompleteIntersectionLocus N d` iff `homogTupleJacobian F z` has full
rank `h` at every nonzero common zero `z ∈ ℂ^{N+1} \ {0}` of `F`. -/
theorem mem_smoothCompleteIntersectionLocus_iff_jacobian {N h : ℕ} {d : Fin h → ℕ}
    (hN : h ≤ N) (hd : ∀ j, 1 ≤ d j) (F : HomogTupleSpace N d) :
    F ∈ smoothCompleteIntersectionLocus N d ↔
      ∀ z : Fin (N + 1) → ℂ, z ≠ 0 →
        (∀ j : Fin h, MvPolynomial.aeval z (F.component j).1 = 0) →
        (homogTupleJacobian F z).rank = h := by
  let I := homogTupleIdeal F
  have hmap (i : Fin (N + 1)) :
      I.toIdeal.map (TauCeti.dehomogenize i) =
        Ideal.span (Set.range fun j : Fin h ↦ TauCeti.dehomogenize i (F.component j).1) := by
    rw [homogTupleIdeal_toIdeal, Ideal.map_span, ← Set.range_comp]
    rfl
  let eChart (i : Fin (N + 1)) :
      HomogeneousLocalization.Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i)) ≃ₐ[ℂ]
        (MvPolynomial (Fin N) ℂ ⧸
          Ideal.span (Set.range fun j : Fin h ↦ TauCeti.dehomogenize i (F.component j).1)) :=
    (I.awayEquivDehomogenize i).trans (Ideal.quotientEquivAlgOfEq ℂ (hmap i))
  have hchartIff (i : Fin (N + 1)) :
      SmoothOfRelativeDimension (N - h)
          (Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
            (I.mk_X_mem_quotientGrading i) Nat.one_pos ≫
            (homogTupleSubscheme F ↘ Spec (.of ℂ))) ↔
        RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (N - h))
          (algebraMap ℂ (MvPolynomial (Fin N) ℂ ⧸
            Ideal.span (Set.range fun j : Fin h ↦ TauCeti.dehomogenize i (F.component j).1))) := by
    change SmoothOfRelativeDimension (N - h)
        (Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
          (I.mk_X_mem_quotientGrading i) Nat.one_pos ≫
          Proj.toSpecCoeff I.quotientGrading) ↔ _
    rw [Proj.awayι_toSpecCoeff,
      HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (N - h))]
    have hcomp1 : (eChart i).toRingEquiv.toRingHom.comp
        (algebraMap ℂ (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i)))) =
        algebraMap ℂ _ := (eChart i).toAlgHom.comp_algebraMap
    have hcomp2 : (eChart i).symm.toRingEquiv.toRingHom.comp (algebraMap ℂ _) =
        algebraMap ℂ _ := (eChart i).symm.toAlgHom.comp_algebraMap
    constructor
    · intro hloc
      rw [← hcomp1]
      exact (RingHom.locally_respectsIso
        RingHom.isStandardSmoothOfRelativeDimension_respectsIso).left _ (eChart i).toRingEquiv hloc
    · intro hloc
      rw [← hcomp2]
      exact (RingHom.locally_respectsIso
        RingHom.isStandardSmoothOfRelativeDimension_respectsIso).left _
          (eChart i).symm.toRingEquiv hloc
  rw [mem_smoothCompleteIntersectionLocus_iff]
  constructor
  · rintro ⟨_, _, hsm⟩ z hz0 hz
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz0
    simp only [Pi.zero_apply] at hi
    let a : Fin N → ℂ := fun k ↦ z (i.succAbove k) / z i
    have hrel : Fin.insertNth (α := fun _ ↦ ℂ) i 1 a = (z i)⁻¹ • z := funext fun r ↦ by
      refine Fin.succAboveCases i ?_ (fun k ↦ ?_) r
      · simp [inv_mul_cancel₀ hi]
      · simp [a, inv_mul_eq_div]
    have ha : ∀ j : Fin h,
        MvPolynomial.aeval a (TauCeti.dehomogenize i (F.component j).1) = 0 := fun j ↦ by
      rw [TauCeti.aeval_dehomogenize, hrel]
      have hhom := (MvPolynomial.mem_homogeneousSubmodule (d j) _).mp (F.component j).2
      rw [hhom.aeval_smul, hz j, smul_zero]
    have hsm_away : SmoothOfRelativeDimension (N - h)
        (Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
          (I.mk_X_mem_quotientGrading i) Nat.one_pos ≫
          (homogTupleSubscheme F ↘ Spec (.of ℂ))) :=
      HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension (N - h)) _ _ hsm
    have hloc := (hchartIff i).mp hsm_away
    have haff := rank_affineTupleJacobian_of_locally_isStandardSmooth hN _ hloc a ha
    have hha : ∀ j : Fin h,
        MvPolynomial.aeval (Fin.insertNth (α := fun _ ↦ ℂ) i 1 a) (F.component j).1 = 0 :=
      fun j ↦ by
        have := ha j
        rwa [TauCeti.aeval_dehomogenize] at this
    have hJ := rank_homogTupleJacobian_insertNth_eq_affine F i a hha
    rw [hrel, rank_homogTupleJacobian_smul F z (inv_ne_zero hi)] at hJ
    exact hJ.trans haff
  · intro hjac
    refine ⟨hN, nonempty_homogTupleSubscheme hN hd F, ?_⟩
    let 𝒰 := (Proj.affineOpenCoverOfIrrelevantLESpan I.quotientGrading
      (fun i ↦ Ideal.Quotient.mk I.toIdeal (X i)) I.mk_X_mem_quotientGrading
      (fun _ ↦ one_pos) I.irrelevant_le_span_range_mk_X).openCover
    have (i : 𝒰.I₀) : IsAffine (𝒰.X i) := inferInstanceAs (IsAffine (Spec _))
    refine HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension (N - h)) 𝒰
      fun i ↦
        (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension (N - h))).mp ?_
    let i' : Fin (N + 1) := i
    refine (hchartIff i').mpr (locally_isStandardSmoothOfRelativeDimension_quotient_of_rank _
      fun a ha ↦ ?_)
    have hha : ∀ j : Fin h,
        MvPolynomial.aeval (Fin.insertNth (α := fun _ ↦ ℂ) i' 1 a) (F.component j).1 = 0 :=
      fun j ↦ by
        have := ha j
        rwa [TauCeti.aeval_dehomogenize] at this
    rw [← rank_homogTupleJacobian_insertNth_eq_affine F i' a hha]
    exact hjac _ (insertNth_one_ne_zero i' a) hha

/-- Pointwise singularity predicate: `F` is singular at `p ∈ (ℙ^N_ℂ)^{an}` iff `p` lies in the
zero locus of `F` and the homogeneous Jacobian at a lift of `p` has rank `< h`. -/
def isSingularAt {N h : ℕ} {d : Fin h → ℕ} (F : HomogTupleSpace N d)
    (p : (projectiveSpace ℂ N).Analytification ℂ) : Prop :=
  ∃ (z : Fin (N + 1) → ℂ) (hz : z ≠ 0), projPointOfVec z hz = p ∧
    (∀ j : Fin h, MvPolynomial.aeval z (F.component j).1 = 0) ∧
    (homogTupleJacobian F z).rank < h

/-- `F` is singular at `projPointOfVec z hz` iff every homogeneous component of `F` vanishes at `z`
and `homogTupleJacobian F z` has rank strictly less than `h`. -/
theorem isSingularAt_projPointOfVec_iff {N h : ℕ} {d : Fin h → ℕ} (F : HomogTupleSpace N d)
    {z : Fin (N + 1) → ℂ} (hz : z ≠ 0) :
    isSingularAt F (projPointOfVec z hz) ↔
      (∀ j : Fin h, MvPolynomial.aeval z (F.component j).1 = 0) ∧
      (homogTupleJacobian F z).rank < h := by
  constructor
  · rintro ⟨w, hw, heq, hw0, hrank⟩
    obtain ⟨c, hc, rfl⟩ := (projPointOfVec_eq_iff hw hz).mp heq
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hhom := (MvPolynomial.mem_homogeneousSubmodule (d j) _).mp (F.component j).2
      have h0 := hw0 j
      rw [hhom.aeval_smul, smul_eq_mul, mul_eq_zero] at h0
      exact h0.resolve_left (pow_ne_zero _ hc)
    · rwa [rank_homogTupleJacobian_smul F z hc] at hrank
  · rintro ⟨hz0, hrank⟩
    exact ⟨z, hz, rfl, hz0, hrank⟩

/-- Non-vacuity witness for `isSingularAt`: for `1 ≤ h`, the zero tuple
`fun _ ↦ 0 : HomogTupleSpace N d` is singular at every point `p ∈ (ℙ^N_ℂ)^{an}`. -/
theorem isSingularAt_zeroTuple {N h : ℕ} {d : Fin h → ℕ} (hh : 1 ≤ h)
    (p : (projectiveSpace ℂ N).Analytification ℂ) :
    isSingularAt (fun _ ↦ 0 : HomogTupleSpace N d) p := by
  obtain ⟨z, hz, rfl⟩ := exists_projPointOfVec_eq p
  refine (isSingularAt_projPointOfVec_iff (fun _ ↦ 0 : HomogTupleSpace N d) hz).mpr ⟨?_, ?_⟩
  · intro j
    change MvPolynomial.aeval z (0 : MvPolynomial (Fin (N + 1)) ℂ) = 0
    exact map_zero _
  · have hJ : homogTupleJacobian (fun _ ↦ 0 : HomogTupleSpace N d) z = 0 := by
      ext j k
      change MvPolynomial.aeval z (MvPolynomial.pderiv k (0 : MvPolynomial (Fin (N + 1)) ℂ)) = 0
      simp
    rw [hJ, Matrix.rank_zero]
    exact hh

/-- For `h ≤ N` and positive multidegree `d`, `F` lies in `smoothCompleteIntersectionLocus N d` iff
`F` has no singular point in `(ℙ^N_ℂ)^{an}`. -/
theorem mem_smoothCompleteIntersectionLocus_iff_not_exists_isSingularAt {N h : ℕ}
    {d : Fin h → ℕ} (hN : h ≤ N) (hd : ∀ j, 1 ≤ d j) (F : HomogTupleSpace N d) :
    F ∈ smoothCompleteIntersectionLocus N d ↔
      ¬ ∃ p : (projectiveSpace ℂ N).Analytification ℂ, isSingularAt F p := by
  rw [mem_smoothCompleteIntersectionLocus_iff_jacobian hN hd F]
  constructor
  · rintro hjac ⟨p, z, hz0, -, hz, hlt⟩
    exact (ne_of_lt hlt) (hjac z hz0 hz)
  · intro hno z hz0 hz
    have hle : (homogTupleJacobian F z).rank ≤ h := by
      have := (homogTupleJacobian F z).rank_le_height
      simpa using this
    refine le_antisymm hle (not_lt.mp fun hlt ↦ hno ⟨projPointOfVec z hz0, z, hz0, rfl, hz, hlt⟩)

/-- Evaluation `(F, z) ↦ aeval z (F.component j).1` is jointly continuous. -/
theorem continuous_eval_homogTuple {N h : ℕ} {d : Fin h → ℕ} (j : Fin h) :
    Continuous (fun p : HomogTupleSpace N d × (Fin (N + 1) → ℂ) ↦
      MvPolynomial.aeval p.2 (p.1.component j).1) := by
  have heq : (fun p : HomogTupleSpace N d × (Fin (N + 1) → ℂ) ↦
      MvPolynomial.aeval p.2 (p.1.component j).1) =
      fun p ↦ ∑ s : HomogMonomialIndex N (d j),
        homogTupleSpaceHomeomorphCoeff N d p.1 j s *
          ∏ i : Fin (N + 1), p.2 i ^ s.1 i := by
    ext ⟨F, z⟩
    have hrec := (homogSubmoduleEquivCoeff N (d j)).symm_apply_apply (F.component j)
    have hval := congrArg (fun q ↦ MvPolynomial.aeval z q.1) hrec
    rw [← hval, homogSubmoduleEquivCoeff_symm_apply, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [homogSubmoduleEquivCoeff_apply, ← homogTupleSpaceHomeomorphCoeff_apply,
      MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
      Finsupp.prod_fintype _ _ (by simp)]
  rw [heq]
  refine continuous_finsetSum _ fun s _ ↦ Continuous.mul ?_ ?_
  · exact ((continuous_apply s).comp ((continuous_apply j).comp
      ((homogTupleSpaceHomeomorphCoeff N d).continuous.comp continuous_fst)))
  · exact continuous_finsetProd _ fun i _ ↦
      ((continuous_apply i).comp continuous_snd).pow (s.1 i)

/-- Partial derivative evaluation `(F, z) ↦ aeval z (pderiv k (F.component j).1)` is jointly
continuous. -/
theorem continuous_pderiv_homogTuple {N h : ℕ} {d : Fin h → ℕ} (j : Fin h) (k : Fin (N + 1)) :
    Continuous (fun p : HomogTupleSpace N d × (Fin (N + 1) → ℂ) ↦
      MvPolynomial.aeval p.2 (MvPolynomial.pderiv k (p.1.component j).1)) := by
  have heq : (fun p : HomogTupleSpace N d × (Fin (N + 1) → ℂ) ↦
      MvPolynomial.aeval p.2 (MvPolynomial.pderiv k (p.1.component j).1)) =
      fun p ↦ ∑ s : HomogMonomialIndex N (d j),
        homogTupleSpaceHomeomorphCoeff N d p.1 j s *
          (s.1 k : ℂ) * ∏ i : Fin (N + 1), p.2 i ^ ((s.1 - Finsupp.single k 1 :
            Fin (N + 1) →₀ ℕ) i) := by
    ext ⟨F, z⟩
    have hrec := (homogSubmoduleEquivCoeff N (d j)).symm_apply_apply (F.component j)
    have hval := congrArg (fun q ↦ MvPolynomial.aeval z (MvPolynomial.pderiv k q.1)) hrec
    rw [← hval, homogSubmoduleEquivCoeff_symm_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [homogSubmoduleEquivCoeff_apply, ← homogTupleSpaceHomeomorphCoeff_apply,
      MvPolynomial.pderiv_monomial, MvPolynomial.aeval_monomial, Algebra.algebraMap_self,
      RingHom.id_apply, Finsupp.prod_fintype _ _ (by simp)]
  rw [heq]
  refine continuous_finsetSum _ fun s _ ↦ Continuous.mul (Continuous.mul ?_ continuous_const) ?_
  · exact ((continuous_apply s).comp ((continuous_apply j).comp
      ((homogTupleSpaceHomeomorphCoeff N d).continuous.comp continuous_fst)))
  · exact continuous_finsetProd _ fun i _ ↦
      ((continuous_apply i).comp continuous_snd).pow ((s.1 - Finsupp.single k 1 :
        Fin (N + 1) →₀ ℕ) i)

/-- The homogeneous Jacobian `(F, z) ↦ homogTupleJacobian F z` is jointly continuous. -/
theorem continuous_homogTupleJacobian {N h : ℕ} {d : Fin h → ℕ} :
    Continuous (fun p : HomogTupleSpace N d × (Fin (N + 1) → ℂ) ↦
      homogTupleJacobian p.1 p.2) :=
  continuous_matrix fun j k ↦ continuous_pderiv_homogTuple j k

/-- Matrix rank `< h` for an `h × (N + 1)` matrix is equivalent to vanishing of all `h × h`
minors. -/
theorem rank_lt_iff_forall_det_eq_zero {h N : ℕ} (M : Matrix (Fin h) (Fin (N + 1)) ℂ) :
    M.rank < h ↔
      ∀ σ : Fin h → Fin (N + 1), Function.Injective σ →
        (Matrix.of fun r c : Fin h ↦ M c (σ r)).det = 0 := by
  constructor
  · intro hlt σ _
    by_contra hdet
    have hge : h ≤ M.rank := by
      let B : Matrix (Fin h) (Fin h) ℂ := Matrix.of fun r c : Fin h ↦ M c (σ r)
      have hB : B.rank = h := by
        simpa using Matrix.rank_of_det_ne_zero (A := B) hdet
      have hsub : Bᵀ = M.submatrix id σ := by
        ext c r; rfl
      have hle : Bᵀ.rank ≤ M.rank := hsub ▸ Matrix.rank_submatrix_le M id σ
      rw [Matrix.rank_transpose, hB] at hle
      exact hle
    omega
  · intro hzero
    have hle : M.rank ≤ h := by simpa using M.rank_le_height
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    obtain ⟨σ, hσ, hdet⟩ := exists_injective_submatrix_det_ne_zero M heq
    exact hdet (hzero σ hσ)

/-- The singular incidence set `{(F, p) | isSingularAt F p}` is closed in
`HomogTupleSpace N d × (ℙ^N_ℂ)^{an}`. -/
theorem isClosed_singularIncidence {N h : ℕ} {d : Fin h → ℕ} :
    IsClosed { p : HomogTupleSpace N d × (projectiveSpace ℂ N).Analytification ℂ |
      isSingularAt p.1 p.2 } := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨F₀, p₀⟩ hnot
  obtain ⟨i, w₀, rfl⟩ := Set.mem_iUnion.mp (by
    rw [iUnion_range_projectiveSpaceChartEmbedding ℂ N]; exact Set.mem_univ p₀)
  let chart : (Fin N → ℂ) → (projectiveSpace ℂ N).Analytification ℂ :=
    projectiveSpaceChartEmbedding ℂ N i
  have hopenChart : IsOpenEmbedding chart := isOpenEmbedding_projectiveSpaceChartEmbedding ℂ N i
  let lift (w : Fin N → ℂ) : Fin (N + 1) → ℂ := Fin.insertNth (α := fun _ ↦ ℂ) i 1 w
  have hcontLift : Continuous lift := by
    rw [continuous_pi_iff]
    intro r
    refine Fin.succAboveCases i ?_ (fun k ↦ ?_) r
    · simp [lift, continuous_const]
    · simp [lift, continuous_apply]
  let liftPair : HomogTupleSpace N d × (Fin N → ℂ) →
      HomogTupleSpace N d × (Fin (N + 1) → ℂ) :=
    fun q ↦ (q.1, lift q.2)
  have hcontLiftPair : Continuous liftPair :=
    continuous_fst.prodMk (hcontLift.comp continuous_snd)
  let S_vec : Set (HomogTupleSpace N d × (Fin (N + 1) → ℂ)) :=
    (⋂ j : Fin h,
      { p : HomogTupleSpace N d × (Fin (N + 1) → ℂ) |
        MvPolynomial.aeval p.2 (p.1.component j).1 = 0 }) ∩
    (⋂ (σ : Fin h → Fin (N + 1)) (_ : Function.Injective σ),
      { p : HomogTupleSpace N d × (Fin (N + 1) → ℂ) |
        (Matrix.of fun r c : Fin h ↦ homogTupleJacobian p.1 p.2 c (σ r)).det = 0 })
  have hclosedVec : IsClosed S_vec := by
    have hcontMat (σ : Fin h → Fin (N + 1)) :
        Continuous (fun p : HomogTupleSpace N d × (Fin (N + 1) → ℂ) ↦
          Matrix.of fun r c : Fin h ↦ homogTupleJacobian p.1 p.2 c (σ r)) :=
      continuous_matrix fun r c ↦ continuous_pderiv_homogTuple c (σ r)
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun j ↦ isClosed_eq (continuous_eval_homogTuple j) continuous_const
    · exact isClosed_iInter fun σ ↦ isClosed_iInter fun _ ↦
        isClosed_eq (Continuous.matrix_det (hcontMat σ)) continuous_const
  let S_chart : Set (HomogTupleSpace N d × (Fin N → ℂ)) := liftPair ⁻¹' S_vec
  have hclosedChart : IsClosed S_chart := hclosedVec.preimage hcontLiftPair
  have hprodOpen : IsOpenEmbedding
      (Prod.map (id : HomogTupleSpace N d → HomogTupleSpace N d) chart) :=
    IsOpenEmbedding.id.prodMap hopenChart
  refine ⟨Prod.map id chart '' S_chartᶜ, ?_, hprodOpen.isOpenMap _ hclosedChart.isOpen_compl, ?_⟩
  · rintro _ ⟨⟨F, w⟩, hmem, rfl⟩ hsing
    apply hmem
    have hsing' := (isSingularAt_projPointOfVec_iff F (insertNth_one_ne_zero i w)).mp
      (by simpa [chart] using hsing)
    refine ⟨Set.mem_iInter.mpr hsing'.1, Set.mem_iInter.mpr fun σ ↦ Set.mem_iInter.mpr fun hσ ↦ ?_⟩
    exact (rank_lt_iff_forall_det_eq_zero _).mp hsing'.2 σ hσ
  · refine ⟨⟨F₀, w₀⟩, fun hmem ↦ hnot ?_, rfl⟩
    have h1 : ∀ j : Fin h, MvPolynomial.aeval (lift w₀) (F₀.component j).1 = 0 :=
      Set.mem_iInter.mp hmem.1
    have h2 : ∀ σ : Fin h → Fin (N + 1), Function.Injective σ →
        (Matrix.of fun r c : Fin h ↦ homogTupleJacobian F₀ (lift w₀) c (σ r)).det = 0 :=
      fun σ hσ ↦ Set.mem_iInter.mp (Set.mem_iInter.mp hmem.2 σ) hσ
    have hsing' : isSingularAt F₀ (projPointOfVec (lift w₀) (insertNth_one_ne_zero i w₀)) :=
      (isSingularAt_projPointOfVec_iff F₀ _).mpr
        ⟨h1, (rank_lt_iff_forall_det_eq_zero _).mpr h2⟩
    simpa [lift, chart] using hsing'

/-- For `h ≤ N` and positive multidegree `d`, the smooth complete intersection locus is open in
`HomogTupleSpace N d`. -/
theorem isOpen_smoothCompleteIntersectionLocus {N h : ℕ} {d : Fin h → ℕ}
    (hN : h ≤ N) (hd : ∀ j, 1 ≤ d j) :
    IsOpen (smoothCompleteIntersectionLocus N d) := by
  have heq : (smoothCompleteIntersectionLocus N d)ᶜ =
      Prod.fst '' { p : HomogTupleSpace N d × (projectiveSpace ℂ N).Analytification ℂ |
        isSingularAt p.1 p.2 } := by
    ext F
    simp only [Set.mem_compl_iff,
      mem_smoothCompleteIntersectionLocus_iff_not_exists_isSingularAt hN hd, not_not,
      Set.mem_image, Set.mem_ofPred_eq, Prod.exists, exists_and_right, exists_eq_right]
  rw [← isClosed_compl_iff, heq]
  exact (isClosedMap_fst_of_compactSpace (X := HomogTupleSpace N d)
    (Y := (projectiveSpace ℂ N).Analytification ℂ)) _ isClosed_singularIncidence

end MainJacobianCriterion

end AlgebraicGeometry

end
