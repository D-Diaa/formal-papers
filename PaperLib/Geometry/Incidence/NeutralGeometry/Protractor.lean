module

public import PaperLib.Geometry.Incidence.NeutralGeometry.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Congruence

/-!
# Protractor Geometries, Side-Angle-Side Congruence, and Neutral Geometries

This module develops Birkhoff–Millman–Parker protractor geometries, the Side-Angle-Side (SAS)
congruence postulate, and neutral (absolute) geometries on top of
`PaperLib.Geometry.Incidence.NeutralGeometry.Basic`, proves invariance of protractor structure
under agreement of metric betweenness together with bijective pullback transfer of protractor, SAS,
and neutral geometries, and constructs Euclidean plane models and separating counterexamples.

## Main declarations

- `BirkhoffGeometry.HasProtractorRayLaws`, `BirkhoffGeometry.HasProtractorAdditionLaws`,
  `BirkhoffGeometry.IsProtractorGeometry`: Birkhoff–Millman–Parker protractor ray construction and
  uniqueness laws, interior and linear-pair angle addition laws, and protractor geometries.
- `BirkhoffGeometry.SatisfiesSAS`, `BirkhoffGeometry.IsNeutralGeometry`: the Side-Angle-Side
  congruence postulate and neutral (absolute) geometries.
- `BirkhoffGeometry.IsProtractorGeometry.of_metricBetween_iff`, `BirkhoffGeometry.comapAngle`,
  `BirkhoffGeometry.isProtractorGeometry_comapLines`, `BirkhoffGeometry.satisfiesSAS_comap`,
  `BirkhoffGeometry.isNeutralGeometry_comapLines`: invariance of protractor structure under
  agreement of metric betweenness and bijective pullback transfer of protractor, SAS, and neutral
  geometries.
- `BirkhoffGeometry.euclideanPlaneAngle`, `BirkhoffGeometry.isProtractorGeometry_euclideanPlane`,
  `BirkhoffGeometry.satisfiesSAS_euclideanPlane`,
  `BirkhoffGeometry.isNeutralGeometry_euclideanPlane`,
  `BirkhoffGeometry.isProtractorGeometry_verticalScaleEuclideanDist`,
  `BirkhoffGeometry.not_satisfiesSAS_verticalScaleEuclideanDist`: Euclidean neutral geometry model
  and anisotropic vertical-scaling counterexample separating protractor geometry from SAS.
-/

@[expose] public section

namespace BirkhoffGeometry

section ProtractorNeutralAxioms

variable {P : Type*}

/-- Birkhoff's protractor ray axioms for an angle-measure function $\mathrm{ang}(b, a, c)$ at
vertex $a$: symmetry in the two side points, invariance along open rays from $a$, values in
$(0, \pi)$ on non-collinear triples, and existence and uniqueness of a ray of prescribed measure
$r \in (0, \pi)$ in either half-plane of $\overleftrightarrow{ab}$. -/
def HasProtractorRayLaws (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) : Prop :=
  (∀ a b c : P, ang b a c = ang c a b) ∧
    (∀ a b b' c c' : P, a ≠ b → a ≠ c →
      b' ∈ metricRay L d a b \ {a} → c' ∈ metricRay L d a c \ {a} →
        ang b a c = ang b' a c') ∧
    (∀ a b c : P, ¬ AreCollinear L a b c → ang b a c ∈ Set.Ioo 0 Real.pi) ∧
    ∀ a b : P, a ≠ b → ∀ h h' : Set P, IsHalfPlanePairFor L d (lineThrough L a b) h h' →
      (∀ r ∈ Set.Ioo 0 Real.pi, ∃ c ∈ h, ang b a c = r) ∧
        ∀ c₁ ∈ h, ∀ c₂ ∈ h, ang b a c₁ = ang b a c₂ →
          metricRay L d a c₁ = metricRay L d a c₂

lemma hasProtractorRayLaws_def (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) :
    HasProtractorRayLaws L d ang =
      ((∀ a b c : P, ang b a c = ang c a b) ∧
        (∀ a b b' c c' : P, a ≠ b → a ≠ c →
          b' ∈ metricRay L d a b \ {a} → c' ∈ metricRay L d a c \ {a} →
            ang b a c = ang b' a c') ∧
        (∀ a b c : P, ¬ AreCollinear L a b c → ang b a c ∈ Set.Ioo 0 Real.pi) ∧
        ∀ a b : P, a ≠ b → ∀ h h' : Set P, IsHalfPlanePairFor L d (lineThrough L a b) h h' →
          (∀ r ∈ Set.Ioo 0 Real.pi, ∃ c ∈ h, ang b a c = r) ∧
            ∀ c₁ ∈ h, ∀ c₂ ∈ h, ang b a c₁ = ang b a c₂ →
              metricRay L d a c₁ = metricRay L d a c₂) := rfl

/-- Characterization of `BirkhoffGeometry.HasProtractorRayLaws`. -/
@[grind =] lemma hasProtractorRayLaws_iff {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} :
    HasProtractorRayLaws L d ang ↔
      (∀ a b c : P, ang b a c = ang c a b) ∧
        (∀ a b b' c c' : P, a ≠ b → a ≠ c →
          b' ∈ metricRay L d a b \ {a} → c' ∈ metricRay L d a c \ {a} →
            ang b a c = ang b' a c') ∧
        (∀ a b c : P, ¬ AreCollinear L a b c → ang b a c ∈ Set.Ioo 0 Real.pi) ∧
        ∀ a b : P, a ≠ b → ∀ h h' : Set P, IsHalfPlanePairFor L d (lineThrough L a b) h h' →
          (∀ r ∈ Set.Ioo 0 Real.pi, ∃ c ∈ h, ang b a c = r) ∧
            ∀ c₁ ∈ h, ∀ c₂ ∈ h, ang b a c₁ = ang b a c₂ →
              metricRay L d a c₁ = metricRay L d a c₂ := Iff.rfl

/-- Birkhoff's protractor addition axioms for $\mathrm{ang}(b, a, c)$: interior angle addition on
`BirkhoffGeometry.angleInterior` and supplementary linear pairs adding to $\pi$. -/
def HasProtractorAdditionLaws (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) : Prop :=
  (∀ a b c p : P, ¬ AreCollinear L a b c → p ∈ angleInterior L d a b c →
    ang b a p + ang p a c = ang b a c) ∧
    ∀ a b c p : P, MetricBetween L d b a c → p ∉ lineThrough L b c →
      ang b a p + ang p a c = Real.pi

lemma hasProtractorAdditionLaws_def (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) :
    HasProtractorAdditionLaws L d ang =
      ((∀ a b c p : P, ¬ AreCollinear L a b c → p ∈ angleInterior L d a b c →
        ang b a p + ang p a c = ang b a c) ∧
        ∀ a b c p : P, MetricBetween L d b a c → p ∉ lineThrough L b c →
          ang b a p + ang p a c = Real.pi) := rfl

/-- Characterization of `BirkhoffGeometry.HasProtractorAdditionLaws`. -/
@[grind =] lemma hasProtractorAdditionLaws_iff {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} :
    HasProtractorAdditionLaws L d ang ↔
      (∀ a b c p : P, ¬ AreCollinear L a b c → p ∈ angleInterior L d a b c →
        ang b a p + ang p a c = ang b a c) ∧
        ∀ a b c p : P, MetricBetween L d b a c → p ∉ lineThrough L b c →
          ang b a p + ang p a c = Real.pi := Iff.rfl

/-- A triple $(L, d, \mathrm{ang})$ is a *protractor geometry* if $(L, d)$ is a Pasch geometry and
$\mathrm{ang}$ satisfies the protractor ray and angle-addition postulates. -/
def IsProtractorGeometry (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) : Prop :=
  IsPaschGeometry L d ∧ HasProtractorRayLaws L d ang ∧ HasProtractorAdditionLaws L d ang

lemma isProtractorGeometry_def (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) :
    IsProtractorGeometry L d ang =
      (IsPaschGeometry L d ∧ HasProtractorRayLaws L d ang ∧ HasProtractorAdditionLaws L d ang) :=
  rfl

/-- Characterization of `BirkhoffGeometry.IsProtractorGeometry`. -/
@[grind =] lemma isProtractorGeometry_iff {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} :
    IsProtractorGeometry L d ang ↔
      IsPaschGeometry L d ∧ HasProtractorRayLaws L d ang ∧ HasProtractorAdditionLaws L d ang :=
  Iff.rfl

/-- A protractor geometry has an underlying Pasch geometry. -/
lemma IsProtractorGeometry.isPaschGeometry {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} (hG : IsProtractorGeometry L d ang) : IsPaschGeometry L d := hG.1

/-- A triple $(L, d, \mathrm{ang})$ satisfies the *Side-Angle-Side* (SAS) congruence postulate if
for any two non-collinear triangles $\triangle abc$ and $\triangle a'b'c'$ with
$d(a, b) = d(a', b')$, $\mathrm{ang}(b, a, c) = \mathrm{ang}(b', a', c')$, and
$d(a, c) = d(a', c')$, the remaining side and base angles agree. -/
def SatisfiesSAS (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) : Prop :=
  ∀ a b c a' b' c' : P, ¬ AreCollinear L a b c → ¬ AreCollinear L a' b' c' →
    d a b = d a' b' → ang b a c = ang b' a' c' → d a c = d a' c' →
      d b c = d b' c' ∧ ang a b c = ang a' b' c' ∧ ang a c b = ang a' c' b'

lemma satisfiesSAS_def (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) :
    SatisfiesSAS L d ang =
      (∀ a b c a' b' c' : P, ¬ AreCollinear L a b c → ¬ AreCollinear L a' b' c' →
        d a b = d a' b' → ang b a c = ang b' a' c' → d a c = d a' c' →
          d b c = d b' c' ∧ ang a b c = ang a' b' c' ∧ ang a c b = ang a' c' b') := rfl

/-- Characterization of `BirkhoffGeometry.SatisfiesSAS`. -/
@[grind =] lemma satisfiesSAS_iff {L : Set (Set P)} {d : P → P → ℝ} {ang : P → P → P → ℝ} :
    SatisfiesSAS L d ang ↔
      ∀ a b c a' b' c' : P, ¬ AreCollinear L a b c → ¬ AreCollinear L a' b' c' →
        d a b = d a' b' → ang b a c = ang b' a' c' → d a c = d a' c' →
          d b c = d b' c' ∧ ang a b c = ang a' b' c' ∧ ang a c b = ang a' c' b' := Iff.rfl

/-- A triple $(L, d, \mathrm{ang})$ is a *neutral geometry* (absolute geometry) if it is a
protractor geometry satisfying the Side-Angle-Side congruence postulate. -/
def IsNeutralGeometry (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) : Prop :=
  IsProtractorGeometry L d ang ∧ SatisfiesSAS L d ang

lemma isNeutralGeometry_def (L : Set (Set P)) (d : P → P → ℝ) (ang : P → P → P → ℝ) :
    IsNeutralGeometry L d ang = (IsProtractorGeometry L d ang ∧ SatisfiesSAS L d ang) := rfl

/-- Characterization of `BirkhoffGeometry.IsNeutralGeometry`. -/
@[grind =] lemma isNeutralGeometry_iff {L : Set (Set P)} {d : P → P → ℝ}
    {ang : P → P → P → ℝ} :
    IsNeutralGeometry L d ang ↔ IsProtractorGeometry L d ang ∧ SatisfiesSAS L d ang := Iff.rfl

/-- Two metric geometries on the same line family $L$ with identical
`BirkhoffGeometry.MetricBetween` relations share the exact same Pasch and protractor structures for
any angle function $\mathrm{ang}$. -/
theorem IsProtractorGeometry.of_metricBetween_iff {L : Set (Set P)} {d₁ d₂ : P → P → ℝ}
    {ang : P → P → P → ℝ} (hG : IsProtractorGeometry L d₁ ang) (hM₂ : IsMetricGeometry L d₂)
    (hbtw : ∀ a b c : P, MetricBetween L d₁ a b c ↔ MetricBetween L d₂ a b c) :
    IsProtractorGeometry L d₂ ang := by
  have hseg : metricSegment L d₁ = metricSegment L d₂ := by
    ext a b p; simp only [mem_metricSegment_iff, hbtw]
  have hconv : IsMetricConvex L d₁ = IsMetricConvex L d₂ := by
    ext s; simp only [isMetricConvex_iff, hseg]
  have hray : metricRay L d₁ = metricRay L d₂ := by
    ext a b p; simp only [mem_metricRay_iff, hbtw]
  have hhp : IsHalfPlanePairFor L d₁ = IsHalfPlanePairFor L d₂ := by
    ext l h₁ h₂; simp only [isHalfPlanePairFor_iff, hconv, hseg]
  have hss : SameSide L d₁ = SameSide L d₂ := by ext l p q; simp only [sameSide_iff, hseg]
  have hint : angleInterior L d₁ = angleInterior L d₂ := by
    ext a b c p; simp only [mem_angleInterior_iff, hss]
  refine ⟨⟨hM₂, fun l hl ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨h₁, h₂, hh⟩ := hG.isPaschGeometry.satisfiesPlaneSeparation l hl
    exact ⟨h₁, h₂, hhp ▸ hh⟩
  · rcases hG.2.1 with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, hray ▸ h2, h3, hhp ▸ hray ▸ h4⟩
  · rcases hG.2.2 with ⟨h5, h6⟩
    exact ⟨hint ▸ h5, fun a b c p hb hp ↦ h6 a b c p ((hbtw b a c).mpr hb) hp⟩

end ProtractorNeutralAxioms

section AnglePullback

variable {P₁ P₂ : Type*}

/-- Pullback of an angle-measure function $\mathrm{ang}_2 : P_2 \to P_2 \to P_2 \to \mathbb{R}$
along an equivalence $e : P_1 \simeq P_2$. -/
def comapAngle (e : P₁ ≃ P₂) (ang₂ : P₂ → P₂ → P₂ → ℝ) (b a c : P₁) : ℝ :=
  ang₂ (e b) (e a) (e c)

lemma comapAngle_def (e : P₁ ≃ P₂) (ang₂ : P₂ → P₂ → P₂ → ℝ) :
    comapAngle e ang₂ = fun b a c ↦ ang₂ (e b) (e a) (e c) := rfl

@[simp, grind =] lemma comapAngle_apply (e : P₁ ≃ P₂) (ang₂ : P₂ → P₂ → P₂ → ℝ) (b a c : P₁) :
    comapAngle e ang₂ b a c = ang₂ (e b) (e a) (e c) := rfl

@[simp] lemma comapAngle_symm (e : P₁ ≃ P₂) (ang₂ : P₂ → P₂ → P₂ → ℝ) :
    comapAngle e.symm (comapAngle e ang₂) = ang₂ := by ext; simp

/-- Pullback of a geometry satisfying the protractor ray laws along a bijection preserves those
laws. -/
lemma HasProtractorRayLaws.comap (e : P₁ ≃ P₂) {L₂ : Set (Set P₂)} {d₂ : P₂ → P₂ → ℝ}
    {ang₂ : P₂ → P₂ → P₂ → ℝ} (hR : HasProtractorRayLaws L₂ d₂ ang₂) :
    HasProtractorRayLaws (comapLines e L₂) (comapDist e d₂) (comapAngle e ang₂) := by
  rcases hR with ⟨h1, h2, h3, h4⟩
  refine ⟨fun a b c ↦ h1 (e a) (e b) (e c), fun a b b' c c' hab hac hb' hc' ↦ ?_,
    fun a b c hnc ↦ h3 (e a) (e b) (e c) fun h ↦ hnc (areCollinear_comapLines.mpr h),
    fun a b hab h h' hh ↦ ?_⟩
  · rw [metricRay_comap] at hb' hc'
    exact h2 (e a) (e b) (e b') (e c) (e c') (e.injective.ne hab) (e.injective.ne hac)
      ⟨hb'.1, fun heq ↦ hb'.2 (e.injective (Set.mem_singleton_iff.mp heq))⟩
      ⟨hc'.1, fun heq ↦ hc'.2 (e.injective (Set.mem_singleton_iff.mp heq))⟩
  · have hh' := (isHalfPlanePairFor_comap e L₂ d₂ (lineThrough (comapLines e L₂) a b) h h').mp hh
    have hlt : e.symm ⁻¹' lineThrough (comapLines e L₂) a b = lineThrough L₂ (e a) (e b) := by
      rw [lineThrough_comapLines]; ext y; simp
    rw [hlt] at hh'
    obtain ⟨hex, huniq⟩ := h4 (e a) (e b) (e.injective.ne hab) _ _ hh'
    refine ⟨fun r hr ↦ ?_, fun c₁ hc₁ c₂ hc₂ hang ↦ ?_⟩
    · obtain ⟨y, hy, hyr⟩ := hex r hr; exact ⟨e.symm y, hy, by simpa using hyr⟩
    · rw [metricRay_comap, metricRay_comap,
        huniq (e c₁) (by simpa using hc₁) (e c₂) (by simpa using hc₂) hang]

/-- Pullback of a geometry satisfying the protractor addition laws along a bijection preserves
those laws. -/
lemma HasProtractorAdditionLaws.comap (e : P₁ ≃ P₂) {L₂ : Set (Set P₂)} {d₂ : P₂ → P₂ → ℝ}
    {ang₂ : P₂ → P₂ → P₂ → ℝ} (hA : HasProtractorAdditionLaws L₂ d₂ ang₂) :
    HasProtractorAdditionLaws (comapLines e L₂) (comapDist e d₂) (comapAngle e ang₂) := by
  rcases hA with ⟨h5, h6⟩; refine ⟨fun a b c p hnc hp ↦ ?_, fun a b c p hb hp ↦ ?_⟩
  · rw [angleInterior_comap] at hp
    exact h5 (e a) (e b) (e c) (e p) (fun h ↦ hnc (areCollinear_comapLines.mpr h)) hp
  · rw [lineThrough_comapLines] at hp
    exact h6 (e a) (e b) (e c) (e p) ((metricBetween_comap e L₂ d₂ b a c).mp hb) hp

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.IsProtractorGeometry`. -/
theorem isProtractorGeometry_comapLines (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ)
    (ang₂ : P₂ → P₂ → P₂ → ℝ) :
    IsProtractorGeometry (comapLines e L₂) (comapDist e d₂) (comapAngle e ang₂) ↔
      IsProtractorGeometry L₂ d₂ ang₂ :=
  ⟨fun ⟨hP, hR, hA⟩ ↦ ⟨(isPaschGeometry_comapLines e L₂ d₂).mp hP,
    comapLines_symm e L₂ ▸ comapDist_symm e d₂ ▸ comapAngle_symm e ang₂ ▸ hR.comap e.symm,
    comapLines_symm e L₂ ▸ comapDist_symm e d₂ ▸ comapAngle_symm e ang₂ ▸ hA.comap e.symm⟩,
   fun ⟨hP, hR, hA⟩ ↦ ⟨(isPaschGeometry_comapLines e L₂ d₂).mpr hP, hR.comap e, hA.comap e⟩⟩

/-- Pullback of a geometry satisfying Side-Angle-Side congruence along a bijection satisfies SAS. -/
lemma SatisfiesSAS.comap (e : P₁ ≃ P₂) {L₂ : Set (Set P₂)} {d₂ : P₂ → P₂ → ℝ}
    {ang₂ : P₂ → P₂ → P₂ → ℝ} (hS : SatisfiesSAS L₂ d₂ ang₂) :
    SatisfiesSAS (comapLines e L₂) (comapDist e d₂) (comapAngle e ang₂) :=
  fun a b c a' b' c' hnc hnc' hdab hang hdac ↦
    hS (e a) (e b) (e c) (e a') (e b') (e c')
      (fun h ↦ hnc (areCollinear_comapLines.mpr h))
      (fun h ↦ hnc' (areCollinear_comapLines.mpr h)) hdab hang hdac

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.SatisfiesSAS`. -/
theorem satisfiesSAS_comap (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ)
    (ang₂ : P₂ → P₂ → P₂ → ℝ) :
    SatisfiesSAS (comapLines e L₂) (comapDist e d₂) (comapAngle e ang₂) ↔
      SatisfiesSAS L₂ d₂ ang₂ :=
  ⟨fun h ↦ comapLines_symm e L₂ ▸ comapDist_symm e d₂ ▸ comapAngle_symm e ang₂ ▸ h.comap e.symm,
   fun h ↦ h.comap e⟩

/-- Pullback along a bijection preserves and reflects `BirkhoffGeometry.IsNeutralGeometry`. -/
theorem isNeutralGeometry_comapLines (e : P₁ ≃ P₂) (L₂ : Set (Set P₂)) (d₂ : P₂ → P₂ → ℝ)
    (ang₂ : P₂ → P₂ → P₂ → ℝ) :
    IsNeutralGeometry (comapLines e L₂) (comapDist e d₂) (comapAngle e ang₂) ↔
      IsNeutralGeometry L₂ d₂ ang₂ := by
  simp only [isNeutralGeometry_iff, isProtractorGeometry_comapLines, satisfiesSAS_comap]

end AnglePullback

section EuclideanModels

/-- Unoriented Euclidean angle $\angle bac \in [0, \pi]$ at vertex $a$ in
$\mathbb{R} \times \mathbb{R}$, inherited from `EuclideanGeometry.angle` on
`WithLp` ($L^2$ norm on $\mathbb{R} \times \mathbb{R}$). -/
noncomputable def euclideanPlaneAngle (b a c : ℝ × ℝ) : ℝ :=
  EuclideanGeometry.angle (WithLp.toLp 2 b) (WithLp.toLp 2 a) (WithLp.toLp 2 c)

lemma euclideanPlaneAngle_def :
    euclideanPlaneAngle = fun b a c : ℝ × ℝ ↦
      EuclideanGeometry.angle (WithLp.toLp 2 b) (WithLp.toLp 2 a) (WithLp.toLp 2 c) := rfl

@[simp, grind =] lemma euclideanPlaneAngle_apply (b a c : ℝ × ℝ) :
    euclideanPlaneAngle b a c =
      EuclideanGeometry.angle (WithLp.toLp 2 b) (WithLp.toLp 2 a) (WithLp.toLp 2 c) := rfl

/-- The $L^2$ metric distance on `WithLp 2 (ℝ × ℝ)` agrees with
`BirkhoffGeometry.euclideanPlaneDist`. -/
lemma dist_toLp_eq_euclideanPlaneDist (p q : ℝ × ℝ) :
    dist (WithLp.toLp 2 p) (WithLp.toLp 2 q) = euclideanPlaneDist p q := by
  rw [WithLp.prod_dist_eq_of_L2, euclideanPlaneDist_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.dist_eq, sq_abs]

/-- Cosine formula for `BirkhoffGeometry.euclideanPlaneAngle` in terms of dot product and
`BirkhoffGeometry.euclideanPlaneDist`. -/
lemma cos_euclideanPlaneAngle (b a c : ℝ × ℝ) :
    Real.cos (euclideanPlaneAngle b a c) =
      ((b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)) /
        (euclideanPlaneDist a b * euclideanPlaneDist a c) := by
  rw [euclideanPlaneAngle_apply, EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
  have hd (p : ℝ × ℝ) : ‖WithLp.toLp 2 p -ᵥ WithLp.toLp 2 a‖ = euclideanPlaneDist a p := by
    rw [← dist_eq_norm_vsub, dist_comm, dist_toLp_eq_euclideanPlaneDist]
  rw [hd b, hd c]; congr 1
  simp only [vsub_eq_sub, WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
    RCLike.inner_apply, conj_trivial, mul_comm]

/-- Sine formula for `BirkhoffGeometry.euclideanPlaneAngle` in terms of
`BirkhoffGeometry.planeCross` and `BirkhoffGeometry.euclideanPlaneDist`. -/
lemma sin_euclideanPlaneAngle_eq_abs_planeCross {a b c : ℝ × ℝ} (hab : a ≠ b) (hac : a ≠ c) :
    Real.sin (euclideanPlaneAngle b a c) =
      |planeCross a b c| / (euclideanPlaneDist a b * euclideanPlaneDist a c) := by
  have hdab := isDistanceFunction_euclideanPlaneDist.pos_of_ne hab
  have hdac := isDistanceFunction_euclideanPlaneDist.pos_of_ne hac
  have hsin_nn : 0 ≤ Real.sin (euclideanPlaneAngle b a c) := by
    rw [euclideanPlaneAngle_apply]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (EuclideanGeometry.angle_nonneg _ _ _)
      (EuclideanGeometry.angle_le_pi _ _ _)
  rw [← sq_eq_sq₀ hsin_nn (by positivity), Real.sin_sq, cos_euclideanPlaneAngle, div_pow, div_pow,
    sq_abs]
  have hne : (euclideanPlaneDist a b * euclideanPlaneDist a c) ^ 2 ≠ 0 := by positivity
  rw [one_sub_div hne, div_left_inj₀ hne, mul_pow, sq_euclideanPlaneDist a b,
    sq_euclideanPlaneDist a c, planeCross_apply]; ring

private lemma exists_ang_eq_of_sign {a b : ℝ × ℝ} (hab : a ≠ b) (s : ℝ) (hs : s ^ 2 = 1)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 Real.pi) :
    ∃ c : ℝ × ℝ, 0 < s * planeCross a b c ∧ euclideanPlaneAngle b a c = r := by
  set c : ℝ × ℝ := a + Real.cos r • (b - a) + (s * Real.sin r) • (-(b.2 - a.2), b.1 - a.1)
  have hd := isDistanceFunction_euclideanPlaneDist.pos_of_ne hab
  have hdsq := (sq_euclideanPlaneDist a b).symm
  have hsin := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
  have hpc : s * planeCross a b c = Real.sin r * euclideanPlaneDist a b ^ 2 := by
    calc s * planeCross a b c
        = s ^ 2 * Real.sin r * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
          simp only [c, planeCross_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub,
            Prod.snd_add, Prod.smul_snd, Prod.snd_sub]; ring
      _ = Real.sin r * euclideanPlaneDist a b ^ 2 := by rw [hs, one_mul, hdsq]
  refine ⟨c, by rw [hpc]; positivity, ?_⟩
  have hdc : euclideanPlaneDist a c = euclideanPlaneDist a b := by
    apply (sq_eq_sq₀ (isDistanceFunction_euclideanPlaneDist.nonneg a c) hd.le).mp
    rw [sq_euclideanPlaneDist a c]
    calc (c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2
        = (Real.cos r ^ 2 + s ^ 2 * Real.sin r ^ 2) * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
          simp only [c, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub,
            Prod.snd_add, Prod.smul_snd, Prod.snd_sub]; ring
      _ = euclideanPlaneDist a b ^ 2 := by rw [hs, one_mul, Real.cos_sq_add_sin_sq, one_mul, hdsq]
  have hcos : Real.cos (euclideanPlaneAngle b a c) = Real.cos r := by
    rw [cos_euclideanPlaneAngle, hdc]
    have hnum : (b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2) =
        Real.cos r * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
      simp only [c, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub,
        Prod.snd_add, Prod.smul_snd, Prod.snd_sub]; ring
    rw [hnum, hdsq]; have hdne := hd.ne'; field_simp
  exact Real.injOn_cos
    ⟨by rw [euclideanPlaneAngle_apply]; exact EuclideanGeometry.angle_nonneg _ _ _,
     by rw [euclideanPlaneAngle_apply]; exact EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨hr.1.le, hr.2.le⟩ hcos

private lemma sub_eq_cos_sin_of_sign {a b c : ℝ × ℝ} (hab : a ≠ b) (s : ℝ) (hs : s ^ 2 = 1)
    (hp : 0 < s * planeCross a b c) :
    c - a = (euclideanPlaneDist a c / euclideanPlaneDist a b *
        Real.cos (euclideanPlaneAngle b a c)) • (b - a) +
      (s * (euclideanPlaneDist a c / euclideanPlaneDist a b) *
        Real.sin (euclideanPlaneAngle b a c)) • (-(b.2 - a.2), b.1 - a.1) := by
  have hac : a ≠ c := fun h ↦ by subst h; simp [planeCross_apply] at hp
  have hdab := isDistanceFunction_euclideanPlaneDist.pos_of_ne hab
  have hdac := isDistanceFunction_euclideanPlaneDist.pos_of_ne hac
  have hsp : s * |planeCross a b c| = planeCross a b c := by
    rcases sq_eq_one_iff.mp hs with rfl | rfl
    · rw [one_mul] at hp ⊢; exact abs_of_pos hp
    · rw [abs_of_neg (by linarith)]; ring
  rw [cos_euclideanPlaneAngle, sin_euclideanPlaneAngle_eq_abs_planeCross hab hac]
  have hdab_ne := hdab.ne'; have hdac_ne := hdac.ne'
  have hc1 : euclideanPlaneDist a c / euclideanPlaneDist a b *
      (((b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)) /
        (euclideanPlaneDist a b * euclideanPlaneDist a c)) =
      ((b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)) / euclideanPlaneDist a b ^ 2 := by
    field_simp
  have hc2 : s * (euclideanPlaneDist a c / euclideanPlaneDist a b) *
      (|planeCross a b c| / (euclideanPlaneDist a b * euclideanPlaneDist a c)) =
      s * |planeCross a b c| / euclideanPlaneDist a b ^ 2 := by field_simp
  rw [hc1, hc2, hsp, sq_euclideanPlaneDist a b]
  have hden : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 ≠ 0 := by rw [← sq_euclideanPlaneDist]; positivity
  ext <;>
    [simp only [planeCross_apply, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul];
     simp only [planeCross_apply, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]] <;>
    field_simp <;> ring

private lemma metricRay_eq_of_ang_eq_of_sign {a b c₁ c₂ : ℝ × ℝ} (hab : a ≠ b) (s : ℝ)
    (hs : s ^ 2 = 1) (hc₁ : 0 < s * planeCross a b c₁) (hc₂ : 0 < s * planeCross a b c₂)
    (hang : euclideanPlaneAngle b a c₁ = euclideanPlaneAngle b a c₂) :
    metricRay euclideanPlaneLines euclideanPlaneDist a c₁ =
      metricRay euclideanPlaneLines euclideanPlaneDist a c₂ := by
  have hac₁ : a ≠ c₁ := fun h ↦ by subst h; simp [planeCross_apply] at hc₁
  have hac₂ : a ≠ c₂ := fun h ↦ by subst h; simp [planeCross_apply] at hc₂
  have hd₁ := isDistanceFunction_euclideanPlaneDist.pos_of_ne hac₁
  have hd₂ := isDistanceFunction_euclideanPlaneDist.pos_of_ne hac₂
  set k := euclideanPlaneDist a c₁ / euclideanPlaneDist a c₂
  have hk : 0 < k := div_pos hd₁ hd₂
  have hrel : c₁ - a = k • (c₂ - a) := by
    rw [sub_eq_cos_sin_of_sign hab s hs hc₁, sub_eq_cos_sin_of_sign hab s hs hc₂, hang, smul_add,
      smul_smul, smul_smul]
    have hd₂ne := hd₂.ne'
    congr 2 <;> (simp only [k]; field_simp)
  rw [metricRay_euclideanPlane_eq hac₁, metricRay_euclideanPlane_eq hac₂, hrel]
  ext p; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨t, ht, hp⟩ ↦ ⟨t * k, mul_nonneg ht hk.le, by rw [hp, smul_smul]⟩,
    fun ⟨t, ht, hp⟩ ↦ ⟨t / k, div_nonneg ht hk.le, by rw [hp, smul_smul, div_mul_cancel₀ _ hk.ne']⟩⟩

/-- Positive witness for `BirkhoffGeometry.HasProtractorRayLaws` on the Euclidean plane. -/
theorem hasProtractorRayLaws_euclideanPlane :
    HasProtractorRayLaws euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle := by
  refine ⟨fun a b c ↦ by
      simp only [euclideanPlaneAngle_apply]; exact EuclideanGeometry.angle_comm _ _ _,
    ?_, ?_, ?_⟩
  · intro a b b' c c' hab hac hb' hc'
    rw [metricRay_euclideanPlane_eq hab] at hb'; rw [metricRay_euclideanPlane_eq hac] at hc'
    rcases hb' with ⟨⟨tb, htb0, rfl⟩, hbne⟩; rcases hc' with ⟨⟨tc, htc0, rfl⟩, hcne⟩
    have htb : 0 < tb := lt_of_le_of_ne htb0 fun h0 ↦ hbne (by simp [← h0])
    have htc : 0 < tc := lt_of_le_of_ne htc0 fun h0 ↦ hcne (by simp [← h0])
    have hsmul (t : ℝ) (x : ℝ × ℝ) : t • (WithLp.toLp 2 x -ᵥ WithLp.toLp 2 a) =
        WithLp.toLp 2 (a + t • (x - a)) -ᵥ WithLp.toLp 2 a := by
      apply WithLp.ofLp_injective 2; ext <;> simp [vsub_eq_sub]
    rw [euclideanPlaneAngle_apply, euclideanPlaneAngle_apply,
      EuclideanGeometry.angle_smul_left_of_pos _ htb (hsmul tb b),
      EuclideanGeometry.angle_smul_right_of_pos _ htc (hsmul tc c)]
  · intro a b c hnc
    have hc : planeCross a b c ≠ 0 := fun h0 ↦
      hnc (planeCross_eq_zero_iff_areCollinear.mp (planeCross_apply a b c ▸ h0))
    have hab : a ≠ b := fun h ↦ by subst h; simp [planeCross_apply] at hc
    have hac : a ≠ c := fun h ↦ by subst h; simp [planeCross_apply] at hc
    have hsin : 0 < Real.sin (euclideanPlaneAngle b a c) := by
      rw [sin_euclideanPlaneAngle_eq_abs_planeCross hab hac]
      exact div_pos (abs_pos.mpr hc) (mul_pos (isDistanceFunction_euclideanPlaneDist.pos_of_ne hab)
        (isDistanceFunction_euclideanPlaneDist.pos_of_ne hac))
    have hnn : 0 ≤ euclideanPlaneAngle b a c := by
      rw [euclideanPlaneAngle_apply]; exact EuclideanGeometry.angle_nonneg _ _ _
    have hle : euclideanPlaneAngle b a c ≤ Real.pi := by
      rw [euclideanPlaneAngle_apply]; exact EuclideanGeometry.angle_le_pi _ _ _
    refine ⟨lt_of_le_of_ne hnn fun h0 ↦ ?_, lt_of_le_of_ne hle fun hpi ↦ ?_⟩
    · rw [← h0, Real.sin_zero] at hsin; exact lt_irrefl 0 hsin
    · rw [hpi, Real.sin_pi] at hsin; exact lt_irrefl 0 hsin
  · intro a b hab h h' hh
    have hmem : {p | 0 < planeCross a b p} ∈ ({h, h'} : Set (Set (ℝ × ℝ))) := by
      rw [← (isHalfPlanePairFor_lineThrough_euclideanPlane hab).pair_eq
        isMetricGeometry_euclideanPlane
        (lineThrough_mem isIncidenceGeometry_euclideanPlaneLines hab) hh]
      exact Set.mem_insert _ _
    rcases Set.mem_insert_iff.mp hmem with rfl | hmem'
    · refine ⟨fun r hr ↦ ?_, fun c₁ hc₁ c₂ hc₂ hang ↦
        metricRay_eq_of_ang_eq_of_sign hab 1 (by norm_num) (by simpa using hc₁)
          (by simpa using hc₂) hang⟩
      obtain ⟨c, hc, hr'⟩ := exists_ang_eq_of_sign hab 1 (by norm_num) hr
      exact ⟨c, by simpa using hc, hr'⟩
    · rw [Set.mem_singleton_iff] at hmem'
      have hhneg : h = {p | planeCross a b p < 0} := by
        have h0 := isHalfPlanePairFor_lineThrough_euclideanPlane hab
        ext p
        have hp1 : p ∈ h ∪ h' ↔ p ∈ {q | 0 < planeCross a b q} ∪ {q | planeCross a b q < 0} := by
          rw [hh.1, h0.1]
        rw [← hmem'] at hp1; simp only [Set.mem_union, Set.mem_ofPred_eq] at hp1
        refine ⟨fun hph ↦ (hp1.mp (Or.inl hph)).resolve_left fun hpos ↦
            Set.disjoint_left.mp hh.2.1 hph (hmem'.symm ▸ hpos), fun hneg ↦ ?_⟩
        simp only [Set.mem_ofPred_eq] at hneg
        exact (hp1.mpr (Or.inr hneg)).resolve_right fun hpos ↦
          lt_asymm hneg (by simpa [← hmem'] using hpos)
      subst hhneg
      refine ⟨fun r hr ↦ ?_, fun c₁ hc₁ c₂ hc₂ hang ↦ ?_⟩
      · obtain ⟨c, hc, hr'⟩ := exists_ang_eq_of_sign hab (-1) (by norm_num) hr
        exact ⟨c, by simp only [Set.mem_ofPred_eq]; linarith, hr'⟩
      · simp only [Set.mem_ofPred_eq] at hc₁ hc₂
        exact metricRay_eq_of_ang_eq_of_sign hab (-1) (by norm_num) (by linarith) (by linarith) hang

/-- Positive witness for `BirkhoffGeometry.HasProtractorAdditionLaws` on the Euclidean plane. -/
theorem hasProtractorAdditionLaws_euclideanPlane :
    HasProtractorAdditionLaws euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle := by
  refine ⟨fun a b c p hnc hp ↦ ?_, fun a b c p hb _ ↦ ?_⟩
  · have hc : planeCross a b c ≠ 0 := fun h0 ↦
      hnc (planeCross_eq_zero_iff_areCollinear.mp (planeCross_apply a b c ▸ h0))
    have hab := ne₁₂_of_not_areCollinear isIncidenceGeometry_euclideanPlaneLines hnc
    have hac := ne₁₃_of_not_areCollinear isIncidenceGeometry_euclideanPlaneLines hnc
    rw [mem_angleInterior_iff, sameSide_lineThrough_iff_planeCross_mul_pos hab,
      sameSide_lineThrough_iff_planeCross_mul_pos hac] at hp
    have hcb : planeCross a c b = -planeCross a b c := by simp only [planeCross_apply]; ring
    have hpc : planeCross a p c = -planeCross a c p := by simp only [planeCross_apply]; ring
    have hd_sq : 0 < planeCross a b c ^ 2 := sq_pos_of_ne_zero hc
    set r := planeCross a p c / planeCross a b c
    set s := planeCross a b p / planeCross a b c
    have hr : 0 < r := by
      have hnum : 0 < planeCross a p c * planeCross a b c := by
        rw [hcb] at hp; rw [hpc]; linarith [hp.2]
      have hdiv : r = planeCross a p c * planeCross a b c / planeCross a b c ^ 2 := by
        simp only [r]; field_simp
      rw [hdiv]; positivity
    have hs : 0 < s := by
      have hdiv : s = planeCross a b p * planeCross a b c / planeCross a b c ^ 2 := by
        simp only [s]; field_simp
      rw [hdiv]; exact div_pos hp.1 hd_sq
    have hcomb_prod : p - a = r • (b - a) + s • (c - a) := by
      ext <;>
        [simp only [r, s, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul];
         simp only [r, s, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]] <;>
        (rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hc];
         simp only [planeCross_apply]; ring)
    have hp0 : WithLp.toLp 2 p -ᵥ WithLp.toLp 2 a ≠ 0 := fun h0 ↦ by
      have hpa : p = a := sub_eq_zero.mp (by simpa [vsub_eq_sub] using congrArg WithLp.ofLp h0)
      subst hpa; simp [planeCross_apply] at hp
    have hspan : WithLp.toLp 2 p -ᵥ WithLp.toLp 2 a ∈
        Submodule.span NNReal {WithLp.toLp 2 b -ᵥ WithLp.toLp 2 a,
          WithLp.toLp 2 c -ᵥ WithLp.toLp 2 a} := by
      have hcomb_lp : WithLp.toLp 2 p -ᵥ WithLp.toLp 2 a =
          (⟨r, hr.le⟩ : NNReal) • (WithLp.toLp 2 b -ᵥ WithLp.toLp 2 a) +
            (⟨s, hs.le⟩ : NNReal) • (WithLp.toLp 2 c -ᵥ WithLp.toLp 2 a) := by
        apply WithLp.ofLp_injective 2; ext <;> simp [vsub_eq_sub, Prod.ext_iff.mp hcomb_prod]
      rw [hcomb_lp]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_of_mem (by simp)))
        (Submodule.smul_mem _ _ (Submodule.mem_span_of_mem (by simp)))
    rw [euclideanPlaneAngle_apply, euclideanPlaneAngle_apply, euclideanPlaneAngle_apply,
      EuclideanGeometry.angle, EuclideanGeometry.angle, EuclideanGeometry.angle, eq_comm]
    exact (InnerProductGeometry.angle_eq_angle_add_angle_iff hp0).mpr (Or.inr hspan)
  · rcases metricBetween_euclideanPlane_iff.mp hb with ⟨_, t, ⟨ht0, ht1⟩, ha⟩
    have hsbtw : Sbtw ℝ (WithLp.toLp 2 b) (WithLp.toLp 2 a) (WithLp.toLp 2 c) := by
      refine ⟨⟨t, ⟨ht0.le, ht1.le⟩, ?_⟩, fun heq ↦ hb.1 (congrArg WithLp.ofLp heq).symm,
        fun heq ↦ hb.2.1 (congrArg WithLp.ofLp heq)⟩
      apply WithLp.ofLp_injective 2
      ext <;> simp [AffineMap.lineMap_apply, ha, vsub_eq_sub, add_comm]
    rw [euclideanPlaneAngle_apply, euclideanPlaneAngle_apply,
      EuclideanGeometry.angle_comm (WithLp.toLp 2 b)]
    exact EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (WithLp.toLp 2 p)
      hsbtw.angle₁₂₃_eq_pi

/-- Positive witness for `BirkhoffGeometry.IsProtractorGeometry`: the Euclidean plane
$(\mathbb{R} \times \mathbb{R}, L_{\mathrm{Euc}}, d_{\mathrm{Euc}}, \angle_{\mathrm{Euc}})$ is
a protractor geometry. -/
theorem isProtractorGeometry_euclideanPlane :
    IsProtractorGeometry euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle :=
  ⟨isPaschGeometry_euclideanPlane, hasProtractorRayLaws_euclideanPlane,
    hasProtractorAdditionLaws_euclideanPlane⟩

/-- Positive witness for `BirkhoffGeometry.SatisfiesSAS`: the Euclidean plane satisfies
Side-Angle-Side triangle congruence. -/
theorem satisfiesSAS_euclideanPlane :
    SatisfiesSAS euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle := by
  intro a b c a' b' c' _ _ hdab hang hdac
  have hd₁ : dist (WithLp.toLp 2 b) (WithLp.toLp 2 a) =
      dist (WithLp.toLp 2 b') (WithLp.toLp 2 a') := by
    rw [dist_comm, dist_comm (WithLp.toLp 2 b'), dist_toLp_eq_euclideanPlaneDist,
      dist_toLp_eq_euclideanPlaneDist, hdab]
  have hd₂ : dist (WithLp.toLp 2 a) (WithLp.toLp 2 c) =
      dist (WithLp.toLp 2 a') (WithLp.toLp 2 c') := by
    rw [dist_toLp_eq_euclideanPlaneDist, dist_toLp_eq_euclideanPlaneDist, hdac]
  have hcong := EuclideanGeometry.side_angle_side hang hd₁ hd₂
  refine ⟨?_, ?_, ?_⟩
  · rw [← dist_toLp_eq_euclideanPlaneDist, ← dist_toLp_eq_euclideanPlaneDist]
    exact hcong.dist_eq 0 2
  · exact EuclideanGeometry.angle_eq_of_congruent hcong 1 0 2
  · exact EuclideanGeometry.angle_eq_of_congruent hcong 1 2 0

/-- Positive witness for `BirkhoffGeometry.IsNeutralGeometry`: the Euclidean plane is a neutral
geometry. -/
theorem isNeutralGeometry_euclideanPlane :
    IsNeutralGeometry euclideanPlaneLines euclideanPlaneDist euclideanPlaneAngle :=
  ⟨isProtractorGeometry_euclideanPlane, satisfiesSAS_euclideanPlane⟩

/-- Negative witness for `BirkhoffGeometry.HasProtractorRayLaws`: the identically zero angle
function violates positivity on non-collinear triples. -/
theorem not_hasProtractorRayLaws_zero :
    ¬ HasProtractorRayLaws euclideanPlaneLines euclideanPlaneDist (fun _ _ _ ↦ 0) := by
  intro hR
  obtain ⟨a, b, c, _, _, _, hnc⟩ := isIncidenceGeometry_euclideanPlaneLines.exists_noncollinear
  exact lt_irrefl 0 (hR.2.2.1 a b c hnc).1

/-- Negative witness for `BirkhoffGeometry.HasProtractorAdditionLaws`: the identically zero angle
function violates supplementary linear-pair addition $0 + 0 = \pi$. -/
theorem not_hasProtractorAdditionLaws_zero :
    ¬ HasProtractorAdditionLaws euclideanPlaneLines euclideanPlaneDist (fun _ _ _ ↦ 0) := by
  intro hA
  have hb : MetricBetween euclideanPlaneLines euclideanPlaneDist (-1, 0) (0, 0) (1, 0) :=
    metricBetween_euclideanPlane_iff.mpr
      ⟨by norm_num, 1 / 2, ⟨by norm_num, by norm_num⟩, by ext <;> norm_num⟩
  have hp : ((0 : ℝ), (1 : ℝ)) ∉ lineThrough euclideanPlaneLines (-1, 0) (1, 0) := by
    rw [lineThrough_euclideanPlaneLines_eq (by norm_num)]
    rintro ⟨t, ht⟩; have hy := congrArg Prod.snd ht; norm_num at hy
  have hpi := hA.2 (0, 0) (-1, 0) (1, 0) (0, 1) hb hp
  linarith [Real.pi_pos]

/-- Negative witness for `BirkhoffGeometry.IsProtractorGeometry` on the Euclidean plane. -/
theorem not_isProtractorGeometry_zero :
    ¬ IsProtractorGeometry euclideanPlaneLines euclideanPlaneDist (fun _ _ _ ↦ 0) :=
  fun hG ↦ not_hasProtractorRayLaws_zero hG.2.1

/-- Anisotropic vertical scaling $(x, y) \mapsto (x, 2y)$ on $\mathbb{R} \times \mathbb{R}$, used
to separate `BirkhoffGeometry.IsProtractorGeometry` from `BirkhoffGeometry.SatisfiesSAS`. -/
noncomputable def verticalScaleEquiv : ℝ × ℝ ≃ ℝ × ℝ where
  toFun p := (p.1, 2 * p.2)
  invFun p := (p.1, p.2 / 2)
  left_inv p := by ext <;> simp
  right_inv p := Prod.ext rfl (by ring)

lemma verticalScaleEquiv_def :
    verticalScaleEquiv =
      { toFun := fun p ↦ (p.1, 2 * p.2)
        invFun := fun p ↦ (p.1, p.2 / 2)
        left_inv := verticalScaleEquiv.left_inv
        right_inv := verticalScaleEquiv.right_inv } := rfl

@[simp, grind =] lemma verticalScaleEquiv_apply (p : ℝ × ℝ) :
    verticalScaleEquiv p = (p.1, 2 * p.2) := rfl

@[simp, grind =] lemma verticalScaleEquiv_symm_apply (p : ℝ × ℝ) :
    verticalScaleEquiv.symm p = (p.1, p.2 / 2) := rfl

private lemma comapLines_verticalScaleEquiv :
    comapLines verticalScaleEquiv euclideanPlaneLines = euclideanPlaneLines := by
  ext l; rw [mem_comapLines_iff, mem_euclideanPlaneLines_iff, mem_euclideanPlaneLines_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨p₀, v, hv, hl⟩
    have hv' : (v.1, v.2 / 2) ≠ 0 := fun h ↦ hv <| Prod.ext (by simpa using congrArg Prod.fst h)
      (by have h2 : v.2 / 2 = 0 := by simpa using congrArg Prod.snd h
          change v.2 = 0; linarith)
    refine ⟨(p₀.1, p₀.2 / 2), (v.1, v.2 / 2), hv', Set.ext fun p ↦ ?_⟩
    have hmem : (verticalScaleEquiv p ∈ verticalScaleEquiv.symm ⁻¹' l) ↔
        verticalScaleEquiv p ∈ {q : ℝ × ℝ | ∃ t : ℝ, q = p₀ + t • v} := by rw [hl]
    rw [Set.mem_preimage, Equiv.symm_apply_apply] at hmem; rw [hmem]
    simp only [Set.mem_ofPred_eq, verticalScaleEquiv_apply, Prod.ext_iff, Prod.fst_add,
      Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
    exact ⟨fun ⟨t, h1, h2⟩ ↦ ⟨t, h1, by linarith⟩, fun ⟨t, h1, h2⟩ ↦ ⟨t, h1, by linarith⟩⟩
  · rintro ⟨p₀, v, hv, rfl⟩
    have hv' : (v.1, 2 * v.2) ≠ 0 := fun h ↦ hv <| Prod.ext (by simpa using congrArg Prod.fst h)
      (by have h2 : 2 * v.2 = 0 := by simpa using congrArg Prod.snd h
          change v.2 = 0; linarith)
    refine ⟨(p₀.1, 2 * p₀.2), (v.1, 2 * v.2), hv', Set.ext fun p ↦ ?_⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, verticalScaleEquiv_symm_apply, Prod.ext_iff,
      Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
    exact ⟨fun ⟨t, h1, h2⟩ ↦ ⟨t, h1, by linarith⟩, fun ⟨t, h1, h2⟩ ↦ ⟨t, h1, by linarith⟩⟩

/-- Vertically scaled Euclidean distance $\sqrt{(x_1 - x_2)^2 + 4(y_1 - y_2)^2}$ preserves affine
metric betweenness, so it still forms a protractor geometry with the unscaled Euclidean angle
`BirkhoffGeometry.euclideanPlaneAngle`. -/
theorem isProtractorGeometry_verticalScaleEuclideanDist :
    IsProtractorGeometry euclideanPlaneLines
      (comapDist verticalScaleEquiv euclideanPlaneDist) euclideanPlaneAngle := by
  have hM : IsMetricGeometry euclideanPlaneLines
      (comapDist verticalScaleEquiv euclideanPlaneDist) := by
    rw [← comapLines_verticalScaleEquiv]
    exact (isMetricGeometry_comapLines verticalScaleEquiv
      euclideanPlaneLines euclideanPlaneDist).mpr isMetricGeometry_euclideanPlane
  refine isProtractorGeometry_euclideanPlane.of_metricBetween_iff hM fun a b c ↦ ?_
  conv_rhs => rw [← comapLines_verticalScaleEquiv]
  rw [metricBetween_comap, metricBetween_euclideanPlane_iff, metricBetween_euclideanPlane_iff]
  simp only [verticalScaleEquiv_apply, ne_eq, Prod.ext_iff, Prod.fst_add, Prod.smul_fst,
    smul_eq_mul, Prod.fst_sub, Prod.snd_add, Prod.smul_snd, Prod.snd_sub]
  exact ⟨fun ⟨hnc, t, ht, h1, h2⟩ ↦ ⟨fun ⟨hx, hy⟩ ↦ hnc ⟨hx, by linarith⟩, t, ht, h1, by linarith⟩,
    fun ⟨hnc, t, ht, h1, h2⟩ ↦ ⟨fun ⟨hx, hy⟩ ↦ hnc ⟨hx, by linarith⟩, t, ht, h1, by linarith⟩⟩

/-- Negative witness for `BirkhoffGeometry.SatisfiesSAS`: pairing the vertically scaled metric
$\sqrt{(x_1 - x_2)^2 + 4(y_1 - y_2)^2}$ with the unscaled Euclidean angle fails SAS congruence,
exhibiting a genuine protractor geometry that is not a neutral geometry. -/
theorem not_satisfiesSAS_verticalScaleEuclideanDist :
    ¬ SatisfiesSAS euclideanPlaneLines
        (comapDist verticalScaleEquiv euclideanPlaneDist) euclideanPlaneAngle := by
  intro hSAS
  have hnc₁ : ¬ AreCollinear euclideanPlaneLines (0, 0) (2, 0) (0, 1) :=
    fun hcol ↦ by have h0 := planeCross_eq_zero_iff_areCollinear.mpr hcol; norm_num at h0
  have hnc₂ : ¬ AreCollinear euclideanPlaneLines (0, 0) (0, 1) (-2, 0) :=
    fun hcol ↦ by have h0 := planeCross_eq_zero_iff_areCollinear.mpr hcol; norm_num at h0
  have hd1 : comapDist verticalScaleEquiv euclideanPlaneDist (0, 0) (2, 0) =
      comapDist verticalScaleEquiv euclideanPlaneDist (0, 0) (0, 1) := by
    simp only [comapDist_apply, verticalScaleEquiv_apply, euclideanPlaneDist_apply]; norm_num
  have hd2 : comapDist verticalScaleEquiv euclideanPlaneDist (0, 0) (0, 1) =
      comapDist verticalScaleEquiv euclideanPlaneDist (0, 0) (-2, 0) := by
    simp only [comapDist_apply, verticalScaleEquiv_apply, euclideanPlaneDist_apply]; norm_num
  have hang : euclideanPlaneAngle (2, 0) (0, 0) (0, 1) =
      euclideanPlaneAngle (0, 1) (0, 0) (-2, 0) := by
    rw [euclideanPlaneAngle_apply, euclideanPlaneAngle_apply, EuclideanGeometry.angle,
      EuclideanGeometry.angle,
      (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp,
      (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp] <;>
      simp [vsub_eq_sub, WithLp.prod_inner_apply]
  obtain ⟨_, habc, _⟩ := hSAS (0, 0) (2, 0) (0, 1) (0, 0) (0, 1) (-2, 0) hnc₁ hnc₂ hd1 hang hd2
  have hcos := congrArg Real.cos habc
  rw [cos_euclideanPlaneAngle, cos_euclideanPlaneAngle] at hcos
  have hd20 : euclideanPlaneDist (2, 0) (0, 0) = 2 := by
    rw [euclideanPlaneDist_apply, show ((2 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have hd01 : euclideanPlaneDist (0, 1) (0, 0) = 1 := by
    rw [euclideanPlaneDist_apply, show ((0 : ℝ) - 0) ^ 2 + (1 - 0) ^ 2 = 1 ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have hdeq : euclideanPlaneDist (2, 0) (0, 1) = euclideanPlaneDist (0, 1) (-2, 0) := by
    simp only [euclideanPlaneDist_apply]; congr 1; norm_num
  have hdne := (isDistanceFunction_euclideanPlaneDist.pos_of_ne
    (by norm_num : ((0 : ℝ), (1 : ℝ)) ≠ (-2, 0))).ne'
  rw [hd20, hd01, hdeq] at hcos; field_simp at hcos; linarith

/-- Negative witness for `BirkhoffGeometry.IsNeutralGeometry`: vertically scaled Euclidean distance
with unscaled Euclidean angle is a protractor geometry that is not a neutral geometry. -/
theorem not_isNeutralGeometry_verticalScaleEuclideanDist :
    ¬ IsNeutralGeometry euclideanPlaneLines
        (comapDist verticalScaleEquiv euclideanPlaneDist) euclideanPlaneAngle :=
  fun hN ↦ not_satisfiesSAS_verticalScaleEuclideanDist hN.2

end EuclideanModels

end BirkhoffGeometry
