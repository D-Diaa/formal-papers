module

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Cloud
public import PaperLib.Topology.EMetricSpace.RectifiableCurve
public import Mathlib.Topology.EMetricSpace.Weak

/-!
# The Gromov–Hausdorff Isometry Class, Similarity Rays, and Class Clouds

This module constructs the universe-polymorphic Gromov–Hausdorff class `GromovHausdorff.GHClass.{u}`
of isometry classes of bundled nonempty metric spaces `Metric.NonemptyMetricSpace.{u}`, equipped
with its generalized pseudometric structure induced by `Metric.correspondenceEGHDist`
(equivalently `Metric.realizationEGHDist`), the canonical isometric embedding of Mathlib's compact
`GromovHausdorff.GHSpace`, diameter invariants, the nonnegative similarity action
`GHClass.scale : ℝ → GHClass.{u} → GHClass.{u}` via `Metric.ScaledMetric` together with shortest-ray
identities, finite-distance isometry-class clouds `GromovHausdorff.GHClassCloud.{u}`, and canonical
distance-preserving quotient bridges to the Kolmogorov zero-distance quotient `Metric.GHZeroClass`
and metric clouds `Metric.GHCloud`.

## Main declarations

- `Metric.NonemptyMetricSpace.isometrySetoid`, `GromovHausdorff.GHClass`,
  `GromovHausdorff.GHClass.instPseudoEMetricSpace`, `GromovHausdorff.GHSpace.toGHClass`,
  `GromovHausdorff.GHSpace.isometry_toGHClass`, `GromovHausdorff.GHClass.toGHZeroClass`:
  quotient of nonempty metric spaces by surjective isometries, generalized pseudometric structure,
  compact `GHSpace` inclusion, and quotient projection to `Metric.GHZeroClass`.
- `GromovHausdorff.GHClass.pt`, `GromovHausdorff.GHClass.ediam`, `GromovHausdorff.GHClass.diam`,
  `GromovHausdorff.GHClass.IsBounded`, `GromovHausdorff.GHClass.edist_pt`,
  `GromovHausdorff.GHClass.edist_mk_Icc_Ioo_zero_one`,
  `GromovHausdorff.GHClass.mk_Icc_ne_mk_Ioo_zero_one`: one-point class, diameters, boundedness,
  and non-isometric zero-distance witness.
- `GromovHausdorff.GHClass.scale`, `GromovHausdorff.GHClass.scale_scale`,
  `GromovHausdorff.GHClass.two_mul_edist_le_max_ediam`,
  `GromovHausdorff.GHClass.edist_ediam_le_two_mul_edist`,
  `GromovHausdorff.GHClass.edist_scale_scale_of_isBounded`,
  `GromovHausdorff.GHClass.eVariationOn_scale_Icc`,
  `GromovHausdorff.GHClass.curveLength_scale_Icc`,
  `GromovHausdorff.GHClass.edist_scale_scale_same`: similarity operator, diameter bounds, and
  shortest-curve rays via `Metric.ScaledMetric`.
- `GromovHausdorff.GHClass.SameCloud`, `GromovHausdorff.GHClassCloud`,
  `GromovHausdorff.GHClassCloud.instPseudoMetricSpace`,
  `GromovHausdorff.GHClassCloud.coe_of_pt`, `GromovHausdorff.GHClassCloud.toGHCloud`:
  finite-distance clouds in `GHClass.{u}` and their projection to `Metric.GHCloud.{u}`.
-/

@[expose] public section
noncomputable section

open Set
open scoped Topology ENNReal NNReal

universe u v

/-- Setoid on `Metric.NonemptyMetricSpace.{u}` identifying spaces linked by a surjective
isometry. -/
def Metric.NonemptyMetricSpace.isometrySetoid : Setoid Metric.NonemptyMetricSpace.{u} where
  r A B := Nonempty (A.Carrier ≃ᵢ B.Carrier)
  iseqv := ⟨fun A ↦ ⟨IsometryEquiv.refl A.Carrier⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

namespace GromovHausdorff

/-! ### The Gromov–Hausdorff Isometry Class `GHClass` -/

/-- The Gromov–Hausdorff class of isometry classes of nonempty metric spaces in universe `u`. -/
def GHClass : Type (u + 1) := Quotient Metric.NonemptyMetricSpace.isometrySetoid.{u}

namespace GHClass

/-- Isometry class in `GHClass.{u}` represented by a nonempty metric space `X : Type u`. -/
def mk (X : Type u) [MetricSpace X] [Nonempty X] : GHClass.{u} :=
  Quotient.mk Metric.NonemptyMetricSpace.isometrySetoid.{u} ⟨X⟩

/-- Equational unfolding of `GromovHausdorff.GHClass.mk`. -/
theorem mk_def (X : Type u) [MetricSpace X] [Nonempty X] :
    mk X = Quotient.mk Metric.NonemptyMetricSpace.isometrySetoid.{u} ⟨X⟩ := rfl

/-- Equality of `GHClass.mk` classes is equivalent to existence of a surjective isometry. -/
theorem mk_eq_mk_iff {X Y : Type u} [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y] :
    mk X = mk Y ↔ Nonempty (X ≃ᵢ Y) :=
  @Quotient.eq _ Metric.NonemptyMetricSpace.isometrySetoid.{u} ⟨X⟩ ⟨Y⟩

/-- Quotient induction principle for `GHClass.{u}`. -/
@[elab_as_elim]
theorem ind {motive : GHClass.{u} → Prop}
    (h : ∀ (X : Type u) [MetricSpace X] [Nonempty X], motive (mk X)) (p : GHClass.{u}) :
    motive p :=
  Quotient.ind (fun A ↦ @h A.Carrier A.instMetric A.instNonempty) p

/-- Chosen representative carrier type for an isometry class `p : GHClass.{u}`. -/
def Rep (p : GHClass.{u}) : Type u := (Quotient.out p).Carrier

/-- Metric space structure on `p.Rep`. -/
instance instMetricSpaceRep (p : GHClass.{u}) : MetricSpace p.Rep := (Quotient.out p).instMetric

/-- Nonemptiness of `p.Rep`. -/
instance instNonemptyRep (p : GHClass.{u}) : Nonempty p.Rep := (Quotient.out p).instNonempty

/-- The class of `p.Rep` equals `p`. -/
@[simp] theorem mk_rep (p : GHClass.{u}) : mk p.Rep = p := Quotient.out_eq p

/-- The isometry class $\Delta_1$ of a one-point metric space in `GHClass.{u}`. -/
def pt : GHClass.{u} := mk (ULift.{u} PUnit)

/-- Equational unfolding of `GromovHausdorff.GHClass.pt`. -/
theorem pt_def : (pt : GHClass.{u}) = mk (ULift.{u} PUnit) := rfl

/-- `GHClass.{u}` is inhabited by `GHClass.pt`. -/
instance instInhabited : Inhabited GHClass.{u} := ⟨pt⟩

/-- Extended distance on `GHClass.{u}` descended from `Metric.correspondenceEGHDist`. -/
instance instEDist : EDist GHClass.{u} where
  edist := Quotient.lift₂
    (fun A B : Metric.NonemptyMetricSpace.{u} ↦ Metric.correspondenceEGHDist A.Carrier B.Carrier)
    (by rintro _ _ _ _ ⟨e₁⟩ ⟨e₂⟩; exact Metric.correspondenceEGHDist_congr e₁ e₂)

/-- Extended distance between `GHClass.mk X` and `GHClass.mk Y` is
`Metric.correspondenceEGHDist X Y`. -/
@[simp, grind =] theorem edist_mk (X Y : Type u) [MetricSpace X] [Nonempty X]
    [MetricSpace Y] [Nonempty Y] : edist (mk X) (mk Y) = Metric.correspondenceEGHDist X Y := rfl

/-- Generalized pseudometric (`PseudoEMetricSpace`) structure on `GHClass.{u}`. -/
instance instPseudoEMetricSpace : PseudoEMetricSpace GHClass.{u} where
  edist_self := Quotient.ind fun A ↦ Metric.correspondenceEGHDist_self A.Carrier
  edist_comm := Quotient.ind₂ fun A B ↦ Metric.correspondenceEGHDist_comm A.Carrier B.Carrier
  edist_triangle a b c := Quotient.inductionOn₃ a b c fun A B C ↦
    Metric.correspondenceEGHDist_triangle A.Carrier B.Carrier C.Carrier

/-- Canonical projection from `GHClass.{u}` to the zero-distance quotient
`Metric.GHZeroClass.{u}`. -/
def toGHZeroClass : GHClass.{u} → Metric.GHZeroClass.{u} :=
  Quotient.lift (fun A : Metric.NonemptyMetricSpace.{u} ↦ Quotient.mk Metric.ghZeroSetoid.{u} A)
    (by
      rintro _ _ ⟨e⟩
      exact Quotient.sound (Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv e))

/-- Evaluation of `toGHZeroClass` on `mk X`. -/
@[simp] theorem toGHZeroClass_mk (X : Type u) [MetricSpace X] [Nonempty X] :
    (mk X).toGHZeroClass = Quotient.mk Metric.ghZeroSetoid.{u} ⟨X⟩ := rfl

/-- Two isometry classes project to the same `Metric.GHZeroClass` iff their Gromov–Hausdorff
extended distance is zero. -/
theorem toGHZeroClass_eq_iff {p q : GHClass.{u}} :
    p.toGHZeroClass = q.toGHZeroClass ↔ edist p q = 0 := by
  induction p using GHClass.ind with | h X =>
  induction q using GHClass.ind with | h Y =>
  exact @Quotient.eq _ Metric.ghZeroSetoid.{u} ⟨X⟩ ⟨Y⟩

/-- `GHClass.toGHZeroClass` is surjective. -/
theorem toGHZeroClass_surjective : Function.Surjective (toGHZeroClass.{u}) :=
  Quotient.ind fun A ↦ ⟨@mk A.Carrier A.instMetric A.instNonempty, rfl⟩

end GHClass

/-- Canonical inclusion of the compact Gromov–Hausdorff space `GHSpace` into `GHClass.{0}`. -/
def GHSpace.toGHClass (p : GHSpace) : GHClass.{0} := GHClass.mk p.Rep

/-- Equational unfolding of `GromovHausdorff.GHSpace.toGHClass`. -/
theorem GHSpace.toGHClass_def (p : GHSpace) : p.toGHClass = GHClass.mk p.Rep := rfl

/-- `GHSpace.toGHClass` sends `toGHSpace X` to `GHClass.mk X`. -/
@[simp, grind =]
theorem GHSpace.toGHClass_toGHSpace (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    (toGHSpace X).toGHClass = GHClass.mk X := by
  rw [GHSpace.toGHClass_def, GHClass.mk_eq_mk_iff, ← toGHSpace_eq_toGHSpace_iff_isometryEquiv,
    GHSpace.toGHSpace_rep]

/-- The inclusion `GHSpace.toGHClass : GHSpace → GHClass.{0}` is an isometric embedding. -/
theorem GHSpace.isometry_toGHClass : Isometry GHSpace.toGHClass := fun p q ↦ by
  rw [GHSpace.toGHClass_def, GHSpace.toGHClass_def, GHClass.edist_mk,
    correspondenceEGHDist_eq_ofReal_ghDist, ← dist_ghDist, edist_dist]

namespace GHClass

/-! ### Point Class, Diameter Invariants, Boundedness, and Sharpness Benchmarks -/

/-- `GHClass.mk X` equals `GHClass.pt` if and only if `X` is a subsingleton. -/
theorem mk_eq_pt_iff {X : Type u} [MetricSpace X] [Nonempty X] : mk X = pt ↔ Subsingleton X := by
  rw [pt_def, mk_eq_mk_iff]
  refine ⟨fun ⟨e⟩ ↦ e.toEquiv.subsingleton, fun _ ↦ ?_⟩
  exact ⟨⟨⟨fun _ ↦ ULift.up PUnit.unit, fun _ ↦ Classical.arbitrary X,
    fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩,
    Isometry.of_dist_eq fun x y ↦ by rw [Subsingleton.elim x y]; simp⟩⟩

private lemma ediam_univ_le_of_isometryEquiv {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) : Metric.ediam (Set.univ : Set X) ≤ Metric.ediam (Set.univ : Set Y) :=
  Metric.ediam_le fun x _ y _ ↦ by
    rw [← e.edist_eq x y]; exact Metric.edist_le_ediam_of_mem (mem_univ _) (mem_univ _)

private lemma ediam_univ_congr {X Y : Type u} [MetricSpace X] [MetricSpace Y] (e : X ≃ᵢ Y) :
    Metric.ediam (Set.univ : Set X) = Metric.ediam (Set.univ : Set Y) :=
  le_antisymm (ediam_univ_le_of_isometryEquiv e) (ediam_univ_le_of_isometryEquiv e.symm)

/-- Extended diameter $\mathrm{diam}(p) \in [0, \infty]$ of an isometry class `p : GHClass.{u}`. -/
def ediam (p : GHClass.{u}) : ℝ≥0∞ :=
  Quotient.lift (fun A : Metric.NonemptyMetricSpace.{u} ↦ Metric.ediam (Set.univ : Set A.Carrier))
    (by rintro _ _ ⟨e⟩; exact ediam_univ_congr e) p

/-- Extended diameter of `GHClass.mk X`. -/
@[simp, grind =] theorem ediam_mk (X : Type u) [MetricSpace X] [Nonempty X] :
    (mk X).ediam = Metric.ediam (Set.univ : Set X) := rfl

/-- Real-valued diameter `p.ediam.toReal` of an isometry class `p : GHClass.{u}`. -/
def diam (p : GHClass.{u}) : ℝ := p.ediam.toReal

/-- Equational unfolding of `GromovHausdorff.GHClass.diam`. -/
theorem diam_def (p : GHClass.{u}) : p.diam = p.ediam.toReal := rfl

/-- Real diameter of `GHClass.mk X`. -/
@[simp, grind =] theorem diam_mk (X : Type u) [MetricSpace X] [Nonempty X] :
    (mk X).diam = Metric.diam (Set.univ : Set X) := rfl

/-- Nonnegativity of `GHClass.diam`. -/
theorem diam_nonneg (p : GHClass.{u}) : 0 ≤ p.diam := ENNReal.toReal_nonneg

/-- Predicate asserting `p.ediam < ⊤`, cutting out the bounded subclass $\mathcal{B}$. -/
def IsBounded (p : GHClass.{u}) : Prop := p.ediam < ⊤

/-- Equational unfolding of `GromovHausdorff.GHClass.IsBounded`. -/
theorem isBounded_def (p : GHClass.{u}) : p.IsBounded = (p.ediam < ⊤) := rfl

/-- Characterization of `GHClass.IsBounded`. -/
@[grind =] theorem isBounded_iff {p : GHClass.{u}} : p.IsBounded ↔ p.ediam < ⊤ := Iff.rfl

/-- `GHClass.mk X` is bounded iff `X` is a `BoundedSpace`. -/
@[simp, grind =] theorem isBounded_mk_iff {X : Type u} [MetricSpace X] [Nonempty X] :
    (mk X).IsBounded ↔ BoundedSpace X := by
  rw [isBounded_iff, ediam_mk, lt_top_iff_ne_top, ← Metric.isBounded_iff_ediam_ne_top,
    Bornology.isBounded_univ]

/-- The point class has zero extended diameter. -/
@[simp, grind =] theorem ediam_pt : (pt : GHClass.{u}).ediam = 0 := by
  rw [pt_def, ediam_mk]; exact Metric.ediam_subsingleton Set.subsingleton_of_subsingleton

/-- The point class has zero real diameter. -/
@[simp, grind =] theorem diam_pt : (pt : GHClass.{u}).diam = 0 := by simp [diam_def]

/-- The point class is bounded. -/
@[simp, grind .] theorem isBounded_pt : (pt : GHClass.{u}).IsBounded := by
  rw [isBounded_iff, ediam_pt]; exact ENNReal.zero_lt_top

/-- An element of `GHClass.{u}` has zero extended diameter if and only if it equals `GHClass.pt`. -/
theorem ediam_eq_zero_iff {p : GHClass.{u}} : p.ediam = 0 ↔ p = pt := by
  induction p using GHClass.ind with
  | h X => rw [ediam_mk, Metric.ediam_eq_zero_iff, Set.subsingleton_univ_iff, mk_eq_pt_iff]

/-- For a bounded class `p`, `ENNReal.ofReal p.diam` recovers `p.ediam`. -/
theorem IsBounded.ofReal_diam {p : GHClass.{u}} (hp : p.IsBounded) :
    ENNReal.ofReal p.diam = p.ediam := ENNReal.ofReal_toReal hp.ne

/-- The Gromov–Hausdorff extended distance from `GHClass.pt` to `p` equals `p.ediam / 2`. -/
theorem edist_pt (p : GHClass.{u}) : edist pt p = p.ediam / 2 := by
  induction p using GHClass.ind with
  | h X =>
    rw [pt_def, edist_mk, ediam_mk]
    have e : ULift.{u} PUnit ≃ᵢ PUnit :=
      ⟨Equiv.ulift, Isometry.of_dist_eq fun _ _ ↦ rfl⟩
    rw [Metric.correspondenceEGHDist_isometryEquiv_left e,
      Metric.correspondenceEGHDist_comm, Metric.correspondenceEGHDist_punit_eq_ediam_div_two]

/-- Twice the Gromov–Hausdorff extended distance from `GHClass.pt` to `p` equals `p.ediam`. -/
theorem two_mul_edist_pt (p : GHClass.{u}) : 2 * edist pt p = p.ediam := by
  rw [edist_pt, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- The open unit interval `(0, 1)` in `ℝ` is nonempty. -/
local instance instNonemptyIooZeroOne : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩

/-- In `GHClass.{0}`, `[0, 1]` and `(0, 1)` lie at zero Gromov–Hausdorff extended distance. -/
theorem edist_mk_Icc_Ioo_zero_one :
    edist (mk (Set.Icc (0 : ℝ) 1)) (mk (Set.Ioo (0 : ℝ) 1)) = 0 := by
  rw [edist_mk, Metric.correspondenceEGHDist_comm]
  exact Metric.correspondenceEGHDist_Ioo_Icc_zero_one

/-- `[0, 1]` and `(0, 1)` represent distinct classes in `GHClass.{0}`. -/
theorem mk_Icc_ne_mk_Ioo_zero_one : mk (Set.Icc (0 : ℝ) 1) ≠ mk (Set.Ioo (0 : ℝ) 1) := by
  intro h; obtain ⟨e⟩ := mk_eq_mk_iff.mp h
  exact Metric.isEmpty_isometryEquiv_Ioo_Icc_zero_one.false e.symm

/-- The Gromov–Hausdorff extended distance between `GHClass.pt` and `ℝ` is `⊤`. -/
theorem edist_pt_mk_real : edist pt (mk ℝ) = ⊤ := by
  rw [pt_def, edist_mk]
  have e : ULift.{0} PUnit ≃ᵢ PUnit := ⟨Equiv.ulift, Isometry.of_dist_eq fun _ _ ↦ rfl⟩
  rw [Metric.correspondenceEGHDist_isometryEquiv_left e]
  exact Metric.correspondenceEGHDist_punit_real

/-! ### Similarity Operator and Scaling Laws -/

/-- Similarity operator $H_c : \mathcal{GH} \to \mathcal{GH}$ sending `p` to
`mk (Metric.ScaledMetric c.toNNReal p.Rep)` for `c > 0` and `GHClass.pt` for `c ≤ 0`. -/
def scale (c : ℝ) (p : GHClass.{u}) : GHClass.{u} :=
  if hc : 0 < c then
    have : NeZero c.toNNReal := ⟨(Real.toNNReal_pos.mpr hc).ne'⟩
    mk (Metric.ScaledMetric c.toNNReal p.Rep)
  else pt

/-- Equational unfolding of `GromovHausdorff.GHClass.scale`. -/
theorem scale_def (c : ℝ) (p : GHClass.{u}) :
    p.scale c =
      if hc : 0 < c then
        have : NeZero c.toNNReal := ⟨(Real.toNNReal_pos.mpr hc).ne'⟩
        mk (Metric.ScaledMetric c.toNNReal p.Rep)
      else pt := rfl

/-- For `c ≤ 0`, `p.scale c` equals `GHClass.pt`. -/
theorem scale_of_nonpos {c : ℝ} (hc : c ≤ 0) (p : GHClass.{u}) : p.scale c = pt := by
  have hnc : ¬ 0 < c := not_lt.mpr hc; simp only [scale_def, hnc, ↓reduceDIte]

/-- Scaling by `0` collapses every class to `GHClass.pt`. -/
@[simp, grind =] theorem scale_zero (p : GHClass.{u}) : p.scale 0 = pt := scale_of_nonpos le_rfl p

/-- For `c > 0`, `(mk X).scale c` is represented by `Metric.ScaledMetric c.toNNReal X`. -/
theorem scale_mk_of_pos {c : ℝ} (hc : 0 < c) (X : Type u) [MetricSpace X] [Nonempty X] :
    have : NeZero c.toNNReal := ⟨(Real.toNNReal_pos.mpr hc).ne'⟩
    (mk X).scale c = mk (Metric.ScaledMetric c.toNNReal X) := by
  have : NeZero c.toNNReal := ⟨(Real.toNNReal_pos.mpr hc).ne'⟩
  simp only [scale_def, hc, ↓reduceDIte, mk_eq_mk_iff]
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (mk_rep (mk X))
  exact ⟨Metric.ScaledMetric.isometryEquivCongr c.toNNReal e⟩

/-- For positive `r : ℝ≥0`, `(mk X).scale (r : ℝ)` equals `mk (Metric.ScaledMetric r X)`. -/
theorem scale_mk_coe_nnreal (r : ℝ≥0) [NeZero r] (X : Type u) [MetricSpace X] [Nonempty X] :
    (mk X).scale (r : ℝ) = mk (Metric.ScaledMetric r X) := by
  have hr : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero (NeZero.ne r))
  have : NeZero (r : ℝ).toNNReal := ⟨(Real.toNNReal_pos.mpr hr).ne'⟩
  rw [scale_mk_of_pos hr, mk_eq_mk_iff]
  exact ⟨Metric.ScaledMetric.isometryEquivOfEq (Real.toNNReal_coe) X⟩

/-- Unit scaling acts as the identity on `GHClass.{u}`. -/
@[simp, grind =] theorem scale_one (p : GHClass.{u}) : p.scale 1 = p := by
  rw [← mk_rep p, ← NNReal.coe_one, scale_mk_coe_nnreal 1, mk_eq_mk_iff]
  exact ⟨Metric.ScaledMetric.isometryEquivOne p.Rep⟩

/-- Scaling fixes the point class `GHClass.pt`. -/
@[simp, grind =] theorem scale_pt (c : ℝ) : (pt : GHClass.{u}).scale c = pt := by
  by_cases hc : 0 < c
  · have : NeZero c.toNNReal := ⟨(Real.toNNReal_pos.mpr hc).ne'⟩
    rw [pt_def, scale_mk_of_pos hc, ← pt_def, mk_eq_pt_iff]; infer_instance
  · exact scale_of_nonpos (not_lt.mp hc) pt

/-- Multiplicative semigroup action of nonnegative scalings on `GHClass.{u}`. -/
theorem scale_scale {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : GHClass.{u}) :
    (p.scale b).scale a = p.scale (a * b) := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp
    · have : NeZero a.toNNReal := ⟨(Real.toNNReal_pos.mpr ha').ne'⟩
      have : NeZero b.toNNReal := ⟨(Real.toNNReal_pos.mpr hb').ne'⟩
      have : NeZero (a * b).toNNReal := ⟨(Real.toNNReal_pos.mpr (mul_pos ha' hb')).ne'⟩
      rw [← mk_rep p, scale_mk_of_pos hb', scale_mk_of_pos ha',
        scale_mk_of_pos (mul_pos ha' hb'), mk_eq_mk_iff]
      exact ⟨(Metric.ScaledMetric.isometryEquivMul a.toNNReal b.toNNReal p.Rep).trans
        (Metric.ScaledMetric.isometryEquivOfEq (Real.toNNReal_mul ha).symm p.Rep)⟩

/-- Extended diameter under nonnegative scaling:
`(p.scale c).ediam = ENNReal.ofReal c * p.ediam`. -/
theorem ediam_scale {c : ℝ} (hc : 0 ≤ c) (p : GHClass.{u}) :
    (p.scale c).ediam = ENNReal.ofReal c * p.ediam := by
  rcases eq_or_lt_of_le hc with rfl | hc'
  · simp
  · have : NeZero c.toNNReal := ⟨(Real.toNNReal_pos.mpr hc').ne'⟩
    rw [← mk_rep p, scale_mk_of_pos hc', ediam_mk, ediam_mk,
      Metric.ScaledMetric.ediam_univ, ENNReal.ofReal]

/-- Real diameter under nonnegative scaling: `(p.scale c).diam = c * p.diam`. -/
theorem diam_scale {c : ℝ} (hc : 0 ≤ c) (p : GHClass.{u}) : (p.scale c).diam = c * p.diam := by
  rw [diam_def, diam_def, ediam_scale hc, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

/-- For `c > 0`, `p.scale c` is bounded if and only if `p` is bounded. -/
theorem isBounded_scale_iff {c : ℝ} (hc : 0 < c) {p : GHClass.{u}} :
    (p.scale c).IsBounded ↔ p.IsBounded := by
  have : NeZero c.toNNReal := ⟨(Real.toNNReal_pos.mpr hc).ne'⟩
  rw [← mk_rep p, scale_mk_of_pos hc, isBounded_mk_iff, isBounded_mk_iff,
    Metric.ScaledMetric.boundedSpace_iff]

/-- Scaling any bounded class by an arbitrary real factor produces a bounded class. -/
theorem IsBounded.scale {c : ℝ} {p : GHClass.{u}} (hp : p.IsBounded) : (p.scale c).IsBounded := by
  by_cases hc : 0 < c
  · exact (isBounded_scale_iff hc).mpr hp
  · rw [scale_of_nonpos (not_lt.mp hc)]; exact isBounded_pt

/-! ### Diameter Bounds and Similarity Ray Geodesics -/

/-- Twice the Gromov–Hausdorff extended distance between `p` and `q` is at most
`max p.ediam q.ediam`. -/
theorem two_mul_edist_le_max_ediam (p q : GHClass.{u}) :
    2 * edist p q ≤ max p.ediam q.ediam := by
  induction p using GHClass.ind with | h X =>
  induction q using GHClass.ind with | h Y =>
  have hle := Metric.correspondenceEGHDist_le_max_punit.{u, u, 0, 0} (X := X) (Y := Y)
  rw [Metric.correspondenceEGHDist_punit_eq_ediam_div_two,
    Metric.correspondenceEGHDist_punit_eq_ediam_div_two] at hle
  rw [edist_mk, ediam_mk, ediam_mk]
  calc
    2 * Metric.correspondenceEGHDist X Y ≤
        2 * max (Metric.ediam (Set.univ : Set X) / 2) (Metric.ediam (Set.univ : Set Y) / 2) := by
      gcongr
    _ = max (2 * (Metric.ediam (Set.univ : Set X) / 2))
          (2 * (Metric.ediam (Set.univ : Set Y) / 2)) := mul_max_of_nonneg _ _ zero_le
    _ = max (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) := by
      simp [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Any two bounded classes in `GHClass.{u}` lie at finite Gromov–Hausdorff extended distance. -/
theorem edist_ne_top_of_isBounded {p q : GHClass.{u}} (hp : p.IsBounded) (hq : q.IsBounded) :
    edist p q ≠ ⊤ := by
  have hlt : 2 * edist p q < ⊤ := (two_mul_edist_le_max_ediam p q).trans_lt (max_lt hp hq)
  intro htop; rw [htop, ENNReal.mul_top two_ne_zero] at hlt; exact lt_irrefl ⊤ hlt

private lemma ediam_le_ediam_add_two_mul_edist (p q : GHClass.{u}) :
    p.ediam ≤ q.ediam + 2 * edist p q := by
  calc
    p.ediam = 2 * edist pt p := (two_mul_edist_pt p).symm
    _ ≤ 2 * (edist pt q + edist q p) := by gcongr; exact edist_triangle pt q p
    _ = q.ediam + 2 * edist p q := by rw [mul_add, two_mul_edist_pt, edist_comm q p]

private lemma edist_ediam_le_of_ne_top {p q : GHClass.{u}} (hp : p.ediam ≠ ⊤) :
    edist p.ediam q.ediam ≤ 2 * edist p q := by
  rcases eq_or_ne q.ediam ⊤ with hqtop | _
  · have htop : ⊤ ≤ p.ediam + 2 * edist p q := by
      simpa only [hqtop, edist_comm q p] using ediam_le_ediam_add_two_mul_edist q p
    rw [(ENNReal.add_eq_top.mp (top_unique htop)).resolve_left hp]; exact le_top
  · exact (ENNReal.edist_le_iff_le_add_right _ _ _).mpr ⟨ediam_le_ediam_add_two_mul_edist p q,
      by simpa only [edist_comm q p] using ediam_le_ediam_add_two_mul_edist q p⟩

/-- Reverse triangle inequality for extended diameters: whenever `p.ediam ≠ ⊤` or `q.ediam ≠ ⊤`,
`edist p.ediam q.ediam ≤ 2 * edist p q`. -/
theorem edist_ediam_le_two_mul_edist {p q : GHClass.{u}} (h : p.ediam ≠ ⊤ ∨ q.ediam ≠ ⊤) :
    edist p.ediam q.ediam ≤ 2 * edist p q :=
  h.elim edist_ediam_le_of_ne_top fun hq ↦ by
    rw [edist_comm p.ediam, edist_comm p q]; exact edist_ediam_le_of_ne_top hq

private lemma diam_le_diam_add {p q : GHClass.{u}} (hp : p.IsBounded) (hq : q.IsBounded) :
    p.diam ≤ q.diam + 2 * (edist p q).toReal := by
  have hfin : 2 * edist p q ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (edist_ne_top_of_isBounded hp hq)
  have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hq.ne, hfin⟩)
    (ediam_le_ediam_add_two_mul_edist p q)
  rwa [ENNReal.toReal_add hq.ne hfin, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← diam_def,
    ← diam_def] at hle

/-- Real diameter Lipschitz bound on bounded classes:
`|p.diam - q.diam| ≤ 2 * (edist p q).toReal`. -/
theorem abs_diam_sub_le_two_mul_toReal_edist {p q : GHClass.{u}}
    (hp : p.IsBounded) (hq : q.IsBounded) : |p.diam - q.diam| ≤ 2 * (edist p q).toReal := by
  have h1 := diam_le_diam_add hp hq; have h2 := diam_le_diam_add hq hp
  rw [edist_comm q p] at h2; exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Real-diameter form of the Gromov–Hausdorff distance between nonnegative rescalings of a
bounded class `p`: `edist (p.scale a) (p.scale b) = ENNReal.ofReal (|a - b| * p.diam / 2)`. -/
theorem edist_scale_scale_eq_ofReal {p : GHClass.{u}} (hp : p.IsBounded) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    edist (p.scale a) (p.scale b) = ENNReal.ofReal (|a - b| * p.diam / 2) := by
  wlog hab : a ≤ b generalizing a b
  · rw [edist_comm, abs_sub_comm]; exact this hb ha (le_of_not_ge hab)
  induction p using GHClass.ind with | h X =>
  have : BoundedSpace X := isBounded_mk_iff.mp hp
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [scale_zero, edist_pt, ← (hp.scale (c := b)).ofReal_diam, diam_scale hb,
      diam_mk, zero_sub, abs_neg, abs_of_nonneg hb,
      ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  · have hb' : 0 < b := ha'.trans_le hab
    have : NeZero a.toNNReal := ⟨(Real.toNNReal_pos.mpr ha').ne'⟩
    have : NeZero b.toNNReal := ⟨(Real.toNNReal_pos.mpr hb').ne'⟩
    rw [scale_mk_of_pos ha', scale_mk_of_pos hb', edist_mk, diam_mk,
      Metric.correspondenceEGHDist_scaledMetric_self, Real.coe_toNNReal a ha,
      Real.coe_toNNReal b hb]

/-- Exact Gromov–Hausdorff distance between nonnegative rescalings of a bounded class `p`:
`edist (p.scale a) (p.scale b) = ENNReal.ofReal (|a - b| / 2) * p.ediam`. -/
theorem edist_scale_scale_of_isBounded {p : GHClass.{u}} (hp : p.IsBounded) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    edist (p.scale a) (p.scale b) = ENNReal.ofReal (|a - b| / 2) * p.ediam := by
  rw [edist_scale_scale_eq_ofReal hp ha hb, ← hp.ofReal_diam,
    ← ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) zero_le_two), div_mul_eq_mul_div]

/-- For bounded `p`, `t ↦ p.scale t` is `(p.diam / 2)`-Lipschitz on `[0, ∞)`. -/
theorem lipschitzOnWith_scale_of_isBounded {p : GHClass.{u}} (hp : p.IsBounded) :
    LipschitzOnWith (Real.toNNReal (p.diam / 2)) (fun t : ℝ ↦ p.scale t) (Set.Ici 0) := by
  intro a ha b hb
  have hd : 0 ≤ p.diam / 2 := div_nonneg p.diam_nonneg zero_le_two
  change edist (p.scale a) (p.scale b) ≤ ENNReal.ofReal (p.diam / 2) * edist a b
  rw [edist_scale_scale_eq_ofReal hp ha hb, edist_dist, Real.dist_eq, ← ENNReal.ofReal_mul hd,
    mul_comm (p.diam / 2), mul_div_assoc]

/-- For bounded `p`, `t ↦ p.scale t` is continuous on `[0, ∞)`. -/
theorem continuousOn_scale_of_isBounded {p : GHClass.{u}} (hp : p.IsBounded) :
    ContinuousOn (fun t : ℝ ↦ p.scale t) (Set.Ici 0) :=
  (lipschitzOnWith_scale_of_isBounded hp).continuousOn

private lemma sum_fin_sub {m : ℕ} (f : Fin (m + 1) → ℝ) :
    (∑ i : Fin m, (f i.succ - f i.castSucc)) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hsum : (∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc)) =
        f (Fin.last m).castSucc - f 0 := by
      simpa only [Fin.castSucc_zero, Fin.succ_castSucc] using ih (fun i ↦ f i.castSucc)
    rw [hsum, Fin.succ_last]; ring

/-- Along `[u, v] ⊆ [0, ∞)`, `eVariationOn (fun t ↦ p.scale t) (Set.Icc u v)` for bounded `p`
equals the endpoint distance `edist (p.scale u) (p.scale v)`. -/
theorem eVariationOn_scale_Icc {p : GHClass.{u}} (hp : p.IsBounded) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) :
    eVariationOn (fun t : ℝ ↦ p.scale t) (Set.Icc u v) = edist (p.scale u) (p.scale v) := by
  refine le_antisymm ?_ (eVariationOn.edist_le (fun t : ℝ ↦ p.scale t)
    (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv))
  rw [← curveLength_domRestrict, curveLength_eq_iSup_monotone]
  refine iSup₂_le fun m c ↦ ?_; rw [ediscreteChainLength_apply]
  have hd : 0 ≤ p.diam / 2 := div_nonneg p.diam_nonneg zero_le_two
  have hterm : ∀ i : Fin m,
      edist (((Set.Icc u v).domRestrict (fun t : ℝ ↦ p.scale t)) (c.1 i.castSucc))
        (((Set.Icc u v).domRestrict (fun t : ℝ ↦ p.scale t)) (c.1 i.succ)) =
        ENNReal.ofReal (((c.1 i.succ : ℝ) - (c.1 i.castSucc : ℝ)) * (p.diam / 2)) := fun i ↦ by
    have hi0 : 0 ≤ (c.1 i.castSucc : ℝ) := hu.trans (c.1 i.castSucc).2.1
    have hi1 : 0 ≤ (c.1 i.succ : ℝ) := hu.trans (c.1 i.succ).2.1
    have hle : (c.1 i.castSucc : ℝ) ≤ (c.1 i.succ : ℝ) := c.2 (Fin.castSucc_le_succ i)
    change edist (p.scale (c.1 i.castSucc : ℝ)) (p.scale (c.1 i.succ : ℝ)) = _
    rw [edist_comm, edist_scale_scale_eq_ofReal hp hi1 hi0, abs_of_nonneg (sub_nonneg.mpr hle),
      mul_div_assoc]
  simp_rw [hterm]
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ ((c.1 i.succ : ℝ) - (c.1 i.castSucc : ℝ)) * (p.diam / 2) :=
    fun i _ ↦ mul_nonneg (sub_nonneg.mpr (c.2 (Fin.castSucc_le_succ i))) hd
  have hsub : (c.1 (Fin.last m) : ℝ) - (c.1 0 : ℝ) ≤ v - u := by
    linarith [(c.1 (Fin.last m)).2.2, (c.1 0).2.1]
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_mul, sum_fin_sub (fun i ↦ (c.1 i : ℝ)),
    edist_scale_scale_eq_ofReal hp hu (hu.trans huv), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr huv), mul_div_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsub hd)

/-- Shortest-curve arc length of the similarity ray on `[u, v] ⊆ [0, ∞)`. -/
theorem curveLength_scale_Icc {p : GHClass.{u}} (hp : p.IsBounded) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) :
    curveLength (fun t : Set.Icc u v ↦ p.scale t.1) = edist (p.scale u) (p.scale v) := by
  rw [← eVariationOn_scale_Icc hp hu huv, ← curveLength_domRestrict]; rfl

/-- Diagonal scaling homogeneity on `GHClass.{u}`: for `c ≥ 0`,
`edist (p.scale c) (q.scale c) = ENNReal.ofReal c * edist p q` (with `0 * ⊤ = 0`). -/
theorem edist_scale_scale_same {c : ℝ} (hc : 0 ≤ c) (p q : GHClass.{u}) :
    edist (p.scale c) (q.scale c) = ENNReal.ofReal c * edist p q := by
  rcases eq_or_lt_of_le hc with rfl | hc'
  · simp
  · have : NeZero c.toNNReal := ⟨(Real.toNNReal_pos.mpr hc').ne'⟩
    rw [← mk_rep p, ← mk_rep q, scale_mk_of_pos hc', scale_mk_of_pos hc', edist_mk, edist_mk,
      Metric.correspondenceEGHDist_scaledMetric, ENNReal.ofReal]

/-- Among bounded classes in `GHClass.{u}`, `GHClass.pt` is uniquely characterized by
`∀ c > 0, p.scale c = p`. -/
theorem eq_pt_iff_forall_pos_scale_eq {p : GHClass.{u}} (hp : p.IsBounded) :
    (∀ c : ℝ, 0 < c → p.scale c = p) ↔ p = pt := by
  refine ⟨fun h ↦ ?_, fun hp_eq c _ ↦ hp_eq ▸ scale_pt c⟩
  have h2 : (p.scale 2).diam = p.diam := congrArg diam (h 2 zero_lt_two)
  rw [diam_scale zero_le_two] at h2
  have hd0 : p.diam = 0 := by linarith
  have hed0 : p.ediam = 0 := by rw [← hp.ofReal_diam, hd0, ENNReal.ofReal_zero]
  exact ediam_eq_zero_iff.mp hed0

/-! ### Finite-Distance Cloud Equivalence Relation -/

/-- Equivalence relation $p \approx_{\mathrm{fin}} q \iff d_{\mathrm{GH}}(p, q) < \infty$ on
`GHClass.{u}` cutting out finite-distance clouds. -/
def SameCloud (p q : GHClass.{u}) : Prop := edist p q < ⊤

/-- Equational unfolding of `GromovHausdorff.GHClass.SameCloud`. -/
theorem sameCloud_def (p q : GHClass.{u}) : p.SameCloud q = (edist p q < ⊤) := rfl

/-- Logical characterization of `GromovHausdorff.GHClass.SameCloud`. -/
@[simp, grind =] theorem sameCloud_iff {p q : GHClass.{u}} : p.SameCloud q ↔ edist p q < ⊤ :=
  Iff.rfl

/-- Reflexivity of `GHClass.SameCloud`. -/
@[refl] theorem sameCloud_refl (p : GHClass.{u}) : p.SameCloud p := by simp

/-- Symmetry of `GHClass.SameCloud`. -/
@[symm] theorem SameCloud.symm {p q : GHClass.{u}} (h : p.SameCloud q) : q.SameCloud p := by
  rwa [sameCloud_iff, edist_comm]

/-- Transitivity of `GHClass.SameCloud`. -/
theorem SameCloud.trans {p q r : GHClass.{u}} (hpq : p.SameCloud q) (hqr : q.SameCloud r) :
    p.SameCloud r := by
  rw [sameCloud_iff] at hpq hqr ⊢
  exact (edist_triangle p q r).trans_lt (ENNReal.add_lt_top.mpr ⟨hpq, hqr⟩)

/-- `GHClass.SameCloud` is an equivalence relation on `GHClass.{u}`. -/
theorem equivalence_sameCloud : Equivalence (SameCloud : GHClass.{u} → GHClass.{u} → Prop) :=
  ⟨sameCloud_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Setoid on `GHClass.{u}` induced by `SameCloud`. -/
instance instSetoidSameCloud : Setoid GHClass.{u} := ⟨SameCloud, equivalence_sameCloud⟩

end GHClass

/-! ### Finite-Distance Isometry-Class Clouds `GHClassCloud` -/

/-- Quotient of `GHClass.{u}` modulo `GHClass.SameCloud`, indexing finite-distance clouds of
isometry classes (whose Kolmogorov quotients are the metric clouds `Metric.GHCloud.{u}`). -/
def GHClassCloud : Type (u + 1) := Quotient GHClass.instSetoidSameCloud.{u}

namespace GHClassCloud

/-- The finite-distance class cloud containing `p : GHClass.{u}`. -/
def of (p : GHClass.{u}) : GHClassCloud.{u} := Quotient.mk GHClass.instSetoidSameCloud p

/-- Equational unfolding of `GromovHausdorff.GHClassCloud.of`. -/
theorem of_def (p : GHClass.{u}) : of p = Quotient.mk GHClass.instSetoidSameCloud p := rfl

/-- Two classes determine the same cloud iff they lie at finite Gromov–Hausdorff distance. -/
theorem of_eq_of_iff {p q : GHClass.{u}} : of p = of q ↔ p.SameCloud q := Quotient.eq

/-- `SetLike` structure viewing each cloud `C : GHClassCloud.{u}` as
`{q : GHClass.{u} | of q = C}`. -/
instance instSetLike : SetLike GHClassCloud.{u} GHClass.{u} where
  coe C := {q : GHClass.{u} | of q = C}
  coe_injective C₁ C₂ h := by
    induction C₁ using Quotient.ind with
    | _ p₁ =>
      have hp₁ : p₁ ∈ {q : GHClass.{u} | of q = of p₁} := rfl
      have h' : {q : GHClass.{u} | of q = of p₁} = {q : GHClass.{u} | of q = C₂} := h
      rw [h'] at hp₁; exact hp₁

/-- If `p ∈ C`, then `GHClassCloud.of p = C`. -/
theorem of_eq_of_mem {p : GHClass.{u}} {C : GHClassCloud.{u}} (hp : p ∈ C) : of p = C := hp

/-- Membership characterization for `GHClassCloud.of p`. -/
@[simp, grind =] theorem mem_of_iff {p q : GHClass.{u}} : q ∈ of p ↔ p.SameCloud q :=
  of_eq_of_iff.trans ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Every class belongs to its own cloud `GHClassCloud.of p`. -/
@[grind .] theorem self_mem_of (p : GHClass.{u}) : p ∈ of p := by simp

/-- Relative to any basepoint `p ∈ C`, `edist p q < ⊤ ↔ q ∈ C`. -/
theorem edist_lt_top_iff_mem {p q : GHClass.{u}} {C : GHClassCloud.{u}} (hp : p ∈ C) :
    edist p q < ⊤ ↔ q ∈ C := by rw [← of_eq_of_mem hp, mem_of_iff, GHClass.sameCloud_iff]

/-- Every cloud `C : GHClassCloud.{u}` is a nonempty subset of `GHClass.{u}`. -/
theorem nonempty (C : GHClassCloud.{u}) : (C : Set GHClass.{u}).Nonempty :=
  Quotient.inductionOn C fun p ↦ ⟨p, self_mem_of p⟩

/-- Nonemptiness of the carrier subtype of a cloud `C : GHClassCloud.{u}`. -/
instance instNonempty (C : GHClassCloud.{u}) : Nonempty C := C.nonempty.to_subtype

/-- Finite pseudometric space structure on `C : GHClassCloud.{u}` via
`PseudoEMetricSpace.toPseudoMetricSpace`. -/
instance instPseudoMetricSpace (C : GHClassCloud.{u}) : PseudoMetricSpace C :=
  PseudoEMetricSpace.toPseudoMetricSpace fun a b ↦ ((edist_lt_top_iff_mem a.2).mpr b.2).ne

/-- Extended distance on a cloud `C` agrees with `edist` in `GHClass.{u}`. -/
theorem edist_coe {C : GHClassCloud.{u}} (a b : C) : edist a b = edist (a : GHClass.{u}) b := rfl

/-- Finite real distance on a cloud `C` equals `(edist (a : GHClass.{u}) b).toReal`. -/
theorem dist_coe {C : GHClassCloud.{u}} (a b : C) : dist a b = (edist (a : GHClass.{u}) b).toReal :=
  rfl

/-- Every cloud `C : GHClassCloud.{u}` is open in `GHClass.{u}`. -/
theorem isOpen_coe (C : GHClassCloud.{u}) : IsOpen (C : Set GHClass.{u}) := by
  rw [EMetric.isOpen_iff]; intro p hp; refine ⟨1, zero_lt_one, fun q hq ↦ ?_⟩
  rw [Metric.mem_eball, edist_comm] at hq
  exact (edist_lt_top_iff_mem hp).mp (hq.trans_le le_top)

/-- Every cloud `C : GHClassCloud.{u}` is closed in `GHClass.{u}`. -/
theorem isClosed_coe (C : GHClassCloud.{u}) : IsClosed (C : Set GHClass.{u}) := by
  rw [← closure_subset_iff_isClosed]; intro q hq
  obtain ⟨p, hp, hqp⟩ := (EMetric.mem_closure_iff.mp hq) 1 zero_lt_one
  rw [edist_comm] at hqp; exact (edist_lt_top_iff_mem hp).mp (hqp.trans_le le_top)

/-- `p : GHClass.{u}` belongs to `GHClassCloud.of GHClass.pt` if and only if `p` is bounded. -/
theorem mem_of_pt_iff (p : GHClass.{u}) : p ∈ of GHClass.pt ↔ p.IsBounded := by
  rw [mem_of_iff, GHClass.sameCloud_iff, GHClass.edist_pt, GHClass.isBounded_iff,
    lt_top_iff_ne_top, lt_top_iff_ne_top, Ne, ENNReal.div_eq_top]; simp [ENNReal.ofNat_ne_top]

/-- The cloud of `GHClass.pt` equals the bounded subclass `{p : GHClass.{u} | p.IsBounded}`. -/
theorem coe_of_pt :
    (of (GHClass.pt : GHClass.{u}) : Set GHClass.{u}) = {p : GHClass.{u} | p.IsBounded} :=
  Set.ext mem_of_pt_iff

/-- Canonical distance-preserving projection from an isometry-class cloud `C : GHClassCloud.{u}`
containing `GHClass.mk X₀` onto the metric cloud `Metric.GHCloud X₀`. -/
def toGHCloud {C : GHClassCloud.{u}} {X₀ : Type u} [MetricSpace X₀] [Nonempty X₀]
    (hX₀ : GHClass.mk X₀ ∈ C) (q : C) : Metric.GHCloud X₀ :=
  Metric.GHCloud.mkOfFinite q.1.Rep (by
    have hlt : edist (GHClass.mk X₀) q.1 < ⊤ := (edist_lt_top_iff_mem hX₀).mpr q.2
    rwa [← q.1.mk_rep, GHClass.edist_mk, Metric.correspondenceEGHDist_comm] at hlt)

/-- `toGHCloud hX₀` establishes a surjective isometry between the Kolmogorov separation quotient
`SeparationQuotient C` of an isometry-class cloud and the metric cloud `Metric.GHCloud X₀`. -/
def separationQuotientIsometryEquivGHCloud {C : GHClassCloud.{u}} {X₀ : Type u}
    [MetricSpace X₀] [Nonempty X₀] (hX₀ : GHClass.mk X₀ ∈ C) :
    SeparationQuotient C ≃ᵢ Metric.GHCloud X₀ := by
  have hdist : ∀ a b : C, dist (toGHCloud hX₀ a) (toGHCloud hX₀ b) = dist a b := fun a b ↦ by
    rw [toGHCloud, toGHCloud, Metric.GHCloud.dist_mkOfFinite, dist_coe,
      ← GHClass.edist_mk, a.1.mk_rep, b.1.mk_rep]
  have hsurj : Function.Surjective (toGHCloud hX₀) := fun z ↦ by
    induction z using Quotient.ind with
    | _ M =>
      rcases M with ⟨⟨Y, hM, hN⟩, hY⟩
      have hmem : GHClass.mk Y ∈ C := (edist_lt_top_iff_mem hX₀).mp (by
        rw [GHClass.edist_mk, Metric.correspondenceEGHDist_comm]; exact hY)
      refine ⟨⟨GHClass.mk Y, hmem⟩, (Metric.GHCloud.mkOfFinite_eq_iff _ _).mpr ?_⟩
      change Metric.correspondenceEGHDist (GHClass.mk Y).Rep Y = 0
      rw [← GHClass.edist_mk, GHClass.mk_rep, edist_self]
  let f : SeparationQuotient C → Metric.GHCloud X₀ :=
    SeparationQuotient.lift (toGHCloud hX₀) fun a b hab ↦
      dist_eq_zero.mp ((hdist a b).trans (Metric.inseparable_iff.mp hab))
  have hf_iso : Isometry f := Isometry.of_dist_eq <|
    SeparationQuotient.surjective_mk.forall₂.mpr fun a b ↦ hdist a b
  have hf_surj : Function.Surjective f := fun z ↦
    let ⟨a, ha⟩ := hsurj z; ⟨SeparationQuotient.mk a, ha⟩
  exact ⟨Equiv.ofBijective f ⟨hf_iso.injective, hf_surj⟩, hf_iso⟩

end GHClassCloud

end GromovHausdorff
