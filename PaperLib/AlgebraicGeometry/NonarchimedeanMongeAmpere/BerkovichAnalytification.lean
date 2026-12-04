module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BerkovichSpectrum
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Berkovich Analytification and Discrete Chambert--Loir Measures

Canonical Layer 3 analytic infrastructure built on `Scheme`, `MulRingSeminorm`,
`MeasureTheory.SignedMeasure`, and `MeasureTheory.FiniteMeasure`:
1. Valuation subring `K°` and `Spec K ⟶ Spec K°`.
2. Berkovich analytification `X^{\mathrm{an}}`, Gel'fand topology, Borel structure, functoriality
   `φ^{\mathrm{an}}`, `Spec K` uniqueness/compactness, and non-compactness of `𝔸¹_K`.
3. Continuous integration against `SignedMeasure`/`FiniteMeasure`, discrete Chambert--Loir
   measures, and the vertical-divisor integration formula.

## Main declarations

- `NormedField.valuationSubring`, `NormedField.specValuationSubringMap`,
  `NormedField.exists_notMem_valuationSubring`: valuation ring `K°`, proper-subring witness, and
  generic-fiber morphism `Spec K ⟶ Spec K°`.
- `AlgebraicGeometry.Scheme.BerkovichAnalytification`, `AlgebraicGeometry.Scheme.evalNorm`,
  `AlgebraicGeometry.Scheme.Hom.berkovichMap`: schematic Berkovich analytification and
  functoriality.
- `MeasureTheory.SignedMeasure.integralContinuous`,
  `MeasureTheory.FiniteMeasure.integralContinuous`,
  `AlgebraicGeometry.discreteChambertLoirMeasure`,
  `AlgebraicGeometry.discreteChambertLoirPositiveMeasure`,
  `AlgebraicGeometry.integralContinuous_verticalDivisor_eq`: continuous integration and discrete
  Chambert--Loir measures.
-/

public section

universe u
open CategoryTheory MonoidalCategory Opposite TopologicalSpace
open scoped Topology ENNReal NNReal TensorProduct

/-! ### Part 1: Valuation Subring of an Ultrametric Normed Field -/

namespace NormedField

section

variable (K : Type u) [NormedField K] [IsUltrametricDist K]

/-- The closed unit ball `K° = {x : K | ‖x‖ ≤ 1}` of an ultrametric normed field `K`. -/
@[expose] def valuationSubring : ValuationSubring K where
  carrier := {x : K | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa only [Set.mem_ofPred_eq, norm_neg] using ha
  mem_or_inv_mem' x := (le_total ‖x‖ 1).imp id fun h ↦ by
    rw [Set.mem_ofPred_eq, norm_inv]; exact inv_le_one_of_one_le₀ h

/-- The generic-fiber morphism `Spec K ⟶ Spec K°` induced by `K° ↪ K`. -/
@[expose] noncomputable def specValuationSubringMap :
    AlgebraicGeometry.Spec (.of K) ⟶ AlgebraicGeometry.Spec (.of (valuationSubring K)) :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom (valuationSubring K).subtype)

/-- Definitional expansion of `NormedField.specValuationSubringMap`. -/
theorem specValuationSubringMap_def : specValuationSubringMap K =
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom (valuationSubring K).subtype) := rfl

variable {K}

/-- An element `x : K` belongs to `valuationSubring K` if and only if `‖x‖ ≤ 1`. -/
@[simp, grind =] theorem mem_valuationSubring_iff {x : K} :
    x ∈ valuationSubring K ↔ ‖x‖ ≤ 1 := Iff.rfl

/-- An element of `valuationSubring K` is a nonunit if and only if its norm in `K` is strictly
less than `1`. -/
theorem mem_nonunits_valuationSubring_iff {x : valuationSubring K} :
    x ∈ nonunits (valuationSubring K) ↔ ‖(x : K)‖ < 1 := by
  rw [mem_nonunits_iff]
  refine ⟨fun hnu ↦ lt_of_le_of_ne x.2 fun h1 ↦ hnu ?_, fun hlt hu ↦ ?_⟩
  · exact isUnit_iff_exists_inv.mpr ⟨⟨(x : K)⁻¹, by
      rw [mem_valuationSubring_iff, norm_inv, h1, inv_one]⟩,
      Subtype.ext (mul_inv_cancel₀ fun h0 ↦ by simp [h0] at h1)⟩
  · obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
    have hmul : ‖(x : K)‖ * ‖(y : K)‖ = 1 := by
      rw [← norm_mul, ← Subring.coe_mul, hy, Subring.coe_one, norm_one]
    linarith [mul_le_of_le_one_right (norm_nonneg (x : K)) y.2]

end

/-- Over any nontrivially valued ultrametric field `K`, the valuation subring `K°` is a proper
subring of `K`. -/
theorem exists_notMem_valuationSubring (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] : ∃ x : K, x ∉ valuationSubring K := by
  obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
  exact ⟨x, not_le.mpr hx⟩

end NormedField

/-! ### Part 2: Berkovich Analytification of a Scheme over an Ultrametric Field -/

namespace AlgebraicGeometry.Scheme

section ResidueFieldFromBase

variable (K : Type u) [Field K] (X : Scheme.{u}) [Scheme.Over X (Spec (.of K))]

/-- Canonical ring homomorphism `K →+* κ(x)` induced by `X ↘ Spec K` at `x : X`. -/
@[expose] noncomputable def residueFieldFromBase (x : X) : K →+* X.residueField x :=
  ((Spec.residueFieldIsoOfField ((X ↘ Spec (.of K)) x)).inv ≫
    (X ↘ Spec (.of K)).residueFieldMap x).hom

/-- Expresses `Scheme.residueFieldFromBase` via `Scheme.ΓSpecIso`, `appTop`, and
`Scheme.Γevaluation`. -/
theorem residueFieldFromBase_eq_Γevaluation (x : X) : X.residueFieldFromBase K x =
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫ X.Γevaluation x).hom := by
  rw [residueFieldFromBase, Hom.residueFieldIsoOfField_inv_residueFieldMap]

private theorem residueFieldFromBase_spec (x : Spec (.of K)) :
    (Spec (.of K)).residueFieldFromBase K x = (Spec.residueFieldIsoOfField x).inv.hom := by
  have hbase : (Spec (.of K) ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
    rw [specOverSpec_over]; exact Spec.map_id _
  rw [residueFieldFromBase_eq_Γevaluation, hbase, Hom.id_appTop, Category.id_comp,
    Spec.residueFieldIsoOfField_inv]

/-- Naturality of `Scheme.residueFieldFromBase` along a `K`-scheme morphism `φ : Y ⟶ X`. -/
theorem residueFieldFromBase_naturality {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of K))]
    (φ : Y ⟶ X) [Scheme.Hom.IsOver φ (Spec (.of K))] (y : Y) (c : K) :
    φ.residueFieldMap y (X.residueFieldFromBase K (φ y) c) = Y.residueFieldFromBase K y c := by
  have hhom : (Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
      X.Γevaluation (φ y) ≫ φ.residueFieldMap y =
      (Scheme.ΓSpecIso (.of K)).inv ≫ (Y ↘ Spec (.of K)).appTop ≫ Y.Γevaluation y := by
    rw [Γevaluation_naturality, ← Category.assoc (X ↘ Spec (.of K)).appTop, ← Hom.comp_appTop,
      CategoryTheory.comp_over φ (Spec (.of K))]
  simpa only [residueFieldFromBase_eq_Γevaluation, CommRingCat.hom_comp, RingHom.comp_apply,
    ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom hhom c

end ResidueFieldFromBase

section BerkovichAnalytificationDef

variable (K : Type u) [NormedField K]

/-- The Berkovich analytification `X^{\mathrm{an}}` of a `K`-scheme `X`: pairs `(x, |·|_x)` of a
scheme point and an ultrametric multiplicative seminorm on `κ(x)` extending `‖·‖` on `K`. -/
structure BerkovichAnalytification (X : Scheme.{u}) [Scheme.Over X (Spec (.of K))] where
  /-- The underlying scheme point `x ∈ X`. -/
  point : X
  /-- The multiplicative seminorm on the residue field `κ(x)`. -/
  seminorm : MulRingSeminorm (X.residueField point)
  /-- Strong triangle inequality on `κ(x)`. -/
  isUltrametric : seminorm.IsUltrametric
  /-- Compatibility with the norm on the base field `K`. -/
  extends_norm : ∀ c : K, seminorm (X.residueFieldFromBase K point c) = ‖c‖

variable {K} {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]

/-- Extensionality for `BerkovichAnalytification`: two points coincide if they have the same
underlying scheme point and agree as seminorms after identifying residue fields. -/
@[ext (iff := false)]
theorem BerkovichAnalytification.ext {p q : X.BerkovichAnalytification K}
    (hpt : p.point = q.point) (hsn : ∀ a : X.residueField p.point,
      p.seminorm a = q.seminorm ((X.residueFieldCongr hpt).hom a)) : p = q := by
  rcases p with ⟨xp, sp, _, _⟩; rcases q with ⟨xq, sq, _, _⟩
  dsimp only at hpt hsn; subst hpt; congr; ext a; simpa using hsn a

/-- On the residue field `κ(p.point)`, `p.seminorm a` is strictly positive if and only if
`a ≠ 0`. -/
theorem BerkovichAnalytification.seminorm_pos_iff (p : X.BerkovichAnalytification K)
    {a : X.residueField p.point} : 0 < p.seminorm a ↔ a ≠ 0 := by
  refine ⟨fun hpos h0 ↦ lt_irrefl (0 : ℝ) (by rwa [h0, map_zero] at hpos), fun hne ↦ ?_⟩
  have hmul : p.seminorm a * p.seminorm a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hne, map_one]
  exact lt_of_le_of_ne (apply_nonneg p.seminorm a) (left_ne_zero_of_mul_eq_one hmul).symm

/-- On the residue field `κ(p.point)`, `p.seminorm a` vanishes if and only if `a = 0`. -/
theorem BerkovichAnalytification.seminorm_eq_zero_iff
    (p : X.BerkovichAnalytification K) {a : X.residueField p.point} : p.seminorm a = 0 ↔ a = 0 :=
  ⟨fun h0 ↦ by by_contra hne; exact (p.seminorm_pos_iff.mpr hne).ne' h0,
    fun h ↦ h ▸ map_zero p.seminorm⟩

variable (X K) in
/-- Evaluation seminorm `|f|(p)` of `f ∈ Γ(X, U)` at `p`, totalized to `0` off `U`. -/
@[expose] noncomputable def evalNorm (U : X.Opens) (f : Γ(X, U))
    (p : X.BerkovichAnalytification K) : ℝ := by
  classical exact if h : p.point ∈ U then p.seminorm (X.evaluation U p.point h f) else 0

/-- When `p.point ∈ U`, `X.evalNorm K U f p` evaluates `p.seminorm` at the residue-field image
of `f`. -/
@[simp, grind =] theorem evalNorm_of_mem {U : X.Opens} (f : Γ(X, U))
    {p : X.BerkovichAnalytification K} (hp : p.point ∈ U) :
    X.evalNorm K U f p = p.seminorm (X.evaluation U p.point hp f) := by
  classical simp [evalNorm, hp]

/-- When `p.point ∉ U`, the totalized evaluation seminorm `X.evalNorm K U f p` vanishes. -/
@[simp, grind =] theorem evalNorm_of_notMem {U : X.Opens} (f : Γ(X, U))
    {p : X.BerkovichAnalytification K} (hp : p.point ∉ U) :
    X.evalNorm K U f p = 0 := by classical simp [evalNorm, hp]

/-- The evaluation seminorm `X.evalNorm K U f p` is always nonnegative. -/
theorem evalNorm_nonneg (U : X.Opens) (f : Γ(X, U)) (p : X.BerkovichAnalytification K) :
    0 ≤ X.evalNorm K U f p := by
  by_cases hp : p.point ∈ U
  · rw [evalNorm_of_mem f hp]; exact apply_nonneg p.seminorm _
  · rw [evalNorm_of_notMem f hp]

/-- The evaluation seminorm of the zero section on `U` vanishes at every point. -/
@[simp, grind =] theorem evalNorm_zero (U : X.Opens) (p : X.BerkovichAnalytification K) :
    X.evalNorm K U 0 p = 0 := by by_cases hp : p.point ∈ U <;> simp [hp]

/-- The evaluation seminorm of `1 ∈ Γ(X, U)` equals `1` at every point lying over `U`. -/
theorem evalNorm_one {U : X.Opens} {p : X.BerkovichAnalytification K} (hp : p.point ∈ U) :
    X.evalNorm K U 1 p = 1 := by rw [evalNorm_of_mem 1 hp, map_one, map_one]

/-- The evaluation seminorm on `Γ(X, U)` is multiplicative in the section. -/
theorem evalNorm_mul (U : X.Opens) (f g : Γ(X, U)) (p : X.BerkovichAnalytification K) :
    X.evalNorm K U (f * g) p = X.evalNorm K U f p * X.evalNorm K U g p := by
  by_cases hp : p.point ∈ U <;> simp [hp]

/-- The evaluation seminorm on `Γ(X, U)` satisfies the strong triangle inequality in the section. -/
theorem evalNorm_add_le_max (U : X.Opens) (f g : Γ(X, U)) (p : X.BerkovichAnalytification K) :
    X.evalNorm K U (f + g) p ≤ max (X.evalNorm K U f p) (X.evalNorm K U g p) := by
  by_cases hp : p.point ∈ U
  · simpa only [evalNorm_of_mem _ hp, map_add] using p.isUltrametric _ _
  · simp [hp]

/-- Compatibility of `evalNorm` with presheaf restriction along an inclusion `V ≤ U` at points
lying over `V`. -/
theorem evalNorm_res {U V : X.Opens} (h : V ≤ U) (f : Γ(X, U))
    {p : X.BerkovichAnalytification K} (hp : p.point ∈ V) :
    X.evalNorm K V (X.presheaf.map (homOfLE h).op f) p = X.evalNorm K U f p := by
  rw [evalNorm_of_mem _ hp, evalNorm_of_mem _ (h hp)]
  congr 1; simp only [evaluation, CommRingCat.hom_comp, RingHom.comp_apply]
  congr 1; exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE h) p.point hp f

/-- For `f ∈ Γ(X, U)`, `0 < X.evalNorm K U f p` if and only if `p.point` lies in
`X.basicOpen f`. -/
theorem evalNorm_pos_iff {U : X.Opens} (f : Γ(X, U)) (p : X.BerkovichAnalytification K) :
    0 < X.evalNorm K U f p ↔ p.point ∈ X.basicOpen f := by
  by_cases hp : p.point ∈ U
  · rw [evalNorm_of_mem f hp, p.seminorm_pos_iff, X.evaluation_ne_zero_iff_mem_basicOpen]
  · exact ⟨fun hpos ↦ absurd (evalNorm_of_notMem f hp ▸ hpos) (lt_irrefl 0),
      fun hmem ↦ absurd (X.basicOpen_le f hmem) hp⟩

/-- At any point lying over `X.basicOpen f`, the evaluation seminorm `X.evalNorm K U f p` is
strictly positive. -/
theorem evalNorm_pos_of_mem_basicOpen {U : X.Opens} (f : Γ(X, U))
    {p : X.BerkovichAnalytification K} (hp : p.point ∈ X.basicOpen f) :
    0 < X.evalNorm K U f p := (evalNorm_pos_iff f p).mpr hp

/-- At any point not lying over `X.basicOpen f`, the evaluation seminorm `X.evalNorm K U f p`
vanishes. -/
theorem evalNorm_eq_zero_of_notMem_basicOpen {U : X.Opens} (f : Γ(X, U))
    {p : X.BerkovichAnalytification K} (hp : p.point ∉ X.basicOpen f) :
    X.evalNorm K U f p = 0 :=
  le_antisymm (not_lt.mp fun hpos ↦ hp ((evalNorm_pos_iff f p).mp hpos)) (evalNorm_nonneg U f p)

/-! #### Gel'fand Topology, Borel Structure, and Covariant Functoriality -/

variable (K X) in
/-- Subbasis for the Berkovich (Gel'fand) topology on `X.BerkovichAnalytification K`. -/
@[expose] def berkovichSubbasis : Set (Set (X.BerkovichAnalytification K)) :=
  {S | (∃ U : X.Opens, S = {p | p.point ∈ U}) ∨
    ∃ (U : X.Opens) (f : Γ(X, U)) (W : Set ℝ), IsOpen W ∧
      S = {p | p.point ∈ U ∧ X.evalNorm K U f p ∈ W}}

/-- Gel'fand topology on `X.BerkovichAnalytification K` generated by `berkovichSubbasis`. -/
instance BerkovichAnalytification.instTopologicalSpace :
    TopologicalSpace (X.BerkovichAnalytification K) :=
  TopologicalSpace.generateFrom (berkovichSubbasis K X)

/-- For every open `U : X.Opens`, the locus of points in `X.BerkovichAnalytification K` lying
over `U` is open. -/
theorem BerkovichAnalytification.isOpen_preimage_point (U : X.Opens) :
    IsOpen {p : X.BerkovichAnalytification K | p.point ∈ U} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨U, rfl⟩)

/-- The forgetful projection `p ↦ p.point` from `X.BerkovichAnalytification K` to `X` is
continuous. -/
@[continuity, fun_prop] theorem BerkovichAnalytification.continuous_point :
    Continuous (fun p : X.BerkovichAnalytification K ↦ p.point) :=
  continuous_def.mpr fun s hs ↦ isOpen_preimage_point ⟨s, hs⟩

/-- For `f ∈ Γ(X, U)`, the evaluation seminorm `X.evalNorm K U f` is continuous on the open locus
lying over `U`. -/
theorem continuousOn_evalNorm (U : X.Opens) (f : Γ(X, U)) :
    ContinuousOn (X.evalNorm K U f) {p : X.BerkovichAnalytification K | p.point ∈ U} :=
  (continuousOn_open_iff (BerkovichAnalytification.isOpen_preimage_point U)).mpr fun W hW ↦
    TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨U, f, W, hW, rfl⟩)

/-- For a global section `f : Γ(X, ⊤)`, the evaluation seminorm `X.evalNorm K ⊤ f` is globally
continuous. -/
@[continuity, fun_prop] theorem continuous_evalNorm_top (f : Γ(X, ⊤)) :
    Continuous (X.evalNorm K ⊤ f) := continuousOn_univ.mp (continuousOn_evalNorm ⊤ f)

/-- Universal continuity criterion for maps into `X.BerkovichAnalytification K`. -/
theorem BerkovichAnalytification.continuous_iff {T : Type*} [TopologicalSpace T]
    {g : T → X.BerkovichAnalytification K} :
    Continuous g ↔ Continuous (fun t ↦ (g t).point) ∧ ∀ (U : X.Opens) (f : Γ(X, U)),
      ContinuousOn (fun t ↦ X.evalNorm K U f (g t)) {t | (g t).point ∈ U} := by
  refine ⟨fun hg ↦ ⟨continuous_point.comp hg, fun U f ↦
    (continuousOn_evalNorm U f).comp hg.continuousOn (fun _ ht ↦ ht)⟩, fun ⟨hpt, heval⟩ ↦ ?_⟩
  rw [continuous_generateFrom_iff]; rintro S (⟨U, rfl⟩ | ⟨U, f, W, hW, rfl⟩)
  · exact hpt.isOpen_preimage U.1 U.2
  · exact (continuousOn_open_iff (hpt.isOpen_preimage U.1 U.2)).mp (heval U f) W hW

/-- Canonical Borel measurable space on `X.BerkovichAnalytification K`. -/
instance BerkovichAnalytification.instMeasurableSpace :
    MeasurableSpace (X.BerkovichAnalytification K) := borel _

/-- `X.BerkovichAnalytification K` carries its Borel measurable structure. -/
instance BerkovichAnalytification.instBorelSpace :
    BorelSpace (X.BerkovichAnalytification K) := ⟨rfl⟩

end BerkovichAnalytificationDef

/-- The continuous analytification map `φ^{\mathrm{an}} : C(Y^{\mathrm{an}}, X^{\mathrm{an}})`. -/
@[expose] noncomputable def Hom.berkovichMap {X Y : Scheme.{u}} (φ : Y ⟶ X) (K : Type u)
    [NormedField K] [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Hom.IsOver φ (Spec (.of K))] :
    C(Y.BerkovichAnalytification K, X.BerkovichAnalytification K) where
  toFun p :=
    { point := φ p.point
      seminorm := p.seminorm.comp (φ.residueFieldMap p.point).hom
      isUltrametric := p.isUltrametric.comp (φ.residueFieldMap p.point).hom
      extends_norm := fun c ↦ by
        change p.seminorm (φ.residueFieldMap p.point (X.residueFieldFromBase K (φ p.point) c)) = _
        rw [residueFieldFromBase_naturality, p.extends_norm] }
  continuous_toFun := BerkovichAnalytification.continuous_iff.mpr
    ⟨φ.continuous.comp BerkovichAnalytification.continuous_point, fun U f ↦ by
      have heq : (fun p : Y.BerkovichAnalytification K ↦ X.evalNorm K U f
          ⟨φ p.point, p.seminorm.comp (φ.residueFieldMap p.point).hom,
            p.isUltrametric.comp _, fun c ↦ by
              change p.seminorm (φ.residueFieldMap p.point
                (X.residueFieldFromBase K (φ p.point) c)) = _
              rw [residueFieldFromBase_naturality, p.extends_norm]⟩) =
          Y.evalNorm K (φ ⁻¹ᵁ U) (φ.app U f) := by
        funext p; by_cases hp : φ p.point ∈ U
        · rw [evalNorm_of_mem f hp, evalNorm_of_mem (φ.app U f) (show p.point ∈ φ ⁻¹ᵁ U from hp)]
          change p.seminorm (φ.residueFieldMap p.point (X.evaluation U (φ p.point) hp f)) = _
          rw [evaluation_naturality_apply]
        · exact (evalNorm_of_notMem f hp).trans (evalNorm_of_notMem (φ.app U f) hp).symm
      rw [heq]; exact Y.continuousOn_evalNorm (φ ⁻¹ᵁ U) (φ.app U f)⟩

section BerkovichMapAPI

variable {K : Type u} [NormedField K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]

/-- The underlying scheme point of `φ.berkovichMap K p` is `φ p.point`. -/
@[simp, grind =] theorem Hom.berkovichMap_point {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of K))]
    (φ : Y ⟶ X) [Scheme.Hom.IsOver φ (Spec (.of K))] (p : Y.BerkovichAnalytification K) :
    (φ.berkovichMap K p).point = φ p.point := rfl

/-- Evaluating a regular function at `φ^{\mathrm{an}}(p)` equals evaluating its pullback at `p`. -/
@[simp, grind =] theorem evalNorm_berkovichMap {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of K))]
    (φ : Y ⟶ X) [Scheme.Hom.IsOver φ (Spec (.of K))] (U : X.Opens) (f : Γ(X, U))
    (p : Y.BerkovichAnalytification K) :
    X.evalNorm K U f (φ.berkovichMap K p) = Y.evalNorm K (φ ⁻¹ᵁ U) (φ.app U f) p := by
  by_cases hp : φ p.point ∈ U
  · rw [evalNorm_of_mem f hp, evalNorm_of_mem (φ.app U f) (show p.point ∈ φ ⁻¹ᵁ U from hp)]
    change p.seminorm (φ.residueFieldMap p.point (X.evaluation U (φ p.point) hp f)) = _
    rw [evaluation_naturality_apply]
  · exact (evalNorm_of_notMem f hp).trans (evalNorm_of_notMem (φ.app U f) hp).symm

/-- Functoriality of `Hom.berkovichMap` on identity morphisms. -/
@[simp, grind =] theorem Hom.berkovichMap_id :
    Hom.berkovichMap (𝟙 X) K = ContinuousMap.id (X.BerkovichAnalytification K) := by
  ext p
  · rfl
  · change p.seminorm (Hom.residueFieldMap (𝟙 X) p.point _) = p.seminorm _; simp; rfl

/-- Functoriality of `Hom.berkovichMap` on compositions of `K`-morphisms. -/
theorem Hom.berkovichMap_comp {Y Z : Scheme.{u}} [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over Z (Spec (.of K))] (ψ : Z ⟶ Y) (φ : Y ⟶ X)
    [Scheme.Hom.IsOver ψ (Spec (.of K))] [Scheme.Hom.IsOver φ (Spec (.of K))] :
    (ψ ≫ φ).berkovichMap K = (φ.berkovichMap K).comp (ψ.berkovichMap K) := by
  ext p
  · rfl
  · change p.seminorm (Hom.residueFieldMap (ψ ≫ φ) p.point _) =
      p.seminorm (Hom.residueFieldMap ψ p.point (Hom.residueFieldMap φ (ψ p.point) _))
    simp; rfl

end BerkovichMapAPI

/-! #### Base Case (under standard Lean axioms) (`Spec K`) and Non-Compactness Witness (`𝔸¹_K`) -/

section SpecAndAffineLine

/-- The Berkovich analytification of `Spec K` over an ultrametric normed field `K` is unique. -/
noncomputable instance BerkovichAnalytification.instUniqueSpec (K : Type u)
    [NormedField K] [IsUltrametricDist K] :
    Unique ((Spec (.of K)).BerkovichAnalytification K) where
  default :=
    let baseNorm : MulRingSeminorm K :=
      { toFun := norm, map_zero' := norm_zero, add_le' := norm_add_le, neg' := norm_neg,
        map_one' := norm_one, map_mul' := norm_mul }
    { point := default
      seminorm := baseNorm.comp (Spec.residueFieldIsoOfField (default : Spec (.of K))).hom.hom
      isUltrametric := MulRingSeminorm.IsUltrametric.comp
        (fun x y ↦ IsUltrametricDist.norm_add_le_max x y) _
      extends_norm := fun c ↦ by
        rw [residueFieldFromBase_spec]
        change ‖((Spec.residueFieldIsoOfField (default : Spec (.of K))).inv ≫
          (Spec.residueFieldIsoOfField (default : Spec (.of K))).hom) c‖ = ‖c‖
        rw [Iso.inv_hom_id]; rfl }
  uniq p := by
    rcases p with ⟨xp, sp, _, hep⟩
    obtain rfl : xp = (default : Spec (.of K)) := Subsingleton.elim _ _
    refine BerkovichAnalytification.ext rfl fun a ↦ ?_
    let c : K := (Spec.residueFieldIsoOfField (default : Spec (.of K))).hom a
    have ha : (Spec (.of K)).residueFieldFromBase K default c = a := by
      rw [residueFieldFromBase_spec]
      exact ConcreteCategory.congr_hom
        (Spec.residueFieldIsoOfField (default : Spec (.of K))).hom_inv_id a
    calc sp a = sp ((Spec (.of K)).residueFieldFromBase K default c) := by rw [ha]
      _ = ‖c‖ := hep c
      _ = ‖(Spec.residueFieldIsoOfField (default : Spec (.of K))).hom
            ((Spec (.of K)).residueFieldCongr rfl |>.hom a)‖ := by simp [c]

/-- The Berkovich analytification of `Spec K` is compact. -/
instance BerkovichAnalytification.instCompactSpaceSpec (K : Type u) [NormedField K]
    [IsUltrametricDist K] :
    CompactSpace ((Spec (.of K)).BerkovichAnalytification K) := inferInstance

/-- The Berkovich analytification of `Spec K` is Hausdorff. -/
instance BerkovichAnalytification.instT2SpaceSpec (K : Type u) [NormedField K]
    [IsUltrametricDist K] :
    T2Space ((Spec (.of K)).BerkovichAnalytification K) := inferInstance

/-- Sharpness witness for properness: over any nontrivially valued ultrametric field `K`,
the Berkovich analytification of `𝔸¹_K = Spec K[X]` is not compact. -/
theorem not_compactSpace_berkovichAnalytification_affineLine (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] :
    let _ : Scheme.Over (Spec (.of (Polynomial K))) (Spec (.of K)) :=
      ⟨Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))⟩
    ¬ CompactSpace ((Spec (.of (Polynomial K))).BerkovichAnalytification K) := by
  intro overAff hcomp
  let _ : Scheme.Over (Spec (.of (Polynomial K))) (Spec (.of K)) := overAff
  let X_aff : Scheme.{u} := Spec (.of (Polynomial K))
  let xSec : Γ(X_aff, ⊤) := (Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image
    (X_aff.continuous_evalNorm_top (K := K) xSec).continuousOn
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hc
  let ev : Polynomial K →+* K := Polynomial.evalRingHom (c ^ n)
  let φ : Spec (.of K) ⟶ X_aff := Spec.map (CommRingCat.ofHom ev)
  have hφ : Scheme.Hom.IsOver φ (Spec (.of K)) := ⟨by
    rw [specOverSpec_over]
    change Spec.map (CommRingCat.ofHom ev) ≫
      Spec.map (CommRingCat.ofHom Polynomial.C) =
      Spec.map (CommRingCat.ofHom (algebraMap K K))
    rw [← Spec.map_comp]; congr 1; ext a; simp [ev]⟩
  have hev : X_aff.evalNorm K ⊤ xSec (φ.berkovichMap K default) = ‖c ^ n‖ := by
    rw [evalNorm_of_mem xSec (Opens.mem_top _)]
    change (default : (Spec (.of K)).BerkovichAnalytification K).seminorm
      (φ.residueFieldMap default (X_aff.Γevaluation (φ default) xSec)) = ‖c ^ n‖
    have happ : φ.appTop xSec = (Scheme.ΓSpecIso (.of K)).inv (c ^ n) := by
      simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
        Polynomial.coe_evalRingHom, Polynomial.eval_X, ev] using
        (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ev))
          Polynomial.X).symm
    rw [Γevaluation_naturality_apply, happ,
      show (Spec (.of K)).Γevaluation default ((Scheme.ΓSpecIso (.of K)).inv (c ^ n)) =
        (Spec (.of K)).residueFieldFromBase K default (c ^ n) from by
          rw [residueFieldFromBase_spec, Spec.residueFieldIsoOfField_inv]; rfl]
    exact (default : (Spec (.of K)).BerkovichAnalytification K).extends_norm (c ^ n)
  exact hn.not_ge (norm_pow c n ▸ hev ▸ hM ⟨φ.berkovichMap K default, Set.mem_univ _, rfl⟩)

end SpecAndAffineLine

end AlgebraicGeometry.Scheme

/-! ### Part 3: Continuous Integration and Discrete Chambert--Loir Measures -/

namespace MeasureTheory

open VectorMeasure
variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]

private lemma integrable_continuous_of_isFinite [CompactSpace α] [OpensMeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : C(α, ℝ)) : Integrable f μ :=
  Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)

private lemma integrable_continuousMap_signedMeasure [CompactSpace α] [OpensMeasurableSpace α]
    (μ : SignedMeasure α) (f : C(α, ℝ)) : μ.Integrable f := by
  have : IsFiniteMeasure μ.variation := μ.totalVariation_eq_variation ▸ inferInstance
  exact integrable_continuous_of_isFinite μ.variation f

section SignedIntegral

variable (μ ν : SignedMeasure α) (f g : C(α, ℝ))

/-- Integration `∫ f dμ` of `f : C(α, ℝ)` against a real `SignedMeasure α`. -/
@[expose] noncomputable def SignedMeasure.integralContinuous : ℝ := ∫ᵛ x, f x ∂<•μ

/-- Definitional expansion of `SignedMeasure.integralContinuous`. -/
theorem SignedMeasure.integralContinuous_def :
    μ.integralContinuous f = ∫ᵛ x, f x ∂<•μ := rfl

/-- Integrating any continuous function against the zero signed measure yields `0`. -/
@[simp] theorem SignedMeasure.integralContinuous_zero_measure :
    (0 : SignedMeasure α).integralContinuous f = 0 := by
  simp [SignedMeasure.integralContinuous_def]

/-- Integrating the zero continuous function against any signed measure yields `0`. -/
@[simp] theorem SignedMeasure.integralContinuous_zero_fun : μ.integralContinuous 0 = 0 := by
  simp [SignedMeasure.integralContinuous_def]

/-- Scalar linearity of `SignedMeasure.integralContinuous` in the signed measure. -/
theorem SignedMeasure.integralContinuous_smul_measure (c : ℝ) :
    (c • μ).integralContinuous f = c * μ.integralContinuous f := by
  simp [SignedMeasure.integralContinuous_def, VectorMeasure.integral_smul_vectorMeasure]

/-- Scalar linearity of `SignedMeasure.integralContinuous` in the continuous integrand. -/
theorem SignedMeasure.integralContinuous_smul_right (c : ℝ) :
    μ.integralContinuous (c • f) = c * μ.integralContinuous f := by
  simp only [SignedMeasure.integralContinuous_def, ContinuousMap.smul_apply]
  rw [VectorMeasure.integral_fun_smul, smul_eq_mul]

/-- Additivity of `SignedMeasure.integralContinuous` in the continuous integrand on a compact
space with measurable open sets. -/
theorem SignedMeasure.integralContinuous_add_right [CompactSpace α] [OpensMeasurableSpace α] :
    μ.integralContinuous (f + g) = μ.integralContinuous f + μ.integralContinuous g :=
  VectorMeasure.integral_fun_add (integrable_continuousMap_signedMeasure μ f)
    (integrable_continuousMap_signedMeasure μ g)

/-- Subtractivity of `SignedMeasure.integralContinuous` in the continuous integrand on a compact
space with measurable open sets. -/
theorem SignedMeasure.integralContinuous_sub_right [CompactSpace α] [OpensMeasurableSpace α] :
    μ.integralContinuous (f - g) = μ.integralContinuous f - μ.integralContinuous g :=
  VectorMeasure.integral_fun_sub (integrable_continuousMap_signedMeasure μ f)
    (integrable_continuousMap_signedMeasure μ g)

/-- Additivity of `SignedMeasure.integralContinuous` in the signed measure on a compact space
with measurable open sets. -/
theorem SignedMeasure.integralContinuous_add_measure [CompactSpace α] [OpensMeasurableSpace α] :
    (μ + ν).integralContinuous f = μ.integralContinuous f + ν.integralContinuous f :=
  VectorMeasure.integral_add_vectorMeasure (integrable_continuousMap_signedMeasure μ f)
    (integrable_continuousMap_signedMeasure ν f)

/-- Integrating a constant continuous function `c` against `μ` yields `c * μ Set.univ`. -/
theorem SignedMeasure.integralContinuous_const (c : ℝ) :
    μ.integralContinuous (ContinuousMap.const α c) = c * μ Set.univ := by
  have : IsFiniteMeasure μ.variation := μ.totalVariation_eq_variation ▸ inferInstance
  simp [SignedMeasure.integralContinuous_def, mul_comm]

/-- Total-variation bound `|∫ f dμ| ≤ ‖f‖ * |μ|(α)` on a compact space. -/
theorem SignedMeasure.abs_integralContinuous_le [CompactSpace α] :
    |μ.integralContinuous f| ≤ ‖f‖ * μ.variation.real Set.univ := by
  have : IsFiniteMeasure μ.variation := μ.totalVariation_eq_variation ▸ inferInstance
  rw [← Real.norm_eq_abs, SignedMeasure.integralContinuous_def]
  refine (VectorMeasure.norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)).trans ?_
  have hB : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
      simpa only [one_mul] using ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
        fun b ↦ by simp [mul_comm]
  have hvar : 0 ≤ μ.variation.real Set.univ := ENNReal.toReal_nonneg
  nlinarith [mul_le_mul_of_nonneg_left hB (norm_nonneg f)]

end SignedIntegral

section FiniteIntegral

variable (μ ν : FiniteMeasure α) (f g : C(α, ℝ))

/-- Integration `∫ f dμ` of `f : C(α, ℝ)` against a `FiniteMeasure α`. -/
@[expose] noncomputable def FiniteMeasure.integralContinuous : ℝ := ∫ x, f x ∂(μ : Measure α)

/-- Definitional expansion of `FiniteMeasure.integralContinuous`. -/
theorem FiniteMeasure.integralContinuous_def :
    μ.integralContinuous f = ∫ x, f x ∂(μ : Measure α) := rfl

/-- Integrating any continuous function against the zero finite measure yields `0`. -/
@[simp] theorem FiniteMeasure.integralContinuous_zero_measure :
    (0 : FiniteMeasure α).integralContinuous f = 0 := by
  simp [FiniteMeasure.integralContinuous_def]

/-- Integrating the zero continuous function against any finite measure yields `0`. -/
@[simp] theorem FiniteMeasure.integralContinuous_zero_fun : μ.integralContinuous 0 = 0 := by
  simp [FiniteMeasure.integralContinuous_def]

/-- Scalar linearity of `FiniteMeasure.integralContinuous` in the continuous integrand. -/
theorem FiniteMeasure.integralContinuous_smul_right (c : ℝ) :
    μ.integralContinuous (c • f) = c * μ.integralContinuous f := by
  simpa only [FiniteMeasure.integralContinuous_def, ContinuousMap.smul_apply, smul_eq_mul]
    using MeasureTheory.integral_const_mul c (fun x ↦ f x)

/-- `ℝ≥0`-scalar linearity of `FiniteMeasure.integralContinuous` in the finite measure. -/
theorem FiniteMeasure.integralContinuous_smul_measure (c : ℝ≥0) :
    (c • μ).integralContinuous f = (c : ℝ) * μ.integralContinuous f := by
  simp only [FiniteMeasure.integralContinuous_def, FiniteMeasure.toMeasure_smul,
    MeasureTheory.integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

/-- Additivity of `FiniteMeasure.integralContinuous` in the continuous integrand on a compact
space with measurable open sets. -/
theorem FiniteMeasure.integralContinuous_add_right [CompactSpace α] [OpensMeasurableSpace α] :
    μ.integralContinuous (f + g) = μ.integralContinuous f + μ.integralContinuous g :=
  MeasureTheory.integral_add (integrable_continuous_of_isFinite (μ : Measure α) f)
    (integrable_continuous_of_isFinite (μ : Measure α) g)

/-- Additivity of `FiniteMeasure.integralContinuous` in the finite measure on a compact space
with measurable open sets. -/
theorem FiniteMeasure.integralContinuous_add_measure [CompactSpace α] [OpensMeasurableSpace α] :
    (μ + ν).integralContinuous f = μ.integralContinuous f + ν.integralContinuous f :=
  MeasureTheory.integral_add_measure (integrable_continuous_of_isFinite (μ : Measure α) f)
    (integrable_continuous_of_isFinite (ν : Measure α) f)

/-- Integrating a constant continuous function `c` against `μ` yields `c * (μ Set.univ : ℝ)`. -/
theorem FiniteMeasure.integralContinuous_const (c : ℝ) :
    μ.integralContinuous (ContinuousMap.const α c) = c * (μ Set.univ : ℝ) := by
  simp [FiniteMeasure.integralContinuous_def, mul_comm]

/-- Integrating a pointwise nonnegative continuous function against a finite measure is
nonnegative. -/
theorem FiniteMeasure.integralContinuous_nonneg {f : C(α, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ μ.integralContinuous f := MeasureTheory.integral_nonneg hf

/-- Monotonicity of `FiniteMeasure.integralContinuous` for pointwise ordered continuous functions
on a compact space with measurable open sets. -/
theorem FiniteMeasure.integralContinuous_mono [CompactSpace α] [OpensMeasurableSpace α]
    {f g : C(α, ℝ)} (hfg : ∀ x, f x ≤ g x) : μ.integralContinuous f ≤ μ.integralContinuous g :=
  MeasureTheory.integral_mono (integrable_continuous_of_isFinite (μ : Measure α) f)
    (integrable_continuous_of_isFinite (μ : Measure α) g) hfg

/-- Total-mass bound `|∫ f dμ| ≤ ‖f‖ * μ(α)` on a compact space. -/
theorem FiniteMeasure.abs_integralContinuous_le [CompactSpace α] :
    |μ.integralContinuous f| ≤ ‖f‖ * (μ Set.univ : ℝ) := by
  rw [← Real.norm_eq_abs, FiniteMeasure.integralContinuous_def]
  simpa [mul_comm] using MeasureTheory.norm_integral_le_of_norm_le_const (μ := (μ : Measure α))
    (f := fun x ↦ f x) (C := ‖f‖) (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)

end FiniteIntegral

end MeasureTheory

namespace AlgebraicGeometry

section DiscreteChambertLoirMeasures

open MeasureTheory VectorMeasure
variable {α ι : Type*} [MeasurableSpace α] (s : Finset ι) (mult interDeg : ι → ℝ) (divPt : ι → α)

/-- Discrete Chambert--Loir signed measure `∑ i ∈ s, (b_i * d_i) δ_{x_i}`. -/
@[expose] noncomputable def discreteChambertLoirMeasure : SignedMeasure α :=
  ∑ i ∈ s, VectorMeasure.dirac (divPt i) (mult i * interDeg i)

/-- The discrete Chambert--Loir signed measure indexed by the empty finset is `0`. -/
@[simp, grind =] theorem discreteChambertLoirMeasure_empty :
    discreteChambertLoirMeasure (∅ : Finset ι) mult interDeg divPt = 0 := by
  simp [discreteChambertLoirMeasure]

/-- The discrete Chambert--Loir signed measure indexed by `{i}` is the weighted Dirac signed
measure at `divPt i`. -/
@[simp, grind =] theorem discreteChambertLoirMeasure_singleton (i : ι) :
    discreteChambertLoirMeasure {i} mult interDeg divPt =
      VectorMeasure.dirac (divPt i) (mult i * interDeg i) := by simp [discreteChambertLoirMeasure]

/-- Total signed mass of `discreteChambertLoirMeasure` on `Set.univ`. -/
@[simp, grind =] theorem discreteChambertLoirMeasure_univ :
    discreteChambertLoirMeasure s mult interDeg divPt Set.univ =
      ∑ i ∈ s, mult i * interDeg i := by simp [discreteChambertLoirMeasure]

/-- Additivity of `discreteChambertLoirMeasure` in the intersection-degree weights. -/
theorem discreteChambertLoirMeasure_add_interDeg (d₁ d₂ : ι → ℝ) :
    discreteChambertLoirMeasure s mult (d₁ + d₂) divPt =
      discreteChambertLoirMeasure s mult d₁ divPt +
        discreteChambertLoirMeasure s mult d₂ divPt := by
  ext A hA
  simp only [discreteChambertLoirMeasure, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add,
    Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : divPt i ∈ A <;> simp [VectorMeasure.dirac_apply_of_mem, hA, h, mul_add]

/-- Scalar homogeneity of `discreteChambertLoirMeasure` in the intersection-degree weights. -/
theorem discreteChambertLoirMeasure_smul_interDeg (c : ℝ) (d : ι → ℝ) :
    discreteChambertLoirMeasure s mult (c • d) divPt =
      c • discreteChambertLoirMeasure s mult d divPt := by
  ext A hA
  simp only [discreteChambertLoirMeasure, FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : divPt i ∈ A
  · simp [VectorMeasure.dirac_apply_of_mem hA h]; ring
  · simp [VectorMeasure.dirac_apply_of_notMem h]

/-- Discrete Chambert--Loir positive finite measure `∑ i ∈ s, max(0, b_i * d_i) δ_{x_i}`. -/
@[expose] noncomputable def discreteChambertLoirPositiveMeasure : FiniteMeasure α :=
  ⟨∑ i ∈ s, ENNReal.ofReal (mult i * interDeg i) • Measure.dirac (divPt i),
    ⟨by simp [ENNReal.sum_lt_top]⟩⟩

/-- The discrete Chambert--Loir positive finite measure indexed by the empty finset is `0`. -/
@[simp, grind =] theorem discreteChambertLoirPositiveMeasure_empty :
    discreteChambertLoirPositiveMeasure (∅ : Finset ι) mult interDeg divPt = 0 := by
  apply FiniteMeasure.toMeasure_injective; simp [discreteChambertLoirPositiveMeasure]

/-- The underlying measure of `discreteChambertLoirPositiveMeasure` on `{i}` is the weighted
Dirac measure at `divPt i`. -/
@[simp, grind =] theorem discreteChambertLoirPositiveMeasure_singleton (i : ι) :
    (discreteChambertLoirPositiveMeasure {i} mult interDeg divPt : Measure α) =
      ENNReal.ofReal (mult i * interDeg i) • Measure.dirac (divPt i) := by
  simp [discreteChambertLoirPositiveMeasure]

/-- Total mass of `discreteChambertLoirPositiveMeasure` on `Set.univ` as a real number. -/
@[simp, grind =] theorem discreteChambertLoirPositiveMeasure_univ :
    (discreteChambertLoirPositiveMeasure s mult interDeg divPt Set.univ : ℝ) =
      ∑ i ∈ s, max (mult i * interDeg i) 0 := by
  rw [← FiniteMeasure.measureReal_eq_coe_coeFn, Measure.real_def]
  simp [discreteChambertLoirPositiveMeasure,
    ENNReal.toReal_sum (fun i _ ↦ ENNReal.ofReal_ne_top), ENNReal.toReal_ofReal']

section CompactIntegral

variable [TopologicalSpace α] [CompactSpace α] [OpensMeasurableSpace α] [MeasurableSingletonClass α]

/-- Evaluation of `SignedMeasure.integralContinuous` against `discreteChambertLoirMeasure` as a
finite weighted sum. -/
@[simp] theorem integralContinuous_discreteChambertLoirMeasure (f : C(α, ℝ)) :
    (discreteChambertLoirMeasure s mult interDeg divPt).integralContinuous f =
      ∑ i ∈ s, mult i * interDeg i * f (divPt i) := by
  rw [SignedMeasure.integralContinuous_def, discreteChambertLoirMeasure,
    VectorMeasure.integral_finsetSum_vectorMeasure]
  · exact Finset.sum_congr rfl fun i _ ↦ by simp
  · intro i _; exact integrable_continuousMap_signedMeasure _ f

/-- Evaluation of `FiniteMeasure.integralContinuous` against `discreteChambertLoirPositiveMeasure`
as a finite weighted sum. -/
@[simp] theorem integralContinuous_discreteChambertLoirPositiveMeasure (f : C(α, ℝ)) :
    (discreteChambertLoirPositiveMeasure s mult interDeg divPt).integralContinuous f =
      ∑ i ∈ s, max (mult i * interDeg i) 0 * f (divPt i) := by
  rw [FiniteMeasure.integralContinuous_def]
  change ∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (mult i * interDeg i) • Measure.dirac (divPt i)) = _
  rw [MeasureTheory.integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
        ENNReal.toReal_ofReal', smul_eq_mul]
  · intro i _
    have : IsFiniteMeasure (ENNReal.ofReal (mult i * interDeg i) • Measure.dirac (divPt i)) :=
      ⟨by simp [ENNReal.ofReal_lt_top]⟩
    exact integrable_continuous_of_isFinite _ f

/-- When every weight `mult i * interDeg i` is nonnegative, integrating against
`discreteChambertLoirPositiveMeasure` drops the `max · 0` truncation. -/
theorem integralContinuous_discreteChambertLoirPositiveMeasure_of_nonneg
    (hnonneg : ∀ i ∈ s, 0 ≤ mult i * interDeg i) (f : C(α, ℝ)) :
    (discreteChambertLoirPositiveMeasure s mult interDeg divPt).integralContinuous f =
      ∑ i ∈ s, mult i * interDeg i * f (divPt i) := by
  rw [integralContinuous_discreteChambertLoirPositiveMeasure]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [max_eq_left (hnonneg i hi)]

/-- **Vertical-Divisor Integration Formula**: if `c i = φE (divPt i) * b i`, then integrating
`φE` against `discreteChambertLoirMeasure s b interDeg divPt` equals `∑ i ∈ s, c i * interDeg i`. -/
theorem integralContinuous_verticalDivisor_eq (b c : ι → ℝ) (φE : C(α, ℝ))
    (hmult : ∀ i ∈ s, c i = φE (divPt i) * b i) :
    (discreteChambertLoirMeasure s b interDeg divPt).integralContinuous φE =
      ∑ i ∈ s, c i * interDeg i := by
  rw [integralContinuous_discreteChambertLoirMeasure]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hmult i hi]; ring

end CompactIntegral

end DiscreteChambertLoirMeasures

end AlgebraicGeometry
