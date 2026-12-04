module

public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Examples
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.PantsGraph
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicEndpoint
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
import Mathlib.Topology.CompactOpen
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Covering.Quotient

/-!
# Closed Geodesics, Equivariant Lifts, and Annular Covers on Hyperbolic Surfaces

Establishes the closed-geodesic, covering-lift, and annular-cover infrastructure on
`HyperbolicSurface g hg` (`g ≥ 2`):
1. Closed geodesic parametrizations `closedGeodesicMap` and images `closedGeodesicSet`, with
   conjugacy/inverse/power invariance and simplicity/essentiality criteria.
2. Equivariant universal-cover lifts of loops and free homotopies on `HyperbolicSurface g hg`,
   bounded-distance Stolz-cone boundary endpoints, and explicit free homotopy to closed geodesics.
3. Explicit annular covers `AnnularCover` with covering map `annularCoverProj` and homeomorphism
   `annularCoverHomeo : AnnularCover g hg γ hγ hne ≃ₜ Circle × ℝ` sending the geodesic axis to
   the core circle `Circle × {0}`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Closed Geodesics on `HyperbolicSurface g hg` -/

section ClosedGeodesics

theorem circleExp2Pi_eq_iff {s t : ℝ} :
    Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) ↔ ∃ m : ℤ, s = t + m := by
  rw [Circle.exp_eq_exp]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩⟩
  · have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hmul : s * (2 * Real.pi) = (t + m) * (2 * Real.pi) := by linarith
    exact mul_right_cancel₀ h2pi hmul
  · rw [hm]; ring

/-- Integer-power translation of `geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)`. -/
theorem zpow_smul_geodesicLine_hyperbolicAxisFrame {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (n : ℤ) (s : ℝ) :
    (γ ^ n) • geodesicLine (hyperbolicAxisFrame g hg γ hγ hne) s =
      geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)
        (s + (n : ℝ) * hyperbolicTranslationLength g hg γ hγ hne) := by
  induction n using Int.induction_on generalizing s with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, zpow_one, mul_smul, smul_geodesicLine_hyperbolicAxisFrame, ih, Int.cast_add,
      Int.cast_one]
    congr 1; ring
  | pred k ih =>
    have hinv : γ⁻¹ • geodesicLine (hyperbolicAxisFrame g hg γ hγ hne) s =
        geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)
          (s - hyperbolicTranslationLength g hg γ hγ hne) :=
      inv_smul_eq_iff.mpr <| by
        rw [smul_geodesicLine_hyperbolicAxisFrame, sub_add_cancel]
    rw [zpow_sub, zpow_one, mul_smul, hinv, ih, Int.cast_sub, Int.cast_one]
    congr 1; ring

/-- Action of `γ ^ n` conjugated by `hyperbolicAxisFrame` on `ℍ` is scaling by `exp (n * ℓ)`. -/
theorem coe_conj_zpow_smul_hyperbolicAxisFrame {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (n : ℤ) (z : ℍ) :
    (((((hyperbolicAxisFrame g hg γ hγ hne)⁻¹ * (γ ^ n) *
        hyperbolicAxisFrame g hg γ hγ hne) • z) : ℍ) : ℂ) =
      Real.exp ((n : ℝ) * hyperbolicTranslationLength g hg γ hγ hne) * (z : ℂ) := by
  set h := hyperbolicAxisFrame g hg γ hγ hne
  set ℓ := hyperbolicTranslationLength g hg γ hγ hne
  have h1 : h⁻¹ * γ * h = ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) := by
    have hconj := eq_conj_dilation_hyperbolicAxisFrame g hg γ hγ hne
    change γ = h * ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ at hconj
    rw [hconj]; group
  have hpow : h⁻¹ * (γ ^ n) * h = ((dilation ((n : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    have hconj : h⁻¹ * (γ ^ n) * h = (h⁻¹ * γ * h) ^ n := by
      have : (h⁻¹ * γ * h⁻¹⁻¹) ^ n = h⁻¹ * γ ^ n * h⁻¹⁻¹ := conj_zpow
      simpa [inv_inv] using this.symm
    rw [hconj, h1]
    clear hconj h1
    induction n using Int.induction_on with
    | zero => simp [Matrix.SpecialLinearGroup.dilation_zero]
    | succ k ih =>
      rw [zpow_add, zpow_one, ih, ← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.dilation_add]
      congr 2; push_cast; ring
    | pred k ih =>
      have hdinv : (((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ =
          ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        rw [inv_eq_iff_mul_eq_one, ← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.dilation_add,
          add_neg_cancel, Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one]
      rw [zpow_sub, zpow_one, ih, hdinv, ← QuotientGroup.mk_mul,
        ← Matrix.SpecialLinearGroup.dilation_add]
      congr 2; push_cast; ring
  rw [hpow, UpperHalfPlane.pslMk_smul, coe_dilation_smul]

/-- Descend a 1-periodic continuous map `F : ℝ → X` to `C(Circle, X)`. -/
def descendPeriodicCircle {X : Type*} [TopologicalSpace X] (F : ℝ → X) (hcont : Continuous F)
    (hper : ∀ t : ℝ, F (t + 1) = F t) : C(Circle, X) := by
  have hz : ∀ (m : ℤ) (t : ℝ), F (t + m) = F t := fun m ↦ by
    induction m using Int.induction_on with
    | zero => intro t; simp
    | succ k ih => intro t; rw [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih]
    | pred k ih =>
      intro t
      have h1 := hper (t + (-k : ℤ) - 1)
      rw [sub_add_cancel] at h1
      rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc, ← h1, ih]
  have hdesc : ∀ a b : ℝ, QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ)) a b →
      F a = F b := by
    intro a b hab
    rw [QuotientAddGroup.leftRel_apply] at hab
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hab
    have hba : b = a + (m : ℝ) := by
      have : -a + b = (m : ℝ) := by rw [zsmul_eq_mul, mul_one] at hm; exact hm.symm
      linarith
    rw [hba, hz]
  let g : AddCircle (1 : ℝ) → X := Quotient.lift F hdesc
  have hg : Continuous g := hcont.quotient_lift hdesc
  exact ⟨g ∘ (AddCircle.homeomorphCircle one_ne_zero).symm,
    hg.comp (AddCircle.homeomorphCircle one_ne_zero).symm.continuous⟩

@[simp] theorem descendPeriodicCircle_apply_exp {X : Type*} [TopologicalSpace X] (F : ℝ → X)
    (hcont : Continuous F) (hper : ∀ t : ℝ, F (t + 1) = F t) (t : ℝ) :
    descendPeriodicCircle F hcont hper (Circle.exp (2 * Real.pi * t)) = F t := by
  dsimp only [descendPeriodicCircle, ContinuousMap.coe_mk, Function.comp_apply]
  have h1 : (AddCircle.homeomorphCircle one_ne_zero).symm (Circle.exp (2 * Real.pi * t)) =
      (t : AddCircle (1 : ℝ)) := by
    simpa using AddCircle.homeomorphCircle_symm_exp one_ne_zero t
  rw [h1]; rfl

/-- Descend a 1-periodic continuous homotopy `H : I × ℝ → X` to `C(I × Circle, X)`. -/
def descendPeriodicHomotopy {X : Type*} [TopologicalSpace X] (H : I × ℝ → X) (hcont : Continuous H)
    (hper : ∀ (s : I) (t : ℝ), H (s, t + 1) = H (s, t)) : C(I × Circle, X) := by
  let q : ℝ → Circle := fun t ↦ Circle.exp (2 * Real.pi * t)
  have hq_quot : Topology.IsQuotientMap q := by
    have heq : q = (AddCircle.homeomorphCircle one_ne_zero) ∘
        (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) := by
      ext t; simp [q, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    rw [heq]
    exact (AddCircle.homeomorphCircle one_ne_zero).isQuotientMap.comp
      isQuotientMap_quotient_mk'
  let f : I × Circle → X := fun p ↦
    descendPeriodicCircle (fun t ↦ H (p.1, t))
      (hcont.comp (continuous_const.prodMk continuous_id)) (hper p.1) p.2
  have hf_cont : Continuous f := by
    refine hq_quot.continuous_lift_prod_right (g := f) ?_
    have heq : (fun p : I × ℝ ↦ f (p.1, q p.2)) = H := by
      ext ⟨s, t⟩; exact descendPeriodicCircle_apply_exp _ _ _ t
    rw [heq]; exact hcont
  exact ⟨f, hf_cont⟩

@[simp] theorem descendPeriodicHomotopy_apply_exp {X : Type*} [TopologicalSpace X] (H : I × ℝ → X)
    (hcont : Continuous H) (hper : ∀ (s : I) (t : ℝ), H (s, t + 1) = H (s, t)) (s : I) (t : ℝ) :
    descendPeriodicHomotopy H hcont hper (s, Circle.exp (2 * Real.pi * t)) = H (s, t) := by
  change descendPeriodicCircle (fun u ↦ H (s, u))
    (hcont.comp (continuous_const.prodMk continuous_id)) (hper s) (Circle.exp (2 * Real.pi * t)) =
    H (s, t)
  exact descendPeriodicCircle_apply_exp _ _ _ t

/-- Constant-speed closed geodesic map `Circle → HyperbolicSurface g hg` associated to a nontrivial
deck element `γ ∈ hyperbolicSurfaceGroup g hg`. -/
def closedGeodesicMap {g : ℕ} (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) : C(Circle, HyperbolicSurface g hg) :=
  descendPeriodicCircle
    (fun t ↦ hyperbolicSurfaceProj g hg
      (geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)
        (t * hyperbolicTranslationLength g hg γ hγ hne)))
    ((isCoveringMap_hyperbolicSurfaceProj g hg).continuous.comp
      ((isometry_geodesicLine _).continuous.comp (continuous_id.mul continuous_const)))
    (fun t ↦ by
      rw [add_mul, one_mul, ← smul_geodesicLine_hyperbolicAxisFrame g hg γ hγ hne]
      exact hyperbolicSurfaceProj_smul g hg ⟨γ, hγ⟩ _)

@[simp] theorem closedGeodesicMap_apply_exp {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (t : ℝ) :
    closedGeodesicMap hg γ hγ hne (Circle.exp (2 * Real.pi * t)) =
      hyperbolicSurfaceProj g hg
        (geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)
          (t * hyperbolicTranslationLength g hg γ hγ hne)) :=
  descendPeriodicCircle_apply_exp _ _ _ t

/-- The closed geodesic subset `p(L_γ) ⊆ HyperbolicSurface g hg` associated to a nontrivial
deck element `γ ∈ hyperbolicSurfaceGroup g hg`. -/
def closedGeodesicSet {g : ℕ} (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) : Set (HyperbolicSurface g hg) :=
  Set.range (closedGeodesicMap hg γ hγ hne)

@[simp] theorem closedGeodesicSet_eq_range {g : ℕ} (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    closedGeodesicSet hg γ hγ hne = Set.range (closedGeodesicMap hg γ hγ hne) := rfl

theorem closedGeodesicSet_eq_image_hyperbolicAxis {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    closedGeodesicSet hg γ hγ hne =
      hyperbolicSurfaceProj g hg '' hyperbolicAxis g hg γ hγ hne := by
  have hℓ : hyperbolicTranslationLength g hg γ hγ hne ≠ 0 :=
    (hyperbolicTranslationLength_pos g hg γ hγ hne).ne'
  ext x; constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have hθ : θ = 2 * Real.pi * (θ / (2 * Real.pi)) := by
      have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp [this]
    rw [hθ, closedGeodesicMap_apply_exp]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    refine ⟨Circle.exp (2 * Real.pi * (s / hyperbolicTranslationLength g hg γ hγ hne)), ?_⟩
    rw [closedGeodesicMap_apply_exp, div_mul_cancel₀ _ hℓ]

theorem closedGeodesicSet_conj {g : ℕ} (hg : 2 ≤ g) {γ k : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1)
    (hk : k ∈ hyperbolicSurfaceGroup g hg)
    (hconj : k * γ * k⁻¹ ∈ hyperbolicSurfaceGroup g hg) (hne' : k * γ * k⁻¹ ≠ 1) :
    closedGeodesicSet hg (k * γ * k⁻¹) hconj hne' = closedGeodesicSet hg γ hγ hne := by
  rw [closedGeodesicSet_eq_image_hyperbolicAxis, closedGeodesicSet_eq_image_hyperbolicAxis]
  have hax := smul_hyperbolicAxis_eq_conj hg hγ hne hk
  rw [← hax]
  ext x; simp only [Set.mem_image, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, (hyperbolicSurfaceProj_smul g hg ⟨k, hk⟩ z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨k • z, ⟨z, hz, rfl⟩, hyperbolicSurfaceProj_smul g hg ⟨k, hk⟩ z⟩

theorem closedGeodesicSet_zpow {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) {n : ℤ} (hn : n ≠ 0)
    (hγn : γ ^ n ∈ hyperbolicSurfaceGroup g hg) (hnen : γ ^ n ≠ 1) :
    closedGeodesicSet hg (γ ^ n) hγn hnen = closedGeodesicSet hg γ hγ hne := by
  rw [closedGeodesicSet_eq_image_hyperbolicAxis, closedGeodesicSet_eq_image_hyperbolicAxis,
    hyperbolicAxis_zpow hg hγ hne hn]

theorem closedGeodesicSet_inv {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1)
    (hγi : γ⁻¹ ∈ hyperbolicSurfaceGroup g hg) (hnei : γ⁻¹ ≠ 1) :
    closedGeodesicSet hg γ⁻¹ hγi hnei = closedGeodesicSet hg γ hγ hne := by
  have h1 : γ⁻¹ = γ ^ (-1 : ℤ) := (zpow_neg_one γ).symm
  have h2 := closedGeodesicSet_zpow hg hγ hne (by norm_num : (-1 : ℤ) ≠ 0)
    (h1 ▸ hγi) (h1 ▸ hnei)
  simpa [zpow_neg_one] using h2

/-- A primitive deck element whose axis is disjoint from all non-stabilizer deck translates yields
an injective closed geodesic parametrization `Circle → HyperbolicSurface g hg`. -/
theorem closedGeodesicMap_injective_of_axis_disjoint {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (hprim : IsPrimitiveHyp g hg γ)
    (hdisj : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne ∨
        Disjoint (δ • hyperbolicAxis g hg γ hγ hne) (hyperbolicAxis g hg γ hγ hne)) :
    Function.Injective (closedGeodesicMap hg γ hγ hne) := by
  intro u₁ u₂ hu
  obtain ⟨θ₁, rfl⟩ := Circle.exp_surjective u₁
  obtain ⟨θ₂, rfl⟩ := Circle.exp_surjective u₂
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  set t₁ := θ₁ / (2 * Real.pi); set t₂ := θ₂ / (2 * Real.pi)
  have hθ₁ : θ₁ = 2 * Real.pi * t₁ := by dsimp [t₁]; field_simp [h2pi]
  have hθ₂ : θ₂ = 2 * Real.pi * t₂ := by dsimp [t₂]; field_simp [h2pi]
  rw [hθ₁, hθ₂, closedGeodesicMap_apply_exp, closedGeodesicMap_apply_exp,
    hyperbolicSurfaceProj_eq_iff] at hu
  obtain ⟨⟨δ, hδ⟩, hδeq⟩ := hu
  set h := hyperbolicAxisFrame g hg γ hγ hne
  set ℓ := hyperbolicTranslationLength g hg γ hγ hne
  have hℓ : 0 < ℓ := hyperbolicTranslationLength_pos g hg γ hγ hne
  have hmem_inter : geodesicLine h (t₁ * ℓ) ∈
      (δ • hyperbolicAxis g hg γ hγ hne) ∩ hyperbolicAxis g hg γ hγ hne :=
    ⟨⟨geodesicLine h (t₂ * ℓ), ⟨t₂ * ℓ, rfl⟩, hδeq⟩, ⟨t₁ * ℓ, rfl⟩⟩
  have hstab : δ ∈ axisStabilizer g hg γ hγ hne :=
    ⟨hδ, (hdisj δ hδ).resolve_right (Set.not_disjoint_iff.mpr ⟨_, hmem_inter.1, hmem_inter.2⟩)⟩
  obtain ⟨γ₀, hγ₀prim, hγ₀gen, _⟩ := exists_primitive_generator_axisStabilizer hg hγ hne
  have hγ₀_mem : γ₀ ∈ axisStabilizer g hg γ hγ hne := by
    rw [hγ₀gen]; exact Subgroup.mem_zpowers γ₀
  have hγ₀_ax : hyperbolicAxis g hg γ₀ hγ₀prim.1 hγ₀prim.2.1 = hyperbolicAxis g hg γ hγ hne :=
    (hyperbolicAxis_eq_of_smul_eq hg hγ₀prim.1 hγ₀prim.2.1 hγ₀_mem.2).symm
  have hγ_eq : γ = γ₀ ∨ γ = γ₀⁻¹ :=
    eq_or_eq_inv_of_isPrimitiveHyp_of_axis_eq hg hγ₀prim hprim hγ₀_ax
  have hδ_pow : δ ∈ Subgroup.zpowers γ := by
    rw [hγ₀gen] at hstab
    rcases hγ_eq with h1 | h1
    · rw [h1]; exact hstab
    · rw [h1, Subgroup.zpowers_inv]; exact hstab
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hδ_pow
  change (γ ^ m) • geodesicLine h (t₂ * ℓ) = geodesicLine h (t₁ * ℓ) at hδeq
  rw [zpow_smul_geodesicLine_hyperbolicAxisFrame hg hγ hne m (t₂ * ℓ)] at hδeq
  have hlin : t₂ * ℓ + (m : ℝ) * ℓ = t₁ * ℓ := geodesicLine_injective h hδeq
  have ht : t₁ = t₂ + m := mul_right_cancel₀ hℓ.ne' (by linarith)
  rw [hθ₁, hθ₂, circleExp2Pi_eq_iff]; exact ⟨m, ht⟩

theorem isSimpleClosedCurve_closedGeodesicSet_of_axis_disjoint {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (hprim : IsPrimitiveHyp g hg γ)
    (hdisj : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne ∨
        Disjoint (δ • hyperbolicAxis g hg γ hγ hne) (hyperbolicAxis g hg γ hγ hne)) :
    IsSimpleClosedCurve (closedGeodesicSet hg γ hγ hne) := by
  let f := closedGeodesicMap hg γ hγ hne
  have hinj : Function.Injective f :=
    closedGeodesicMap_injective_of_axis_disjoint hg hγ hne hprim hdisj
  let e : Circle ≃ closedGeodesicSet hg γ hγ hne := Equiv.ofInjective f hinj
  have hcont : Continuous e := f.continuous.subtype_mk (fun u ↦ Set.mem_range_self u)
  exact ⟨hcont.homeoOfEquivCompactToT2⟩

end ClosedGeodesics

/-! ### Section 2: Equivariant Loop and Homotopy Lifting on `HyperbolicSurface g hg` -/

section LoopLifting

/-- Lift any continuous loop `f : C(Circle, HyperbolicSurface g hg)` to a `γ`-equivariant
continuous map `c : C(ℝ, ℍ)` starting at a chosen lift `z₀` of `f 1`. -/
theorem exists_equivariant_lift_circleMap {g : ℕ} (hg : 2 ≤ g)
    (f : C(Circle, HyperbolicSurface g hg)) {z₀ : ℍ}
    (hz₀ : hyperbolicSurfaceProj g hg z₀ = f 1) :
    ∃ (c : C(ℝ, ℍ)) (γ : hyperbolicSurfaceGroup g hg),
      c 0 = z₀ ∧
      (∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t))) ∧
      (∀ t : ℝ, c (t + 1) = γ • c t) := by
  let fR : C(ℝ, HyperbolicSurface g hg) :=
    ⟨fun t ↦ f (Circle.exp (2 * Real.pi * t)),
      f.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))⟩
  have h0 : hyperbolicSurfaceProj g hg z₀ = fR 0 := by simp [fR, hz₀]
  obtain ⟨c, ⟨hc0, hcp⟩, _⟩ :=
    (isCoveringMap_hyperbolicSurfaceProj g hg).existsUnique_continuousMap_lifts fR 0 z₀ h0
  have h1p : hyperbolicSurfaceProj g hg (c 1) = hyperbolicSurfaceProj g hg z₀ := by
    have hp1 := congrFun hcp 1
    have hp0 := congrFun hcp 0
    simp only [Function.comp_apply, fR, ContinuousMap.coe_mk, mul_one, mul_zero,
      Circle.exp_two_pi, Circle.exp_zero] at hp1 hp0
    exact hp1.trans (hp0.symm.trans (by rw [hc0]))
  obtain ⟨γ, hγ⟩ := (hyperbolicSurfaceProj_eq_iff g hg (c 1) z₀).mp h1p
  refine ⟨c, γ, hc0, fun t ↦ congrFun hcp t, fun t ↦ ?_⟩
  let c₁ : ℝ → ℍ := fun s ↦ c (s + 1)
  let c₂ : ℝ → ℍ := fun s ↦ γ • c s
  have hcp' : ∀ s : ℝ, hyperbolicSurfaceProj g hg (c s) = fR s := fun s ↦ congrFun hcp s
  have hcomp : hyperbolicSurfaceProj g hg ∘ c₁ = hyperbolicSurfaceProj g hg ∘ c₂ := by
    ext s; simp only [Function.comp_apply, c₁, c₂, hyperbolicSurfaceProj_smul, hcp', fR,
      ContinuousMap.coe_mk]
    congr 1; rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have heq := (isCoveringMap_hyperbolicSurfaceProj g hg).eq_of_comp_eq
    (c.continuous.comp (continuous_id.add continuous_const))
    ((continuous_const_smul γ).comp c.continuous) hcomp 0 (by simp [hc0, hγ])
  exact congrFun heq t

/-- Integer-shift equivariance of a lifted loop `c : ℝ → ℍ`. -/
theorem eq_zpow_smul_of_add_one {g : ℕ} {hg : 2 ≤ g} {c : ℝ → ℍ}
    {γ : hyperbolicSurfaceGroup g hg} (hper : ∀ t : ℝ, c (t + 1) = γ • c t) (n : ℤ) (t : ℝ) :
    c (t + n) = (γ ^ n) • c t := by
  induction n using Int.induction_on generalizing t with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih, zpow_add, zpow_one, mul_smul,
      ← mul_smul, ← zpow_one_add, add_comm (1 : ℤ) k, zpow_add, zpow_one, mul_smul]
  | pred k ih =>
    have hinv : ∀ s : ℝ, c (s - 1) = γ⁻¹ • c s := fun s ↦
      (inv_smul_eq_iff.mpr (by rw [← hper (s - 1), sub_add_cancel])).symm
    rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc, hinv, ih, zpow_sub, zpow_one, mul_smul]
    have hcomm : γ⁻¹ * γ ^ (-k : ℤ) = γ ^ (-k : ℤ) * γ⁻¹ := by
      rw [← zpow_neg_one, ← zpow_add, ← zpow_add, add_comm]
    rw [← mul_smul, hcomm, mul_smul]

/-- Lift a free homotopy `H : C(I × Circle, HyperbolicSurface g hg)` so both endpoints lift with
the **same** deck element `γ`. -/
theorem exists_equivariant_lift_homotopy {g : ℕ} (hg : 2 ≤ g)
    (H : C(I × Circle, HyperbolicSurface g hg)) {z₀ : ℍ}
    (hz₀ : hyperbolicSurfaceProj g hg z₀ = H (0, 1)) :
    ∃ (Ht : C(I × ℝ, ℍ)) (γ : hyperbolicSurfaceGroup g hg),
      Ht (0, 0) = z₀ ∧
      (∀ (s : I) (t : ℝ),
        hyperbolicSurfaceProj g hg (Ht (s, t)) = H (s, Circle.exp (2 * Real.pi * t))) ∧
      (∀ (s : I) (t : ℝ), Ht (s, t + 1) = γ • Ht (s, t)) := by
  let HR2 : C(ℝ × ℝ, HyperbolicSurface g hg) :=
    ⟨fun p ↦ H (Set.projIcc (0 : ℝ) 1 zero_le_one p.1, Circle.exp (2 * Real.pi * p.2)),
      H.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
        (Circle.exp.continuous.comp (continuous_const.mul continuous_snd)))⟩
  have h0 : hyperbolicSurfaceProj g hg z₀ = HR2 (0, 0) := by
    simp [HR2, Set.projIcc_left, hz₀]
  obtain ⟨Ht2, ⟨hH20, hH2p⟩, _⟩ :=
    (isCoveringMap_hyperbolicSurfaceProj g hg).existsUnique_continuousMap_lifts HR2 (0, 0) z₀ h0
  let Ht : C(I × ℝ, ℍ) :=
    ⟨fun p ↦ Ht2 (p.1.1, p.2),
      Ht2.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  have hH0 : Ht (0, 0) = z₀ := hH20
  have hHp : ∀ (s : I) (t : ℝ),
      hyperbolicSurfaceProj g hg (Ht (s, t)) = H (s, Circle.exp (2 * Real.pi * t)) := fun s t ↦ by
    have h1 := congrFun hH2p (s.1, t)
    simp only [Function.comp_apply, HR2, ContinuousMap.coe_mk, Set.projIcc_of_mem zero_le_one s.2]
      at h1
    exact h1
  have h1p : hyperbolicSurfaceProj g hg (Ht (0, 1)) = hyperbolicSurfaceProj g hg z₀ := by
    have hp1 := hHp 0 1; have hp0 := hHp 0 0
    simp only [mul_one, mul_zero, Circle.exp_two_pi, Circle.exp_zero] at hp1 hp0
    exact hp1.trans (hp0.symm.trans (by rw [hH0]))
  obtain ⟨γ, hγ⟩ := (hyperbolicSurfaceProj_eq_iff g hg (Ht (0, 1)) z₀).mp h1p
  refine ⟨Ht, γ, hH0, hHp, fun s t ↦ ?_⟩
  let H₁ : I × ℝ → ℍ := fun p ↦ Ht (p.1, p.2 + 1)
  let H₂ : I × ℝ → ℍ := fun p ↦ γ • Ht p
  have hcomp : hyperbolicSurfaceProj g hg ∘ H₁ = hyperbolicSurfaceProj g hg ∘ H₂ := by
    ext ⟨s', t'⟩; simp only [Function.comp_apply, H₁, H₂, hyperbolicSurfaceProj_smul, hHp]
    congr 2; rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have heq := (isCoveringMap_hyperbolicSurfaceProj g hg).eq_of_comp_eq
    (Ht.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
    ((continuous_const_smul γ).comp Ht.continuous) hcomp (0, 0) (by simp [hH0, hγ])
  exact congrFun heq (s, t)

/-- A continuous loop `f : C(Circle, HyperbolicSurface g hg)` is null-homotopic iff its lifted
deck element is `1`. -/
theorem nullhomotopic_circleMap_iff_deck_eq_one {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg}
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t) :
    (∃ x : HyperbolicSurface g hg, f.Homotopic (ContinuousMap.const Circle x)) ↔
      (γ : PSL(2, ℝ)) = 1 := by
  constructor
  · rintro ⟨x, ⟨H⟩⟩
    obtain ⟨Ht, δ, hH0, hHp, hHper⟩ := exists_equivariant_lift_homotopy hg
      ⟨fun p ↦ H (p.1, p.2), H.continuous⟩ (z₀ := c 0) (by simpa [H.apply_zero] using hproj 0)
    have hceq : ∀ t : ℝ, Ht (0, t) = c t := fun t ↦ by
      have hcomp : hyperbolicSurfaceProj g hg ∘ (fun u ↦ Ht (0, u)) =
          hyperbolicSurfaceProj g hg ∘ c := by
        ext u; simp only [Function.comp_apply, hHp, hproj, ContinuousMap.coe_mk]
        exact H.apply_zero _
      exact congrFun ((isCoveringMap_hyperbolicSurfaceProj g hg).eq_of_comp_eq
        (Ht.continuous.comp (continuous_const.prodMk continuous_id)) c.continuous hcomp 0 hH0) t
    have hδγ : δ = γ := by
      have h1 : δ • c 0 = γ • c 0 := by
        rw [← hper 0, zero_add, ← hceq 1, ← hceq 0, ← hHper 0 0, zero_add]
      have h2 : (γ⁻¹ * δ) • c 0 = c 0 := by rw [mul_smul, h1, inv_smul_smul]
      have h3 : γ⁻¹ * δ = 1 :=
        (Subgroup.eq_bot_iff_forall _).mp (stabilizer_hyperbolicSurfaceGroup_eq_bot g hg (c 0))
          (γ⁻¹ * δ) h2
      exact (inv_mul_eq_one.mp h3).symm
    have h1const : ∀ t : ℝ, Ht (1, t) = Ht (1, 0) := fun t ↦ by
      have hcomp : hyperbolicSurfaceProj g hg ∘ (fun u ↦ Ht (1, u)) =
          hyperbolicSurfaceProj g hg ∘ (fun _ : ℝ ↦ Ht (1, 0)) := by
        ext u; simp only [Function.comp_apply, hHp, ContinuousMap.coe_mk]
        rw [H.apply_one, H.apply_one]; rfl
      exact congrFun ((isCoveringMap_hyperbolicSurfaceProj g hg).eq_of_comp_eq
        (Ht.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const hcomp 0 rfl) t
    have hfix : δ • Ht (1, 0) = Ht (1, 0) := by
      rw [← hHper 1 0, zero_add, h1const 1]
    have hδ1 : δ = 1 :=
      (Subgroup.eq_bot_iff_forall _).mp (stabilizer_hyperbolicSurfaceGroup_eq_bot g hg (Ht (1, 0)))
        δ hfix
    rw [← hδγ, hδ1]; rfl
  · intro hγ1
    have hγ1' : γ = 1 := Subtype.ext hγ1
    have hcper : ∀ t : ℝ, c (t + 1) = c t := fun t ↦ by rw [hper t, hγ1', one_smul]
    let ft : C(Circle, ℍ) := descendPeriodicCircle c c.continuous hcper
    have hpft : ∀ u : Circle, hyperbolicSurfaceProj g hg (ft u) = f u := fun u ↦ by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      rw [show θ = 2 * Real.pi * (θ / (2 * Real.pi)) by field_simp [h2pi]]
      simpa [ft] using hproj (θ / (2 * Real.pi))
    let z₀ : ℍ := ft 1
    let w₀ : ℂ := cayleyBallHomeomorph z₀
    have hconv : ∀ (s : I) (u : Circle),
        ((1 - (s : ℝ)) • (cayleyBallHomeomorph (ft u) : ℂ) + (s : ℝ) • w₀) ∈
          Metric.ball (0 : ℂ) 1 := fun s u ↦
      (convex_ball (0 : ℂ) 1) (cayleyBallHomeomorph (ft u)).2 (cayleyBallHomeomorph z₀).2
        (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel 1 (s : ℝ))
    refine ⟨hyperbolicSurfaceProj g hg z₀, ⟨⟨⟨fun p ↦ hyperbolicSurfaceProj g hg
      (cayleyBallHomeomorph.symm ⟨(1 - (p.1 : ℝ)) • (cayleyBallHomeomorph (ft p.2) : ℂ) +
        (p.1 : ℝ) • w₀, hconv p.1 p.2⟩), ?_⟩, fun u ↦ ?_, fun u ↦ ?_⟩⟩⟩
    · refine (isCoveringMap_hyperbolicSurfaceProj g hg).continuous.comp
        (cayleyBallHomeomorph.symm.continuous.comp
          (Continuous.subtype_mk ?_ (fun p : I × Circle ↦ hconv p.1 p.2)))
      exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (cayleyBallHomeomorph.continuous.comp
          (ft.continuous.comp continuous_snd)))).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
    · simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, Subtype.coe_eta,
        Homeomorph.symm_apply_apply, hpft]
    · simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add,
        ContinuousMap.const_apply, w₀, Subtype.coe_eta, Homeomorph.symm_apply_apply]

/-- Every closed geodesic `closedGeodesicMap hg γ hγ hne` is non-null-homotopic. -/
theorem not_nullhomotopic_closedGeodesicMap {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    ¬ ∃ x : HyperbolicSurface g hg,
      (closedGeodesicMap hg γ hγ hne).Homotopic (ContinuousMap.const Circle x) := by
  let c : C(ℝ, ℍ) :=
    ⟨fun t ↦ geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)
        (t * hyperbolicTranslationLength g hg γ hγ hne),
      (isometry_geodesicLine _).continuous.comp (continuous_id.mul continuous_const)⟩
  rw [nullhomotopic_circleMap_iff_deck_eq_one hg (c := c) (γ := ⟨γ, hγ⟩)
    (fun t ↦ (closedGeodesicMap_apply_exp hg hγ hne t).symm)
    (fun t ↦ by
      change geodesicLine _ ((t + 1) * _) = γ • geodesicLine _ (t * _)
      rw [add_mul, one_mul, smul_geodesicLine_hyperbolicAxisFrame])]
  exact hne

/-- A primitive deck element whose axis is disjoint from all non-stabilizer deck translates yields
an **essential simple closed curve** `closedGeodesicSet hg γ hγ hne`. -/
theorem isEssentialSimpleClosedCurve_closedGeodesicSet_of_axis_disjoint {g : ℕ} (hg : 2 ≤ g)
    {γ : PSL(2, ℝ)} (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1)
    (hprim : IsPrimitiveHyp g hg γ)
    (hdisj : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne ∨
        Disjoint (δ • hyperbolicAxis g hg γ hγ hne) (hyperbolicAxis g hg γ hγ hne)) :
    IsEssentialSimpleClosedCurve (closedGeodesicSet hg γ hγ hne) := by
  refine ⟨isSimpleClosedCurve_closedGeodesicSet_of_axis_disjoint hg hγ hne hprim hdisj, ?_⟩
  rintro ⟨x, ⟨H⟩⟩
  refine not_nullhomotopic_closedGeodesicMap hg hγ hne ⟨x, ⟨⟨⟨fun p ↦
    H (p.1, ⟨closedGeodesicMap hg γ hγ hne p.2, Set.mem_range_self p.2⟩), ?_⟩,
    fun u ↦ H.apply_zero _, fun u ↦ H.apply_one _⟩⟩⟩
  exact H.continuous.comp (continuous_fst.prodMk
    ((closedGeodesicMap hg γ hγ hne).continuous.comp continuous_snd |>.subtype_mk
      (fun p ↦ Set.mem_range_self p.2)))

/-- **Explicit free homotopy to a closed geodesic**: any continuous loop `f : C(Circle, S)` with
nontrivial lifted deck element `γ ≠ 1` is freely homotopic to `closedGeodesicMap hg γ hγ hne`. -/
theorem homotopic_closedGeodesicMap_of_equivariant_lift {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg}
    (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t) :
    f.Homotopic (closedGeodesicMap hg (γ : PSL(2, ℝ)) γ.2 hne) := by
  set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
  set ℓ := hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne
  let τ : ℝ → ℍ := fun t ↦ h⁻¹ • c t
  have hτ_cont : Continuous τ := (continuous_const_smul h⁻¹).comp c.continuous
  have hτ_scale : ∀ t : ℝ, (τ (t + 1) : ℂ) = Real.exp ℓ * (τ t : ℂ) := fun t ↦ by
    have h1 : τ (t + 1) = (h⁻¹ * (γ : PSL(2, ℝ)) * h) • τ t := by
      dsimp only [τ]; rw [hper t]
      change h⁻¹ • ((γ : PSL(2, ℝ)) • c t) = (h⁻¹ * (γ : PSL(2, ℝ)) * h) • (h⁻¹ • c t)
      rw [mul_smul, mul_smul, smul_inv_smul]
    rw [h1]
    simpa [zpow_one, one_mul] using coe_conj_zpow_smul_hyperbolicAxisFrame hg γ.2 hne 1 (τ t)
  have him_pos : ∀ (s : I) (t : ℝ),
      0 < (((1 - (s : ℝ) : ℝ) : ℂ) * (τ t : ℂ) +
        ((s : ℝ) : ℂ) * (geodesicLine 1 (t * ℓ) : ℂ)).im := fun s t ↦ by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, UpperHalfPlane.coe_im]
    rcases eq_or_lt_of_le s.2.1 with hs0 | hs0
    · rw [← hs0]; simp [UpperHalfPlane.im_pos]
    · have h1 : 0 ≤ (1 - (s : ℝ)) * (τ t).im := mul_nonneg (sub_nonneg.mpr s.2.2) (τ t).im_pos.le
      have h2 : 0 < (s : ℝ) * (geodesicLine 1 (t * ℓ)).im :=
        mul_pos hs0 (geodesicLine 1 (t * ℓ)).im_pos
      linarith
  let K : I × ℝ → ℍ := fun p ↦ h • UpperHalfPlane.mk
    (((1 - (p.1 : ℝ) : ℝ) : ℂ) * (τ p.2 : ℂ) +
      ((p.1 : ℝ) : ℂ) * (geodesicLine 1 (p.2 * ℓ) : ℂ)) (him_pos p.1 p.2)
  have hK_cont : Continuous K := by
    have h1 : Continuous (fun p : I × ℝ ↦ ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (τ p.2 : ℂ)) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub
        (continuous_subtype_val.comp continuous_fst))).mul
        (UpperHalfPlane.continuous_coe.comp (hτ_cont.comp continuous_snd))
    have h2 : Continuous (fun p : I × ℝ ↦
        ((p.1 : ℝ) : ℂ) * (geodesicLine 1 (p.2 * ℓ) : ℂ)) :=
      (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        (UpperHalfPlane.continuous_coe.comp
          ((isometry_geodesicLine 1).continuous.comp (continuous_snd.mul continuous_const)))
    exact (continuous_const_smul h).comp (continuous_induced_rng.mpr (h1.add h2))
  have hK_per : ∀ (s : I) (t : ℝ), K (s, t + 1) = γ • K (s, t) := fun s t ↦ by
    have hconj : (h⁻¹ * (γ : PSL(2, ℝ)) * h) • UpperHalfPlane.mk
        (((1 - (s : ℝ) : ℝ) : ℂ) * (τ t : ℂ) +
          ((s : ℝ) : ℂ) * (geodesicLine 1 (t * ℓ) : ℂ)) (him_pos s t) =
        UpperHalfPlane.mk
          (((1 - (s : ℝ) : ℝ) : ℂ) * (τ (t + 1) : ℂ) +
            ((s : ℝ) : ℂ) * (geodesicLine 1 ((t + 1) * ℓ) : ℂ)) (him_pos s (t + 1)) := by
      apply UpperHalfPlane.coe_injective
      have hsc := coe_conj_zpow_smul_hyperbolicAxisFrame hg γ.2 hne 1
        (UpperHalfPlane.mk _ (him_pos s t))
      simp only [zpow_one, Int.cast_one, one_mul] at hsc
      refine hsc.trans ?_
      change Real.exp ℓ * (((1 - (s : ℝ) : ℝ) : ℂ) * (τ t : ℂ) +
          ((s : ℝ) : ℂ) * (geodesicLine 1 (t * ℓ) : ℂ)) =
        (((1 - (s : ℝ) : ℝ) : ℂ) * (τ (t + 1) : ℂ) +
          ((s : ℝ) : ℂ) * (geodesicLine 1 ((t + 1) * ℓ) : ℂ))
      rw [hτ_scale t]
      have hg1 : (geodesicLine 1 ((t + 1) * ℓ) : ℂ) =
          Real.exp ℓ * (geodesicLine 1 (t * ℓ) : ℂ) := by
        rw [geodesicLine_one_apply, geodesicLine_one_apply, UpperHalfPlane.coe_mk,
          UpperHalfPlane.coe_mk]
        apply Complex.ext
        · simp [Complex.mul_re]
        · simp [Complex.mul_im, add_mul, Real.exp_add, Complex.exp_ofReal_re, mul_comm]
      rw [hg1]; ring
    dsimp only [K]; rw [Subgroup.smul_def]
    rw [← hconj, ← mul_smul, ← mul_smul]; congr 1; group
  let Hbar := descendPeriodicHomotopy (fun p ↦ hyperbolicSurfaceProj g hg (K p))
    ((isCoveringMap_hyperbolicSurfaceProj g hg).continuous.comp hK_cont)
    (fun s t ↦ by rw [hK_per s t, hyperbolicSurfaceProj_smul])
  refine ⟨⟨Hbar, fun u ↦ ?_, fun u ↦ ?_⟩⟩
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [show θ = 2 * Real.pi * (θ / (2 * Real.pi)) by field_simp [h2pi]]
    change Hbar (0, Circle.exp (2 * Real.pi * (θ / (2 * Real.pi)))) = _
    rw [descendPeriodicHomotopy_apply_exp, ← hproj]
    congr 1
    dsimp only [K]
    have hmk : UpperHalfPlane.mk
        (((1 - ((0 : I) : ℝ) : ℝ) : ℂ) * (τ (θ / (2 * Real.pi)) : ℂ) +
          (((0 : I) : ℝ) : ℂ) * (geodesicLine 1 (θ / (2 * Real.pi) * ℓ) : ℂ))
        (him_pos 0 (θ / (2 * Real.pi))) = τ (θ / (2 * Real.pi)) :=
      UpperHalfPlane.coe_injective (by simp)
    rw [hmk]; exact smul_inv_smul h _
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [show θ = 2 * Real.pi * (θ / (2 * Real.pi)) by field_simp [h2pi]]
    change Hbar (1, Circle.exp (2 * Real.pi * (θ / (2 * Real.pi)))) = _
    rw [descendPeriodicHomotopy_apply_exp, closedGeodesicMap_apply_exp]
    congr 1
    dsimp only [K]
    have hmk : UpperHalfPlane.mk
        (((1 - ((1 : I) : ℝ) : ℝ) : ℂ) * (τ (θ / (2 * Real.pi)) : ℂ) +
          (((1 : I) : ℝ) : ℂ) * (geodesicLine 1 (θ / (2 * Real.pi) * ℓ) : ℂ))
        (him_pos 1 (θ / (2 * Real.pi))) = geodesicLine 1 (θ / (2 * Real.pi) * ℓ) :=
      UpperHalfPlane.coe_injective (by simp)
    rw [hmk, smul_geodesicLine, mul_one]

/-- Every `γ`-equivariant continuous lift `c : C(ℝ, ℍ)` stays at uniformly bounded hyperbolic
distance from `geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)`. -/
theorem exists_bounded_dist_geodesicLine_of_equivariant {g : ℕ} (hg : 2 ≤ g) {c : C(ℝ, ℍ)}
    {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
      dist (c t) (geodesicLine (hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne)
        (t * hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne)) ≤ M := by
  set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
  set ℓ := hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne
  let d : ℝ → ℝ := fun t ↦ dist (c t) (geodesicLine h (t * ℓ))
  have hd_cont : Continuous d :=
    c.continuous.dist
      ((isometry_geodesicLine h).continuous.comp (continuous_id.mul continuous_const))
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    hd_cont.continuousOn
  refine ⟨max 0 (d u₀), le_max_left _ _, fun t ↦ ?_⟩
  set n : ℤ := ⌊t⌋
  set u : ℝ := t - (n : ℝ)
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le t),
    by linarith [Int.lt_floor_add_one t]⟩
  have htn : t = u + (n : ℝ) := by dsimp [u]; ring
  have hdt : d t = d u := by
    dsimp only [d]
    rw [htn, eq_zpow_smul_of_add_one hper n u, add_mul,
      ← zpow_smul_geodesicLine_hyperbolicAxisFrame hg γ.2 hne n (u * ℓ)]
    exact dist_smul ((γ : PSL(2, ℝ)) ^ n) (c u) (geodesicLine h (u * ℓ))
  have hdu : d u ≤ d u₀ := hmax hu
  exact (hdt.trans_le hdu).trans (le_max_right 0 (d u₀))

/-- The range of a `γ`-equivariant continuous lift `c : C(ℝ, ℍ)` (`γ ≠ 1`) is closed in `ℍ`. -/
theorem isClosed_range_of_equivariant {g : ℕ} (hg : 2 ≤ g) {c : C(ℝ, ℍ)}
    {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t) :
    IsClosed (Set.range c) := by
  set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
  set ℓ := hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne
  have hℓ : 0 < ℓ := hyperbolicTranslationLength_pos g hg (γ : PSL(2, ℝ)) γ.2 hne
  obtain ⟨M, _, hM⟩ := exists_bounded_dist_geodesicLine_of_equivariant hg hne hper
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  set R : ℝ := (dist z (geodesicLine h 0) + 1 + M) / ℓ
  have hKcl : IsClosed (c '' Set.Icc (-R) R) := (isCompact_Icc.image c.continuous).isClosed
  have hzK : z ∉ c '' Set.Icc (-R) R := fun ⟨t, _, ht⟩ ↦ hz ⟨t, ht⟩
  refine Filter.mem_of_superset
    (Filter.inter_mem (Metric.ball_mem_nhds z zero_lt_one) (hKcl.isOpen_compl.mem_nhds hzK)) ?_
  rintro w ⟨hwB, hwK⟩ ⟨t, rfl⟩
  refine hwK ⟨t, ⟨?_, ?_⟩, rfl⟩
  all_goals
    have habs : |t * ℓ| ≤ dist z (geodesicLine h 0) + 1 + M := by
      have h1 : |t * ℓ| = dist (geodesicLine h (t * ℓ)) (geodesicLine h 0) := by
        rw [dist_geodesicLine, sub_zero]
      have h2 := dist_triangle (geodesicLine h (t * ℓ)) (c t) (geodesicLine h 0)
      have h3 := dist_triangle (c t) z (geodesicLine h 0)
      have hw1 : dist (c t) z < 1 := mem_ball.mp hwB
      rw [dist_comm (geodesicLine h (t * ℓ)) (c t)] at h2
      linarith [hM t]
    rw [abs_mul, abs_of_pos hℓ] at habs
    have ht_le : |t| ≤ R := (le_div_iff₀ hℓ).mpr habs
  · exact (abs_le.mp ht_le).1
  · exact (abs_le.mp ht_le).2

/-- The Cayley boundary limit set of any `γ`-equivariant lift `c` (`γ ≠ 1`) equals the two ideal
endpoints of `hyperbolicAxis g hg γ`. -/
theorem closure_cayleyEmbed_range_equivariant_inter_sphere {g : ℕ} (hg : 2 ≤ g) {c : C(ℝ, ℍ)}
    {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t) :
    closure (cayleyEmbed '' Set.range c) ∩ Metric.sphere (0 : ℂ) 1 =
      {(hyperbolicAxisBackward g hg (γ : PSL(2, ℝ)) γ.2 hne : ℂ),
       (hyperbolicAxisForward g hg (γ : PSL(2, ℝ)) γ.2 hne : ℂ)} := by
  set h := hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne
  set ℓ := hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne
  have hℓ : 0 < ℓ := hyperbolicTranslationLength_pos g hg (γ : PSL(2, ℝ)) γ.2 hne
  obtain ⟨M, hM0, hM⟩ := exists_bounded_dist_geodesicLine_of_equivariant hg hne hper
  have hM' : ∀ R : ℝ, dist (c (R / ℓ)) (geodesicLine h R) ≤ M := fun R ↦ by
    have h1 := hM (R / ℓ)
    rwa [show R / ℓ * hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne = R from
      div_mul_cancel₀ R hℓ.ne'] at h1
  exact closure_cayleyEmbed_inter_sphere_of_bounded_dist hM0
    (fun _ ⟨t, ht⟩ ↦ ⟨t * ℓ, ht ▸ hM t⟩)
    (fun R ↦ ⟨c (R / ℓ), ⟨R / ℓ, rfl⟩, R, le_rfl, hM' R⟩)
    (fun R ↦ ⟨c (R / ℓ), ⟨R / ℓ, rfl⟩, R, le_rfl, hM' R⟩)

end LoopLifting

/-! ### Section 4: Explicit Annular Cover `⟨γ⟩ \ ℍ ≃ₜ Circle × ℝ` -/

section AnnularCover

/-- The annular cover `⟨γ⟩ \ ℍ` associated to a nontrivial deck element `γ ∈ Γ_g`. -/
def AnnularCover {g : ℕ} (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (_hne : γ ≠ 1) : Type :=
  MulAction.orbitRel.Quotient (Subgroup.zpowers (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg)) ℍ

instance instTopologicalSpaceAnnularCover {g : ℕ} (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    TopologicalSpace (AnnularCover hg γ hγ hne) :=
  inferInstanceAs (TopologicalSpace
    (MulAction.orbitRel.Quotient (Subgroup.zpowers (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg)) ℍ))

/-- Quotient projection `ℍ → AnnularCover hg γ hγ hne`. -/
def annularCoverQuot {g : ℕ} (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) : ℍ → AnnularCover hg γ hγ hne :=
  Quotient.mk (MulAction.orbitRel (Subgroup.zpowers (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg)) ℍ)

/-- Covering projection `AnnularCover hg γ hγ hne → HyperbolicSurface g hg`. -/
def annularCoverProj {g : ℕ} (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    AnnularCover hg γ hγ hne → HyperbolicSurface g hg :=
  Quotient.lift (hyperbolicSurfaceProj g hg) fun _ _ ⟨δ, hδ⟩ ↦ by
    rw [← hδ]; exact hyperbolicSurfaceProj_smul g hg δ.1 _

@[simp] theorem annularCoverProj_quot {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (z : ℍ) :
    annularCoverProj hg γ hγ hne (annularCoverQuot hg γ hγ hne z) = hyperbolicSurfaceProj g hg z :=
  rfl

/-- The intermediate projection `AnnularCover hg γ hγ hne → HyperbolicSurface g hg` is a covering
map. -/
theorem isCoveringMap_annularCoverProj {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    IsCoveringMap (annularCoverProj hg γ hγ hne) := by
  let H : Subgroup (hyperbolicSurfaceGroup g hg) := Subgroup.zpowers ⟨γ, hγ⟩
  have hH_quot : IsQuotientCoveringMap (annularCoverQuot hg γ hγ hne) H :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  exact (isQuotientCoveringMap_hyperbolicSurfaceProj g hg).isCoveringMap_of_comp hH_quot rfl

/-- Explicit homeomorphism `AnnularCover hg γ hγ hne ≃ₜ Circle × ℝ` sending the lifted axis
`hyperbolicAxis g hg γ hγ hne` to the core circle `Circle × {0}`. -/
def annularCoverHomeo {g : ℕ} (hg : 2 ≤ g) (γ : PSL(2, ℝ))
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    AnnularCover hg γ hγ hne ≃ₜ Circle × ℝ := by
  set h := hyperbolicAxisFrame g hg γ hγ hne
  set ℓ := hyperbolicTranslationLength g hg γ hγ hne
  have hℓ : 0 < ℓ := hyperbolicTranslationLength_pos g hg γ hγ hne
  let coord : ℍ → ℝ × ℝ := fun z ↦ (Real.log (h⁻¹ • z).im, (h⁻¹ • z).re / (h⁻¹ • z).im)
  let coordInv : ℝ × ℝ → ℍ := fun p ↦
    h • UpperHalfPlane.mk ⟨p.2 * Real.exp p.1, Real.exp p.1⟩ (Real.exp_pos p.1)
  have hcoord_cont : Continuous coord := by
    have hsm : Continuous (fun z : ℍ ↦ h⁻¹ • z) := continuous_const_smul h⁻¹
    have him : Continuous (fun z : ℍ ↦ (h⁻¹ • z).im) :=
      Complex.continuous_im.comp (UpperHalfPlane.continuous_coe.comp hsm)
    have hre : Continuous (fun z : ℍ ↦ (h⁻¹ • z).re) :=
      Complex.continuous_re.comp (UpperHalfPlane.continuous_coe.comp hsm)
    have hlog : Continuous (fun z : ℍ ↦ Real.log (h⁻¹ • z).im) :=
      continuous_iff_continuousAt.mpr fun z ↦
        (Real.continuousAt_log (h⁻¹ • z).im_pos.ne').comp (f := fun w : ℍ ↦ (h⁻¹ • w).im)
          him.continuousAt
    exact hlog.prodMk (hre.div him (fun z ↦ (h⁻¹ • z).im_pos.ne'))
  have hcoordInv_cont : Continuous coordInv := by
    have h1 : Continuous (UpperHalfPlane.coe ∘ fun p : ℝ × ℝ ↦
        UpperHalfPlane.mk ⟨p.2 * Real.exp p.1, Real.exp p.1⟩ (Real.exp_pos p.1)) := by
      have heq : (UpperHalfPlane.coe ∘ fun p : ℝ × ℝ ↦
            UpperHalfPlane.mk ⟨p.2 * Real.exp p.1, Real.exp p.1⟩ (Real.exp_pos p.1)) =
          fun p : ℝ × ℝ ↦
            ((p.2 * Real.exp p.1 : ℝ) : ℂ) + ((Real.exp p.1 : ℝ) : ℂ) * Complex.I := by
        ext p
        exact Complex.ext (by simp [Complex.exp_ofReal_re]) (by simp [Complex.exp_ofReal_re])
      rw [heq]
      have hre : Continuous (fun p : ℝ × ℝ ↦ ((p.2 * Real.exp p.1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_snd.mul (Real.continuous_exp.comp continuous_fst))
      have him : Continuous (fun p : ℝ × ℝ ↦ ((Real.exp p.1 : ℝ) : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst)).mul
          continuous_const
      exact hre.add him
    exact (continuous_const_smul h).comp (continuous_induced_rng.mpr h1)
  have hcoord_left : ∀ z : ℍ, coordInv (coord z) = z := fun z ↦ by
    dsimp only [coord, coordInv]
    have hmk : UpperHalfPlane.mk
        ⟨(h⁻¹ • z).re / (h⁻¹ • z).im * Real.exp (Real.log (h⁻¹ • z).im),
         Real.exp (Real.log (h⁻¹ • z).im)⟩ (Real.exp_pos _) = h⁻¹ • z :=
      UpperHalfPlane.ext_re_im
        (by simp [Real.exp_log (h⁻¹ • z).im_pos, div_mul_cancel₀ _ (h⁻¹ • z).im_pos.ne'])
        (by simp [Real.exp_log (h⁻¹ • z).im_pos])
    rw [hmk, smul_inv_smul]
  have hcoord_right : ∀ p : ℝ × ℝ, coord (coordInv p) = p := fun ⟨y, r⟩ ↦ by
    dsimp only [coord, coordInv]
    rw [inv_smul_smul]
    ext
    · change Real.log (Real.exp y) = y; exact Real.log_exp y
    · change r * Real.exp y / Real.exp y = r; exact mul_div_cancel_right₀ r (Real.exp_ne_zero y)
  let eH : ℍ ≃ₜ ℝ × ℝ :=
    { toFun := coord
      invFun := coordInv
      left_inv := hcoord_left
      right_inv := hcoord_right
      continuous_toFun := hcoord_cont
      continuous_invFun := hcoordInv_cont }
  have hsmul_coord : ∀ (n : ℤ) (z : ℍ),
      coord ((γ ^ n) • z) = ((coord z).1 + (n : ℝ) * ℓ, (coord z).2) := fun n z ↦ by
    have hcoe := coe_conj_zpow_smul_hyperbolicAxisFrame hg hγ hne n (h⁻¹ • z)
    have hact : h⁻¹ • ((γ ^ n) • z) = (h⁻¹ * γ ^ n * h) • (h⁻¹ • z) := by
      simp [mul_smul, smul_inv_smul]
    have hre : (h⁻¹ • ((γ ^ n) • z)).re = Real.exp ((n : ℝ) * ℓ) * (h⁻¹ • z).re := by
      rw [hact, UpperHalfPlane.re, hcoe, Complex.re_ofReal_mul]; rfl
    have him : (h⁻¹ • ((γ ^ n) • z)).im = Real.exp ((n : ℝ) * ℓ) * (h⁻¹ • z).im := by
      rw [hact, UpperHalfPlane.im, hcoe, Complex.im_ofReal_mul]; rfl
    dsimp only [coord]; rw [hre, him]
    ext
    · rw [Real.log_mul (Real.exp_ne_zero _) (h⁻¹ • z).im_pos.ne', Real.log_exp, add_comm]
    · exact mul_div_mul_left _ _ (Real.exp_ne_zero _)
  let toCR : ℍ → Circle × ℝ := fun z ↦
    (Circle.exp (2 * Real.pi * ((coord z).1 / ℓ)), (coord z).2)
  have htoCR_cont : Continuous toCR :=
    (Circle.exp.continuous.comp (continuous_const.mul
      ((continuous_fst.comp hcoord_cont).div_const ℓ))).prodMk (continuous_snd.comp hcoord_cont)
  have htoCR_inv : ∀ z₁ z₂ : ℍ,
      MulAction.orbitRel (Subgroup.zpowers (⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg)) ℍ z₁ z₂ →
        toCR z₁ = toCR z₂ := by
    rintro z₁ z₂ ⟨⟨δ, hδ⟩, hδeq⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hδ
    have hδval : (δ : PSL(2, ℝ)) = γ ^ n := by
      have := congrArg Subtype.val hn; simpa using this.symm
    have hz1 : z₁ = (γ ^ n) • z₂ := by rw [← hδeq, ← hδval]; rfl
    rw [hz1]; dsimp only [toCR]; rw [hsmul_coord n z₂]
    congr 1; rw [circleExp2Pi_eq_iff]
    exact ⟨n, by field_simp [hℓ.ne']⟩
  let toFun : AnnularCover hg γ hγ hne → Circle × ℝ := Quotient.lift toCR htoCR_inv
  have htoFun_cont : Continuous toFun := htoCR_cont.quotient_lift htoCR_inv
  have htoFun_bij : Function.Bijective toFun := by
    constructor
    · intro a b hab
      obtain ⟨z₁, rfl⟩ := Quotient.exists_rep a
      obtain ⟨z₂, rfl⟩ := Quotient.exists_rep b
      have h1 : toCR z₁ = toCR z₂ := hab
      have hfst : Circle.exp (2 * Real.pi * ((coord z₁).1 / ℓ)) =
          Circle.exp (2 * Real.pi * ((coord z₂).1 / ℓ)) := congrArg Prod.fst h1
      have hsnd : (coord z₁).2 = (coord z₂).2 := by
        have := congrArg Prod.snd h1; exact this
      obtain ⟨n, hn⟩ := circleExp2Pi_eq_iff.mp hfst
      have hlog : (coord z₁).1 = (coord z₂).1 + (n : ℝ) * ℓ := by
        have := congrArg (· * ℓ) hn; field_simp [hℓ.ne'] at this; linarith
      have hz1 : z₁ = (γ ^ n) • z₂ := eH.injective <| by
        change coord z₁ = coord ((γ ^ n) • z₂)
        rw [hsmul_coord n z₂]; exact Prod.ext hlog hsnd
      exact Quotient.sound ⟨⟨(⟨γ, hγ⟩ : hyperbolicSurfaceGroup g hg) ^ n,
        Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) n⟩, by rw [hz1]; rfl⟩
    · rintro ⟨u, r⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      refine ⟨annularCoverQuot hg γ hγ hne (coordInv (θ * ℓ / (2 * Real.pi), r)), ?_⟩
      change toCR (coordInv (θ * ℓ / (2 * Real.pi), r)) = (Circle.exp θ, r)
      dsimp only [toCR]; rw [hcoord_right]
      congr 1; congr 1; field_simp [h2pi, hℓ.ne']
  have htoFun_open : IsOpenMap toFun := by
    let pC : ℝ × ℝ → Circle × ℝ := fun p ↦ (Circle.exp (2 * Real.pi * (p.1 / ℓ)), p.2)
    have hpC_open : IsOpenMap pC := by
      have h1 : IsOpenMap (fun y : ℝ ↦ Circle.exp (2 * Real.pi * (y / ℓ))) := by
        have heq : (fun y : ℝ ↦ Circle.exp (2 * Real.pi * (y / ℓ))) =
            Circle.exp ∘ (fun y : ℝ ↦ (2 * Real.pi / ℓ) * y) := by
          ext y; change (Circle.exp (2 * Real.pi * (y / ℓ)) : ℂ) =
            (Circle.exp ((2 * Real.pi / ℓ) * y) : ℂ)
          congr 2; ring
        rw [heq]
        exact Circle.isCoveringMap_exp.isOpenMap.comp
          (Homeomorph.mulLeft₀ (2 * Real.pi / ℓ) (by positivity)).isOpenMap
      exact h1.prodMap IsOpenMap.id
    intro U hU
    have hpre : IsOpen (eH.symm ⁻¹' (annularCoverQuot hg γ hγ hne ⁻¹' U)) :=
      (hU.preimage continuous_quot_mk).preimage eH.symm.continuous
    have himg : toFun '' U = pC '' (eH.symm ⁻¹' (annularCoverQuot hg γ hγ hne ⁻¹' U)) := by
      ext x; constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨z, rfl⟩ := Quotient.exists_rep a
        refine ⟨eH z, ?_, ?_⟩
        · change annularCoverQuot hg γ hγ hne (eH.symm (eH z)) ∈ U
          rw [eH.symm_apply_apply]; exact ha
        · rfl
      · rintro ⟨p, hp, rfl⟩
        refine ⟨annularCoverQuot hg γ hγ hne (eH.symm p), hp, ?_⟩
        change toCR (coordInv p) = pC p
        dsimp only [toCR, pC]; rw [hcoord_right]
    rw [himg]; exact hpC_open _ hpre
  let e : AnnularCover hg γ hγ hne ≃ Circle × ℝ := Equiv.ofBijective toFun htoFun_bij
  have hinv_cont : Continuous e.symm := continuous_def.mpr fun U hU ↦ by
    have hpre : (⇑e.symm) ⁻¹' U = toFun '' U := by
      ext x; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩,
        fun ⟨a, ha, hax⟩ ↦ by rw [← hax]; exact (e.symm_apply_apply a).symm ▸ ha⟩
    change IsOpen ((⇑e.symm) ⁻¹' U)
    rw [hpre]; exact htoFun_open U hU
  exact
    { toEquiv := e
      continuous_toFun := htoFun_cont
      continuous_invFun := hinv_cont }

theorem annularCoverHomeo_apply_quot {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) (z : ℍ) :
    let h := hyperbolicAxisFrame g hg γ hγ hne
    let ℓ := hyperbolicTranslationLength g hg γ hγ hne
    annularCoverHomeo hg γ hγ hne (annularCoverQuot hg γ hγ hne z) =
      (Circle.exp (2 * Real.pi * (Real.log (h⁻¹ • z).im / ℓ)), (h⁻¹ • z).re / (h⁻¹ • z).im) :=
  rfl

/-- Under `annularCoverHomeo`, the image of `hyperbolicAxis g hg γ hγ hne` is the core circle
`Circle × {0}`. -/
theorem annularCoverHomeo_image_axis {g : ℕ} (hg : 2 ≤ g) {γ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1) :
    annularCoverHomeo hg γ hγ hne ''
      (annularCoverQuot hg γ hγ hne '' hyperbolicAxis g hg γ hγ hne) =
      Set.univ ×ˢ ({(0 : ℝ)} : Set ℝ) := by
  set h := hyperbolicAxisFrame g hg γ hγ hne
  set ℓ := hyperbolicTranslationLength g hg γ hγ hne
  have hℓ : 0 < ℓ := hyperbolicTranslationLength_pos g hg γ hγ hne
  ext ⟨u, r⟩; simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
  constructor
  · rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, heq⟩
    have hinv : h⁻¹ • geodesicLine h t = geodesicLine 1 t := by
      rw [smul_geodesicLine, inv_mul_cancel]
    have hval := annularCoverHomeo_apply_quot hg hγ hne (geodesicLine h t)
    dsimp only at hval
    rw [hinv, geodesicLine_one_apply] at hval
    have hr := congrArg Prod.snd (hval.symm.trans heq)
    simpa [UpperHalfPlane.re, UpperHalfPlane.im] using hr.symm
  · rintro rfl
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    set t := θ * ℓ / (2 * Real.pi)
    refine ⟨annularCoverQuot hg γ hγ hne (geodesicLine h t),
      ⟨geodesicLine h t, ⟨t, rfl⟩, rfl⟩, ?_⟩
    have hval := annularCoverHomeo_apply_quot hg hγ hne (geodesicLine h t)
    dsimp only at hval; rw [hval]
    have hinv : h⁻¹ • geodesicLine h t = geodesicLine 1 t := by
      rw [smul_geodesicLine, inv_mul_cancel]
    rw [hinv, geodesicLine_one_apply]
    ext
    · change (Circle.exp (2 * Real.pi * (Real.log (Real.exp t) / ℓ)) : ℂ) = (Circle.exp θ : ℂ)
      rw [Real.log_exp]; congr 2; dsimp [t]; field_simp [h2pi, hℓ.ne']
    · simp [UpperHalfPlane.re, UpperHalfPlane.im]

end AnnularCover

end TopologicalSpace
