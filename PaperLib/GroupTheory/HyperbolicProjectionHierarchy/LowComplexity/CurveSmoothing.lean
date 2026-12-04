module

public import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Topology.Homotopy.Isotopy.Basic

import PaperLib.Topology.JordanCurve.Enclosure
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Complex.Conformal.Jordan.Complement
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
import TauCeti.Topology.Homotopy.AmbientIsotopic.Basic
import TauCeti.Topology.Homotopy.AmbientIsotopyConj
import TauCeti.Topology.Homotopy.Isotopy.Alexander
import TauCeti.Topology.JordanCurve.Path

/-!
# Crosscut Replacement and Real-Analytic Curve Smoothing in Jordan Domains

This helper module provides the planar Jordan-domain isotopy and Carathéodory real-analytic
crosscut smoothing primitives used for the low-complexity torus mapping class group:

1. **Pasting and boundary extension** (`LowComplexityTorus.exists_homeomorph_union_of_closed_agree`,
   `LowComplexityTorus.exists_homeomorph_filledHull_of_boundary`): glues homeomorphisms on two
   closed planar pieces agreeing on their intersection, and extends any boundary homeomorphism
   between Jordan curves to a homeomorphism between their filled hulls via Carathéodory's theorem
   and the radial sphere cone.
2. **Crosscut replacement isotopy** (`LowComplexityTorus.exists_ambientIsotopy_crosscut_replace`):
   given two interior crosscuts `γ₁, γ₂` of the same Jordan domain sharing endpoints, produces an
   ambient isotopy of `ℂ` supported in the open Jordan inside carrying `γ₁` onto `γ₂` pointwise.
3. **Carathéodory analytic crosscut** (`LowComplexityTorus.exists_analytic_crosscut`): replaces a
   crosscut by a holomorphic image `g ∘ (t ↦ 2t - 1)` normalized via an explicit disc Möbius
   automorphism.
4. **Countable critical values and finite level sets**
   (`LowComplexityTorus.countable_criticalValues_of_analytic`,
   `LowComplexityTorus.finite_preimage_Icc_of_analytic`,
   `LowComplexityTorus.analyticOnNhd_im_of_holomorphic`,
   `LowComplexityTorus.analyticOnNhd_re_of_holomorphic`): deduces from the 1D identity theorem
   that real-analytic coordinate projections on `(0, 1)` have at most countably many critical values
   and finite preimages on compact subintervals away from critical values.

## Main declarations

- `LowComplexityTorus.exists_homeomorph_union_of_closed_agree`
- `LowComplexityTorus.exists_homeomorph_filledHull_of_boundary`
- `LowComplexityTorus.exists_ambientIsotopy_crosscut_replace`
- `LowComplexityTorus.exists_analytic_crosscut`
- `LowComplexityTorus.analyticOnNhd_im_of_holomorphic`
- `LowComplexityTorus.analyticOnNhd_re_of_holomorphic`
- `LowComplexityTorus.countable_criticalValues_of_analytic`
- `LowComplexityTorus.finite_preimage_Icc_of_analytic`
-/

public section

noncomputable section

open Set Metric Topology Filter Function Complex
open scoped unitInterval

namespace LowComplexityTorus

/-! ### 1. Closed-Union Homeomorphism Pasting and Jordan Boundary Extension -/

private lemma continuous_of_closed_cover_subtype {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {A₁ A₂ : Set X}
    (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂) {f : ↥(A₁ ∪ A₂) → Y}
    {f₁ : ↥A₁ → Y} {f₂ : ↥A₂ → Y} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (heq₁ : ∀ (x : ↥(A₁ ∪ A₂)) (hx : x.1 ∈ A₁), f x = f₁ ⟨x.1, hx⟩)
    (heq₂ : ∀ (x : ↥(A₁ ∪ A₂)) (hx : x.1 ∈ A₂), f x = f₂ ⟨x.1, hx⟩) :
    Continuous f := by
  let K₁ : Set ↥(A₁ ∪ A₂) := ((↑) : ↥(A₁ ∪ A₂) → X) ⁻¹' A₁
  let K₂ : Set ↥(A₁ ∪ A₂) := ((↑) : ↥(A₁ ∪ A₂) → X) ⁻¹' A₂
  have hK₁ : IsClosed K₁ := hA₁.preimage continuous_subtype_val
  have hK₂ : IsClosed K₂ := hA₂.preimage continuous_subtype_val
  have hcov : K₁ ∪ K₂ = univ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => x.2⟩
  have hc₁ : ContinuousOn f K₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcomp : K₁.domRestrict f =
        f₁ ∘ (fun y : K₁ => (⟨y.1.1, y.2⟩ : ↥A₁)) := by
      funext y
      exact heq₁ y.1 y.2
    rw [hcomp]
    exact hf₁.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  have hc₂ : ContinuousOn f K₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcomp : K₂.domRestrict f =
        f₂ ∘ (fun y : K₂ => (⟨y.1.1, y.2⟩ : ↥A₂)) := by
      funext y
      exact heq₂ y.1 y.2
    rw [hcomp]
    exact hf₂.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  rw [← continuousOn_univ, ← hcov]
  exact hc₁.union_of_isClosed hc₂ hK₁ hK₂

/-- Glue two homeomorphisms `φ₁ : A₁ ≃ₜ B₁` and `φ₂ : A₂ ≃ₜ B₂` between closed subsets whose
forward and backward maps agree on the overlaps `A₁ ∩ A₂` and `B₁ ∩ B₂`. -/
theorem exists_homeomorph_union_of_closed_agree {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A₁ A₂ : Set X} {B₁ B₂ : Set Y}
    (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂) (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂)
    (φ₁ : ↥A₁ ≃ₜ ↥B₁) (φ₂ : ↥A₂ ≃ₜ ↥B₂)
    (hfwd : ∀ x (hx₁ : x ∈ A₁) (hx₂ : x ∈ A₂), (φ₁ ⟨x, hx₁⟩ : Y) = (φ₂ ⟨x, hx₂⟩ : Y))
    (hbwd : ∀ y (hy₁ : y ∈ B₁) (hy₂ : y ∈ B₂), (φ₁.symm ⟨y, hy₁⟩ : X) = (φ₂.symm ⟨y, hy₂⟩ : X)) :
    ∃ φ : ↥(A₁ ∪ A₂) ≃ₜ ↥(B₁ ∪ B₂),
      (∀ x (hx : x ∈ A₁), (φ ⟨x, Or.inl hx⟩ : Y) = (φ₁ ⟨x, hx⟩ : Y)) ∧
      (∀ x (hx : x ∈ A₂), (φ ⟨x, Or.inr hx⟩ : Y) = (φ₂ ⟨x, hx⟩ : Y)) := by
  classical
  let fwd : ↥(A₁ ∪ A₂) → ↥(B₁ ∪ B₂) := fun x =>
    if hx : x.1 ∈ A₁ then ⟨(φ₁ ⟨x.1, hx⟩ : Y), Or.inl (φ₁ ⟨x.1, hx⟩).2⟩
    else ⟨(φ₂ ⟨x.1, x.2.resolve_left hx⟩ : Y), Or.inr (φ₂ ⟨x.1, x.2.resolve_left hx⟩).2⟩
  let bwd : ↥(B₁ ∪ B₂) → ↥(A₁ ∪ A₂) := fun y =>
    if hy : y.1 ∈ B₁ then ⟨(φ₁.symm ⟨y.1, hy⟩ : X), Or.inl (φ₁.symm ⟨y.1, hy⟩).2⟩
    else ⟨(φ₂.symm ⟨y.1, y.2.resolve_left hy⟩ : X), Or.inr (φ₂.symm ⟨y.1, y.2.resolve_left hy⟩).2⟩
  have hfwd₁ : ∀ (x : ↥(A₁ ∪ A₂)) (hx : x.1 ∈ A₁),
      fwd x = ⟨(φ₁ ⟨x.1, hx⟩ : Y), Or.inl (φ₁ ⟨x.1, hx⟩).2⟩ := fun x hx => by
    simp only [fwd, hx, ↓reduceDIte]
  have hfwd₂ : ∀ (x : ↥(A₁ ∪ A₂)) (hx : x.1 ∈ A₂),
      fwd x = ⟨(φ₂ ⟨x.1, hx⟩ : Y), Or.inr (φ₂ ⟨x.1, hx⟩).2⟩ := fun x hx => by
    apply Subtype.ext
    by_cases hx₁ : x.1 ∈ A₁
    · simp only [fwd, hx₁, ↓reduceDIte]
      exact hfwd x.1 hx₁ hx
    · simp only [fwd, hx₁, ↓reduceDIte]
  have hbwd₁ : ∀ (y : ↥(B₁ ∪ B₂)) (hy : y.1 ∈ B₁),
      bwd y = ⟨(φ₁.symm ⟨y.1, hy⟩ : X), Or.inl (φ₁.symm ⟨y.1, hy⟩).2⟩ := fun y hy => by
    simp only [bwd, hy, ↓reduceDIte]
  have hbwd₂ : ∀ (y : ↥(B₁ ∪ B₂)) (hy : y.1 ∈ B₂),
      bwd y = ⟨(φ₂.symm ⟨y.1, hy⟩ : X), Or.inr (φ₂.symm ⟨y.1, hy⟩).2⟩ := fun y hy => by
    apply Subtype.ext
    by_cases hy₁ : y.1 ∈ B₁
    · simp only [bwd, hy₁, ↓reduceDIte]
      exact hbwd y.1 hy₁ hy
    · simp only [bwd, hy₁, ↓reduceDIte]
  have hcont_fwd : Continuous fwd :=
    continuous_of_closed_cover_subtype hA₁ hA₂
      (f₁ := fun x => ⟨(φ₁ x : Y), Or.inl (φ₁ x).2⟩)
      (f₂ := fun x => ⟨(φ₂ x : Y), Or.inr (φ₂ x).2⟩)
      ((continuous_subtype_val.comp φ₁.continuous).subtype_mk _)
      ((continuous_subtype_val.comp φ₂.continuous).subtype_mk _)
      hfwd₁ hfwd₂
  have hcont_bwd : Continuous bwd :=
    continuous_of_closed_cover_subtype hB₁ hB₂
      (f₁ := fun y => ⟨(φ₁.symm y : X), Or.inl (φ₁.symm y).2⟩)
      (f₂ := fun y => ⟨(φ₂.symm y : X), Or.inr (φ₂.symm y).2⟩)
      ((continuous_subtype_val.comp φ₁.symm.continuous).subtype_mk _)
      ((continuous_subtype_val.comp φ₂.symm.continuous).subtype_mk _)
      hbwd₁ hbwd₂
  let φ : ↥(A₁ ∪ A₂) ≃ₜ ↥(B₁ ∪ B₂) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => by
        rcases x.2 with hx₁ | hx₂
        · rw [hfwd₁ x hx₁, hbwd₁ _ (φ₁ ⟨x.1, hx₁⟩).2]
          exact Subtype.ext (by simp)
        · rw [hfwd₂ x hx₂, hbwd₂ _ (φ₂ ⟨x.1, hx₂⟩).2]
          exact Subtype.ext (by simp)
      right_inv := fun y => by
        rcases y.2 with hy₁ | hy₂
        · rw [hbwd₁ y hy₁, hfwd₁ _ (φ₁.symm ⟨y.1, hy₁⟩).2]
          exact Subtype.ext (by simp)
        · rw [hbwd₂ y hy₂, hfwd₂ _ (φ₂.symm ⟨y.1, hy₂⟩).2]
          exact Subtype.ext (by simp)
      continuous_toFun := hcont_fwd
      continuous_invFun := hcont_bwd }
  exact ⟨φ,
    fun x hx => congrArg Subtype.val (hfwd₁ ⟨x, Or.inl hx⟩ hx),
    fun x hx => congrArg Subtype.val (hfwd₂ ⟨x, Or.inr hx⟩ hx)⟩

/-- Extend any homeomorphism `β : C₁ ≃ₜ C₂` between planar Jordan curves to a homeomorphism
between their filled hulls `filledHull C₁ ≃ₜ filledHull C₂`. -/
theorem exists_homeomorph_filledHull_of_boundary {C₁ C₂ : Set ℂ}
    (hC₁ : TauCeti.IsJordanCurve C₁) (hC₂ : TauCeti.IsJordanCurve C₂)
    (β : ↥C₁ ≃ₜ ↥C₂) :
    ∃ φ : ↥(TauCeti.filledHull C₁) ≃ₜ ↥(TauCeti.filledHull C₂),
      ∀ z : ↥C₁, (φ ⟨z.1, TauCeti.subset_filledHull z.2⟩ : ℂ) = (β z : ℂ) := by
  obtain ⟨p₁, hp₁⟩ := hC₁.nonempty_filledHull_sdiff
  obtain ⟨p₂, hp₂⟩ := hC₂.nonempty_filledHull_sdiff
  obtain ⟨g₁, hgc₁, -, -, hgs₁, -, e₁, he₁⟩ := hC₁.exists_homeomorph_closedBall_filledHull hp₁
  obtain ⟨g₂, hgc₂, -, -, hgs₂, -, e₂, he₂⟩ := hC₂.exists_homeomorph_closedBall_filledHull hp₂
  let s₁ : ↥(sphere (0 : ℂ) 1) ≃ₜ ↥C₁ :=
    Continuous.homeoOfEquivCompactToT2 (f := hgs₁.equiv g₁)
      ((hgc₁.mono sphere_subset_closedBall).mapsToRestrict hgs₁.mapsTo)
  let s₂ : ↥(sphere (0 : ℂ) 1) ≃ₜ ↥C₂ :=
    Continuous.homeoOfEquivCompactToT2 (f := hgs₂.equiv g₂)
      ((hgc₂.mono sphere_subset_closedBall).mapsToRestrict hgs₂.mapsTo)
  let τ : ↥(sphere (0 : ℂ) 1) ≃ₜ ↥(sphere (0 : ℂ) 1) := (s₁.trans β).trans s₂.symm
  have hmap : ∀ z : ↥(closedBall (0 : ℂ) 1), τ.sphereCone z.1 ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, τ.norm_sphereCone_apply]
    exact mem_closedBall_zero_iff.mp z.2
  have hmap_inv : ∀ z : ↥(closedBall (0 : ℂ) 1), τ.sphereCone.symm z.1 ∈ closedBall (0 : ℂ) 1 :=
    fun z => by
      rw [mem_closedBall_zero_iff, τ.sphereCone_symm, τ.symm.norm_sphereCone_apply]
      exact mem_closedBall_zero_iff.mp z.2
  let coneBall : ↥(closedBall (0 : ℂ) 1) ≃ₜ ↥(closedBall (0 : ℂ) 1) :=
    { toFun := fun z => ⟨τ.sphereCone z.1, hmap z⟩
      invFun := fun z => ⟨τ.sphereCone.symm z.1, hmap_inv z⟩
      left_inv := fun z => Subtype.ext (τ.sphereCone.symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext (τ.sphereCone.apply_symm_apply z.1)
      continuous_toFun := (τ.sphereCone.continuous.comp continuous_subtype_val).subtype_mk hmap
      continuous_invFun :=
        (τ.sphereCone.symm.continuous.comp continuous_subtype_val).subtype_mk hmap_inv }
  let φ : ↥(TauCeti.filledHull C₁) ≃ₜ ↥(TauCeti.filledHull C₂) :=
    (e₁.symm.trans coneBall).trans e₂
  refine ⟨φ, fun z => ?_⟩
  let u : ↥(sphere (0 : ℂ) 1) := s₁.symm z
  have hu_e₁ : e₁ ⟨u.1, sphere_subset_closedBall u.2⟩ = ⟨z.1, TauCeti.subset_filledHull z.2⟩ := by
    apply Subtype.ext
    rw [he₁]
    have hsu : (s₁ u : ℂ) = (z : ℂ) := congrArg Subtype.val (s₁.apply_symm_apply z)
    exact hsu
  have he₁_symm :
      e₁.symm ⟨z.1, TauCeti.subset_filledHull z.2⟩ = ⟨u.1, sphere_subset_closedBall u.2⟩ :=
    e₁.symm_apply_eq.mpr hu_e₁.symm
  have hcone : coneBall ⟨u.1, sphere_subset_closedBall u.2⟩ =
      ⟨(τ u : ℂ), sphere_subset_closedBall (τ u).2⟩ := by
    apply Subtype.ext
    exact τ.sphereCone_apply_coe u
  change (e₂ (coneBall (e₁.symm ⟨z.1, TauCeti.subset_filledHull z.2⟩)) : ℂ) = (β z : ℂ)
  rw [he₁_symm, hcone, he₂]
  have hs₂_eq : (s₂ (τ u) : ℂ) = (β z : ℂ) := by
    change (s₂ (s₂.symm (β (s₁ (s₁.symm z)))) : ℂ) = (β z : ℂ)
    rw [s₂.apply_symm_apply, s₁.apply_symm_apply]
  exact hs₂_eq

/-! ### 2. Crosscut Replacement Ambient Isotopy -/

private lemma filledHull_inter_eq_crosscut {p q : ℂ} {α₁ γ α₂ : Path p q}
    (h : TauCeti.IsThetaTriad α₁ γ α₂)
    (hcross : γ '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) :
    TauCeti.filledHull (range α₁ ∪ range γ) ∩ TauCeti.filledHull (range α₂ ∪ range γ) =
      range γ := by
  set C := range α₁ ∪ range α₂
  set C₁ := range α₁ ∪ range γ
  set C₂ := range α₂ ∪ range γ
  have hJC₁ : TauCeti.IsJordanCurve C₁ := h.isJordanCurve_union_left
  have hJC₂ : TauCeti.IsJordanCurve C₂ := h.symm₂₃.isJordanCurve_union_mid
  refine Subset.antisymm ?_
    (subset_inter (subset_union_right.trans TauCeti.subset_filledHull)
      (subset_union_right.trans TauCeti.subset_filledHull))
  rintro z ⟨hz₁, hz₂⟩
  have hnot₁ : z ∉ TauCeti.filledHull C₁ \ C₁ := by
    intro hin₁
    have hdisj := h.disjoint_inside_of_crosscut hcross
    have hz_in_C₂ : z ∈ C₂ := by
      by_contra hnotC₂
      exact disjoint_left.mp hdisj hin₁ ⟨hz₂, hnotC₂⟩
    have hcut := h.inside_sdiff_range_eq_union_of_crosscut hcross
    have hzin : z ∈ (TauCeti.filledHull C \ C) \ range γ := by
      rw [hcut]
      exact Or.inl hin₁
    rcases hz_in_C₂ with hα₂ | hγ
    · exact hzin.1.2 (Or.inr hα₂)
    · exact hzin.2 hγ
  have hnot₂ : z ∉ TauCeti.filledHull C₂ \ C₂ := by
    intro hin₂
    have hdisj := h.disjoint_inside_of_crosscut hcross
    have hz_in_C₁ : z ∈ C₁ := by
      by_contra hnotC₁
      exact disjoint_left.mp hdisj ⟨hz₁, hnotC₁⟩ hin₂
    have hcut := h.inside_sdiff_range_eq_union_of_crosscut hcross
    have hzin : z ∈ (TauCeti.filledHull C \ C) \ range γ := by
      rw [hcut]
      exact Or.inr hin₂
    rcases hz_in_C₁ with hα₁ | hγ
    · exact hzin.1.2 (Or.inl hα₁)
    · exact hzin.2 hγ
  have hzC₁ : z ∈ C₁ := by
    by_contra hnotC₁
    exact hnot₁ ⟨hz₁, hnotC₁⟩
  have hzC₂ : z ∈ C₂ := by
    by_contra hnotC₂
    exact hnot₂ ⟨hz₂, hnotC₂⟩
  rw [← h.union_inter_union_eq_range]
  exact ⟨hzC₁, hzC₂⟩

private def pathHomeoRange {p q : ℂ} (γ : Path p q) (hγ : Injective γ) :
    I ≃ₜ ↥(range γ) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun t : I => (⟨γ t, mem_range_self t⟩ : ↥(range γ)))
    ⟨fun _ _ h => hγ (congrArg Subtype.val h),
     fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩)
    (γ.continuous.subtype_mk _)

private lemma exists_boundary_homeo_of_crosscuts {p q : ℂ} {α γ₁ γ₂ : Path p q}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂)
    (hinter₁ : range α ∩ range γ₁ = {p, q}) (hinter₂ : range α ∩ range γ₂ = {p, q}) :
    ∃ β : ↥(range α ∪ range γ₁) ≃ₜ ↥(range α ∪ range γ₂),
      (∀ z (hz : z ∈ range α), (β ⟨z, Or.inl hz⟩ : ℂ) = z) ∧
      (∀ s : I, (β ⟨γ₁ s, Or.inr (mem_range_self s)⟩ : ℂ) = γ₂ s) := by
  let e₁ := pathHomeoRange γ₁ hγ₁
  let e₂ := pathHomeoRange γ₂ hγ₂
  let ψ : ↥(range γ₁) ≃ₜ ↥(range γ₂) := e₁.symm.trans e₂
  have hψ_apply : ∀ s : I, (ψ ⟨γ₁ s, mem_range_self s⟩ : ℂ) = γ₂ s := fun s => by
    change (e₂ (e₁.symm (e₁ s)) : ℂ) = γ₂ s
    rw [e₁.symm_apply_apply]
    rfl
  have hψ_symm : ∀ s : I, (ψ.symm ⟨γ₂ s, mem_range_self s⟩ : ℂ) = γ₁ s := fun s => by
    change (e₁ (e₂.symm (e₂ s)) : ℂ) = γ₁ s
    rw [e₂.symm_apply_apply]
    rfl
  have hclosed_α : IsClosed (range α) := (isCompact_range α.continuous).isClosed
  have hclosed₁ : IsClosed (range γ₁) := (isCompact_range γ₁.continuous).isClosed
  have hclosed₂ : IsClosed (range γ₂) := (isCompact_range γ₂.continuous).isClosed
  obtain ⟨β, hβ₁, hβ₂⟩ := exists_homeomorph_union_of_closed_agree
    hclosed_α hclosed₁ hclosed_α hclosed₂ (Homeomorph.refl ↥(range α)) ψ
    (fun z hzα hz₁ => by
      have hpq : z ∈ ({p, q} : Set ℂ) := hinter₁ ▸ ⟨hzα, hz₁⟩
      rcases hpq with rfl | rfl
      · simpa [γ₁.source, γ₂.source] using (hψ_apply 0).symm
      · simpa [γ₁.target, γ₂.target] using (hψ_apply 1).symm)
    (fun z hzα hz₂ => by
      have hpq : z ∈ ({p, q} : Set ℂ) := hinter₂ ▸ ⟨hzα, hz₂⟩
      rcases hpq with rfl | rfl
      · simpa [γ₁.source, γ₂.source] using (hψ_symm 0).symm
      · simpa [γ₁.target, γ₂.target] using (hψ_symm 1).symm)
  exact ⟨β, hβ₁, fun s => (hβ₂ (γ₁ s) (mem_range_self s)).trans (hψ_apply s)⟩

/-- **Crosscut replacement ambient isotopy.** Given two interior crosscuts `γ₁, γ₂ : Path p q` of
a Jordan domain `filledHull C \ C` (where `C = range α₁ ∪ range α₂`), there is an ambient isotopy
of `ℂ` fixing `(filledHull C \ C)ᶜ` pointwise at all times whose final homeomorphism maps `γ₁ s`
to `γ₂ s` for every `s : I`. -/
theorem exists_ambientIsotopy_crosscut_replace {p q : ℂ} {α₁ γ₁ γ₂ α₂ : Path p q}
    (h₁ : TauCeti.IsThetaTriad α₁ γ₁ α₂) (h₂ : TauCeti.IsThetaTriad α₁ γ₂ α₂)
    (hcross₁ : γ₁ '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂))
    (hcross₂ : γ₂ '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) :
    ∃ Φ : TauCeti.AmbientIsotopy ℂ,
      (∀ (t : I) (z : ℂ),
        z ∉ TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) →
          Φ.toContinuousMap (t, z) = z) ∧
      (∀ s : I, Φ.finalHomeomorph (γ₁ s) = γ₂ s) := by
  set C := range α₁ ∪ range α₂
  set C₁L := range α₁ ∪ range γ₁
  set C₁R := range α₂ ∪ range γ₁
  set C₂L := range α₁ ∪ range γ₂
  set C₂R := range α₂ ∪ range γ₂
  have hJC : TauCeti.IsJordanCurve C := h₁.isJordanCurve_union_right
  have hJC₁L : TauCeti.IsJordanCurve C₁L := h₁.isJordanCurve_union_left
  have hJC₁R : TauCeti.IsJordanCurve C₁R := h₁.symm₂₃.isJordanCurve_union_mid
  have hJC₂L : TauCeti.IsJordanCurve C₂L := h₂.isJordanCurve_union_left
  have hJC₂R : TauCeti.IsJordanCurve C₂R := h₂.symm₂₃.isJordanCurve_union_mid
  rcases TauCeti.isThetaTriad_iff.mp h₁ with ⟨_, hγ₁_inj, _, h1α₁γ₁, h1γ₁α₂, _⟩
  rcases TauCeti.isThetaTriad_iff.mp h₂ with ⟨_, hγ₂_inj, _, h2α₁γ₂, h2γ₂α₂, _⟩
  obtain ⟨βL, hβL_α, hβL_γ⟩ := exists_boundary_homeo_of_crosscuts hγ₁_inj hγ₂_inj h1α₁γ₁ h2α₁γ₂
  obtain ⟨βR, hβR_α, hβR_γ⟩ := exists_boundary_homeo_of_crosscuts hγ₁_inj hγ₂_inj
    (inter_comm _ _ |>.trans h1γ₁α₂) (inter_comm _ _ |>.trans h2γ₂α₂)
  obtain ⟨φL, hφL⟩ := exists_homeomorph_filledHull_of_boundary hJC₁L hJC₂L βL
  obtain ⟨φR, hφR⟩ := exists_homeomorph_filledHull_of_boundary hJC₁R hJC₂R βR
  have hclosed₁L : IsClosed (TauCeti.filledHull C₁L) := hJC₁L.isClosed.isClosed_filledHull
  have hclosed₁R : IsClosed (TauCeti.filledHull C₁R) := hJC₁R.isClosed.isClosed_filledHull
  have hclosed₂L : IsClosed (TauCeti.filledHull C₂L) := hJC₂L.isClosed.isClosed_filledHull
  have hclosed₂R : IsClosed (TauCeti.filledHull C₂R) := hJC₂R.isClosed.isClosed_filledHull
  have hinter₁ : TauCeti.filledHull C₁L ∩ TauCeti.filledHull C₁R = range γ₁ :=
    filledHull_inter_eq_crosscut h₁ hcross₁
  have hinter₂ : TauCeti.filledHull C₂L ∩ TauCeti.filledHull C₂R = range γ₂ :=
    filledHull_inter_eq_crosscut h₂ hcross₂
  have hφL_γ : ∀ s : I,
      (φL ⟨γ₁ s, TauCeti.subset_filledHull (Or.inr (mem_range_self s))⟩ : ℂ) = γ₂ s := fun s =>
    (hφL ⟨γ₁ s, Or.inr (mem_range_self s)⟩).trans (hβL_γ s)
  have hφR_γ : ∀ s : I,
      (φR ⟨γ₁ s, TauCeti.subset_filledHull (Or.inr (mem_range_self s))⟩ : ℂ) = γ₂ s := fun s =>
    (hφR ⟨γ₁ s, Or.inr (mem_range_self s)⟩).trans (hβR_γ s)
  have hφL_symm_γ : ∀ s : I,
      (φL.symm ⟨γ₂ s, TauCeti.subset_filledHull (Or.inr (mem_range_self s))⟩ : ℂ) = γ₁ s := by
    intro s
    have hEq : φL.symm ⟨γ₂ s, TauCeti.subset_filledHull (Or.inr (mem_range_self s))⟩ =
        ⟨γ₁ s, TauCeti.subset_filledHull (Or.inr (mem_range_self s))⟩ :=
      φL.symm_apply_eq.mpr (Subtype.ext (hφL_γ s).symm)
    exact congrArg Subtype.val hEq
  have hφR_symm_γ : ∀ s : I,
      (φR.symm ⟨γ₂ s, TauCeti.subset_filledHull (Or.inr (mem_range_self s))⟩ : ℂ) = γ₁ s := by
    intro s
    have hEq : φR.symm ⟨γ₂ s, TauCeti.subset_filledHull (Or.inr (mem_range_self s))⟩ =
        ⟨γ₁ s, TauCeti.subset_filledHull (Or.inr (mem_range_self s))⟩ :=
      φR.symm_apply_eq.mpr (Subtype.ext (hφR_γ s).symm)
    exact congrArg Subtype.val hEq
  obtain ⟨φU, hφU_L, hφU_R⟩ := exists_homeomorph_union_of_closed_agree
    hclosed₁L hclosed₁R hclosed₂L hclosed₂R φL φR
    (fun z hzL hzR => by
      have hzγ : z ∈ range γ₁ := hinter₁ ▸ ⟨hzL, hzR⟩
      rcases hzγ with ⟨s, rfl⟩
      exact (hφL_γ s).trans (hφR_γ s).symm)
    (fun z hzL hzR => by
      have hzγ : z ∈ range γ₂ := hinter₂ ▸ ⟨hzL, hzR⟩
      rcases hzγ with ⟨s, rfl⟩
      exact (hφL_symm_γ s).trans (hφR_symm_γ s).symm)
  have hunion₁ : TauCeti.filledHull C₁L ∪ TauCeti.filledHull C₁R = TauCeti.filledHull C :=
    (h₁.filledHull_eq_union_of_crosscut hcross₁).symm
  have hunion₂ : TauCeti.filledHull C₂L ∪ TauCeti.filledHull C₂R = TauCeti.filledHull C :=
    (h₂.filledHull_eq_union_of_crosscut hcross₂).symm
  let φ : ↥(TauCeti.filledHull C) ≃ₜ ↥(TauCeti.filledHull C) :=
    ((Homeomorph.setCongr hunion₁.symm).trans φU).trans (Homeomorph.setCongr hunion₂)
  have hφ_C : ∀ z : ↥(TauCeti.filledHull C), z.1 ∈ C → (φ z : ℂ) = z.1 := by
    intro z hzC
    rcases hzC with hα₁ | hα₂
    · have hzL : z.1 ∈ TauCeti.filledHull C₁L := TauCeti.subset_filledHull (Or.inl hα₁)
      have h1 : (φ z : ℂ) = (φU ⟨z.1, Or.inl hzL⟩ : ℂ) := rfl
      rw [h1, hφU_L z.1 hzL, hφL ⟨z.1, Or.inl hα₁⟩, hβL_α z.1 hα₁]
    · have hzR : z.1 ∈ TauCeti.filledHull C₁R := TauCeti.subset_filledHull (Or.inl hα₂)
      have h1 : (φ z : ℂ) = (φU ⟨z.1, Or.inr hzR⟩ : ℂ) := rfl
      rw [h1, hφU_R z.1 hzR, hφR ⟨z.1, Or.inl hα₂⟩, hβR_α z.1 hα₂]
  have hφ_γ : ∀ s : I,
      (φ ⟨γ₁ s,
        hunion₁ ▸ Or.inl (TauCeti.subset_filledHull (Or.inr (mem_range_self s)))⟩ : ℂ) = γ₂ s := by
    intro s
    have hzL : γ₁ s ∈ TauCeti.filledHull C₁L :=
      TauCeti.subset_filledHull (Or.inr (mem_range_self s))
    exact (hφU_L (γ₁ s) hzL).trans (hφL_γ s)
  obtain ⟨e, heS, heB, heD⟩ := hJC.exists_homeomorph_image_sphere
  let eD : ↥(closedBall (0 : ℂ) 1) ≃ₜ ↥(TauCeti.filledHull C) :=
    (e.image (closedBall (0 : ℂ) 1)).trans (Homeomorph.setCongr heD)
  have heD_coe : ∀ w : ↥(closedBall (0 : ℂ) 1), (eD w : ℂ) = e w.1 := fun _ => rfl
  let ψ : ↥(closedBall (0 : ℂ) 1) ≃ₜ ↥(closedBall (0 : ℂ) 1) := (eD.trans φ).trans eD.symm
  have hψ_fix : ∀ w : ↥(closedBall (0 : ℂ) 1), ‖(w : ℂ)‖ = 1 → ψ w = w := by
    intro w hw
    apply eD.injective
    apply Subtype.ext
    have hew : e w.1 ∈ C := heS ▸ ⟨w.1, mem_sphere_zero_iff_norm.mpr hw, rfl⟩
    change (eD (eD.symm (φ (eD w))) : ℂ) = (eD w : ℂ)
    rw [eD.apply_symm_apply]
    exact hφ_C (eD w) hew
  let ΨBall : TauCeti.AmbientIsotopy ℂ :=
    (ψ.extendClosedBall hψ_fix).alexanderIsotopy 2 (ψ.norm_extendClosedBall_sub_le hψ_fix)
  let Φ : TauCeti.AmbientIsotopy ℂ := ΨBall.transport e
  refine ⟨Φ, ?_, ?_⟩
  · intro t z hz
    dsimp only [Φ]
    rw [TauCeti.AmbientIsotopy.transport_apply]
    have hge : (1 : ℝ) ≤ ‖e.symm z‖ := by
      by_contra hlt
      push Not at hlt
      have hball : e.symm z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
      have hzin : z ∈ TauCeti.filledHull C \ C := by
        rw [← heB]
        exact ⟨e.symm z, hball, e.apply_symm_apply z⟩
      exact hz hzin
    have hfix : ΨBall.toContinuousMap (t, e.symm z) = e.symm z :=
      Homeomorph.alexanderIsotopy_apply_of_le_norm _ _ _
        (fun x hx => ψ.extendClosedBall_of_one_le hψ_fix hx) t (t.2.2.trans hge)
    rw [hfix, e.apply_symm_apply]
  · intro s
    dsimp only [Φ]
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      TauCeti.AmbientIsotopy.transport_apply]
    have hmem : γ₁ s ∈ TauCeti.filledHull C :=
      hunion₁ ▸ Or.inl (TauCeti.subset_filledHull (Or.inr (mem_range_self s)))
    have hcb : e.symm (γ₁ s) ∈ closedBall (0 : ℂ) 1 := by
      have : γ₁ s ∈ e '' closedBall (0 : ℂ) 1 := heD.symm ▸ hmem
      rcases this with ⟨w, hw, hwe⟩
      rwa [← hwe, e.symm_apply_apply]
    have hΨ1 : ΨBall.toContinuousMap (1, e.symm (γ₁ s)) =
        (ψ.extendClosedBall hψ_fix) (e.symm (γ₁ s)) := by
      rw [← TauCeti.AmbientIsotopy.final_apply, Homeomorph.alexanderIsotopy_final]
    rw [hΨ1]
    have hext : (ψ.extendClosedBall hψ_fix) (e.symm (γ₁ s)) =
        (ψ ⟨e.symm (γ₁ s), hcb⟩ : ℂ) :=
      ψ.extendClosedBall_coe hψ_fix ⟨e.symm (γ₁ s), hcb⟩
    rw [hext]
    have hew : eD ⟨e.symm (γ₁ s), hcb⟩ = ⟨γ₁ s, hmem⟩ := Subtype.ext (e.apply_symm_apply (γ₁ s))
    have hfinal : e (ψ ⟨e.symm (γ₁ s), hcb⟩ : ℂ) = (φ ⟨γ₁ s, hmem⟩ : ℂ) := by
      rw [← heD_coe, ← hew]
      change (eD (eD.symm (φ (eD ⟨e.symm (γ₁ s), hcb⟩))) : ℂ) = _
      rw [eD.apply_symm_apply]
    rw [hfinal]
    exact hφ_γ s

/-! ### 3. Explicit Disc Möbius Automorphism and Carathéodory Analytic Crosscut -/

private lemma exists_disc_mobius_endpoints {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    ∃ M : ℂ → ℂ, ContinuousOn M (closedBall 0 1) ∧ DifferentiableOn ℂ M (ball 0 1) ∧
      MapsTo M (ball 0 1) (ball 0 1) ∧ MapsTo M (closedBall 0 1) (closedBall 0 1) ∧
      InjOn M (closedBall 0 1) ∧ M (-1) = u ∧ M 1 = v := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  let θ₁ : ℝ := Complex.arg u
  have hexp₁ : Complex.exp ((θ₁ : ℂ) * Complex.I) = u := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul] at h
    exact h
  let w : ℂ := v / u
  have hw_norm : ‖w‖ = 1 := by simp [w, hv, hu]
  have hw_ne1 : w ≠ 1 := fun h => huv ((div_eq_one_iff_eq hu0).mp h).symm
  let δ₀ : ℝ := Complex.arg w
  have hexp_w : Complex.exp ((δ₀ : ℂ) * Complex.I) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm, Complex.ofReal_one, one_mul] at h
    exact h
  have hδ₀_ne : δ₀ ≠ 0 := by
    intro h0
    have : w = 1 := by rw [← hexp_w, h0]; simp
    exact hw_ne1 this
  let δ : ℝ := if 0 < δ₀ then δ₀ else δ₀ + 2 * Real.pi
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · exact h
    · linarith [Complex.neg_pi_lt_arg w]
  have hδ_lt : δ < 2 * Real.pi := by
    dsimp only [δ]
    split_ifs with h
    · linarith [Complex.arg_le_pi w]
    · push Not at h
      have hlt : δ₀ < 0 := lt_of_le_of_ne h hδ₀_ne
      linarith
  have hexp_δ : Complex.exp ((δ : ℂ) * Complex.I) = w := by
    dsimp only [δ]
    split_ifs with h
    · exact hexp_w
    · push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      exact hexp_w
  let α : ℝ := θ₁ + δ / 2
  let β : ℝ := δ / 2
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hβ_lt : β < Real.pi := by dsimp only [β]; linarith
  have hsin_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt
  let a : ℝ := Real.cos β / (1 + Real.sin β)
  have hdenom_pos : 0 < 1 + Real.sin β := by linarith
  have ha_sq_lt : a ^ 2 < 1 := by
    dsimp only [a]
    rw [div_pow, div_lt_one (pow_pos hdenom_pos 2)]
    have hsc := Real.sin_sq_add_cos_sq β
    nlinarith
  have ha_abs_lt : |a| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    exact ha_sq_lt
  let rot : ℂ := Complex.exp (((α - Real.pi / 2 : ℝ) : ℂ) * Complex.I)
  have hrot_norm : ‖rot‖ = 1 := Complex.norm_exp_ofReal_mul_I (α - Real.pi / 2)
  have hrot_ne : rot ≠ 0 := Complex.exp_ne_zero _
  let M : ℂ → ℂ := fun z => rot * (-z + (a : ℂ) * Complex.I) / (1 + (a : ℂ) * Complex.I * z)
  have hden_ne : ∀ z ∈ closedBall (0 : ℂ) 1, (1 : ℂ) + (a : ℂ) * Complex.I * z ≠ 0 := by
    intro z hz h0
    have hle : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have h1 : ‖(a : ℂ) * Complex.I * z‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      calc |a| * ‖z‖ ≤ |a| * 1 := mul_le_mul_of_nonneg_left hle (abs_nonneg a)
        _ = |a| := mul_one _
        _ < 1 := ha_abs_lt
    have hEq : (a : ℂ) * Complex.I * z = -1 := eq_neg_of_add_eq_zero_right h0
    rw [hEq, norm_neg, norm_one] at h1
    exact lt_irrefl 1 h1
  have hnormSq_id : ∀ z : ℂ,
      Complex.normSq (1 + (a : ℂ) * Complex.I * z) -
        Complex.normSq (-z + (a : ℂ) * Complex.I) =
      (1 - a ^ 2) * (1 - Complex.normSq z) := by
    intro z
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hM_cont : ContinuousOn M (closedBall 0 1) := by
    refine ContinuousOn.div ?_ ?_ hden_ne
    · exact continuousOn_const.mul (continuousOn_id.neg.add continuousOn_const)
    · exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have hM_diff : DifferentiableOn ℂ M (ball 0 1) := by
    refine DifferentiableOn.div ?_ ?_ (fun z hz => hden_ne z (ball_subset_closedBall hz))
    · exact (differentiableOn_const _).mul (differentiableOn_id.neg.add (differentiableOn_const _))
    · exact (differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id)
  have hM_ball : MapsTo M (ball 0 1) (ball 0 1) := by
    intro z hz
    have hz_mem : z ∈ ball (0 : ℂ) 1 := hz
    rw [mem_ball_zero_iff] at hz ⊢
    have hns : Complex.normSq z < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    have hdiff : 0 < Complex.normSq (1 + (a : ℂ) * Complex.I * z) -
        Complex.normSq (-z + (a : ℂ) * Complex.I) := by
      rw [hnormSq_id z]
      exact mul_pos (by linarith) (by linarith)
    have hden0 : 0 < ‖(1 : ℂ) + (a : ℂ) * Complex.I * z‖ :=
      norm_pos_iff.mpr (hden_ne z (ball_subset_closedBall hz_mem))
    have hlt_sq : ‖-z + (a : ℂ) * Complex.I‖ ^ 2 < ‖(1 : ℂ) + (a : ℂ) * Complex.I * z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      linarith
    have hlt : ‖-z + (a : ℂ) * Complex.I‖ < ‖(1 : ℂ) + (a : ℂ) * Complex.I * z‖ := by
      nlinarith [norm_nonneg (-z + (a : ℂ) * Complex.I)]
    simp only [M, norm_div, norm_mul, hrot_norm, one_mul]
    exact (div_lt_one hden0).mpr hlt
  have hM_cb : MapsTo M (closedBall 0 1) (closedBall 0 1) := by
    intro z hz
    have hz_mem : z ∈ closedBall (0 : ℂ) 1 := hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    have hns : Complex.normSq z ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    have hdiff : 0 ≤ Complex.normSq (1 + (a : ℂ) * Complex.I * z) -
        Complex.normSq (-z + (a : ℂ) * Complex.I) := by
      rw [hnormSq_id z]
      exact mul_nonneg (by linarith) (by linarith)
    have hden0 : 0 < ‖(1 : ℂ) + (a : ℂ) * Complex.I * z‖ := norm_pos_iff.mpr (hden_ne z hz_mem)
    have hle_sq : ‖-z + (a : ℂ) * Complex.I‖ ^ 2 ≤ ‖(1 : ℂ) + (a : ℂ) * Complex.I * z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      linarith
    have hle : ‖-z + (a : ℂ) * Complex.I‖ ≤ ‖(1 : ℂ) + (a : ℂ) * Complex.I * z‖ := by
      nlinarith [norm_nonneg (-z + (a : ℂ) * Complex.I)]
    simp only [M, norm_div, norm_mul, hrot_norm, one_mul]
    exact (div_le_one hden0).mpr hle
  have hM_inj : InjOn M (closedBall 0 1) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hd₁ := hden_ne z₁ hz₁
    have hd₂ := hden_ne z₂ hz₂
    have hEq' : rot * (-z₁ + (a : ℂ) * Complex.I) * (1 + (a : ℂ) * Complex.I * z₂) =
        rot * (-z₂ + (a : ℂ) * Complex.I) * (1 + (a : ℂ) * Complex.I * z₁) := by
      have hdiv := (div_eq_div_iff hd₁ hd₂).mp hEq
      exact hdiv
    have hcancel : (-z₁ + (a : ℂ) * Complex.I) * (1 + (a : ℂ) * Complex.I * z₂) =
        (-z₂ + (a : ℂ) * Complex.I) * (1 + (a : ℂ) * Complex.I * z₁) :=
      mul_left_cancel₀ hrot_ne (by linear_combination hEq')
    have hfactor : ((1 - a ^ 2 : ℝ) : ℂ) * (z₁ - z₂) = 0 := by
      push_cast
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      linear_combination -hcancel - (a : ℂ) ^ 2 * (z₁ - z₂) * hI2
    have h1a : ((1 - a ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left h1a)
  have halg_neg : ((1 : ℂ) + (a : ℂ) * Complex.I) / (1 - (a : ℂ) * Complex.I) =
      Complex.exp (((Real.pi / 2 - β : ℝ) : ℂ) * Complex.I) := by
    have hd : (1 : ℂ) - (a : ℂ) * Complex.I ≠ 0 := by
      simpa [mul_neg, sub_eq_add_neg] using hden_ne (-1) (by simp)
    rw [div_eq_iff hd, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    have hsc := Real.sin_sq_add_cos_sq β
    have ha_mul : a * (1 + Real.sin β) = Real.cos β :=
      div_mul_cancel₀ _ hdenom_pos.ne'
    have hre : Real.sin β + a * Real.cos β = 1 := by
      have : (Real.sin β + a * Real.cos β) * (1 + Real.sin β) = 1 * (1 + Real.sin β) := by
        linear_combination Real.cos β * ha_mul + hsc
      exact mul_right_cancel₀ hdenom_pos.ne' this
    have him : Real.cos β - a * Real.sin β = a := by
      linarith [ha_mul]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_im, Complex.mul_im, Complex.sub_im]
      linarith
    · simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_im, Complex.mul_im, Complex.sub_im]
      linarith
  have halg_pos : ((-1 : ℂ) + (a : ℂ) * Complex.I) / (1 + (a : ℂ) * Complex.I) =
      Complex.exp (((Real.pi / 2 + β : ℝ) : ℂ) * Complex.I) := by
    have hd : (1 : ℂ) + (a : ℂ) * Complex.I ≠ 0 := by
      simpa using hden_ne 1 (by simp)
    rw [div_eq_iff hd, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      add_comm (Real.pi / 2) β, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    have hsc := Real.sin_sq_add_cos_sq β
    have ha_mul : a * (1 + Real.sin β) = Real.cos β :=
      div_mul_cancel₀ _ hdenom_pos.ne'
    have hre : -Real.sin β - a * Real.cos β = -1 := by
      have : (Real.sin β + a * Real.cos β) * (1 + Real.sin β) = 1 * (1 + Real.sin β) := by
        linear_combination Real.cos β * ha_mul + hsc
      linarith [mul_right_cancel₀ hdenom_pos.ne' this]
    have him : Real.cos β - a * Real.sin β = a := by linarith [ha_mul]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_im, Complex.mul_im]
      linarith
    · simp only [Complex.add_re, Complex.mul_re, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_im, Complex.mul_im, Complex.neg_im]
      linarith
  have hM_neg1 : M (-1) = u := by
    have h1 : M (-1) = rot * (((1 : ℂ) + (a : ℂ) * Complex.I) / (1 - (a : ℂ) * Complex.I)) := by
      dsimp only [M]
      ring
    rw [h1, halg_neg]
    dsimp only [rot]
    rw [← Complex.exp_add]
    have hangle : (((α - Real.pi / 2 : ℝ) : ℂ) * Complex.I +
        ((Real.pi / 2 - β : ℝ) : ℂ) * Complex.I) = ((θ₁ : ℂ) * Complex.I) := by
      push_cast [α, β]
      ring
    rw [hangle, hexp₁]
  have hM_pos1 : M 1 = v := by
    have h1 : M 1 = rot * (((-1 : ℂ) + (a : ℂ) * Complex.I) / (1 + (a : ℂ) * Complex.I)) := by
      dsimp only [M]
      ring
    rw [h1, halg_pos]
    dsimp only [rot]
    rw [← Complex.exp_add]
    have hangle : (((α - Real.pi / 2 : ℝ) : ℂ) * Complex.I +
        ((Real.pi / 2 + β : ℝ) : ℂ) * Complex.I) =
        ((θ₁ : ℂ) * Complex.I + (δ : ℂ) * Complex.I) := by
      push_cast [α, β]
      ring
    rw [hangle, Complex.exp_add, hexp₁, hexp_δ]
    exact mul_div_cancel₀ v hu0
  exact ⟨M, hM_cont, hM_diff, hM_ball, hM_cb, hM_inj, hM_neg1, hM_pos1⟩

/-- **Carathéodory analytic crosscut.** For any Jordan curve `C = range α₁ ∪ range α₂` formed by
two internally disjoint injective paths `α₁, α₂ : Path p q`, there exist an interior crosscut
`γ : Path p q` and a function `g : ℂ → ℂ` holomorphic on `ball 0 1` such that
`γ s = g ((2 * s - 1 : ℝ) : ℂ)` for all `s : I`. -/
theorem exists_analytic_crosscut {p q : ℂ} {α₁ α₂ : Path p q}
    (hα₁ : Injective α₁) (hα₂ : Injective α₂) (hinter : range α₁ ∩ range α₂ = {p, q}) :
    ∃ (γ : Path p q) (g : ℂ → ℂ),
      TauCeti.IsThetaTriad α₁ γ α₂ ∧
      γ '' Ioo (0 : I) 1 ⊆
        TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) ∧
      DifferentiableOn ℂ g (ball 0 1) ∧
      (∀ s : I, γ s = g (((2 * (s : ℝ) - 1 : ℝ) : ℂ))) := by
  set C := range α₁ ∪ range α₂
  have hJC : TauCeti.IsJordanCurve C :=
    TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hα₁ hα₂ hinter
  obtain ⟨z₀, hz₀⟩ := hJC.nonempty_filledHull_sdiff
  obtain ⟨g₀, hg₀_cont, hg₀_diff, hg₀_ball, hg₀_sph, -, e₀, he₀⟩ :=
    hJC.exists_homeomorph_closedBall_filledHull hz₀
  have hpC : p ∈ C := Or.inl α₁.source_mem_range
  have hqC : q ∈ C := Or.inl α₁.target_mem_range
  obtain ⟨u, hu_sph, hgu⟩ := hg₀_sph.surjOn hpC
  obtain ⟨v, hv_sph, hgv⟩ := hg₀_sph.surjOn hqC
  have hpq : p ≠ q := fun h =>
    zero_ne_one (congrArg Subtype.val (hα₁ (α₁.source.trans (h.trans α₁.target.symm))))
  have huv : u ≠ v := fun h => hpq (hgu.symm.trans ((congrArg g₀ h).trans hgv))
  obtain ⟨M, hM_cont, hM_diff, hM_ball, hM_cb, hM_inj, hM_neg1, hM_pos1⟩ :=
    exists_disc_mobius_endpoints (mem_sphere_zero_iff_norm.mp hu_sph)
      (mem_sphere_zero_iff_norm.mp hv_sph) huv
  let g : ℂ → ℂ := g₀ ∘ M
  have hg_cont : ContinuousOn g (closedBall 0 1) := hg₀_cont.comp hM_cont hM_cb
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := hg₀_diff.comp hM_diff hM_ball
  have hg₀_inj : InjOn g₀ (closedBall 0 1) := fun x hx y hy hxy =>
    congrArg Subtype.val
      (e₀.injective (Subtype.ext ((he₀ ⟨x, hx⟩).trans (hxy.trans (he₀ ⟨y, hy⟩).symm))))
  have hg_inj : InjOn g (closedBall 0 1) := hg₀_inj.comp hM_inj hM_cb
  let emb : I → ℂ := fun s => (((2 * (s : ℝ) - 1 : ℝ) : ℂ))
  have hemb_cont : Continuous emb :=
    Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  have hemb_cb : ∀ s : I, emb s ∈ closedBall (0 : ℂ) 1 := fun s => by
    rw [mem_closedBall_zero_iff]
    simp only [emb, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [s.2.1, s.2.2]
  have hemb_ball : ∀ s ∈ Ioo (0 : I) 1, emb s ∈ ball (0 : ℂ) 1 := fun s hs => by
    rw [mem_ball_zero_iff]
    simp only [emb, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have h0 : (0 : ℝ) < (s : ℝ) := hs.1
    have h1 : (s : ℝ) < 1 := hs.2
    constructor <;> linarith
  have hemb_inj : Injective emb := fun s₁ s₂ h => by
    have hre := Complex.ofReal_injective h
    exact Subtype.ext (by linarith)
  let γ : Path p q :=
    { toFun := fun s => g (emb s)
      continuous_toFun := hg_cont.comp_continuous hemb_cont hemb_cb
      source' := by
        change g₀ (M (((2 * (0 : ℝ) - 1 : ℝ) : ℂ))) = p
        have h0 : (((2 * (0 : ℝ) - 1 : ℝ) : ℂ)) = -1 := by norm_num
        rw [h0, hM_neg1, hgu]
      target' := by
        change g₀ (M (((2 * (1 : ℝ) - 1 : ℝ) : ℂ))) = q
        have h1 : (((2 * (1 : ℝ) - 1 : ℝ) : ℂ)) = 1 := by norm_num
        rw [h1, hM_pos1, hgv] }
  have hγ_inj : Injective γ := fun s₁ s₂ h =>
    hemb_inj (hg_inj (hemb_cb s₁) (hemb_cb s₂) h)
  have hcross : γ '' Ioo (0 : I) 1 ⊆ TauCeti.filledHull C \ C := by
    rintro _ ⟨s, hs, rfl⟩
    exact hg₀_ball.mapsTo (hM_ball (hemb_ball s hs))
  have hinter₁γ : range α₁ ∩ range γ = {p, q} := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨hz₁, ⟨s, rfl⟩⟩
      by_cases hs0 : s = 0
      · subst hs0; exact Or.inl γ.source
      · by_cases hs1 : s = 1
        · subst hs1; exact Or.inr γ.target
        · have hsIoo : s ∈ Ioo (0 : I) 1 :=
            ⟨lt_of_le_of_ne (unitInterval.nonneg s) (Ne.symm hs0),
             lt_of_le_of_ne (unitInterval.le_one s) hs1⟩
          exact absurd (Or.inl hz₁) (hcross ⟨s, hsIoo, rfl⟩).2
    · rintro z (rfl | rfl)
      · exact ⟨α₁.source_mem_range, γ.source_mem_range⟩
      · exact ⟨α₁.target_mem_range, γ.target_mem_range⟩
  have hinterγ₂ : range γ ∩ range α₂ = {p, q} := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨⟨s, rfl⟩, hz₂⟩
      by_cases hs0 : s = 0
      · subst hs0; exact Or.inl γ.source
      · by_cases hs1 : s = 1
        · subst hs1; exact Or.inr γ.target
        · have hsIoo : s ∈ Ioo (0 : I) 1 :=
            ⟨lt_of_le_of_ne (unitInterval.nonneg s) (Ne.symm hs0),
             lt_of_le_of_ne (unitInterval.le_one s) hs1⟩
          exact absurd (Or.inr hz₂) (hcross ⟨s, hsIoo, rfl⟩).2
    · rintro z (rfl | rfl)
      · exact ⟨γ.source_mem_range, α₂.source_mem_range⟩
      · exact ⟨γ.target_mem_range, α₂.target_mem_range⟩
  exact ⟨γ, g, TauCeti.isThetaTriad_iff.mpr ⟨hα₁, hγ_inj, hα₂, hinter₁γ, hinterγ₂, hinter⟩,
    hcross, hg_diff, fun _ => rfl⟩

/-! ### 4. Real-Analytic Critical Values and Level-Set Finiteness -/

/-- If `g : ℂ → ℂ` is holomorphic on `ball 0 1`, then `s ↦ (g (2s - 1)).im` is real-analytic on
`(0, 1)`. -/
theorem analyticOnNhd_im_of_holomorphic {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) :
    AnalyticOnNhd ℝ (fun s : ℝ => (g (((2 * s - 1 : ℝ) : ℂ))).im) (Ioo (0 : ℝ) 1) := by
  let φ : ℝ → ℂ := fun s => (((2 * s - 1 : ℝ) : ℂ))
  have hg_an : AnalyticOnNhd ℝ g (ball 0 1) :=
    (hg.analyticOnNhd isOpen_ball).restrictScalars
  have hlin : AnalyticOnNhd ℝ φ (Ioo (0 : ℝ) 1) := by
    have h1 : AnalyticOnNhd ℝ (fun s : ℝ => 2 * s - 1) (Ioo (0 : ℝ) 1) :=
      ((analyticOnNhd_const.mul analyticOnNhd_id).sub analyticOnNhd_const)
    exact fun s hs => (Complex.ofRealCLM.analyticAt _).comp (h1 s hs)
  intro s hs
  have hmem : φ s ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    simp only [φ, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hcomp : AnalyticAt ℝ (g ∘ φ) s := (hg_an (φ s) hmem).comp (hlin s hs)
  exact (Complex.imCLM.analyticAt ((g ∘ φ) s)).comp hcomp

/-- If `g : ℂ → ℂ` is holomorphic on `ball 0 1`, then `s ↦ (g (2s - 1)).re` is real-analytic on
`(0, 1)`. -/
theorem analyticOnNhd_re_of_holomorphic {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) :
    AnalyticOnNhd ℝ (fun s : ℝ => (g (((2 * s - 1 : ℝ) : ℂ))).re) (Ioo (0 : ℝ) 1) := by
  let φ : ℝ → ℂ := fun s => (((2 * s - 1 : ℝ) : ℂ))
  have hg_an : AnalyticOnNhd ℝ g (ball 0 1) :=
    (hg.analyticOnNhd isOpen_ball).restrictScalars
  have hlin : AnalyticOnNhd ℝ φ (Ioo (0 : ℝ) 1) := by
    have h1 : AnalyticOnNhd ℝ (fun s : ℝ => 2 * s - 1) (Ioo (0 : ℝ) 1) :=
      ((analyticOnNhd_const.mul analyticOnNhd_id).sub analyticOnNhd_const)
    exact fun s hs => (Complex.ofRealCLM.analyticAt _).comp (h1 s hs)
  intro s hs
  have hmem : φ s ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    simp only [φ, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hcomp : AnalyticAt ℝ (g ∘ φ) s := (hg_an (φ s) hmem).comp (hlin s hs)
  exact (Complex.reCLM.analyticAt ((g ∘ φ) s)).comp hcomp

private lemma finite_zeros_Icc_of_analyticOnNhd {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo (0 : ℝ) 1))
    (hne : ∃ s ∈ Ioo (0 : ℝ) 1, f s ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    Set.Finite {s ∈ Icc a b | f s = 0} := by
  by_contra hinf
  have hsub : {s ∈ Icc a b | f s = 0} ⊆ Icc a b := fun _ hs => hs.1
  have hinf' : Set.Infinite {s ∈ Icc a b | f s = 0} := hinf
  obtain ⟨s₀, hs₀_mem, hs₀_acc⟩ := hinf'.exists_accPt_of_subset_isCompact isCompact_Icc hsub
  have hs₀_Ioo : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha hs₀_mem.1, lt_of_le_of_lt hs₀_mem.2 hb⟩
  have hfreq : ∃ᶠ s in 𝓝[≠] s₀, f s = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hs₀_acc).mono fun s hs => hs.2
  have hzero : EqOn f 0 (Ioo (0 : ℝ) 1) :=
    hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioo hs₀_Ioo hfreq
  obtain ⟨s₁, hs₁_mem, hs₁_ne⟩ := hne
  exact hs₁_ne (hzero hs₁_mem)

/-- A real-analytic function `f : ℝ → ℝ` on `(0, 1)` has at most countably many critical values
`{y | ∃ s ∈ (0, 1), f s = y ∧ deriv f s = 0}` (covering both constant and non-constant `f`). -/
theorem countable_criticalValues_of_analytic {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo (0 : ℝ) 1)) :
    Set.Countable {y : ℝ | ∃ s ∈ Ioo (0 : ℝ) 1, f s = y ∧ deriv f s = 0} := by
  by_cases hconst : ∀ s ∈ Ioo (0 : ℝ) 1, deriv f s = 0
  · have hdiff : DifferentiableOn ℝ f (Ioo (0 : ℝ) 1) := hf.differentiableOn
    have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have hsub : {y : ℝ | ∃ s ∈ Ioo (0 : ℝ) 1, f s = y ∧ deriv f s = 0} ⊆ {f (1 / 2)} := by
      rintro y ⟨s, hs, rfl, -⟩
      exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hconst hs hmid
    exact (Set.countable_singleton _).mono hsub
  · push Not at hconst
    have hderiv_an : AnalyticOnNhd ℝ (deriv f) (Ioo (0 : ℝ) 1) := hf.deriv
    have hcrit_count : Set.Countable {s ∈ Ioo (0 : ℝ) 1 | deriv f s = 0} := by
      have hcov : {s ∈ Ioo (0 : ℝ) 1 | deriv f s = 0} ⊆
          ⋃ n : ℕ, {s ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) | deriv f s = 0} := by
        rintro s ⟨⟨hs0, hs1⟩, hds⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / s) (1 / (1 - s)))
        refine mem_iUnion.mpr ⟨n, ⟨?_, ?_⟩, hds⟩
        · have hn1 : 1 / s < (n : ℝ) + 3 := lt_of_le_of_lt (le_max_left _ _) (by linarith)
          have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
          exact (div_le_iff₀ hpos).mpr (by
            have := (div_lt_iff₀ hs0).mp hn1
            linarith)
        · have hn2 : 1 / (1 - s) < (n : ℝ) + 3 := lt_of_le_of_lt (le_max_right _ _) (by linarith)
          have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
          have h1s : 0 < 1 - s := by linarith
          have hlt := (div_lt_iff₀ h1s).mp hn2
          have hle : 1 / ((n : ℝ) + 3) ≤ 1 - s := (div_le_iff₀ hpos).mpr (by linarith)
          linarith
      refine (Set.countable_iUnion fun n : ℕ => ?_).mono hcov
      have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      exact (finite_zeros_Icc_of_analyticOnNhd hderiv_an hconst
        (by positivity) (by linarith [div_pos one_pos hpos])).countable
    have himg : {y : ℝ | ∃ s ∈ Ioo (0 : ℝ) 1, f s = y ∧ deriv f s = 0} =
        f '' {s ∈ Ioo (0 : ℝ) 1 | deriv f s = 0} := by
      ext y
      simp only [mem_ofPred_eq, mem_image]
      exact ⟨fun ⟨s, hs, hfy, hd⟩ => ⟨s, ⟨hs, hd⟩, hfy⟩,
        fun ⟨s, ⟨hs, hd⟩, hfy⟩ => ⟨s, hs, hfy, hd⟩⟩
    rw [himg]
    exact hcrit_count.image f

/-- Away from critical values, a real-analytic function `f : ℝ → ℝ` on `(0, 1)` takes any value `y`
only finitely many times on each compact subinterval `[a, b] ⊆ (0, 1)`. -/
theorem finite_preimage_Icc_of_analytic {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo (0 : ℝ) 1)) {y : ℝ}
    (hy : y ∉ {y : ℝ | ∃ s ∈ Ioo (0 : ℝ) 1, f s = y ∧ deriv f s = 0})
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    Set.Finite {s ∈ Icc a b | f s = y} := by
  have hsub_an : AnalyticOnNhd ℝ (fun s => f s - y) (Ioo (0 : ℝ) 1) :=
    hf.sub analyticOnNhd_const
  have hne : ∃ s ∈ Ioo (0 : ℝ) 1, f s - y ≠ 0 := by
    by_contra hall
    push Not at hall
    have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have hconst : ∀ s ∈ Ioo (0 : ℝ) 1, f s = y := fun s hs => sub_eq_zero.mp (hall s hs)
    have hev : f =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ => y :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hmid) hconst
    have hd : deriv f (1 / 2) = 0 := by
      rw [hev.deriv.eq_of_nhds, deriv_const]
    exact hy ⟨1 / 2, hmid, hconst (1 / 2) hmid, hd⟩
  have hfin := finite_zeros_Icc_of_analyticOnNhd hsub_an hne ha hb
  convert hfin using 1
  ext s
  simp [sub_eq_zero]

end LowComplexityTorus

end
