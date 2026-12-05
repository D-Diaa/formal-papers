module

public import PaperLib.Topology.SurfaceMappingClass.GeodesicChord
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicGeodesic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
public import TauCeti.Analysis.Complex.UpperHalfPlane.HalfPlane

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Geodesic Intersection Surgery on Closed Hyperbolic Surfaces

Hyperbolic-geometry surgery tools on `HyperbolicSurface g hg` (`g ≥ 2`): disjoint boundary
endpoints of distinct axes, half-plane nesting, lift-cover intersection upper bounds, crossing
signs, and geodesic intersection surgery (`exists_surgery_curve_of_inter_ge_three_or_same_sign`).
-/

public section
noncomputable section

open Complex Filter Metric Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

private abbrev P2 := PSL(2, ℝ)

private abbrev Γ (g : ℕ) (hg : 2 ≤ g) := hyperbolicSurfaceGroup g hg

private abbrev Surf (g : ℕ) (hg : 2 ≤ g) := HyperbolicSurface g hg

private abbrev SimpleAxis {g : ℕ} (hg : 2 ≤ g) {γ : P2} (hγ : γ ∈ Γ g hg) (hne : γ ≠ 1) : Prop :=
  ∀ δ ∈ Γ g hg, δ • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne ∨
    Disjoint (δ • hyperbolicAxis g hg γ hγ hne) (hyperbolicAxis g hg γ hγ hne)

private lemma mem_cgs_of_gl {g : ℕ} (hg : 2 ≤ g) {γ : P2} (hγ : γ ∈ Γ g hg) (hne : γ ≠ 1) (t : ℝ) :
    hyperbolicSurfaceProj g hg (geodesicLine (hyperbolicAxisFrame g hg γ hγ hne) t) ∈
      closedGeodesicSet hg γ hγ hne := by
  rw [closedGeodesicSet_eq_image_hyperbolicAxis]; exact ⟨_, ⟨t, rfl⟩, rfl⟩

/-! ### Section 1: Disjoint Boundary Endpoints for Distinct Hyperbolic Axes -/

private lemma smul_eq_self_iff_mem_axisEndpoints {g : ℕ} (hg : 2 ≤ g) {γ : P2}
    (hγ : γ ∈ Γ g hg) (hne : γ ≠ 1) (p : OnePoint ℝ) :
    γ • p = p ↔ p = hyperbolicAxisFrame g hg γ hγ hne • ((0 : ℝ) : OnePoint ℝ) ∨
      p = hyperbolicAxisFrame g hg γ hγ hne • (∞ : OnePoint ℝ) := by
  set h := hyperbolicAxisFrame g hg γ hγ hne; set ℓ := hyperbolicTranslationLength g hg γ hγ hne
  have hℓ := hyperbolicTranslationLength_pos g hg γ hγ hne
  have hconj := eq_conj_dilation_hyperbolicAxisFrame g hg γ hγ hne
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · set q := h⁻¹ • p
    have hq : ((dilation ℓ : SL(2, ℝ)) : P2) • q = q := by
      rw [show ((dilation ℓ : SL(2, ℝ)) : P2) • q = (h⁻¹ * γ) • p by
        dsimp only [q]; rw [← mul_smul]; congr 1; rw [hconj]; dsimp only [h, ℓ]; group,
        mul_smul, hp]
    cases hqeq : q with
    | infty => right; rw [← smul_inv_smul h p]; change h • q = _; rw [hqeq]
    | coe x =>
      left; rw [hqeq, dilation_smul_coe, OnePoint.coe_eq_coe] at hq
      have hx0 : x = 0 := by_contra fun hx ↦
        (Real.one_lt_exp_iff.mpr hℓ).ne' (mul_right_cancel₀ hx (by linarith))
      rw [← smul_inv_smul h p]; change h • q = _; rw [hqeq, hx0]
  · rcases hp with rfl | rfl <;> rw [hconj, mul_smul, mul_smul, inv_smul_smul] <;>
      simp only [dilation_smul_zero, dilation_smul_infty] <;> rfl

private lemma trace_commutator_upperTriangular {A₁ A₂ : SL(2, ℝ)}
    (h₁ : A₁ 1 0 = 0) (h₂ : A₂ 1 0 = 0) :
    Matrix.trace (A₁ * A₂ * A₁⁻¹ * A₂⁻¹ : SL(2, ℝ)).1 = 2 := by
  have hd : ∀ M : SL(2, ℝ), M 1 0 = 0 → M 0 0 * M 1 1 = 1 := fun M hM ↦ by
    have := M.prop; rwa [Matrix.det_fin_two, hM, mul_zero, sub_zero] at this
  have hinv : ∀ M : SL(2, ℝ), M 1 0 = 0 → M⁻¹ 1 0 = 0 ∧ M⁻¹ 0 0 = M 1 1 ∧ M⁻¹ 1 1 = M 0 0 :=
    fun M hM ↦ ⟨by simp [SL2_inv_expl, hM], by simp [SL2_inv_expl], by simp [SL2_inv_expl]⟩
  have hmul : ∀ X Y : SL(2, ℝ), X 1 0 = 0 → Y 1 0 = 0 →
      (X * Y) 1 0 = 0 ∧ (X * Y) 0 0 = X 0 0 * Y 0 0 ∧ (X * Y) 1 1 = X 1 1 * Y 1 1 := fun X Y hX hY ↦
    ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hX, hY],
     by simp [Matrix.mul_apply, Fin.sum_univ_two, hY],
     by simp [Matrix.mul_apply, Fin.sum_univ_two, hX]⟩
  obtain ⟨hi10, hi1_00, hi1_11⟩ := hinv A₁ h₁; obtain ⟨hi20, hi2_00, hi2_11⟩ := hinv A₂ h₂
  obtain ⟨h12_10, h12_00, h12_11⟩ := hmul A₁ A₂ h₁ h₂
  obtain ⟨h123_10, h123_00, h123_11⟩ := hmul (A₁ * A₂) A₁⁻¹ h12_10 hi10
  obtain ⟨_, h00, h11⟩ := hmul (A₁ * A₂ * A₁⁻¹) A₂⁻¹ h123_10 hi20
  rw [Matrix.trace_fin_two]; change (A₁ * A₂ * A₁⁻¹ * A₂⁻¹) 0 0 + (A₁ * A₂ * A₁⁻¹ * A₂⁻¹) 1 1 = 2
  rw [h00, h123_00, h12_00, hi1_00, hi2_00, h11, h123_11, h12_11, hi1_11, hi2_11,
    show A₁ 0 0 * A₂ 0 0 * A₁ 1 1 * A₂ 1 1 + A₁ 1 1 * A₂ 1 1 * A₁ 0 0 * A₂ 0 0 =
      2 * ((A₁ 0 0 * A₁ 1 1) * (A₂ 0 0 * A₂ 1 1)) by ring, hd A₁ h₁, hd A₂ h₂]; norm_num

/-- Two nontrivial deck elements in `hyperbolicSurfaceGroup g hg` with distinct hyperbolic axes
have disjoint boundary endpoint pairs in `OnePoint ℝ`. -/
theorem axes_disjoint_endpoints_of_ne_axis {g : ℕ} (hg : 2 ≤ g) {γ₁ γ₂ : PSL(2, ℝ)}
    (hγ₁ : γ₁ ∈ hyperbolicSurfaceGroup g hg) (hne₁ : γ₁ ≠ 1)
    (hγ₂ : γ₂ ∈ hyperbolicSurfaceGroup g hg) (hne₂ : γ₂ ≠ 1)
    (hne_ax : hyperbolicAxis g hg γ₁ hγ₁ hne₁ ≠ hyperbolicAxis g hg γ₂ hγ₂ hne₂) :
    Disjoint
      ({hyperbolicAxisFrame g hg γ₁ hγ₁ hne₁ • ((0 : ℝ) : OnePoint ℝ),
        hyperbolicAxisFrame g hg γ₁ hγ₁ hne₁ • (∞ : OnePoint ℝ)} : Set (OnePoint ℝ))
      ({hyperbolicAxisFrame g hg γ₂ hγ₂ hne₂ • ((0 : ℝ) : OnePoint ℝ),
        hyperbolicAxisFrame g hg γ₂ hγ₂ hne₂ • (∞ : OnePoint ℝ)} : Set (OnePoint ℝ)) := by
  rw [Set.disjoint_left]; intro η hη₁ hη₂
  have hfix₁ := (smul_eq_self_iff_mem_axisEndpoints hg hγ₁ hne₁ η).mpr hη₁
  have hfix₂ := (smul_eq_self_iff_mem_axisEndpoints hg hγ₂ hne₂ η).mpr hη₂
  obtain ⟨u, hu⟩ : ∃ u : P2, u • η = ∞ := by
    cases η with
    | infty => exact ⟨1, one_smul _ _⟩
    | coe x =>
      obtain ⟨v, _, hv⟩ := exists_smul_zero_eq_and_smul_infty_eq (OnePoint.coe_ne_infty x).symm
      exact ⟨v⁻¹, inv_smul_eq_iff.mpr hv.symm⟩
  obtain ⟨U, hU⟩ := QuotientGroup.mk_surjective u
  obtain ⟨A₁, hA₁⟩ := QuotientGroup.mk_surjective (u * γ₁ * u⁻¹)
  obtain ⟨A₂, hA₂⟩ := QuotientGroup.mk_surjective (u * γ₂ * u⁻¹)
  let C : SL(2, ℝ) := U⁻¹ * (A₁ * A₂ * A₁⁻¹ * A₂⁻¹) * U
  have hC_mk : (C : P2) = γ₁ * γ₂ * γ₁⁻¹ * γ₂⁻¹ := by
    change ((U⁻¹ * (A₁ * A₂ * A₁⁻¹ * A₂⁻¹) * U : SL(2, ℝ)) : P2) = _
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hU, hA₁, hA₂]; group
  have hC_tr : Matrix.trace C.1 = 2 := by
    change Matrix.trace ((U⁻¹ : SL(2, ℝ)).1 * (A₁ * A₂ * A₁⁻¹ * A₂⁻¹ : SL(2, ℝ)).1 * U.1) = 2
    rw [Matrix.trace_mul_cycle, show U.1 * (U⁻¹ : SL(2, ℝ)).1 = 1 from
      by change (U * U⁻¹ : SL(2, ℝ)).1 = 1; rw [mul_inv_cancel]; rfl, Matrix.one_mul]
    exact trace_commutator_upperTriangular
      ((mk_smul_infty_eq_infty_iff A₁).mp <| by
        rw [hA₁, mul_smul, mul_smul, ← hu, inv_smul_smul, hfix₁])
      ((mk_smul_infty_eq_infty_iff A₂).mp <| by
        rw [hA₂, mul_smul, mul_smul, ← hu, inv_smul_smul, hfix₂])
  have hcomm : γ₁ * γ₂ * γ₁⁻¹ * γ₂⁻¹ = 1 := by_contra fun hne_c ↦ by
    have hlt := two_lt_abs_trace_of_mem_hyperbolicSurfaceGroup hg (hC_mk ▸ (Γ g hg).mul_mem
      ((Γ g hg).mul_mem ((Γ g hg).mul_mem hγ₁ hγ₂) ((Γ g hg).inv_mem hγ₁)) ((Γ g hg).inv_mem hγ₂))
      (hC_mk.symm ▸ hne_c); rw [hC_tr] at hlt; norm_num at hlt
  have hconj_eq : γ₁ * γ₂ * γ₁⁻¹ = γ₂ := by
    rw [show γ₁ * γ₂ * γ₁⁻¹ = (γ₁ * γ₂ * γ₁⁻¹ * γ₂⁻¹) * γ₂ by group, hcomm, one_mul]
  exact hne_ax (hyperbolicAxis_eq_of_smul_eq hg hγ₁ hne₁ <| by
    rw [← hyperbolicAxis_def, smul_hyperbolicAxis_eq_conj hg hγ₂ hne₂ hγ₁]
    simp only [hconj_eq]).symm

/-! ### Section 2: Half-Plane Nesting and Axis Intersection -/

private lemma re_smul_mk (A : SL(2, ℝ)) (z : ℍ) :
    ((A : P2) • z).re = ((A 0 0 * z.re + A 0 1) * (A 1 0 * z.re + A 1 1) +
      A 0 0 * A 1 0 * z.im ^ 2) / ((A 1 0 * z.re + A 1 1) ^ 2 + (A 1 0 * z.im) ^ 2) := by
  rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.re, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Complex.div_re, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply, Complex.add_im,
    Complex.mul_im, zero_mul, sub_zero, add_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  rw [← add_div]; congr 1 <;> ring

private lemma denom_pos_of_sl (A : SL(2, ℝ)) (z : ℍ) :
    0 < (A 1 0 * z.re + A 1 1) ^ 2 + (A 1 0 * z.im) ^ 2 := by
  by_contra hle
  have hc : A 1 0 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [sq_nonneg (A 1 0 * z.re + A 1 1)]))).resolve_right z.im_pos.ne'
  have hd : A 1 1 = 0 := by
    have h0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (A 1 0 * z.im)] :
      (A 1 0 * z.re + A 1 1) ^ 2 = 0); rwa [hc, zero_mul, zero_add] at h0
  have hdet := A.prop
  rw [Matrix.det_fin_two, hc, hd, mul_zero, mul_zero, sub_zero] at hdet; exact zero_ne_one hdet

private lemma endpoints_pair_eq_of_range_eq {h₁ h₂ : P2}
    (h : Set.range (geodesicLine h₁) = Set.range (geodesicLine h₂)) :
    ({h₁ • ((0 : ℝ) : OnePoint ℝ), h₁ • (∞ : OnePoint ℝ)} : Set (OnePoint ℝ)) =
      {h₂ • ((0 : ℝ) : OnePoint ℝ), h₂ • (∞ : OnePoint ℝ)} := by
  rcases eq_mul_dilation_or_pslS_of_range_geodesicLine_eq h with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · simp only [mul_smul, dilation_smul_zero, dilation_smul_infty]
  · simp only [mul_smul, dilation_smul_zero, dilation_smul_infty, pslS_smul_zero, pslS_smul_infty]
    exact Set.pair_comm _ _

private lemma halfPlane_nesting_inter_axis_of_frame {g : ℕ} (hg : 2 ≤ g) {γ γ₀ h₀ : P2}
    (hγ : γ ∈ Γ g hg) (hne : γ ≠ 1) (hγ₀ : γ₀ ∈ Γ g hg) (hne₀ : γ₀ ≠ 1)
    (hL₀ : Set.range (geodesicLine h₀) = hyperbolicAxis g hg γ₀ hγ₀ hne₀)
    (hL : γ • Set.range (geodesicLine h₀) ⊆ leftHalfPlane h₀)
    (hH : γ • leftHalfPlane h₀ ⊆ leftHalfPlane h₀) :
    (hyperbolicAxis g hg γ hγ hne ∩ Set.range (geodesicLine h₀)).Nonempty := by
  let k : P2 := h₀⁻¹ * γ * h₀; obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective k
  set a := A 0 0; set b := A 0 1; set c := A 1 0; set d := A 1 1
  have hdet : a * d - b * c = 1 := by have := A.prop; rwa [Matrix.det_fin_two] at this
  have hconj_lhp : ∀ z : ℍ, γ • (h₀ • z) ∈ leftHalfPlane h₀ → (k • z).re < 0 := fun z hz ↦ by
    change k • z ∈ {w : ℍ | w.re < 0}; rw [← leftHalfPlane_one]; change (h₀⁻¹ * γ * h₀) • z ∈ _
    rw [mul_smul, mul_smul, ← inv_mul_cancel h₀, ← smul_leftHalfPlane]; exact ⟨_, hz, rfl⟩
  have hkL : ∀ z : ℍ, z.re = 0 → (k • z).re < 0 := fun z hz ↦ hconj_lhp z <| hL ⟨h₀ • z,
    ⟨Real.log z.im, by
      rw [show geodesicLine h₀ (Real.log z.im) = h₀ • geodesicLine 1 (Real.log z.im) by
        rw [smul_geodesicLine, mul_one]]
      congr 1; exact UpperHalfPlane.ext (by
        rw [geodesicLine_def, one_smul]
        exact Complex.ext (by simp [hz]) (by simp [Real.exp_log z.im_pos]))⟩, rfl⟩
  have hkH : ∀ z : ℍ, z.re < 0 → (k • z).re < 0 := fun z hz ↦
    hconj_lhp z (hH ⟨h₀ • z, by rw [leftHalfPlane_def]; exact ⟨z, hz, rfl⟩, rfl⟩)
  have hγL₀_ne : γ • hyperbolicAxis g hg γ₀ hγ₀ hne₀ ≠ hyperbolicAxis g hg γ₀ hγ₀ hne₀ :=
    fun heq ↦ Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine h₀)
      (hL (by rw [hL₀, heq, ← hL₀]; exact ⟨0, rfl⟩)) ⟨0, rfl⟩
  have hax_ne : hyperbolicAxis g hg γ hγ hne ≠ hyperbolicAxis g hg γ₀ hγ₀ hne₀ :=
    fun heq ↦ hγL₀_ne (by rw [← heq, smul_hyperbolicAxis_self])
  have hend_h0 : ({h₀ • ((0 : ℝ) : OnePoint ℝ), h₀ • (∞ : OnePoint ℝ)} : Set (OnePoint ℝ)) =
      {hyperbolicAxisFrame g hg γ₀ hγ₀ hne₀ • ((0 : ℝ) : OnePoint ℝ),
       hyperbolicAxisFrame g hg γ₀ hγ₀ hne₀ • (∞ : OnePoint ℝ)} :=
    endpoints_pair_eq_of_range_eq (by rw [hL₀, hyperbolicAxis_def])
  have hdisj1 := axes_disjoint_endpoints_of_ne_axis hg hγ hne hγ₀ hne₀ hax_ne
  rw [← hend_h0] at hdisj1; have hcm : γ * γ₀ * γ⁻¹ ∈ Γ g hg :=
    (Γ g hg).mul_mem ((Γ g hg).mul_mem hγ hγ₀) ((Γ g hg).inv_mem hγ)
  have hcn : γ * γ₀ * γ⁻¹ ≠ 1 := fun h1 ↦ hne₀ (by
    have h' : γ⁻¹ * (γ * γ₀ * γ⁻¹) * γ = 1 := by rw [h1]; group
    simpa [mul_assoc] using h')
  have hcax := (smul_hyperbolicAxis_eq_conj hg hγ₀ hne₀ hγ).symm
  have hdisj2 := axes_disjoint_endpoints_of_ne_axis hg hcm hcn hγ₀ hne₀ (hcax ▸ hγL₀_ne)
  rw [← hend_h0, ← endpoints_pair_eq_of_range_eq
    (by rw [← smul_range_geodesicLine, hL₀, ← hcax, hyperbolicAxis_def])] at hdisj2
  have hγk : ∀ p : OnePoint ℝ, (γ * h₀) • p = h₀ • (k • p) := fun p ↦ by
    rw [← mul_smul]; congr 1; dsimp only [k]; group
  have hc0 : c ≠ 0 := fun hc ↦ Set.disjoint_left.mp hdisj1
    ((smul_eq_self_iff_mem_axisEndpoints hg hγ hne (h₀ • ∞)).mp <| by
      rw [← mul_smul, hγk, ← hA, (mk_smul_infty_eq_infty_iff A).mpr hc]) (Or.inr rfl)
  have hb0 : b ≠ 0 := fun hb ↦ Set.disjoint_left.mp hdisj1
    ((smul_eq_self_iff_mem_axisEndpoints hg hγ hne (h₀ • (0 : ℝ))).mp <| by
      rw [← mul_smul, hγk, ← hA]; congr 1; exact mk_smul_zero_eq_coe_iff.mpr ⟨fun hd ↦ by
        rw [show d = 0 from hd, mul_zero, hb, zero_mul, sub_zero] at hdet; norm_num at hdet,
        by simp [b, hb]⟩) (Or.inl rfl)
  have ha0 : a ≠ 0 := fun ha ↦ Set.disjoint_left.mp hdisj2 (Or.inr rfl) (Or.inl <| by
    rw [hγk, ← hA]; congr 1; exact mk_smul_infty_eq_coe_iff.mpr ⟨hc0, by simp [a, ha]⟩)
  have hd0 : d ≠ 0 := fun hd ↦ Set.disjoint_left.mp hdisj2 (Or.inl rfl) (Or.inr <| by
    rw [hγk, ← hA]; congr 1; exact (mk_smul_zero_eq_infty_iff A).mpr hd)
  have hnum_y : ∀ y : ℝ, 0 < y → a * c * y ^ 2 + b * d < 0 := fun y hy ↦ by
    let z : ℍ := ⟨(y : ℂ) * Complex.I, by simp [hy]⟩
    have hlt := hkL z (by change ((y : ℂ) * Complex.I).re = 0; simp)
    have hden := denom_pos_of_sl A z; rw [← hA, re_smul_mk] at hlt
    simp only [show z.re = 0 from by change ((y : ℂ) * Complex.I).re = 0; simp,
      show z.im = y from by change ((y : ℂ) * Complex.I).im = y; simp] at hlt hden
    linarith [(div_neg_iff.mp hlt).elim (fun hp ↦ absurd hp.2 (not_lt.mpr hden.le)) And.left]
  have hac : a * c < 0 := (lt_or_gt_of_ne (mul_ne_zero ha0 hc0)).resolve_right fun h ↦ by
    let y : ℝ := 1 + |b * d| / (a * c)
    have hy1 : 1 ≤ y := by linarith [div_nonneg (abs_nonneg (b * d)) h.le]
    have hmy : a * c * y = a * c + |b * d| := by dsimp only [y]; field_simp [h.ne']
    have hnn : 0 ≤ (a * c) * y * (y - 1) := mul_nonneg (mul_nonneg h.le (by linarith)) (by linarith)
    linarith [hnum_y y (by linarith), hmy, h, neg_le_abs (b * d)]
  have hbd : b * d < 0 := (lt_or_gt_of_ne (mul_ne_zero hb0 hd0)).resolve_right fun h ↦ by
    let y : ℝ := b * d / (b * d + |a * c| + 1)
    have hden : 0 < b * d + |a * c| + 1 := by linarith [abs_nonneg (a * c)]
    have hy0 : 0 < y := div_pos h hden
    have hy1 : y < 1 := (div_lt_one hden).mpr (by linarith [abs_nonneg (a * c)])
    have h1 : |a * c| * y < b * d := by
      rw [show |a * c| * y = |a * c| * (b * d) / (b * d + |a * c| + 1) by dsimp only [y]; ring,
        div_lt_iff₀ hden]; nlinarith [abs_nonneg (a * c)]
    linarith [hnum_y y hy0,
      (by nlinarith [neg_le_abs (a * c), abs_nonneg (a * c)] : 0 < a * c * y ^ 2 + b * d)]
  have hcd : c * d < 0 := (lt_or_gt_of_ne (mul_ne_zero hc0 hd0)).resolve_right fun h ↦ by
    let δ : ℝ := 1 / (1 - 4 * (a * c)); have h14 : 0 < 1 - 4 * (a * c) := by linarith
    have hδ : 0 < δ := one_div_pos.mpr h14; let x : ℝ := -d / c - δ; have hx : x < 0 := by
      have hdc : 0 < d / c :=
        (show d / c = (c * d) / c ^ 2 by field_simp [hc0]) ▸ div_pos h (sq_pos_of_ne_zero hc0)
      dsimp only [x]; rw [neg_div]; linarith
    let z : ℍ := ⟨(x : ℂ) + (δ : ℂ) * Complex.I, by simp [hδ]⟩
    have hzre : z.re = x := by change ((x : ℂ) + (δ : ℂ) * Complex.I).re = x; simp
    have hzim : z.im = δ := by change ((x : ℂ) + (δ : ℂ) * Complex.I).im = δ; simp
    have hlt := hkH z (hzre.symm ▸ hx); have hden := denom_pos_of_sl A z
    rw [← hA, re_smul_mk, hzre, hzim] at hlt; rw [hzre, hzim] at hden
    have hnum_neg : (a * x + b) * (c * x + d) + a * c * δ ^ 2 < 0 :=
      (div_neg_iff.mp hlt).elim (fun hp ↦ absurd hp.2 (not_lt.mpr hden.le)) And.left
    have hnum_eq : (a * x + b) * (c * x + d) + a * c * δ ^ 2 = δ * (1 + 2 * (a * c) * δ) := by
      rw [show c * x + d = -(c * δ) by dsimp only [x]; field_simp [hc0]; ring,
        show a * x + b = -(1 / c) - a * δ by dsimp only [x]; field_simp [hc0]; linarith [hdet]]
      field_simp [hc0]; ring
    have h14δ : (1 - 4 * (a * c)) * δ = 1 := mul_one_div_cancel h14.ne'
    linarith [mul_pos hδ (pos_of_mul_pos_right
      (by nlinarith : 0 < (1 - 4 * (a * c)) * (1 + 2 * (a * c) * δ)) h14.le)]
  have hbc : 0 < b * c := pos_of_mul_pos_left ((show (b * c) * d ^ 2 = (b * d) * (c * d) by ring) ▸
    mul_pos_of_neg_of_neg hbd hcd) (sq_nonneg d)
  let Δ : ℝ := (d - a) ^ 2 + 4 * (b * c)
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith [sq_nonneg (d - a)]
  have hsqΔ : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le; have hfix_pm : ∀ s : ℝ, s ^ 2 = Δ →
      k • (((a - d + s) / (2 * c) : ℝ) : OnePoint ℝ) = ((a - d + s) / (2 * c) : ℝ) := fun s hs ↦ by
    set r : ℝ := (a - d + s) / (2 * c); have hr : c * r ^ 2 + (d - a) * r - b = 0 := by
      rw [show c * r ^ 2 + (d - a) * r - b = (s ^ 2 - Δ) / (4 * c) by
        dsimp only [r, Δ]; field_simp [hc0]; ring, hs, sub_self, zero_div]
    have hcr : c * r + d ≠ 0 := fun h0 ↦ one_div_ne_zero hc0 <| by
      rwa [show r = -d / c by field_simp [hc0]; linarith,
        show c * (-d / c) ^ 2 + (d - a) * (-d / c) - b = (a * d - b * c) / c by
          field_simp [hc0]; ring, hdet] at hr
    rw [← hA, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    simp only [show ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * r +
      ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 from hcr, ↓reduceIte,
      OnePoint.coe_eq_coe]
    change (a * r + b) / (c * r + d) = r; rw [div_eq_iff hcr]; linarith
  let r₁ : ℝ := (a - d + (-Real.sqrt Δ)) / (2 * c); let r₂ : ℝ := (a - d + Real.sqrt Δ) / (2 * c)
  have hr_ne : r₁ ≠ r₂ := fun heq ↦ (div_ne_zero (Real.sqrt_pos.mpr hΔ).ne' hc0) <| by
    have : r₂ - r₁ = Real.sqrt Δ / c := by dsimp only [r₁, r₂]; field_simp [hc0]; ring
    rw [heq, sub_self] at this; exact this.symm
  have hr_prod : r₁ * r₂ < 0 := by
    rw [show r₁ * r₂ = -(b * c) / c ^ 2 by
      dsimp only [r₁, r₂]
      rw [show ((a - d + -Real.sqrt Δ) / (2 * c)) * ((a - d + Real.sqrt Δ) / (2 * c)) =
        ((a - d) ^ 2 - Real.sqrt Δ ^ 2) / (4 * c ^ 2) by ring, hsqΔ]
      dsimp only [Δ]; field_simp [hc0]; ring]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hbc) (sq_pos_of_ne_zero hc0)
  set hγf := hyperbolicAxisFrame g hg γ hγ hne; have hmem_r : ∀ r : ℝ, k • (r : OnePoint ℝ) = r →
      (r : OnePoint ℝ) = (h₀⁻¹ * hγf) • ((0 : ℝ) : OnePoint ℝ) ∨
        (r : OnePoint ℝ) = (h₀⁻¹ * hγf) • (∞ : OnePoint ℝ) := fun r hr ↦
    ((smul_eq_self_iff_mem_axisEndpoints hg hγ hne (h₀ • r)).mp (by rw [← mul_smul, hγk, hr])).imp
      (fun h0 ↦ by rw [mul_smul, ← h0, inv_smul_smul])
      (fun hi ↦ by rw [mul_smul, ← hi, inv_smul_smul])
  have hlink : EndpointsLink (onePointCayleyEquiv ((1 : P2) • ((0 : ℝ) : OnePoint ℝ)))
      (onePointCayleyEquiv ((1 : P2) • (∞ : OnePoint ℝ)))
      (onePointCayleyEquiv ((h₀⁻¹ * hγf) • ((0 : ℝ) : OnePoint ℝ)))
      (onePointCayleyEquiv ((h₀⁻¹ * hγf) • (∞ : OnePoint ℝ))) := by
    simp only [one_smul, endpointsLink_zero_infty_iff]
    rcases hmem_r r₁ (hfix_pm (-Real.sqrt Δ) (by rw [neg_sq, hsqΔ])) with h1 | h1 <;>
      rcases hmem_r r₂ (hfix_pm (Real.sqrt Δ) hsqΔ) with h2 | h2
    · exact absurd (OnePoint.coe_eq_coe.mp (h1.trans h2.symm)) hr_ne
    · exact ⟨r₁, r₂, h1.symm, h2.symm, hr_prod⟩
    · exact ⟨r₂, r₁, h2.symm, h1.symm, by linarith⟩
    · exact absurd (OnePoint.coe_eq_coe.mp (h1.trans h2.symm)) hr_ne
  obtain ⟨z, hz1, hz2⟩ := (geodesicLine_inter_nonempty_iff_endpointsLink (fun heq ↦ hax_ne <| by
    rw [hyperbolicAxis_def, ← hL₀]; change Set.range (geodesicLine hγf) = _
    rw [← mul_inv_cancel_left h₀ hγf, ← smul_range_geodesicLine, ← heq,
      smul_range_geodesicLine, mul_one])).mpr hlink
  exact ⟨h₀ • z, by
    rw [hyperbolicAxis_def]; change h₀ • z ∈ Set.range (geodesicLine hγf)
    rw [← mul_inv_cancel_left h₀ hγf, ← smul_range_geodesicLine]; exact ⟨z, hz2, rfl⟩,
    by rw [← mul_one h₀, ← smul_range_geodesicLine]; exact ⟨z, hz1, by rw [mul_one]⟩⟩

/-- If `γ` maps both the geodesic axis of `γ₀` and its `leftHalfPlane` into its `leftHalfPlane`,
then `hyperbolicAxis γ` intersects the axis of `γ₀`. -/
theorem halfPlane_nesting_inter_axis {g : ℕ} (hg : 2 ≤ g) {γ γ₀ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1)
    (hγ₀ : γ₀ ∈ hyperbolicSurfaceGroup g hg) (hne₀ : γ₀ ≠ 1)
    (hL : γ • Set.range (geodesicLine (hyperbolicAxisFrame g hg γ₀ hγ₀ hne₀)) ⊆
      leftHalfPlane (hyperbolicAxisFrame g hg γ₀ hγ₀ hne₀))
    (hH : γ • leftHalfPlane (hyperbolicAxisFrame g hg γ₀ hγ₀ hne₀) ⊆
      leftHalfPlane (hyperbolicAxisFrame g hg γ₀ hγ₀ hne₀)) :
    (hyperbolicAxis g hg γ hγ hne ∩
      Set.range (geodesicLine (hyperbolicAxisFrame g hg γ₀ hγ₀ hne₀))).Nonempty :=
  halfPlane_nesting_inter_axis_of_frame hg hγ hne hγ₀ hne₀
    (hyperbolicAxis_def g hg γ₀ hγ₀ hne₀).symm hL hH

/-- Companion of `halfPlane_nesting_inter_axis` for `rightHalfPlane`. -/
theorem halfPlane_nesting_right_inter_axis {g : ℕ} (hg : 2 ≤ g) {γ γ₀ : PSL(2, ℝ)}
    (hγ : γ ∈ hyperbolicSurfaceGroup g hg) (hne : γ ≠ 1)
    (hγ₀ : γ₀ ∈ hyperbolicSurfaceGroup g hg) (hne₀ : γ₀ ≠ 1)
    (hL : γ • Set.range (geodesicLine (hyperbolicAxisFrame g hg γ₀ hγ₀ hne₀)) ⊆
      rightHalfPlane (hyperbolicAxisFrame g hg γ₀ hγ₀ hne₀))
    (hH : γ • rightHalfPlane (hyperbolicAxisFrame g hg γ₀ hγ₀ hne₀) ⊆
      rightHalfPlane (hyperbolicAxisFrame g hg γ₀ hγ₀ hne₀)) :
    (hyperbolicAxis g hg γ hγ hne ∩
      Set.range (geodesicLine (hyperbolicAxisFrame g hg γ₀ hγ₀ hne₀))).Nonempty := by
  simpa only [range_geodesicLine_mul_pslS] using halfPlane_nesting_inter_axis_of_frame hg hγ hne
    hγ₀ hne₀ (h₀ := hyperbolicAxisFrame g hg γ₀ hγ₀ hne₀ * TauCeti.pslS)
    (by rw [range_geodesicLine_mul_pslS, ← hyperbolicAxis_def])
    (by rwa [range_geodesicLine_mul_pslS, leftHalfPlane_mul_pslS])
    (by rwa [leftHalfPlane_mul_pslS])

/-! ### Section 3: Intersection Upper Bounds via Equivariant Lift Covers -/

private lemma smul_range_gl_ne_of_cgs_ne {g : ℕ} (hg : 2 ≤ g) {γ₁ γ₂ : P2}
    (hγ₁ : γ₁ ∈ Γ g hg) (hne₁ : γ₁ ≠ 1) (hγ₂ : γ₂ ∈ Γ g hg) (hne₂ : γ₂ ≠ 1)
    (hneG : closedGeodesicSet hg γ₁ hγ₁ hne₁ ≠ closedGeodesicSet hg γ₂ hγ₂ hne₂) (δ : Γ g hg)
    {h₁' : P2} (hh₁' : Set.range (geodesicLine h₁') = hyperbolicAxis g hg γ₁ hγ₁ hne₁) :
    Set.range (geodesicLine ((δ : P2) * h₁')) ≠
      Set.range (geodesicLine (hyperbolicAxisFrame g hg γ₂ hγ₂ hne₂)) := fun hsame ↦ hneG <| by
  rw [closedGeodesicSet_eq_image_hyperbolicAxis, closedGeodesicSet_eq_image_hyperbolicAxis,
    hyperbolicAxis_def g hg γ₂ hγ₂ hne₂, ← hsame, ← smul_range_geodesicLine, hh₁']
  ext y; exact ⟨fun ⟨w, hw, hwy⟩ ↦ ⟨(δ : P2) • w, Set.smul_mem_smul_set hw,
    (hyperbolicSurfaceProj_smul g hg δ w).trans hwy⟩, fun ⟨_, ⟨w, hw, hzw⟩, hwy⟩ ↦ by
    dsimp only at hzw; exact ⟨w, hw, (hyperbolicSurfaceProj_smul g hg δ w).symm.trans (hzw ▸ hwy)⟩⟩

private lemma zpow_smul_hyperbolicAxis_local {g : ℕ} (hg : 2 ≤ g) {γ : P2}
    (hγ : γ ∈ Γ g hg) (hne : γ ≠ 1) (n : ℤ) :
    (γ ^ n) • hyperbolicAxis g hg γ hγ hne = hyperbolicAxis g hg γ hγ hne := by
  induction n using Int.induction_on with
  | zero => simp
  | succ _ ih => rw [zpow_add, zpow_one, mul_smul, smul_hyperbolicAxis_self, ih]
  | pred _ ih => rw [zpow_sub, zpow_one, mul_smul,
      inv_smul_eq_iff.mpr (smul_hyperbolicAxis_self g hg γ hγ hne).symm, ih]

/-- If `c : C(ℝ, ℍ)` is a `γ₁`-equivariant curve and `F : Finset (hyperbolicSurfaceGroup g hg)`
covers every deck translate of `hyperbolicAxis γ₂` met by `Set.range c` modulo `⟨γ₁⟩`, then
`(closedGeodesicSet γ₁ ∩ closedGeodesicSet γ₂).encard ≤ F.card`. -/
theorem encard_inter_closedGeodesic_le_of_lift_cover {g : ℕ} (hg : 2 ≤ g)
    {γ₁ γ₂ : hyperbolicSurfaceGroup g hg} (hne₁ : (γ₁ : PSL(2, ℝ)) ≠ 1)
    (hne₂ : (γ₂ : PSL(2, ℝ)) ≠ 1)
    (hneG : closedGeodesicSet hg (γ₁ : PSL(2, ℝ)) γ₁.2 hne₁ ≠
      closedGeodesicSet hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂)
    {c : C(ℝ, ℍ)} (hper : ∀ t : ℝ, c (t + 1) = γ₁ • c t)
    (F : Finset (hyperbolicSurfaceGroup g hg))
    (hcover : ∀ δ : hyperbolicSurfaceGroup g hg, (Set.range c ∩
        (δ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂).Nonempty →
      ∃ η ∈ F, ∃ m : ℤ, (δ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂ =
        (((γ₁ ^ m * η : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ))) •
          hyperbolicAxis g hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂) :
    (closedGeodesicSet hg (γ₁ : PSL(2, ℝ)) γ₁.2 hne₁ ∩
      closedGeodesicSet hg (γ₂ : PSL(2, ℝ)) γ₂.2 hne₂).encard ≤ F.card := by
  classical
  set pr := hyperbolicSurfaceProj g hg; set h₁ := hyperbolicAxisFrame g hg (γ₁ : P2) γ₁.2 hne₁
  set h₂ := hyperbolicAxisFrame g hg (γ₂ : P2) γ₂.2 hne₂
  set ax₁ := hyperbolicAxis g hg (γ₁ : P2) γ₁.2 hne₁
  set ax₂ := hyperbolicAxis g hg (γ₂ : P2) γ₂.2 hne₂
  have hax₁ : ax₁ = Set.range (geodesicLine h₁) := hyperbolicAxis_def g hg _ γ₁.2 hne₁
  have hax₂ : ax₂ = Set.range (geodesicLine h₂) := hyperbolicAxis_def g hg _ γ₂.2 hne₂
  have hsmul₂ : ∀ δ : Γ g hg, (δ : P2) • ax₂ = Set.range (geodesicLine ((δ : P2) * h₂)) :=
    fun δ ↦ by rw [hax₂, smul_range_geodesicLine]
  have hax_ne : ∀ δ : Γ g hg,
      Set.range (geodesicLine ((δ : P2) * h₂)) ≠ Set.range (geodesicLine h₁) := fun δ ↦
    smul_range_gl_ne_of_cgs_ne hg γ₂.2 hne₂ γ₁.2 hne₁ hneG.symm δ rfl
  have hex : ∀ x : ↥(closedGeodesicSet hg (γ₁ : P2) γ₁.2 hne₁ ∩
      closedGeodesicSet hg (γ₂ : P2) γ₂.2 hne₂),
      ∃ η ∈ F, ∃ z : ℍ, pr z = x.1 ∧ z ∈ ax₁ ∧ z ∈ (η : P2) • ax₂ := by
    rintro ⟨x, hx₁, hx₂⟩; rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hx₁ hx₂
    obtain ⟨z₁, hz₁, rfl⟩ := hx₁; obtain ⟨z₂, hz₂, hz₂eq⟩ := hx₂
    obtain ⟨δ, hδ⟩ := (hyperbolicSurfaceProj_eq_iff g hg z₁ z₂).mp hz₂eq.symm
    obtain ⟨w, hw_ax, hw_c⟩ := nonempty_inter_of_endpointsLink_of_isClosed
      (isometry_geodesicLine ((δ : P2) * h₂)).isClosedEmbedding.isClosed_range
      (isClosed_range_of_equivariant hg hne₁ hper)
      (isConnected_range (isometry_geodesicLine ((δ : P2) * h₂)).continuous)
      (isConnected_range c.continuous)
      ((geodesicLine_inter_nonempty_iff_endpointsLink (hax_ne δ)).mp
        ⟨z₁, hsmul₂ δ ▸ ⟨z₂, hz₂, hδ⟩, hax₁ ▸ hz₁⟩)
      (closure_cayleyEmbed_range_geodesicLine_inter_sphere ((δ : P2) * h₂))
      (closure_cayleyEmbed_range_equivariant_inter_sphere hg hne₁ hper)
    obtain ⟨η, hηF, m, hm⟩ := hcover δ ⟨w, hw_c, (hsmul₂ δ).symm ▸ hw_ax⟩
    obtain ⟨u, hu, hzu⟩ := (hm ▸ ⟨z₂, hz₂, hδ⟩ : z₁ ∈ (((γ₁ ^ m * η : Γ g hg) : P2)) • ax₂)
    refine ⟨η, hηF, ((γ₁ ^ (-m) : Γ g hg) : P2) • z₁,
      hyperbolicSurfaceProj_smul g hg (γ₁ ^ (-m)) z₁,
      (by simpa using zpow_smul_hyperbolicAxis_local hg γ₁.2 hne₁ (-m) :
        (((γ₁ ^ (-m) : Γ g hg) : P2)) • ax₁ = ax₁) ▸ ⟨z₁, hz₁, rfl⟩, ⟨u, hu, ?_⟩⟩
    rw [← hzu, ← mul_smul, show (((γ₁ ^ (-m) : Γ g hg) : P2)) *
      (((γ₁ ^ m * η : Γ g hg) : P2)) = (η : P2) by push_cast; group]
  have hφ_inj : Function.Injective (fun x ↦ (⟨(hex x).choose, (hex x).choose_spec.1⟩ :
      ↥(F : Set (Γ g hg)))) := fun x y hxy ↦ by
    obtain ⟨zx, hzx_p, hzx1, hzx2⟩ := (hex x).choose_spec.2
    obtain ⟨zy, hzy_p, hzy1, hzy2⟩ := (hex y).choose_spec.2
    have hη : (hex y).choose = (hex x).choose := (congrArg Subtype.val hxy).symm
    rw [hη] at hzy2; set η := (hex x).choose
    exact Subtype.ext <| hzx_p.symm.trans <| (congrArg pr <| geodesicLine_inter_subsingleton
      (hax_ne η) ⟨hsmul₂ η ▸ hzx2, hax₁ ▸ hzx1⟩ ⟨hsmul₂ η ▸ hzy2, hax₁ ▸ hzy1⟩).trans hzy_p
  rw [← Set.encard_coe_eq_coe_finsetCard F]
  exact (ENat.card_coe_set_eq _).symm.trans_le
    ((ENat.card_le_card_of_injective hφ_inj).trans_eq (ENat.card_coe_set_eq _))

/-! ### Section 4: Crossing Signs and Geodesic Intersection Surgery -/

/-- Crossing sign of the closed geodesic `γB` across `γA` at `x`: returns `true` when, upon
lifting `x` to an intersection of `hyperbolicAxis γA` with a deck translate `δ • hyperbolicAxis γB`,
the forward ideal endpoint `(δ * hB) • ∞` lies in `boundaryLeftHalfPlane hA`. -/
def surfaceCrossingSign {g : ℕ} (hg : 2 ≤ g) {γA γB : PSL(2, ℝ)}
    (hγA : γA ∈ hyperbolicSurfaceGroup g hg) (hneA : γA ≠ 1)
    (hγB : γB ∈ hyperbolicSurfaceGroup g hg) (hneB : γB ≠ 1)
    (_hneAB : closedGeodesicSet hg γA hγA hneA ≠ closedGeodesicSet hg γB hγB hneB)
    (x : HyperbolicSurface g hg) : Bool := by
  classical
  exact decide (∃ (δ : hyperbolicSurfaceGroup g hg) (z : ℍ),
    hyperbolicSurfaceProj g hg z = x ∧ z ∈ hyperbolicAxis g hg γA hγA hneA ∧
    z ∈ (δ : PSL(2, ℝ)) • hyperbolicAxis g hg γB hγB hneB ∧
    ((δ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg γB hγB hneB) • (∞ : OnePoint ℝ) ∈
      boundaryLeftHalfPlane (hyperbolicAxisFrame g hg γA hγA hneA))

private lemma smul_axis_eq_of_inter {g : ℕ} (hg : 2 ≤ g) {γ : P2}
    (hγ : γ ∈ Γ g hg) (hne : γ ≠ 1) (hsimp : SimpleAxis hg hγ hne) {δ₁ δ₂ : Γ g hg} {z : ℍ}
    (hz₁ : z ∈ (δ₁ : P2) • hyperbolicAxis g hg γ hγ hne)
    (hz₂ : z ∈ (δ₂ : P2) • hyperbolicAxis g hg γ hγ hne) :
    (δ₁ : P2) • hyperbolicAxis g hg γ hγ hne = (δ₂ : P2) • hyperbolicAxis g hg γ hγ hne := by
  rcases hsimp _ ((Γ g hg).mul_mem ((Γ g hg).inv_mem δ₂.2) δ₁.2) with heq | hdisj
  · rw [← mul_inv_cancel_left (δ₂ : P2) (δ₁ : P2), mul_smul, heq]
  · obtain ⟨u₁, hu₁, hzu₁⟩ := hz₁; obtain ⟨u₂, hu₂, hzu₂⟩ := hz₂; dsimp only at hzu₁ hzu₂
    exact absurd hu₂ (Set.disjoint_left.mp hdisj ⟨u₁, hu₁, by
      change (((δ₂ : P2)⁻¹ * (δ₁ : P2)) • u₁) = u₂; rw [mul_smul, hzu₁, ← hzu₂, inv_smul_smul]⟩)

/-- For simple closed geodesics `γA, γB`, `surfaceCrossingSign` at `x` is independent of the choice
of lift `z ∈ μ • hyperbolicAxis γA ∩ hyperbolicAxis γB` over `x`. -/
theorem surfaceCrossingSign_eq_true_iff {g : ℕ} (hg : 2 ≤ g) {γA γB : PSL(2, ℝ)}
    (hγA : γA ∈ hyperbolicSurfaceGroup g hg) (hneA : γA ≠ 1)
    (hsimpA : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γA hγA hneA = hyperbolicAxis g hg γA hγA hneA ∨
        Disjoint (δ • hyperbolicAxis g hg γA hγA hneA) (hyperbolicAxis g hg γA hγA hneA))
    (hγB : γB ∈ hyperbolicSurfaceGroup g hg) (hneB : γB ≠ 1)
    (hsimpB : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γB hγB hneB = hyperbolicAxis g hg γB hγB hneB ∨
        Disjoint (δ • hyperbolicAxis g hg γB hγB hneB) (hyperbolicAxis g hg γB hγB hneB))
    (hneAB : closedGeodesicSet hg γA hγA hneA ≠ closedGeodesicSet hg γB hγB hneB)
    {x : HyperbolicSurface g hg} {μ : hyperbolicSurfaceGroup g hg} {z : ℍ}
    (hzp : hyperbolicSurfaceProj g hg z = x)
    (hzA : z ∈ (μ : PSL(2, ℝ)) • hyperbolicAxis g hg γA hγA hneA)
    (hzB : z ∈ hyperbolicAxis g hg γB hγB hneB) :
    surfaceCrossingSign hg hγA hneA hγB hneB hneAB x = true ↔
      hyperbolicAxisFrame g hg γB hγB hneB • (∞ : OnePoint ℝ) ∈
        boundaryLeftHalfPlane ((μ : PSL(2, ℝ)) * hyperbolicAxisFrame g hg γA hγA hneA) := by
  classical
  set hA := hyperbolicAxisFrame g hg γA hγA hneA; set hB := hyperbolicAxisFrame g hg γB hγB hneB
  unfold surfaceCrossingSign; rw [decide_eq_true_iff]; constructor
  · rintro ⟨δ, z', hz'p, hz'A, ⟨u, hu, hzu⟩, hbd⟩; dsimp only at hzu
    obtain ⟨k, hk⟩ := (hyperbolicSurfaceProj_eq_iff g hg z z').mp (hzp.trans hz'p.symm)
    have hAeq := smul_axis_eq_of_inter hg hγA hneA hsimpA (δ₁ := k) (δ₂ := μ) ⟨z', hz'A, hk⟩ hzA
    have hBeq := smul_axis_eq_of_inter hg hγB hneB hsimpB (δ₁ := k * δ) (δ₂ := 1)
      ⟨u, hu, by change ((k : P2) * (δ : P2)) • u = z; rw [mul_smul, hzu]; exact hk⟩
      (by simpa using hzB)
    obtain ⟨s, hs⟩ := exists_eq_conj_dilation_of_mem_axisStabilizer hg hγA hneA
      (k := ((μ⁻¹ * k : Γ g hg) : P2))
      ⟨(μ⁻¹ * k).2, by push_cast; rw [mul_smul, hAeq, inv_smul_smul]⟩
    obtain ⟨r, hr⟩ := exists_eq_conj_dilation_of_mem_axisStabilizer hg hγB hneB
      (k := ((k * δ : Γ g hg) : P2)) ⟨(k * δ).2, by simpa using hBeq⟩
    have hkhA : (k : P2) * hA = (μ : P2) * hA * ((dilation s : SL(2, ℝ)) : P2) := by
      rw [← mul_inv_cancel_left (μ : P2) (k : P2), mul_assoc,
        show (μ : P2)⁻¹ * (k : P2) = hA * ((dilation s : SL(2, ℝ)) : P2) * hA⁻¹ by simpa using hs]
      group
    have hkdB : (k : P2) * (δ : P2) * hB = hB * ((dilation r : SL(2, ℝ)) : P2) := by
      rw [show (k : P2) * (δ : P2) = hB * ((dilation r : SL(2, ℝ)) : P2) * hB⁻¹ by simpa using hr]
      group
    have hbd' : ((k : P2) * (δ : P2) * hB) • (∞ : OnePoint ℝ) ∈
        boundaryLeftHalfPlane ((k : P2) * hA) := by
      rw [mul_assoc, mul_smul, ← smul_boundaryLeftHalfPlane]; exact ⟨_, hbd, rfl⟩
    rwa [hkhA, hkdB, boundaryLeftHalfPlane_mul_dilation, mul_smul, dilation_smul_infty] at hbd'
  · intro hbd
    refine ⟨μ⁻¹, (μ : P2)⁻¹ • z, (hyperbolicSurfaceProj_smul g hg μ⁻¹ z).trans hzp,
      by obtain ⟨u, hu, rfl⟩ := hzA; rw [inv_smul_smul]; exact hu, ⟨z, hzB, rfl⟩, ?_⟩
    change ((μ : P2)⁻¹ * hB) • (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane hA
    rw [← inv_mul_cancel_left (μ : P2) hA, ← smul_boundaryLeftHalfPlane, mul_smul]
    exact ⟨hB • (∞ : OnePoint ℝ), hbd, rfl⟩

private lemma smul_LHP_of_smul_axis_eq {g : ℕ} (hg : 2 ≤ g) {γA : P2}
    (hγA : γA ∈ Γ g hg) (hneA : γA ≠ 1) {δ₁ δ₂ : Γ g hg}
    (heq : (δ₁ : P2) • hyperbolicAxis g hg γA hγA hneA =
      (δ₂ : P2) • hyperbolicAxis g hg γA hγA hneA)
    {hA' : P2} (hhA' : hA' = hyperbolicAxisFrame g hg γA hγA hneA ∨
      hA' = hyperbolicAxisFrame g hg γA hγA hneA * TauCeti.pslS) :
    (δ₁ : P2) • leftHalfPlane hA' = (δ₂ : P2) • leftHalfPlane hA' := by
  set hA := hyperbolicAxisFrame g hg γA hγA hneA
  obtain ⟨s, hs⟩ := exists_eq_conj_dilation_of_mem_axisStabilizer hg hγA hneA
    (k := ((δ₂⁻¹ * δ₁ : Γ g hg) : P2))
    ⟨(δ₂⁻¹ * δ₁).2, by push_cast; rw [mul_smul, heq, inv_smul_smul]⟩
  have hmulA : (δ₁ : P2) * hA = (δ₂ : P2) * hA * ((dilation s : SL(2, ℝ)) : P2) := by
    rw [← mul_inv_cancel_left (δ₂ : P2) (δ₁ : P2), mul_assoc,
      show (δ₂ : P2)⁻¹ * (δ₁ : P2) = hA * ((dilation s : SL(2, ℝ)) : P2) * hA⁻¹ by simpa using hs]
    group
  rcases hhA' with rfl | rfl
  · rw [smul_leftHalfPlane, smul_leftHalfPlane, hmulA, leftHalfPlane_mul_dilation]
  · have hconjS : ((dilation s : SL(2, ℝ)) : P2) * TauCeti.pslS =
        TauCeti.pslS * ((dilation (-s) : SL(2, ℝ)) : P2) := by
      rw [← pslS_mul_dilation_mul_pslS, ← mul_assoc, ← mul_assoc, TauCeti.pslS_mul_self, one_mul]
    rw [smul_leftHalfPlane, smul_leftHalfPlane, show (δ₁ : P2) * (hA * TauCeti.pslS) =
      (δ₂ : P2) * (hA * TauCeti.pslS) * ((dilation (-s) : SL(2, ℝ)) : P2) by
      rw [← mul_assoc, hmulA, mul_assoc, hconjS]; group, leftHalfPlane_mul_dilation]

private lemma mem_bLHP_hA'_iff {g : ℕ} (hg : 2 ≤ g) {γA γB : P2}
    (hγA : γA ∈ Γ g hg) (hneA : γA ≠ 1) (hsimpA : SimpleAxis hg hγA hneA)
    (hγB : γB ∈ Γ g hg) (hneB : γB ≠ 1) (hsimpB : SimpleAxis hg hγB hneB)
    (hneAB : closedGeodesicSet hg γA hγA hneA ≠ closedGeodesicSet hg γB hγB hneB)
    {x : Surf g hg} {μ : Γ g hg} {z : ℍ} (hzp : hyperbolicSurfaceProj g hg z = x)
    (hzA : z ∈ (μ : P2) • hyperbolicAxis g hg γA hγA hneA)
    (hzB : z ∈ hyperbolicAxis g hg γB hγB hneB) (b : Bool) :
    hyperbolicAxisFrame g hg γB hγB hneB • (∞ : OnePoint ℝ) ∈
      boundaryLeftHalfPlane ((μ : P2) * (if b then hyperbolicAxisFrame g hg γA hγA hneA
        else hyperbolicAxisFrame g hg γA hγA hneA * TauCeti.pslS)) ↔
      surfaceCrossingSign hg hγA hneA hγB hneB hneAB x = b := by
  set hA := hyperbolicAxisFrame g hg γA hγA hneA; set hB := hyperbolicAxisFrame g hg γB hγB hneB
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.eq_false_iff, ne_eq]
    rw [surfaceCrossingSign_eq_true_iff hg hγA hneA hsimpA hγB hneB hsimpB hneAB hzp hzA hzB]
    have hlink' := (endpointsLink_cayleySphereHomeo (((μ : P2) * hA)⁻¹)).mpr <|
      (geodesicLine_inter_nonempty_iff_endpointsLink
        (smul_range_gl_ne_of_cgs_ne hg hγA hneA hγB hneB hneAB μ rfl)).mp
        ⟨z, by rw [← smul_range_geodesicLine, ← hyperbolicAxis_def]; exact hzA,
            by rw [← hyperbolicAxis_def]; exact hzB⟩
    dsimp only [hA, hB] at hlink'
    simp only [cayleySphereHomeo_onePointCayleyEquiv, ← mul_smul, inv_mul_cancel, one_smul,
      endpointsLink_zero_infty_iff] at hlink'
    obtain ⟨_, e₁, _, he₁, hprod⟩ := hlink'
    have h1 : hB • (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane ((μ : P2) * hA) ↔ e₁ < 0 := by
      rw [← mul_one ((μ : P2) * hA), ← smul_boundaryLeftHalfPlane,
        Set.mem_smul_set_iff_inv_smul_mem, ← mul_smul, he₁,
        coe_mem_boundaryLeftHalfPlane_iff, sideForm_one]; rfl
    have h2 : hB • (∞ : OnePoint ℝ) ∈
        boundaryLeftHalfPlane ((μ : P2) * (hA * TauCeti.pslS)) ↔ 0 < e₁ := by
      rw [← mul_assoc, ← smul_boundaryLeftHalfPlane, Set.mem_smul_set_iff_inv_smul_mem,
        ← mul_smul, he₁, coe_mem_boundaryLeftHalfPlane_iff, sideForm_pslS]; exact neg_lt_zero
    rw [h1, h2, not_lt]
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (right_ne_zero_of_mul hprod.ne).symm⟩
  · simpa using
      (surfaceCrossingSign_eq_true_iff hg hγA hneA hsimpA hγB hneB hsimpB hneAB hzp hzA hzB).symm

private lemma gl_crossing_sides {h₁ h₂ : P2} {t₀ : ℝ}
    (hne : Set.range (geodesicLine h₁) ≠ Set.range (geodesicLine h₂))
    (hmem : geodesicLine h₂ t₀ ∈ Set.range (geodesicLine h₁)) :
    (h₂ • (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane h₁ →
      (∀ t, t₀ < t → geodesicLine h₂ t ∈ leftHalfPlane h₁) ∧
      (∀ t, t < t₀ → geodesicLine h₂ t ∈ rightHalfPlane h₁)) ∧
    (h₂ • (∞ : OnePoint ℝ) ∉ boundaryLeftHalfPlane h₁ →
      (∀ t, t₀ < t → geodesicLine h₂ t ∈ rightHalfPlane h₁) ∧
      (∀ t, t < t₀ → geodesicLine h₂ t ∈ leftHalfPlane h₁)) := by
  let u : P2 := h₁⁻¹ * h₂
  have hmem_u : geodesicLine u t₀ ∈ Set.range (geodesicLine (1 : P2)) := by
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, by rw [show geodesicLine u t₀ = h₁⁻¹ • geodesicLine h₂ t₀ from by
      rw [smul_geodesicLine], ← hs, smul_geodesicLine, inv_mul_cancel]⟩
  have hre0 : (geodesicLine u t₀).re = 0 := by
    obtain ⟨s, hs⟩ := hmem_u; rw [← hs, geodesicLine_def, one_smul]; rfl
  have hlink := (geodesicLine_inter_nonempty_iff_endpointsLink (fun heq ↦ hne <| by
    rw [← mul_one h₁, ← smul_range_geodesicLine, heq, smul_range_geodesicLine]; dsimp only [u]
    rw [mul_inv_cancel_left])).mp ⟨geodesicLine u t₀, hmem_u, ⟨t₀, rfl⟩⟩
  simp only [one_smul, endpointsLink_zero_infty_iff] at hlink
  obtain ⟨e₀, e₁, he₀, he₁, hprod⟩ := hlink
  have hbd_iff : h₂ • (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane h₁ ↔ e₁ < 0 := by
    rw [← mul_one h₁, ← smul_boundaryLeftHalfPlane, Set.mem_smul_set_iff_inv_smul_mem, ← mul_smul]
    change u • (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane (1 : P2) ↔ e₁ < 0
    rw [he₁, coe_mem_boundaryLeftHalfPlane_iff, sideForm_one]; rfl
  have hleft_iff : ∀ t, geodesicLine h₂ t ∈ leftHalfPlane h₁ ↔ (geodesicLine u t).re < 0 := fun t ↦
    by rw [← mul_one h₁, ← smul_leftHalfPlane, Set.mem_smul_set_iff_inv_smul_mem, leftHalfPlane_one,
      smul_geodesicLine]; rfl
  have hright_iff : ∀ t, geodesicLine h₂ t ∈ rightHalfPlane h₁ ↔ 0 < (geodesicLine u t).re :=
    fun t ↦ by rw [← mul_one h₁, ← smul_rightHalfPlane, Set.mem_smul_set_iff_inv_smul_mem,
      rightHalfPlane_one, smul_geodesicLine]; rfl
  refine ⟨fun hbd ↦ ?_, fun hbd ↦ ?_⟩
  · have he1_neg := hbd_iff.mp hbd; have he0_pos := pos_of_mul_neg_left hprod he1_neg.le
    have hsm := strictMono_re_geodesicLine (g := u * TauCeti.pslS)
      (by rw [mul_smul, pslS_smul_zero, he₁]) (by rw [mul_smul, pslS_smul_infty, he₀]) (by linarith)
    exact ⟨fun t ht ↦ by
        rw [hleft_iff]; simpa [geodesicLine_mul_pslS, hre0] using hsm (neg_lt_neg ht),
      fun t ht ↦ by rw [hright_iff]; simpa [geodesicLine_mul_pslS, hre0] using hsm (neg_lt_neg ht)⟩
  · have he1_pos : 0 < e₁ := lt_of_le_of_ne (not_lt.mp (mt hbd_iff.mpr hbd))
      (right_ne_zero_of_mul hprod.ne).symm
    have hsm := strictMono_re_geodesicLine he₀ he₁
      (by linarith [neg_of_mul_neg_left hprod he1_pos.le])
    exact ⟨fun t ht ↦ by rw [hright_iff, ← hre0]; exact hsm ht,
      fun t ht ↦ by rw [hleft_iff, ← hre0]; exact hsm ht⟩

private lemma range_sub_LHP_of_disj {h₀ h₁ : P2}
    (hdisj : Disjoint (Set.range (geodesicLine h₀)) (Set.range (geodesicLine h₁)))
    (hne : (Set.range (geodesicLine h₁) ∩ leftHalfPlane h₀).Nonempty) :
    Set.range (geodesicLine h₁) ⊆ leftHalfPlane h₀ := by
  have hcov : Set.range (geodesicLine h₁) ⊆ leftHalfPlane h₀ ∪ rightHalfPlane h₀ := fun z hz ↦
    ((rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane h₀) ▸ Set.mem_univ z).elim
      (fun h ↦ h.elim Or.inr fun hL ↦ absurd hz (Set.disjoint_left.mp hdisj hL)) Or.inl
  intro z hz; refine (hcov hz).elim id fun hr ↦ ?_
  obtain ⟨_, _, hwl, hwr⟩ := (isConnected_range (isometry_geodesicLine h₁).continuous).2
    (leftHalfPlane h₀) (rightHalfPlane h₀) (isOpen_leftHalfPlane h₀) (isOpen_rightHalfPlane h₀)
    hcov hne ⟨z, hz, hr⟩
  exact absurd hwl (Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane h₀) hwr)

private lemma range_sub_RHP_of_disj {h₀ h₁ : P2}
    (hdisj : Disjoint (Set.range (geodesicLine h₀)) (Set.range (geodesicLine h₁)))
    (hne : (Set.range (geodesicLine h₁) ∩ rightHalfPlane h₀).Nonempty) :
    Set.range (geodesicLine h₁) ⊆ rightHalfPlane h₀ := by
  simpa only [leftHalfPlane_mul_pslS] using range_sub_LHP_of_disj (h₀ := h₀ * TauCeti.pslS)
    (by rwa [range_geodesicLine_mul_pslS]) (by rwa [leftHalfPlane_mul_pslS])

private lemma LHP_sub_of_disj {h₀ h₁ : P2} (hL₁ : Set.range (geodesicLine h₁) ⊆ leftHalfPlane h₀)
    (hL₀ : Set.range (geodesicLine h₀) ⊆ rightHalfPlane h₁) :
    leftHalfPlane h₁ ⊆ leftHalfPlane h₀ := by
  have hdisj := (disjoint_rightHalfPlane_leftHalfPlane h₁).symm.mono_right hL₀
  have hcov : leftHalfPlane h₁ ⊆ leftHalfPlane h₀ ∪ rightHalfPlane h₀ := fun z hz ↦
    ((rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane h₀) ▸ Set.mem_univ z).elim
      (fun h ↦ h.elim Or.inr fun hL ↦ absurd hL (Set.disjoint_left.mp hdisj hz)) Or.inl
  have hneL : (leftHalfPlane h₁ ∩ leftHalfPlane h₀).Nonempty := by_contra fun hemp ↦
    Set.disjoint_left.mp (disjoint_leftHalfPlane_closure_rightHalfPlane h₀) (hL₁ ⟨0, rfl⟩)
      (closure_mono (fun z hz ↦ (hcov hz).elim (fun hl ↦ absurd ⟨z, hz, hl⟩ hemp) id)
        (by rw [closure_leftHalfPlane]; exact Or.inr ⟨0, rfl⟩))
  intro z hz; refine (hcov hz).elim id fun hr ↦ ?_
  obtain ⟨_, _, hwl, hwr⟩ := (isPreconnected_leftHalfPlane h₁) (leftHalfPlane h₀)
    (rightHalfPlane h₀) (isOpen_leftHalfPlane h₀) (isOpen_rightHalfPlane h₀) hcov hneL ⟨z, hz, hr⟩
  exact absurd hwl (Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane h₀) hwr)

private lemma RHP_sub_LHP_of_disj {h₀ h₁ : P2}
    (hL₁ : Set.range (geodesicLine h₁) ⊆ leftHalfPlane h₀)
    (hL₀ : Set.range (geodesicLine h₀) ⊆ leftHalfPlane h₁) : rightHalfPlane h₁ ⊆ leftHalfPlane h₀ :=
  by simpa only [leftHalfPlane_mul_pslS] using LHP_sub_of_disj (h₀ := h₀) (h₁ := h₁ * TauCeti.pslS)
       (by rwa [range_geodesicLine_mul_pslS]) (by rwa [rightHalfPlane_mul_pslS])

private lemma LHP_sub_RHP_of_disj {h₀ h₁ : P2}
    (hL₁ : Set.range (geodesicLine h₁) ⊆ rightHalfPlane h₀)
    (hL₀ : Set.range (geodesicLine h₀) ⊆ rightHalfPlane h₁) :
    leftHalfPlane h₁ ⊆ rightHalfPlane h₀ := by
  simpa only [leftHalfPlane_mul_pslS] using LHP_sub_of_disj (h₀ := h₀ * TauCeti.pslS) (h₁ := h₁)
    (by rwa [leftHalfPlane_mul_pslS]) (by rwa [range_geodesicLine_mul_pslS])

private lemma exists_mem_Ico_proj_gl {g : ℕ} (hg : 2 ≤ g) {γ : P2} (hγ : γ ∈ Γ g hg) (hne : γ ≠ 1)
    {x : Surf g hg} (hx : x ∈ closedGeodesicSet hg γ hγ hne) :
    ∃ t ∈ Set.Ico 0 (hyperbolicTranslationLength g hg γ hγ hne),
      hyperbolicSurfaceProj g hg (geodesicLine (hyperbolicAxisFrame g hg γ hγ hne) t) = x := by
  set h := hyperbolicAxisFrame g hg γ hγ hne; set ℓ := hyperbolicTranslationLength g hg γ hγ hne
  have hℓ := hyperbolicTranslationLength_pos g hg γ hγ hne
  rw [closedGeodesicSet_eq_image_hyperbolicAxis] at hx; obtain ⟨_, ⟨s, rfl⟩, rfl⟩ := hx
  set n : ℤ := ⌊s / ℓ⌋; set u : ℝ := s - (n : ℝ) * ℓ
  refine ⟨u, ⟨by linarith [(le_div_iff₀ hℓ).mp (Int.floor_le (s / ℓ))],
    by linarith [(div_lt_iff₀ hℓ).mp (Int.lt_floor_add_one (s / ℓ))]⟩, ?_⟩
  rw [show geodesicLine h s = (γ ^ n) • geodesicLine h u by
    rw [zpow_smul_geodesicLine_hyperbolicAxisFrame hg hγ hne n u]; congr 1; dsimp [u]; ring]
  exact (hyperbolicSurfaceProj_smul g hg (⟨γ, hγ⟩ ^ n) _).symm

private lemma exists_smul_axis_eq_of_cgs_eq {g : ℕ} (hg : 2 ≤ g) {γ₁ γ₂ : P2} (hγ₁ : γ₁ ∈ Γ g hg)
    (hne₁ : γ₁ ≠ 1) (hγ₂ : γ₂ ∈ Γ g hg) (hne₂ : γ₂ ≠ 1)
    (heq : closedGeodesicSet hg γ₁ hγ₁ hne₁ = closedGeodesicSet hg γ₂ hγ₂ hne₂) :
    ∃ δ : Γ g hg, (δ : P2) • hyperbolicAxis g hg γ₂ hγ₂ hne₂ = hyperbolicAxis g hg γ₁ hγ₁ hne₁ := by
  set h₁ := hyperbolicAxisFrame g hg γ₁ hγ₁ hne₁; set h₂ := hyperbolicAxisFrame g hg γ₂ hγ₂ hne₂
  let K₁ : Set ℍ := geodesicLine h₁ '' Set.Icc 0 (hyperbolicTranslationLength g hg γ₁ hγ₁ hne₁)
  let K₂ : Set ℍ := geodesicLine h₂ '' Set.Icc 0 (hyperbolicTranslationLength g hg γ₂ hγ₂ hne₂)
  have hF_fin : ({δ : Γ g hg | (δ • K₂ ∩ K₁).Nonempty}).Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (isCompact_Icc.image (isometry_geodesicLine h₂).continuous)
      (isCompact_Icc.image (isometry_geodesicLine h₁).continuous)
  have hcov : K₁ ⊆ ⋃ δ ∈ {δ : Γ g hg | (δ • K₂ ∩ K₁).Nonempty},
      (K₁ ∩ (δ : P2) • hyperbolicAxis g hg γ₂ hγ₂ hne₂) := by
    rintro z ⟨s₁, hs₁, rfl⟩
    obtain ⟨u₂, hu₂, hp₂⟩ := exists_mem_Ico_proj_gl hg hγ₂ hne₂ (heq ▸ mem_cgs_of_gl hg hγ₁ hne₁ s₁)
    obtain ⟨δ, hδ⟩ := (hyperbolicSurfaceProj_eq_iff g hg
      (geodesicLine h₁ s₁) (geodesicLine h₂ u₂)).mp hp₂.symm
    exact Set.mem_biUnion ⟨_, ⟨_, ⟨u₂, ⟨hu₂.1, hu₂.2.le⟩, rfl⟩, hδ⟩, ⟨s₁, hs₁, rfl⟩⟩
      ⟨⟨s₁, hs₁, rfl⟩, ⟨_, ⟨u₂, rfl⟩, hδ⟩⟩
  by_contra hnone
  refine ((Set.Icc_infinite (hyperbolicTranslationLength_pos g hg γ₁ hγ₁ hne₁)).image
    (isometry_geodesicLine h₁).injective.injOn) <| (hF_fin.biUnion fun δ _ ↦
      (geodesicLine_inter_subsingleton fun hsame ↦ hnone ⟨δ, by
        rw [hyperbolicAxis_def, hyperbolicAxis_def, smul_range_geodesicLine, hsame]⟩).finite.subset
        (by rintro z ⟨⟨s, _, rfl⟩, hz2⟩
            exact ⟨by rwa [hyperbolicAxis_def, smul_range_geodesicLine] at hz2, ⟨s, rfl⟩⟩)).subset
      hcov

private lemma proj_gl_eq_iff_of_simple {g : ℕ} (hg : 2 ≤ g) {γ : P2} (hγ : γ ∈ Γ g hg)
    (hne : γ ≠ 1) (hprim : IsPrimitiveHyp g hg γ) (hsimp : SimpleAxis hg hγ hne) (s₁ s₂ : ℝ) :
    hyperbolicSurfaceProj g hg (geodesicLine (hyperbolicAxisFrame g hg γ hγ hne) s₁) =
      hyperbolicSurfaceProj g hg (geodesicLine (hyperbolicAxisFrame g hg γ hγ hne) s₂) ↔
      ∃ m : ℤ, s₁ - s₂ = (m : ℝ) * hyperbolicTranslationLength g hg γ hγ hne := by
  set ℓ := hyperbolicTranslationLength g hg γ hγ hne
  have hℓ := hyperbolicTranslationLength_pos g hg γ hγ hne
  refine ⟨fun heq ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · obtain ⟨m, hm⟩ := circleExp2Pi_eq_iff.mp <|
      closedGeodesicMap_injective_of_axis_disjoint hg hγ hne hprim hsimp
        (a₁ := Circle.exp (2 * Real.pi * (s₁ / ℓ))) (a₂ := Circle.exp (2 * Real.pi * (s₂ / ℓ))) <|
        by rw [closedGeodesicMap_apply_exp, closedGeodesicMap_apply_exp,
          div_mul_cancel₀ _ hℓ.ne', div_mul_cancel₀ _ hℓ.ne']; exact heq
    exact ⟨m, (div_eq_iff hℓ.ne').mp (by rw [sub_div, hm]; ring)⟩
  · rw [show s₁ = s₂ + (m : ℝ) * ℓ by linarith,
      ← zpow_smul_geodesicLine_hyperbolicAxisFrame hg hγ hne m s₂]
    exact hyperbolicSurfaceProj_smul g hg (⟨γ, hγ⟩ ^ m) _

private lemma eq_of_proj_gl_eq_of_abs_lt {g : ℕ} (hg : 2 ≤ g) {γ : P2} (hγ : γ ∈ Γ g hg)
    (hne : γ ≠ 1) (hprim : IsPrimitiveHyp g hg γ) (hsimp : SimpleAxis hg hγ hne) {s₁ s₂ : ℝ}
    (hlt : |s₁ - s₂| < hyperbolicTranslationLength g hg γ hγ hne)
    (heq : hyperbolicSurfaceProj g hg (geodesicLine (hyperbolicAxisFrame g hg γ hγ hne) s₁) =
      hyperbolicSurfaceProj g hg (geodesicLine (hyperbolicAxisFrame g hg γ hγ hne) s₂)) :
    s₁ = s₂ := by
  have hℓ := hyperbolicTranslationLength_pos g hg γ hγ hne
  obtain ⟨m, hm⟩ := (proj_gl_eq_iff_of_simple hg hγ hne hprim hsimp s₁ s₂).mp heq
  rw [hm, abs_mul, abs_of_pos hℓ] at hlt
  have hm0 : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast (by nlinarith : |(m : ℝ)| < 1))
  rw [hm0, Int.cast_zero, zero_mul] at hm; linarith

private lemma eq_of_proj_arc_eq {g : ℕ} (hg : 2 ≤ g) {γ : P2} (hγ : γ ∈ Γ g hg) (hne : γ ≠ 1)
    (hprim : IsPrimitiveHyp g hg γ) (hsimp : SimpleAxis hg hγ hne) {a₁ a₂ u₁ u₂ : ℝ}
    (ha : 0 < |a₂ - a₁| ∧ |a₂ - a₁| < hyperbolicTranslationLength g hg γ hγ hne)
    (hu : |u₁ - u₂| ≤ 1)
    (heq : hyperbolicSurfaceProj g hg (geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)
        ((1 - u₁) * a₁ + u₁ * a₂)) =
      hyperbolicSurfaceProj g hg (geodesicLine (hyperbolicAxisFrame g hg γ hγ hne)
        ((1 - u₂) * a₁ + u₂ * a₂))) : u₁ = u₂ := by
  have h := eq_of_proj_gl_eq_of_abs_lt hg hγ hne hprim hsimp (by
    rw [show ((1 - u₁) * a₁ + u₁ * a₂) - ((1 - u₂) * a₁ + u₂ * a₂) = (u₁ - u₂) * (a₂ - a₁) by ring,
      abs_mul]; nlinarith [ha.1, ha.2]) heq
  exact (mul_eq_zero.mp (by linarith : (u₁ - u₂) * (a₂ - a₁) = 0)).elim (fun h0 ↦ by linarith)
    (fun hda ↦ absurd (by rw [hda, abs_zero] : |a₂ - a₁| = 0) ha.1.ne')

private lemma equivariantLiftOfUnitPath {g : ℕ} (hg : 2 ≤ g) (γ : Γ g hg) (p : C(I, ℍ))
    (hp1 : p 1 = γ • p 0) : ∃ c : C(ℝ, ℍ), (∀ t : ℝ, c (t + 1) = γ • c t) ∧ (∀ t : ℝ, c t =
      (γ ^ ⌊t⌋) • p ⟨t - (⌊t⌋ : ℝ), Int.fract_nonneg t, (Int.fract_lt_one t).le⟩) := by
  let f : ℝ → ℍ := fun t ↦
    (γ ^ ⌊t⌋) • p ⟨t - (⌊t⌋ : ℝ), Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hf_per : ∀ t : ℝ, f (t + 1) = γ • f t := fun t ↦ by
    have hpt : (⟨(t + 1) - (⌊t + 1⌋ : ℝ), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ : I) =
        ⟨t - (⌊t⌋ : ℝ), Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ :=
      Subtype.ext (by change (t + 1) - (⌊t + 1⌋ : ℝ) = _; rw [Int.floor_add_one]; push_cast; ring)
    change (γ ^ ⌊t + 1⌋) • p _ = γ • ((γ ^ ⌊t⌋) • p _)
    rw [hpt, Int.floor_add_one, add_comm ⌊t⌋ 1, zpow_add, zpow_one, mul_smul]
  have hf_piece : ∀ m : ℤ, ContinuousOn f (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := fun m ↦
    ((continuous_const_smul (γ ^ m)).comp (p.continuous.comp
      (continuous_projIcc.comp (continuous_id.sub continuous_const)))).continuousOn.congr
      fun t ht ↦ by
        dsimp only [Function.comp_apply, Pi.sub_apply, id_eq]
        rcases lt_or_eq_of_le ht.2 with hlt | rfl
        · have hfl : ⌊t⌋ = m := Int.floor_eq_iff.mpr ⟨ht.1, hlt⟩
          have hpt : (⟨t - (⌊t⌋ : ℝ), Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ : I) =
              Set.projIcc 0 1 zero_le_one (t - m) := Subtype.ext <| by
            change t - (⌊t⌋ : ℝ) = (Set.projIcc 0 1 zero_le_one (t - m) : ℝ)
            rw [hfl, Set.projIcc_of_mem zero_le_one ⟨by linarith [ht.1], by linarith [hlt]⟩]
          change (γ ^ ⌊t⌋) • p _ = (γ ^ m) • p _; rw [congrArg (γ ^ ·) hfl, hpt]
        · have hfl : ⌊(m : ℝ) + 1⌋ = m + 1 := by simp
          have h0 : (⟨((m : ℝ) + 1) - (⌊(m : ℝ) + 1⌋ : ℝ), Int.fract_nonneg _,
              (Int.fract_lt_one _).le⟩ : I) = 0 := Subtype.ext <| by
            change (m : ℝ) + 1 - (⌊(m : ℝ) + 1⌋ : ℝ) = 0; rw [hfl]; push_cast; ring
          have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (((m : ℝ) + 1) - m) = 1 := Subtype.ext <| by
            change (Set.projIcc (0 : ℝ) 1 zero_le_one (((m : ℝ) + 1) - m) : ℝ) = 1
            rw [show (m : ℝ) + 1 - m = 1 by ring,
              Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩]
          change (γ ^ ⌊(m : ℝ) + 1⌋) • p _ = (γ ^ m) • p _
          rw [congrArg (γ ^ ·) hfl, h0, h1, zpow_add, zpow_one, mul_smul, hp1]
  refine ⟨⟨f, continuous_iff_continuousAt.mpr fun t₀ ↦ by
    set m : ℤ := ⌊t₀⌋; exact ((Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith) :
      Set.Icc ((m : ℝ) - 1) (m : ℝ) ∪ Set.Icc (m : ℝ) ((m : ℝ) + 1) =
        Set.Icc ((m : ℝ) - 1) ((m : ℝ) + 1)) ▸
      (by simpa [Int.cast_sub, sub_add_cancel] using hf_piece (m - 1) :
        ContinuousOn f (Set.Icc ((m : ℝ) - 1) (m : ℝ))).union_of_isClosed (hf_piece m)
          isClosed_Icc isClosed_Icc).continuousAt
      (Icc_mem_nhds (by linarith [Int.floor_le t₀]) (Int.lt_floor_add_one t₀))⟩,
    hf_per, fun _ ↦ rfl⟩

private abbrev SurgeryRes {g : ℕ} (hg : 2 ≤ g) {γA γB : P2}
    (hγA : γA ∈ Γ g hg) (hneA : γA ≠ 1) (hγB : γB ∈ Γ g hg) (hneB : γB ≠ 1) : Prop :=
  let cA := closedGeodesicSet hg γA hγA hneA; let cB := closedGeodesicSet hg γB hγB hneB
  ∃ (γC : P2) (hγC : γC ∈ Γ g hg) (hneC : γC ≠ 1), let cC := closedGeodesicSet hg γC hγC hneC
    IsPrimitiveHyp g hg γC ∧ SimpleAxis hg hγC hneC ∧ cC ≠ cA ∧ cC ≠ cB ∧ 1 ≤ (cC ∩ cA).ncard ∧
    (cC ∩ cA).ncard < (cA ∩ cB).ncard ∧ (cC ∩ cB).ncard < (cA ∩ cB).ncard ∧
    ∀ (γD : P2) (hγD : γD ∈ Γ g hg) (hneD : γD ≠ 1),
      Disjoint (closedGeodesicSet hg γD hγD hneD) cA →
      Disjoint (closedGeodesicSet hg γD hγD hneD) cB →
      Disjoint cC (closedGeodesicSet hg γD hγD hneD)

private lemma surgery_from_arc {g : ℕ} (hg : 2 ≤ g) {γA γB : P2} (hγA : γA ∈ Γ g hg) (hneA : γA ≠ 1)
    (hprimA : IsPrimitiveHyp g hg γA) (hsimpA : SimpleAxis hg hγA hneA) (hγB : γB ∈ Γ g hg)
    (hneB : γB ≠ 1) (hprimB : IsPrimitiveHyp g hg γB) (hsimpB : SimpleAxis hg hγB hneB)
    (hneAB : closedGeodesicSet hg γA hγA hneA ≠ closedGeodesicSet hg γB hγB hneB) :
    let pr := hyperbolicSurfaceProj g hg; let hA := hyperbolicAxisFrame g hg γA hγA hneA
    let hB := hyperbolicAxisFrame g hg γB hγB hneB; let axA := hyperbolicAxis g hg γA hγA hneA
    let cA := closedGeodesicSet hg γA hγA hneA; let cB := closedGeodesicSet hg γB hγB hneB
    ∀ {β₀ β₁ : ℝ} (_ : β₀ < β₁) (_ : β₁ - β₀ < hyperbolicTranslationLength g hg γB hγB hneB)
      {μ₀ μ₁ : Γ g hg} (_ : geodesicLine hB β₀ ∈ (μ₀ : P2) • axA)
      (_ : geodesicLine hB β₁ ∈ (μ₁ : P2) • axA) {hA' : P2}
      (_ : hA' = hA ∨ hA' = hA * TauCeti.pslS)
      (_ : Set.range (geodesicLine ((μ₁ : P2) * hA')) ⊆ leftHalfPlane ((μ₀ : P2) * hA'))
      (_ : leftHalfPlane ((μ₁ : P2) * hA') ⊆ leftHalfPlane ((μ₀ : P2) * hA'))
      {a₁ a₂ : ℝ} (_ : (μ₁ : P2) • geodesicLine hA a₁ = geodesicLine hB β₁)
      (_ : 0 < |a₂ - a₁| ∧ |a₂ - a₁| < hyperbolicTranslationLength g hg γA hγA hneA)
      (_ : pr (geodesicLine hA a₂) = pr (geodesicLine hB β₀))
      (_ : ∀ u₁ u₂ : ℝ, β₀ < u₁ → u₁ < β₁ → 0 < u₂ → u₂ < 1 →
        pr (geodesicLine hB u₁) ≠ pr (geodesicLine hA ((1 - u₂) * a₁ + u₂ * a₂)))
      (FA : Finset (Γ g hg)) (_ : FA.card < (cA ∩ cB).ncard)
      (_ : ∀ u : ℝ, β₀ < u → u < β₁ → pr (geodesicLine hB u) ∈ cA →
        ∃ η ∈ FA, geodesicLine hB u ∈ (η : P2) • axA) (_ : μ₀ ∈ FA)
      (S_ex : Finset (Surf g hg)) (_ : ∀ x ∈ S_ex, x ∈ cA ∩ cB) (_ : 2 ≤ S_ex.card)
      (_ : ∀ u : ℝ, 0 < u → u < 1 → pr (geodesicLine hA ((1 - u) * a₁ + u * a₂)) ∉ S_ex),
      SurgeryRes hg hγA hneA hγB hneB := by
  classical
  intro pr hA hB axA cA cB β₀ β₁ hβlt hβlen μ₀ μ₁ hμ₀ hμ₁ hA' hhA'_or hL_sub hH_sub
    a₁ a₂ ha₁ ha_len ha₂_p hdisj_int FA hFA_lt hFA_pt hμ₀_FA S_ex hS_sub hS_card hS_avoid
  set axB := hyperbolicAxis g hg γB hγB hneB
  have hcA : cA = pr '' axA := closedGeodesicSet_eq_image_hyperbolicAxis hg hγA hneA
  have hcB : cB = pr '' axB := closedGeodesicSet_eq_image_hyperbolicAxis hg hγB hneB
  have hpr_g : ∀ (δ : Γ g hg) (z : ℍ), pr (δ • z) = pr z := hyperbolicSurfaceProj_smul g hg
  have hpr_s : ∀ (δ : Γ g hg) (z : ℍ), pr ((δ : P2) • z) = pr z := hyperbolicSurfaceProj_smul g hg
  have hglA := mem_cgs_of_gl hg hγA hneA; have hglB := mem_cgs_of_gl hg hγB hneB
  have hhA'_rg : Set.range (geodesicLine hA') = axA :=
    hhA'_or.elim (· ▸ rfl) fun h ↦ by rw [h, range_geodesicLine_mul_pslS]; rfl
  obtain ⟨γ, hγ⟩ := (hyperbolicSurfaceProj_eq_iff g hg
    ((μ₁ : P2) • geodesicLine hA a₂) (geodesicLine hB β₀)).mp ((hpr_s μ₁ _).trans ha₂_p)
  let pFun : I → ℍ := fun u ↦
    if (u : ℝ) ≤ 1 / 2 then geodesicLine hB ((1 - 2 * (u : ℝ)) * β₀ + 2 * (u : ℝ) * β₁)
    else (μ₁ : P2) • geodesicLine hA ((2 - 2 * (u : ℝ)) * a₁ + (2 * (u : ℝ) - 1) * a₂)
  let p : C(I, ℍ) := ⟨pFun, by
    rw [← continuousOn_univ, ← show {u : I | (u : ℝ) ≤ 1 / 2} ∪ {u : I | 1 / 2 ≤ (u : ℝ)} =
      Set.univ from by ext u; exact ⟨fun _ ↦ trivial, fun _ ↦ le_total (u : ℝ) (1 / 2)⟩]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le continuous_subtype_val continuous_const)
      (isClosed_le continuous_const continuous_subtype_val)
    · exact ((isometry_geodesicLine hB).continuous.comp (by fun_prop : Continuous fun u : I ↦
        (1 - 2 * (u : ℝ)) * β₀ + 2 * (u : ℝ) * β₁)).continuousOn.congr fun u hu ↦ by
        simp only [pFun, show (u : ℝ) ≤ 1 / 2 from hu, ↓reduceIte, Function.comp_apply]
    · exact ((continuous_const_smul (μ₁ : P2)).comp ((isometry_geodesicLine hA).continuous.comp
        (by fun_prop : Continuous fun u : I ↦
          (2 - 2 * (u : ℝ)) * a₁ + (2 * (u : ℝ) - 1) * a₂))).continuousOn.congr fun u hu ↦ by
        dsimp only [pFun, Function.comp_apply]; split_ifs with hle
        · rw [le_antisymm hle hu,
            show (1 - 2 * (1 / 2 : ℝ)) * β₀ + 2 * (1 / 2) * β₁ = β₁ by ring,
            show (2 - 2 * (1 / 2 : ℝ)) * a₁ + (2 * (1 / 2) - 1) * a₂ = a₁ by ring]; exact ha₁.symm
        · rfl⟩
  obtain ⟨c, hper, hc_eq⟩ := equivariantLiftOfUnitPath hg γ p <| by
    have hp0 : p 0 = geodesicLine hB β₀ := by change pFun 0 = _; dsimp only [pFun]; norm_num
    change pFun 1 = _; dsimp only [pFun]; rw [hp0]
    simp only [Set.Icc.coe_one, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]
    rw [show (2 - 2 * (1 : ℝ)) * a₁ + (2 * 1 - 1) * a₂ = a₂ by ring]; exact hγ.symm
  let fC : C(Circle, Surf g hg) := descendPeriodicCircle (fun t ↦ pr (c t))
    ((isCoveringMap_hyperbolicSurfaceProj g hg).continuous.comp c.continuous)
    (fun t ↦ by rw [hper t]; exact hpr_g γ (c t))
  have hproj : ∀ t : ℝ, pr (c t) = fC (Circle.exp (2 * Real.pi * t)) :=
    fun t ↦ by dsimp only [fC]; rw [descendPeriodicCircle_apply_exp]
  have hrange : Set.range fC ⊆ cA ∪ cB := by
    rintro _ ⟨w, rfl⟩; obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [show θ = 2 * Real.pi * (θ / (2 * Real.pi)) by field_simp [h2pi], ← hproj, hc_eq, hpr_g]
    change pr (pFun _) ∈ _; dsimp only [pFun]; split_ifs
    · exact Or.inr (hglB _)
    · rw [hpr_s μ₁]; exact Or.inl (hglA _)
  have hfC_inj : Function.Injective fC := fun w₁ w₂ hw ↦ by
    obtain ⟨θ₁, rfl⟩ := Circle.exp_surjective w₁; obtain ⟨θ₂, rfl⟩ := Circle.exp_surjective w₂
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    set s₁ := θ₁ / (2 * Real.pi); set s₂ := θ₂ / (2 * Real.pi)
    have hθ₁ : θ₁ = 2 * Real.pi * s₁ := by dsimp [s₁]; field_simp [h2pi]
    have hθ₂ : θ₂ = 2 * Real.pi * s₂ := by dsimp [s₂]; field_simp [h2pi]
    rw [hθ₁, hθ₂, ← hproj, ← hproj, hc_eq s₁, hc_eq s₂, hpr_g, hpr_g] at hw
    set u₁ : I := ⟨s₁ - (⌊s₁⌋ : ℝ), Int.fract_nonneg s₁, (Int.fract_lt_one s₁).le⟩
    set u₂ : I := ⟨s₂ - (⌊s₂⌋ : ℝ), Int.fract_nonneg s₂, (Int.fract_lt_one s₂).le⟩
    have hcross : ∀ v₁ v₂ : I, (v₁ : ℝ) ≤ 1 / 2 → 1 / 2 < (v₂ : ℝ) → (v₂ : ℝ) < 1 →
        pr (p v₁) ≠ pr (p v₂) := fun v₁ v₂ hv1 hv2 hv2_lt heq ↦ by
      change pr (pFun v₁) = pr (pFun v₂) at heq
      simp only [pFun, hv1, not_le.mpr hv2, ↓reduceIte] at heq
      rw [hpr_s μ₁, show (2 - 2 * (v₂ : ℝ)) * a₁ + (2 * (v₂ : ℝ) - 1) * a₂ =
        (1 - (2 * (v₂ : ℝ) - 1)) * a₁ + (2 * (v₂ : ℝ) - 1) * a₂ by ring] at heq
      rcases eq_or_lt_of_le v₁.2.1 with hv10 | hv1pos
      · rw [show (1 - 2 * (v₁ : ℝ)) * β₀ + 2 * (v₁ : ℝ) * β₁ = β₀ by rw [← hv10]; ring,
          ← ha₂_p] at heq
        linarith [eq_of_proj_arc_eq hg hγA hneA hprimA hsimpA ha_len
          (u₁ := 1) (u₂ := 2 * (v₂ : ℝ) - 1) (abs_le.mpr ⟨by linarith, by linarith⟩)
          (by simpa only [sub_self, zero_mul, one_mul, zero_add] using heq)]
      · rcases eq_or_lt_of_le hv1 with hv1h | hv1lt
        · rw [show (1 - 2 * (v₁ : ℝ)) * β₀ + 2 * (v₁ : ℝ) * β₁ = β₁ by rw [hv1h]; ring,
            ← ha₁, hpr_s μ₁] at heq
          linarith [eq_of_proj_arc_eq hg hγA hneA hprimA hsimpA ha_len
            (u₁ := 0) (u₂ := 2 * (v₂ : ℝ) - 1) (abs_le.mpr ⟨by linarith, by linarith⟩)
            (by simpa only [sub_zero, one_mul, zero_mul, add_zero] using heq)]
        · exact hdisj_int _ (2 * (v₂ : ℝ) - 1) (by nlinarith) (by nlinarith) (by linarith)
            (by linarith) heq
    have hu_eq : (u₁ : ℝ) = (u₂ : ℝ) := by
      by_cases h1 : (u₁ : ℝ) ≤ 1 / 2 <;> by_cases h2 : (u₂ : ℝ) ≤ 1 / 2
      · change pr (pFun u₁) = pr (pFun u₂) at hw; simp only [pFun, h1, h2, ↓reduceIte] at hw
        linarith [eq_of_proj_arc_eq hg hγB hneB hprimB hsimpB
          (u₁ := 2 * (u₁ : ℝ)) (u₂ := 2 * (u₂ : ℝ))
          ⟨by rw [abs_of_pos (sub_pos.mpr hβlt)]; exact sub_pos.mpr hβlt,
           by rw [abs_of_pos (sub_pos.mpr hβlt)]; exact hβlen⟩
          (abs_le.mpr ⟨by linarith [u₁.2.1, h2], by linarith [u₂.2.1, h1]⟩) hw]
      · exact absurd hw (hcross u₁ u₂ h1 (lt_of_not_ge h2) (Int.fract_lt_one s₂))
      · exact absurd hw.symm (hcross u₂ u₁ h2 (lt_of_not_ge h1) (Int.fract_lt_one s₁))
      · change pr (pFun u₁) = pr (pFun u₂) at hw; simp only [pFun, h1, h2, ↓reduceIte] at hw
        rw [hpr_s μ₁, hpr_s μ₁] at hw
        have hu₁_lt : (u₁ : ℝ) < 1 := Int.fract_lt_one s₁
        have hu₂_lt : (u₂ : ℝ) < 1 := Int.fract_lt_one s₂
        linarith [eq_of_proj_arc_eq hg hγA hneA hprimA hsimpA ha_len
          (u₁ := 2 * (u₁ : ℝ) - 1) (u₂ := 2 * (u₂ : ℝ) - 1)
          (abs_le.mpr ⟨by linarith [lt_of_not_ge h1, hu₂_lt],
            by linarith [lt_of_not_ge h2, hu₁_lt]⟩)
          (by simpa only [show ∀ t : ℝ, (1 - (2 * t - 1)) * a₁ + (2 * t - 1) * a₂ =
            (2 - 2 * t) * a₁ + (2 * t - 1) * a₂ from fun t ↦ by ring] using hw)]
    rw [hθ₁, hθ₂]; refine circleExp2Pi_eq_iff.mpr ⟨⌊s₁⌋ - ⌊s₂⌋, ?_⟩
    change s₁ - (⌊s₁⌋ : ℝ) = s₂ - (⌊s₂⌋ : ℝ) at hu_eq; push_cast; linarith
  have hγA_eq : (γ : P2) • ((μ₀ : P2) • axA) = (μ₁ : P2) • axA := by
    obtain ⟨w, hw, hzw⟩ := hμ₀; dsimp only at hzw
    simpa only [Subgroup.coe_mul, mul_smul] using smul_axis_eq_of_inter hg hγA hneA hsimpA
      (δ₁ := γ * μ₀) (δ₂ := μ₁) ⟨w, hw, by push_cast; rw [mul_smul, hzw]⟩
      (by change γ • geodesicLine hB β₀ ∈ _; rw [hγ]; exact ⟨_, ⟨a₂, rfl⟩, rfl⟩)
  have hL_nest : (γ : P2) • Set.range (geodesicLine ((μ₀ : P2) * hA')) ⊆
      leftHalfPlane ((μ₀ : P2) * hA') := by
    rwa [← smul_range_geodesicLine, hhA'_rg, hγA_eq, ← hhA'_rg, smul_range_geodesicLine]
  have hH_nest : (γ : P2) • leftHalfPlane ((μ₀ : P2) * hA') ⊆ leftHalfPlane ((μ₀ : P2) * hA') := by
    have hlp := smul_LHP_of_smul_axis_eq hg hγA hneA (δ₁ := γ * μ₀) (δ₂ := μ₁)
      (by simpa only [Subgroup.coe_mul, mul_smul] using hγA_eq) hhA'_or
    rwa [show (γ : P2) • leftHalfPlane ((μ₀ : P2) * hA') = leftHalfPlane ((μ₁ : P2) * hA') from
      (by rw [← smul_leftHalfPlane, ← mul_smul]; rfl :
        (γ : P2) • leftHalfPlane ((μ₀ : P2) * hA') =
          ((γ * μ₀ : Γ g hg) : P2) • leftHalfPlane hA').trans (hlp.trans (smul_leftHalfPlane _ _))]
  have hne : (γ : P2) ≠ 1 := fun h1 ↦ Set.disjoint_left.mp
    (disjoint_leftHalfPlane_range_geodesicLine _)
    (hL_nest (by rw [h1, one_smul]; exact ⟨0, rfl⟩)) ⟨0, rfl⟩
  have hinter_ax := halfPlane_nesting_inter_axis_of_frame hg γ.2 hne
    ((Γ g hg).mul_mem ((Γ g hg).mul_mem μ₀.2 hγA) ((Γ g hg).inv_mem μ₀.2))
    (fun h1 ↦ hneA (by
      have : (μ₀ : P2)⁻¹ * ((μ₀ : P2) * γA * (μ₀ : P2)⁻¹) * (μ₀ : P2) = 1 := by rw [h1]; group
      simpa [mul_assoc] using this))
    (by rw [← smul_range_geodesicLine, hhA'_rg, smul_hyperbolicAxis_eq_conj hg hγA hneA μ₀.2])
    hL_nest hH_nest
  set cC := closedGeodesicSet hg (γ : P2) γ.2 hne; have hne_CA : cC ≠ cA := fun heq ↦ by
    obtain ⟨δ, hδ⟩ := exists_smul_axis_eq_of_cgs_eq hg γ.2 hne hγA hneA heq
    obtain ⟨z, hzC, hzL₀⟩ := hinter_ax; rw [← smul_range_geodesicLine, hhA'_rg] at hzL₀
    have hax_eq := hδ ▸ smul_axis_eq_of_inter hg hγA hneA hsimpA (hδ.symm ▸ hzC) hzL₀
    exact Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine _) (hL_nest (by
      rw [show (γ : P2) • Set.range (geodesicLine ((μ₀ : P2) * hA')) =
        Set.range (geodesicLine ((μ₀ : P2) * hA')) by
        rw [← smul_range_geodesicLine, hhA'_rg, ← hax_eq, smul_hyperbolicAxis_self]]
      exact ⟨0, rfl⟩)) ⟨0, rfl⟩
  have hinter_CA_ne : (cC ∩ cA).Nonempty := by
    obtain ⟨z, hzC, hzL₀⟩ := hinter_ax; rw [← smul_range_geodesicLine, hhA'_rg] at hzL₀
    obtain ⟨u, huA, hzu⟩ := hzL₀
    exact ⟨pr z, by
      dsimp only [cC]; rw [closedGeodesicSet_eq_image_hyperbolicAxis]; exact ⟨z, hzC, rfl⟩,
      hcA.symm ▸ ⟨u, huA, hzu ▸ (hpr_s μ₀ u).symm⟩⟩
  have hshift : ∀ {S : Set ℍ} (δ : Γ g hg) (t : ℝ), c t ∈ (δ : P2) • S →
      p ⟨t - (⌊t⌋ : ℝ), Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ ∈
        (((γ ^ (-⌊t⌋) * δ : Γ g hg) : P2)) • S ∧
      (δ : P2) • S = ((γ ^ ⌊t⌋ : Γ g hg) : P2) • ((((γ ^ (-⌊t⌋) * δ : Γ g hg) : P2)) • S) := by
    intro S δ t ht; rw [hc_eq t] at ht; obtain ⟨w, hw, hzw⟩ := ht; dsimp only at hzw
    refine ⟨⟨w, hw, ?_⟩, by rw [← mul_smul]; congr 1; push_cast; group⟩
    change ((γ ^ (-⌊t⌋) * δ : Γ g hg) : P2) • w = _
    push_cast; rw [mul_smul, hzw, Subgroup.smul_def, ← mul_smul]
    push_cast; rw [← zpow_add, neg_add_cancel, zpow_zero, one_smul]
  have hcard_lt : ∀ {γ₂ : Γ g hg} (hne₂ : (γ₂ : P2) ≠ 1)
      (hneC₂ : cC ≠ closedGeodesicSet hg (γ₂ : P2) γ₂.2 hne₂)
      (F : Finset (Γ g hg)), F.card < (cA ∩ cB).ncard →
      (∀ δ : Γ g hg, (Set.range c ∩ (δ : P2) • hyperbolicAxis g hg (γ₂ : P2) γ₂.2 hne₂).Nonempty →
        ∃ η ∈ F, ∃ m : ℤ, (δ : P2) • hyperbolicAxis g hg (γ₂ : P2) γ₂.2 hne₂ =
          (((γ ^ m * η : Γ g hg) : P2)) • hyperbolicAxis g hg (γ₂ : P2) γ₂.2 hne₂) →
      (cC ∩ closedGeodesicSet hg (γ₂ : P2) γ₂.2 hne₂).ncard < (cA ∩ cB).ncard :=
    fun {γ₂} hne₂ hneC₂ F hF hcov ↦ lt_of_le_of_lt ((Nat.cast_le (α := ℕ∞)).mp <| by
      rw [(finite_inter_closedGeodesicSet hg γ.2 hne γ₂.2 hne₂ hneC₂).cast_ncard_eq]
      exact encard_inter_closedGeodesic_le_of_lift_cover hg (γ₁ := γ) (γ₂ := γ₂)
        hne hne₂ hneC₂ hper F hcov) hF
  have hCA_lt := hcard_lt (γ₂ := ⟨γA, hγA⟩) hneA hne_CA FA hFA_lt fun δ ⟨_, ⟨t, rfl⟩, hδ⟩ ↦ by
    set u : I := ⟨t - (⌊t⌋ : ℝ), Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    set δ' : Γ g hg := γ ^ (-⌊t⌋) * δ; obtain ⟨hpu_mem, hδ_eq⟩ := hshift δ t hδ
    have hpow1 : (((γ ^ ⌊t⌋ : Γ g hg) : P2)) * (γ : P2) * (μ₀ : P2) =
        (((γ ^ (⌊t⌋ + 1) * μ₀ : Γ g hg) : P2)) := by push_cast; rw [zpow_add, zpow_one]
    by_cases hu_half : (u : ℝ) ≤ 1 / 2
    · rcases eq_or_lt_of_le u.2.1 with hu0 | hu_pos
      · exact ⟨μ₀, hμ₀_FA, ⌊t⌋, by
          rw [hδ_eq, smul_axis_eq_of_inter hg hγA hneA hsimpA ((show p u = geodesicLine hB β₀ by
            change pFun u = _; simp only [pFun, ← hu0]; norm_num) ▸ hpu_mem) hμ₀, ← mul_smul]; rfl⟩
      · rcases eq_or_lt_of_le hu_half with hu_eq | hu_lt
        · exact ⟨μ₀, hμ₀_FA, ⌊t⌋ + 1, by
            rw [hδ_eq, smul_axis_eq_of_inter hg hγA hneA hsimpA ((show p u = geodesicLine hB β₁ by
              change pFun u = _; simp only [pFun, hu_eq]; norm_num) ▸ hpu_mem) hμ₁,
              ← hγA_eq, ← mul_smul, ← mul_smul, hpow1]⟩
        · set s : ℝ := (1 - 2 * (u : ℝ)) * β₀ + 2 * (u : ℝ) * β₁
          have hpu_s : p u = geodesicLine hB s := by
            change pFun u = _; simp only [pFun, hu_half, ↓reduceIte]; rfl
          obtain ⟨w, hw, hzw⟩ := hpu_s ▸ hpu_mem; dsimp only at hzw
          obtain ⟨η, hηFA, hηmem⟩ := hFA_pt s (by nlinarith) (by nlinarith)
            (hcA.symm ▸ ⟨w, hw, by rw [← hpr_s δ' w, hzw]⟩)
          exact ⟨η, hηFA, ⌊t⌋, by
            rw [hδ_eq, smul_axis_eq_of_inter hg hγA hneA hsimpA (hpu_s ▸ hpu_mem) hηmem,
              ← mul_smul]; rfl⟩
    · exact ⟨μ₀, hμ₀_FA, ⌊t⌋ + 1, by
        rw [hδ_eq, smul_axis_eq_of_inter hg hγA hneA hsimpA hpu_mem
          (by change pFun u ∈ _; simp only [pFun, hu_half, ↓reduceIte]; exact ⟨_, ⟨_, rfl⟩, rfl⟩),
          ← hγA_eq, ← mul_smul, ← mul_smul, hpow1]⟩
  have hne_CB : cC ≠ cB := fun heq ↦ by rw [heq, Set.inter_comm] at hCA_lt; exact lt_irrefl _ hCA_lt
  have hAB_fin : (cA ∩ cB).Finite := finite_inter_closedGeodesicSet hg hγA hneA hγB hneB hneAB
  let R : Finset (Surf g hg) := hAB_fin.toFinset \ S_ex
  have hR_lt : 1 + R.card < (cA ∩ cB).ncard := by
    have hsub : S_ex ⊆ hAB_fin.toFinset := fun x hx ↦ (hAB_fin.mem_toFinset).mpr (hS_sub x hx)
    have hc : hAB_fin.toFinset.card = (cA ∩ cB).ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hcr : R.card = hAB_fin.toFinset.card - S_ex.card := by
      dsimp only [R]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have := Finset.card_le_card hsub; omega
  let liftB : Surf g hg → Γ g hg := fun y ↦ if h : ∃ (v : ℝ) (η : Γ g hg), 0 < v ∧ v < 1 ∧
      pr (geodesicLine hA ((1 - v) * a₁ + v * a₂)) = y ∧
      (μ₁ : P2) • geodesicLine hA ((1 - v) * a₁ + v * a₂) ∈ (η : P2) • axB
    then h.choose_spec.choose else 1
  have hCB_lt := hcard_lt (γ₂ := ⟨γB, hγB⟩) hneB hne_CB (insert 1 (R.image liftB))
    (lt_of_le_of_lt ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right Finset.card_image_le 1)) (by omega)) fun δ ⟨_, ⟨t, rfl⟩, hδ⟩ ↦ by
    set u : I := ⟨t - (⌊t⌋ : ℝ), Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    set δ' : Γ g hg := γ ^ (-⌊t⌋) * δ; obtain ⟨hpu_mem, hδ_eq⟩ := hshift δ t hδ
    by_cases hu_half : (u : ℝ) ≤ 1 / 2
    · exact ⟨1, Finset.mem_insert_self _ _, ⌊t⌋, by
        rw [hδ_eq, smul_axis_eq_of_inter hg hγB hneB hsimpB (δ₂ := 1) hpu_mem
          (by change pFun u ∈ _; simp only [pFun, hu_half, ↓reduceIte, Subgroup.coe_one, one_smul]
              exact ⟨_, rfl⟩), ← mul_smul]; rfl⟩
    · have hu_lt1 : (u : ℝ) < 1 := Int.fract_lt_one t; set v : ℝ := 2 * (u : ℝ) - 1
      have hv0 : 0 < v := by linarith [lt_of_not_ge hu_half]
      have hv1 : v < 1 := by linarith
      have hpuv : p u = (μ₁ : P2) • geodesicLine hA ((1 - v) * a₁ + v * a₂) := by
        change pFun u = _; simp only [pFun, hu_half, ↓reduceIte]; congr 2; dsimp only [v]; ring
      set y := pr (geodesicLine hA ((1 - v) * a₁ + v * a₂))
      obtain ⟨w, hw, hzw⟩ := hpuv ▸ hpu_mem; dsimp only at hzw
      have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨(hAB_fin.mem_toFinset).mpr
        ⟨hglA _, hcB.symm ▸ ⟨w, hw, by rw [← hpr_s δ' w, hzw, hpr_s μ₁]⟩⟩, hS_avoid v hv0 hv1⟩
      have hex_y : ∃ (v' : ℝ) (η : Γ g hg), 0 < v' ∧ v' < 1 ∧
          pr (geodesicLine hA ((1 - v') * a₁ + v' * a₂)) = y ∧
          (μ₁ : P2) • geodesicLine hA ((1 - v') * a₁ + v' * a₂) ∈ (η : P2) • axB :=
        ⟨v, δ', hv0, hv1, rfl, hpuv ▸ hpu_mem⟩
      have hspec := hex_y.choose_spec.choose_spec
      have hv_eq := eq_of_proj_arc_eq hg hγA hneA hprimA hsimpA ha_len
        (abs_le.mpr ⟨by linarith [hspec.1, hv1], by linarith [hspec.2.1, hv0]⟩) hspec.2.2.1
      exact ⟨liftB y, Finset.mem_insert_of_mem (Finset.mem_image_of_mem liftB hyR), ⌊t⌋, by
        rw [hδ_eq, smul_axis_eq_of_inter hg hγB hneB hsimpB (δ₂ := liftB y) hpu_mem
          (by rw [show liftB y = hex_y.choose_spec.choose by simp only [liftB, hex_y, ↓reduceDIte],
            hpuv, ← hv_eq]; exact hspec.2.2.2), ← mul_smul]; rfl⟩
  refine ⟨(γ : P2), γ.2, hne, isPrimitiveHyp_of_injective_circleMap hg hfC_inj hne hproj hper,
    axis_disjoint_of_injective_circleMap hg hfC_inj hne hproj hper, hne_CA, hne_CB,
    Nat.succ_le_of_lt ((Set.ncard_pos
      (finite_inter_closedGeodesicSet hg γ.2 hne hγA hneA hne_CA)).mpr hinter_CA_ne),
    hCA_lt, hCB_lt, fun γD hγD hneD hDA hDB ↦ (closedGeodesicSet_eq_or_disjoint_of_disjoint_ranges
      hg (γ₁ := γ) (γ₂ := ⟨γD, hγD⟩) (Set.disjoint_left.mpr fun _ hxC hxD ↦ (hrange hxC).elim
        (Set.disjoint_left.mp hDA hxD) (Set.disjoint_left.mp hDB hxD)) hne hneD hproj
      (c₂ := ⟨fun t ↦ geodesicLine (hyperbolicAxisFrame g hg γD hγD hneD)
        (t * hyperbolicTranslationLength g hg γD hγD hneD),
        (isometry_geodesicLine _).continuous.comp (continuous_id.mul continuous_const)⟩)
      (fun t ↦ (closedGeodesicMap_apply_exp hg hγD hneD t).symm) hper (fun t ↦ by
        change geodesicLine _ ((t + 1) * _) = (⟨γD, hγD⟩ : Γ g hg) • geodesicLine _ (t * _)
        rw [Subgroup.smul_def, add_mul, one_mul, smul_geodesicLine_hyperbolicAxisFrame])).elim
      (fun hCD ↦ let ⟨_, hxC, hxA⟩ := hinter_CA_ne; absurd hxA <| Set.disjoint_left.mp hDA
        (hCD ▸ (hxC : _ ∈ closedGeodesicSet hg (γ : P2) γ.2 hne))) id⟩

private lemma exists_arc_endpoints {g : ℕ} (hg : 2 ≤ g) {γA : P2} (hγA : γA ∈ Γ g hg)
    (hneA : γA ≠ 1) (hprimA : IsPrimitiveHyp g hg γA) (hsimpA : SimpleAxis hg hγA hneA)
    {x₀ : Surf g hg} (hx₀ : x₀ ∈ closedGeodesicSet hg γA hγA hneA) (a₁ : ℝ)
    (hne : x₀ ≠ hyperbolicSurfaceProj g hg
      (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA) a₁)) :
    let hA := hyperbolicAxisFrame g hg γA hγA hneA
    let ℓA := hyperbolicTranslationLength g hg γA hγA hneA
    ∃ a_fwd a_bwd : ℝ, 0 < a_fwd - a₁ ∧ a_fwd - a₁ < ℓA ∧ 0 < a₁ - a_bwd ∧ a₁ - a_bwd < ℓA ∧
      a_fwd - a_bwd = ℓA ∧ hyperbolicSurfaceProj g hg (geodesicLine hA a_fwd) = x₀ ∧
      hyperbolicSurfaceProj g hg (geodesicLine hA a_bwd) = x₀ := by
  intro hA ℓA; have hℓA := hyperbolicTranslationLength_pos g hg γA hγA hneA
  obtain ⟨s₀, hs₀I, hs₀p⟩ := exists_mem_Ico_proj_gl hg hγA hneA hx₀
  set n₁ : ℤ := ⌊a₁ / ℓA⌋; set r₁ : ℝ := a₁ - (n₁ : ℝ) * ℓA
  have hr₁I : r₁ ∈ Set.Ico 0 ℓA := ⟨by linarith [(le_div_iff₀ hℓA).mp (Int.floor_le (a₁ / ℓA))],
    by linarith [(div_lt_iff₀ hℓA).mp (Int.lt_floor_add_one (a₁ / ℓA))]⟩
  have hs₀_ne : s₀ ≠ r₁ := fun heq ↦ hne <| by
    rw [← hs₀p, heq]; exact (proj_gl_eq_iff_of_simple hg hγA hneA hprimA hsimpA r₁ a₁).mpr
      ⟨-n₁, by dsimp [r₁]; push_cast; ring⟩
  let a_fwd : ℝ := (n₁ : ℝ) * ℓA + (if r₁ < s₀ then s₀ else s₀ + ℓA)
  let a_bwd : ℝ := (n₁ : ℝ) * ℓA + (if s₀ < r₁ then s₀ else s₀ - ℓA)
  have h1 : a_fwd - a₁ = (if r₁ < s₀ then s₀ else s₀ + ℓA) - r₁ := by dsimp [a_fwd, r₁]; ring
  have h2 : a₁ - a_bwd = r₁ - (if s₀ < r₁ then s₀ else s₀ - ℓA) := by dsimp [a_bwd, r₁]; ring
  refine ⟨a_fwd, a_bwd, by rw [h1]; split_ifs <;> linarith [hs₀I.1, hr₁I.2],
    by rw [h1]; split_ifs with h <;> [linarith [hs₀I.2, hr₁I.1];
      linarith [lt_of_le_of_ne (not_lt.mp h) hs₀_ne]],
    by rw [h2]; split_ifs <;> linarith [hr₁I.1, hs₀I.2],
    by rw [h2]; split_ifs with h <;> [linarith [hr₁I.2, hs₀I.1];
      linarith [lt_of_le_of_ne (not_lt.mp h) hs₀_ne.symm]],
    by dsimp only [a_fwd, a_bwd]; rcases lt_or_gt_of_ne hs₀_ne with h | h <;>
      (simp only [h, not_lt.mpr h.le, ↓reduceIte]; ring),
    by rw [← hs₀p]; refine (proj_gl_eq_iff_of_simple hg hγA hneA hprimA hsimpA _ _).mpr ?_
       dsimp only [a_fwd]; split_ifs <;> [exact ⟨n₁, by ring⟩; exact ⟨n₁ + 1, by push_cast; ring⟩],
    by rw [← hs₀p]; refine (proj_gl_eq_iff_of_simple hg hγA hneA hprimA hsimpA _ _).mpr ?_
       dsimp only [a_bwd]; split_ifs <;> [exact ⟨n₁, by ring⟩; exact ⟨n₁ - 1, by push_cast; ring⟩]⟩

/-- **Main geodesic intersection surgery theorem**: for distinct primitive simple closed geodesics
`A, B` with `|A ∩ B| ≥ 3`, or `|A ∩ B| ≥ 2` and two distinct equal-sign intersections, yields a
primitive simple closed geodesic `C ≠ A, B` meeting `A`, meeting both `A, B` strictly fewer times
than `|A ∩ B|`, and disjoint from every closed geodesic disjoint from `A` and `B`. -/
theorem exists_surgery_curve_of_inter_ge_three_or_same_sign {g : ℕ} (hg : 2 ≤ g)
    {γA γB : PSL(2, ℝ)} (hγA : γA ∈ hyperbolicSurfaceGroup g hg) (hneA : γA ≠ 1)
    (hprimA : IsPrimitiveHyp g hg γA) (hsimpA : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γA hγA hneA = hyperbolicAxis g hg γA hγA hneA ∨
        Disjoint (δ • hyperbolicAxis g hg γA hγA hneA) (hyperbolicAxis g hg γA hγA hneA))
    (hγB : γB ∈ hyperbolicSurfaceGroup g hg) (hneB : γB ≠ 1) (hprimB : IsPrimitiveHyp g hg γB)
    (hsimpB : ∀ δ ∈ hyperbolicSurfaceGroup g hg,
      δ • hyperbolicAxis g hg γB hγB hneB = hyperbolicAxis g hg γB hγB hneB ∨
        Disjoint (δ • hyperbolicAxis g hg γB hγB hneB) (hyperbolicAxis g hg γB hγB hneB))
    (hneAB : closedGeodesicSet hg γA hγA hneA ≠ closedGeodesicSet hg γB hγB hneB)
    (hcond : 3 ≤ (closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB).ncard ∨
      (2 ≤ (closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB).ncard ∧
        ∃ x y, x ∈ closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB ∧
          y ∈ closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB ∧ x ≠ y ∧
          surfaceCrossingSign hg hγA hneA hγB hneB hneAB x =
            surfaceCrossingSign hg hγA hneA hγB hneB hneAB y)) :
    ∃ (γC : PSL(2, ℝ)) (hγC : γC ∈ hyperbolicSurfaceGroup g hg) (hneC : γC ≠ 1),
      IsPrimitiveHyp g hg γC ∧ (∀ δ ∈ hyperbolicSurfaceGroup g hg,
        δ • hyperbolicAxis g hg γC hγC hneC = hyperbolicAxis g hg γC hγC hneC ∨
          Disjoint (δ • hyperbolicAxis g hg γC hγC hneC) (hyperbolicAxis g hg γC hγC hneC)) ∧
      closedGeodesicSet hg γC hγC hneC ≠ closedGeodesicSet hg γA hγA hneA ∧
      closedGeodesicSet hg γC hγC hneC ≠ closedGeodesicSet hg γB hγB hneB ∧
      1 ≤ (closedGeodesicSet hg γC hγC hneC ∩ closedGeodesicSet hg γA hγA hneA).ncard ∧
      (closedGeodesicSet hg γC hγC hneC ∩ closedGeodesicSet hg γA hγA hneA).ncard <
        (closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB).ncard ∧
      (closedGeodesicSet hg γC hγC hneC ∩ closedGeodesicSet hg γB hγB hneB).ncard <
        (closedGeodesicSet hg γA hγA hneA ∩ closedGeodesicSet hg γB hγB hneB).ncard ∧
      ∀ (γD : PSL(2, ℝ)) (hγD : γD ∈ hyperbolicSurfaceGroup g hg) (hneD : γD ≠ 1),
        Disjoint (closedGeodesicSet hg γD hγD hneD) (closedGeodesicSet hg γA hγA hneA) →
        Disjoint (closedGeodesicSet hg γD hγD hneD) (closedGeodesicSet hg γB hγB hneB) →
        Disjoint (closedGeodesicSet hg γC hγC hneC) (closedGeodesicSet hg γD hγD hneD) := by
  classical
  set pr := hyperbolicSurfaceProj g hg; set hA := hyperbolicAxisFrame g hg γA hγA hneA
  set ℓA := hyperbolicTranslationLength g hg γA hγA hneA
  set hB := hyperbolicAxisFrame g hg γB hγB hneB
  set ℓB := hyperbolicTranslationLength g hg γB hγB hneB
  set axA := hyperbolicAxis g hg γA hγA hneA; set cA := closedGeodesicSet hg γA hγA hneA
  set cB := closedGeodesicSet hg γB hγB hneB
  set cs := surfaceCrossingSign hg hγA hneA hγB hneB hneAB
  have hpr_s : ∀ (δ : Γ g hg) (z : ℍ), pr (δ • z) = pr z := hyperbolicSurfaceProj_smul g hg
  have hglA : ∀ t, pr (geodesicLine hA t) ∈ cA := mem_cgs_of_gl hg hγA hneA
  have hglB : ∀ t, pr (geodesicLine hB t) ∈ cB := mem_cgs_of_gl hg hγB hneB
  have hAB_fin : (cA ∩ cB).Finite := finite_inter_closedGeodesicSet hg hγA hneA hγB hneB hneAB
  set k : ℕ := (cA ∩ cB).ncard; have hk2 : 2 ≤ k := by rcases hcond with h3 | ⟨h2, _⟩ <;> omega
  let TB : Set ℝ := {t ∈ Set.Ico 0 ℓB | pr (geodesicLine hB t) ∈ cA}
  have hTB_inj : Set.InjOn (fun t : ℝ ↦ pr (geodesicLine hB t)) TB := fun t₁ ht₁ t₂ ht₂ heq ↦
    eq_of_proj_gl_eq_of_abs_lt hg hγB hneB hprimB hsimpB
      (abs_sub_lt_iff.mpr ⟨by linarith [ht₁.1.2, ht₂.1.1], by linarith [ht₂.1.2, ht₁.1.1]⟩) heq
  have hTB_img : (fun t : ℝ ↦ pr (geodesicLine hB t)) '' TB = cA ∩ cB := by
    ext x; refine ⟨fun ⟨t, ⟨_, htA⟩, ht⟩ ↦ ht ▸ ⟨htA, hglB t⟩, fun ⟨hxA, hxB⟩ ↦ ?_⟩
    obtain ⟨t, htI, htp⟩ := exists_mem_Ico_proj_gl hg hγB hneB hxB
    exact ⟨t, ⟨htI, by rw [show pr (geodesicLine hB t) = x from htp]; exact hxA⟩, htp⟩
  have hTB_fin : TB.Finite := Set.Finite.of_finite_image (hTB_img ▸ hAB_fin) hTB_inj
  have hTB_card : hTB_fin.toFinset.card = k := by
    have himg : hTB_fin.toFinset.image (fun t ↦ pr (geodesicLine hB t)) = hAB_fin.toFinset := by
      ext x; simp only [Finset.mem_image, Set.Finite.mem_toFinset, ← hTB_img, Set.mem_image]
    rw [← Finset.card_image_of_injOn (by simpa only [Set.Finite.coe_toFinset] using hTB_inj),
      himg, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  let emb : Fin k ↪o ℝ := hTB_fin.toFinset.orderEmbOfFin hTB_card
  let tB : Fin k → ℝ := fun j ↦ emb j; have htB_mem : ∀ j : Fin k, tB j ∈ TB := fun j ↦
    (hTB_fin.mem_toFinset).mp (Finset.orderEmbOfFin_mem _ hTB_card j)
  have htB_mono : StrictMono tB := emb.strictMono
  have htB_all : ∀ t ∈ Set.Ico 0 ℓB, pr (geodesicLine hB t) ∈ cA ↔ ∃ j : Fin k, t = tB j :=
    fun t htI ↦ ⟨fun htA ↦ by
      obtain ⟨j, rfl⟩ : t ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin hTB_fin.toFinset hTB_card]
        exact (hTB_fin.mem_toFinset).mpr ⟨htI, htA⟩
      exact ⟨j, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ (htB_mem j).2⟩
  let xB : Fin k → Surf g hg := fun j ↦ pr (geodesicLine hB (tB j))
  have hxB_mem : ∀ j : Fin k, xB j ∈ cA ∩ cB := fun j ↦ ⟨(htB_mem j).2, hglB (tB j)⟩
  have hx_ne : ∀ {i j : Fin k}, i.val ≠ j.val → xB i ≠ xB j := fun h heq ↦
    h (congrArg Fin.val (emb.injective (hTB_inj (htB_mem _) (htB_mem _) heq)))
  let nextIdx : Fin k → Fin k := fun j ↦ if h : j.val + 1 < k then ⟨j.val + 1, h⟩ else ⟨0, by omega⟩
  have hnext_lt : ∀ {j : Fin k} (h : j.val + 1 < k), nextIdx j = ⟨j.val + 1, h⟩ :=
    fun h ↦ by simp only [nextIdx, h, ↓reduceDIte]
  let tNext : Fin k → ℝ := fun j ↦
    if h : j.val + 1 < k then tB ⟨j.val + 1, h⟩ else tB ⟨0, by omega⟩ + ℓB
  have htNext_proj : ∀ j : Fin k, pr (geodesicLine hB (tNext j)) = xB (nextIdx j) := fun j ↦ by
    dsimp only [tNext, nextIdx, xB]; split_ifs
    · rfl
    · rw [← smul_geodesicLine_hyperbolicAxisFrame g hg γB hγB hneB]; exact hpr_s ⟨γB, hγB⟩ _
  have htNext_open : ∀ (j : Fin k) (u : ℝ), tB j < u → u < tNext j →
      pr (geodesicLine hB u) ∉ cA := fun j u hlo hhi huA ↦ by
    dsimp only [tNext] at hhi; split_ifs at hhi with h
    · obtain ⟨i, rfl⟩ := (htB_all u ⟨by linarith [(htB_mem j).1.1],
        by linarith [(htB_mem ⟨j.val + 1, h⟩).1.2]⟩).mp huA
      exact absurd (Nat.succ_le_of_lt (htB_mono.lt_iff_lt.mp hlo))
        (not_le_of_gt (htB_mono.lt_iff_lt.mp hhi))
    · by_cases huℓ : u < ℓB
      · obtain ⟨i, rfl⟩ := (htB_all u ⟨by linarith [(htB_mem j).1.1], huℓ⟩).mp huA
        have h1 : j.val < i.val := htB_mono.lt_iff_lt.mp hlo; have := i.isLt; omega
      · obtain ⟨i, hi⟩ := (htB_all (u - ℓB) ⟨by linarith,
          by linarith [(htB_mem ⟨0, by omega⟩).1.2]⟩).mp <| by
            rwa [show geodesicLine hB u = (⟨γB, hγB⟩ : Γ g hg) • geodesicLine hB (u - ℓB) by
              rw [Subgroup.smul_def, smul_geodesicLine_hyperbolicAxisFrame, sub_add_cancel],
              hpr_s] at huA
        exact Nat.not_lt_zero i.val (htB_mono.lt_iff_lt.mp (by linarith : tB i < tB ⟨0, by omega⟩))
  have hliftA : ∀ t : ℝ, pr (geodesicLine hB t) ∈ cA →
      ∃ μ : Γ g hg, geodesicLine hB t ∈ (μ : P2) • axA := fun t htA ↦ by
    rw [show cA = pr '' axA from closedGeodesicSet_eq_image_hyperbolicAxis hg hγA hneA] at htA
    obtain ⟨w, hwA, hwp⟩ := htA
    obtain ⟨μ, hμ⟩ := (hyperbolicSurfaceProj_eq_iff g hg (geodesicLine hB t) w).mp hwp.symm
    exact ⟨μ, w, hwA, hμ⟩
  let fA : Bool → P2 := fun b ↦ if b then hA else hA * TauCeti.pslS
  have hfA_or : ∀ b, fA b = hA ∨ fA b = hA * TauCeti.pslS := fun b ↦ by cases b <;> simp [fA]
  have hfA_rg : ∀ b, Set.range (geodesicLine (fA b)) = axA := fun b ↦ by
    cases b <;> simp [fA, range_geodesicLine_mul_pslS, hA, axA, hyperbolicAxis_def]
  have hdisj_ax : ∀ {ta tb : ℝ} {μa μb : Γ g hg} (b : Bool), ta ≠ tb →
      geodesicLine hB ta ∈ (μa : P2) • axA → geodesicLine hB tb ∈ (μb : P2) • axA →
      Disjoint (Set.range (geodesicLine ((μa : P2) * fA b)))
        (Set.range (geodesicLine ((μb : P2) * fA b))) := fun {ta tb μa μb} b hne_t ha hb ↦ by
    rw [← smul_range_geodesicLine, ← smul_range_geodesicLine, hfA_rg b]
    refine Set.disjoint_left.mpr fun _ h1 h2 ↦ hne_t ?_
    have heq : (μa : P2) • axA = (μb : P2) • axA := smul_axis_eq_of_inter hg hγA hneA hsimpA h1 h2
    have haxA : axA = Set.range (geodesicLine hA) := hyperbolicAxis_def g hg γA hγA hneA
    rw [haxA, smul_range_geodesicLine] at ha; rw [← heq, haxA, smul_range_geodesicLine] at hb
    exact (isometry_geodesicLine hB).injective (geodesicLine_inter_subsingleton
      (smul_range_gl_ne_of_cgs_ne hg hγA hneA hγB hneB hneAB μa rfl)
      ⟨ha, ⟨ta, rfl⟩⟩ ⟨hb, ⟨tb, rfl⟩⟩)
  have hcross : ∀ {t : ℝ} {μ : Γ g hg} (b : Bool), geodesicLine hB t ∈ (μ : P2) • axA →
      (cs (pr (geodesicLine hB t)) = b →
        (∀ s, t < s → geodesicLine hB s ∈ leftHalfPlane ((μ : P2) * fA b)) ∧
        (∀ s, s < t → geodesicLine hB s ∈ rightHalfPlane ((μ : P2) * fA b))) ∧
      (cs (pr (geodesicLine hB t)) ≠ b →
        (∀ s, t < s → geodesicLine hB s ∈ rightHalfPlane ((μ : P2) * fA b)) ∧
        (∀ s, s < t → geodesicLine hB s ∈ leftHalfPlane ((μ : P2) * fA b))) := fun b hμ ↦
    let hs := gl_crossing_sides (smul_range_gl_ne_of_cgs_ne hg hγA hneA hγB hneB hneAB _
      (hfA_rg b)) (by rw [← smul_range_geodesicLine, hfA_rg b]; exact hμ)
    let hiff := mem_bLHP_hA'_iff hg hγA hneA hsimpA hγB hneB hsimpB hneAB rfl hμ ⟨_, rfl⟩ b
    ⟨fun h ↦ hs.1 (hiff.mpr h), fun h ↦ hs.2 (mt hiff.mp h)⟩
  have hnot_end : ∀ {a₁ a₂ u : ℝ}, (0 < |a₂ - a₁| ∧ |a₂ - a₁| < ℓA) → 0 < u → u < 1 →
      pr (geodesicLine hA ((1 - u) * a₁ + u * a₂)) ≠ pr (geodesicLine hA a₁) ∧
      pr (geodesicLine hA ((1 - u) * a₁ + u * a₂)) ≠ pr (geodesicLine hA a₂) := fun ha hu0 hu1 ↦
    ⟨fun heq ↦ by
      linarith [eq_of_proj_arc_eq hg hγA hneA hprimA hsimpA ha (u₁ := _) (u₂ := 0)
        (abs_le.mpr ⟨by linarith, by linarith⟩)
        (by simpa only [sub_zero, one_mul, zero_mul, add_zero] using heq)],
     fun heq ↦ by
      linarith [eq_of_proj_arc_eq hg hγA hneA hprimA hsimpA ha (u₁ := _) (u₂ := 1)
        (abs_le.mpr ⟨by linarith, by linarith⟩)
        (by simpa only [sub_self, zero_mul, one_mul, zero_add] using heq)]⟩
  by_cases hsame : ∃ j : Fin k, cs (xB j) = cs (xB (nextIdx j))
  · obtain ⟨j, hj_sign⟩ := hsame; let β₀ := tB j; let β₁ := tNext j
    have hβlt : β₀ < β₁ := by
      dsimp only [β₀, β₁, tNext]; split_ifs with h <;>
        [exact htB_mono (Nat.lt_succ_self j.val);
         linarith [(htB_mem ⟨0, by omega⟩).1.1, (htB_mem j).1.2]]
    have hβlen : β₁ - β₀ < ℓB := by
      dsimp only [β₀, β₁, tNext]; split_ifs with h <;>
        [linarith [(htB_mem j).1.1, (htB_mem ⟨j.val + 1, h⟩).1.2];
         linarith [htB_mono (show (⟨0, by omega⟩ : Fin k) < j from by change 0 < j.val; omega)]]
    have hβ_ne : xB j ≠ xB (nextIdx j) := hx_ne <| by
      dsimp only [nextIdx]; split_ifs <;> [change j.val ≠ j.val + 1; change j.val ≠ 0] <;>
        [omega; (have := j.isLt; omega)]
    obtain ⟨μ₀, hμ₀⟩ := hliftA β₀ (htB_mem j).2
    obtain ⟨μ₁, hμ₁⟩ := hliftA β₁ ((htNext_proj j).symm ▸ (htB_mem (nextIdx j)).2)
    set b₀ := cs (xB j); have hdisj₀₁ := hdisj_ax b₀ hβlt.ne hμ₀ hμ₁
    have hL_sub := range_sub_LHP_of_disj hdisj₀₁ ⟨geodesicLine hB β₁,
      by rw [← smul_range_geodesicLine, hfA_rg b₀]; exact hμ₁, ((hcross b₀ hμ₀).1 rfl).1 β₁ hβlt⟩
    have hL₀_sub := range_sub_RHP_of_disj hdisj₀₁.symm ⟨geodesicLine hB β₀,
      by rw [← smul_range_geodesicLine, hfA_rg b₀]; exact hμ₀,
      ((hcross b₀ hμ₁).1 (by rw [htNext_proj j]; exact hj_sign.symm)).2 β₀ hβlt⟩
    have ⟨_, ⟨a₁, rfl⟩, ha₁⟩ := hμ₁
    change (μ₁ : P2) • geodesicLine hA a₁ = geodesicLine hB β₁ at ha₁
    have hpa₁ : pr (geodesicLine hA a₁) = xB (nextIdx j) := by
      rw [← htNext_proj j, ← ha₁, ← Subgroup.smul_def, hpr_s]
    obtain ⟨a₂, _, hfwd0, hfwdL, _, _, _, ha₂_p, _⟩ :=
      exists_arc_endpoints hg hγA hneA hprimA hsimpA (htB_mem j).2 a₁
        (by change xB j ≠ pr (geodesicLine hA a₁); rw [hpa₁]; exact hβ_ne)
    have ha_len : 0 < |a₂ - a₁| ∧ |a₂ - a₁| < ℓA := by rw [abs_of_pos hfwd0]; exact ⟨hfwd0, hfwdL⟩
    exact surgery_from_arc hg hγA hneA hprimA hsimpA hγB hneB hprimB hsimpB hneAB
      hβlt hβlen hμ₀ hμ₁ (hfA_or b₀) hL_sub (LHP_sub_of_disj hL_sub hL₀_sub) ha₁ ha_len ha₂_p
      (fun u₁ _ hu₁0 hu₁1 _ _ heq ↦ htNext_open j u₁ hu₁0 hu₁1
        (by change pr (geodesicLine hB u₁) = _ at heq; rw [heq]; exact hglA _))
      {μ₀} (by rw [Finset.card_singleton]; change 1 < k; omega)
      (fun u hu0 hu1 huA ↦ absurd huA (htNext_open j u hu0 hu1))
      (Finset.mem_singleton_self _) {xB j, xB (nextIdx j)}
      (fun x hx ↦ (Finset.mem_insert.mp hx).elim (· ▸ hxB_mem j)
        (fun hx2 ↦ (Finset.mem_singleton.mp hx2) ▸ hxB_mem (nextIdx j)))
      (by rw [Finset.card_pair hβ_ne]) (fun u hu0 hu1 hmem ↦
        (Finset.mem_insert.mp hmem).elim
          (fun h0 ↦ (hnot_end ha_len hu0 hu1).2 (h0.trans ha₂_p.symm))
          (fun h1 ↦ (hnot_end ha_len hu0 hu1).1 ((Finset.mem_singleton.mp h1).trans hpa₁.symm)))
  · have hdiff : ∀ j : Fin k, cs (xB j) ≠ cs (xB (nextIdx j)) := fun j h ↦ hsame ⟨j, h⟩
    have hk3 : 3 ≤ k := hcond.elim id fun ⟨_, x, y, hx, hy, hxy, hsign_xy⟩ ↦
      by_contra fun hk_lt ↦ by
        obtain ⟨tx, htxI, htxp⟩ := exists_mem_Ico_proj_gl hg hγB hneB hx.2
        obtain ⟨ix, rfl⟩ := (htB_all tx htxI).mp
          (by rw [show pr (geodesicLine hB tx) = x from htxp]; exact hx.1)
        obtain ⟨ty, htyI, htyp⟩ := exists_mem_Ico_proj_gl hg hγB hneB hy.2
        obtain ⟨iy, rfl⟩ := (htB_all ty htyI).mp
          (by rw [show pr (geodesicLine hB ty) = y from htyp]; exact hy.1)
        rw [← htxp, ← htyp] at hxy hsign_xy
        have hixy : ix.val ≠ iy.val := fun h ↦ hxy (congrArg xB (Fin.ext h))
        have h01 : cs (xB ⟨0, by omega⟩) ≠ cs (xB ⟨1, by omega⟩) :=
          hnext_lt (j := ⟨0, by omega⟩) (by change 0 + 1 < k; omega) ▸ hdiff ⟨0, by omega⟩
        rcases (show (ix.val = 0 ∧ iy.val = 1) ∨ (ix.val = 1 ∧ iy.val = 0) by
          have := ix.isLt; have := iy.isLt; omega) with ⟨h0, h1⟩ | ⟨h1, h0⟩
        · have hix : ix = ⟨0, by omega⟩ := Fin.ext h0; have hiy : iy = ⟨1, by omega⟩ := Fin.ext h1
          rw [hix, hiy] at hsign_xy; exact h01 hsign_xy
        · have hix : ix = ⟨1, by omega⟩ := Fin.ext h1; have hiy : iy = ⟨0, by omega⟩ := Fin.ext h0
          rw [hix, hiy] at hsign_xy; exact h01 hsign_xy.symm
    let i₀ : Fin k := ⟨0, by omega⟩; let i₁ : Fin k := ⟨1, by omega⟩
    let i₂ : Fin k := ⟨2, by omega⟩
    have hsign01 : cs (xB i₀) ≠ cs (xB i₁) := by
      simpa only [hnext_lt (j := i₀) (by change 0 + 1 < k; omega)] using hdiff i₀
    have hsign12 : cs (xB i₁) ≠ cs (xB i₂) := by
      simpa only [hnext_lt (j := i₁) (by change 1 + 1 < k; omega)] using hdiff i₁
    have hsign02 : cs (xB i₀) = cs (xB i₂) := by
      revert hsign01 hsign12; generalize cs (xB i₀) = c0; generalize cs (xB i₁) = c1
      generalize cs (xB i₂) = c2; cases c0 <;> cases c1 <;> cases c2 <;> decide
    let β₀ := tB i₀; let β₁ := tB i₁; let β₂ := tB i₂
    have hβ01 : β₀ < β₁ := htB_mono (Fin.mk_lt_mk.mpr (by omega))
    have hβ12 : β₁ < β₂ := htB_mono (Fin.mk_lt_mk.mpr (by omega))
    have hβ02_ne : xB i₀ ≠ xB i₂ := hx_ne (by simp [i₀, i₂])
    have hβ01_ne : xB i₀ ≠ xB i₁ := hx_ne (by simp [i₀, i₁])
    have hβ12_ne : xB i₁ ≠ xB i₂ := hx_ne (by simp [i₁, i₂])
    obtain ⟨μ₀, hμ₀⟩ := hliftA β₀ (htB_mem i₀).2; obtain ⟨μ₁, hμ₁⟩ := hliftA β₁ (htB_mem i₁).2
    obtain ⟨μ₂, hμ₂⟩ := hliftA β₂ (htB_mem i₂).2
    set b₀ := cs (xB i₀); have hcross₁ := (hcross b₀ hμ₁).2 hsign01.symm
    have hdisj01 := hdisj_ax b₀ hβ01.ne hμ₀ hμ₁; have hdisj12 := hdisj_ax b₀ hβ12.ne hμ₁ hμ₂
    have hR1_in_L0 := RHP_sub_LHP_of_disj
      (range_sub_LHP_of_disj hdisj01 ⟨geodesicLine hB β₁,
        by rw [← smul_range_geodesicLine, hfA_rg b₀]; exact hμ₁, ((hcross b₀ hμ₀).1 rfl).1 β₁ hβ01⟩)
      (range_sub_LHP_of_disj hdisj01.symm ⟨geodesicLine hB β₀,
        by rw [← smul_range_geodesicLine, hfA_rg b₀]; exact hμ₀, hcross₁.2 β₀ hβ01⟩)
    have hL2_in_R1 := range_sub_RHP_of_disj hdisj12 ⟨geodesicLine hB β₂,
      by rw [← smul_range_geodesicLine, hfA_rg b₀]; exact hμ₂, hcross₁.1 β₂ hβ12⟩
    have hH2_in_R1 := LHP_sub_RHP_of_disj hL2_in_R1 (range_sub_RHP_of_disj hdisj12.symm
      ⟨geodesicLine hB β₁, by rw [← smul_range_geodesicLine, hfA_rg b₀]; exact hμ₁,
        ((hcross b₀ hμ₂).1 hsign02.symm).2 β₁ hβ12⟩)
    have ⟨_, ⟨a₁, rfl⟩, ha₁⟩ := hμ₂
    change (μ₂ : P2) • geodesicLine hA a₁ = geodesicLine hB β₂ at ha₁
    have hpa₁ : pr (geodesicLine hA a₁) = xB i₂ := by
      change _ = pr (geodesicLine hB β₂); rw [← ha₁, ← Subgroup.smul_def, hpr_s]
    obtain ⟨a_fwd, a_bwd, hfwd0, hfwdL, hbwd0, hbwdL, hdiff_fb, hfwd_p, hbwd_p⟩ :=
      exists_arc_endpoints hg hγA hneA hprimA hsimpA (htB_mem i₀).2 a₁
        (by change xB i₀ ≠ pr (geodesicLine hA a₁); rw [hpa₁]; exact hβ02_ne)
    obtain ⟨a₂, ha_len, ha₂_p, ha₂_avoid⟩ : ∃ a₂ : ℝ, (0 < |a₂ - a₁| ∧ |a₂ - a₁| < ℓA) ∧
        pr (geodesicLine hA a₂) = xB i₀ ∧
        ∀ u : ℝ, 0 < u → u < 1 → pr (geodesicLine hA ((1 - u) * a₁ + u * a₂)) ≠ xB i₁ := by
      by_cases hf : ∃ u : ℝ, 0 < u ∧ u < 1 ∧
          pr (geodesicLine hA ((1 - u) * a₁ + u * a_fwd)) = xB i₁
      · refine ⟨a_bwd, ⟨by rw [abs_sub_comm, abs_of_pos hbwd0]; exact hbwd0,
          by rw [abs_sub_comm, abs_of_pos hbwd0]; exact hbwdL⟩, hbwd_p, ?_⟩
        obtain ⟨uf, huf0, huf1, huf_eq⟩ := hf; intro ub hub0 hub1 hub_eq
        have hrew : ((1 - uf) * a₁ + uf * a_fwd) - ((1 - ub) * a₁ + ub * a_bwd) =
            uf * (a_fwd - a₁) + ub * (a₁ - a_bwd) := by ring
        nlinarith [eq_of_proj_gl_eq_of_abs_lt hg hγA hneA hprimA hsimpA
          (by rw [hrew, abs_of_pos (by nlinarith)]; nlinarith)
          (huf_eq.trans hub_eq.symm)]
      · exact ⟨a_fwd, ⟨by rw [abs_of_pos hfwd0]; exact hfwd0,
          by rw [abs_of_pos hfwd0]; exact hfwdL⟩, hfwd_p, fun u hu0 hu1 heq ↦ hf ⟨u, hu0, hu1, heq⟩⟩
    have hmid_only : ∀ u : ℝ, β₀ < u → u < β₂ → pr (geodesicLine hB u) ∈ cA → u = β₁ :=
      fun u hu0 hu2 huA ↦ by
        obtain ⟨j, rfl⟩ := (htB_all u ⟨by linarith [(htB_mem i₀).1.1],
          by linarith [(htB_mem i₂).1.2]⟩).mp huA
        exact congrArg tB (Fin.ext (by
          have h0 : 0 < j.val := htB_mono.lt_iff_lt.mp hu0
          have h2 : j.val < 2 := htB_mono.lt_iff_lt.mp hu2; change j.val = 1; omega))
    exact surgery_from_arc hg hγA hneA hprimA hsimpA hγB hneB hprimB hsimpB hneAB
      (hβ01.trans hβ12) (by linarith [(htB_mem i₀).1.1, (htB_mem i₂).1.2]) hμ₀ hμ₂ (hfA_or b₀)
      (hL2_in_R1.trans hR1_in_L0) (hH2_in_R1.trans hR1_in_L0) ha₁ ha_len ha₂_p
      (fun u₁ u₂ hu₁0 hu₁2 hu₂0 hu₂1 heq ↦ by
        change pr (geodesicLine hB u₁) = pr (geodesicLine hA _) at heq
        rw [hmid_only u₁ hu₁0 hu₁2 (heq.symm ▸ hglA _)] at heq
        exact ha₂_avoid u₂ hu₂0 hu₂1 heq.symm)
      {μ₀, μ₁} (lt_of_le_of_lt Finset.card_le_two (by change 2 < k; omega))
      (fun u hu0 hu2 huA ↦ by rw [hmid_only u hu0 hu2 huA]; exact ⟨μ₁, by simp, hμ₁⟩)
      (Finset.mem_insert_self _ _) {xB i₀, xB i₁, xB i₂}
      (fun x hx ↦ (Finset.mem_insert.mp hx).elim (· ▸ hxB_mem i₀) fun hx1 ↦
        (Finset.mem_insert.mp hx1).elim (· ▸ hxB_mem i₁)
          (fun hx2 ↦ (Finset.mem_singleton.mp hx2) ▸ hxB_mem i₂))
      (by rw [Finset.card_insert_of_notMem (by simp [hβ01_ne, hβ02_ne]),
        Finset.card_pair hβ12_ne]; omega)
      (fun u hu0 hu1 hmem ↦ (Finset.mem_insert.mp hmem).elim
        (fun h0 ↦ (hnot_end ha_len hu0 hu1).2 (h0.trans ha₂_p.symm)) fun h1 ↦
          (Finset.mem_insert.mp h1).elim (ha₂_avoid u hu0 hu1)
            (fun h2 ↦ (hnot_end ha_len hu0 hu1).1 ((Finset.mem_singleton.mp h2).trans hpa₁.symm)))

end TopologicalSpace
