module

public import PaperLib.Geometry.Hyperbolic.GeodesicReflection
public import PaperLib.Geometry.Neutral.UpperHalfPlane
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicCollar

/-!
# Hyperbolic Lambert Quadrilateral Trigonometry on `ℍ`

Intrinsic Lambert quadrilateral theory and hyperbolic trigonometry on `UpperHalfPlane` (`ℍ`)
and the Lorentzian hyperboloid plane:
1. `UpperHalfPlane.SameOpenSide` and `UpperHalfPlane.IsLambertQuad`: orientation-independent
   half-plane sharing, `PSL(2, ℝ)` and `geodesicReflection` equivariance, vertex distinctness, and
   equivalence with `BirkhoffGeometry.IsLambertQuad` (`isLambertQuad_iff_birkhoff`).
2. Hyperbolic First Law of Cosines (`cosh_dist_eq_cosh_mul_cosh_sub`) and Pythagorean theorem
   (`interiorAngle_eq_pi_div_two_iff_cosh_eq`) on `ℍ`.
3. Hyperbolic Lambert quadrilateral identities (`lambertQuad_trigonometry` on `ℍ` and
   `BirkhoffGeometry.hyperboloid_lambertQuad_trigonometry` on `hyperboloidPlaneLines`), strict side
   dominance `c < a`, `b < d`, and ultraparallel threshold `1 < sin φ * cosh a`.
4. Acute-ray ultraparallel criterion (`areUltraparallel_iff_one_lt_sin_mul_cosh`), Lambert
   realization (`isLambertQuad_of_acute_ray_ultraparallel`), and symmetric teardrop
   half-translation law (`sin_half_interiorAngle_mul_cosh_half_eq_cosh_half_translationLength`).
5. Concrete positive and negative witnesses for `IsLambertQuad` and acute-ray ultraparallelism.

## Main declarations

- `UpperHalfPlane.SameOpenSide`
- `UpperHalfPlane.IsLambertQuad`
- `UpperHalfPlane.isLambertQuad_iff_birkhoff`
- `TauCeti.UpperHalfPlane.cosh_dist_eq_cosh_mul_cosh_sub`
- `TauCeti.UpperHalfPlane.interiorAngle_eq_pi_div_two_iff_cosh_eq`
- `TauCeti.UpperHalfPlane.lambertQuad_trigonometry`
- `BirkhoffGeometry.hyperboloid_lambertQuad_trigonometry`
- `TauCeti.UpperHalfPlane.sin_interiorAngle_mul_cosh_eq_cosh`
- `TauCeti.UpperHalfPlane.sin_interiorAngle_mul_cosh_adj_eq_cosh`
- `TauCeti.UpperHalfPlane.cos_interiorAngle_eq_sinh_mul_sinh`
- `TauCeti.UpperHalfPlane.cos_interiorAngle_eq_tanh_mul_tanh`
- `TauCeti.UpperHalfPlane.sinh_eq_sinh_mul_cosh_of_isLambertQuad`
- `TauCeti.UpperHalfPlane.sinh_adj_eq_sinh_mul_cosh_of_isLambertQuad`
- `TauCeti.UpperHalfPlane.one_lt_sin_interiorAngle_mul_cosh`
- `TauCeti.UpperHalfPlane.areUltraparallel_iff_one_lt_sin_mul_cosh`
- `TauCeti.UpperHalfPlane.isLambertQuad_of_acute_ray_ultraparallel`
- `TauCeti.UpperHalfPlane.sin_half_interiorAngle_mul_cosh_half_eq_cosh_half_translationLength`
- `TauCeti.UpperHalfPlane.exists_acute_ray_not_ultraparallel`
- `UpperHalfPlane.exists_isLambertQuad_and_not`
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup Metric Real Set UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real UpperHalfPlane

namespace UpperHalfPlane

open TauCeti (pslS)
open TauCeti.UpperHalfPlane

/-- Two points `z, w : ℍ` lie on the **same open side** of `geodesicLine g` if both lie in
`leftHalfPlane g` or both lie in `rightHalfPlane g`. -/
def SameOpenSide (g : PSL(2, ℝ)) (z w : ℍ) : Prop :=
  (z ∈ leftHalfPlane g ∧ w ∈ leftHalfPlane g) ∨ (z ∈ rightHalfPlane g ∧ w ∈ rightHalfPlane g)

/-- Definitional unfolding of `UpperHalfPlane.SameOpenSide`. -/
lemma sameOpenSide_def (g : PSL(2, ℝ)) (z w : ℍ) :
    SameOpenSide g z w = ((z ∈ leftHalfPlane g ∧ w ∈ leftHalfPlane g) ∨
      (z ∈ rightHalfPlane g ∧ w ∈ rightHalfPlane g)) := by rfl

/-- Characterization of `UpperHalfPlane.SameOpenSide`. -/
@[simp, grind =]
lemma sameOpenSide_iff {g : PSL(2, ℝ)} {z w : ℍ} :
    SameOpenSide g z w ↔ (z ∈ leftHalfPlane g ∧ w ∈ leftHalfPlane g) ∨
      (z ∈ rightHalfPlane g ∧ w ∈ rightHalfPlane g) := by rfl

/-- Symmetry of `SameOpenSide` in the two points. -/
theorem SameOpenSide.symm {g : PSL(2, ℝ)} {z w : ℍ} (h : SameOpenSide g z w) :
    SameOpenSide g w z :=
  h.elim (fun ⟨h₁, h₂⟩ ↦ Or.inl ⟨h₂, h₁⟩) (fun ⟨h₁, h₂⟩ ↦ Or.inr ⟨h₂, h₁⟩)

/-- `SameOpenSide` is preserved by `PSL(2, ℝ)`. -/
theorem sameOpenSide_smul (h g : PSL(2, ℝ)) (z w : ℍ) :
    SameOpenSide (h * g) (h • z) (h • w) ↔ SameOpenSide g z w := by
  simp only [sameOpenSide_iff, ← smul_leftHalfPlane, ← smul_rightHalfPlane,
    Set.smul_mem_smul_set_iff]

/-- Reversing the orientation of a geodesic via `pslS` leaves `SameOpenSide` unchanged. -/
theorem sameOpenSide_mul_pslS (g : PSL(2, ℝ)) (z w : ℍ) :
    SameOpenSide (g * pslS) z w ↔ SameOpenSide g z w := by
  rw [sameOpenSide_iff, sameOpenSide_iff, leftHalfPlane_mul_pslS, rightHalfPlane_mul_pslS, or_comm]

/-- Shifting a geodesic along itself via `dilation s` leaves `SameOpenSide` unchanged. -/
theorem sameOpenSide_mul_dilation (g : PSL(2, ℝ)) (s : ℝ) (z w : ℍ) :
    SameOpenSide (g * ↑(Matrix.SpecialLinearGroup.dilation s)) z w ↔ SameOpenSide g z w := by
  rw [sameOpenSide_iff, sameOpenSide_iff, leftHalfPlane_mul_dilation, rightHalfPlane_mul_dilation]

/-- `SameOpenSide` depends on `g` only through `Set.range (geodesicLine g)`. -/
theorem sameOpenSide_of_range_eq {g g' : PSL(2, ℝ)}
    (hr : Set.range (geodesicLine g) = Set.range (geodesicLine g')) (z w : ℍ) :
    SameOpenSide g z w ↔ SameOpenSide g' z w := by
  rcases exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq hr with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · exact (sameOpenSide_mul_dilation g s z w).symm
  · exact ((sameOpenSide_mul_dilation _ s z w).trans (sameOpenSide_mul_pslS g z w)).symm

/-- Swapping the endpoints of `geodesicBetween` preserves `SameOpenSide`. -/
theorem sameOpenSide_geodesicBetween_swap {A B : ℍ} (hAB : A ≠ B) (z w : ℍ) :
    SameOpenSide (geodesicBetween B A) z w ↔ SameOpenSide (geodesicBetween A B) z w := by
  rw [geodesicBetween_swap hAB, sameOpenSide_mul_pslS, sameOpenSide_mul_dilation]

/-- Points satisfying `SameOpenSide g z w` do not lie on `geodesicLine g`. -/
theorem SameOpenSide.left_notMem_range {g : PSL(2, ℝ)} {z w : ℍ} (h : SameOpenSide g z w) :
    z ∉ Set.range (geodesicLine g) :=
  h.elim (fun ⟨hz, _⟩ ↦ Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine g) hz)
    (fun ⟨hz, _⟩ ↦ Set.disjoint_left.mp (disjoint_rightHalfPlane_range_geodesicLine g) hz)

/-- Points satisfying `SameOpenSide g z w` do not lie on `geodesicLine g`. -/
theorem SameOpenSide.right_notMem_range {g : PSL(2, ℝ)} {z w : ℍ} (h : SameOpenSide g z w) :
    w ∉ Set.range (geodesicLine g) := h.symm.left_notMem_range

/-- Four points `P, Q, R, S : ℍ` form an **upper half-plane Lambert quadrilateral with acute vertex
`P`** (and right-angle vertices `Q, R, S`) if `Q ≠ R`, `R ≠ S`, `P` and `S` lie on the same open
side of `geodesicBetween Q R`, `P` and `Q` lie on the same open side of `geodesicBetween R S`, and
the conformal interior angles at `Q`, `R`, and `S` are `π / 2`. -/
def IsLambertQuad (P Q R S : ℍ) : Prop :=
  Q ≠ R ∧ R ≠ S ∧ SameOpenSide (geodesicBetween Q R) P S ∧
    SameOpenSide (geodesicBetween R S) P Q ∧ interiorAngle Q P R = π / 2 ∧
    interiorAngle R Q S = π / 2 ∧ interiorAngle S R P = π / 2

/-- Definitional unfolding of `UpperHalfPlane.IsLambertQuad`. -/
lemma isLambertQuad_def (P Q R S : ℍ) :
    IsLambertQuad P Q R S = (Q ≠ R ∧ R ≠ S ∧ SameOpenSide (geodesicBetween Q R) P S ∧
      SameOpenSide (geodesicBetween R S) P Q ∧ interiorAngle Q P R = π / 2 ∧
      interiorAngle R Q S = π / 2 ∧ interiorAngle S R P = π / 2) := by rfl

/-- Characterization of `UpperHalfPlane.IsLambertQuad`. -/
@[simp, grind =]
lemma isLambertQuad_iff {P Q R S : ℍ} :
    IsLambertQuad P Q R S ↔ Q ≠ R ∧ R ≠ S ∧ SameOpenSide (geodesicBetween Q R) P S ∧
      SameOpenSide (geodesicBetween R S) P Q ∧ interiorAngle Q P R = π / 2 ∧
      interiorAngle R Q S = π / 2 ∧ interiorAngle S R P = π / 2 := by rfl

namespace IsLambertQuad

/-- Diagonal reflection symmetry of a Lambert quadrilateral: swapping `Q` and `S`. -/
theorem swap {P Q R S : ℍ} (h : IsLambertQuad P Q R S) : IsLambertQuad P S R Q := by
  obtain ⟨hQR, hRS, hsideQR, hsideRS, hQ, hR, hS⟩ := h
  exact ⟨hRS.symm, hQR.symm, (sameOpenSide_geodesicBetween_swap hRS P Q).mpr hsideRS,
    (sameOpenSide_geodesicBetween_swap hQR P S).mpr hsideQR,
    by rwa [interiorAngle_comm], by rwa [interiorAngle_comm], by rwa [interiorAngle_comm]⟩

theorem ne_pq {P Q R S : ℍ} (h : IsLambertQuad P Q R S) : P ≠ Q :=
  fun heq ↦ h.2.2.1.left_notMem_range (heq ▸ mem_range_geodesicLine_geodesicBetween_left Q R)

theorem ne_qr {P Q R S : ℍ} (h : IsLambertQuad P Q R S) : Q ≠ R := h.1

theorem ne_rs {P Q R S : ℍ} (h : IsLambertQuad P Q R S) : R ≠ S := h.2.1

theorem ne_sp {P Q R S : ℍ} (h : IsLambertQuad P Q R S) : S ≠ P := h.swap.ne_pq.symm

theorem ne_pr {P Q R S : ℍ} (h : IsLambertQuad P Q R S) : P ≠ R :=
  fun heq ↦ h.2.2.1.left_notMem_range (heq ▸ mem_range_geodesicLine_geodesicBetween_right Q R)

theorem ne_qs {P Q R S : ℍ} (h : IsLambertQuad P Q R S) : Q ≠ S :=
  fun heq ↦ h.2.2.1.right_notMem_range (heq ▸ mem_range_geodesicLine_geodesicBetween_left Q R)

/-- Orientation-preserving `PSL(2, ℝ)` isometries preserve `IsLambertQuad`. -/
theorem smul (g : PSL(2, ℝ)) {P Q R S : ℍ} (h : IsLambertQuad P Q R S) :
    IsLambertQuad (g • P) (g • Q) (g • R) (g • S) :=
  ⟨(MulAction.injective g).ne h.1, (MulAction.injective g).ne h.2.1,
    by rw [geodesicBetween_smul g h.1, sameOpenSide_smul]; exact h.2.2.1,
    by rw [geodesicBetween_smul g h.2.1, sameOpenSide_smul]; exact h.2.2.2.1,
    by rw [interiorAngle_smul g h.ne_pq.symm h.1]; exact h.2.2.2.2.1,
    by rw [interiorAngle_smul g h.1.symm h.2.1]; exact h.2.2.2.2.2.1,
    by rw [interiorAngle_smul g h.2.1.symm h.ne_sp]; exact h.2.2.2.2.2.2⟩

/-- Orientation-reversing geodesic reflections also preserve `IsLambertQuad`. -/
theorem geodesicReflection (k : PSL(2, ℝ)) {P Q R S : ℍ} (h : IsLambertQuad P Q R S) :
    IsLambertQuad (TauCeti.UpperHalfPlane.geodesicReflection k P)
      (TauCeti.UpperHalfPlane.geodesicReflection k Q)
      (TauCeti.UpperHalfPlane.geodesicReflection k R)
      (TauCeti.UpperHalfPlane.geodesicReflection k S) := by
  let ρ := TauCeti.UpperHalfPlane.geodesicReflection k
  have hrefl_ang : ∀ {A B C : ℍ}, A ≠ B → A ≠ C →
      interiorAngle (ρ A) (ρ B) (ρ C) = interiorAngle A B C := fun hAB hAC ↦ by
    simpa only [ρ, extGeodesicReflection_inl, vertexAngle_inl_inl_inl] using
      vertexAngle_extGeodesicReflection k (Sum.inl_injective.ne hAB) (Sum.inl_injective.ne hAC)
  have hrefl_side : ∀ {A B z w : ℍ}, A ≠ B → SameOpenSide (geodesicBetween A B) z w →
      SameOpenSide (geodesicBetween (ρ A) (ρ B)) (ρ z) (ρ w) := fun {A B z w} hAB hs ↦ by
    have hAB' := ρ.injective.ne hAB; have hpq : (.inl A : ℍ ⊕ OnePoint ℝ) ≠ .inl B :=
      Sum.inl_injective.ne hAB
    have hl : ∀ u : ℍ, ρ u ∈ leftHalfPlane (geodesicBetween (ρ B) (ρ A)) ↔
        u ∈ leftHalfPlane (geodesicBetween A B) := fun u ↦ by
      simpa only [ρ, extGeodesicReflection_inl, inl_mem_extLeftHalfPlane_iff,
        leftHalfPlane_geodesicFromTo_inl_inl hAB, leftHalfPlane_geodesicFromTo_inl_inl hAB'.symm]
        using extGeodesicReflection_mem_extLeftHalfPlane_geodesicFromTo_iff k hpq (.inl u)
    have hr : ∀ u : ℍ, ρ u ∈ rightHalfPlane (geodesicBetween (ρ B) (ρ A)) ↔
        u ∈ rightHalfPlane (geodesicBetween A B) := fun u ↦ by
      rw [rightHalfPlane_geodesicBetween_swap hAB', ← leftHalfPlane_geodesicBetween_swap hAB]
      simpa only [ρ, extGeodesicReflection_inl, inl_mem_extLeftHalfPlane_iff,
        leftHalfPlane_geodesicFromTo_inl_inl hAB.symm, leftHalfPlane_geodesicFromTo_inl_inl hAB']
        using extGeodesicReflection_mem_extLeftHalfPlane_geodesicFromTo_iff k hpq.symm (.inl u)
    rw [← sameOpenSide_geodesicBetween_swap hAB']
    exact hs.elim (fun ⟨hz, hw⟩ ↦ Or.inl ⟨(hl z).mpr hz, (hl w).mpr hw⟩)
      (fun ⟨hz, hw⟩ ↦ Or.inr ⟨(hr z).mpr hz, (hr w).mpr hw⟩)
  exact ⟨ρ.injective.ne h.1, ρ.injective.ne h.2.1, hrefl_side h.1 h.2.2.1,
    hrefl_side h.2.1 h.2.2.2.1, (hrefl_ang h.ne_pq.symm h.1).trans h.2.2.2.2.1,
    (hrefl_ang h.1.symm h.2.1).trans h.2.2.2.2.2.1,
    (hrefl_ang h.2.1.symm h.ne_sp).trans h.2.2.2.2.2.2⟩

end IsLambertQuad
end UpperHalfPlane

namespace TauCeti.UpperHalfPlane

open TauCeti (pslS pslS_def pslS_inv pslS_mul_self)
open Matrix.SpecialLinearGroup (dilation dilation_add dilation_inv dilation_zero
  pslMk_rotation_pi_div_two rotation rotation_add rotation_inv rotation_zero)

section LambertTrigonometry

private lemma cosh_dist_vertical_rotation' (d₁ d₂ θ : ℝ) :
    Real.cosh (dist (UpperHalfPlane.mk ⟨0, Real.exp d₁⟩ (Real.exp_pos d₁))
        (rotation θ • UpperHalfPlane.mk ⟨0, Real.exp d₂⟩ (Real.exp_pos d₂))) =
      Real.cosh d₁ * Real.cosh d₂ - Real.sinh d₁ * Real.sinh d₂ * Real.cos (2 * θ) := by
  set y₁ : ℝ := Real.exp d₁; set y₂ : ℝ := Real.exp d₂
  have hy₁ : 0 < y₁ := Real.exp_pos d₁; have hy₂ : 0 < y₂ := Real.exp_pos d₂
  set w : ℍ := rotation θ • UpperHalfPlane.mk ⟨0, y₂⟩ hy₂
  set D : ℝ := Real.cos θ ^ 2 + y₂ ^ 2 * Real.sin θ ^ 2
  have hD : 0 < D := by
    rcases eq_or_ne (Real.sin θ) 0 with hs | hs
    · have hc : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      dsimp only [D]; rw [hc, hs]; norm_num
    · dsimp only [D]; nlinarith [sq_pos_of_ne_zero hs, sq_pos_of_pos hy₂, sq_nonneg (Real.cos θ)]
  have hw_coe : (w : ℂ) = ((Real.sin θ : ℂ) + Complex.I * y₂ * Real.cos θ) /
      ((Real.cos θ : ℂ) - Complex.I * y₂ * Real.sin θ) := by
    dsimp only [w]; rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Algebra.algebraMap_self_apply, Complex.ofReal_neg]
    rw [show (⟨0, y₂⟩ : ℂ) = Complex.I * y₂ by simp [Complex.ext_iff]]; congr 1 <;> ring
  have hden_normSq : Complex.normSq ((Real.cos θ : ℂ) - Complex.I * y₂ * Real.sin θ) = D := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, D]; ring
  have hnum_normSq : Complex.normSq ((Real.sin θ : ℂ) + Complex.I * y₂ * Real.cos θ) =
      Real.sin θ ^ 2 + y₂ ^ 2 * Real.cos θ ^ 2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hw_sq : w.re ^ 2 + w.im ^ 2 = (Real.sin θ ^ 2 + y₂ ^ 2 * Real.cos θ ^ 2) / D := by
    have hns : Complex.normSq (w : ℂ) = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
    rw [← hns, hw_coe, map_div₀, hnum_normSq, hden_normSq]
  have hw_im : w.im = y₂ / D := by
    rw [← UpperHalfPlane.coe_im, hw_coe, Complex.div_im, hden_normSq, ← sub_div]; congr 1
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination y₂ * Real.sin_sq_add_cos_sq θ
  rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, zero_sub, neg_sq]
  have hy₁0 : y₁ ≠ 0 := hy₁.ne'; have hy₂0 : y₂ ≠ 0 := hy₂.ne'
  have hlhs : (w.re ^ 2 + y₁ ^ 2 + w.im ^ 2) / (2 * y₁ * w.im) =
      ((1 + y₁ ^ 2 * y₂ ^ 2) * Real.sin θ ^ 2 + (y₁ ^ 2 + y₂ ^ 2) * Real.cos θ ^ 2) /
        (2 * y₁ * y₂) := by
    rw [show w.re ^ 2 + y₁ ^ 2 + w.im ^ 2 = (w.re ^ 2 + w.im ^ 2) + y₁ ^ 2 by ring, hw_sq, hw_im]
    have hD0 : D ≠ 0 := hD.ne'; field_simp; dsimp only [D]; ring
  rw [hlhs, Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq, Real.cos_two_mul',
    Real.exp_neg, Real.exp_neg]
  change ((1 + y₁ ^ 2 * y₂ ^ 2) * Real.sin θ ^ 2 + (y₁ ^ 2 + y₂ ^ 2) * Real.cos θ ^ 2) /
      (2 * y₁ * y₂) = (y₁ + y₁⁻¹) / 2 * ((y₂ + y₂⁻¹) / 2) -
      (y₁ - y₁⁻¹) / 2 * ((y₂ - y₂⁻¹) / 2) * (Real.cos θ ^ 2 - Real.sin θ ^ 2)
  field_simp; linear_combination (y₁ ^ 2 * y₂ ^ 2 + y₁ ^ 2 + y₂ ^ 2 + 1) * Real.sin_sq_add_cos_sq θ

/-- **Hyperbolic First Law of Cosines on `ℍ`**: for any `A, B, C : ℍ` with `A ≠ B` and `A ≠ C`,
`cosh (dist B C) = cosh (dist A B) * cosh (dist A C) -
  sinh (dist A B) * sinh (dist A C) * cos (interiorAngle A B C)`. -/
theorem cosh_dist_eq_cosh_mul_cosh_sub {A B C : ℍ} (hAB : A ≠ B) (hAC : A ≠ C) :
    Real.cosh (dist B C) = Real.cosh (dist A B) * Real.cosh (dist A C) -
      Real.sinh (dist A B) * Real.sinh (dist A C) * Real.cos (interiorAngle A B C) := by
  let g : PSL(2, ℝ) := (geodesicBetween A B)⁻¹; let B' : ℍ := g • B; let C' : ℍ := g • C
  have hA' : g • A = UpperHalfPlane.I := inv_geodesicBetween_smul_left A B
  have hB' : B' = geodesicLine 1 (dist A B) := inv_geodesicBetween_smul_right A B
  have hd_AC : dist UpperHalfPlane.I C' = dist A C := by
    rw [← hA']; exact (isometry_smul ℍ g).dist_eq A C
  have hd_BC : dist B' C' = dist B C := (isometry_smul ℍ g).dist_eq B C
  have hang : interiorAngle A B C = interiorAngle UpperHalfPlane.I B' C' := by
    rw [← interiorAngle_smul g hAB hAC, hA']
  have hkI : (geodesicBetween UpperHalfPlane.I C') • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [← geodesicLine_zero, geodesicLine_geodesicBetween_zero]
  obtain ⟨θ, hθ_le, hθ⟩ := exists_rotation_abs_le_pi_div_two_of_smul_I_eq_I hkI
  have hgb_B' : geodesicBetween UpperHalfPlane.I B' = 1 :=
    hB' ▸ geodesicBetween_I_geodesicLine_one (dist_pos.mpr hAB)
  have hang_eq : interiorAngle A B C = 2 * |θ| := by
    rw [hang, interiorAngle_def, hgb_B', hθ, geodesicAngle_one_rotation hθ_le]
  have hcos_eq : Real.cos (interiorAngle A B C) = Real.cos (2 * θ) := by
    rw [hang_eq, show 2 * |θ| = |2 * θ| by rw [abs_mul, abs_two], Real.cos_abs]
  have hB'_mk : B' = UpperHalfPlane.mk ⟨0, Real.exp (dist A B)⟩ (Real.exp_pos _) := by
    rw [hB', geodesicLine_one_apply]
  have hC'_mk : C' = rotation θ • UpperHalfPlane.mk ⟨0, Real.exp (dist A C)⟩ (Real.exp_pos _) := by
    have hc := geodesicLine_geodesicBetween_dist UpperHalfPlane.I C'
    rw [hθ, hd_AC, geodesicLine_def, UpperHalfPlane.pslMk_smul] at hc; exact hc.symm
  rw [← hd_BC, hB'_mk, hC'_mk, hcos_eq, cosh_dist_vertical_rotation']

/-- **Hyperbolic Pythagorean characterization on `ℍ`**: for `A ≠ B` and `A ≠ C`,
`interiorAngle A B C = π / 2` iff `cosh (dist B C) = cosh (dist A B) * cosh (dist A C)`. -/
theorem interiorAngle_eq_pi_div_two_iff_cosh_eq {A B C : ℍ} (hAB : A ≠ B) (hAC : A ≠ C) :
    interiorAngle A B C = π / 2 ↔
      Real.cosh (dist B C) = Real.cosh (dist A B) * Real.cosh (dist A C) := by
  have hlaw := cosh_dist_eq_cosh_mul_cosh_sub hAB hAC
  have hsB : Real.sinh (dist A B) ≠ 0 := (Real.sinh_pos_iff.mpr (dist_pos.mpr hAB)).ne'
  have hsC : Real.sinh (dist A C) ≠ 0 := (Real.sinh_pos_iff.mpr (dist_pos.mpr hAC)).ne'
  refine ⟨fun h90 ↦ by rw [hlaw, h90, Real.cos_pi_div_two, mul_zero, sub_zero], fun hcosh ↦ ?_⟩
  have hcos0 : Real.cos (interiorAngle A B C) = 0 :=
    (mul_eq_zero.mp (show Real.sinh (dist A B) * Real.sinh (dist A C) *
      Real.cos (interiorAngle A B C) = 0 by linarith)).resolve_left (mul_ne_zero hsB hsC)
  rw [← Real.arccos_cos (interiorAngle_nonneg A B C) (interiorAngle_le_pi A B C), hcos0,
    Real.arccos_zero]

private lemma eq_of_cosh_eq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Real.cosh x = Real.cosh y) : x = y := by
  have h1 := Real.cosh_le_cosh.mp h.le; have h2 := Real.cosh_le_cosh.mp h.ge
  rw [abs_of_nonneg hx, abs_of_nonneg hy] at h1 h2; exact le_antisymm h1 h2

private lemma fermiCoord_one_re_im {t r : ℝ} (hr : 0 < r) :
    (fermiCoord 1 (t, r)).re = -Real.exp t * Real.tanh r ∧
      (fermiCoord 1 (t, r)).im = Real.exp t / Real.cosh r := by
  set z := fermiCoord 1 (t, r); set E := Real.exp t
  have hy : 0 < z.im := z.im_pos; have hE : 0 < E := Real.exp_pos t
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hre_neg : z.re < 0 := by
    have hl := (fermiCoord_mem_leftHalfPlane_iff 1 t r).mpr hr
    rwa [mem_leftHalfPlane_iff, inv_one, one_smul] at hl
  have ht0 := cosh_dist_fermiCoord_geodesicLine 1 t r t
  have ht1 := cosh_dist_fermiCoord_geodesicLine 1 t r (t + 1)
  rw [sub_self, Real.cosh_zero, one_mul, geodesicLine_one_apply, UpperHalfPlane.cosh_dist'] at ht0
  change ((z.re - 0) ^ 2 + z.im ^ 2 + Real.exp t ^ 2) / (2 * z.im * Real.exp t) = Real.cosh r at ht0
  rw [show t - (t + 1) = -1 by ring, Real.cosh_neg, geodesicLine_one_apply,
    UpperHalfPlane.cosh_dist'] at ht1
  change ((z.re - 0) ^ 2 + z.im ^ 2 + Real.exp (t + 1) ^ 2) /
    (2 * z.im * Real.exp (t + 1)) = Real.cosh 1 * Real.cosh r at ht1
  rw [sub_zero] at ht0 ht1
  have eq0 : z.re ^ 2 + z.im ^ 2 + E ^ 2 = 2 * z.im * E * Real.cosh r := by
    field_simp [hy.ne', hE.ne'] at ht0; dsimp [E] at *; linarith
  have eq1 : z.re ^ 2 + z.im ^ 2 + (E * Real.exp 1) ^ 2 =
      2 * z.im * (E * Real.exp 1) * (Real.cosh 1 * Real.cosh r) := by
    rw [Real.exp_add] at ht1; field_simp [hy.ne', (mul_pos hE he1).ne'] at ht1
    dsimp [E] at *; linarith
  have hnorm : z.re ^ 2 + z.im ^ 2 = E ^ 2 := by
    have hec : Real.exp 1 * Real.cosh 1 = (Real.exp 1 ^ 2 + 1) / 2 := by
      rw [Real.cosh_eq, Real.exp_neg]; field_simp [he1.ne']
    have eq1' : z.re ^ 2 + z.im ^ 2 + (E * Real.exp 1) ^ 2 =
        z.im * E * (Real.exp 1 ^ 2 + 1) * Real.cosh r := by
      calc z.re ^ 2 + z.im ^ 2 + (E * Real.exp 1) ^ 2
        _ = 2 * z.im * E * (Real.exp 1 * Real.cosh 1) * Real.cosh r := by linarith [eq1]
        _ = z.im * E * (Real.exp 1 ^ 2 + 1) * Real.cosh r := by rw [hec]; ring
    have hdiff : (Real.exp 1 ^ 2 - 1) * (z.re ^ 2 + z.im ^ 2 - E ^ 2) = 0 := by
      linear_combination (Real.exp 1 ^ 2 + 1) * eq0 - 2 * eq1'
    have hne : Real.exp 1 ^ 2 - 1 ≠ 0 := by nlinarith [Real.one_lt_exp_iff.mpr zero_lt_one]
    linarith [(mul_eq_zero.mp hdiff).resolve_left hne]
  have him : z.im = E / Real.cosh r := (eq_div_iff (Real.cosh_pos r).ne').mpr <|
    mul_left_cancel₀ (mul_ne_zero two_ne_zero hE.ne') (by linarith [eq0, hnorm])
  have hre_sq : z.re ^ 2 = (E * Real.tanh r) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hcr : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
    rw [show z.re ^ 2 = E ^ 2 - (E / Real.cosh r) ^ 2 by rw [← him]; linarith [hnorm]]
    field_simp [hcr]; nlinarith [Real.cosh_sq_sub_sinh_sq r]
  have htanh_pos : 0 < E * Real.tanh r := mul_pos hE (by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hr) (Real.cosh_pos r))
  refine ⟨?_, him⟩
  have hpos := (sq_eq_sq₀ (by linarith) htanh_pos.le).mp (show (-z.re) ^ 2 = (E * Real.tanh r) ^ 2
    by rw [neg_sq, hre_sq])
  linarith

private lemma cosh_dist_fermiCoord_one_pos {c b a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    Real.cosh (dist (fermiCoord 1 (0, c)) (fermiCoord 1 (b, a))) =
      Real.cosh b * Real.cosh a * Real.cosh c - Real.sinh a * Real.sinh c := by
  obtain ⟨hre1, him1⟩ := fermiCoord_one_re_im (t := 0) hc
  obtain ⟨hre2, him2⟩ := fermiCoord_one_re_im (t := b) ha
  rw [UpperHalfPlane.cosh_dist', hre1, him1, hre2, him2, Real.exp_zero,
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.cosh_eq b, Real.exp_neg]
  field_simp [(Real.cosh_pos a).ne', (Real.cosh_pos c).ne', (Real.exp_pos b).ne']
  linear_combination -(Real.cosh c ^ 2 * Real.exp b ^ 2) * Real.cosh_sq_sub_sinh_sq a -
    Real.cosh a ^ 2 * Real.cosh_sq_sub_sinh_sq c

private lemma geodesicBetween_geodesicLine_one_pos_zero {s : ℝ} (hs : 0 < s) :
    geodesicBetween (geodesicLine 1 s) (geodesicLine 1 0) = ↑(dilation s) * pslS := by
  have h1 : geodesicLine 1 s = geodesicLine (1 * pslS) (-s) := by
    rw [geodesicLine_mul_pslS, neg_neg]
  have h2 : geodesicLine 1 0 = geodesicLine (1 * pslS) 0 := by rw [geodesicLine_mul_pslS, neg_zero]
  rw [h1, h2, geodesicBetween_geodesicLine_of_lt (1 * pslS) (neg_lt_zero.mpr hs), one_mul]
  calc pslS * ↑(dilation (-s))
    _ = (pslS * ↑(dilation (-s)) * pslS) * pslS := by
          rw [mul_assoc (pslS * _), pslS_mul_self, mul_one]
    _ = ↑(dilation s) * pslS := by rw [pslS_mul_dilation_mul_pslS, neg_neg]

/-- **Core algebraic and geometric derivation for Beardon's Lambert quadrilateral identities**:
for any `IsLambertQuad P Q R S`, letting `a = dist P Q`, `b = dist Q R`, `c = dist R S`,
`d = dist S P`, and `φ = interiorAngle P Q S`:
1. `0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d`;
2. `0 < φ ∧ φ < π / 2`, `c < a`, and `b < d`;
3. `sin φ * cosh a = cosh c`, `sin φ * cosh d = cosh b`, `cos φ = sinh b * sinh c`,
   `cos φ = tanh a * tanh d`, `sinh d = sinh b * cosh a`, and `sinh a = sinh c * cosh d`;
4. `1 < sin φ * cosh a` and `1 < sin φ * cosh d`. -/
theorem lambertQuad_trigonometry {P Q R S : ℍ} (h : UpperHalfPlane.IsLambertQuad P Q R S) :
    let a := dist P Q; let b := dist Q R; let c := dist R S; let d := dist S P
    let φ := interiorAngle P Q S
    (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d) ∧ (0 < φ ∧ φ < π / 2 ∧ c < a ∧ b < d) ∧
    Real.sin φ * Real.cosh a = Real.cosh c ∧ Real.sin φ * Real.cosh d = Real.cosh b ∧
    Real.cos φ = Real.sinh b * Real.sinh c ∧ Real.cos φ = Real.tanh a * Real.tanh d ∧
    Real.sinh d = Real.sinh b * Real.cosh a ∧ Real.sinh a = Real.sinh c * Real.cosh d ∧
    1 < Real.sin φ * Real.cosh a ∧ 1 < Real.sin φ * Real.cosh d := by
  have key_sinh : ∀ {P' Q' R' S' : ℍ}, UpperHalfPlane.IsLambertQuad P' Q' R' S' →
      Real.sinh (dist P' Q') = Real.sinh (dist R' S') * Real.cosh (dist S' P') := by
    intro P' Q' R' S' hL
    set a := dist P' Q'; set b := dist Q' R'; set c := dist R' S'; set d := dist S' P'
    have ha : 0 < a := dist_pos.mpr hL.ne_pq; have hb : 0 < b := dist_pos.mpr hL.ne_qr
    have hc : 0 < c := dist_pos.mpr hL.ne_rs; let g := (geodesicBetween R' Q')⁻¹
    have hL₁ : UpperHalfPlane.IsLambertQuad (g • P') (g • Q') (g • R') (g • S') := hL.smul g
    have hR₁ : g • R' = geodesicLine 1 0 := by
      rw [geodesicLine_zero, one_smul]; exact inv_geodesicBetween_smul_left R' Q'
    have hQ₁ : g • Q' = geodesicLine 1 b := by
      rw [show b = dist R' Q' from dist_comm Q' R']; exact inv_geodesicBetween_smul_right R' Q'
    have hside₁ : UpperHalfPlane.SameOpenSide 1 (g • P') (g • S') := by
      have hs := hL₁.2.2.1
      rwa [hQ₁, hR₁, geodesicBetween_geodesicLine_one_pos_zero hb,
        UpperHalfPlane.sameOpenSide_mul_pslS, ← one_mul (↑(dilation b) : PSL(2, ℝ)),
        UpperHalfPlane.sameOpenSide_mul_dilation] at hs
    have hnorm : ∃ P'' S'' : ℍ,
        UpperHalfPlane.IsLambertQuad P'' (geodesicLine 1 b) (geodesicLine 1 0) S'' ∧
        dist P'' (geodesicLine 1 b) = a ∧ dist (geodesicLine 1 0) S'' = c ∧ dist S'' P'' = d ∧
        P'' ∈ leftHalfPlane 1 ∧ S'' ∈ leftHalfPlane 1 := by
      rcases hside₁ with ⟨hPl, hSl⟩ | ⟨hPr, hSr⟩
      · exact ⟨g • P', g • S', by rwa [← hQ₁, ← hR₁],
          by rw [← hQ₁, (isometry_smul ℍ g).dist_eq],
          by rw [← hR₁, (isometry_smul ℍ g).dist_eq], (isometry_smul ℍ g).dist_eq S' P', hPl, hSl⟩
      · refine ⟨geodesicReflection 1 (g • P'), geodesicReflection 1 (g • S'),
          by have hr := hL₁.geodesicReflection 1
             rwa [hQ₁, hR₁, geodesicReflection_geodesicLine, geodesicReflection_geodesicLine] at hr,
          by rw [← geodesicReflection_geodesicLine 1 b, (geodesicReflection 1).isometry.dist_eq,
               ← hQ₁, (isometry_smul ℍ g).dist_eq],
          by rw [← geodesicReflection_geodesicLine 1 0, (geodesicReflection 1).isometry.dist_eq,
               ← hR₁, (isometry_smul ℍ g).dist_eq],
          by rw [(geodesicReflection 1).isometry.dist_eq, (isometry_smul ℍ g).dist_eq],
          (geodesicReflection_mem_leftHalfPlane_iff 1 _).mpr hPr,
          (geodesicReflection_mem_leftHalfPlane_iff 1 _).mpr hSr⟩
    obtain ⟨P'', S'', hL₂, hda, hdc, hdd, hPl, hSl⟩ := hnorm
    rcases hpS : (fermiCoord 1).symm S'' with ⟨tS, rS⟩
    have hS_eq : fermiCoord 1 (tS, rS) = S'' := by rw [← hpS, Homeomorph.apply_symm_apply]
    rcases hpP : (fermiCoord 1).symm P'' with ⟨tP, rP⟩
    have hP_eq : fermiCoord 1 (tP, rP) = P'' := by rw [← hpP, Homeomorph.apply_symm_apply]
    have hrS_pos : 0 < rS := (fermiCoord_mem_leftHalfPlane_iff 1 tS rS).mp (hS_eq ▸ hSl)
    have hrP_pos : 0 < rP := (fermiCoord_mem_leftHalfPlane_iff 1 tP rP).mp (hP_eq ▸ hPl)
    have hdb : dist (geodesicLine 1 b) (geodesicLine 1 0) = b := by
      rw [dist_geodesicLine, sub_zero, abs_of_pos hb]
    have h90_R : Real.cosh (dist (geodesicLine 1 b) S'') = Real.cosh b * Real.cosh c := by
      have h1 := (interiorAngle_eq_pi_div_two_iff_cosh_eq hL₂.ne_qr.symm hL₂.ne_rs).mp
        hL₂.2.2.2.2.2.1
      rwa [dist_comm (geodesicLine 1 0) (geodesicLine 1 b), hdb, hdc] at h1
    have hc_eq : Real.cosh c = Real.cosh tS * Real.cosh rS := by
      rw [← hdc, dist_comm, ← hS_eq, cosh_dist_fermiCoord_geodesicLine, sub_zero]
    have hQS_eq : Real.cosh (dist (geodesicLine 1 b) S'') = Real.cosh (tS - b) * Real.cosh rS := by
      rw [dist_comm, ← hS_eq, cosh_dist_fermiCoord_geodesicLine]
    have htS_zero : tS = 0 := by
      have h1 : Real.cosh (tS - b) = Real.cosh b * Real.cosh tS :=
        mul_right_cancel₀ (Real.cosh_pos rS).ne' <| by
          calc Real.cosh (tS - b) * Real.cosh rS
            _ = Real.cosh b * Real.cosh c := hQS_eq.symm.trans h90_R
            _ = Real.cosh b * Real.cosh tS * Real.cosh rS := by rw [hc_eq]; ring
      rw [Real.cosh_sub] at h1
      exact Real.sinh_eq_zero.mp ((mul_eq_zero.mp (show Real.sinh tS * Real.sinh b = 0 by linarith)
        ).resolve_right (Real.sinh_pos_iff.mpr hb).ne')
    have hrS_eq : rS = c := by
      rw [htS_zero, Real.cosh_zero, one_mul] at hc_eq
      exact eq_of_cosh_eq_of_nonneg hrS_pos.le hc.le hc_eq.symm
    have h90_Q : Real.cosh (dist P'' (geodesicLine 1 0)) = Real.cosh a * Real.cosh b := by
      have h1 := (interiorAngle_eq_pi_div_two_iff_cosh_eq hL₂.ne_pq.symm hL₂.ne_qr).mp
        hL₂.2.2.2.2.1
      rwa [dist_comm (geodesicLine 1 b) P'', hda, hdb] at h1
    have ha_eq : Real.cosh a = Real.cosh (tP - b) * Real.cosh rP := by
      rw [← hda, ← hP_eq, cosh_dist_fermiCoord_geodesicLine]
    have hPR_eq : Real.cosh (dist P'' (geodesicLine 1 0)) = Real.cosh tP * Real.cosh rP := by
      rw [← hP_eq, cosh_dist_fermiCoord_geodesicLine, sub_zero]
    have htP_eq : tP = b := by
      have h1 : Real.cosh tP = Real.cosh (tP - b) * Real.cosh b :=
        mul_right_cancel₀ (Real.cosh_pos rP).ne' <| by
          calc Real.cosh tP * Real.cosh rP = Real.cosh a * Real.cosh b := hPR_eq.symm.trans h90_Q
            _ = Real.cosh (tP - b) * Real.cosh b * Real.cosh rP := by rw [ha_eq]; ring
      have hsub : Real.cosh ((tP - b) + b) = Real.cosh (tP - b) * Real.cosh b := by
        simpa only [sub_add_cancel] using h1
      rw [Real.cosh_add] at hsub
      linarith [Real.sinh_eq_zero.mp ((mul_eq_zero.mp
        (show Real.sinh (tP - b) * Real.sinh b = 0 by linarith)).resolve_right
        (Real.sinh_pos_iff.mpr hb).ne')]
    have hrP_eq : rP = a := by
      rw [htP_eq, sub_self, Real.cosh_zero, one_mul] at ha_eq
      exact eq_of_cosh_eq_of_nonneg hrP_pos.le ha.le ha_eq.symm
    have h90_S : Real.cosh (dist (geodesicLine 1 0) P'') = Real.cosh c * Real.cosh d := by
      have h1 := (interiorAngle_eq_pi_div_two_iff_cosh_eq hL₂.ne_rs.symm hL₂.ne_sp).mp
        hL₂.2.2.2.2.2.2
      rwa [dist_comm S'' (geodesicLine 1 0), hdc, hdd] at h1
    have hd_cosh : Real.cosh d = Real.cosh b * Real.cosh a * Real.cosh c -
        Real.sinh a * Real.sinh c := by
      rw [← hdd, ← hS_eq, ← hP_eq, htS_zero, hrS_eq, htP_eq, hrP_eq]
      exact cosh_dist_fermiCoord_one_pos hc ha
    have hcalc : Real.sinh a * Real.sinh c = Real.cosh d * Real.sinh c ^ 2 := by
      rw [Real.sinh_sq c]
      calc Real.sinh a * Real.sinh c
        _ = (Real.cosh a * Real.cosh b) * Real.cosh c - Real.cosh d := by linarith [hd_cosh]
        _ = Real.cosh d * (Real.cosh c ^ 2 - 1) := by rw [← h90_Q, dist_comm, h90_S]; ring
    exact mul_right_cancel₀ (Real.sinh_pos_iff.mpr hc).ne' (by linarith)
  set a := dist P Q; set b := dist Q R; set c := dist R S; set d := dist S P
  set φ := interiorAngle P Q S
  have ha : 0 < a := dist_pos.mpr h.ne_pq; have hb : 0 < b := dist_pos.mpr h.ne_qr
  have hc : 0 < c := dist_pos.mpr h.ne_rs; have hd : 0 < d := dist_pos.mpr h.ne_sp
  have hsinh_a : Real.sinh a = Real.sinh c * Real.cosh d := key_sinh h
  have hsinh_d : Real.sinh d = Real.sinh b * Real.cosh a := by
    have hsw := key_sinh h.swap; rwa [dist_comm P S, dist_comm R Q, dist_comm Q P] at hsw
  have hdiag : Real.cosh a * Real.cosh b = Real.cosh c * Real.cosh d := by
    have hQ := (interiorAngle_eq_pi_div_two_iff_cosh_eq h.ne_pq.symm h.ne_qr).mp h.2.2.2.2.1
    have hS := (interiorAngle_eq_pi_div_two_iff_cosh_eq h.ne_rs.symm h.ne_sp).mp h.2.2.2.2.2.2
    rw [dist_comm Q P] at hQ; rw [dist_comm S R, dist_comm R P] at hS; exact hQ.symm.trans hS
  have hca_sq : Real.cosh a ^ 2 * (1 - (Real.sinh b * Real.sinh c) ^ 2) = Real.cosh c ^ 2 := by
    have h1 : Real.cosh a ^ 2 - 1 = Real.sinh c ^ 2 * (1 + Real.sinh b ^ 2 * Real.cosh a ^ 2) := by
      rw [← Real.sinh_sq a, hsinh_a, mul_pow, Real.cosh_sq d, hsinh_d, mul_pow]; ring
    linarith [Real.cosh_sq c]
  have hD_pos : 0 < 1 - (Real.sinh b * Real.sinh c) ^ 2 := by
    by_contra hnp; push Not at hnp
    nlinarith [sq_pos_of_pos (Real.cosh_pos a), sq_pos_of_pos (Real.cosh_pos c)]
  have hQS : Real.cosh (dist Q S) = Real.cosh b * Real.cosh c := by
    have hR := (interiorAngle_eq_pi_div_two_iff_cosh_eq h.ne_qr.symm h.ne_rs).mp h.2.2.2.2.2.1
    rwa [dist_comm R Q] at hR
  have hcos_φ : Real.cos φ = Real.sinh b * Real.sinh c := by
    have hlaw := cosh_dist_eq_cosh_mul_cosh_sub h.ne_pq (h.ne_sp.symm)
    rw [show dist P S = d from dist_comm P S, show interiorAngle P Q S = φ from rfl, hQS] at hlaw
    have hmul : Real.sinh a * Real.sinh d * Real.cos φ =
        Real.cosh a * Real.cosh d - Real.cosh b * Real.cosh c := by linarith
    have hca_diff : Real.cosh a ^ 2 - Real.cosh c ^ 2 =
        Real.cosh a ^ 2 * (Real.sinh b * Real.sinh c) ^ 2 := by linarith [hca_sq]
    have hprod_eq : Real.cosh a * Real.cosh d - Real.cosh b * Real.cosh c =
        Real.sinh a * Real.sinh d * (Real.sinh b * Real.sinh c) :=
      mul_right_cancel₀ (mul_pos (Real.cosh_pos b) (Real.cosh_pos c)).ne' <| by
        calc (Real.cosh a * Real.cosh d - Real.cosh b * Real.cosh c) * (Real.cosh b * Real.cosh c)
          _ = (Real.cosh a * Real.cosh b) * (Real.cosh c * Real.cosh d) -
                Real.cosh b ^ 2 * Real.cosh c ^ 2 := by ring
          _ = Real.cosh b ^ 2 * (Real.cosh a ^ 2 - Real.cosh c ^ 2) := by rw [← hdiag]; ring
          _ = (Real.sinh b * Real.cosh a) * (Real.sinh c * (Real.cosh a * Real.cosh b)) *
                (Real.sinh b * Real.sinh c) * Real.cosh b := by rw [hca_diff]; ring
          _ = Real.sinh d * (Real.sinh a * Real.cosh c) *
                (Real.sinh b * Real.sinh c) * Real.cosh b := by
                rw [hdiag, ← hsinh_d, show Real.sinh c * (Real.cosh c * Real.cosh d) =
                  (Real.sinh c * Real.cosh d) * Real.cosh c by ring, ← hsinh_a]
          _ = Real.sinh a * Real.sinh d * (Real.sinh b * Real.sinh c) *
                (Real.cosh b * Real.cosh c) := by ring
    exact mul_left_cancel₀ (mul_ne_zero (Real.sinh_pos_iff.mpr ha).ne'
      (Real.sinh_pos_iff.mpr hd).ne') (hmul.trans hprod_eq)
  have hcos_pos : 0 < Real.cos φ := by
    rw [hcos_φ]; exact mul_pos (Real.sinh_pos_iff.mpr hb) (Real.sinh_pos_iff.mpr hc)
  have hcos_lt : Real.cos φ < 1 := by rw [hcos_φ]; nlinarith [hD_pos, hcos_pos]
  have hφ_pos : 0 < φ := (eq_or_lt_of_le (interiorAngle_nonneg P Q S)).resolve_left fun hzero ↦
    lt_irrefl (1 : ℝ) (by change 0 = φ at hzero; rwa [← hzero, Real.cos_zero] at hcos_lt)
  have hφ_lt : φ < π / 2 := by
    by_contra hge; push Not at hge
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge
      ((interiorAngle_le_pi P Q S).trans (by linarith [Real.pi_pos]))]
  have hsin_nonneg : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ_pos.le
    (hφ_lt.le.trans (by linarith [Real.pi_pos]))
  have hsin_ca : Real.sin φ * Real.cosh a = Real.cosh c :=
    (sq_eq_sq₀ (mul_nonneg hsin_nonneg (Real.cosh_pos a).le) (Real.cosh_pos c).le).mp <| by
      rw [mul_pow, show Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 by
        linarith [Real.sin_sq_add_cos_sq φ], hcos_φ]; linarith [hca_sq]
  have hsin_cd : Real.sin φ * Real.cosh d = Real.cosh b :=
    mul_right_cancel₀ (Real.cosh_pos c).ne' <| by
      calc Real.sin φ * Real.cosh d * Real.cosh c
        _ = Real.sin φ * (Real.cosh c * Real.cosh d) := by ring
        _ = (Real.sin φ * Real.cosh a) * Real.cosh b := by rw [← hdiag]; ring
        _ = Real.cosh b * Real.cosh c := by rw [hsin_ca]; ring
  have hcos_tanh : Real.cos φ = Real.tanh a * Real.tanh d := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, hsinh_a, hsinh_d, hcos_φ]
    field_simp [(Real.cosh_pos a).ne', (Real.cosh_pos d).ne']
  have h1_lt_ca : 1 < Real.sin φ * Real.cosh a := hsin_ca ▸ Real.one_lt_cosh.mpr hc.ne'
  have h1_lt_cd : 1 < Real.sin φ * Real.cosh d := hsin_cd ▸ Real.one_lt_cosh.mpr hb.ne'
  have hsin_lt_one : Real.sin φ < 1 := by nlinarith [sin_sq_add_cos_sq φ, sq_pos_of_pos hcos_pos]
  have hc_lt_a : c < a := by
    rw [← abs_of_pos hc, ← abs_of_pos ha, ← cosh_lt_cosh, ← hsin_ca]; nlinarith [cosh_pos a]
  have hb_lt_d : b < d := by
    rw [← abs_of_pos hb, ← abs_of_pos hd, ← cosh_lt_cosh, ← hsin_cd]; nlinarith [cosh_pos d]
  exact ⟨⟨ha, hb, hc, hd⟩, ⟨hφ_pos, hφ_lt, hc_lt_a, hb_lt_d⟩,
    hsin_ca, hsin_cd, hcos_φ, hcos_tanh, hsinh_d, hsinh_a, h1_lt_ca, h1_lt_cd⟩

/-- **Beardon's Lambert quadrilateral sine–cosh formula** (`sin φ * cosh a = cosh c`). -/
theorem sin_interiorAngle_mul_cosh_eq_cosh {P Q R S : ℍ}
    (h : UpperHalfPlane.IsLambertQuad P Q R S) :
    Real.sin (interiorAngle P Q S) * Real.cosh (dist P Q) = Real.cosh (dist R S) :=
  (lambertQuad_trigonometry h).2.2.1

/-- Symmetric sine–cosh formula (`sin φ * cosh d = cosh b`) for `IsLambertQuad P Q R S`. -/
theorem sin_interiorAngle_mul_cosh_adj_eq_cosh {P Q R S : ℍ}
    (h : UpperHalfPlane.IsLambertQuad P Q R S) :
    Real.sin (interiorAngle P Q S) * Real.cosh (dist S P) = Real.cosh (dist Q R) :=
  (lambertQuad_trigonometry h).2.2.2.1

/-- Cosine–sinh product formula (`cos φ = sinh b * sinh c`) for `IsLambertQuad P Q R S`. -/
theorem cos_interiorAngle_eq_sinh_mul_sinh {P Q R S : ℍ}
    (h : UpperHalfPlane.IsLambertQuad P Q R S) :
    Real.cos (interiorAngle P Q S) = Real.sinh (dist Q R) * Real.sinh (dist R S) :=
  (lambertQuad_trigonometry h).2.2.2.2.1

/-- Cosine–tanh product formula (`cos φ = tanh a * tanh d`) for `IsLambertQuad P Q R S`. -/
theorem cos_interiorAngle_eq_tanh_mul_tanh {P Q R S : ℍ}
    (h : UpperHalfPlane.IsLambertQuad P Q R S) :
    Real.cos (interiorAngle P Q S) = Real.tanh (dist P Q) * Real.tanh (dist S P) :=
  (lambertQuad_trigonometry h).2.2.2.2.2.1

/-- Sinh–cosh side identity (`sinh d = sinh b * cosh a`) for `IsLambertQuad P Q R S`. -/
theorem sinh_eq_sinh_mul_cosh_of_isLambertQuad {P Q R S : ℍ}
    (h : UpperHalfPlane.IsLambertQuad P Q R S) :
    Real.sinh (dist S P) = Real.sinh (dist Q R) * Real.cosh (dist P Q) :=
  (lambertQuad_trigonometry h).2.2.2.2.2.2.1

/-- Symmetric sinh–cosh side identity (`sinh a = sinh c * cosh d`) for `IsLambertQuad P Q R S`. -/
theorem sinh_adj_eq_sinh_mul_cosh_of_isLambertQuad {P Q R S : ℍ}
    (h : UpperHalfPlane.IsLambertQuad P Q R S) :
    Real.sinh (dist P Q) = Real.sinh (dist R S) * Real.cosh (dist S P) :=
  (lambertQuad_trigonometry h).2.2.2.2.2.2.2.1

/-- Strict ultraparallel threshold (`1 < sin φ * cosh a`) for `IsLambertQuad P Q R S`. -/
theorem one_lt_sin_interiorAngle_mul_cosh {P Q R S : ℍ}
    (h : UpperHalfPlane.IsLambertQuad P Q R S) :
    1 < Real.sin (interiorAngle P Q S) * Real.cosh (dist P Q) :=
  (lambertQuad_trigonometry h).2.2.2.2.2.2.2.2.1

private lemma rotation_smul_zero_onePoint {ψ : ℝ} (hcos : Real.cos ψ ≠ 0) :
    (↑(rotation ψ) : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) = ((Real.tan ψ : ℝ) : OnePoint ℝ) := by
  rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
  simp [Matrix.SpecialLinearGroup.coe_rotation, hcos, Real.tan_eq_sin_div_cos]

private lemma rotation_smul_infty_onePoint {ψ : ℝ} (hsin : Real.sin ψ ≠ 0) :
    (↑(rotation ψ) : PSL(2, ℝ)) • (∞ : OnePoint ℝ) =
      ((-Real.cos ψ / Real.sin ψ : ℝ) : OnePoint ℝ) := by
  rw [OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]
  simp [Matrix.SpecialLinearGroup.coe_rotation, hsin, div_neg, neg_div]

private lemma sin_mul_cosh_gt_one_iff_exp_mul_tan {φ d₁ : ℝ}
    (hφ0 : 0 < φ) (hφ2 : φ < π / 2) (hd₁ : 0 < d₁) :
    1 < Real.sin φ * Real.cosh d₁ ↔ 1 < Real.exp d₁ * Real.tan (φ / 2) := by
  set t := Real.tan (φ / 2); set E := Real.exp d₁
  have hhalf0 : 0 < φ / 2 := div_pos hφ0 zero_lt_two; have hhalf4 : φ / 2 < π / 4 := by linarith
  have hcos_pos : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have ht_lt_one : t < 1 := by
    rw [← Real.tan_pi_div_four]; exact Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hhalf4
  have hE_gt_one : 1 < E := Real.one_lt_exp_iff.mpr hd₁; have hE_pos : 0 < E := Real.exp_pos d₁
  have hsin_eq : Real.sin φ = 2 * t / (1 + t ^ 2) := by
    refine (eq_div_iff (by positivity : 1 + t ^ 2 ≠ 0)).mpr ?_
    rw [show φ = 2 * (φ / 2) by ring, Real.sin_two_mul]
    have ht_cos : t * Real.cos (φ / 2) = Real.sin (φ / 2) := by
      dsimp [t]; rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_pos.ne']
    have h1t2 : (1 + t ^ 2) * Real.cos (φ / 2) ^ 2 = 1 := by
      calc (1 + t ^ 2) * Real.cos (φ / 2) ^ 2
        _ = Real.cos (φ / 2) ^ 2 + (t * Real.cos (φ / 2)) ^ 2 := by ring
        _ = 1 := by rw [ht_cos]; linarith [Real.sin_sq_add_cos_sq (φ / 2)]
    apply mul_right_cancel₀ hcos_pos.ne'
    calc 2 * Real.sin (φ / 2) * Real.cos (φ / 2) * (1 + t ^ 2) * Real.cos (φ / 2)
      _ = 2 * Real.sin (φ / 2) * ((1 + t ^ 2) * Real.cos (φ / 2) ^ 2) := by ring
      _ = 2 * t * Real.cos (φ / 2) := by rw [h1t2, mul_one, ← ht_cos]; ring
  have hcosh_eq : Real.cosh d₁ = (E ^ 2 + 1) / (2 * E) := by
    rw [Real.cosh_eq, Real.exp_neg]; dsimp [E]; field_simp [hE_pos.ne']
  have hdiff : Real.sin φ * Real.cosh d₁ - 1 = (E * t - 1) * (E - t) / (E * (1 + t ^ 2)) := by
    rw [hsin_eq, hcosh_eq]; field_simp [hE_pos.ne', (by positivity : 1 + t ^ 2 ≠ 0)]; ring
  have hEt_sub : 0 < E - t := by linarith
  have hden_pos : 0 < E * (1 + t ^ 2) := by positivity
  refine ⟨fun hgt ↦ ?_, fun hgt ↦ ?_⟩
  · have hpos : 0 < (E * t - 1) * (E - t) / (E * (1 + t ^ 2)) := by linarith [hdiff]
    linarith [pos_of_mul_pos_left ((div_pos_iff_of_pos_right hden_pos).mp hpos) hEt_sub.le]
  · have hpos : 0 < (E * t - 1) * (E - t) / (E * (1 + t ^ 2)) :=
      div_pos (mul_pos (by linarith) hEt_sub) hden_pos
    linarith [hdiff]

private lemma coe_mem_boundaryLeftHalfPlane_rotation_pi_div_four (x : ℝ) :
    (x : OnePoint ℝ) ∈ boundaryLeftHalfPlane (↑(rotation (π / 4)) : PSL(2, ℝ)) ↔
      (x - -1) * (x - 1) < 0 := by
  rw [coe_mem_boundaryLeftHalfPlane_iff]
  obtain ⟨κ, hκ, hform⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty
    rotation_pi_div_four_smul_zero rotation_pi_div_four_smul_infty
  rw [hform]
  have hsq : (((-1 : ℝ) - 1) / 2) ^ 2 - Complex.normSq ((x : ℂ) - (((1 + -1) / 2 : ℝ) : ℂ)) =
      -((x - -1) * (x - 1)) := by rw [← Complex.ofReal_sub, Complex.normSq_ofReal]; ring
  rw [hsq, show κ * ((-1 : ℝ) - 1) * -((x - -1) * (x - 1)) =
    (2 * κ) * ((x - -1) * (x - 1)) by ring]
  exact ⟨fun hneg ↦ neg_of_mul_neg_right hneg (mul_pos zero_lt_two hκ).le,
    fun hneg ↦ mul_neg_of_pos_of_neg (mul_pos zero_lt_two hκ) hneg⟩

private lemma acute_ray_perp_normal_form {P M : ℍ} (hPM : P ≠ M)
    {c m : PSL(2, ℝ)} (ho : AreOrthogonal m (geodesicBetween P M))
    (hfoot : orthoInter ho = M) (hcP : geodesicLine c 0 = P) {t : ℝ} (ht : 0 < t) :
    let d₁ := dist P M; let φ := interiorAngle P M (geodesicLine c t)
    let g₀ := geodesicBetween M P
    geodesicBetween P M = g₀ * ↑(dilation d₁) * pslS ∧
    Set.range (geodesicLine (g₀⁻¹ * m)) =
      Set.range (geodesicLine (↑(rotation (π / 4)) : PSL(2, ℝ))) ∧
    geodesicBetween P (geodesicLine c t) = c ∧
    ∃ θ : ℝ, |θ| = φ / 2 ∧ g₀⁻¹ * c = ↑(dilation d₁) * pslS * ↑(rotation θ) := by
  set d₁ := dist P M; set φ := interiorAngle P M (geodesicLine c t)
  let g₀ : PSL(2, ℝ) := geodesicBetween M P
  have hg₀_PM : geodesicBetween P M = g₀ * ↑(dilation d₁) * pslS := by
    rw [show d₁ = dist M P from dist_comm P M]; exact geodesicBetween_swap hPM.symm
  have hm_range : Set.range (geodesicLine (g₀⁻¹ * m)) =
      Set.range (geodesicLine (↑(rotation (π / 4)) : PSL(2, ℝ))) := by
    have ho' : AreOrthogonal (g₀⁻¹ * m) 1 := by
      have hr : Set.range (geodesicLine (g₀⁻¹ * geodesicBetween P M)) =
          Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
        rw [hg₀_PM, mul_assoc g₀, inv_mul_cancel_left, range_geodesicLine_mul_pslS,
          ← one_mul (↑(dilation d₁) : PSL(2, ℝ)), range_geodesicLine_mul_dilation]
      exact (areOrthogonal_of_range_eq rfl hr).mp ((areOrthogonal_mul_left g₀⁻¹ _ _).mpr ho)
    obtain ⟨s, hs⟩ := (areOrthogonal_iff_exists_range_eq 1 (g₀⁻¹ * m)).mp ho'.symm
    have hI_mem : UpperHalfPlane.I ∈ Set.range (geodesicLine (g₀⁻¹ * m)) := by
      obtain ⟨u, hu⟩ : M ∈ Set.range (geodesicLine m) := hfoot ▸ orthoInter_mem_left ho
      exact ⟨u, by rw [← smul_geodesicLine, hu]; exact inv_geodesicBetween_smul_left M P⟩
    have hs0 : s = 0 := by
      have h0 : orthoInter ho'.symm = geodesicLine 1 0 :=
        (orthoInter_eq_of_mem ho'.symm ⟨0, rfl⟩
          (by rw [geodesicLine_zero, one_smul]; exact hI_mem)).symm
      have hs' : orthoInter ho'.symm = geodesicLine 1 s :=
        (orthoInter_eq_of_mem ho'.symm ⟨s, rfl⟩ (hs ▸ ⟨0, by
          rw [geodesicLine_zero, mul_smul, UpperHalfPlane.pslMk_smul, rotation_smul_I,
            ← geodesicLine_zero, geodesicLine_mul_dilation, add_zero]⟩)).symm
      exact geodesicLine_injective 1 (hs'.symm.trans h0)
    rwa [hs0, one_mul, dilation_zero, QuotientGroup.mk_one, one_mul] at hs
  have hbet_c : geodesicBetween P (geodesicLine c t) = c := by
    conv_lhs => rw [← hcP]
    rw [geodesicBetween_geodesicLine_of_lt c ht, dilation_zero, QuotientGroup.mk_one, mul_one]
  let hframe : PSL(2, ℝ) := g₀ * ↑(dilation d₁) * pslS
  have hkI : (hframe⁻¹ * c) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [mul_smul, inv_smul_eq_iff, ← geodesicLine_zero c, hcP,
      show hframe = geodesicBetween P M from hg₀_PM.symm, ← geodesicLine_zero,
      geodesicLine_geodesicBetween_zero]
  obtain ⟨θ, hθ_le, hθ_eq⟩ := exists_rotation_abs_le_pi_div_two_of_smul_I_eq_I hkI
  have hc1 : c = hframe * ↑(rotation θ) := by rw [← hθ_eq, mul_inv_cancel_left]
  have hang_θ : φ = 2 * |θ| := by
    dsimp [φ]
    rw [interiorAngle_def, hbet_c, hg₀_PM, hc1,
      show g₀ * ↑(dilation d₁) * pslS = hframe * 1 by rw [mul_one],
      geodesicAngle_mul hframe 1 (↑(rotation θ)) (by
        rw [geodesicLine_zero, geodesicLine_zero, one_smul, UpperHalfPlane.pslMk_smul,
          rotation_smul_I]),
      geodesicAngle_one_rotation hθ_le]
  exact ⟨hg₀_PM, hm_range, hbet_c, θ, by linarith, by
    change g₀⁻¹ * c = _; rw [hc1]; dsimp [hframe]
    rw [mul_assoc g₀, mul_assoc g₀, inv_mul_cancel_left]⟩

private lemma pslS_smul_coe_real {x : ℝ} (hx : x ≠ 0) :
    pslS • (x : OnePoint ℝ) = ((-x⁻¹ : ℝ) : OnePoint ℝ) := by
  have hs : Real.sin (π * 2⁻¹) = 1 := by rw [← div_eq_mul_inv, Real.sin_pi_div_two]
  have hc : Real.cos (π * 2⁻¹) = 0 := by rw [← div_eq_mul_inv, Real.cos_pi_div_two]
  rw [← pslMk_rotation_pi_div_two, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
  simp [Matrix.SpecialLinearGroup.coe_rotation, hs, hc, hx, div_eq_mul_inv]

private lemma model_acute_ray_endpoints {d₁ φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < π / 2) :
    let c₀ : PSL(2, ℝ) := ↑(dilation d₁) * pslS * ↑(rotation (φ / 2))
    let E := Real.exp d₁; let t₀ := Real.tan (φ / 2)
    c₀ • ((0 : ℝ) : OnePoint ℝ) = ((-E / t₀ : ℝ) : OnePoint ℝ) ∧
    c₀ • (∞ : OnePoint ℝ) = ((E * t₀ : ℝ) : OnePoint ℝ) := by
  set c₀ : PSL(2, ℝ) := ↑(dilation d₁) * pslS * ↑(rotation (φ / 2))
  set E := Real.exp d₁; set t₀ := Real.tan (φ / 2)
  have hhalf0 : 0 < φ / 2 := div_pos hφ0 zero_lt_two
  have hcos_pos : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_pos : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hhalf0 (by linarith [Real.pi_pos])
  have ht_pos : 0 < t₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hhalf0 (by linarith)
  refine ⟨?_, ?_⟩
  · dsimp [c₀, E, t₀]; rw [mul_smul, mul_smul, rotation_smul_zero_onePoint hcos_pos.ne',
      pslS_smul_coe_real ht_pos.ne', dilation_smul_coe]; congr 1; ring
  · dsimp [c₀, E, t₀]
    have hcot_ne : -Real.cos (φ / 2) / Real.sin (φ / 2) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr hcos_pos.ne') hsin_pos.ne'
    rw [mul_smul, mul_smul, rotation_smul_infty_onePoint hsin_pos.ne',
      pslS_smul_coe_real hcot_ne, dilation_smul_coe]; congr 1
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne', hsin_pos.ne']

/-- **Acute-ray and perpendicular ultraparallel criterion**: let `P ≠ M` in `ℍ`, let `m` be
orthogonal to `geodesicBetween P M` at `M`, and let `c` be a geodesic with `geodesicLine c 0 = P`
and `t > 0` such that `φ = interiorAngle P M (geodesicLine c t) ∈ (0, π / 2)`. Then
`AreUltraparallel c m ↔ 1 < sin φ * cosh (dist P M)`. -/
theorem areUltraparallel_iff_one_lt_sin_mul_cosh {P M : ℍ} (hPM : P ≠ M)
    {c m : PSL(2, ℝ)} (ho : AreOrthogonal m (geodesicBetween P M))
    (hfoot : orthoInter ho = M) (hcP : geodesicLine c 0 = P) {t : ℝ} (ht : 0 < t)
    (hφ0 : 0 < interiorAngle P M (geodesicLine c t))
    (hφ2 : interiorAngle P M (geodesicLine c t) < π / 2) :
    AreUltraparallel c m ↔
      1 < Real.sin (interiorAngle P M (geodesicLine c t)) * Real.cosh (dist P M) := by
  set d₁ := dist P M; set φ := interiorAngle P M (geodesicLine c t)
  have hd₁ : 0 < d₁ := dist_pos.mpr hPM
  obtain ⟨-, hm_range, -, θ, habs_θ, hc_eq⟩ := acute_ray_perp_normal_form hPM ho hfoot hcP ht
  let g₀ : PSL(2, ℝ) := geodesicBetween M P
  have hred_ultra : AreUltraparallel c m ↔
      AreUltraparallel (↑(dilation d₁) * pslS * ↑(rotation (φ / 2))) (↑(rotation (π / 4))) := by
    rw [← areUltraparallel_mul_left g₀⁻¹, areUltraparallel_of_range_eq (by rw [hc_eq]) hm_range]
    rcases abs_cases θ with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · rw [show θ = φ / 2 by linarith]
    · rw [show θ = -(φ / 2) by linarith]
      set c₀' : PSL(2, ℝ) := ↑(dilation d₁) * pslS * ↑(rotation (φ / 2))
      set m₀' : PSL(2, ℝ) := ↑(rotation (π / 4))
      have h1 : ↑(dilation d₁) * pslS * ↑(rotation (-(φ / 2))) = 1 * pslConjJ (1⁻¹ * c₀') := by
        simp only [c₀', one_mul, inv_one, map_mul, pslConjJ_dilation, pslConjJ_pslS,
          pslConjJ_rotation]
      have h2 : Set.range (geodesicLine (1 * pslConjJ (1⁻¹ * m₀'))) =
          Set.range (geodesicLine m₀') := by
        rw [← range_geodesicLine_reflection]
        exact ((areOrthogonal_iff_reflection_image_eq 1 m₀').mp
          areOrthogonal_one_rotation_pi_div_four).2
      rw [h1]
      exact ⟨fun hu ↦ (areUltraparallel_of_range_eq
          (show Set.range (geodesicLine (1 * pslConjJ (1⁻¹ * (1 * pslConjJ (1⁻¹ * c₀'))))) =
              Set.range (geodesicLine c₀') by simp only [one_mul, inv_one, pslConjJ_pslConjJ])
          h2).mp (areUltraparallel_reflection 1 hu),
        fun hu ↦ (areUltraparallel_of_range_eq rfl h2).mp (areUltraparallel_reflection 1 hu)⟩
  rw [hred_ultra, sin_mul_cosh_gt_one_iff_exp_mul_tan hφ0 hφ2 hd₁]
  set c₀ : PSL(2, ℝ) := ↑(dilation d₁) * pslS * ↑(rotation (φ / 2))
  set m₀ : PSL(2, ℝ) := ↑(rotation (π / 4))
  set t₀ : ℝ := Real.tan (φ / 2); set E : ℝ := Real.exp d₁
  have hhalf0 : 0 < φ / 2 := div_pos hφ0 zero_lt_two
  have ht_pos : 0 < t₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hhalf0 (by linarith)
  have ht_lt_one : t₀ < 1 := by
    rw [← Real.tan_pi_div_four]; exact Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
  have hE_gt_one : 1 < E := Real.one_lt_exp_iff.mpr hd₁
  obtain ⟨hc₀_zero, hc₀_infty⟩ := model_acute_ray_endpoints (d₁ := d₁) hφ0 hφ2
  have hm₀_zero : (m₀ * pslS) • ((0 : ℝ) : OnePoint ℝ) = ((-1 : ℝ) : OnePoint ℝ) := by
    rw [mul_smul, pslS_smul_zero, rotation_pi_div_four_smul_infty]
  have hm₀_infty : (m₀ * pslS) • (∞ : OnePoint ℝ) = ((1 : ℝ) : OnePoint ℝ) := by
    rw [mul_smul, pslS_smul_infty, rotation_pi_div_four_smul_zero]
  have he₀_lt : -E / t₀ < -1 := by rw [div_lt_iff₀ ht_pos]; nlinarith [ht_lt_one, hE_gt_one]
  refine ⟨fun hu ↦ ?_, fun hgt ↦ ?_⟩
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hdisj := ((areUltraparallel_iff_disjoint c₀ m₀).mp hu).2
      have hm1 : ((1 : ℝ) : OnePoint ℝ) ∈ ({c₀ • ((0 : ℝ) : OnePoint ℝ), c₀ • ∞} : Set _) := by
        right; change ((1 : ℝ) : OnePoint ℝ) = c₀ • ∞; rw [hc₀_infty, heq]
      exact Set.disjoint_left.mp hdisj hm1 (Or.inl rotation_pi_div_four_smul_zero.symm)
    · rcases (areUltraparallel_def m₀ c₀).mp hu.symm with hL | hR
      · have h0 := (endpointsInLeft_def m₀ c₀).mp hL |>.1
        rw [hc₀_zero, coe_mem_boundaryLeftHalfPlane_rotation_pi_div_four] at h0
        nlinarith [he₀_lt]
      · have hi := (endpointsInLeft_def (m₀ * pslS) c₀).mp hR |>.2
        rw [hc₀_infty, coe_mem_boundaryLeftHalfPlane_of_endpoints hm₀_zero hm₀_infty
          (by norm_num : (-1 : ℝ) < 1)] at hi
        nlinarith [mul_pos (Real.exp_pos d₁) ht_pos]
  · rw [areUltraparallel_comm, areUltraparallel_def]; right; rw [endpointsInLeft_def]
    refine ⟨?_, ?_⟩
    · rw [hc₀_zero, coe_mem_boundaryLeftHalfPlane_of_endpoints hm₀_zero hm₀_infty
        (by norm_num : (-1 : ℝ) < 1)]; nlinarith [he₀_lt]
    · rw [hc₀_infty, coe_mem_boundaryLeftHalfPlane_of_endpoints hm₀_zero hm₀_infty
        (by norm_num : (-1 : ℝ) < 1)]; nlinarith [hgt]

private lemma model_acute_ray_data {d₁ φ : ℝ} (hd₁ : 0 < d₁) (hφ0 : 0 < φ) (hφ2 : φ < π / 2) :
    let P₀ : ℍ := geodesicLine 1 d₁; let M₀ : ℍ := UpperHalfPlane.I
    let c₀ : PSL(2, ℝ) := ↑(dilation d₁) * pslS * ↑(rotation (φ / 2))
    let m₀ : PSL(2, ℝ) := ↑(rotation (π / 4))
    dist P₀ M₀ = d₁ ∧ P₀ ≠ M₀ ∧ geodesicBetween P₀ M₀ = ↑(dilation d₁) * pslS ∧
      ∃ (ho₀ : AreOrthogonal m₀ (geodesicBetween P₀ M₀)),
        orthoInter ho₀ = M₀ ∧ geodesicLine c₀ 0 = P₀ ∧
        interiorAngle P₀ M₀ (geodesicLine c₀ 1) = φ := by
  set P₀ : ℍ := geodesicLine 1 d₁; set M₀ : ℍ := UpperHalfPlane.I
  set c₀ : PSL(2, ℝ) := ↑(dilation d₁) * pslS * ↑(rotation (φ / 2))
  set m₀ : PSL(2, ℝ) := ↑(rotation (π / 4))
  have hM₀_eq : M₀ = geodesicLine 1 0 := by rw [geodesicLine_zero, one_smul]
  have hd : dist P₀ M₀ = d₁ := by rw [hM₀_eq, dist_geodesicLine, sub_zero, abs_of_pos hd₁]
  have hne : P₀ ≠ M₀ := dist_pos.mp (hd.symm ▸ hd₁)
  have hbetPM : geodesicBetween P₀ M₀ = ↑(dilation d₁) * pslS := by
    rw [hM₀_eq]; exact geodesicBetween_geodesicLine_one_pos_zero hd₁
  have hrPM : Set.range (geodesicLine (geodesicBetween P₀ M₀)) = Set.range (geodesicLine 1) := by
    rw [hbetPM, range_geodesicLine_mul_pslS, ← one_mul (↑(dilation d₁) : PSL(2, ℝ)),
      range_geodesicLine_mul_dilation]
  have ho₀ : AreOrthogonal m₀ (geodesicBetween P₀ M₀) :=
    (areOrthogonal_of_range_eq rfl hrPM.symm).mp areOrthogonal_one_rotation_pi_div_four.symm
  have hfoot : orthoInter ho₀ = M₀ :=
    (orthoInter_eq_of_mem ho₀
      ⟨0, by rw [geodesicLine_zero, UpperHalfPlane.pslMk_smul, rotation_smul_I]⟩
      (hrPM.symm ▸ ⟨0, hM₀_eq.symm⟩)).symm
  have hc₀P : geodesicLine c₀ 0 = P₀ := by
    dsimp [c₀, P₀]
    rw [geodesicLine_zero, mul_smul (↑(dilation d₁) * pslS), UpperHalfPlane.pslMk_smul,
      rotation_smul_I, mul_smul, pslS_smul_I, ← geodesicLine_zero (↑(dilation d₁) : PSL(2, ℝ)),
      ← one_mul (↑(dilation d₁) : PSL(2, ℝ)), geodesicLine_mul_dilation, add_zero]
  have hbet1 : geodesicBetween P₀ (geodesicLine c₀ 1) = c₀ := by
    have h1 := geodesicBetween_geodesicLine_of_lt c₀ zero_lt_one
    rwa [hc₀P, dilation_zero, QuotientGroup.mk_one, mul_one] at h1
  have hle : |φ / 2| ≤ π / 2 := by rw [abs_of_pos (div_pos hφ0 zero_lt_two)]; linarith
  have hang : interiorAngle P₀ M₀ (geodesicLine c₀ 1) = φ := by
    rw [interiorAngle_def, hbetPM, hbet1,
      show (↑(dilation d₁) * pslS : PSL(2, ℝ)) = (↑(dilation d₁) * pslS) * 1 by rw [mul_one],
      geodesicAngle_mul (↑(dilation d₁) * pslS) 1 (↑(rotation (φ / 2)))
        (by rw [geodesicLine_zero, geodesicLine_zero, one_smul, UpperHalfPlane.pslMk_smul,
          rotation_smul_I]),
      geodesicAngle_one_rotation hle, abs_of_pos (div_pos hφ0 zero_lt_two),
      mul_div_cancel₀ _ two_ne_zero]
  exact ⟨hd, hne, hbetPM, ho₀, hfoot, hc₀P, hang⟩

private lemma model_acute_ray_isLambertQuad {d₁ φ : ℝ} (hd₁ : 0 < d₁)
    (hφ0 : 0 < φ) (hφ2 : φ < π / 2)
    (hu₀ : AreUltraparallel
      ((dilation d₁ : SL(2, ℝ)) * pslS * (rotation (φ / 2) : SL(2, ℝ)) : PSL(2, ℝ))
      (rotation (π / 4) : SL(2, ℝ))) :
    let hcα₀ := areOrthogonal_left_commonPerpendicular hu₀
    let hmα₀ := (areOrthogonal_commonPerpendicular_right hu₀).symm
    UpperHalfPlane.IsLambertQuad (geodesicLine 1 d₁) UpperHalfPlane.I
      (orthoInter hmα₀) (orthoInter hcα₀) ∧
      interiorAngle (geodesicLine 1 d₁) UpperHalfPlane.I (orthoInter hcα₀) = φ := by
  set c₀ : PSL(2, ℝ) := ↑(dilation d₁) * pslS * ↑(rotation (φ / 2))
  set m₀ : PSL(2, ℝ) := ↑(rotation (π / 4))
  set P₀ : ℍ := geodesicLine 1 d₁; set M₀ : ℍ := UpperHalfPlane.I
  set hcα₀ := areOrthogonal_left_commonPerpendicular hu₀
  set hmα₀ := (areOrthogonal_commonPerpendicular_right hu₀).symm
  set S₀ : ℍ := orthoInter hcα₀; set T₀ : ℍ := orthoInter hmα₀
  set E : ℝ := Real.exp d₁; set t₀ : ℝ := Real.tan (φ / 2)
  obtain ⟨hd_PM, hPM₀_ne, -, ho₀, hf₀, hc₀0, hang_c₀⟩ := model_acute_ray_data hd₁ hφ0 hφ2
  have ht_pos : 0 < t₀ :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (div_pos hφ0 zero_lt_two) (by linarith)
  have ht_lt_one : t₀ < 1 := by
    rw [← Real.tan_pi_div_four]; exact Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
  have hE_gt_one : 1 < E := Real.one_lt_exp_iff.mpr hd₁
  obtain ⟨hc₀_zero, hc₀_infty⟩ := model_acute_ray_endpoints (d₁ := d₁) hφ0 hφ2
  have hm₀_zero : (m₀ * pslS) • ((0 : ℝ) : OnePoint ℝ) = ((-1 : ℝ) : OnePoint ℝ) := by
    rw [mul_smul, pslS_smul_zero, rotation_pi_div_four_smul_infty]
  have hm₀_infty : (m₀ * pslS) • (∞ : OnePoint ℝ) = ((1 : ℝ) : OnePoint ℝ) := by
    rw [mul_smul, pslS_smul_infty, rotation_pi_div_four_smul_zero]
  set a : ℝ := -E / t₀; set b : ℝ := E * t₀
  have ha_lt : a < -1 := by dsimp [a]; rw [div_lt_iff₀ ht_pos]; nlinarith [ht_lt_one, hE_gt_one]
  have hb_gt : 1 < b := by
    have hgt := (areUltraparallel_iff_one_lt_sin_mul_cosh hPM₀_ne ho₀ hf₀ hc₀0 zero_lt_one
      (by rwa [hang_c₀]) (by rwa [hang_c₀])).mp hu₀
    rwa [hang_c₀, hd_PM, sin_mul_cosh_gt_one_iff_exp_mul_tan hφ0 hφ2 hd₁] at hgt
  have hab : a < b := by linarith [ha_lt, hb_gt]
  have hab_sum_neg : a + b < 0 := by
    rw [show a + b = E * (t₀ ^ 2 - 1) / t₀ by dsimp [a, b]; field_simp [ht_pos.ne']; ring]
    exact div_neg_of_neg_of_pos (by nlinarith [ht_lt_one, ht_pos, hE_gt_one]) ht_pos
  set x₀ : ℝ := (1 + a * b) / (a + b)
  have hx₀_mul : (a + b) * x₀ = 1 + a * b := mul_div_cancel₀ _ hab_sum_neg.ne
  have hbx₀ : b < x₀ := by dsimp [x₀]; rw [lt_div_iff_of_neg hab_sum_neg]; nlinarith [hb_gt]
  have hx₀_gt : 1 < x₀ := hb_gt.trans hbx₀
  set ρ : ℝ := Real.sqrt (x₀ ^ 2 - 1)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by nlinarith [hx₀_gt])
  have hρ_sq : ρ ^ 2 = x₀ ^ 2 - 1 := Real.sq_sqrt (by nlinarith [hx₀_gt])
  have hxmin_pos : 0 < x₀ - ρ :=
    pos_of_mul_pos_left ((show (x₀ - ρ) * (x₀ + ρ) = 1 by nlinarith [hρ_sq]) ▸ zero_lt_one)
      (by linarith)
  set kα : PSL(2, ℝ) := upperRightHom x₀ * ↑(dilation (Real.log ρ)) * ↑(rotation (π / 4))
  have hkα_m : AreOrthogonal kα (m₀ * pslS) :=
    areOrthogonal_semicircle_of_swap hρ_pos (by norm_num : (-1 : ℝ) < 1)
      (by linarith) (by linarith) (by nlinarith [hρ_sq]) hm₀_zero hm₀_infty
  have hkα_c : AreOrthogonal kα c₀ :=
    areOrthogonal_semicircle_of_swap hρ_pos hab (by linarith) (by linarith)
      (by nlinarith [hρ_sq, hx₀_mul]) hc₀_zero hc₀_infty
  have hkαS_zero : (kα * pslS) • ((0 : ℝ) : OnePoint ℝ) = ((x₀ - ρ : ℝ) : OnePoint ℝ) := by
    simp only [kα, mul_smul, pslS_smul_zero, rotation_pi_div_four_smul_infty, dilation_smul_coe,
      Real.exp_log hρ_pos, mul_neg_one, upperRightHom_smul_coe]; congr 1; ring
  have hkαS_infty : (kα * pslS) • (∞ : OnePoint ℝ) = ((x₀ + ρ : ℝ) : OnePoint ℝ) := by
    simp only [kα, mul_smul, pslS_smul_infty, rotation_pi_div_four_smul_zero, dilation_smul_coe,
      Real.exp_log hρ_pos, mul_one, upperRightHom_smul_coe, add_comm]
  have hkαS_range : Set.range (geodesicLine (kα * pslS)) =
      Set.range (geodesicLine (commonPerpendicular hu₀)) :=
    (range_geodesicLine_mul_pslS kα).trans <|
      range_eq_commonPerpendicular_of_areOrthogonal hu₀ hkα_c.symm
        ((areOrthogonal_of_range_eq rfl (range_geodesicLine_mul_pslS m₀)).mp hkα_m)
  have hT₀_mem_kα : T₀ ∈ Set.range (geodesicLine (kα * pslS)) :=
    hkαS_range.symm ▸ orthoInter_mem_right hmα₀
  have hS₀_mem_kα : S₀ ∈ Set.range (geodesicLine (kα * pslS)) :=
    hkαS_range.symm ▸ orthoInter_mem_right hcα₀
  have hT₀_re_pos : 0 < T₀.re := by
    obtain ⟨u, hu⟩ := hT₀_mem_kα
    linarith [hu ▸ lt_re_geodesicLine hkαS_zero hkαS_infty (by linarith) u]
  have hS₀_re_pos : 0 < S₀.re := by
    obtain ⟨u, hu⟩ := hS₀_mem_kα
    linarith [hu ▸ lt_re_geodesicLine hkαS_zero hkαS_infty (by linarith) u]
  have hP₀_re : P₀.re = 0 := by dsimp [P₀]; rw [geodesicLine_def, one_smul]; simp
  have hP₀_im : P₀.im = E := by dsimp [P₀, E]; rw [geodesicLine_def, one_smul]; simp
  have hM₀_re : M₀.re = 0 := by simp [M₀]
  have hM₀T₀_ne : M₀ ≠ T₀ := fun h ↦ by linarith [congrArg UpperHalfPlane.re h]
  have hT₀S₀_ne : T₀ ≠ S₀ := (dist_pos.mp (dist_orthoInter_commonPerpendicular_pos hu₀)).symm
  have hM₀_mem_m : M₀ ∈ Set.range (geodesicLine m₀) :=
    ⟨0, by rw [geodesicLine_zero, UpperHalfPlane.pslMk_smul, rotation_smul_I]⟩
  have hside_MT : UpperHalfPlane.SameOpenSide (geodesicBetween M₀ T₀) P₀ S₀ := by
    have hrm : Set.range (geodesicLine (geodesicBetween M₀ T₀)) =
        Set.range (geodesicLine (m₀ * pslS)) :=
      (range_geodesicLine_geodesicBetween_of_mem hM₀_mem_m (orthoInter_mem_left hmα₀)
        hM₀T₀_ne).trans (range_geodesicLine_mul_pslS m₀).symm
    rw [UpperHalfPlane.sameOpenSide_of_range_eq hrm]; left
    obtain ⟨κ, hκ, hform⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty hm₀_zero hm₀_infty
    have hleft_iff : ∀ z : ℍ, z ∈ leftHalfPlane (m₀ * pslS) ↔ 1 < Complex.normSq (z : ℂ) := by
      intro z; rw [mem_leftHalfPlane_iff_sideForm_neg, hform]
      have hsq : ((1 - (-1 : ℝ)) / 2) ^ 2 - Complex.normSq ((z : ℂ) - (((-1 + 1) / 2 : ℝ) : ℂ)) =
          1 - Complex.normSq (z : ℂ) := by norm_num
      rw [hsq, show κ * (1 - (-1 : ℝ)) * (1 - Complex.normSq (z : ℂ)) =
        (2 * κ) * (1 - Complex.normSq (z : ℂ)) by ring]
      exact ⟨fun hn ↦ by linarith [neg_of_mul_neg_right hn (by positivity)],
        fun hg ↦ mul_neg_of_pos_of_neg (by positivity) (by linarith)⟩
    refine ⟨(hleft_iff P₀).mpr ?_, (hleft_iff S₀).mpr ?_⟩
    · rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hP₀_re, hP₀_im]
      nlinarith [hE_gt_one]
    · have hS_on : sideForm c₀ S₀ = 0 :=
        (mem_range_geodesicLine_iff_sideForm_eq_zero c₀ S₀).mp (orthoInter_mem_left hcα₀)
      obtain ⟨κc, hκc, hfc⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty hc₀_zero hc₀_infty
      rw [hfc] at hS_on
      have hcirc : ((b - a) / 2) ^ 2 - Complex.normSq ((S₀ : ℂ) - (((a + b) / 2 : ℝ) : ℂ)) = 0 :=
        (mul_eq_zero.mp hS_on).resolve_left (mul_pos hκc (sub_pos.mpr hab)).ne'
      have hns : Complex.normSq (S₀ : ℂ) = (a + b) * S₀.re - a * b := by
        rw [Complex.normSq_apply] at hcirc ⊢
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hcirc ⊢; linarith
      obtain ⟨sc, hsc⟩ := orthoInter_mem_left hcα₀
      have hS_lt_b : S₀.re < b := by
        dsimp [S₀]; rw [← hsc]; exact re_geodesicLine_lt hc₀_zero hc₀_infty hab sc
      rw [hns]; nlinarith [hab_sum_neg, hS_lt_b, hb_gt]
  have hside_TS : UpperHalfPlane.SameOpenSide (geodesicBetween T₀ S₀) P₀ M₀ := by
    rw [UpperHalfPlane.sameOpenSide_of_range_eq
      (range_geodesicLine_geodesicBetween_of_mem hT₀_mem_kα hS₀_mem_kα hT₀S₀_ne)]; left
    obtain ⟨κ, hκ, hform⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty hkαS_zero hkαS_infty
    have hre0_left : ∀ z : ℍ, z.re = 0 → z ∈ leftHalfPlane (kα * pslS) := fun z hz ↦ by
      rw [mem_leftHalfPlane_iff_sideForm_neg, hform]
      have hsq : (((x₀ + ρ) - (x₀ - ρ)) / 2) ^ 2 -
          Complex.normSq ((z : ℂ) - ((((x₀ - ρ) + (x₀ + ρ)) / 2 : ℝ) : ℂ)) = -(1 + z.im ^ 2) := by
        rw [Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hz]; linarith [hρ_sq]
      rw [hsq, show κ * ((x₀ + ρ) - (x₀ - ρ)) * -(1 + z.im ^ 2) =
        -(2 * κ * ρ * (1 + z.im ^ 2)) by ring]
      linarith [show 0 < 2 * κ * ρ * (1 + z.im ^ 2) by positivity]
    exact ⟨hre0_left P₀ hP₀_re, hre0_left M₀ hM₀_re⟩
  have ho_m1 : AreOrthogonal m₀ 1 := areOrthogonal_one_rotation_pi_div_four.symm
  have hf_m1 : orthoInter ho_m1 = M₀ :=
    (orthoInter_eq_of_mem ho_m1 hM₀_mem_m ⟨0, by rw [geodesicLine_zero, one_smul]⟩).symm
  have hang_M₀ : interiorAngle M₀ P₀ T₀ = π / 2 := by
    rw [interiorAngle_comm, ← hf_m1]
    exact interiorAngle_eq_pi_div_two_of_areOrthogonal ho_m1 (orthoInter_mem_left hmα₀) ⟨d₁, rfl⟩
      (hf_m1.symm ▸ hM₀T₀_ne) (hf_m1.symm ▸ hPM₀_ne.symm)
  have hang_T₀ : interiorAngle T₀ M₀ S₀ = π / 2 :=
    interiorAngle_eq_pi_div_two_of_areOrthogonal hmα₀ hM₀_mem_m (orthoInter_mem_right hcα₀)
      hM₀T₀_ne.symm hT₀S₀_ne
  have hang_S₀ : interiorAngle S₀ T₀ P₀ = π / 2 := by
    rw [interiorAngle_comm]
    exact interiorAngle_eq_pi_div_two_of_areOrthogonal hcα₀ ⟨0, hc₀0⟩ (orthoInter_mem_right hmα₀)
      (fun h ↦ by linarith [congrArg UpperHalfPlane.re h]) hT₀S₀_ne.symm
  have hang_P₀ : interiorAngle P₀ M₀ S₀ = φ := by
    obtain ⟨sc, hsc⟩ := orthoInter_mem_left hcα₀
    have hsc_pos : 0 < sc := by
      by_contra hle; push Not at hle
      have hre_le := (strictMono_re_geodesicLine hc₀_zero hc₀_infty hab).monotone hle
      rw [hc₀0, hP₀_re, hsc] at hre_le; linarith
    have hbetS : geodesicBetween P₀ S₀ = c₀ := by
      have h1 := geodesicBetween_geodesicLine_of_lt c₀ hsc_pos
      rwa [hc₀0, hsc, dilation_zero, QuotientGroup.mk_one, mul_one] at h1
    have hbet1 : geodesicBetween P₀ (geodesicLine c₀ 1) = c₀ := by
      have h1 := geodesicBetween_geodesicLine_of_lt c₀ zero_lt_one
      rwa [hc₀0, dilation_zero, QuotientGroup.mk_one, mul_one] at h1
    rw [← hang_c₀, interiorAngle_def, interiorAngle_def, hbetS, hbet1]
  exact ⟨⟨hM₀T₀_ne, hT₀S₀_ne, hside_MT, hside_TS, hang_M₀, hang_T₀, hang_S₀⟩, hang_P₀⟩

/-- **Lambert realization and half-translation formula for an acute ray and perpendicular**:
under the hypotheses of `areUltraparallel_iff_one_lt_sin_mul_cosh`, when `hu : AreUltraparallel c m`
holds, let `hcα = areOrthogonal_left_commonPerpendicular hu` and
`hmα = (areOrthogonal_commonPerpendicular_right hu).symm`. Then
`(P, M, orthoInter hmα, orthoInter hcα)` is an upper half-plane Lambert quadrilateral with acute
angle `interiorAngle P M (geodesicLine c t)` and
`cosh (translationLength (geodesicReflectionComp m c) / 2) =
  sin (interiorAngle P M (geodesicLine c t)) * cosh (dist P M)`. -/
theorem isLambertQuad_of_acute_ray_ultraparallel {P M : ℍ} (hPM : P ≠ M)
    {c m : PSL(2, ℝ)} (ho : AreOrthogonal m (geodesicBetween P M))
    (hfoot : orthoInter ho = M) (hcP : geodesicLine c 0 = P) {t : ℝ} (ht : 0 < t)
    (hφ0 : 0 < interiorAngle P M (geodesicLine c t))
    (hφ2 : interiorAngle P M (geodesicLine c t) < π / 2) (hu : AreUltraparallel c m) :
    let hcα := areOrthogonal_left_commonPerpendicular hu
    let hmα := (areOrthogonal_commonPerpendicular_right hu).symm
    UpperHalfPlane.IsLambertQuad P M (orthoInter hmα) (orthoInter hcα) ∧
      interiorAngle P M (orthoInter hcα) = interiorAngle P M (geodesicLine c t) ∧
      Real.cosh (dist (orthoInter hcα) (orthoInter hmα)) =
        Real.sin (interiorAngle P M (geodesicLine c t)) * Real.cosh (dist P M) ∧
      Real.cosh (translationLength (geodesicReflectionComp m c) / 2) =
        Real.sin (interiorAngle P M (geodesicLine c t)) * Real.cosh (dist P M) := by
  set d₁ := dist P M; set φ := interiorAngle P M (geodesicLine c t)
  have hd₁ : 0 < d₁ := dist_pos.mpr hPM; let g₀ : PSL(2, ℝ) := geodesicBetween M P
  set c₀ : PSL(2, ℝ) := ↑(dilation d₁) * pslS * ↑(rotation (φ / 2))
  set m₀ : PSL(2, ℝ) := ↑(rotation (π / 4))
  set P₀ : ℍ := geodesicLine 1 d₁; set M₀ : ℍ := UpperHalfPlane.I
  have hg₀M : g₀ • M₀ = M := by
    rw [show M₀ = geodesicLine 1 0 by rw [geodesicLine_zero, one_smul], smul_geodesicLine,
      mul_one, geodesicLine_geodesicBetween_zero]
  have hg₀P : g₀ • P₀ = P := by
    dsimp [P₀]; rw [smul_geodesicLine, mul_one, show d₁ = dist M P from dist_comm P M,
      geodesicLine_geodesicBetween_dist]
  obtain ⟨-, hm_range, -, θ, habs_θ, hc_eq⟩ := acute_ray_perp_normal_form hPM ho hfoot hcP ht
  obtain ⟨hd₀, hP₀M₀_ne, -, ho₀, hf₀, hc₀0, hang_c₀⟩ := model_acute_ray_data hd₁ hφ0 hφ2
  have hu₀ : AreUltraparallel c₀ m₀ := by
    have hgt := (areUltraparallel_iff_one_lt_sin_mul_cosh hPM ho hfoot hcP ht hφ0 hφ2).mp hu
    exact (areUltraparallel_iff_one_lt_sin_mul_cosh hP₀M₀_ne ho₀ hf₀ hc₀0 zero_lt_one
      (by rwa [hang_c₀]) (by rwa [hang_c₀])).mpr (by rwa [hang_c₀, hd₀])
  obtain ⟨hL₀, hang_P₀⟩ := model_acute_ray_isLambertQuad hd₁ hφ0 hφ2 hu₀
  set hcα := areOrthogonal_left_commonPerpendicular hu
  set hmα := (areOrthogonal_commonPerpendicular_right hu).symm
  set hcα₀ := areOrthogonal_left_commonPerpendicular hu₀
  set hmα₀ := (areOrthogonal_commonPerpendicular_right hu₀).symm
  have hquad_ang : UpperHalfPlane.IsLambertQuad P M (orthoInter hmα) (orthoInter hcα) ∧
      interiorAngle P M (orthoInter hcα) = φ := by
    have hu' : AreUltraparallel (g₀⁻¹ * c) (g₀⁻¹ * m) := (areUltraparallel_mul_left g₀⁻¹ c m).mpr hu
    have hrcp := range_commonPerpendicular_mul_left g₀⁻¹ hu
    rcases abs_cases θ with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · have hc_eq₀ : g₀⁻¹ * c = c₀ := by
        change (geodesicBetween M P)⁻¹ * c = c₀; rw [hc_eq, show θ = φ / 2 by linarith]
      have hcp₀ : Set.range (geodesicLine (commonPerpendicular hu')) =
          Set.range (geodesicLine (commonPerpendicular hu₀)) :=
        range_eq_commonPerpendicular_of_areOrthogonal hu₀
          ((areOrthogonal_of_range_eq (by rw [hc_eq₀]) rfl).mp
            (areOrthogonal_left_commonPerpendicular hu'))
          ((areOrthogonal_of_range_eq rfl hm_range).mp
            (areOrthogonal_commonPerpendicular_right hu'))
      have hα_range : Set.range (geodesicLine (g₀ * commonPerpendicular hu₀)) =
          Set.range (geodesicLine (commonPerpendicular hu)) := by
        rw [← smul_range_geodesicLine, ← hcp₀, hrcp, smul_range_geodesicLine, mul_inv_cancel_left]
      have hT : g₀ • orthoInter hmα₀ = orthoInter hmα := by
        rw [← orthoInter_mul_left g₀ hmα₀]; exact orthoInter_eq_of_range_eq
          (by rw [← smul_range_geodesicLine, ← hm_range, smul_range_geodesicLine,
            mul_inv_cancel_left]) hα_range _ hmα
      have hS : g₀ • orthoInter hcα₀ = orthoInter hcα := by
        rw [← orthoInter_mul_left g₀ hcα₀]; exact orthoInter_eq_of_range_eq
          (by rw [← smul_range_geodesicLine, ← hc_eq₀, smul_range_geodesicLine,
            mul_inv_cancel_left]) hα_range _ hcα
      refine ⟨by have hsm := hL₀.smul g₀; rwa [hg₀P, hg₀M, hT, hS] at hsm, ?_⟩
      rw [← hg₀P, ← hg₀M, ← hS, interiorAngle_smul g₀ hP₀M₀_ne hL₀.ne_sp.symm, hang_P₀]
    · have hc_eq_refl : g₀⁻¹ * c = 1 * pslConjJ (1⁻¹ * c₀) := by
        change (geodesicBetween M P)⁻¹ * c = 1 * pslConjJ (1⁻¹ * c₀)
        rw [hc_eq, show θ = -(φ / 2) by linarith]
        simp only [c₀, d₁, one_mul, inv_one, map_mul, pslConjJ_dilation, pslConjJ_pslS,
          pslConjJ_rotation]
      have hm_refl_range : Set.range (geodesicLine (1 * pslConjJ (1⁻¹ * m₀))) =
          Set.range (geodesicLine m₀) := by
        rw [← range_geodesicLine_reflection]
        exact ((areOrthogonal_iff_reflection_image_eq 1 m₀).mp
          areOrthogonal_one_rotation_pi_div_four).2
      have hcp_refl : Set.range (geodesicLine (commonPerpendicular hu')) =
          Set.range (geodesicLine (1 * pslConjJ (1⁻¹ * commonPerpendicular hu₀))) :=
        (range_eq_commonPerpendicular_of_areOrthogonal hu'
          ((areOrthogonal_of_range_eq (by rw [hc_eq_refl]) rfl).mp
            (areOrthogonal_reflection 1 hcα₀))
          ((areOrthogonal_of_range_eq rfl (hm_refl_range.trans hm_range.symm)).mp
            (areOrthogonal_reflection 1 (areOrthogonal_commonPerpendicular_right hu₀)))).symm
      have hα_range : Set.range (geodesicLine (g₀ * (1 * pslConjJ (1⁻¹ *
          commonPerpendicular hu₀)))) = Set.range (geodesicLine (commonPerpendicular hu)) := by
        rw [← smul_range_geodesicLine, ← hcp_refl, hrcp, smul_range_geodesicLine,
          mul_inv_cancel_left]
      have hP₀_fix : geodesicReflection 1 P₀ = P₀ := geodesicReflection_geodesicLine 1 d₁
      have hM₀_fix : geodesicReflection 1 M₀ = M₀ := by
        have h0 := geodesicReflection_geodesicLine 1 0; rwa [geodesicLine_zero, one_smul] at h0
      have hT_refl : g₀ • geodesicReflection 1 (orthoInter hmα₀) = orthoInter hmα := by
        rw [geodesicReflection_orthoInter 1 hmα₀, ← orthoInter_mul_left g₀]
        exact orthoInter_eq_of_range_eq
          (by rw [← smul_range_geodesicLine, hm_refl_range, ← hm_range, smul_range_geodesicLine,
            mul_inv_cancel_left]) hα_range _ hmα
      have hS_refl : g₀ • geodesicReflection 1 (orthoInter hcα₀) = orthoInter hcα := by
        rw [geodesicReflection_orthoInter 1 hcα₀, ← orthoInter_mul_left g₀]
        exact orthoInter_eq_of_range_eq
          (by rw [← smul_range_geodesicLine, ← hc_eq_refl, smul_range_geodesicLine,
            mul_inv_cancel_left]) hα_range _ hcα
      refine ⟨by have hrefl := (hL₀.geodesicReflection 1).smul g₀
                 rwa [hP₀_fix, hM₀_fix, hg₀P, hg₀M, hT_refl, hS_refl] at hrefl, ?_⟩
      have hrefl_ang : interiorAngle (geodesicReflection 1 P₀) (geodesicReflection 1 M₀)
          (geodesicReflection 1 (orthoInter hcα₀)) = interiorAngle P₀ M₀ (orthoInter hcα₀) := by
        simpa only [extGeodesicReflection_inl, vertexAngle_inl_inl_inl] using
          vertexAngle_extGeodesicReflection 1 (Sum.inl_injective.ne hP₀M₀_ne)
            (Sum.inl_injective.ne hL₀.ne_sp.symm)
      rw [← hg₀P, ← hg₀M, ← hS_refl, ← hP₀_fix, ← hM₀_fix,
        interiorAngle_smul g₀ ((geodesicReflection 1).injective.ne hP₀M₀_ne)
          ((geodesicReflection 1).injective.ne hL₀.ne_sp.symm), hrefl_ang, hang_P₀]
  obtain ⟨hquad, hang_eq⟩ := hquad_ang
  have hcosh_ST : Real.cosh (dist (orthoInter hcα) (orthoInter hmα)) =
      Real.sin φ * Real.cosh d₁ := by
    rw [dist_comm, ← sin_interiorAngle_mul_cosh_eq_cosh hquad, hang_eq]
  refine ⟨hquad, hang_eq, hcosh_ST, ?_⟩
  rw [translationLength_geodesicReflectionComp_eq_two_mul_dist hu,
    mul_div_cancel_left₀ _ two_ne_zero, hcosh_ST]

/-- **Symmetric teardrop / right-angled pentagon half-translation law**:
given `P, Q₁, Q₂ : ℍ` with `0 < interiorAngle P Q₁ Q₂ < π`, an angle bisector `c` at `P`
(`geodesicLine c 0 = P`), `ℓ > 0`, and midpoint perpendiculars `r₁, r₂` at `ℓ / 2` along
`geodesicBetween P Q₁` and `geodesicBetween P Q₂` with `hu : AreUltraparallel c r₂`, the half
translation length along the common perpendicular `commonPerpendicular hu` satisfies
`sin (interiorAngle P Q₁ Q₂ / 2) * cosh (ℓ / 2) =
  cosh (dist (orthoInter hor₁) (orthoInter hr₂α) / 2) =
  cosh (translationLength (geodesicReflectionComp r₁ c) / 2) > 1`. -/
theorem sin_half_interiorAngle_mul_cosh_half_eq_cosh_half_translationLength
    {P Q₁ Q₂ : ℍ} (hθ0 : 0 < interiorAngle P Q₁ Q₂) (hθπ : interiorAngle P Q₁ Q₂ < π)
    {c r₁ r₂ : PSL(2, ℝ)} (hc0 : geodesicLine c 0 = P) (hc : IsAngleBisectorAt c P Q₁ Q₂)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ho₁ : AreOrthogonal r₁ (geodesicBetween P Q₁))
    (ho₂ : AreOrthogonal r₂ (geodesicBetween P Q₂))
    (hf₁ : orthoInter ho₁ = geodesicLine (geodesicBetween P Q₁) (ℓ / 2))
    (hf₂ : orthoInter ho₂ = geodesicLine (geodesicBetween P Q₂) (ℓ / 2))
    (hu : AreUltraparallel c r₂) :
    ∃ (hor₁ : AreOrthogonal r₁ (commonPerpendicular hu)),
      let hr₂α := (areOrthogonal_commonPerpendicular_right hu).symm
      1 < Real.sin (interiorAngle P Q₁ Q₂ / 2) * Real.cosh (ℓ / 2) ∧
        Real.sin (interiorAngle P Q₁ Q₂ / 2) * Real.cosh (ℓ / 2) =
          Real.cosh (dist (orthoInter hor₁) (orthoInter hr₂α) / 2) ∧
        Real.sin (interiorAngle P Q₁ Q₂ / 2) * Real.cosh (ℓ / 2) =
          Real.cosh (translationLength (geodesicReflectionComp r₁ c) / 2) := by
  obtain ⟨c', -, hc'0, -, hc'_range, hc'_ang⟩ := hc.exists_oriented_eq_or_mul_pslS hc0 hθπ
  obtain ⟨hor₁, -, -, -, -, -, -, htl_rc, -, -⟩ :=
    hc.commonPerpendicular_three_lines ho₁ ho₂ hf₁ hf₂ hu
  have hcomm := (hc.geodesicReflectionComp_perp_eq ho₁ ho₂ hf₁ hf₂).1
  set γ₂ := geodesicBetween P Q₂; set M₂ : ℍ := geodesicLine γ₂ (ℓ / 2)
  have hhalf_pos : 0 < ℓ / 2 := div_pos hℓ zero_lt_two
  have hγ₂0 : geodesicLine γ₂ 0 = P := geodesicLine_geodesicBetween_zero P Q₂
  have hPM₂_dist : dist P M₂ = ℓ / 2 := by
    have h1 := dist_geodesicLine γ₂ 0 (ℓ / 2)
    rwa [hγ₂0, zero_sub, abs_neg, abs_of_pos hhalf_pos] at h1
  have hPM₂_ne : P ≠ M₂ := dist_pos.mp (hPM₂_dist.symm ▸ hhalf_pos)
  have hbet_M₂ : geodesicBetween P M₂ = γ₂ := by
    have h1 := geodesicBetween_geodesicLine_of_lt γ₂ hhalf_pos
    rwa [hγ₂0, dilation_zero, QuotientGroup.mk_one, mul_one] at h1
  have ho₂' : AreOrthogonal r₂ (geodesicBetween P M₂) := hbet_M₂.symm ▸ ho₂
  have hf₂' : orthoInter ho₂' = M₂ :=
    (orthoInter_eq_of_range_eq rfl (by rw [hbet_M₂]) ho₂' ho₂).trans hf₂
  have hang_M₂ : interiorAngle P M₂ (geodesicLine c' 1) = interiorAngle P Q₁ Q₂ / 2 := by
    rw [interiorAngle_def, hbet_M₂, ← interiorAngle_def, interiorAngle_comm,
      (hc'_ang zero_lt_one).2]
  have hφ0 : 0 < interiorAngle P M₂ (geodesicLine c' 1) := by rw [hang_M₂]; linarith
  have hφ2 : interiorAngle P M₂ (geodesicLine c' 1) < π / 2 := by rw [hang_M₂]; linarith
  have hu' : AreUltraparallel c' r₂ := (areUltraparallel_of_range_eq hc'_range.symm rfl).mp hu
  obtain ⟨-, -, -, hcosh_tl'⟩ :=
    isLambertQuad_of_acute_ray_ultraparallel hPM₂_ne ho₂' hf₂' hc'0 zero_lt_one hφ0 hφ2 hu'
  have hgt : 1 < Real.sin (interiorAngle P Q₁ Q₂ / 2) * Real.cosh (ℓ / 2) := by
    rw [← hang_M₂, ← hPM₂_dist]
    exact (areUltraparallel_iff_one_lt_sin_mul_cosh hPM₂_ne ho₂' hf₂' hc'0 zero_lt_one
      hφ0 hφ2).mp hu'
  have htl_r₁c : translationLength (geodesicReflectionComp r₁ c) =
      translationLength (geodesicReflectionComp r₂ c) := by
    rw [hcomm, ← geodesicReflectionComp_inv r₂ c, translationLength_inv]
  rw [geodesicReflectionComp_eq_of_range_eq rfl hc'_range, hang_M₂, hPM₂_dist] at hcosh_tl'
  exact ⟨hor₁, hgt, by rw [← htl_rc, hcosh_tl'], by rw [htl_r₁c, hcosh_tl']⟩

/-- Concrete non-ultraparallel acute-ray witness (`sin φ * cosh (dist P M) ≤ 1`). -/
theorem exists_acute_ray_not_ultraparallel :
    ∃ (P M : ℍ) (c m : PSL(2, ℝ)) (ho : AreOrthogonal m (geodesicBetween P M)),
      P ≠ M ∧ orthoInter ho = M ∧ geodesicLine c 0 = P ∧
      0 < interiorAngle P M (geodesicLine c 1) ∧ interiorAngle P M (geodesicLine c 1) < π / 2 ∧
      Real.sin (interiorAngle P M (geodesicLine c 1)) * Real.cosh (dist P M) ≤ 1 ∧
      ¬ AreUltraparallel c m := by
  have hd₁ : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hφ0 : 0 < π / 6 := div_pos Real.pi_pos (by norm_num)
  have hφ2 : π / 6 < π / 2 := by linarith [Real.pi_pos]
  obtain ⟨hd, hPM, -, ho, hfoot, hcP, hang⟩ := model_acute_ray_data hd₁ hφ0 hφ2
  refine ⟨_, _, _, _, ho, hPM, hfoot, hcP, by rwa [hang], by rwa [hang], ?_, fun hu ↦ ?_⟩
  · rw [hang, hd, Real.sin_pi_div_six, Real.cosh_eq, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]; norm_num
  · have hgt := (areUltraparallel_iff_one_lt_sin_mul_cosh hPM ho hfoot hcP zero_lt_one
      (by rwa [hang]) (by rwa [hang])).mp hu
    rw [hang, hd, Real.sin_pi_div_six, Real.cosh_eq, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)] at hgt; norm_num at hgt

end LambertTrigonometry
end TauCeti.UpperHalfPlane

namespace UpperHalfPlane

open TauCeti (pslS)
open TauCeti.UpperHalfPlane
open Matrix.SpecialLinearGroup (dilation rotation)

/-- Concrete positive and negative witnesses for `UpperHalfPlane.IsLambertQuad` on `ℍ`. -/
theorem exists_isLambertQuad_and_not :
    ∃ P Q R S S' : ℍ, P ≠ Q ∧ Q ≠ R ∧ R ≠ S ∧ S ≠ P ∧ R ≠ S' ∧
      IsLambertQuad P Q R S ∧ ¬ IsLambertQuad P Q R S' := by
  have hd₁ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hφ0 : 0 < π / 3 := div_pos Real.pi_pos (by norm_num)
  have hφ2 : π / 3 < π / 2 := by linarith [Real.pi_pos]
  obtain ⟨hd, hPQ, -, ho, hfoot, hcP, hang⟩ := model_acute_ray_data hd₁ hφ0 hφ2
  have hu : AreUltraparallel
      ((dilation (Real.log 3) : SL(2, ℝ)) * pslS * (rotation ((π / 3) / 2) : SL(2, ℝ)) : PSL(2, ℝ))
      (rotation (π / 4) : SL(2, ℝ)) := by
    refine (areUltraparallel_iff_one_lt_sin_mul_cosh hPQ ho hfoot hcP zero_lt_one
      (by rwa [hang]) (by rwa [hang])).mpr ?_
    rw [hang, hd, Real.sin_pi_div_three, Real.cosh_eq, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    have hs3 : 6 / 5 < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  obtain ⟨hquad, -, -, -⟩ := isLambertQuad_of_acute_ray_ultraparallel hPQ ho hfoot hcP
    zero_lt_one (by rwa [hang]) (by rwa [hang]) hu
  exact ⟨_, _, _, _, _, hquad.ne_pq, hquad.ne_qr, hquad.ne_rs, hquad.ne_sp,
    hquad.ne_qr.symm, hquad, fun hbad ↦ hbad.ne_qs rfl⟩

private lemma sameOpenSide_geodesicBetween_iff_sameSide {A B : ℍ} (hAB : A ≠ B) (z w : ℍ) :
    SameOpenSide (geodesicBetween A B) z w ↔
      BirkhoffGeometry.SameSide BirkhoffGeometry.poincarePlaneLines dist
        (BirkhoffGeometry.lineThrough BirkhoffGeometry.poincarePlaneLines A B) z w := by
  have hl_mem : Set.range (geodesicLine (geodesicBetween A B)) ∈
      BirkhoffGeometry.poincarePlaneLines := by
    rw [BirkhoffGeometry.poincarePlaneLines_eq_range_geodesicLine]; exact ⟨_, rfl⟩
  have hline : BirkhoffGeometry.lineThrough BirkhoffGeometry.poincarePlaneLines A B =
      Set.range (geodesicLine (geodesicBetween A B)) :=
    (BirkhoffGeometry.eq_lineThrough_of_mem BirkhoffGeometry.isIncidenceGeometry_poincarePlaneLines
      hAB hl_mem (mem_range_geodesicLine_geodesicBetween_left A B)
      (mem_range_geodesicLine_geodesicBetween_right A B)).symm
  rw [hline]
  by_cases hre : A.re = B.re
  · have hvert : Set.range (geodesicLine (UpperHalfPlane.toPoint A)) =
        BirkhoffGeometry.poincareVerticalLine A.re := by
      ext u
      rw [mem_range_geodesicLine_iff, UpperHalfPlane.re_toPoint_inv_smul, div_eq_zero_iff,
        sub_eq_zero, BirkhoffGeometry.mem_poincareVerticalLine_iff]
      simp [A.im_pos.ne']
    have hss := (BirkhoffGeometry.isHalfPlanePairFor_poincareVerticalLine A.re).sameSide_iff
      BirkhoffGeometry.isDistanceFunction_upperHalfPlaneDist (p := z) (q := w)
    rcases lt_trichotomy A.im B.im with hlt | heq | hgt
    · have hgb := geodesicBetween_eq_toPoint_of_re_eq hre hlt
      rw [hgb, hvert, hss, sameOpenSide_iff, mem_leftHalfPlane_iff, mem_leftHalfPlane_iff,
        mem_rightHalfPlane_iff, mem_rightHalfPlane_iff, UpperHalfPlane.re_toPoint_inv_smul,
        UpperHalfPlane.re_toPoint_inv_smul]
      have hpos : ∀ u : ℍ, 0 < (u.re - A.re) / A.im ↔ A.re < u.re :=
        fun u ↦ (div_pos_iff_of_pos_right A.im_pos).trans sub_pos
      have hneg : ∀ u : ℍ, (u.re - A.re) / A.im < 0 ↔ u.re < A.re := fun u ↦ by
        rw [div_neg_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨_, h0⟩ ↦ absurd h0 A.im_pos.not_gt) (sub_neg.mp ∘ And.left),
          fun h ↦ Or.inr ⟨sub_neg.mpr h, A.im_pos⟩⟩
      simp only [hpos, hneg, Set.mem_ofPred_eq, or_comm]
    · exact absurd (UpperHalfPlane.ext_re_im hre heq) hAB
    · have hgb := geodesicBetween_eq_toPoint_of_re_eq hre.symm hgt
      rw [sameOpenSide_geodesicBetween_swap hAB.symm, range_geodesicLine_geodesicBetween_swap,
        hgb, sameOpenSide_iff]
      have hvertB : Set.range (geodesicLine (UpperHalfPlane.toPoint B)) =
          BirkhoffGeometry.poincareVerticalLine A.re := by
        rw [hre]; ext u
        rw [mem_range_geodesicLine_iff, UpperHalfPlane.re_toPoint_inv_smul, div_eq_zero_iff,
          sub_eq_zero, BirkhoffGeometry.mem_poincareVerticalLine_iff]
        simp [B.im_pos.ne']
      rw [hvertB, hss, mem_leftHalfPlane_iff, mem_leftHalfPlane_iff, mem_rightHalfPlane_iff,
        mem_rightHalfPlane_iff, UpperHalfPlane.re_toPoint_inv_smul,
        UpperHalfPlane.re_toPoint_inv_smul, ← hre]
      have hpos : ∀ u : ℍ, 0 < (u.re - A.re) / B.im ↔ A.re < u.re :=
        fun u ↦ (div_pos_iff_of_pos_right B.im_pos).trans sub_pos
      have hneg : ∀ u : ℍ, (u.re - A.re) / B.im < 0 ↔ u.re < A.re := fun u ↦ by
        rw [div_neg_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨_, h0⟩ ↦ absurd h0 B.im_pos.not_gt) (sub_neg.mp ∘ And.left),
          fun h ↦ Or.inr ⟨sub_neg.mpr h, B.im_pos⟩⟩
      simp only [hpos, hneg, Set.mem_ofPred_eq, or_comm]
  · set c := UpperHalfPlane.circleCenter A B
    have hnormSq : ∀ u : ℍ, Complex.normSq ((u : ℂ) - c) = (u.re - c) ^ 2 + u.im ^ 2 := fun u ↦ by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
        UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
    have hr2_pos : 0 < Complex.normSq ((A : ℂ) - c) := by
      rw [hnormSq]; nlinarith [sq_nonneg (A.re - c), sq_pos_of_pos A.im_pos]
    set r := Real.sqrt (Complex.normSq ((A : ℂ) - c))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
    have hr_sq : r ^ 2 = Complex.normSq ((A : ℂ) - c) := Real.sq_sqrt hr2_pos.le
    have hsemi : Set.range (geodesicLine (geodesicBetween A B)) =
        BirkhoffGeometry.poincareSemicircle c r := by
      ext u
      rw [mem_range_geodesicLine_geodesicBetween_iff_of_re_ne hre, hnormSq u, ← hr_sq,
        BirkhoffGeometry.mem_poincareSemicircle_iff]
    have hss := (BirkhoffGeometry.isHalfPlanePairFor_poincareSemicircle c hr_pos).sameSide_iff
      BirkhoffGeometry.isDistanceFunction_upperHalfPlaneDist (p := z) (q := w)
    rw [hsemi, hss, sameOpenSide_iff]
    rcases lt_or_gt_of_ne hre with hlt | hgt
    · have hl : ∀ u : ℍ, u ∈ leftHalfPlane (geodesicBetween A B) ↔
          r ^ 2 < (u.re - c) ^ 2 + u.im ^ 2 := fun u ↦ by
        rw [mem_leftHalfPlane_geodesicBetween_iff_of_re_ne hre, hr_sq, hnormSq u]
        exact ⟨fun h ↦ sub_pos.mp (pos_of_mul_neg_right h (sub_neg.mpr hlt).le),
          fun h ↦ mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr h)⟩
      have hr' : ∀ u : ℍ, u ∈ rightHalfPlane (geodesicBetween A B) ↔
          (u.re - c) ^ 2 + u.im ^ 2 < r ^ 2 := fun u ↦ by
        rw [mem_rightHalfPlane_geodesicBetween_iff_of_re_lt hlt, hr_sq, hnormSq u]
      simp only [hl, hr', Set.mem_ofPred_eq]
    · have hl : ∀ u : ℍ, u ∈ leftHalfPlane (geodesicBetween A B) ↔
          (u.re - c) ^ 2 + u.im ^ 2 < r ^ 2 := fun u ↦ by
        rw [mem_leftHalfPlane_geodesicBetween_iff_of_re_ne hre, hr_sq, hnormSq u]
        exact ⟨fun h ↦ sub_neg.mp (neg_of_mul_neg_right h (sub_pos.mpr hgt).le),
          fun h ↦ mul_neg_of_pos_of_neg (sub_pos.mpr hgt) (sub_neg.mpr h)⟩
      have hr' : ∀ u : ℍ, u ∈ rightHalfPlane (geodesicBetween A B) ↔
          r ^ 2 < (u.re - c) ^ 2 + u.im ^ 2 := fun u ↦ by
        rw [mem_rightHalfPlane_geodesicBetween_iff_of_lt_re hgt, hr_sq, hnormSq u]
      simp only [hl, hr', Set.mem_ofPred_eq, or_comm]

/-- Equivalence between `UpperHalfPlane.IsLambertQuad P Q R S` (acute vertex `P`, right angles at
`Q, R, S`) and `BirkhoffGeometry.IsLambertQuad` on the neutral geometry of `UpperHalfPlane`. -/
theorem isLambertQuad_iff_birkhoff (P Q R S : ℍ) :
    IsLambertQuad P Q R S ↔
      BirkhoffGeometry.IsLambertQuad BirkhoffGeometry.poincarePlaneLines dist
        BirkhoffGeometry.poincarePlaneAngle Q R S P := by
  rw [isLambertQuad_iff, BirkhoffGeometry.isLambertQuad_iff]
  refine and_congr_right fun hQR ↦ and_congr_right fun hRS ↦ ?_
  rw [sameOpenSide_geodesicBetween_iff_sameSide hQR P S,
    sameOpenSide_geodesicBetween_iff_sameSide hRS P Q]
  simp only [BirkhoffGeometry.poincarePlaneAngle_apply, interiorAngle_comm S P R]

end UpperHalfPlane

namespace BirkhoffGeometry

/-- All six hyperbolic Lambert quadrilateral trigonometric identities hold verbatim for every
Lambert quadrilateral `(Q, R, S, P)` in the Lorentzian hyperboloid plane `hyperboloidPlaneLines`. -/
theorem hyperboloid_lambertQuad_trigonometry
    {Q R S P : TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))}
    (h : IsLambertQuad hyperboloidPlaneLines TauCeti.Hyperboloid.hyperboloidDist
      hyperboloidPlaneAngle Q R S P) :
    let a := TauCeti.Hyperboloid.hyperboloidDist P Q
    let b := TauCeti.Hyperboloid.hyperboloidDist Q R
    let c := TauCeti.Hyperboloid.hyperboloidDist R S
    let d := TauCeti.Hyperboloid.hyperboloidDist S P
    let φ := hyperboloidPlaneAngle Q P S
    (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d) ∧
      (0 < φ ∧ φ < π / 2 ∧ c < a ∧ b < d) ∧
      Real.sin φ * Real.cosh a = Real.cosh c ∧
      Real.sin φ * Real.cosh d = Real.cosh b ∧
      Real.cos φ = Real.sinh b * Real.sinh c ∧
      Real.cos φ = Real.tanh a * Real.tanh d ∧
      Real.sinh d = Real.sinh b * Real.cosh a ∧
      Real.sinh a = Real.sinh c * Real.cosh d ∧
      1 < Real.sin φ * Real.cosh a ∧ 1 < Real.sin φ * Real.cosh d := by
  obtain ⟨P', rfl⟩ := upperHalfPlaneToHyperboloid.surjective P
  obtain ⟨Q', rfl⟩ := upperHalfPlaneToHyperboloid.surjective Q
  obtain ⟨R', rfl⟩ := upperHalfPlaneToHyperboloid.surjective R
  obtain ⟨S', rfl⟩ := upperHalfPlaneToHyperboloid.surjective S
  have hcomap : IsLambertQuad poincarePlaneLines dist
      (comapAngle upperHalfPlaneToHyperboloid hyperboloidPlaneAngle) Q' R' S' P' := by
    rw [poincarePlaneLines_eq_comapLines, ← comapDist_upperHalfPlaneToHyperboloid]
    exact (isLambertQuad_comap upperHalfPlaneToHyperboloid hyperboloidPlaneLines
      TauCeti.Hyperboloid.hyperboloidDist hyperboloidPlaneAngle Q' R' S' P').mpr h
  obtain ⟨hQR, hRS, hssQR, hssRS, hQ, hR, hS⟩ := isLambertQuad_iff.mp hcomap
  have hQP : Q' ≠ P' := fun heq ↦
    (sameSide_iff.mp hssQR).1 (heq ▸ mem_lineThrough_left poincarePlaneLines Q' R')
  have hSP : S' ≠ P' := fun heq ↦
    (sameSide_iff.mp hssRS).1 (heq ▸ mem_lineThrough_right poincarePlaneLines R' S')
  have hUHP : UpperHalfPlane.IsLambertQuad P' Q' R' S' := by
    rw [UpperHalfPlane.isLambertQuad_iff_birkhoff, isLambertQuad_iff]
    refine ⟨hQR, hRS, hssQR, hssRS, ?_, ?_, ?_⟩
    · rw [poincarePlaneAngle_eq_hyperboloidPlaneAngle hQP hQR]; exact hQ
    · rw [poincarePlaneAngle_eq_hyperboloidPlaneAngle hQR.symm hRS]; exact hR
    · rw [poincarePlaneAngle_eq_hyperboloidPlaneAngle hRS.symm hSP]; exact hS
  have htrig := TauCeti.UpperHalfPlane.lambertQuad_trigonometry hUHP
  have hang : hyperboloidPlaneAngle (upperHalfPlaneToHyperboloid Q')
      (upperHalfPlaneToHyperboloid P') (upperHalfPlaneToHyperboloid S') =
      UpperHalfPlane.interiorAngle P' Q' S' := by
    rw [← poincarePlaneAngle_eq_hyperboloidPlaneAngle hQP.symm hSP.symm, poincarePlaneAngle_apply]
  simpa only [hyperboloidDist_upperHalfPlaneToHyperboloid, hang] using htrig

end BirkhoffGeometry
