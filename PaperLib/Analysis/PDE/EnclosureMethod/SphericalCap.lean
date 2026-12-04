/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Enclosing Geometry, Interior Touching Balls, and Spherical-Cap Coordinates

Enclosing-ball geometry, concentric shell distance, interior touching balls, right-handed
orthonormal frames on $\mathbb{R}^3$, and the spherical-cap coordinate functions
$(\cos\theta(r), \sin\theta(r), \rho_{\mathrm{cap}}(r), \Upsilon(r, s, \phi))$ together with
their continuity and algebraic lower bounds. The three-dimensional Lebesgue change-of-variables
formula and cap integral evaluations live in
`PaperLib.Analysis.PDE.EnclosureMethod.SphericalCapIntegral`.

## Main declarations
* `PaperLib.EnclosureMethod.enclosingRadius`, `PaperLib.EnclosureMethod.enclosingRadius_def`,
  `PaperLib.EnclosureMethod.enclosingRadius_nonneg`,
  `PaperLib.EnclosureMethod.norm_sub_le_enclosingRadius`,
  `PaperLib.EnclosureMethod.enclosingRadius_le`,
  `PaperLib.EnclosureMethod.enclosingRadius_lt_of_subset_ball`,
  `PaperLib.EnclosureMethod.enclosingRadius_mono`,
  `PaperLib.EnclosureMethod.sInf_dist_shell_eq_sub_norm`
* `PaperLib.EnclosureMethod.touchingBallCenter`,
  `PaperLib.EnclosureMethod.IsInteriorTouchingBall`,
  `PaperLib.EnclosureMethod.touchingBallCenter_def`,
  `PaperLib.EnclosureMethod.isInteriorTouchingBall_iff`,
  `PaperLib.EnclosureMethod.touchingBallCenter_sub_eq`,
  `PaperLib.EnclosureMethod.norm_touchingBallCenter_sub`,
  `PaperLib.EnclosureMethod.touchingBall_subset_ball`,
  `PaperLib.EnclosureMethod.IsInteriorTouchingBall.mono_radius`,
  `PaperLib.EnclosureMethod.exists_isInteriorTouchingBall`,
  `PaperLib.EnclosureMethod.not_isInteriorTouchingBall_of_nonpos`
* `PaperLib.EnclosureMethod.IsOrthonormalRightHandedFrame`,
  `PaperLib.EnclosureMethod.isOrthonormalRightHandedFrame_iff`,
  `PaperLib.EnclosureMethod.exists_isOrthonormalRightHandedFrame`,
  `PaperLib.EnclosureMethod.not_isOrthonormalRightHandedFrame_neg`,
  `PaperLib.EnclosureMethod.exists_not_isOrthonormalRightHandedFrame`,
  `PaperLib.EnclosureMethod.norm_sq_linear_comb`,
  `PaperLib.EnclosureMethod.norm_sq_crossProduct3D_decomp`,
  `PaperLib.EnclosureMethod.pos_norm_sq_crossProduct3D_add_of_ne_zero`
* `PaperLib.EnclosureMethod.sphericalCapCos`, `PaperLib.EnclosureMethod.sphericalCapSin`,
  `PaperLib.EnclosureMethod.sphericalCapRadius`, `PaperLib.EnclosureMethod.sphericalCapMap`,
  `PaperLib.EnclosureMethod.sphericalCapCos_def`, `PaperLib.EnclosureMethod.sphericalCapSin_def`,
  `PaperLib.EnclosureMethod.sphericalCapRadius_def`,
  `PaperLib.EnclosureMethod.sphericalCapMap_def`,
  `PaperLib.EnclosureMethod.exists_sphericalCapThickness`,
  `PaperLib.EnclosureMethod.sphericalCapCos_pos`,
  `PaperLib.EnclosureMethod.sphericalCapCos_lt_one`,
  `PaperLib.EnclosureMethod.sphericalCapSin_pos`,
  `PaperLib.EnclosureMethod.sphericalCapRadius_pos`,
  `PaperLib.EnclosureMethod.sphericalCapRadius_lt`,
  `PaperLib.EnclosureMethod.continuousOn_sphericalCapCos`,
  `PaperLib.EnclosureMethod.continuousOn_sphericalCapRadius`,
  `PaperLib.EnclosureMethod.one_sub_sphericalCapCos_eq`,
  `PaperLib.EnclosureMethod.one_sub_sphericalCapCos_ge`,
  `PaperLib.EnclosureMethod.cubic_cap_factor_eq`,
  `PaperLib.EnclosureMethod.cubic_cap_factor_ge`

## References
* V. Isakov, *Inverse Problems for Partial Differential Equations*, Springer, 1998.
  DOI: `10.1007/978-1-4899-0030-2`.
* M. Ikehata, *Reconstruction of the support function for inclusion from boundary measurements*,
  Journal of Inverse and Ill-Posed Problems 8 (2000), no. 4, 367–378.
  DOI: `10.1515/jiip.2000.8.4.367`.
* M. Ikehata and T. Ohe, *A numerical method for finding the convex hull of polygonal cavities
  using the enclosure method*, Inverse Problems 18 (2002), no. 1, 111–124.
  DOI: `10.1088/0266-5611/18/1/308`.
* M. Ikehata, *Inverse scattering problems and the enclosure method*, Inverse Problems 20 (2004),
  no. 2, 533–551. DOI: `10.1088/0266-5611/20/2/014`.
-/

public section
noncomputable section

namespace PaperLib.EnclosureMethod

open EuclideanSpace Metric PaperLib.PDE Real Set TauCeti.PDE
open scoped RealInnerProductSpace Topology

/-! ### 1. Enclosing radius and concentric shell distance -/

section EnclosingRadius

/-- Enclosing radius $R_D(p) = \sup \{ \|x - p\| \mid x \in D \}$ of $D \subseteq \mathbb{R}^3$
relative to a probing point $p \in \mathbb{R}^3$. -/
def enclosingRadius (p : EuclideanSpace ℝ (Fin 3)) (D : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  sSup ((fun x ↦ ‖x - p‖) '' D)

/-- Definitional unfolding of `enclosingRadius`. -/
lemma enclosingRadius_def (p : EuclideanSpace ℝ (Fin 3)) (D : Set (EuclideanSpace ℝ (Fin 3))) :
    enclosingRadius p D = sSup ((fun x ↦ ‖x - p‖) '' D) := by rfl

/-- The enclosing radius of any subset is nonnegative. -/
lemma enclosingRadius_nonneg (p : EuclideanSpace ℝ (Fin 3)) (D : Set (EuclideanSpace ℝ (Fin 3))) :
    0 ≤ enclosingRadius p D :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _

/-- Every point of a bounded set lies within its enclosing radius from $p$. -/
lemma norm_sub_le_enclosingRadius {p x : EuclideanSpace ℝ (Fin 3)}
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : Bornology.IsBounded D) (hx : x ∈ D) :
    ‖x - p‖ ≤ enclosingRadius p D := by
  obtain ⟨R, hR⟩ := hD.subset_closedBall p
  refine le_csSup ⟨R, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  simpa [mem_closedBall, dist_eq_norm] using hR hy

/-- If every point of $D$ satisfies $\|x - p\| \le R$ with $0 \le R$, then $R_D(p) \le R$. -/
lemma enclosingRadius_le {p : EuclideanSpace ℝ (Fin 3)} {D : Set (EuclideanSpace ℝ (Fin 3))}
    {R : ℝ} (hR : 0 ≤ R) (hD : ∀ x ∈ D, ‖x - p‖ ≤ R) :
    enclosingRadius p D ≤ R := by
  refine Real.sSup_le ?_ hR
  rintro _ ⟨x, hx, rfl⟩
  exact hD x hx

/-- If the closure of $D$ is compact and contained in $B_{R_1}(p)$ with $0 < R_1$, then
$R_D(p) < R_1$. -/
lemma enclosingRadius_lt_of_subset_ball {p : EuclideanSpace ℝ (Fin 3)}
    {D : Set (EuclideanSpace ℝ (Fin 3))} {R₁ : ℝ} (hR₁ : 0 < R₁)
    (hcomp : IsCompact (closure D)) (hsub : closure D ⊆ Metric.ball p R₁) :
    enclosingRadius p D < R₁ := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · simpa [enclosingRadius] using hR₁
  · have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - p‖) (closure D) :=
      (continuous_id.sub continuous_const).norm.continuousOn
    obtain ⟨x₀, hx₀, hmax⟩ := hcomp.exists_isMaxOn (hne.mono subset_closure) hcont
    exact lt_of_le_of_lt (enclosingRadius_le (norm_nonneg _) fun _ hx ↦ hmax (subset_closure hx))
      (by simpa [mem_ball, dist_eq_norm] using hsub hx₀)

/-- Monotonicity of enclosing radius with respect to set inclusion of bounded subsets. -/
lemma enclosingRadius_mono {p : EuclideanSpace ℝ (Fin 3)}
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin 3))} (hsub : D₁ ⊆ D₂) (hD₂ : Bornology.IsBounded D₂) :
    enclosingRadius p D₁ ≤ enclosingRadius p D₂ :=
  enclosingRadius_le (enclosingRadius_nonneg p D₂) fun _ hx ↦
    norm_sub_le_enclosingRadius hD₂ (hsub hx)

/-- Exact distance from a point $x \in B_{R_1}(p)$ to the concentric shell
$B_{R_2}(p) \setminus B_{R_1}(p)$ equals $R_1 - \|x - p\|$. -/
theorem sInf_dist_shell_eq_sub_norm {p x : EuclideanSpace ℝ (Fin 3)} {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hx : ‖x - p‖ < R₁) :
    sInf ((fun y ↦ ‖x - y‖) '' (Metric.ball p R₂ \ Metric.ball p R₁)) = R₁ - ‖x - p‖ := by
  set S := (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖) '' (Metric.ball p R₂ \ Metric.ball p R₁)
  have hlb : ∀ d ∈ S, R₁ - ‖x - p‖ ≤ d := by
    rintro _ ⟨y, ⟨_, hy₁⟩, rfl⟩
    have hyR₁ : R₁ ≤ ‖y - p‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hy₁
    have htri : ‖y - p‖ ≤ ‖x - p‖ + ‖x - y‖ := by
      calc ‖y - p‖ = ‖(x - p) - (x - y)‖ := by abel_nf
        _ ≤ ‖x - p‖ + ‖x - y‖ := norm_sub_le _ _
    linarith
  have hmem_ray : ∀ {u : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ}, ‖u‖ = 1 → R₁ ≤ ρ → ρ < R₂ →
      p + ρ • u ∈ Metric.ball p R₂ \ Metric.ball p R₁ := fun {u ρ} hu h1 h2 ↦ by
    refine ⟨?_, ?_⟩
    · simp [mem_ball, dist_eq_norm, norm_smul, hu, abs_of_pos (lt_of_lt_of_le hR₁ h1), h2]
    · simp [mem_ball, dist_eq_norm, norm_smul, hu, abs_of_pos (lt_of_lt_of_le hR₁ h1), h1]
  have hne : S.Nonempty :=
    ⟨_, p + R₁ • EuclideanSpace.single 0 1, hmem_ray (by simp) le_rfl hR₁₂, rfl⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_csInf hne hlb)
  set t := min (ε / 2) ((R₂ - R₁) / 2)
  have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
  have ht_lt : R₁ + t < R₂ := by linarith [min_le_right (ε / 2) ((R₂ - R₁) / 2)]
  have ht_le : t ≤ ε / 2 := min_le_left _ _
  by_cases hxp : x = p
  · let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have hu : ‖u‖ = 1 := by simp [u]
    have hle : sInf S ≤ ‖x - (p + (R₁ + t) • u)‖ :=
      csInf_le ⟨R₁ - ‖x - p‖, hlb⟩ ⟨_, hmem_ray hu (by linarith) ht_lt, rfl⟩
    have hxy : ‖x - (p + (R₁ + t) • u)‖ = R₁ + t := by
      rw [hxp, show p - (p + (R₁ + t) • u) = -((R₁ + t) • u) by abel, norm_neg, norm_smul, hu,
        mul_one, Real.norm_of_nonneg (by linarith)]
    rw [hxp, sub_self, norm_zero, sub_zero]; linarith
  · have hnorm_pos : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
    let u : EuclideanSpace ℝ (Fin 3) := ‖x - p‖⁻¹ • (x - p)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hle : sInf S ≤ ‖x - (p + (R₁ + t) • u)‖ :=
      csInf_le ⟨R₁ - ‖x - p‖, hlb⟩ ⟨_, hmem_ray hu (by linarith) ht_lt, rfl⟩
    have hxy_eq : x - (p + (R₁ + t) • u) = (‖x - p‖ - (R₁ + t)) • u := by
      rw [sub_smul]; simp only [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]; abel
    have hxy : ‖x - (p + (R₁ + t) • u)‖ = R₁ + t - ‖x - p‖ := by
      rw [hxy_eq, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
    linarith

end EnclosingRadius

/-! ### 2. Interior touching balls -/

section TouchingBall

/-- Center $q - \frac{\delta}{R}(q - p)$ of an interior touching ball of radius $\delta$ tangent
at $q$ inside the sphere of radius $R$ about $p$. -/
def touchingBallCenter (p q : EuclideanSpace ℝ (Fin 3)) (R δ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  q - (δ / R) • (q - p)

/-- Definitional unfolding of `touchingBallCenter`. -/
lemma touchingBallCenter_def (p q : EuclideanSpace ℝ (Fin 3)) (R δ : ℝ) :
    touchingBallCenter p q R δ = q - (δ / R) • (q - p) := by rfl

/-- Predicate stating that $q \in \mathbb{R}^3$ and $\delta > 0$ define an interior touching ball
for $D$ relative to the probing point $p$: $0 < \delta < R_D(p)$, $\|q - p\| = R_D(p)$, and
$B_\delta(c_{\mathrm{tb}}(p, q, R_D(p), \delta)) \subseteq D$. -/
def IsInteriorTouchingBall (p : EuclideanSpace ℝ (Fin 3)) (D : Set (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanSpace ℝ (Fin 3)) (δ : ℝ) : Prop :=
  0 < δ ∧ δ < enclosingRadius p D ∧ ‖q - p‖ = enclosingRadius p D ∧
    Metric.ball (touchingBallCenter p q (enclosingRadius p D) δ) δ ⊆ D

/-- Definitional characterization of `IsInteriorTouchingBall`. -/
@[grind =]
lemma isInteriorTouchingBall_iff {p q : EuclideanSpace ℝ (Fin 3)}
    {D : Set (EuclideanSpace ℝ (Fin 3))} {δ : ℝ} :
    IsInteriorTouchingBall p D q δ ↔
      0 < δ ∧ δ < enclosingRadius p D ∧ ‖q - p‖ = enclosingRadius p D ∧
        Metric.ball (touchingBallCenter p q (enclosingRadius p D) δ) δ ⊆ D :=
  Iff.rfl

/-- Offset of the touching ball center from the probing point $p$. -/
lemma touchingBallCenter_sub_eq {p q : EuclideanSpace ℝ (Fin 3)} {R δ : ℝ} (hR : R ≠ 0) :
    touchingBallCenter p q R δ - p = ((R - δ) / R) • (q - p) := by
  rw [touchingBallCenter_def, show ((R - δ) / R : ℝ) = 1 - δ / R by field_simp, sub_smul,
    one_smul]
  abel

/-- Distance from the probing point $p$ to the touching ball center equals $R - \delta$. -/
lemma norm_touchingBallCenter_sub {p q : EuclideanSpace ℝ (Fin 3)} {R δ : ℝ}
    (hδR : δ ≤ R) (hR : 0 < R) (hq : ‖q - p‖ = R) :
    ‖touchingBallCenter p q R δ - p‖ = R - δ := by
  rw [touchingBallCenter_sub_eq hR.ne', norm_smul, hq,
    Real.norm_of_nonneg (div_nonneg (by linarith) hR.le), div_mul_cancel₀ _ hR.ne']

/-- Every point in the interior touching ball lies strictly inside the enclosing ball $B_R(p)$. -/
lemma touchingBall_subset_ball {p q : EuclideanSpace ℝ (Fin 3)} {R δ : ℝ}
    (hδR : δ ≤ R) (hR : 0 < R) (hq : ‖q - p‖ = R) :
    Metric.ball (touchingBallCenter p q R δ) δ ⊆ Metric.ball p R := by
  intro x hx
  have hdist : ‖x - touchingBallCenter p q R δ‖ < δ := by
    simpa [mem_ball, dist_eq_norm] using hx
  have htri : ‖x - p‖ ≤ ‖x - touchingBallCenter p q R δ‖ + ‖touchingBallCenter p q R δ - p‖ := by
    calc ‖x - p‖ = ‖(x - touchingBallCenter p q R δ) + (touchingBallCenter p q R δ - p)‖ := by
          abel_nf
      _ ≤ _ := norm_add_le _ _
  rw [norm_touchingBallCenter_sub hδR hR hq] at htri
  simpa [mem_ball, dist_eq_norm] using lt_of_le_of_lt htri (by linarith)

/-- Shrinking the radius of an interior touching ball preserves the interior touching ball
property. -/
lemma IsInteriorTouchingBall.mono_radius {p q : EuclideanSpace ℝ (Fin 3)}
    {D : Set (EuclideanSpace ℝ (Fin 3))} {δ δ₁ : ℝ}
    (h : IsInteriorTouchingBall p D q δ) (hδ₁ : 0 < δ₁) (hδ₁δ : δ₁ ≤ δ) :
    IsInteriorTouchingBall p D q δ₁ := by
  rcases h with ⟨hδ, hδR, hq, hsub⟩
  have hR : 0 < enclosingRadius p D := lt_trans hδ hδR
  refine ⟨hδ₁, lt_of_le_of_lt hδ₁δ hδR, hq, fun x hx ↦ hsub ?_⟩
  have hx' : ‖x - touchingBallCenter p q (enclosingRadius p D) δ₁‖ < δ₁ := by
    simpa [mem_ball, dist_eq_norm] using hx
  have hdiff : touchingBallCenter p q (enclosingRadius p D) δ₁ -
      touchingBallCenter p q (enclosingRadius p D) δ =
      ((δ - δ₁) / enclosingRadius p D) • (q - p) := by
    rw [touchingBallCenter_def, touchingBallCenter_def,
      show ((δ - δ₁) / enclosingRadius p D : ℝ) =
        δ / enclosingRadius p D - δ₁ / enclosingRadius p D by ring, sub_smul]
    abel
  have hnorm_diff : ‖touchingBallCenter p q (enclosingRadius p D) δ₁ -
      touchingBallCenter p q (enclosingRadius p D) δ‖ = δ - δ₁ := by
    rw [hdiff, norm_smul, hq, Real.norm_of_nonneg (div_nonneg (by linarith) hR.le),
      div_mul_cancel₀ _ hR.ne']
  have htri : ‖x - touchingBallCenter p q (enclosingRadius p D) δ‖ ≤
      ‖x - touchingBallCenter p q (enclosingRadius p D) δ₁‖ +
      ‖touchingBallCenter p q (enclosingRadius p D) δ₁ -
        touchingBallCenter p q (enclosingRadius p D) δ‖ := by
    calc ‖x - touchingBallCenter p q (enclosingRadius p D) δ‖
        = ‖(x - touchingBallCenter p q (enclosingRadius p D) δ₁) +
            (touchingBallCenter p q (enclosingRadius p D) δ₁ -
              touchingBallCenter p q (enclosingRadius p D) δ)‖ := by abel_nf
      _ ≤ _ := norm_add_le _ _
  rw [hnorm_diff] at htri
  simpa [mem_ball, dist_eq_norm] using lt_of_le_of_lt htri (by linarith)

/-- Non-vacuity witness: there exists a domain, probing point, boundary point, and radius
satisfying `IsInteriorTouchingBall`. -/
theorem exists_isInteriorTouchingBall :
    ∃ (p : EuclideanSpace ℝ (Fin 3)) (D : Set (EuclideanSpace ℝ (Fin 3)))
      (q : EuclideanSpace ℝ (Fin 3)) (δ : ℝ), IsInteriorTouchingBall p D q δ := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨0, Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2, (2 : ℝ) • e₀, 1, ?_⟩
  have hR : enclosingRadius 0 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2) = 2 := by
    refine le_antisymm (enclosingRadius_le (by norm_num) fun x hx ↦ ?_)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    · have : ‖x‖ < 2 := by simpa [mem_ball, dist_eq_norm] using hx
      simpa using this.le
    · set t := min (ε / 2) 1
      have ht_pos : 0 < t := lt_min (by linarith) one_pos
      have ht_le : t ≤ ε / 2 := min_le_left _ _
      have ht_le1 : t ≤ 1 := min_le_right _ _
      have hmem : ((2 - t) • e₀) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2 := by
        simp [mem_ball, dist_eq_norm, norm_smul, he₀, abs_of_pos (by linarith : 0 < 2 - t), ht_pos]
      have hle := norm_sub_le_enclosingRadius (p := 0) (isBounded_ball (x := 0) (r := 2)) hmem
      have hnorm : ‖(2 - t) • e₀ - 0‖ = 2 - t := by
        simp [norm_smul, he₀, abs_of_pos (by linarith : 0 < 2 - t)]
      rw [hnorm] at hle; linarith
  rw [isInteriorTouchingBall_iff, hR]
  have hq : ‖(2 : ℝ) • e₀ - 0‖ = 2 := by simp [norm_smul, he₀]
  exact ⟨one_pos, by norm_num, hq, touchingBall_subset_ball (by norm_num) (by norm_num) hq⟩

/-- Negative witness: no nonpositive radius satisfies `IsInteriorTouchingBall`. -/
lemma not_isInteriorTouchingBall_of_nonpos {p q : EuclideanSpace ℝ (Fin 3)}
    {D : Set (EuclideanSpace ℝ (Fin 3))} {δ : ℝ} (hδ : δ ≤ 0) :
    ¬ IsInteriorTouchingBall p D q δ :=
  fun h ↦ not_lt_of_ge hδ h.1

end TouchingBall

/-! ### 3. Right-handed orthonormal frames on $\mathbb{R}^3$ -/

section Frame

/-- Predicate stating that $(\nu, b, c)$ is a right-handed orthonormal frame in $\mathbb{R}^3$,
using `PaperLib.PDE.crossProduct3D`. -/
def IsOrthonormalRightHandedFrame (ν b c : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ‖ν‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧
    ⟪ν, b⟫ = 0 ∧ ⟪ν, c⟫ = 0 ∧ ⟪b, c⟫ = 0 ∧ crossProduct3D ν b = c

/-- Definitional characterization of `IsOrthonormalRightHandedFrame`. -/
@[grind =]
lemma isOrthonormalRightHandedFrame_iff {ν b c : EuclideanSpace ℝ (Fin 3)} :
    IsOrthonormalRightHandedFrame ν b c ↔
      ‖ν‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧
        ⟪ν, b⟫ = 0 ∧ ⟪ν, c⟫ = 0 ∧ ⟪b, c⟫ = 0 ∧ crossProduct3D ν b = c :=
  Iff.rfl

private lemma norm_sq_crossProduct3D_eq_aux (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖crossProduct3D u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial,
    crossProduct3D_apply_zero, crossProduct3D_apply_one, crossProduct3D_apply_two]
  ring

private lemma inner_eq_sum_three_aux (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Every unit vector $\nu \in \mathbb{R}^3$ extends to a right-handed orthonormal frame
$(\nu, b, c)$. -/
theorem exists_isOrthonormalRightHandedFrame {ν : EuclideanSpace ℝ (Fin 3)} (hν : ‖ν‖ = 1) :
    ∃ b c : EuclideanSpace ℝ (Fin 3), IsOrthonormalRightHandedFrame ν b c := by
  have hex : ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 ∧ ⟪ν, w⟫ = 0 := by
    by_cases h01 : ν 0 = 0 ∧ ν 1 = 0
    · refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
      rw [inner_eq_sum_three_aux]; simp [h01.1]
    · set s : ℝ := Real.sqrt (ν 0 ^ 2 + ν 1 ^ 2)
      have hpos : 0 < ν 0 ^ 2 + ν 1 ^ 2 := by
        by_contra hle; push Not at hle
        exact h01 ⟨by nlinarith [sq_nonneg (ν 0), sq_nonneg (ν 1)],
          by nlinarith [sq_nonneg (ν 0), sq_nonneg (ν 1)]⟩
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
      let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-(ν 1) / s, ν 0 / s, 0]
      refine ⟨w, ?_, ?_⟩
      · have hw_sq : ‖w‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          have h0 : w 0 = -(ν 1) / s := rfl
          have h1 : w 1 = ν 0 / s := rfl
          have h2 : w 2 = 0 := rfl
          rw [h0, h1, h2]
          simp only [Real.norm_eq_abs, sq_abs]
          have hs_sq : s ^ 2 = ν 0 ^ 2 + ν 1 ^ 2 := Real.sq_sqrt hpos.le
          field_simp [hs_pos.ne']; linarith
        nlinarith [norm_nonneg w]
      · rw [inner_eq_sum_three_aux]
        have h0 : w 0 = -(ν 1) / s := rfl
        have h1 : w 1 = ν 0 / s := rfl
        have h2 : w 2 = 0 := rfl
        rw [h0, h1, h2]; ring
  obtain ⟨b, hb_norm, hνb⟩ := hex
  refine ⟨b, crossProduct3D ν b, hν, hb_norm, ?_, hνb,
    inner_crossProduct3D_left ν b, inner_crossProduct3D_right ν b, rfl⟩
  have hc_sq : ‖crossProduct3D ν b‖ ^ 2 = 1 := by
    rw [norm_sq_crossProduct3D_eq_aux, hν, hb_norm, hνb]; norm_num
  nlinarith [norm_nonneg (crossProduct3D ν b)]

/-- Negative witness: reversing the third vector breaks right-handedness of an orthonormal
frame. -/
lemma not_isOrthonormalRightHandedFrame_neg {ν b c : EuclideanSpace ℝ (Fin 3)}
    (hframe : IsOrthonormalRightHandedFrame ν b c) :
    ¬ IsOrthonormalRightHandedFrame ν b (-c) := by
  intro hneg
  have hcc : c = -c := hframe.2.2.2.2.2.2.symm.trans hneg.2.2.2.2.2.2
  have hc0 : c = 0 := by
    have h2 : (2 : ℝ) • c = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hcc
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hnorm := hframe.2.2.1
  rw [hc0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Negative witness: there exists a left-handed orthonormal triple in $\mathbb{R}^3$ that fails
`IsOrthonormalRightHandedFrame`. -/
theorem exists_not_isOrthonormalRightHandedFrame :
    ∃ ν b c : EuclideanSpace ℝ (Fin 3),
      ‖ν‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ ⟪ν, b⟫ = 0 ∧ ⟪ν, c⟫ = 0 ∧ ⟪b, c⟫ = 0 ∧
        ¬ IsOrthonormalRightHandedFrame ν b c := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨b, c, hframe⟩ := exists_isOrthonormalRightHandedFrame he₀
  refine ⟨e₀, b, -c, hframe.1, hframe.2.1, ?_, hframe.2.2.2.1, ?_, ?_,
    not_isOrthonormalRightHandedFrame_neg hframe⟩
  · rw [norm_neg]; exact hframe.2.2.1
  · rw [inner_neg_right, hframe.2.2.2.2.1, neg_zero]
  · rw [inner_neg_right, hframe.2.2.2.2.2.1, neg_zero]

/-- Squared norm of a linear combination in a right-handed orthonormal frame equals the sum of
squares of its coordinates. -/
lemma norm_sq_linear_comb {ν b c : EuclideanSpace ℝ (Fin 3)}
    (hframe : IsOrthonormalRightHandedFrame ν b c) (α β γ : ℝ) :
    ‖α • ν + β • b + γ • c‖ ^ 2 = α ^ 2 + β ^ 2 + γ ^ 2 := by
  rcases hframe with ⟨hν, hb, hc, hνb, hνc, hbc, _⟩
  have hbν : ⟪b, ν⟫ = 0 := by rw [real_inner_comm]; exact hνb
  have hcν : ⟪c, ν⟫ = 0 := by rw [real_inner_comm]; exact hνc
  have hcb : ⟪c, b⟫ = 0 := by rw [real_inner_comm]; exact hbc
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hν, hb, hc, hνb, hνc, hbc, hbν, hcν, hcb]
  ring

private lemma parseval_frame_aux {ν b c : EuclideanSpace ℝ (Fin 3)}
    (hframe : IsOrthonormalRightHandedFrame ν b c) (a : EuclideanSpace ℝ (Fin 3)) :
    ⟪ν, a⟫ ^ 2 + ⟪b, a⟫ ^ 2 + ⟪c, a⟫ ^ 2 = ‖a‖ ^ 2 := by
  rcases hframe with ⟨hν, hb, hc, hνb, hνc, hbc, _⟩
  have hbν : ⟪b, ν⟫ = 0 := by rw [real_inner_comm]; exact hνb
  have hcν : ⟪c, ν⟫ = 0 := by rw [real_inner_comm]; exact hνc
  have hcb : ⟪c, b⟫ = 0 := by rw [real_inner_comm]; exact hbc
  let u : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![ν, b, c]
  have hon : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [u, hν, hb, hc, hνb, hνc, hbc, hbν, hcν, hcb]
  let ob : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hon (by
      have hspan : Submodule.span ℝ (Set.range u) = ⊤ :=
        Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hon.linearIndependent).trans
          (by simp))
      rw [hspan, Submodule.top_orthogonal_eq_bot])
  have hsum := ob.sum_sq_inner_right a
  rw [Fin.sum_univ_three] at hsum
  simpa [ob, u] using hsum

/-- Frame Parseval identity for cross products:
$\|b \times a\|^2 + \|c \times a\|^2 = \|a\|^2 + \langle \nu, a \rangle^2$. -/
theorem norm_sq_crossProduct3D_decomp {ν b c : EuclideanSpace ℝ (Fin 3)}
    (hframe : IsOrthonormalRightHandedFrame ν b c) (a : EuclideanSpace ℝ (Fin 3)) :
    ‖crossProduct3D b a‖ ^ 2 + ‖crossProduct3D c a‖ ^ 2 = ‖a‖ ^ 2 + ⟪ν, a⟫ ^ 2 := by
  have hp := parseval_frame_aux hframe a
  rw [norm_sq_crossProduct3D_eq_aux, norm_sq_crossProduct3D_eq_aux, hframe.2.1, hframe.2.2.1]
  linarith

/-- For any nonzero vector $a \in \mathbb{R}^3$ and right-handed orthonormal frame $(\nu, b, c)$,
$\|b \times a\|^2 + \|c \times a\|^2 > 0$. -/
lemma pos_norm_sq_crossProduct3D_add_of_ne_zero {ν b c a : EuclideanSpace ℝ (Fin 3)}
    (hframe : IsOrthonormalRightHandedFrame ν b c) (ha : a ≠ 0) :
    0 < ‖crossProduct3D b a‖ ^ 2 + ‖crossProduct3D c a‖ ^ 2 := by
  rw [norm_sq_crossProduct3D_decomp hframe a]
  linarith [sq_pos_of_pos (norm_pos_iff.mpr ha), sq_nonneg ⟪ν, a⟫]

end Frame

/-! ### 4. Spherical-cap coordinate geometry and algebraic lower bounds -/

section SphericalCapCoords

/-- Cap polar-angle cosine
$\cos\theta(r) = \dfrac{r^2 + (R - \delta)^2 - \delta^2}{2 r (R - \delta)}$. -/
def sphericalCapCos (R δ r : ℝ) : ℝ :=
  (r ^ 2 + (R - δ) ^ 2 - δ ^ 2) / (2 * r * (R - δ))

/-- Cap polar-angle sine $\sin\theta(r) = \sqrt{1 - \cos^2\theta(r)}$. -/
def sphericalCapSin (R δ r : ℝ) : ℝ :=
  Real.sqrt (1 - sphericalCapCos R δ r ^ 2)

/-- Cap cylindrical radius $\rho_{\mathrm{cap}}(r) = r \sin\theta(r)$. -/
def sphericalCapRadius (R δ r : ℝ) : ℝ :=
  r * sphericalCapSin R δ r

/-- Three-dimensional spherical-cap coordinate diffeomorphism
$\Upsilon(r, s, \phi) = p + \sqrt{r^2 - s^2}\,\nu + s(\cos\phi\,b + \sin\phi\,c)$. -/
def sphericalCapMap (p ν b c : EuclideanSpace ℝ (Fin 3)) (r s φ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  p + Real.sqrt (r ^ 2 - s ^ 2) • ν + s • (Real.cos φ • b + Real.sin φ • c)

/-- Definitional unfolding of `sphericalCapCos`. -/
lemma sphericalCapCos_def (R δ r : ℝ) :
    sphericalCapCos R δ r = (r ^ 2 + (R - δ) ^ 2 - δ ^ 2) / (2 * r * (R - δ)) := by rfl

/-- Definitional unfolding of `sphericalCapSin`. -/
lemma sphericalCapSin_def (R δ r : ℝ) :
    sphericalCapSin R δ r = Real.sqrt (1 - sphericalCapCos R δ r ^ 2) := by rfl

/-- Definitional unfolding of `sphericalCapRadius`. -/
lemma sphericalCapRadius_def (R δ r : ℝ) :
    sphericalCapRadius R δ r = r * sphericalCapSin R δ r := by rfl

/-- Definitional unfolding of `sphericalCapMap`. -/
lemma sphericalCapMap_def (p ν b c : EuclideanSpace ℝ (Fin 3)) (r s φ : ℝ) :
    sphericalCapMap p ν b c r s φ =
      p + Real.sqrt (r ^ 2 - s ^ 2) • ν + s • (Real.cos φ • b + Real.sin φ • c) := by rfl

/-- For every $0 < \delta < R$, there exists a cap thickness $\delta' \in (0, \delta)$ such that
$(R - \delta')^2 + (R - \delta)^2 - \delta^2 > 0$. -/
theorem exists_sphericalCapThickness {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' < δ ∧ 0 < (R - δ') ^ 2 + (R - δ) ^ 2 - δ ^ 2 := by
  refine ⟨min (δ / 2) ((R - δ) / 2), lt_min (by linarith) (by linarith),
    lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
  have h1 : min (δ / 2) ((R - δ) / 2) ≤ (R - δ) / 2 := min_le_right _ _
  have hsq : ((R + δ) / 2) ^ 2 ≤ (R - min (δ / 2) ((R - δ) / 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith [sq_nonneg (R - 3 * δ)]

/-- Exact factorization $1 - \cos\theta(r) = \dfrac{(R - r)(r - R + 2\delta)}{2 r (R - \delta)}$. -/
lemma one_sub_sphericalCapCos_eq {R δ r : ℝ} (hr : r ≠ 0) (hRδ : R - δ ≠ 0) :
    1 - sphericalCapCos R δ r = ((R - r) * (r - R + 2 * δ)) / (2 * r * (R - δ)) := by
  rw [sphericalCapCos_def]; field_simp [hr, hRδ]; ring

/-- Positivity of $\cos\theta(r)$ on the cap slice $(R - \delta', R)$. -/
lemma sphericalCapCos_pos {R δ δ' r : ℝ} (hδ'δ : δ' < δ) (hδR : δ < R)
    (hcos : 0 < (R - δ') ^ 2 + (R - δ) ^ 2 - δ ^ 2) (hr₁ : R - δ' < r) :
    0 < sphericalCapCos R δ r := by
  rw [sphericalCapCos_def]
  have hr_pos : 0 < r := by linarith
  have _hRδ_pos : 0 < R - δ := by linarith
  have hsq : (R - δ') ^ 2 < r ^ 2 := by nlinarith
  exact div_pos (by linarith) (by positivity)

/-- Strict upper bound $\cos\theta(r) < 1$ on the cap slice $(R - \delta', R)$. -/
lemma sphericalCapCos_lt_one {R δ δ' r : ℝ} (hδ'δ : δ' < δ) (hδR : δ < R)
    (hr₁ : R - δ' < r) (hr₂ : r < R) :
    sphericalCapCos R δ r < 1 := by
  have hr_pos : 0 < r := by linarith
  have hRδ_pos : 0 < R - δ := by linarith
  have hpos : 0 < 1 - sphericalCapCos R δ r := by
    rw [one_sub_sphericalCapCos_eq hr_pos.ne' hRδ_pos.ne']
    exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  linarith

/-- Positivity of $\sin\theta(r)$ on the cap slice $(R - \delta', R)$. -/
lemma sphericalCapSin_pos {R δ δ' r : ℝ} (hδ'δ : δ' < δ) (hδR : δ < R)
    (hcos : 0 < (R - δ') ^ 2 + (R - δ) ^ 2 - δ ^ 2) (hr₁ : R - δ' < r) (hr₂ : r < R) :
    0 < sphericalCapSin R δ r := by
  rw [sphericalCapSin_def]
  have hc0 := sphericalCapCos_pos hδ'δ hδR hcos hr₁
  have hc1 := sphericalCapCos_lt_one hδ'δ hδR hr₁ hr₂
  exact Real.sqrt_pos.mpr (by nlinarith)

/-- Positivity of the cap cylindrical radius $\rho_{\mathrm{cap}}(r) > 0$. -/
lemma sphericalCapRadius_pos {R δ δ' r : ℝ} (hδ'δ : δ' < δ) (hδR : δ < R)
    (hcos : 0 < (R - δ') ^ 2 + (R - δ) ^ 2 - δ ^ 2) (hr₁ : R - δ' < r) (hr₂ : r < R) :
    0 < sphericalCapRadius R δ r :=
  mul_pos (by linarith) (sphericalCapSin_pos hδ'δ hδR hcos hr₁ hr₂)

/-- Strict upper bound $\rho_{\mathrm{cap}}(r) < r$. -/
lemma sphericalCapRadius_lt {R δ δ' r : ℝ} (hδ'δ : δ' < δ) (hδR : δ < R)
    (hcos : 0 < (R - δ') ^ 2 + (R - δ) ^ 2 - δ ^ 2) (hr₁ : R - δ' < r) :
    sphericalCapRadius R δ r < r := by
  rw [sphericalCapRadius_def, sphericalCapSin_def]
  have hc0 := sphericalCapCos_pos hδ'δ hδR hcos hr₁
  have hsqrt : Real.sqrt (1 - sphericalCapCos R δ r ^ 2) < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by nlinarith)
  nlinarith

/-- Linear lower bound $1 - \cos\theta(r) \ge \dfrac{\delta - \delta'}{R(R - \delta)}(R - r)$ on
$(R - \delta', R)$. -/
lemma one_sub_sphericalCapCos_ge {R δ δ' r : ℝ} (hδ'δ : δ' < δ) (hδR : δ < R)
    (hr₁ : R - δ' < r) (hr₂ : r < R) :
    ((δ - δ') / (R * (R - δ))) * (R - r) ≤ 1 - sphericalCapCos R δ r := by
  have hr_pos : 0 < r := by linarith
  have hR_pos : 0 < R := by linarith
  have hRδ_pos : 0 < R - δ := by linarith
  rw [one_sub_sphericalCapCos_eq hr_pos.ne' hRδ_pos.ne']
  have h1 : (R - r) * (2 * (δ - δ')) / (2 * R * (R - δ)) ≤
      (R - r) * (r - R + 2 * δ) / (2 * r * (R - δ)) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      (by positivity)).trans
      (div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith))
        (by positivity) (by nlinarith))
  have heq : ((δ - δ') / (R * (R - δ))) * (R - r) =
      (R - r) * (2 * (δ - δ')) / (2 * R * (R - δ)) := by
    field_simp [hR_pos.ne', hRδ_pos.ne']
  linarith

/-- Exact algebraic factorization of the cubic cap factor:
$(1 - c) - \frac{1}{3}(1 - c^3) = \frac{1}{3}(1 - c)^2(2 + c)$. -/
lemma cubic_cap_factor_eq (c : ℝ) :
    (1 - c) - (1 / 3) * (1 - c ^ 3) = (1 / 3) * (1 - c) ^ 2 * (2 + c) := by
  ring

/-- Quadratic lower bound on the cubic cap factor:
$(1 - \cos\theta(r)) - \frac{1}{3}(1 - \cos^3\theta(r)) \ge
\frac{2}{3}\left(\frac{\delta - \delta'}{R(R - \delta)}\right)^2 (R - r)^2$. -/
lemma cubic_cap_factor_ge {R δ δ' r : ℝ} (hδ'δ : δ' < δ) (hδR : δ < R)
    (hcos : 0 < (R - δ') ^ 2 + (R - δ) ^ 2 - δ ^ 2) (hr₁ : R - δ' < r) (hr₂ : r < R) :
    (2 / 3) * ((δ - δ') / (R * (R - δ))) ^ 2 * (R - r) ^ 2 ≤
      (1 - sphericalCapCos R δ r) - (1 / 3) * (1 - sphericalCapCos R δ r ^ 3) := by
  rw [cubic_cap_factor_eq]
  have hc0 := sphericalCapCos_pos hδ'δ hδR hcos hr₁
  have hlin := one_sub_sphericalCapCos_ge hδ'δ hδR hr₁ hr₂
  have hR_pos : 0 < R := by linarith
  have hRδ_pos : 0 < R - δ := by linarith
  have hC_nonneg : 0 ≤ ((δ - δ') / (R * (R - δ))) * (R - r) :=
    mul_nonneg (div_nonneg (by linarith) (mul_nonneg hR_pos.le hRδ_pos.le)) (by linarith)
  have hsq : (((δ - δ') / (R * (R - δ))) * (R - r)) ^ 2 ≤ (1 - sphericalCapCos R δ r) ^ 2 :=
    pow_le_pow_left₀ hC_nonneg hlin 2
  nlinarith

/-- Continuity of $\cos\theta(r)$ on any set of positive radii when $\delta < R$. -/
lemma continuousOn_sphericalCapCos {R δ : ℝ} (hδR : δ < R) {s : Set ℝ}
    (hs : ∀ r ∈ s, 0 < r) : ContinuousOn (sphericalCapCos R δ) s := by
  refine ContinuousOn.div
    (((continuous_id.pow 2).add continuous_const).sub continuous_const).continuousOn
    ((continuous_const.mul continuous_id).mul continuous_const).continuousOn fun r hr ↦ ?_
  have hr_pos : 0 < r := hs r hr
  have _hRδ_pos : 0 < R - δ := by linarith
  positivity

/-- Continuity of the cap cylindrical radius $\rho_{\mathrm{cap}}(r)$ on any set of positive
radii when $\delta < R$. -/
lemma continuousOn_sphericalCapRadius {R δ : ℝ} (hδR : δ < R) {s : Set ℝ}
    (hs : ∀ r ∈ s, 0 < r) : ContinuousOn (sphericalCapRadius R δ) s :=
  continuousOn_id.mul (continuous_sqrt.comp_continuousOn
    (continuousOn_const.sub ((continuousOn_sphericalCapCos hδR hs).pow 2)))

end SphericalCapCoords

end PaperLib.EnclosureMethod
