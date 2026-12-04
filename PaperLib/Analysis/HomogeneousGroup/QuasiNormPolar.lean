module

public import PaperLib.Analysis.HomogeneousGroup.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# General Homogeneous Quasi-Norms and Polar Decomposition

This module develops general continuous homogeneous quasi-norms `IsHomogQuasiNorm` on a homogeneous
group `HomogeneousGroup` in the sense of Folland–Stein (Proposition 1.15): two-sided equivalence
with the canonical norm `homNorm`, compactness of closed quasi-balls and spheres, automatic
quasi-triangle inequality, exact volume scaling, nullity of spheres, the polar homeomorphism onto
$(0, \infty) \times \mathfrak{S}_N$, the unique finite Radon surface measure `quasiSphereMeasure`,
polar Lebesgue/Bochner integration formulas, radial slice identities, and concrete witnesses.

## Main declarations

- `HomogeneousGroup.IsHomogQuasiNorm`, `HomogeneousGroup.isQuasiNorm_iff`,
  `HomogeneousGroup.IsHomogQuasiNorm.map_one`, `HomogeneousGroup.IsHomogQuasiNorm.pos_iff`,
  `HomogeneousGroup.IsHomogQuasiNorm.ne_zero_iff`: general homogeneous quasi-norms and basic
  properties.
- `HomogeneousGroup.originQuasiBall`, `HomogeneousGroup.closedQuasiBall`,
  `HomogeneousGroup.quasiSphere`, `HomogeneousGroup.unitQuasiSphere`: open/closed quasi-balls,
  spheres, and the unit quasi-sphere.
- `HomogeneousGroup.IsHomogQuasiNorm.exists_pos_le_and_le_homNorm`,
  `HomogeneousGroup.IsHomogQuasiNorm.isCompact_closedQuasiBall`,
  `HomogeneousGroup.IsHomogQuasiNorm.isCompact_quasiSphere`,
  `HomogeneousGroup.IsHomogQuasiNorm.isCompact_unitQuasiSphere`,
  `HomogeneousGroup.IsHomogQuasiNorm.exists_quasiTriangle`: two-sided equivalence with `homNorm`,
  compactness, and quasi-triangle inequality.
- `HomogeneousGroup.IsHomogQuasiNorm.unitQuasiSphere_nonempty`,
  `HomogeneousGroup.IsHomogQuasiNorm.haarMeasure_quasiBall_pos`,
  `HomogeneousGroup.IsHomogQuasiNorm.haarMeasure_closedQuasiBall_lt_top`,
  `HomogeneousGroup.IsHomogQuasiNorm.haarMeasure_quasiBall_eq_closedQuasiBall`,
  `HomogeneousGroup.IsHomogQuasiNorm.haarMeasure_quasiBall`,
  `HomogeneousGroup.IsHomogQuasiNorm.haarMeasure_closedQuasiBall`,
  `HomogeneousGroup.haarMeasure_singleton_one_eq_zero`,
  `HomogeneousGroup.IsHomogQuasiNorm.haarMeasure_quasiSphere_eq_zero`: volume scaling and null
  spheres.
- `HomogeneousGroup.IsHomogQuasiNorm.polarHomeomorph`: radial-angular polar homeomorphism
  `(Ioi (0 : ℝ) × unitQuasiSphere N) ≃ₜ ({(1 : G)}ᶜ : Set G)`.
- `HomogeneousGroup.quasiSphereMeasure`, `HomogeneousGroup.isFiniteMeasure_quasiSphereMeasure`,
  `HomogeneousGroup.regular_quasiSphereMeasure`, `HomogeneousGroup.quasiSphereMeasure_univ`,
  `HomogeneousGroup.quasiSphereMeasure_univ_eq_quasiBall`,
  `HomogeneousGroup.quasiSphereMeasure_univ_pos`, `HomogeneousGroup.quasiSphereMeasure_univ_ne_top`,
  `HomogeneousGroup.lintegral_eq_polar_quasiSphere`,
  `HomogeneousGroup.lintegral_eq_polar_quasiSphere'`,
  `HomogeneousGroup.measurable_lintegral_dilation`,
  `HomogeneousGroup.aemeasurable_lintegral_dilation`,
  `HomogeneousGroup.integrable_iff_polar`, `HomogeneousGroup.integrableOn_integral_dilation`,
  `HomogeneousGroup.integral_eq_polar_quasiSphere`, `HomogeneousGroup.integral_eq_polar_real`,
  `HomogeneousGroup.lintegral_comp_quasiNorm`,
  `HomogeneousGroup.setLIntegral_compl_closedQuasiBall_comp_quasiNorm`,
  `HomogeneousGroup.setLIntegral_closedQuasiBall_comp_quasiNorm`,
  `HomogeneousGroup.eq_quasiSphereMeasure_of_lintegral_indicator`,
  `HomogeneousGroup.eq_quasiSphereMeasure_of_integral_polar`: finite Radon surface measure,
  Lebesgue and Bochner polar integration, radial slice formulas, and uniqueness.
- `HomogeneousGroup.isQuasiNorm_homNorm`, `HomogeneousGroup.isQuasiNorm_euclideanNorm`,
  `HomogeneousGroup.quasiSphereMeasure_euclideanNorm_univ`,
  `HomogeneousGroup.isQuasiNorm_koranyiNorm`, `HomogeneousGroup.not_isQuasiNorm_neg_homNorm`,
  `HomogeneousGroup.continuous_neg_homNorm`, `HomogeneousGroup.neg_homNorm_inv`,
  `HomogeneousGroup.neg_homNorm_dilation`, `HomogeneousGroup.neg_homNorm_eq_zero_iff`,
  `HomogeneousGroup.quasiSphere_neg_homNorm_one`: canonical, Euclidean, and Korányi witnesses
  alongside sharpness of nonnegativity.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace HomogeneousGroup

section QuasiBalls

variable {G : Type*}

/-- The open $N$-ball $B_N(r) := \{x \in G : N(x) < r\}$. -/
def originQuasiBall (N : G → ℝ) (r : ℝ) : Set G := {x : G | N x < r}

/-- Definitional unfolding of `HomogeneousGroup.quasiBall`. -/
theorem originQuasiBall_def (N : G → ℝ) (r : ℝ) : originQuasiBall N r = {x : G | N x < r} := rfl

@[simp, grind =]
theorem mem_quasiBall {N : G → ℝ} {r : ℝ} {x : G} : x ∈ originQuasiBall N r ↔ N x < r := Iff.rfl

/-- The closed $N$-ball $\overline{B}_N(r) := \{x \in G : N(x) \le r\}$. -/
def closedQuasiBall (N : G → ℝ) (r : ℝ) : Set G := {x : G | N x ≤ r}

/-- Definitional unfolding of `HomogeneousGroup.closedQuasiBall`. -/
theorem closedQuasiBall_def (N : G → ℝ) (r : ℝ) : closedQuasiBall N r = {x : G | N x ≤ r} := rfl

@[simp, grind =]
theorem mem_closedQuasiBall {N : G → ℝ} {r : ℝ} {x : G} :
    x ∈ closedQuasiBall N r ↔ N x ≤ r := Iff.rfl

/-- The $N$-sphere $\Sigma_N(r) := \{x \in G : N(x) = r\}$. -/
def quasiSphere (N : G → ℝ) (r : ℝ) : Set G := {x : G | N x = r}

/-- Definitional unfolding of `HomogeneousGroup.quasiSphere`. -/
theorem quasiSphere_def (N : G → ℝ) (r : ℝ) : quasiSphere N r = {x : G | N x = r} := rfl

@[simp, grind =]
theorem mem_quasiSphere {N : G → ℝ} {r : ℝ} {x : G} : x ∈ quasiSphere N r ↔ N x = r := Iff.rfl

/-- The unit $N$-sphere $\mathfrak{S}_N := \{x \in G : N(x) = 1\}$. -/
def unitQuasiSphere (N : G → ℝ) : Set G := {x : G | N x = 1}

/-- Definitional unfolding of `HomogeneousGroup.unitQuasiSphere`. -/
theorem unitQuasiSphere_def (N : G → ℝ) : unitQuasiSphere N = {x : G | N x = 1} := rfl

@[simp, grind =]
theorem mem_unitQuasiSphere {N : G → ℝ} {x : G} : x ∈ unitQuasiSphere N ↔ N x = 1 := Iff.rfl

/-- The unit $N$-sphere `unitQuasiSphere N` coincides with `quasiSphere N 1`. -/
theorem unitQuasiSphere_eq_quasiSphere (N : G → ℝ) : unitQuasiSphere N = quasiSphere N 1 := rfl

end QuasiBalls

section GeneralQuasiNorm

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

/-- A general **homogeneous quasi-norm** on a homogeneous group $G$: a continuous, nonnegative,
inversion-symmetric, positively $1$-homogeneous, definite gauge $N : G \to \mathbb{R}$. -/
structure IsHomogQuasiNorm (N : G → ℝ) : Prop where
  /-- Continuity of the quasi-norm $N : G \to \mathbb{R}$. -/
  continuous : Continuous N
  /-- Nonnegativity $N(x) \ge 0$ for all $x \in G$. -/
  nonneg : ∀ x, 0 ≤ N x
  /-- Inversion symmetry $N(x^{-1}) = N(x)$ for all $x \in G$. -/
  inv : ∀ x, N x⁻¹ = N x
  /-- Positive $1$-homogeneity $N(\delta_r x) = r N(x)$ for all $r > 0$ and $x \in G$. -/
  dilation : ∀ {r : ℝ}, 0 < r → ∀ x, N (dilation r x) = r * N x
  /-- Definiteness $N(x) = 0 \iff x = 1$. -/
  eq_zero_iff : ∀ {x}, N x = 0 ↔ x = 1

/-- Characterization of `HomogeneousGroup.IsQuasiNorm` by its five defining axioms. -/
theorem isQuasiNorm_iff {N : G → ℝ} :
    IsHomogQuasiNorm N ↔
      Continuous N ∧ (∀ x, 0 ≤ N x) ∧ (∀ x, N x⁻¹ = N x) ∧
        (∀ {r : ℝ}, 0 < r → ∀ x, N (dilation r x) = r * N x) ∧
        (∀ {x}, N x = 0 ↔ x = 1) :=
  ⟨fun h ↦ ⟨h.continuous, h.nonneg, h.inv, h.dilation, h.eq_zero_iff⟩,
    fun ⟨hc, hn, hi, hd, hz⟩ ↦ ⟨hc, hn, hi, hd, hz⟩⟩

section BasicLemmas

variable {N : G → ℝ} (hN : IsHomogQuasiNorm N)

include hN in
/-- A homogeneous quasi-norm vanishes at the identity element $1$. -/
theorem IsHomogQuasiNorm.map_one : N 1 = 0 := hN.eq_zero_iff.mpr rfl

include hN in
/-- A homogeneous quasi-norm is strictly positive away from the identity $1$. -/
theorem IsHomogQuasiNorm.pos_iff {x : G} : 0 < N x ↔ x ≠ 1 :=
  lt_iff_le_and_ne.trans <|
    ⟨fun h ↦ hN.eq_zero_iff.not.mp h.2.symm,
     fun hx ↦ ⟨hN.nonneg x, Ne.symm (hN.eq_zero_iff.not.mpr hx)⟩⟩

include hN in
/-- A homogeneous quasi-norm is nonzero away from the identity $1$. -/
theorem IsHomogQuasiNorm.ne_zero_iff {x : G} : N x ≠ 0 ↔ x ≠ 1 := hN.eq_zero_iff.not

include hN in
/-- A homogeneous quasi-norm is Borel measurable. -/
theorem IsHomogQuasiNorm.measurable : Measurable N := hN.continuous.measurable

include hN in
/-- Degree-one homogeneity holds for every nonnegative dilation parameter $r \ge 0$. -/
theorem IsHomogQuasiNorm.dilation_nonneg {r : ℝ} (hr : 0 ≤ r) (x : G) :
    N (HomogeneousGroup.dilation r x) = r * N x := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [hN.map_one]
  · exact hN.dilation hpos x

include hN in
/-- Every open $N$-ball `originQuasiBall N r` is open. -/
theorem IsHomogQuasiNorm.isOpen_quasiBall (r : ℝ) : IsOpen (originQuasiBall N r) :=
  isOpen_lt hN.continuous continuous_const

include hN in
/-- Every open $N$-ball `originQuasiBall N r` is Borel measurable. -/
theorem IsHomogQuasiNorm.measurableSet_quasiBall (r : ℝ) : MeasurableSet (originQuasiBall N r) :=
  (hN.isOpen_quasiBall r).measurableSet

include hN in
/-- Every closed $N$-ball `closedQuasiBall N r` is closed. -/
theorem IsHomogQuasiNorm.isClosed_closedQuasiBall (r : ℝ) : IsClosed (closedQuasiBall N r) :=
  isClosed_le hN.continuous continuous_const

include hN in
/-- Every closed $N$-ball `closedQuasiBall N r` is Borel measurable. -/
theorem IsHomogQuasiNorm.measurableSet_closedQuasiBall (r : ℝ) :
    MeasurableSet (closedQuasiBall N r) :=
  (hN.isClosed_closedQuasiBall r).measurableSet

include hN in
/-- Every $N$-sphere `quasiSphere N r` is closed. -/
theorem IsHomogQuasiNorm.isClosed_quasiSphere (r : ℝ) : IsClosed (quasiSphere N r) :=
  isClosed_eq hN.continuous continuous_const

include hN in
/-- Every $N$-sphere `quasiSphere N r` is Borel measurable. -/
theorem IsHomogQuasiNorm.measurableSet_quasiSphere (r : ℝ) : MeasurableSet (quasiSphere N r) :=
  (hN.isClosed_quasiSphere r).measurableSet

include hN in
/-- The unit $N$-sphere `unitQuasiSphere N` is closed. -/
theorem IsHomogQuasiNorm.isClosed_unitQuasiSphere : IsClosed (unitQuasiSphere N) :=
  hN.isClosed_quasiSphere 1

include hN in
/-- The unit $N$-sphere `unitQuasiSphere N` is Borel measurable. -/
theorem IsHomogQuasiNorm.measurableSet_unitQuasiSphere : MeasurableSet (unitQuasiSphere N) :=
  hN.isClosed_unitQuasiSphere.measurableSet

include hN in
/-- Positive dilation scales open $N$-balls: $\delta_r(B_N(s)) = B_N(r s)$. -/
theorem IsHomogQuasiNorm.dilation_image_quasiBall {r : ℝ} (hr : 0 < r) (s : ℝ) :
    HomogeneousGroup.dilation r '' originQuasiBall N s = originQuasiBall N (r * s) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; rw [mem_quasiBall, hN.dilation hr]
    exact mul_lt_mul_of_pos_left hx hr
  · intro hy; refine ⟨HomogeneousGroup.dilation r⁻¹ y, ?_, dilation_dilation_inv hr y⟩
    rw [mem_quasiBall, hN.dilation (inv_pos.mpr hr)]
    exact (inv_mul_lt_iff₀ hr).mpr hy

include hN in
/-- Positive dilation scales closed $N$-balls:
$\delta_r(\overline{B}_N(s)) = \overline{B}_N(r s)$. -/
theorem IsHomogQuasiNorm.dilation_image_closedQuasiBall {r : ℝ} (hr : 0 < r) (s : ℝ) :
    HomogeneousGroup.dilation r '' closedQuasiBall N s = closedQuasiBall N (r * s) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; rw [mem_closedQuasiBall, hN.dilation hr]
    exact mul_le_mul_of_nonneg_left hx hr.le
  · intro hy; refine ⟨HomogeneousGroup.dilation r⁻¹ y, ?_, dilation_dilation_inv hr y⟩
    rw [mem_closedQuasiBall, hN.dilation (inv_pos.mpr hr)]
    exact (inv_mul_le_iff₀ hr).mpr hy

include hN in
/-- Positive dilation scales $N$-spheres: $\delta_r(\Sigma_N(s)) = \Sigma_N(r s)$. -/
theorem IsHomogQuasiNorm.dilation_image_quasiSphere {r : ℝ} (hr : 0 < r) (s : ℝ) :
    HomogeneousGroup.dilation r '' quasiSphere N s = quasiSphere N (r * s) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; rw [mem_quasiSphere, hN.dilation hr, mem_quasiSphere.mp hx]
  · intro hy; refine ⟨HomogeneousGroup.dilation r⁻¹ y, ?_, dilation_dilation_inv hr y⟩
    rw [mem_quasiSphere, hN.dilation (inv_pos.mpr hr), mem_quasiSphere.mp hy,
      inv_mul_cancel_left₀ hr.ne']

/-! ### Equivalence with `homNorm`, Compactness, Quasi-Triangle Inequality, and Volume Scaling -/

include hN in
/-- **Two-sided equivalence of homogeneous quasi-norms**: there exist $0 < c_1 \le c_2$ with
$c_1 |x| \le N(x) \le c_2 |x|$ for all $x \in G$. -/
theorem IsHomogQuasiNorm.exists_pos_le_and_le_homNorm :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x : G, c₁ * homNorm x ≤ N x ∧ N x ≤ c₂ * homNorm x := by
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · refine ⟨1, 1, zero_lt_one, le_rfl, fun x ↦ ?_⟩
    have hx : x = 1 := Subsingleton.elim x 1
    simp [hx, hN.map_one]
  · let S : Set G := {z : G | homNorm z = 1}
    have hS_ne : S.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := exists_ne (1 : G)
      have hpos : 0 < homNorm x₀ := lt_of_le_of_ne (homNorm_nonneg x₀)
        (Ne.symm (homNorm_eq_zero_iff.not.mpr hx₀))
      refine ⟨HomogeneousGroup.dilation (homNorm x₀)⁻¹ x₀, ?_⟩
      change homNorm (HomogeneousGroup.dilation (homNorm x₀)⁻¹ x₀) = 1
      rw [homNorm_dilation (inv_pos.mpr hpos).le, inv_mul_cancel₀ hpos.ne']
    have hS_comp : IsCompact S := (isCompact_closedHomBall 1).of_isClosed_subset
      (isClosed_eq continuous_homNorm continuous_const) fun z hz ↦ le_of_eq hz
    obtain ⟨z₁, hz₁, hmin⟩ := hS_comp.exists_isMinOn hS_ne hN.continuous.continuousOn
    obtain ⟨z₂, hz₂, hmax⟩ := hS_comp.exists_isMaxOn hS_ne hN.continuous.continuousOn
    have hz₁_ne : z₁ ≠ 1 := by
      intro h; have : homNorm z₁ = 1 := hz₁; rw [h, homNorm_one] at this; norm_num at this
    have hc₁_pos : 0 < N z₁ := hN.pos_iff.mpr hz₁_ne
    refine ⟨N z₁, N z₂, hc₁_pos, hmax hz₁, fun x ↦ ?_⟩
    by_cases hx : x = 1
    · simp [hx, hN.map_one]
    · have hx_pos : 0 < homNorm x := lt_of_le_of_ne (homNorm_nonneg x)
        (Ne.symm (homNorm_eq_zero_iff.not.mpr hx))
      let z : G := HomogeneousGroup.dilation (homNorm x)⁻¹ x
      have hz : z ∈ S := by
        change homNorm (HomogeneousGroup.dilation (homNorm x)⁻¹ x) = 1
        rw [homNorm_dilation (inv_pos.mpr hx_pos).le, inv_mul_cancel₀ hx_pos.ne']
      have hlo : N z₁ ≤ (homNorm x)⁻¹ * N x := by
        simpa [z, hN.dilation (inv_pos.mpr hx_pos)] using hmin hz
      have hhi : (homNorm x)⁻¹ * N x ≤ N z₂ := by
        simpa [z, hN.dilation (inv_pos.mpr hx_pos)] using hmax hz
      exact ⟨(le_inv_mul_iff₀ hx_pos).mp hlo |>.trans_eq' (mul_comm _ _),
        (inv_mul_le_iff₀ hx_pos).mp hhi |>.trans_eq (mul_comm _ _)⟩

include hN in
/-- Every closed $N$-ball `closedQuasiBall N r` is compact. -/
theorem IsHomogQuasiNorm.isCompact_closedQuasiBall (r : ℝ) : IsCompact (closedQuasiBall N r) := by
  obtain ⟨c₁, _, hc₁, _, hbound⟩ := hN.exists_pos_le_and_le_homNorm
  refine (isCompact_closedHomBall (r / c₁)).of_isClosed_subset
    (hN.isClosed_closedQuasiBall r) fun x hx ↦ ?_
  exact (le_div_iff₀ hc₁).mpr ((mul_comm (homNorm x) c₁).trans_le ((hbound x).1.trans hx))

include hN in
/-- Every $N$-sphere `quasiSphere N r` is compact. -/
theorem IsHomogQuasiNorm.isCompact_quasiSphere (r : ℝ) : IsCompact (quasiSphere N r) :=
  (hN.isCompact_closedQuasiBall r).of_isClosed_subset (hN.isClosed_quasiSphere r)
    fun _ hx ↦ le_of_eq hx

include hN in
/-- The unit $N$-sphere `unitQuasiSphere N` is compact. -/
theorem IsHomogQuasiNorm.isCompact_unitQuasiSphere : IsCompact (unitQuasiSphere N) :=
  hN.isCompact_quasiSphere 1

include hN in
/-- **Automatic quasi-triangle inequality**: every continuous homogeneous quasi-norm satisfies
$N(x y) \le C (N(x) + N(y))$ for some uniform $C \ge 1$. -/
theorem IsHomogQuasiNorm.exists_quasiTriangle :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : G, N (x * y) ≤ C * (N x + N y) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbound⟩ := hN.exists_pos_le_and_le_homNorm
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  refine ⟨max 1 ((c₂ / c₁) * quasiTriangleConst G), le_max_left _ _, fun x y ↦ ?_⟩
  have h1 := (hbound (x * y)).2
  have h2 := mul_le_mul_of_nonneg_left (homNorm_mul_le x y) hc₂.le
  have h3 : homNorm x + homNorm y ≤ (N x + N y) / c₁ := by
    rw [le_div_iff₀ hc₁, add_mul]
    exact add_le_add ((hbound x).1.trans_eq' (mul_comm _ _))
      ((hbound y).1.trans_eq' (mul_comm _ _))
  have hC0 : 0 ≤ quasiTriangleConst G := quasiTriangleConst_pos.le
  have h4 : c₂ * (quasiTriangleConst G * (homNorm x + homNorm y)) ≤
      (c₂ / c₁) * quasiTriangleConst G * (N x + N y) := by
    calc c₂ * (quasiTriangleConst G * (homNorm x + homNorm y))
      _ ≤ c₂ * (quasiTriangleConst G * ((N x + N y) / c₁)) := by gcongr
      _ = (c₂ / c₁) * quasiTriangleConst G * (N x + N y) := by ring
  have h5 : (c₂ / c₁) * quasiTriangleConst G * (N x + N y) ≤
      max 1 ((c₂ / c₁) * quasiTriangleConst G) * (N x + N y) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg (hN.nonneg x) (hN.nonneg y))
  exact h1.trans (h2.trans (h4.trans h5))

include hN in
/-- On a nontrivial homogeneous group, the unit $N$-sphere `unitQuasiSphere N` is nonempty. -/
theorem IsHomogQuasiNorm.unitQuasiSphere_nonempty [Nontrivial G] :
    (unitQuasiSphere N).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (1 : G)
  have hpos : 0 < N x₀ := hN.pos_iff.mpr hx₀
  refine ⟨HomogeneousGroup.dilation (N x₀)⁻¹ x₀, ?_⟩
  rw [mem_unitQuasiSphere, hN.dilation (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

include hN in
/-- Every open $N$-ball of positive radius has strictly positive Haar measure. -/
theorem IsHomogQuasiNorm.haarMeasure_quasiBall_pos {r : ℝ} (hr : 0 < r) :
    0 < haarMeasure G (originQuasiBall N r) :=
  (hN.isOpen_quasiBall r).measure_pos (haarMeasure G) ⟨1, by simpa [hN.map_one] using hr⟩

include hN in
/-- Every closed $N$-ball has finite Haar measure. -/
theorem IsHomogQuasiNorm.haarMeasure_closedQuasiBall_lt_top (r : ℝ) :
    haarMeasure G (closedQuasiBall N r) < ⊤ :=
  (hN.isCompact_closedQuasiBall r).measure_lt_top

include hN in
/-- Exact Haar volume scaling for open $N$-balls: $\mu(B_N(r)) = r^Q \mu(B_N(1))$. -/
theorem IsHomogQuasiNorm.haarMeasure_quasiBall {r : ℝ} (hr : 0 < r) :
    haarMeasure G (originQuasiBall N r) =
      ENNReal.ofReal (r ^ homDim G) * haarMeasure G (originQuasiBall N 1) := by
  nth_rw 1 [← mul_one r]
  rw [← hN.dilation_image_quasiBall hr 1, haarMeasure_image_dilation hr]

private theorem haarMeasure_closedQuasiBall_aux (hN : IsHomogQuasiNorm N) {r : ℝ} (hr : 0 < r) :
    haarMeasure G (closedQuasiBall N r) =
      ENNReal.ofReal (r ^ homDim G) * haarMeasure G (closedQuasiBall N 1) := by
  nth_rw 1 [← mul_one r]
  rw [← hN.dilation_image_closedQuasiBall hr 1, haarMeasure_image_dilation hr]

include hN in
/-- For every $r > 0$, the open and closed $N$-balls have equal Haar measure. -/
theorem IsHomogQuasiNorm.haarMeasure_quasiBall_eq_closedQuasiBall {r : ℝ} (hr : 0 < r) :
    haarMeasure G (originQuasiBall N r) = haarMeasure G (closedQuasiBall N r) := by
  suffices h1 : haarMeasure G (originQuasiBall N 1) = haarMeasure G (closedQuasiBall N 1) by
    rw [hN.haarMeasure_quasiBall hr, haarMeasure_closedQuasiBall_aux hN hr, h1]
  let B : ℕ → Set G := fun k ↦ closedQuasiBall N (1 - 1 / ((k : ℝ) + 2))
  have hB_mono : Monotone B := fun i j hij x hx ↦ by
    have hij' : ((i : ℝ) + 2) ≤ (j : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hij 2
    have hdiv : 1 / ((j : ℝ) + 2) ≤ 1 / ((i : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) hij'
    exact (mem_closedQuasiBall.mp hx).trans (by linarith)
  have hB_union : originQuasiBall N 1 = ⋃ k : ℕ, B k := by
    ext x; simp only [mem_quasiBall, mem_iUnion, B, mem_closedQuasiBall]; constructor
    · intro hx
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      refine ⟨k, ?_⟩
      have hlt : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    · rintro ⟨k, hk⟩
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith
  have htend_meas :
      Tendsto (fun k : ℕ ↦ haarMeasure G (B k)) atTop
        (𝓝 (haarMeasure G (originQuasiBall N 1))) := by
    rw [hB_union]; exact tendsto_measure_iUnion_atTop hB_mono
  have htend_rhs :
      Tendsto (fun k : ℕ ↦
        ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) ^ homDim G) * haarMeasure G (closedQuasiBall N 1))
        atTop (𝓝 (1 * haarMeasure G (closedQuasiBall N 1))) := by
    have htend_base : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2) : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    have htend_pow :
        Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) ^ homDim G) atTop (𝓝 ((1 : ℝ) ^ homDim G)) :=
      (Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)).tendsto.comp htend_base
    have htend_enn :
        Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) ^ homDim G)) atTop (𝓝 1) := by
      simpa [Function.comp_def, ENNReal.ofReal_one, Real.one_rpow] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_pow
    exact ENNReal.Tendsto.mul_const htend_enn (Or.inl one_ne_zero)
  have htend_eq :
      (fun k : ℕ ↦ haarMeasure G (B k)) =
        (fun k : ℕ ↦ ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) ^ homDim G) *
          haarMeasure G (closedQuasiBall N 1)) := by
    ext k
    have hk_pos : 0 < (1 - 1 / ((k : ℝ) + 2) : ℝ) := by
      have : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    exact haarMeasure_closedQuasiBall_aux hN hk_pos
  rw [htend_eq] at htend_meas
  simpa using tendsto_nhds_unique htend_meas htend_rhs

include hN in
/-- Exact Haar volume scaling for closed $N$-balls: $\mu(\overline{B}_N(r)) = r^Q \mu(B_N(1))$. -/
theorem IsHomogQuasiNorm.haarMeasure_closedQuasiBall {r : ℝ} (hr : 0 < r) :
    haarMeasure G (closedQuasiBall N r) =
      ENNReal.ofReal (r ^ homDim G) * haarMeasure G (originQuasiBall N 1) := by
  rw [← hN.haarMeasure_quasiBall_eq_closedQuasiBall hr, hN.haarMeasure_quasiBall hr]

end BasicLemmas

/-- On any nontrivial homogeneous group, the identity singleton $\{1\}$ has Haar measure zero. -/
theorem haarMeasure_singleton_one_eq_zero [Nontrivial G] :
    haarMeasure G ({1} : Set G) = 0 := by
  have hdim : 0 < dim G := dim_pos (G := G)
  have : Nonempty (Fin (dim G)) := ⟨⟨0, hdim⟩⟩
  have : T2Space G := t2Space G
  rw [haarMeasure_def,
    Measure.map_apply coords.symm.continuous.measurable (isClosed_singleton.measurableSet)]
  have hpre : (coords (G := G)).symm ⁻¹' ({1} : Set G) = {0} := by
    ext u
    simp only [mem_preimage, mem_singleton_iff, ← coords_eq_zero_iff, coords.apply_symm_apply]
  rw [hpre]; exact measure_singleton 0

section SphereAndHomeomorph

variable {N : G → ℝ} (hN : IsHomogQuasiNorm N)

include hN in
/-- On any nontrivial homogeneous group, every $N$-sphere $\Sigma_N(r)$ ($r \in \mathbb{R}$) has
Haar measure zero. -/
theorem IsHomogQuasiNorm.haarMeasure_quasiSphere_eq_zero [Nontrivial G] (r : ℝ) :
    haarMeasure G (quasiSphere N r) = 0 := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hempty : quasiSphere N r = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ not_lt.mpr (hN.nonneg x) (hx ▸ hr)
    rw [hempty, measure_empty]
  · have hzero : quasiSphere N 0 = {1} := by
      ext x; simp [hN.eq_zero_iff]
    rw [hzero]; exact haarMeasure_singleton_one_eq_zero
  · have hdiff : quasiSphere N r = closedQuasiBall N r \ originQuasiBall N r := by
      ext x; simp [le_antisymm_iff]
    have hsub : originQuasiBall N r ⊆ closedQuasiBall N r :=
      fun _ hx ↦ le_of_lt (mem_quasiBall.mp hx)
    rw [hdiff, measure_sdiff hsub (hN.measurableSet_quasiBall r).nullMeasurableSet
        ((hN.haarMeasure_quasiBall_eq_closedQuasiBall hr).symm ▸
          (hN.haarMeasure_closedQuasiBall_lt_top r).ne),
      hN.haarMeasure_quasiBall_eq_closedQuasiBall hr, tsub_self]

/-! ### Polar Homeomorphism -/

end SphereAndHomeomorph

/-- Joint continuity of the dilation action `(r, x) ↦ dilation r x` on `ℝ × G`. -/
theorem continuous_prod_dilation :
    Continuous (fun p : ℝ × G ↦ dilation p.1 p.2) := by
  have h : (fun p : ℝ × G ↦ dilation p.1 p.2) =
      fun p ↦ coords.symm (fun i ↦ p.1 ^ weights (G := G) i * coords p.2 i) :=
    funext fun p ↦ dilation_def p.1 p.2
  rw [h]
  exact coords.symm.continuous.comp <| continuous_pi fun i ↦
    (continuous_fst.rpow_const fun _ ↦ Or.inr (weights_pos (G := G) i).le).mul
      ((continuous_apply i).comp (coords.continuous.comp continuous_snd))

/-- **Polar homeomorphism** $(0, \infty) \times \mathfrak{S}_N \xrightarrow{\sim} G \setminus \{1\}$
sending $(r, y) \mapsto \delta_r(y)$ with inverse
$x \mapsto (N(x), \delta_{N(x)^{-1}}(x))$. -/
noncomputable def IsHomogQuasiNorm.polarHomeomorph {N : G → ℝ} (hN : IsHomogQuasiNorm N) :
    (Ioi (0 : ℝ) × unitQuasiSphere N) ≃ₜ ({(1 : G)}ᶜ : Set G) where
  toFun p := ⟨HomogeneousGroup.dilation p.1.1 p.2.1,
    hN.ne_zero_iff.mp
      (((hN.dilation p.1.2 p.2.1).trans
        ((congrArg (p.1.1 * ·) p.2.2).trans (mul_one p.1.1))).symm ▸ p.1.2.out.ne')⟩
  invFun x :=
    (⟨N x.1, hN.pos_iff.mpr x.2⟩,
     ⟨HomogeneousGroup.dilation (N x.1)⁻¹ x.1,
       mem_unitQuasiSphere.mpr
         ((hN.dilation (inv_pos.mpr (hN.pos_iff.mpr x.2)) x.1).trans
           (inv_mul_cancel₀ (hN.ne_zero_iff.mpr x.2)))⟩)
  left_inv p :=
    Prod.ext
      (Subtype.ext
        ((hN.dilation p.1.2 p.2.1).trans ((congrArg (p.1.1 * ·) p.2.2).trans (mul_one p.1.1))))
      (Subtype.ext
        ((congrArg (HomogeneousGroup.dilation · (HomogeneousGroup.dilation p.1.1 p.2.1))
          (congrArg Inv.inv
            ((hN.dilation p.1.2 p.2.1).trans
              ((congrArg (p.1.1 * ·) p.2.2).trans (mul_one p.1.1))))).trans
          (dilation_inv_dilation p.1.2 p.2.1)))
  right_inv x := Subtype.ext (dilation_dilation_inv (hN.pos_iff.mpr x.2) x.1)
  continuous_toFun :=
    (HomogeneousGroup.continuous_prod_dilation.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  continuous_invFun :=
    ((hN.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      ((HomogeneousGroup.continuous_prod_dilation.comp
        (((hN.continuous.comp continuous_subtype_val).inv₀
          (fun x ↦ hN.ne_zero_iff.mpr x.2)).prodMk continuous_subtype_val)).subtype_mk _)

@[simp, grind =]
theorem IsHomogQuasiNorm.polarHomeomorph_apply {N : G → ℝ} (hN : IsHomogQuasiNorm N)
    (p : Ioi (0 : ℝ) × unitQuasiSphere N) :
    (hN.polarHomeomorph p : G) = HomogeneousGroup.dilation p.1.1 p.2.1 := rfl

@[simp, grind =]
theorem IsHomogQuasiNorm.polarHomeomorph_symm_apply_fst {N : G → ℝ} (hN : IsHomogQuasiNorm N)
    (x : ({(1 : G)}ᶜ : Set G)) :
    ((hN.polarHomeomorph.symm x).1 : ℝ) = N x.1 := rfl

@[simp, grind =]
theorem IsHomogQuasiNorm.polarHomeomorph_symm_apply_snd {N : G → ℝ} (hN : IsHomogQuasiNorm N)
    (x : ({(1 : G)}ᶜ : Set G)) :
    ((hN.polarHomeomorph.symm x).2 : G) = HomogeneousGroup.dilation (N x.1)⁻¹ x.1 := rfl

/-- Explicit pair decomposition of `polarHomeomorph.symm x`. -/
theorem IsHomogQuasiNorm.polarHomeomorph_symm_apply {N : G → ℝ} (hN : IsHomogQuasiNorm N)
    (x : ({(1 : G)}ᶜ : Set G)) :
    hN.polarHomeomorph.symm x =
      (⟨N x.1, hN.pos_iff.mpr x.2⟩,
       ⟨HomogeneousGroup.dilation (N x.1)⁻¹ x.1, by
         rw [mem_unitQuasiSphere, hN.dilation (inv_pos.mpr (hN.pos_iff.mpr x.2)),
           inv_mul_cancel₀ (hN.ne_zero_iff.mpr x.2)]⟩) := rfl

end GeneralQuasiNorm

/-! ### Finite Radon Surface Measure and Polar Integration -/

section PolarMeasure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
variable {N : G → ℝ}

/-- The canonical **surface measure** $\sigma_N$ on the unit $N$-sphere $\mathfrak{S}_N$,
defined by pushing forward `haarMeasure G` restricted to $\overline{B}_N(1) \setminus \{1\}$
along the angular retraction onto $\mathfrak{S}_N$ and scaling by $Q = \mathrm{homDim}\,G$. -/
noncomputable def quasiSphereMeasure (hN : IsHomogQuasiNorm N) : Measure (unitQuasiSphere N) :=
  ENNReal.ofReal (homDim G) •
    Measure.map (fun x : ({(1 : G)}ᶜ : Set G) ↦ (hN.polarHomeomorph.symm x).2)
      (((haarMeasure G).restrict (closedQuasiBall N 1 \ {1})).comap Subtype.val)

/-- Definitional unfolding of `HomogeneousGroup.quasiSphereMeasure`. -/
theorem quasiSphereMeasure_def (hN : IsHomogQuasiNorm N) :
    quasiSphereMeasure hN =
      ENNReal.ofReal (homDim G) •
        Measure.map (fun x : ({(1 : G)}ᶜ : Set G) ↦ (hN.polarHomeomorph.symm x).2)
          (((haarMeasure G).restrict (closedQuasiBall N 1 \ {1})).comap Subtype.val) := rfl

private theorem measurable_angularProj (hN : IsHomogQuasiNorm N) :
    Measurable (fun x : ({(1 : G)}ᶜ : Set G) ↦ (hN.polarHomeomorph.symm x).2) :=
  (continuous_snd.comp hN.polarHomeomorph.symm.continuous).measurable

private theorem measurableSet_compl_one : MeasurableSet ({(1 : G)}ᶜ : Set G) := by
  have : T2Space G := t2Space G
  exact isClosed_singleton.measurableSet.compl

private def unitCone (N : G → ℝ) (E : Set (unitQuasiSphere N)) : Set G :=
  {x : G | 0 < N x ∧ N x ≤ 1 ∧ dilation (N x)⁻¹ x ∈ (Subtype.val '' E)}

private theorem measurableSet_unitCone (hN : IsHomogQuasiNorm N) {E : Set (unitQuasiSphere N)}
    (hE : MeasurableSet E) : MeasurableSet (unitCone N E) := by
  have heq : unitCone N E =
      Subtype.val '' (((fun x : ({(1 : G)}ᶜ : Set G) ↦ (hN.polarHomeomorph.symm x).2) ⁻¹' E) ∩
        (Subtype.val ⁻¹' closedQuasiBall N 1)) := by
    ext x; constructor
    · rintro ⟨hx0, hx1, ⟨y, hyE, hy_eq⟩⟩
      have hxne : x ≠ 1 := hN.pos_iff.mp hx0
      have hxmem : x ∈ ({(1 : G)}ᶜ : Set G) := hxne
      refine ⟨⟨x, hxmem⟩, ⟨?_, hx1⟩, rfl⟩
      have hcoe : (hN.polarHomeomorph.symm ⟨x, hxmem⟩).2 = y := Subtype.ext hy_eq.symm
      change (hN.polarHomeomorph.symm ⟨x, hxmem⟩).2 ∈ E
      rwa [hcoe]
    · rintro ⟨⟨x, hxne⟩, ⟨hxE, hx1⟩, rfl⟩
      exact ⟨hN.pos_iff.mpr hxne, hx1, ⟨_, hxE, rfl⟩⟩
  rw [heq]
  have hcomp :
      MeasurableSet
        ((fun x : ({(1 : G)}ᶜ : Set G) ↦ (hN.polarHomeomorph.symm x).2) ⁻¹' E ∩
          (Subtype.val ⁻¹' closedQuasiBall N 1)) :=
    (hE.preimage (measurable_angularProj hN)).inter
      ((hN.measurableSet_closedQuasiBall 1).preimage measurable_subtype_coe)
  exact (MeasurableEmbedding.subtype_coe measurableSet_compl_one).measurableSet_image.mpr hcomp

/-- Evaluation of `quasiSphereMeasure hN` on any Borel subset $E \subseteq \mathfrak{S}_N$ via its
unit cone $\{x \in G : 0 < N(x) \le 1,\, \delta_{N(x)^{-1}}(x) \in E\}$. -/
theorem quasiSphereMeasure_apply (hN : IsHomogQuasiNorm N) {E : Set (unitQuasiSphere N)}
    (hE : MeasurableSet E) :
    quasiSphereMeasure hN E =
      ENNReal.ofReal (homDim G) *
        haarMeasure G {x : G | 0 < N x ∧ N x ≤ 1 ∧ dilation (N x)⁻¹ x ∈ (Subtype.val '' E)} := by
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_compl_one (G := G))
  rw [quasiSphereMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_angularProj hN) hE, hemb.comap_apply,
    Measure.restrict_apply (hemb.measurableSet_image.mpr (hE.preimage (measurable_angularProj hN)))]
  congr 2
  ext x; constructor
  · rintro ⟨⟨⟨y, hyne⟩, hyE, rfl⟩, hy1, _⟩
    exact ⟨hN.pos_iff.mpr hyne, hy1, ⟨_, hyE, rfl⟩⟩
  · rintro ⟨hx0, hx1, ⟨y, hyE, hy_eq⟩⟩
    have hxne : x ≠ 1 := hN.pos_iff.mp hx0
    have hxmem : x ∈ ({(1 : G)}ᶜ : Set G) := hxne
    refine ⟨⟨⟨x, hxmem⟩, ?_, rfl⟩, hx1, hxne⟩
    have hcoe : (hN.polarHomeomorph.symm ⟨x, hxmem⟩).2 = y := Subtype.ext hy_eq.symm
    change (hN.polarHomeomorph.symm ⟨x, hxmem⟩).2 ∈ E
    rwa [hcoe]

/-- `quasiSphereMeasure hN` is a finite Borel measure on `unitQuasiSphere N`. -/
theorem isFiniteMeasure_quasiSphereMeasure (hN : IsHomogQuasiNorm N) :
    IsFiniteMeasure (quasiSphereMeasure hN) := by
  refine ⟨?_⟩
  rw [quasiSphereMeasure_apply hN MeasurableSet.univ]
  have hsub :
      {x : G | 0 < N x ∧ N x ≤ 1 ∧
        dilation (N x)⁻¹ x ∈ (Subtype.val '' (univ : Set (unitQuasiSphere N)))} ⊆
      closedQuasiBall N 1 := by
    intro _ hx; exact hx.2.1
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((measure_mono hsub).trans_lt (hN.haarMeasure_closedQuasiBall_lt_top 1))

/-- Typeclass instance registering finiteness of `quasiSphereMeasure hN`. -/
instance instIsFiniteMeasureQuasiSphereMeasure (hN : IsHomogQuasiNorm N) :
    IsFiniteMeasure (quasiSphereMeasure hN) := isFiniteMeasure_quasiSphereMeasure hN

/-- `quasiSphereMeasure hN` is a regular Borel (Radon) measure on `unitQuasiSphere N`. -/
theorem regular_quasiSphereMeasure (hN : IsHomogQuasiNorm N) :
    (quasiSphereMeasure hN).Regular := by
  have : PseudoMetrizableSpace G := coords.isEmbedding.pseudoMetrizableSpace
  have : CompactSpace (unitQuasiSphere N) :=
    isCompact_iff_compactSpace.mp hN.isCompact_unitQuasiSphere
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

/-- Total mass of `quasiSphereMeasure hN` on a nontrivial homogeneous group equals
$Q \cdot \mu(\overline{B}_N(1))$. -/
theorem quasiSphereMeasure_univ [Nontrivial G] (hN : IsHomogQuasiNorm N) :
    quasiSphereMeasure hN univ =
      ENNReal.ofReal (homDim G) * haarMeasure G (closedQuasiBall N 1) := by
  rw [quasiSphereMeasure_apply hN MeasurableSet.univ]
  have heq :
      {x : G | 0 < N x ∧ N x ≤ 1 ∧
        dilation (N x)⁻¹ x ∈ (Subtype.val '' (univ : Set (unitQuasiSphere N)))} =
      closedQuasiBall N 1 \ {1} := by
    ext x
    constructor
    · rintro ⟨hx0, hx1, _⟩; exact ⟨hx1, hN.pos_iff.mp hx0⟩
    · rintro ⟨hx1, hxne⟩
      have hx0 : 0 < N x := hN.pos_iff.mpr hxne
      refine ⟨hx0, hx1, ⟨dilation (N x)⁻¹ x, ?_⟩, mem_univ _, rfl⟩
      rw [mem_unitQuasiSphere, hN.dilation (inv_pos.mpr hx0), inv_mul_cancel₀ hx0.ne']
  rw [heq, measure_sdiff_null haarMeasure_singleton_one_eq_zero]

/-- Total mass of `quasiSphereMeasure hN` equals $Q \cdot \mu(B_N(1))$ when $G$ is nontrivial. -/
theorem quasiSphereMeasure_univ_eq_quasiBall [Nontrivial G] (hN : IsHomogQuasiNorm N) :
    quasiSphereMeasure hN univ =
      ENNReal.ofReal (homDim G) * haarMeasure G (originQuasiBall N 1) := by
  rw [quasiSphereMeasure_univ hN, hN.haarMeasure_quasiBall_eq_closedQuasiBall zero_lt_one]

/-- On a nontrivial homogeneous group, `quasiSphereMeasure hN` has strictly positive total mass. -/
theorem quasiSphereMeasure_univ_pos [Nontrivial G] (hN : IsHomogQuasiNorm N) :
    0 < quasiSphereMeasure hN univ := by
  rw [quasiSphereMeasure_univ_eq_quasiBall hN]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (homDim_pos (G := G))).ne'
    (hN.haarMeasure_quasiBall_pos zero_lt_one).ne'

/-- `quasiSphereMeasure hN` has finite total mass. -/
theorem quasiSphereMeasure_univ_ne_top (hN : IsHomogQuasiNorm N) :
    quasiSphereMeasure hN univ ≠ ⊤ :=
  (measure_lt_top (quasiSphereMeasure hN) univ).ne

private theorem setLIntegral_Ioc_rpow_homDim_sub_one [Nontrivial G] {b : ℝ} (hb : 0 ≤ b) :
    ∫⁻ r in Ioc (0 : ℝ) b, ENNReal.ofReal (r ^ (homDim G - 1)) =
      ENNReal.ofReal (b ^ homDim G / homDim G) := by
  have hQ : 0 < homDim G := homDim_pos (G := G)
  have hint : IntervalIntegrable (fun r : ℝ ↦ r ^ (homDim G - 1)) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hnn : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) b), 0 ≤ r ^ (homDim G - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact Real.rpow_nonneg hr.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn, ← intervalIntegral.integral_of_le hb,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hQ.ne', sub_zero]

variable (G) in
private noncomputable def radialMeasure : Measure (Ioi (0 : ℝ)) :=
  (volume.comap Subtype.val).withDensity fun r ↦ ENNReal.ofReal (r.1 ^ (homDim G - 1))

private theorem radialMeasure_apply_Iio [Nontrivial G] (x : Ioi (0 : ℝ)) :
    radialMeasure G (Iio x) = ENNReal.ofReal (x.1 ^ homDim G / homDim G) := by
  rw [radialMeasure, withDensity_apply _ measurableSet_Iio,
    setLIntegral_subtype measurableSet_Ioi _ fun a : ℝ ↦ ENNReal.ofReal (a ^ (homDim G - 1)),
    image_subtype_val_Ioi_Iio, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    setLIntegral_Ioc_rpow_homDim_sub_one x.2.out.le]

variable (G) in
private noncomputable def finiteSpanningSetsIn_radialMeasure [Nontrivial G] :
    (radialMeasure G).FiniteSpanningSetsIn (range Iio) where
  set k := Iio ⟨(k : ℝ) + 1, mem_Ioi.2 (Nat.cast_add_one_pos k)⟩
  set_mem _ := mem_range_self _
  finite k := by rw [radialMeasure_apply_Iio]; exact ENNReal.ofReal_lt_top
  spanning := iUnion_eq_univ_iff.2 fun x ↦ ⟨⌊x.1⌋₊, Nat.lt_floor_add_one x.1⟩

private theorem measurePreserving_polarHomeomorph [Nontrivial G] (hN : IsHomogQuasiNorm N) :
    have _ : SigmaFinite (radialMeasure G) := (finiteSpanningSetsIn_radialMeasure G).sigmaFinite
    MeasurePreserving hN.polarHomeomorph
      ((radialMeasure G).prod (quasiSphereMeasure hN))
      ((haarMeasure G).comap Subtype.val) := by
  have _ : SigmaFinite (radialMeasure G) := (finiteSpanningSetsIn_radialMeasure G).sigmaFinite
  have hmap : (radialMeasure G).prod (quasiSphereMeasure hN) =
      Measure.map hN.polarHomeomorph.symm ((haarMeasure G).comap Subtype.val) := by
    refine Measure.prod_eq_generateFrom
      ((borel_eq_generateFrom_Iio _).symm.trans BorelSpace.measurable_eq.symm)
      MeasurableSpace.generateFrom_measurableSet isPiSystem_Iio
      MeasurableSpace.isPiSystem_measurableSet
      (finiteSpanningSetsIn_radialMeasure G) (quasiSphereMeasure hN).toFiniteSpanningSetsIn
      fun s hs E hE ↦ ?_
    rcases hs with ⟨r, rfl⟩
    have hr : 0 < r.1 := r.2
    have hQ : 0 < homDim G := homDim_pos (G := G)
    have hemb := MeasurableEmbedding.subtype_coe (measurableSet_compl_one (G := G))
    rw [(Homeomorph.measurableEmbedding _).map_apply, hemb.comap_apply,
      radialMeasure_apply_Iio, quasiSphereMeasure_apply hN hE]
    have himg : Subtype.val '' (hN.polarHomeomorph.symm ⁻¹' (Iio r ×ˢ E)) =
        dilation r.1 '' {z : G | 0 < N z ∧ N z < 1 ∧ dilation (N z)⁻¹ z ∈ (Subtype.val '' E)} := by
      ext x; constructor
      · rintro ⟨⟨x, hxne⟩, hx, rfl⟩
        rcases hx with ⟨hxr, hxE⟩
        have hx0 : 0 < N x := hN.pos_iff.mpr hxne
        refine ⟨dilation r.1⁻¹ x, ⟨?_, ?_, ?_⟩, dilation_dilation_inv hr x⟩
        · rw [hN.dilation (inv_pos.mpr hr)]; positivity
        · rw [hN.dilation (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_one]; exact hxr
        · have hNrx : N (dilation r.1⁻¹ x) = r.1⁻¹ * N x := hN.dilation (inv_pos.mpr hr) x
          rw [hNrx, mul_inv_rev, inv_inv, ← dilation_dilation (inv_pos.mpr hx0) hr,
            dilation_dilation_inv hr x]
          exact ⟨(hN.polarHomeomorph.symm ⟨x, hxne⟩).2, hxE, rfl⟩
      · rintro ⟨z, ⟨hz0, hz1, ⟨y, hyE, hy_eq⟩⟩, rfl⟩
        have hNz_pos : 0 < N (dilation r.1 z) := by rw [hN.dilation hr]; positivity
        have hxne : dilation r.1 z ≠ 1 := hN.pos_iff.mp hNz_pos
        refine ⟨⟨dilation r.1 z, hxne⟩, ⟨?_, ?_⟩, rfl⟩
        · change N (dilation r.1 z) < r.1
          rw [hN.dilation hr]; exact mul_lt_of_lt_one_right hr hz1
        · have hcoe : (hN.polarHomeomorph.symm ⟨dilation r.1 z, hxne⟩).2 = y := by
            ext; change dilation (N (dilation r.1 z))⁻¹ (dilation r.1 z) = y.1
            rw [hN.dilation hr, mul_inv_rev,
              ← dilation_dilation (inv_pos.mpr hz0) (inv_pos.mpr hr),
              dilation_inv_dilation hr z]
            exact hy_eq.symm
          rwa [hcoe]
    have hdiff :
        haarMeasure G {z : G | 0 < N z ∧ N z < 1 ∧ dilation (N z)⁻¹ z ∈ (Subtype.val '' E)} =
        haarMeasure G {z : G | 0 < N z ∧ N z ≤ 1 ∧ dilation (N z)⁻¹ z ∈ (Subtype.val '' E)} := by
      refine le_antisymm (measure_mono fun z hz ↦ ⟨hz.1, hz.2.1.le, hz.2.2⟩) ?_
      have hsub : {z : G | 0 < N z ∧ N z ≤ 1 ∧ dilation (N z)⁻¹ z ∈ (Subtype.val '' E)} ⊆
          {z : G | 0 < N z ∧ N z < 1 ∧ dilation (N z)⁻¹ z ∈ (Subtype.val '' E)} ∪
            quasiSphere N 1 := by
        intro z hz
        rcases hz.2.1.eq_or_lt with h1 | hlt
        · exact Or.inr h1
        · exact Or.inl ⟨hz.1, hlt, hz.2.2⟩
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans
        (by rw [hN.haarMeasure_quasiSphere_eq_zero 1, add_zero]))
    rw [himg, haarMeasure_image_dilation hr, hdiff, ← mul_assoc,
      ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hr.le _) hQ.le),
      div_mul_cancel₀ _ hQ.ne']
  refine ⟨hN.polarHomeomorph.continuous.measurable, ?_⟩
  calc Measure.map hN.polarHomeomorph ((radialMeasure G).prod (quasiSphereMeasure hN))
    _ = Measure.map hN.polarHomeomorph
          (Measure.map hN.polarHomeomorph.symm ((haarMeasure G).comap Subtype.val)) := by
        rw [hmap]
    _ = (haarMeasure G).comap Subtype.val := by
        rw [Measure.map_map hN.polarHomeomorph.continuous.measurable
          hN.polarHomeomorph.symm.continuous.measurable]
        simp

private theorem restrict_compl_one_haarMeasure [Nontrivial G] :
    (haarMeasure G).restrict ({(1 : G)}ᶜ) = haarMeasure G :=
  Measure.restrict_eq_self_of_ae_mem (by
    simp only [ae_iff, mem_compl_iff, mem_singleton_iff, not_not]
    exact haarMeasure_singleton_one_eq_zero)

/-- Measurability of the radial slice $r \mapsto \int_{\mathfrak{S}_N} f(\delta_r y)\,d\sigma_N(y)$
for any measurable $f : G \to [0, \infty]$. -/
theorem measurable_lintegral_dilation (hN : IsHomogQuasiNorm N) {f : G → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable
      (fun r : ℝ ↦ ∫⁻ y : unitQuasiSphere N, f (dilation r y.1) ∂quasiSphereMeasure hN) := by
  have hprod : Measurable (fun p : ℝ × unitQuasiSphere N ↦ f (dilation p.1 p.2.1)) :=
    hf.comp (continuous_prod_dilation.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).measurable
  exact hprod.lintegral_prod_right'

/-- A.e.-measurability on $(0, \infty)$ of the radial slice for any a.e.-measurable $f$. -/
theorem aemeasurable_lintegral_dilation [Nontrivial G] (hN : IsHomogQuasiNorm N) {f : G → ℝ≥0∞}
    (hf : AEMeasurable f (haarMeasure G)) :
    AEMeasurable (fun r : ℝ ↦ ∫⁻ y : unitQuasiSphere N, f (dilation r y.1) ∂quasiSphereMeasure hN)
      (volume.restrict (Ioi (0 : ℝ))) := by
  have _ : SigmaFinite (radialMeasure G) := (finiteSpanningSetsIn_radialMeasure G).sigmaFinite
  let g : G → ℝ≥0∞ := hf.mk f
  have hg_meas : Measurable g := hf.measurable_mk
  have hfg_comap : (fun x : ({(1 : G)}ᶜ : Set G) ↦ f x.1) =ᵐ[(haarMeasure G).comap Subtype.val]
      (fun x ↦ g x.1) := by
    have hemb := MeasurableEmbedding.subtype_coe (measurableSet_compl_one (G := G))
    rw [Filter.EventuallyEq, ae_iff]
    refine le_antisymm ?_ bot_le
    calc ((haarMeasure G).comap Subtype.val) {x : ({(1 : G)}ᶜ : Set G) | ¬f x.1 = g x.1}
      _ = haarMeasure G
            (Subtype.val '' {x : ({(1 : G)}ᶜ : Set G) | f x.1 ≠ g x.1}) :=
          hemb.comap_apply (haarMeasure G) _
      _ ≤ haarMeasure G {x : G | f x ≠ g x} := by
          refine measure_mono ?_; rintro _ ⟨x, hx, rfl⟩; exact hx
      _ = 0 := ae_iff.mp hf.ae_eq_mk
  have hmp := measurePreserving_polarHomeomorph hN
  have hprod_ae :
      (fun p : Ioi (0 : ℝ) × unitQuasiSphere N ↦ f (dilation p.1.1 p.2.1))
        =ᵐ[(radialMeasure G).prod (quasiSphereMeasure hN)]
      (fun p ↦ g (dilation p.1.1 p.2.1)) :=
    hmp.quasiMeasurePreserving.ae_eq_comp hfg_comap
  have hrad_ae :
      (fun r : Ioi (0 : ℝ) ↦
        ∫⁻ y : unitQuasiSphere N, f (dilation r.1 y.1) ∂quasiSphereMeasure hN)
        =ᵐ[radialMeasure G]
      (fun r : Ioi (0 : ℝ) ↦
        ∫⁻ y : unitQuasiSphere N, g (dilation r.1 y.1) ∂quasiSphereMeasure hN) :=
    (Measure.ae_ae_of_ae_prod hprod_ae).mono fun _ hr ↦ lintegral_congr_ae hr
  have hd_meas : Measurable (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.1 ^ (homDim G - 1))) :=
    (measurable_subtype_coe.pow_const _).ennreal_ofReal
  have hd_ne : ∀ᵐ r ∂(volume.comap Subtype.val), ENNReal.ofReal (r.1 ^ (homDim G - 1)) ≠ 0 :=
    Eventually.of_forall fun r ↦ (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos r.2 _)).ne'
  have hvol_ae := (withDensity_ae_eq hd_meas.aemeasurable hd_ne).mp hrad_ae
  have hres_ae :
      (fun r : ℝ ↦ ∫⁻ y : unitQuasiSphere N, f (dilation r y.1) ∂quasiSphereMeasure hN)
        =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun r : ℝ ↦ ∫⁻ y : unitQuasiSphere N, g (dilation r y.1) ∂quasiSphereMeasure hN) := by
    rw [← map_comap_subtype_coe measurableSet_Ioi]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).ae_map_iff.mpr hvol_ae
  exact (measurable_lintegral_dilation hN hg_meas).aemeasurable.congr hres_ae.symm

/-- **Polar Lebesgue integration formula**: on any nontrivial homogeneous group $G$, for every
measurable $f : G \to [0, \infty]$,
$\int_G f\,d\mu =
  \int_0^\infty \bigl(\int_{\mathfrak{S}_N} f(\delta_r y)\,d\sigma_N(y)\bigr) r^{Q-1}\,dr$. -/
theorem lintegral_eq_polar_quasiSphere [Nontrivial G] (hN : IsHomogQuasiNorm N) {f : G → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂haarMeasure G =
      ∫⁻ r in Ioi (0 : ℝ),
        (∫⁻ y : unitQuasiSphere N, f (dilation r y.1) ∂quasiSphereMeasure hN) *
          ENNReal.ofReal (r ^ (homDim G - 1)) := by
  have _ : SigmaFinite (radialMeasure G) := (finiteSpanningSetsIn_radialMeasure G).sigmaFinite
  have hcompl : MeasurableSet ({(1 : G)}ᶜ : Set G) := measurableSet_compl_one
  have hmp := measurePreserving_polarHomeomorph hN
  have hcomp_meas :
      Measurable (fun p : Ioi (0 : ℝ) × unitQuasiSphere N ↦ f (dilation p.1.1 p.2.1)) :=
    hf.comp (continuous_subtype_val.comp hN.polarHomeomorph.continuous).measurable
  have hd_meas : Measurable (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.1 ^ (homDim G - 1))) :=
    (measurable_subtype_coe.pow_const _).ennreal_ofReal
  have hs_meas : Measurable (fun r : Ioi (0 : ℝ) ↦
      ∫⁻ y : unitQuasiSphere N, f (dilation r.1 y.1) ∂quasiSphereMeasure hN) :=
    (measurable_lintegral_dilation hN hf).comp measurable_subtype_coe
  calc ∫⁻ x, f x ∂haarMeasure G
    _ = ∫⁻ x, f x ∂((haarMeasure G).restrict ({(1 : G)}ᶜ)) := by
        rw [restrict_compl_one_haarMeasure]
    _ = ∫⁻ x : ({(1 : G)}ᶜ : Set G), f x.1 ∂((haarMeasure G).comap Subtype.val) :=
        (lintegral_subtype_comap hcompl f).symm
    _ = ∫⁻ p : Ioi (0 : ℝ) × unitQuasiSphere N,
          f (dilation p.1.1 p.2.1) ∂((radialMeasure G).prod (quasiSphereMeasure hN)) :=
        (hmp.lintegral_comp_emb hN.polarHomeomorph.measurableEmbedding (fun x ↦ f x.1)).symm
    _ = ∫⁻ r : Ioi (0 : ℝ), ∫⁻ y : unitQuasiSphere N, f (dilation r.1 y.1) ∂quasiSphereMeasure hN
          ∂radialMeasure G :=
        lintegral_prod _ hcomp_meas.aemeasurable
    _ = ∫⁻ r : Ioi (0 : ℝ),
          (∫⁻ y : unitQuasiSphere N, f (dilation r.1 y.1) ∂quasiSphereMeasure hN) *
            ENNReal.ofReal (r.1 ^ (homDim G - 1)) ∂(volume.comap Subtype.val) := by
        rw [radialMeasure, lintegral_withDensity_eq_lintegral_mul _ hd_meas hs_meas]
        simp_rw [Pi.mul_apply, mul_comm (ENNReal.ofReal _)]
    _ = ∫⁻ r in Ioi (0 : ℝ),
          (∫⁻ y : unitQuasiSphere N, f (dilation r y.1) ∂quasiSphereMeasure hN) *
            ENNReal.ofReal (r ^ (homDim G - 1)) :=
        lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ ↦ (∫⁻ y : unitQuasiSphere N, f (dilation r y.1) ∂quasiSphereMeasure hN) *
            ENNReal.ofReal (r ^ (homDim G - 1)))

/-- Variant of `lintegral_eq_polar_quasiSphere` placing the radial Jacobian weight $r^{Q-1}$
inside the inner spherical integral. -/
theorem lintegral_eq_polar_quasiSphere' [Nontrivial G] (hN : IsHomogQuasiNorm N) {f : G → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂haarMeasure G =
      ∫⁻ r in Ioi (0 : ℝ),
        ∫⁻ y : unitQuasiSphere N,
          f (dilation r y.1) * ENNReal.ofReal (r ^ (homDim G - 1)) ∂quasiSphereMeasure hN := by
  rw [lintegral_eq_polar_quasiSphere hN hf]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  have hy_meas : Measurable (fun y : unitQuasiSphere N ↦ f (dilation r y.1)) :=
    hf.comp ((continuous_dilation r).comp continuous_subtype_val).measurable
  exact (lintegral_mul_const _ hy_meas).symm

/-- **Polar $L^1$ integrability criterion**: for any normed space $F$, $f : G \to F$ is
Haar-integrable if and only if $(r, y) \mapsto r^{Q-1} f(\delta_r y)$ is integrable on
$(0, \infty) \times \mathfrak{S}_N$ with respect to $dr \otimes d\sigma_N$. -/
theorem integrable_iff_polar [Nontrivial G] (hN : IsHomogQuasiNorm N) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : G → F} :
    Integrable f (haarMeasure G) ↔
      Integrable (fun p : Ioi (0 : ℝ) × unitQuasiSphere N ↦
          p.1.1 ^ (homDim G - 1) • f (dilation p.1.1 p.2.1))
        ((volume.comap Subtype.val).prod (quasiSphereMeasure hN)) := by
  have _ : SigmaFinite (radialMeasure G) := (finiteSpanningSetsIn_radialMeasure G).sigmaFinite
  have hcompl : MeasurableSet ({(1 : G)}ᶜ : Set G) := measurableSet_compl_one
  have hmp := measurePreserving_polarHomeomorph hN
  have hprod_meas :
      Measurable (fun p : Ioi (0 : ℝ) × unitQuasiSphere N ↦
        ENNReal.ofReal (p.1.1 ^ (homDim G - 1))) :=
    ((measurable_subtype_coe.comp measurable_fst).pow_const _).ennreal_ofReal
  have hwd : (radialMeasure G).prod (quasiSphereMeasure hN) =
      ((volume.comap Subtype.val).prod (quasiSphereMeasure hN)).withDensity
        (fun p ↦ ENNReal.ofReal (p.1.1 ^ (homDim G - 1))) := by
    rw [radialMeasure, prod_withDensity_left ((measurable_subtype_coe.pow_const _).ennreal_ofReal)]
  calc Integrable f (haarMeasure G)
    _ ↔ IntegrableOn f ({(1 : G)}ᶜ) (haarMeasure G) := by
        rw [IntegrableOn, restrict_compl_one_haarMeasure]
    _ ↔ Integrable (fun x : ({(1 : G)}ᶜ : Set G) ↦ f x.1) ((haarMeasure G).comap Subtype.val) :=
        integrableOn_iff_comap_subtypeVal hcompl
    _ ↔ Integrable (fun p : Ioi (0 : ℝ) × unitQuasiSphere N ↦ f (dilation p.1.1 p.2.1))
          ((radialMeasure G).prod (quasiSphereMeasure hN)) :=
        (hmp.integrable_comp_emb hN.polarHomeomorph.measurableEmbedding).symm
    _ ↔ Integrable (fun p : Ioi (0 : ℝ) × unitQuasiSphere N ↦
            p.1.1 ^ (homDim G - 1) • f (dilation p.1.1 p.2.1))
          ((volume.comap Subtype.val).prod (quasiSphereMeasure hN)) := by
        rw [hwd, integrable_withDensity_iff_integrable_smul' hprod_meas
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integrable_congr (Eventually.of_forall fun p ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (Real.rpow_nonneg p.1.2.out.le _)]

/-- **Polar Bochner integration formula**: for any normed space $F$ and any integrable
$f \in L^1(G, \mu; F)$,
$\int_G f(x)\,d\mu(x) = \int_0^\infty r^{Q-1} \bullet
  \bigl(\int_{\mathfrak{S}_N} f(\delta_r y)\,d\sigma_N(y)\bigr)\,dr$. -/
theorem integral_eq_polar_quasiSphere [Nontrivial G] (hN : IsHomogQuasiNorm N) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : G → F} (hf : Integrable f (haarMeasure G)) :
    ∫ x, f x ∂haarMeasure G =
      ∫ r in Ioi (0 : ℝ), r ^ (homDim G - 1) •
        ∫ y : unitQuasiSphere N, f (dilation r y.1) ∂quasiSphereMeasure hN := by
  have _ : SigmaFinite (radialMeasure G) := (finiteSpanningSetsIn_radialMeasure G).sigmaFinite
  have hcompl : MeasurableSet ({(1 : G)}ᶜ : Set G) := measurableSet_compl_one
  have hmp := measurePreserving_polarHomeomorph hN
  have hf_sub : Integrable (fun x : ({(1 : G)}ᶜ : Set G) ↦ f x.1)
      ((haarMeasure G).comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal hcompl).mp
      (by simpa [IntegrableOn, restrict_compl_one_haarMeasure] using hf)
  have hf_prod : Integrable (fun p : Ioi (0 : ℝ) × unitQuasiSphere N ↦ f (dilation p.1.1 p.2.1))
      ((radialMeasure G).prod (quasiSphereMeasure hN)) :=
    (hmp.integrable_comp_emb hN.polarHomeomorph.measurableEmbedding).mpr hf_sub
  have hd_meas : Measurable (fun r : Ioi (0 : ℝ) ↦ Real.toNNReal (r.1 ^ (homDim G - 1))) :=
    (measurable_subtype_coe.pow_const _).real_toNNReal
  calc ∫ x, f x ∂haarMeasure G
    _ = ∫ x, f x ∂((haarMeasure G).restrict ({(1 : G)}ᶜ)) := by
        rw [restrict_compl_one_haarMeasure]
    _ = ∫ x : ({(1 : G)}ᶜ : Set G), f x.1 ∂((haarMeasure G).comap Subtype.val) :=
        (integral_subtype_comap hcompl f).symm
    _ = ∫ p : Ioi (0 : ℝ) × unitQuasiSphere N,
          f (dilation p.1.1 p.2.1) ∂((radialMeasure G).prod (quasiSphereMeasure hN)) :=
        (hmp.integral_comp hN.polarHomeomorph.measurableEmbedding
          (fun (x : ({(1 : G)}ᶜ : Set G)) ↦ f x.1)).symm
    _ = ∫ r : Ioi (0 : ℝ),
          (∫ y : unitQuasiSphere N, f (dilation r.1 y.1) ∂quasiSphereMeasure hN)
          ∂radialMeasure G :=
        integral_prod _ hf_prod
    _ = ∫ r : Ioi (0 : ℝ),
          Real.toNNReal (r.1 ^ (homDim G - 1)) •
            (∫ y : unitQuasiSphere N, f (dilation r.1 y.1) ∂quasiSphereMeasure hN)
          ∂(volume.comap Subtype.val) := by
        simpa only [radialMeasure, ENNReal.ofReal] using
          integral_withDensity_eq_integral_smul hd_meas
            (fun r ↦ ∫ y : unitQuasiSphere N, f (dilation r.1 y.1) ∂quasiSphereMeasure hN)
    _ = ∫ r : Ioi (0 : ℝ),
          r.1 ^ (homDim G - 1) •
            (∫ y : unitQuasiSphere N, f (dilation r.1 y.1) ∂quasiSphereMeasure hN)
          ∂(volume.comap Subtype.val) := by
        refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
        dsimp only
        rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.rpow_nonneg r.2.out.le _)]
    _ = ∫ r in Ioi (0 : ℝ),
          r ^ (homDim G - 1) •
            ∫ y : unitQuasiSphere N, f (dilation r y.1) ∂quasiSphereMeasure hN :=
        integral_subtype_comap measurableSet_Ioi
          (fun r : ℝ ↦ r ^ (homDim G - 1) •
            ∫ y : unitQuasiSphere N, f (dilation r y.1) ∂quasiSphereMeasure hN)

/-- Scalar real-valued version of `integral_eq_polar_quasiSphere`. -/
theorem integral_eq_polar_real [Nontrivial G] (hN : IsHomogQuasiNorm N) {f : G → ℝ}
    (hf : Integrable f (haarMeasure G)) :
    ∫ x, f x ∂haarMeasure G =
      ∫ r in Ioi (0 : ℝ),
        r ^ (homDim G - 1) *
          ∫ y : unitQuasiSphere N, f (dilation r y.1) ∂quasiSphereMeasure hN := by
  simpa only [smul_eq_mul] using integral_eq_polar_quasiSphere hN hf

/-- For $f \in L^1(G, \mu; F)$, the weighted radial slice
$r \mapsto r^{Q-1} \bullet \int_{\mathfrak{S}_N} f(\delta_r y)\,d\sigma_N(y)$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_integral_dilation [Nontrivial G] (hN : IsHomogQuasiNorm N) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : G → F} (hf : Integrable f (haarMeasure G)) :
    IntegrableOn
      (fun r : ℝ ↦
        r ^ (homDim G - 1) • ∫ y : unitQuasiSphere N, f (dilation r y.1) ∂quasiSphereMeasure hN)
      (Ioi (0 : ℝ)) := by
  have hprod : Integrable (fun p : Ioi (0 : ℝ) × unitQuasiSphere N ↦
      p.1.1 ^ (homDim G - 1) • f (dilation p.1.1 p.2.1))
      ((volume.comap Subtype.val).prod (quasiSphereMeasure hN)) :=
    (integrable_iff_polar hN).mp hf
  have hrad : Integrable (fun r : Ioi (0 : ℝ) ↦
      ∫ y : unitQuasiSphere N,
        r.1 ^ (homDim G - 1) • f (dilation r.1 y.1) ∂quasiSphereMeasure hN)
      (volume.comap Subtype.val) :=
    hprod.integral_prod_left
  have hrad' : Integrable (fun r : Ioi (0 : ℝ) ↦
      r.1 ^ (homDim G - 1) • ∫ y : unitQuasiSphere N, f (dilation r.1 y.1) ∂quasiSphereMeasure hN)
      (volume.comap Subtype.val) := by
    refine hrad.congr (Eventually.of_forall fun r ↦ ?_)
    exact integral_smul (r.1 ^ (homDim G - 1))
      (fun y : unitQuasiSphere N ↦ f (dilation r.1 y.1))
  exact (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hrad'

/-! ### Radial Slice Formulas -/

private theorem setLIntegral_preimage_quasiNorm [Nontrivial G] (hN : IsHomogQuasiNorm N)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫⁻ x in N ⁻¹' S, g (N x) ∂haarMeasure G =
      quasiSphereMeasure hN univ *
        ∫⁻ r in Ioi (0 : ℝ) ∩ S, g r * ENNReal.ofReal (r ^ (homDim G - 1)) := by
  have hpre : MeasurableSet (N ⁻¹' S) := hS.preimage hN.measurable
  have hind : Measurable (fun x : G ↦ (N ⁻¹' S).indicator (fun z ↦ g (N z)) x) :=
    (hg.comp hN.measurable).indicator hpre
  rw [← lintegral_indicator hpre, lintegral_eq_polar_quasiSphere hN hind]
  let F : ℝ → ℝ≥0∞ := fun t ↦ g t * ENNReal.ofReal (t ^ (homDim G - 1))
  have hF_meas : Measurable F := hg.mul ((measurable_id.pow_const _).ennreal_ofReal)
  have hcongr :
      ∫⁻ r in Ioi (0 : ℝ),
        (∫⁻ y : unitQuasiSphere N,
          (N ⁻¹' S).indicator (fun z ↦ g (N z)) (dilation r y.1) ∂quasiSphereMeasure hN) *
          ENNReal.ofReal (r ^ (homDim G - 1)) =
      ∫⁻ r in Ioi (0 : ℝ), quasiSphereMeasure hN univ * S.indicator F r := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    by_cases hrS : r ∈ S
    · have hfun : (fun y : unitQuasiSphere N ↦
          (N ⁻¹' S).indicator (fun z ↦ g (N z)) (dilation r y.1)) = fun _ ↦ g r := by
        ext y
        have hNry : N (dilation r y.1) = r := by rw [hN.dilation hr, y.2, mul_one]
        rw [Set.indicator_of_mem (show dilation r y.1 ∈ N ⁻¹' S by simpa [hNry] using hrS), hNry]
      rw [hfun, lintegral_const, mul_comm (g r), Set.indicator_of_mem hrS, mul_assoc]
    · have hfun : (fun y : unitQuasiSphere N ↦
          (N ⁻¹' S).indicator (fun z ↦ g (N z)) (dilation r y.1)) = fun _ ↦ 0 := by
        ext y
        have hNry : N (dilation r y.1) = r := by rw [hN.dilation hr, y.2, mul_one]
        rw [Set.indicator_of_notMem (show dilation r y.1 ∉ N ⁻¹' S by simpa [hNry] using hrS)]
      rw [hfun, lintegral_zero, zero_mul, Set.indicator_of_notMem hrS, mul_zero]
  rw [hcongr, lintegral_const_mul _ (hF_meas.indicator hS), setLIntegral_indicator hS,
    inter_comm S (Ioi 0)]

/-- **Global radial slice formula**: for any measurable radial profile
$g : \mathbb{R} \to [0, \infty]$,
$\int_G g(N(x))\,d\mu(x) = \sigma_N(\mathfrak{S}_N) \int_0^\infty g(r) r^{Q-1}\,dr$. -/
theorem lintegral_comp_quasiNorm [Nontrivial G] (hN : IsHomogQuasiNorm N) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, g (N x) ∂haarMeasure G =
      quasiSphereMeasure hN univ *
        ∫⁻ r in Ioi (0 : ℝ), g r * ENNReal.ofReal (r ^ (homDim G - 1)) := by
  simpa using setLIntegral_preimage_quasiNorm hN hg MeasurableSet.univ

/-- **Exterior radial slice formula**: for any measurable radial profile
$g : \mathbb{R} \to [0, \infty]$ and any $R \ge 0$,
$\int_{G \setminus \overline{B}_N(R)} g(N(x))\,d\mu(x) =
  \sigma_N(\mathfrak{S}_N) \int_R^\infty g(r) r^{Q-1}\,dr$. -/
theorem setLIntegral_compl_closedQuasiBall_comp_quasiNorm [Nontrivial G] (hN : IsHomogQuasiNorm N)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ x in (closedQuasiBall N R)ᶜ, g (N x) ∂haarMeasure G =
      quasiSphereMeasure hN univ *
        ∫⁻ r in Ioi R, g r * ENNReal.ofReal (r ^ (homDim G - 1)) := by
  have hset : (closedQuasiBall N R)ᶜ = N ⁻¹' Ioi R := by ext x; simp
  rw [hset, setLIntegral_preimage_quasiNorm hN hg measurableSet_Ioi, Ioi_inter_Ioi,
    max_eq_right hR]

/-- **Interior radial slice formula**: for any measurable radial profile
$g : \mathbb{R} \to [0, \infty]$ and any $R \in \mathbb{R}$,
$\int_{\overline{B}_N(R)} g(N(x))\,d\mu(x) =
  \sigma_N(\mathfrak{S}_N) \int_{(0, R]} g(r) r^{Q-1}\,dr$. -/
theorem setLIntegral_closedQuasiBall_comp_quasiNorm [Nontrivial G] (hN : IsHomogQuasiNorm N)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (R : ℝ) :
    ∫⁻ x in closedQuasiBall N R, g (N x) ∂haarMeasure G =
      quasiSphereMeasure hN univ *
        ∫⁻ r in Ioc (0 : ℝ) R, g r * ENNReal.ofReal (r ^ (homDim G - 1)) := by
  have hset : closedQuasiBall N R = N ⁻¹' Iic R := rfl
  rw [hset, setLIntegral_preimage_quasiNorm hN hg measurableSet_Iic, Ioi_inter_Iic]

/-! ### Uniqueness of the Spherical Surface Measure -/

private theorem dilation_mem_unitCone_iff (hN : IsHomogQuasiNorm N) {E : Set (unitQuasiSphere N)}
    {r : ℝ} (hr : 0 < r) (y : unitQuasiSphere N) :
    dilation r y.1 ∈ unitCone N E ↔ r ≤ 1 ∧ y ∈ E := by
  have hNry : N (dilation r y.1) = r := by rw [hN.dilation hr, y.2, mul_one]
  simp only [unitCone, mem_ofPred_eq, hNry, hr, true_and, dilation_inv_dilation hr]
  exact ⟨fun h ↦ ⟨h.1, Subtype.val_injective.mem_set_image.mp h.2⟩,
    fun ⟨hr1, hyE⟩ ↦ ⟨hr1, mem_image_of_mem Subtype.val hyE⟩⟩

/-- **Uniqueness of `quasiSphereMeasure hN` from finite-measure indicator sets**: any Borel measure
$\nu$ on $\mathfrak{S}_N$ satisfying the polar integration formula for all measurable indicator
functions $\mathbf{1}_A$ with $\mu(A) < \infty$ coincides with `quasiSphereMeasure hN`. -/
theorem eq_quasiSphereMeasure_of_lintegral_indicator [Nontrivial G] (hN : IsHomogQuasiNorm N)
    {ν : Measure (unitQuasiSphere N)}
    (hν : ∀ A : Set G, MeasurableSet A → haarMeasure G A < ⊤ →
      ∫⁻ x, A.indicator 1 x ∂haarMeasure G =
        ∫⁻ r in Ioi (0 : ℝ),
          (∫⁻ y : unitQuasiSphere N, A.indicator 1 (dilation r y.1) ∂ν) *
            ENNReal.ofReal (r ^ (homDim G - 1))) :
    ν = quasiSphereMeasure hN := by
  ext E hE
  let A := unitCone N E
  have hA_meas : MeasurableSet A := measurableSet_unitCone hN hE
  have hsub : A ⊆ closedQuasiBall N 1 := fun _ hx ↦ hx.2.1
  have hA_lt : haarMeasure G A < ⊤ :=
    (measure_mono hsub).trans_lt (hN.haarMeasure_closedQuasiBall_lt_top 1)
  have hQ : 0 < homDim G := homDim_pos (G := G)
  have heq := hν A hA_meas hA_lt
  rw [lintegral_indicator_one hA_meas] at heq
  have hrhs :
      ∫⁻ r in Ioi (0 : ℝ),
        (∫⁻ y : unitQuasiSphere N, A.indicator 1 (dilation r y.1) ∂ν) *
          ENNReal.ofReal (r ^ (homDim G - 1)) =
      ν E * (ENNReal.ofReal (homDim G))⁻¹ := by
    let w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (homDim G - 1))
    have hw_meas : Measurable w := (measurable_id.pow_const _).ennreal_ofReal
    have hcongr :
        ∫⁻ r in Ioi (0 : ℝ),
          (∫⁻ y : unitQuasiSphere N, A.indicator 1 (dilation r y.1) ∂ν) * w r =
        ∫⁻ r in Ioi (0 : ℝ), ν E * (Iic (1 : ℝ)).indicator w r := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      by_cases hr1 : r ≤ 1
      · have hfun : (fun y : unitQuasiSphere N ↦ A.indicator 1 (dilation r y.1)) =
            E.indicator (1 : unitQuasiSphere N → ℝ≥0∞) := by
          ext y
          by_cases hyE : y ∈ E
          · simp [A, dilation_mem_unitCone_iff hN hr y, hr1, hyE]
          · simp [A, dilation_mem_unitCone_iff hN hr y, hyE]
        rw [hfun, lintegral_indicator_one hE, Set.indicator_of_mem (mem_Iic.mpr hr1)]
      · have hfun :
            ∀ y : unitQuasiSphere N, A.indicator (1 : G → ℝ≥0∞) (dilation r y.1) = 0 :=
          fun y ↦ by simp [A, dilation_mem_unitCone_iff hN hr y, hr1]
        simp_rw [hfun]
        simp [Set.indicator_of_notMem (show r ∉ Iic 1 from hr1)]
    rw [hcongr, lintegral_const_mul _ (hw_meas.indicator measurableSet_Iic),
      setLIntegral_indicator measurableSet_Iic, Iic_inter_Ioi,
      setLIntegral_Ioc_rpow_homDim_sub_one zero_le_one, Real.one_rpow,
      one_div, ENNReal.ofReal_inv_of_pos hQ]
  rw [hrhs] at heq
  have hQ_ne0 : ENNReal.ofReal (homDim G) ≠ 0 := (ENNReal.ofReal_pos.mpr hQ).ne'
  have hQ_ne_top : ENNReal.ofReal (homDim G) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ν E
    _ = (ν E * (ENNReal.ofReal (homDim G))⁻¹) * ENNReal.ofReal (homDim G) := by
        rw [mul_assoc, ENNReal.inv_mul_cancel hQ_ne0 hQ_ne_top, mul_one]
    _ = ENNReal.ofReal (homDim G) * haarMeasure G A := by rw [← heq, mul_comm]
    _ = quasiSphereMeasure hN E := (quasiSphereMeasure_apply hN hE).symm

/-- **Uniqueness of `quasiSphereMeasure hN` from the $L^1(G; \mathbb{R})$ Bochner polar formula**:
any finite Borel measure $\nu$ on $\mathfrak{S}_N$ satisfying the real-valued Bochner polar
integration identity for all $f \in L^1(G, \mu; \mathbb{R})$ equals `quasiSphereMeasure hN`. -/
theorem eq_quasiSphereMeasure_of_integral_polar [Nontrivial G] (hN : IsHomogQuasiNorm N)
    {ν : Measure (unitQuasiSphere N)} [IsFiniteMeasure ν]
    (hν : ∀ f : G → ℝ, Integrable f (haarMeasure G) →
      ∫ x, f x ∂haarMeasure G =
        ∫ r in Ioi (0 : ℝ),
          r ^ (homDim G - 1) * ∫ y : unitQuasiSphere N, f (dilation r y.1) ∂ν) :
    ν = quasiSphereMeasure hN := by
  ext E hE
  let A := unitCone N E
  have hA_meas : MeasurableSet A := measurableSet_unitCone hN hE
  have hsub : A ⊆ closedQuasiBall N 1 := fun _ hx ↦ hx.2.1
  have hA_lt : haarMeasure G A < ⊤ :=
    (measure_mono hsub).trans_lt (hN.haarMeasure_closedQuasiBall_lt_top 1)
  have hf_int : Integrable (A.indicator (1 : G → ℝ)) (haarMeasure G) :=
    (integrable_indicator_iff hA_meas).mpr (integrableOn_const hA_lt.ne)
  have hQ : 0 < homDim G := homDim_pos (G := G)
  have heq := hν (A.indicator (1 : G → ℝ)) hf_int
  rw [integral_indicator_one hA_meas] at heq
  have hrhs :
      ∫ r in Ioi (0 : ℝ),
        r ^ (homDim G - 1) *
          ∫ y : unitQuasiSphere N, A.indicator (1 : G → ℝ) (dilation r y.1) ∂ν =
      (homDim G)⁻¹ * ν.real E := by
    have hcongr :
        ∫ r in Ioi (0 : ℝ),
          r ^ (homDim G - 1) *
            ∫ y : unitQuasiSphere N, A.indicator (1 : G → ℝ) (dilation r y.1) ∂ν =
        ∫ r in Ioi (0 : ℝ),
          (Iic (1 : ℝ)).indicator (fun r ↦ r ^ (homDim G - 1) * ν.real E) r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      by_cases hr1 : r ≤ 1
      · have hfun : (fun y : unitQuasiSphere N ↦ A.indicator (1 : G → ℝ) (dilation r y.1)) =
            E.indicator 1 := by
          ext y
          by_cases hyE : y ∈ E
          · simp [A, dilation_mem_unitCone_iff hN hr y, hr1, hyE]
          · simp [A, dilation_mem_unitCone_iff hN hr y, hyE]
        rw [hfun, integral_indicator_one hE, Set.indicator_of_mem (mem_Iic.mpr hr1)]
      · have hfun : ∀ y : unitQuasiSphere N, A.indicator (1 : G → ℝ) (dilation r y.1) = 0 :=
          fun y ↦ by simp [A, dilation_mem_unitCone_iff hN hr y, hr1]
        simp_rw [hfun, integral_zero, mul_zero, Set.indicator_of_notMem (show r ∉ Iic 1 from hr1)]
    have hgt : (-1 : ℝ) < homDim G - 1 := by linarith
    rw [hcongr, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const,
      integral_rpow (Or.inl hgt), sub_add_cancel, Real.zero_rpow hQ.ne', sub_zero,
      Real.one_rpow, one_div]
  rw [hrhs] at heq
  have hreal_eq : ν.real E = homDim G * (haarMeasure G).real A := by
    calc ν.real E
      _ = homDim G * ((homDim G)⁻¹ * ν.real E) := by
          rw [← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul]
      _ = homDim G * (haarMeasure G).real A := by rw [← heq]
  calc ν E
    _ = ENNReal.ofReal (ν.real E) := (ofReal_measureReal (measure_ne_top ν E)).symm
    _ = ENNReal.ofReal (homDim G * (haarMeasure G).real A) := by rw [hreal_eq]
    _ = ENNReal.ofReal (homDim G) * ENNReal.ofReal ((haarMeasure G).real A) :=
        ENNReal.ofReal_mul hQ.le
    _ = ENNReal.ofReal (homDim G) * haarMeasure G A := by
        rw [ofReal_measureReal hA_lt.ne]
    _ = quasiSphereMeasure hN E := (quasiSphereMeasure_apply hN hE).symm

end PolarMeasure

/-! ### Concrete Witnesses and Sharpness of Nonnegativity -/

section Witnesses

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

/-- The canonical symmetric gauge `homNorm` is a homogeneous quasi-norm on any
`HomogeneousGroup`. -/
theorem isQuasiNorm_homNorm : IsHomogQuasiNorm (homNorm (G := G)) where
  continuous := continuous_homNorm
  nonneg := homNorm_nonneg
  inv := homNorm_inv
  dilation hr x := homNorm_dilation hr.le x
  eq_zero_iff := homNorm_eq_zero_iff

/-- On Euclidean space `Multiplicative (Fin d → ℝ)`, the standard $\ell^2$ norm
$x \mapsto \|x\|_2$ is a homogeneous quasi-norm. -/
theorem isQuasiNorm_euclideanNorm (d : ℕ) :
    IsHomogQuasiNorm (G := Multiplicative (Fin d → ℝ))
      (fun x ↦ ‖WithLp.toLp 2 (Multiplicative.toAdd x)‖) where
  continuous := continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
  nonneg _ := norm_nonneg _
  inv x := by
    have hinv : Multiplicative.toAdd x⁻¹ = -Multiplicative.toAdd x := toAdd_inv x
    rw [hinv, WithLp.toLp_neg, norm_neg]
  dilation {r} hr x := by
    have hsmul : Multiplicative.toAdd (dilation r x) = r • Multiplicative.toAdd x := by
      ext i
      change coords (G := Multiplicative (Fin d → ℝ)) (dilation r x) i =
        r * Multiplicative.toAdd x i
      rw [coords_dilation, show weights (G := Multiplicative (Fin d → ℝ)) i = 1 from rfl,
        Real.rpow_one]
      rfl
    rw [hsmul, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hr.le]
  eq_zero_iff {x} := by
    rw [norm_eq_zero]
    constructor
    · intro h
      have h' : Multiplicative.toAdd x = 0 := by simpa using congrArg WithLp.ofLp h
      exact Multiplicative.toAdd.injective (by simpa using h')
    · intro h; subst h; simp

/-- Total spherical mass of the Euclidean $\ell^2$ quasi-norm on $\mathbb{R}^d$ ($d > 0$) equals
$d \cdot \mu(B_2(0, 1))$. -/
theorem quasiSphereMeasure_euclideanNorm_univ {d : ℕ} (hd : 0 < d) :
    let _ := nontrivial_multiplicative_pi hd
    quasiSphereMeasure (isQuasiNorm_euclideanNorm d) univ =
      ENNReal.ofReal (d : ℝ) *
        haarMeasure (Multiplicative (Fin d → ℝ))
          (originQuasiBall (fun x : Multiplicative (Fin d → ℝ) ↦
            ‖WithLp.toLp 2 (Multiplicative.toAdd x)‖) 1) := by
  have _ := nontrivial_multiplicative_pi hd
  simpa [homDim_multiplicative_pi] using
    quasiSphereMeasure_univ_eq_quasiBall (isQuasiNorm_euclideanNorm d)

/-- On the real Heisenberg group `TauCeti.HeisenbergGroup ℝ`, the Korányi gauge
`TauCeti.HeisenbergGroup.koranyiNorm` is a homogeneous quasi-norm. -/
theorem isQuasiNorm_koranyiNorm :
    IsHomogQuasiNorm (G := TauCeti.HeisenbergGroup ℝ) TauCeti.HeisenbergGroup.koranyiNorm where
  continuous := by
    have h : (TauCeti.HeisenbergGroup.koranyiNorm : TauCeti.HeisenbergGroup ℝ → ℝ) =
        fun p ↦ Real.sqrt (Real.sqrt ((p.x ^ 2 + p.y ^ 2) ^ 2 +
          16 * (p.z - p.x * p.y / 2) ^ 2)) := by
      ext p
      rw [TauCeti.HeisenbergGroup.koranyiNorm_def, TauCeti.HeisenbergGroup.balancedZ_def]
    rw [h]
    fun_prop
  nonneg := TauCeti.HeisenbergGroup.koranyiNorm_nonneg
  inv := TauCeti.HeisenbergGroup.koranyiNorm_inv
  dilation {r} hr p := by
    rw [heisenberg_dilation_eq_koranyi, TauCeti.HeisenbergGroup.koranyiNorm_dilation,
      abs_of_pos hr]
  eq_zero_iff := TauCeti.HeisenbergGroup.koranyiNorm_eq_zero_iff

/-- Continuity of the negated canonical norm $x \mapsto -|x|$ (sharpness witness). -/
theorem continuous_neg_homNorm : Continuous (fun x : G ↦ -homNorm x) :=
  continuous_homNorm.neg

/-- Inversion symmetry of $x \mapsto -|x|$ (sharpness witness). -/
theorem neg_homNorm_inv (x : G) : -homNorm x⁻¹ = -homNorm x := by
  rw [homNorm_inv]

/-- Positive $1$-homogeneity of $x \mapsto -|x|$ (sharpness witness). -/
theorem neg_homNorm_dilation {r : ℝ} (hr : 0 < r) (x : G) :
    -homNorm (dilation r x) = r * (-homNorm x) := by
  rw [homNorm_dilation hr.le]; ring

/-- Definiteness $-|x| = 0 \iff x = 1$ of $x \mapsto -|x|$ (sharpness witness). -/
theorem neg_homNorm_eq_zero_iff {x : G} : -homNorm x = 0 ↔ x = 1 := by
  rw [neg_eq_zero, homNorm_eq_zero_iff]

/-- Emptiness of the unit level set $\{x \in G : -|x| = 1\} = \emptyset$ (sharpness witness). -/
theorem quasiSphere_neg_homNorm_one : {x : G | -homNorm x = 1} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have : -homNorm x ≤ 0 := neg_nonpos.mpr (homNorm_nonneg x)
    linarith [show (-homNorm x = 1) from hx]

/-- **Sharpness of nonnegativity**: on any nontrivial homogeneous group, $x \mapsto -|x|$ fails
`IsHomogQuasiNorm` despite satisfying continuity, inversion symmetry, positive $1$-homogeneity, and
definiteness. -/
theorem not_isQuasiNorm_neg_homNorm [Nontrivial G] :
    ¬ IsHomogQuasiNorm (fun x : G ↦ -homNorm x) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have hpos : 0 < homNorm x := lt_of_le_of_ne (homNorm_nonneg x)
    (Ne.symm (homNorm_eq_zero_iff.not.mpr hx))
  linarith [h.nonneg x]

end Witnesses

end HomogeneousGroup
