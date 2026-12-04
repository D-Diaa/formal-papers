module

public import PaperLib.Analysis.HomogeneousGroup.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Folland–Stein Quasi-Norms, Polar Decomposition, and Radon Surface Measure Uniqueness

This module develops arbitrary continuous symmetric homogeneous quasi-norms
`HomogeneousGroup.QuasiNorm` on Folland–Stein homogeneous groups `HomogeneousGroup G`, proves
automatic bi-Lipschitz equivalence with the canonical coordinate gauge `homNorm`, compactness of
closed quasi-balls and unit quasi-spheres, automatic quasi-triangle constants, the explicit
Folland–Stein Radon polar surface measure `surfaceMeasure`, both Lebesgue (`lintegral`) and Bochner
$L^1(G)$ polar decomposition formulas, Radon existence and uniqueness (`∃! σ`), global `lintegral`
surface-measure uniqueness, radial integration identities, and exact power-weight ball/exterior
integrals.

## Main declarations

- `HomogeneousGroup.continuous_dilation_prod`, `HomogeneousGroup.measurable_dilation_prod`,
  `HomogeneousGroup.haarMeasure_singleton_one`: joint continuity and measurability of anisotropic
  dilations and nullity of `{1}` on nontrivial homogeneous groups.
- `HomogeneousGroup.QuasiNorm`: continuous symmetric degree-one homogeneous definite quasi-norms
  on `HomogeneousGroup G`, with `openBall`, `closedBall`, `unitSphere`, `puncturedUnitBall`,
  `radialProj`, `surfaceMeasure`, and `sphereArea`.
- `HomogeneousGroup.QuasiNorm.exists_bounds_homNorm`,
  `HomogeneousGroup.QuasiNorm.isCompact_closedBall`,
  `HomogeneousGroup.QuasiNorm.isCompact_unitSphere`,
  `HomogeneousGroup.QuasiNorm.exists_quasiTriangleConst`: equivalence of all continuous symmetric
  homogeneous quasi-norms with `homNorm`, compactness, and automatic quasi-triangle inequality.
- `HomogeneousGroup.QuasiNorm.surfaceMeasure_compl_unitSphere`,
  `HomogeneousGroup.QuasiNorm.regular_surfaceMeasure`,
  `HomogeneousGroup.QuasiNorm.surfaceMeasure_univ_pos`,
  `HomogeneousGroup.QuasiNorm.sphereArea_pos`: Radon regularity, spherical support, positivity, and
  finiteness of the Folland–Stein surface measure.
- `HomogeneousGroup.QuasiNorm.lintegral_eq_polar`, `HomogeneousGroup.QuasiNorm.integral_eq_polar`,
  `HomogeneousGroup.QuasiNorm.existsUnique_radon_polar`,
  `HomogeneousGroup.QuasiNorm.surfaceMeasure_unique_of_lintegral_eq_polar`: polar decomposition for
  Lebesgue and Banach-valued Bochner integrals, Radon existence/uniqueness, and global `lintegral`
  uniqueness.
- `HomogeneousGroup.QuasiNorm.lintegral_radial`, `HomogeneousGroup.QuasiNorm.integral_radial`,
  `HomogeneousGroup.QuasiNorm.setLIntegral_rpow_openBall`,
  `HomogeneousGroup.QuasiNorm.setIntegral_rpow_openBall`,
  `HomogeneousGroup.QuasiNorm.setLIntegral_rpow_openBall_eq_top`,
  `HomogeneousGroup.QuasiNorm.setLIntegral_rpow_compl_openBall`,
  `HomogeneousGroup.QuasiNorm.setIntegral_rpow_compl_openBall`,
  `HomogeneousGroup.QuasiNorm.setLIntegral_rpow_compl_openBall_eq_top`,
  `HomogeneousGroup.QuasiNorm.haarMeasure_openBall`: radial reduction, ball/exterior power-weight
  formulas, sharp integrability thresholds at $\gamma + Q = 0$, and exact ball volume.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal NNReal Topology

section RealIntegralHelpers

private lemma integrableOn_rpow_of_setLIntegral_ne_top {p : ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hpos : ∀ r ∈ s, 0 ≤ r)
    (hne : ∫⁻ r in s, ENNReal.ofReal (r ^ p) ≠ ⊤) :
    IntegrableOn (fun r : ℝ ↦ r ^ p) s volume := by
  refine ⟨(measurable_id.pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (ae_restrict_of_forall_mem hs fun r hr ↦ Real.rpow_nonneg (hpos r hr) p)]
  exact lt_top_iff_ne_top.mpr hne

private lemma setLIntegral_Ioo_rpow_of_gt {p R : ℝ} (hp : -1 < p) (hR : 0 < R) :
    ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ p) = ENNReal.ofReal (R ^ (p + 1) / (p + 1)) := by
  have hval : ∫ r in Ioo 0 R, r ^ p = R ^ (p + 1) / (p + 1) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
      integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioo_rpow_iff hR).mpr hp), hval]
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ Real.rpow_nonneg hr.1.le p

private lemma setLIntegral_Ioo_rpow_eq_top_of_le {p R : ℝ} (hp : p ≤ -1) (hR : 0 < R) :
    ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ p) = ⊤ := by
  by_contra hne
  exact hp.not_gt ((integrableOn_Ioo_rpow_iff hR).mp
    (integrableOn_rpow_of_setLIntegral_ne_top measurableSet_Ioo (fun _ hr ↦ hr.1.le) hne))

private lemma setLIntegral_Ioi_rpow_of_lt {p R : ℝ} (hp : p < -1) (hR : 0 < R) :
    ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ p) = ENNReal.ofReal (R ^ (p + 1) / -(p + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hp hR),
    integral_Ioi_rpow_of_lt hp hR, div_neg, neg_div]
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ Real.rpow_nonneg (hR.trans hr).le p

private lemma setLIntegral_Ioi_rpow_eq_top_of_ge {p R : ℝ} (hp : -1 ≤ p) (hR : 0 < R) :
    ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ p) = ⊤ := by
  by_contra hne
  exact not_integrableOn_Ioi_rpow_of_neg_one_le hp
    (integrableOn_rpow_of_setLIntegral_ne_top measurableSet_Ioi
      (fun _ hr ↦ (hR.trans hr).le) hne)

private lemma setLIntegral_Ioi_mul_left_inv {s : ℝ} (hs : 0 < s) (g : ℝ → ENNReal) :
    ∫⁻ u in Ioi (0 : ℝ), g u = ENNReal.ofReal s * ∫⁻ t in Ioi (0 : ℝ), g (s * t) := by
  have hemb : MeasurableEmbedding (fun t : ℝ ↦ s * t) :=
    (Homeomorph.mulLeft₀ s hs.ne').isClosedEmbedding.measurableEmbedding
  have h1 : ∫⁻ t in Ioi (0 : ℝ), g (s * t) = ENNReal.ofReal s⁻¹ * ∫⁻ u in Ioi (0 : ℝ), g u := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    have h_ind : (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ g (s * t)) =
        fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator g (s * t) := by
      ext t
      by_cases ht : 0 < t
      · simp [indicator, ht, mul_pos hs ht]
      · simp [indicator, ht, show ¬ 0 < s * t from fun h ↦ ht ((mul_pos_iff_of_pos_left hs).mp h)]
    rw [h_ind, ← hemb.lintegral_map, Real.map_volume_mul_left hs.ne', lintegral_smul_measure,
      smul_eq_mul, abs_of_pos (inv_pos.mpr hs)]
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one,
    one_mul]

end RealIntegralHelpers

namespace HomogeneousGroup

section DilationMeasurability

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

/-- Joint continuity of the anisotropic dilation map `(r, x) ↦ dilation r x`. -/
@[fun_prop]
theorem continuous_dilation_prod : Continuous (fun p : ℝ × G ↦ dilation p.1 p.2) := by
  simp only [dilation_def]
  refine coords.symm.continuous.comp (continuous_pi fun i ↦ ?_)
  exact (continuous_fst.rpow_const fun _ ↦ Or.inr (weights_pos (G := G) i).le).mul
    ((continuous_apply i).comp (coords.continuous.comp continuous_snd))

/-- Joint Borel measurability of the anisotropic dilation map `(r, x) ↦ dilation r x`. -/
@[fun_prop]
theorem measurable_dilation_prod : Measurable (fun p : ℝ × G ↦ dilation p.1 p.2) :=
  continuous_dilation_prod.measurable

/-- Borel measurability of `x ↦ dilation r x` for fixed `r : ℝ`. -/
@[fun_prop]
theorem measurable_dilation_right (r : ℝ) : Measurable (dilation r : G → G) :=
  (continuous_dilation r).measurable

/-- Borel measurability of `r ↦ dilation r x` for fixed `x : G`. -/
@[fun_prop]
theorem measurable_dilation_left (x : G) : Measurable (fun r : ℝ ↦ dilation r x) :=
  measurable_dilation_prod.comp (measurable_id.prodMk measurable_const)

/-- On any nontrivial homogeneous group, the identity singleton has Haar measure zero. -/
theorem haarMeasure_singleton_one [Nontrivial G] : haarMeasure G ({1} : Set G) = 0 := by
  have himg : dilation (2 : ℝ) '' ({1} : Set G) = {1} := by simp [Set.image_singleton]
  have hscale : haarMeasure G {1} = ENNReal.ofReal ((2 : ℝ) ^ homDim G) * haarMeasure G {1} := by
    conv_lhs => rw [← himg]
    exact haarMeasure_image_dilation zero_lt_two {1}
  have hfin : haarMeasure G ({1} : Set G) ≠ ⊤ := by
    have hsub : ({1} : Set G) ⊆ {x : G | homNorm x ≤ 0} := fun x hx ↦ by
      rw [mem_singleton_iff.mp hx]; change homNorm (1 : G) ≤ 0; rw [homNorm_one]
    exact ((measure_mono hsub).trans_lt (isCompact_closedHomBall 0).measure_lt_top).ne
  have hgt : (1 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ) ^ homDim G) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (homDim_pos (G := G))
    simpa using hpow
  by_contra hne
  have hmul : (1 : ℝ≥0∞) * haarMeasure G {1} =
      ENNReal.ofReal ((2 : ℝ) ^ homDim G) * haarMeasure G {1} := by
    simpa using hscale
  exact hgt.ne ((ENNReal.mul_left_inj hne hfin).mp hmul)

end DilationMeasurability

/-! ### Continuous Symmetric Homogeneous Quasi-Norms and Polar Decomposition -/

/-- A continuous symmetric homogeneous **quasi-norm** on a homogeneous group $G$: a continuous,
nonnegative, inversion-symmetric, degree-one positively homogeneous gauge vanishing only at `1`. -/
@[ext]
structure QuasiNorm (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] where
  /-- Underlying real-valued gauge function $G \to \mathbb{R}$. -/
  toFun : G → ℝ
  /-- Continuity of the quasi-norm on $G$. -/
  continuous' : Continuous toFun
  /-- Nonnegativity of the quasi-norm. -/
  nonneg' : ∀ x : G, 0 ≤ toFun x
  /-- Inversion symmetry $|x^{-1}| = |x|$. -/
  inv' : ∀ x : G, toFun x⁻¹ = toFun x
  /-- Positive degree-one homogeneity under anisotropic dilations $\delta_r$ ($r > 0$). -/
  dilation_pos' : ∀ {r : ℝ}, 0 < r → ∀ x : G, toFun (dilation r x) = r * toFun x
  /-- Definiteness: vanishing only at the group identity. -/
  eq_zero_of' : ∀ {x : G}, toFun x = 0 → x = 1

namespace QuasiNorm

section BasicAPI

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

instance : FunLike (QuasiNorm G) G ℝ where
  coe := QuasiNorm.toFun
  coe_injective q₁ q₂ h := by cases q₁; cases q₂; simp only [mk.injEq]; exact h

variable (q : QuasiNorm G)

/-- Continuity of a homogeneous quasi-norm. -/
@[fun_prop]
theorem continuous : Continuous q := q.continuous'

/-- Borel measurability of a homogeneous quasi-norm. -/
@[fun_prop]
theorem measurable : Measurable q := q.continuous.measurable

/-- Nonnegativity of a homogeneous quasi-norm. -/
theorem nonneg (x : G) : 0 ≤ q x := q.nonneg' x

/-- Inversion symmetry $|x^{-1}| = |x|$ of a homogeneous quasi-norm. -/
@[simp, grind =]
theorem inv (x : G) : q x⁻¹ = q x := q.inv' x

/-- Positive degree-one homogeneity $|\delta_r(x)| = r |x|$ for $r > 0$. -/
theorem dilation_pos {r : ℝ} (hr : 0 < r) (x : G) : q (dilation r x) = r * q x :=
  q.dilation_pos' hr x

/-- A homogeneous quasi-norm vanishes at the identity `1 : G`. -/
@[simp, grind =]
theorem one : q 1 = 0 := by
  have h := q.dilation_pos zero_lt_two 1
  rw [dilation_apply_one] at h
  linarith

/-- Definiteness $|x| = 0 \iff x = 1$ of a homogeneous quasi-norm. -/
@[simp, grind =]
theorem eq_zero_iff {x : G} : q x = 0 ↔ x = 1 :=
  ⟨q.eq_zero_of', fun hx ↦ hx ▸ q.one⟩

/-- Nonvanishing away from the identity. -/
theorem ne_zero_iff {x : G} : q x ≠ 0 ↔ x ≠ 1 := q.eq_zero_iff.not

/-- Positivity $|x| > 0 \iff x \ne 1$ of a homogeneous quasi-norm. -/
theorem pos_iff {x : G} : 0 < q x ↔ x ≠ 1 :=
  (q.nonneg x).lt_iff_ne'.trans q.ne_zero_iff

/-- Positivity of $|x|$ for $x \ne 1$. -/
theorem pos_of_ne_one {x : G} (hx : x ≠ 1) : 0 < q x := q.pos_iff.mpr hx

/-- Degree-one homogeneity $|\delta_r(x)| = r |x|$ for all $r \ge 0$. -/
theorem dilation_homog {r : ℝ} (hr : 0 ≤ r) (x : G) : q (dilation r x) = r * q x := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · exact q.dilation_pos hpos x

/-- The open quasi-ball $B_q(r) := \{x \in G : q(x) < r\}$ centered at the identity. -/
def openBall (r : ℝ) : Set G := {x : G | q x < r}

/-- Membership characterization for `QuasiNorm.openBall`. -/
@[simp, grind =]
theorem mem_openBall_iff {r : ℝ} {x : G} : x ∈ q.openBall r ↔ q x < r := Iff.rfl

/-- Every open quasi-ball `q.openBall r` is open. -/
theorem isOpen_openBall (r : ℝ) : IsOpen (q.openBall r) :=
  isOpen_lt q.continuous continuous_const

/-- Every open quasi-ball `q.openBall r` is Borel measurable. -/
@[measurability]
theorem measurableSet_openBall (r : ℝ) : MeasurableSet (q.openBall r) :=
  (q.isOpen_openBall r).measurableSet

/-- For $r \le 0$, the open quasi-ball `q.openBall r` is empty. -/
theorem openBall_eq_empty_of_nonpos {r : ℝ} (hr : r ≤ 0) : q.openBall r = ∅ := by
  ext x; simp only [mem_openBall_iff, mem_empty_iff_false, iff_false, not_lt]
  exact hr.trans (q.nonneg x)

@[simp]
theorem openBall_zero : q.openBall 0 = ∅ := q.openBall_eq_empty_of_nonpos le_rfl

/-- For $r > 0$, the identity belongs to `q.openBall r`. -/
theorem one_mem_openBall {r : ℝ} (hr : 0 < r) : (1 : G) ∈ q.openBall r := by simpa using hr

/-- Dilation invariance of open quasi-balls: $\delta_r(x) \in B_q(r s) \iff x \in B_q(s)$ for
$r > 0$. -/
theorem dilation_mem_openBall_iff {r s : ℝ} (hr : 0 < r) (x : G) :
    dilation r x ∈ q.openBall (r * s) ↔ x ∈ q.openBall s := by
  simp [q.dilation_pos hr, mul_lt_mul_iff_right₀ hr]

/-- The closed quasi-ball $\overline{B}_q(R) := \{x \in G : q(x) \le R\}$ centered at `1`. -/
def closedBall (R : ℝ) : Set G := {x : G | q x ≤ R}

/-- Membership characterization for `QuasiNorm.closedBall`. -/
@[simp, grind =]
theorem mem_closedBall_iff {R : ℝ} {x : G} : x ∈ q.closedBall R ↔ q x ≤ R := Iff.rfl

/-- Every closed quasi-ball `q.closedBall R` is closed. -/
theorem isClosed_closedBall (R : ℝ) : IsClosed (q.closedBall R) :=
  isClosed_le q.continuous continuous_const

/-- The unit quasi-sphere $\mathfrak{S}_q := \{x \in G : q(x) = 1\}$. -/
def unitSphere : Set G := {x : G | q x = 1}

/-- Membership characterization for `QuasiNorm.unitSphere`. -/
@[simp, grind =]
theorem mem_unitSphere_iff {x : G} : x ∈ q.unitSphere ↔ q x = 1 := Iff.rfl

/-- The unit quasi-sphere `q.unitSphere` is closed. -/
theorem isClosed_unitSphere : IsClosed q.unitSphere :=
  isClosed_eq q.continuous continuous_const

/-- The unit quasi-sphere `q.unitSphere` is Borel measurable. -/
@[measurability]
theorem measurableSet_unitSphere : MeasurableSet q.unitSphere :=
  q.isClosed_unitSphere.measurableSet

/-- For $y \in \mathfrak{S}_q$ and $r \ge 0$, $q(\delta_r(y)) = r$. -/
theorem apply_dilation_of_mem_unitSphere {r : ℝ} (hr : 0 ≤ r) {y : G} (hy : y ∈ q.unitSphere) :
    q (dilation r y) = r := by
  change q y = 1 at hy
  rw [q.dilation_homog hr, hy, mul_one]

/-- The punctured open unit quasi-ball $\{x \in G : 0 < q(x) < 1\}$. -/
def puncturedUnitBall : Set G := {x : G | 0 < q x ∧ q x < 1}

/-- Membership characterization for `QuasiNorm.puncturedUnitBall`. -/
@[simp, grind =]
theorem mem_puncturedUnitBall_iff {x : G} : x ∈ q.puncturedUnitBall ↔ 0 < q x ∧ q x < 1 := Iff.rfl

/-- The punctured open unit quasi-ball is Borel measurable. -/
@[measurability]
theorem measurableSet_puncturedUnitBall : MeasurableSet q.puncturedUnitBall :=
  (isOpen_lt continuous_const q.continuous).measurableSet.inter (q.measurableSet_openBall 1)

/-- Radial projection onto the unit quasi-sphere: $\pi_q(x) := \delta_{q(x)^{-1}}(x)$. -/
noncomputable def radialProj (x : G) : G := dilation (q x)⁻¹ x

/-- Definitional unfolding of `QuasiNorm.radialProj`. -/
theorem radialProj_def (x : G) : q.radialProj x = dilation (q x)⁻¹ x := rfl

/-- Borel measurability of the radial projection `q.radialProj`. -/
@[fun_prop]
theorem measurable_radialProj : Measurable q.radialProj :=
  measurable_dilation_prod.comp (q.measurable.inv.prodMk measurable_id)

/-- For every $x \ne 1$, the radial projection `q.radialProj x` lies on `q.unitSphere`. -/
theorem radialProj_mem_unitSphere {x : G} (hx : x ≠ 1) : q.radialProj x ∈ q.unitSphere := by
  have hpos : 0 < q x := q.pos_of_ne_one hx
  rw [mem_unitSphere_iff, radialProj_def, q.dilation_pos (inv_pos.mpr hpos)]
  exact inv_mul_cancel₀ hpos.ne'

/-- Explicit Folland–Stein Radon surface measure on the unit quasi-sphere:
$\sigma_q := Q \cdot (\pi_q)_* (\mu\vert_{\{0 < q < 1\}})$. -/
noncomputable def surfaceMeasure : Measure G :=
  ENNReal.ofReal (homDim G) •
    Measure.map q.radialProj ((haarMeasure G).restrict q.puncturedUnitBall)

/-- Definitional unfolding of `QuasiNorm.surfaceMeasure`. -/
theorem surfaceMeasure_def :
    q.surfaceMeasure =
      ENNReal.ofReal (homDim G) •
        Measure.map q.radialProj ((haarMeasure G).restrict q.puncturedUnitBall) := rfl

/-- Total surface area $|\mathfrak{S}_q| := \sigma_q(\mathfrak{S}_q)$ of the unit quasi-sphere. -/
noncomputable def sphereArea : ℝ := (q.surfaceMeasure Set.univ).toReal

/-- Definitional unfolding of `QuasiNorm.sphereArea`. -/
theorem sphereArea_def : q.sphereArea = (q.surfaceMeasure Set.univ).toReal := rfl

/-! ### Equivalence with `homNorm`, Compactness, and Automatic Quasi-Triangle Inequality -/

/-- Every continuous symmetric homogeneous quasi-norm $q$ is globally bi-Lipschitz equivalent to
the canonical coordinate gauge `homNorm`: $\exists\, c, C > 0,\; c\,|x| \le q(x) \le C\,|x|$. -/
theorem exists_bounds_homNorm :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : G, c * homNorm x ≤ q x ∧ q x ≤ C * homNorm x := by
  rcases subsingleton_or_nontrivial G with hsub | _
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 1, homNorm_one, q.one, mul_zero]; exact ⟨le_rfl, le_rfl⟩
  · let S₀ : Set G := {x : G | homNorm x = 1}
    have hS₀_comp : IsCompact S₀ :=
      (isCompact_closedHomBall 1).of_isClosed_subset
        (isClosed_eq continuous_homNorm continuous_const) fun _ hx ↦ hx.le
    obtain ⟨x₀, hx₀⟩ := exists_ne (1 : G)
    have hnx₀ : 0 < homNorm x₀ :=
      (homNorm_nonneg x₀).lt_iff_ne'.mpr (homNorm_eq_zero_iff.not.mpr hx₀)
    have hS₀_ne : S₀.Nonempty := ⟨dilation (homNorm x₀)⁻¹ x₀, by
      change homNorm (dilation (homNorm x₀)⁻¹ x₀) = 1
      rw [homNorm_dilation (inv_pos.mpr hnx₀).le, inv_mul_cancel₀ hnx₀.ne']⟩
    obtain ⟨ymin, hymin, hcmin⟩ := hS₀_comp.exists_isMinOn hS₀_ne q.continuous.continuousOn
    obtain ⟨ymax, hymax, hcmax⟩ := hS₀_comp.exists_isMaxOn hS₀_ne q.continuous.continuousOn
    have hymin_ne : ymin ≠ 1 := fun h ↦ by
      have h1 : homNorm ymin = 1 := hymin
      rw [h, homNorm_one] at h1; norm_num at h1
    have hc_pos : 0 < q ymin := q.pos_of_ne_one hymin_ne
    have hC_pos : 0 < q ymax := hc_pos.trans_le (hcmin hymax)
    refine ⟨q ymin, q ymax, hc_pos, hC_pos, fun x ↦ ?_⟩
    by_cases hx : x = 1
    · subst hx; simp
    · have hnx : 0 < homNorm x := (homNorm_nonneg x).lt_iff_ne'.mpr (homNorm_eq_zero_iff.not.mpr hx)
      have hu : dilation (homNorm x)⁻¹ x ∈ S₀ := by
        change homNorm (dilation (homNorm x)⁻¹ x) = 1
        rw [homNorm_dilation (inv_pos.mpr hnx).le, inv_mul_cancel₀ hnx.ne']
      have hmin_le : q ymin ≤ q (dilation (homNorm x)⁻¹ x) := hcmin hu
      have hle_max : q (dilation (homNorm x)⁻¹ x) ≤ q ymax := hcmax hu
      rw [q.dilation_pos (inv_pos.mpr hnx)] at hmin_le hle_max
      exact ⟨(le_inv_mul_iff₀ hnx).mp hmin_le |>.trans_eq' (mul_comm _ _),
        (inv_mul_le_iff₀ hnx).mp hle_max |>.trans_eq (mul_comm _ _)⟩

/-- Every closed quasi-ball `q.closedBall R` is compact. -/
theorem isCompact_closedBall (R : ℝ) : IsCompact (q.closedBall R) := by
  obtain ⟨c, _, hc, _, hbounds⟩ := q.exists_bounds_homNorm
  refine (isCompact_closedHomBall (R / c)).of_isClosed_subset (q.isClosed_closedBall R)
    fun x hx ↦ ?_
  have hx' : q x ≤ R := hx
  exact (le_div_iff₀' hc).mpr ((hbounds x).1.trans hx')

/-- The unit quasi-sphere `q.unitSphere` is compact. -/
theorem isCompact_unitSphere : IsCompact q.unitSphere :=
  (q.isCompact_closedBall 1).of_isClosed_subset q.isClosed_unitSphere fun _ hx ↦ hx.le

/-- Every open quasi-ball `q.openBall R` has finite Haar measure. -/
theorem haarMeasure_openBall_lt_top (R : ℝ) : haarMeasure G (q.openBall R) < ⊤ :=
  (measure_mono fun _ hx ↦ (q.mem_openBall_iff.mp hx).le).trans_lt
    (q.isCompact_closedBall R).measure_lt_top

/-- The punctured open unit quasi-ball `q.puncturedUnitBall` has finite Haar measure. -/
theorem haarMeasure_puncturedUnitBall_lt_top : haarMeasure G q.puncturedUnitBall < ⊤ :=
  (measure_mono fun _ hx ↦ (q.mem_puncturedUnitBall_iff.mp hx).2).trans_lt
    (q.haarMeasure_openBall_lt_top 1)

/-- On any nontrivial homogeneous group, `q.puncturedUnitBall` has strictly positive Haar
measure. -/
theorem haarMeasure_puncturedUnitBall_pos [Nontrivial G] :
    0 < haarMeasure G q.puncturedUnitBall := by
  have hball_pos : 0 < haarMeasure G (q.openBall 1) :=
    (q.isOpen_openBall 1).measure_pos (haarMeasure G) ⟨1, q.one_mem_openBall zero_lt_one⟩
  have hdiff : q.openBall 1 \ ({1} : Set G) = q.puncturedUnitBall := by
    ext x; simp [q.pos_iff, and_comm]
  rwa [← hdiff, measure_sdiff_null (haarMeasure_singleton_one (G := G))]

/-- Every continuous symmetric homogeneous quasi-norm automatically satisfies a uniform
quasi-triangle inequality $q(x y) \le K (q(x) + q(y))$. -/
theorem exists_quasiTriangleConst :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x y : G, q (x * y) ≤ K * (q x + q y) := by
  obtain ⟨c, C, hc, _, hbounds⟩ := q.exists_bounds_homNorm
  refine ⟨max 1 (C / c * quasiTriangleConst G), le_max_left _ _, fun x y ↦ ?_⟩
  have h1 : q (x * y) ≤ C * homNorm (x * y) := (hbounds (x * y)).2
  have h2 : homNorm (x * y) ≤ quasiTriangleConst G * (homNorm x + homNorm y) := homNorm_mul_le x y
  have h3 : homNorm x + homNorm y ≤ (q x + q y) / c := by
    have hx := (hbounds x).1; have hy := (hbounds y).1
    rw [le_div_iff₀' hc]; linarith
  have hK : C / c * quasiTriangleConst G ≤ max 1 (C / c * quasiTriangleConst G) := le_max_right _ _
  have hnn : 0 ≤ q x + q y := add_nonneg (q.nonneg x) (q.nonneg y)
  calc q (x * y)
    _ ≤ C * (quasiTriangleConst G * ((q x + q y) / c)) := by
        refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity))
        exact mul_le_mul_of_nonneg_left h3 quasiTriangleConst_pos.le
    _ = (C / c * quasiTriangleConst G) * (q x + q y) := by ring
    _ ≤ max 1 (C / c * quasiTriangleConst G) * (q x + q y) := mul_le_mul_of_nonneg_right hK hnn

/-! ### Surface Measure Regularity, Polar Decomposition, and Radon Uniqueness -/

/-- The Folland–Stein surface measure vanishes outside the unit quasi-sphere `q.unitSphere`. -/
theorem surfaceMeasure_compl_unitSphere : q.surfaceMeasure q.unitSphereᶜ = 0 := by
  have hm : MeasurableSet q.unitSphereᶜ := q.measurableSet_unitSphere.compl
  rw [surfaceMeasure_def, smul_apply, smul_eq_mul, Measure.map_apply q.measurable_radialProj hm,
    Measure.restrict_apply (hm.preimage q.measurable_radialProj)]
  have hempty : q.radialProj ⁻¹' q.unitSphereᶜ ∩ q.puncturedUnitBall = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    intro hnot hx
    exact hnot (q.radialProj_mem_unitSphere (q.pos_iff.mp hx.1))
  rw [hempty, measure_empty, mul_zero]

/-- Surface measure of the unit quasi-sphere equals its total measure on `Set.univ`. -/
@[simp]
theorem surfaceMeasure_unitSphere : q.surfaceMeasure q.unitSphere = q.surfaceMeasure Set.univ := by
  rw [← measure_add_measure_compl q.measurableSet_unitSphere, q.surfaceMeasure_compl_unitSphere,
    add_zero]

/-- `q.surfaceMeasure` has finite total mass. -/
theorem surfaceMeasure_univ_lt_top : q.surfaceMeasure Set.univ < ⊤ := by
  rw [surfaceMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply q.measurable_radialProj MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top q.haarMeasure_puncturedUnitBall_lt_top

/-- `q.surfaceMeasure` is a finite Borel measure on $G$. -/
instance isFiniteMeasure_surfaceMeasure : IsFiniteMeasure q.surfaceMeasure :=
  ⟨q.surfaceMeasure_univ_lt_top⟩

/-- `q.surfaceMeasure` is a Radon (`Measure.Regular`) Borel measure on $G$. -/
instance regular_surfaceMeasure : q.surfaceMeasure.Regular := by
  have : TopologicalSpace.PseudoMetrizableSpace G :=
    (coords (G := G)).isInducing.pseudoMetrizableSpace
  have : SigmaCompactSpace G := ⟨by
    rw [← (coords (G := G)).symm.surjective.range_eq, ← image_univ]
    exact isSigmaCompact_univ.image (coords (G := G)).symm.continuous⟩
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (μ := q.surfaceMeasure)

/-- Almost every point with respect to `q.surfaceMeasure` lies on `q.unitSphere`. -/
theorem ae_mem_unitSphere : ∀ᵐ y ∂q.surfaceMeasure, y ∈ q.unitSphere :=
  mem_ae_iff.mpr q.surfaceMeasure_compl_unitSphere

/-- Almost every point with respect to `q.surfaceMeasure` has quasi-norm `1`. -/
theorem ae_apply_eq_one : ∀ᵐ y ∂q.surfaceMeasure, q y = 1 := q.ae_mem_unitSphere

/-- For $r \ge 0$, almost every point $y$ with respect to `q.surfaceMeasure` satisfies
$q(\delta_r(y)) = r$. -/
theorem ae_apply_dilation_eq {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ y ∂q.surfaceMeasure, q (dilation r y) = r := by
  filter_upwards [q.ae_mem_unitSphere] with y hy
  exact q.apply_dilation_of_mem_unitSphere hr hy

/-- On any nontrivial homogeneous group, `q.surfaceMeasure` has strictly positive total mass. -/
theorem surfaceMeasure_univ_pos [Nontrivial G] : 0 < q.surfaceMeasure Set.univ := by
  rw [surfaceMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply q.measurable_radialProj MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (homDim_pos (G := G))).ne'
    q.haarMeasure_puncturedUnitBall_pos.ne'

/-- On any nontrivial homogeneous group, the surface area `q.sphereArea` is strictly positive. -/
theorem sphereArea_pos [Nontrivial G] : 0 < q.sphereArea :=
  ENNReal.toReal_pos (q.surfaceMeasure_univ_pos (G := G)).ne' q.surfaceMeasure_univ_lt_top.ne

/-- The surface area `q.sphereArea` is nonnegative. -/
theorem sphereArea_nonneg : 0 ≤ q.sphereArea := ENNReal.toReal_nonneg

/-- On any nontrivial homogeneous group, `q.sphereArea` is nonzero. -/
theorem sphereArea_ne_zero [Nontrivial G] : q.sphereArea ≠ 0 := q.sphereArea_pos.ne'

/-- Conversion of `ENNReal.ofReal q.sphereArea` to `q.surfaceMeasure Set.univ`. -/
@[simp]
theorem ofReal_sphereArea : ENNReal.ofReal q.sphereArea = q.surfaceMeasure Set.univ :=
  ENNReal.ofReal_toReal q.surfaceMeasure_univ_lt_top.ne

private lemma setLIntegral_Ioi_rpow_neg_Q_sub_one {t Q : ℝ} (ht : 0 < t) (hQ : 0 < Q) :
    ∫⁻ r in Ioi t, ENNReal.ofReal (r ^ (-Q - 1)) = ENNReal.ofReal (t ^ (-Q) / Q) := by
  have hlt : -Q - 1 < -1 := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hlt ht)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ Real.rpow_nonneg (ht.trans hr).le _),
    integral_Ioi_rpow_of_lt hlt ht]
  congr 1; rw [show -Q - 1 + 1 = -Q by ring]; ring

private lemma lintegral_polar_ray_rescale [Nontrivial G] {f : G → ENNReal} (hf : Measurable f)
    {z : G} {qz : ℝ} (hqz : 0 < qz) :
    ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (homDim G - 1)) * f (dilation r (dilation qz⁻¹ z)) =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (homDim G - 1)) *
          (ENNReal.ofReal (qz ^ homDim G) * f (dilation t z)) := by
  set Q := homDim G
  set πz := dilation qz⁻¹ z
  rw [setLIntegral_Ioi_mul_left_inv hqz
    (fun r ↦ ENNReal.ofReal (r ^ (Q - 1)) * f (dilation r πz))]
  have hmeas_in : Measurable (fun t : ℝ ↦
      ENNReal.ofReal ((qz * t) ^ (Q - 1)) * f (dilation (qz * t) πz)) :=
    (((measurable_const.mul measurable_id).pow_const _).ennreal_ofReal).mul
      (hf.comp (measurable_dilation_left πz |>.comp (measurable_const.mul measurable_id)))
  rw [← lintegral_const_mul _ hmeas_in]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hdil_eq : dilation (qz * t) πz = dilation t z := by
    rw [mul_comm qz t, ← dilation_dilation ht hqz πz, dilation_dilation_inv hqz z]
  have hpow_eq : ENNReal.ofReal qz * ENNReal.ofReal ((qz * t) ^ (Q - 1)) =
      ENNReal.ofReal (t ^ (Q - 1)) * ENNReal.ofReal (qz ^ Q) := by
    rw [← ENNReal.ofReal_mul hqz.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
    congr 1
    rw [Real.mul_rpow hqz.le ht.le, ← mul_assoc]
    have h1 : qz * qz ^ (Q - 1) = qz ^ Q := by
      have hQ0 : Q ≠ 0 := (homDim_pos (G := G)).ne'
      have hexp : (1 : ℝ) + (Q - 1) = Q := by ring
      rw [← Real.rpow_one_add' hqz.le (by rwa [hexp]), hexp]
    rw [h1, mul_comm]
  rw [hdil_eq, ← mul_assoc, hpow_eq, mul_assoc]

private lemma lintegral_polar_ball_rescale {f : G → ENNReal} (hf : Measurable f)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ (homDim G - 1)) *
        ∫⁻ z in q.puncturedUnitBall,
          ENNReal.ofReal (q z ^ homDim G) * f (dilation t z) ∂haarMeasure G =
      ∫⁻ u, ({u : G | 0 < q u ∧ q u < t}).indicator
        (fun u ↦ ENNReal.ofReal (t ^ (-homDim G - 1)) *
          (ENNReal.ofReal (q u ^ homDim G) * f u)) u ∂haarMeasure G := by
  set Q := homDim G
  set B : Set G := q.puncturedUnitBall
  set Bt : Set G := {u : G | 0 < q u ∧ q u < t}
  have hB : MeasurableSet B := q.measurableSet_puncturedUnitBall
  have hBt : MeasurableSet Bt :=
    (isOpen_lt continuous_const q.continuous).measurableSet.inter (q.measurableSet_openBall t)
  let k : G → ENNReal := Bt.indicator (fun u ↦ ENNReal.ofReal (q u ^ Q) * f u)
  have hk_meas : Measurable k := (((q.measurable.pow_const _).ennreal_ofReal).mul hf).indicator hBt
  have hrew : (∫⁻ z in B, ENNReal.ofReal (q z ^ Q) * f (dilation t z) ∂haarMeasure G) =
      ENNReal.ofReal (t ^ (-Q)) * ∫⁻ z, k (dilation t z) ∂haarMeasure G := by
    rw [← lintegral_indicator hB]
    have hpt : ∀ z, (B.indicator fun z ↦ ENNReal.ofReal (q z ^ Q) * f (dilation t z)) z =
        ENNReal.ofReal (t ^ (-Q)) * k (dilation t z) := by
      intro z
      have hmem : dilation t z ∈ Bt ↔ z ∈ B := by
        simp only [Bt, B, mem_puncturedUnitBall_iff, mem_ofPred_eq, q.dilation_pos ht z]
        exact ⟨fun ⟨h1, h2⟩ ↦
            ⟨(mul_pos_iff_of_pos_left ht).mp h1, (mul_lt_iff_lt_one_right ht).mp h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨mul_pos ht h1, (mul_lt_iff_lt_one_right ht).mpr h2⟩⟩
      by_cases hz : z ∈ B
      · rw [indicator_of_mem hz, show k (dilation t z) = _ from
          indicator_of_mem (hmem.mpr hz) _, q.dilation_pos ht z, ← mul_assoc,
          Real.mul_rpow ht.le (q.nonneg z), ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
          ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
          ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      · rw [indicator_of_notMem hz, show k (dilation t z) = 0 from
          indicator_of_notMem (mt hmem.mp hz) _, mul_zero]
    rw [lintegral_congr hpt,
      lintegral_const_mul' (ENNReal.ofReal (t ^ (-Q))) _ ENNReal.ofReal_ne_top]
  rw [hrew, lintegral_comp_dilation ht k]
  have hexp : ENNReal.ofReal (t ^ (Q - 1)) *
      (ENNReal.ofReal (t ^ (-Q)) * (ENNReal.ofReal (t ^ (-Q)) * ∫⁻ u, k u ∂haarMeasure G)) =
      ENNReal.ofReal (t ^ (-Q - 1)) * ∫⁻ u, k u ∂haarMeasure G := by
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _)),
      ← Real.rpow_add ht, ← Real.rpow_add ht, show Q - 1 + -Q + -Q = -Q - 1 by ring]
  rw [hexp, ← lintegral_const_mul' (ENNReal.ofReal (t ^ (-Q - 1))) _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ Bt <;> simp [k, hu]

private lemma lintegral_polar_inner_cancel [Nontrivial G] {f : G → ENNReal} :
    (∫⁻ u : G, ENNReal.ofReal (homDim G) *
        (∫⁻ t in Ioi (0 : ℝ), ({w : G | 0 < q w ∧ q w < t}).indicator
          (fun w ↦ ENNReal.ofReal (t ^ (-homDim G - 1)) *
            (ENNReal.ofReal (q w ^ homDim G) * f w)) u) ∂haarMeasure G) =
      ∫⁻ x in ({1} : Set G)ᶜ, f x ∂haarMeasure G := by
  have : T2Space G := t2Space G
  set Q := homDim G
  have hQ : 0 < Q := homDim_pos (G := G)
  rw [← lintegral_indicator (measurableSet_singleton (1 : G)).compl]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu1 : u = 1
  · subst hu1; simp
  · have hqu : 0 < q u := q.pos_of_ne_one hu1
    rw [indicator_of_mem (mem_compl_singleton_iff.mpr hu1)]
    have hinner : (∫⁻ t in Ioi (0 : ℝ), ({w : G | 0 < q w ∧ q w < t}).indicator
          (fun w ↦ ENNReal.ofReal (t ^ (-Q - 1)) * (ENNReal.ofReal (q w ^ Q) * f w)) u) =
        (∫⁻ t in Ioi (q u), ENNReal.ofReal (t ^ (-Q - 1))) *
          (ENNReal.ofReal (q u ^ Q) * f u) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      have hcongr (t : ℝ) :
          (Ioi (0 : ℝ)).indicator (fun t ↦ ({w : G | 0 < q w ∧ q w < t}).indicator
            (fun w ↦ ENNReal.ofReal (t ^ (-Q - 1)) * (ENNReal.ofReal (q w ^ Q) * f w)) u) t =
          (Ioi (q u)).indicator (fun t ↦ ENNReal.ofReal (t ^ (-Q - 1))) t *
            (ENNReal.ofReal (q u ^ Q) * f u) := by
        by_cases htu : q u < t
        · rw [indicator_of_mem (mem_Ioi.mpr (hqu.trans htu)),
            indicator_of_mem (show u ∈ {w : G | 0 < q w ∧ q w < t} from ⟨hqu, htu⟩),
            indicator_of_mem (mem_Ioi.mpr htu)]
        · by_cases ht0 : 0 < t
          · rw [indicator_of_mem (mem_Ioi.mpr ht0),
              indicator_of_notMem (fun h : 0 < q u ∧ q u < t ↦ htu h.2),
              indicator_of_notMem (show t ∉ Ioi (q u) from htu), zero_mul]
          · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0),
              indicator_of_notMem (show t ∉ Ioi (q u) from htu), zero_mul]
      have hm_ind :
          Measurable ((Ioi (q u)).indicator fun t : ℝ ↦ ENNReal.ofReal (t ^ (-Q - 1))) :=
        ((measurable_id.pow_const _).ennreal_ofReal).indicator measurableSet_Ioi
      rw [lintegral_congr hcongr, lintegral_mul_const _ hm_ind]
    rw [hinner, setLIntegral_Ioi_rpow_neg_Q_sub_one hqu hQ, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul hQ.le,
      ← ENNReal.ofReal_mul (mul_nonneg hQ.le (div_nonneg (Real.rpow_nonneg hqu.le _) hQ.le)),
      mul_div_cancel₀ _ hQ.ne', ← Real.rpow_add hqu, neg_add_cancel, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul]

/-- **Folland–Stein Polar Decomposition** (`lintegral` form): on any nontrivial homogeneous group
$G$ with quasi-norm $q$,
$\int_G^- f(x)\,d\mu(x) = \int_0^\infty r^{Q - 1}
\bigl(\int_{\mathfrak{S}_q}^- f(\delta_r y)\,d\sigma_q(y)\bigr)\,dr$. -/
theorem lintegral_eq_polar [Nontrivial G] {f : G → ENNReal} (hf : Measurable f) :
    ∫⁻ x : G, f x ∂haarMeasure G =
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (homDim G - 1)) * ∫⁻ y : G, f (dilation r y) ∂q.surfaceMeasure := by
  have : T2Space G := t2Space G
  have : LocallyCompactSpace G := locallyCompactSpace G
  have : SecondCountableTopology G := secondCountableTopology G
  set Q := homDim G
  set B : Set G := q.puncturedUnitBall
  have : IsFiniteMeasure ((haarMeasure G).restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact q.haarMeasure_puncturedUnitBall_lt_top⟩
  have hF1_meas : Measurable (fun p : ℝ × G ↦
      ENNReal.ofReal (p.1 ^ (Q - 1)) * f (dilation p.1 (q.radialProj p.2))) :=
    ((measurable_fst.pow_const _).ennreal_ofReal).mul
      (hf.comp (measurable_dilation_prod.comp (measurable_fst.prodMk
        (q.measurable_radialProj.comp measurable_snd))))
  have hF2_meas : Measurable (fun p : G × ℝ ↦
      ENNReal.ofReal (p.2 ^ (Q - 1)) * (ENNReal.ofReal (q p.1 ^ Q) * f (dilation p.2 p.1))) :=
    ((measurable_snd.pow_const _).ennreal_ofReal).mul
      ((((q.measurable.comp measurable_fst).pow_const _).ennreal_ofReal).mul
        (hf.comp (measurable_dilation_prod.comp (measurable_snd.prodMk measurable_fst))))
  have hS_meas : MeasurableSet {p : ℝ × G | 0 < q p.2 ∧ q p.2 < p.1} :=
    (isOpen_lt continuous_const (q.continuous.comp continuous_snd)).measurableSet.inter
      (isOpen_lt (q.continuous.comp continuous_snd) continuous_fst).measurableSet
  have hF3_meas : Measurable (fun p : ℝ × G ↦
      ({u : G | 0 < q u ∧ q u < p.1}).indicator
        (fun u ↦ ENNReal.ofReal (p.1 ^ (-Q - 1)) * (ENNReal.ofReal (q u ^ Q) * f u)) p.2) := by
    have heq : (fun p : ℝ × G ↦
        ({u : G | 0 < q u ∧ q u < p.1}).indicator
          (fun u ↦ ENNReal.ofReal (p.1 ^ (-Q - 1)) * (ENNReal.ofReal (q u ^ Q) * f u)) p.2) =
        {p : ℝ × G | 0 < q p.2 ∧ q p.2 < p.1}.indicator
          (fun p ↦ ENNReal.ofReal (p.1 ^ (-Q - 1)) * (ENNReal.ofReal (q p.2 ^ Q) * f p.2)) := by
      ext ⟨t, u⟩; by_cases h : 0 < q u ∧ q u < t <;> simp [h]
    rw [heq]
    exact (((measurable_fst.pow_const _).ennreal_ofReal).mul
      ((((q.measurable.comp measurable_snd).pow_const _).ennreal_ofReal).mul
        (hf.comp measurable_snd))).indicator hS_meas
  have hlhs : ∫⁻ x : G, f x ∂haarMeasure G = ∫⁻ x in ({1} : Set G)ᶜ, f x ∂haarMeasure G := by
    have hsplit := lintegral_add_compl f (measurableSet_singleton (1 : G)) (μ := haarMeasure G)
    rw [setLIntegral_measure_zero _ _ (haarMeasure_singleton_one (G := G)), zero_add] at hsplit
    exact hsplit.symm
  have hrhs_unfold :
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Q - 1)) *
          ∫⁻ y : G, f (dilation r y) ∂q.surfaceMeasure) =
        ENNReal.ofReal Q * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Q - 1)) *
          ∫⁻ z in B, f (dilation r (q.radialProj z)) ∂haarMeasure G := by
    have hrew (r : ℝ) :
        ENNReal.ofReal (r ^ (Q - 1)) * ∫⁻ y : G, f (dilation r y) ∂q.surfaceMeasure =
          ENNReal.ofReal Q * (ENNReal.ofReal (r ^ (Q - 1)) *
            ∫⁻ z in B, f (dilation r (q.radialProj z)) ∂haarMeasure G) := by
      have hfr : Measurable (fun y : G ↦ f (dilation r y)) := hf.comp (measurable_dilation_right r)
      rw [surfaceMeasure_def, lintegral_smul_measure, smul_eq_mul,
        lintegral_map hfr q.measurable_radialProj]
      ring
    rw [lintegral_congr hrew, lintegral_const_mul' (ENNReal.ofReal Q) _ ENNReal.ofReal_ne_top]
  have hstep_ray :
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Q - 1)) *
          ∫⁻ z in B, f (dilation r (q.radialProj z)) ∂haarMeasure G) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (Q - 1)) *
          ∫⁻ z in B, ENNReal.ofReal (q z ^ Q) * f (dilation t z) ∂haarMeasure G := by
    have hpull1 :
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Q - 1)) *
            ∫⁻ z in B, f (dilation r (q.radialProj z)) ∂haarMeasure G) =
          ∫⁻ z in B, (∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (Q - 1)) * f (dilation r (q.radialProj z))) ∂haarMeasure G := by
      have h1 (r : ℝ) :
          ENNReal.ofReal (r ^ (Q - 1)) *
              ∫⁻ z in B, f (dilation r (q.radialProj z)) ∂haarMeasure G =
            ∫⁻ z in B, ENNReal.ofReal (r ^ (Q - 1)) *
              f (dilation r (q.radialProj z)) ∂haarMeasure G := by
        rw [← lintegral_const_mul' (ENNReal.ofReal (r ^ (Q - 1))) _ ENNReal.ofReal_ne_top]
      rw [lintegral_congr h1]
      exact lintegral_lintegral_swap hF1_meas.aemeasurable
    have hpull2 :
        (∫⁻ z in B, (∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (Q - 1)) * (ENNReal.ofReal (q z ^ Q) * f (dilation t z)))
            ∂haarMeasure G) =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (Q - 1)) *
            ∫⁻ z in B, ENNReal.ofReal (q z ^ Q) * f (dilation t z) ∂haarMeasure G := by
      rw [lintegral_lintegral_swap hF2_meas.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [lintegral_const_mul' (ENNReal.ofReal (t ^ (Q - 1))) _ ENNReal.ofReal_ne_top]
    rw [hpull1,
      setLIntegral_congr_fun q.measurableSet_puncturedUnitBall
        (fun z (hz : z ∈ B) ↦ by
          simpa only [q.radialProj_def] using
            lintegral_polar_ray_rescale hf (q.mem_puncturedUnitBall_iff.mp hz).1),
      hpull2]
  rw [hrhs_unfold, hstep_ray,
    setLIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ q.lintegral_polar_ball_rescale hf ht),
    lintegral_lintegral_swap hF3_meas.aemeasurable,
    ← lintegral_const_mul' (ENNReal.ofReal Q) _ ENNReal.ofReal_ne_top,
    q.lintegral_polar_inner_cancel, ← hlhs]

variable (G) in
private noncomputable def polarRadialMeasure : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r ↦ ENNReal.ofReal (r ^ (homDim G - 1)))

private instance isSigmaFinite_polarRadialMeasure :
    SigmaFinite (polarRadialMeasure G) := by
  unfold polarRadialMeasure; infer_instance

private lemma map_polarRadialMeasure_prod_eq_haarMeasure [Nontrivial G] :
    Measure.map (fun p : ℝ × G ↦ dilation p.1 p.2)
        ((polarRadialMeasure G).prod q.surfaceMeasure) =
      haarMeasure G := by
  ext s hs
  have h_ind : Measurable (s.indicator (1 : G → ENNReal)) := measurable_one.indicator hs
  have h_prod : Measurable (fun p : ℝ × G ↦ s.indicator (1 : G → ENNReal) (dilation p.1 p.2)) :=
    h_ind.comp measurable_dilation_prod
  have h_meas_r : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (homDim G - 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_map h_ind measurable_dilation_prod,
    lintegral_prod (fun p : ℝ × G ↦ s.indicator 1 (dilation p.1 p.2)) h_prod.aemeasurable,
    polarRadialMeasure,
    lintegral_withDensity_eq_lintegral_mul _ h_meas_r h_prod.lintegral_prod_right',
    q.lintegral_eq_polar h_ind]
  rfl

/-- **Folland–Stein Polar Decomposition** (Bochner $L^1(G)$ form): on any nontrivial homogeneous
group $G$ with quasi-norm $q$, for every Banach-valued integrable function $f \in L^1(G; E)$,
$\int_G f(x)\,d\mu(x) = \int_0^\infty r^{Q - 1} \cdot
\int_{\mathfrak{S}_q} f(\delta_r y)\,d\sigma_q(y)\,dr$. -/
theorem integral_eq_polar [Nontrivial G] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G → E} (hf : Integrable f (haarMeasure G)) :
    ∫ x : G, f x ∂haarMeasure G =
      ∫ r in Ioi (0 : ℝ), r ^ (homDim G - 1) • ∫ y : G, f (dilation r y) ∂q.surfaceMeasure := by
  have hf_map : Integrable f
      (Measure.map (fun p : ℝ × G ↦ dilation p.1 p.2)
        ((polarRadialMeasure G).prod q.surfaceMeasure)) := by
    rwa [q.map_polarRadialMeasure_prod_eq_haarMeasure]
  have hf_prod : Integrable (fun p : ℝ × G ↦ f (dilation p.1 p.2))
      ((polarRadialMeasure G).prod q.surfaceMeasure) :=
    (integrable_map_measure hf_map.aestronglyMeasurable
      measurable_dilation_prod.aemeasurable).mp hf_map
  have h_meas_r : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (homDim G - 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  calc ∫ x : G, f x ∂haarMeasure G
    _ = ∫ x : G, f x ∂Measure.map (fun p : ℝ × G ↦ dilation p.1 p.2)
          ((polarRadialMeasure G).prod q.surfaceMeasure) := by
        rw [q.map_polarRadialMeasure_prod_eq_haarMeasure]
    _ = ∫ p : ℝ × G, f (dilation p.1 p.2) ∂((polarRadialMeasure G).prod q.surfaceMeasure) :=
        integral_map measurable_dilation_prod.aemeasurable hf_map.aestronglyMeasurable
    _ = ∫ r : ℝ, (∫ y : G, f (dilation r y) ∂q.surfaceMeasure) ∂polarRadialMeasure G :=
        integral_prod _ hf_prod
    _ = ∫ r in Ioi (0 : ℝ),
          (ENNReal.ofReal (r ^ (homDim G - 1))).toReal •
            ∫ y : G, f (dilation r y) ∂q.surfaceMeasure := by
        unfold polarRadialMeasure
        exact integral_withDensity_eq_integral_toReal_smul h_meas_r
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _
    _ = ∫ r in Ioi (0 : ℝ),
          r ^ (homDim G - 1) • ∫ y : G, f (dilation r y) ∂q.surfaceMeasure := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hr.out.le _)]

private lemma bochner_sector_eval [Nontrivial G] (σ : Measure G)
    (hσ_compl : σ q.unitSphereᶜ = 0)
    (hσ_pol : ∀ ⦃f : G → ℝ⦄, Integrable f (haarMeasure G) →
      ∫ x : G, f x ∂haarMeasure G =
        ∫ r in Ioi (0 : ℝ), ∫ y : G, f (dilation r y) * r ^ (homDim G - 1) ∂σ)
    {E : Set G} (hE : MeasurableSet E) :
    (haarMeasure G {x : G | 0 < q x ∧ q x < 1 ∧ q.radialProj x ∈ E}).toReal =
      (σ E).toReal * (1 / homDim G) := by
  set W : Set G := {x : G | 0 < q x ∧ q x < 1 ∧ q.radialProj x ∈ E}
  have hW_meas : MeasurableSet W :=
    (isOpen_lt continuous_const q.continuous).measurableSet.inter
      ((q.measurableSet_openBall 1).inter (hE.preimage q.measurable_radialProj))
  have hW_lt_top : haarMeasure G W < ⊤ :=
    (measure_mono fun _ (hx : _ ∈ W) ↦ q.mem_puncturedUnitBall_iff.mpr ⟨hx.1, hx.2.1⟩).trans_lt
      q.haarMeasure_puncturedUnitBall_lt_top
  let f : G → ℝ := W.indicator (fun _ ↦ (1 : ℝ))
  have hf_int : Integrable f (haarMeasure G) :=
    (integrableOn_const hW_lt_top.ne).integrable_indicator hW_meas
  have hlhs : ∫ x : G, f x ∂haarMeasure G = (haarMeasure G W).toReal :=
    integral_indicator_one hW_meas
  rw [← hlhs, hσ_pol hf_int]
  have hae : ∀ᵐ y ∂σ, y ∈ q.unitSphere := mem_ae_iff.mpr hσ_compl
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      (∫ y : G, f (dilation r y) * r ^ (homDim G - 1) ∂σ) =
        (Ioo (0 : ℝ) 1).indicator (fun r ↦ (σ E).toReal * r ^ (homDim G - 1)) r := by
    intro r (hr : 0 < r)
    rw [MeasureTheory.integral_mul_const]
    by_cases hr1 : r < 1
    · have hrm : r ∈ Ioo (0 : ℝ) 1 := ⟨hr, hr1⟩
      rw [indicator_of_mem hrm]
      congr 1
      rw [← Measure.real_def, ← integral_indicator_one hE]
      refine integral_congr_ae ?_
      filter_upwards [hae] with y hy
      have hq : q (dilation r y) = r := q.apply_dilation_of_mem_unitSphere hr.le hy
      have hd : q.radialProj (dilation r y) = y := by
        rw [radialProj_def, hq, dilation_inv_dilation hr]
      by_cases hyE : y ∈ E
      · have hmemW : dilation r y ∈ W := ⟨hq.symm ▸ hr, hq.symm ▸ hr1, hd.symm ▸ hyE⟩
        simp [f, hyE, hmemW]
      · have hnotW : dilation r y ∉ W := fun h ↦ hyE (hd ▸ h.2.2)
        simp [f, hyE, hnotW]
    · rw [indicator_of_notMem (fun h : r ∈ Ioo (0 : ℝ) 1 ↦ hr1 h.2)]
      have hae0 : ∀ᵐ y ∂σ, f (dilation r y) = 0 := by
        filter_upwards [hae] with y hy
        have hq : q (dilation r y) = r := q.apply_dilation_of_mem_unitSphere hr.le hy
        exact indicator_of_notMem (fun h : dilation r y ∈ W ↦ hr1 (hq ▸ h.2.1)) _
      rw [integral_congr_ae hae0, MeasureTheory.integral_zero, zero_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right Ioo_subset_Ioi_self, MeasureTheory.integral_const_mul]
  congr 1
  have hQ : 0 < homDim G := homDim_pos (G := G)
  have hgt : -1 < homDim G - 1 := by linarith
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hgt), show homDim G - 1 + 1 = homDim G by ring, Real.one_rpow,
    Real.zero_rpow hQ.ne', sub_zero]

/-- **Existence and Uniqueness of the Radon Polar Surface Measure**: on any nontrivial
homogeneous group $G$ with quasi-norm $q$, there exists a unique Radon (`Measure.Regular`) Borel
measure $\sigma$ supported on `q.unitSphere` satisfying the $L^1(G)$ polar decomposition formula. -/
theorem existsUnique_radon_polar [Nontrivial G] :
    ∃! σ : Measure G,
      σ q.unitSphereᶜ = 0 ∧ σ.Regular ∧
        ∀ ⦃f : G → ℝ⦄, Integrable f (haarMeasure G) →
          ∫ x : G, f x ∂haarMeasure G =
            ∫ r in Ioi (0 : ℝ), ∫ y : G, f (dilation r y) * r ^ (homDim G - 1) ∂σ := by
  have hpol : ∀ ⦃f : G → ℝ⦄, Integrable f (haarMeasure G) →
      ∫ x : G, f x ∂haarMeasure G =
        ∫ r in Ioi (0 : ℝ), ∫ y : G, f (dilation r y) * r ^ (homDim G - 1) ∂q.surfaceMeasure :=
    fun _ hf ↦ by
      rw [q.integral_eq_polar hf]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [smul_eq_mul, MeasureTheory.integral_mul_const, mul_comm]
  refine ⟨q.surfaceMeasure,
    ⟨q.surfaceMeasure_compl_unitSphere, q.regular_surfaceMeasure, hpol⟩, ?_⟩
  rintro σ ⟨hσ_compl, hσ_reg, hσ_pol⟩
  have _ : σ.Regular := hσ_reg
  have hσ_univ_lt_top : σ Set.univ < ⊤ := by
    rw [← measure_add_measure_compl q.measurableSet_unitSphere, hσ_compl, add_zero]
    exact q.isCompact_unitSphere.measure_lt_top
  have _ : IsFiniteMeasure σ := ⟨hσ_univ_lt_top⟩
  ext E hE
  have heq_mul : (σ E).toReal * (1 / homDim G) =
      (q.surfaceMeasure E).toReal * (1 / homDim G) := by
    rw [← q.bochner_sector_eval σ hσ_compl hσ_pol hE,
      ← q.bochner_sector_eval q.surfaceMeasure q.surfaceMeasure_compl_unitSphere hpol hE]
  have heq_real : (σ E).toReal = (q.surfaceMeasure E).toReal :=
    mul_right_cancel₀ (one_div_ne_zero (homDim_pos (G := G)).ne') heq_mul
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top σ E)
    (measure_ne_top q.surfaceMeasure E)).mp heq_real

/-- **Global uniqueness of polar surface measures** (`lintegral` form): relative to any Borel
measure $\mu$ on $G$, at most one measure $\sigma$ supported on `q.unitSphere` satisfies the
lower Lebesgue polar decomposition formula. -/
theorem surfaceMeasure_unique_of_lintegral_eq_polar [Nontrivial G] (μ σ₁ σ₂ : Measure G)
    (hσ₁_compl : σ₁ q.unitSphereᶜ = 0) (hσ₂_compl : σ₂ q.unitSphereᶜ = 0)
    (hpol₁ : ∀ ⦃f : G → ENNReal⦄, Measurable f →
      ∫⁻ x : G, f x ∂μ =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (homDim G - 1)) * ∫⁻ y : G, f (dilation r y) ∂σ₁)
    (hpol₂ : ∀ ⦃f : G → ENNReal⦄, Measurable f →
      ∫⁻ x : G, f x ∂μ =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (homDim G - 1)) * ∫⁻ y : G, f (dilation r y) ∂σ₂) :
    σ₁ = σ₂ := by
  have hQ : 0 < homDim G := homDim_pos (G := G)
  have hrad : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (homDim G - 1)) =
      ENNReal.ofReal (1 / homDim G) := by
    have hgt : -1 < homDim G - 1 := by linarith
    have hval : ∫ r in Ioo (0 : ℝ) 1, r ^ (homDim G - 1) = 1 / homDim G := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl hgt), show homDim G - 1 + 1 = homDim G by ring, Real.one_rpow,
        Real.zero_rpow hQ.ne', sub_zero]
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioo_rpow_iff zero_lt_one).mpr hgt),
      hval]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ Real.rpow_nonneg hr.1.le _
  have heval (σ : Measure G) (hσ_compl : σ q.unitSphereᶜ = 0)
      (hpol : ∀ ⦃f : G → ENNReal⦄, Measurable f →
        ∫⁻ x : G, f x ∂μ =
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (homDim G - 1)) * ∫⁻ y, f (dilation r y) ∂σ)
      {E : Set G} (hE : MeasurableSet E) :
      μ {x : G | 0 < q x ∧ q x < 1 ∧ q.radialProj x ∈ E} = ENNReal.ofReal (1 / homDim G) * σ E := by
    let W : Set G := {x : G | 0 < q x ∧ q x < 1 ∧ q.radialProj x ∈ E}
    have hW_meas : MeasurableSet W :=
      (isOpen_lt continuous_const q.continuous).measurableSet.inter
        ((q.measurableSet_openBall 1).inter (hE.preimage q.measurable_radialProj))
    rw [← lintegral_indicator_one hW_meas, hpol (measurable_one.indicator hW_meas)]
    have hae_sphere : ∀ᵐ y ∂σ, y ∈ q.unitSphere := mem_ae_iff.mpr hσ_compl
    have hinner : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (homDim G - 1)) *
            ∫⁻ y, W.indicator (1 : G → ENNReal) (dilation r y) ∂σ =
          ENNReal.ofReal (r ^ (homDim G - 1)) * (Ioo (0 : ℝ) 1).indicator (fun _ ↦ σ E) r := by
      intro r (hr : 0 < r)
      congr 1
      by_cases hr1 : r < 1
      · have hrm : r ∈ Ioo (0 : ℝ) 1 := ⟨hr, hr1⟩
        rw [indicator_of_mem hrm, ← lintegral_indicator_one hE]
        refine lintegral_congr_ae ?_
        filter_upwards [hae_sphere] with y hy
        have hq : q (dilation r y) = r := q.apply_dilation_of_mem_unitSphere hr.le hy
        have hd : q.radialProj (dilation r y) = y := by
          rw [radialProj_def, hq, dilation_inv_dilation hr]
        by_cases hyE : y ∈ E
        · have hmemW : dilation r y ∈ W := ⟨hq.symm ▸ hr, hq.symm ▸ hr1, hd.symm ▸ hyE⟩
          rw [indicator_of_mem hyE, indicator_of_mem hmemW]; rfl
        · rw [indicator_of_notMem hyE,
            indicator_of_notMem (fun h : dilation r y ∈ W ↦ hyE (hd ▸ h.2.2))]
      · rw [indicator_of_notMem (fun h : r ∈ Ioo (0 : ℝ) 1 ↦ hr1 h.2)]
        have hae0 : ∀ᵐ y ∂σ, W.indicator (1 : G → ENNReal) (dilation r y) = 0 := by
          filter_upwards [hae_sphere] with y hy
          have hq : q (dilation r y) = r := q.apply_dilation_of_mem_unitSphere hr.le hy
          exact indicator_of_notMem (fun h : dilation r y ∈ W ↦ hr1 (hq ▸ h.2.1)) _
        rw [lintegral_congr_ae hae0, lintegral_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hrestrict : ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (homDim G - 1)) * (Ioo (0 : ℝ) 1).indicator (fun _ ↦ σ E) r =
        (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (homDim G - 1))) * σ E := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      have hcongr (r : ℝ) :
          (Ioi (0 : ℝ)).indicator (fun r ↦
            ENNReal.ofReal (r ^ (homDim G - 1)) * (Ioo (0 : ℝ) 1).indicator (fun _ ↦ σ E) r) r =
          (Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal (r ^ (homDim G - 1))) r * σ E := by
        by_cases h : r ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem h.1, indicator_of_mem h, indicator_of_mem h]
        · by_cases hr0 : r ∈ Ioi (0 : ℝ)
          · rw [indicator_of_mem hr0, indicator_of_notMem h, indicator_of_notMem h, mul_zero,
              zero_mul]
          · rw [indicator_of_notMem hr0, indicator_of_notMem h, zero_mul]
      have hm_ind :
          Measurable ((Ioo (0 : ℝ) 1).indicator fun r : ℝ ↦ ENNReal.ofReal (r ^ (homDim G - 1))) :=
        ((measurable_id.pow_const _).ennreal_ofReal).indicator measurableSet_Ioo
      rw [lintegral_congr hcongr, lintegral_mul_const _ hm_ind]
    rw [hrestrict, hrad]
  ext E hE
  have heq : ENNReal.ofReal (1 / homDim G) * σ₁ E = ENNReal.ofReal (1 / homDim G) * σ₂ E := by
    rw [← heval σ₁ hσ₁_compl hpol₁ hE, ← heval σ₂ hσ₂_compl hpol₂ hE]
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hQ)).ne'
    ENNReal.ofReal_ne_top).mp heq

/-! ### Radial Reduction, Ball/Exterior Polar Integrals, and Power-Weight Formulas -/

private lemma lintegral_radial_sphere {r : ℝ} (hr : 0 < r) (g : ℝ → ENNReal) :
    ∫⁻ y : G, g (q (dilation r y)) ∂q.surfaceMeasure = ENNReal.ofReal q.sphereArea * g r := by
  calc ∫⁻ y : G, g (q (dilation r y)) ∂q.surfaceMeasure
    _ = ∫⁻ _ : G, g r ∂q.surfaceMeasure := by
        refine lintegral_congr_ae ?_
        filter_upwards [q.ae_apply_dilation_eq hr.le] with y hy
        rw [hy]
    _ = g r * q.surfaceMeasure Set.univ := lintegral_const (g r)
    _ = ENNReal.ofReal q.sphereArea * g r := by rw [← q.ofReal_sphereArea, mul_comm]

/-- Lower Lebesgue integral of a radial function $x \mapsto g(q(x))$ on a nontrivial homogeneous
group $G$. -/
theorem lintegral_radial [Nontrivial G] {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ x : G, g (q x) ∂haarMeasure G =
      ENNReal.ofReal q.sphereArea *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (homDim G - 1)) * g r := by
  have h_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (homDim G - 1)) * g r) :=
    ((measurable_id.pow_const _).ennreal_ofReal).mul hg
  rw [q.lintegral_eq_polar (f := fun x : G ↦ g (q x)) (hg.comp q.measurable),
    ← lintegral_const_mul _ h_meas]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [q.lintegral_radial_sphere hr g]
  ring

/-- Bochner integral of a Banach-valued radial function $x \mapsto g(q(x))$ on a nontrivial
homogeneous group $G$. -/
theorem integral_radial [Nontrivial G] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Integrable (fun x : G ↦ g (q x)) (haarMeasure G)) :
    ∫ x : G, g (q x) ∂haarMeasure G =
      q.sphereArea • ∫ r in Ioi (0 : ℝ), r ^ (homDim G - 1) • g r := by
  by_cases hE : CompleteSpace E
  · rw [q.integral_eq_polar hg, ← MeasureTheory.integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have h_inner : ∫ y : G, g (q (dilation r y)) ∂q.surfaceMeasure = q.sphereArea • g r := by
      calc ∫ y : G, g (q (dilation r y)) ∂q.surfaceMeasure
        _ = ∫ _ : G, g r ∂q.surfaceMeasure := by
            refine integral_congr_ae ?_
            filter_upwards [q.ae_apply_dilation_eq (le_of_lt hr)] with y hy
            rw [hy]
        _ = q.sphereArea • g r := by
            rw [MeasureTheory.integral_const, Measure.real_def, ← q.sphereArea_def]
    rw [h_inner, smul_comm]
  · simp [MeasureTheory.integral_of_not_completeSpace hE]

private lemma setLIntegral_preimage_q_eq_polar [Nontrivial G] {s : Set ℝ} (hs : MeasurableSet s)
    {f : G → ENNReal} (hf : Measurable f) :
    ∫⁻ x in q ⁻¹' s, f x ∂haarMeasure G =
      ∫⁻ r in s ∩ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (homDim G - 1)) * ∫⁻ y : G, f (dilation r y) ∂q.surfaceMeasure := by
  have hpre : MeasurableSet ((q : G → ℝ) ⁻¹' s) := hs.preimage q.measurable
  rw [← lintegral_indicator hpre, q.lintegral_eq_polar (hf.indicator hpre),
    ← Measure.restrict_restrict hs, ← lintegral_indicator hs]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  by_cases hrs : r ∈ s
  · rw [indicator_of_mem hrs]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [q.ae_apply_dilation_eq (le_of_lt hr)] with y hy
    exact indicator_of_mem (by rwa [mem_preimage, hy]) f
  · rw [indicator_of_notMem hrs]
    have hzero :
        ∫⁻ y : G, ((q : G → ℝ) ⁻¹' s).indicator f (dilation r y) ∂q.surfaceMeasure = 0 := by
      rw [← lintegral_zero (μ := q.surfaceMeasure)]
      refine lintegral_congr_ae ?_
      filter_upwards [q.ae_apply_dilation_eq (le_of_lt hr)] with y hy
      exact indicator_of_notMem (by rwa [mem_preimage, hy]) f
    rw [hzero, mul_zero]

/-- Polar decomposition restricted to the open quasi-ball `q.openBall R`. -/
theorem setLIntegral_openBall_eq_polar [Nontrivial G] (R : ℝ)
    {f : G → ENNReal} (hf : Measurable f) :
    ∫⁻ x in q.openBall R, f x ∂haarMeasure G =
      ∫⁻ r in Ioo 0 R,
        ENNReal.ofReal (r ^ (homDim G - 1)) * ∫⁻ y : G, f (dilation r y) ∂q.surfaceMeasure := by
  have hset : q.openBall R = (q : G → ℝ) ⁻¹' Iio R := Set.ext fun _ ↦ q.mem_openBall_iff
  rw [hset, q.setLIntegral_preimage_q_eq_polar measurableSet_Iio hf, inter_comm]
  rfl

/-- Polar decomposition restricted to the exterior `(q.openBall R)ᶜ` for $R > 0$. -/
theorem setLIntegral_compl_openBall_eq_polar [Nontrivial G] {R : ℝ} (hR : 0 < R)
    {f : G → ENNReal} (hf : Measurable f) :
    ∫⁻ x in (q.openBall R)ᶜ, f x ∂haarMeasure G =
      ∫⁻ r in Ioi R,
        ENNReal.ofReal (r ^ (homDim G - 1)) * ∫⁻ y : G, f (dilation r y) ∂q.surfaceMeasure := by
  have hset : (q.openBall R)ᶜ = (q : G → ℝ) ⁻¹' Ici R := by ext x; simp
  have hinter : Ici R ∩ Ioi (0 : ℝ) = Ici R := inter_eq_left.mpr fun _ hr ↦ hR.trans_le hr
  rw [hset, q.setLIntegral_preimage_q_eq_polar measurableSet_Ici hf, hinter,
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]

/-- Lower Lebesgue integral of a radial function $x \mapsto g(q(x))$ over `q.openBall R`. -/
lemma setLIntegral_radial_openBall [Nontrivial G] (R : ℝ) {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ x in q.openBall R, g (q x) ∂haarMeasure G =
      ENNReal.ofReal q.sphereArea *
        ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ (homDim G - 1)) * g r := by
  have h_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (homDim G - 1)) * g r) :=
    ((measurable_id.pow_const _).ennreal_ofReal).mul hg
  rw [q.setLIntegral_openBall_eq_polar R (f := fun x : G ↦ g (q x)) (hg.comp q.measurable),
    ← lintegral_const_mul _ h_meas]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  rw [q.lintegral_radial_sphere hr.1 g]
  ring

/-- Lower Lebesgue integral of a radial function $x \mapsto g(q(x))$ over `(q.openBall R)ᶜ` for
$R > 0$. -/
lemma setLIntegral_radial_compl_openBall [Nontrivial G] {R : ℝ} (hR : 0 < R)
    {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ x in (q.openBall R)ᶜ, g (q x) ∂haarMeasure G =
      ENNReal.ofReal q.sphereArea *
        ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (homDim G - 1)) * g r := by
  have h_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (homDim G - 1)) * g r) :=
    ((measurable_id.pow_const _).ennreal_ofReal).mul hg
  rw [q.setLIntegral_compl_openBall_eq_polar hR (f := fun x : G ↦ g (q x)) (hg.comp q.measurable),
    ← lintegral_const_mul _ h_meas]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [q.lintegral_radial_sphere (hR.trans hr) g]
  ring

private lemma setLIntegral_rpow_openBall_eq_Ioo [Nontrivial G] (γ R : ℝ) :
    ∫⁻ y in q.openBall R, ENNReal.ofReal (q y ^ γ) ∂haarMeasure G =
      ENNReal.ofReal q.sphereArea *
        ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ (γ + homDim G - 1)) := by
  rw [q.setLIntegral_radial_openBall R (g := fun r : ℝ ↦ ENNReal.ofReal (r ^ γ))
    ((measurable_id.pow_const γ).ennreal_ofReal)]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), ← Real.rpow_add hr.1,
    sub_add_eq_add_sub, add_comm (homDim G) γ]

private lemma setLIntegral_rpow_compl_openBall_eq_Ioi [Nontrivial G] {R : ℝ} (hR : 0 < R) (γ : ℝ) :
    ∫⁻ y in (q.openBall R)ᶜ, ENNReal.ofReal (q y ^ γ) ∂haarMeasure G =
      ENNReal.ofReal q.sphereArea *
        ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (γ + homDim G - 1)) := by
  rw [q.setLIntegral_radial_compl_openBall hR (g := fun r : ℝ ↦ ENNReal.ofReal (r ^ γ))
    ((measurable_id.pow_const γ).ennreal_ofReal)]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := hR.trans hr
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _), ← Real.rpow_add hr0,
    sub_add_eq_add_sub, add_comm (homDim G) γ]

private lemma integrableOn_rpow_of_setLIntegral {s : Set G} {γ c : ℝ}
    (h : ∫⁻ y in s, ENNReal.ofReal (q y ^ γ) ∂haarMeasure G = ENNReal.ofReal c) :
    IntegrableOn (fun y : G ↦ q y ^ γ) s (haarMeasure G) := by
  refine ⟨(q.measurable.pow_const γ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ Real.rpow_nonneg (q.nonneg y) γ), h]
  exact ENNReal.ofReal_lt_top

private lemma setIntegral_rpow_of_setLIntegral {s : Set G} {γ c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ y in s, ENNReal.ofReal (q y ^ γ) ∂haarMeasure G = ENNReal.ofReal c) :
    ∫ y in s, q y ^ γ ∂haarMeasure G = c := by
  have hnn : 0 ≤ᵐ[(haarMeasure G).restrict s] fun y : G ↦ q y ^ γ :=
    ae_of_all _ fun y ↦ Real.rpow_nonneg (q.nonneg y) γ
  have hof := ofReal_integral_eq_lintegral_ofReal (q.integrableOn_rpow_of_setLIntegral h) hnn
  rw [h] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) hc).mp hof

/-- Power-weight lower Lebesgue integral over `q.openBall R` when $\gamma + Q > 0$ and $R > 0$:
$\int_{B_q(R)}^- q(y)^\gamma\,d\mu(y) = \frac{|\mathfrak{S}_q|}{\gamma + Q} R^{\gamma + Q}$. -/
theorem setLIntegral_rpow_openBall [Nontrivial G] {γ R : ℝ}
    (hγ : 0 < γ + homDim G) (hR : 0 < R) :
    ∫⁻ y in q.openBall R, ENNReal.ofReal (q y ^ γ) ∂haarMeasure G =
      ENNReal.ofReal (q.sphereArea * R ^ (γ + homDim G) / (γ + homDim G)) := by
  rw [q.setLIntegral_rpow_openBall_eq_Ioo,
    setLIntegral_Ioo_rpow_of_gt (by linarith) hR, sub_add_cancel,
    ← ENNReal.ofReal_mul q.sphereArea_nonneg, mul_div_assoc]

/-- When $\gamma + Q > 0$ and $R > 0$, $y \mapsto q(y)^\gamma$ is Haar-integrable on
`q.openBall R`. -/
lemma integrableOn_rpow_openBall [Nontrivial G] {γ R : ℝ}
    (hγ : 0 < γ + homDim G) (hR : 0 < R) :
    IntegrableOn (fun y : G ↦ q y ^ γ) (q.openBall R) (haarMeasure G) :=
  q.integrableOn_rpow_of_setLIntegral (q.setLIntegral_rpow_openBall hγ hR)

/-- Power-weight Bochner integral over `q.openBall R` when $\gamma + Q > 0$ and $R > 0$:
$\int_{B_q(R)} q(y)^\gamma\,d\mu(y) = \frac{|\mathfrak{S}_q|}{\gamma + Q} R^{\gamma + Q}$. -/
theorem setIntegral_rpow_openBall [Nontrivial G] {γ R : ℝ}
    (hγ : 0 < γ + homDim G) (hR : 0 < R) :
    ∫ y in q.openBall R, q y ^ γ ∂haarMeasure G =
      q.sphereArea * R ^ (γ + homDim G) / (γ + homDim G) :=
  q.setIntegral_rpow_of_setLIntegral
    (div_nonneg (mul_nonneg q.sphereArea_nonneg (Real.rpow_nonneg hR.le _)) hγ.le)
    (q.setLIntegral_rpow_openBall hγ hR)

/-- When $\gamma + Q \le 0$ and $R > 0$, the power-weight integral over `q.openBall R` diverges to
$\infty$. -/
theorem setLIntegral_rpow_openBall_eq_top [Nontrivial G] {γ R : ℝ}
    (hγ : γ + homDim G ≤ 0) (hR : 0 < R) :
    ∫⁻ y in q.openBall R, ENNReal.ofReal (q y ^ γ) ∂haarMeasure G = ⊤ := by
  rw [q.setLIntegral_rpow_openBall_eq_Ioo,
    setLIntegral_Ioo_rpow_eq_top_of_le (by linarith) hR,
    ENNReal.mul_top (by rw [q.ofReal_sphereArea]; exact (q.surfaceMeasure_univ_pos (G := G)).ne')]

/-- Power-weight lower Lebesgue integral over `(q.openBall R)ᶜ` when $\gamma + Q < 0$ and
$R > 0$:
$\int_{G \setminus B_q(R)}^- q(y)^\gamma\,d\mu(y) =
\frac{|\mathfrak{S}_q|}{-(\gamma + Q)} R^{\gamma + Q}$. -/
theorem setLIntegral_rpow_compl_openBall [Nontrivial G] {γ R : ℝ}
    (hγ : γ + homDim G < 0) (hR : 0 < R) :
    ∫⁻ y in (q.openBall R)ᶜ, ENNReal.ofReal (q y ^ γ) ∂haarMeasure G =
      ENNReal.ofReal (q.sphereArea * R ^ (γ + homDim G) / -(γ + homDim G)) := by
  rw [q.setLIntegral_rpow_compl_openBall_eq_Ioi hR,
    setLIntegral_Ioi_rpow_of_lt (by linarith) hR, sub_add_cancel,
    ← ENNReal.ofReal_mul q.sphereArea_nonneg, mul_div_assoc]

/-- When $\gamma + Q < 0$ and $R > 0$, $y \mapsto q(y)^\gamma$ is Haar-integrable on
`(q.openBall R)ᶜ`. -/
lemma integrableOn_rpow_compl_openBall [Nontrivial G] {γ R : ℝ}
    (hγ : γ + homDim G < 0) (hR : 0 < R) :
    IntegrableOn (fun y : G ↦ q y ^ γ) (q.openBall R)ᶜ (haarMeasure G) :=
  q.integrableOn_rpow_of_setLIntegral (q.setLIntegral_rpow_compl_openBall hγ hR)

/-- Power-weight Bochner integral over `(q.openBall R)ᶜ` when $\gamma + Q < 0$ and $R > 0$:
$\int_{G \setminus B_q(R)} q(y)^\gamma\,d\mu(y) =
\frac{|\mathfrak{S}_q|}{-(\gamma + Q)} R^{\gamma + Q}$. -/
theorem setIntegral_rpow_compl_openBall [Nontrivial G] {γ R : ℝ}
    (hγ : γ + homDim G < 0) (hR : 0 < R) :
    ∫ y in (q.openBall R)ᶜ, q y ^ γ ∂haarMeasure G =
      q.sphereArea * R ^ (γ + homDim G) / -(γ + homDim G) :=
  q.setIntegral_rpow_of_setLIntegral
    (div_nonneg (mul_nonneg q.sphereArea_nonneg (Real.rpow_nonneg hR.le _)) (neg_nonneg.mpr hγ.le))
    (q.setLIntegral_rpow_compl_openBall hγ hR)

/-- When $\gamma + Q \ge 0$ and $R > 0$, the power-weight integral over `(q.openBall R)ᶜ` diverges
to $\infty$. -/
theorem setLIntegral_rpow_compl_openBall_eq_top [Nontrivial G] {γ R : ℝ}
    (hγ : 0 ≤ γ + homDim G) (hR : 0 < R) :
    ∫⁻ y in (q.openBall R)ᶜ, ENNReal.ofReal (q y ^ γ) ∂haarMeasure G = ⊤ := by
  rw [q.setLIntegral_rpow_compl_openBall_eq_Ioi hR,
    setLIntegral_Ioi_rpow_eq_top_of_ge (by linarith) hR,
    ENNReal.mul_top (by rw [q.ofReal_sphereArea]; exact (q.surfaceMeasure_univ_pos (G := G)).ne')]

/-- Exact Haar volume of the open quasi-ball `q.openBall R` ($R > 0$):
$\mu(B_q(R)) = \frac{|\mathfrak{S}_q|}{Q} R^Q$. -/
theorem haarMeasure_openBall [Nontrivial G] {R : ℝ} (hR : 0 < R) :
    haarMeasure G (q.openBall R) = ENNReal.ofReal (q.sphereArea * R ^ homDim G / homDim G) := by
  have h_int := q.setLIntegral_rpow_openBall (γ := 0) (by simpa using homDim_pos (G := G)) hR
  simpa only [Real.rpow_zero, ENNReal.ofReal_one, setLIntegral_one, zero_add] using h_int

/-- For $R > 0$, `q.openBall R` has strictly positive Haar measure. -/
theorem haarMeasure_openBall_pos [Nontrivial G] {R : ℝ} (hR : 0 < R) :
    0 < haarMeasure G (q.openBall R) := by
  rw [q.haarMeasure_openBall hR, ENNReal.ofReal_pos]
  exact div_pos (mul_pos q.sphereArea_pos (Real.rpow_pos_of_pos hR _)) (homDim_pos (G := G))

end BasicAPI

end QuasiNorm

end HomogeneousGroup
