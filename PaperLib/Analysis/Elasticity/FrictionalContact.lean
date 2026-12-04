module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Frictional Contact Complementarity and Barton–Bandis Fracture Elasticity

Reusable continuum contact-mechanics infrastructure on real inner-product and normed spaces:

1. **Normal–tangential orthogonal decomposition** relative to a unit normal `n : E`
   (`Elasticity.normalComponent`, `Elasticity.tangentialComponent`), with linearity, idempotence,
   orthogonality, Pythagorean norm splitting, and Cauchy–Schwarz / contraction bounds.
2. **Signorini normal non-penetration complementarity and Augmented Lagrangian**
   (`Elasticity.IsNormalContact`, `Elasticity.normalComplementarity`), including the exact
   equivalence `normalComplementarity c gap lamN = 0 ↔ IsNormalContact gap lamN` for `0 < c`.
3. **Coulomb friction law, Augmented Lagrangian tangential complementarity, and ε-regularization**
   (`Elasticity.IsCoulombFriction`, `Elasticity.tangentialComplementarity`,
   `Elasticity.regTangentialComplementarity`), including the exact equivalence
   `tangentialComplementarity c b lamT uT = 0 ↔ IsCoulombFriction b lamT uT` for `0 < c` and
   `0 ≤ b`, together with the three-way mutually exclusive state classification (open, sticking,
   sliding) for coupled normal–tangential contact.
4. **Barton–Bandis hyperbolic normal fracture closure law**
   (`Elasticity.bartonBandisClosure`, `Elasticity.bartonBandisCompliance`), including strict
   positivity of the tangential compliance, the asymptotic closure bound `-duMax < Δu`, exact
   differentiability (`HasDerivAt`), and strict monotonicity on `Set.Iio (duMax * kn)` and
   `Set.Iic 0`.
5. **`[Nontrivial]` witnesses** on `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`
   exhibiting open, sticking, and sliding contact states, negative contact/friction states, and
   concrete Barton–Bandis closure and compliance evaluations.

## Main declarations

- `Elasticity.normalComponent`, `Elasticity.normalComponent_def`,
  `Elasticity.tangentialComponent`, `Elasticity.tangentialComponent_def`,
  `Elasticity.normalComponent_self`, `Elasticity.tangentialComponent_self`,
  `Elasticity.tangentialComponent_inner_normal`, `Elasticity.normalComponent_tangentialComponent`,
  `Elasticity.tangentialComponent_idem`, `Elasticity.normalComponent_smul_add_tangentialComponent`,
  `Elasticity.inner_eq_normal_add_tangential`, `Elasticity.norm_sq_eq_normal_sq_add_tangential_sq`,
  `Elasticity.abs_normalComponent_le_norm`, `Elasticity.norm_tangentialComponent_le_norm`.
- `Elasticity.IsNormalContact`, `Elasticity.isNormalContact_iff`,
  `Elasticity.normalComplementarity`, `Elasticity.normalComplementarity_def`,
  `Elasticity.normalComplementarity_eq_ite`, `Elasticity.normalComplementarity_eq_neg_mul_of_lt`,
  `Elasticity.normalComplementarity_eq_self_of_le`, `Elasticity.normalComplementarity_eq_zero_iff`.
- `Elasticity.IsCoulombFriction`, `Elasticity.isCoulombFriction_iff`,
  `Elasticity.isCoulombFriction_zero_iff`, `Elasticity.tangentialComplementarity`,
  `Elasticity.tangentialComplementarity_def`, `Elasticity.tangentialComplementarity_of_nonpos`,
  `Elasticity.tangentialComplementarity_of_lt`, `Elasticity.tangentialComplementarity_of_le`,
  `Elasticity.regTangentialComplementarity`, `Elasticity.regTangentialComplementarity_def`,
  `Elasticity.regTangentialComplementarity_eq_tangentialComplementarity_of_le`,
  `Elasticity.regTangentialComplementarity_zero`,
  `Elasticity.tangentialComplementarity_eq_zero_iff`,
  `Elasticity.frictionalContact_trichotomy`.
- `Elasticity.bartonBandisClosure`, `Elasticity.bartonBandisClosure_def`,
  `Elasticity.bartonBandisCompliance`, `Elasticity.bartonBandisCompliance_def`,
  `Elasticity.bartonBandisClosure_zero`, `Elasticity.bartonBandisCompliance_zero`,
  `Elasticity.bartonBandisCompliance_pos`, `Elasticity.bartonBandisClosure_nonpos`,
  `Elasticity.neg_lt_bartonBandisClosure`, `Elasticity.hasDerivAt_bartonBandisClosure`,
  `Elasticity.strictMonoOn_bartonBandisClosure_Iio`,
  `Elasticity.strictMonoOn_bartonBandisClosure`.
- Non-vacuity and contrast witnesses: `Elasticity.exists_frictionalContact_witness_fin2`,
  `Elasticity.exists_frictionalContact_witness_fin3`,
  `Elasticity.exists_not_isNormalContact_real`,
  `Elasticity.exists_not_isCoulombFriction_fin2`,
  `Elasticity.exists_not_isCoulombFriction_fin3`,
  `Elasticity.exists_bartonBandis_witness`.
-/

public section

namespace Elasticity

open scoped InnerProductSpace

/-! ### 1. Normal–Tangential Orthogonal Decomposition -/

section NormalTangential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scalar normal component `⟪v, n⟫_ℝ` of a vector `v` along a direction `n`. -/
def normalComponent (n v : E) : ℝ := ⟪v, n⟫_ℝ

theorem normalComponent_def (n v : E) : normalComponent n v = ⟪v, n⟫_ℝ := by rfl

/-- Tangential projection `v - ⟪v, n⟫_ℝ • n` of a vector `v` orthogonal to a direction `n`. -/
def tangentialComponent (n v : E) : E := v - ⟪v, n⟫_ℝ • n

theorem tangentialComponent_def (n v : E) : tangentialComponent n v = v - ⟪v, n⟫_ℝ • n := by rfl

@[simp, grind =]
theorem normalComponent_zero (n : E) : normalComponent n 0 = 0 := by
  simp [normalComponent_def]

@[simp, grind =]
theorem normalComponent_add (n u v : E) :
    normalComponent n (u + v) = normalComponent n u + normalComponent n v := by
  simp [normalComponent_def, inner_add_left]

@[simp, grind =]
theorem normalComponent_sub (n u v : E) :
    normalComponent n (u - v) = normalComponent n u - normalComponent n v := by
  simp [normalComponent_def, inner_sub_left]

@[simp, grind =]
theorem normalComponent_neg (n v : E) :
    normalComponent n (-v) = -normalComponent n v := by
  simp [normalComponent_def]

@[simp, grind =]
theorem normalComponent_smul (n : E) (r : ℝ) (v : E) :
    normalComponent n (r • v) = r * normalComponent n v := by
  simp [normalComponent_def, real_inner_smul_left]

@[simp, grind =]
theorem tangentialComponent_zero (n : E) : tangentialComponent n 0 = 0 := by
  simp [tangentialComponent_def]

@[simp, grind =]
theorem tangentialComponent_add (n u v : E) :
    tangentialComponent n (u + v) = tangentialComponent n u + tangentialComponent n v := by
  simp only [tangentialComponent_def, inner_add_left, add_smul]
  abel

@[simp, grind =]
theorem tangentialComponent_sub (n u v : E) :
    tangentialComponent n (u - v) = tangentialComponent n u - tangentialComponent n v := by
  simp only [tangentialComponent_def, inner_sub_left, sub_smul]
  abel

@[simp, grind =]
theorem tangentialComponent_neg (n v : E) :
    tangentialComponent n (-v) = -tangentialComponent n v := by
  simp only [tangentialComponent_def, inner_neg_left, neg_smul]
  abel

@[simp, grind =]
theorem tangentialComponent_smul (n : E) (r : ℝ) (v : E) :
    tangentialComponent n (r • v) = r • tangentialComponent n v := by
  simp only [tangentialComponent_def, real_inner_smul_left, smul_sub, smul_smul]

/-- For a unit vector `n`, the normal component of `n` itself is `1`. -/
theorem normalComponent_self {n : E} (hn : ‖n‖ = 1) : normalComponent n n = 1 := by
  rw [normalComponent_def, real_inner_self_eq_norm_sq, hn, one_pow]

/-- For a unit vector `n`, the tangential component of `n` itself vanishes. -/
theorem tangentialComponent_self {n : E} (hn : ‖n‖ = 1) : tangentialComponent n n = 0 := by
  rw [tangentialComponent_def, ← normalComponent_def, normalComponent_self hn, one_smul, sub_self]

/-- For a unit vector `n`, the tangential component of any vector `v` is orthogonal to `n`. -/
theorem tangentialComponent_inner_normal {n : E} (hn : ‖n‖ = 1) (v : E) :
    ⟪tangentialComponent n v, n⟫_ℝ = 0 := by
  rw [tangentialComponent_def, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self]

/-- For a unit vector `n`, the normal component of a tangential component vanishes. -/
theorem normalComponent_tangentialComponent {n : E} (hn : ‖n‖ = 1) (v : E) :
    normalComponent n (tangentialComponent n v) = 0 :=
  tangentialComponent_inner_normal hn v

/-- For a unit vector `n`, tangential projection is idempotent. -/
theorem tangentialComponent_idem {n : E} (hn : ‖n‖ = 1) (v : E) :
    tangentialComponent n (tangentialComponent n v) = tangentialComponent n v := by
  rw [tangentialComponent_def, tangentialComponent_inner_normal hn, zero_smul, sub_zero]

/-- Recomposition of a vector from its normal and tangential parts. -/
theorem normalComponent_smul_add_tangentialComponent (n v : E) :
    normalComponent n v • n + tangentialComponent n v = v := by
  rw [normalComponent_def, tangentialComponent_def, add_sub_cancel]

/-- For a unit vector `n`, the inner product splits orthogonally into normal and tangential
parts. -/
theorem inner_eq_normal_add_tangential {n : E} (hn : ‖n‖ = 1) (u v : E) :
    ⟪u, v⟫_ℝ =
      normalComponent n u * normalComponent n v +
        ⟪tangentialComponent n u, tangentialComponent n v⟫_ℝ := by
  conv_lhs =>
    rw [← normalComponent_smul_add_tangentialComponent n u,
      ← normalComponent_smul_add_tangentialComponent n v]
  rw [inner_add_left, inner_add_right, inner_add_right]
  have h1 : ⟪normalComponent n u • n, normalComponent n v • n⟫_ℝ =
      normalComponent n u * normalComponent n v := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow,
      mul_one]
  have h2 : ⟪normalComponent n u • n, tangentialComponent n v⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_comm, tangentialComponent_inner_normal hn, mul_zero]
  have h3 : ⟪tangentialComponent n u, normalComponent n v • n⟫_ℝ = 0 := by
    rw [real_inner_smul_right, tangentialComponent_inner_normal hn, mul_zero]
  rw [h1, h2, h3, add_zero, zero_add]

/-- Pythagorean norm identity for the normal–tangential decomposition relative to a unit vector. -/
theorem norm_sq_eq_normal_sq_add_tangential_sq {n : E} (hn : ‖n‖ = 1) (v : E) :
    ‖v‖ ^ 2 = (normalComponent n v) ^ 2 + ‖tangentialComponent n v‖ ^ 2 := by
  have h := inner_eq_normal_add_tangential hn v v
  rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq] at h

/-- Cauchy–Schwarz bound for the normal component relative to a unit vector. -/
theorem abs_normalComponent_le_norm {n : E} (hn : ‖n‖ = 1) (v : E) :
    |normalComponent n v| ≤ ‖v‖ := by
  rw [normalComponent_def]
  simpa [hn] using abs_real_inner_le_norm v n

/-- Contraction bound for the tangential projection relative to a unit vector. -/
theorem norm_tangentialComponent_le_norm {n : E} (hn : ‖n‖ = 1) (v : E) :
    ‖tangentialComponent n v‖ ≤ ‖v‖ := by
  have hsq : ‖tangentialComponent n v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_eq_normal_sq_add_tangential_sq hn v]
    nlinarith [sq_nonneg (normalComponent n v)]
  exact le_of_sq_le_sq hsq (norm_nonneg v)

end NormalTangential

/-! ### 2. Signorini Normal Contact Complementarity and Augmented Lagrangian -/

section NormalContact

/-- Signorini normal non-penetration complementarity for a normal gap `gap` and normal contact
traction `lamN`: nonnegative gap `0 ≤ gap`, compressive (nonpositive) normal traction `lamN ≤ 0`,
and complementarity `lamN * gap = 0`. -/
def IsNormalContact (gap lamN : ℝ) : Prop :=
  0 ≤ gap ∧ lamN ≤ 0 ∧ lamN * gap = 0

@[simp, grind =]
theorem isNormalContact_iff (gap lamN : ℝ) :
    IsNormalContact gap lamN ↔ 0 ≤ gap ∧ lamN ≤ 0 ∧ lamN * gap = 0 := by rfl

/-- Augmented Lagrangian normal contact complementarity residual
`C_n(gap, lamN) = lamN + max 0 (-lamN - c * gap)` with augmentation parameter `c`. -/
def normalComplementarity (c gap lamN : ℝ) : ℝ :=
  lamN + max 0 (-lamN - c * gap)

theorem normalComplementarity_def (c gap lamN : ℝ) :
    normalComplementarity c gap lamN = lamN + max 0 (-lamN - c * gap) := by rfl

/-- Piecewise representation of `Elasticity.normalComplementarity` separating the active contact
branch `lamN + c * gap < 0` from the open branch `0 ≤ lamN + c * gap`. -/
theorem normalComplementarity_eq_ite (c gap lamN : ℝ) :
    normalComplementarity c gap lamN =
      if lamN + c * gap < 0 then -c * gap else lamN := by
  rw [normalComplementarity_def]
  split_ifs with h
  · rw [max_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by linarith)]
    ring

@[simp, grind =]
theorem normalComplementarity_eq_neg_mul_of_lt {c gap lamN : ℝ} (h : lamN + c * gap < 0) :
    normalComplementarity c gap lamN = -c * gap := by
  rw [normalComplementarity_eq_ite, ite_eq_left h]

@[simp, grind =]
theorem normalComplementarity_eq_self_of_le {c gap lamN : ℝ} (h : 0 ≤ lamN + c * gap) :
    normalComplementarity c gap lamN = lamN := by
  rw [normalComplementarity_eq_ite, ite_eq_right (not_lt.mpr h)]

/-- For any positive augmentation parameter `c > 0`, the Augmented Lagrangian normal residual
vanishes if and only if Signorini normal contact complementarity `Elasticity.IsNormalContact`
holds. -/
theorem normalComplementarity_eq_zero_iff {c gap lamN : ℝ} (hc : 0 < c) :
    normalComplementarity c gap lamN = 0 ↔ IsNormalContact gap lamN := by
  rw [normalComplementarity_eq_ite, isNormalContact_iff]
  split_ifs with h
  · constructor
    · intro h0
      have hgap : gap = 0 := by nlinarith
      subst hgap
      refine ⟨le_rfl, ?_, by ring⟩
      linarith
    · rintro ⟨hgap, _, hmul⟩
      have hgap0 : gap = 0 := by
        rcases mul_eq_zero.mp hmul with hlam | hgap0
        · exfalso
          have : 0 ≤ c * gap := mul_nonneg hc.le hgap
          linarith
        · exact hgap0
      simp [hgap0]
  · push Not at h
    constructor
    · intro hlam
      subst hlam
      have hgap : 0 ≤ gap := by nlinarith
      exact ⟨hgap, le_rfl, by ring⟩
    · rintro ⟨hgap, hlam, hmul⟩
      rcases mul_eq_zero.mp hmul with hlam0 | hgap0
      · exact hlam0
      · subst hgap0
        linarith

end NormalContact

/-! ### 3. Coulomb Friction and Augmented Lagrangian Tangential Complementarity -/

section CoulombFriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coulomb friction law with friction bound `b` relating the tangential contact traction `lamT`
and tangential slip displacement `uT`:
1. admissibility `‖lamT‖ ≤ b`,
2. sticking condition `‖lamT‖ < b → uT = 0`,
3. sliding alignment `0 < b → ‖lamT‖ = b → ∃ ζ ≥ 0, uT = ζ • lamT`.
At `b = 0`, admissibility forces `lamT = 0` while `uT` is unconstrained (open fracture). -/
def IsCoulombFriction (b : ℝ) (lamT uT : E) : Prop :=
  ‖lamT‖ ≤ b ∧
    (‖lamT‖ < b → uT = 0) ∧
    (0 < b → ‖lamT‖ = b → ∃ ζ : ℝ, 0 ≤ ζ ∧ uT = ζ • lamT)

@[simp, grind =]
theorem isCoulombFriction_iff (b : ℝ) (lamT uT : E) :
    IsCoulombFriction b lamT uT ↔
      ‖lamT‖ ≤ b ∧
        (‖lamT‖ < b → uT = 0) ∧
        (0 < b → ‖lamT‖ = b → ∃ ζ : ℝ, 0 ≤ ζ ∧ uT = ζ • lamT) := by rfl

/-- At zero friction bound `b = 0` (open state), Coulomb friction reduces to zero tangential
traction `lamT = 0` with unconstrained tangential slip `uT`. -/
theorem isCoulombFriction_zero_iff (lamT uT : E) :
    IsCoulombFriction 0 lamT uT ↔ lamT = 0 := by
  rw [isCoulombFriction_iff]
  constructor
  · intro h
    exact norm_le_zero_iff.mp h.1
  · rintro rfl
    refine ⟨by simp, fun h ↦ by simp at h, fun h ↦ by linarith⟩

/-- Augmented Lagrangian tangential friction complementarity residual with augmentation parameter
`c` and friction bound `b`. For `b ≤ 0` it reduces to `lamT`; for `0 < b` it equals
`(-max b ‖lamT + c • uT‖) • lamT + b • (lamT + c • uT)`. -/
noncomputable def tangentialComplementarity (c b : ℝ) (lamT uT : E) : E :=
  if b ≤ 0 then lamT
  else (-max b ‖lamT + c • uT‖) • lamT + b • (lamT + c • uT)

theorem tangentialComplementarity_def (c b : ℝ) (lamT uT : E) :
    tangentialComplementarity c b lamT uT =
      if b ≤ 0 then lamT
      else (-max b ‖lamT + c • uT‖) • lamT + b • (lamT + c • uT) := by rfl

@[simp, grind =]
theorem tangentialComplementarity_of_nonpos {c b : ℝ} (hb : b ≤ 0) (lamT uT : E) :
    tangentialComplementarity c b lamT uT = lamT := by
  rw [tangentialComplementarity_def, ite_eq_left hb]

/-- Sticking branch of `Elasticity.tangentialComplementarity`: when `0 < b` and
`‖lamT + c • uT‖ < b`, the residual reduces to `(c * b) • uT`. -/
theorem tangentialComplementarity_of_lt {c b : ℝ} {lamT uT : E} (hb : 0 < b)
    (hlt : ‖lamT + c • uT‖ < b) :
    tangentialComplementarity c b lamT uT = (c * b) • uT := by
  rw [tangentialComplementarity_def, ite_eq_right (not_le.mpr hb), max_eq_left hlt.le,
    smul_add, neg_smul, smul_smul, neg_add_cancel_left, mul_comm]

/-- Sliding branch of `Elasticity.tangentialComplementarity`: when `0 < b` and
`b ≤ ‖lamT + c • uT‖`, the residual equals `b • (lamT + c • uT) - ‖lamT + c • uT‖ • lamT`. -/
theorem tangentialComplementarity_of_le {c b : ℝ} {lamT uT : E} (hb : 0 < b)
    (hle : b ≤ ‖lamT + c • uT‖) :
    tangentialComplementarity c b lamT uT =
      b • (lamT + c • uT) - ‖lamT + c • uT‖ • lamT := by
  rw [tangentialComplementarity_def, ite_eq_right (not_le.mpr hb), max_eq_right hle,
    neg_smul, neg_add_eq_sub]

/-- Regularized Augmented Lagrangian tangential friction complementarity residual with threshold
`ε`: switches to the open residual `lamT` whenever `|b| < ε`. -/
noncomputable def regTangentialComplementarity (c ε b : ℝ) (lamT uT : E) : E :=
  if |b| < ε then lamT
  else (-max b ‖lamT + c • uT‖) • lamT + max b 0 • (lamT + c • uT)

theorem regTangentialComplementarity_def (c ε b : ℝ) (lamT uT : E) :
    regTangentialComplementarity c ε b lamT uT =
      if |b| < ε then lamT
      else (-max b ‖lamT + c • uT‖) • lamT + max b 0 • (lamT + c • uT) := by rfl

/-- Above the regularization threshold (`0 < b` and `ε ≤ b`), the regularized tangential residual
coincides identically with `Elasticity.tangentialComplementarity`. -/
theorem regTangentialComplementarity_eq_tangentialComplementarity_of_le {c ε b : ℝ}
    (hb : 0 < b) (hε : ε ≤ b) (lamT uT : E) :
    regTangentialComplementarity c ε b lamT uT = tangentialComplementarity c b lamT uT := by
  have hlt : ¬ |b| < ε := by rw [abs_of_pos hb]; linarith
  rw [regTangentialComplementarity_def, tangentialComplementarity_def,
    ite_eq_right hlt, ite_eq_right (not_le.mpr hb), max_eq_left hb.le]

/-- At zero friction bound `b = 0` with `0 < ε`, the regularized tangential residual reduces to
`lamT`. -/
@[simp, grind =]
theorem regTangentialComplementarity_zero {c ε : ℝ} (hε : 0 < ε) (lamT uT : E) :
    regTangentialComplementarity c ε 0 lamT uT = lamT := by
  rw [regTangentialComplementarity_def, abs_zero, ite_eq_left hε]

/-- For any positive augmentation parameter `c > 0` and nonnegative friction bound `b ≥ 0`, the
Augmented Lagrangian tangential residual vanishes if and only if the Coulomb friction law
`Elasticity.IsCoulombFriction` holds. -/
theorem tangentialComplementarity_eq_zero_iff {c b : ℝ} {lamT uT : E}
    (hc : 0 < c) (hb : 0 ≤ b) :
    tangentialComplementarity c b lamT uT = 0 ↔ IsCoulombFriction b lamT uT := by
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · rw [tangentialComplementarity_of_nonpos le_rfl, isCoulombFriction_zero_iff]
  · constructor
    · intro hzero
      by_cases hlt : ‖lamT + c • uT‖ < b
      · rw [tangentialComplementarity_of_lt hbpos hlt, smul_eq_zero] at hzero
        have hcb : c * b ≠ 0 := mul_ne_zero hc.ne' hbpos.ne'
        have hu : uT = 0 := hzero.resolve_left hcb
        subst hu
        have hlt' : ‖lamT‖ < b := by simpa using hlt
        refine ⟨hlt'.le, fun _ ↦ rfl, fun _ heq ↦ absurd heq hlt'.ne⟩
      · have hle : b ≤ ‖lamT + c • uT‖ := not_lt.mp hlt
        rw [tangentialComplementarity_of_le hbpos hle, sub_eq_zero] at hzero
        have hpos : 0 < ‖lamT + c • uT‖ := lt_of_lt_of_le hbpos hle
        have hnorm : b * ‖lamT + c • uT‖ = ‖lamT + c • uT‖ * ‖lamT‖ := by
          have := congrArg norm hzero
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hbpos.le,
            Real.norm_of_nonneg hpos.le] at this
          exact this
        have hlam_norm : ‖lamT‖ = b := by
          nlinarith
        refine ⟨hlam_norm.le, fun hlt' ↦ absurd hlam_norm hlt'.ne, fun _ _ ↦ ?_⟩
        refine ⟨(‖lamT + c • uT‖ - b) / (c * b),
          div_nonneg (sub_nonneg.mpr hle) (mul_nonneg hc.le hbpos.le), ?_⟩
        have hcb : c * b ≠ 0 := mul_ne_zero hc.ne' hbpos.ne'
        have h1 : (c * b) • uT = (‖lamT + c • uT‖ - b) • lamT := by
          have hadd : b • lamT + (b * c) • uT = ‖lamT + c • uT‖ • lamT := by
            simpa [smul_add, smul_smul] using hzero
          calc
            (c * b) • uT = (b * c) • uT := by rw [mul_comm]
            _ = ‖lamT + c • uT‖ • lamT - b • lamT := eq_sub_of_add_eq' hadd
            _ = (‖lamT + c • uT‖ - b) • lamT := by rw [sub_smul]
        have h2 := congrArg ((c * b)⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hcb, one_smul, smul_smul, ← div_eq_inv_mul] at h2
        exact h2
    · rintro ⟨hle, hstick, hslide⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hu : uT = 0 := hstick hlt
        subst hu
        have hlt' : ‖lamT + c • (0 : E)‖ < b := by simpa using hlt
        rw [tangentialComplementarity_of_lt hbpos hlt', smul_zero]
      · obtain ⟨ζ, hζ, hu⟩ := hslide hbpos heq
        subst hu
        have hsum : lamT + c • (ζ • lamT) = (1 + c * ζ) • lamT := by
          rw [smul_smul, add_smul, one_smul]
        have hcζ : 0 ≤ c * ζ := mul_nonneg hc.le hζ
        have h1cζ : 0 ≤ 1 + c * ζ := by linarith
        have hnorm : ‖lamT + c • (ζ • lamT)‖ = (1 + c * ζ) * b := by
          rw [hsum, norm_smul, Real.norm_of_nonneg h1cζ, heq]
        have hge : b ≤ ‖lamT + c • (ζ • lamT)‖ := by
          rw [hnorm]
          nlinarith
        rw [tangentialComplementarity_of_le hbpos hge, hnorm, hsum, smul_smul,
          mul_comm b (1 + c * ζ), sub_self]

/-- Three-way mutually exclusive state classification for coupled Signorini–Coulomb frictional
contact with friction coefficient `F > 0`: every admissible state is in exactly one of the
**open** (`lamN = 0 ∧ lamT = 0`), **sticking** (`lamN < 0 ∧ ‖lamT‖ < -F * lamN ∧ uT = 0`), or
**sliding** (`lamN < 0 ∧ ‖lamT‖ = -F * lamN ∧ ∃ ζ ≥ 0, uT = ζ • lamT`) regimes. -/
theorem frictionalContact_trichotomy {F gap lamN : ℝ} {lamT uT : E}
    (hF : 0 < F) (hN : IsNormalContact gap lamN)
    (hT : IsCoulombFriction (-F * lamN) lamT uT) :
    ((lamN = 0 ∧ lamT = 0) ∨
      (lamN < 0 ∧ ‖lamT‖ < -F * lamN ∧ uT = 0) ∨
      (lamN < 0 ∧ ‖lamT‖ = -F * lamN ∧ ∃ ζ : ℝ, 0 ≤ ζ ∧ uT = ζ • lamT)) ∧
    ¬ ((lamN = 0 ∧ lamT = 0) ∧ (lamN < 0 ∧ ‖lamT‖ < -F * lamN ∧ uT = 0)) ∧
    ¬ ((lamN = 0 ∧ lamT = 0) ∧
        (lamN < 0 ∧ ‖lamT‖ = -F * lamN ∧ ∃ ζ : ℝ, 0 ≤ ζ ∧ uT = ζ • lamT)) ∧
    ¬ ((lamN < 0 ∧ ‖lamT‖ < -F * lamN ∧ uT = 0) ∧
        (lamN < 0 ∧ ‖lamT‖ = -F * lamN ∧ ∃ ζ : ℝ, 0 ≤ ζ ∧ uT = ζ • lamT)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hN.2.1 with h0 | hneg
    · left
      refine ⟨h0, ?_⟩
      rw [h0, mul_zero, isCoulombFriction_zero_iff] at hT
      exact hT
    · have hbpos : 0 < -F * lamN := by nlinarith
      rcases lt_or_eq_of_le hT.1 with hlt | heq
      · right; left
        exact ⟨hneg, hlt, hT.2.1 hlt⟩
      · right; right
        exact ⟨hneg, heq, hT.2.2 hbpos heq⟩
  · rintro ⟨⟨h0, _⟩, ⟨hneg, _, _⟩⟩; linarith
  · rintro ⟨⟨h0, _⟩, ⟨hneg, _, _⟩⟩; linarith
  · rintro ⟨⟨_, hlt, _⟩, ⟨_, heq, _⟩⟩; linarith

end CoulombFriction

/-! ### 4. Barton–Bandis Hyperbolic Normal Fracture Closure Law -/

section BartonBandis

/-- Barton–Bandis hyperbolic normal fracture closure `Δu(lamN) = duMax * lamN / (duMax * kn - lamN)`
for maximum allowable closure `duMax`, initial normal stiffness `kn`, and compressive normal
traction `lamN ≤ 0`. -/
noncomputable def bartonBandisClosure (duMax kn lamN : ℝ) : ℝ :=
  duMax * lamN / (duMax * kn - lamN)

theorem bartonBandisClosure_def (duMax kn lamN : ℝ) :
    bartonBandisClosure duMax kn lamN = duMax * lamN / (duMax * kn - lamN) := by rfl

/-- Tangential normal compliance `d(Δu)/d(lamN) = duMax ^ 2 * kn / (duMax * kn - lamN) ^ 2` of the
Barton–Bandis hyperbolic fracture closure law. -/
noncomputable def bartonBandisCompliance (duMax kn lamN : ℝ) : ℝ :=
  duMax ^ 2 * kn / (duMax * kn - lamN) ^ 2

theorem bartonBandisCompliance_def (duMax kn lamN : ℝ) :
    bartonBandisCompliance duMax kn lamN = duMax ^ 2 * kn / (duMax * kn - lamN) ^ 2 := by rfl

@[simp, grind =]
theorem bartonBandisClosure_zero (duMax kn : ℝ) :
    bartonBandisClosure duMax kn 0 = 0 := by
  simp [bartonBandisClosure_def]

@[simp, grind =]
theorem bartonBandisCompliance_zero {duMax : ℝ} (hdu : duMax ≠ 0) (kn : ℝ) :
    bartonBandisCompliance duMax kn 0 = kn⁻¹ := by
  rw [bartonBandisCompliance_def, sub_zero]
  by_cases hkn : kn = 0
  · subst hkn; simp
  · field_simp [hdu, hkn]

/-- The Barton–Bandis tangential compliance is strictly positive whenever `duMax > 0`, `kn > 0`,
and `lamN < duMax * kn`. -/
theorem bartonBandisCompliance_pos {duMax kn lamN : ℝ}
    (hdu : 0 < duMax) (hkn : 0 < kn) (hlam : lamN < duMax * kn) :
    0 < bartonBandisCompliance duMax kn lamN := by
  rw [bartonBandisCompliance_def]
  have hden : 0 < duMax * kn - lamN := sub_pos.mpr hlam
  positivity

/-- Under compressive normal traction `lamN ≤ 0`, the Barton–Bandis fracture closure is
nonpositive. -/
theorem bartonBandisClosure_nonpos {duMax kn lamN : ℝ}
    (hdu : 0 < duMax) (hkn : 0 < kn) (hlam : lamN ≤ 0) :
    bartonBandisClosure duMax kn lamN ≤ 0 := by
  rw [bartonBandisClosure_def]
  have hden : 0 < duMax * kn - lamN := by nlinarith
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hdu.le hlam) hden.le

/-- Asymptotic closure bound: under compressive normal traction `lamN ≤ 0`, the Barton–Bandis
closure stays strictly above the maximum allowable closure `-duMax`. -/
theorem neg_lt_bartonBandisClosure {duMax kn lamN : ℝ}
    (hdu : 0 < duMax) (hkn : 0 < kn) (hlam : lamN ≤ 0) :
    -duMax < bartonBandisClosure duMax kn lamN := by
  rw [bartonBandisClosure_def]
  have hden : 0 < duMax * kn - lamN := by nlinarith
  rw [lt_div_iff₀ hden]
  have hprod : 0 < duMax ^ 2 * kn := by positivity
  nlinarith

/-- Exact derivative of the Barton–Bandis fracture closure law with respect to normal traction
`lamN` away from the vertical asymptote `duMax * kn - lamN = 0`. -/
theorem hasDerivAt_bartonBandisClosure {duMax kn lamN : ℝ} (hne : duMax * kn - lamN ≠ 0) :
    HasDerivAt (bartonBandisClosure duMax kn) (bartonBandisCompliance duMax kn lamN) lamN := by
  have hnum : HasDerivAt (fun x : ℝ ↦ duMax * x) duMax lamN := by
    simpa using (hasDerivAt_id lamN).const_mul duMax
  have hden : HasDerivAt (fun x : ℝ ↦ duMax * kn - x) (-1) lamN := by
    simpa using (hasDerivAt_id lamN).const_sub (duMax * kn)
  have hdiv :
      HasDerivAt (fun x : ℝ ↦ duMax * x / (duMax * kn - x))
        ((duMax * (duMax * kn - lamN) - duMax * lamN * (-1)) / (duMax * kn - lamN) ^ 2) lamN :=
    hnum.div hden hne
  have hval :
      (duMax * (duMax * kn - lamN) - duMax * lamN * (-1)) / (duMax * kn - lamN) ^ 2 =
        bartonBandisCompliance duMax kn lamN := by
    rw [bartonBandisCompliance_def]
    ring
  rw [hval] at hdiv
  exact hdiv

/-- The Barton–Bandis closure law is strictly increasing on the open half-line
`Set.Iio (duMax * kn)` below its vertical asymptote. -/
theorem strictMonoOn_bartonBandisClosure_Iio {duMax kn : ℝ} (hdu : 0 < duMax) (hkn : 0 < kn) :
    StrictMonoOn (bartonBandisClosure duMax kn) (Set.Iio (duMax * kn)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iio (duMax * kn)) ?_ ?_
  · intro x hx
    have hne : duMax * kn - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
    exact (hasDerivAt_bartonBandisClosure hne).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Iio] at hx
    have hne : duMax * kn - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
    rw [(hasDerivAt_bartonBandisClosure hne).deriv]
    exact bartonBandisCompliance_pos hdu hkn hx

/-- The Barton–Bandis closure law is strictly increasing on the compressive traction domain
`Set.Iic 0`. -/
theorem strictMonoOn_bartonBandisClosure {duMax kn : ℝ} (hdu : 0 < duMax) (hkn : 0 < kn) :
    StrictMonoOn (bartonBandisClosure duMax kn) (Set.Iic 0) :=
  (strictMonoOn_bartonBandisClosure_Iio hdu hkn).mono fun _ hx ↦
    lt_of_le_of_lt hx (mul_pos hdu hkn)

end BartonBandis

/-! ### 5. `[Nontrivial]` Witnesses on `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)` -/

section Witnesses

/-- Positive contact witnesses on `EuclideanSpace ℝ (Fin 2)`: exhibits a unit normal `n`,
an orthogonal decomposition identity, and active open, sticking, and sliding frictional contact
states satisfying both the Signorini–Coulomb laws and vanishing Augmented Lagrangian residuals. -/
theorem exists_frictionalContact_witness_fin2 :
    ∃ (n v lamT_open uT_open lamT_stick uT_stick lamT_slide uT_slide : EuclideanSpace ℝ (Fin 2))
      (c F gap_open lamN_open gap_closed lamN_closed : ℝ),
      ‖n‖ = 1 ∧ 0 < c ∧ 0 < F ∧
      normalComponent n v = 3 ∧ ‖tangentialComponent n v‖ = 4 ∧
      IsNormalContact gap_open lamN_open ∧
      normalComplementarity c gap_open lamN_open = 0 ∧
      IsCoulombFriction (-F * lamN_open) lamT_open uT_open ∧
      tangentialComplementarity c (-F * lamN_open) lamT_open uT_open = 0 ∧
      uT_open ≠ 0 ∧
      IsNormalContact gap_closed lamN_closed ∧
      normalComplementarity c gap_closed lamN_closed = 0 ∧
      IsCoulombFriction (-F * lamN_closed) lamT_stick uT_stick ∧
      tangentialComplementarity c (-F * lamN_closed) lamT_stick uT_stick = 0 ∧
      ‖lamT_stick‖ < -F * lamN_closed ∧
      IsCoulombFriction (-F * lamN_closed) lamT_slide uT_slide ∧
      tangentialComplementarity c (-F * lamN_closed) lamT_slide uT_slide = 0 ∧
      ‖lamT_slide‖ = -F * lamN_closed ∧ uT_slide ≠ 0 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have he01 : ⟪e1, e0⟫_ℝ = 0 := by
    simp [e0, e1, EuclideanSpace.inner_single_left]
  refine ⟨e0, (3 : ℝ) • e0 + (4 : ℝ) • e1, 0, e1, 0, 0, e1, (2 : ℝ) • e1,
    1, (1 / 2 : ℝ), 1, 0, 0, -2, he0, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [normalComponent_add, normalComponent_smul, normalComponent_smul,
      normalComponent_self he0, normalComponent_def, he01]
    norm_num
  · have htan : tangentialComponent e0 ((3 : ℝ) • e0 + (4 : ℝ) • e1) = (4 : ℝ) • e1 := by
      rw [tangentialComponent_add, tangentialComponent_smul, tangentialComponent_smul,
        tangentialComponent_self he0, tangentialComponent_def, he01]
      simp
    rw [htan, norm_smul, he1]; norm_num
  · simp
  · rw [normalComplementarity_eq_zero_iff (by norm_num)]; simp
  · simp
  · rw [tangentialComplementarity_eq_zero_iff (by norm_num) (by norm_num)]; simp
  · intro h; have := congrArg norm h; simp [he1] at this
  · simp
  · rw [normalComplementarity_eq_zero_iff (by norm_num)]; simp
  · simp [isCoulombFriction_iff]
  · rw [tangentialComplementarity_eq_zero_iff (by norm_num) (by norm_num)]
    simp [isCoulombFriction_iff]
  · norm_num
  · refine ⟨by rw [he1]; norm_num, fun h ↦ by rw [he1] at h; norm_num at h,
      fun _ _ ↦ ⟨2, by norm_num, rfl⟩⟩
  · rw [tangentialComplementarity_eq_zero_iff (by norm_num) (by norm_num)]
    refine ⟨by rw [he1]; norm_num, fun h ↦ by rw [he1] at h; norm_num at h,
      fun _ _ ↦ ⟨2, by norm_num, rfl⟩⟩
  · rw [he1]; norm_num
  · intro h; have := congrArg norm h; rw [norm_smul, he1] at this; norm_num at this

/-- Positive contact witnesses on `EuclideanSpace ℝ (Fin 3)`: exhibits a unit normal `n`,
an orthogonal decomposition identity, and active open, sticking, and sliding frictional contact
states satisfying both the Signorini–Coulomb laws and vanishing Augmented Lagrangian residuals. -/
theorem exists_frictionalContact_witness_fin3 :
    ∃ (n v lamT_open uT_open lamT_stick uT_stick lamT_slide uT_slide : EuclideanSpace ℝ (Fin 3))
      (c F gap_open lamN_open gap_closed lamN_closed : ℝ),
      ‖n‖ = 1 ∧ 0 < c ∧ 0 < F ∧
      normalComponent n v = 2 ∧ ‖tangentialComponent n v‖ = 5 ∧
      IsNormalContact gap_open lamN_open ∧
      normalComplementarity c gap_open lamN_open = 0 ∧
      IsCoulombFriction (-F * lamN_open) lamT_open uT_open ∧
      tangentialComplementarity c (-F * lamN_open) lamT_open uT_open = 0 ∧
      uT_open ≠ 0 ∧
      IsNormalContact gap_closed lamN_closed ∧
      normalComplementarity c gap_closed lamN_closed = 0 ∧
      IsCoulombFriction (-F * lamN_closed) lamT_stick uT_stick ∧
      tangentialComplementarity c (-F * lamN_closed) lamT_stick uT_stick = 0 ∧
      ‖lamT_stick‖ < -F * lamN_closed ∧
      IsCoulombFriction (-F * lamN_closed) lamT_slide uT_slide ∧
      tangentialComplementarity c (-F * lamN_closed) lamT_slide uT_slide = 0 ∧
      ‖lamT_slide‖ = -F * lamN_closed ∧ uT_slide ≠ 0 := by
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have he2 : ‖e2‖ = 1 := by simp [e2]
  have he10 : ⟪e1, e0⟫_ℝ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have he20 : ⟪e2, e0⟫_ℝ = 0 := by simp [e0, e2, EuclideanSpace.inner_single_left]
  have he12 : ⟪e1, e2⟫_ℝ = 0 := by simp [e1, e2, EuclideanSpace.inner_single_left]
  have he21 : ⟪e2, e1⟫_ℝ = 0 := by rw [real_inner_comm, he12]
  refine ⟨e0, (2 : ℝ) • e0 + (3 : ℝ) • e1 + (4 : ℝ) • e2, 0, e2, 0, 0, e1, (3 : ℝ) • e1,
    1, (1 / 2 : ℝ), 1, 0, 0, -2, he0, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [normalComponent_add, normalComponent_add, normalComponent_smul, normalComponent_smul,
      normalComponent_smul, normalComponent_self he0, normalComponent_def, normalComponent_def,
      he10, he20]
    norm_num
  · have htan :
        tangentialComponent e0 ((2 : ℝ) • e0 + (3 : ℝ) • e1 + (4 : ℝ) • e2) =
          (3 : ℝ) • e1 + (4 : ℝ) • e2 := by
      rw [tangentialComponent_add, tangentialComponent_add, tangentialComponent_smul,
        tangentialComponent_smul, tangentialComponent_smul, tangentialComponent_self he0,
        tangentialComponent_def, tangentialComponent_def, he10, he20]
      simp
    rw [htan]
    have hsq : ‖(3 : ℝ) • e1 + (4 : ℝ) • e2‖ ^ 2 = 25 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he1, he2, he12, he21]
      norm_num
    nlinarith [norm_nonneg ((3 : ℝ) • e1 + (4 : ℝ) • e2)]
  · simp
  · rw [normalComplementarity_eq_zero_iff (by norm_num)]; simp
  · simp
  · rw [tangentialComplementarity_eq_zero_iff (by norm_num) (by norm_num)]; simp
  · intro h; have := congrArg norm h; simp [he2] at this
  · simp
  · rw [normalComplementarity_eq_zero_iff (by norm_num)]; simp
  · simp [isCoulombFriction_iff]
  · rw [tangentialComplementarity_eq_zero_iff (by norm_num) (by norm_num)]
    simp [isCoulombFriction_iff]
  · norm_num
  · refine ⟨by rw [he1]; norm_num, fun h ↦ by rw [he1] at h; norm_num at h,
      fun _ _ ↦ ⟨3, by norm_num, rfl⟩⟩
  · rw [tangentialComplementarity_eq_zero_iff (by norm_num) (by norm_num)]
    refine ⟨by rw [he1]; norm_num, fun h ↦ by rw [he1] at h; norm_num at h,
      fun _ _ ↦ ⟨3, by norm_num, rfl⟩⟩
  · rw [he1]; norm_num
  · intro h; have := congrArg norm h; rw [norm_smul, he1] at this; norm_num at this

/-- Negative witness on `ℝ`: interpenetration `(gap, lamN) = (-1, 0)` violates
`Elasticity.IsNormalContact`. -/
theorem exists_not_isNormalContact_real :
    ∃ gap lamN : ℝ, ¬ IsNormalContact gap lamN :=
  ⟨-1, 0, fun h ↦ by linarith [h.1]⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: tangential traction exceeding the Coulomb
bound violates `Elasticity.IsCoulombFriction`. -/
theorem exists_not_isCoulombFriction_fin2 :
    ∃ (b : ℝ) (lamT uT : EuclideanSpace ℝ (Fin 2)),
      0 < b ∧ ¬ IsCoulombFriction b lamT uT := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨1, (2 : ℝ) • e0, 0, by norm_num, fun h ↦ ?_⟩
  have hle : ‖(2 : ℝ) • e0‖ ≤ 1 := h.1
  rw [norm_smul] at hle
  simp [e0] at hle

/-- Negative witness on `EuclideanSpace ℝ (Fin 3)`: slip opposite to the tangential traction
violates `Elasticity.IsCoulombFriction` even on the friction cone boundary. -/
theorem exists_not_isCoulombFriction_fin3 :
    ∃ (b : ℝ) (lamT uT : EuclideanSpace ℝ (Fin 3)),
      0 < b ∧ ‖lamT‖ = b ∧ ¬ IsCoulombFriction b lamT uT := by
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  refine ⟨1, e0, -e0, by norm_num, he0, fun h ↦ ?_⟩
  obtain ⟨ζ, hζ, heq⟩ := h.2.2 (by norm_num) he0
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
  simp [e0] at h0
  linarith

/-- Concrete evaluation witness for the Barton–Bandis fracture closure and compliance laws at
`duMax = 2`, `kn = 3`, `lamN = -6`. -/
theorem exists_bartonBandis_witness :
    ∃ duMax kn lamN : ℝ,
      0 < duMax ∧ 0 < kn ∧ lamN < 0 ∧
      bartonBandisClosure duMax kn lamN = -1 ∧
      bartonBandisCompliance duMax kn lamN = 1 / 12 ∧
      -duMax < bartonBandisClosure duMax kn lamN := by
  refine ⟨2, 3, -6, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [bartonBandisClosure_def]; norm_num
  · rw [bartonBandisCompliance_def]; norm_num
  · exact neg_lt_bartonBandisClosure (by norm_num) (by norm_num) (by norm_num)

end Witnesses

end Elasticity
