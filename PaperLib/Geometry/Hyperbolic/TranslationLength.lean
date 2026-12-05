module

public import PaperLib.Geometry.Hyperbolic.QuaternionicHalfSpace
public import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Hyperbolic Translation Length, `SL(2, ℂ) / SU(2)` Quotient, and Horocycle Curvature

Homogeneous-space identification `SL(2, ℂ) / SU(2) ≃ Metric.PoincareHalfSpace ℂ`, algebraic and
spectral theory of hyperbolic translation length on `Metric.PoincareHalfSpace ℂ`, unconditional
trace-vs-length hyperbolic bounds, and genuine Riemannian Levi-Civita covariant acceleration and
geodesic curvature computations for horocycles and vertical geodesics in `TauCeti.UpperHalfSpace E`.

## Main declarations

- `Metric.PoincareHalfSpace.su2Subgroup`, `Metric.PoincareHalfSpace.mem_su2Subgroup_iff`,
  `Metric.PoincareHalfSpace.mem_stabilizer_quatOrigin_iff`,
  `Metric.PoincareHalfSpace.quotientSU2Equiv`, `Metric.PoincareHalfSpace.quotientSU2Equiv_smul`:
  the `SU(2)` stabilizer subgroup and explicit left-equivariant bijection
  `SL(2, ℂ) / SU(2) ≃ Metric.PoincareHalfSpace ℂ`.
- `Metric.PoincareHalfSpace.upperTriangularSL2`, `Metric.PoincareHalfSpace.translationLength`,
  `Metric.PoincareHalfSpace.translationLength_conj`,
  `Metric.PoincareHalfSpace.translationLength_diagSL2`,
  `Metric.PoincareHalfSpace.translationLength_upperTriangular_of_norm_eq_one`,
  `Metric.PoincareHalfSpace.exists_conj_upperTriangular_sl2`,
  `Metric.PoincareHalfSpace.exists_eigenvalue_translationLength_eq`: upper-triangular conjugation
  and spectral formula `translationLength g = 2 * Real.log ‖λ‖`.
- `Metric.PoincareHalfSpace.two_mul_sinh_translationLength_div_two_le_norm_trace`,
  `Metric.PoincareHalfSpace.norm_trace_le_two_mul_cosh_translationLength_div_two`,
  `Metric.PoincareHalfSpace.translationLength_le_norm_trace`,
  `Metric.PoincareHalfSpace.translationLength_le_two_mul_norm_trace`,
  `Metric.PoincareHalfSpace.translationLength_eq_zero_of_trace_mem_Icc`: hyperbolic trace-length
  comparison bounds, vanishing on real traces in `[-2, 2]`, and concrete witnesses.
- `TauCeti.UpperHalfSpace.tangentSpaceCastModel_curveVelocity_eq`,
  `TauCeti.UpperHalfSpace.tangentSpaceCastModel_acceleration_eq`,
  `TauCeti.UpperHalfSpace.upwardUnitNormal`, `TauCeti.UpperHalfSpace.horocycleCurve`,
  `TauCeti.UpperHalfSpace.acceleration_horocycleCurve`,
  `TauCeti.UpperHalfSpace.norm_acceleration_horocycleCurve`,
  `TauCeti.UpperHalfSpace.norm_acceleration_div_sq_speed_horocycleCurve`,
  `TauCeti.UpperHalfSpace.geodesicCurvature_horocycleCurve`,
  `TauCeti.UpperHalfSpace.verticalGeodesicCurve`,
  `TauCeti.UpperHalfSpace.acceleration_verticalGeodesicCurve`,
  `TauCeti.UpperHalfSpace.geodesicCurvature_verticalGeodesicCurve`: coordinate acceleration law,
  constant horocycle curvature `1`, and vanishing covariant acceleration of vertical geodesics.
-/

public section

/-! ### `SL(2, ℂ) / SU(2)` homogeneous space quotient on `Metric.PoincareHalfSpace ℂ` -/

namespace Metric.PoincareHalfSpace

/-- The basepoint stabilizer of `quatOrigin = (0, 1)` in `SL(2, ℂ)`, which coincides with the
special unitary subgroup `SU(2) ≤ SL(2, ℂ)`. -/
noncomputable def su2Subgroup : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
  MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℂ) quatOrigin

/-- Definitional identification of `su2Subgroup` with the stabilizer of `quatOrigin`. -/
theorem su2Subgroup_def :
    su2Subgroup = MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℂ) quatOrigin := (rfl)

/-- Membership in `MulAction.stabilizer (SL(2, ℂ)) quatOrigin` is equivalent to lying in `SU(2)`. -/
theorem mem_stabilizer_quatOrigin_iff {g : Matrix.SpecialLinearGroup (Fin 2) ℂ} :
    g ∈ MulAction.stabilizer (Matrix.SpecialLinearGroup (Fin 2) ℂ) quatOrigin ↔
      (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  smul_quatOrigin_eq_iff

/-- An element of `SL(2, ℂ)` lies in `su2Subgroup` if and only if its matrix lies in `SU(2)`. -/
@[simp, grind =] theorem mem_su2Subgroup_iff {g : Matrix.SpecialLinearGroup (Fin 2) ℂ} :
    g ∈ su2Subgroup ↔ (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  smul_quatOrigin_eq_iff

/-- Non-vacuity and non-tautology witness for `su2Subgroup`: `diag(i, -i) ∈ SU(2)` whereas
`diag(2, 1/2) ∉ SU(2)`. -/
theorem su2Subgroup_nonvacuity_witness :
    diagSL2 (Units.mk0 Complex.I Complex.I_ne_zero) ∈ su2Subgroup ∧
      diagSL2 (Units.mk0 (2 : ℂ) two_ne_zero) ∉ su2Subgroup :=
  ⟨diagSL2_I_elliptic_witness.2.2.1, fun hmem ↦ diagSL2_two_loxodromic_witness.1 ⟨quatOrigin, hmem⟩⟩

/-- Explicit homogeneous-space bijection `SL(2, ℂ) / SU(2) ≃ Metric.PoincareHalfSpace ℂ`,
sending `g · SU(2)` to `g • quatOrigin` with Borel cross-section `p ↦ borelSL2 p · SU(2)`. -/
noncomputable def quotientSU2Equiv :
    (Matrix.SpecialLinearGroup (Fin 2) ℂ ⧸ su2Subgroup) ≃ PoincareHalfSpace ℂ where
  toFun := Quotient.lift (fun g ↦ g • quatOrigin) fun g₁ g₂ hrel ↦ by
    have hfix : (g₁⁻¹ * g₂) • quatOrigin = quatOrigin := QuotientGroup.leftRel_apply.mp hrel
    simpa [mul_smul] using (congrArg (g₁ • ·) hfix).symm
  invFun p := QuotientGroup.mk (borelSL2 p)
  left_inv := Quotient.ind fun g ↦ by
    change QuotientGroup.mk (borelSL2 (g • quatOrigin)) = QuotientGroup.mk g
    rw [QuotientGroup.eq]
    change ((borelSL2 (g • quatOrigin))⁻¹ * g) • quatOrigin = quatOrigin
    rw [mul_smul, inv_smul_eq_iff, borelSL2_smul_quatOrigin]
  right_inv p := borelSL2_smul_quatOrigin p

/-- On a coset representative `g ∈ SL(2, ℂ)`, `quotientSU2Equiv` evaluates to `g • quatOrigin`. -/
@[simp, grind =] theorem quotientSU2Equiv_mk (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    quotientSU2Equiv (QuotientGroup.mk g) = g • quatOrigin := (rfl)

/-- The inverse of `quotientSU2Equiv` sends `p` to the coset of the Borel matrix `borelSL2 p`. -/
@[simp, grind =] theorem quotientSU2Equiv_symm_apply (p : PoincareHalfSpace ℂ) :
    quotientSU2Equiv.symm p = QuotientGroup.mk (borelSL2 p) := (rfl)

/-- Evaluating `quotientSU2Equiv.symm` on an orbit point `g • quatOrigin` recovers the coset `g`. -/
@[grind =] theorem quotientSU2Equiv_symm_smul_quatOrigin
    (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    quotientSU2Equiv.symm (g • quatOrigin) = QuotientGroup.mk g :=
  quotientSU2Equiv.symm_apply_eq.mpr rfl

/-- `quotientSU2Equiv` sends the base coset `QuotientGroup.mk 1` to `quatOrigin`. -/
@[grind =] theorem quotientSU2Equiv_mk_one :
    quotientSU2Equiv (QuotientGroup.mk 1) = quatOrigin := by simp

/-- `quotientSU2Equiv.symm` sends `quatOrigin` to the base coset `QuotientGroup.mk 1`. -/
@[grind =] theorem quotientSU2Equiv_symm_quatOrigin :
    quotientSU2Equiv.symm quatOrigin = QuotientGroup.mk 1 :=
  quotientSU2Equiv.symm_apply_eq.mpr quotientSU2Equiv_mk_one.symm

/-- `quotientSU2Equiv` is left `SL(2, ℂ)`-equivariant. -/
@[simp, grind =] theorem quotientSU2Equiv_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (x : Matrix.SpecialLinearGroup (Fin 2) ℂ ⧸ su2Subgroup) :
    quotientSU2Equiv (g • x) = g • quotientSU2Equiv x := by
  induction x using Quotient.inductionOn' with
  | h k =>
    change quotientSU2Equiv (QuotientGroup.mk (g * k)) = g • quotientSU2Equiv (QuotientGroup.mk k)
    simp [mul_smul]

/-! ### Upper-triangular `SL(2, ℂ)` matrices and translation length -/

/-- Upper-triangular element `![![u, b], ![0, u⁻¹]] ∈ SL(2, ℂ)` for `u ∈ ℂˣ` and `b ∈ ℂ`. -/
def upperTriangularSL2 (u : ℂˣ) (b : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![(u : ℂ), b], ![0, ((u⁻¹ : ℂˣ) : ℂ)]], by rw [Matrix.det_fin_two_of]; simp⟩

/-- Explicit underlying matrix of `upperTriangularSL2 u b`. -/
theorem coe_upperTriangularSL2 (u : ℂˣ) (b : ℂ) :
    (upperTriangularSL2 u b : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![(u : ℂ), b], ![0, ((u⁻¹ : ℂˣ) : ℂ)]] := (rfl)

/-- `(0, 0)`-entry of `upperTriangularSL2 u b`. -/
@[simp, grind =] theorem upperTriangularSL2_apply_zero_zero (u : ℂˣ) (b : ℂ) :
    upperTriangularSL2 u b 0 0 = (u : ℂ) := (rfl)

/-- `(0, 1)`-entry of `upperTriangularSL2 u b`. -/
@[simp, grind =] theorem upperTriangularSL2_apply_zero_one (u : ℂˣ) (b : ℂ) :
    upperTriangularSL2 u b 0 1 = b := (rfl)

/-- `(1, 0)`-entry of `upperTriangularSL2 u b`. -/
@[simp, grind =] theorem upperTriangularSL2_apply_one_zero (u : ℂˣ) (b : ℂ) :
    upperTriangularSL2 u b 1 0 = 0 := (rfl)

/-- `(1, 1)`-entry of `upperTriangularSL2 u b`. -/
@[simp, grind =] theorem upperTriangularSL2_apply_one_one (u : ℂˣ) (b : ℂ) :
    upperTriangularSL2 u b 1 1 = ((u⁻¹ : ℂˣ) : ℂ) := (rfl)

/-- Setting the off-diagonal entry of `upperTriangularSL2` to `0` recovers `diagSL2`. -/
@[simp, grind =] theorem upperTriangularSL2_zero (u : ℂˣ) :
    upperTriangularSL2 u 0 = diagSL2 u := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Horizontal coordinate of `upperTriangularSL2 u b • p`:
`(upperTriangularSL2 u b • p).1.fst = u ^ 2 * p.1.fst + u * b`. -/
theorem upperTriangularSL2_smul_fst (u : ℂˣ) (b : ℂ) (p : PoincareHalfSpace ℂ) :
    (upperTriangularSL2 u b • p).1.fst = (u : ℂ) ^ 2 * p.1.fst + (u : ℂ) * b := by
  have hu : (u : ℂ) ≠ 0 := u.ne_zero
  have hconj : (u : ℂ) * star (u : ℂ) = (‖(u : ℂ)‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_pow, Complex.sq_norm]
  rw [smul_fst]
  simp only [upperTriangularSL2_apply_zero_zero, upperTriangularSL2_apply_zero_one,
    upperTriangularSL2_apply_one_zero, upperTriangularSL2_apply_one_one, Units.val_inv_eq_inv_val,
    zero_mul, zero_add, add_zero, star_zero, mul_zero, norm_zero, zero_pow two_ne_zero, star_inv₀,
    norm_inv, inv_pow, Complex.ofReal_inv, Complex.ofReal_pow, div_inv_eq_mul, ← hconj]
  field_simp [hu, star_ne_zero.mpr hu]

/-- Vertical height of `upperTriangularSL2 u b • p`:
`(upperTriangularSL2 u b • p).height = ‖u‖ ^ 2 * p.height`. -/
theorem upperTriangularSL2_smul_height (u : ℂˣ) (b : ℂ) (p : PoincareHalfSpace ℂ) :
    (upperTriangularSL2 u b • p).height = ‖(u : ℂ)‖ ^ 2 * p.height := by
  have hu : ‖(u : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr u.ne_zero
  rw [smul_height]
  simp only [upperTriangularSL2_apply_one_zero, upperTriangularSL2_apply_one_one,
    Units.val_inv_eq_inv_val, zero_mul, zero_add, norm_zero, zero_pow two_ne_zero, add_zero,
    norm_inv, inv_pow]
  field_simp [hu]

/-- Hyperbolic translation length `inf_{p ∈ ℍ³} d(p, g • p)` of an isometry `g ∈ SL(2, ℂ)` acting
on `Metric.PoincareHalfSpace ℂ`. -/
noncomputable def translationLength (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : ℝ :=
  sInf (Set.range fun p : PoincareHalfSpace ℂ ↦ dist p (g • p))

/-- Explicit infimum definition of `Metric.PoincareHalfSpace.translationLength`. -/
theorem translationLength_def (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    translationLength g = sInf (Set.range fun p : PoincareHalfSpace ℂ ↦ dist p (g • p)) := (rfl)

/-- The displacement set `{dist p (g • p) | p ∈ Metric.PoincareHalfSpace ℂ}` is bounded below
by `0`. -/
theorem bddBelow_range_dist_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    BddBelow (Set.range fun p : PoincareHalfSpace ℂ ↦ dist p (g • p)) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact dist_nonneg⟩

/-- Translation length is nonnegative for every `g ∈ SL(2, ℂ)`. -/
theorem translationLength_nonneg (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    0 ≤ translationLength g :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact dist_nonneg)

/-- For every point `p ∈ Metric.PoincareHalfSpace ℂ`, `translationLength g ≤ dist p (g • p)`. -/
theorem translationLength_le_dist (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : PoincareHalfSpace ℂ) : translationLength g ≤ dist p (g • p) :=
  csInf_le (bddBelow_range_dist_smul g) ⟨p, rfl⟩

/-- The identity matrix has translation length `0`. -/
@[simp, grind =] theorem translationLength_one :
    translationLength (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) = 0 :=
  le_antisymm (by simpa using translationLength_le_dist 1 quatOrigin) (translationLength_nonneg 1)

/-- Negating `g ∈ SL(2, ℂ)` leaves its translation length unchanged. -/
@[simp, grind =] theorem translationLength_neg (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    translationLength (-g) = translationLength g := by simp only [translationLength_def, neg_smul]

/-- Taking the inverse of `g ∈ SL(2, ℂ)` preserves its translation length. -/
@[simp, grind =] theorem translationLength_inv (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    translationLength g⁻¹ = translationLength g := by
  simp only [translationLength_def]; congr 2; funext p
  rw [← dist_smul g p (g⁻¹ • p), smul_inv_smul, dist_comm]

/-- Translation length is invariant under conjugation in `SL(2, ℂ)`. -/
@[simp, grind =] theorem translationLength_conj (h g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    translationLength (h * g * h⁻¹) = translationLength g := by
  simp only [translationLength_def]; congr 1; ext r; simp only [Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, rfl⟩; refine ⟨h⁻¹ • p, ?_⟩
    rw [mul_smul, mul_smul, ← dist_smul h (h⁻¹ • p), smul_inv_smul]
  · rintro ⟨q, rfl⟩; refine ⟨h • q, ?_⟩
    rw [mul_smul, mul_smul, inv_smul_smul, dist_smul]

/-! ### Spectral formula for translation length on `SL(2, ℂ)` -/

/-- Exact translation length of a diagonal element `diagSL2 u`:
`translationLength (diagSL2 u) = 2 * |Real.log ‖u‖|`. -/
theorem translationLength_diagSL2 (u : ℂˣ) :
    translationLength (diagSL2 u) = 2 * |Real.log ‖(u : ℂ)‖| := by
  have hu_pos : 0 < ‖(u : ℂ)‖ := norm_pos_iff.mpr u.ne_zero
  apply le_antisymm
  · calc translationLength (diagSL2 u)
        ≤ dist quatOrigin (diagSL2 u • quatOrigin) := translationLength_le_dist _ quatOrigin
      _ = dist (diagSL2 u • quatOrigin) quatOrigin := dist_comm _ _
      _ = 2 * |Real.log ‖(u : ℂ)‖| := dist_diagSL2_smul_quatOrigin u
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    have hcosh_eq :
        Real.cosh (2 * |Real.log ‖(u : ℂ)‖|) =
          1 + (1 - ‖(u : ℂ)‖ ^ 2) ^ 2 / (2 * ‖(u : ℂ)‖ ^ 2) := by
      have hlog : 2 * Real.log ‖(u : ℂ)‖ = Real.log (‖(u : ℂ)‖ ^ 2) := by
        rw [Real.log_pow, Nat.cast_ofNat]
      rw [show 2 * |Real.log ‖(u : ℂ)‖| = |2 * Real.log ‖(u : ℂ)‖| by
        rw [abs_mul, abs_two], Real.cosh_abs, Real.cosh_eq, Real.exp_neg, hlog,
        Real.exp_log (sq_pos_of_pos hu_pos)]
      field_simp [hu_pos.ne']
      ring
    have hcosh_le : Real.cosh (2 * |Real.log ‖(u : ℂ)‖|) ≤ Real.cosh (dist p (diagSL2 u • p)) := by
      rw [hcosh_eq, cosh_dist, diagSL2_smul_height]
      have hp : 0 < p.height := p.height_pos
      have hdist_sq :
          (p.height - ‖(u : ℂ)‖ ^ 2 * p.height) ^ 2 ≤ dist p.1 (diagSL2 u • p).1 ^ 2 := by
        rw [WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity), Real.dist_eq, sq_abs,
          ← p.height_def, ← (diagSL2 u • p).height_def, diagSL2_smul_height]
        linarith [sq_nonneg (dist p.1.fst (diagSL2 u • p).1.fst)]
      have hratio :
          (p.height - ‖(u : ℂ)‖ ^ 2 * p.height) ^ 2 / (2 * p.height * (‖(u : ℂ)‖ ^ 2 * p.height)) =
            (1 - ‖(u : ℂ)‖ ^ 2) ^ 2 / (2 * ‖(u : ℂ)‖ ^ 2) := by
        field_simp [hp.ne', hu_pos.ne']
      have hden : 0 < 2 * p.height * (‖(u : ℂ)‖ ^ 2 * p.height) := by positivity
      linarith [div_le_div_of_nonneg_right hdist_sq hden.le]
    exact (Real.cosh_strictMonoOn.le_iff_le (Set.mem_Ici.mpr (by positivity))
      (Set.mem_Ici.mpr dist_nonneg)).mp hcosh_le

/-- Every upper-triangular element `upperTriangularSL2 u b` with `‖u‖ = 1` (covering both
parabolic and elliptic upper-triangular elements) has translation length `0`. -/
theorem translationLength_upperTriangular_of_norm_eq_one {u : ℂˣ} (hu : ‖(u : ℂ)‖ = 1) (b : ℂ) :
    translationLength (upperTriangularSL2 u b) = 0 := by
  apply le_antisymm _ (translationLength_nonneg _)
  apply le_of_forall_pos_lt_add
  intro ε hε
  set δ : ℝ := Real.cosh ε - 1
  have hδ : 0 < δ := sub_pos.mpr (Real.one_lt_cosh.mpr hε.ne')
  set H : ℝ := ‖b‖ + 1
  have hH_pos : 0 < H := by positivity
  have ht_pos : 0 < H / Real.sqrt δ := div_pos hH_pos (Real.sqrt_pos.mpr hδ)
  let p : PoincareHalfSpace ℂ := ofSubtype ⟨WithLp.toLp 2 ((0 : ℂ), H / Real.sqrt δ), ht_pos⟩
  have hp_fst : p.1.fst = 0 := rfl
  have hp_h : p.height = H / Real.sqrt δ := rfl
  have hcosh_p :
      Real.cosh (dist p (upperTriangularSL2 u b • p)) =
        1 + ‖b‖ ^ 2 / (2 * (H / Real.sqrt δ) ^ 2) := by
    rw [cosh_dist, upperTriangularSL2_smul_height, hu, one_pow, one_mul, WithLp.prod_dist_eq_of_L2,
      Real.sq_sqrt (by positivity), upperTriangularSL2_smul_fst, hp_fst, mul_zero, zero_add,
      Complex.dist_eq, zero_sub, norm_neg, norm_mul, hu, one_mul, ← p.height_def,
      ← (upperTriangularSL2 u b • p).height_def, upperTriangularSL2_smul_height, hu, one_pow,
      one_mul, dist_self, zero_pow two_ne_zero, add_zero, hp_h, sq]
    ring
  have hcosh_lt : Real.cosh (dist p (upperTriangularSL2 u b • p)) < Real.cosh ε := by
    rw [hcosh_p]
    have hdiv :
        ‖b‖ ^ 2 / (2 * (H / Real.sqrt δ) ^ 2) = (‖b‖ ^ 2 / (2 * H ^ 2)) * δ := by
      have hsqrt_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
      calc ‖b‖ ^ 2 / (2 * (H / Real.sqrt δ) ^ 2)
          = (‖b‖ ^ 2 / (2 * H ^ 2)) * (Real.sqrt δ) ^ 2 := by field_simp [hH_pos.ne', hsqrt_ne]
        _ = (‖b‖ ^ 2 / (2 * H ^ 2)) * δ := by rw [Real.sq_sqrt hδ.le]
    have hlt1 : ‖b‖ ^ 2 / (2 * H ^ 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by nlinarith [norm_nonneg b, sq_nonneg ‖b‖])
    rw [hdiv]; linarith [mul_lt_mul_of_pos_right hlt1 hδ]
  have hdist_lt : dist p (upperTriangularSL2 u b • p) < ε :=
    (Real.cosh_strictMonoOn.lt_iff_lt (Set.mem_Ici.mpr dist_nonneg)
      (Set.mem_Ici.mpr hε.le)).mp hcosh_lt
  linarith [translationLength_le_dist (upperTriangularSL2 u b) p]

private lemma exists_eigenvalue_of_trace (t : ℂ) :
    ∃ u : ℂˣ, 1 ≤ ‖(u : ℂ)‖ ∧ (u : ℂ) + (u : ℂ)⁻¹ = t := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((t / 2) ^ 2 - 1) zero_lt_two
  set μ₁ : ℂ := t / 2 + s
  set μ₂ : ℂ := t / 2 - s
  have hmul : μ₁ * μ₂ = 1 := by
    calc μ₁ * μ₂ = (t / 2) ^ 2 - s ^ 2 := by ring
      _ = 1 := by rw [hs]; ring
  have hadd : μ₁ + μ₂ = t := by ring
  have hnorm_mul : ‖μ₁‖ * ‖μ₂‖ = 1 := by rw [← norm_mul, hmul, norm_one]
  rcases le_total 1 ‖μ₁‖ with h1 | h1
  · have hμ₁ : μ₁ ≠ 0 := left_ne_zero_of_mul_eq_one hmul
    refine ⟨Units.mk0 μ₁ hμ₁, h1, ?_⟩
    simpa [inv_eq_of_mul_eq_one_right hmul] using hadd
  · have hμ₂ : μ₂ ≠ 0 := right_ne_zero_of_mul_eq_one hmul
    have h2 : 1 ≤ ‖μ₂‖ := by
      by_contra hlt
      push Not at hlt
      have : ‖μ₁‖ * ‖μ₂‖ < 1 * 1 :=
        mul_lt_mul_of_nonneg_of_pos' h1 hlt (norm_nonneg μ₂) zero_lt_one
      linarith
    refine ⟨Units.mk0 μ₂ hμ₂, h2, ?_⟩
    simpa [inv_eq_of_mul_eq_one_left hmul, add_comm] using hadd

private lemma exists_conj_upperTriangular_of_row (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (u : ℂˣ) (htr : Matrix.trace g.1 = (u : ℂ) + (u : ℂ)⁻¹)
    {p q r s : ℂ} (hdet : p * s - q * r = 1)
    (hr : r * g 0 0 + s * g 1 0 = (u : ℂ)⁻¹ * r)
    (hs : r * g 0 1 + s * g 1 1 = (u : ℂ)⁻¹ * s) :
    ∃ (h : Matrix.SpecialLinearGroup (Fin 2) ℂ) (b : ℂ),
      h * g * h⁻¹ = upperTriangularSL2 u b := by
  have htr' : g 0 0 + g 1 1 = (u : ℂ) + (u : ℂ)⁻¹ := by simpa [Matrix.trace_fin_two] using htr
  let h : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨Matrix.of ![![p, q], ![r, s]], by simpa [Matrix.det_fin_two_of] using hdet⟩
  set X : ℂ := p * g 0 0 + q * g 1 0 - (u : ℂ) * p
  set Y : ℂ := p * g 0 1 + q * g 1 1 - (u : ℂ) * q
  set b : ℂ := p * Y - q * X
  have hXY : X * s = Y * r := by
    dsimp only [X, Y]
    linear_combination -p * hs + q * hr + (p * s - q * r) * htr'
  refine ⟨h, b, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [h, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      upperTriangularSL2_apply_zero_zero, upperTriangularSL2_apply_zero_one,
      upperTriangularSL2_apply_one_zero, upperTriangularSL2_apply_one_one, Units.val_inv_eq_inv_val,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · dsimp only [b, X, Y] at hXY ⊢
    linear_combination p * hXY - (p * g 0 0 + q * g 1 0 - (u : ℂ) * p) * hdet
  · dsimp only [b, X, Y] at hXY ⊢
    linear_combination q * hXY - (p * g 0 1 + q * g 1 1 - (u : ℂ) * q) * hdet
  · linear_combination hr
  · linear_combination hs

/-- Every element `g ∈ SL(2, ℂ)` with eigenvalue `u ∈ ℂˣ` (`trace g = u + u⁻¹`) is conjugate in
`SL(2, ℂ)` to an upper-triangular matrix `upperTriangularSL2 u b`. -/
theorem exists_conj_upperTriangular_of_eigenvalue (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (u : ℂˣ) (htr : Matrix.trace g.1 = (u : ℂ) + (u : ℂ)⁻¹) :
    ∃ (h : Matrix.SpecialLinearGroup (Fin 2) ℂ) (b : ℂ),
      h * g * h⁻¹ = upperTriangularSL2 u b := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe; rwa [Matrix.det_fin_two] at h
  have htr' : g 0 0 + g 1 1 = (u : ℂ) + (u : ℂ)⁻¹ := by simpa [Matrix.trace_fin_two] using htr
  have hu_inv : (u : ℂ) * (u : ℂ)⁻¹ = 1 := mul_inv_cancel₀ u.ne_zero
  by_cases hc : g 1 0 ≠ 0
  · have hc_inv : g 1 0 * (g 1 0)⁻¹ = 1 := mul_inv_cancel₀ hc
    refine exists_conj_upperTriangular_of_row g u htr
      (p := 0) (q := -(g 1 0)⁻¹) (r := g 1 0) (s := (u : ℂ)⁻¹ - g 0 0) ?_ ?_ ?_
    · linear_combination hc_inv
    · ring
    · linear_combination -hdet + (u : ℂ)⁻¹ * htr' + hu_inv
  · push Not at hc
    by_cases ha : g 0 0 = (u : ℂ)
    · refine exists_conj_upperTriangular_of_row g u htr (p := 1) (q := 0) (r := 0) (s := 1)
        (by ring) (by linear_combination hc) ?_
      linear_combination htr' - ha
    · have hma : g 0 0 - (u : ℂ) ≠ 0 := sub_ne_zero.mpr ha
      have hma_inv : (g 0 0 - (u : ℂ)) * (g 0 0 - (u : ℂ))⁻¹ = 1 := mul_inv_cancel₀ hma
      have hchar : (g 0 0 - (u : ℂ)) * (g 0 0 - (u : ℂ)⁻¹) = 0 := by
        linear_combination g 0 0 * htr' - hdet - g 0 1 * hc + hu_inv
      have ha_inv : g 0 0 = (u : ℂ)⁻¹ := sub_eq_zero.mp ((mul_eq_zero.mp hchar).resolve_left hma)
      refine exists_conj_upperTriangular_of_row g u htr
        (p := 0) (q := -(g 0 0 - (u : ℂ))⁻¹) (r := g 0 0 - (u : ℂ)) (s := g 0 1) ?_ ?_ ?_
      · linear_combination hma_inv
      · linear_combination (g 0 0 - (u : ℂ)) * ha_inv + g 0 1 * hc
      · linear_combination g 0 1 * htr'

/-- Every `g ∈ SL(2, ℂ)` is conjugate in `SL(2, ℂ)` to an upper-triangular matrix
`upperTriangularSL2 u b` with `1 ≤ ‖u‖` and `u + u⁻¹ = trace g`. -/
theorem exists_conj_upperTriangular_sl2 (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ∃ (h : Matrix.SpecialLinearGroup (Fin 2) ℂ) (u : ℂˣ) (b : ℂ),
      1 ≤ ‖(u : ℂ)‖ ∧ (u : ℂ) + (u : ℂ)⁻¹ = Matrix.trace g.1 ∧
        h * g * h⁻¹ = upperTriangularSL2 u b := by
  obtain ⟨u, hu_ge, htr⟩ := exists_eigenvalue_of_trace (Matrix.trace g.1)
  obtain ⟨h, b, hconj⟩ := exists_conj_upperTriangular_of_eigenvalue g u htr.symm
  exact ⟨h, u, b, hu_ge, htr, hconj⟩

private lemma exists_conj_diagSL2_of_upperTriangular (u : ℂˣ) (b : ℂ)
    (hu_ne : (u : ℂ) - (u : ℂ)⁻¹ ≠ 0) :
    ∃ k : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      k * upperTriangularSL2 u b * k⁻¹ = diagSL2 u := by
  have hdiv : ((u : ℂ) - (u : ℂ)⁻¹) * (b / ((u : ℂ) - (u : ℂ)⁻¹)) = b := mul_div_cancel₀ b hu_ne
  let k := upperTriangularSL2 1 (b / ((u : ℂ) - (u : ℂ)⁻¹))
  refine ⟨k, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [k, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, upperTriangularSL2_apply_zero_zero,
      upperTriangularSL2_apply_zero_one, upperTriangularSL2_apply_one_zero,
      upperTriangularSL2_apply_one_one, diagSL2_apply_zero_zero, diagSL2_apply_zero_one,
      diagSL2_apply_one_zero, diagSL2_apply_one_one, Units.val_one, Units.val_inv_eq_inv_val,
      inv_one]
  · ring
  · linear_combination -hdiv
  · ring
  · ring

/-- Spectral formula for hyperbolic translation length on `SL(2, ℂ)`: every `g ∈ SL(2, ℂ)` has an
eigenvalue `lam ∈ ℂ` with `1 ≤ ‖lam‖`, `lam + lam⁻¹ = trace g`, and
`translationLength g = 2 * Real.log ‖lam‖`. -/
theorem exists_eigenvalue_translationLength_eq (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ∃ lam : ℂ, 1 ≤ ‖lam‖ ∧ lam + lam⁻¹ = Matrix.trace g.1 ∧
      translationLength g = 2 * Real.log ‖lam‖ := by
  obtain ⟨h, u, b, hu_ge, htr, hconj⟩ := exists_conj_upperTriangular_sl2 g
  refine ⟨(u : ℂ), hu_ge, htr, ?_⟩
  rcases eq_or_lt_of_le hu_ge with hnorm_eq | hnorm_lt
  · rw [← translationLength_conj h g, hconj,
      translationLength_upperTriangular_of_norm_eq_one hnorm_eq.symm b, ← hnorm_eq, Real.log_one,
      mul_zero]
  · have hu_pos : 0 < ‖(u : ℂ)‖ := lt_of_lt_of_le zero_lt_one hu_ge
    have hu_diff : (u : ℂ) - (u : ℂ)⁻¹ ≠ 0 := by
      intro hsub
      have heq : ‖(u : ℂ)‖ = ‖(u : ℂ)‖⁻¹ := by
        simpa [norm_inv] using congrArg norm (sub_eq_zero.mp hsub)
      have hsq : ‖(u : ℂ)‖ ^ 2 = 1 := by
        calc ‖(u : ℂ)‖ ^ 2 = ‖(u : ℂ)‖ * ‖(u : ℂ)‖ := sq _
          _ = ‖(u : ℂ)‖ * ‖(u : ℂ)‖⁻¹ := by nth_rw 2 [heq]
          _ = 1 := mul_inv_cancel₀ hu_pos.ne'
      nlinarith
    obtain ⟨k, hk⟩ := exists_conj_diagSL2_of_upperTriangular u b hu_diff
    have hconj_diag : (k * h) * g * (k * h)⁻¹ = diagSL2 u := by
      calc (k * h) * g * (k * h)⁻¹ = k * (h * g * h⁻¹) * k⁻¹ := by group
        _ = diagSL2 u := by rw [hconj, hk]
    rw [← translationLength_conj (k * h) g, hconj_diag, translationLength_diagSL2 u,
      abs_of_nonneg (Real.log_nonneg hu_ge)]

/-! ### Trace-vs-length bounds and concrete witnesses -/

/-- Unconditional lower trace-length inequality for `SL(2, ℂ)`:
`2 * Real.sinh (translationLength g / 2) ≤ ‖Matrix.trace g.1‖`. -/
theorem two_mul_sinh_translationLength_div_two_le_norm_trace
    (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    2 * Real.sinh (translationLength g / 2) ≤ ‖Matrix.trace g.1‖ := by
  obtain ⟨lam, hlam, htr, hlen⟩ := exists_eigenvalue_translationLength_eq g
  have hlam_pos : 0 < ‖lam‖ := lt_of_lt_of_le zero_lt_one hlam
  rw [hlen, mul_div_cancel_left₀ _ two_ne_zero, ← htr, Real.sinh_eq, Real.exp_neg,
    Real.exp_log hlam_pos]
  have hring : 2 * ((‖lam‖ - ‖lam‖⁻¹) / 2) = ‖lam‖ - ‖lam⁻¹‖ := by rw [norm_inv]; ring
  rw [hring]
  simpa using norm_sub_norm_le lam (-lam⁻¹)

/-- Unconditional upper trace-length inequality for `SL(2, ℂ)`:
`‖Matrix.trace g.1‖ ≤ 2 * Real.cosh (translationLength g / 2)`. -/
theorem norm_trace_le_two_mul_cosh_translationLength_div_two
    (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ‖Matrix.trace g.1‖ ≤ 2 * Real.cosh (translationLength g / 2) := by
  obtain ⟨lam, hlam, htr, hlen⟩ := exists_eigenvalue_translationLength_eq g
  have hlam_pos : 0 < ‖lam‖ := lt_of_lt_of_le zero_lt_one hlam
  rw [hlen, mul_div_cancel_left₀ _ two_ne_zero, ← htr, Real.cosh_eq, Real.exp_neg,
    Real.exp_log hlam_pos]
  have hring : 2 * ((‖lam‖ + ‖lam‖⁻¹) / 2) = ‖lam‖ + ‖lam⁻¹‖ := by rw [norm_inv]; ring
  rw [hring]
  exact norm_add_le lam lam⁻¹

/-- Linear upper bound on translation length by trace norm:
`translationLength g ≤ ‖Matrix.trace g.1‖`. -/
theorem translationLength_le_norm_trace (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    translationLength g ≤ ‖Matrix.trace g.1‖ := by
  have hx : 0 ≤ translationLength g / 2 := div_nonneg (translationLength_nonneg g) zero_le_two
  have hmono : MonotoneOn (fun t : ℝ ↦ Real.sinh t - t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · exact (Real.differentiable_sinh.sub differentiable_id).differentiableOn
    · intro t _
      have hd : HasDerivAt (fun s : ℝ ↦ Real.sinh s - s) (Real.cosh t - 1) t :=
        (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
      rw [hd.deriv]
      linarith [Real.one_le_cosh t]
  have hle_sinh : translationLength g / 2 ≤ Real.sinh (translationLength g / 2) := by
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    simp only [Real.sinh_zero, sub_self] at h0
    linarith
  linarith [two_mul_sinh_translationLength_div_two_le_norm_trace g]

/-- Trace comparison inequality `translationLength g ≤ 2 * ‖Matrix.trace g.1‖` for all
`g ∈ SL(2, ℂ)`. -/
theorem translationLength_le_two_mul_norm_trace (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    translationLength g ≤ 2 * ‖Matrix.trace g.1‖ := by
  linarith [translationLength_le_norm_trace g, norm_nonneg (Matrix.trace g.1)]

/-- Every `g ∈ SL(2, ℂ)` with real trace in `[-2, 2]` (covering all elliptic and parabolic
elements) has vanishing translation length. -/
theorem translationLength_eq_zero_of_trace_mem_Icc (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (him : (Matrix.trace g.1).im = 0) (hre : (Matrix.trace g.1).re ∈ Set.Icc (-2 : ℝ) 2) :
    translationLength g = 0 := by
  rcases hre with ⟨ht1, ht2⟩
  set t : ℝ := (Matrix.trace g.1).re
  have hsq : 0 ≤ 4 - t ^ 2 := by nlinarith
  let μ : ℂ := ⟨t / 2, Real.sqrt (4 - t ^ 2) / 2⟩
  have hnormSq : Complex.normSq μ = 1 := by
    simp only [Complex.normSq_apply, μ]
    have := Real.sq_sqrt hsq
    nlinarith
  have hnorm : ‖μ‖ = 1 := by
    have h1 : ‖μ‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hnormSq]
    nlinarith [norm_nonneg μ]
  have hμ_ne : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  let u : ℂˣ := Units.mk0 μ hμ_ne
  have htr : Matrix.trace g.1 = (u : ℂ) + (u : ℂ)⁻¹ := by
    change Matrix.trace g.1 = μ + μ⁻¹
    rw [Complex.inv_def, hnormSq]
    apply Complex.ext <;> simp [μ, t, him]
  obtain ⟨h, b, hconj⟩ := exists_conj_upperTriangular_of_eigenvalue g u htr
  rw [← translationLength_conj h g, hconj, translationLength_upperTriangular_of_norm_eq_one hnorm b]

/-- Concrete loxodromic witness: `diagSL2 2` has strictly positive translation length
`2 * Real.log 2 > 0`. -/
theorem translationLength_diagSL2_two_witness :
    let u2 : ℂˣ := Units.mk0 (2 : ℂ) two_ne_zero
    translationLength (diagSL2 u2) = 2 * Real.log 2 ∧ 0 < 2 * Real.log 2 := by
  dsimp only
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨?_, by positivity⟩
  rw [translationLength_diagSL2]
  simp [abs_of_pos hlog]

/-- Concrete parabolic shear witness: `upperTriangularSL2 1 1 = ![![1, 1], ![0, 1]]` is nontrivial,
has no fixed point in `Metric.PoincareHalfSpace ℂ`, yet has translation length `0`. -/
theorem translationLength_parabolicShear_witness :
    let s : Matrix.SpecialLinearGroup (Fin 2) ℂ := upperTriangularSL2 1 1
    s ≠ 1 ∧ (¬∃ p : PoincareHalfSpace ℂ, s • p = p) ∧ translationLength s = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h01 : (1 : ℂ) = 0 := by
      simpa using congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ g 0 1) h
    exact one_ne_zero h01
  · rintro ⟨p, hp⟩
    have hfst := congrArg (fun r : PoincareHalfSpace ℂ ↦ r.1.fst) hp
    rw [upperTriangularSL2_smul_fst] at hfst
    simp at hfst
  · exact translationLength_upperTriangular_of_norm_eq_one (by simp) 1

/-- Concrete elliptic witness: `diagSL2 I` has translation length `0`. -/
theorem translationLength_diagSL2_I_witness :
    translationLength (diagSL2 (Units.mk0 Complex.I Complex.I_ne_zero)) = 0 := by
  rw [translationLength_diagSL2]
  simp

end Metric.PoincareHalfSpace

/-! ### Horocycle covariant acceleration and vertical geodesics in `TauCeti.UpperHalfSpace E` -/

open Bundle CovariantDerivative Manifold Set
open scoped ContDiff Manifold Topology InnerProductSpace

namespace TauCeti.UpperHalfSpace

section HorocycleCurvature

variable {E : Type*} [NormedAddCommGroup E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, P)
local notation "∇" => leviCivitaConnection J (UpperHalfSpace E)

/-- Vertical exponential curve `t ↦ (x₀, h * exp (c * t))` in `TauCeti.UpperHalfSpace E`. -/
noncomputable def verticalGeodesicCurve (x₀ : E) (h : ℝ) (hh : 0 < h) (c : ℝ) (t : ℝ) :
    UpperHalfSpace E :=
  mk (WithLp.toLp 2 (x₀, h * Real.exp (c * t))) (mul_pos hh (Real.exp_pos _))

/-- Ambient Euclidean coordinates of `verticalGeodesicCurve`. -/
@[simp, grind =] theorem coe_verticalGeodesicCurve (x₀ : E) (h : ℝ) (hh : 0 < h) (c t : ℝ) :
    (verticalGeodesicCurve x₀ h hh c t : P) = WithLp.toLp 2 (x₀, h * Real.exp (c * t)) :=
  coe_mk (WithLp.toLp 2 (x₀, h * Real.exp (c * t))) (mul_pos hh (Real.exp_pos _))

/-- Height along `verticalGeodesicCurve` is `h * Real.exp (c * t)`. -/
@[simp, grind =] theorem height_verticalGeodesicCurve (x₀ : E) (h : ℝ) (hh : 0 < h) (c t : ℝ) :
    height (verticalGeodesicCurve x₀ h hh c t) = h * Real.exp (c * t) :=
  height_mk (WithLp.toLp 2 (x₀, h * Real.exp (c * t))) (mul_pos hh (Real.exp_pos _))

variable [NormedSpace ℝ E]

private lemma extChartAt_comp_eq_coe (x : UpperHalfSpace E) (γ : ℝ → UpperHalfSpace E) :
    extChartAt J x ∘ γ = fun r ↦ (γ r : P) := by funext r; simp [extChartAt]

/-- The upward unit vertical tangent vector `(0, height x)` at `x ∈ TauCeti.UpperHalfSpace E`. -/
noncomputable def upwardUnitNormal (x : UpperHalfSpace E) : TangentSpace J x :=
  (tangentSpaceCastModel J x).symm (WithLp.toLp 2 ((0 : E), height x))

/-- Explicit definition of `TauCeti.UpperHalfSpace.upwardUnitNormal`. -/
theorem upwardUnitNormal_def (x : UpperHalfSpace E) :
    upwardUnitNormal x = (tangentSpaceCastModel J x).symm (WithLp.toLp 2 ((0 : E), height x)) :=
  (rfl)

/-- Model-space coordinates of `upwardUnitNormal x` are `(0, height x)`. -/
@[simp, grind =] theorem tangentSpaceCastModel_upwardUnitNormal (x : UpperHalfSpace E) :
    tangentSpaceCastModel J x (upwardUnitNormal x) = WithLp.toLp 2 ((0 : E), height x) :=
  (tangentSpaceCastModel J x).apply_symm_apply _

/-- Horizontal horocycle curve `t ↦ (x₀ + t • v, h)` at constant height `h > 0` in
`TauCeti.UpperHalfSpace E`. -/
noncomputable def horocycleCurve (x₀ v : E) (h : ℝ) (hh : 0 < h) (t : ℝ) : UpperHalfSpace E :=
  mk (WithLp.toLp 2 (x₀ + t • v, h)) hh

/-- Ambient Euclidean coordinates of `horocycleCurve`. -/
@[simp, grind =] theorem coe_horocycleCurve (x₀ v : E) (h : ℝ) (hh : 0 < h) (t : ℝ) :
    (horocycleCurve x₀ v h hh t : P) = WithLp.toLp 2 (x₀ + t • v, h) :=
  coe_mk (WithLp.toLp 2 (x₀ + t • v, h)) hh

/-- Height along `horocycleCurve` is identically `h`. -/
@[simp, grind =] theorem height_horocycleCurve (x₀ v : E) (h : ℝ) (hh : 0 < h) (t : ℝ) :
    height (horocycleCurve x₀ v h hh t) = h :=
  height_mk (WithLp.toLp 2 (x₀ + t • v, h)) hh

private lemma coe_horocycleCurve_fun (x₀ v : E) (h : ℝ) (hh : 0 < h) :
    (fun r : ℝ ↦ (horocycleCurve x₀ v h hh r : P)) =
      fun r : ℝ ↦ WithLp.toLp 2 (x₀, h) + r • WithLp.toLp 2 (v, (0 : ℝ)) := by
  funext r; rw [coe_horocycleCurve]; apply (WithLp.ext_iff 2).mpr
  exact Prod.ext (by simp) (by simp)

private lemma coe_verticalGeodesicCurve_fun (x₀ : E) (h : ℝ) (hh : 0 < h) (c : ℝ) :
    (fun r : ℝ ↦ (verticalGeodesicCurve x₀ h hh c r : P)) =
      fun r : ℝ ↦ WithLp.toLp 2 (x₀, (0 : ℝ)) +
        (h * Real.exp (c * r)) • WithLp.toLp 2 ((0 : E), (1 : ℝ)) := by
  funext r; rw [coe_verticalGeodesicCurve]; apply (WithLp.ext_iff 2).mpr
  exact Prod.ext (by simp) (by simp)

private lemma hasDerivAt_coe_horocycleCurve (x₀ v : E) (h : ℝ) (hh : 0 < h) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (horocycleCurve x₀ v h hh r : P)) (WithLp.toLp 2 (v, (0 : ℝ))) t := by
  rw [coe_horocycleCurve_fun]
  simpa using ((hasDerivAt_id t).smul_const (WithLp.toLp 2 (v, (0 : ℝ)))).const_add
    (WithLp.toLp 2 (x₀, h))

/-- Every horocycle curve `horocycleCurve x₀ v h hh` is smooth (`C^∞`). -/
theorem contMDiff_horocycleCurve (x₀ v : E) (h : ℝ) (hh : 0 < h) :
    ContMDiff 𝓘(ℝ, ℝ) J ∞ (horocycleCurve x₀ v h hh) := by
  refine contMDiff_coe_comp_iff.mp ?_
  change ContMDiff 𝓘(ℝ, ℝ) J ∞ (fun r : ℝ ↦ (horocycleCurve x₀ v h hh r : P))
  rw [coe_horocycleCurve_fun]
  exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff

private lemma hasDerivAt_coe_verticalGeodesicCurve (x₀ : E) (h : ℝ) (hh : 0 < h) (c t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (verticalGeodesicCurve x₀ h hh c r : P))
      (WithLp.toLp 2 ((0 : E), c * h * Real.exp (c * t))) t := by
  rw [coe_verticalGeodesicCurve_fun]
  have hexp : HasDerivAt (fun r : ℝ ↦ h * Real.exp (c * r)) (c * h * Real.exp (c * t)) t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ c * r) c t := by simpa using (hasDerivAt_id t).const_mul c
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (Real.exp (c * t) * c) t :=
      (Real.hasDerivAt_exp (c * t)).comp t h1
    simpa [mul_comm, mul_left_comm, mul_assoc] using h2.const_mul h
  have hsmul := (hexp.smul_const (WithLp.toLp 2 ((0 : E), (1 : ℝ)))).const_add
    (WithLp.toLp 2 (x₀, (0 : ℝ)))
  convert hsmul using 1
  apply (WithLp.ext_iff 2).mpr; exact Prod.ext (by simp) (by simp)

/-- Every vertical geodesic curve `verticalGeodesicCurve x₀ h hh c` is smooth (`C^∞`). -/
theorem contMDiff_verticalGeodesicCurve (x₀ : E) (h : ℝ) (hh : 0 < h) (c : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) J ∞ (verticalGeodesicCurve x₀ h hh c) := by
  refine contMDiff_coe_comp_iff.mp ?_
  change ContMDiff 𝓘(ℝ, ℝ) J ∞ (fun r : ℝ ↦ (verticalGeodesicCurve x₀ h hh c r : P))
  rw [coe_verticalGeodesicCurve_fun]
  exact (contDiff_const.add
    ((contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).smul
      contDiff_const)).contMDiff

/-- Velocity of a differentiable curve in `TauCeti.UpperHalfSpace E`, read in the ambient Euclidean
model `WithLp 2 (E × ℝ)`, equals the ordinary derivative of its coordinate representation. -/
theorem tangentSpaceCastModel_curveVelocity_eq {γ : ℝ → UpperHalfSpace E} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) J γ t) :
    tangentSpaceCastModel J (γ t) (TauCeti.Manifold.curveVelocity J γ t) =
      deriv (fun r : ℝ ↦ (γ r : P)) t := by
  have h1 := TauCeti.Manifold.derivWithin_extChartAt_comp (I := J) (x := γ t) (s := univ) (t := t)
    γ (FiberBundle.mem_baseSet_trivializationAt P (TangentSpace J) (γ t))
    uniqueDiffWithinAt_univ (TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin
      (hγ.mdifferentiableWithinAt))
  rw [extChartAt_comp_eq_coe, derivWithin_univ, TauCeti.Manifold.curveVelocityWithin_univ,
    TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self] at h1
  exact h1.symm

/-- Model-space velocity of `horocycleCurve x₀ v h hh` is constantly `(v, 0)`. -/
@[simp, grind =] theorem tangentSpaceCastModel_curveVelocity_horocycleCurve
    (x₀ v : E) (h : ℝ) (hh : 0 < h) (t : ℝ) :
    tangentSpaceCastModel J (horocycleCurve x₀ v h hh t)
      (TauCeti.Manifold.curveVelocity J (horocycleCurve x₀ v h hh) t) =
      WithLp.toLp 2 (v, (0 : ℝ)) := by
  rw [tangentSpaceCastModel_curveVelocity_eq
    ((contMDiff_horocycleCurve x₀ v h hh).mdifferentiable (by simp) t)]
  exact (hasDerivAt_coe_horocycleCurve x₀ v h hh t).deriv

/-- Model-space velocity of `verticalGeodesicCurve x₀ h hh c` at `t` is
`(0, c * h * Real.exp (c * t))`. -/
@[simp, grind =] theorem tangentSpaceCastModel_curveVelocity_verticalGeodesicCurve
    (x₀ : E) (h : ℝ) (hh : 0 < h) (c t : ℝ) :
    tangentSpaceCastModel J (verticalGeodesicCurve x₀ h hh c t)
      (TauCeti.Manifold.curveVelocity J (verticalGeodesicCurve x₀ h hh c) t) =
      WithLp.toLp 2 ((0 : E), c * h * Real.exp (c * t)) := by
  rw [tangentSpaceCastModel_curveVelocity_eq
    ((contMDiff_verticalGeodesicCurve x₀ h hh c).mdifferentiable (by simp) t)]
  exact (hasDerivAt_coe_verticalGeodesicCurve x₀ h hh c t).deriv

end HorocycleCurvature

section HorocycleMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, P)
local notation "∇" => leviCivitaConnection J (UpperHalfSpace E)

/-- `upwardUnitNormal x` has Riemannian norm `1` at every point `x ∈ TauCeti.UpperHalfSpace E`. -/
@[grind =] theorem norm_upwardUnitNormal (x : UpperHalfSpace E) :
    ‖upwardUnitNormal x‖ = 1 := by
  rw [norm_def, tangentSpaceCastModel_upwardUnitNormal, WithLp.prod_norm_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, zero_pow two_ne_zero, zero_add,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq (height_pos x).le, div_self (height_pos x).ne']

/-- Riemannian speed of `horocycleCurve x₀ v h hh` is `‖v‖ / h`. -/
@[grind =] theorem norm_curveVelocity_horocycleCurve
    (x₀ v : E) (h : ℝ) (hh : 0 < h) (t : ℝ) :
    ‖TauCeti.Manifold.curveVelocity J (horocycleCurve x₀ v h hh) t‖ = ‖v‖ / h := by
  rw [norm_def, tangentSpaceCastModel_curveVelocity_horocycleCurve, height_horocycleCurve,
    WithLp.prod_norm_eq_of_L2]
  simp [Real.sqrt_sq (norm_nonneg v)]

/-- Riemannian speed of `verticalGeodesicCurve x₀ h hh c` is constantly `|c|`. -/
@[grind =] theorem norm_curveVelocity_verticalGeodesicCurve
    (x₀ : E) (h : ℝ) (hh : 0 < h) (c t : ℝ) :
    ‖TauCeti.Manifold.curveVelocity J (verticalGeodesicCurve x₀ h hh c) t‖ = |c| := by
  rw [norm_def, tangentSpaceCastModel_curveVelocity_verticalGeodesicCurve,
    height_verticalGeodesicCurve, WithLp.prod_norm_eq_of_L2]
  have hpos : 0 < h * Real.exp (c * t) := mul_pos hh (Real.exp_pos _)
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, zero_pow two_ne_zero, zero_add,
    Real.norm_eq_abs, Real.sqrt_sq_eq_abs, mul_assoc, abs_mul, abs_abs, abs_of_pos hpos]
  exact mul_div_cancel_right₀ |c| hpos.ne'

variable [FiniteDimensional ℝ E]

/-- Exact coordinate formula for the Levi-Civita covariant acceleration of any `C²` curve in
`TauCeti.UpperHalfSpace E`:
`D_t γ' = u'' + (height (γ t))⁻¹ • (⟪u', u'⟫ e_t - (u')_t • u' - (u')_t • u')`. -/
theorem tangentSpaceCastModel_acceleration_eq {γ : ℝ → UpperHalfSpace E} (t : ℝ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J 2 γ) :
    tangentSpaceCastModel J (γ t) (acceleration ∇ γ t) =
      deriv (deriv (fun r : ℝ ↦ (γ r : P))) t +
        (height (γ t))⁻¹ •
          (inner ℝ (deriv (fun r : ℝ ↦ (γ r : P)) t) (deriv (fun r : ℝ ↦ (γ r : P)) t) •
              WithLp.toLp 2 ((0 : E), (1 : ℝ)) -
            (deriv (fun r : ℝ ↦ (γ r : P)) t).snd • deriv (fun r : ℝ ↦ (γ r : P)) t -
            (deriv (fun r : ℝ ↦ (γ r : P)) t).snd • deriv (fun r : ℝ ↦ (γ r : P)) t) := by
  have hacc := accelerationWithin_eq_symmL (cov := ∇) γ (x := γ t) (s := univ) (t := t)
    uniqueDiffOn_univ hγ.contMDiffOn (mem_univ t)
    (FiberBundle.mem_baseSet_trivializationAt P (TangentSpace J) (γ t))
  rw [accelerationWithin_univ, extChartAt_comp_eq_coe, derivWithin_univ, derivWithin_univ,
    christoffelMap_leviCivitaConnection_apply,
    TauCeti.Manifold.symmL_trivializationAt_self] at hacc
  exact congrArg (tangentSpaceCastModel J (γ t)) hacc

/-- Model-space coordinates of the Levi-Civita covariant acceleration of `horocycleCurve x₀ v h hh`
equal `(‖v‖ ^ 2 / h) • (0, 1)`. -/
theorem tangentSpaceCastModel_acceleration_horocycleCurve
    (x₀ v : E) (h : ℝ) (hh : 0 < h) (t : ℝ) :
    tangentSpaceCastModel J (horocycleCurve x₀ v h hh t)
      (acceleration ∇ (horocycleCurve x₀ v h hh) t) =
      (‖v‖ ^ 2 / h) • WithLp.toLp 2 ((0 : E), (1 : ℝ)) := by
  have h2 : ContMDiff 𝓘(ℝ, ℝ) J 2 (horocycleCurve x₀ v h hh) :=
    (contMDiff_horocycleCurve x₀ v h hh).of_le (by simp)
  have hderiv : deriv (fun r : ℝ ↦ (horocycleCurve x₀ v h hh r : P)) =
      fun _ ↦ WithLp.toLp 2 (v, (0 : ℝ)) :=
    funext fun r ↦ (hasDerivAt_coe_horocycleCurve x₀ v h hh r).deriv
  rw [tangentSpaceCastModel_acceleration_eq t h2, hderiv, deriv_const, zero_add,
    height_horocycleCurve]
  have hinner :
      inner ℝ (WithLp.toLp 2 (v, (0 : ℝ)) : P) (WithLp.toLp 2 (v, (0 : ℝ))) = ‖v‖ ^ 2 := by
    rw [WithLp.prod_inner_apply]; simp
  rw [hinner]
  simp only [WithLp.toLp_snd, zero_smul, sub_zero, smul_smul, div_eq_inv_mul]

/-- The Levi-Civita covariant acceleration of `horocycleCurve x₀ v h hh` points vertically upward
with magnitude `(‖v‖ / h) ^ 2`:
`D_t γ' = (‖v‖ ^ 2 / h ^ 2) • upwardUnitNormal (γ t)`. -/
theorem acceleration_horocycleCurve (x₀ v : E) (h : ℝ) (hh : 0 < h) (t : ℝ) :
    acceleration ∇ (horocycleCurve x₀ v h hh) t =
      (‖v‖ ^ 2 / h ^ 2) • upwardUnitNormal (horocycleCurve x₀ v h hh t) := by
  apply (tangentSpaceCastModel J (horocycleCurve x₀ v h hh t)).injective
  rw [tangentSpaceCastModel_acceleration_horocycleCurve, map_smul,
    tangentSpaceCastModel_upwardUnitNormal, height_horocycleCurve]
  have heq : (WithLp.toLp 2 ((0 : E), h) : P) = h • WithLp.toLp 2 ((0 : E), (1 : ℝ)) := by
    apply (WithLp.ext_iff 2).mpr; exact Prod.ext (by simp) (by simp)
  rw [heq, smul_smul]; congr 1; field_simp [hh.ne']

/-- The Riemannian norm of the covariant acceleration of `horocycleCurve x₀ v h hh` equals
`‖v‖ ^ 2 / h ^ 2` (in particular, `1` for unit-speed horocycles with `‖v‖ = h`). -/
@[grind =] theorem norm_acceleration_horocycleCurve
    (x₀ v : E) (h : ℝ) (hh : 0 < h) (t : ℝ) :
    ‖acceleration ∇ (horocycleCurve x₀ v h hh) t‖ = ‖v‖ ^ 2 / h ^ 2 := by
  rw [acceleration_horocycleCurve, norm_smul, norm_upwardUnitNormal, mul_one,
    Real.norm_of_nonneg (by positivity)]

/-- Path curvature of any nondegenerate horocycle (`v ≠ 0`) in `TauCeti.UpperHalfSpace E` is
identically `1`: `‖D_t γ'‖ / ‖γ'‖ ^ 2 = 1`. -/
theorem norm_acceleration_div_sq_speed_horocycleCurve (x₀ : E) {v : E} (hv : v ≠ 0)
    (h : ℝ) (hh : 0 < h) (t : ℝ) :
    ‖acceleration ∇ (horocycleCurve x₀ v h hh) t‖ /
        ‖TauCeti.Manifold.curveVelocity J (horocycleCurve x₀ v h hh) t‖ ^ 2 = 1 := by
  rw [norm_acceleration_horocycleCurve, norm_curveVelocity_horocycleCurve, div_pow]
  field_simp [norm_ne_zero_iff.mpr hv, hh.ne']

/-- Signed geodesic curvature of any nondegenerate horocycle (`v ≠ 0`) relative to
`upwardUnitNormal` is identically `1`. -/
theorem geodesicCurvature_horocycleCurve (x₀ : E) {v : E} (hv : v ≠ 0)
    (h : ℝ) (hh : 0 < h) (t : ℝ) :
    TauCeti.Manifold.geodesicCurvature (I := J) (horocycleCurve x₀ v h hh)
      (fun r ↦ upwardUnitNormal (horocycleCurve x₀ v h hh r)) t = 1 := by
  rw [TauCeti.Manifold.geodesicCurvature_def, acceleration_horocycleCurve, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_upwardUnitNormal, one_pow, mul_one,
    norm_curveVelocity_horocycleCurve, div_pow]
  field_simp [norm_ne_zero_iff.mpr hv, hh.ne']

/-- Every vertical curve `t ↦ (x₀, h * exp (c * t))` in `TauCeti.UpperHalfSpace E` is an
affinely parametrized Riemannian geodesic: its Levi-Civita covariant acceleration vanishes
identically. -/
@[simp, grind =] theorem acceleration_verticalGeodesicCurve
    (x₀ : E) (h : ℝ) (hh : 0 < h) (c t : ℝ) :
    acceleration ∇ (verticalGeodesicCurve x₀ h hh c) t = 0 := by
  apply (tangentSpaceCastModel J (verticalGeodesicCurve x₀ h hh c t)).injective
  have h2 : ContMDiff 𝓘(ℝ, ℝ) J 2 (verticalGeodesicCurve x₀ h hh c) :=
    (contMDiff_verticalGeodesicCurve x₀ h hh c).of_le (by simp)
  have hderiv1 : deriv (fun r : ℝ ↦ (verticalGeodesicCurve x₀ h hh c r : P)) =
      fun r ↦ (c * h * Real.exp (c * r)) • WithLp.toLp 2 ((0 : E), (1 : ℝ)) := by
    funext r; rw [(hasDerivAt_coe_verticalGeodesicCurve x₀ h hh c r).deriv]
    apply (WithLp.ext_iff 2).mpr; exact Prod.ext (by simp) (by simp)
  have hderiv2 : deriv (deriv (fun r : ℝ ↦ (verticalGeodesicCurve x₀ h hh c r : P))) t =
      (c ^ 2 * h * Real.exp (c * t)) • WithLp.toLp 2 ((0 : E), (1 : ℝ)) := by
    rw [hderiv1]
    have h1 : HasDerivAt (fun r : ℝ ↦ c * r) c t := by simpa using (hasDerivAt_id t).const_mul c
    have hexp : HasDerivAt (fun r : ℝ ↦ c * h * Real.exp (c * r))
        (c ^ 2 * h * Real.exp (c * t)) t := by
      have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (Real.exp (c * t) * c) t :=
        (Real.hasDerivAt_exp (c * t)).comp t h1
      simpa [sq, mul_comm, mul_left_comm, mul_assoc] using h2.const_mul (c * h)
    exact (hexp.smul_const (WithLp.toLp 2 ((0 : E), (1 : ℝ)))).deriv
  rw [map_zero, tangentSpaceCastModel_acceleration_eq t h2, hderiv2, hderiv1,
    height_verticalGeodesicCurve]
  set e : P := WithLp.toLp 2 ((0 : E), (1 : ℝ))
  set a : ℝ := c * h * Real.exp (c * t)
  have hinner : inner ℝ (a • e) (a • e) = a ^ 2 := by
    rw [real_inner_smul_left, real_inner_smul_right, WithLp.prod_inner_apply]; simp [e, sq]
  have hsnd : (a • e).snd = a := by simp [e]
  rw [hinner, hsnd, smul_smul, ← sub_smul, ← sub_smul, smul_smul, ← add_smul]
  have hcoeff : c ^ 2 * h * Real.exp (c * t) + (h * Real.exp (c * t))⁻¹ * (a ^ 2 - a * a - a * a) =
      0 := by
    have hpos : h * Real.exp (c * t) ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
    dsimp only [a]; field_simp [hpos]; ring
  rw [hcoeff, zero_smul]

/-- The signed geodesic curvature of `verticalGeodesicCurve x₀ h hh c` relative to any tangent
vector field `n` vanishes identically. -/
@[simp, grind =] theorem geodesicCurvature_verticalGeodesicCurve
    (x₀ : E) (h : ℝ) (hh : 0 < h) (c : ℝ)
    (n : ∀ r, TangentSpace J (verticalGeodesicCurve x₀ h hh c r)) (t : ℝ) :
    TauCeti.Manifold.geodesicCurvature (I := J) (verticalGeodesicCurve x₀ h hh c) n t = 0 := by
  rw [TauCeti.Manifold.geodesicCurvature_def, acceleration_verticalGeodesicCurve, inner_zero_left,
    zero_div]

/-- Concrete unit-speed witness in three-dimensional hyperbolic space `TauCeti.UpperHalfSpace ℂ` of
constant sectional curvature `-1`: the unit-height horocycle along `1 : ℂ` has speed `1`,
acceleration norm `1`, and geodesic curvature `1`, whereas the unit-speed vertical geodesic has
speed `1` and acceleration `0`. -/
theorem horocycle_and_verticalGeodesic_witness (t : ℝ) :
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (ℂ × ℝ)) (UpperHalfSpace ℂ)).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, WithLp 2 (ℂ × ℝ))) (-1) ∧
      ‖TauCeti.Manifold.curveVelocity 𝓘(ℝ, WithLp 2 (ℂ × ℝ))
          (horocycleCurve (0 : ℂ) (1 : ℂ) 1 one_pos) t‖ = 1 ∧
      ‖acceleration (leviCivitaConnection 𝓘(ℝ, WithLp 2 (ℂ × ℝ)) (UpperHalfSpace ℂ))
          (horocycleCurve (0 : ℂ) (1 : ℂ) 1 one_pos) t‖ = 1 ∧
      TauCeti.Manifold.geodesicCurvature (I := 𝓘(ℝ, WithLp 2 (ℂ × ℝ)))
        (horocycleCurve (0 : ℂ) (1 : ℂ) 1 one_pos)
        (fun r ↦ upwardUnitNormal (horocycleCurve (0 : ℂ) (1 : ℂ) 1 one_pos r)) t = 1 ∧
      ‖TauCeti.Manifold.curveVelocity 𝓘(ℝ, WithLp 2 (ℂ × ℝ))
          (verticalGeodesicCurve (0 : ℂ) 1 one_pos 1) t‖ = 1 ∧
      acceleration (leviCivitaConnection 𝓘(ℝ, WithLp 2 (ℂ × ℝ)) (UpperHalfSpace ℂ))
        (verticalGeodesicCurve (0 : ℂ) 1 one_pos 1) t = 0 :=
  ⟨hasConstantSectionalCurvature, by simp, by rw [norm_acceleration_horocycleCurve]; norm_num,
    geodesicCurvature_horocycleCurve (0 : ℂ) one_ne_zero 1 one_pos t, by simp,
    acceleration_verticalGeodesicCurve (0 : ℂ) 1 one_pos 1 t⟩

end HorocycleMetric

end TauCeti.UpperHalfSpace

end
