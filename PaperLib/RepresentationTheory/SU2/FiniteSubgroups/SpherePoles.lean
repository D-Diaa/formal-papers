module

public import PaperLib.RepresentationTheory.SU2.FiniteSubgroups.Defs
public import PaperLib.RepresentationTheory.SU2.FiniteSubgroups.OrthogonalTwo
public import Mathlib.GroupTheory.GroupAction.Quotient

import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Frame

/-!
# Sphere Action, Pole Counting, and Orbit Geometry in $\mathrm{SO}(3, \mathbb{R})$

This module develops the action of $\mathrm{SO}(3, \mathbb{R})$ on the unit sphere
$S^2 \subset \mathbb{R}^3$, pole double counting, Diophantine orbit-stabilizer classification,
orbit barycenter vanishing, and unique frame determination:

1. **Sphere action and axis-angle fixed poles**:
   `TauCeti.SU2.so3ToLinearIsometryEquiv` defines the group action of
   `Matrix.specialOrthogonalGroup (Fin 3) ℝ` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
   Every nontrivial $R \in \mathrm{SO}(3, \mathbb{R})$ fixes a unique antipodal pair $\{p, -p\}$
   (`TauCeti.SU2.exists_antipodal_fixed_of_ne_one`). $\mathrm{SO}(3, \mathbb{R})$ acts
   transitively on $S^2$ (`TauCeti.SU2.exists_so3_smul_eq`), and any finite subgroup fixing a
   pole is $\mathrm{SO}(3, \mathbb{R})$-conjugate to `TauCeti.SU2.so3CyclicSubgroup n`
   (`TauCeti.SU2.exists_conj_so3CyclicSubgroup_of_fixes_pole`).
2. **Pole double counting and Diophantine classification**:
   for any finite subgroup $H \le \mathrm{SO}(3, \mathbb{R})$ with $|H| > 1$,
   `TauCeti.SU2.pole_double_counting` proves
   $$2 - \frac{2}{|H|} = \sum_{\omega \in P/H} \left(1 - \frac{1}{d_\omega}\right),$$
   and `TauCeti.SU2.pole_orbit_diophantine` forces either a global fixed pole (cyclic case) or
   exactly three pole orbits with stabilizer orders $(2, 2, m)$ ($m \ge 2$, $|H| = 2m$),
   $(2, 3, 3)$ ($|H| = 12$), $(2, 3, 4)$ ($|H| = 24$), or $(2, 3, 5)$ ($|H| = 60$).
3. **Orbit barycenter and orthonormal frame determination**:
   `TauCeti.SU2.orbit_sum_eq_zero_of_no_fixed_pole`, `TauCeti.SU2.exists_so3_map_pair`, and
   `TauCeti.SU2.eq_of_smul_pair_eq`.

## Main declarations

* `TauCeti.SU2.so3ToLinearIsometryEquiv`, `TauCeti.SU2.sphereE2`, `TauCeti.SU2.embedSO2`,
  `TauCeti.SU2.exists_antipodal_fixed_of_ne_one`, `TauCeti.SU2.exists_so3_smul_eq`,
  `TauCeti.SU2.exists_conj_so3CyclicSubgroup_of_fixes_pole`.
* `TauCeti.SU2.poleSet`, `TauCeti.SU2.pole_double_counting`,
  `TauCeti.SU2.pole_orbit_diophantine`.
* `TauCeti.SU2.orbit_sum_eq_zero_of_no_fixed_pole`, `TauCeti.SU2.exists_so3_map_pair`,
  `TauCeti.SU2.eq_of_smul_pair_eq`.
-/

public section

open Matrix
open scoped Real InnerProductSpace

namespace TauCeti.SU2

/-! ### 1. Sphere Action, Antipodal Poles, and Cyclic Stabilizers -/

section SphereAction

/-- Embedding `Matrix.specialOrthogonalGroup (Fin 3) ℝ →* (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] _)`. -/
noncomputable def so3ToLinearIsometryEquiv :
    specialOrthogonalGroup (Fin 3) ℝ →*
      (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv.comp
    { toFun := fun R ↦ ⟨R.1, R.2.1⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

/-- Scoped action of `specialOrthogonalGroup (Fin 3) ℝ` on the unit sphere in `ℝ³`. -/
noncomputable scoped instance instMulActionSO3Sphere :
    MulAction (specialOrthogonalGroup (Fin 3) ℝ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  MulAction.compHom _ so3ToLinearIsometryEquiv

@[simp] theorem coe_so3_smul_sphere (R : specialOrthogonalGroup (Fin 3) ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((R • x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.1.ofLp) := by
  change ((so3ToLinearIsometryEquiv R • x :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) = _
  rw [LinearIsometryEquiv.coe_smul_unitSphere, so3ToLinearIsometryEquiv, MonoidHom.comp_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  rfl

theorem inner_so3_smul_sphere (R : specialOrthogonalGroup (Fin 3) ℝ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ⟪((R • x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)),
      ((R • y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
  change ⟪((so3ToLinearIsometryEquiv R • x :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)),
    ((so3ToLinearIsometryEquiv R • y :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3))⟫_ℝ = _
  simp only [LinearIsometryEquiv.coe_smul_unitSphere]
  exact (so3ToLinearIsometryEquiv R).inner_map_map x.1 y.1

@[simp] theorem so3_smul_neg_sphere (R : specialOrthogonalGroup (Fin 3) ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    R • (-x) = -(R • x) :=
  Subtype.ext (by ext i; simp [Matrix.mulVec_neg])

/-- The north pole `(0, 0, 1)` on the unit sphere in `ℝ³`. -/
noncomputable def sphereE2 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 2 1, by simp⟩

@[simp] theorem coe_sphereE2 :
    (sphereE2 : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 2 1 := (rfl)

theorem sphere_ne_neg (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : p ≠ -p := by
  intro h
  have h1 : (p : EuclideanSpace ℝ (Fin 3)) = -(p : EuclideanSpace ℝ (Fin 3)) :=
    congrArg Subtype.val h
  have h2 : (2 : ℝ) • (p : EuclideanSpace ℝ (Fin 3)) = 0 := by
    rw [two_smul]; nth_rw 1 [h1]; simp
  have h0 : (p : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i
    have hi := congrFun (congrArg WithLp.ofLp h2) i
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi
    change 2 * (p : EuclideanSpace ℝ (Fin 3)).ofLp i = 0 at hi
    have hi' : (p : EuclideanSpace ℝ (Fin 3)).ofLp i = 0 := by linarith
    exact hi'
  have hn : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  rw [h0, norm_zero] at hn
  norm_num at hn

theorem exists_isConj_toSO3_torusExp (R : specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ (u : specialOrthogonalGroup (Fin 3) ℝ) (θ : ℝ), u * R * u⁻¹ = toSO3 (torusExp θ) := by
  obtain ⟨g, rfl⟩ := toSO3_surjective R
  obtain ⟨θ, hconj⟩ := exists_isConj_torusExp g
  obtain ⟨v, hv⟩ := isConj_iff.mp hconj
  refine ⟨toSO3 v, θ, ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul, hv]

private lemma coe_toSO3_torusExp (θ : ℝ) :
    (toSO3 (torusExp θ) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![Real.cos (2 * θ), Real.sin (2 * θ), 0],
        ![-Real.sin (2 * θ), Real.cos (2 * θ), 0], ![0, 0, 1]] := by
  rw [torusExp_def, coe_toSO3_torusHom]
  have h2 : ((Circle.exp θ : ℂ) ^ 2) = Complex.exp ((2 * θ : ℝ) * Complex.I) := by
    rw [sq, Circle.coe_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [h2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- **Every nontrivial rotation in `SO(3, ℝ)` fixes exactly two antipodal points on `S²`.** -/
theorem exists_antipodal_fixed_of_ne_one {R : specialOrthogonalGroup (Fin 3) ℝ} (hR : R ≠ 1) :
    ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ x, R • x = x ↔ x = p ∨ x = -p := by
  obtain ⟨u, θ, hu⟩ := exists_isConj_toSO3_torusExp R
  have hne : toSO3 (torusExp θ) ≠ 1 := fun h1 ↦ hR (by
    rw [h1] at hu
    have hmul := congrArg (fun M ↦ u⁻¹ * M * u) hu
    simpa [mul_assoc] using hmul)
  have hcos : Real.cos (2 * θ) ≠ 1 := fun hc ↦ hne (by
    have hs : Real.sin (2 * θ) = 0 := by
      have h1 := Real.sin_sq_add_cos_sq (2 * θ)
      rw [hc, one_pow, add_eq_right, sq_eq_zero_iff] at h1
      exact h1
    apply Subtype.ext
    rw [coe_toSO3_torusExp, hc, hs, neg_zero, OneMemClass.coe_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hfix_e2 (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      toSO3 (torusExp θ) • y = y ↔ y = sphereE2 ∨ y = -sphereE2 := by
    constructor
    · intro hy
      have hy0 := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ z.1 0) hy
      have hy1 := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ z.1 1) hy
      rw [coe_so3_smul_sphere, coe_toSO3_torusExp] at hy0 hy1
      have hy0' : Real.cos (2 * θ) * y.1 0 + Real.sin (2 * θ) * y.1 1 = y.1 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hy0
      have hy1' : -Real.sin (2 * θ) * y.1 0 + Real.cos (2 * θ) * y.1 1 = y.1 1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hy1
      have h1 : (1 - Real.cos (2 * θ)) * y.1 0 - Real.sin (2 * θ) * y.1 1 = 0 := by linarith
      have h2 : Real.sin (2 * θ) * y.1 0 + (1 - Real.cos (2 * θ)) * y.1 1 = 0 := by linarith
      have hsq : ((1 - Real.cos (2 * θ)) ^ 2 + Real.sin (2 * θ) ^ 2) *
          (y.1 0 ^ 2 + y.1 1 ^ 2) = 0 := by
        linear_combination (1 - Real.cos (2 * θ)) * y.1 0 * h1 +
          Real.sin (2 * θ) * y.1 0 * h2 +
          (-(Real.sin (2 * θ) * y.1 1)) * h1 +
          (1 - Real.cos (2 * θ)) * y.1 1 * h2
      have hpos : (1 - Real.cos (2 * θ)) ^ 2 + Real.sin (2 * θ) ^ 2 ≠ 0 := by
        have hsc := Real.sin_sq_add_cos_sq (2 * θ)
        intro h0
        have : 2 * (1 - Real.cos (2 * θ)) = 0 := by linarith
        exact hcos (by linarith)
      have hxy0 : y.1 0 ^ 2 + y.1 1 ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left hpos
      have hx0 : y.1 0 = 0 := by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]
      have hy0' : y.1 1 = 0 := by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]
      have hnorm : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := by
        have h := EuclideanSpace.dotProduct_ofLp_self y.1
        rw [mem_sphere_zero_iff_norm.mp y.2, one_pow] at h
        simpa [dotProduct, Fin.sum_univ_three, sq] using h
      rw [hxy0, zero_add] at hnorm
      rcases sq_eq_one_iff.mp hnorm with h2' | h2'
      · left; apply Subtype.ext; ext i; fin_cases i <;> simp [hx0, hy0', h2']
      · right; apply Subtype.ext; ext i; fin_cases i <;> simp [hx0, hy0', h2']
    · rintro (rfl | rfl)
      · apply Subtype.ext; ext i; rw [coe_so3_smul_sphere, coe_toSO3_torusExp]
        fin_cases i <;> simp [Matrix.mulVec, dotProduct]
      · apply Subtype.ext; ext i; rw [coe_so3_smul_sphere, coe_toSO3_torusExp]
        fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  refine ⟨u⁻¹ • sphereE2, fun x ↦ ?_⟩
  have hconj : R • x = x ↔ toSO3 (torusExp θ) • (u • x) = u • x := by
    rw [← hu, mul_assoc, mul_smul, mul_smul]
    exact ⟨fun h ↦ by simp [h], fun h ↦ by
      have := congrArg (u⁻¹ • ·) h
      simpa [← mul_smul] using this⟩
  rw [hconj, hfix_e2 (u • x)]
  constructor
  · rintro (h | h)
    · left; have := congrArg (u⁻¹ • ·) h; simpa [← mul_smul] using this
    · right; have := congrArg (u⁻¹ • ·) h; simpa [← mul_smul, so3_smul_neg_sphere] using this
  · rintro (rfl | rfl)
    · left; simp [← mul_smul]
    · right; simp [so3_smul_neg_sphere, ← mul_smul]

theorem exists_so3_smul_sphereE2_eq (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ u : specialOrthogonalGroup (Fin 3) ℝ, u • sphereE2 = p := by
  by_cases hp : p = -sphereE2
  · subst hp
    refine ⟨toSO3 weylElement, ?_⟩
    have hweyl : weylElement⁻¹ = Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ := by
      apply Subtype.ext
      rw [Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, Quaternion.coe_unitJ,
        coe_weylElement_inv_eq_toComplexMatrix]
    have hj : toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ) • sphereE2 =
        -sphereE2 := by
      apply Subtype.ext
      have hq := quatOfVec3_toSO3_mulVec Quaternion.unitJ (sphereE2 : EuclideanSpace ℝ (Fin 3)).ofLp
      have hjv : (toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ) :
          Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (sphereE2 : EuclideanSpace ℝ (Fin 3)).ofLp =
          (-sphereE2 : EuclideanSpace ℝ (Fin 3)).ofLp := by
        apply quatOfVec3_injective; rw [hq]; ext <;> simp
      rw [coe_so3_smul_sphere, hjv]; rfl
    have hinv : (toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ))⁻¹ •
        sphereE2 = -sphereE2 := by
      have h :=
        congrArg ((toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ))⁻¹ • ·) hj
      rw [inv_smul_smul, so3_smul_neg_sphere] at h
      exact (neg_eq_iff_eq_neg.mpr h).symm
    rwa [← hweyl, ← map_inv, inv_inv] at hinv
  · refine ⟨TauCeti.sphereRotation sphereE2 p, Subtype.ext ?_⟩
    have hm := TauCeti.sphereRotation_mulVec (b := sphereE2) (y := p) hp
    rw [coe_so3_smul_sphere]
    ext i; exact congrFun hm i

/-- **`SO(3, ℝ)` acts transitively on the unit sphere `S²`.** -/
theorem exists_so3_smul_eq (p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ u : specialOrthogonalGroup (Fin 3) ℝ, u • p = q := by
  obtain ⟨u₁, hu₁⟩ := exists_so3_smul_sphereE2_eq p
  obtain ⟨u₂, hu₂⟩ := exists_so3_smul_sphereE2_eq q
  refine ⟨u₂ * u₁⁻¹, ?_⟩
  rw [mul_smul, ← hu₁, inv_smul_smul, hu₂]

private def embedSO2Mat (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then A 0 0
    else if i = 0 ∧ j = 1 then A 0 1
    else if i = 1 ∧ j = 0 then A 1 0
    else if i = 1 ∧ j = 1 then A 1 1
    else if i = 2 ∧ j = 2 then 1
    else 0

@[simp] private lemma embedSO2Mat_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 3) :
    embedSO2Mat A i j =
      if i = 0 ∧ j = 0 then A 0 0
      else if i = 0 ∧ j = 1 then A 0 1
      else if i = 1 ∧ j = 0 then A 1 0
      else if i = 1 ∧ j = 1 then A 1 1
      else if i = 2 ∧ j = 2 then 1
      else 0 :=
  (rfl)

/-- Embedding of `SO(2, ℝ)` into the upper-left `2 × 2` block of `SO(3, ℝ)`. -/
noncomputable def embedSO2 :
    Matrix.specialOrthogonalGroup (Fin 2) ℝ →* specialOrthogonalGroup (Fin 3) ℝ where
  toFun A := ⟨embedSO2Mat A.1, by
    have hA := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp A.2
    have hsq : A.1 0 0 * A.1 0 0 + A.1 0 1 * A.1 0 1 = 1 := by simpa [sq] using hA.2.2
    have h10 : A.1 1 0 = -A.1 0 1 := neg_eq_iff_eq_neg.mp hA.2.1.symm
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, embedSO2Mat_apply,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_self,
          and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one,
          Matrix.one_apply, zero_ne_one, one_ne_zero]
      · rw [h10]; linear_combination hsq
      · rw [← hA.1, hA.2.1]; ring
      · rw [← hA.1, hA.2.1]; ring
      · rw [← hA.1]; linear_combination hsq
    · rw [Matrix.det_fin_three]; simp only [embedSO2Mat_apply, Fin.isValue, Fin.reduceEq, and_self,
        and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero, sub_zero, mul_one]
      rw [← hA.1, h10]; linear_combination hsq⟩
  map_one' := by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' A B := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

theorem embedSO2_injective : Function.Injective embedSO2 := fun _ _ h ↦ by
  apply Subtype.ext
  have h1 := congrArg (fun M : specialOrthogonalGroup (Fin 3) ℝ ↦
    (M : Matrix (Fin 3) (Fin 3) ℝ)) h
  ext i j; fin_cases i <;> fin_cases j
  · exact congrFun₂ h1 0 0
  · exact congrFun₂ h1 0 1
  · exact congrFun₂ h1 1 0
  · exact congrFun₂ h1 1 1

theorem toSO3_torusHom_eq_embedSO2 (z : Circle) :
    toSO3 (torusHom z) = embedSO2 (circleToSO2 (z ^ 2)⁻¹) := by
  apply Subtype.ext
  rw [coe_toSO3_torusHom]
  have hsq : (((z ^ 2 : Circle) : ℂ)) = (z : ℂ) ^ 2 := rfl
  have hre : (((z ^ 2)⁻¹ : Circle) : ℂ).re = ((z : ℂ) ^ 2).re := by
    rw [Circle.coe_inv_eq_conj, Complex.conj_re, hsq]
  have him : (((z ^ 2)⁻¹ : Circle) : ℂ).im = -((z : ℂ) ^ 2).im := by
    rw [Circle.coe_inv_eq_conj, Complex.conj_im, hsq]
  let w := circleToSO2 (z ^ 2)⁻¹
  change _ = embedSO2Mat (w : Matrix (Fin 2) (Fin 2) ℝ)
  have hc00 : (w : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = ((z : ℂ) ^ 2).re := by
    dsimp only [w]; rw [coe_circleToSO2]; exact hre
  have hc01 : (w : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = ((z : ℂ) ^ 2).im := by
    dsimp only [w]; rw [coe_circleToSO2]; simp only [Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; rw [him, neg_neg]
  have hc10 : (w : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -((z : ℂ) ^ 2).im := by
    dsimp only [w]; rw [coe_circleToSO2]; simp only [Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact him
  have hc11 : (w : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = ((z : ℂ) ^ 2).re := by
    dsimp only [w]; rw [coe_circleToSO2]; exact hre
  ext i j; fin_cases i <;> fin_cases j <;> simp [hc00, hc01, hc10, hc11]

theorem mem_stabilizer_sphereE2_iff {R : specialOrthogonalGroup (Fin 3) ℝ} :
    R • sphereE2 = sphereE2 ↔ R ∈ (embedSO2.comp circleToSO2.toMonoidHom).range := by
  constructor
  · intro hR
    have hcol : (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1 = Pi.single 2 1 := by
      have h := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ z.1.ofLp) hR
      simpa [coe_so3_smul_sphere] using h
    have hc0 : (R : Matrix (Fin 3) (Fin 3) ℝ) 0 2 = 0 := by
      have := congrFun hcol 0; simpa [Matrix.mulVec_single_one] using this
    have hc1 : (R : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = 0 := by
      have := congrFun hcol 1; simpa [Matrix.mulVec_single_one] using this
    have hc2 : (R : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 := by
      have := congrFun hcol 2; simpa [Matrix.mulVec_single_one] using this
    have hort := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp R.2.1
    have hr0 : (R : Matrix (Fin 3) (Fin 3) ℝ) 2 0 = 0 := by
      have h := congrFun₂ hort 2 0
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hc0, hc1, hc2] using h
    have hr1 : (R : Matrix (Fin 3) (Fin 3) ℝ) 2 1 = 0 := by
      have h := congrFun₂ hort 2 1
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hc0, hc1, hc2] using h
    have h00 : (R : Matrix (Fin 3) (Fin 3) ℝ) 0 0 ^ 2 +
        (R : Matrix (Fin 3) (Fin 3) ℝ) 1 0 ^ 2 = 1 := by
      have h := congrFun₂ hort 0 0
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hr0, sq] using h
    have h11 : (R : Matrix (Fin 3) (Fin 3) ℝ) 0 1 ^ 2 +
        (R : Matrix (Fin 3) (Fin 3) ℝ) 1 1 ^ 2 = 1 := by
      have h := congrFun₂ hort 1 1
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hr1, sq] using h
    have h01 : (R : Matrix (Fin 3) (Fin 3) ℝ) 0 0 * (R : Matrix (Fin 3) (Fin 3) ℝ) 0 1 +
        (R : Matrix (Fin 3) (Fin 3) ℝ) 1 0 * (R : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = 0 := by
      have h := congrFun₂ hort 0 1
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hr0, hr1] using h
    have hdet : (R : Matrix (Fin 3) (Fin 3) ℝ) 0 0 * (R : Matrix (Fin 3) (Fin 3) ℝ) 1 1 -
        (R : Matrix (Fin 3) (Fin 3) ℝ) 0 1 * (R : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 1 := by
      have h := (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2
      rw [Matrix.det_fin_three] at h
      simpa [hc0, hc1, hc2, hr0, hr1] using h
    let A : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
      ⟨Matrix.of ![![(R : Matrix (Fin 3) (Fin 3) ℝ) 0 0, (R : Matrix (Fin 3) (Fin 3) ℝ) 0 1],
        ![(R : Matrix (Fin 3) (Fin 3) ℝ) 1 0, (R : Matrix (Fin 3) (Fin 3) ℝ) 1 1]], by
        rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
        refine ⟨?_, ?_⟩
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
              Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Fin.isValue, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
              zero_ne_one, ↓reduceIte]
          · have h00' : (R : Matrix (Fin 3) (Fin 3) ℝ) 0 0 * (R : Matrix (Fin 3) (Fin 3) ℝ) 0 0 +
                (R : Matrix (Fin 3) (Fin 3) ℝ) 1 0 * (R : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 1 := by
              simpa [sq] using h00
            linarith
          · exact h01
          · simp; linear_combination h01
          · have h11' : (R : Matrix (Fin 3) (Fin 3) ℝ) 0 1 * (R : Matrix (Fin 3) (Fin 3) ℝ) 0 1 +
                (R : Matrix (Fin 3) (Fin 3) ℝ) 1 1 * (R : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = 1 := by
              simpa [sq] using h11
            linarith
        · rw [Matrix.det_fin_two]; exact hdet⟩
    refine ⟨circleToSO2.symm A, ?_⟩
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, circleToSO2.apply_symm_apply]
    apply Subtype.ext; ext i j
    change embedSO2Mat A.1 i j = (R : Matrix (Fin 3) (Fin 3) ℝ) i j
    fin_cases i <;> fin_cases j <;> simp [A, hc0, hc1, hc2, hr0, hr1]
  · rintro ⟨z, rfl⟩
    apply Subtype.ext; ext i; rw [coe_so3_smul_sphere]
    change (embedSO2Mat (circleToSO2 z : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      (sphereE2 : EuclideanSpace ℝ (Fin 3)).ofLp) i = (sphereE2 : EuclideanSpace ℝ (Fin 3)).ofLp i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]

theorem so3CyclicSubgroup_eq_range_embedSO2 (n : ℕ) [NeZero n] :
    so3CyclicSubgroup n =
      ((embedSO2.comp circleToSO2.toMonoidHom).comp
        (ZMod.toCircle (N := n)).toMonoidHom).range := by
  rw [so3CyclicSubgroup_def]
  ext R
  simp only [Subgroup.mem_map, MonoidHom.mem_range]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨j, rfl⟩ := (mem_cyclicSubgroup_iff (2 * n)).mp hg
    rw [toSO3_torusHom_eq_embedSO2]
    refine ⟨Multiplicative.ofAdd (-ZMod.castHom (dvd_mul_left n 2) (ZMod n) j), ?_⟩
    have hpow : ((ZMod.toCircle j : Circle) : ℂ) ^ 2 =
        (ZMod.toCircle (ZMod.castHom (dvd_mul_left n 2) (ZMod n) j) : ℂ) := by
      have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      conv_lhs => rw [← ZMod.natCast_zmod_val j, ZMod.toCircle_natCast]
      conv_rhs => rw [← ZMod.natCast_zmod_val j, map_natCast, ZMod.toCircle_natCast]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; field_simp
    have hinv : (((ZMod.toCircle j ^ 2)⁻¹ : Circle) : ℂ) =
        ((ZMod.toCircle (-ZMod.castHom (dvd_mul_left n 2) (ZMod n) j) : Circle) : ℂ) := by
      have hsq : ((ZMod.toCircle j ^ 2 : Circle) : ℂ) = (ZMod.toCircle j : ℂ) ^ 2 := rfl
      rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj, hsq, hpow]
    exact congrArg (fun c : Circle ↦ embedSO2 (circleToSO2 c)) (Subtype.ext hinv.symm)
  · rintro ⟨x, rfl⟩
    let j : ZMod n := -Multiplicative.toAdd x
    refine ⟨torusHom (ZMod.toCircle (j.val : ZMod (2 * n))), ?_, ?_⟩
    · exact (mem_cyclicSubgroup_iff (2 * n)).mpr ⟨(j.val : ZMod (2 * n)), rfl⟩
    · rw [toSO3_torusHom_eq_embedSO2]
      have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      have hpow : ((ZMod.toCircle (j.val : ZMod (2 * n)) : Circle) : ℂ) ^ 2 =
          (ZMod.toCircle j : ℂ) := by
        rw [ZMod.toCircle_natCast, ← ZMod.natCast_zmod_val j, ZMod.toCircle_natCast,
          ZMod.natCast_zmod_val, ← Complex.exp_nat_mul]
        congr 1; push_cast; field_simp
      have heq : (((ZMod.toCircle (j.val : ZMod (2 * n)) ^ 2)⁻¹ : Circle) : ℂ) =
          ((ZMod.toCircle (Multiplicative.toAdd x) : Circle) : ℂ) := by
        have hsq : ((ZMod.toCircle (j.val : ZMod (2 * n)) ^ 2 : Circle) : ℂ) =
            (ZMod.toCircle (j.val : ZMod (2 * n)) : ℂ) ^ 2 := rfl
        rw [Circle.coe_inv_eq_conj, hsq, hpow, show j = -Multiplicative.toAdd x from rfl,
          AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]
      exact congrArg (fun c : Circle ↦ embedSO2 (circleToSO2 c)) (Subtype.ext heq)

/-- A subgroup of `(embedSO2.comp circleToSO2.toMonoidHom).range` of order `n` equals
`so3CyclicSubgroup n`. -/
theorem eq_so3CyclicSubgroup_of_le_stabilizer_sphereE2
    (S : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)) [Finite S]
    (hS : S ≤ (embedSO2.comp circleToSO2.toMonoidHom).range) {n : ℕ} [NeZero n]
    (hn : Nat.card S = n) : S = so3CyclicSubgroup n := by
  let f : Circle →* specialOrthogonalGroup (Fin 3) ℝ := embedSO2.comp circleToSO2.toMonoidHom
  have hf_inj : Function.Injective f := embedSO2_injective.comp circleToSO2.injective
  let C : Subgroup Circle := S.comap f
  have hSC : S = C.map f := (Subgroup.map_comap_eq_self hS).symm
  have hfinC : Finite C := by
    let e : C ≃* S :=
      (Subgroup.equivMapOfInjective C f hf_inj).trans (MulEquiv.subgroupCongr hSC.symm)
    exact Finite.of_equiv _ e.symm.toEquiv
  have hcardC : Nat.card C = n := by
    let e : C ≃* S :=
      (Subgroup.equivMapOfInjective C f hf_inj).trans (MulEquiv.subgroupCongr hSC.symm)
    rw [Nat.card_congr e.toEquiv, hn]
  have hC := eq_range_toCircle_of_finite C hcardC
  rw [hSC, hC, so3CyclicSubgroup_eq_range_embedSO2]
  ext R
  simp only [Subgroup.mem_map, MonoidHom.mem_range, MonoidHom.comp_apply, f]
  constructor
  · rintro ⟨z, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨ZMod.toCircle (Multiplicative.toAdd x), ⟨x, rfl⟩, rfl⟩

/-- Any finite subgroup of `SO(3, ℝ)` fixing a pole on `S²` is `SO(3, ℝ)`-conjugate to
`so3CyclicSubgroup n` (`n = Nat.card S`). -/
theorem exists_conj_so3CyclicSubgroup_of_fixes_pole
    (S : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)) [Finite S]
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : ∀ R ∈ S, R • p = p) :
    ∃ (u : specialOrthogonalGroup (Fin 3) ℝ) (n : ℕ) (_ : NeZero n),
      n = Nat.card S ∧ S.map (MulAut.conj u).toMonoidHom = so3CyclicSubgroup n := by
  obtain ⟨u, hu⟩ := exists_so3_smul_eq p sphereE2
  let S' := S.map (MulAut.conj u).toMonoidHom
  have hS'_le : S' ≤ (embedSO2.comp circleToSO2.toMonoidHom).range := by
    rintro _ ⟨R, hRS, rfl⟩
    rw [← mem_stabilizer_sphereE2_iff]
    change (u * R * u⁻¹) • sphereE2 = sphereE2
    rw [mul_smul, mul_smul, ← hu, inv_smul_smul, hp R hRS, hu]
  have hfinS' : Finite S' := Finite.of_equiv S
    (Subgroup.equivMapOfInjective S _ (MulAut.conj u).injective).toEquiv
  let n : ℕ := Nat.card S
  have hn : NeZero n := ⟨Nat.card_pos.ne'⟩
  have hcardS' : Nat.card S' = n :=
    (Nat.card_congr (Subgroup.equivMapOfInjective S _ (MulAut.conj u).injective).toEquiv).symm
  exact ⟨u, n, hn, rfl, eq_so3CyclicSubgroup_of_le_stabilizer_sphereE2 S' hS'_le hcardS'⟩

end SphereAction

/-! ### 2. Pole Counting and Orbit-Stabilizer Diophantine Analysis -/

section PoleCounting

variable (H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)) [Finite H]

/-- Finite-orbit instance for any finite subgroup `H ≤ SO(3, ℝ)` acting on `S²`. -/
scoped instance instFiniteOrbitSO3 (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Finite (MulAction.orbit H v) :=
  Finite.of_surjective (fun g : H ↦ ⟨g • v, g, rfl⟩) fun ⟨_, g, rfl⟩ ↦ ⟨g, rfl⟩

/-- The finite set of poles on `S²` fixed by at least one nontrivial element of `H`. -/
noncomputable def poleSet : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  classical
  exact @Finset.biUnion H (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) _
    (@Finset.univ H (Fintype.ofFinite H)) fun h : H ↦
      if hh : h = 1 then ∅
      else
        let p := (exists_antipodal_fixed_of_ne_one (Subtype.coe_ne_coe.mpr hh)).choose
        {p, -p}

theorem mem_poleSet_iff {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    x ∈ poleSet H ↔ ∃ h : H, h ≠ 1 ∧ (h : specialOrthogonalGroup (Fin 3) ℝ) • x = x := by
  classical
  let _ := Fintype.ofFinite H
  dsimp only [poleSet]
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨h, _, hx⟩
    by_cases hh : h = 1
    · simp [hh] at hx
    · simp only [hh, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hx
      have hp := (exists_antipodal_fixed_of_ne_one (Subtype.coe_ne_coe.mpr hh)).choose_spec
      exact ⟨h, hh, (hp x).mpr hx⟩
  · rintro ⟨h, hh, hx⟩
    refine ⟨h, Finset.mem_univ _, ?_⟩
    simp only [hh, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
    have hp := (exists_antipodal_fixed_of_ne_one (Subtype.coe_ne_coe.mpr hh)).choose_spec
    exact (hp x).mp hx

theorem smul_mem_poleSet {h : H} {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : x ∈ poleSet H) : (h : specialOrthogonalGroup (Fin 3) ℝ) • x ∈ poleSet H := by
  obtain ⟨g, hg1, hgx⟩ := (mem_poleSet_iff H).mp hx
  refine (mem_poleSet_iff H).mpr ⟨h * g * h⁻¹, fun hcon ↦ hg1 ?_, ?_⟩
  · have := congrArg (fun t ↦ h⁻¹ * t * h) hcon; simpa [mul_assoc] using this
  · change (h.1 * g.1 * h.1⁻¹) • (h.1 • x) = h.1 • x
    rw [mul_smul, mul_smul, inv_smul_smul, hgx]

/-- `MulAction` of `H` on its finite pole set `poleSet H`. -/
noncomputable scoped instance mulActionHPoleSet : MulAction H (poleSet H) where
  smul h x := ⟨h.1 • x.1, smul_mem_poleSet H x.2⟩
  one_smul x := Subtype.ext (one_smul _ x.1)
  mul_smul h₁ h₂ x := Subtype.ext (mul_smul h₁.1 h₂.1 x.1)

/-- **Pole double counting formula**: for any finite subgroup `H ≤ SO(3, ℝ)` with `1 < |H|`,
`2 - 2 / |H| = ∑ᶠ ω, (1 - 1 / |Stab_H(ω.out)|)` over the `H`-orbits of poles. -/
theorem pole_double_counting (hH : 1 < Nat.card H) :
    (2 : ℚ) - 2 / (Nat.card H : ℚ) =
      ∑ᶠ ω : Quotient (MulAction.orbitRel H (poleSet H)),
        (1 - 1 / (Nat.card (MulAction.stabilizer H (ω.out :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : ℚ)) := by
  classical
  let _ := Fintype.ofFinite H
  let pairs : Finset (H × poleSet H) :=
    Finset.univ.filter fun p ↦ p.1 ≠ 1 ∧ p.1.1 • p.2.1 = p.2.1
  have hLHS : pairs.card = 2 * (Nat.card H - 1) := by
    have hfib : pairs.card = ∑ h ∈ Finset.univ.filter (fun h : H ↦ h ≠ 1),
        (Finset.univ.filter fun x : poleSet H ↦ h.1 • x.1 = x.1).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      simp only [Finset.card_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      by_cases hh : h = 1 <;> simp [hh]
    have h2 (h : H) (hh : h ∈ Finset.univ.filter (fun h : H ↦ h ≠ 1)) :
        (Finset.univ.filter fun x : poleSet H ↦ h.1 • x.1 = x.1).card = 2 := by
      have hh1 : h ≠ 1 := (Finset.mem_filter.mp hh).2
      obtain ⟨p, hp⟩ := exists_antipodal_fixed_of_ne_one (Subtype.coe_ne_coe.mpr hh1)
      have hp_mem : p ∈ poleSet H := (mem_poleSet_iff H).mpr ⟨h, hh1, (hp p).mpr (Or.inl rfl)⟩
      have hnp_mem : -p ∈ poleSet H := (mem_poleSet_iff H).mpr ⟨h, hh1, (hp (-p)).mpr (Or.inr rfl)⟩
      have heq : Finset.univ.filter (fun x : poleSet H ↦ h.1 • x.1 = x.1) =
          {⟨p, hp_mem⟩, ⟨-p, hnp_mem⟩} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hy
          rcases (hp y.1).mp hy with h1 | h2
          · left; exact Subtype.ext h1
          · right; exact Subtype.ext h2
        · rintro (rfl | rfl) <;> exact (hp _).mpr (by simp)
      rw [heq, Finset.card_pair (fun hsub ↦ sphere_ne_neg p (congrArg Subtype.val hsub))]
    have hcard_ne : (Finset.univ.filter (fun h : H ↦ h ≠ 1)).card = Nat.card H - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ (1 : H)), Finset.card_univ,
        Nat.card_eq_fintype_card]
    rw [hfib, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm, hcard_ne]
  have hRHS_pole : pairs.card = ∑ x : poleSet H,
      (Nat.card (MulAction.stabilizer H (x.1 :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) - 1) := by
    have hfib : pairs.card = ∑ x : poleSet H,
        (Finset.univ.filter fun h : H ↦ h ≠ 1 ∧ h.1 • x.1 = x.1).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_filter]
    rw [hfib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hstab : (Finset.univ.filter fun h : H ↦ h ≠ 1 ∧ h.1 • x.1 = x.1) =
        (Finset.univ.filter fun h : H ↦ h ∈ MulAction.stabilizer H x.1).erase 1 := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
    let _ := Fintype.ofFinite (MulAction.stabilizer H x.1)
    rw [hstab, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_mem _⟩),
      ← Fintype.card_subtype, Nat.card_eq_fintype_card]
  have hRHS_orbit : ∑ x : poleSet H,
      (Nat.card (MulAction.stabilizer H (x.1 :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) - 1) =
      ∑ ω : Quotient (MulAction.orbitRel H (poleSet H)),
        (Nat.card H / Nat.card (MulAction.stabilizer H (ω.out.1 :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) *
        (Nat.card (MulAction.stabilizer H (ω.out.1 :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) - 1) := by
    rw [← Finset.sum_fiberwise Finset.univ (Quotient.mk (MulAction.orbitRel H (poleSet H)))]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hstab_const : ∀ x ∈ Finset.univ.filter
        (fun x : poleSet H ↦ Quotient.mk (MulAction.orbitRel H (poleSet H)) x = ω),
        Nat.card (MulAction.stabilizer H x.1) = Nat.card (MulAction.stabilizer H ω.out.1) := by
      intro x hx
      have hrel : MulAction.orbitRel H (poleSet H) x ω.out :=
        Quotient.exact ((Finset.mem_filter.mp hx).2.trans (Quotient.out_eq ω).symm)
      obtain ⟨g, hg⟩ := hrel
      have hg' : g • ω.out.1 = x.1 := congrArg Subtype.val hg
      let e : MulAction.stabilizer H ω.out.1 ≃* MulAction.stabilizer H x.1 :=
        MulAction.stabilizerEquivStabilizer hg'.symm
      exact (Nat.card_congr e.toEquiv).symm
    have hsum_c : ∑ x ∈ Finset.univ.filter
        (fun x : poleSet H ↦ Quotient.mk (MulAction.orbitRel H (poleSet H)) x = ω),
        (Nat.card (MulAction.stabilizer H x.1) - 1) =
        (Finset.univ.filter
          (fun x : poleSet H ↦ Quotient.mk (MulAction.orbitRel H (poleSet H)) x = ω)).card *
        (Nat.card (MulAction.stabilizer H ω.out.1) - 1) := by
      rw [Finset.sum_congr rfl fun x hx ↦ congrArg (· - 1) (hstab_const x hx), Finset.sum_const,
        smul_eq_mul]
    rw [hsum_c]
    congr 1
    let _ := Fintype.ofFinite (MulAction.orbit H ω.out.1)
    have horb : (Finset.univ.filter
        (fun x : poleSet H ↦ Quotient.mk (MulAction.orbitRel H (poleSet H)) x = ω)).card =
        Fintype.card (MulAction.orbit H ω.out.1) := by
      let f : {x : poleSet H // Quotient.mk (MulAction.orbitRel H (poleSet H)) x = ω} ≃
          MulAction.orbit H ω.out.1 :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1, by
            have hrel : MulAction.orbitRel H (poleSet H) x ω.out :=
              Quotient.exact (hx.trans (Quotient.out_eq ω).symm)
            obtain ⟨g, hg⟩ := hrel
            exact ⟨g, congrArg Subtype.val hg⟩⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨⟨y, by
              obtain ⟨g, rfl⟩ := hy
              exact smul_mem_poleSet H ω.out.2⟩,
            by
              obtain ⟨g, hg⟩ := hy
              exact (Quotient.eq.mpr (⟨g, Subtype.ext hg⟩ :
                MulAction.orbitRel H (poleSet H) ⟨y, _⟩ ω.out)).trans (Quotient.out_eq ω)⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have hsub : (Finset.univ.filter
          (fun x : poleSet H ↦ Quotient.mk (MulAction.orbitRel H (poleSet H)) x = ω)).card =
          Fintype.card {x : poleSet H //
            Quotient.mk (MulAction.orbitRel H (poleSet H)) x = ω} := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
      rw [hsub, Fintype.card_congr f]
    rw [horb]
    have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H ω.out.1
    rw [← Nat.card_eq_fintype_card (α := H), ← Nat.card_eq_fintype_card
      (α := MulAction.stabilizer H ω.out.1)] at hmul
    exact Nat.eq_div_of_mul_eq_left Nat.card_pos.ne' hmul
  have hnat : 2 * (Nat.card H - 1) =
      ∑ ω : Quotient (MulAction.orbitRel H (poleSet H)),
        (Nat.card H / Nat.card (MulAction.stabilizer H (ω.out.1 :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) *
        (Nat.card (MulAction.stabilizer H (ω.out.1 :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) - 1) := by
    rw [← hLHS, hRHS_pole, hRHS_orbit]
  have hrat : ((2 * (Nat.card H - 1) : ℕ) : ℚ) =
      ∑ ω : Quotient (MulAction.orbitRel H (poleSet H)),
        ((Nat.card H / Nat.card (MulAction.stabilizer H (ω.out.1 :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : ℕ) : ℚ) *
        ((Nat.card (MulAction.stabilizer H (ω.out.1 :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) - 1 : ℕ) : ℚ) := by
    exact_mod_cast hnat
  have hHpos : (0 : ℚ) < (Nat.card H : ℚ) := Nat.cast_pos.mpr (by omega)
  have hLHS_q : ((2 * (Nat.card H - 1) : ℕ) : ℚ) / (Nat.card H : ℚ) =
      2 - 2 / (Nat.card H : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_ofNat, Nat.cast_one]
    field_simp
  have hRHS_q : (∑ ω : Quotient (MulAction.orbitRel H (poleSet H)),
      ((Nat.card H / Nat.card (MulAction.stabilizer H (ω.out.1 :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : ℕ) : ℚ) *
      ((Nat.card (MulAction.stabilizer H (ω.out.1 :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) - 1 : ℕ) : ℚ)) / (Nat.card H : ℚ) =
      ∑ ω : Quotient (MulAction.orbitRel H (poleSet H)),
        (1 - 1 / (Nat.card (MulAction.stabilizer H (ω.out.1 :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : ℚ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hd_pos : 0 < Nat.card (MulAction.stabilizer H ω.out.1) := Nat.card_pos
    have hd_dvd : Nat.card (MulAction.stabilizer H ω.out.1) ∣ Nat.card H :=
      Subgroup.card_subgroup_dvd_card (MulAction.stabilizer H ω.out.1)
    have hdiv : ((Nat.card H / Nat.card (MulAction.stabilizer H ω.out.1) : ℕ) : ℚ) =
        (Nat.card H : ℚ) / (Nat.card (MulAction.stabilizer H ω.out.1) : ℚ) :=
      Nat.cast_div hd_dvd (Nat.cast_ne_zero.mpr hd_pos.ne')
    have hd_q : (Nat.card (MulAction.stabilizer H ω.out.1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hd_pos.ne'
    rw [hdiv, Nat.cast_sub hd_pos, Nat.cast_one]
    field_simp
  rw [← hLHS_q, hrat, hRHS_q, finsum_eq_sum_of_fintype]

private lemma diophantine_triple {N : ℕ} (hN : 1 < N) {x y z : ℕ}
    (hx : 2 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hrec : (1 : ℚ) / x + 1 / y + 1 / z = 1 + 2 / (N : ℚ)) :
    (∃ m : ℕ, 2 ≤ m ∧ N = 2 * m ∧ z = m) ∨
    (N = 12 ∧ z = 3) ∨ (N = 24 ∧ z = 4) ∨ (N = 60 ∧ z = 5) := by
  have hN_ne : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hx_eq : x = 2 := by
    by_contra hne
    have h1 := one_div_le_one_div_of_le (by norm_num) (show (3 : ℚ) ≤ x by
      exact_mod_cast (by omega : 3 ≤ x))
    have h2 := one_div_le_one_div_of_le (by norm_num) (show (3 : ℚ) ≤ y by
      exact_mod_cast (by omega : 3 ≤ y))
    have h3 := one_div_le_one_div_of_le (by norm_num) (show (3 : ℚ) ≤ z by
      exact_mod_cast (by omega : 3 ≤ z))
    have : (0 : ℚ) < 2 / (N : ℚ) := by positivity
    linarith
  have hy_le3 : y ≤ 3 := by
    by_contra hgt
    have h1 : (1 : ℚ) / x = 1 / 2 := by rw [hx_eq]; norm_num
    have h2 := one_div_le_one_div_of_le (by norm_num) (show (4 : ℚ) ≤ y by
      exact_mod_cast (by omega : 4 ≤ y))
    have h3 := one_div_le_one_div_of_le (by norm_num) (show (4 : ℚ) ≤ z by
      exact_mod_cast (by omega : 4 ≤ z))
    have : (0 : ℚ) < 2 / (N : ℚ) := by positivity
    linarith
  rcases (by omega : y = 2 ∨ y = 3) with hy2 | hy3
  · left; refine ⟨z, by omega, ?_, rfl⟩
    have h1 : (1 : ℚ) / x = 1 / 2 := by rw [hx_eq]; norm_num
    have h2 : (1 : ℚ) / y = 1 / 2 := by rw [hy2]; norm_num
    have h3 : (1 : ℚ) / z = 2 / (N : ℚ) := by linarith
    have hz0 : (z : ℚ) ≠ 0 := by exact_mod_cast (by omega : z ≠ 0)
    rw [div_eq_div_iff hz0 hN_ne, one_mul] at h3
    exact_mod_cast h3
  · right
    have hz_lt6 : z < 6 := by
      by_contra hge
      have h1 : (1 : ℚ) / x = 1 / 2 := by rw [hx_eq]; norm_num
      have h2 : (1 : ℚ) / y = 1 / 3 := by rw [hy3]; norm_num
      have h3 := one_div_le_one_div_of_le (by norm_num) (show (6 : ℚ) ≤ z by
        exact_mod_cast (by omega : 6 ≤ z))
      have : (0 : ℚ) < 2 / (N : ℚ) := by positivity
      linarith
    have h1 : (1 : ℚ) / x = 1 / 2 := by rw [hx_eq]; norm_num
    have h2 : (1 : ℚ) / y = 1 / 3 := by rw [hy3]; norm_num
    rcases (by omega : z = 3 ∨ z = 4 ∨ z = 5) with hz3 | hz4 | hz5
    · left
      have h3 : (1 : ℚ) / z = 1 / 3 := by rw [hz3]; norm_num
      have hq : 2 / (N : ℚ) = 1 / 6 := by linarith
      rw [div_eq_div_iff hN_ne (by norm_num)] at hq
      exact ⟨by exact_mod_cast (by linarith : (N : ℚ) = 12), hz3⟩
    · right; left
      have h3 : (1 : ℚ) / z = 1 / 4 := by rw [hz4]; norm_num
      have hq : 2 / (N : ℚ) = 1 / 12 := by linarith
      rw [div_eq_div_iff hN_ne (by norm_num)] at hq
      exact ⟨by exact_mod_cast (by linarith : (N : ℚ) = 24), hz4⟩
    · right; right
      have h3 : (1 : ℚ) / z = 1 / 5 := by rw [hz5]; norm_num
      have hq : 2 / (N : ℚ) = 1 / 30 := by linarith
      rw [div_eq_div_iff hN_ne (by norm_num)] at hq
      exact ⟨by exact_mod_cast (by linarith : (N : ℚ) = 60), hz5⟩

/-- **Orbit-stabilizer Diophantine classification**: for any finite `H ≤ SO(3, ℝ)` with `1 < |H|`,
either `H` fixes a pole on `S²`, or `H` has no fixed pole on `S²` and admits an orbit `V` in one
of the four polyhedral regimes (`(2, m)`, `(4, 3)`, `(6, 4)`, `(12, 5)`). -/
theorem pole_orbit_diophantine (hH : 1 < Nat.card H) :
    (∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ h ∈ H, (h : specialOrthogonalGroup (Fin 3) ℝ) • p = p) ∨
    ((∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∃ h ∈ H, (h : specialOrthogonalGroup (Fin 3) ℝ) • p ≠ p) ∧
      ∃ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (∃ m : ℕ, 2 ≤ m ∧ Nat.card H = 2 * m ∧
          Nat.card (MulAction.orbit H v) = 2 ∧
          Nat.card (MulAction.stabilizer H v) = m) ∨
        (Nat.card H = 12 ∧ Nat.card (MulAction.orbit H v) = 4 ∧
          Nat.card (MulAction.stabilizer H v) = 3) ∨
        (Nat.card H = 24 ∧ Nat.card (MulAction.orbit H v) = 6 ∧
          Nat.card (MulAction.stabilizer H v) = 4) ∨
        (Nat.card H = 60 ∧ Nat.card (MulAction.orbit H v) = 12 ∧
          Nat.card (MulAction.stabilizer H v) = 5)) := by
  classical
  by_cases hfix : ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ h ∈ H, (h : specialOrthogonalGroup (Fin 3) ℝ) • p = p
  · exact Or.inl hfix
  · right
    push Not at hfix
    refine ⟨hfix, ?_⟩
    let _ := Fintype.ofFinite H
    let Ω := Quotient (MulAction.orbitRel H (poleSet H))
    let d : Ω → ℕ := fun ω ↦ Nat.card (MulAction.stabilizer H ω.out.1)
    have hdc : ∀ ω : Ω, 2 ≤ d ω := fun ω ↦ by
      obtain ⟨h, hh1, hhx⟩ := (mem_poleSet_iff H).mp ω.out.2
      have hsub : ({1, h} : Finset H).card = 2 := Finset.card_pair hh1.symm
      let _ := Fintype.ofFinite (MulAction.stabilizer H ω.out.1)
      have hle : ({1, h} : Finset H).card ≤
          (Finset.univ.filter fun x : H ↦ x ∈ MulAction.stabilizer H ω.out.1).card := by
        refine Finset.card_le_card fun x hx ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl
        · exact one_mem _
        · exact hhx
      have hcard_stab : (Finset.univ.filter fun x : H ↦
          x ∈ MulAction.stabilizer H ω.out.1).card =
          Fintype.card (MulAction.stabilizer H ω.out.1) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
      dsimp only [d]
      rw [Nat.card_eq_fintype_card]; omega
    have hd_lt : ∀ ω : Ω, d ω < Nat.card H := fun ω ↦ by
      have hd_dvd : d ω ∣ Nat.card H :=
        Subgroup.card_subgroup_dvd_card (MulAction.stabilizer H ω.out.1)
      have hd_le : d ω ≤ Nat.card H := Nat.le_of_dvd (by omega) hd_dvd
      refine lt_of_le_of_ne hd_le fun heq ↦ ?_
      have htop : MulAction.stabilizer H ω.out.1 = ⊤ := Subgroup.eq_top_of_card_eq _ heq
      obtain ⟨h, hh, hne⟩ := hfix ω.out.1
      exact hne (by
        have hmem : (⟨h, hh⟩ : H) ∈ MulAction.stabilizer H ω.out.1 := htop ▸ Subgroup.mem_top _
        exact hmem)
    have hsum_dc := pole_double_counting H hH
    rw [finsum_eq_sum_of_fintype] at hsum_dc
    change (2 : ℚ) - 2 / (Nat.card H : ℚ) = ∑ ω : Ω, (1 - 1 / (d ω : ℚ)) at hsum_dc
    have hdc_pos : ∀ ω : Ω, (0 : ℚ) < (d ω : ℚ) := fun ω ↦ by
      exact_mod_cast (by have := hdc ω; omega : 0 < d ω)
    have hH_ne : (Nat.card H : ℚ) ≠ 0 := by exact_mod_cast (by omega : Nat.card H ≠ 0)
    have hterm_ge : ∀ ω : Ω, (1 : ℚ) / 2 ≤ 1 - 1 / (d ω : ℚ) := fun ω ↦ by
      have : (2 : ℚ) ≤ (d ω : ℚ) := by exact_mod_cast hdc ω
      have : 1 / (d ω : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    have hterm_lt : ∀ ω : Ω, 1 - 1 / (d ω : ℚ) < 1 := fun ω ↦ by
      have : (0 : ℚ) < 1 / (d ω : ℚ) := one_div_pos.mpr (hdc_pos ω)
      linarith
    have hLHS_ge : (1 : ℚ) ≤ 2 - 2 / (Nat.card H : ℚ) := by
      have : (2 : ℚ) ≤ (Nat.card H : ℚ) := by exact_mod_cast hH
      have : 2 / (Nat.card H : ℚ) ≤ 1 := (div_le_one (by positivity)).mpr this
      linarith
    have hLHS_lt : (2 : ℚ) - 2 / (Nat.card H : ℚ) < 2 := by
      have : (0 : ℚ) < 2 / (Nat.card H : ℚ) := by positivity
      linarith
    have hcard_Omega_ge : 2 ≤ Fintype.card Ω := by
      by_contra hlt; push Not at hlt
      by_cases hne : Nonempty Ω
      · have hsum_lt : ∑ ω : Ω, (1 - 1 / (d ω : ℚ)) < 1 := by
          calc ∑ ω : Ω, (1 - 1 / (d ω : ℚ))
              < ∑ _ω : Ω, (1 : ℚ) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
                fun ω _ ↦ hterm_lt ω
            _ = (Fintype.card Ω : ℚ) := by simp
            _ ≤ 1 := by exact_mod_cast (by omega : Fintype.card Ω ≤ 1)
        linarith
      · rw [not_nonempty_iff] at hne
        have hsum0 : ∑ ω : Ω, (1 - 1 / (d ω : ℚ)) = 0 := Fintype.sum_empty _
        linarith
    have hcard_Omega_le : Fintype.card Ω ≤ 3 := by
      by_contra hlt; push Not at hlt
      have hsum_ge : (2 : ℚ) ≤ ∑ ω : Ω, (1 - 1 / (d ω : ℚ)) := by
        calc (2 : ℚ) = (4 : ℚ) * (1 / 2) := by norm_num
          _ ≤ (Fintype.card Ω : ℚ) * (1 / 2) := by
            have : (4 : ℚ) ≤ (Fintype.card Ω : ℚ) := by exact_mod_cast hlt
            nlinarith
          _ = ∑ _ω : Ω, ((1 : ℚ) / 2) := by simp [nsmul_eq_mul]
          _ ≤ ∑ ω : Ω, (1 - 1 / (d ω : ℚ)) := Finset.sum_le_sum fun ω _ ↦ hterm_ge ω
      linarith
    have hcard_Omega : Fintype.card Ω = 3 := by
      rcases Nat.eq_or_lt_of_le hcard_Omega_ge with h2 | h3
      · exfalso
        let e : Ω ≃ Fin 2 := Fintype.equivFinOfCardEq h2.symm
        let a := e.symm 0; let b := e.symm 1
        have hsum2 : ∑ ω : Ω, (1 - 1 / (d ω : ℚ)) =
            (1 - 1 / (d a : ℚ)) + (1 - 1 / (d b : ℚ)) := by
          rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]
        rw [hsum2] at hsum_dc
        have hrat2 : 1 / (d a : ℚ) + 1 / (d b : ℚ) = 2 / (Nat.card H : ℚ) := by linarith
        let _ := Fintype.ofFinite (MulAction.orbit H a.out.1)
        let _ := Fintype.ofFinite (MulAction.orbit H b.out.1)
        have ho_a := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H a.out.1
        have ho_b := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H b.out.1
        rw [← Nat.card_eq_fintype_card (α := H),
          ← Nat.card_eq_fintype_card (α := MulAction.stabilizer H a.out.1)] at ho_a
        rw [← Nat.card_eq_fintype_card (α := H),
          ← Nat.card_eq_fintype_card (α := MulAction.stabilizer H b.out.1)] at ho_b
        have hda_ne : (d a : ℚ) ≠ 0 := (hdc_pos a).ne'
        have hdb_ne : (d b : ℚ) ≠ 0 := (hdc_pos b).ne'
        have hda : (1 : ℚ) / (d a : ℚ) =
            (Fintype.card (MulAction.orbit H a.out.1) : ℚ) / (Nat.card H : ℚ) := by
          rw [div_eq_div_iff hda_ne hH_ne, one_mul]
          exact_mod_cast ho_a.symm
        have hdb : (1 : ℚ) / (d b : ℚ) =
            (Fintype.card (MulAction.orbit H b.out.1) : ℚ) / (Nat.card H : ℚ) := by
          rw [div_eq_div_iff hdb_ne hH_ne, one_mul]
          exact_mod_cast ho_b.symm
        rw [hda, hdb, ← add_div] at hrat2
        have hsum_orb : Fintype.card (MulAction.orbit H a.out.1) +
            Fintype.card (MulAction.orbit H b.out.1) = 2 := by
          have : ((Fintype.card (MulAction.orbit H a.out.1) +
              Fintype.card (MulAction.orbit H b.out.1) : ℕ) : ℚ) = 2 := by
            have := congrArg (· * (Nat.card H : ℚ)) hrat2
            field_simp [hH_ne] at this
            exact_mod_cast this
          exact_mod_cast this
        have ha_gt : 1 < Fintype.card (MulAction.orbit H a.out.1) := by
          have := hd_lt a; change _ * d a = _ at ho_a; nlinarith
        have hb_gt : 1 < Fintype.card (MulAction.orbit H b.out.1) := by
          have := hd_lt b; change _ * d b = _ at ho_b; nlinarith
        omega
      · omega
    let e : Fin 3 ≃ Ω := (Fintype.equivFinOfCardEq hcard_Omega).symm
    have hsum3 : ∑ ω : Ω, (1 - 1 / (d ω : ℚ)) =
        (1 - 1 / (d (e 0) : ℚ)) + (1 - 1 / (d (e 1) : ℚ)) + (1 - 1 / (d (e 2) : ℚ)) := by
      rw [← Equiv.sum_comp e, Fin.sum_univ_three]
    rw [hsum3] at hsum_dc
    have hrec : 1 / (d (e 0) : ℚ) + 1 / (d (e 1) : ℚ) + 1 / (d (e 2) : ℚ) =
        1 + 2 / (Nat.card H : ℚ) := by linarith
    have hsort : ∃ c : Ω, (∃ m : ℕ, 2 ≤ m ∧ Nat.card H = 2 * m ∧ d c = m) ∨
        (Nat.card H = 12 ∧ d c = 3) ∨ (Nat.card H = 24 ∧ d c = 4) ∨
        (Nat.card H = 60 ∧ d c = 5) := by
      let ω₀ := e 0; let ω₁ := e 1; let ω₂ := e 2
      rcases le_total (d ω₀) (d ω₁) with h01 | h10
      · rcases le_total (d ω₁) (d ω₂) with h12 | h21
        · exact ⟨ω₂, diophantine_triple hH (hdc ω₀) h01 h12 hrec⟩
        · rcases le_total (d ω₀) (d ω₂) with h02 | h20
          · exact ⟨ω₁, diophantine_triple hH (hdc ω₀) h02 h21 (by rw [← hrec]; ac_rfl)⟩
          · exact ⟨ω₁, diophantine_triple hH (hdc ω₂) h20 h01 (by rw [← hrec]; ac_rfl)⟩
      · rcases le_total (d ω₀) (d ω₂) with h02 | h20
        · exact ⟨ω₂, diophantine_triple hH (hdc ω₁) h10 h02 (by rw [← hrec]; ac_rfl)⟩
        · rcases le_total (d ω₁) (d ω₂) with h12 | h21
          · exact ⟨ω₀, diophantine_triple hH (hdc ω₁) h12 h20 (by rw [← hrec]; ac_rfl)⟩
          · exact ⟨ω₀, diophantine_triple hH (hdc ω₂) h21 h10 (by rw [← hrec]; ac_rfl)⟩
    obtain ⟨c, hc⟩ := hsort
    let v := c.out.1
    refine ⟨v, ?_⟩
    let _ := Fintype.ofFinite (MulAction.orbit H v)
    have ho := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H v
    rw [← Nat.card_eq_fintype_card (α := MulAction.orbit H v),
      ← Nat.card_eq_fintype_card (α := H),
      ← Nat.card_eq_fintype_card (α := MulAction.stabilizer H v)] at ho
    have ho' : Nat.card (MulAction.orbit H v) * d c = Nat.card H := ho
    rcases hc with ⟨m, hm, hHm, hdc'⟩ | ⟨h12, hdc'⟩ | ⟨h24, hdc'⟩ | ⟨h60, hdc'⟩
    · left
      have ho'' := ho'; rw [hdc', hHm] at ho''
      exact ⟨m, hm, hHm, Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) ho'', hdc'⟩
    · right; left
      have ho'' := ho'; rw [hdc', h12] at ho''
      exact ⟨h12, Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 3) ho'', hdc'⟩
    · right; right; left
      have ho'' := ho'; rw [hdc', h24] at ho''
      exact ⟨h24, Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 4) ho'', hdc'⟩
    · right; right; right
      have ho'' := ho'; rw [hdc', h60] at ho''
      exact ⟨h60, Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 5) ho'', hdc'⟩

end PoleCounting

/-! ### 3. Orbit Barycenter and Unique Orthonormal Frame Determination -/

section BarycenterAndFrames

/-- If a finite subgroup `H ≤ SO(3, ℝ)` has no fixed point on `S²`, then every `H`-orbit on `S²`
has sum (barycenter) equal to `0` in `ℝ³`. -/
theorem orbit_sum_eq_zero_of_no_fixed_pole
    (H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)) [Finite H]
    (hfix : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ h ∈ H, (h : specialOrthogonalGroup (Fin 3) ℝ) • p ≠ p)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    let _ := Fintype.ofFinite (MulAction.orbit H v)
    ∑ x ∈ (Finset.univ : Finset (MulAction.orbit H v)),
      ((x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) = 0 := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite (MulAction.orbit H v)
  let b : EuclideanSpace ℝ (Fin 3) :=
    ∑ h : H, ((h.1 • v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3))
  have hb_inv : ∀ g : H,
      WithLp.toLp 2 ((g.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ b.ofLp) = b := fun g ↦ by
    have hlin : ∀ (s : Finset H) (f : H → EuclideanSpace ℝ (Fin 3)),
        WithLp.toLp 2 ((g.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (∑ x ∈ s, f x).ofLp) =
          ∑ x ∈ s, WithLp.toLp 2 ((g.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (f x).ofLp) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hsum : (f a + ∑ x ∈ s, f x).ofLp = (f a).ofLp + (∑ x ∈ s, f x).ofLp := rfl
        rw [hsum, Matrix.mulVec_add]
        have hadd : WithLp.toLp 2 ((g.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (f a).ofLp +
            (g.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (∑ x ∈ s, f x).ofLp) =
            WithLp.toLp 2 ((g.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (f a).ofLp) +
            WithLp.toLp 2 ((g.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (∑ x ∈ s, f x).ofLp) := rfl
        rw [hadd, ih]
    rw [hlin]
    have hmul : ∀ h : H,
        WithLp.toLp 2 ((g.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          ((h.1 • v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
            EuclideanSpace ℝ (Fin 3)).ofLp) =
          (((g * h).1 • v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
            EuclideanSpace ℝ (Fin 3)) := fun h ↦ by
      rw [← coe_so3_smul_sphere, Subgroup.coe_mul, mul_smul]
    simp_rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ ↦ rfl
  have hb0 : b = 0 := by
    by_contra hne
    let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨‖b‖⁻¹ • b, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩
    obtain ⟨g, hg, hgn⟩ := hfix p
    apply hgn
    apply Subtype.ext
    rw [coe_so3_smul_sphere]
    have hinv := hb_inv ⟨g, hg⟩
    ext i
    have hi := congrFun (congrArg WithLp.ofLp hinv) i
    change ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (‖b‖⁻¹ • b.ofLp)) i = (‖b‖⁻¹ • b.ofLp) i
    rw [Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ b.ofLp) i = b.ofLp i from hi]
  have hsum_fiber : b = Nat.card (MulAction.stabilizer H v) •
      ∑ x ∈ (Finset.univ : Finset (MulAction.orbit H v)),
        ((x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) := by
    let f : H → MulAction.orbit H v := fun h ↦ ⟨h.1 • v, h, rfl⟩
    have hfib := Finset.sum_fiberwise (Finset.univ : Finset H) f
      (fun h ↦ ((h.1 • v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)))
    have hcard_f : ∀ x : MulAction.orbit H v,
        (Finset.univ.filter fun h : H ↦ f h = x).card =
          Nat.card (MulAction.stabilizer H v) := fun ⟨x, g, hg⟩ ↦ by
      let e : {h : H // f h = ⟨x, g, hg⟩} ≃ MulAction.stabilizer H v :=
        { toFun := fun ⟨h, hh⟩ ↦ ⟨g⁻¹ * h, by
            change (g⁻¹ * h) • v = v
            have h' : h • v = x := congrArg (fun y : MulAction.orbit H v ↦ y.1) hh
            have hg' : g • v = x := hg
            rw [mul_smul, h', ← hg', inv_smul_smul]⟩
          invFun := fun ⟨s, hs⟩ ↦ ⟨g * s, Subtype.ext (by
            change (g * s) • v = x
            have hg' : g • v = x := hg
            have hs' : s • v = v := hs
            rw [mul_smul, hs', hg'])⟩
          left_inv := fun ⟨h, _⟩ ↦ Subtype.ext (by simp)
          right_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by simp) }
      have hsub : (Finset.univ.filter fun h : H ↦ f h = ⟨x, g, hg⟩).card =
          Fintype.card {h : H // f h = ⟨x, g, hg⟩} := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
      rw [hsub, Fintype.card_congr e, Nat.card_eq_fintype_card]
    dsimp only [b]
    rw [← hfib]
    have hterm : ∀ x : MulAction.orbit H v,
        ∑ h ∈ Finset.univ.filter (fun h : H ↦ f h = x),
          ((h.1 • v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
            EuclideanSpace ℝ (Fin 3)) =
          Nat.card (MulAction.stabilizer H v) •
            ((x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
              EuclideanSpace ℝ (Fin 3)) := fun x ↦ by
      rw [Finset.sum_congr rfl fun h hh ↦ by
          have h1 := (Finset.mem_filter.mp hh).2
          exact congrArg (fun y : MulAction.orbit H v ↦ (y.1 : EuclideanSpace ℝ (Fin 3))) h1,
        Finset.sum_const, hcard_f x]
    simp_rw [hterm, ← Finset.smul_sum]
  rw [hsum_fiber, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero] at hb0
  exact hb0.resolve_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

private noncomputable def frameSecond (a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Fin 3 → ℝ :=
  let w := b.1 - ⟪a.1, b.1⟫_ℝ • a.1
  ‖w‖⁻¹ • w.ofLp

private lemma frameSecond_orthonormal {a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hab : ⟪a.1, b.1⟫_ℝ ^ 2 < 1) :
    let e0 := a.1.ofLp
    let e1 := frameSecond a b
    e0 ⬝ᵥ e0 = 1 ∧ e1 ⬝ᵥ e1 = 1 ∧ e0 ⬝ᵥ e1 = 0 := by
  let w : EuclideanSpace ℝ (Fin 3) := b.1 - ⟪a.1, b.1⟫_ℝ • a.1
  have ha1 : ‖a.1‖ = 1 := mem_sphere_zero_iff_norm.mp a.2
  have hb1 : ‖b.1‖ = 1 := mem_sphere_zero_iff_norm.mp b.2
  have ha_dot : a.1.ofLp ⬝ᵥ a.1.ofLp = 1 := by
    rw [EuclideanSpace.dotProduct_ofLp_self, ha1, one_pow]
  have haw : ⟪a.1, w⟫_ℝ = 0 := by
    simp [w, inner_sub_right, inner_smul_right, ha1]
  have hw_sq : ‖w‖ ^ 2 = 1 - ⟪a.1, b.1⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, ha1, hb1, real_inner_comm b.1 a.1]
    ring
  have hw0 : ‖w‖ ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hw_sq; linarith
  refine ⟨ha_dot, ?_, ?_⟩
  · change (‖w‖⁻¹ • w.ofLp) ⬝ᵥ (‖w‖⁻¹ • w.ofLp) = 1
    rw [dotProduct_smul, smul_dotProduct, EuclideanSpace.dotProduct_ofLp_self,
      smul_eq_mul, smul_eq_mul]
    field_simp
  · change a.1.ofLp ⬝ᵥ (‖w‖⁻¹ • w.ofLp) = 0
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm,
      show w.ofLp ⬝ᵥ a.1.ofLp = ⟪a.1, w⟫_ℝ by
        simpa using (EuclideanSpace.inner_eq_star_dotProduct a.1 w).symm, haw, mul_zero]

private lemma frameSecond_lin {a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hab : ⟪a.1, b.1⟫_ℝ ^ 2 < 1) :
    b.1.ofLp = ⟪a.1, b.1⟫_ℝ • a.1.ofLp +
      Real.sqrt (1 - ⟪a.1, b.1⟫_ℝ ^ 2) • frameSecond a b := by
  let w : EuclideanSpace ℝ (Fin 3) := b.1 - ⟪a.1, b.1⟫_ℝ • a.1
  have ha1 : ‖a.1‖ = 1 := mem_sphere_zero_iff_norm.mp a.2
  have hb1 : ‖b.1‖ = 1 := mem_sphere_zero_iff_norm.mp b.2
  have hw_sq : ‖w‖ ^ 2 = 1 - ⟪a.1, b.1⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, ha1, hb1, real_inner_comm b.1 a.1]
    ring
  have hw_norm : ‖w‖ = Real.sqrt (1 - ⟪a.1, b.1⟫_ℝ ^ 2) := by
    rw [← hw_sq, Real.sqrt_sq (norm_nonneg _)]
  have hw0 : ‖w‖ ≠ 0 := by rw [hw_norm]; exact (Real.sqrt_pos.mpr (by linarith)).ne'
  change b.1.ofLp = ⟪a.1, b.1⟫_ℝ • a.1.ofLp +
    Real.sqrt (1 - ⟪a.1, b.1⟫_ℝ ^ 2) • (‖w‖⁻¹ • w.ofLp)
  rw [← hw_norm, smul_smul, mul_inv_cancel₀ hw0, one_smul]
  ext i; simp [w]

/-- Given two pairs of non-collinear unit vectors `(v₀, v₁)` and `(u₀, u₁)` with equal inner
products, there exists `g ∈ SO(3, ℝ)` sending `v₀ ↦ u₀` and `v₁ ↦ u₁`. -/
theorem exists_so3_map_pair
    {v₀ v₁ u₀ u₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hdot : ⟪v₀.1, v₁.1⟫_ℝ = ⟪u₀.1, u₁.1⟫_ℝ) (hlt : ⟪v₀.1, v₁.1⟫_ℝ ^ 2 < 1) :
    ∃ g : specialOrthogonalGroup (Fin 3) ℝ, g • v₀ = u₀ ∧ g • v₁ = u₁ := by
  have hlt' : ⟪u₀.1, u₁.1⟫_ℝ ^ 2 < 1 := hdot ▸ hlt
  let Fv : specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame v₀.1.ofLp (frameSecond v₀ v₁),
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr (frameSecond_orthonormal hlt)⟩
  let Fu : specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u₀.1.ofLp (frameSecond u₀ u₁),
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr (frameSecond_orthonormal hlt')⟩
  have hFv0 : (Fv : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 0 1 = v₀.1.ofLp := by
    rw [Matrix.mulVec_single_one]; exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero _ _
  have hFv1 : (Fv : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 1 1 = frameSecond v₀ v₁ := by
    rw [Matrix.mulVec_single_one]; exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_one _ _
  have hFu0 : (Fu : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 0 1 = u₀.1.ofLp := by
    rw [Matrix.mulVec_single_one]; exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero _ _
  have hFu1 : (Fu : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 1 1 = frameSecond u₀ u₁ := by
    rw [Matrix.mulVec_single_one]; exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_one _ _
  have h0 : ((Fu * Fv⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v₀.1.ofLp = u₀.1.ofLp := by
    rw [← hFv0, mulVec_mulVec, Submonoid.coe_mul, Matrix.mul_assoc, ← Submonoid.coe_mul,
      inv_mul_cancel, OneMemClass.coe_one, Matrix.mul_one, hFu0]
  have h1 : ((Fu * Fv⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) *ᵥ frameSecond v₀ v₁ = frameSecond u₀ u₁ := by
    rw [← hFv1, mulVec_mulVec, Submonoid.coe_mul, Matrix.mul_assoc, ← Submonoid.coe_mul,
      inv_mul_cancel, OneMemClass.coe_one, Matrix.mul_one, hFu1]
  refine ⟨Fu * Fv⁻¹, Subtype.ext (by ext i; simpa [coe_so3_smul_sphere] using congrFun h0 i), ?_⟩
  apply Subtype.ext; ext i
  have hv1 := frameSecond_lin hlt
  have hu1 := frameSecond_lin hlt'
  have hmul : ((Fu * Fv⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v₁.1.ofLp = u₁.1.ofLp := by
    rw [hv1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h0, h1, hdot, ← hu1]
  simpa [coe_so3_smul_sphere] using congrFun hmul i

/-- Two elements of `SO(3, ℝ)` agreeing on a pair of non-collinear unit vectors are equal. -/
theorem eq_of_smul_pair_eq
    {R₁ R₂ : specialOrthogonalGroup (Fin 3) ℝ}
    {u₀ u₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hlt : ⟪u₀.1, u₁.1⟫_ℝ ^ 2 < 1)
    (h0 : R₁ • u₀ = R₂ • u₀) (h1 : R₁ • u₁ = R₂ • u₁) : R₁ = R₂ := by
  let R := R₂⁻¹ * R₁
  suffices hR1 : R = 1 by
    have := congrArg (R₂ * ·) hR1; simpa [R, mul_assoc] using this
  have hfix0 : (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u₀.1.ofLp = u₀.1.ofLp := by
    have h := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ x.1.ofLp)
      (show R • u₀ = u₀ from by rw [mul_smul, h0, ← mul_smul, inv_mul_cancel, one_smul])
    simpa [coe_so3_smul_sphere] using h
  have hfix1 : (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u₁.1.ofLp = u₁.1.ofLp := by
    have h := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ x.1.ofLp)
      (show R • u₁ = u₁ from by rw [mul_smul, h1, ← mul_smul, inv_mul_cancel, one_smul])
    simpa [coe_so3_smul_sphere] using h
  let e1 := frameSecond u₀ u₁
  have hfix_e1 : (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ e1 = e1 := by
    have hu1 := frameSecond_lin hlt
    have hspos : Real.sqrt (1 - ⟪u₀.1, u₁.1⟫_ℝ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by linarith)).ne'
    have hlin : Real.sqrt (1 - ⟪u₀.1, u₁.1⟫_ℝ ^ 2) • ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ e1) =
        Real.sqrt (1 - ⟪u₀.1, u₁.1⟫_ℝ ^ 2) • e1 := by
      have hm := congrArg ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ·) hu1
      rw [hfix1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hfix0] at hm
      conv_lhs at hm => rw [hu1]
      exact add_left_cancel hm.symm
    exact smul_right_injective (Fin 3 → ℝ) hspos hlin
  let F := TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u₀.1.ofLp e1
  have hF_mem : F ∈ specialOrthogonalGroup (Fin 3) ℝ :=
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr (frameSecond_orthonormal hlt)
  have hRF : (R : Matrix (Fin 3) (Fin 3) ℝ) * F = F := by
    rw [← TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mulVec_mulVec R.2, hfix0, hfix_e1]
  have hdetF : F.det = 1 := hF_mem.2
  have hFinv := Matrix.mul_nonsing_inv F (by rw [hdetF]; exact isUnit_one)
  have hR_mat : (R : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    calc (R : Matrix (Fin 3) (Fin 3) ℝ)
        = (R : Matrix (Fin 3) (Fin 3) ℝ) * (F * F⁻¹) := by rw [hFinv, Matrix.mul_one]
      _ = ((R : Matrix (Fin 3) (Fin 3) ℝ) * F) * F⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = F * F⁻¹ := by rw [hRF]
      _ = 1 := hFinv
  exact Subtype.ext hR_mat

end BarycenterAndFrames

end TauCeti.SU2

end
