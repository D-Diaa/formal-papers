module

public import PaperLib.RepresentationTheory.SU2.FiniteSubgroups.PolyhedralCases

import PaperLib.Algebra.Quaternion.BinaryPolyhedral
import PaperLib.GroupTheory.SpecificGroups.Quaternion

/-!
# Icosahedral Case and Complete Classification of Finite Subgroups of $\mathrm{SO}(3, \mathbb{R})$

This module completes the conjugacy classification of finite subgroups of
`Matrix.specialOrthogonalGroup (Fin 3) ℝ`:

1. **Icosahedral case** (`TauCeti.SU2.so3_conj_icosahedral_of_twelve_orbit`):
   if $H \le \mathrm{SO}(3, \mathbb{R})$ has no fixed pole on $S^2$ and admits an orbit of
   size $12$ with stabilizer of order $5$ ($|H| = 60$), then $H$ is $\mathrm{SO}(3, \mathbb{R})$-
   conjugate to `TauCeti.SU2.so3IcosahedralSubgroup`.
2. **Complete classification** (`TauCeti.SU2.so3_finite_subgroup_classification`):
   every finite subgroup $H \le \mathrm{SO}(3, \mathbb{R})$ is $\mathrm{SO}(3, \mathbb{R})$-
   conjugate to `so3CyclicSubgroup n` ($n \ge 1$), `so3DihedralSubgroup m` ($m \ge 2$),
   `so3TetrahedralSubgroup`, `so3OctahedralSubgroup`, or `so3IcosahedralSubgroup`.

## Main declarations

* `TauCeti.SU2.so3_conj_icosahedral_of_twelve_orbit`
* `TauCeti.SU2.so3_finite_subgroup_classification`
-/

public section

open Matrix
open scoped Real InnerProductSpace Quaternion TauCeti.SU2

namespace TauCeti.SU2

/-! ### 1. Case D: Icosahedral Subgroup (`I`, `|H| = 60`) -/

section CaseIcosahedral

private noncomputable def phiGold : ℝ := (1 + Real.sqrt 5) / 2

private lemma phiGold_sq : phiGold ^ 2 = phiGold + 1 := by
  dsimp only [phiGold]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

private noncomputable def normIco : ℝ := Real.sqrt (1 + phiGold ^ 2)

private lemma normIco_pos : 0 < normIco :=
  Real.sqrt_pos.mpr (by positivity)

private lemma normIco_sq : normIco ^ 2 = 1 + phiGold ^ 2 :=
  Real.sq_sqrt (by positivity)

private noncomputable def icoVec (p : Fin 3 × Bool × Bool) : Fin 3 → ℝ :=
  let a : ℝ := if p.2.1 then 1 else -1
  let b : ℝ := if p.2.2 then phiGold else -phiGold
  match p.1 with
  | 0 => fun | 0 => 0 | 1 => a | 2 => b
  | 1 => fun | 0 => b | 1 => 0 | 2 => a
  | 2 => fun | 0 => a | 1 => b | 2 => 0

private noncomputable def icoUnit (p : Fin 3 × Bool × Bool) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨normIco⁻¹ • WithLp.toLp 2 (icoVec p), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr normIco_pos.le)]
    have hnorm : ‖WithLp.toLp 2 (icoVec p)‖ = normIco := by
      have hsq : ‖WithLp.toLp 2 (icoVec p)‖ ^ 2 = normIco ^ 2 := by
        rw [← EuclideanSpace.dotProduct_ofLp_self, normIco_sq]
        rcases p with ⟨k, b₁, b₂⟩
        fin_cases k <;> cases b₁ <;> cases b₂ <;> simp [icoVec, dotProduct, Fin.sum_univ_three] <;>
          ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq normIco_pos.le]
    rw [hnorm, inv_mul_cancel₀ normIco_pos.ne']⟩

private lemma sphere_inner_self (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ⟪(x : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.2, one_pow]

private lemma sphere_inner_neg_self (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ⟪(x : EuclideanSpace ℝ (Fin 3)), (-x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)⟫_ℝ =
      -1 := by
  change ⟪(x : EuclideanSpace ℝ (Fin 3)), -(x : EuclideanSpace ℝ (Fin 3))⟫_ℝ = -1
  rw [inner_neg_right, sphere_inner_self]

private lemma icoUnit_ofLp (p : Fin 3 × Bool × Bool) (k : Fin 3) :
    (icoUnit p : EuclideanSpace ℝ (Fin 3)).ofLp k = icoVec p k / normIco := by
  simp [icoUnit, div_eq_inv_mul]

private lemma smul_icoUnit_of_mulVec {R : specialOrthogonalGroup (Fin 3) ℝ}
    {p q : Fin 3 × Bool × Bool}
    (h : (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ icoVec p = icoVec q) :
    R • icoUnit p = icoUnit q := by
  apply Subtype.ext; ext m
  rw [coe_so3_smul_sphere, icoUnit_ofLp]
  change ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (normIco⁻¹ • icoVec p)) m = icoVec q m / normIco
  rw [Matrix.mulVec_smul, h, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]

private lemma icoUnit_neg (p : Fin 3 × Bool × Bool) :
    -icoUnit p = icoUnit (p.1, !p.2.1, !p.2.2) := by
  apply Subtype.ext; ext m
  rcases p with ⟨k, b₁, b₂⟩
  fin_cases k <;> cases b₁ <;> cases b₂ <;> fin_cases m <;> simp [icoUnit, icoVec]

private lemma icoUnit_ne_of_ne {p q : Fin 3 × Bool × Bool} (hpq : p ≠ q) :
    icoUnit p ≠ icoUnit q := by
  intro heq
  have h := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
    normIco • x.1.ofLp) heq
  have hs (r : Fin 3 × Bool × Bool) : normIco • (icoUnit r : EuclideanSpace ℝ (Fin 3)).ofLp =
      icoVec r := by
    change normIco • (normIco⁻¹ • icoVec r) = icoVec r
    rw [smul_smul, mul_inv_cancel₀ normIco_pos.ne', one_smul]
  rw [hs p, hs q] at h
  have hphi : 1 < phiGold := by
    dsimp only [phiGold]
    have : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  rcases p with ⟨i, b₁, b₂⟩; rcases q with ⟨j, c₁, c₂⟩
  fin_cases i <;> cases b₁ <;> cases b₂ <;> fin_cases j <;> cases c₁ <;> cases c₂ <;>
    first
      | exact absurd rfl hpq
      | (dsimp only [icoVec] at h0 h1 h2
         simp only [↓reduceIte, Bool.false_eq_true] at h0 h1 h2
         linarith)

private def icoAdj (p q : Fin 3 × Bool × Bool) : Bool :=
  match p.1, q.1 with
  | 0, 0 => p.2.2 == q.2.2 && p.2.1 != q.2.1
  | 1, 1 => p.2.2 == q.2.2 && p.2.1 != q.2.1
  | 2, 2 => p.2.2 == q.2.2 && p.2.1 != q.2.1
  | 0, 1 => p.2.2 == q.2.1
  | 1, 2 => p.2.2 == q.2.1
  | 2, 0 => p.2.2 == q.2.1
  | 1, 0 => p.2.1 == q.2.2
  | 2, 1 => p.2.1 == q.2.2
  | 0, 2 => p.2.1 == q.2.2

private lemma inner_icoUnit_eq_one_div_sqrt_five_iff (p q : Fin 3 × Bool × Bool) :
    ⟪(icoUnit p : EuclideanSpace ℝ (Fin 3)), (icoUnit q : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      1 / Real.sqrt 5 ↔ icoAdj p q = true := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi_pos : 0 < phiGold := by dsimp only [phiGold]; positivity
  have hs5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : (1 + phiGold ^ 2) = phiGold * Real.sqrt 5 := by
    dsimp only [phiGold]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  have h2 : (phiGold ^ 2 - 1) / (1 + phiGold ^ 2) = 1 / Real.sqrt 5 := by
    rw [h1, phiGold_sq, add_sub_cancel_right, div_mul_eq_div_div, div_self hphi_pos.ne']
  have h3 : phiGold / (1 + phiGold ^ 2) = 1 / Real.sqrt 5 := by
    rw [h1, div_mul_eq_div_div, div_self hphi_pos.ne']
  have hpos_rhs : (0 : ℝ) < 1 / Real.sqrt 5 := div_pos zero_lt_one hs5
  have h1_gt : 1 / Real.sqrt 5 < 1 := by
    rw [div_lt_one hs5]
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsame (b₁ b₂ c₁ c₂ : Bool) :
      ((if b₁ then (1 : ℝ) else -1) * (if c₁ then 1 else -1) +
        (if b₂ then phiGold else -phiGold) * (if c₂ then phiGold else -phiGold)) /
          (1 + phiGold ^ 2) = 1 / Real.sqrt 5 ↔ (b₂ == c₂ && b₁ != c₁) = true := by
    cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;>
      simp only [↓reduceIte, Bool.false_eq_true]
    · rw [show (-1 : ℝ) * -1 + -phiGold * -phiGold = 1 + phiGold ^ 2 by ring,
        div_self (by positivity)]
      exact ⟨fun h ↦ absurd h h1_gt.ne', fun h ↦ absurd h Bool.false_ne_true⟩
    · rw [show (-1 : ℝ) * -1 + -phiGold * phiGold = -(phiGold ^ 2 - 1) by ring, neg_div, h2]
      exact ⟨fun h ↦ by linarith, fun h ↦ absurd h Bool.false_ne_true⟩
    · rw [show (-1 : ℝ) * 1 + -phiGold * -phiGold = phiGold ^ 2 - 1 by ring, h2]
      exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    · rw [show (-1 : ℝ) * 1 + -phiGold * phiGold = -(1 + phiGold ^ 2) by ring, neg_div,
        div_self (by positivity)]
      exact ⟨fun h ↦ by linarith, fun h ↦ absurd h Bool.false_ne_true⟩
    · rw [show (-1 : ℝ) * -1 + phiGold * -phiGold = -(phiGold ^ 2 - 1) by ring, neg_div, h2]
      exact ⟨fun h ↦ by linarith, fun h ↦ absurd h Bool.false_ne_true⟩
    · rw [show (-1 : ℝ) * -1 + phiGold * phiGold = 1 + phiGold ^ 2 by ring,
        div_self (by positivity)]
      exact ⟨fun h ↦ absurd h h1_gt.ne', fun h ↦ absurd h Bool.false_ne_true⟩
    · rw [show (-1 : ℝ) * 1 + phiGold * -phiGold = -(1 + phiGold ^ 2) by ring, neg_div,
        div_self (by positivity)]
      exact ⟨fun h ↦ by linarith, fun h ↦ absurd h Bool.false_ne_true⟩
    · rw [show (-1 : ℝ) * 1 + phiGold * phiGold = phiGold ^ 2 - 1 by ring, h2]
      exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    · rw [show (1 : ℝ) * -1 + -phiGold * -phiGold = phiGold ^ 2 - 1 by ring, h2]
      exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    · rw [show (1 : ℝ) * -1 + -phiGold * phiGold = -(1 + phiGold ^ 2) by ring, neg_div,
        div_self (by positivity)]
      exact ⟨fun h ↦ by linarith, fun h ↦ absurd h Bool.false_ne_true⟩
    · rw [show (1 : ℝ) * 1 + -phiGold * -phiGold = 1 + phiGold ^ 2 by ring,
        div_self (by positivity)]
      exact ⟨fun h ↦ absurd h h1_gt.ne', fun h ↦ absurd h Bool.false_ne_true⟩
    · rw [show (1 : ℝ) * 1 + -phiGold * phiGold = -(phiGold ^ 2 - 1) by ring, neg_div, h2]
      exact ⟨fun h ↦ by linarith, fun h ↦ absurd h Bool.false_ne_true⟩
    · rw [show (1 : ℝ) * -1 + phiGold * -phiGold = -(1 + phiGold ^ 2) by ring, neg_div,
        div_self (by positivity)]
      exact ⟨fun h ↦ by linarith, fun h ↦ absurd h Bool.false_ne_true⟩
    · rw [show (1 : ℝ) * -1 + phiGold * phiGold = phiGold ^ 2 - 1 by ring, h2]
      exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    · rw [show (1 : ℝ) * 1 + phiGold * -phiGold = -(phiGold ^ 2 - 1) by ring, neg_div, h2]
      exact ⟨fun h ↦ by linarith, fun h ↦ absurd h Bool.false_ne_true⟩
    · rw [show (1 : ℝ) * 1 + phiGold * phiGold = 1 + phiGold ^ 2 by ring,
        div_self (by positivity)]
      exact ⟨fun h ↦ absurd h h1_gt.ne', fun h ↦ absurd h Bool.false_ne_true⟩
  have hdiff (u v : Bool) :
      ((if u then (1 : ℝ) else -1) * (if v then phiGold else -phiGold)) / (1 + phiGold ^ 2) =
        1 / Real.sqrt 5 ↔ (u == v) = true := by
    cases u <;> cases v <;> simp only [↓reduceIte, Bool.false_eq_true]
    · rw [show (-1 : ℝ) * -phiGold = phiGold by ring, h3]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    · rw [show (-1 : ℝ) * phiGold = -phiGold by ring, neg_div, h3]
      exact ⟨fun h ↦ by linarith, fun h ↦ absurd h Bool.false_ne_true⟩
    · rw [show (1 : ℝ) * -phiGold = -phiGold by ring, neg_div, h3]
      exact ⟨fun h ↦ by linarith, fun h ↦ absurd h Bool.false_ne_true⟩
    · rw [show (1 : ℝ) * phiGold = phiGold by ring, h3]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hbeq_comm (u v : Bool) : ((u == v) = true) ↔ ((v == u) = true) := by
    cases u <;> cases v <;> decide
  have hinner_val : ⟪(icoUnit p : EuclideanSpace ℝ (Fin 3)),
      (icoUnit q : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      (icoVec p ⬝ᵥ icoVec q) / (1 + phiGold ^ 2) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    simp only [icoUnit_ofLp]
    rw [dotProduct, Fin.sum_univ_three, ← normIco_sq]
    ring
  rw [hinner_val]
  rcases p with ⟨i, b₁, b₂⟩; rcases q with ⟨j, c₁, c₂⟩
  fin_cases i <;> fin_cases j <;>
    dsimp only [icoVec, icoAdj] <;>
    rw [dotProduct, Fin.sum_univ_three] <;>
    simp only [zero_mul, mul_zero, zero_add, add_zero]
  · exact hsame b₁ b₂ c₁ c₂
  · rw [mul_comm]; exact (hdiff c₁ b₂).trans (hbeq_comm _ _)
  · exact hdiff b₁ c₂
  · exact hdiff b₁ c₂
  · rw [add_comm]; exact hsame b₁ b₂ c₁ c₂
  · rw [mul_comm]; exact (hdiff c₁ b₂).trans (hbeq_comm _ _)
  · rw [mul_comm]; exact (hdiff c₁ b₂).trans (hbeq_comm _ _)
  · exact hdiff b₁ c₂
  · exact hsame b₁ b₂ c₁ c₂

private lemma toSO3_unitI_icoVec (p : Fin 3 × Bool × Bool) :
    ∃ q : Fin 3 × Bool × Bool,
      (toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitI) :
        Matrix (Fin 3) (Fin 3) ℝ) *ᵥ icoVec p = icoVec q := by
  have hi : ∀ x : Fin 3 → ℝ,
      (toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitI) :
        Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = ![-x 0, -x 1, x 2] := fun x ↦ by
    apply quatOfVec3_injective; rw [quatOfVec3_toSO3_mulVec]; ext <;> simp
  rcases p with ⟨k, b₁, b₂⟩
  fin_cases k
  · refine ⟨(0, !b₁, b₂), ?_⟩
    rw [hi]; cases b₁ <;> cases b₂ <;> ext m <;> fin_cases m <;> simp [icoVec]
  · refine ⟨(1, b₁, !b₂), ?_⟩
    rw [hi]; cases b₁ <;> cases b₂ <;> ext m <;> fin_cases m <;> simp [icoVec]
  · refine ⟨(2, !b₁, !b₂), ?_⟩
    rw [hi]; cases b₁ <;> cases b₂ <;> ext m <;> fin_cases m <;> simp [icoVec]

private lemma toSO3_unitJ_icoVec (p : Fin 3 × Bool × Bool) :
    ∃ q : Fin 3 × Bool × Bool,
      (toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ) :
        Matrix (Fin 3) (Fin 3) ℝ) *ᵥ icoVec p = icoVec q := by
  have hj : ∀ x : Fin 3 → ℝ,
      (toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ) :
        Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = ![-x 0, x 1, -x 2] := fun x ↦ by
    apply quatOfVec3_injective; rw [quatOfVec3_toSO3_mulVec]; ext <;> simp
  rcases p with ⟨k, b₁, b₂⟩
  fin_cases k
  · refine ⟨(0, b₁, !b₂), ?_⟩
    rw [hj]; cases b₁ <;> cases b₂ <;> ext m <;> fin_cases m <;> simp [icoVec]
  · refine ⟨(1, !b₁, !b₂), ?_⟩
    rw [hj]; cases b₁ <;> cases b₂ <;> ext m <;> fin_cases m <;> simp [icoVec]
  · refine ⟨(2, !b₁, b₂), ?_⟩
    rw [hj]; cases b₁ <;> cases b₂ <;> ext m <;> fin_cases m <;> simp [icoVec]

private lemma toSO3_tetGen_icoVec (p : Fin 3 × Bool × Bool) :
    ∃ q : Fin 3 × Bool × Bool,
      (toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup tetGen) :
        Matrix (Fin 3) (Fin 3) ℝ) *ᵥ icoVec p = icoVec q := by
  have htet : ∀ x : Fin 3 → ℝ,
      (toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup tetGen) :
        Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = ![x 1, x 2, x 0] := fun x ↦ by
    apply quatOfVec3_injective; rw [quatOfVec3_toSO3_mulVec]; ext <;> simp <;> ring
  rcases p with ⟨k, b₁, b₂⟩
  fin_cases k
  · refine ⟨(2, b₁, b₂), ?_⟩
    rw [htet]; cases b₁ <;> cases b₂ <;> ext m <;> fin_cases m <;> simp [icoVec]
  · refine ⟨(0, b₁, b₂), ?_⟩
    rw [htet]; cases b₁ <;> cases b₂ <;> ext m <;> fin_cases m <;> simp [icoVec]
  · refine ⟨(1, b₁, b₂), ?_⟩
    rw [htet]; cases b₁ <;> cases b₂ <;> ext m <;> fin_cases m <;> simp [icoVec]

private lemma toSO3_icosahedralGen_mulVec (x : Fin 3 → ℝ) :
    (toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.icosahedralGen) :
      Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x =
      ![-(phiGold / 2) * x 0 + (1 / 2) * x 1 - ((phiGold - 1) / 2) * x 2,
        -(1 / 2) * x 0 - ((phiGold - 1) / 2) * x 1 + (phiGold / 2) * x 2,
        ((phiGold - 1) / 2) * x 0 + (phiGold / 2) * x 1 + (1 / 2) * x 2] := by
  apply quatOfVec3_injective; rw [quatOfVec3_toSO3_mulVec]
  ext <;> simp [phiGold] <;> ring_nf <;> rw [Real.sq_sqrt (by norm_num)] <;> ring

private lemma toSO3_icosahedralGen_icoVec (p : Fin 3 × Bool × Bool) :
    ∃ q : Fin 3 × Bool × Bool,
      (toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.icosahedralGen) :
        Matrix (Fin 3) (Fin 3) ℝ) *ᵥ icoVec p = icoVec q := by
  have hneg : ∀ r : Fin 3 × Bool × Bool, -icoVec r = icoVec (r.1, !r.2.1, !r.2.2) :=
    fun ⟨k, b₁, b₂⟩ ↦ by
      fin_cases k <;> cases b₁ <;> cases b₂ <;> ext m <;> fin_cases m <;> simp [icoVec]
  have hpos (k : Fin 3) (b₁ : Bool) : ∃ q : Fin 3 × Bool × Bool,
      (toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.icosahedralGen) :
        Matrix (Fin 3) (Fin 3) ℝ) *ᵥ icoVec (k, b₁, true) = icoVec q := by
    fin_cases k <;> cases b₁
    · refine ⟨(2, false, true), ?_⟩
      rw [toSO3_icosahedralGen_mulVec]
      ext m; fin_cases m <;> simp [icoVec] <;> linarith [phiGold_sq]
    · refine ⟨(0, true, true), ?_⟩
      rw [toSO3_icosahedralGen_mulVec]
      ext m; fin_cases m <;> simp [icoVec] <;> linarith [phiGold_sq]
    · refine ⟨(2, false, false), ?_⟩
      rw [toSO3_icosahedralGen_mulVec]
      ext m; fin_cases m <;> simp [icoVec] <;> linarith [phiGold_sq]
    · refine ⟨(1, true, false), ?_⟩
      rw [toSO3_icosahedralGen_mulVec]
      ext m; fin_cases m <;> simp [icoVec] <;> linarith [phiGold_sq]
    · refine ⟨(1, true, true), ?_⟩
      rw [toSO3_icosahedralGen_mulVec]
      ext m; fin_cases m <;> simp [icoVec] <;> linarith [phiGold_sq]
    · refine ⟨(0, false, true), ?_⟩
      rw [toSO3_icosahedralGen_mulVec]
      ext m; fin_cases m <;> simp [icoVec] <;> linarith [phiGold_sq]
  rcases p with ⟨k, b₁, b₂⟩
  cases b₂
  · obtain ⟨q, hq⟩ := hpos k (!b₁)
    refine ⟨(q.1, !q.2.1, !q.2.2), ?_⟩
    rw [← show -icoVec (k, !b₁, true) = icoVec (k, b₁, false) from by
      simpa using hneg (k, !b₁, true), Matrix.mulVec_neg, hq, hneg]
  · exact hpos k b₁

private def icoSphereStabilizer : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) where
  carrier := {R | ∀ p : Fin 3 × Bool × Bool, R • icoUnit p ∈ Set.range icoUnit}
  one_mem' p := ⟨p, by simp⟩
  mul_mem' {R₁ R₂} h₁ h₂ p := by
    obtain ⟨q, hq⟩ := h₂ p; obtain ⟨r, hr⟩ := h₁ q
    exact ⟨r, by rw [mul_smul, ← hq, hr]⟩
  inv_mem' {R} h p := by
    let f : Fin 3 × Bool × Bool → Fin 3 × Bool × Bool := fun a ↦ (h a).choose
    have hf_inj : Function.Injective f := fun a₁ a₂ heq ↦ by
      have h₁ : icoUnit (f a₁) = R • icoUnit a₁ := (h a₁).choose_spec
      have h₂ : icoUnit (f a₂) = R • icoUnit a₂ := (h a₂).choose_spec
      rw [heq] at h₁
      by_contra hne
      have heq_u : icoUnit a₁ = icoUnit a₂ := by
        have := congrArg (R⁻¹ • ·) (h₁.symm.trans h₂)
        simpa [← mul_smul] using this
      exact icoUnit_ne_of_ne hne heq_u
    obtain ⟨a, ha⟩ := (Finite.injective_iff_bijective.mp hf_inj).2 p
    refine ⟨a, ?_⟩
    have ha' : icoUnit (f a) = R • icoUnit a := (h a).choose_spec
    rw [ha] at ha'
    rw [ha', inv_smul_smul]

private lemma so3IcosahedralSubgroup_le_icoSphereStabilizer :
    so3IcosahedralSubgroup ≤ icoSphereStabilizer := by
  let S : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) := icoSphereStabilizer
  have hmem_gen (q : unitary ℍ[ℝ])
      (hq : ∀ p : Fin 3 × Bool × Bool, ∃ r : Fin 3 × Bool × Bool,
        (toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup q) :
          Matrix (Fin 3) (Fin 3) ℝ) *ᵥ icoVec p = icoVec r) :
      toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup q) ∈ S := fun p ↦ by
    obtain ⟨r, hr⟩ := hq p
    exact ⟨r, (smul_icoUnit_of_mulVec hr).symm⟩
  have hT_le : ∀ t ∈ Quaternion.binaryTetrahedralSubgroup,
      toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup t) ∈ S := by
    intro t ht
    rw [binaryTetrahedralSubgroup_eq_closure_generators] at ht
    suffices hs : ∀ r ∈ Subgroup.closure {Quaternion.unitI, Quaternion.unitJ, tetGen},
        toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup r) ∈ S from hs t ht
    intro r hr
    induction hr using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · exact hmem_gen _ toSO3_unitI_icoVec
      · exact hmem_gen _ toSO3_unitJ_icoVec
      · exact hmem_gen _ toSO3_tetGen_icoVec
    | one => simp [map_one, one_mem]
    | mul a b _ _ iha ihb => simp only [map_mul]; exact mul_mem iha ihb
    | inv a _ iha => simp only [map_inv]; exact inv_mem iha
  have hG_le : toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.icosahedralGen) ∈ S :=
    hmem_gen _ toSO3_icosahedralGen_icoVec
  rw [so3IcosahedralSubgroup_def]
  rintro _ ⟨g, hg, rfl⟩
  rw [binaryIcosahedralSubgroup_def] at hg
  obtain ⟨q, hq, rfl⟩ := hg
  obtain ⟨t, ht, k, rfl⟩ := Quaternion.mem_binaryIcosahedralSubgroup_iff.mp hq
  rw [map_mul, map_mul, map_pow, map_pow]
  exact mul_mem (hT_le t ht) (pow_mem hG_le _)

private lemma finite_and_card_icoSphereStabilizer :
    Finite icoSphereStabilizer ∧ Nat.card icoSphereStabilizer ≤ 60 := by
  let f : icoSphereStabilizer →
      {p : (Fin 3 × Bool × Bool) × (Fin 3 × Bool × Bool) // icoAdj p.1 p.2 = true} :=
    fun R ↦ ⟨((R.2 (0, true, true)).choose, (R.2 (0, false, true)).choose), by
      have h0 : icoUnit (R.2 (0, true, true)).choose = R.1 • icoUnit (0, true, true) :=
        (R.2 (0, true, true)).choose_spec
      have h1 : icoUnit (R.2 (0, false, true)).choose = R.1 • icoUnit (0, false, true) :=
        (R.2 (0, false, true)).choose_spec
      rw [← inner_icoUnit_eq_one_div_sqrt_five_iff, h0, h1, inner_so3_smul_sphere,
        inner_icoUnit_eq_one_div_sqrt_five_iff]
      decide⟩
  have hinj : Function.Injective f := fun R₁ R₂ heq ↦ Subtype.ext
    (eq_of_smul_pair_eq (u₀ := icoUnit (0, true, true)) (u₁ := icoUnit (0, false, true))
      (by
        rw [show ⟪(icoUnit (0, true, true) : EuclideanSpace ℝ (Fin 3)),
            (icoUnit (0, false, true) : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 1 / Real.sqrt 5 from
          (inner_icoUnit_eq_one_div_sqrt_five_iff _ _).mpr (by decide),
          div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        norm_num)
      (by have hfst : (R₁.2 (0, true, true)).choose = (R₂.2 (0, true, true)).choose :=
            congrArg (fun p ↦ p.1.1) heq
          have a1 : icoUnit (R₁.2 (0, true, true)).choose = R₁.1 • icoUnit (0, true, true) :=
            (R₁.2 (0, true, true)).choose_spec
          have a2 : icoUnit (R₂.2 (0, true, true)).choose = R₂.1 • icoUnit (0, true, true) :=
            (R₂.2 (0, true, true)).choose_spec
          rw [hfst] at a1; exact a1.symm.trans a2)
      (by have hsnd : (R₁.2 (0, false, true)).choose = (R₂.2 (0, false, true)).choose :=
            congrArg (fun p ↦ p.1.2) heq
          have a1 : icoUnit (R₁.2 (0, false, true)).choose = R₁.1 • icoUnit (0, false, true) :=
            (R₁.2 (0, false, true)).choose_spec
          have a2 : icoUnit (R₂.2 (0, false, true)).choose = R₂.1 • icoUnit (0, false, true) :=
            (R₂.2 (0, false, true)).choose_spec
          rw [hsnd] at a1; exact a1.symm.trans a2))
  have hfin : Finite icoSphereStabilizer := Finite.of_injective f hinj
  refine ⟨hfin, ?_⟩
  have hP : Nat.card {p : (Fin 3 × Bool × Bool) × (Fin 3 × Bool × Bool) //
      icoAdj p.1 p.2 = true} = 60 := by
    rw [Nat.card_eq_fintype_card]; decide
  exact hP ▸ Nat.card_le_card_of_injective f hinj

private lemma so3IcosahedralSubgroup_eq_icoSphereStabilizer :
    so3IcosahedralSubgroup = icoSphereStabilizer := by
  obtain ⟨_, hcard⟩ := finite_and_card_icoSphereStabilizer
  exact Subgroup.eq_of_le_of_card_ge so3IcosahedralSubgroup_le_icoSphereStabilizer
    (by rw [natCard_so3IcosahedralSubgroup]; exact hcard)

private lemma natCard_stabilizer_icoSphereStabilizer :
    Nat.card (MulAction.stabilizer icoSphereStabilizer (icoUnit (0, true, true))) = 5 := by
  obtain ⟨hfin_ico, _⟩ := finite_and_card_icoSphereStabilizer
  let u₀ := icoUnit (0, true, true)
  let w₀' := icoUnit (0, false, true)
  let G_ico : icoSphereStabilizer :=
    ⟨toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.icosahedralGen),
      so3IcosahedralSubgroup_eq_icoSphereStabilizer ▸ (by
        rw [so3IcosahedralSubgroup_def]
        exact ⟨Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.icosahedralGen,
          by rw [binaryIcosahedralSubgroup_def]
             exact ⟨_, Quaternion.icosahedralGen_mem_binaryIcosahedralSubgroup, rfl⟩, rfl⟩)⟩
  have hGu : G_ico.1 • u₀ = u₀ := smul_icoUnit_of_mulVec (by
    rw [toSO3_icosahedralGen_mulVec]
    ext m; fin_cases m <;> simp [icoVec] <;> linarith [phiGold_sq])
  let g_stab : MulAction.stabilizer icoSphereStabilizer u₀ := ⟨G_ico, hGu⟩
  have hg5 : g_stab ^ 5 = 1 := by
    apply Subtype.ext; apply Subtype.ext
    change toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.icosahedralGen) ^ 5 = 1
    rw [← map_pow, ← map_pow, Quaternion.icosahedralGen_pow_five, map_one, map_one]
  have hg1 : g_stab ≠ 1 := fun h0 ↦ by
    have h1 : G_ico.1 = 1 := congrArg (Subtype.val ∘ Subtype.val) h0
    have h2 : G_ico.1 • w₀' = w₀' := by rw [h1, one_smul]
    have h3 : G_ico.1 • w₀' = icoUnit (2, false, true) := smul_icoUnit_of_mulVec (by
      rw [toSO3_icosahedralGen_mulVec]
      ext m; fin_cases m <;> simp [icoVec] <;> linarith [phiGold_sq])
    exact icoUnit_ne_of_ne (by decide) (h3.symm.trans h2)
  have hord5 : orderOf g_stab = 5 :=
    ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 5)
      (orderOf_eq_one_iff.not.mpr hg1)).mp (orderOf_dvd_of_pow_eq_one hg5)).symm
  have hge5 : 5 ≤ Nat.card (MulAction.stabilizer icoSphereStabilizer u₀) :=
    hord5 ▸ Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard g_stab)
  let f : MulAction.stabilizer icoSphereStabilizer u₀ →
      {q : Fin 3 × Bool × Bool // icoAdj (0, true, true) q = true} :=
    fun R ↦ ⟨(R.1.2 (0, false, true)).choose, by
      have h1 : icoUnit (R.1.2 (0, false, true)).choose = R.1.1 • w₀' :=
        (R.1.2 (0, false, true)).choose_spec
      rw [← inner_icoUnit_eq_one_div_sqrt_five_iff, h1]
      have hu : R.1.1 • u₀ = u₀ := R.2
      change ⟪(u₀ : EuclideanSpace ℝ (Fin 3)),
        ((R.1.1 • w₀' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3))⟫_ℝ = 1 / Real.sqrt 5
      calc ⟪(u₀ : EuclideanSpace ℝ (Fin 3)),
              ((R.1.1 • w₀' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
                EuclideanSpace ℝ (Fin 3))⟫_ℝ
          = ⟪((R.1.1 • u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
                EuclideanSpace ℝ (Fin 3)),
              ((R.1.1 • w₀' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
                EuclideanSpace ℝ (Fin 3))⟫_ℝ := by rw [hu]
        _ = ⟪(u₀ : EuclideanSpace ℝ (Fin 3)), (w₀' : EuclideanSpace ℝ (Fin 3))⟫_ℝ :=
          inner_so3_smul_sphere R.1.1 u₀ w₀'
        _ = 1 / Real.sqrt 5 := (inner_icoUnit_eq_one_div_sqrt_five_iff _ _).mpr (by decide)⟩
  have hinj : Function.Injective f := fun R₁ R₂ heq ↦ Subtype.ext (Subtype.ext
    (eq_of_smul_pair_eq (u₀ := u₀) (u₁ := w₀')
      (by
        rw [show ⟪(u₀ : EuclideanSpace ℝ (Fin 3)), (w₀' : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
            1 / Real.sqrt 5 from (inner_icoUnit_eq_one_div_sqrt_five_iff _ _).mpr (by decide),
          div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        norm_num)
      (R₁.2.trans R₂.2.symm)
      (by have hval : (R₁.1.2 (0, false, true)).choose = (R₂.1.2 (0, false, true)).choose :=
            congrArg Subtype.val heq
          have a1 : icoUnit (R₁.1.2 (0, false, true)).choose = R₁.1.1 • w₀' :=
            (R₁.1.2 (0, false, true)).choose_spec
          have a2 : icoUnit (R₂.1.2 (0, false, true)).choose = R₂.1.1 • w₀' :=
            (R₂.1.2 (0, false, true)).choose_spec
          rw [hval] at a1; exact a1.symm.trans a2)))
  have hP5 : Nat.card {q : Fin 3 × Bool × Bool // icoAdj (0, true, true) q = true} = 5 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hle5 : Nat.card (MulAction.stabilizer icoSphereStabilizer u₀) ≤ 5 :=
    hP5 ▸ Nat.card_le_card_of_injective f hinj
  exact le_antisymm hle5 hge5

private lemma no_four_pairwise_orth_sphere
    (v x₁ x₂ x₃ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (ho01 : ⟪(v : EuclideanSpace ℝ (Fin 3)), (x₁ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0)
    (ho02 : ⟪(v : EuclideanSpace ℝ (Fin 3)), (x₂ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0)
    (ho12 : ⟪(x₁ : EuclideanSpace ℝ (Fin 3)), (x₂ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0)
    (ho03 : ⟪(v : EuclideanSpace ℝ (Fin 3)), (x₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0)
    (ho13 : ⟪(x₁ : EuclideanSpace ℝ (Fin 3)), (x₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0)
    (ho23 : ⟪(x₂ : EuclideanSpace ℝ (Fin 3)), (x₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0) : False := by
  obtain ⟨g₀, hg₀0, hg₀1⟩ := exists_so3_map_pair (u₀ := octUnit (0, true))
    (u₁ := octUnit (1, true)) (by rw [ho01, inner_octUnit]; simp) (by rw [ho01]; norm_num)
  have hx2_e0 : ⟪(octUnit (0, true) : EuclideanSpace ℝ (Fin 3)),
      ((g₀ • x₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
    rw [← hg₀0, inner_so3_smul_sphere]; exact ho02
  have hx2_e1 : ⟪(octUnit (1, true) : EuclideanSpace ℝ (Fin 3)),
      ((g₀ • x₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
    rw [← hg₀1, inner_so3_smul_sphere]; exact ho12
  have hx3_e0 : ⟪(octUnit (0, true) : EuclideanSpace ℝ (Fin 3)),
      ((g₀ • x₃ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
    rw [← hg₀0, inner_so3_smul_sphere]; exact ho03
  have hx3_e1 : ⟪(octUnit (1, true) : EuclideanSpace ℝ (Fin 3)),
      ((g₀ • x₃ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
    rw [← hg₀1, inner_so3_smul_sphere]; exact ho13
  have hx3_x2 : ⟪((g₀ • x₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)),
      ((g₀ • x₃ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
    rw [inner_so3_smul_sphere]; exact ho23
  let z₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := g₀ • x₂
  let z₃ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := g₀ • x₃
  have hc20 : z₂.1.ofLp 0 = 0 := by
    simpa [z₂, coe_octUnit, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three] using hx2_e0
  have hc21 : z₂.1.ofLp 1 = 0 := by
    simpa [z₂, coe_octUnit, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three] using hx2_e1
  have hc30 : z₃.1.ofLp 0 = 0 := by
    simpa [z₃, coe_octUnit, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three] using hx3_e0
  have hc31 : z₃.1.ofLp 1 = 0 := by
    simpa [z₃, coe_octUnit, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three] using hx3_e1
  have h2_2 : z₂.1.ofLp 2 ^ 2 = 1 := by
    have hn := EuclideanSpace.dotProduct_ofLp_self z₂.1
    rw [mem_sphere_zero_iff_norm.mp z₂.2, one_pow] at hn
    simpa [dotProduct, Fin.sum_univ_three, hc20, hc21, sq] using hn
  have h3_2 : z₃.1.ofLp 2 ^ 2 = 1 := by
    have hn := EuclideanSpace.dotProduct_ofLp_self z₃.1
    rw [mem_sphere_zero_iff_norm.mp z₃.2, one_pow] at hn
    simpa [dotProduct, Fin.sum_univ_three, hc30, hc31, sq] using hn
  have h23 : z₂.1.ofLp 2 * z₃.1.ofLp 2 = 0 := by
    have h := hx3_x2
    change ⟪z₂.1, z₃.1⟫_ℝ = 0 at h
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, hc20, hc21, hc30, hc31] at h
    linarith
  rcases mul_eq_zero.mp h23 with hz | hz <;> [rw [hz] at h2_2; rw [hz] at h3_2] <;> norm_num at *

private lemma toSO3_torusHom_three_mod_five_mat :
    ((toSO3 (torusHom (ZMod.toCircle (1 : ZMod 5))) ^ 3 : specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![Real.cos (2 * π / 5), Real.sin (2 * π / 5), 0],
        ![-Real.sin (2 * π / 5), Real.cos (2 * π / 5), 0], ![0, 0, 1]] := by
  have hpow : toSO3 (torusHom (ZMod.toCircle (1 : ZMod 5))) ^ 3 =
      toSO3 (torusHom (ZMod.toCircle (3 : ZMod 5))) := by
    rw [← map_pow, ← map_pow]; congr 2
    rw [← AddChar.map_nsmul_eq_pow]; congr 1
  rw [hpow, coe_toSO3_torusHom]
  have h2 : ((ZMod.toCircle (3 : ZMod 5) : Circle) : ℂ) ^ 2 =
      Complex.exp ((2 * π / 5 : ℝ) * Complex.I) := by
    rw [show (3 : ZMod 5) = ((3 : ℕ) : ZMod 5) from rfl, ZMod.toCircle_natCast, sq,
      ← Complex.exp_add]
    refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨1, ?_⟩
    push_cast; ring
  rw [h2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma rot_z_sq_mat (θ : ℝ) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (hR : (R : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![Real.cos θ, Real.sin θ, 0], ![-Real.sin θ, Real.cos θ, 0], ![0, 0, 1]]) :
    ((R ^ 2 : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![Real.cos (2 * θ), Real.sin (2 * θ), 0],
        ![-Real.sin (2 * θ), Real.cos (2 * θ), 0], ![0, 0, 1]] := by
  rw [sq, Submonoid.coe_mul, hR]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, two_mul, Real.cos_add, Real.sin_add] <;> ring

private lemma rot_z_dot_sphere (θ : ℝ) (R : specialOrthogonalGroup (Fin 3) ℝ)
    (hR : (R : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![Real.cos θ, Real.sin θ, 0], ![-Real.sin θ, Real.cos θ, 0], ![0, 0, 1]])
    (y₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (c₀ : ℝ)
    (hy₀_2 : (y₀ : EuclideanSpace ℝ (Fin 3)).ofLp 2 = c₀) :
    ⟪(y₀ : EuclideanSpace ℝ (Fin 3)),
      ((R • y₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      c₀ ^ 2 + (1 - c₀ ^ 2) * Real.cos θ := by
  have hy₀_sq : y₀.1.ofLp 0 ^ 2 + y₀.1.ofLp 1 ^ 2 = 1 - c₀ ^ 2 := by
    have hn := EuclideanSpace.dotProduct_ofLp_self y₀.1
    rw [mem_sphere_zero_iff_norm.mp y₀.2, one_pow] at hn
    simp only [dotProduct, Fin.sum_univ_three, hy₀_2, ← sq] at hn
    linarith
  let zR : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := R • y₀
  have hzR : zR.1.ofLp = (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y₀.1.ofLp := by
    change (R • y₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).1.ofLp = _
    rw [coe_so3_smul_sphere]
  have hm0 : zR.1.ofLp 0 = Real.cos θ * y₀.1.ofLp 0 + Real.sin θ * y₀.1.ofLp 1 := by
    rw [hzR, hR]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hm1 : zR.1.ofLp 1 = -Real.sin θ * y₀.1.ofLp 0 + Real.cos θ * y₀.1.ofLp 1 := by
    rw [hzR, hR]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hm2 : zR.1.ofLp 2 = c₀ := by
    rw [hzR, hR]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hy₀_2]
  change ⟪y₀.1, zR.1⟫_ℝ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    hm0, hm1, hm2, hy₀_2]
  linear_combination (Real.cos θ) * hy₀_sq

private lemma pentagon_dot_eq_one_div_sqrt_five
    {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)} [Finite H]
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hStab : Nat.card (MulAction.stabilizer H v) = 5)
    (w₀ : MulAction.orbit H v) (hw₀1 : w₀.1 ≠ v)
    (hc₀_pos : 0 < ⟪(v : EuclideanSpace ℝ (Fin 3)), (w₀.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ)
    (hin_pm : ∀ x : MulAction.orbit H v, x.1 ≠ v → x.1 ≠ -v →
      ⟪(v : EuclideanSpace ℝ (Fin 3)), (x.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
        ⟪(v : EuclideanSpace ℝ (Fin 3)), (w₀.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ ∨
      ⟪(v : EuclideanSpace ℝ (Fin 3)), (x.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
        -⟪(v : EuclideanSpace ℝ (Fin 3)), (w₀.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ) :
    ⟪(v : EuclideanSpace ℝ (Fin 3)), (w₀.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      1 / Real.sqrt 5 := by
  let c₀ := ⟪(v : EuclideanSpace ℝ (Fin 3)), (w₀.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ
  change c₀ = 1 / Real.sqrt 5
  obtain ⟨u₀, hu₀⟩ := exists_so3_smul_eq v sphereE2
  let H₀ := H.map (MulAut.conj u₀).toMonoidHom
  have hfin₀ : Finite H₀ := so3_finite_map_conj u₀
  let S₀ : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) :=
    H₀ ⊓ (embedSO2.comp circleToSO2.toMonoidHom).range
  have hfinS₀ : Finite S₀ :=
    Finite.of_injective (Subgroup.inclusion inf_le_left) (Subgroup.inclusion_injective _)
  have hS₀_card : Nat.card S₀ = 5 := by
    let e₁ := so3StabilizerMapConjEquiv (H := H) u₀ v
    rw [hu₀] at e₁
    let e₂ : MulAction.stabilizer H₀ sphereE2 ≃* S₀ :=
      { toFun := fun h ↦ ⟨h.1.1, h.1.2, mem_stabilizer_sphereE2_iff.mp h.2⟩
        invFun := fun h ↦ ⟨⟨h.1, h.2.1⟩, mem_stabilizer_sphereE2_iff.mpr h.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    rw [← Nat.card_congr (e₁.trans e₂).toEquiv, hStab]
  have hS₀_eq : S₀ = so3CyclicSubgroup 5 :=
    eq_so3CyclicSubgroup_of_le_stabilizer_sphereE2 S₀ inf_le_right hS₀_card
  let r₁ : specialOrthogonalGroup (Fin 3) ℝ := toSO3 (torusHom (ZMod.toCircle (1 : ZMod 5)))
  have hr₁_mem : r₁ ∈ H₀ := by
    have hmem : r₁ ∈ so3CyclicSubgroup 5 := by
      rw [so3CyclicSubgroup_def]
      refine ⟨torusHom (ZMod.toCircle (1 : ZMod 5)), (mem_cyclicSubgroup_iff 10).mpr
        ⟨(2 : ZMod 10), ?_⟩, rfl⟩
      congr 1; apply Subtype.ext
      rw [show (2 : ZMod 10) = ((2 : ℕ) : ZMod 10) from rfl,
        show (1 : ZMod 5) = ((1 : ℕ) : ZMod 5) from rfl,
        ZMod.toCircle_natCast, ZMod.toCircle_natCast]
      congr 1; push_cast; ring
    rw [← hS₀_eq] at hmem; exact hmem.1
  let r₀ := r₁ ^ 3
  have hr₀_mem : r₀ ∈ H₀ := pow_mem hr₁_mem 3
  have hr₀_mat : (r₀ : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![Real.cos (2 * π / 5), Real.sin (2 * π / 5), 0],
        ![-Real.sin (2 * π / 5), Real.cos (2 * π / 5), 0], ![0, 0, 1]] :=
    toSO3_torusHom_three_mod_five_mat
  let y₀ := u₀ • w₀.1
  have hy₀_2 : (y₀ : EuclideanSpace ℝ (Fin 3)).ofLp 2 = c₀ := by
    have h := inner_so3_smul_sphere u₀ v w₀.1
    rw [hu₀] at h
    have h1 : ⟪(sphereE2 : EuclideanSpace ℝ (Fin 3)), (y₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
        (y₀ : EuclideanSpace ℝ (Fin 3)).ofLp 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
      simp [coe_sphereE2]
    exact h1.symm.trans h
  have hy₀_sq : (y₀ : EuclideanSpace ℝ (Fin 3)).ofLp 0 ^ 2 +
      (y₀ : EuclideanSpace ℝ (Fin 3)).ofLp 1 ^ 2 = 1 - c₀ ^ 2 := by
    have hn := EuclideanSpace.dotProduct_ofLp_self y₀.1
    rw [mem_sphere_zero_iff_norm.mp y₀.2, one_pow] at hn
    simp only [dotProduct, Fin.sum_univ_three, hy₀_2, ← sq] at hn
    linarith
  have hc₀_lt1 : c₀ < 1 := by
    by_contra hge
    have hc1 : c₀ ^ 2 ≥ 1 := by nlinarith
    have h00 : y₀.1.ofLp 0 = 0 := by nlinarith [sq_nonneg (y₀.1.ofLp 0), sq_nonneg (y₀.1.ofLp 1)]
    have h01 : y₀.1.ofLp 1 = 0 := by nlinarith [sq_nonneg (y₀.1.ofLp 0), sq_nonneg (y₀.1.ofLp 1)]
    have h02 : y₀.1.ofLp 2 = 1 := by nlinarith [hy₀_2]
    have hy_e2 : y₀ = sphereE2 := Subtype.ext (by ext m; fin_cases m <;> simp [h00, h01, h02])
    exact hw₀1 (by have := congrArg (u₀⁻¹ • ·) (hy_e2.trans hu₀.symm); simpa [y₀] using this)
  have hdot_r1 := rot_z_dot_sphere (2 * π / 5) r₀ hr₀_mat y₀ c₀ hy₀_2
  have hr₀2_mat : ((r₀ ^ 2 : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![Real.cos (4 * π / 5), Real.sin (4 * π / 5), 0],
        ![-Real.sin (4 * π / 5), Real.cos (4 * π / 5), 0], ![0, 0, 1]] := by
    rw [show (4 * π / 5 : ℝ) = 2 * (2 * π / 5) by ring]
    exact rot_z_sq_mat (2 * π / 5) r₀ hr₀_mat
  have hdot_r2 := rot_z_dot_sphere (4 * π / 5) (r₀ ^ 2) hr₀2_mat y₀ c₀ hy₀_2
  have hr1_ne : r₀ • y₀ ≠ y₀ ∧ r₀ • y₀ ≠ -y₀ := by
    have hc25 : Real.cos (2 * π / 5) = (Real.sqrt 5 - 1) / 4 := Quaternion.cos_two_pi_div_five
    have hlt1 : c₀ ^ 2 + (1 - c₀ ^ 2) * Real.cos (2 * π / 5) < 1 := by
      rw [hc25]
      have : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      nlinarith [sq_nonneg c₀]
    have hgt1 : -1 < c₀ ^ 2 + (1 - c₀ ^ 2) * Real.cos (2 * π / 5) := by
      rw [hc25]
      have : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      nlinarith [sq_nonneg c₀]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := hdot_r1; rw [h, sphere_inner_self] at h1; linarith
    · have h1 := hdot_r1; rw [h, sphere_inner_neg_self] at h1; linarith
  have hr2_ne : (r₀ ^ 2) • y₀ ≠ y₀ ∧ (r₀ ^ 2) • y₀ ≠ -y₀ := by
    have hc45 : Real.cos (4 * π / 5) = -(1 + Real.sqrt 5) / 4 := by
      rw [show 4 * π / 5 = π - π / 5 by ring, Real.cos_pi_sub, Real.cos_pi_div_five]; ring
    have hlt1 : c₀ ^ 2 + (1 - c₀ ^ 2) * Real.cos (4 * π / 5) < 1 := by
      rw [hc45]
      have : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      nlinarith [sq_nonneg c₀]
    have hgt1 : -1 < c₀ ^ 2 + (1 - c₀ ^ 2) * Real.cos (4 * π / 5) := by
      rw [hc45]
      have : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      nlinarith [sq_nonneg c₀]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := hdot_r2; rw [h, sphere_inner_self] at h1; linarith
    · have h1 := hdot_r2; rw [h, sphere_inner_neg_self] at h1; linarith
  have hin_pair (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (hz_orb : z ∈ MulAction.orbit H₀ y₀) (hz1 : z ≠ y₀) (hz2 : z ≠ -y₀) :
      ⟪(y₀ : EuclideanSpace ℝ (Fin 3)), (z : EuclideanSpace ℝ (Fin 3))⟫_ℝ = c₀ ∨
      ⟪(y₀ : EuclideanSpace ℝ (Fin 3)), (z : EuclideanSpace ℝ (Fin 3))⟫_ℝ = -c₀ := by
    obtain ⟨k₀, hk₀⟩ := w₀.2
    let w₀' : H₀ := ⟨MulAut.conj u₀ k₀, ⟨k₀.1, k₀.2, rfl⟩⟩
    have hw₀' : w₀'.1 • sphereE2 = y₀ := by
      change (u₀ * k₀.1 * u₀⁻¹) • sphereE2 = u₀ • w₀.1
      rw [← hu₀, mul_smul, mul_smul, inv_smul_smul, show k₀.1 • v = w₀.1 from hk₀]
    obtain ⟨h', hh'⟩ := hz_orb
    have hh'' : h'.1 • y₀ = z := hh'
    have hsm : (w₀'⁻¹ * h' * w₀').1 • (u₀ • v) ∈ MulAction.orbit H₀ (u₀ • v) :=
      ⟨w₀'⁻¹ * h' * w₀', rfl⟩
    obtain ⟨⟨q, hq⟩, hq_eq⟩ := (so3_conj_smul_mem_orbit (H := H) u₀ v
      (u₀⁻¹ • ((w₀'⁻¹ * h' * w₀').1 • (u₀ • v)))).mp (by rwa [smul_inv_smul])
    have hq_eq' : q • v = u₀⁻¹ • ((w₀'⁻¹ * h' * w₀').1 • sphereE2) := by
      rw [← hu₀]; exact hq_eq
    have huq : u₀ • (q • v) = (w₀'⁻¹ * h' * w₀').1 • sphereE2 := by
      have := congrArg (u₀ • ·) hq_eq'; rwa [smul_inv_smul] at this
    have hq1 : q • v ≠ v := fun heq ↦ hz1 (by
      have h1 : (w₀'⁻¹ * h' * w₀').1 • sphereE2 = sphereE2 := by rw [← huq, heq, hu₀]
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, mul_smul, hw₀',
        hh''] at h1
      have := congrArg (w₀'.1 • ·) h1; rwa [smul_inv_smul, hw₀'] at this)
    have hq2 : q • v ≠ -v := fun heq ↦ hz2 (by
      have h1 : (w₀'⁻¹ * h' * w₀').1 • sphereE2 = -sphereE2 := by
        rw [← huq, heq, so3_smul_neg_sphere, hu₀]
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, mul_smul, hw₀',
        hh''] at h1
      have := congrArg (w₀'.1 • ·) h1; rwa [smul_inv_smul, so3_smul_neg_sphere, hw₀'] at this)
    have hin_q : ⟪(y₀ : EuclideanSpace ℝ (Fin 3)), (z : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
        ⟪(v : EuclideanSpace ℝ (Fin 3)),
          ((q • v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
            EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
      have hs1 : (w₀'⁻¹ * h' * w₀').1 • sphereE2 = w₀'.1⁻¹ • z := by
        change (w₀'.1⁻¹ * h'.1 * w₀'.1) • sphereE2 = w₀'.1⁻¹ • z
        rw [mul_smul, mul_smul, hw₀', hh'']
      have h1 : ⟪(y₀ : EuclideanSpace ℝ (Fin 3)), (z : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
          ⟪(sphereE2 : EuclideanSpace ℝ (Fin 3)),
            (((w₀'⁻¹ * h' * w₀').1 • sphereE2 :
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
              EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
        rw [hs1, ← hw₀']
        exact inner_so3_smul_left w₀'.1 sphereE2 z
      have h2 : ⟪(sphereE2 : EuclideanSpace ℝ (Fin 3)),
            (((w₀'⁻¹ * h' * w₀').1 • sphereE2 :
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
              EuclideanSpace ℝ (Fin 3))⟫_ℝ =
          ⟪(v : EuclideanSpace ℝ (Fin 3)),
            ((q • v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
              EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
        rw [← huq, ← hu₀]
        exact inner_so3_smul_sphere u₀ v (q • v)
      exact h1.trans h2
    rw [hin_q]
    exact hin_pm ⟨q • v, ⟨q, hq⟩, rfl⟩ hq1 hq2
  have hr1_in := hin_pair (r₀ • y₀) ⟨⟨r₀, hr₀_mem⟩, rfl⟩ hr1_ne.1 hr1_ne.2
  have hr2_in := hin_pair ((r₀ ^ 2) • y₀) ⟨⟨r₀ ^ 2, pow_mem hr₀_mem 2⟩, rfl⟩ hr2_ne.1 hr2_ne.2
  have hlt_cos : Real.cos (4 * π / 5) < Real.cos (2 * π / 5) := by
    rw [Quaternion.cos_two_pi_div_five, show 4 * π / 5 = π - π / 5 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_five]
    have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have h1c_pos : 0 < 1 - c₀ ^ 2 := by nlinarith [hc₀_pos, hc₀_lt1]
  have hlt_dots : ⟪(y₀ : EuclideanSpace ℝ (Fin 3)),
      (((r₀ ^ 2) • y₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))⟫_ℝ <
      ⟪(y₀ : EuclideanSpace ℝ (Fin 3)),
        ((r₀ • y₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    rw [hdot_r1, hdot_r2]; nlinarith [hlt_cos, h1c_pos]
  have heq_r1 : c₀ ^ 2 + (1 - c₀ ^ 2) * Real.cos (2 * π / 5) = c₀ := by
    rw [← hdot_r1]
    rcases hr1_in with h | h
    · exact h
    · exfalso; rcases hr2_in with h2 | h2 <;> linarith
  rw [Quaternion.cos_two_pi_div_five] at heq_r1
  have hfact : (1 - c₀) * (c₀ - (1 + c₀) * (Real.sqrt 5 - 1) / 4) = 0 := by linarith
  have hc_eq' : c₀ = (1 + c₀) * (Real.sqrt 5 - 1) / 4 := by
    rcases mul_eq_zero.mp hfact with h | h <;> linarith
  have hc_lin : (5 - Real.sqrt 5) * c₀ = Real.sqrt 5 - 1 := by linarith
  have hs5 : (Real.sqrt 5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [eq_div_iff hs5]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

private lemma stabilizer_sub_icoSphereStabilizer
    {H' : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)} [Finite H']
    (hcard5 : Nat.card (MulAction.stabilizer H' (icoUnit (0, true, true))) = 5)
    (R : specialOrthogonalGroup (Fin 3) ℝ) (hR : R ∈ H')
    (hRu : R • icoUnit (0, true, true) = icoUnit (0, true, true)) :
    R ∈ icoSphereStabilizer := by
  obtain ⟨hfin_ico, _⟩ := finite_and_card_icoSphereStabilizer
  let u₀ := icoUnit (0, true, true)
  obtain ⟨u_e, hu_e⟩ := exists_so3_smul_eq u₀ sphereE2
  let S_H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) :=
    ((MulAction.stabilizer H' u₀).map (Subgroup.subtype H')).map (MulAut.conj u_e).toMonoidHom
  let S_I : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) :=
    ((MulAction.stabilizer icoSphereStabilizer u₀).map
      (Subgroup.subtype icoSphereStabilizer)).map (MulAut.conj u_e).toMonoidHom
  have hfinSH : Finite S_H := Finite.of_equiv (MulAction.stabilizer H' u₀)
    ((Subgroup.equivMapOfInjective _ _ (Subgroup.subtype_injective _)).trans
      (Subgroup.equivMapOfInjective _ _ (MulAut.conj u_e).injective)).toEquiv
  have hfinSI : Finite S_I := Finite.of_equiv (MulAction.stabilizer icoSphereStabilizer u₀)
    ((Subgroup.equivMapOfInjective _ _ (Subgroup.subtype_injective _)).trans
      (Subgroup.equivMapOfInjective _ _ (MulAut.conj u_e).injective)).toEquiv
  have hSH_card : Nat.card S_H = 5 := by
    let e2 : MulAction.stabilizer H' u₀ ≃* S_H :=
      (Subgroup.equivMapOfInjective _ _ (Subgroup.subtype_injective _)).trans
        (Subgroup.equivMapOfInjective _ _ (MulAut.conj u_e).injective)
    rw [← Nat.card_congr e2.toEquiv, hcard5]
  have hSI_card : Nat.card S_I = 5 := by
    let e2 : MulAction.stabilizer icoSphereStabilizer u₀ ≃* S_I :=
      (Subgroup.equivMapOfInjective _ _ (Subgroup.subtype_injective _)).trans
        (Subgroup.equivMapOfInjective _ _ (MulAut.conj u_e).injective)
    rw [← Nat.card_congr e2.toEquiv, natCard_stabilizer_icoSphereStabilizer]
  have hSH_le : S_H ≤ (embedSO2.comp circleToSO2.toMonoidHom).range := by
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rw [← mem_stabilizer_sphereE2_iff]
    change (u_e * s.1 * u_e⁻¹) • sphereE2 = sphereE2
    rw [mul_smul, mul_smul, ← hu_e, inv_smul_smul, show s.1 • u₀ = u₀ from hs, hu_e]
  have hSI_le : S_I ≤ (embedSO2.comp circleToSO2.toMonoidHom).range := by
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rw [← mem_stabilizer_sphereE2_iff]
    change (u_e * s.1 * u_e⁻¹) • sphereE2 = sphereE2
    rw [mul_smul, mul_smul, ← hu_e, inv_smul_smul, show s.1 • u₀ = u₀ from hs, hu_e]
  have hSH_eq : S_H = so3CyclicSubgroup 5 :=
    eq_so3CyclicSubgroup_of_le_stabilizer_sphereE2 S_H hSH_le hSH_card
  have hSI_eq : S_I = so3CyclicSubgroup 5 :=
    eq_so3CyclicSubgroup_of_le_stabilizer_sphereE2 S_I hSI_le hSI_card
  have hmem_H : MulAut.conj u_e R ∈ S_H := ⟨R, ⟨⟨R, hR⟩, hRu, rfl⟩, rfl⟩
  have hmem_I : MulAut.conj u_e R ∈ S_I := hSI_eq ▸ hSH_eq ▸ hmem_H
  obtain ⟨_, ⟨⟨s, hsI⟩, _, rfl⟩, hconj⟩ := hmem_I
  have heq : R = s := (MulAut.conj u_e).injective hconj.symm
  exact heq ▸ hsI

private lemma ico_pos_mem_range
    {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)}
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (w₀ : MulAction.orbit H v)
    (g : specialOrthogonalGroup (Fin 3) ℝ)
    (hg0 : g • v = icoUnit (0, true, true))
    (hg1 : g • w₀.1 = icoUnit (0, false, true))
    (hstab_sub : ∀ R : specialOrthogonalGroup (Fin 3) ℝ,
      R ∈ H.map (MulAut.conj g).toMonoidHom →
      R • icoUnit (0, true, true) = icoUnit (0, true, true) → R ∈ icoSphereStabilizer)
    (hS_trans : ∀ wy : MulAction.orbit H v,
      ⟪(v : EuclideanSpace ℝ (Fin 3)), (wy.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 1 / Real.sqrt 5 →
      ∃ h : MulAction.stabilizer H v, h.1.1 • w₀.1 = wy.1)
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hy_orb : y ∈ MulAction.orbit (H.map (MulAut.conj g).toMonoidHom) (icoUnit (0, true, true)))
    (hy_dot : ⟪(icoUnit (0, true, true) : EuclideanSpace ℝ (Fin 3)),
        (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 1 / Real.sqrt 5) :
    y ∈ Set.range icoUnit := by
  let H' := H.map (MulAut.conj g).toMonoidHom
  let u₀ := icoUnit (0, true, true)
  let w₀' := icoUnit (0, false, true)
  have hy_orb' : y ∈ MulAction.orbit H' (g • v) := by rwa [hg0]
  obtain ⟨⟨wy, hwy⟩, hgw'⟩ := (so3_conj_smul_mem_orbit g v (g⁻¹ • y)).mp (by rwa [smul_inv_smul])
  have h1 : wy • v = g⁻¹ • y := hgw'
  have hgw'' : g • (wy • v) = y := by
    have := congrArg (g • ·) h1; rwa [smul_inv_smul] at this
  have hvwy : ⟪(v : EuclideanSpace ℝ (Fin 3)),
      ((wy • v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))⟫_ℝ = 1 / Real.sqrt 5 := by
    rw [← hgw'', ← hg0, inner_so3_smul_sphere] at hy_dot; exact hy_dot
  obtain ⟨h, hh⟩ := hS_trans ⟨wy • v, ⟨wy, hwy⟩, rfl⟩ hvwy
  let k' : specialOrthogonalGroup (Fin 3) ℝ := MulAut.conj g h.1.1
  have hk'_mem : k' ∈ H' := ⟨h.1.1, h.1.2, rfl⟩
  have hk'u : k' • u₀ = u₀ := by
    change (g * h.1.1 * g⁻¹) • u₀ = u₀
    dsimp only [u₀]
    rw [← hg0, mul_smul, mul_smul, inv_smul_smul, show h.1.1 • v = v from h.2]
  have hk'w : k' • w₀' = y := by
    change (g * h.1.1 * g⁻¹) • w₀' = y
    dsimp only [w₀']
    rw [← hg1, mul_smul, mul_smul, inv_smul_smul, hh, hgw'']
  rw [← hk'w]
  exact hstab_sub k' hk'_mem hk'u (0, false, true)

private lemma orbit_twelve_not_all_orth
    {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)} [Finite H]
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hOrb : Nat.card (MulAction.orbit H v) = 12)
    (hneg_mem : -v ∈ MulAction.orbit H v)
    (hin_zero : ∀ x : MulAction.orbit H v, x.1 ≠ v → x.1 ≠ -v →
      ⟪(v : EuclideanSpace ℝ (Fin 3)), (x.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0) : False := by
  classical
  let _ := Fintype.ofFinite (MulAction.orbit H v)
  let v₀ : MulAction.orbit H v := ⟨v, MulAction.mem_orbit_self v⟩
  let nv₀ : MulAction.orbit H v := ⟨-v, hneg_mem⟩
  have hnv_ne : nv₀ ≠ v₀ := fun h0 ↦ sphere_ne_neg v (congrArg Subtype.val h0).symm
  let remFin : Finset (MulAction.orbit H v) := (Finset.univ.erase v₀).erase nv₀
  have hrem_card : remFin.card = 10 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase_of_ne_of_mem hnv_ne (Finset.mem_univ _)),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, hOrb]
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < remFin.card)
  have hw₁_ne : w₁.1 ≠ v ∧ w₁.1 ≠ -v :=
    ⟨fun h1 ↦ Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw₁) (Subtype.ext h1),
     fun h2 ↦ Finset.ne_of_mem_erase hw₁ (Subtype.ext h2)⟩
  have hall_orth : ∀ a b : MulAction.orbit H v, a.1 ≠ b.1 → a.1 ≠ -b.1 →
      ⟪(a.1 : EuclideanSpace ℝ (Fin 3)), (b.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
    intro a b hab hnab
    obtain ⟨ka, hka⟩ := a.2
    have hka' : ka.1 • v = a.1 := hka
    have hk_orb : ka.1⁻¹ • b.1 ∈ MulAction.orbit H v := by
      obtain ⟨kb, hkb⟩ := b.2
      have hkb' : kb.1 • v = b.1 := hkb
      exact ⟨ka⁻¹ * kb, by change (ka.1⁻¹ * kb.1) • v = ka.1⁻¹ • b.1; rw [mul_smul, hkb']⟩
    have hne1 : ka.1⁻¹ • b.1 ≠ v := fun heq ↦ hab (by
      have := congrArg (ka.1 • ·) heq; rw [smul_inv_smul, hka'] at this; exact this.symm)
    have hne2 : ka.1⁻¹ • b.1 ≠ -v := fun heq ↦ hnab (by
      have := congrArg (ka.1 • ·) heq
      rw [smul_inv_smul, so3_smul_neg_sphere, hka'] at this
      have h' := congrArg Neg.neg this
      rw [neg_neg] at h'; exact h'.symm)
    have hka_inv : v = ka.1⁻¹ • a.1 := by rw [← hka', inv_smul_smul]
    have hin : ⟪(v : EuclideanSpace ℝ (Fin 3)),
        ((ka.1⁻¹ • b.1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3))⟫_ℝ =
        ⟪(a.1 : EuclideanSpace ℝ (Fin 3)), (b.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
      nth_rw 1 [hka_inv]; exact inner_so3_smul_sphere ka.1⁻¹ a.1 b.1
    rw [← hin]
    exact hin_zero ⟨ka.1⁻¹ • b.1, hk_orb⟩ hne1 hne2
  let nx₁ : MulAction.orbit H v := ⟨-w₁.1, by
    obtain ⟨k, hk⟩ := w₁.2; obtain ⟨g, hg⟩ := hneg_mem
    have hk' : k.1 • v = w₁.1 := hk; have hg' : g.1 • v = -v := hg
    exact ⟨k * g, by change (k.1 * g.1) • v = -w₁.1
                     rw [mul_smul, hg', so3_smul_neg_sphere, hk']⟩⟩
  let S₂ := (remFin.erase w₁).erase nx₁
  have hS₂_card : S₂.card ≥ 8 := by
    dsimp only [S₂]
    have h1 : (remFin.erase w₁).card = 9 := by rw [Finset.card_erase_of_mem hw₁, hrem_card]
    by_cases hmem : nx₁ ∈ remFin.erase w₁
    · rw [Finset.card_erase_of_mem hmem, h1]
    · rw [Finset.erase_eq_of_notMem hmem, h1]; omega
  obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (by omega : 0 < S₂.card)
  have hx₂_rem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx₂)
  have hx₂_ne : x₂.1 ≠ v ∧ x₂.1 ≠ -v ∧ x₂.1 ≠ w₁.1 ∧ x₂.1 ≠ -w₁.1 :=
    ⟨fun h ↦ Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx₂_rem) (Subtype.ext h),
     fun h ↦ Finset.ne_of_mem_erase hx₂_rem (Subtype.ext h),
     fun h ↦ Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx₂) (Subtype.ext h),
     fun h ↦ Finset.ne_of_mem_erase hx₂ (Subtype.ext h)⟩
  let nx₂ : MulAction.orbit H v := ⟨-x₂.1, by
    obtain ⟨k, hk⟩ := x₂.2; obtain ⟨g, hg⟩ := hneg_mem
    have hk' : k.1 • v = x₂.1 := hk; have hg' : g.1 • v = -v := hg
    exact ⟨k * g, by change (k.1 * g.1) • v = -x₂.1
                     rw [mul_smul, hg', so3_smul_neg_sphere, hk']⟩⟩
  let S₃ := (S₂.erase x₂).erase nx₂
  have hS₃ : 0 < S₃.card := by
    dsimp only [S₃]
    have h1 : (S₂.erase x₂).card ≥ 7 := by rw [Finset.card_erase_of_mem hx₂]; omega
    by_cases hmem : nx₂ ∈ S₂.erase x₂
    · rw [Finset.card_erase_of_mem hmem]; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  obtain ⟨x₃, hx₃⟩ := Finset.card_pos.mp hS₃
  have hx₃_s2 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx₃)
  have hx₃_rem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx₃_s2)
  have hneg_symm {u w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
      (h : u ≠ -w) : w ≠ -u := fun hw ↦ h (by rw [hw, neg_neg])
  exact no_four_pairwise_orth_sphere v w₁.1 x₂.1 x₃.1
    (hall_orth v₀ w₁ hw₁_ne.1.symm (hneg_symm hw₁_ne.2))
    (hall_orth v₀ x₂ hx₂_ne.1.symm (hneg_symm hx₂_ne.2.1))
    (hall_orth w₁ x₂ hx₂_ne.2.2.1.symm (hneg_symm hx₂_ne.2.2.2))
    (hall_orth v₀ x₃ (fun h ↦ Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx₃_rem)
      (Subtype.ext h.symm)) (hneg_symm fun h ↦ Finset.ne_of_mem_erase hx₃_rem (Subtype.ext h)))
    (hall_orth w₁ x₃ (fun h ↦ Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx₃_s2)
      (Subtype.ext h.symm)) (hneg_symm fun h ↦ Finset.ne_of_mem_erase hx₃_s2 (Subtype.ext h)))
    (hall_orth x₂ x₃ (fun h ↦ Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx₃)
      (Subtype.ext h.symm)) (hneg_symm fun h ↦ Finset.ne_of_mem_erase hx₃ (Subtype.ext h)))

private lemma orbit_twelve_two_dots
    {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)} [Finite H]
    (hfix : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ h ∈ H, (h : specialOrthogonalGroup (Fin 3) ℝ) • p ≠ p)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hOrb : Nat.card (MulAction.orbit H v) = 12)
    (hStab : Nat.card (MulAction.stabilizer H v) = 5)
    (hneg_mem : -v ∈ MulAction.orbit H v) :
    ∃ (w₀ : MulAction.orbit H v),
      w₀.1 ≠ v ∧ w₀.1 ≠ -v ∧
      0 < ⟪(v : EuclideanSpace ℝ (Fin 3)), (w₀.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ ∧
      (∀ x : MulAction.orbit H v, x.1 ≠ v → x.1 ≠ -v →
        ⟪(v : EuclideanSpace ℝ (Fin 3)), (x.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
          ⟪(v : EuclideanSpace ℝ (Fin 3)), (w₀.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ ∨
        ⟪(v : EuclideanSpace ℝ (Fin 3)), (x.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
          -⟪(v : EuclideanSpace ℝ (Fin 3)), (w₀.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ) ∧
      (∀ x : MulAction.orbit H v,
        ⟪(v : EuclideanSpace ℝ (Fin 3)), (x.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
          ⟪(v : EuclideanSpace ℝ (Fin 3)), (w₀.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ →
        ∃ h : MulAction.stabilizer H v, h.1.1 • w₀.1 = x.1) := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite (MulAction.orbit H v)
  let _ := Fintype.ofFinite (MulAction.stabilizer H v)
  let v₀ : MulAction.orbit H v := ⟨v, MulAction.mem_orbit_self v⟩
  let nv₀ : MulAction.orbit H v := ⟨-v, hneg_mem⟩
  have hnv_ne : nv₀ ≠ v₀ := fun h0 ↦ sphere_ne_neg v (congrArg Subtype.val h0).symm
  let remFin : Finset (MulAction.orbit H v) := (Finset.univ.erase v₀).erase nv₀
  have hrem_card : remFin.card = 10 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase_of_ne_of_mem hnv_ne (Finset.mem_univ _)),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, hOrb]
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < remFin.card)
  have hw₁_ne : w₁.1 ≠ v ∧ w₁.1 ≠ -v :=
    ⟨fun h1 ↦ Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw₁) (Subtype.ext h1),
     fun h2 ↦ Finset.ne_of_mem_erase hw₁ (Subtype.ext h2)⟩
  let S_orb (w : MulAction.orbit H v) : Finset (MulAction.orbit H v) :=
    Finset.univ.filter fun x ↦ ∃ h : MulAction.stabilizer H v, h.1.1 • w.1 = x.1
  have hS_orb_card (w : MulAction.orbit H v) (hw : w.1 ≠ v ∧ w.1 ≠ -v) :
      (S_orb w).card = 5 := by
    let φ : MulAction.stabilizer H v → MulAction.orbit H v := fun h ↦
      ⟨h.1.1 • w.1, by
        obtain ⟨g, hg⟩ := w.2
        have hg' : g.1 • v = w.1 := hg
        exact ⟨h.1 * g, by change (h.1.1 * g.1) • v = h.1.1 • w.1; rw [mul_smul, hg']⟩⟩
    have hinj : Function.Injective φ := fun h₁ h₂ heq ↦ by
      have h12 : (h₁⁻¹ * h₂ : MulAction.stabilizer H v).1 • w.1 = w.1 := by
        have h' : h₁.1.1 • w.1 = h₂.1.1 • w.1 := congrArg Subtype.val heq
        change (h₁.1.1⁻¹ * h₂.1.1) • w.1 = w.1
        rw [mul_smul, ← h', inv_smul_smul]
      by_contra hne
      have hne1 : h₁⁻¹ * h₂ ≠ 1 := fun h0 ↦ hne (eq_of_inv_mul_eq_one h0)
      exact so3_stabilizer_ne_one_not_fixes_of_ne_pm hw.1 hw.2 hne1 h12
    have heq : S_orb w = Finset.univ.image φ := by
      ext x
      simp only [S_orb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨h, hh⟩ ↦ ⟨h, Subtype.ext hh⟩, fun ⟨h, hh⟩ ↦ ⟨h, congrArg Subtype.val hh⟩⟩
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hStab]
  have hS_sub (w : MulAction.orbit H v) (hw : w.1 ≠ v ∧ w.1 ≠ -v) : S_orb w ⊆ remFin := by
    intro x hx
    obtain ⟨h, hh⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_erase.mpr ⟨fun hnv ↦ hw.2 ?_, Finset.mem_erase.mpr ⟨fun hv ↦ hw.1 ?_,
      Finset.mem_univ _⟩⟩
    · have := congrArg (h.1.1⁻¹ • ·) (hh.trans (congrArg Subtype.val hnv))
      rwa [inv_smul_smul, so3_smul_neg_sphere, so3_stabilizer_inv_smul h] at this
    · have := congrArg (h.1.1⁻¹ • ·) (hh.trans (congrArg Subtype.val hv))
      rwa [inv_smul_smul, so3_stabilizer_inv_smul h] at this
  obtain ⟨w₂, hw₂⟩ : ∃ w₂ ∈ remFin, w₂ ∉ S_orb w₁ := by
    by_contra hall; push Not at hall
    have hle : remFin.card ≤ (S_orb w₁).card := Finset.card_le_card hall
    rw [hrem_card, hS_orb_card w₁ hw₁_ne] at hle; omega
  have hw₂_rem := hw₂.1
  have hw₂_not := hw₂.2
  have hw₂_ne : w₂.1 ≠ v ∧ w₂.1 ≠ -v :=
    ⟨fun h1 ↦ Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw₂_rem) (Subtype.ext h1),
     fun h2 ↦ Finset.ne_of_mem_erase hw₂_rem (Subtype.ext h2)⟩
  have hdisj : Disjoint (S_orb w₁) (S_orb w₂) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨h1, hh1⟩ := (Finset.mem_filter.mp hx1).2
    obtain ⟨h2, hh2⟩ := (Finset.mem_filter.mp hx2).2
    apply hw₂_not
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, h2⁻¹ * h1, ?_⟩
    change (h2.1.1⁻¹ * h1.1.1) • w₁.1 = w₂.1
    rw [mul_smul, hh1, ← hh2, inv_smul_smul]
  have hunion : S_orb w₁ ∪ S_orb w₂ = remFin := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset (hS_sub w₁ hw₁_ne) (hS_sub w₂ hw₂_ne))
    rw [Finset.card_union_of_disjoint hdisj, hS_orb_card w₁ hw₁_ne, hS_orb_card w₂ hw₂_ne,
      hrem_card]
  have hin_S (w x : MulAction.orbit H v) (hx : x ∈ S_orb w) :
      ⟪(v : EuclideanSpace ℝ (Fin 3)), (x.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      ⟪(v : EuclideanSpace ℝ (Fin 3)), (w.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    obtain ⟨h, hh⟩ := (Finset.mem_filter.mp hx).2
    have hv' : v = h.1.1 • v := h.2.symm
    nth_rw 1 [hv']
    rw [← hh, inner_so3_smul_sphere]
  let c₁ := ⟪(v : EuclideanSpace ℝ (Fin 3)), (w₁.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ
  let c₂ := ⟪(v : EuclideanSpace ℝ (Fin 3)), (w₂.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ
  have hc_sum : c₁ + c₂ = 0 := by
    have hsum := so3_inner_orbit_sum_zero hfix v
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀),
      ← Finset.add_sum_erase (Finset.univ.erase v₀) _
        (Finset.mem_erase.mpr ⟨hnv_ne, Finset.mem_univ _⟩)] at hsum
    change _ + (_ + ∑ x ∈ remFin, _) = 0 at hsum
    have hv0 : ⟪(v : EuclideanSpace ℝ (Fin 3)), (v₀.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 1 :=
      sphere_inner_self v
    have hnv0 : ⟪(v : EuclideanSpace ℝ (Fin 3)), (nv₀.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = -1 :=
      sphere_inner_neg_self v
    rw [← hunion, Finset.sum_union hdisj,
      Finset.sum_congr rfl (fun x hx ↦ hin_S w₁ x hx), Finset.sum_const,
      hS_orb_card w₁ hw₁_ne, nsmul_eq_mul,
      Finset.sum_congr rfl (fun x hx ↦ hin_S w₂ x hx), Finset.sum_const,
      hS_orb_card w₂ hw₂_ne, nsmul_eq_mul, hv0, hnv0] at hsum
    push_cast at hsum
    dsimp only [c₁, c₂]; linarith only [hsum]
  have hin_all : ∀ x : MulAction.orbit H v, x.1 ≠ v → x.1 ≠ -v →
      ⟪(v : EuclideanSpace ℝ (Fin 3)), (x.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = c₁ ∨
      ⟪(v : EuclideanSpace ℝ (Fin 3)), (x.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = c₂ := by
    intro x hx1 hx2
    have hx_rem : x ∈ remFin := Finset.mem_erase.mpr ⟨fun h ↦ hx2 (congrArg Subtype.val h),
      Finset.mem_erase.mpr ⟨fun h ↦ hx1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
    rw [← hunion, Finset.mem_union] at hx_rem
    rcases hx_rem with hx | hx
    · left; exact hin_S w₁ x hx
    · right; exact hin_S w₂ x hx
  have hc1_ne0 : c₁ ≠ 0 := fun hc0 ↦ by
    have hc20 : c₂ = 0 := by linarith
    exact orbit_twelve_not_all_orth hOrb hneg_mem fun x hx1 hx2 ↦ by
      rcases hin_all x hx1 hx2 with h | h <;> linarith
  by_cases hc1_pos : 0 < c₁
  · refine ⟨w₁, hw₁_ne.1, hw₁_ne.2, hc1_pos, fun x hx1 hx2 ↦ ?_, fun x hx ↦ ?_⟩
    · rcases hin_all x hx1 hx2 with h | h
      · left; exact h
      · right; change _ = -c₁; linarith
    · have hx1 : x.1 ≠ v := fun h ↦ by
        rw [h, sphere_inner_self] at hx
        have : ⟪(v : EuclideanSpace ℝ (Fin 3)), (w₁.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 1 :=
          hx.symm
        have hnorm : ‖(v : EuclideanSpace ℝ (Fin 3)) - w₁.1‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp v.2,
            mem_sphere_zero_iff_norm.mp w₁.1.2, this]; ring
        exact hw₁_ne.1
          (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))).symm)
      have hx2 : x.1 ≠ -v := fun h ↦ by
        rw [h, sphere_inner_neg_self] at hx; linarith [hc1_pos]
      have hx_rem : x ∈ remFin := Finset.mem_erase.mpr ⟨fun h ↦ hx2 (congrArg Subtype.val h),
        Finset.mem_erase.mpr ⟨fun h ↦ hx1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
      rw [← hunion, Finset.mem_union] at hx_rem
      rcases hx_rem with hxS | hxS
      · exact (Finset.mem_filter.mp hxS).2
      · exfalso; have := hin_S w₂ x hxS; change _ = c₂ at this; linarith [hc1_pos, hc_sum]
  · have hc2_pos : 0 < c₂ := by
      rcases lt_trichotomy c₁ 0 with h | h | h
      · linarith
      · exact absurd h hc1_ne0
      · exact absurd h hc1_pos
    refine ⟨w₂, hw₂_ne.1, hw₂_ne.2, hc2_pos, fun x hx1 hx2 ↦ ?_, fun x hx ↦ ?_⟩
    · rcases hin_all x hx1 hx2 with h | h
      · right; change _ = -c₂; linarith
      · left; exact h
    · have hx1 : x.1 ≠ v := fun h ↦ by
        rw [h, sphere_inner_self] at hx
        have : ⟪(v : EuclideanSpace ℝ (Fin 3)), (w₂.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 1 :=
          hx.symm
        have hnorm : ‖(v : EuclideanSpace ℝ (Fin 3)) - w₂.1‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp v.2,
            mem_sphere_zero_iff_norm.mp w₂.1.2, this]; ring
        exact hw₂_ne.1
          (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))).symm)
      have hx2 : x.1 ≠ -v := fun h ↦ by
        rw [h, sphere_inner_neg_self] at hx; linarith [hc2_pos]
      have hx_rem : x ∈ remFin := Finset.mem_erase.mpr ⟨fun h ↦ hx2 (congrArg Subtype.val h),
        Finset.mem_erase.mpr ⟨fun h ↦ hx1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
      rw [← hunion, Finset.mem_union] at hx_rem
      rcases hx_rem with hxS | hxS
      · exfalso; have := hin_S w₁ x hxS; change _ = c₁ at this; linarith [hc2_pos, hc_sum]
      · exact (Finset.mem_filter.mp hxS).2

/-- **Icosahedral branch of `SO(3)` classification**: if `H ≤ SO(3, ℝ)` has no fixed pole and
has an orbit of size `12` with stabilizer of size `5` (`|H| = 60`), then `H` is
`SO(3, ℝ)`-conjugate to `so3IcosahedralSubgroup`. -/
theorem so3_conj_icosahedral_of_twelve_orbit
    (H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)) [Finite H]
    (hfix : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ h ∈ H, (h : specialOrthogonalGroup (Fin 3) ℝ) • p ≠ p)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hH60 : Nat.card H = 60)
    (hOrb : Nat.card (MulAction.orbit H v) = 12)
    (hStab : Nat.card (MulAction.stabilizer H v) = 5) :
    ∃ u : specialOrthogonalGroup (Fin 3) ℝ,
      H.map (MulAut.conj u).toMonoidHom = so3IcosahedralSubgroup := by
  have hneg_mem : -v ∈ MulAction.orbit H v :=
    neg_mem_orbit_of_not_dvd hOrb hStab (by decide)
  obtain ⟨w₀, hw₀1, hw₀2, hw₀_pos, hin_pm, hS_trans⟩ :=
    orbit_twelve_two_dots hfix hOrb hStab hneg_mem
  let c₀ := ⟪(v : EuclideanSpace ℝ (Fin 3)), (w₀.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ
  have hc₀_val : c₀ = 1 / Real.sqrt 5 :=
    pentagon_dot_eq_one_div_sqrt_five hStab w₀ hw₀1 hw₀_pos hin_pm
  let u₀ := icoUnit (0, true, true)
  let w₀' := icoUnit (0, false, true)
  have hdot : ⟪(v : EuclideanSpace ℝ (Fin 3)), (w₀.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      ⟪(u₀ : EuclideanSpace ℝ (Fin 3)), (w₀' : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    change c₀ = _
    rw [hc₀_val, ((inner_icoUnit_eq_one_div_sqrt_five_iff (0, true, true) (0, false, true)).mpr
      (by decide)).symm]
  obtain ⟨g, hg0, hg1⟩ := exists_so3_map_pair hdot (by
    change c₀ ^ 2 < 1; rw [hc₀_val, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  let H' := H.map (MulAut.conj g).toMonoidHom
  have hfin' : Finite H' := so3_finite_map_conj g
  have hcard' : Nat.card H' = 60 := by rw [so3_natCard_map_conj, hH60]
  obtain ⟨hfin_ico, hcard_ico⟩ := finite_and_card_icoSphereStabilizer
  have hI_eq : so3IcosahedralSubgroup = icoSphereStabilizer :=
    so3IcosahedralSubgroup_eq_icoSphereStabilizer
  have hstab_H'_card : Nat.card (MulAction.stabilizer H' u₀) = 5 := by
    let e1 := so3StabilizerMapConjEquiv (H := H) g v
    dsimp only [H']
    rw [← hg0, ← Nat.card_congr e1.toEquiv, hStab]
  have hstab_sub : ∀ R : specialOrthogonalGroup (Fin 3) ℝ,
      R ∈ H' → R • u₀ = u₀ → R ∈ icoSphereStabilizer :=
    stabilizer_sub_icoSphereStabilizer hstab_H'_card
  have hneg_u₀_orb : -u₀ ∈ MulAction.orbit H' u₀ := by
    rw [← hg0, ← so3_smul_neg_sphere, so3_conj_smul_mem_orbit]
    exact hneg_mem
  have hneg_orb : ∀ x ∈ MulAction.orbit H' u₀, -x ∈ MulAction.orbit H' u₀ := by
    rintro _ ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨kn, hkn⟩ := hneg_u₀_orb
    have hkn' : kn.1 • u₀ = -u₀ := hkn
    exact ⟨⟨k * kn.1, mul_mem hk kn.2⟩, by
      change (k * kn.1) • u₀ = -(k • u₀); rw [mul_smul, hkn', so3_smul_neg_sphere]⟩
  have hpos_mem (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (hy_orb : y ∈ MulAction.orbit H' u₀)
      (hy_dot : ⟪(u₀ : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ = c₀) :
      y ∈ Set.range icoUnit :=
    ico_pos_mem_range w₀ g hg0 hg1 hstab_sub
      (fun wy hvwy ↦ hS_trans wy (hvwy.trans hc₀_val.symm))
      hy_orb (hy_dot.trans hc₀_val)
  have horb_sub : ∀ x ∈ MulAction.orbit H' u₀, x ∈ Set.range icoUnit := by
    intro x hx
    by_cases hxu : x = u₀
    · exact ⟨(0, true, true), hxu.symm⟩
    by_cases hxnu : x = -u₀
    · exact ⟨(0, false, false), by
        dsimp only [u₀] at hxnu
        rw [hxnu, show -icoUnit (0, true, true) = icoUnit (0, false, false) from
          icoUnit_neg (0, true, true)]⟩
    have hx' : x ∈ MulAction.orbit H' u₀ := hx
    rw [← hg0] at hx
    obtain ⟨⟨w, hw⟩, hgw⟩ := (so3_conj_smul_mem_orbit g v (g⁻¹ • x)).mp (by
      rwa [smul_inv_smul])
    have h1 : w • v = g⁻¹ • x := hgw
    have hgw' : g • (w • v) = x := by
      have := congrArg (g • ·) h1; rwa [smul_inv_smul] at this
    have hw1 : w • v ≠ v := fun h1' ↦ hxu (by rw [← hgw', h1', hg0])
    have hw2 : w • v ≠ -v := fun h2' ↦ hxnu (by rw [← hgw', h2', so3_smul_neg_sphere, hg0])
    have hc_cases : ⟪(u₀ : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ = c₀ ∨
        ⟪(u₀ : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ = -c₀ := by
      rw [← hgw', ← hg0, inner_so3_smul_sphere]
      exact hin_pm ⟨w • v, ⟨w, hw⟩, rfl⟩ hw1 hw2
    rcases hc_cases with hdot_pos | hdot_neg
    · exact hpos_mem x hx' hdot_pos
    · have hnx_orb : -x ∈ MulAction.orbit H' u₀ := hneg_orb x hx'
      have hnx_dot : ⟪(u₀ : EuclideanSpace ℝ (Fin 3)),
          ((-x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
            EuclideanSpace ℝ (Fin 3))⟫_ℝ = c₀ := by
        change ⟪(u₀ : EuclideanSpace ℝ (Fin 3)), -(x : EuclideanSpace ℝ (Fin 3))⟫_ℝ = c₀
        rw [inner_neg_right, hdot_neg, neg_neg]
      obtain ⟨p, hp⟩ := hpos_mem (-x) hnx_orb hnx_dot
      refine ⟨(p.1, !p.2.1, !p.2.2), ?_⟩
      rw [← icoUnit_neg, hp, neg_neg]
  have hico_sub : ∀ p : Fin 3 × Bool × Bool, icoUnit p ∈ MulAction.orbit H' u₀ :=
    range_eq_orbit_of_card_eq horb_sub (by
      dsimp only [H']
      rw [← hg0, natCard_orbit_map_conj, hOrb, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool])
  have hH'_le : H' ≤ icoSphereStabilizer := fun R hR p ↦ by
    obtain ⟨⟨h₁, hh₁⟩, hh_eq⟩ := hico_sub p
    exact horb_sub _ ⟨⟨R * h₁, mul_mem hR hh₁⟩, by
      have hh' : h₁ • u₀ = icoUnit p := hh_eq
      change (R * h₁) • u₀ = R • icoUnit p; rw [mul_smul, hh']⟩
  have hH'_eq : H' = icoSphereStabilizer :=
    Subgroup.eq_of_le_of_card_ge hH'_le (by rw [hcard']; exact hcard_ico)
  exact ⟨g, hH'_eq.trans hI_eq.symm⟩

end CaseIcosahedral

/-! ### 2. Complete Classification of Finite Subgroups of `SO(3, ℝ)` -/

/-- **Complete conjugacy classification of finite subgroups of `SO(3, ℝ)`**:
every finite subgroup `H ≤ specialOrthogonalGroup (Fin 3) ℝ` is `SO(3, ℝ)`-conjugate to
one of `so3CyclicSubgroup n` (`n ≥ 1`), `so3DihedralSubgroup m` (`m ≥ 2`),
`so3TetrahedralSubgroup`, `so3OctahedralSubgroup`, or `so3IcosahedralSubgroup`. -/
theorem so3_finite_subgroup_classification
    (H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)) [Finite H] :
    ∃ u : specialOrthogonalGroup (Fin 3) ℝ,
      (∃ (n : ℕ) (_ : NeZero n), H.map (MulAut.conj u).toMonoidHom = so3CyclicSubgroup n) ∨
      (∃ (m : ℕ) (_ : 2 ≤ m), let _ : NeZero m := ⟨by omega⟩
        H.map (MulAut.conj u).toMonoidHom = so3DihedralSubgroup m) ∨
      H.map (MulAut.conj u).toMonoidHom = so3TetrahedralSubgroup ∨
      H.map (MulAut.conj u).toMonoidHom = so3OctahedralSubgroup ∨
      H.map (MulAut.conj u).toMonoidHom = so3IcosahedralSubgroup := by
  by_cases hH1 : Nat.card H = 1
  · have hbot : H = ⊥ := Subgroup.eq_bot_of_card_eq H hH1
    have h1 : (so3CyclicSubgroup 1 : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)) = ⊥ :=
      Subgroup.eq_bot_of_card_eq _ (natCard_so3CyclicSubgroup 1)
    exact ⟨1, Or.inl ⟨1, inferInstance, by rw [hbot, h1, Subgroup.map_bot]⟩⟩
  · have hH : 1 < Nat.card H := lt_of_le_of_ne Nat.card_pos (Ne.symm hH1)
    rcases pole_orbit_diophantine H hH with ⟨p, hp⟩ | ⟨hfix, v, hcases⟩
    · obtain ⟨u, n, hn, _, hu⟩ := exists_conj_so3CyclicSubgroup_of_fixes_pole H hp
      exact ⟨u, Or.inl ⟨n, hn, hu⟩⟩
    · rcases hcases with ⟨m, hm, hHm, hOrb, hStab⟩ | ⟨h12, hOrb, hStab⟩ |
          ⟨h24, hOrb, hStab⟩ | ⟨h60, hOrb, hStab⟩
      · obtain ⟨u, hu⟩ := so3_conj_dihedral_of_two_orbit H hfix hm hHm hOrb hStab
        exact ⟨u, Or.inr (Or.inl ⟨m, hm, hu⟩)⟩
      · obtain ⟨u, hu⟩ := so3_conj_tetrahedral_of_four_orbit H hfix h12 hOrb hStab
        exact ⟨u, Or.inr (Or.inr (Or.inl hu))⟩
      · obtain ⟨u, hu⟩ := so3_conj_octahedral_of_six_orbit H hfix h24 hOrb hStab
        exact ⟨u, Or.inr (Or.inr (Or.inr (Or.inl hu)))⟩
      · obtain ⟨u, hu⟩ := so3_conj_icosahedral_of_twelve_orbit H hfix h60 hOrb hStab
        exact ⟨u, Or.inr (Or.inr (Or.inr (Or.inr hu)))⟩

end TauCeti.SU2

end
