module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.CStarAlgebra.Classes

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The Russo–Dye Theorem for Unital $C^*$-Algebras

This module proves the Russo–Dye theorem (Russo and Dye, *Duke Math. J.* 33 (1966), 413–416) via
Gardner's elementary polar-midpoint argument (Gardner, *Proc. Amer. Math. Soc.* 92 (1984), 613): in
any unital complex $C^*$-algebra $A$, every invertible contraction is the midpoint of two unitary
elements, and the norm closure of the convex hull of the unitary group $\mathcal{U}(A)$ coincides
with the closed unit ball $\{x \in A : \lVert x \rVert \le 1\}$. As a consequence, bilateral
contractive products $u y v$ (and contractive conjugations $u y u^*$) belong to the norm-closed
convex hull of bilateral unitary orbits $\{u_1 y u_2 : u_1, u_2 \in \mathcal{U}(A)\}$.

Every result in this module is proved strictly under standard Lean axioms.

## Main declarations

* `CStarAlgebra.exists_unitary_midpoint_of_isSelfAdjoint_of_norm_le_one`: every self-adjoint
  contraction in a unital $C^*$-algebra is the midpoint of a unitary element and its adjoint.
* `CStarAlgebra.exists_unitary_midpoint_of_isUnit_of_norm_le_one`,
  `CStarAlgebra.mem_convexHull_unitary_of_isUnit_of_norm_le_one`: Gardner's lemma expressing every
  invertible contraction as the midpoint of two unitary elements.
* `CStarAlgebra.mem_closure_convexHull_unitary_of_norm_lt_one`,
  `CStarAlgebra.closure_convexHull_unitary`,
  `CStarAlgebra.mem_closure_convexHull_unitary_iff`: the Russo–Dye theorem identifying
  $\overline{\mathrm{conv}}(\mathcal{U}(A))$ with the closed unit ball of $A$.
* `CStarAlgebra.mul_mul_mem_convexHull_bilateralUnitary`,
  `CStarAlgebra.mul_mul_mem_closure_convexHull_bilateralUnitary`,
  `CStarAlgebra.conj_mem_closure_convexHull_bilateralUnitary`: approximation of bilateral
  contractive products $u y v$ and contractive conjugations $u y u^*$ by convex combinations of
  bilateral unitary translates $u_1 y u_2$.
* `CStarAlgebra.zero_mem_convexHull_unitary`,
  `CStarAlgebra.two_notMem_closure_convexHull_unitary`: concrete witness and norm-bound sharpness
  checks.
-/

public section

open Filter Set
open scoped Topology

namespace CStarAlgebra

section RussoDye

variable {A : Type*} [CStarAlgebra A]

private lemma norm_coe_unitary_le_one (u : unitary A) : ‖(u : A)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · rw [Subsingleton.elim (u : A) 0, norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_coe_unitary u).le

private lemma midpoint_mem_convexHull_unitary (u₁ u₂ : unitary A) :
    (2⁻¹ : ℝ) • ((u₁ : A) + (u₂ : A)) ∈ convexHull ℝ (unitary A : Set A) := by
  rw [smul_add]
  exact convex_convexHull ℝ (unitary A : Set A)
    (subset_convexHull ℝ _ u₁.2) (subset_convexHull ℝ _ u₂.2)
    (by norm_num) (by norm_num) (by norm_num)

/-- Every self-adjoint contraction in a unital $C^*$-algebra is the midpoint of a unitary element
and its adjoint. -/
theorem exists_unitary_midpoint_of_isSelfAdjoint_of_norm_le_one {a : A} (ha : IsSelfAdjoint a)
    (hnorm : ‖a‖ ≤ 1) :
    ∃ u : unitary A, a = (2⁻¹ : ℝ) • ((u : A) + star (u : A)) := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  let a_sa : selfAdjoint A := ⟨a, ha⟩
  have ha_sa_norm : ‖a_sa‖ ≤ 1 := hnorm
  let u : unitary A := selfAdjoint.unitarySelfAddISMul a_sa ha_sa_norm
  refine ⟨u, ?_⟩
  rw [← realPart_apply_coe (u : A)]
  exact congrArg Subtype.val (selfAdjoint.realPart_unitarySelfAddISMul a_sa ha_sa_norm).symm

/-- **Gardner's midpoint lemma.** Every invertible contraction in a unital $C^*$-algebra is the
midpoint of two unitary elements. -/
theorem exists_unitary_midpoint_of_isUnit_of_norm_le_one {z : A} (hz : IsUnit z)
    (hnorm : ‖z‖ ≤ 1) :
    ∃ u₁ u₂ : unitary A, z = (2⁻¹ : ℝ) • ((u₁ : A) + (u₂ : A)) := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have hstrict : IsStrictlyPositive (star z * z) :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mpr ⟨z, hz, rfl⟩
  obtain ⟨hp_unit, hp_sq_rev⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_isUnit_sqrt_and_eq_sqrt_mul_sqrt.mp hstrict
  let p : A := CFC.sqrt (star z * z)
  have hp_sq : p * p = star z * z := hp_sq_rev.symm
  have hp_sa : IsSelfAdjoint p := (CFC.sqrt_nonneg (star z * z)).isSelfAdjoint
  have hp_norm : ‖p‖ ≤ 1 := by
    have hsq : ‖p‖ * ‖p‖ ≤ 1 * 1 := by
      calc ‖p‖ * ‖p‖
        _ = ‖star p * p‖ := (CStarRing.norm_star_mul_self (x := p)).symm
        _ = ‖star z * z‖ := by rw [hp_sa.star_eq, hp_sq]
        _ = ‖z‖ * ‖z‖ := CStarRing.norm_star_mul_self
        _ ≤ 1 * 1 := mul_le_mul hnorm hnorm (norm_nonneg z) zero_le_one
    exact (mul_self_le_mul_self_iff (norm_nonneg p) zero_le_one).mpr hsq
  let pu : Aˣ := hp_unit.unit
  let zu : Aˣ := hz.unit
  let vu : Aˣ := zu * pu⁻¹
  have hpu_val : (pu : A) = p := IsUnit.unit_spec hp_unit
  have hzu_val : (zu : A) = z := IsUnit.unit_spec hz
  have hpinv_sa : star (↑pu⁻¹ : A) = (↑pu⁻¹ : A) := by
    have h1 : star (↑pu⁻¹ : A) * p = 1 := by
      calc star (↑pu⁻¹ : A) * p
        _ = star (↑pu⁻¹ : A) * star (pu : A) := by rw [hpu_val, hp_sa.star_eq]
        _ = star ((pu : A) * (↑pu⁻¹ : A)) := (star_mul _ _).symm
        _ = 1 := by rw [Units.mul_inv, star_one]
    calc star (↑pu⁻¹ : A)
      _ = (star (↑pu⁻¹ : A) * (pu : A)) * (↑pu⁻¹ : A) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (↑pu⁻¹ : A) := by rw [hpu_val, h1, one_mul]
  have hv_left : star (vu : A) * (vu : A) = 1 := by
    have hvu : (vu : A) = z * (↑pu⁻¹ : A) := by rw [Units.val_mul, hzu_val]
    calc star (vu : A) * (vu : A)
      _ = ((↑pu⁻¹ : A) * star z) * (z * (↑pu⁻¹ : A)) := by rw [hvu, star_mul, hpinv_sa]
      _ = (↑pu⁻¹ : A) * (star z * z) * (↑pu⁻¹ : A) := by simp only [mul_assoc]
      _ = ((↑pu⁻¹ : A) * (pu : A)) * ((pu : A) * (↑pu⁻¹ : A)) := by
          rw [← hp_sq, ← hpu_val]; simp only [mul_assoc]
      _ = 1 := by rw [Units.inv_mul, Units.mul_inv, mul_one]
  have hv_right : (vu : A) * star (vu : A) = 1 := by
    have hstar_eq : star (vu : A) = (↑vu⁻¹ : A) := by
      calc star (vu : A)
        _ = star (vu : A) * ((vu : A) * (↑vu⁻¹ : A)) := by rw [Units.mul_inv, mul_one]
        _ = (↑vu⁻¹ : A) := by rw [← mul_assoc, hv_left, one_mul]
    rw [hstar_eq, Units.mul_inv]
  let v : unitary A := ⟨(vu : A), Unitary.mem_iff.mpr ⟨hv_left, hv_right⟩⟩
  obtain ⟨w, hw⟩ := exists_unitary_midpoint_of_isSelfAdjoint_of_norm_le_one hp_sa hp_norm
  refine ⟨v * w, v * star w, ?_⟩
  have hvp : (v : A) * p = z := by
    change (zu : A) * (↑pu⁻¹ : A) * p = z
    rw [← hpu_val, mul_assoc, Units.inv_mul, mul_one, hzu_val]
  calc z
    _ = (v : A) * ((2⁻¹ : ℝ) • ((w : A) + star (w : A))) := by rw [← hw, hvp]
    _ = (2⁻¹ : ℝ) • ((v : A) * (w : A) + (v : A) * ((star w : unitary A) : A)) := by
        rw [Unitary.coe_star, mul_smul_comm, mul_add]
    _ = (2⁻¹ : ℝ) • (((v * w : unitary A) : A) + ((v * star w : unitary A) : A)) := rfl

/-- Every invertible contraction in a unital $C^*$-algebra belongs to the convex hull of the
unitary group. -/
theorem mem_convexHull_unitary_of_isUnit_of_norm_le_one {z : A} (hz : IsUnit z)
    (hnorm : ‖z‖ ≤ 1) :
    z ∈ convexHull ℝ (unitary A : Set A) := by
  obtain ⟨u₁, u₂, rfl⟩ := exists_unitary_midpoint_of_isUnit_of_norm_le_one hz hnorm
  exact midpoint_mem_convexHull_unitary u₁ u₂

private lemma half_add_unitary_mem_convexHull_of_norm_lt_one {x : A} (hx : ‖x‖ < 1)
    (u : unitary A) :
    (2⁻¹ : ℝ) • (x + (u : A)) ∈ convexHull ℝ (unitary A : Set A) := by
  have hnorm_ux : ‖-(star (u : A) * x)‖ < 1 := by
    rw [norm_neg, ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul]
    exact hx
  have hunit_inner : IsUnit (1 + star (u : A) * x) := by
    rw [show 1 + star (u : A) * x = ((Units.oneSub (-(star (u : A) * x)) hnorm_ux : Aˣ) : A) by
      simp [Units.oneSub]]
    exact Units.isUnit _
  have hunit_u : IsUnit (u : A) := Unitary.isUnit_coe
  have hunit_two_inv : IsUnit ((2⁻¹ : ℝ) • (1 : A)) :=
    ⟨⟨(2⁻¹ : ℝ) • (1 : A), (2 : ℝ) • (1 : A),
      by rw [smul_mul_smul_comm, mul_one]; norm_num,
      by rw [smul_mul_smul_comm, mul_one]; norm_num⟩, rfl⟩
  have heq : (2⁻¹ : ℝ) • (x + (u : A)) =
      ((2⁻¹ : ℝ) • (1 : A)) * ((u : A) * (1 + star (u : A) * x)) := by
    have hu_cancel : (u : A) * (1 + star (u : A) * x) = x + (u : A) := by
      rw [mul_add, mul_one, ← mul_assoc, u.2.2, one_mul, add_comm]
    rw [hu_cancel, smul_mul_assoc, one_mul]
  have hunit : IsUnit ((2⁻¹ : ℝ) • (x + (u : A))) := by
    rw [heq]
    exact hunit_two_inv.mul (hunit_u.mul hunit_inner)
  have hnorm : ‖(2⁻¹ : ℝ) • (x + (u : A))‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hsum : ‖x + (u : A)‖ ≤ 2 :=
      (norm_add_le x (u : A)).trans (by linarith [norm_coe_unitary_le_one u])
    linarith
  exact mem_convexHull_unitary_of_isUnit_of_norm_le_one hunit hnorm

/-- Every strict contraction (`‖x‖ < 1`) in a unital $C^*$-algebra belongs to the norm closure of
the convex hull of the unitary group. -/
theorem mem_closure_convexHull_unitary_of_norm_lt_one {x : A} (hx : ‖x‖ < 1) :
    x ∈ closure (convexHull ℝ (unitary A : Set A)) := by
  let K : Set A := closure (convexHull ℝ (unitary A : Set A))
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ (unitary A : Set A)).closure
  have hK_closed : IsClosed K := isClosed_closure
  let S : Set A := {v : A | (2⁻¹ : ℝ) • (x + v) ∈ K}
  have hS_unitary : (unitary A : Set A) ⊆ S := fun v hv ↦
    subset_closure (half_add_unitary_mem_convexHull_of_norm_lt_one hx ⟨v, hv⟩)
  have hS_conv : Convex ℝ S := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    change (2⁻¹ : ℝ) • (x + (a • v₁ + b • v₂)) ∈ K
    have hlin : (2⁻¹ : ℝ) • (x + (a • v₁ + b • v₂)) =
        a • ((2⁻¹ : ℝ) • (x + v₁)) + b • ((2⁻¹ : ℝ) • (x + v₂)) := by
      have hx_ab : x = a • x + b • x := by rw [← add_smul, hab, one_smul]
      conv_lhs => rw [hx_ab]
      module
    rw [hlin]
    exact hK_conv hv₁ hv₂ ha hb hab
  have hS_closed : IsClosed S :=
    hK_closed.preimage (continuous_const.smul (continuous_const.add continuous_id))
  have hK_maps : K ⊆ S := closure_minimal (convexHull_min hS_unitary hS_conv) hS_closed
  have hiter : ∀ n : ℕ, (1 - (2⁻¹ : ℝ) ^ n) • x + (2⁻¹ : ℝ) ^ n • (1 : A) ∈ K := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, sub_self, zero_smul, one_smul, zero_add]
      exact subset_closure (subset_convexHull ℝ _ (one_mem (unitary A)))
    | succ n ih =>
      have hstep : (2⁻¹ : ℝ) • (x + ((1 - (2⁻¹ : ℝ) ^ n) • x + (2⁻¹ : ℝ) ^ n • (1 : A))) ∈ K :=
        hK_maps ih
      have halg : (2⁻¹ : ℝ) • (x + ((1 - (2⁻¹ : ℝ) ^ n) • x + (2⁻¹ : ℝ) ^ n • (1 : A))) =
          (1 - (2⁻¹ : ℝ) ^ (n + 1)) • x + (2⁻¹ : ℝ) ^ (n + 1) • (1 : A) := by
        rw [smul_add, smul_add, smul_smul, smul_smul]
        nth_rw 1 [← one_smul ℝ x]
        rw [smul_smul, ← add_assoc, ← add_smul]
        congr 2 <;> ring
      rwa [halg] at hstep
  have hpow : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htend : Tendsto (fun n : ℕ ↦ (1 - (2⁻¹ : ℝ) ^ n) • x + (2⁻¹ : ℝ) ^ n • (1 : A))
      atTop (𝓝 x) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).smul_const x).add
      (hpow.smul_const (1 : A))
  exact hK_closed.mem_of_tendsto htend (Filter.Eventually.of_forall hiter)

variable (A) in
/-- **The Russo–Dye theorem.** In any unital complex $C^*$-algebra `A`, the norm closure of the
convex hull of the unitary group equals the closed unit ball `Metric.closedBall 0 1`. -/
theorem closure_convexHull_unitary :
    closure (convexHull ℝ (unitary A : Set A)) = Metric.closedBall (0 : A) 1 := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (convexHull_min (fun u hu ↦ ?_) (convex_closedBall (0 : A) 1))
      Metric.isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    exact norm_coe_unitary_le_one ⟨u, hu⟩
  · intro x hx
    rw [mem_closedBall_zero_iff] at hx
    have hmem : ∀ n : ℕ, (1 - (2⁻¹ : ℝ) ^ (n + 1)) • x ∈
        closure (convexHull ℝ (unitary A : Set A)) := by
      intro n
      apply mem_closure_convexHull_unitary_of_norm_lt_one
      have hpos : 0 < (2⁻¹ : ℝ) ^ (n + 1) := by positivity
      have hle1 : (2⁻¹ : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hle1)]
      calc (1 - (2⁻¹ : ℝ) ^ (n + 1)) * ‖x‖
        _ ≤ (1 - (2⁻¹ : ℝ) ^ (n + 1)) * 1 :=
            mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hle1)
        _ < 1 := by linarith
    have hpow : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have htend : Tendsto (fun n : ℕ ↦ (1 - (2⁻¹ : ℝ) ^ (n + 1)) • x) atTop (𝓝 x) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).smul_const x
    exact isClosed_closure.mem_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- Membership characterization for the closed convex hull of the unitary group in a unital
$C^*$-algebra: `x` belongs to `closure (convexHull ℝ (unitary A))` if and only if `‖x‖ ≤ 1`. -/
theorem mem_closure_convexHull_unitary_iff {x : A} :
    x ∈ closure (convexHull ℝ (unitary A : Set A)) ↔ ‖x‖ ≤ 1 := by
  rw [closure_convexHull_unitary, mem_closedBall_zero_iff]

/-- Bilateral products `u * y * v` with `u, v ∈ convexHull ℝ (unitary A)` belong to the convex hull
of the bilateral unitary orbit `{u₁ * y * u₂ : u₁, u₂ ∈ unitary A}`. -/
theorem mul_mul_mem_convexHull_bilateralUnitary {u v : A}
    (hu : u ∈ convexHull ℝ (unitary A : Set A))
    (hv : v ∈ convexHull ℝ (unitary A : Set A)) (y : A) :
    u * y * v ∈ convexHull ℝ {z : A | ∃ u₁ u₂ : unitary A, z = (u₁ : A) * y * (u₂ : A)} := by
  let H : Set A := convexHull ℝ {z : A | ∃ u₁ u₂ : unitary A, z = (u₁ : A) * y * (u₂ : A)}
  have hH_conv : Convex ℝ H := convex_convexHull ℝ _
  have hstep1 : ∀ u₁ : unitary A, (u₁ : A) * y * v ∈ H := by
    intro u₁
    have hsub : (unitary A : Set A) ⊆ {w : A | (u₁ : A) * y * w ∈ H} := fun w hw ↦
      subset_convexHull ℝ _ ⟨u₁, ⟨w, hw⟩, rfl⟩
    have hconv : Convex ℝ {w : A | (u₁ : A) * y * w ∈ H} := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      change (u₁ : A) * y * (a • w₁ + b • w₂) ∈ H
      rw [mul_add, mul_smul_comm, mul_smul_comm]
      exact hH_conv hw₁ hw₂ ha hb hab
    exact convexHull_min hsub hconv hv
  have hsub2 : (unitary A : Set A) ⊆ {w : A | w * y * v ∈ H} := fun w hw ↦ hstep1 ⟨w, hw⟩
  have hconv2 : Convex ℝ {w : A | w * y * v ∈ H} := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    change (a • w₁ + b • w₂) * y * v ∈ H
    rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
    exact hH_conv hw₁ hw₂ ha hb hab
  exact convexHull_min hsub2 hconv2 hu

/-- **Bilateral contractive Russo–Dye approximation.** For any contractions `u, v : A` (`‖u‖ ≤ 1`,
`‖v‖ ≤ 1`) and any `y : A`, the product `u * y * v` lies in the norm closure of the convex hull of
the bilateral unitary orbit `{u₁ * y * u₂ : u₁, u₂ ∈ unitary A}`. -/
theorem mul_mul_mem_closure_convexHull_bilateralUnitary {u v : A} (hu : ‖u‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) (y : A) :
    u * y * v ∈
      closure (convexHull ℝ {z : A | ∃ u₁ u₂ : unitary A, z = (u₁ : A) * y * (u₂ : A)}) := by
  let L : Set A :=
    closure (convexHull ℝ {z : A | ∃ u₁ u₂ : unitary A, z = (u₁ : A) * y * (u₂ : A)})
  have hL_conv : Convex ℝ L := (convex_convexHull ℝ _).closure
  have hL_closed : IsClosed L := isClosed_closure
  have hv_mem : v ∈ closure (convexHull ℝ (unitary A : Set A)) :=
    mem_closure_convexHull_unitary_iff.mpr hv
  have hu_mem : u ∈ closure (convexHull ℝ (unitary A : Set A)) :=
    mem_closure_convexHull_unitary_iff.mpr hu
  have hstep1 : ∀ u₁ : unitary A, (u₁ : A) * y * v ∈ L := by
    intro u₁
    have hsub : (unitary A : Set A) ⊆ {w : A | (u₁ : A) * y * w ∈ L} := fun w hw ↦
      subset_closure (subset_convexHull ℝ _ ⟨u₁, ⟨w, hw⟩, rfl⟩)
    have hconv : Convex ℝ {w : A | (u₁ : A) * y * w ∈ L} := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      change (u₁ : A) * y * (a • w₁ + b • w₂) ∈ L
      rw [mul_add, mul_smul_comm, mul_smul_comm]
      exact hL_conv hw₁ hw₂ ha hb hab
    have hclosed : IsClosed {w : A | (u₁ : A) * y * w ∈ L} :=
      hL_closed.preimage (continuous_const.mul continuous_id)
    exact closure_minimal (convexHull_min hsub hconv) hclosed hv_mem
  have hsub2 : (unitary A : Set A) ⊆ {w : A | w * y * v ∈ L} := fun w hw ↦ hstep1 ⟨w, hw⟩
  have hconv2 : Convex ℝ {w : A | w * y * v ∈ L} := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    change (a • w₁ + b • w₂) * y * v ∈ L
    rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
    exact hL_conv hw₁ hw₂ ha hb hab
  have hclosed2 : IsClosed {w : A | w * y * v ∈ L} :=
    hL_closed.preimage ((continuous_id.mul continuous_const).mul continuous_const)
  exact closure_minimal (convexHull_min hsub2 hconv2) hclosed2 hu_mem

/-- **Contractive conjugation Russo–Dye approximation.** For any contraction `u : A` (`‖u‖ ≤ 1`)
and any `y : A`, the conjugation `u * y * star u` lies in the norm closure of the convex hull of
the bilateral unitary orbit `{u₁ * y * u₂ : u₁, u₂ ∈ unitary A}`. -/
theorem conj_mem_closure_convexHull_bilateralUnitary {u : A} (hu : ‖u‖ ≤ 1) (y : A) :
    u * y * star u ∈
      closure (convexHull ℝ {z : A | ∃ u₁ u₂ : unitary A, z = (u₁ : A) * y * (u₂ : A)}) :=
  mul_mul_mem_closure_convexHull_bilateralUnitary hu (by simpa only [norm_star] using hu) y

/-- The zero element of any unital $C^*$-algebra belongs to the convex hull of its unitary group
(even though `0` is not invertible when `A` is nontrivial). -/
theorem zero_mem_convexHull_unitary : (0 : A) ∈ convexHull ℝ (unitary A : Set A) := by
  have heq : (0 : A) = (2⁻¹ : ℝ) • (((1 : unitary A) : A) + ((-1 : unitary A) : A)) := by
    have hneg : ((-1 : unitary A) : A) = -1 := rfl
    rw [OneMemClass.coe_one, hneg, add_neg_cancel, smul_zero]
  rw [heq]
  exact midpoint_mem_convexHull_unitary 1 (-1)

/-- Sharpness of the unit-norm bound in the Russo–Dye theorem: in any nontrivial unital
$C^*$-algebra `A`, `(2 : A)` does not belong to `closure (convexHull ℝ (unitary A))`. -/
theorem two_notMem_closure_convexHull_unitary [Nontrivial A] :
    (2 : A) ∉ closure (convexHull ℝ (unitary A : Set A)) := by
  rw [mem_closure_convexHull_unitary_iff]
  have htwo_eq : (2 : A) = (2 : ℝ) • (1 : A) := by
    rw [two_smul, one_add_one_eq_two]
  have htwo : ‖(2 : A)‖ = 2 := by
    rw [htwo_eq, norm_smul, norm_one, Real.norm_of_nonneg (by norm_num), mul_one]
  linarith

end RussoDye

end CStarAlgebra
