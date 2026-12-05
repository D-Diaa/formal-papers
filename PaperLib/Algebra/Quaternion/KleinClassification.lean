/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Quaternion.BinaryPolyhedral
public import PaperLib.Geometry.Lie.KleinRotation

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Klein's Classification of Finite Subgroups of `unitary ℍ[ℝ]` and `SU(2)`

Pulling `Matrix.specialOrthogonalGroup.klein_finite_subgroup_classification` back along the spin
double cover `Quaternion.toSO3Hom : unitary ℍ[ℝ] →* SO(3)` and aligning embedded Klein four-groups
via orthonormal quaternion frames, this module classifies all finite subgroups of `unitary ℍ[ℝ]`
and `Matrix.specialUnitaryGroup (Fin 2) ℂ` up to isomorphism under standard Lean axioms.

## Main declarations
* `Quaternion.klein_finite_subgroup_unitary_classification`,
  `Matrix.specialUnitaryGroup.klein_finite_subgroup_classification`.
-/

public section
open scoped Matrix MatrixGroups Quaternion
namespace Quaternion

/-! ### 1. Coordinate Characterization of `T*` and `O*` -/

private lemma unitI_mem_T : unitI ∈ binaryTetrahedralSubgroup := by
  refine binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup ?_
  rw [show unitI = binaryDihedralUnitaryRotation 2 by ext <;> simp]
  exact binaryDihedralUnitaryRotation_mem 2

private lemma unitJ_mem_T : unitJ ∈ binaryTetrahedralSubgroup :=
  binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
    (unitJ_mem_binaryDihedralUnitarySubgroup 2)

private lemma unitK_mem_T : unitK ∈ binaryTetrahedralSubgroup := by
  rw [show unitK = unitI * unitJ by ext <;> simp]; exact mul_mem unitI_mem_T unitJ_mem_T

private lemma re_mem_of_mem_binaryTetrahedral {q : unitary ℍ[ℝ]}
    (hq : q ∈ binaryTetrahedralSubgroup) :
    (q : ℍ[ℝ]).re = 1 ∨ (q : ℍ[ℝ]).re = -1 ∨ (q : ℍ[ℝ]).re = 0 ∨
      (q : ℍ[ℝ]).re = 1 / 2 ∨ (q : ℍ[ℝ]).re = -1 / 2 := by
  classical
  let f : ℝ → ℕ := fun r ↦ if r = 1 ∨ r = -1 ∨ r = 0 ∨ r = 1 / 2 ∨ r = -1 / 2 then 0 else 1
  have hzero : ∑ g : binaryTetrahedralSubgroup, f ((g.1 : ℍ[ℝ]).re) = 0 := by
    rw [sum_binaryTetrahedralSubgroup_re f]; dsimp [f]; norm_num
  have hfg : f ((q : ℍ[ℝ]).re) = 0 := Finset.sum_eq_zero_iff.mp hzero ⟨q, hq⟩ (Finset.mem_univ _)
  dsimp only [f] at hfg; by_contra hnot; rw [ite_eq_right hnot] at hfg; exact Nat.one_ne_zero hfg

private lemma coord_sq_of_mem_binaryTetrahedral {q : unitary ℍ[ℝ]}
    (hq : q ∈ binaryTetrahedralSubgroup) :
    ((q : ℍ[ℝ]).re ^ 2 = 0 ∨ (q : ℍ[ℝ]).re ^ 2 = 1 ∨ (q : ℍ[ℝ]).re ^ 2 = 1 / 4) ∧
    ((q : ℍ[ℝ]).imI ^ 2 = 0 ∨ (q : ℍ[ℝ]).imI ^ 2 = 1 ∨ (q : ℍ[ℝ]).imI ^ 2 = 1 / 4) ∧
    ((q : ℍ[ℝ]).imJ ^ 2 = 0 ∨ (q : ℍ[ℝ]).imJ ^ 2 = 1 ∨ (q : ℍ[ℝ]).imJ ^ 2 = 1 / 4) ∧
    ((q : ℍ[ℝ]).imK ^ 2 = 0 ∨ (q : ℍ[ℝ]).imK ^ 2 = 1 ∨ (q : ℍ[ℝ]).imK ^ 2 = 1 / 4) := by
  have hsq : ∀ r : ℝ, (r = 1 ∨ r = -1 ∨ r = 0 ∨ r = 1 / 2 ∨ r = -1 / 2) →
      r ^ 2 = 0 ∨ r ^ 2 = 1 ∨ r ^ 2 = 1 / 4 := by
    rintro r (rfl | rfl | rfl | rfl | rfl) <;> norm_num
  refine ⟨hsq _ (re_mem_of_mem_binaryTetrahedral hq), ?_, ?_, ?_⟩
  · have h := hsq _ (re_mem_of_mem_binaryTetrahedral (mul_mem unitI_mem_T hq))
    rwa [show ((unitI * q : unitary ℍ[ℝ]) : ℍ[ℝ]).re = -(q : ℍ[ℝ]).imI by
      rw [Submonoid.coe_mul]; simp, neg_sq] at h
  · have h := hsq _ (re_mem_of_mem_binaryTetrahedral (mul_mem unitJ_mem_T hq))
    rwa [show ((unitJ * q : unitary ℍ[ℝ]) : ℍ[ℝ]).re = -(q : ℍ[ℝ]).imJ by
      rw [Submonoid.coe_mul]; simp, neg_sq] at h
  · have h := hsq _ (re_mem_of_mem_binaryTetrahedral (mul_mem unitK_mem_T hq))
    rwa [show ((unitK * q : unitary ℍ[ℝ]) : ℍ[ℝ]).re = -(q : ℍ[ℝ]).imK by
      rw [Submonoid.coe_mul]; simp, neg_sq] at h

private noncomputable def halfSign (b : Bool) : ℝ := if b then 1 / 2 else -1 / 2

private lemma halfSign_sq (b : Bool) : halfSign b ^ 2 = 1 / 4 := by cases b <;> norm_num [halfSign]

private lemma halfSign_decide_of_sq {x : ℝ} (hx : x ^ 2 = 1 / 4) :
    halfSign (decide (0 < x)) = x := by
  rcases sq_eq_one_iff.mp (by linarith : (2 * x) ^ 2 = 1) with hp | hm
  exacts [by rw [show x = 1 / 2 by linarith]; norm_num [halfSign],
    by rw [show x = -1 / 2 by linarith]; norm_num [halfSign]]

private noncomputable def halfQuat (s : Bool × Bool × Bool) : unitary ℍ[ℝ] :=
  ⟨⟨1 / 2, halfSign s.1, halfSign s.2.1, halfSign s.2.2⟩, (mem_unitary_iff_normSq_eq_one _).mpr
    (by rw [normSq_def']; nlinarith [halfSign_sq s.1, halfSign_sq s.2.1, halfSign_sq s.2.2])⟩

private lemma halfQuat_mem_binaryTetrahedral (s : Bool × Bool × Bool) :
    halfQuat s ∈ binaryTetrahedralSubgroup := by
  classical
  let HalfT := {g : binaryTetrahedralSubgroup // (g.1 : ℍ[ℝ]).re = 1 / 2}
  have hcard_half : Fintype.card HalfT = 8 := by
    rw [Fintype.card_subtype]
    have hsum := sum_binaryTetrahedralSubgroup_re (fun r : ℝ ↦ if r = 1 / 2 then (1 : ℕ) else 0)
    rw [Finset.sum_boole, Nat.cast_id] at hsum; exact hsum.trans (by norm_num)
  let encode : HalfT → Bool × Bool × Bool := fun g ↦
    (decide (0 < g.1.1.1.imI), decide (0 < g.1.1.1.imJ), decide (0 < g.1.1.1.imK))
  have hleft : ∀ g : HalfT, halfQuat (encode g) = g.1.1 := fun g ↦ by
    obtain ⟨_, c1, c2, c3⟩ := coord_sq_of_mem_binaryTetrahedral g.1.2
    have hn := (mem_unitary_iff_normSq_eq_one g.1.1.1).mp g.1.1.2; rw [normSq_def', g.2] at hn
    have hc : g.1.1.1.imI ^ 2 = 1 / 4 ∧ g.1.1.1.imJ ^ 2 = 1 / 4 ∧ g.1.1.1.imK ^ 2 = 1 / 4 := by
      rcases c1 with h1 | h1 | h1 <;> rcases c2 with h2 | h2 | h2 <;>
        rcases c3 with h3 | h3 | h3 <;> try (exfalso; nlinarith)
      exact ⟨h1, h2, h3⟩
    exact Subtype.ext (Quaternion.ext _ _ (by dsimp [halfQuat]; exact g.2.symm)
      (halfSign_decide_of_sq hc.1) (halfSign_decide_of_sq hc.2.1) (halfSign_decide_of_sq hc.2.2))
  have hinj : Function.Injective encode := fun a b hab ↦
    Subtype.ext (Subtype.ext ((hleft a).symm.trans ((congrArg halfQuat hab).trans (hleft b))))
  have hbij : Function.Bijective encode :=
    (Fintype.bijective_iff_injective_and_card encode).mpr ⟨hinj, by rw [hcard_half]; decide⟩
  obtain ⟨g, rfl⟩ := hbij.2 s; rw [hleft g]; exact g.1.2

private noncomputable def hurwitzOmega : unitary ℍ[ℝ] := halfQuat (true, true, true)

@[simp] private lemma coe_hurwitzOmega : (hurwitzOmega : ℍ[ℝ]) = ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ := by
  ext <;> norm_num [hurwitzOmega, halfQuat, halfSign]

private lemma hurwitzOmega_mem_binaryTetrahedral : hurwitzOmega ∈ binaryTetrahedralSubgroup :=
  halfQuat_mem_binaryTetrahedral (true, true, true)

private lemma pure_mem_S6_of_coord_sq {q : unitary ℍ[ℝ]} (hre0 : (q : ℍ[ℝ]).re = 0)
    (c1 : (q : ℍ[ℝ]).imI ^ 2 = 0 ∨ (q : ℍ[ℝ]).imI ^ 2 = 1 ∨ (q : ℍ[ℝ]).imI ^ 2 = 1 / 4)
    (c2 : (q : ℍ[ℝ]).imJ ^ 2 = 0 ∨ (q : ℍ[ℝ]).imJ ^ 2 = 1 ∨ (q : ℍ[ℝ]).imJ ^ 2 = 1 / 4)
    (c3 : (q : ℍ[ℝ]).imK ^ 2 = 0 ∨ (q : ℍ[ℝ]).imK ^ 2 = 1 ∨ (q : ℍ[ℝ]).imK ^ 2 = 1 / 4) :
    q ∈ ({unitI, -unitI, unitJ, -unitJ, unitK, -unitK} : Set (unitary ℍ[ℝ])) := by
  have hn := (mem_unitary_iff_normSq_eq_one q.1).mp q.2
  rw [normSq_def', hre0] at hn
  have hcases :
      ((q : ℍ[ℝ]).imI ^ 2 = 1 ∧ (q : ℍ[ℝ]).imJ = 0 ∧ (q : ℍ[ℝ]).imK = 0) ∨
      ((q : ℍ[ℝ]).imI = 0 ∧ (q : ℍ[ℝ]).imJ ^ 2 = 1 ∧ (q : ℍ[ℝ]).imK = 0) ∨
      ((q : ℍ[ℝ]).imI = 0 ∧ (q : ℍ[ℝ]).imJ = 0 ∧ (q : ℍ[ℝ]).imK ^ 2 = 1) := by
    rcases c1 with h1 | h1 | h1 <;> rcases c2 with h2 | h2 | h2 <;>
      rcases c3 with h3 | h3 | h3 <;> try (exfalso; nlinarith)
    · exact Or.inr (Or.inr ⟨sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2, h3⟩)
    · exact Or.inr (Or.inl ⟨sq_eq_zero_iff.mp h1, h2, sq_eq_zero_iff.mp h3⟩)
    · exact Or.inl ⟨h1, sq_eq_zero_iff.mp h2, sq_eq_zero_iff.mp h3⟩
  rcases hcases with ⟨hI, hJ0, hK0⟩ | ⟨hI0, hJ, hK0⟩ | ⟨hI0, hJ0, hK⟩
  · rcases sq_eq_one_iff.mp hI with h1 | hm1
    exacts [Or.inl (Subtype.ext (by ext <;> simp [hre0, h1, hJ0, hK0])),
      Or.inr (Or.inl (Subtype.ext (by ext <;> simp [Unitary.coe_neg, hre0, hm1, hJ0, hK0])))]
  · rcases sq_eq_one_iff.mp hJ with h1 | hm1
    exacts [Or.inr (Or.inr (Or.inl (Subtype.ext (by ext <;> simp [hre0, hI0, h1, hK0])))),
      Or.inr (Or.inr (Or.inr (Or.inl
        (Subtype.ext (by ext <;> simp [Unitary.coe_neg, hre0, hI0, hm1, hK0])))))]
  · rcases sq_eq_one_iff.mp hK with h1 | hm1
    exacts [Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Subtype.ext (by ext <;> simp [hre0, hI0, hJ0, h1])))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.mpr
        (Subtype.ext (by ext <;> simp [Unitary.coe_neg, hre0, hI0, hJ0, hm1])))))))]

private lemma mem_binaryTetrahedral_of_coord_sq {q : unitary ℍ[ℝ]}
    (c0 : (q : ℍ[ℝ]).re ^ 2 = 0 ∨ (q : ℍ[ℝ]).re ^ 2 = 1 ∨ (q : ℍ[ℝ]).re ^ 2 = 1 / 4)
    (c1 : (q : ℍ[ℝ]).imI ^ 2 = 0 ∨ (q : ℍ[ℝ]).imI ^ 2 = 1 ∨ (q : ℍ[ℝ]).imI ^ 2 = 1 / 4)
    (c2 : (q : ℍ[ℝ]).imJ ^ 2 = 0 ∨ (q : ℍ[ℝ]).imJ ^ 2 = 1 ∨ (q : ℍ[ℝ]).imJ ^ 2 = 1 / 4)
    (c3 : (q : ℍ[ℝ]).imK ^ 2 = 0 ∨ (q : ℍ[ℝ]).imK ^ 2 = 1 ∨ (q : ℍ[ℝ]).imK ^ 2 = 1 / 4) :
    q ∈ binaryTetrahedralSubgroup := by
  have hn := (mem_unitary_iff_normSq_eq_one q.1).mp q.2; rw [normSq_def'] at hn
  have hnegT : ∀ {u : unitary ℍ[ℝ]}, u ∈ binaryTetrahedralSubgroup →
      -u ∈ binaryTetrahedralSubgroup := fun {u} hu ↦ by
    rw [show -u = (-1 : unitary ℍ[ℝ]) * u from Subtype.ext (by ext <;> simp [Unitary.coe_neg])]
    exact mul_mem neg_one_mem_binaryTetrahedralSubgroup hu
  rcases c0 with h0 | h1 | h4
  · rcases pure_mem_S6_of_coord_sq (sq_eq_zero_iff.mp h0) c1 c2 c3 with
        rfl | rfl | rfl | rfl | rfl | hnk
    exacts [unitI_mem_T, hnegT unitI_mem_T, unitJ_mem_T, hnegT unitJ_mem_T, unitK_mem_T,
      Set.mem_singleton_iff.mp hnk ▸ hnegT unitK_mem_T]
  · have hI0 : (q : ℍ[ℝ]).imI = 0 := by nlinarith [sq_nonneg q.1.imJ, sq_nonneg q.1.imK]
    have hJ0 : (q : ℍ[ℝ]).imJ = 0 := by nlinarith [sq_nonneg q.1.imI, sq_nonneg q.1.imK]
    have hK0 : (q : ℍ[ℝ]).imK = 0 := by nlinarith [sq_nonneg q.1.imI, sq_nonneg q.1.imJ]
    rcases sq_eq_one_iff.mp h1 with hp | hm
    · rw [show q = 1 from Subtype.ext (by ext <;> simp [hp, hI0, hJ0, hK0])]; exact one_mem _
    · rw [show q = -1 from Subtype.ext (by ext <;> simp [Unitary.coe_neg, hm, hI0, hJ0, hK0])]
      exact neg_one_mem_binaryTetrahedralSubgroup
  · have hc : (q : ℍ[ℝ]).imI ^ 2 = 1 / 4 ∧ (q : ℍ[ℝ]).imJ ^ 2 = 1 / 4 ∧
        (q : ℍ[ℝ]).imK ^ 2 = 1 / 4 := by
      rcases c1 with h1 | h1 | h1 <;> rcases c2 with h2 | h2 | h2 <;>
        rcases c3 with h3 | h3 | h3 <;> try (exfalso; nlinarith)
      exact ⟨h1, h2, h3⟩
    rcases sq_eq_one_iff.mp (by linarith : (2 * (q : ℍ[ℝ]).re) ^ 2 = 1) with hp | hm
    · have hq : q = halfQuat (decide (0 < (q : ℍ[ℝ]).imI), decide (0 < (q : ℍ[ℝ]).imJ),
          decide (0 < (q : ℍ[ℝ]).imK)) := Subtype.ext (Quaternion.ext _ _
        (by dsimp [halfQuat]; linarith) (halfSign_decide_of_sq hc.1).symm
        (halfSign_decide_of_sq hc.2.1).symm (halfSign_decide_of_sq hc.2.2).symm)
      rw [hq]; exact halfQuat_mem_binaryTetrahedral _
    · have hnq : (-1 : unitary ℍ[ℝ]) * q =
          halfQuat (decide (0 < -(q : ℍ[ℝ]).imI), decide (0 < -(q : ℍ[ℝ]).imJ),
            decide (0 < -(q : ℍ[ℝ]).imK)) := Subtype.ext (by
        rw [Submonoid.coe_mul, Unitary.coe_neg, OneMemClass.coe_one, neg_one_mul]
        exact Quaternion.ext _ _ (by dsimp [halfQuat]; linarith)
          (halfSign_decide_of_sq (by rw [imI_neg, neg_sq]; exact hc.1)).symm
          (halfSign_decide_of_sq (by rw [imJ_neg, neg_sq]; exact hc.2.1)).symm
          (halfSign_decide_of_sq (by rw [imK_neg, neg_sq]; exact hc.2.2)).symm)
      have hmem : (-1 : unitary ℍ[ℝ]) * q ∈ binaryTetrahedralSubgroup :=
        hnq ▸ halfQuat_mem_binaryTetrahedral _
      rw [show q = (-1 : unitary ℍ[ℝ]) * ((-1 : unitary ℍ[ℝ]) * q) from Subtype.ext (by simp)]
      exact mul_mem neg_one_mem_binaryTetrahedralSubgroup hmem

/-! ### 2. Quaternion Frame Alignment and Normalizer of `Q₈` -/

private lemma re_conj_unitary (p q : unitary ℍ[ℝ]) :
    ((p * q * p⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]).re = (q : ℍ[ℝ]).re := by
  have hp := (mem_unitary_iff_normSq_eq_one p.1).mp p.2
  rw [normSq_def'] at hp
  calc ((p * q * p⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]).re
      = (p.1.re ^ 2 + p.1.imI ^ 2 + p.1.imJ ^ 2 + p.1.imK ^ 2) * q.1.re := by
          rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
          simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star]; ring
    _ = (q : ℍ[ℝ]).re := by rw [hp, one_mul]

private lemma re_eq_zero_of_sq_eq_neg_one {q : unitary ℍ[ℝ]} (hq : q ^ 2 = -1) :
    (q : ℍ[ℝ]).re = 0 := by
  have hnorm : (q : ℍ[ℝ]).re ^ 2 + (q : ℍ[ℝ]).imI ^ 2 + (q : ℍ[ℝ]).imJ ^ 2 +
      (q : ℍ[ℝ]).imK ^ 2 = 1 := by
    simpa [normSq_def'] using (mem_unitary_iff_normSq_eq_one q.1).mp q.2
  have hre : ((q ^ 2 : unitary ℍ[ℝ]) : ℍ[ℝ]).re = -1 := by
    rw [hq, Unitary.coe_neg, OneMemClass.coe_one, re_neg, re_one]
  rw [SubmonoidClass.coe_pow, sq, re_mul] at hre; nlinarith

private lemma exists_conj_unitI_unitJ_of_anticomm {i' j' : unitary ℍ[ℝ]}
    (hi2 : i' ^ 2 = -1) (hj2 : j' ^ 2 = -1)
    (hij : (i' : ℍ[ℝ]) * (j' : ℍ[ℝ]) = -((j' : ℍ[ℝ]) * (i' : ℍ[ℝ]))) :
    ∃ p : unitary ℍ[ℝ], p * i' * p⁻¹ = unitI ∧ p * j' * p⁻¹ = unitJ := by
  set u₁ : Fin 3 → ℝ := vecOfQuat i'.1
  set u₂ : Fin 3 → ℝ := vecOfQuat j'.1
  set u₃ : Fin 3 → ℝ := u₁ ⨯₃ u₂
  have hi_pure : pureOfVec u₁ = i'.1 := pureOfVec_vecOfQuat (re_eq_zero_of_sq_eq_neg_one hi2)
  have hj_pure : pureOfVec u₂ = j'.1 := pureOfVec_vecOfQuat (re_eq_zero_of_sq_eq_neg_one hj2)
  have hu₁_norm : u₁ 0 ^ 2 + u₁ 1 ^ 2 + u₁ 2 ^ 2 = 1 := by
    have h := (mem_unitary_iff_normSq_eq_one i'.1).mp i'.2
    rw [← hi_pure, normSq_pureOfVec] at h; simpa [dotProduct, Fin.sum_univ_three, sq] using h
  have hu₂_norm : u₂ 0 ^ 2 + u₂ 1 ^ 2 + u₂ 2 ^ 2 = 1 := by
    have h := (mem_unitary_iff_normSq_eq_one j'.1).mp j'.2
    rw [← hj_pure, normSq_pureOfVec] at h; simpa [dotProduct, Fin.sum_univ_three, sq] using h
  have hu₁₂_orth : u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1 + u₁ 2 * u₂ 2 = 0 := by
    have hre := congrArg QuaternionAlgebra.re hij
    rw [← hi_pure, ← hj_pure, pureOfVec_mul_pureOfVec, pureOfVec_mul_pureOfVec] at hre
    simp only [re_neg, dotProduct, Fin.sum_univ_three] at hre; linarith
  have hlagrange : (u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1) ^ 2 + (u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2) ^ 2 +
      (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) ^ 2 = 1 := by
    calc (u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1) ^ 2 + (u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2) ^ 2 +
            (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) ^ 2
        = (u₁ 0 ^ 2 + u₁ 1 ^ 2 + u₁ 2 ^ 2) * (u₂ 0 ^ 2 + u₂ 1 ^ 2 + u₂ 2 ^ 2) -
            (u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1 + u₁ 2 * u₂ 2) ^ 2 := by ring
      _ = 1 := by rw [hu₁_norm, hu₂_norm, hu₁₂_orth]; norm_num
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![u₁ 0, u₂ 0, u₃ 0], ![u₁ 1, u₂ 1, u₃ 1], ![u₁ 2, u₂ 2, u₃ 2]]
  have hM_so3 : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨(_root_.Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_, ?_⟩
    · ext a b; fin_cases a <;> fin_cases b
      · suffices u₁ 0 * u₁ 0 + u₁ 1 * u₁ 1 + u₁ 2 * u₁ 2 = 1 by
          simpa [M, Matrix.mul_apply, Fin.sum_univ_three] using this
        nlinarith [hu₁_norm]
      · simpa [M, Matrix.mul_apply, Fin.sum_univ_three] using hu₁₂_orth
      · simp [M, u₃, cross_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
      · suffices u₂ 0 * u₁ 0 + u₂ 1 * u₁ 1 + u₂ 2 * u₁ 2 = 0 by
          simpa [M, Matrix.mul_apply, Fin.sum_univ_three] using this
        linarith [hu₁₂_orth]
      · suffices u₂ 0 * u₂ 0 + u₂ 1 * u₂ 1 + u₂ 2 * u₂ 2 = 1 by
          simpa [M, Matrix.mul_apply, Fin.sum_univ_three] using this
        nlinarith [hu₂_norm]
      · simp [M, u₃, cross_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
      · simp [M, u₃, cross_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
      · simp [M, u₃, cross_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
      · suffices u₃ 0 ^ 2 + u₃ 1 ^ 2 + u₃ 2 ^ 2 = 1 by
          simpa [M, Matrix.mul_apply, Fin.sum_univ_three, sq] using this
        simpa [u₃, cross_apply] using hlagrange
    · rw [Matrix.det_fin_three]
      suffices M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
          M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
          M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) = 1 by linarith
      calc M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
              M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
              M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)
          = (u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1) ^ 2 + (u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2) ^ 2 +
              (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) ^ 2 := by simp [M, u₃, cross_apply]; ring
        _ = 1 := hlagrange
  obtain ⟨p, hp⟩ := toSO3Hom_surjective ⟨M, hM_so3⟩
  have hrot : rotMatrix p.1 = M := (toSO3Hom_val p).symm.trans (congrArg Subtype.val hp)
  have hp_star : star p.1 = (p⁻¹ : unitary ℍ[ℝ]).1 := by
    rw [← Unitary.star_eq_inv, Unitary.coe_star]
  have hp_i : p * unitI * p⁻¹ = i' := Subtype.ext (by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← hp_star,
      show (unitI : ℍ[ℝ]) = pureOfVec ![1, 0, 0] by ext <;> simp [pureOfVec_def],
      ← pureOfVec_rotMatrix_mulVec, hrot, ← hi_pure]
    congr 1; ext r; fin_cases r <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  have hp_j : p * unitJ * p⁻¹ = j' := Subtype.ext (by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← hp_star,
      show (unitJ : ℍ[ℝ]) = pureOfVec ![0, 1, 0] by ext <;> simp [pureOfVec_def],
      ← pureOfVec_rotMatrix_mulVec, hrot, ← hj_pure]
    congr 1; ext r; fin_cases r <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  exact ⟨p⁻¹, by rw [← hp_i]; group, by rw [← hp_j]; group⟩

private lemma mem_binaryOctahedral_of_norm_units {q : unitary ℍ[ℝ]}
    (hi : q * unitI * q⁻¹ ∈ ({unitI, -unitI, unitJ, -unitJ, unitK, -unitK} : Set (unitary ℍ[ℝ])))
    (hj : q * unitJ * q⁻¹ ∈ ({unitI, -unitI, unitJ, -unitJ, unitK, -unitK} : Set (unitary ℍ[ℝ]))) :
    q ∈ binaryOctahedralSubgroup := by
  have hT_le_O := binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup
  have hω_mem : hurwitzOmega ∈ binaryOctahedralSubgroup :=
    hT_le_O hurwitzOmega_mem_binaryTetrahedral
  have hi_mem : unitI ∈ binaryOctahedralSubgroup := hT_le_O unitI_mem_T
  have hj_mem : unitJ ∈ binaryOctahedralSubgroup := hT_le_O unitJ_mem_T
  have hω_j : hurwitzOmega * unitJ * hurwitzOmega⁻¹ = unitK := Subtype.ext (by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
    ext <;> simp; norm_num)
  have hω_k : hurwitzOmega * unitK * hurwitzOmega⁻¹ = unitI := Subtype.ext (by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
    ext <;> simp; norm_num)
  have hω2_j : hurwitzOmega ^ 2 * unitJ * (hurwitzOmega ^ 2)⁻¹ = unitI := by
    rw [show hurwitzOmega ^ 2 * unitJ * (hurwitzOmega ^ 2)⁻¹ =
      hurwitzOmega * (hurwitzOmega * unitJ * hurwitzOmega⁻¹) * hurwitzOmega⁻¹ by rw [sq]; group,
      hω_j, hω_k]
  have hex1 : ∃ t₁ ∈ binaryOctahedralSubgroup,
      (t₁ * q) * unitI * (t₁ * q)⁻¹ = unitI ∨ (t₁ * q) * unitI * (t₁ * q)⁻¹ = -unitI := by
    have hconj_mul : ∀ a : unitary ℍ[ℝ],
        (a * q) * unitI * (a * q)⁻¹ = a * (q * unitI * q⁻¹) * a⁻¹ := fun _ ↦ by group
    have hconj_neg : ∀ a b : unitary ℍ[ℝ], a * (-b) * a⁻¹ = -(a * b * a⁻¹) := fun _ _ ↦
      Subtype.ext (by simp [Unitary.coe_neg])
    rcases hi with h1 | h2 | h3 | h4 | h5 | h6
    · exact ⟨1, one_mem _, Or.inl (by simpa using h1)⟩
    · exact ⟨1, one_mem _, Or.inr (by simpa using h2)⟩
    · exact ⟨hurwitzOmega ^ 2, pow_mem hω_mem 2, Or.inl (by rw [hconj_mul, h3, hω2_j])⟩
    · exact ⟨hurwitzOmega ^ 2, pow_mem hω_mem 2,
        Or.inr (by rw [hconj_mul, h4, hconj_neg, hω2_j])⟩
    · exact ⟨hurwitzOmega, hω_mem, Or.inl (by rw [hconj_mul, h5, hω_k])⟩
    · exact ⟨hurwitzOmega, hω_mem,
        Or.inr (by rw [hconj_mul, Set.mem_singleton_iff.mp h6, hconj_neg, hω_k])⟩
  obtain ⟨t₁, ht₁, hq1⟩ := hex1
  have hj_conj_i : unitJ * (-unitI) * unitJ⁻¹ = unitI := by
    apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul, Unitary.coe_neg,
      ← Unitary.star_eq_inv, Unitary.coe_star]; ext <;> simp
  obtain ⟨t₂, ht₂, hq2_i⟩ : ∃ t₂ ∈ binaryOctahedralSubgroup,
      (t₂ * q) * unitI * (t₂ * q)⁻¹ = unitI := by
    rcases hq1 with hpos | hneg
    · exact ⟨t₁, ht₁, hpos⟩
    · refine ⟨unitJ * t₁, mul_mem hj_mem ht₁, ?_⟩
      calc (unitJ * t₁ * q) * unitI * (unitJ * t₁ * q)⁻¹
          = unitJ * ((t₁ * q) * unitI * (t₁ * q)⁻¹) * unitJ⁻¹ := by group
        _ = unitI := by rw [hneg, hj_conj_i]
  have hQ8 : ({unitI, -unitI, unitJ, -unitJ, unitK, -unitK} : Set (unitary ℍ[ℝ])) =
      {x : unitary ℍ[ℝ] | x ∈ binaryDihedralUnitarySubgroup 2 ∧ (x : ℍ[ℝ]).re = 0} := by
    have hiD : unitI ∈ binaryDihedralUnitarySubgroup 2 := by
      rw [show unitI = binaryDihedralUnitaryRotation 2 by ext <;> simp]
      exact binaryDihedralUnitaryRotation_mem 2
    have hjD : unitJ ∈ binaryDihedralUnitarySubgroup 2 := unitJ_mem_binaryDihedralUnitarySubgroup 2
    have hkD : unitK ∈ binaryDihedralUnitarySubgroup 2 := by
      rw [show unitK = unitI * unitJ by ext <;> simp]; exact mul_mem hiD hjD
    have hnegD : ∀ {u : unitary ℍ[ℝ]}, u ∈ binaryDihedralUnitarySubgroup 2 →
        -u ∈ binaryDihedralUnitarySubgroup 2 ∧ (-u : ℍ[ℝ]).re = -(u : ℍ[ℝ]).re := fun {u} hu ↦
      ⟨by rw [show -u = (-1 : unitary ℍ[ℝ]) * u from Subtype.ext (by ext <;> simp)]
          exact mul_mem (neg_one_mem_binaryDihedralUnitarySubgroup 2) hu,
       by simp⟩
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨hxD, hxre⟩ ↦ ?_⟩
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨hiD, by simp⟩, ⟨(hnegD hiD).1, by rw [Unitary.coe_neg]; simp⟩, ⟨hjD, by simp⟩,
        ⟨(hnegD hjD).1, by rw [Unitary.coe_neg]; simp⟩, ⟨hkD, by simp⟩,
        ⟨(hnegD hkD).1, by rw [Unitary.coe_neg]; simp⟩]
    · obtain ⟨_, c1, c2, c3⟩ := coord_sq_of_mem_binaryTetrahedral
        (binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup hxD)
      exact pure_mem_S6_of_coord_sq hxre c1 c2 c3
  have hO_pres : ∀ g ∈ binaryOctahedralSubgroup, ∀ u ∈
      ({unitI, -unitI, unitJ, -unitJ, unitK, -unitK} : Set (unitary ℍ[ℝ])),
      g * u * g⁻¹ ∈ ({unitI, -unitI, unitJ, -unitJ, unitK, -unitK} : Set (unitary ℍ[ℝ])) := by
    rw [hQ8]; rintro g hg u ⟨huD, hure⟩
    refine ⟨?_, by rw [re_conj_unitary, hure]⟩
    have hT_norm_D : ∀ t ∈ binaryTetrahedralSubgroup, ∀ w ∈ binaryDihedralUnitarySubgroup 2,
        t * w * t⁻¹ ∈ binaryDihedralUnitarySubgroup 2 := fun t ht w hw ↦ by
      rw [← map_ker_binaryTetrahedralCubicHom]
      let t' : binaryTetrahedralSubgroup := ⟨t, ht⟩
      let w' : binaryTetrahedralSubgroup :=
        ⟨w, binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup hw⟩
      have hw_ker : w' ∈ binaryTetrahedralCubicHom.ker := by
        rw [ker_binaryTetrahedralCubicHom]; exact hw
      refine ⟨t' * w' * t'⁻¹, ?_, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_mul, map_inv,
        MonoidHom.mem_ker.mp hw_ker, mul_one, mul_inv_cancel]
    rcases mem_binaryOctahedralSubgroup_iff.mp hg with hgT | hg_cos
    · exact hT_norm_D g hgT u huD
    · have hs_u : octahedralGen * u * octahedralGen⁻¹ ∈ binaryDihedralUnitarySubgroup 2 := by
        have huT := binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup huD
        have hcos : octahedralGen * u * octahedralGen⁻¹ ∈ binaryOctahedralSubgroup :=
          mul_mem (mul_mem octahedralGen_mem_binaryOctahedralSubgroup (hT_le_O huT))
            (inv_mem octahedralGen_mem_binaryOctahedralSubgroup)
        have hker : (⟨octahedralGen * u * octahedralGen⁻¹, hcos⟩ : binaryOctahedralSubgroup) ∈
            binaryOctahedralSignHom.ker := by
          rw [MonoidHom.mem_ker]
          change binaryOctahedralSignHom
            (⟨octahedralGen, octahedralGen_mem_binaryOctahedralSubgroup⟩ * ⟨u, hT_le_O huT⟩ *
              ⟨octahedralGen, octahedralGen_mem_binaryOctahedralSubgroup⟩⁻¹) = 1
          rw [map_mul, map_mul, map_inv,
            binaryOctahedralSignHom_apply_of_mem (q := ⟨u, hT_le_O huT⟩) huT,
            show Multiplicative.ofAdd (0 : ZMod 2) = 1 from rfl, mul_one, mul_inv_cancel]
        have ht_mem : octahedralGen * u * octahedralGen⁻¹ ∈ binaryTetrahedralSubgroup := by
          rwa [ker_binaryOctahedralSignHom, Subgroup.mem_subgroupOf] at hker
        have hqv4_all : ∀ qv : QuaternionGroup 2, qv ^ 4 = 1 := by decide
        obtain ⟨qv, hqv⟩ := (binaryDihedralUnitaryEquiv 2).surjective ⟨u, huD⟩
        have hu4 : u ^ 4 = 1 := by
          have hv := congrArg (fun z ↦ ((binaryDihedralUnitaryEquiv 2 z) : unitary ℍ[ℝ]))
            (hqv4_all qv)
          simpa [map_pow, ← Subtype.val_inj, hqv] using hv
        have hc4 : (octahedralGen * u * octahedralGen⁻¹) ^ 4 = 1 := by
          change ((MulAut.conj octahedralGen) u) ^ 4 = 1
          rw [← map_pow, hu4, map_one]
        let wT : binaryTetrahedralSubgroup := ⟨octahedralGen * u * octahedralGen⁻¹, ht_mem⟩
        have hw4 : (binaryTetrahedralCubicHom wT) ^ 4 = 1 := by
          rw [← map_pow, show wT ^ 4 = 1 from Subtype.ext
            (by rw [Subgroup.coe_pow, hc4, OneMemClass.coe_one]), map_one]
        have hw3 : (binaryTetrahedralCubicHom wT) ^ 3 = 1 := by
          have hd := orderOf_dvd_natCard (binaryTetrahedralCubicHom wT)
          rw [Nat.card_eq_fintype_card] at hd
          exact orderOf_dvd_iff_pow_eq_one.mp (hd.trans (by decide))
        have hw1 : binaryTetrahedralCubicHom wT = 1 := by
          calc binaryTetrahedralCubicHom wT
              = (binaryTetrahedralCubicHom wT) ^ 4 * ((binaryTetrahedralCubicHom wT) ^ 3)⁻¹ := by
                  group
            _ = 1 := by rw [hw4, hw3, inv_one, mul_one]
        have hmem_sub : wT ∈ binaryTetrahedralCubicHom.ker := hw1
        rwa [ker_binaryTetrahedralCubicHom, Subgroup.mem_subgroupOf] at hmem_sub
      rw [show g * u * g⁻¹ = (g * octahedralGen⁻¹) * (octahedralGen * u * octahedralGen⁻¹) *
          (g * octahedralGen⁻¹)⁻¹ by group]
      exact hT_norm_D (g * octahedralGen⁻¹) hg_cos _ hs_u
  set q₂ := t₂ * q
  have hq2_j : q₂ * unitJ * q₂⁻¹ ∈
      ({unitI, -unitI, unitJ, -unitJ, unitK, -unitK} : Set (unitary ℍ[ℝ])) := by
    rw [show q₂ * unitJ * q₂⁻¹ = t₂ * (q * unitJ * q⁻¹) * t₂⁻¹ by dsimp [q₂]; group]
    exact hO_pres t₂ ht₂ _ hj
  have hcomm_i : (q₂ : ℍ[ℝ]) * (unitI : ℍ[ℝ]) = (unitI : ℍ[ℝ]) * (q₂ : ℍ[ℝ]) :=
    congrArg Subtype.val (eq_mul_inv_iff_mul_eq.mp hq2_i.symm).symm
  have hcd : (q₂ : ℍ[ℝ]).imJ = 0 ∧ (q₂ : ℍ[ℝ]).imK = 0 := by
    have hJ := congrArg QuaternionAlgebra.imK hcomm_i
    have hK := congrArg QuaternionAlgebra.imJ hcomm_i
    simp only [imK_mul, imJ_mul, coe_unitI] at hJ hK; exact ⟨by linarith, by linarith⟩
  set a := (q₂ : ℍ[ℝ]).re; set b := (q₂ : ℍ[ℝ]).imI
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hn := (mem_unitary_iff_normSq_eq_one q₂.1).mp q₂.2
    rw [normSq_def', hcd.1, hcd.2] at hn; linarith
  have hq2_eq : (q₂ : ℍ[ℝ]) = ⟨a, b, 0, 0⟩ := by ext <;> simp [a, b, hcd.1, hcd.2]
  have hconj_j_val : ((q₂ * unitJ * q₂⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      ⟨0, 0, a ^ 2 - b ^ 2, 2 * a * b⟩ := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, hq2_eq]
    ext <;> simp <;> ring
  have hq2_mem_O : q₂ ∈ binaryOctahedralSubgroup := by
    rcases hq2_j with h1 | h2 | h3 | h4 | h5 | h6
    · exfalso
      have hv := congrArg QuaternionAlgebra.imI (hconj_j_val.symm.trans (congrArg Subtype.val h1))
      simp at hv
    · exfalso
      have hv := congrArg QuaternionAlgebra.imI (hconj_j_val.symm.trans (congrArg Subtype.val h2))
      simp [Unitary.coe_neg] at hv
    · have hvJ := congrArg QuaternionAlgebra.imJ (hconj_j_val.symm.trans (congrArg Subtype.val h3))
      simp only [coe_unitJ] at hvJ
      have hb0 : b = 0 := by nlinarith [sq_nonneg b]
      rcases sq_eq_one_iff.mp (by nlinarith : a ^ 2 = 1) with ha1 | ham1
      · rw [show q₂ = 1 from Subtype.ext (by rw [hq2_eq, ha1, hb0]; rfl)]; exact one_mem _
      · rw [show q₂ = -1 from Subtype.ext (by
          rw [hq2_eq, ham1, hb0]; ext <;> simp [Unitary.coe_neg])]
        exact neg_one_mem_binaryOctahedralSubgroup
    · have hvJ := congrArg QuaternionAlgebra.imJ (hconj_j_val.symm.trans (congrArg Subtype.val h4))
      simp only [Unitary.coe_neg, coe_unitJ, imJ_neg] at hvJ
      have ha0 : a = 0 := by nlinarith [sq_nonneg a]
      rcases sq_eq_one_iff.mp (by nlinarith : b ^ 2 = 1) with hb1 | hbm1
      · rw [show q₂ = unitI from Subtype.ext (by rw [hq2_eq, ha0, hb1]; ext <;> simp)]
        exact hi_mem
      · rw [show q₂ = (-1) * unitI from Subtype.ext (by
          rw [hq2_eq, ha0, hbm1, Submonoid.coe_mul, Unitary.coe_neg]; ext <;> simp)]
        exact mul_mem neg_one_mem_binaryOctahedralSubgroup hi_mem
    · have hvJ := congrArg QuaternionAlgebra.imJ (hconj_j_val.symm.trans (congrArg Subtype.val h5))
      have hvK := congrArg QuaternionAlgebra.imK (hconj_j_val.symm.trans (congrArg Subtype.val h5))
      simp only [coe_unitK] at hvJ hvK
      have ha2 : a ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
      have hb_eq_a : b = a := by nlinarith [sq_nonneg (a - b)]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha2 with ha_pos | ha_neg
      · rw [show q₂ = octahedralGen from
          Subtype.ext (by rw [hq2_eq, hb_eq_a, ha_pos]; ext <;> simp)]
        exact octahedralGen_mem_binaryOctahedralSubgroup
      · rw [show q₂ = (-1) * octahedralGen from Subtype.ext (by
          rw [hq2_eq, hb_eq_a, ha_neg, Submonoid.coe_mul, Unitary.coe_neg]; ext <;> simp)]
        exact mul_mem neg_one_mem_binaryOctahedralSubgroup
          octahedralGen_mem_binaryOctahedralSubgroup
    · rw [Set.mem_singleton_iff] at h6
      have hvJ := congrArg QuaternionAlgebra.imJ (hconj_j_val.symm.trans (congrArg Subtype.val h6))
      have hvK := congrArg QuaternionAlgebra.imK (hconj_j_val.symm.trans (congrArg Subtype.val h6))
      simp only [Unitary.coe_neg, coe_unitK, imJ_neg, imK_neg] at hvJ hvK
      have ha2 : a ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
      have hb_eq_na : b = -a := by nlinarith [sq_nonneg (a + b)]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha2 with ha_pos | ha_neg
      · rw [show q₂ = (-1) * (unitI * octahedralGen) from Subtype.ext (by
          rw [hq2_eq, hb_eq_na, ha_pos, Submonoid.coe_mul, Submonoid.coe_mul, Unitary.coe_neg]
          ext <;> simp)]
        exact mul_mem neg_one_mem_binaryOctahedralSubgroup
          (mul_mem hi_mem octahedralGen_mem_binaryOctahedralSubgroup)
      · rw [show q₂ = unitI * octahedralGen from Subtype.ext (by
          rw [hq2_eq, hb_eq_na, ha_neg, Submonoid.coe_mul]; ext <;> simp)]
        exact mul_mem hi_mem octahedralGen_mem_binaryOctahedralSubgroup
  rw [show q = t₂⁻¹ * q₂ by dsimp [q₂]; group]
  exact mul_mem (inv_mem ht₂) hq2_mem_O

/-! ### 3. Characterization of `binaryIcosahedralSubgroup` Above `binaryTetrahedralSubgroup` -/

private lemma re_sq_of_order_in_alt5 {q : unitary ℍ[ℝ]}
    (h : q ^ 2 = 1 ∨ q ^ 2 = -1 ∨ q ^ 3 = 1 ∨ q ^ 3 = -1 ∨ q ^ 5 = 1 ∨ q ^ 5 = -1) :
    let r := (q : ℍ[ℝ]).re
    r ^ 2 = 0 ∨ r ^ 2 = 1 ∨ r ^ 2 = 1 / 4 ∨
      r ^ 2 = (3 + Real.sqrt 5) / 8 ∨ r ^ 2 = (3 - Real.sqrt 5) / 8 := by
  intro r
  have hnorm : r ^ 2 + (q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2) = 1 := by
    have hn := (mem_unitary_iff_normSq_eq_one q.1).mp q.2
    rw [normSq_def'] at hn; dsimp [r]; linarith
  have hch : q.1 * q.1 = (2 * r) • q.1 - 1 := by
    ext
    · simp only [re_mul, Quaternion.re_sub, Quaternion.re_smul, re_one, smul_eq_mul]
      dsimp [r]; linarith
    all_goals simp [smul_eq_mul, r]; ring
  have hpow3 : ((q ^ 3 : unitary ℍ[ℝ]) : ℍ[ℝ]) = (4 * r ^ 2 - 1) • q.1 - (2 * r) • (1 : ℍ[ℝ]) := by
    rw [SubmonoidClass.coe_pow, show q.1 ^ 3 = (q.1 * q.1) * q.1 by rw [pow_succ, sq], hch, sub_mul,
      smul_mul_assoc, one_mul, hch, smul_sub, smul_smul]
    ext <;> simp [smul_eq_mul] <;> ring
  have hpow5 : ((q ^ 5 : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      (16 * r ^ 4 - 12 * r ^ 2 + 1) • q.1 - (8 * r ^ 3 - 4 * r) • (1 : ℍ[ℝ]) := by
    have hp2 : ((q ^ 2 : unitary ℍ[ℝ]) : ℍ[ℝ]) = (2 * r) • q.1 - 1 := by
      rw [SubmonoidClass.coe_pow, sq, hch]
    rw [show ((q ^ 5 : unitary ℍ[ℝ]) : ℍ[ℝ]) =
        ((q ^ 3 : unitary ℍ[ℝ]) : ℍ[ℝ]) * ((q ^ 2 : unitary ℍ[ℝ]) : ℍ[ℝ]) by
        rw [← Submonoid.coe_mul, ← pow_add],
      hpow3, hp2, sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, hch]
    ext <;> simp [smul_eq_mul] <;> ring
  by_cases him0 : q.1.imI = 0 ∧ q.1.imJ = 0 ∧ q.1.imK = 0
  · right; left; rw [him0.1, him0.2.1, him0.2.2] at hnorm; linarith
  · have hpure_zero : ∀ c d : ℝ, c • q.1 - d • (1 : ℍ[ℝ]) = 1 ∨
        c • q.1 - d • (1 : ℍ[ℝ]) = -1 → c = 0 := fun c d hcd ↦ by
      have hi : c * q.1.imI = 0 ∧ c * q.1.imJ = 0 ∧ c * q.1.imK = 0 := by
        rcases hcd with h1 | h1 <;> exact ⟨by simpa using congrArg QuaternionAlgebra.imI h1,
          by simpa using congrArg QuaternionAlgebra.imJ h1,
          by simpa using congrArg QuaternionAlgebra.imK h1⟩
      by_contra hc0
      exact him0 ⟨(mul_eq_zero.mp hi.1).resolve_left hc0,
        (mul_eq_zero.mp hi.2.1).resolve_left hc0, (mul_eq_zero.mp hi.2.2).resolve_left hc0⟩
    have hpow_or : ∀ {n : ℕ}, q ^ n = 1 ∨ q ^ n = -1 →
        ((q ^ n : unitary ℍ[ℝ]) : ℍ[ℝ]) = 1 ∨ ((q ^ n : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 := by
      rintro n (h1 | hm1)
      exacts [Or.inl (congrArg Subtype.val h1),
        Or.inr (by rw [hm1, Unitary.coe_neg, OneMemClass.coe_one])]
    have h5_case : q ^ 5 = 1 ∨ q ^ 5 = -1 →
        r ^ 2 = (3 + Real.sqrt 5) / 8 ∨ r ^ 2 = (3 - Real.sqrt 5) / 8 := fun h5 ↦ by
      have hc0 := hpure_zero (16 * r ^ 4 - 12 * r ^ 2 + 1) (8 * r ^ 3 - 4 * r)
        ((hpow_or h5).imp (hpow5.symm.trans ·) (hpow5.symm.trans ·))
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp (show (8 * r ^ 2 - 3) ^ 2 = (Real.sqrt 5) ^ 2 by
        rw [Real.sq_sqrt (by norm_num)]; linarith)).imp (by intro; linarith) (by intro; linarith)
    rcases h with h2_1 | h2_m1 | h3_1 | h3_m1 | h5_1 | h5_m1
    · rcases (sq_eq_one_iff_unitary q).mp h2_1 with rfl | rfl
      · right; left; dsimp [r]; norm_num
      · right; left; dsimp [r]; simp [Unitary.coe_neg]
    · left; rw [show r = 0 from re_eq_zero_of_sq_eq_neg_one h2_m1]; ring
    · right; right; left; linarith [hpure_zero (4 * r ^ 2 - 1) (2 * r)
        ((hpow_or (Or.inl h3_1)).imp (hpow3.symm.trans ·) (hpow3.symm.trans ·))]
    · right; right; left; linarith [hpure_zero (4 * r ^ 2 - 1) (2 * r)
        ((hpow_or (Or.inr h3_m1)).imp (hpow3.symm.trans ·) (hpow3.symm.trans ·))]
    · exact Or.inr (Or.inr (Or.inr (h5_case (Or.inl h5_1))))
    · exact Or.inr (Or.inr (Or.inr (h5_case (Or.inr h5_m1))))

private lemma binaryIcosahedral_of_superset_tetrahedral
    {H₀ : Subgroup (unitary ℍ[ℝ])} [Finite H₀] (hcard : Nat.card H₀ = 120)
    (hT_le : binaryTetrahedralSubgroup ≤ H₀)
    (heA5 : Nonempty (H₀.map toSO3Hom ≃* alternatingGroup (Fin 5))) :
    Nonempty (H₀ ≃* binaryIcosahedralSubgroup) := by
  obtain ⟨eA5⟩ := heA5
  have hall_ord : ∀ σ : alternatingGroup (Fin 5),
      σ = 1 ∨ σ ^ 2 = 1 ∨ σ ^ 3 = 1 ∨ σ ^ 5 = 1 := fun σ ↦ by
    have hsum : σ.1.cycleType.sum ≤ 5 := by simpa using Equiv.Perm.sum_cycleType_le σ.1
    have hsign : (-1 : ℤˣ) ^ (σ.1.cycleType.sum + σ.1.cycleType.card) = 1 := by
      rw [← Equiv.Perm.sign_of_cycleType]; exact Equiv.Perm.mem_alternatingGroup.mp σ.2
    have hpow : ∀ {k : ℕ}, σ.1.cycleType.lcm = k → σ ^ k = 1 := fun {k} hk ↦
      Subtype.ext (by
        rw [Subgroup.coe_pow, OneMemClass.coe_one, ← hk, Equiv.Perm.lcm_cycleType,
          pow_orderOf_eq_one])
    obtain ⟨l, hl_raw⟩ := Quotient.exists_rep σ.1.cycleType
    have hl : (l : Multiset ℕ) = σ.1.cycleType := hl_raw
    have hmem : ∀ x ∈ l, 2 ≤ x := fun x hx ↦
      Equiv.Perm.two_le_of_mem_cycleType (hl ▸ Multiset.mem_coe.mpr hx)
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · left; exact Subtype.ext (Equiv.Perm.cycleType_eq_zero.mp hl.symm)
    · have ha2 : 2 ≤ a := hmem a (by simp)
      have hsum' : a ≤ 5 := by simpa [← hl] using hsum
      have hsign' : (-1 : ℤˣ) ^ (a + 1) = 1 := by simpa [← hl] using hsign
      interval_cases a
      · exact absurd hsign' (by decide)
      · right; right; left; exact hpow (by rw [← hl]; decide)
      · exact absurd hsign' (by decide)
      · right; right; right; exact hpow (by rw [← hl]; decide)
    · have ha2 : 2 ≤ a := hmem a (by simp)
      have hb2 : 2 ≤ b := hmem b (by simp)
      have hsum' : a + b ≤ 5 := by simpa [← hl] using hsum
      have hsign' : (-1 : ℤˣ) ^ (a + b + 2) = 1 := by simpa [← hl] using hsign
      have ha3 : a ≤ 3 := by omega
      have hb3 : b ≤ 3 := by omega
      interval_cases a <;> interval_cases b
      · right; left; exact hpow (by rw [← hl]; decide)
      · exact absurd hsign' (by decide)
      · exact absurd hsign' (by decide)
      · omega
    · exfalso
      have ha2 : 2 ≤ a := hmem a (by simp)
      have hb2 : 2 ≤ b := hmem b (by simp)
      have hc2 : 2 ≤ c := hmem c (by simp)
      have hsum' : a + (b + (c + l.sum)) ≤ 5 := by simpa [← hl] using hsum
      omega
  let isS5Sq (s : ℝ) : Prop :=
    s = 0 ∨ s = 1 ∨ s = 1 / 4 ∨ s = (3 + Real.sqrt 5) / 8 ∨ s = (3 - Real.sqrt 5) / 8
  have hre_mem : ∀ q ∈ H₀, isS5Sq ((q : ℍ[ℝ]).re ^ 2) := fun q hq ↦ by
    apply re_sq_of_order_in_alt5
    let gSO : H₀.map toSO3Hom := ⟨toSO3Hom q, Subgroup.mem_map_of_mem _ hq⟩
    rcases hall_ord (eA5 gSO) with h1 | h2 | h3 | h5
    · rcases (toSO3Hom_eq_one_iff q).mp
          (congrArg Subtype.val (eA5.injective (h1.trans eA5.map_one.symm))) with rfl | rfl
      exacts [Or.inl (one_pow 2), Or.inl ((sq_eq_one_iff_unitary (-1)).mpr (Or.inr rfl))]
    · rcases (toSO3Hom_eq_one_iff (q ^ 2)).mp (by
          simpa [map_pow] using congrArg Subtype.val
            (eA5.injective ((map_pow eA5 gSO 2).trans (h2.trans eA5.map_one.symm)))) with hp | hm
      exacts [Or.inl hp, Or.inr (Or.inl hm)]
    · rcases (toSO3Hom_eq_one_iff (q ^ 3)).mp (by
          simpa [map_pow] using congrArg Subtype.val
            (eA5.injective ((map_pow eA5 gSO 3).trans (h3.trans eA5.map_one.symm)))) with hp | hm
      exacts [Or.inr (Or.inr (Or.inl hp)), Or.inr (Or.inr (Or.inr (Or.inl hm)))]
    · rcases (toSO3Hom_eq_one_iff (q ^ 5)).mp (by
          simpa [map_pow] using congrArg Subtype.val
            (eA5.injective ((map_pow eA5 gSO 5).trans (h5.trans eA5.map_one.symm)))) with hp | hm
      exacts [Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm))))]
  have hi_H₀ : unitI ∈ H₀ := hT_le unitI_mem_T
  have hj_H₀ : unitJ ∈ H₀ := hT_le unitJ_mem_T
  have hk_H₀ : unitK ∈ H₀ := hT_le unitK_mem_T
  have hm1_H₀ : (-1 : unitary ℍ[ℝ]) ∈ H₀ := hT_le neg_one_mem_binaryTetrahedralSubgroup
  have hω_H₀ : hurwitzOmega ∈ H₀ := hT_le hurwitzOmega_mem_binaryTetrahedral
  obtain ⟨q₀, hq₀H, hq₀_notT⟩ : ∃ q₀ ∈ H₀, q₀ ∉ binaryTetrahedralSubgroup := by
    by_contra hall; push Not at hall
    have hle_card : Nat.card H₀ ≤ Nat.card binaryTetrahedralSubgroup :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hall).toEquiv.symm).trans_le
        (Nat.card_le_card_of_injective _ (Subgroup.subtype_injective _))
    rw [hcard, natCard_binaryTetrahedralSubgroup] at hle_card; omega
  have hcoords : ∀ q ∈ H₀, isS5Sq ((q : ℍ[ℝ]).re ^ 2) ∧ isS5Sq ((q : ℍ[ℝ]).imI ^ 2) ∧
      isS5Sq ((q : ℍ[ℝ]).imJ ^ 2) ∧ isS5Sq ((q : ℍ[ℝ]).imK ^ 2) := fun q hq ↦ by
    refine ⟨hre_mem q hq, ?_, ?_, ?_⟩
    · have h1 := hre_mem (unitI * q) (mul_mem hi_H₀ hq)
      rwa [show ((unitI * q : unitary ℍ[ℝ]) : ℍ[ℝ]).re = -(q : ℍ[ℝ]).imI by
        rw [Submonoid.coe_mul]; simp, neg_sq] at h1
    · have h1 := hre_mem (unitJ * q) (mul_mem hj_H₀ hq)
      rwa [show ((unitJ * q : unitary ℍ[ℝ]) : ℍ[ℝ]).re = -(q : ℍ[ℝ]).imJ by
        rw [Submonoid.coe_mul]; simp, neg_sq] at h1
    · have h1 := hre_mem (unitK * q) (mul_mem hk_H₀ hq)
      rwa [show ((unitK * q : unitary ℍ[ℝ]) : ℍ[ℝ]).re = -(q : ℍ[ℝ]).imK by
        rw [Submonoid.coe_mul]; simp, neg_sq] at h1
  have hirr5 : Irrational (Real.sqrt 5) := by
    simpa using (show Nat.Prime 5 by decide).irrational_sqrt
  have hlin_indep : ∀ a b : ℤ, (a : ℝ) + (b : ℝ) * Real.sqrt 5 = 0 → a = 0 ∧ b = 0 := by
    intro a b h; by_cases hb : b = 0
    · subst hb; rw [Int.cast_zero, zero_mul, add_zero] at h; exact ⟨by exact_mod_cast h, rfl⟩
    · exfalso; refine hirr5 ⟨-(a : ℚ) / (b : ℚ), ?_⟩
      have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      push_cast; field_simp [hbR]; linarith
  let S5Pairs : Finset (ℤ × ℤ) := {(0, 0), (8, 0), (2, 0), (3, 1), (3, -1)}
  have h5pos := Real.sqrt_pos.mpr (show (0 : ℝ) < 5 by norm_num)
  have no5 : ∀ a : ℤ, (a : ℝ) + Real.sqrt 5 = 0 → False := fun a h ↦
    absurd (hlin_indep a 1 (by push_cast; linarith)).2 (by decide)
  have henc_pair : ∀ s : ℝ, isS5Sq s →
      ∃ p ∈ S5Pairs, 8 * s = (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 5 ∧
        (p = (3, -1) ↔ s = (3 - Real.sqrt 5) / 8) ∧ (p = (3, 1) ↔ s = (3 + Real.sqrt 5) / 8) ∧
        (p = (2, 0) ↔ s = 1 / 4) ∧ (p = (0, 0) ↔ s = 0) := by
    rintro s (rfl | rfl | rfl | rfl | rfl)
    · refine ⟨(0, 0), by decide, by push_cast; ring, ?_, ?_, by norm_num, by simp⟩
      exacts [iff_of_false (by decide) fun h ↦ no5 (-3) (by push_cast; linarith),
        iff_of_false (by decide) fun h ↦ by nlinarith [h5pos]]
    · refine ⟨(8, 0), by decide, by push_cast; ring, ?_, ?_, by norm_num, by norm_num⟩
      exacts [iff_of_false (by decide) fun h ↦ no5 5 (by push_cast; linarith),
        iff_of_false (by decide) fun h ↦ no5 (-5) (by push_cast; linarith)]
    · refine ⟨(2, 0), by decide, by push_cast; ring, ?_, ?_, by simp, by norm_num⟩
      exacts [iff_of_false (by decide) fun h ↦ no5 (-1) (by push_cast; linarith),
        iff_of_false (by decide) fun h ↦ no5 1 (by push_cast; linarith)]
    · refine ⟨(3, 1), by decide, by push_cast; ring, ?_, by simp, ?_, ?_⟩
      exacts [iff_of_false (by decide) fun h ↦ by nlinarith [h5pos],
        iff_of_false (by decide) fun h ↦ no5 1 (by push_cast; linarith),
        iff_of_false (by decide) fun h ↦ by nlinarith [h5pos]]
    · refine ⟨(3, -1), by decide, by push_cast; ring, by simp, ?_, ?_, ?_⟩
      exacts [iff_of_false (by decide) fun h ↦ by nlinarith [h5pos],
        iff_of_false (by decide) fun h ↦ no5 (-1) (by push_cast; linarith),
        iff_of_false (by decide) fun h ↦ no5 (-3) (by push_cast; linarith)]
  have hex_minus :
      (q₀ : ℍ[ℝ]).re ^ 2 = (3 - Real.sqrt 5) / 8 ∨ (q₀ : ℍ[ℝ]).imI ^ 2 = (3 - Real.sqrt 5) / 8 ∨
      (q₀ : ℍ[ℝ]).imJ ^ 2 = (3 - Real.sqrt 5) / 8 ∨
      (q₀ : ℍ[ℝ]).imK ^ 2 = (3 - Real.sqrt 5) / 8 := by
    by_contra hnone; push Not at hnone
    obtain ⟨c0, c1, c2, c3⟩ := hcoords q₀ hq₀H
    obtain ⟨p0, hp0S, eq0, hm0, hp0, _, _⟩ := henc_pair _ c0
    obtain ⟨p1, hp1S, eq1, hm1, hp1, _, _⟩ := henc_pair _ c1
    obtain ⟨p2, hp2S, eq2, hm2, hp2, _, _⟩ := henc_pair _ c2
    obtain ⟨p3, hp3S, eq3, hm3, hp3, _, _⟩ := henc_pair _ c3
    have hn0 := (mem_unitary_iff_normSq_eq_one q₀.1).mp q₀.2; rw [normSq_def'] at hn0
    have hsum_b : p0.2 + p1.2 + p2.2 + p3.2 = 0 :=
      (hlin_indep (p0.1 + p1.1 + p2.1 + p3.1 - 8) (p0.2 + p1.2 + p2.2 + p3.2)
        (by push_cast; linarith)).2
    have hnonneg : ∀ p ∈ S5Pairs, p ≠ (3, -1) → 0 ≤ p.2 := by decide
    have h0_ge := hnonneg p0 hp0S (mt hm0.mp hnone.1)
    have h1_ge := hnonneg p1 hp1S (mt hm1.mp hnone.2.1)
    have h2_ge := hnonneg p2 hp2S (mt hm2.mp hnone.2.2.1)
    have h3_ge := hnonneg p3 hp3S (mt hm3.mp hnone.2.2.2)
    have hrat : ∀ s : ℝ, isS5Sq s → s ≠ (3 + Real.sqrt 5) / 8 → s ≠ (3 - Real.sqrt 5) / 8 →
        s = 0 ∨ s = 1 ∨ s = 1 / 4 := by
      rintro s (h | h | h | h | h) hnp hnm
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h), absurd h hnp, absurd h hnm]
    exact hq₀_notT (mem_binaryTetrahedral_of_coord_sq
      (hrat _ c0 (mt hp0.mpr (fun h ↦ by rw [h] at hsum_b; omega)) hnone.1)
      (hrat _ c1 (mt hp1.mpr (fun h ↦ by rw [h] at hsum_b; omega)) hnone.2.1)
      (hrat _ c2 (mt hp2.mpr (fun h ↦ by rw [h] at hsum_b; omega)) hnone.2.2.1)
      (hrat _ c3 (mt hp3.mpr (fun h ↦ by rw [h] at hsum_b; omega)) hnone.2.2.2))
  obtain ⟨q₁, hq₁H, hq₁_re_sq⟩ : ∃ q₁ ∈ H₀, (q₁ : ℍ[ℝ]).re ^ 2 = (3 - Real.sqrt 5) / 8 := by
    rcases hex_minus with h0 | h1 | h2 | h3
    · exact ⟨q₀, hq₀H, h0⟩
    · refine ⟨unitI * q₀, mul_mem hi_H₀ hq₀H, ?_⟩
      rwa [show ((unitI * q₀ : unitary ℍ[ℝ]) : ℍ[ℝ]).re = -(q₀ : ℍ[ℝ]).imI by
        rw [Submonoid.coe_mul]; simp, neg_sq]
    · refine ⟨unitJ * q₀, mul_mem hj_H₀ hq₀H, ?_⟩
      rwa [show ((unitJ * q₀ : unitary ℍ[ℝ]) : ℍ[ℝ]).re = -(q₀ : ℍ[ℝ]).imJ by
        rw [Submonoid.coe_mul]; simp, neg_sq]
    · refine ⟨unitK * q₀, mul_mem hk_H₀ hq₀H, ?_⟩
      rwa [show ((unitK * q₀ : unitary ℍ[ℝ]) : ℍ[ℝ]).re = -(q₀ : ℍ[ℝ]).imK by
        rw [Submonoid.coe_mul]; simp, neg_sq]
  obtain ⟨q₂, hq₂H, hq₂_re⟩ : ∃ q₂ ∈ H₀, (q₂ : ℍ[ℝ]).re = (Real.sqrt 5 - 1) / 4 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        (show (q₁ : ℍ[ℝ]).re ^ 2 = ((Real.sqrt 5 - 1) / 4) ^ 2 by
          rw [hq₁_re_sq]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring) with hp | hm
    · exact ⟨q₁, hq₁H, hp⟩
    · refine ⟨(-1) * q₁, mul_mem hm1_H₀ hq₁H, ?_⟩
      rw [Submonoid.coe_mul, Unitary.coe_neg, OneMemClass.coe_one, neg_one_mul, re_neg, hm, neg_neg]
  have hsum_im : (q₂ : ℍ[ℝ]).imI ^ 2 + (q₂ : ℍ[ℝ]).imJ ^ 2 + (q₂ : ℍ[ℝ]).imK ^ 2 =
      (5 + Real.sqrt 5) / 8 := by
    have hn := (mem_unitary_iff_normSq_eq_one q₂.1).mp q₂.2; rw [normSq_def'] at hn
    linarith [show (q₂ : ℍ[ℝ]).re ^ 2 = (3 - Real.sqrt 5) / 8 by
      rw [hq₂_re]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring]
  have hex_zero : (q₂ : ℍ[ℝ]).imI = 0 ∨ (q₂ : ℍ[ℝ]).imJ = 0 ∨ (q₂ : ℍ[ℝ]).imK = 0 := by
    obtain ⟨_, c1, c2, c3⟩ := hcoords q₂ hq₂H
    obtain ⟨p1, hp1S, eq1, _, _, _, hz1⟩ := henc_pair _ c1
    obtain ⟨p2, hp2S, eq2, _, _, _, hz2⟩ := henc_pair _ c2
    obtain ⟨p3, hp3S, eq3, _, _, _, hz3⟩ := henc_pair _ c3
    have h := hlin_indep (p1.1 + p2.1 + p3.1 - 5) (p1.2 + p2.2 + p3.2 - 1) (by push_cast; linarith)
    have hhas0 : ∀ p1 ∈ S5Pairs, ∀ p2 ∈ S5Pairs, ∀ p3 ∈ S5Pairs, p1.1 + p2.1 + p3.1 = 5 →
        p1.2 + p2.2 + p3.2 = 1 → p1 = (0, 0) ∨ p2 = (0, 0) ∨ p3 = (0, 0) := by decide
    rcases hhas0 p1 hp1S p2 hp2S p3 hp3S (by omega) (by omega) with h1 | h2 | h3
    exacts [Or.inl (sq_eq_zero_iff.mp (hz1.mp h1)), Or.inr (Or.inl (sq_eq_zero_iff.mp (hz2.mp h2))),
      Or.inr (Or.inr (sq_eq_zero_iff.mp (hz3.mp h3)))]
  have hω_conj : ∀ q : unitary ℍ[ℝ], ((hurwitzOmega * q * hurwitzOmega⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      ⟨(q : ℍ[ℝ]).re, (q : ℍ[ℝ]).imK, (q : ℍ[ℝ]).imI, (q : ℍ[ℝ]).imJ⟩ := fun q ↦ by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
    ext <;> simp <;> ring
  obtain ⟨q₃, hq₃H, hq₃_re, hq₃_K⟩ :
      ∃ q₃ ∈ H₀, (q₃ : ℍ[ℝ]).re = (Real.sqrt 5 - 1) / 4 ∧ (q₃ : ℍ[ℝ]).imK = 0 := by
    rcases hex_zero with hI0 | hJ0 | hK0
    · exact ⟨hurwitzOmega * (hurwitzOmega * q₂ * hurwitzOmega⁻¹) * hurwitzOmega⁻¹,
        mul_mem (mul_mem hω_H₀ (mul_mem (mul_mem hω_H₀ hq₂H) (inv_mem hω_H₀))) (inv_mem hω_H₀),
        by rw [hω_conj, hω_conj, hq₂_re], by rw [hω_conj, hω_conj, hI0]⟩
    · exact ⟨hurwitzOmega * q₂ * hurwitzOmega⁻¹, mul_mem (mul_mem hω_H₀ hq₂H) (inv_mem hω_H₀),
        by rw [hω_conj, hq₂_re], by rw [hω_conj, hJ0]⟩
    · exact ⟨q₂, hq₂H, hq₂_re, hK0⟩
  have hsum_IJ : (q₃ : ℍ[ℝ]).imI ^ 2 + (q₃ : ℍ[ℝ]).imJ ^ 2 = (5 + Real.sqrt 5) / 8 := by
    have hn := (mem_unitary_iff_normSq_eq_one q₃.1).mp q₃.2; rw [normSq_def', hq₃_K] at hn
    linarith [show (q₃ : ℍ[ℝ]).re ^ 2 = (3 - Real.sqrt 5) / 8 by
      rw [hq₃_re]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring]
  have hIJ_cases : ((q₃ : ℍ[ℝ]).imI ^ 2 = (3 + Real.sqrt 5) / 8 ∧ (q₃ : ℍ[ℝ]).imJ ^ 2 = 1 / 4) ∨
      ((q₃ : ℍ[ℝ]).imI ^ 2 = 1 / 4 ∧ (q₃ : ℍ[ℝ]).imJ ^ 2 = (3 + Real.sqrt 5) / 8) := by
    obtain ⟨_, c1, c2, _⟩ := hcoords q₃ hq₃H
    obtain ⟨p1, hp1S, eq1, _, hp1_31, hp1_20, _⟩ := henc_pair _ c1
    obtain ⟨p2, hp2S, eq2, _, hp2_31, hp2_20, _⟩ := henc_pair _ c2
    have h := hlin_indep (p1.1 + p2.1 - 5) (p1.2 + p2.2 - 1) (by push_cast; linarith)
    have hpair_dec : ∀ p1 ∈ S5Pairs, ∀ p2 ∈ S5Pairs, p1.1 + p2.1 = 5 → p1.2 + p2.2 = 1 →
        (p1 = (3, 1) ∧ p2 = (2, 0)) ∨ (p1 = (2, 0) ∧ p2 = (3, 1)) := by decide
    rcases hpair_dec p1 hp1S p2 hp2S (by omega) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Or.inl ⟨hp1_31.mp h1, hp2_20.mp h2⟩, Or.inr ⟨hp1_20.mp h1, hp2_31.mp h2⟩]
  have h_eq_I : ∀ (K : Subgroup (unitary ℍ[ℝ])) [Finite K], Nat.card K = 120 →
      binaryTetrahedralSubgroup ≤ K → (∃ g ∈ K, (g : ℍ[ℝ]).re = (Real.sqrt 5 - 1) / 4 ∧
        (g : ℍ[ℝ]).imI ^ 2 = (3 + Real.sqrt 5) / 8 ∧
        (g : ℍ[ℝ]).imJ ^ 2 = 1 / 4 ∧ (g : ℍ[ℝ]).imK = 0) → K = binaryIcosahedralSubgroup := by
    intro K _ hcardK hTK ⟨g, hgK, hgre, hgI2, hgJ2, hgK0⟩
    have hgI_eq : (g : ℍ[ℝ]).imI = (Real.sqrt 5 + 1) / 4 ∨
        (g : ℍ[ℝ]).imI = -((Real.sqrt 5 + 1) / 4) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hgI2]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring)
    have hgJ_eq : (g : ℍ[ℝ]).imJ = 1 / 2 ∨ (g : ℍ[ℝ]).imJ = -(1 / 2) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hgJ2]; norm_num)
    have hico_mem : icosahedralGen ∈ K := by
      have hconjK : ∀ {u : unitary ℍ[ℝ]}, u ∈ binaryTetrahedralSubgroup →
          icosahedralGen = u * g * u⁻¹ → icosahedralGen ∈ K := fun {u} hu heq ↦
        heq ▸ mul_mem (mul_mem (hTK hu) hgK) (inv_mem (hTK hu))
      rcases hgI_eq with hIp | hIm <;> rcases hgJ_eq with hJp | hJm
      · exact (show icosahedralGen = g from Subtype.ext
          (by ext <;> simp [hgre, hIp, hJp, hgK0])) ▸ hgK
      · exact hconjK unitI_mem_T (Subtype.ext (by
          rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
          ext <;> simp [hgre, hIp, hJm, hgK0]))
      · exact hconjK unitJ_mem_T (Subtype.ext (by
          rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
          ext <;> simp [hgre, hIm, hJp, hgK0]))
      · exact hconjK unitK_mem_T (Subtype.ext (by
          rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
          ext <;> simp [hgre, hIm, hJm, hgK0]))
    exact (Subgroup.eq_of_le_of_card_ge (fun q hq ↦ by
        obtain ⟨t, ht, m, rfl⟩ := mem_binaryIcosahedralSubgroup_iff.mp hq
        exact mul_mem (hTK ht) (pow_mem hico_mem m))
      (by rw [hcardK, natCard_binaryIcosahedralSubgroup])).symm
  rcases hIJ_cases with ⟨hI, hJ⟩ | ⟨hI, hJ⟩
  · exact ⟨MulEquiv.subgroupCongr (h_eq_I H₀ hcard hT_le ⟨q₃, hq₃H, hq₃_re, hI, hJ, hq₃_K⟩)⟩
  · let K := H₀.map (MulAut.conj octahedralGen).toMonoidHom
    let eqKH : H₀ ≃* K := MulEquiv.subgroupMap (MulAut.conj octahedralGen) H₀
    have _ : Finite K := Finite.of_equiv H₀ eqKH.toEquiv
    have hcardK : Nat.card K = 120 := (Nat.card_congr eqKH.toEquiv.symm).trans hcard
    have hTK : binaryTetrahedralSubgroup ≤ K := fun t ht ↦ by
      let tO : binaryOctahedralSubgroup :=
        ⟨t, binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup ht⟩
      let sO : binaryOctahedralSubgroup :=
        ⟨octahedralGen, octahedralGen_mem_binaryOctahedralSubgroup⟩
      have hker : sO⁻¹ * tO * sO ∈ binaryOctahedralSignHom.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv,
          binaryOctahedralSignHom_apply_of_mem (q := tO) ht,
          show Multiplicative.ofAdd (0 : ZMod 2) = 1 from rfl, mul_one, inv_mul_cancel]
      rw [ker_binaryOctahedralSignHom, Subgroup.mem_subgroupOf] at hker
      refine ⟨octahedralGen⁻¹ * t * octahedralGen, hT_le hker, ?_⟩
      change octahedralGen * (octahedralGen⁻¹ * t * octahedralGen) * octahedralGen⁻¹ = t; group
    let g₁ : unitary ℍ[ℝ] := octahedralGen * q₃ * octahedralGen⁻¹
    have hg₁K : g₁ ∈ K := ⟨q₃, hq₃H, rfl⟩
    have hg₁_val : (g₁ : ℍ[ℝ]) = ⟨(q₃ : ℍ[ℝ]).re, (q₃ : ℍ[ℝ]).imI, 0, (q₃ : ℍ[ℝ]).imJ⟩ := by
      change ((octahedralGen * q₃ * octahedralGen⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) = _
      rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp [coe_octahedralGen, hq₃_K] <;> ring_nf <;> rw [Real.sq_sqrt (by norm_num)] <;>
        ring
    let g₂ : unitary ℍ[ℝ] := hurwitzOmega * g₁ * hurwitzOmega⁻¹
    have hωK : hurwitzOmega ∈ K := hTK hurwitzOmega_mem_binaryTetrahedral
    have hg₂K : g₂ ∈ K := mul_mem (mul_mem hωK hg₁K) (inv_mem hωK)
    have hEq := h_eq_I K hcardK hTK ⟨g₂, hg₂K,
      by rw [hω_conj, hg₁_val]; exact hq₃_re,
      by rw [hω_conj, hg₁_val]; exact hJ,
      by rw [hω_conj, hg₁_val]; exact hI,
      by rw [hω_conj, hg₁_val]⟩
    exact ⟨eqKH.trans (MulEquiv.subgroupCongr hEq)⟩

/-! ### 4. Lifting Cyclic, Dihedral, and Klein-Four Configurations -/

private lemma mulEquiv_zmod_of_isCyclic {G : Type*} [Group G] [IsCyclic G] :
    Nonempty (G ≃* Multiplicative (ZMod (Nat.card G))) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  exact ⟨(zmodMulEquivOfGenerator hg rfl).symm⟩

private lemma lift_ofOrder_double {H : Subgroup (unitary ℍ[ℝ])} (hneg : (-1 : unitary ℍ[ℝ]) ∈ H)
    {g : H.map toSO3Hom} {m : ℕ} (hm1 : 1 ≤ m) (hg_ord : orderOf g = m) :
    ∃ a : H, (a.1 : unitary ℍ[ℝ]) ^ m = -1 ∧
      (⟨toSO3Hom a.1, Subgroup.mem_map_of_mem _ a.2⟩ : H.map toSO3Hom) = g ∧
      orderOf a = 2 * m := by
  obtain ⟨q₀_val, hq₀H, hq₀_eq⟩ := Subgroup.mem_map.mp g.2
  let q₀ : H := ⟨q₀_val, hq₀H⟩
  have hqm_ker : toSO3Hom (q₀.1 ^ m) = 1 := by
    have hv := congrArg Subtype.val (hg_ord ▸ pow_orderOf_eq_one g)
    rwa [Subgroup.coe_pow, ← hq₀_eq, ← map_pow] at hv
  obtain ⟨a, ha_m, ha_π⟩ : ∃ a : H, (a.1 : unitary ℍ[ℝ]) ^ m = -1 ∧
      (⟨toSO3Hom a.1, Subgroup.mem_map_of_mem _ a.2⟩ : H.map toSO3Hom) = g := by
    rcases (toSO3Hom_eq_one_iff (q₀.1 ^ m)).mp hqm_ker with h1 | hm1'
    · have hodd_m : Odd m := by
        by_contra heven; rw [Nat.not_odd_iff_even] at heven
        obtain ⟨k, rfl⟩ := heven
        have hqk_sq : (q₀.1 ^ k) ^ 2 = 1 := by rw [← pow_mul, show k * 2 = k + k by omega, h1]
        have hg_k1 : g ^ k = 1 := by
          apply Subtype.ext; rw [Subgroup.coe_pow, ← hq₀_eq, ← map_pow, OneMemClass.coe_one]
          rcases (sq_eq_one_iff_unitary (q₀.1 ^ k)).mp hqk_sq with hp | hm
          · rw [hp, map_one]
          · rw [hm]; exact (toSO3Hom_eq_one_iff (-1)).mpr (Or.inr rfl)
        have hle := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hg_k1)
        rw [hg_ord] at hle; omega
      refine ⟨⟨-1, hneg⟩ * q₀, ?_, Subtype.ext (by
        change toSO3Hom ((-1 : unitary ℍ[ℝ]) * q₀.1) = g.1
        rw [map_mul, (toSO3Hom_eq_one_iff (-1)).mpr (Or.inr rfl), one_mul, hq₀_eq])⟩
      change ((-1 : unitary ℍ[ℝ]) * q₀.1) ^ m = -1
      have hcomm_neg : Commute (-1 : unitary ℍ[ℝ]) q₀.1 := Subtype.ext (by simp [Unitary.coe_neg])
      rw [hcomm_neg.mul_pow, h1, mul_one]
      obtain ⟨k, rfl⟩ := hodd_m
      rw [pow_add, pow_mul, (sq_eq_one_iff_unitary (-1)).mpr (Or.inr rfl), one_pow, one_mul,
        pow_one]
    · exact ⟨q₀, hm1', Subtype.ext hq₀_eq⟩
  refine ⟨a, ha_m, ha_π, (orderOf_eq_iff (by omega)).mpr ⟨?_, fun d hd_lt hd_pos hd1 ↦ ?_⟩⟩
  · apply Subtype.ext; rw [Subgroup.coe_pow, mul_comm 2 m, pow_mul, ha_m]
    exact (sq_eq_one_iff_unitary (-1)).mpr (Or.inr rfl)
  · have hgd : g ^ d = 1 := by
      apply Subtype.ext
      have hv := congrArg (fun u : H ↦ toSO3Hom u.1) hd1
      rw [Subgroup.coe_pow, map_pow, OneMemClass.coe_one, map_one] at hv
      rw [Subgroup.coe_pow, ← congrArg Subtype.val ha_π, hv, OneMemClass.coe_one]
    obtain ⟨c, rfl⟩ := hg_ord ▸ orderOf_dvd_of_pow_eq_one hgd
    have hc_pos : 0 < c := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hd_pos; omega
    rw [show c = 1 by nlinarith, mul_one] at hd1
    have hv := congrArg (fun u : H ↦ (u.1 : ℍ[ℝ]).re) hd1
    rw [Subgroup.coe_pow, ha_m] at hv; simp [Unitary.coe_neg] at hv; norm_num at hv

private lemma align_kleinFour_iso {H : Subgroup (unitary ℍ[ℝ])} {K : Type*} [Group K]
    (e : H.map toSO3Hom ≃* K) {v₁ v₂ : K}
    (hv₁_ne1 : v₁ ≠ 1) (hv₂_ne1 : v₂ ≠ 1) (hv₁₂_ne1 : v₁ * v₂ ≠ 1)
    (hv₁_sq : v₁ ^ 2 = 1) (hv₂_sq : v₂ ^ 2 = 1) (hv_comm : v₁ * v₂ = v₂ * v₁) :
    ∃ p : unitary ℍ[ℝ],
      let H₀ := H.map (MulAut.conj p).toMonoidHom
      ∃ (hi : unitI ∈ H₀) (hj : unitJ ∈ H₀) (hk : unitK ∈ H₀) (eH₀ : H₀.map toSO3Hom ≃* K),
        eH₀ ⟨toSO3Hom unitI, Subgroup.mem_map_of_mem _ hi⟩ = v₁ ∧
        eH₀ ⟨toSO3Hom unitJ, Subgroup.mem_map_of_mem _ hj⟩ = v₂ ∧
        eH₀ ⟨toSO3Hom unitK, Subgroup.mem_map_of_mem _ hk⟩ = v₁ * v₂ := by
  let g₁ := (e.symm v₁).1; let g₂ := (e.symm v₂).1
  have hg₁_ne1 : g₁ ≠ 1 := fun h ↦ hv₁_ne1
    (e.symm.injective ((Subtype.ext h).trans e.symm.map_one.symm))
  have hg₂_ne1 : g₂ ≠ 1 := fun h ↦ hv₂_ne1
    (e.symm.injective ((Subtype.ext h).trans e.symm.map_one.symm))
  have hg₁₂_ne1 : g₁ * g₂ ≠ 1 := fun h ↦ hv₁₂_ne1
    (e.symm.injective ((map_mul e.symm _ _).trans ((Subtype.ext h).trans e.symm.map_one.symm)))
  have hg₁_sq : g₁ ^ 2 = 1 := by
    change ((e.symm v₁) ^ 2).1 = 1; rw [← map_pow, hv₁_sq, map_one, OneMemClass.coe_one]
  have hg₂_sq : g₂ ^ 2 = 1 := by
    change ((e.symm v₂) ^ 2).1 = 1; rw [← map_pow, hv₂_sq, map_one, OneMemClass.coe_one]
  have hcomm : g₁ * g₂ = g₂ * g₁ := by
    simpa [g₁, g₂] using congrArg Subtype.val
      ((map_mul e.symm v₁ v₂).symm.trans ((congrArg e.symm hv_comm).trans (map_mul e.symm v₂ v₁)))
  obtain ⟨i', hi'H, hi'⟩ := Subgroup.mem_map.mp (e.symm v₁).2
  obtain ⟨j', hj'H, hj'⟩ := Subgroup.mem_map.mp (e.symm v₂).2
  have hi'2 : i' ^ 2 = -1 := by
    rcases (toSO3Hom_eq_one_iff (i' ^ 2)).mp (by rw [map_pow, hi', hg₁_sq]) with h1 | hm1
    · exfalso; rcases (sq_eq_one_iff_unitary i').mp h1 with rfl | rfl
      · exact hg₁_ne1 (hi'.symm.trans toSO3Hom.map_one)
      · exact hg₁_ne1 (hi'.symm.trans ((toSO3Hom_eq_one_iff (-1)).mpr (Or.inr rfl)))
    · exact hm1
  have hj'2 : j' ^ 2 = -1 := by
    rcases (toSO3Hom_eq_one_iff (j' ^ 2)).mp (by rw [map_pow, hj', hg₂_sq]) with h1 | hm1
    · exfalso; rcases (sq_eq_one_iff_unitary j').mp h1 with rfl | rfl
      · exact hg₂_ne1 (hj'.symm.trans toSO3Hom.map_one)
      · exact hg₂_ne1 (hj'.symm.trans ((toSO3Hom_eq_one_iff (-1)).mpr (Or.inr rfl)))
    · exact hm1
  have hij_anti : (i' : ℍ[ℝ]) * (j' : ℍ[ℝ]) = -((j' : ℍ[ℝ]) * (i' : ℍ[ℝ])) := by
    rcases (toSO3Hom_eq_iff (i' * j') (j' * i')).mp
        (by rw [map_mul, map_mul, hi', hj', hcomm]) with heq | hneg'
    · exfalso
      have hsq1 : (i' * j') ^ 2 = 1 := by
        calc (i' * j') ^ 2 = i' * (j' * i') * j' := by rw [sq]; group
          _ = i' ^ 2 * j' ^ 2 := by rw [← heq, sq, sq]; group
          _ = 1 := by rw [hi'2, hj'2]; exact Subtype.ext (by simp)
      rcases (sq_eq_one_iff_unitary (i' * j')).mp hsq1 with h1 | hm1
      · exact hg₁₂_ne1 (by dsimp only [g₁, g₂]; rw [← hi', ← hj', ← map_mul, h1, map_one])
      · exact hg₁₂_ne1 (by
          dsimp only [g₁, g₂]; rw [← hi', ← hj', ← map_mul, hm1]
          exact (toSO3Hom_eq_one_iff (-1)).mpr (Or.inr rfl))
    · exact congrArg Subtype.val hneg'
  obtain ⟨p, hpi, hpj⟩ := exists_conj_unitI_unitJ_of_anticomm hi'2 hj'2 hij_anti
  set H₀ := H.map (MulAut.conj p).toMonoidHom
  have hiH₀ : unitI ∈ H₀ := ⟨i', hi'H, hpi⟩
  have hjH₀ : unitJ ∈ H₀ := ⟨j', hj'H, hpj⟩
  have hpk : p * (i' * j') * p⁻¹ = unitK := by
    calc p * (i' * j') * p⁻¹ = (p * i' * p⁻¹) * (p * j' * p⁻¹) := by group
      _ = unitK := by rw [hpi, hpj]; ext <;> simp
  have hkH₀ : unitK ∈ H₀ := ⟨i' * j', mul_mem hi'H hj'H, hpk⟩
  have hmap_conj : H₀.map toSO3Hom =
      (H.map toSO3Hom).map (MulAut.conj (toSO3Hom p)).toMonoidHom := by
    ext R; simp only [H₀, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, hR⟩ ↦
        ⟨toSO3Hom q, ⟨q, hq, rfl⟩, by rw [← hR]; simp [map_mul, map_inv]⟩,
      fun ⟨_, ⟨q, hq, rfl⟩, hR⟩ ↦
        ⟨p * q * p⁻¹, ⟨q, hq, rfl⟩, by rw [← hR]; simp [map_mul, map_inv]⟩⟩
  let eH₀ : H₀.map toSO3Hom ≃* K :=
    (MulEquiv.subgroupCongr hmap_conj).trans
      ((MulEquiv.subgroupMap (MulAut.conj (toSO3Hom p)) (H.map toSO3Hom)).symm.trans e)
  have heH₀_conj : ∀ (q : unitary ℍ[ℝ]) (hq : q ∈ H),
      eH₀ ⟨toSO3Hom (p * q * p⁻¹), Subgroup.mem_map_of_mem _ ⟨q, hq, rfl⟩⟩ =
        e ⟨toSO3Hom q, Subgroup.mem_map_of_mem _ hq⟩ := fun q hq ↦ by
    have hsub : (MulEquiv.subgroupMap (MulAut.conj (toSO3Hom p)) (H.map toSO3Hom)).symm
        ⟨toSO3Hom (p * q * p⁻¹), ⟨toSO3Hom q, ⟨q, hq, rfl⟩, by simp [map_mul, map_inv]⟩⟩ =
        ⟨toSO3Hom q, Subgroup.mem_map_of_mem _ hq⟩ := by
      apply (MulEquiv.subgroupMap (MulAut.conj (toSO3Hom p)) (H.map toSO3Hom)).injective
      rw [MulEquiv.apply_symm_apply]; apply Subtype.ext; simp [map_mul, map_inv]
    change e ((MulEquiv.subgroupMap (MulAut.conj (toSO3Hom p)) (H.map toSO3Hom)).symm
      ⟨toSO3Hom (p * q * p⁻¹), _⟩) = e ⟨toSO3Hom q, _⟩
    exact congrArg e hsub
  have heI : eH₀ ⟨toSO3Hom unitI, Subgroup.mem_map_of_mem _ hiH₀⟩ = v₁ := by
    rw [show (⟨toSO3Hom unitI, Subgroup.mem_map_of_mem _ hiH₀⟩ : H₀.map toSO3Hom) =
        ⟨toSO3Hom (p * i' * p⁻¹), Subgroup.mem_map_of_mem _ ⟨i', hi'H, rfl⟩⟩ from
        Subtype.ext (congrArg toSO3Hom hpi.symm),
      heH₀_conj i' hi'H, show (⟨toSO3Hom i', Subgroup.mem_map_of_mem _ hi'H⟩ : H.map toSO3Hom) =
        e.symm v₁ from Subtype.ext hi', e.apply_symm_apply]
  have heJ : eH₀ ⟨toSO3Hom unitJ, Subgroup.mem_map_of_mem _ hjH₀⟩ = v₂ := by
    rw [show (⟨toSO3Hom unitJ, Subgroup.mem_map_of_mem _ hjH₀⟩ : H₀.map toSO3Hom) =
        ⟨toSO3Hom (p * j' * p⁻¹), Subgroup.mem_map_of_mem _ ⟨j', hj'H, rfl⟩⟩ from
        Subtype.ext (congrArg toSO3Hom hpj.symm),
      heH₀_conj j' hj'H, show (⟨toSO3Hom j', Subgroup.mem_map_of_mem _ hj'H⟩ : H.map toSO3Hom) =
        e.symm v₂ from Subtype.ext hj', e.apply_symm_apply]
  have heK : eH₀ ⟨toSO3Hom unitK, Subgroup.mem_map_of_mem _ hkH₀⟩ = v₁ * v₂ := by
    rw [show (⟨toSO3Hom unitK, Subgroup.mem_map_of_mem _ hkH₀⟩ : H₀.map toSO3Hom) =
        ⟨toSO3Hom unitI, Subgroup.mem_map_of_mem _ hiH₀⟩ *
          ⟨toSO3Hom unitJ, Subgroup.mem_map_of_mem _ hjH₀⟩ from
        Subtype.ext (by
          change toSO3Hom unitK = toSO3Hom unitI * toSO3Hom unitJ
          rw [show unitK = unitI * unitJ by ext <;> simp, map_mul]),
      map_mul, heI, heJ]
  exact ⟨p, hiH₀, hjH₀, hkH₀, eH₀, heI, heJ, heK⟩

private lemma mem_binaryOctahedral_of_conj_kleinFour {H₀ : Subgroup (unitary ℍ[ℝ])} {K : Type*}
    [Group K] (hi : unitI ∈ H₀) (hj : unitJ ∈ H₀) (hk : unitK ∈ H₀)
    (eH₀ : H₀.map toSO3Hom ≃* K) {v₁ v₂ : K}
    (heI : eH₀ ⟨toSO3Hom unitI, Subgroup.mem_map_of_mem _ hi⟩ = v₁)
    (heJ : eH₀ ⟨toSO3Hom unitJ, Subgroup.mem_map_of_mem _ hj⟩ = v₂)
    (heK : eH₀ ⟨toSO3Hom unitK, Subgroup.mem_map_of_mem _ hk⟩ = v₁ * v₂)
    {r : unitary ℍ[ℝ]} (hr : r ∈ H₀)
    (hnorm : let σ := eH₀ ⟨toSO3Hom r, Subgroup.mem_map_of_mem _ hr⟩
      (σ * v₁ * σ⁻¹ = v₁ ∨ σ * v₁ * σ⁻¹ = v₂ ∨ σ * v₁ * σ⁻¹ = v₁ * v₂) ∧
      (σ * v₂ * σ⁻¹ = v₁ ∨ σ * v₂ * σ⁻¹ = v₂ ∨ σ * v₂ * σ⁻¹ = v₁ * v₂)) :
    r ∈ binaryOctahedralSubgroup := by
  let rSO : H₀.map toSO3Hom := ⟨toSO3Hom r, Subgroup.mem_map_of_mem _ hr⟩
  have hunit : ∀ (u : unitary ℍ[ℝ]) (hu : u ∈ H₀) (v : K),
      eH₀ ⟨toSO3Hom u, Subgroup.mem_map_of_mem _ hu⟩ = v →
      (eH₀ rSO * v * (eH₀ rSO)⁻¹ = v₁ ∨ eH₀ rSO * v * (eH₀ rSO)⁻¹ = v₂ ∨
        eH₀ rSO * v * (eH₀ rSO)⁻¹ = v₁ * v₂) →
      r * u * r⁻¹ ∈ ({unitI, -unitI, unitJ, -unitJ, unitK, -unitK} : Set (unitary ℍ[ℝ])) := by
    intro u hu v huv hv_cases
    let cSO : H₀.map toSO3Hom :=
      ⟨toSO3Hom (r * u * r⁻¹), Subgroup.mem_map_of_mem _ (mul_mem (mul_mem hr hu) (inv_mem hr))⟩
    have hc_map : eH₀ cSO = eH₀ rSO * v * (eH₀ rSO)⁻¹ := by
      rw [show cSO = rSO * ⟨toSO3Hom u, Subgroup.mem_map_of_mem _ hu⟩ * rSO⁻¹ from
        Subtype.ext (by simp [cSO, rSO, map_mul, map_inv]), map_mul, map_mul, map_inv, huv]
    rcases hv_cases with h1 | h2 | h3
    · rcases (toSO3Hom_eq_iff (r * u * r⁻¹) unitI).mp
        (congrArg Subtype.val (eH₀.injective (hc_map.trans (h1.trans heI.symm)))) with hp | hm <;>
        simp [*]
    · rcases (toSO3Hom_eq_iff (r * u * r⁻¹) unitJ).mp
        (congrArg Subtype.val (eH₀.injective (hc_map.trans (h2.trans heJ.symm)))) with hp | hm <;>
        simp [*]
    · rcases (toSO3Hom_eq_iff (r * u * r⁻¹) unitK).mp
        (congrArg Subtype.val (eH₀.injective (hc_map.trans (h3.trans heK.symm)))) with hp | hm <;>
        simp [*]
  exact mem_binaryOctahedral_of_norm_units
    (hunit unitI hi v₁ heI hnorm.1) (hunit unitJ hj v₂ heJ hnorm.2)

private lemma mem_binaryTetrahedral_of_two_sq {r qa qb : unitary ℍ[ℝ]}
    (hqaO : qa ∈ binaryOctahedralSubgroup) (hqbO : qb ∈ binaryOctahedralSubgroup)
    (hso : toSO3Hom r = toSO3Hom (qa ^ 2 * qb ^ 2)) :
    r ∈ binaryTetrahedralSubgroup := by
  have hsgn_sq : ∀ {u : unitary ℍ[ℝ]} (hu : u ∈ binaryOctahedralSubgroup),
      binaryOctahedralSignHom ⟨u ^ 2, pow_mem hu 2⟩ = 1 := fun {u} hu ↦ by
    rw [show (⟨u ^ 2, pow_mem hu 2⟩ : binaryOctahedralSubgroup) = ⟨u, hu⟩ ^ 2 from rfl, map_pow]
    rcases Multiplicative.ofAdd.surjective (binaryOctahedralSignHom ⟨u, hu⟩) with ⟨z, hz⟩
    rw [← hz]; fin_cases z <;> rfl
  have hprod_T : qa ^ 2 * qb ^ 2 ∈ binaryTetrahedralSubgroup := by
    let uO : binaryOctahedralSubgroup := ⟨qa ^ 2, pow_mem hqaO 2⟩ * ⟨qb ^ 2, pow_mem hqbO 2⟩
    have hker : uO ∈ binaryOctahedralSignHom.ker := by
      rw [MonoidHom.mem_ker, map_mul, hsgn_sq hqaO, hsgn_sq hqbO, mul_one]
    rwa [ker_binaryOctahedralSignHom, Subgroup.mem_subgroupOf] at hker
  rcases (toSO3Hom_eq_iff r (qa ^ 2 * qb ^ 2)).mp hso with rfl | hneg_r
  · exact hprod_T
  · rw [hneg_r, show -(qa ^ 2 * qb ^ 2) = (-1) * (qa ^ 2 * qb ^ 2) by simp]
    exact mul_mem neg_one_mem_binaryTetrahedralSubgroup hprod_T

private lemma natCard_ker_eq_two {M : Subgroup (unitary ℍ[ℝ])} {Q : Type*} [Group Q]
    (π : M →* Q) (hm1 : (-1 : unitary ℍ[ℝ]) ∈ M)
    (hker_iff : ∀ k : M, π k = 1 ↔ toSO3Hom k.1 = 1) :
    Nat.card π.ker = 2 := by
  classical
  have hne : (1 : M) ≠ ⟨-1, hm1⟩ := fun h ↦ by
    have hv := congrArg (fun x : M ↦ (x.1 : ℍ[ℝ]).re) h; simp [Unitary.coe_neg] at hv
    norm_num at hv
  let f2 : Bool ≃ π.ker :=
    { toFun := fun b ↦ if b then ⟨1, π.map_one⟩ else
        ⟨⟨-1, hm1⟩, (hker_iff _).mpr ((toSO3Hom_eq_one_iff (-1)).mpr (Or.inr rfl))⟩
      invFun := fun k ↦ decide (k.1 = 1)
      left_inv := fun b ↦ by cases b <;> simp [hne.symm]
      right_inv := fun k ↦ by
        rcases (toSO3Hom_eq_one_iff k.1.1).mp ((hker_iff k.1).mp k.2) with hp | hm
        · have hk1 : k.1 = 1 := Subtype.ext hp
          apply Subtype.ext; simp [hk1]
        · have hkm1 : k.1 = ⟨-1, hm1⟩ := Subtype.ext hm
          apply Subtype.ext; simp [hkm1, hne.symm] }
  rw [← Nat.card_congr f2]; simp

/-! ### 5. Main Classification Theorems -/

/-- **Klein's classification of finite subgroups of `unitary ℍ[ℝ]`**: every finite subgroup
`H ≤ unitary ℍ[ℝ]` is isomorphic to a cyclic group `Multiplicative (ZMod n)` (`n ≥ 1`), a
generalized quaternion (dicyclic) group `QuaternionGroup n` (`n ≥ 2`),
`binaryTetrahedralSubgroup`, `binaryOctahedralSubgroup`, or `binaryIcosahedralSubgroup`. -/
theorem klein_finite_subgroup_unitary_classification
    (H : Subgroup (unitary ℍ[ℝ])) [Finite H] :
    (∃ n : ℕ, 1 ≤ n ∧ Nonempty (H ≃* Multiplicative (ZMod n))) ∨
    (∃ n : ℕ, 2 ≤ n ∧ Nonempty (H ≃* QuaternionGroup n)) ∨
    Nonempty (H ≃* binaryTetrahedralSubgroup) ∨
    Nonempty (H ≃* binaryOctahedralSubgroup) ∨
    Nonempty (H ≃* binaryIcosahedralSubgroup) := by
  let _ : Fintype H := by classical exact Fintype.ofFinite H
  set G := H.map toSO3Hom
  let πH : H →* G :=
    { toFun := fun q ↦ ⟨toSO3Hom q.1, Subgroup.mem_map_of_mem _ q.2⟩
      map_one' := Subtype.ext toSO3Hom.map_one
      map_mul' := fun a b ↦ Subtype.ext (toSO3Hom.map_mul a.1 b.1) }
  have hπH_surj : Function.Surjective πH := fun ⟨_, q, hq, rfl⟩ ↦ ⟨⟨q, hq⟩, rfl⟩
  let _ : Finite G := Finite.of_surjective πH hπH_surj
  by_cases hneg : (-1 : unitary ℍ[ℝ]) ∉ H
  · left
    have hπH_inj : Function.Injective πH := by
      rw [injective_iff_map_eq_one]; intro q hq
      rcases (toSO3Hom_eq_one_iff q.1).mp (congrArg Subtype.val hq) with hq1 | hqm1
      · exact Subtype.ext hq1
      · exact absurd (hqm1 ▸ q.2) hneg
    let eqHG : H ≃* G := by classical exact MulEquiv.ofBijective πH ⟨hπH_inj, hπH_surj⟩
    have hodd : ¬ 2 ∣ Nat.card H := fun hd2 ↦ by
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 hd2
      have hz2 : (z : unitary ℍ[ℝ]) ^ 2 = 1 := by
        have h := pow_orderOf_eq_one z; rw [hz] at h; exact congrArg Subtype.val h
      rcases (sq_eq_one_iff_unitary z.1).mp hz2 with hz1 | hzm1
      · have : z = 1 := Subtype.ext hz1; rw [this, orderOf_one] at hz; omega
      · exact hneg (hzm1 ▸ z.2)
    have hcard_eq : Nat.card G = Nat.card H := Nat.card_congr eqHG.symm.toEquiv
    rcases Matrix.specialOrthogonalGroup.klein_finite_subgroup_classification G with
        ⟨n, hn1, ⟨eZ⟩⟩ | ⟨n, hn2, ⟨eD⟩⟩ | heA4 | heS4 | heA5
    · exact ⟨n, hn1, ⟨eqHG.trans eZ⟩⟩
    · exfalso; have _ : NeZero n := ⟨by omega⟩; apply hodd
      rw [← hcard_eq, Nat.card_congr eD.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]
      exact ⟨n, rfl⟩
    · obtain ⟨eA4⟩ := heA4; exfalso; apply hodd
      rw [← hcard_eq, Nat.card_congr eA4.toEquiv, nat_card_alternatingGroup, Nat.card_fin]; decide
    · obtain ⟨eS4⟩ := heS4; exfalso; apply hodd
      rw [← hcard_eq, Nat.card_congr eS4.toEquiv, Nat.card_perm, Nat.card_fin]; decide
    · obtain ⟨eA5⟩ := heA5; exfalso; apply hodd
      rw [← hcard_eq, Nat.card_congr eA5.toEquiv, nat_card_alternatingGroup, Nat.card_fin]; decide
  · push Not at hneg
    have hker_card : Nat.card πH.ker = 2 :=
      natCard_ker_eq_two πH hneg fun _ ↦ Subtype.ext_iff
    have hcard_H : Nat.card H = 2 * Nat.card G := by
      have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup πH.ker
      have hq_eq : Nat.card (H ⧸ πH.ker) = Nat.card G := by
        classical exact Nat.card_congr <|
          (QuotientGroup.quotientKerEquivOfSurjective πH hπH_surj).toEquiv
      rw [hq_eq, hker_card] at hm; omega
    rcases Matrix.specialOrthogonalGroup.klein_finite_subgroup_classification G with
        ⟨m, hm1, ⟨eZ⟩⟩ | ⟨m, hm2, ⟨eD⟩⟩ | heA4 | heS4 | heA5
    · left
      have _ : NeZero m := ⟨by omega⟩
      have _ : IsCyclic G := eZ.symm.isCyclic.mp inferInstance
      obtain ⟨g₀, hg₀_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
      have hmG : Nat.card G = m := by
        rw [Nat.card_congr eZ.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
          ZMod.card]
      obtain ⟨gen, _, _, hord_gen⟩ := lift_ofOrder_double hneg hm1 (hg₀_ord.trans hmG)
      have hz_top : Subgroup.zpowers gen = ⊤ :=
        Subgroup.eq_of_le_of_card_ge le_top
          (by rw [Nat.card_zpowers, hord_gen, Subgroup.card_top, hcard_H, hmG])
      have : IsCyclic H := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨gen, hz_top⟩
      exact ⟨Nat.card H, by omega, mulEquiv_zmod_of_isCyclic⟩
    · right; left; classical
      have _ : NeZero m := ⟨by omega⟩
      have _ : NeZero (2 * m) := ⟨by omega⟩
      let gr : G := eD.symm (.r 1); let gs : G := eD.symm (.sr 0)
      have hgr_ord : orderOf gr = m :=
        (orderOf_injective eD.symm.toMonoidHom eD.symm.injective (.r 1)).trans
          DihedralGroup.orderOf_r_one
      have hgs_ne1 : gs ≠ 1 := fun h1 ↦ by
        cases eD.symm.injective (h1.trans eD.symm.map_one.symm)
      have hsr_sq : (DihedralGroup.sr (0 : ZMod m)) * DihedralGroup.sr 0 = 1 := by
        rw [DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero]
      have hgs_sq : gs ^ 2 = 1 := by
        dsimp [gs]; rw [← map_pow, sq, hsr_sq, map_one]
      have hgs_conj : gs * gr * gs⁻¹ = gr⁻¹ := by
        dsimp [gr, gs]; rw [← map_inv, ← map_mul, ← map_mul, ← map_inv]; congr 1
        rw [inv_eq_of_mul_eq_one_right hsr_sq, DihedralGroup.sr_mul_r, zero_add,
          DihedralGroup.sr_mul_sr, zero_sub]
        exact (inv_eq_of_mul_eq_one_right
          (by rw [DihedralGroup.r_mul_r, add_neg_cancel, DihedralGroup.r_zero])).symm
      obtain ⟨a, ha_m, ha_π, ha_ord⟩ := lift_ofOrder_double hneg (by omega) hgr_ord
      obtain ⟨x, hx_π⟩ := hπH_surj gs
      have hx_sq : (x.1 : unitary ℍ[ℝ]) ^ 2 = -1 := by
        have hp : πH (x ^ 2) = 1 := by rw [map_pow, hx_π, hgs_sq]
        have hp_val : toSO3Hom (x.1 ^ 2) = 1 := by simpa [πH, map_pow] using congrArg Subtype.val hp
        rcases (toSO3Hom_eq_one_iff (x.1 ^ 2)).mp hp_val with hp1 | hm1'
        · exfalso; rcases (sq_eq_one_iff_unitary x.1).mp hp1 with hx1 | hxm1
          · exact hgs_ne1 (hx_π.symm.trans (Subtype.ext (by simp [πH, hx1])))
          · exact hgs_ne1 (hx_π.symm.trans (Subtype.ext (by
              simp [πH, hxm1, (toSO3Hom_eq_one_iff (-1)).mpr (Or.inr rfl)])))
        · exact hm1'
      have hxa_conj : x⁻¹ * a * x = a⁻¹ := by
        have hso : toSO3Hom ((x⁻¹ * a * x).1) = toSO3Hom ((a⁻¹).1) := by
          have hp : πH (x⁻¹ * a * x) = πH a⁻¹ := by
            rw [map_mul, map_mul, map_inv, map_inv, hx_π, show πH a = gr from ha_π]
            have hgs_inv : gs⁻¹ = gs := inv_eq_of_mul_eq_one_right (by rwa [← sq])
            rw [hgs_inv] at hgs_conj ⊢; exact hgs_conj
          exact congrArg Subtype.val hp
        rcases (toSO3Hom_eq_iff (x⁻¹ * a * x).1 (a⁻¹).1).mp hso with heq | hneg_eq
        · exact Subtype.ext heq
        · exfalso
          have hre_conj : ((x⁻¹ * a * x).1 : ℍ[ℝ]).re = (a.1 : ℍ[ℝ]).re := by
            rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
              show x.1⁻¹ * a.1 * x.1 = x.1⁻¹ * a.1 * (x.1⁻¹)⁻¹ by group, re_conj_unitary]
          have ha_re0 : (a.1 : ℍ[ℝ]).re = 0 := by
            have hv := congrArg (fun u : unitary ℍ[ℝ] ↦ (u : ℍ[ℝ]).re) hneg_eq
            rw [Unitary.coe_neg, re_neg, Subgroup.coe_inv, ← Unitary.star_eq_inv,
              Unitary.coe_star, re_star] at hv; linarith
          have ha_sq_neg : (a.1 : unitary ℍ[ℝ]) ^ 2 = -1 := by
            apply Subtype.ext
            have hn := (mem_unitary_iff_normSq_eq_one a.1.1).mp a.1.2
            rw [normSq_def', ha_re0] at hn
            rw [SubmonoidClass.coe_pow, sq, Unitary.coe_neg, OneMemClass.coe_one]
            ext <;> simp [ha_re0] <;> linarith
          have hneg_ainv : -((a⁻¹ : H).1) = a.1 := by
            apply mul_right_cancel (b := (a⁻¹ : H).1)
            calc -((a⁻¹ : H).1) * (a⁻¹ : H).1 = -(((a⁻¹ : H).1) ^ 2) := by rw [sq, neg_mul]
              _ = -((-1 : unitary ℍ[ℝ])⁻¹) := by rw [Subgroup.coe_inv, inv_pow, ha_sq_neg]
              _ = 1 := by simp
              _ = a.1 * (a⁻¹ : H).1 := (mul_inv_cancel a.1).symm
          have hxa_comm : x.1 * a.1 = a.1 * x.1 := by
            have h1 : (x.1)⁻¹ * a.1 * x.1 = a.1 := hneg_eq.trans hneg_ainv
            calc x.1 * a.1 = x.1 * ((x.1)⁻¹ * a.1 * x.1) := by rw [h1]
              _ = a.1 * x.1 := by group
          have hxa_sq1 : (x.1 * a.1) ^ 2 = 1 := by
            calc (x.1 * a.1) ^ 2 = x.1 * (a.1 * x.1) * a.1 := by rw [sq]; group
              _ = x.1 ^ 2 * a.1 ^ 2 := by rw [← hxa_comm, sq, sq]; group
              _ = 1 := by rw [hx_sq, ha_sq_neg]; simp
          have hgsr_1 : gs * gr = 1 := by
            rw [← hx_π, ← show πH a = gr from ha_π, ← map_mul]
            rcases (sq_eq_one_iff_unitary (x.1 * a.1)).mp hxa_sq1 with hp | hm
            · exact Subtype.ext (by simp [πH, hp])
            · exact Subtype.ext (by
                simp [πH, hm, (toSO3Hom_eq_one_iff (-1)).mpr (Or.inr rfl)])
          cases eD.symm.injective
            ((map_mul eD.symm (.sr 0) (.r 1)).trans (hgsr_1.trans eD.symm.map_one.symm))
      have ha_2m : a ^ (2 * m) = 1 := ha_ord ▸ pow_orderOf_eq_one a
      have ha_zpow_eq : ∀ u v : ℤ, (u : ZMod (2 * m)) = (v : ZMod (2 * m)) → a ^ u = a ^ v := by
        intro u v huv
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at huv
        obtain ⟨c, hc⟩ := huv
        rw [show v = u + (2 * m : ℕ) * c by push_cast at hc ⊢; linarith,
          zpow_add, zpow_mul, zpow_natCast, ha_2m, one_zpow, mul_one]
      have ha_pow_x : ∀ k : ℕ, a ^ k * x = x * a ^ (-(k : ℤ)) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          have h1 : a * x = x * a⁻¹ := by
            calc a * x = x * (x⁻¹ * a * x) := by group
              _ = x * a⁻¹ := by rw [hxa_conj]
          calc a ^ (k + 1) * x = (a ^ k * x) * a⁻¹ := by rw [pow_succ, mul_assoc, h1, mul_assoc]
            _ = x * a ^ (-((k + 1 : ℕ) : ℤ)) := by
                rw [ih, mul_assoc]; congr 1; rw [← zpow_neg_one, ← zpow_add]; congr 1; push_cast
                ring
      have hx_sq_a : x * x = a ^ m := Subtype.ext (by
        rw [Subgroup.coe_mul, Subgroup.coe_pow, ← sq, hx_sq, ha_m])
      let φQ : QuaternionGroup m →* H :=
        { toFun := fun | .a i => a ^ i.val | .xa i => x * a ^ i.val
          map_one' := by change a ^ (0 : ZMod (2 * m)).val = 1; simp
          map_mul' := fun g₁ g₂ ↦ by
            rcases g₁ with i | i <;> rcases g₂ with j | j
            · dsimp only [QuaternionGroup.a_mul_a]
              rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add]
              apply ha_zpow_eq; simp
            · dsimp only [QuaternionGroup.a_mul_xa]
              rw [← mul_assoc, ha_pow_x, mul_assoc, ← zpow_natCast (a := a) j.val, ← zpow_add,
                ← zpow_natCast (a := a) (j - i).val]
              congr 1; apply ha_zpow_eq; simp [sub_eq_neg_add]
            · dsimp only [QuaternionGroup.xa_mul_a]
              rw [mul_assoc, ← zpow_natCast (a := a) i.val, ← zpow_natCast (a := a) j.val,
                ← zpow_add, ← zpow_natCast (a := a) (i + j).val]
              congr 1; apply ha_zpow_eq; simp
            · dsimp only [QuaternionGroup.xa_mul_xa]
              calc a ^ ((m : ZMod (2 * m)) + j - i).val
                  = a ^ ((m : ℤ) - (i.val : ℤ) + (j.val : ℤ)) := by
                      rw [← zpow_natCast]; apply ha_zpow_eq; simp; ring
                _ = a ^ m * (a ^ (-(i.val : ℤ)) * a ^ j.val) := by
                      rw [sub_eq_add_neg, zpow_add, zpow_add, zpow_natCast, zpow_natCast, mul_assoc]
                _ = (x * a ^ i.val) * (x * a ^ j.val) := by
                      rw [← hx_sq_a, mul_assoc x x, ← mul_assoc x (a ^ (-(i.val : ℤ))),
                        ← ha_pow_x]; group }
      have hφQ_inj : Function.Injective φQ := by
        rw [injective_iff_map_eq_one]
        rintro (i | i) h1
        · change a ^ i.val = 1 at h1
          have hdvd : 2 * m ∣ i.val := dvd_trans (by rw [ha_ord]) (orderOf_dvd_of_pow_eq_one h1)
          exact congrArg QuaternionGroup.a
            ((ZMod.val_eq_zero i).mp (Nat.eq_zero_of_dvd_of_lt hdvd i.val_lt))
        · exfalso
          have hx_pow : x = (a ^ i.val)⁻¹ := eq_inv_of_mul_eq_one_left h1
          have hgs_in : gs ∈ Subgroup.zpowers gr := by
            rw [← hx_π, hx_pow, map_inv, map_pow, show πH a = gr from ha_π]
            exact inv_mem (pow_mem (Subgroup.mem_zpowers gr) i.val)
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hgs_in
          have hd : DihedralGroup.r (k : ZMod m) = DihedralGroup.sr 0 := by
            simpa [gr, gs] using congrArg eD hk
          cases hd
      have hcard_G_2m : Nat.card G = 2 * m := by
        rw [Nat.card_congr eD.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]
      have hφQ_bij : Function.Bijective φQ :=
        (Fintype.bijective_iff_injective_and_card φQ).mpr ⟨hφQ_inj, by
          rw [QuaternionGroup.card, ← Nat.card_eq_fintype_card, hcard_H, hcard_G_2m]; ring⟩
      exact ⟨m, hm2, ⟨(MulEquiv.ofBijective φQ hφQ_bij).symm⟩⟩
    · right; right; left; obtain ⟨eA4⟩ := heA4
      let v₁ : alternatingGroup (Fin 4) :=
        ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
      let v₂ : alternatingGroup (Fin 4) :=
        ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
      obtain ⟨p, hiH₀, hjH₀, hkH₀, eH₀, heI, heJ, heK⟩ :=
        align_kleinFour_iso eA4 (v₁ := v₁) (v₂ := v₂) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      let H₀ := H.map (MulAut.conj p).toMonoidHom
      let eqHH₀ : H ≃* H₀ := MulEquiv.subgroupMap (MulAut.conj p) H
      have hcardH₀ : Nat.card H₀ = 24 := by
        rw [← Nat.card_congr eqHH₀.toEquiv, hcard_H, Nat.card_congr eA4.toEquiv,
          nat_card_alternatingGroup, Nat.card_fin]; decide
      have hv_norm : ∀ σ : alternatingGroup (Fin 4),
          (σ * v₁ * σ⁻¹ = v₁ ∨ σ * v₁ * σ⁻¹ = v₂ ∨ σ * v₁ * σ⁻¹ = v₁ * v₂) ∧
          (σ * v₂ * σ⁻¹ = v₁ ∨ σ * v₂ * σ⁻¹ = v₂ ∨ σ * v₂ * σ⁻¹ = v₁ * v₂) := by decide
      have hH₀_le_O : H₀ ≤ binaryOctahedralSubgroup := fun r hr ↦
        mem_binaryOctahedral_of_conj_kleinFour hiH₀ hjH₀ hkH₀ eH₀ heI heJ heK hr (hv_norm _)
      have h_two_sq : ∀ x : alternatingGroup (Fin 4),
          ∃ a b : alternatingGroup (Fin 4), x = a ^ 2 * b ^ 2 := by decide
      have hH₀_le_T : H₀ ≤ binaryTetrahedralSubgroup := fun q hq ↦ by
        obtain ⟨a4, b4, hab4⟩ := h_two_sq (eH₀ ⟨toSO3Hom q, Subgroup.mem_map_of_mem _ hq⟩)
        obtain ⟨qa, hqaH, hqa⟩ := Subgroup.mem_map.mp (eH₀.symm a4).2
        obtain ⟨qb, hqbH, hqb⟩ := Subgroup.mem_map.mp (eH₀.symm b4).2
        refine mem_binaryTetrahedral_of_two_sq (hH₀_le_O hqaH) (hH₀_le_O hqbH) ?_
        have h1 := congrArg (fun z ↦ (eH₀.symm z).1) hab4
        rw [eH₀.symm_apply_apply, map_mul, map_pow, map_pow, Subgroup.coe_mul, Subgroup.coe_pow,
          Subgroup.coe_pow, ← hqa, ← hqb, ← map_pow, ← map_pow, ← map_mul] at h1
        exact h1
      exact ⟨eqHH₀.trans (MulEquiv.subgroupCongr
        (Subgroup.eq_of_le_of_card_ge hH₀_le_T
          (by rw [natCard_binaryTetrahedralSubgroup, hcardH₀])))⟩
    · right; right; right; left; obtain ⟨eS4⟩ := heS4
      let v₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
      let v₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
      obtain ⟨p, hiH₀, hjH₀, hkH₀, eH₀, heI, heJ, heK⟩ :=
        align_kleinFour_iso eS4 (v₁ := v₁) (v₂ := v₂) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      let H₀ := H.map (MulAut.conj p).toMonoidHom
      let eqHH₀ : H ≃* H₀ := MulEquiv.subgroupMap (MulAut.conj p) H
      have hcardH₀ : Nat.card H₀ = 48 := by
        rw [← Nat.card_congr eqHH₀.toEquiv, hcard_H, Nat.card_congr eS4.toEquiv, Nat.card_perm,
          Nat.card_fin]; decide
      have hv_norm : ∀ σ : Equiv.Perm (Fin 4),
          (σ * v₁ * σ⁻¹ = v₁ ∨ σ * v₁ * σ⁻¹ = v₂ ∨ σ * v₁ * σ⁻¹ = v₁ * v₂) ∧
          (σ * v₂ * σ⁻¹ = v₁ ∨ σ * v₂ * σ⁻¹ = v₂ ∨ σ * v₂ * σ⁻¹ = v₁ * v₂) := by decide
      have hH₀_le_O : H₀ ≤ binaryOctahedralSubgroup := fun r hr ↦
        mem_binaryOctahedral_of_conj_kleinFour hiH₀ hjH₀ hkH₀ eH₀ heI heJ heK hr (hv_norm _)
      exact ⟨eqHH₀.trans (MulEquiv.subgroupCongr
        (Subgroup.eq_of_le_of_card_ge hH₀_le_O
          (by rw [natCard_binaryOctahedralSubgroup, hcardH₀])))⟩
    · right; right; right; right; obtain ⟨eA5⟩ := heA5
      let stab4 : Subgroup (alternatingGroup (Fin 5)) :=
        { carrier := {x | (x.1 : Equiv.Perm (Fin 5)) 4 = 4}
          one_mem' := rfl
          mul_mem' := fun {a b} ha hb ↦ by change a.1 (b.1 4) = 4; rw [hb, ha]
          inv_mem' := fun {a} ha ↦ by
            change a.1⁻¹ 4 = 4; exact Equiv.Perm.inv_eq_iff_eq.mpr ha.symm }
      let _ : DecidablePred (· ∈ stab4) := fun x ↦
        inferInstanceAs (Decidable ((x.1 : Equiv.Perm (Fin 5)) 4 = 4))
      have hstab4_card : Nat.card stab4 = 12 := by rw [Nat.card_eq_fintype_card]; decide
      let v₁ : alternatingGroup (Fin 5) :=
        ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
      let v₂ : alternatingGroup (Fin 5) :=
        ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
      obtain ⟨p, hiH₀, hjH₀, hkH₀, eH₀, heI, heJ, heK⟩ :=
        align_kleinFour_iso eA5 (v₁ := v₁) (v₂ := v₂) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      let H₀ := H.map (MulAut.conj p).toMonoidHom
      let eqHH₀ : H ≃* H₀ := MulEquiv.subgroupMap (MulAut.conj p) H
      have _ : Finite H₀ := Finite.of_equiv H eqHH₀.toEquiv
      have hcardH₀ : Nat.card H₀ = 120 := by
        rw [← Nat.card_congr eqHH₀.toEquiv, hcard_H, Nat.card_congr eA5.toEquiv,
          nat_card_alternatingGroup, Nat.card_fin]; decide
      let πH₀ : H₀ →* alternatingGroup (Fin 5) := eH₀.toMonoidHom.comp
        { toFun := fun r ↦ ⟨toSO3Hom r.1, Subgroup.mem_map_of_mem _ r.2⟩
          map_one' := Subtype.ext toSO3Hom.map_one
          map_mul' := fun a b ↦ Subtype.ext (toSO3Hom.map_mul a.1 b.1) }
      let T₀ : Subgroup (unitary ℍ[ℝ]) := (stab4.comap πH₀).map H₀.subtype
      have hT₀_le_H₀ : T₀ ≤ H₀ := by rintro _ ⟨r, _, rfl⟩; exact r.2
      have hv_norm_stab4 : ∀ σ : alternatingGroup (Fin 5), σ ∈ stab4 →
          (σ * v₁ * σ⁻¹ = v₁ ∨ σ * v₁ * σ⁻¹ = v₂ ∨ σ * v₁ * σ⁻¹ = v₁ * v₂) ∧
          (σ * v₂ * σ⁻¹ = v₁ ∨ σ * v₂ * σ⁻¹ = v₂ ∨ σ * v₂ * σ⁻¹ = v₁ * v₂) := by decide
      let mk3 (i j k : Fin 5) (hij : i ≠ j := by decide) (hjk : j ≠ k := by decide) :
          alternatingGroup (Fin 5) :=
        ⟨Equiv.swap i j * Equiv.swap j k, Equiv.Perm.mem_alternatingGroup.mpr
          (by rw [map_mul, Equiv.Perm.sign_swap hij, Equiv.Perm.sign_swap hjk]; rfl)⟩
      let S4L : List (alternatingGroup (Fin 5)) :=
        [1, mk3 0 1 2, mk3 0 2 1, mk3 0 1 3, mk3 0 3 1, mk3 0 2 3, mk3 0 3 2, mk3 1 2 3, mk3 1 3 2]
      have hS4L_prop : ∀ g ∈ S4L, g ∈ stab4 ∧ (g ^ 2) ^ 2 = g := by decide
      have h_prod_stab4 : ∀ σ : alternatingGroup (Fin 5), σ ∈ stab4 →
          ∃ x ∈ S4L, ∃ y ∈ S4L, σ = x * y := by decide
      have hT₀_le_O : T₀ ≤ binaryOctahedralSubgroup := by
        rintro _ ⟨r, hrS, rfl⟩
        exact mem_binaryOctahedral_of_conj_kleinFour hiH₀ hjH₀ hkH₀ eH₀ heI heJ heK r.2
          (hv_norm_stab4 _ hrS)
      have hm1_H₀ : (-1 : unitary ℍ[ℝ]) ∈ H₀ := ⟨-1, hneg, by simp⟩
      have hm1_S : (⟨-1, hm1_H₀⟩ : H₀) ∈ stab4.comap πH₀ := by
        change eH₀ ⟨toSO3Hom (-1), _⟩ ∈ stab4
        rw [show (⟨toSO3Hom (-1), _⟩ : H₀.map toSO3Hom) = 1 from
          Subtype.ext ((toSO3Hom_eq_one_iff (-1)).mpr (Or.inr rfl)), map_one]
        exact one_mem _
      have hlift_T₀ : ∀ {s : alternatingGroup (Fin 5)} {q : unitary ℍ[ℝ]} (hq : q ∈ H₀),
          s ∈ stab4 → toSO3Hom q = (eH₀.symm s).1 → q ∈ T₀ := fun {s q} hq hs hq_eq ↦
        ⟨⟨q, hq⟩, by
          change eH₀ ⟨toSO3Hom q, _⟩ ∈ stab4
          rw [show (⟨toSO3Hom q, _⟩ : H₀.map toSO3Hom) = eH₀.symm s from Subtype.ext hq_eq,
            eH₀.apply_symm_apply]; exact hs, rfl⟩
      have hT₀_le_T : T₀ ≤ binaryTetrahedralSubgroup := by
        rintro _ ⟨r, hrS, rfl⟩
        obtain ⟨x5, hx5L, y5, hy5L, hxy5⟩ := h_prod_stab4 _ hrS
        obtain ⟨qa, hqaH₀, hqa⟩ := Subgroup.mem_map.mp (eH₀.symm (x5 ^ 2)).2
        obtain ⟨qb, hqbH₀, hqb⟩ := Subgroup.mem_map.mp (eH₀.symm (y5 ^ 2)).2
        refine mem_binaryTetrahedral_of_two_sq
          (hT₀_le_O (hlift_T₀ hqaH₀ (pow_mem (hS4L_prop x5 hx5L).1 2) hqa))
          (hT₀_le_O (hlift_T₀ hqbH₀ (pow_mem (hS4L_prop y5 hy5L).1 2) hqb)) ?_
        have hr_eq : toSO3Hom r.1 = (eH₀.symm ((x5 ^ 2) ^ 2 * (y5 ^ 2) ^ 2)).1 :=
          (congrArg Subtype.val
            (eH₀.symm_apply_apply ⟨toSO3Hom r.1, Subgroup.mem_map_of_mem _ r.2⟩)).symm.trans
            (congrArg (fun z ↦ (eH₀.symm z).1)
              (by rw [(hS4L_prop x5 hx5L).2, (hS4L_prop y5 hy5L).2]; exact hxy5))
        have hsq_a : (eH₀.symm ((x5 ^ 2) ^ 2)).1 = toSO3Hom (qa ^ 2) :=
          (congrArg Subtype.val (map_pow eH₀.symm (x5 ^ 2) 2)).trans
            ((congrArg (· ^ 2) hqa.symm).trans (toSO3Hom.map_pow qa 2).symm)
        have hsq_b : (eH₀.symm ((y5 ^ 2) ^ 2)).1 = toSO3Hom (qb ^ 2) :=
          (congrArg Subtype.val (map_pow eH₀.symm (y5 ^ 2) 2)).trans
            ((congrArg (· ^ 2) hqb.symm).trans (toSO3Hom.map_pow qb 2).symm)
        exact hr_eq.trans ((congrArg Subtype.val (eH₀.symm.map_mul _ _)).trans
          ((congrArg₂ (· * ·) hsq_a hsq_b).trans (toSO3Hom.map_mul _ _).symm))
      let eqT₀ : stab4.comap πH₀ ≃* T₀ :=
        (stab4.comap πH₀).equivMapOfInjective H₀.subtype H₀.subtype_injective
      let πS : stab4.comap πH₀ →* stab4 :=
        { toFun := fun u ↦ ⟨πH₀ u.1, u.2⟩
          map_one' := Subtype.ext πH₀.map_one
          map_mul' := fun a b ↦ Subtype.ext (πH₀.map_mul a.1 b.1) }
      have hπS_surj : Function.Surjective πS := fun ⟨s, hs⟩ ↦ by
        obtain ⟨r, hrH₀, hr⟩ := Subgroup.mem_map.mp (eH₀.symm s).2
        have heq : πH₀ ⟨r, hrH₀⟩ = s := by
          change eH₀ ⟨toSO3Hom r, _⟩ = s
          rw [show (⟨toSO3Hom r, _⟩ : H₀.map toSO3Hom) = eH₀.symm s from Subtype.ext hr,
            eH₀.apply_symm_apply]
        exact ⟨⟨⟨r, hrH₀⟩, by rw [Subgroup.mem_comap, heq]; exact hs⟩, Subtype.ext heq⟩
      have hkerS : Nat.card (πS.comp eqT₀.symm.toMonoidHom).ker = 2 :=
        natCard_ker_eq_two _ ⟨⟨-1, hm1_H₀⟩, hm1_S, rfl⟩ fun k ↦ by
          obtain ⟨u, rfl⟩ := eqT₀.surjective k
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have h1 : πH₀ (eqT₀.symm (eqT₀ u)).1 = 1 := congrArg Subtype.val h
            rw [eqT₀.symm_apply_apply] at h1
            exact congrArg Subtype.val (eH₀.injective (h1.trans eH₀.map_one.symm))
          · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
            apply Subtype.ext; change eH₀ ⟨toSO3Hom u.1.1, _⟩ = 1
            rw [show (⟨toSO3Hom u.1.1, _⟩ : H₀.map toSO3Hom) = 1 from Subtype.ext h, map_one]
      let _ : Finite T₀ := Finite.of_injective _ (Subgroup.inclusion_injective hT₀_le_H₀)
      have hcardT₀ : Nat.card T₀ = 24 := by
        let πT₀ := πS.comp eqT₀.symm.toMonoidHom
        have hsurj : Function.Surjective πT₀ := hπS_surj.comp eqT₀.symm.surjective
        have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup πT₀.ker
        have hq_eq : Nat.card (T₀ ⧸ πT₀.ker) = Nat.card stab4 := by
          classical exact Nat.card_congr <|
            (QuotientGroup.quotientKerEquivOfSurjective πT₀ hsurj).toEquiv
        rw [hq_eq, hstab4_card, hkerS] at hm; omega
      have hT₀_eq_T : T₀ = binaryTetrahedralSubgroup :=
        Subgroup.eq_of_le_of_card_ge hT₀_le_T
          (by rw [natCard_binaryTetrahedralSubgroup, hcardT₀])
      obtain ⟨eI⟩ := binaryIcosahedral_of_superset_tetrahedral hcardH₀
        (hT₀_eq_T ▸ hT₀_le_H₀) ⟨eH₀⟩
      exact ⟨eqHH₀.trans eI⟩

end Quaternion

namespace Matrix.specialUnitaryGroup

/-- **Klein's classification of finite subgroups of `SU(2)`**: every finite subgroup
`H ≤ Matrix.specialUnitaryGroup (Fin 2) ℂ` is isomorphic to `Multiplicative (ZMod n)` (`n ≥ 1`),
`QuaternionGroup n` (`n ≥ 2`), `Quaternion.binaryTetrahedralSubgroup`,
`Quaternion.binaryOctahedralSubgroup`, or `Quaternion.binaryIcosahedralSubgroup`. -/
theorem klein_finite_subgroup_classification
    (H : Subgroup (Matrix.specialUnitaryGroup (Fin 2) ℂ)) [Finite H] :
    (∃ n : ℕ, 1 ≤ n ∧ Nonempty (H ≃* Multiplicative (ZMod n))) ∨
    (∃ n : ℕ, 2 ≤ n ∧ Nonempty (H ≃* QuaternionGroup n)) ∨
    Nonempty (H ≃* Quaternion.binaryTetrahedralSubgroup) ∨
    Nonempty (H ≃* Quaternion.binaryOctahedralSubgroup) ∨
    Nonempty (H ≃* Quaternion.binaryIcosahedralSubgroup) := by
  let eqHHq := MulEquiv.subgroupMap Quaternion.unitaryEquivSpecialUnitaryGroup.symm H
  let Hq := H.map Quaternion.unitaryEquivSpecialUnitaryGroup.symm.toMonoidHom
  have _ : Finite Hq := Finite.of_equiv H eqHHq.toEquiv
  rcases Quaternion.klein_finite_subgroup_unitary_classification Hq with
      ⟨n, hn1, ⟨e⟩⟩ | ⟨n, hn2, ⟨e⟩⟩ | heT | heO | heI
  exacts [Or.inl ⟨n, hn1, ⟨eqHHq.trans e⟩⟩, Or.inr (Or.inl ⟨n, hn2, ⟨eqHHq.trans e⟩⟩),
    Or.inr (Or.inr (Or.inl (heT.map eqHHq.trans))),
    Or.inr (Or.inr (Or.inr (Or.inl (heO.map eqHHq.trans)))),
    Or.inr (Or.inr (Or.inr (Or.inr (heI.map eqHHq.trans))))]
end Matrix.specialUnitaryGroup
end
