/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.Casson.SU2TraceVarietyBrieskorn.BrieskornCassonRokhlin
public import PaperLib.LowDimTopology.Casson.SU2TraceVarietyBrieskorn.BrieskornSeifertGroup
public import TauCeti.Algebra.Quaternion.ComplexMatrix

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Quaternion.NormForm

/-!
# Irreducible SU(2) Character Variety of Brieskorn Homology 3-Spheres

This module develops the Fintushel–Stern classification of the irreducible `SU(2)` character
variety `R^*(Σ(p, q, r))` of Brieskorn homology 3-spheres `Σ(p, q, r)` and the resulting
Casson invariant formula `λ(Σ) = -|R^*(Σ)| / 2` under standard Lean axioms.

## Main definitions

- `PaperLib.LowDimTopology.Casson.IsIrreducibleSU2Rep`,
  `PaperLib.LowDimTopology.Casson.IrreducibleSU2Rep`,
  `PaperLib.LowDimTopology.Casson.SU2RepConjugate`,
  `PaperLib.LowDimTopology.Casson.IrreducibleSU2CharacterVariety`: irreducible `SU(2)`
  representations and their `SU(2)`-conjugacy quotient on `Matrix.specialUnitaryGroup`.
- `PaperLib.LowDimTopology.Casson.IsFintushelSternTriple`,
  `PaperLib.LowDimTopology.Casson.FintushelSternTriple`: admissible Fintushel–Stern parameter
  quadruples `(sign, l₁, l₂, l₃)` and their finite cardinality `FintushelSternTriple.card`.
- `PaperLib.LowDimTopology.Casson.brieskornIrreducibleSU2EquivFintushelStern`: explicit bijection
  between `IrreducibleSU2CharacterVariety (brieskornGroup p q r b q₁ q₂ q₃)` and
  `FintushelSternTriple p q r b q₁ q₂ q₃`.
- `PaperLib.LowDimTopology.Casson.brieskornCassonInvariant`: representation-count Casson invariant
  `λ(Σ) = -|R^*(Σ)| / 2`.

## Main results

- `PaperLib.LowDimTopology.Casson.brieskorn_irreducibleSU2_classCount` and
  `PaperLib.LowDimTopology.Casson.brieskornSphere_isIntegerHomSph_and_classCount`: exact class
  count for `Σ(p, q, r)`.
- `PaperLib.LowDimTopology.Casson.fintushelStern_poincareSphere_casson`: closed forms for
  `Σ(2, 3, 5)`, `Σ(2, 3, 7)`, and `Σ(2, 3, 6k ± 1)`.
- `PaperLib.LowDimTopology.Casson.brieskornCassonInvariant_eq_surgery_and_rokhlin`: agreement with
  trefoil surgery and Rokhlin lattice invariants.

## References

- R. Fintushel and R. J. Stern (1990), *Instanton homology of Seifert fibred homology three
  spheres*, Proc. London Math. Soc. (3) 61, 109–137. DOI: `10.1112/plms/s3-61.1.109`.
- N. Saveliev (1999), *Lectures on the Topology of 3-Manifolds: An Introduction to the Casson
  Invariant*, Ch. 11–16, Walter de Gruyter, Berlin. DOI: `10.1515/9783110806359`.
- S. Akbulut and J. D. McCarthy (1990), *Casson's Invariant for Oriented Homology 3-Spheres: An
  Exposition*, Mathematical Notes 36, Princeton University Press. DOI: `10.1515/9781400860623`.
-/

public section

namespace PaperLib.LowDimTopology.Casson

open scoped Matrix Quaternion commutatorElement

/-! ## Section 1: Irreducible SU(2) Representations and Character Variety -/

/-- A homomorphism `ρ : G →* Matrix.specialUnitaryGroup (Fin 2) ℂ` is irreducible if its image
is non-abelian. -/
def IsIrreducibleSU2Rep {G : Type*} [Group G]
    (ρ : G →* Matrix.specialUnitaryGroup (Fin 2) ℂ) : Prop :=
  ¬ ∀ g₁ g₂ : G, Commute (ρ g₁) (ρ g₂)

/-- Unfolding lemma for `IsIrreducibleSU2Rep`. -/
theorem isIrreducibleSU2Rep_iff {G : Type*} [Group G]
    (ρ : G →* Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    IsIrreducibleSU2Rep ρ ↔ ¬ ∀ g₁ g₂ : G, Commute (ρ g₁) (ρ g₂) := by rfl

/-- Irreducibility is equivalent to non-abelian image in `unitary ℍ[ℝ]`. -/
theorem isIrreducibleSU2Rep_iff_quaternion {G : Type*} [Group G]
    (ρ : G →* Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    IsIrreducibleSU2Rep ρ ↔ ¬ ∀ g₁ g₂ : G,
      Commute (Quaternion.unitaryEquivSpecialUnitaryGroup.symm (ρ g₁))
        (Quaternion.unitaryEquivSpecialUnitaryGroup.symm (ρ g₂)) := by
  simp only [isIrreducibleSU2Rep_iff]
  refine not_congr ⟨fun h g₁ g₂ ↦
    (h g₁ g₂).map Quaternion.unitaryEquivSpecialUnitaryGroup.symm.toMonoidHom, fun h g₁ g₂ ↦ ?_⟩
  simpa using (h g₁ g₂).map Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom

/-- Conjugating an `SU(2)` representation by `U ∈ SU(2)` preserves irreducibility. -/
theorem isIrreducibleSU2Rep_conj {G : Type*} [Group G]
    {ρ : G →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hρ : IsIrreducibleSU2Rep ρ) (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    IsIrreducibleSU2Rep ((MulAut.conj U).toMonoidHom.comp ρ) := by
  intro hcomm; apply hρ; intro g₁ g₂
  exact (MulAut.conj U).injective (by rw [map_mul, map_mul]; exact (hcomm g₁ g₂).eq)

/-- Subtype of irreducible `SU(2)` representations of a group `G`. -/
abbrev IrreducibleSU2Rep (G : Type*) [Group G] : Type _ :=
  { ρ : G →* Matrix.specialUnitaryGroup (Fin 2) ℂ // IsIrreducibleSU2Rep ρ }

/-- Conjugacy relation on irreducible `SU(2)` representations. -/
def SU2RepConjugate {G : Type*} [Group G] (ρ₁ ρ₂ : IrreducibleSU2Rep G) : Prop :=
  ∃ U : Matrix.specialUnitaryGroup (Fin 2) ℂ, ∀ g : G, ρ₂.1 g = U * ρ₁.1 g * U⁻¹

/-- Unfolding lemma for `SU2RepConjugate`. -/
theorem su2RepConjugate_iff {G : Type*} [Group G] (ρ₁ ρ₂ : IrreducibleSU2Rep G) :
    SU2RepConjugate ρ₁ ρ₂ ↔
      ∃ U : Matrix.specialUnitaryGroup (Fin 2) ℂ, ∀ g : G, ρ₂.1 g = U * ρ₁.1 g * U⁻¹ := by rfl

/-- `SU2RepConjugate` is an equivalence relation on `IrreducibleSU2Rep G`. -/
theorem su2RepConjugate_equivalence (G : Type*) [Group G] :
    Equivalence (SU2RepConjugate (G := G)) where
  refl ρ := ⟨1, fun g ↦ by simp⟩
  symm := by rintro ρ₁ ρ₂ ⟨U, hU⟩; refine ⟨U⁻¹, fun g ↦ ?_⟩; rw [hU g]; group
  trans := by
    rintro ρ₁ ρ₂ ρ₃ ⟨U₁, hU₁⟩ ⟨U₂, hU₂⟩; refine ⟨U₂ * U₁, fun g ↦ ?_⟩
    rw [hU₂ g, hU₁ g]; group

/-- Setoid of `SU(2)` conjugacy on irreducible `SU(2)` representations. -/
def su2RepConjSetoid (G : Type*) [Group G] : Setoid (IrreducibleSU2Rep G) where
  r := SU2RepConjugate; iseqv := su2RepConjugate_equivalence G

/-- The irreducible `SU(2)` character variety `R^*(G) = Hom_{irr}(G, SU(2)) / SU(2)`. -/
abbrev IrreducibleSU2CharacterVariety (G : Type*) [Group G] : Type _ :=
  Quotient (su2RepConjSetoid G)

private lemma commute_brieskorn_of_genX_commute {p q r : ℕ} {b q₁ q₂ q₃ : ℤ} {G : Type*} [Group G]
    (ρ : brieskornGroup p q r b q₁ q₂ q₃ →* G)
    (hx : ∀ i j : Fin 3, Commute (ρ (brieskornGenX i)) (ρ (brieskornGenX j))) :
    ∀ g₁ g₂ : brieskornGroup p q r b q₁ q₂ q₃, Commute (ρ g₁) (ρ g₂) := by
  have hch : ∀ i : Fin 3, Commute (ρ (brieskornGenX i)) (ρ brieskornGenH) := fun i ↦ by
    have hc := congrArg ρ ((Subgroup.mem_center_iff.mp
      (brieskorn_h_mem_center (p := p) (q := q) (r := r) (b := b)
        (q₁ := q₁) (q₂ := q₂) (q₃ := q₃))) (brieskornGenX i))
    rw [map_mul, map_mul] at hc; exact hc
  have hcomm_gen : ∀ a c : BrieskornGen,
      Commute (ρ (PresentedGroup.of a)) (ρ (PresentedGroup.of c)) := by
    rintro (i | _) (j | _)
    · simpa only [← brieskornGenX_def] using hx i j
    · simpa only [← brieskornGenX_def, ← brieskornGenH_def] using hch i
    · simpa only [← brieskornGenX_def, ← brieskornGenH_def] using (hch j).symm
    · rfl
  let mk : FreeGroup BrieskornGen →* brieskornGroup p q r b q₁ q₂ q₃ := PresentedGroup.mk _
  have hcomm_left : ∀ a w, Commute (ρ (PresentedGroup.of a)) (ρ (mk w)) := fun a w ↦
    FreeGroup.induction_on w (by rw [map_one, map_one]; exact Commute.one_right _)
      (fun c ↦ hcomm_gen a c) (fun _ ih ↦ by rw [map_inv, map_inv]; exact ih.inv_right)
      (fun _ _ ih₁ ih₂ ↦ by rw [map_mul, map_mul]; exact ih₁.mul_right ih₂)
  intro g₁ g₂; obtain ⟨w₁, rfl⟩ := QuotientGroup.mk_surjective g₁
  obtain ⟨w₂, rfl⟩ := QuotientGroup.mk_surjective g₂
  change Commute (ρ (mk w₁)) (ρ (mk w₂))
  exact FreeGroup.induction_on w₁ (by rw [map_one, map_one]; exact Commute.one_left _)
    (fun a ↦ hcomm_left a w₂) (fun _ ih ↦ by rw [map_inv, map_inv]; exact ih.inv_left)
    (fun _ _ ih₁ ih₂ ↦ by rw [map_mul, map_mul]; exact ih₁.mul_left ih₂)

/-- An `SU(2)` representation of `brieskornGroup` is irreducible if and only if its values on the
three exceptional fiber generators `brieskornGenX j` do not all commute pairwise. -/
theorem isIrreducibleSU2Rep_brieskorn_iff {p q r : ℕ} {b q₁ q₂ q₃ : ℤ}
    (ρ : brieskornGroup p q r b q₁ q₂ q₃ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    IsIrreducibleSU2Rep ρ ↔
      ¬ ∀ i j : Fin 3, Commute (ρ (brieskornGenX i)) (ρ (brieskornGenX j)) := by
  rw [isIrreducibleSU2Rep_iff]
  exact not_congr ⟨fun h i j ↦ h _ _, fun h ↦ commute_brieskorn_of_genX_commute ρ h⟩

/-! ## Section 2: Unit Quaternion Algebra, Center, and Conjugacy -/

private noncomputable def qToSU2 : unitary ℍ[ℝ] ≃* Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  Quaternion.unitaryEquivSpecialUnitaryGroup

private def pureDot (u v : ℍ[ℝ]) : ℝ := u.imI * v.imI + u.imJ * v.imJ + u.imK * v.imK

private lemma pure_mul_self_eq_neg_normSq (v : ℍ[ℝ]) (hv : v.re = 0) :
    v * v = ((-Quaternion.normSq v : ℝ) : ℍ[ℝ]) := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
    Quaternion.imK_coe, Quaternion.normSq_def', hv] <;> ring

private lemma pure_unit_sq (v : ℍ[ℝ]) (hv : v.re = 0) (hn : Quaternion.normSq v = 1) :
    v * v = -1 := by rw [pure_mul_self_eq_neg_normSq v hv, hn]; simp

private lemma pure_mul_re (u v : ℍ[ℝ]) (hu : u.re = 0) (hv : v.re = 0) :
    (u * v).re = -pureDot u v := by simp [pureDot, hu, hv]; ring

private lemma quaternion_commute_iff_cross (u v : ℍ[ℝ]) :
    u * v = v * u ↔ u.imI * v.imJ = u.imJ * v.imI ∧
      u.imJ * v.imK = u.imK * v.imJ ∧ u.imK * v.imI = u.imI * v.imK := by
  constructor
  · intro h
    have hi := congrArg QuaternionAlgebra.imI h; have hj := congrArg QuaternionAlgebra.imJ h
    have hk := congrArg QuaternionAlgebra.imK h
    simp only [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at hi hj hk
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; ext <;> simp <;> linarith

private lemma pure_collinear_of_commute (u v : ℍ[ℝ]) (hv0 : v.re = 0) (hvne : v ≠ 0)
    (hcomm : u * v = v * u) : ∃ c : ℝ, u.im = c • v.im := by
  obtain ⟨h1, h2, h3⟩ := (quaternion_commute_iff_cross u v).mp hcomm
  have hvnorm : Quaternion.normSq v ≠ 0 := mt Quaternion.normSq_eq_zero.mp hvne
  have hns : v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2 = Quaternion.normSq v := by
    simp [Quaternion.normSq_def', hv0]
  refine ⟨pureDot u v / Quaternion.normSq v, ?_⟩
  ext
  · simp
  · simp only [Quaternion.imI_im, Quaternion.imI_smul, smul_eq_mul]
    field_simp [hvnorm]; rw [← hns]; simp only [pureDot]; linear_combination v.imJ * h1 - v.imK * h3
  · simp only [Quaternion.imJ_im, Quaternion.imJ_smul, smul_eq_mul]
    field_simp [hvnorm]; rw [← hns]; simp only [pureDot]; linear_combination -v.imI * h1 +
      v.imK * h2
  · simp only [Quaternion.imK_im, Quaternion.imK_smul, smul_eq_mul]
    field_simp [hvnorm]; rw [← hns]; simp only [pureDot]; linear_combination v.imI * h3 - v.imJ * h2

private lemma quaternion_commute_of_im_collinear {u v w : ℍ[ℝ]}
    (hu : ∃ c₁ : ℝ, u.im = c₁ • w) (hv : ∃ c₂ : ℝ, v.im = c₂ • w) : u * v = v * u := by
  rcases hu with ⟨c₁, hc₁⟩; rcases hv with ⟨c₂, hc₂⟩; rw [quaternion_commute_iff_cross]
  have huI : u.imI = c₁ * w.imI := by simpa using congrArg QuaternionAlgebra.imI hc₁
  have huJ : u.imJ = c₁ * w.imJ := by simpa using congrArg QuaternionAlgebra.imJ hc₁
  have huK : u.imK = c₁ * w.imK := by simpa using congrArg QuaternionAlgebra.imK hc₁
  have hvI : v.imI = c₂ * w.imI := by simpa using congrArg QuaternionAlgebra.imI hc₂
  have hvJ : v.imJ = c₂ * w.imJ := by simpa using congrArg QuaternionAlgebra.imJ hc₂
  have hvK : v.imK = c₂ * w.imK := by simpa using congrArg QuaternionAlgebra.imK hc₂
  refine ⟨?_, ?_, ?_⟩ <;> simp [huI, huJ, huK, hvI, hvJ, hvK] <;> ring

private lemma unitary_eq_one_or_neg_one_iff_im_eq_zero (q : unitary ℍ[ℝ]) :
    ((q : ℍ[ℝ]) = 1 ∨ (q : ℍ[ℝ]) = -1) ↔ (q : ℍ[ℝ]).im = 0 := by
  constructor
  · rintro (h | h) <;> simp [h]
  · intro him
    have hI : (q : ℍ[ℝ]).imI = 0 := by simpa using congrArg QuaternionAlgebra.imI him
    have hJ : (q : ℍ[ℝ]).imJ = 0 := by simpa using congrArg QuaternionAlgebra.imJ him
    have hK : (q : ℍ[ℝ]).imK = 0 := by simpa using congrArg QuaternionAlgebra.imK him
    have hsq : (q : ℍ[ℝ]).re ^ 2 = 1 := by
      simpa [Quaternion.normSq_def', hI, hJ, hK] using Quaternion.normSq_coe_unitary_eq_one q
    rcases sq_eq_one_iff.mp hsq with hr | hr <;> [left; right] <;> ext <;> simp [hr, hI, hJ, hK]

private lemma unitary_commute_all_iff {q : unitary ℍ[ℝ]} :
    (∀ p : unitary ℍ[ℝ], Commute q p) ↔ (q : ℍ[ℝ]) = 1 ∨ (q : ℍ[ℝ]) = -1 := by
  constructor
  · intro h
    let qi : unitary ℍ[ℝ] := ⟨⟨0, 1, 0, 0⟩, by
      rw [Quaternion.mem_unitary_iff_normSq_eq_one]; simp [Quaternion.normSq_def']⟩
    let qj : unitary ℍ[ℝ] := ⟨⟨0, 0, 1, 0⟩, by
      rw [Quaternion.mem_unitary_iff_normSq_eq_one]; simp [Quaternion.normSq_def']⟩
    have hi : (q : ℍ[ℝ]) * (qi : ℍ[ℝ]) = (qi : ℍ[ℝ]) * (q : ℍ[ℝ]) := congrArg Subtype.val (h qi)
    have hj : (q : ℍ[ℝ]) * (qj : ℍ[ℝ]) = (qj : ℍ[ℝ]) * (q : ℍ[ℝ]) := congrArg Subtype.val (h qj)
    rw [quaternion_commute_iff_cross] at hi hj; simp only [qi, qj] at hi hj
    exact (unitary_eq_one_or_neg_one_iff_im_eq_zero q).mpr
      (by ext <;> simp <;> linarith [hi.1, hi.2.2, hj.1])
  · rintro (h | h) p <;> apply Subtype.ext <;> simp [h]

private lemma pure_unit_abs_dot_le_one (u v : ℍ[ℝ]) (hu0 : u.re = 0)
    (hu1 : Quaternion.normSq u = 1) (hv0 : v.re = 0) (hv1 : Quaternion.normSq v = 1) :
    |pureDot u v| ≤ 1 ∧ (|pureDot u v| = 1 ↔ u * v = v * u) := by
  have husq : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 := by
    simpa [Quaternion.normSq_def', hu0] using hu1
  have hvsq : v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2 = 1 := by
    simpa [Quaternion.normSq_def', hv0] using hv1
  have hlag : 1 - pureDot u v ^ 2 = (u.imJ * v.imK - u.imK * v.imJ) ^ 2 +
      (u.imK * v.imI - u.imI * v.imK) ^ 2 + (u.imI * v.imJ - u.imJ * v.imI) ^ 2 := by
    simp only [pureDot]; linear_combination -(v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2) * husq - hvsq
  have : pureDot u v ^ 2 ≤ 1 := by
    have hnn : 0 ≤ (u.imJ * v.imK - u.imK * v.imJ) ^ 2 + (u.imK * v.imI - u.imI * v.imK) ^ 2 +
        (u.imI * v.imJ - u.imJ * v.imI) ^ 2 := by positivity
    linarith
  refine ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, ?_⟩
  rw [quaternion_commute_iff_cross]; constructor
  · intro habs; have hsq1 : pureDot u v ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    have hsq1 : pureDot u v ^ 2 = 1 := by
      nlinarith [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2, sub_eq_zero.mpr h3]
    rw [abs_eq zero_le_one]; exact sq_eq_one_iff.mp hsq1

private lemma conj_re_eq (u q : ℍ[ℝ]) (hu : u ∈ unitary ℍ[ℝ]) : (u * q * star u).re = q.re := by
  have hns : u.re ^ 2 + u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 := by
    simpa [Quaternion.normSq_def'] using (Quaternion.mem_unitary_iff_normSq_eq_one u).mp hu
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  linear_combination q.re * hns

private lemma conj_pureDot (u a b : ℍ[ℝ]) (hu : u ∈ unitary ℍ[ℝ])
    (ha : a.re = 0) (hb : b.re = 0) : pureDot (u * a * star u) (u * b * star u) = pureDot a b := by
  have hsu : star u * u = 1 := by
    have hn : Quaternion.normSq u = 1 := (Quaternion.mem_unitary_iff_normSq_eq_one u).mp hu
    rw [Quaternion.normSq_eq_normForm] at hn; simp [hn]
  have hprod : (u * a * star u) * (u * b * star u) = u * (a * b) * star u := by
    calc _ = u * a * (star u * u) * b * star u := by simp only [mul_assoc]
      _ = u * (a * b) * star u := by rw [hsu]; simp only [mul_one, mul_assoc]
  have hre := congrArg QuaternionAlgebra.re hprod
  rw [pure_mul_re _ _ ((conj_re_eq u a hu).trans ha) ((conj_re_eq u b hu).trans hb),
    conj_re_eq u (a * b) hu, pure_mul_re _ _ ha hb] at hre; linarith

private lemma unitary_star_eq_inv (u : unitary ℍ[ℝ]) :
    ((u⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) = star (u : ℍ[ℝ]) := rfl

private lemma exists_unitary_conj_eq_i (v : ℍ[ℝ]) (hv0 : v.re = 0)
    (hv1 : Quaternion.normSq v = 1) :
    ∃ u : unitary ℍ[ℝ], (u : ℍ[ℝ]) * v * star (u : ℍ[ℝ]) = ⟨0, 1, 0, 0⟩ := by
  let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  have hqi1 : Quaternion.normSq qi = 1 := by simp [qi, Quaternion.normSq_def']
  by_cases hneg : v = -qi
  · refine ⟨⟨⟨0, 0, 1, 0⟩, by
      rw [Quaternion.mem_unitary_iff_normSq_eq_one]; simp [Quaternion.normSq_def']⟩, ?_⟩
    subst hneg; ext <;> simp [qi]
  · let z : ℍ[ℝ] := qi + v
    have hz0 : z ≠ 0 := fun hz ↦ hneg (eq_neg_of_add_eq_zero_right hz)
    have hzn : 0 < Quaternion.normSq z := lt_of_le_of_ne Quaternion.normSq_nonneg
      (mt (fun h ↦ hz0 (Quaternion.normSq_eq_zero.mp h.symm)) (by simp))
    let r : ℝ := (Real.sqrt (Quaternion.normSq z))⁻¹; let u0 : ℍ[ℝ] := r • z
    have hu_mem : u0 ∈ unitary ℍ[ℝ] := by
      rw [Quaternion.mem_unitary_iff_normSq_eq_one]
      simp only [u0, r, Quaternion.normSq_smul, inv_pow, Real.sq_sqrt hzn.le]
      field_simp [(Real.sqrt_pos.mpr hzn).ne']
    have hiz : qi * z = z * v := by
      simp only [z, mul_add, add_mul, pure_unit_sq qi rfl hqi1,
        pure_unit_sq v hv0 hv1]; exact add_comm _ _
    have husu : u0 * star u0 = 1 := by
      have hn : Quaternion.normSq u0 = 1 := (Quaternion.mem_unitary_iff_normSq_eq_one u0).mp hu_mem
      rw [Quaternion.normSq_eq_normForm] at hn; simp [hn]
    refine ⟨⟨u0, hu_mem⟩, ?_⟩
    calc u0 * v * star u0 = (r • (z * v)) * star u0 := by simp [u0]
      _ = (r • (qi * z)) * star u0 := by rw [hiz]
      _ = qi * (u0 * star u0) := by simp [u0, mul_assoc]
      _ = qi := by rw [husu, mul_one]

private lemma exists_unitary_conj_fix_i_eq_j (v : ℍ[ℝ]) (hv0 : v.re = 0) (hvI : v.imI = 0)
    (hv1 : Quaternion.normSq v = 1) :
    ∃ u : unitary ℍ[ℝ], (u : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ * star (u : ℍ[ℝ]) = ⟨0, 1, 0, 0⟩ ∧
      (u : ℍ[ℝ]) * v * star (u : ℍ[ℝ]) = ⟨0, 0, 1, 0⟩ := by
  let c := v.imJ; let s := v.imK
  have hcs : c ^ 2 + s ^ 2 = 1 := by simpa [Quaternion.normSq_def', hv0, hvI, c, s] using hv1
  by_cases hc : c = -1
  · have hs : s = 0 := by nlinarith
    refine ⟨⟨⟨0, 1, 0, 0⟩, by
      rw [Quaternion.mem_unitary_iff_normSq_eq_one]; simp [Quaternion.normSq_def']⟩, ?_⟩
    rw [show v = ⟨0, 0, -1, 0⟩ from by ext <;> simp [hv0, hvI, hc, hs, c, s]]
    constructor <;> ext <;> simp
  · have hc_gt : -1 < c := lt_of_le_of_ne (by nlinarith) (Ne.symm hc)
    let a : ℝ := Real.sqrt ((1 + c) / 2); let b : ℝ := -s / (2 * a)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have ha2 : a ^ 2 = (1 + c) / 2 := Real.sq_sqrt (by linarith)
    have hb2 : b ^ 2 = (1 - c) / 2 := by simp only [b]; field_simp [ha_pos.ne']; rw [ha2]; nlinarith
    have hab : 2 * a * b = -s := by simp only [b]; field_simp [ha_pos.ne']
    dsimp only [c, s] at ha2 hb2 hab hcs; let u0 : ℍ[ℝ] := ⟨a, b, 0, 0⟩
    refine ⟨⟨u0, by
      rw [Quaternion.mem_unitary_iff_normSq_eq_one]; simp [u0, Quaternion.normSq_def']; nlinarith⟩,
      by ext <;> simp [u0] <;> nlinarith [ha2, hb2], ?_⟩
    have hdiff : a ^ 2 - b ^ 2 = v.imJ := by linarith [ha2, hb2]
    ext <;> simp [u0, hv0, hvI]
    · linear_combination v.imJ * hdiff - v.imK * hab + hcs
    · linear_combination v.imK * hdiff + v.imJ * hab

private lemma exists_unitary_conj_std_pair (u₀ u₁ : ℍ[ℝ]) (hu₀0 : u₀.re = 0)
    (hu₀1 : Quaternion.normSq u₀ = 1) (hu₁0 : u₁.re = 0) (hu₁1 : Quaternion.normSq u₁ = 1)
    (hlt : |pureDot u₀ u₁| < 1) :
    ∃ g : unitary ℍ[ℝ], (g : ℍ[ℝ]) * u₀ * star (g : ℍ[ℝ]) = ⟨0, 1, 0, 0⟩ ∧
      (g : ℍ[ℝ]) * u₁ * star (g : ℍ[ℝ]) =
        pureDot u₀ u₁ • ⟨0, 1, 0, 0⟩ + Real.sqrt (1 - pureDot u₀ u₁ ^ 2) • ⟨0, 0, 1, 0⟩ := by
  let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩; let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩; set d := pureDot u₀ u₁
  obtain ⟨g₁, hg₁⟩ := exists_unitary_conj_eq_i u₀ hu₀0 hu₀1
  let w₁ : ℍ[ℝ] := (g₁ : ℍ[ℝ]) * u₁ * star (g₁ : ℍ[ℝ])
  have hw₁0 : w₁.re = 0 := (conj_re_eq g₁ u₁ g₁.2).trans hu₁0
  have hw₁1 : Quaternion.normSq w₁ = 1 := by
    simp [w₁, map_mul, Quaternion.normSq_star, Quaternion.normSq_coe_unitary_eq_one, hu₁1]
  have hw₁I : w₁.imI = d := by
    have hdot := conj_pureDot (g₁ : ℍ[ℝ]) u₀ u₁ g₁.2 hu₀0 hu₁0
    rw [hg₁] at hdot; simpa [pureDot, qi] using show pureDot qi w₁ = d from hdot
  have hd2_pos : 0 < 1 - d ^ 2 := by nlinarith [abs_lt.mp hlt]
  let s : ℝ := Real.sqrt (1 - d ^ 2); have hs_pos : 0 < s := Real.sqrt_pos.mpr hd2_pos
  have hs2 : s ^ 2 = 1 - d ^ 2 := Real.sq_sqrt hd2_pos.le; let e : ℍ[ℝ] := s⁻¹ • (w₁ - d • qi)
  have he1 : Quaternion.normSq e = 1 := by
    have hwsq : w₁.imI ^ 2 + w₁.imJ ^ 2 + w₁.imK ^ 2 = 1 := by
      simpa [Quaternion.normSq_def', hw₁0] using hw₁1
    rw [hw₁I] at hwsq
    have hnorm_diff : Quaternion.normSq (w₁ - d • qi) = 1 - d ^ 2 := by
      simp only [Quaternion.normSq_def', Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
        Quaternion.imK_sub, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
        Quaternion.imK_smul, hw₁0, hw₁I, qi, smul_eq_mul]; linarith
    simp only [e, Quaternion.normSq_smul, inv_pow, hnorm_diff, hs2]; field_simp [hd2_pos.ne']
  obtain ⟨g₂, hg₂i, hg₂j⟩ :=
    exists_unitary_conj_fix_i_eq_j e (by simp [e, hw₁0, qi]) (by simp [e, hw₁I, qi]) he1
  refine ⟨g₂ * g₁, ?_, ?_⟩
  · calc _ = (g₂ : ℍ[ℝ]) * ((g₁ : ℍ[ℝ]) * u₀ * star (g₁ : ℍ[ℝ])) * star (g₂ : ℍ[ℝ]) := by
            simp [star_mul, mul_assoc]
      _ = qi := by rw [hg₁, hg₂i]
  · have hw₁_eq : w₁ = d • qi + s • e := by
      simp only [e, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]; abel
    calc ((g₂ * g₁ : unitary ℍ[ℝ]) : ℍ[ℝ]) * u₁ * star ((g₂ * g₁ : unitary ℍ[ℝ]) : ℍ[ℝ])
        = (g₂ : ℍ[ℝ]) * (d • qi + s • e) * star (g₂ : ℍ[ℝ]) := by
            rw [← hw₁_eq]; simp [w₁, star_mul, mul_assoc]
      _ = d • ((g₂ : ℍ[ℝ]) * qi * star (g₂ : ℍ[ℝ])) +
            s • ((g₂ : ℍ[ℝ]) * e * star (g₂ : ℍ[ℝ])) := by
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      _ = d • qi + s • qj := by rw [hg₂i, hg₂j]

private lemma exists_unitary_conj_pair (u₀ u₁ v₀ v₁ : ℍ[ℝ]) (hu₀0 : u₀.re = 0)
    (hu₀1 : Quaternion.normSq u₀ = 1) (hu₁0 : u₁.re = 0) (hu₁1 : Quaternion.normSq u₁ = 1)
    (hv₀0 : v₀.re = 0) (hv₀1 : Quaternion.normSq v₀ = 1) (hv₁0 : v₁.re = 0)
    (hv₁1 : Quaternion.normSq v₁ = 1) (hdot : pureDot u₀ u₁ = pureDot v₀ v₁)
    (hlt : |pureDot u₀ u₁| < 1) :
    ∃ g : unitary ℍ[ℝ],
      (g : ℍ[ℝ]) * u₀ * star (g : ℍ[ℝ]) = v₀ ∧ (g : ℍ[ℝ]) * u₁ * star (g : ℍ[ℝ]) = v₁ := by
  obtain ⟨g₁, hg₁₀, hg₁₁⟩ := exists_unitary_conj_std_pair u₀ u₁ hu₀0 hu₀1 hu₁0 hu₁1 hlt
  obtain ⟨g₂, hg₂₀, hg₂₁⟩ :=
    exists_unitary_conj_std_pair v₀ v₁ hv₀0 hv₀1 hv₁0 hv₁1 (by rwa [← hdot])
  have hconj_inv : ∀ x y : ℍ[ℝ], (g₂ : ℍ[ℝ]) * y * star (g₂ : ℍ[ℝ]) = x →
      star (g₂ : ℍ[ℝ]) * x * (g₂ : ℍ[ℝ]) = y := fun x y hxy ↦ by
    calc star (g₂ : ℍ[ℝ]) * x * (g₂ : ℍ[ℝ])
        = (star (g₂ : ℍ[ℝ]) * (g₂ : ℍ[ℝ])) * y * (star (g₂ : ℍ[ℝ]) * (g₂ : ℍ[ℝ])) := by
            rw [← hxy]; simp only [mul_assoc]
      _ = y := by simp
  refine ⟨g₂⁻¹ * g₁, ?_, ?_⟩
  · calc _ = star (g₂ : ℍ[ℝ]) * ((g₁ : ℍ[ℝ]) * u₀ * star (g₁ : ℍ[ℝ])) * (g₂ : ℍ[ℝ]) := by
            simp [unitary_star_eq_inv, star_mul, mul_assoc]
      _ = v₀ := by rw [hg₁₀]; exact hconj_inv ⟨0, 1, 0, 0⟩ v₀ hg₂₀
  · calc _ = star (g₂ : ℍ[ℝ]) * ((g₁ : ℍ[ℝ]) * u₁ * star (g₁ : ℍ[ℝ])) * (g₂ : ℍ[ℝ]) := by
            simp [unitary_star_eq_inv, star_mul, mul_assoc]
      _ = v₁ := by rw [hg₁₁, hdot]; exact hconj_inv _ v₁ hg₂₁

/-! ## Section 3: Polar Form, Seifert Roots, and Spherical Triangle Inequality -/

private lemma unitary_polar_form (q : unitary ℍ[ℝ]) (hq1 : (q : ℍ[ℝ]) ≠ 1)
    (hqn1 : (q : ℍ[ℝ]) ≠ -1) :
    let α := Real.arccos (q : ℍ[ℝ]).re; let u := (Real.sin α)⁻¹ • (q : ℍ[ℝ]).im
    0 < α ∧ α < Real.pi ∧ u.re = 0 ∧ Quaternion.normSq u = 1 ∧
      (q : ℍ[ℝ]) = (Real.cos α : ℍ[ℝ]) + Real.sin α • u := by
  have him_ne : (q : ℍ[ℝ]).im ≠ 0 := fun him0 ↦
    ((unitary_eq_one_or_neg_one_iff_im_eq_zero q).mpr him0).elim hq1 hqn1
  have him_pos : 0 < Quaternion.normSq (q : ℍ[ℝ]).im := lt_of_le_of_ne Quaternion.normSq_nonneg
    (mt (fun h ↦ him_ne (Quaternion.normSq_eq_zero.mp h.symm)) (by simp))
  have hre_sq : (q : ℍ[ℝ]).re ^ 2 + Quaternion.normSq (q : ℍ[ℝ]).im = 1 := by
    have hnorm := Quaternion.normSq_coe_unitary_eq_one q
    simp only [Quaternion.normSq_def', Quaternion.re_im, Quaternion.imI_im,
      Quaternion.imJ_im, Quaternion.imK_im] at hnorm ⊢; linarith
  have hlt1 : (q : ℍ[ℝ]).re < 1 := by nlinarith
  have hgt_neg1 : -1 < (q : ℍ[ℝ]).re := by nlinarith
  set α := Real.arccos (q : ℍ[ℝ]).re
  have hα0 : 0 < α := Real.arccos_pos.mpr hlt1
  have hαπ : α < Real.pi := Real.arccos_lt_pi.mpr hgt_neg1
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  refine ⟨hα0, hαπ, by simp, ?_, ?_⟩
  · have hsin_eq : Real.sin α = Real.sqrt (1 - (q : ℍ[ℝ]).re ^ 2) := Real.sin_arccos _
    rw [Quaternion.normSq_smul, inv_pow, hsin_eq, Real.sq_sqrt (by linarith)]
    rw [show Quaternion.normSq (q : ℍ[ℝ]).im = 1 - (q : ℍ[ℝ]).re ^ 2 by linarith]
    field_simp [show 1 - (q : ℍ[ℝ]).re ^ 2 ≠ 0 by linarith]
  · rw [smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, Real.cos_arccos hgt_neg1.le hlt1.le]
    exact (Quaternion.re_add_im (q : ℍ[ℝ])).symm

private lemma polar_pow (α : ℝ) (u : ℍ[ℝ]) (hu0 : u.re = 0) (hu1 : Quaternion.normSq u = 1)
    (n : ℕ) :
    ((Real.cos α : ℍ[ℝ]) + Real.sin α • u) ^ n =
      (Real.cos (n * α) : ℍ[ℝ]) + Real.sin (n * α) • u := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, show ((k + 1 : ℕ) : ℝ) * α = k * α + α by push_cast; ring,
      Real.cos_add, Real.sin_add]
    have husq : u * u = -1 := pure_unit_sq u hu0 hu1
    have hmul : ((Real.cos (k * α) : ℍ[ℝ]) + Real.sin (k * α) • u) *
        ((Real.cos α : ℍ[ℝ]) + Real.sin α • u) =
        ((Real.cos (k * α) * Real.cos α - Real.sin (k * α) * Real.sin α : ℝ) : ℍ[ℝ]) +
          (Real.sin (k * α) * Real.cos α + Real.cos (k * α) * Real.sin α) • u := by
      simp only [mul_add, add_mul, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul,
        mul_smul_comm, smul_mul_assoc, husq, smul_smul]; ext <;> simp <;> ring
    simpa [Quaternion.coe_sub, Quaternion.coe_mul] using hmul

private lemma neg_one_zpow_quaternion (z : ℤ) :
    (-1 : ℍ[ℝ]) ^ z = if Even z then (1 : ℍ[ℝ]) else -1 := by
  have hsq : (-1 : ℍ[ℝ]) ^ (2 : ℤ) = 1 := by norm_num
  rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring, zpow_mul, hsq, one_zpow,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨k, two_mul k⟩ h)]
  · rw [zpow_add₀ (by norm_num : (-1 : ℍ[ℝ]) ≠ 0), zpow_mul, hsq, one_zpow, one_mul, zpow_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Int.not_even_iff_odd.mpr ⟨k, rfl⟩))]

private lemma int_modEq_two_iff_even (l : ℕ) (z : ℤ) :
    (l : ℤ) ≡ z [ZMOD 2] ↔ (Even l ↔ Even z) := by
  rw [Int.modEq_iff_dvd]; constructor
  · rintro ⟨k, hk⟩; rw [← Int.even_natCast l]
    constructor <;> rintro ⟨m, hm⟩ <;> [exact ⟨m + k, by omega⟩; exact ⟨m - k, by omega⟩]
  · intro heq; rcases Nat.even_or_odd l with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rcases heq.mp ⟨m, rfl⟩ with ⟨n, rfl⟩; exact ⟨n - m, by push_cast; ring⟩
    · rcases Int.not_even_iff_odd.mp fun h ↦
        (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩) (heq.mpr h) with ⟨n, rfl⟩
      exact ⟨n - m, by push_cast; ring⟩

private lemma brieskorn_seifert_root_iff {a : ℕ} (ha : 0 < a) {α : ℝ} (hα0 : 0 < α)
    (hαπ : α < Real.pi) {u : ℍ[ℝ]} (hu0 : u.re = 0) (hu1 : Quaternion.normSq u = 1)
    (ε : Bool) (qj : ℤ) :
    let qh : ℍ[ℝ] := if ε then -1 else 1
    ((Real.cos α : ℍ[ℝ]) + Real.sin α • u) ^ a * qh ^ qj = 1 ↔
      ∃ l : ℕ, 0 < l ∧ l < a ∧ (l : ℤ) ≡ (if ε then qj else 0) [ZMOD 2] ∧
        α = Real.pi * (l : ℝ) / a := by
  intro qh; rw [polar_pow α u hu0 hu1 a]
  have hqh_inv : qh ^ (-qj) = if ε ∧ ¬Even qj then (-1 : ℍ[ℝ]) else 1 := by
    cases ε
    · simp [qh]
    · simp only [qh, ite_true, neg_one_zpow_quaternion, even_neg, true_and, ite_not]
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha; constructor
  · intro hmul
    have hpow : (Real.cos ((a : ℝ) * α) : ℍ[ℝ]) + Real.sin ((a : ℝ) * α) • u = qh ^ (-qj) := by
      have hinv : qh ^ qj * qh ^ (-qj) = 1 := by
        rw [← zpow_add₀ (by cases ε <;> simp [qh]), add_neg_cancel, zpow_zero]
      calc _ = (((Real.cos ((a : ℝ) * α) : ℍ[ℝ]) + Real.sin ((a : ℝ) * α) • u) * qh ^ qj) *
            qh ^ (-qj) := by rw [mul_assoc, hinv, mul_one]
        _ = qh ^ (-qj) := by rw [hmul, one_mul]
    rw [hqh_inv] at hpow
    have hre := congrArg QuaternionAlgebra.re hpow
    simp only [Quaternion.re_add, Quaternion.re_coe, Quaternion.re_smul, hu0, smul_eq_mul,
      mul_zero, add_zero] at hre
    by_cases hodd : ε = true ∧ ¬Even qj
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h)] at hre
      simp only [Quaternion.re_neg, Quaternion.re_one] at hre
      obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.mp hre
      have hpos : 0 < (a : ℝ) * α := mul_pos ha_pos hα0
      have hlt : (a : ℝ) * α < (a : ℝ) * Real.pi := mul_lt_mul_of_pos_left hαπ ha_pos
      have hk0 : 0 ≤ k := by
        have : (0 : ℤ) ≤ 2 * k + 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] :
          (0 : ℝ) ≤ 2 * (k : ℝ) + 1)
        omega
      let l : ℕ := (2 * k + 1).toNat; have hl_cast : (l : ℤ) = 2 * k + 1 :=
        Int.toNat_of_nonneg (by omega)
      have hl_lt : l < a := by
        have : (2 * k + 1 : ℤ) < a := by exact_mod_cast (by nlinarith [Real.pi_pos] :
          2 * (k : ℝ) + 1 < a)
        omega
      have hl_mod : (l : ℤ) ≡ (if ε then qj else 0) [ZMOD 2] := by
        rw [hodd.1]
        have hl_odd : ¬Even l := by rw [Nat.not_even_iff_odd]; exact ⟨k.toNat, by omega⟩
        simp [int_modEq_two_iff_even, hl_odd, hodd.2]
      refine ⟨l, by omega, hl_lt, hl_mod, ?_⟩
      have hl_real : (l : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hl_cast
      field_simp [ha_pos.ne']; rw [hl_real]; linear_combination -hk
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)] at hre; simp only [Quaternion.re_one] at hre
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff ((a : ℝ) * α)).mp hre
      have hpos : 0 < (a : ℝ) * α := mul_pos ha_pos hα0
      have hlt : (a : ℝ) * α < (a : ℝ) * Real.pi := mul_lt_mul_of_pos_left hαπ ha_pos
      have hk_pos : 0 < k := by exact_mod_cast show (0 : ℝ) < k by nlinarith [Real.pi_pos]
      have hk_lt : 2 * k < a := by exact_mod_cast show 2 * (k : ℝ) < a by nlinarith [Real.pi_pos]
      let l : ℕ := (2 * k).toNat; have hl_cast : (l : ℤ) = 2 * k := Int.toNat_of_nonneg (by omega)
      have hl_mod : (l : ℤ) ≡ (if ε then qj else 0) [ZMOD 2] := by
        rw [int_modEq_two_iff_even]; have hl_even : Even l := ⟨k.toNat, by omega⟩
        cases ε
        · simp [hl_even]
        · simp only [hl_even, ite_true, true_iff]; by_contra hn; exact hodd ⟨rfl, hn⟩
      refine ⟨l, by omega, by omega, hl_mod, ?_⟩
      have hl_real : (l : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hl_cast
      field_simp [ha_pos.ne']; rw [hl_real]; linear_combination -hk
  · rintro ⟨l, _, _, hl_mod, rfl⟩
    rw [show (a : ℝ) * (Real.pi * (l : ℝ) / a) = (l : ℝ) * Real.pi by field_simp [ha_pos.ne'],
      Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_smul, add_zero]
    have hneg_pow : (((-1 : ℝ) ^ l : ℝ) : ℍ[ℝ]) = if Even l then 1 else -1 := by
      rcases Nat.even_or_odd l with hl | hl
      · rw [hl.neg_one_pow, ite_eq_left_iff.mpr (fun h ↦ absurd hl h)]; simp
      · rw [hl.neg_one_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hl))]
        simp
    rw [hneg_pow]; rw [int_modEq_two_iff_even] at hl_mod
    cases ε
    · simp only [qh, Bool.false_eq_true, ite_false, one_zpow, mul_one]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hl_mod.mpr ⟨0, rfl⟩) h)]
    · simp only [qh, ite_true, neg_one_zpow_quaternion]
      have hev_iff : Even l ↔ Even qj := by simpa using hl_mod
      by_cases hq : Even qj <;> simp [hq, show Even l ↔ Even qj from hev_iff]

private lemma spherical_triangle_cos_iff {α₀ α₁ t₂ : ℝ} (hα₀0 : 0 < α₀) (hα₀π : α₀ < Real.pi)
    (hα₁0 : 0 < α₁) (hα₁π : α₁ < Real.pi) (ht₂0 : 0 < t₂) (ht₂π : t₂ < Real.pi) :
    (Real.cos (α₀ + α₁) < Real.cos t₂ ∧ Real.cos t₂ < Real.cos (α₀ - α₁)) ↔
      (|α₀ - α₁| < t₂ ∧ t₂ < min (α₀ + α₁) (2 * Real.pi - α₀ - α₁)) := by
  have hcos_abs : Real.cos (α₀ - α₁) = Real.cos |α₀ - α₁| := by
    rcases le_or_gt 0 (α₀ -
      α₁) with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h, Real.cos_neg]]
  have habs_mem : |α₀ - α₁| ∈ Set.Icc 0 Real.pi :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have ht₂_mem : t₂ ∈ Set.Icc 0 Real.pi := ⟨ht₂0.le, ht₂π.le⟩
  have hright_iff : Real.cos t₂ < Real.cos (α₀ - α₁) ↔ |α₀ - α₁| < t₂ := by
    rw [hcos_abs]; exact Real.strictAntiOn_cos.lt_iff_gt ht₂_mem habs_mem
  have hleft_iff :
      Real.cos (α₀ + α₁) < Real.cos t₂ ↔ t₂ < min (α₀ + α₁) (2 * Real.pi - α₀ - α₁) := by
    rcases le_or_gt (α₀ + α₁) Real.pi with hsum | hsum
    · rw [min_eq_left (by linarith)]; exact Real.strictAntiOn_cos.lt_iff_gt ⟨by linarith,
      hsum⟩ ht₂_mem
    · have hcos_rem : Real.cos (α₀ + α₁) = Real.cos (2 * Real.pi - α₀ - α₁) := by
        conv_lhs =>
          rw [show α₀ + α₁ = 2 * Real.pi - (2 * Real.pi - α₀ - α₁) by ring, Real.cos_two_pi_sub]
      rw [hcos_rem, min_eq_right (by linarith)]
      exact Real.strictAntiOn_cos.lt_iff_gt ⟨by linarith, by linarith⟩ ht₂_mem
  exact (and_congr hleft_iff hright_iff).trans and_comm

/-! ## Section 4: Fintushel–Stern Parameter Space and Character Variety Bijection -/

/-- Predicate characterizing Fintushel–Stern parameters `(ε, l₁, l₂, l₃)` for the irreducible
`SU(2)` character variety of `brieskornGroup p q r b q₁ q₂ q₃`. -/
def IsFintushelSternTriple (p q r : ℕ) (b q₁ q₂ q₃ : ℤ) (x : Bool × ℕ × ℕ × ℕ) : Prop :=
  let (ε, l₁, l₂, l₃) := x
  0 < l₁ ∧ l₁ < p ∧ 0 < l₂ ∧ l₂ < q ∧ 0 < l₃ ∧ l₃ < r ∧
    (l₁ : ℤ) ≡ (if ε then q₁ else 0) [ZMOD 2] ∧
    (l₂ : ℤ) ≡ (if ε then q₂ else 0) [ZMOD 2] ∧
    (l₃ : ℤ) ≡ (if ε then q₃ else 0) [ZMOD 2] ∧
    let t₁ : ℚ := (l₁ : ℚ) / p
    let t₂ : ℚ := (l₂ : ℚ) / q
    let t₃ : ℚ := if !ε ∨ Even b then (l₃ : ℚ) / r else 1 - (l₃ : ℚ) / r
    |t₁ - t₂| < t₃ ∧ t₃ < min (t₁ + t₂) (2 - t₁ - t₂)

/-- Unfolding lemma for `IsFintushelSternTriple`. -/
theorem isFintushelSternTriple_iff (p q r : ℕ) (b q₁ q₂ q₃ : ℤ) (ε : Bool) (l₁ l₂ l₃ : ℕ) :
    IsFintushelSternTriple p q r b q₁ q₂ q₃ (ε, l₁, l₂, l₃) ↔
      0 < l₁ ∧ l₁ < p ∧ 0 < l₂ ∧ l₂ < q ∧ 0 < l₃ ∧ l₃ < r ∧
        (l₁ : ℤ) ≡ (if ε then q₁ else 0) [ZMOD 2] ∧
        (l₂ : ℤ) ≡ (if ε then q₂ else 0) [ZMOD 2] ∧
        (l₃ : ℤ) ≡ (if ε then q₃ else 0) [ZMOD 2] ∧
        |(l₁ : ℚ) / p - (l₂ : ℚ) / q| <
          (if !ε ∨ Even b then (l₃ : ℚ) / r else 1 - (l₃ : ℚ) / r) ∧
        (if !ε ∨ Even b then (l₃ : ℚ) / r else 1 - (l₃ : ℚ) / r) <
          min ((l₁ : ℚ) / p + (l₂ : ℚ) / q) (2 - (l₁ : ℚ) / p - (l₂ : ℚ) / q) := by
  rfl

/-- An admissible Fintushel–Stern parameter quadruple `(sign, l₁, l₂, l₃)` for the irreducible
`SU(2)` character variety of `brieskornGroup p q r b q₁ q₂ q₃`. -/
@[ext]
structure FintushelSternTriple (p q r : ℕ) (b q₁ q₂ q₃ : ℤ) : Type where
  /-- Central fiber sign indicator (`true` for `ρ(h) = -1`, `false` for `ρ(h) = 1`). -/
  sign : Bool
  /-- First meridian rotation numerator `l₁` (`α₀ = π l₁ / p`). -/
  l₁ : ℕ
  /-- Second meridian rotation numerator `l₂` (`α₁ = π l₂ / q`). -/
  l₂ : ℕ
  /-- Third meridian rotation numerator `l₃` (`α₂ = π l₃ / r`). -/
  l₃ : ℕ
  /-- Admissibility certificate (`IsFintushelSternTriple`). -/
  admissible : IsFintushelSternTriple p q r b q₁ q₂ q₃ (sign, l₁, l₂, l₃)

/-- Finite set of admissible Fintushel–Stern quadruples `(ε, l₁, l₂, l₃)`. -/
noncomputable def FintushelSternTriple.finset (p q r : ℕ) (b q₁ q₂ q₃ : ℤ) :
    Finset (Bool × ℕ × ℕ × ℕ) := by
  classical
  exact ((Finset.univ : Finset Bool) ×ˢ Finset.Ioo 0 p ×ˢ
    Finset.Ioo 0 q ×ˢ Finset.Ioo 0 r).filter (IsFintushelSternTriple p q r b q₁ q₂ q₃)

/-- Cardinality of the Fintushel–Stern parameter space `FintushelSternTriple p q r b q₁ q₂ q₃`. -/
noncomputable def FintushelSternTriple.card (p q r : ℕ) (b q₁ q₂ q₃ : ℤ) : ℕ :=
  (FintushelSternTriple.finset p q r b q₁ q₂ q₃).card

/-- Unfolding lemma for `FintushelSternTriple.card`. -/
theorem FintushelSternTriple.card_def (p q r : ℕ) (b q₁ q₂ q₃ : ℤ) :
    FintushelSternTriple.card p q r b q₁ q₂ q₃ =
      (FintushelSternTriple.finset p q r b q₁ q₂ q₃).card := by
  rfl

private noncomputable def qRep {p q r : ℕ} {b q₁ q₂ q₃ : ℤ}
    (ρ : brieskornGroup p q r b q₁ q₂ q₃ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    brieskornGroup p q r b q₁ q₂ q₃ →* unitary ℍ[ℝ] :=
  qToSU2.symm.toMonoidHom.comp ρ

private lemma unitary_central_zpow (q : unitary ℍ[ℝ])
    (hq : (q : ℍ[ℝ]) = 1 ∨ (q : ℍ[ℝ]) = -1) (z : ℤ) :
    ((q ^ z : unitary ℍ[ℝ]) : ℍ[ℝ]) = (q : ℍ[ℝ]) ^ z := by
  rcases hq with h1 | hn1
  · simp [show q = 1 from Subtype.ext h1]
  · have hsq : q ^ (2 : ℤ) = 1 := Subtype.ext (by rw [zpow_two]; simp [hn1])
    have hsq' : (-1 : ℍ[ℝ]) ^ (2 : ℤ) = 1 := by norm_num
    rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by ring, zpow_mul, hsq, one_zpow, hn1, zpow_mul, hsq', one_zpow]; rfl
    · rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one,
        hn1, zpow_add₀ (by norm_num : (-1 : ℍ[ℝ]) ≠ 0), zpow_mul, hsq', one_zpow, one_mul, zpow_one]

private lemma brieskorn_irreducible_h_central {p q r : ℕ} {b q₁ q₂ q₃ : ℤ}
    (ρ : IrreducibleSU2Rep (brieskornGroup p q r b q₁ q₂ q₃)) :
    ((qRep ρ.1 brieskornGenH : unitary ℍ[ℝ]) : ℍ[ℝ]) = 1 ∨
      ((qRep ρ.1 brieskornGenH : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 := by
  by_contra hnc
  have him_ne : ((qRep ρ.1 brieskornGenH : unitary ℍ[ℝ]) : ℍ[ℝ]).im ≠ 0 :=
    fun him0 ↦ hnc ((unitary_eq_one_or_neg_one_iff_im_eq_zero _).mpr him0)
  have hcol : ∀ j : Fin 3, ∃ c : ℝ, ((qRep ρ.1 (brieskornGenX j) : unitary ℍ[ℝ]) : ℍ[ℝ]).im =
      c • ((qRep ρ.1 brieskornGenH : unitary ℍ[ℝ]) : ℍ[ℝ]).im := by
    intro j
    have hc := congrArg (qRep ρ.1) ((Subgroup.mem_center_iff.mp
      (brieskorn_h_mem_center (p := p) (q := q) (r := r) (b := b)
        (q₁ := q₁) (q₂ := q₂) (q₃ := q₃))) (brieskornGenX j))
    rw [map_mul, map_mul] at hc
    let H : ℍ[ℝ] := qRep ρ.1 brieskornGenH; let X : ℍ[ℝ] := qRep ρ.1 (brieskornGenX j)
    have hX : X * ((H.re : ℍ[ℝ]) + H.im) = ((H.re : ℍ[ℝ]) + H.im) * X := by
      simpa [Quaternion.re_add_im H] using congrArg Subtype.val hc
    rw [mul_add, add_mul, (Quaternion.coe_commutes H.re X).symm] at hX
    simpa [Quaternion.im_idem] using
      pure_collinear_of_commute X H.im (Quaternion.re_im _) him_ne (add_left_cancel hX)
  apply (isIrreducibleSU2Rep_brieskorn_iff ρ.1).mp ρ.2; intro i j
  have hcomm_q : Commute (qRep ρ.1 (brieskornGenX i)) (qRep ρ.1 (brieskornGenX j)) :=
    Subtype.ext (quaternion_commute_of_im_collinear (hcol i) (hcol j))
  simpa [qRep, qToSU2] using hcomm_q.map qToSU2.toMonoidHom

private lemma commute_brieskorn_of_pair_commute_and_h_central {p q r : ℕ} {b q₁ q₂ q₃ : ℤ}
    (ρ : brieskornGroup p q r b q₁ q₂ q₃ →* unitary ℍ[ℝ])
    (hh : (ρ brieskornGenH : ℍ[ℝ]) = 1 ∨ (ρ brieskornGenH : ℍ[ℝ]) = -1)
    (h01 : Commute (ρ (brieskornGenX 0)) (ρ (brieskornGenX 1))) :
    ∀ i j : Fin 3, Commute (ρ (brieskornGenX i)) (ρ (brieskornGenX j)) := by
  have hHb : ∀ x : unitary ℍ[ℝ], Commute (ρ brieskornGenH ^ b) x :=
    fun x ↦ ((unitary_commute_all_iff.mpr hh) x).zpow_left b
  have hsurf : ρ (brieskornGenX 0) * ρ (brieskornGenX 1) * ρ (brieskornGenX 2) =
      ρ brieskornGenH ^ b := by
    simpa only [map_mul, map_zpow] using congrArg ρ (brieskorn_surface_rel
      (p := p) (q := q) (r := r) (b := b) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃))
  have h02 : Commute (ρ (brieskornGenX 0)) (ρ (brieskornGenX 2)) := by
    rw [eq_inv_mul_of_mul_eq hsurf]
    exact ((Commute.refl _).mul_right h01).inv_right.mul_right (hHb _).symm
  have h12 : Commute (ρ (brieskornGenX 1)) (ρ (brieskornGenX 2)) := by
    rw [eq_inv_mul_of_mul_eq hsurf]
    exact (h01.symm.mul_right (Commute.refl _)).inv_right.mul_right (hHb _).symm
  intro i j; fin_cases i <;> fin_cases j <;> simp [h01, h01.symm, h02, h02.symm, h12, h12.symm]

private lemma brieskorn_irreducible_genX_not_central {p q r : ℕ} {b q₁ q₂ q₃ : ℤ}
    (ρ : IrreducibleSU2Rep (brieskornGroup p q r b q₁ q₂ q₃)) (j : Fin 3) :
    ((qRep ρ.1 (brieskornGenX j) : unitary ℍ[ℝ]) : ℍ[ℝ]) ≠ 1 ∧
      ((qRep ρ.1 (brieskornGenX j) : unitary ℍ[ℝ]) : ℍ[ℝ]) ≠ -1 := by
  refine not_or.mp fun hcent ↦ ?_; have hh := brieskorn_irreducible_h_central ρ
  have hsurf : qRep ρ.1 (brieskornGenX 0) * qRep ρ.1 (brieskornGenX 1) *
      qRep ρ.1 (brieskornGenX 2) = qRep ρ.1 brieskornGenH ^ b := by
    simpa only [map_mul, map_zpow] using congrArg (qRep ρ.1) (brieskorn_surface_rel
      (p := p) (q := q) (r := r) (b := b) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃))
  have h01 : Commute (qRep ρ.1 (brieskornGenX 0)) (qRep ρ.1 (brieskornGenX 1)) := by
    fin_cases j
    · exact unitary_commute_all_iff.mpr hcent _
    · exact (unitary_commute_all_iff.mpr hcent _).symm
    · change ((qRep ρ.1 (brieskornGenX 2) : unitary ℍ[ℝ]) : ℍ[ℝ]) = 1 ∨
        ((qRep ρ.1 (brieskornGenX 2) : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 at hcent
      have hc := (((unitary_commute_all_iff.mpr hh) _).zpow_left b).mul_left
        ((unitary_commute_all_iff.mpr hcent (qRep ρ.1 (brieskornGenX 0))).inv_left)
      rw [← eq_mul_inv_of_mul_eq hsurf] at hc
      exact (mul_left_cancel (by simpa only [mul_assoc] using hc.eq)).symm
  have hall := commute_brieskorn_of_pair_commute_and_h_central (qRep ρ.1) hh h01
  apply (isIrreducibleSU2Rep_brieskorn_iff ρ.1).mp ρ.2
  intro i k; simpa [qRep, qToSU2] using (hall i k).map qToSU2.toMonoidHom

private lemma unitary_mul_star (u : unitary ℍ[ℝ]) : (u : ℍ[ℝ]) * star (u : ℍ[ℝ]) = 1 := by simp

private lemma bool_ite_neg_one_inj {a b : Bool}
    (h : (if a then (-1 : ℍ[ℝ]) else 1) = if b then -1 else 1) : a = b := by
  cases a <;> cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h ⊢
  · have hr := congrArg QuaternionAlgebra.re h; norm_num at hr
  · have hr := congrArg QuaternionAlgebra.re h; norm_num at hr

private lemma polar_mem_unitary (α : ℝ) {u : ℍ[ℝ]} (hu0 : u.re = 0)
    (hu1 : Quaternion.normSq u = 1) : ((Real.cos α : ℍ[ℝ]) + Real.sin α • u) ∈ unitary ℍ[ℝ] := by
  rw [Quaternion.mem_unitary_iff_normSq_eq_one]
  let q : ℍ[ℝ] := (Real.cos α : ℍ[ℝ]) + Real.sin α • u
  have him : q.im = Real.sin α • u := by ext <;> simp [q, hu0]
  have hns : Quaternion.normSq q = q.re ^ 2 + Quaternion.normSq q.im := by
    simp [Quaternion.normSq_def', Quaternion.re_im, Quaternion.imI_im,
      Quaternion.imJ_im, Quaternion.imK_im]; ring
  rw [hns, him, Quaternion.normSq_smul, hu1, mul_one]; simp [q, hu0, Real.cos_sq_add_sin_sq]

private lemma polar_mul_re (α₀ α₁ : ℝ) {u₀ u₁ : ℍ[ℝ]} (hu₀0 : u₀.re = 0) (hu₁0 : u₁.re = 0) :
    (((Real.cos α₀ : ℍ[ℝ]) + Real.sin α₀ • u₀) *
      ((Real.cos α₁ : ℍ[ℝ]) + Real.sin α₁ • u₁)).re =
      Real.cos α₀ * Real.cos α₁ - Real.sin α₀ * Real.sin α₁ * pureDot u₀ u₁ := by
  simp only [mul_add, add_mul, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul,
    mul_smul_comm, smul_mul_assoc, Quaternion.re_add, Quaternion.re_coe, Quaternion.re_smul,
    hu₀0, hu₁0, smul_eq_mul, mul_zero, add_zero, zero_add, pure_mul_re _ _ hu₀0 hu₁0]; ring

private lemma polar_conj_eq (g : unitary ℍ[ℝ]) (α : ℝ) {u v : ℍ[ℝ]}
    (hg : (g : ℍ[ℝ]) * u * star (g : ℍ[ℝ]) = v) :
    (g : ℍ[ℝ]) * ((Real.cos α : ℍ[ℝ]) + Real.sin α • u) * star (g : ℍ[ℝ]) =
      (Real.cos α : ℍ[ℝ]) + Real.sin α • v := by
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hg]
  rw [← Quaternion.coe_commutes, mul_assoc, unitary_mul_star g, mul_one]

private lemma polar_commute {a₀ b₀ a₁ b₁ : ℝ} {u₀ u₁ : ℍ[ℝ]} (h : u₀ * u₁ = u₁ * u₀) :
    ((a₀ : ℍ[ℝ]) + b₀ • u₀) * ((a₁ : ℍ[ℝ]) + b₁ • u₁) =
      ((a₁ : ℍ[ℝ]) + b₁ • u₁) * ((a₀ : ℍ[ℝ]) + b₀ • u₀) := by
  rw [quaternion_commute_iff_cross]
  have hc := (quaternion_commute_iff_cross u₀ u₁).mp h
  simp only [Quaternion.imI_add, Quaternion.imI_coe, Quaternion.imI_smul,
    Quaternion.imJ_add, Quaternion.imJ_coe, Quaternion.imJ_smul,
    Quaternion.imK_add, Quaternion.imK_coe, Quaternion.imK_smul, smul_eq_mul]
  exact ⟨by linear_combination (b₀ * b₁) * hc.1, by linear_combination (b₀ * b₁) * hc.2.1,
    by linear_combination (b₀ * b₁) * hc.2.2⟩

private lemma unitary_sign_zpow (ε : Bool) (b : ℤ) :
    (if ε then (-1 : ℍ[ℝ]) else 1) ^ b =
      ((if !ε ∨ Even b then (1 : ℝ) else -1 : ℝ) : ℍ[ℝ]) := by
  cases ε <;> [simp; (by_cases hb : Even b <;> simp [hb, neg_one_zpow_quaternion])]

private lemma brieskorn_cos_t2_eq_of_surface {α₀ α₁ α₂ : ℝ} {u₀ u₁ u₂ : ℍ[ℝ]}
    (hu₀0 : u₀.re = 0) (hu₁0 : u₁.re = 0) (hu₂0 : u₂.re = 0) (hu₂1 : Quaternion.normSq u₂ = 1)
    {s : ℝ}
    (hsurf : ((Real.cos α₀ : ℍ[ℝ]) + Real.sin α₀ • u₀) *
        ((Real.cos α₁ : ℍ[ℝ]) + Real.sin α₁ • u₁) *
        ((Real.cos α₂ : ℍ[ℝ]) + Real.sin α₂ • u₂) = (s : ℍ[ℝ])) :
    Real.cos α₀ * Real.cos α₁ - Real.sin α₀ * Real.sin α₁ * pureDot u₀ u₁ = s * Real.cos α₂ := by
  let Q₂ : unitary ℍ[ℝ] := ⟨_, polar_mem_unitary α₂ hu₂0 hu₂1⟩
  have hprod : ((Real.cos α₀ : ℍ[ℝ]) + Real.sin α₀ • u₀) *
      ((Real.cos α₁ : ℍ[ℝ]) + Real.sin α₁ • u₁) = (s : ℍ[ℝ]) * star (Q₂ : ℍ[ℝ]) := by
    calc _ = (((Real.cos α₀ : ℍ[ℝ]) + Real.sin α₀ • u₀) *
          ((Real.cos α₁ : ℍ[ℝ]) + Real.sin α₁ • u₁) * (Q₂ : ℍ[ℝ])) * star (Q₂ : ℍ[ℝ]) := by
          rw [mul_assoc, unitary_mul_star Q₂, mul_one]
      _ = (s : ℍ[ℝ]) * star (Q₂ : ℍ[ℝ]) := by rw [hsurf]
  have hre := congrArg QuaternionAlgebra.re hprod
  rw [polar_mul_re α₀ α₁ hu₀0 hu₁0] at hre; simpa [Q₂, hu₂0] using hre

private lemma real_cos_sub_mul_lt_iff {α₀ α₁ d c : ℝ} (hsin : 0 < Real.sin α₀ * Real.sin α₁)
    (heq : Real.cos α₀ * Real.cos α₁ - Real.sin α₀ * Real.sin α₁ * d = c) :
    |d| < 1 ↔ (Real.cos (α₀ + α₁) < c ∧ c < Real.cos (α₀ - α₁)) := by
  rw [Real.cos_add, Real.cos_sub, abs_lt]; constructor <;> rintro ⟨h1,
    h2⟩ <;> constructor <;> nlinarith

private lemma pi_mul_div_pos_lt_pi {l a : ℕ} (hl0 : 0 < l) (hla : l < a) :
    0 < Real.pi * (l : ℝ) / a ∧ Real.pi * (l : ℝ) / a < Real.pi :=
  ⟨div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hl0)) (Nat.cast_pos.mpr (hl0.trans hla)),
   (div_lt_iff₀ (Nat.cast_pos.mpr (hl0.trans hla))).mpr
     (by nlinarith [Real.pi_pos, show (l : ℝ) < a from Nat.cast_lt.mpr hla])⟩

private lemma arccos_cos_pi_div {l a : ℕ} (hla : l ≤ a) (ha : 0 < a) :
    Real.arccos (Real.cos (Real.pi * (l : ℝ) / a)) = Real.pi * (l : ℝ) / a :=
  Real.arccos_cos (by positivity) ((div_le_iff₀ (Nat.cast_pos.mpr ha)).mpr
    (by nlinarith [Real.pi_pos, show (l : ℝ) ≤ a from Nat.cast_le.mpr hla]))

private lemma tri_cos_iff_rat {p q r l₁ l₂ l₃ : ℕ} (hl₁0 : 0 < l₁) (hl₁p : l₁ < p)
    (hl₂0 : 0 < l₂) (hl₂q : l₂ < q) (hl₃0 : 0 < l₃) (hl₃r : l₃ < r) (ε : Bool) (b : ℤ) :
    let α₀ := Real.pi * (l₁ : ℝ) / p; let α₁ := Real.pi * (l₂ : ℝ) / q
    let α₂ := Real.pi * (l₃ : ℝ) / r; let s : ℝ := if !ε ∨ Even b then 1 else -1
    let t₁ : ℚ := (l₁ : ℚ) / p; let t₂ : ℚ := (l₂ : ℚ) / q
    let t₃ : ℚ := if !ε ∨ Even b then (l₃ : ℚ) / r else 1 - (l₃ : ℚ) / r
    (Real.cos (α₀ + α₁) < s * Real.cos α₂ ∧ s * Real.cos α₂ < Real.cos (α₀ - α₁)) ↔
      (|t₁ - t₂| < t₃ ∧ t₃ < min (t₁ + t₂) (2 - t₁ - t₂)) := by
  intro α₀ α₁ α₂ s t₁ t₂ t₃
  obtain ⟨hα₀0, hα₀π⟩ := pi_mul_div_pos_lt_pi hl₁0 hl₁p
  obtain ⟨hα₁0, hα₁π⟩ := pi_mul_div_pos_lt_pi hl₂0 hl₂q
  obtain ⟨hα₂0, hα₂π⟩ := pi_mul_div_pos_lt_pi hl₃0 hl₃r
  let u₂ : ℝ := if !ε ∨ Even b then α₂ else Real.pi - α₂
  have hu₂ : 0 < u₂ ∧ u₂ < Real.pi := by
    by_cases h : !ε ∨ Even b <;> simp only [u₂, h, ite_true, ite_false] <;>
      exact ⟨by linarith, by linarith⟩
  have hcos : Real.cos u₂ = s * Real.cos α₂ := by
    by_cases h : !ε ∨ Even b
    · simp only [u₂, s, h, ite_true, one_mul]
    · simp only [u₂, s, h, ite_false, Real.cos_pi_sub, neg_one_mul]
  rw [← hcos, spherical_triangle_cos_iff hα₀0 hα₀π hα₁0 hα₁π hu₂.1 hu₂.2]
  have h1 : |α₀ - α₁| = Real.pi * ((|t₁ - t₂| : ℚ) : ℝ) := by
    rw [show α₀ - α₁ = Real.pi * ((t₁ - t₂ : ℚ) : ℝ) by
      simp only [α₀, α₁, t₁, t₂]; push_cast; ring, abs_mul, abs_of_pos Real.pi_pos, Rat.cast_abs]
  have h2 : u₂ = Real.pi * ((t₃ : ℚ) : ℝ) := by
    by_cases h : !ε ∨
      Even b <;> simp only [u₂, t₃, α₂, h, ite_true, ite_false] <;> push_cast <;> ring
  rw [h1, h2, show α₀ + α₁ = Real.pi * ((t₁ + t₂ : ℚ) : ℝ) by
      simp only [α₀, α₁, t₁, t₂]; push_cast; ring,
    show 2 * Real.pi - α₀ - α₁ = Real.pi * ((2 - t₁ - t₂ : ℚ) : ℝ) by
      simp only [α₀, α₁, t₁, t₂]; push_cast; ring, lt_min_iff, lt_min_iff]
  simp only [mul_lt_mul_iff_right₀ Real.pi_pos, Rat.cast_lt]

private lemma brieskorn_polar_surface_dot {p q r : ℕ} {b q₁ q₂ q₃ : ℤ}
    (ρ : IrreducibleSU2Rep (brieskornGroup p q r b q₁ q₂ q₃)) (ε : Bool)
    (hε : (qRep ρ.1 brieskornGenH : ℍ[ℝ]) = if ε then -1 else 1) :
    let qρ := qRep ρ.1; let α₀ := Real.arccos (qρ (brieskornGenX 0) : ℍ[ℝ]).re
    let α₁ := Real.arccos (qρ (brieskornGenX 1) : ℍ[ℝ]).re
    let α₂ := Real.arccos (qρ (brieskornGenX 2) : ℍ[ℝ]).re
    let u₀ := (Real.sin α₀)⁻¹ • (qρ (brieskornGenX 0) : ℍ[ℝ]).im
    let u₁ := (Real.sin α₁)⁻¹ • (qρ (brieskornGenX 1) : ℍ[ℝ]).im
    let s : ℝ := if !ε ∨ Even b then 1 else -1
    0 < α₀ ∧ α₀ < Real.pi ∧ 0 < α₁ ∧ α₁ < Real.pi ∧
      u₀.re = 0 ∧ Quaternion.normSq u₀ = 1 ∧ u₁.re = 0 ∧ Quaternion.normSq u₁ = 1 ∧
      (qρ (brieskornGenX 0) : ℍ[ℝ]) = (Real.cos α₀ : ℍ[ℝ]) + Real.sin α₀ • u₀ ∧
      (qρ (brieskornGenX 1) : ℍ[ℝ]) = (Real.cos α₁ : ℍ[ℝ]) + Real.sin α₁ • u₁ ∧
      |pureDot u₀ u₁| < 1 ∧
      (Real.cos (α₀ + α₁) < s * Real.cos α₂ ∧ s * Real.cos α₂ < Real.cos (α₀ - α₁)) ∧
      Real.cos α₀ * Real.cos α₁ - Real.sin α₀ * Real.sin α₁ * pureDot u₀ u₁ =
        s * Real.cos α₂ := by
  intro qρ α₀ α₁ α₂ u₀ u₁ s
  have hnc0 := brieskorn_irreducible_genX_not_central ρ 0
  have hnc1 := brieskorn_irreducible_genX_not_central ρ 1
  have hnc2 := brieskorn_irreducible_genX_not_central ρ 2
  obtain ⟨hα₀0, hα₀π, hu₀0, hu₀1, hq₀⟩ := unitary_polar_form (qρ (brieskornGenX 0)) hnc0.1 hnc0.2
  obtain ⟨hα₁0, hα₁π, hu₁0, hu₁1, hq₁⟩ := unitary_polar_form (qρ (brieskornGenX 1)) hnc1.1 hnc1.2
  obtain ⟨_, _, hu₂0, hu₂1, hq₂⟩ := unitary_polar_form (qρ (brieskornGenX 2)) hnc2.1 hnc2.2
  have hnoncomm : u₀ * u₁ ≠ u₁ * u₀ := by
    intro hu_comm
    have h01 : Commute (qρ (brieskornGenX 0)) (qρ (brieskornGenX 1)) := Subtype.ext (by
      simp only [Submonoid.coe_mul]; rw [hq₀, hq₁]; exact polar_commute hu_comm)
    have hall := commute_brieskorn_of_pair_commute_and_h_central qρ
      (brieskorn_irreducible_h_central ρ) h01
    apply (isIrreducibleSU2Rep_brieskorn_iff ρ.1).mp ρ.2
    intro i k; simpa [qρ, qRep, qToSU2] using (hall i k).map qToSU2.toMonoidHom
  have hdot_lt : |pureDot u₀ u₁| < 1 := by
    have hle := pure_unit_abs_dot_le_one u₀ u₁ hu₀0 hu₀1 hu₁0 hu₁1
    exact lt_of_le_of_ne hle.1 (fun heq ↦ hnoncomm (hle.2.mp heq))
  let u₂ := (Real.sin α₂)⁻¹ • (qρ (brieskornGenX 2) : ℍ[ℝ]).im
  have hsurf : ((Real.cos α₀ : ℍ[ℝ]) + Real.sin α₀ • u₀) *
      ((Real.cos α₁ : ℍ[ℝ]) + Real.sin α₁ • u₁) *
      ((Real.cos α₂ : ℍ[ℝ]) + Real.sin α₂ • u₂) = (s : ℍ[ℝ]) := by
    have hrel := congrArg (fun x ↦ ((qρ x : unitary ℍ[ℝ]) : ℍ[ℝ]))
      (brieskorn_surface_rel (p := p) (q := q) (r := r) (b := b) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃))
    simp only [map_mul, map_zpow, Submonoid.coe_mul] at hrel
    rw [hq₀, hq₁, hq₂,
      unitary_central_zpow (qρ brieskornGenH) (brieskorn_irreducible_h_central ρ),
      hε, unitary_sign_zpow] at hrel
    exact hrel
  have hcos_eq := brieskorn_cos_t2_eq_of_surface hu₀0 hu₁0 hu₂0 hu₂1 hsurf
  have hsin_prod : 0 < Real.sin α₀ * Real.sin α₁ :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hα₀0 hα₀π) (Real.sin_pos_of_pos_of_lt_pi hα₁0 hα₁π)
  exact ⟨hα₀0, hα₀π, hα₁0, hα₁π, hu₀0, hu₀1, hu₁0, hu₁1, hq₀, hq₁, hdot_lt,
    (real_cos_sub_mul_lt_iff hsin_prod hcos_eq).mp hdot_lt, hcos_eq⟩

private noncomputable def extractTripleWithSpec {p q r : ℕ} {b q₁ q₂ q₃ : ℤ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ρ : IrreducibleSU2Rep (brieskornGroup p q r b q₁ q₂ q₃)) :
    { t : FintushelSternTriple p q r b q₁ q₂ q₃ //
      (qRep ρ.1 brieskornGenH : ℍ[ℝ]) = (if t.sign then -1 else 1) ∧
      Real.arccos (qRep ρ.1 (brieskornGenX 0) : ℍ[ℝ]).re = Real.pi * (t.l₁ : ℝ) / p ∧
      Real.arccos (qRep ρ.1 (brieskornGenX 1) : ℍ[ℝ]).re = Real.pi * (t.l₂ : ℝ) / q ∧
      Real.arccos (qRep ρ.1 (brieskornGenX 2) : ℍ[ℝ]).re = Real.pi * (t.l₃ : ℝ) / r } := by
  classical
  let qρ := qRep ρ.1; let ε : Bool := decide ((qρ brieskornGenH : ℍ[ℝ]) = -1)
  have hε_eq : (qρ brieskornGenH : ℍ[ℝ]) = if ε then -1 else 1 := by
    rcases brieskorn_irreducible_h_central ρ with h1 | hn1
    · have hne : (qρ brieskornGenH : ℍ[ℝ]) ≠ -1 := fun h ↦ by
        have hr := congrArg QuaternionAlgebra.re (h1.symm.trans h); norm_num at hr
      have hεf : ε = false := decide_eq_false hne
      simp only [hεf, Bool.false_eq_true, ite_false]; exact h1
    · have hεt : ε = true := decide_eq_true hn1
      simp only [hεt, ite_true]; exact hn1
  have hroot : ∀ (j : Fin 3) (_ : 0 < ![p, q, r] j),
      ∃ l : ℕ, 0 < l ∧ l < ![p, q, r] j ∧
        (l : ℤ) ≡ (if ε then ![q₁, q₂, q₃] j else 0) [ZMOD 2] ∧
        Real.arccos (qρ (brieskornGenX j) : ℍ[ℝ]).re = Real.pi * (l : ℝ) / ![p, q, r] j := by
    intro j ha; have hnc := brieskorn_irreducible_genX_not_central ρ j
    obtain ⟨hα0, hαπ, hu0, hu1, hq_eq⟩ := unitary_polar_form (qρ (brieskornGenX j)) hnc.1 hnc.2
    have hrel := congrArg (fun x ↦ ((qρ x : unitary ℍ[ℝ]) : ℍ[ℝ]))
      (brieskorn_seifert_rel (p := p) (q := q) (r := r) (b := b) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) j)
    simp only [map_mul, map_pow, map_zpow, map_one, Submonoid.coe_mul, SubmonoidClass.coe_pow,
      OneMemClass.coe_one] at hrel
    rw [hq_eq, unitary_central_zpow (qρ brieskornGenH) (brieskorn_irreducible_h_central ρ),
      hε_eq] at hrel
    exact (brieskorn_seifert_root_iff ha hα0 hαπ hu0 hu1 ε (![q₁, q₂, q₃] j)).mp hrel
  have hr0 := hroot 0 (by simpa using hp); have hr1 := hroot 1 (by simpa using hq)
  have hr2 := hroot 2 (by simpa using hr)
  have hl₁ := hr0.choose_spec; have hl₂ := hr1.choose_spec; have hl₃ := hr2.choose_spec
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hl₁ hl₂ hl₃
  refine ⟨⟨ε, hr0.choose, hr1.choose, hr2.choose, ⟨hl₁.1, hl₁.2.1, hl₂.1, hl₂.2.1, hl₃.1,
    hl₃.2.1, hl₁.2.2.1, hl₂.2.2.1, hl₃.2.2.1, ?_⟩⟩, hε_eq, hl₁.2.2.2, hl₂.2.2.2, hl₃.2.2.2⟩
  have hcos := (brieskorn_polar_surface_dot ρ ε hε_eq).2.2.2.2.2.2.2.2.2.2.2.1
  rw [hl₁.2.2.2, hl₂.2.2.2, hl₃.2.2.2] at hcos
  exact (tri_cos_iff_rat hl₁.1 hl₁.2.1 hl₂.1 hl₂.2.1 hl₃.1 hl₃.2.1 ε b).mp hcos

private lemma cancel_pi_div {a l₁ l₂ : ℕ} (ha : 0 < a)
    (h : Real.pi * (l₁ : ℝ) / a = Real.pi * (l₂ : ℝ) / a) : l₁ = l₂ :=
  Nat.cast_injective (by
    have ha0 : (a : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
    field_simp [ha0, Real.pi_ne_zero] at h; exact h)

private lemma extractTriple_conj {p q r : ℕ} {b q₁ q₂ q₃ : ℤ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {ρ₁ ρ₂ : IrreducibleSU2Rep (brieskornGroup p q r b q₁ q₂ q₃)}
    (hconj : SU2RepConjugate ρ₁ ρ₂) :
    (extractTripleWithSpec hp hq hr ρ₁).1 = (extractTripleWithSpec hp hq hr ρ₂).1 := by
  obtain ⟨U, hU⟩ := hconj; let u : unitary ℍ[ℝ] := qToSU2.symm U
  have hqrep : ∀ g, (qRep ρ₂.1 g : ℍ[ℝ]) =
      (u : ℍ[ℝ]) * (qRep ρ₁.1 g : ℍ[ℝ]) * star (u : ℍ[ℝ]) := fun g ↦ by
    have h1 := congrArg qToSU2.symm (hU g); simp only [map_mul, map_inv] at h1
    exact congrArg Subtype.val h1
  have hh_eq : (qRep ρ₂.1 brieskornGenH : ℍ[ℝ]) = (qRep ρ₁.1 brieskornGenH : ℍ[ℝ]) := by
    rw [hqrep]; rcases brieskorn_irreducible_h_central ρ₁ with h | h <;> simp [h]
  have hre_eq : ∀ j, (qRep ρ₂.1 (brieskornGenX j) : ℍ[ℝ]).re =
      (qRep ρ₁.1 (brieskornGenX j) : ℍ[ℝ]).re := fun j ↦ by
    rw [hqrep]; exact conj_re_eq (u : ℍ[ℝ]) _ u.2
  obtain ⟨t₁, hε₁, h0₁, h1₁, h2₁⟩ := extractTripleWithSpec hp hq hr ρ₁
  obtain ⟨t₂, hε₂, h0₂, h1₂, h2₂⟩ := extractTripleWithSpec hp hq hr ρ₂
  exact FintushelSternTriple.ext
    (bool_ite_neg_one_inj (by rw [← hε₁, ← hε₂, hh_eq]))
    (cancel_pi_div hp (by rw [← h0₁, ← h0₂, hre_eq 0]))
    (cancel_pi_div hq (by rw [← h1₁, ← h1₂, hre_eq 1]))
    (cancel_pi_div hr (by rw [← h2₁, ← h2₂, hre_eq 2]))

private noncomputable def polarTriWitness {α₀ α₁ α₂ s : ℝ}
    (hα₀0 : 0 < α₀) (hα₀π : α₀ < Real.pi) (hα₁0 : 0 < α₁) (hα₁π : α₁ < Real.pi)
    (hα₂0 : 0 < α₂) (hα₂π : α₂ < Real.pi) (hs : s = 1 ∨ s = -1)
    (hcos : Real.cos (α₀ + α₁) < s * Real.cos α₂ ∧ s * Real.cos α₂ < Real.cos (α₀ - α₁)) :
    { u : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] // u.1.re = 0 ∧ Quaternion.normSq u.1 = 1 ∧
      u.2.1.re = 0 ∧ Quaternion.normSq u.2.1 = 1 ∧ u.2.2.re = 0 ∧ Quaternion.normSq u.2.2 = 1 ∧
      ((Real.cos α₀ : ℍ[ℝ]) + Real.sin α₀ • u.1) *
        ((Real.cos α₁ : ℍ[ℝ]) + Real.sin α₁ • u.2.1) *
        ((Real.cos α₂ : ℍ[ℝ]) + Real.sin α₂ • u.2.2) = (s : ℍ[ℝ]) ∧
      ((Real.cos α₀ : ℍ[ℝ]) + Real.sin α₀ • u.1) *
        ((Real.cos α₁ : ℍ[ℝ]) + Real.sin α₁ • u.2.1) ≠
      ((Real.cos α₁ : ℍ[ℝ]) + Real.sin α₁ • u.2.1) *
        ((Real.cos α₀ : ℍ[ℝ]) + Real.sin α₀ • u.1) } := by
  have hsin₀ := Real.sin_pos_of_pos_of_lt_pi hα₀0 hα₀π
  have hsin₁ := Real.sin_pos_of_pos_of_lt_pi hα₁0 hα₁π
  have hsin₂ := Real.sin_pos_of_pos_of_lt_pi hα₂0 hα₂π
  have hsin_prod : 0 < Real.sin α₀ * Real.sin α₁ := mul_pos hsin₀ hsin₁
  let d : ℝ := (Real.cos α₀ * Real.cos α₁ - s * Real.cos α₂) / (Real.sin α₀ * Real.sin α₁)
  have hd_eq : Real.cos α₀ * Real.cos α₁ - Real.sin α₀ * Real.sin α₁ * d = s * Real.cos α₂ := by
    simp only [d]; field_simp [hsin_prod.ne']; ring
  have hd2_pos : 0 < 1 - d ^ 2 := by
    nlinarith [abs_lt.mp ((real_cos_sub_mul_lt_iff hsin_prod hd_eq).mpr hcos)]
  let u₀ : ℍ[ℝ] := ⟨0, 1, 0, 0⟩; let u₁ : ℍ[ℝ] := ⟨0, d, Real.sqrt (1 - d ^ 2), 0⟩
  have hu₀1 : Quaternion.normSq u₀ = 1 := by simp [u₀, Quaternion.normSq_def']
  have hu₁1 : Quaternion.normSq u₁ = 1 := by
    simp [u₁, Quaternion.normSq_def', Real.sq_sqrt hd2_pos.le]
  let Q₀ : ℍ[ℝ] := (Real.cos α₀ : ℍ[ℝ]) + Real.sin α₀ • u₀
  let Q₁ : ℍ[ℝ] := (Real.cos α₁ : ℍ[ℝ]) + Real.sin α₁ • u₁; let P : ℍ[ℝ] := Q₀ * Q₁
  have hPm : Quaternion.normSq P = 1 := (Quaternion.mem_unitary_iff_normSq_eq_one P).mp
    (Submonoid.mul_mem _ (polar_mem_unitary α₀ rfl hu₀1) (polar_mem_unitary α₁ rfl hu₁1))
  have hPre : P.re = s * Real.cos α₂ := by
    rw [show P.re = Real.cos α₀ * Real.cos α₁ - Real.sin α₀ * Real.sin α₁ * pureDot u₀ u₁ from
      polar_mul_re α₀ α₁ rfl rfl, show pureDot u₀ u₁ = d by simp [pureDot, u₀, u₁], hd_eq]
  let u₂ : ℍ[ℝ] := (-s / Real.sin α₂) • P.im
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hu₂1 : Quaternion.normSq u₂ = 1 := by
    have hPns : P.re ^ 2 + Quaternion.normSq P.im = 1 := by
      simp only [Quaternion.normSq_def', Quaternion.re_im, Quaternion.imI_im,
        Quaternion.imJ_im, Quaternion.imK_im] at hPm ⊢; linarith
    have him_eq : Quaternion.normSq P.im = Real.sin α₂ ^ 2 := by
      have h1 : (s * Real.cos α₂) ^ 2 = Real.cos α₂ ^ 2 := by rw [mul_pow, hs2, one_mul]
      rw [hPre, h1] at hPns; linarith [Real.cos_sq_add_sin_sq α₂]
    simp only [u₂, Quaternion.normSq_smul, him_eq, div_pow, neg_sq, hs2]; field_simp [hsin₂.ne']
  let Q₂ : ℍ[ℝ] := (Real.cos α₂ : ℍ[ℝ]) + Real.sin α₂ • u₂
  have hQ₂_eq : Q₂ = (s : ℍ[ℝ]) * star P := by
    have hs_mul : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hs_cos : Real.cos α₂ = s * P.re := by rw [hPre, ← mul_assoc, hs_mul, one_mul]
    have hs_im : Real.sin α₂ • u₂ = -s • P.im := by
      simp only [u₂, smul_smul]; congr 1; field_simp [hsin₂.ne']
    have hstar : star P = (P.re : ℍ[ℝ]) - P.im := by ext <;> simp
    simp only [Q₂, hs_cos, hs_im, hstar, mul_sub]; ext <;> simp [Quaternion.coe_mul_eq_smul]
  have hsurf : P * Q₂ = (s : ℍ[ℝ]) := by
    have hPstar : P * star P = 1 := by rw [Quaternion.normSq_eq_normForm] at hPm; simp [hPm]
    rw [hQ₂_eq, ← mul_assoc, ← Quaternion.coe_commutes, mul_assoc, hPstar, mul_one]
  have hne : Q₀ * Q₁ ≠ Q₁ * Q₀ := by
    have h01 : (Q₀ * Q₁).imK = Real.sin α₀ * (Real.sin α₁ * Real.sqrt (1 - d ^ 2)) := by
      simp [Q₀, Q₁, u₀, u₁]
    have h10 : (Q₁ * Q₀).imK = -(Real.sin α₀ * (Real.sin α₁ * Real.sqrt (1 - d ^ 2))) := by
      simp [Q₀, Q₁, u₀, u₁]; ring
    have hpos : 0 < Real.sin α₀ * (Real.sin α₁ * Real.sqrt (1 - d ^ 2)) :=
      mul_pos hsin₀ (mul_pos hsin₁ (Real.sqrt_pos.mpr hd2_pos))
    intro h; have hk := congrArg QuaternionAlgebra.imK h; linarith
  exact ⟨(u₀, u₁, u₂), rfl, hu₀1, rfl, hu₁1, by simp [u₂], hu₂1, hsurf, hne⟩

private noncomputable def buildRepWithSpec {p q r : ℕ} {b q₁ q₂ q₃ : ℤ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (t : FintushelSternTriple p q r b q₁ q₂ q₃) :
    { ρ : IrreducibleSU2Rep (brieskornGroup p q r b q₁ q₂ q₃) //
      (qRep ρ.1 brieskornGenH : ℍ[ℝ]) = (if t.sign then -1 else 1) ∧
      (qRep ρ.1 (brieskornGenX 0) : ℍ[ℝ]).re = Real.cos (Real.pi * (t.l₁ : ℝ) / p) ∧
      (qRep ρ.1 (brieskornGenX 1) : ℍ[ℝ]).re = Real.cos (Real.pi * (t.l₂ : ℝ) / q) ∧
      (qRep ρ.1 (brieskornGenX 2) : ℍ[ℝ]).re = Real.cos (Real.pi * (t.l₃ : ℝ) / r) } := by
  classical
  rcases t with ⟨ε, l₁, l₂, l₃, ⟨hl₁0, hl₁p, hl₂0, hl₂q, hl₃0, hl₃r, hm₁, hm₂, hm₃, hlow, hup⟩⟩
  let α₀ : ℝ := Real.pi * (l₁ : ℝ) / p; let α₁ : ℝ := Real.pi * (l₂ : ℝ) / q
  let α₂ : ℝ := Real.pi * (l₃ : ℝ) / r; let s : ℝ := if !ε ∨ Even b then 1 else -1
  obtain ⟨hα₀0, hα₀π⟩ := pi_mul_div_pos_lt_pi hl₁0 hl₁p
  obtain ⟨hα₁0, hα₁π⟩ := pi_mul_div_pos_lt_pi hl₂0 hl₂q
  obtain ⟨hα₂0, hα₂π⟩ := pi_mul_div_pos_lt_pi hl₃0 hl₃r
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  obtain ⟨⟨u₀, u₁, u₂⟩, hu₀0, hu₀1, hu₁0, hu₁1, hu₂0, hu₂1, hsurf, hne⟩ :=
    polarTriWitness hα₀0 hα₀π hα₁0 hα₁π hα₂0 hα₂π hs
      ((tri_cos_iff_rat hl₁0 hl₁p hl₂0 hl₂q hl₃0 hl₃r ε b).mpr ⟨hlow, hup⟩)
  dsimp only at hu₀0 hu₀1 hu₁0 hu₁1 hu₂0 hu₂1 hsurf hne
  let uQ : Fin 3 → unitary ℍ[ℝ] := ![⟨_, polar_mem_unitary α₀ hu₀0 hu₀1⟩,
    ⟨_, polar_mem_unitary α₁ hu₁0 hu₁1⟩, ⟨_, polar_mem_unitary α₂ hu₂0 hu₂1⟩]
  let uH : unitary ℍ[ℝ] := ⟨if ε then -1 else 1, by
    rw [Quaternion.mem_unitary_iff_normSq_eq_one]; cases ε <;> norm_num⟩
  have hH_cent : (uH : ℍ[ℝ]) = 1 ∨ (uH : ℍ[ℝ]) = -1 := by cases ε <;> simp [uH]
  have hcomm : ∀ j, ⁅qToSU2 (uQ j), qToSU2 uH⁆ = 1 := fun j ↦ by
    rw [commutatorElement_eq_one_iff_mul_comm]
    exact ((unitary_commute_all_iff.mpr hH_cent) (uQ j)).symm.map qToSU2.toMonoidHom
  have hrel : ∀ j, qToSU2 (uQ j) ^ (![p, q, r] j) * qToSU2 uH ^ (![q₁, q₂, q₃] j) = 1 := by
    intro j; rw [← map_pow, ← map_zpow, ← map_mul, ← map_one qToSU2]; congr 1; apply Subtype.ext
    simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, OneMemClass.coe_one,
      unitary_central_zpow uH hH_cent]
    fin_cases j
    · exact (brieskorn_seifert_root_iff hp hα₀0 hα₀π hu₀0 hu₀1 ε q₁).mpr ⟨l₁, hl₁0, hl₁p, hm₁, rfl⟩
    · exact (brieskorn_seifert_root_iff hq hα₁0 hα₁π hu₁0 hu₁1 ε q₂).mpr ⟨l₂, hl₂0, hl₂q, hm₂, rfl⟩
    · exact (brieskorn_seifert_root_iff hr hα₂0 hα₂π hu₂0 hu₂1 ε q₃).mpr ⟨l₃, hl₃0, hl₃r, hm₃, rfl⟩
  have hsurf_su2 : qToSU2 (uQ 0) * qToSU2 (uQ 1) * qToSU2 (uQ 2) = qToSU2 uH ^ b := by
    rw [← map_mul, ← map_mul, ← map_zpow]; congr 1; apply Subtype.ext
    simp only [Submonoid.coe_mul, unitary_central_zpow uH hH_cent]
    change _ = (if ε then (-1 : ℍ[ℝ]) else 1) ^ b; rw [unitary_sign_zpow]; exact hsurf
  let ρ : brieskornGroup p q r b q₁ q₂ q₃ →* Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    brieskornLift (fun j ↦ qToSU2 (uQ j)) (qToSU2 uH) hcomm hrel hsurf_su2
  have hirr : IsIrreducibleSU2Rep ρ := by
    rw [isIrreducibleSU2Rep_brieskorn_iff]; intro hc
    have hc01 := (hc 0 1).eq; simp only [ρ, brieskornLift_x, ← map_mul] at hc01
    exact hne (by simpa [uQ] using congrArg Subtype.val (qToSU2.injective hc01))
  refine ⟨⟨ρ, hirr⟩, ?_, ?_, ?_, ?_⟩ <;> simp [ρ, qRep, qToSU2, uH, uQ, hu₀0, hu₁0, hu₂0, α₀, α₁,
    α₂]

/-- Explicit bijection between the irreducible `SU(2)` character variety of `brieskornGroup`
and the Fintushel–Stern parameter space `FintushelSternTriple p q r b q₁ q₂ q₃`. -/
noncomputable def brieskornIrreducibleSU2EquivFintushelStern {p q r : ℕ} {b q₁ q₂ q₃ : ℤ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    IrreducibleSU2CharacterVariety (brieskornGroup p q r b q₁ q₂ q₃) ≃
      FintushelSternTriple p q r b q₁ q₂ q₃ where
  toFun := Quotient.lift (fun ρ ↦ (extractTripleWithSpec hp hq hr ρ).1)
    (fun _ _ h ↦ extractTriple_conj hp hq hr h)
  invFun t := ⟦(buildRepWithSpec hp hq hr t).1⟧
  left_inv c := by
    induction c using Quotient.inductionOn with
    | _ ρ₁ =>
      apply Quotient.sound
      let t := (extractTripleWithSpec hp hq hr ρ₁).1
      obtain ⟨hε₁, h0₁, h1₁, h2₁⟩ := (extractTripleWithSpec hp hq hr ρ₁).2
      let ρ₂ := (buildRepWithSpec hp hq hr t).1
      obtain ⟨hε₂, h0₂, h1₂, h2₂⟩ := (buildRepWithSpec hp hq hr t).2
      change SU2RepConjugate ρ₂ ρ₁
      let α₀ := Real.arccos (qRep ρ₁.1 (brieskornGenX 0) : ℍ[ℝ]).re
      let α₁ := Real.arccos (qRep ρ₁.1 (brieskornGenX 1) : ℍ[ℝ]).re
      let α₂ := Real.arccos (qRep ρ₁.1 (brieskornGenX 2) : ℍ[ℝ]).re
      let u₀ := (Real.sin α₀)⁻¹ • (qRep ρ₁.1 (brieskornGenX 0) : ℍ[ℝ]).im
      let u₁ := (Real.sin α₁)⁻¹ • (qRep ρ₁.1 (brieskornGenX 1) : ℍ[ℝ]).im
      let β₀ := Real.arccos (qRep ρ₂.1 (brieskornGenX 0) : ℍ[ℝ]).re
      let β₁ := Real.arccos (qRep ρ₂.1 (brieskornGenX 1) : ℍ[ℝ]).re
      let β₂ := Real.arccos (qRep ρ₂.1 (brieskornGenX 2) : ℍ[ℝ]).re
      let v₀ := (Real.sin β₀)⁻¹ • (qRep ρ₂.1 (brieskornGenX 0) : ℍ[ℝ]).im
      let v₁ := (Real.sin β₁)⁻¹ • (qRep ρ₂.1 (brieskornGenX 1) : ℍ[ℝ]).im
      have hα₀ : β₀ = α₀ := by
        dsimp [β₀, α₀]; rw [h0₂, h0₁, arccos_cos_pi_div t.admissible.2.1.le hp]
      have hα₁ : β₁ = α₁ := by
        dsimp [β₁, α₁]; rw [h1₂, h1₁, arccos_cos_pi_div t.admissible.2.2.2.1.le hq]
      have hα₂ : β₂ = α₂ := by
        dsimp [β₂, α₂]; rw [h2₂, h2₁, arccos_cos_pi_div t.admissible.2.2.2.2.2.1.le hr]
      obtain ⟨hα₀0, hα₀π, hα₁0, hα₁π, hu₀0, hu₀1, hu₁0, hu₁1, hq₁₀, hq₁₁, _, _, hd1⟩ :=
        brieskorn_polar_surface_dot ρ₁ t.sign hε₁
      obtain ⟨_, _, _, _, hv₀0, hv₀1, hv₁0, hv₁1, hq₂₀, hq₂₁, hdot_lt, _, hd2⟩ :=
        brieskorn_polar_surface_dot ρ₂ t.sign hε₂
      have hd2' : Real.cos α₀ * Real.cos α₁ - Real.sin α₀ * Real.sin α₁ * pureDot v₀ v₁ =
          (if !t.sign ∨ Even b then 1 else -1) * Real.cos α₂ := by
        rw [← hα₀, ← hα₁, ← hα₂]; exact hd2
      have hsin_prod : Real.sin α₀ * Real.sin α₁ ≠ 0 := (mul_pos
        (Real.sin_pos_of_pos_of_lt_pi hα₀0 hα₀π) (Real.sin_pos_of_pos_of_lt_pi hα₁0 hα₁π)).ne'
      obtain ⟨g, hg0, hg1⟩ := exists_unitary_conj_pair v₀ v₁ u₀ u₁ hv₀0 hv₀1 hv₁0 hv₁1 hu₀0 hu₀1
        hu₁0 hu₁1 (mul_left_cancel₀ hsin_prod (by linarith)) hdot_lt
      refine ⟨qToSU2 g, fun x ↦ ?_⟩
      suffices hq : ∀ y, qRep ρ₁.1 y = g * qRep ρ₂.1 y * g⁻¹ by
        have hx := congrArg qToSU2 (hq x); simpa [qRep, qToSU2, map_mul, map_inv] using hx
      have hgenX_aux : ∀ (j : Fin 3) (α β : ℝ) (u v : ℍ[ℝ]), β = α →
          (qRep ρ₂.1 (brieskornGenX j) : ℍ[ℝ]) = (Real.cos β : ℍ[ℝ]) + Real.sin β • v →
          (qRep ρ₁.1 (brieskornGenX j) : ℍ[ℝ]) = (Real.cos α : ℍ[ℝ]) + Real.sin α • u →
          (g : ℍ[ℝ]) * v * star (g : ℍ[ℝ]) = u →
          qRep ρ₁.1 (brieskornGenX j) = g * qRep ρ₂.1 (brieskornGenX j) * g⁻¹ := fun j α β u v
          hβα hq2 hq1 hgv ↦ Subtype.ext (by
        rw [Submonoid.coe_mul, Submonoid.coe_mul, unitary_star_eq_inv, hq2, hβα]
        exact hq1.trans (polar_conj_eq g α hgv).symm)
      have hgenX0 := hgenX_aux 0 α₀ β₀ u₀ v₀ hα₀ hq₂₀ hq₁₀ hg0
      have hgenX1 := hgenX_aux 1 α₁ β₁ u₁ v₁ hα₁ hq₂₁ hq₁₁ hg1
      have hh_eq : qRep ρ₁.1 brieskornGenH = qRep ρ₂.1 brieskornGenH :=
        Subtype.ext (hε₁.trans hε₂.symm)
      have hH_cent := (unitary_commute_all_iff.mpr (brieskorn_irreducible_h_central ρ₁)) g
      have hgenH : qRep ρ₁.1 brieskornGenH = g * qRep ρ₂.1 brieskornGenH * g⁻¹ := by
        rw [← hh_eq, hH_cent.symm.eq, mul_assoc, mul_inv_cancel, mul_one]
      have hHb_conj : qRep ρ₁.1 brieskornGenH ^ b = g * qRep ρ₂.1 brieskornGenH ^ b * g⁻¹ := by
        rw [← hh_eq, (hH_cent.zpow_left b).symm.eq, mul_assoc, mul_inv_cancel, mul_one]
      have hgenX2 : qRep ρ₁.1 (brieskornGenX 2) = g * qRep ρ₂.1 (brieskornGenX 2) * g⁻¹ := by
        have hs1 := congrArg (qRep ρ₁.1) (brieskorn_surface_rel (p := p) (q := q) (r := r)
          (b := b) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃))
        have hs2 := congrArg (qRep ρ₂.1) (brieskorn_surface_rel (p := p) (q := q) (r := r)
          (b := b) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃))
        simp only [map_mul, map_zpow] at hs1 hs2
        rw [eq_inv_mul_of_mul_eq hs1, eq_inv_mul_of_mul_eq hs2, hgenX0, hgenX1, hHb_conj]; group
      have hom_eq : qRep ρ₁.1 = (MulAut.conj g).toMonoidHom.comp (qRep ρ₂.1) :=
        brieskorn_hom_ext (fun j ↦ by fin_cases j <;> [exact hgenX0; exact hgenX1; exact hgenX2])
          hgenH
      exact fun y ↦ congrArg (fun φ ↦ φ y) hom_eq
  right_inv t := by
    dsimp only
    let ρ := (buildRepWithSpec hp hq hr t).1
    obtain ⟨hε, h0, h1, h2⟩ := (buildRepWithSpec hp hq hr t).2
    obtain ⟨hε', h0', h1', h2'⟩ := (extractTripleWithSpec hp hq hr ρ).2
    change (extractTripleWithSpec hp hq hr ρ).1 = t
    exact FintushelSternTriple.ext
      (bool_ite_neg_one_inj (by rw [← hε', hε]))
      (cancel_pi_div hp (by rw [← h0', h0, arccos_cos_pi_div t.admissible.2.1.le hp]))
      (cancel_pi_div hq (by rw [← h1', h1, arccos_cos_pi_div t.admissible.2.2.2.1.le hq]))
      (cancel_pi_div hr (by rw [← h2', h2, arccos_cos_pi_div t.admissible.2.2.2.2.2.1.le hr]))

/-! ## Section 5: Exact Class Counts and Fintushel–Stern Casson Invariant -/

private lemma mem_fintushelSternTriple_finset_iff (p q r : ℕ) (b q₁ q₂ q₃ : ℤ)
    (x : Bool × ℕ × ℕ × ℕ) :
    x ∈ FintushelSternTriple.finset p q r b q₁ q₂ q₃ ↔
      IsFintushelSternTriple p q r b q₁ q₂ q₃ x := by
  classical
  rcases x with ⟨ε, l₁, l₂, l₃⟩
  simp only [FintushelSternTriple.finset, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, Finset.mem_Ioo, true_and, isFintushelSternTriple_iff]
  exact ⟨fun h ↦ h.2, fun h ↦
    ⟨⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩, ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩⟩, h⟩⟩

/-- Equivalence between `FintushelSternTriple` and elements of `FintushelSternTriple.finset`. -/
noncomputable def FintushelSternTriple.equivFinset (p q r : ℕ) (b q₁ q₂ q₃ : ℤ) :
    FintushelSternTriple p q r b q₁ q₂ q₃ ≃
      { x : Bool × ℕ × ℕ × ℕ // x ∈ FintushelSternTriple.finset p q r b q₁ q₂ q₃ } where
  toFun x :=
    ⟨(x.sign, x.l₁, x.l₂, x.l₃),
      (mem_fintushelSternTriple_finset_iff p q r b q₁ q₂ q₃ _).mpr x.admissible⟩
  invFun x :=
    ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2,
      (mem_fintushelSternTriple_finset_iff p q r b q₁ q₂ q₃ x.1).mp x.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by rcases x with ⟨⟨_, _, _, _⟩, _⟩; rfl

/-- The cardinality `Nat.card` of `FintushelSternTriple` equals `FintushelSternTriple.card`. -/
theorem FintushelSternTriple.natCard_eq (p q r : ℕ) (b q₁ q₂ q₃ : ℤ) :
    Nat.card (FintushelSternTriple p q r b q₁ q₂ q₃) =
      FintushelSternTriple.card p q r b q₁ q₂ q₃ := by
  rw [Nat.card_congr (FintushelSternTriple.equivFinset p q r b q₁ q₂ q₃),
    Nat.card_eq_fintype_card, Fintype.card_coe, FintushelSternTriple.card_def]

/-- Exact Fintushel–Stern class count for `brieskornGroup p q r b q₁ q₂ q₃`. -/
theorem brieskorn_irreducibleSU2_classCount {p q r : ℕ} {b q₁ q₂ q₃ : ℤ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    Nat.card (IrreducibleSU2CharacterVariety (brieskornGroup p q r b q₁ q₂ q₃)) =
      FintushelSternTriple.card p q r b q₁ q₂ q₃ :=
  (Nat.card_congr (brieskornIrreducibleSU2EquivFintushelStern hp hq hr)).trans
    (FintushelSternTriple.natCard_eq p q r b q₁ q₂ q₃)

/-- Combined integer homology sphere and class-count theorem for `Σ(p, q, r)`. -/
theorem brieskornSphere_isIntegerHomSph_and_classCount {p q r : ℕ} {b q₁ q₂ q₃ : ℤ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (hpq : p.Coprime q) (hpr : p.Coprime r)
    (hqr : q.Coprime r) (hnorm : BrieskornSeifertNormalized p q r b q₁ q₂ q₃) :
    Subsingleton (Group.Abelianization (brieskornGroup p q r b q₁ q₂ q₃)) ∧
      Nat.card (IrreducibleSU2CharacterVariety (brieskornGroup p q r b q₁ q₂ q₃)) =
        FintushelSternTriple.card p q r b q₁ q₂ q₃ :=
  ⟨brieskornSphere_pqr_isIntegerHomSph hpq hpr hqr hnorm,
    brieskorn_irreducibleSU2_classCount (by omega) (by omega) (by omega)⟩

private lemma sixSubOne_mem_bounds {k : ℕ} (hk : 1 ≤ k) {x : Bool × ℕ × ℕ × ℕ}
    (hx : IsFintushelSternTriple 2 3 (6 * k - 1) (-2) 1 2 (5 * (k : ℤ) - 1) x) :
    x.1 = true ∧ x.2.1 = 1 ∧ x.2.2.1 = 2 ∧
      (x.2.2.2 - (k + 1)) / 2 < 2 * k ∧ k + 1 + 2 * ((x.2.2.2 - (k + 1)) / 2) = x.2.2.2 := by
  rcases x with ⟨ε, l₁, l₂, l₃⟩
  rcases hx with ⟨hl₁0, hl₁p, hl₂0, hl₂q, hl₃0, hl₃r, hm₁, hm₂, hm₃, hlow, hup⟩
  have hl₁ : l₁ = 1 := by omega
  have hε : ε = true := by cases ε; { rw [hl₁] at hm₁; exact absurd hm₁ (by decide) }; rfl
  subst hε; simp only [ite_true] at hm₂ hm₃
  have hl₂ : l₂ = 2 := by
    rw [int_modEq_two_iff_even] at hm₂; obtain ⟨m, hm⟩ := hm₂.mpr ⟨1, rfl⟩; omega
  have hev : Even (-2 : ℤ) := ⟨-1, rfl⟩
  have hrpos : (0 : ℚ) < ((6 * k - 1 : ℕ) : ℚ) := by exact_mod_cast show 0 < 6 * k - 1 by omega
  have hcast : ((6 * k - 1 : ℕ) : ℚ) = 6 * (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  simp only [hl₁, hl₂, hev, or_true, ite_true] at hlow hup; norm_num at hlow hup
  rw [lt_div_iff₀ hrpos, hcast] at hlow; rw [div_lt_iff₀ hrpos, hcast] at hup
  have hlow_z : 6 * (k : ℤ) - 1 < 6 * (l₃ : ℤ) := by
    exact_mod_cast (by linarith : 6 * (k : ℚ) - 1 < 6 * (l₃ : ℚ))
  have hup_z : 6 * (l₃ : ℤ) < 30 * (k : ℤ) - 5 := by
    exact_mod_cast (by linarith : 6 * (l₃ : ℚ) < 30 * (k : ℚ) - 5)
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hm₃
  refine ⟨rfl, hl₁, hl₂, ?_, ?_⟩ <;> dsimp only <;> omega

private def fin2kEquivSixSubOne (k : ℕ) (hk : 1 ≤ k) :
    Fin (2 * k) ≃ FintushelSternTriple 2 3 (6 * k - 1) (-2) 1 2 (5 * (k : ℤ) - 1) where
  toFun i := ⟨true, 1, 2, k + 1 + 2 * i.1, by
    have hi := i.2; have hev : Even (-2 : ℤ) := ⟨-1, rfl⟩
    have hrpos : (0 : ℚ) < ((6 * k - 1 : ℕ) : ℚ) := by exact_mod_cast show 0 < 6 * k - 1 by omega
    have hcast : ((6 * k - 1 : ℕ) : ℚ) = 6 * (k : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [ite_true, Int.modEq_iff_dvd]; exact ⟨2 * (k : ℤ) - 1 - i.1, by push_cast; ring⟩
    · simp only [hev, or_true, ite_true]; norm_num; rw [lt_div_iff₀ hrpos, hcast]
      have : (0 : ℚ) ≤ i.1 := by positivity
      linarith
    · simp only [hev, or_true, ite_true]; norm_num; rw [div_lt_iff₀ hrpos, hcast]
      have hi_le : (i.1 : ℚ) + 1 ≤ 2 * (k : ℚ) := by exact_mod_cast i.2
      linarith⟩
  invFun x := ⟨(x.l₃ - (k + 1)) / 2, (sixSubOne_mem_bounds hk x.admissible).2.2.2.1⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv x := by
    obtain ⟨hε, hl₁, hl₂, _, hl₃⟩ := sixSubOne_mem_bounds hk x.admissible
    exact FintushelSternTriple.ext hε.symm hl₁.symm hl₂.symm hl₃

private lemma sixAddOne_mem_bounds {k : ℕ} (hk : 1 ≤ k) {x : Bool × ℕ × ℕ × ℕ}
    (hx : IsFintushelSternTriple 2 3 (6 * k + 1) (-1) 1 1 (k : ℤ) x) :
    x.1 = true ∧ x.2.1 = 1 ∧ x.2.2.1 = 1 ∧
      (x.2.2.2 - (k + 2)) / 2 < 2 * k ∧ k + 2 + 2 * ((x.2.2.2 - (k + 2)) / 2) = x.2.2.2 := by
  rcases x with ⟨ε, l₁, l₂, l₃⟩
  rcases hx with ⟨hl₁0, hl₁p, hl₂0, hl₂q, _, _, hm₁, hm₂, hm₃, hlow, hup⟩
  have hl₁ : l₁ = 1 := by omega
  have hε : ε = true := by cases ε; { rw [hl₁] at hm₁; exact absurd hm₁ (by decide) }; rfl
  subst hε; simp only [ite_true] at hm₂ hm₃
  have hl₂ : l₂ = 1 := by
    rw [int_modEq_two_iff_even] at hm₂; rcases Nat.even_or_odd l₂ with ⟨m, hm⟩ | ⟨m, hm⟩
    · exfalso; obtain ⟨n, hn⟩ := hm₂.mp ⟨m, hm⟩; omega
    · omega
  have hne : ¬(!true ∨ Even (-1 : ℤ)) := by simp
  simp only [hl₁, hl₂, hne, ite_false] at hlow hup; norm_num at hlow hup
  have hlow' : (l₃ : ℚ) / (6 * (k : ℚ) + 1) < 5 / 6 := by linarith
  have hup' : (1 : ℚ) / 6 < (l₃ : ℚ) / (6 * (k : ℚ) + 1) := by linarith
  rw [div_lt_iff₀ (by positivity)] at hlow'; rw [lt_div_iff₀ (by positivity)] at hup'
  have hlow_z : 6 * (l₃ : ℤ) < 30 * (k : ℤ) + 5 := by
    exact_mod_cast (by linarith : 6 * (l₃ : ℚ) < 30 * (k : ℚ) + 5)
  have hup_z : 6 * (k : ℤ) + 1 < 6 * (l₃ : ℤ) := by
    exact_mod_cast (by linarith : 6 * (k : ℚ) + 1 < 6 * (l₃ : ℚ))
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hm₃
  refine ⟨rfl, hl₁, hl₂, ?_, ?_⟩ <;> dsimp only <;> omega

private def fin2kEquivSixAddOne (k : ℕ) (hk : 1 ≤ k) :
    Fin (2 * k) ≃ FintushelSternTriple 2 3 (6 * k + 1) (-1) 1 1 (k : ℤ) where
  toFun i := ⟨true, 1, 1, k + 2 + 2 * i.1, by
    have hi := i.2; have hne : ¬(!true ∨ Even (-1 : ℤ)) := by simp
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [ite_true, Int.modEq_iff_dvd]; exact ⟨-(1 + (i.1 : ℤ)), by push_cast; ring⟩
    · simp only [hne, ite_false]; norm_num
      have hlt : ((k : ℚ) + 2 + 2 * (i.1 : ℚ)) / (6 * (k : ℚ) + 1) < 5 / 6 := by
        rw [div_lt_iff₀ (by positivity)]
        have : (i.1 : ℚ) + 1 ≤ 2 * (k : ℚ) := by exact_mod_cast i.2
        linarith
      linarith
    · simp only [hne, ite_false]; norm_num
      have hgt : (1 : ℚ) / 6 < ((k : ℚ) + 2 + 2 * (i.1 : ℚ)) / (6 * (k : ℚ) + 1) := by
        rw [lt_div_iff₀ (by positivity)]
        have : (0 : ℚ) ≤ i.1 := by positivity
        linarith
      linarith⟩
  invFun x := ⟨(x.l₃ - (k + 2)) / 2, (sixAddOne_mem_bounds hk x.admissible).2.2.2.1⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv x := by
    obtain ⟨hε, hl₁, hl₂, _, hl₃⟩ := sixAddOne_mem_bounds hk x.admissible
    exact FintushelSternTriple.ext hε.symm hl₁.symm hl₂.symm hl₃

/-- For `k ≥ 1`, `Σ(2, 3, 6k - 1)` has exactly `2k` irreducible `SU(2)` classes. -/
theorem brieskorn_23_sixSubOne_irreducibleSU2_card {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (IrreducibleSU2CharacterVariety
      (brieskornGroup 2 3 (6 * k - 1) (-2) 1 2 (5 * (k : ℤ) - 1))) = 2 * k := by
  rw [Nat.card_congr (brieskornIrreducibleSU2EquivFintushelStern (p := 2) (q := 3)
    (r := 6 * k - 1) (b := -2) (q₁ := 1) (q₂ := 2) (q₃ := 5 * (k : ℤ) - 1)
    (by omega) (by omega) (by omega)), ← Nat.card_congr (fin2kEquivSixSubOne k hk),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For `k ≥ 1`, `Σ(2, 3, 6k + 1)` has exactly `2k` irreducible `SU(2)` classes. -/
theorem brieskorn_23_sixAddOne_irreducibleSU2_card {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (IrreducibleSU2CharacterVariety
      (brieskornGroup 2 3 (6 * k + 1) (-1) 1 1 (k : ℤ))) = 2 * k := by
  rw [Nat.card_congr (brieskornIrreducibleSU2EquivFintushelStern (p := 2) (q := 3)
    (r := 6 * k + 1) (b := -1) (q₁ := 1) (q₂ := 1) (q₃ := (k : ℤ))
    (by omega) (by omega) (by omega)), ← Nat.card_congr (fin2kEquivSixAddOne k hk),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The Poincaré homology sphere `Σ(2, 3, 5)` has exactly `2` irreducible `SU(2)` classes. -/
theorem brieskorn_235_irreducibleSU2_card :
    Nat.card (IrreducibleSU2CharacterVariety (brieskornGroup 2 3 5 (-2) 1 2 4)) = 2 := by
  simpa using brieskorn_23_sixSubOne_irreducibleSU2_card (k := 1) le_rfl

/-- The Brieskorn sphere `Σ(2, 3, 7)` has exactly `2` irreducible `SU(2)` classes. -/
theorem brieskorn_237_irreducibleSU2_card :
    Nat.card (IrreducibleSU2CharacterVariety (brieskornGroup 2 3 7 (-1) 1 1 1)) = 2 := by
  simpa using brieskorn_23_sixAddOne_irreducibleSU2_card (k := 1) le_rfl

/-- Fintushel–Stern Casson invariant `λ(Σ) = -|R^*(Σ)| / 2` for Brieskorn spheres. -/
noncomputable def brieskornCassonInvariant (p q r : ℕ) (b q₁ q₂ q₃ : ℤ) : ℤ :=
  -((Nat.card (IrreducibleSU2CharacterVariety (brieskornGroup p q r b q₁ q₂ q₃)) : ℤ) / 2)

/-- Unfolding lemma for `brieskornCassonInvariant`. -/
theorem brieskornCassonInvariant_def (p q r : ℕ) (b q₁ q₂ q₃ : ℤ) :
    brieskornCassonInvariant p q r b q₁ q₂ q₃ =
      -((Nat.card (IrreducibleSU2CharacterVariety (brieskornGroup p q r b q₁ q₂ q₃)) : ℤ) / 2) := by
  rfl

/-- Fintushel–Stern Casson invariant values for `Σ(2, 3, 5)`, `Σ(2, 3, 7)`, and
`Σ(2, 3, 6k ± 1)`. -/
theorem fintushelStern_poincareSphere_casson :
    brieskornCassonInvariant 2 3 5 (-2) 1 2 4 = -1 ∧
    brieskornCassonInvariant 2 3 7 (-1) 1 1 1 = -1 ∧
    (∀ k : ℕ, 1 ≤ k →
      brieskornCassonInvariant 2 3 (6 * k - 1) (-2) 1 2 (5 * (k : ℤ) - 1) = -(k : ℤ)) ∧
    (∀ k : ℕ, 1 ≤ k →
      brieskornCassonInvariant 2 3 (6 * k + 1) (-1) 1 1 (k : ℤ) = -(k : ℤ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [brieskornCassonInvariant_def, brieskorn_235_irreducibleSU2_card]
  · simp [brieskornCassonInvariant_def, brieskorn_237_irreducibleSU2_card]
  · intro k hk; rw [brieskornCassonInvariant_def, brieskorn_23_sixSubOne_irreducibleSU2_card hk]
    push_cast; omega
  · intro k hk; rw [brieskornCassonInvariant_def, brieskorn_23_sixAddOne_irreducibleSU2_card hk]
    push_cast; omega

/-- Non-vacuity witness showing `R^*(Σ(2, 3, 5))` contains at least two distinct classes. -/
theorem brieskorn_235_irreducibleSU2_exists_two_distinct :
    ∃ c₁ c₂ : IrreducibleSU2CharacterVariety (brieskornGroup 2 3 5 (-2) 1 2 4), c₁ ≠ c₂ := by
  let e : Fin 2 ≃ IrreducibleSU2CharacterVariety (brieskornGroup 2 3 5 (-2) 1 2 4) :=
    (fin2kEquivSixSubOne 1 le_rfl).trans
      (brieskornIrreducibleSU2EquivFintushelStern (p := 2) (q := 3) (r := 5)
        (b := -2) (q₁ := 1) (q₂ := 2) (q₃ := 4) (by norm_num) (by norm_num) (by norm_num)).symm
  exact ⟨e 0, e 1, fun h ↦ by simpa using e.injective h⟩

/-- Bridge unifying the Fintushel–Stern `SU(2)` character-variety Casson invariant, the trefoil
`(-1/k)`-surgery Casson and Rokhlin invariants, and the even unimodular plumbing/lattice Rokhlin
invariant `σ(W)/8 mod 2` on `Σ(2, 3, 5)` and the infinite family `Σ(2, 3, 6k - 1)` (`k ≥ 1`). -/
theorem brieskornCassonInvariant_eq_surgery_and_rokhlin :
    brieskornCassonInvariant 2 3 5 (-2) 1 2 4 =
      cassonSurgeryInvariant [cassonTrefoilStep (-1)] ∧
    (brieskornCassonInvariant 2 3 5 (-2) 1 2 4 : ZMod 2) =
      rokhlinSurgeryMu [cassonTrefoilStep (-1)] ∧
    (brieskornCassonInvariant 2 3 5 (-2) 1 2 4 : ZMod 2) =
      rokhlinLatticeMu brieskorn235PlumbingLattice ∧
    (∀ k : ℕ, 1 ≤ k →
      brieskornCassonInvariant 2 3 (6 * k - 1) (-2) 1 2 (5 * (k : ℤ) - 1) =
        cassonSurgeryInvariant [cassonTrefoilStep (-(k : ℤ))] ∧
      (brieskornCassonInvariant 2 3 (6 * k - 1) (-2) 1 2 (5 * (k : ℤ) - 1) : ZMod 2) =
        rokhlinSurgeryMu [cassonTrefoilStep (-(k : ℤ))] ∧
      (brieskornCassonInvariant 2 3 (6 * k - 1) (-2) 1 2 (5 * (k : ℤ) - 1) : ZMod 2) =
        rokhlinLatticeMu (-(TauCeti.IntegralLattice.e8PowLattice k))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fintushelStern_poincareSphere_casson.1, casson_rokhlin_trefoil_poincare.1]
  · rw [fintushelStern_poincareSphere_casson.1, casson_rokhlin_trefoil_poincare.2.1]
    decide
  · rw [fintushelStern_poincareSphere_casson.1,
      ← casson_rokhlin_trefoil_poincare.2.2.2,
      casson_rokhlin_trefoil_poincare.2.1]
    decide
  · intro k hk
    have hlam := fintushelStern_poincareSphere_casson.2.2.1 k hk
    have hsurg := casson_rokhlin_trefoil_family k
    refine ⟨by rw [hlam, hsurg.1], ?_, ?_⟩
    · rw [hlam, hsurg.2]; simp [CharTwo.neg_eq]
    · rw [hlam, ← rokhlinSurgeryMu_trefoil_eq_rokhlinLatticeMu_neg_e8Pow, hsurg.2]
      simp [CharTwo.neg_eq]

end PaperLib.LowDimTopology.Casson
