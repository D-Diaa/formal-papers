/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.DifferentialGraded.BVMasterEquation.ModuleAction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Fin

/-!
# Pairwise BV Antibrackets for $L_\infty$-Module Actions

Computes all pairwise Batalin--Vilkovisky antibrackets among the three summands `bvModQ`, `bvModT`,
and `bvModL` of the $L_\infty$-module BV action `bvActionLInfinityModule`, and combines them into
the full antibracket expansion `bvBracket_bvActionLInfinityModule`.

## Main declarations

- `DifferentialGraded.bvBracket_bvModL_self`, `DifferentialGraded.bvBracket_bvModQ_bvModL`,
  `DifferentialGraded.bvBracket_bvModQ_self`, `DifferentialGraded.bvBracket_bvModQ_bvModT`,
  `DifferentialGraded.bvBracket_bvModT_bvModL`, `DifferentialGraded.bvBracket_bvModT_self`:
  exact pairwise BV antibrackets of the action summands.
- `DifferentialGraded.bvBracket_bvActionLInfinityModule`:
  combined antibracket expansion `{S_{M_\infty}, S_{M_\infty}}`.
-/

@[expose] public section

open scoped BigOperators DirectSum

namespace DifferentialGraded

open TauCeti Superalgebra

section LInfinityModuleBracket

variable {R L M : Type*} [Field R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M]

/-! ### 1. Combinatorial sign and summation helpers -/

private lemma sum_split_matter_ghost {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (f : (ν₀ ⊕ (ι₁ ⊕ ν₁)) → BVAlgebra R ν₀ (ι₁ ⊕ ν₁)) :
    (∑ u : ν₀ ⊕ (ι₁ ⊕ ν₁), f u) =
      (∑ k : ν₀ ⊕ ν₁, f (matterCoord k)) + ∑ a : ι₁, f (ghostCoord a) := by
  simp_rw [Fintype.sum_sum_type, matterCoord_inl, matterCoord_inr, ghostCoord_def]
  abel

private lemma units_smul_mul_assoc {A : Type*} [Ring A] (u : ℤˣ) (x y : A) :
    (u • x) * y = u • (x * y) := by
  rw [Units.smul_def, Units.smul_def, smul_mul_assoc]

private lemma units_mul_smul_comm {A : Type*} [Ring A] (u : ℤˣ) (x y : A) :
    x * (u • y) = u • (x * y) := by
  rw [Units.smul_def, Units.smul_def, mul_smul_comm]

private lemma koszulSign_one_zmod2_nat : ∀ m : ℕ,
    (koszulSign 1 (m : ZMod 2) : ℤ) = (-1 : ℤ) ^ m
  | 0 => by decide
  | m + 1 => by
    rw [pow_succ, ← koszulSign_one_zmod2_nat m]
    push_cast
    rcases eq_zero_or_eq_one (m : ZMod 2) with h | h <;> · rw [h]; decide

private lemma koszulSign_nat_nat (a b : ℕ) :
    (koszulSign (a : ZMod 2) (b : ZMod 2) : ℤ) = (-1 : ℤ) ^ (a * b) := by
  induction a with
  | zero => simp
  | succ a ih =>
    push_cast
    rw [koszulSign_add_left, Units.val_mul, ih, koszulSign_one_zmod2_nat b,
      Nat.succ_mul, pow_add]

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma neg_one_pow_eq_or_int : ∀ n : ℕ, (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1
  | 0 => .inl rfl
  | n + 1 => by rcases neg_one_pow_eq_or_int n with h | h <;> simp [pow_succ, h]

private lemma choose_two_add (r s : ℕ) :
    (r + s).choose 2 = r.choose 2 + s.choose 2 + r * s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← Nat.add_assoc, choose_two_succ, choose_two_succ, ih, Nat.mul_succ]
    omega

/-! ### 2. Individual BV antibrackets among `bvModQ`, `bvModT`, and `bvModL` -/

/-- Self-bracket of the ghost Lie-algebra summand vanishes by the Jacobi identity of `L`. -/
theorem bvBracket_bvModL_self [CharZero R] {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀]
    [Fintype ν₁] (bL : Module.Basis ι₁ R L) :
    bvBracket (bvModL (R := R) (ν₀ := ν₀) (ν₁ := ν₁) bL) (bvModL bL) = 0 := by
  let f : (ι₁ ⊕ ν₁) → (ι₁ ⊕ ν₁) → (ι₁ ⊕ ν₁) → R := fun a b e ↦
    match a, b, e with
    | .inl a', .inl b', .inl e' => lieStructConst bL a' b' e'
    | _, _, _ => 0
  have hf_skew : ∀ a b d, f a b d = -f b a d := by
    rintro (a | a) (b | b) (d | d)
    · exact lieStructConst_antisymm bL a b d
    all_goals simp [f]
  have hf_jac : ∀ a b c e,
      ∑ d : ι₁ ⊕ ν₁, (f a b d * f d c e + f b c d * f d a e + f c a d * f d b e) = 0 := by
    rintro (a | a) (b | b) (c | c) (e | e)
    · rw [Fintype.sum_sum_type]
      simpa [f] using lieStructConst_jacobi bL a b c e
    all_goals
      rw [Fintype.sum_sum_type]
      simp [f]
  have hU : bvBracket (bvActionLieUnscaled (R := R) (ι₀ := ν₀) f) (bvActionLieUnscaled f) = 0 :=
    isClassicalMasterEquation_iff.mp
      ((isClassicalMasterEquation_bvActionLieUnscaled_iff hf_skew).mpr hf_jac)
  rw [bvModL_def]
  change bvBracket ((2 : R)⁻¹ • bvActionLieUnscaled f) ((2 : R)⁻¹ • bvActionLieUnscaled f) = 0
  rw [map_smul, map_smul, LinearMap.smul_apply, hU, smul_zero, smul_zero]

/-- Cross-bracket `{S_Q, S_L}` vanishes because `S_Q` and `S_L` depend on disjoint Darboux
variables. -/
theorem bvBracket_bvModQ_bvModL {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    (bL : Module.Basis ι₁ R L) (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (deg : ν₀ ⊕ ν₁ → ℤ)
    (hbM : ∀ i, bM i ∈ ℳ (deg i))
    (hdeg : ∀ i, (Even (deg i) ↔ ∃ i₀ : ν₀, i = .inl i₀) ∧
      (Odd (deg i) ↔ ∃ i₁ : ν₁, i = .inr i₁))
    {d : Module.End R M} (hd_mem : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → d m ∈ ℳ (q + 1)) :
    bvBracket (bvModQ (ι₁ := ι₁) bM d) (bvModL bL) = 0 := by
  rw [bvBracket_of_mem_zero_left_sum (bvModQ_mem_zero bM deg hbM hdeg hd_mem),
    sum_split_matter_ghost]
  have hm : (∑ k : ν₀ ⊕ ν₁,
      koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) k))
          (bvCoordParity (matterCoord (ι₁ := ι₁) k)) •
        (bvDerivCoord (R := R) (matterCoord k) (bvModQ bM d) *
            bvDerivAnti (matterCoord k) (bvModL bL) +
          bvDerivAnti (matterCoord k) (bvModQ bM d) *
            bvDerivCoord (matterCoord k) (bvModL bL))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [bvDerivAnti_matter_bvModL, bvDerivCoord_matter_bvModL, mul_zero, mul_zero, add_zero,
        smul_zero]
  have hg : (∑ a : ι₁,
      koszulSign (bvCoordParity (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) a))
          (bvCoordParity (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) a)) •
        (bvDerivCoord (R := R) (ghostCoord a) (bvModQ bM d) *
            bvDerivAnti (ghostCoord a) (bvModL bL) +
          bvDerivAnti (ghostCoord a) (bvModQ bM d) *
            bvDerivCoord (ghostCoord a) (bvModL bL))) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by
      rw [bvDerivCoord_ghost_bvModQ, bvDerivAnti_ghost_bvModQ, zero_mul, zero_mul, add_zero,
        smul_zero]
  rw [hm, hg, add_zero]

/-- Self-bracket `{S_Q, S_Q}` encodes `2 (d ∘ₗ d)`. -/
theorem bvBracket_bvModQ_self {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (deg : ν₀ ⊕ ν₁ → ℤ)
    (hbM : ∀ i, bM i ∈ ℳ (deg i))
    (hdeg : ∀ i, (Even (deg i) ↔ ∃ i₀ : ν₀, i = .inl i₀) ∧
      (Odd (deg i) ↔ ∃ i₁ : ν₁, i = .inr i₁))
    {d : Module.End R M} (hd_mem : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → d m ∈ ℳ (q + 1)) :
    bvBracket (bvModQ (ι₁ := ι₁) bM d) (bvModQ bM d) =
      (2 : R) • ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
        bM.repr ((d ∘ₗ d) (bM j)) i • (bvGradedAnti i * bvGradedField j) := by
  have hQ0 := bvModQ_mem_zero (ι₁ := ι₁) bM deg hbM hdeg hd_mem
  rw [bvBracket_of_mem_zero_left_sum hQ0, sum_split_matter_ghost]
  have hzero_ghost : (∑ a : ι₁, koszulSign (bvCoordParity (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) a))
      (bvCoordParity (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) a)) •
      (bvDerivCoord (R := R) (ghostCoord a) (bvModQ bM d) *
          bvDerivAnti (ghostCoord a) (bvModQ bM d) +
        bvDerivAnti (ghostCoord a) (bvModQ bM d) *
          bvDerivCoord (ghostCoord a) (bvModQ bM d))) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by
      rw [bvDerivCoord_ghost_bvModQ, bvDerivAnti_ghost_bvModQ, zero_mul, add_zero, smul_zero]
  rw [hzero_ghost, add_zero]
  have hterm : ∀ k : ν₀ ⊕ ν₁,
      koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) k))
          (bvCoordParity (matterCoord (ι₁ := ι₁) k)) •
        (bvDerivCoord (R := R) (matterCoord k) (bvModQ bM d) *
            bvDerivAnti (matterCoord k) (bvModQ bM d) +
          bvDerivAnti (matterCoord k) (bvModQ bM d) *
            bvDerivCoord (matterCoord k) (bvModQ bM d)) =
      (2 : R) • ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
        (bM.repr (d (bM k)) i * bM.repr (d (bM j)) k) •
          (bvGradedAnti i * bvGradedField j) := fun k ↦ by
    have hD0 : bvDerivCoord (R := R) (matterCoord (ι₁ := ι₁) k) (bvModQ bM d) ∈
        bvGrading R ν₀ (ι₁ ⊕ ν₁) (bvCoordParity (matterCoord (ι₁ := ι₁) k)) := by
      simpa using (isSuperderivation_bvDerivCoord _).map_mem hQ0
    have hD1 : bvDerivAnti (R := R) (matterCoord (ι₁ := ι₁) k) (bvModQ bM d) ∈
        bvGrading R ν₀ (ι₁ ⊕ ν₁) (bvCoordParity (matterCoord (ι₁ := ι₁) k) + 1) := by
      simpa using (isSuperderivation_bvDerivAnti _).map_mem hQ0
    have hcomm : bvDerivAnti (R := R) (matterCoord (ι₁ := ι₁) k) (bvModQ bM d) *
        bvDerivCoord (matterCoord k) (bvModQ bM d) =
        bvDerivCoord (matterCoord k) (bvModQ bM d) *
          bvDerivAnti (matterCoord k) (bvModQ bM d) := by
      have hk := IsSuperCommutative.mul_comm_koszul hD1 hD0
      have h0 : koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) k) + 1)
          (bvCoordParity (matterCoord (ι₁ := ι₁) k)) = 1 := by
        rcases eq_zero_or_eq_one (bvCoordParity (matterCoord (ι₁ := ι₁) k)) with hp | hp <;>
          simp [hp, show (1 + 1 : ZMod 2) = 0 by decide]
      simpa [h0] using hk
    rw [hcomm, ← two_smul R,
      bvDerivCoord_matter_bvModQ bM deg hbM hdeg hd_mem k,
      bvDerivAnti_matter_bvModQ bM d k, units_smul_mul_assoc]
    have hsign : ∀ X : BVAlgebra R ν₀ (ι₁ ⊕ ν₁),
        koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) k))
            (bvCoordParity (matterCoord (ι₁ := ι₁) k)) •
          ((2 : R) • koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) k))
            (bvCoordParity (matterCoord (ι₁ := ι₁) k)) • X) =
          (2 : R) • X := fun X ↦ by
      rcases eq_zero_or_eq_one (bvCoordParity (matterCoord (ι₁ := ι₁) k)) with hp | hp <;>
        simp [hp]
    rw [hsign]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  simp_rw [hterm, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  have hdj : d (bM j) = ∑ k : ν₀ ⊕ ν₁, bM.repr (d (bM j)) k • bM k := (bM.sum_repr _).symm
  let fi : M →ₗ[R] R := (Finsupp.lapply (R := R) i).comp bM.repr.toLinearMap
  change ∑ k : ν₀ ⊕ ν₁, bM.repr (d (bM k)) i * bM.repr (d (bM j)) k = fi (d (d (bM j)))
  conv_rhs => rw [hdj, map_sum d, map_sum fi]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul d, map_smul fi, smul_eq_mul, mul_comm]
  rfl

/-- Cross-bracket `{S_Q, S_{T,≤N}}` encodes the graded commutator
`d ∘ₗ T p - (-1)^p • (T p ∘ₗ d)` weighted by `((p + 1)!)⁻¹ (-1)^{\binom{p}{2} + p + 1}`. -/
theorem bvBracket_bvModQ_bvModT {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (deg : ν₀ ⊕ ν₁ → ℤ)
    (hbM : ∀ i, bM i ∈ ℳ (deg i))
    (hdeg : ∀ i, (Even (deg i) ↔ ∃ i₀ : ν₀, i = .inl i₀) ∧
      (Odd (deg i) ↔ ∃ i₁ : ν₁, i = .inr i₁))
    {d : Module.End R M} (hd_mem : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → d m ∈ ℳ (q + 1))
    {N : ℕ} {T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))}
    (hT_mem : ∀ p < N, ∀ ⦃q : ℤ⦄ (x : Fin (p + 1) → L) ⦃m : M⦄,
      m ∈ ℳ q → T p x m ∈ ℳ (q - (p : ℤ))) :
    bvBracket (bvModQ (ι₁ := ι₁) bM d) (bvModT bL bM N T) =
      ∑ p ∈ Finset.range N, ((p + 1).factorial : R)⁻¹ • (-1 : ℤ) ^ (p.choose 2 + p + 1) •
        ∑ a : Fin (p + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
          bM.repr ((d ∘ₗ T p (fun r ↦ bL (a r)) -
            (-1 : ℤ) ^ p • (T p (fun r ↦ bL (a r)) ∘ₗ d)) (bM j)) i •
            (bvCoordMonomial (fun r ↦ ghostCoord (a r)) * bvGradedAnti i * bvGradedField j) := by
  have hQ0 := bvModQ_mem_zero (ι₁ := ι₁) bM deg hbM hdeg hd_mem
  rw [bvBracket_of_mem_zero_left_sum hQ0, sum_split_matter_ghost]
  have hzero_ghost : (∑ a : ι₁, koszulSign (bvCoordParity (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) a))
      (bvCoordParity (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) a)) •
      (bvDerivCoord (R := R) (ghostCoord a) (bvModQ bM d) *
          bvDerivAnti (ghostCoord a) (bvModT bL bM N T) +
        bvDerivAnti (ghostCoord a) (bvModQ bM d) *
          bvDerivCoord (ghostCoord a) (bvModT bL bM N T))) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by
      rw [bvDerivCoord_ghost_bvModQ, bvDerivAnti_ghost_bvModQ, zero_mul, zero_mul, add_zero,
        smul_zero]
  rw [hzero_ghost, add_zero]
  have hterm : ∀ k : ν₀ ⊕ ν₁,
      koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) k))
          (bvCoordParity (matterCoord (ι₁ := ι₁) k)) •
        (bvDerivCoord (R := R) (matterCoord k) (bvModQ bM d) *
            bvDerivAnti (matterCoord k) (bvModT bL bM N T) +
          bvDerivAnti (matterCoord k) (bvModQ bM d) *
            bvDerivCoord (matterCoord k) (bvModT bL bM N T)) =
      ∑ p ∈ Finset.range N, ((p + 1).factorial : R)⁻¹ • (-1 : ℤ) ^ (p.choose 2 + p + 1) •
        ∑ a : Fin (p + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
          (bM.repr (d (bM k)) i * bM.repr (T p (fun r ↦ bL (a r)) (bM j)) k -
            (-1 : ℤ) ^ p •
              (bM.repr (T p (fun r ↦ bL (a r)) (bM k)) i * bM.repr (d (bM j)) k)) •
            (bvCoordMonomial (fun r ↦ ghostCoord (a r)) * bvGradedAnti i * bvGradedField j) :=
    fun k ↦ by
      rw [bvDerivCoord_matter_bvModQ bM deg hbM hdeg hd_mem k,
        bvDerivAnti_matter_bvModT bL bM N T k,
        bvDerivAnti_matter_bvModQ bM d k,
        bvDerivCoord_matter_bvModT bL bM deg hbM hdeg hT_mem k,
        units_smul_mul_assoc, units_mul_smul_comm, smul_add, smul_smul, smul_smul,
        Int.units_mul_self, one_smul, one_smul,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpN : p < N := Finset.mem_range.mp hp
      rw [mul_smul_comm ((p + 1).factorial : R)⁻¹,
        mul_smul_comm ((p + 1).factorial : R)⁻¹, ← smul_add]
      congr 1
      rw [mul_smul_comm ((-1 : ℤ) ^ p.choose 2),
        mul_smul_comm ((-1 : ℤ) ^ p.choose 2)]
      have h1 : (-1 : ℤ) ^ (p.choose 2) •
          ((∑ i : ν₀ ⊕ ν₁, bM.repr (d (bM k)) i • bvGradedAnti (ι₁ := ι₁) i) *
            (koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) k) + 1) ((p + 1 : ℕ) : ZMod 2) •
              ∑ a : Fin (p + 1) → ι₁, ∑ j : ν₀ ⊕ ν₁,
                bM.repr (T p (fun r ↦ bL (a r)) (bM j)) k •
                  (bvCoordMonomial (fun r ↦ ghostCoord (a r)) * bvGradedField j))) =
          (-1 : ℤ) ^ (p.choose 2 + p + 1) •
            ∑ a : Fin (p + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
              (bM.repr (d (bM k)) i * bM.repr (T p (fun r ↦ bL (a r)) (bM j)) k) •
                (bvCoordMonomial (R := R) (fun r ↦ ghostCoord (a r)) *
                  bvGradedAnti i * bvGradedField j) := by
        rw [units_mul_smul_comm, Finset.sum_mul, Finset.smul_sum, Finset.smul_sum]
        conv_lhs =>
          arg 2; ext i; rw [Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
          arg 2; ext a; rw [Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        conv_rhs => rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_rhs => rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul,
          smul_comm (koszulSign _ _) (bM.repr _ _ * _),
          smul_comm ((-1 : ℤ) ^ (p.choose 2)) (bM.repr _ _ * _),
          smul_comm ((-1 : ℤ) ^ (p.choose 2 + p + 1)) (bM.repr _ _ * _)]
        by_cases hqk : deg k + 1 = deg i
        · have hpi : bvCoordParity (matterCoord (ι₁ := ι₁) i) + 1 =
              bvCoordParity (matterCoord (ι₁ := ι₁) k) := by
            rw [bvCoordParity_matterCoord_eq hdeg i, bvCoordParity_matterCoord_eq hdeg k, ← hqk]
            push_cast
            rcases eq_zero_or_eq_one (deg k : ZMod 2) with h | h <;> · rw [h]; decide
          have hi_mem : bvGradedAnti (R := R) (ι₁ := ι₁) i ∈
              bvGrading R ν₀ (ι₁ ⊕ ν₁) (bvCoordParity (matterCoord (ι₁ := ι₁) k)) := by
            rw [bvGradedAnti_def, ← hpi]; exact bvAnti_mem _
          have hghost := bvGhostMonomial_mem (R := R) (ν₀ := ν₀) (ν₁ := ν₁) a
          have hcm := IsSuperCommutative.mul_comm_koszul hi_mem hghost
          rw [← mul_assoc (bvGradedAnti i), hcm, units_smul_mul_assoc, smul_smul]
          have hsum1 : bvCoordParity (matterCoord (ι₁ := ι₁) k) + 1 +
              bvCoordParity (matterCoord (ι₁ := ι₁) k) = 1 := by
            rcases eq_zero_or_eq_one (bvCoordParity (matterCoord (ι₁ := ι₁) k)) with h | h <;>
              · rw [h]; decide
          rw [← koszulSign_add_left, hsum1, Units.smul_def, koszulSign_one_zmod2_nat (p + 1),
            smul_smul, ← pow_add, show p.choose 2 + (p + 1) = p.choose 2 + p + 1 by omega]
        · rw [repr_eq_zero_of_mem_ne bM deg hbM (hd_mem (hbM k)) hqk, zero_mul, zero_smul,
            zero_smul]
      have h2 : (-1 : ℤ) ^ (p.choose 2) •
          ((∑ j : ν₀ ⊕ ν₁, bM.repr (d (bM j)) k • bvGradedField (ι₁ := ι₁) j) *
            ∑ a : Fin (p + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁,
              bM.repr (T p (fun r ↦ bL (a r)) (bM k)) i •
                (bvCoordMonomial (fun r ↦ ghostCoord (a r)) * bvGradedAnti i)) =
          (-1 : ℤ) ^ (p.choose 2 + p + 1) •
            ∑ a : Fin (p + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
              ((- (-1 : ℤ) ^ p) •
                (bM.repr (T p (fun r ↦ bL (a r)) (bM k)) i * bM.repr (d (bM j)) k)) •
                (bvCoordMonomial (R := R) (fun r ↦ ghostCoord (a r)) *
                  bvGradedAnti i * bvGradedField j) := by
        rw [Finset.sum_mul, Finset.smul_sum]
        conv_lhs =>
          arg 2; ext j; rw [Finset.mul_sum, Finset.smul_sum]
          arg 2; ext a; rw [Finset.mul_sum, Finset.smul_sum]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_rhs => rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (bM.repr (d (bM j)) k)]
        by_cases hqj : deg j + 1 = deg k
        · by_cases hqk : deg k - (p : ℤ) = deg i
          · have hpj : bvCoordParity (matterCoord (ι₁ := ι₁) j) =
                bvCoordParity (matterCoord (ι₁ := ι₁) k) + 1 := by
              rw [bvCoordParity_matterCoord_eq hdeg j, bvCoordParity_matterCoord_eq hdeg k, ← hqj]
              push_cast
              rcases eq_zero_or_eq_one (deg j : ZMod 2) with h | h <;> · rw [h]; decide
            have hpar_ga : ((p + 1 : ℕ) : ZMod 2) +
                (bvCoordParity (matterCoord (ι₁ := ι₁) i) + 1) =
                bvCoordParity (matterCoord (ι₁ := ι₁) k) := by
              rw [bvCoordParity_matterCoord_eq hdeg i, bvCoordParity_matterCoord_eq hdeg k, ← hqk]
              push_cast
              rcases eq_zero_or_eq_one (p : ZMod 2) with h1 | h1 <;>
                rcases eq_zero_or_eq_one (deg k : ZMod 2) with h2 | h2 <;>
                · rw [h1, h2]; decide
            have hj_mem : bvGradedField (R := R) (ι₁ := ι₁) j ∈
                bvGrading R ν₀ (ι₁ ⊕ ν₁) (bvCoordParity (matterCoord (ι₁ := ι₁) k) + 1) := by
              rw [bvGradedField_def, ← hpj]; exact bvCoord_mem _
            have hga_mem : bvCoordMonomial (R := R)
                (fun r ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a r)) * bvGradedAnti i ∈
                bvGrading R ν₀ (ι₁ ⊕ ν₁) (bvCoordParity (matterCoord (ι₁ := ι₁) k)) := by
              rw [bvGradedAnti_def, ← hpar_ga]
              exact SetLike.mul_mem_graded (bvGhostMonomial_mem a) (bvAnti_mem _)
            have hcm := IsSuperCommutative.mul_comm_koszul hj_mem hga_mem
            have hk0 : koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) k) + 1)
                (bvCoordParity (matterCoord (ι₁ := ι₁) k)) = 1 := by
              rcases eq_zero_or_eq_one (bvCoordParity (matterCoord (ι₁ := ι₁) k)) with h | h <;>
                simp [h, show (1 + 1 : ZMod 2) = 0 by decide]
            rw [hk0, one_smul] at hcm
            rw [hcm, pow_add (-1 : ℤ) (p.choose 2 + p) 1, pow_add (-1 : ℤ) (p.choose 2) p,
              pow_one]
            rcases neg_one_pow_eq_or_int (p.choose 2) with hc | hc <;>
              rcases neg_one_pow_eq_or_int p with hp' | hp' <;>
              simp [hc, hp']
          · rw [repr_eq_zero_of_mem_ne bM deg hbM (hT_mem p hpN _ (hbM k)) hqk,
              zero_mul, zero_smul, smul_zero, smul_zero, zero_smul, smul_zero]
        · rw [repr_eq_zero_of_mem_ne bM deg hbM (hd_mem (hbM j)) hqj, mul_zero, zero_smul,
            smul_zero, smul_zero, zero_smul, smul_zero]
      rw [h1, h2, ← smul_add]
      congr 1
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neg_zsmul, neg_smul, ← sub_eq_add_neg, ← sub_smul]
  simp_rw [hterm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp_rw [← Finset.smul_sum]; congr 2
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  let fi : M →ₗ[R] R := (Finsupp.lapply (R := R) i).comp bM.repr.toLinearMap
  have h1 : ∑ k : ν₀ ⊕ ν₁, bM.repr (d (bM k)) i * bM.repr (T p (fun r ↦ bL (a r)) (bM j)) k =
      fi (d (T p (fun r ↦ bL (a r)) (bM j))) := by
    have hT : T p (fun r ↦ bL (a r)) (bM j) =
        ∑ k : ν₀ ⊕ ν₁, bM.repr (T p (fun r ↦ bL (a r)) (bM j)) k • bM k := (bM.sum_repr _).symm
    conv_rhs => rw [hT, map_sum d, map_sum fi]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul d, map_smul fi, smul_eq_mul, mul_comm]; rfl
  have h2 : ∑ k : ν₀ ⊕ ν₁, bM.repr (T p (fun r ↦ bL (a r)) (bM k)) i * bM.repr (d (bM j)) k =
      fi (T p (fun r ↦ bL (a r)) (d (bM j))) := by
    have hd : d (bM j) = ∑ k : ν₀ ⊕ ν₁, bM.repr (d (bM j)) k • bM k := (bM.sum_repr _).symm
    conv_rhs => rw [hd, map_sum (T p _), map_sum fi]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul (T p _), map_smul fi, smul_eq_mul, mul_comm]; rfl
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, h1, h2]
  simp only [fi, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sub,
    map_zsmul, Finsupp.lapply_apply, Finsupp.sub_apply, Finsupp.smul_apply, LinearEquiv.coe_coe]

/-- Cross-bracket `{S_{T,≤N}, S_L}` contracts the first ghost argument of `T p` with the Lie
bracket of `L`. -/
theorem bvBracket_bvModT_bvModL {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (deg : ν₀ ⊕ ν₁ → ℤ)
    (hbM : ∀ i, bM i ∈ ℳ (deg i))
    (hdeg : ∀ i, (Even (deg i) ↔ ∃ i₀ : ν₀, i = .inl i₀) ∧
      (Odd (deg i) ↔ ∃ i₁ : ν₁, i = .inr i₁))
    {N : ℕ} {T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))}
    (hT_mem : ∀ p < N, ∀ ⦃q : ℤ⦄ (x : Fin (p + 1) → L) ⦃m : M⦄,
      m ∈ ℳ q → T p x m ∈ ℳ (q - (p : ℤ))) :
    bvBracket (bvModT bL bM N T) (bvModL bL) =
      -(2 : R)⁻¹ • ∑ p ∈ Finset.range N, ((p + 1 : ℕ) : R) •
        ((p + 1).factorial : R)⁻¹ • (-1 : ℤ) ^ (p.choose 2) •
        ∑ a : Fin (p + 2) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
          bM.repr (T p (Fin.cons ⁅bL (a 0), bL (a 1)⁆ (fun r ↦ bL (a r.succ.succ))) (bM j)) i •
            (bvCoordMonomial (fun r ↦ ghostCoord (a r)) * bvGradedAnti i * bvGradedField j) := by
  have hT0 := bvModT_mem_zero bL bM deg hbM hdeg hT_mem
  rw [bvBracket_of_mem_zero_left_sum hT0, sum_split_matter_ghost]
  have hm : (∑ k : ν₀ ⊕ ν₁,
      koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) k))
          (bvCoordParity (matterCoord (ι₁ := ι₁) k)) •
        (bvDerivCoord (R := R) (matterCoord k) (bvModT bL bM N T) *
            bvDerivAnti (matterCoord k) (bvModL bL) +
          bvDerivAnti (matterCoord k) (bvModT bL bM N T) *
            bvDerivCoord (matterCoord k) (bvModL bL))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [bvDerivAnti_matter_bvModL, bvDerivCoord_matter_bvModL, mul_zero, mul_zero, add_zero,
        smul_zero]
  rw [hm, zero_add]
  have hg : ∀ d₀ : ι₁,
      koszulSign (bvCoordParity (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) d₀))
          (bvCoordParity (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) d₀)) •
        (bvDerivCoord (R := R) (ghostCoord d₀) (bvModT bL bM N T) *
            bvDerivAnti (ghostCoord d₀) (bvModL bL) +
          bvDerivAnti (ghostCoord d₀) (bvModT bL bM N T) *
            bvDerivCoord (ghostCoord d₀) (bvModL bL)) =
      -(2 : R)⁻¹ • ∑ p ∈ Finset.range N, ((p + 1 : ℕ) : R) •
        ((p + 1).factorial : R)⁻¹ • (-1 : ℤ) ^ (p.choose 2) •
        ∑ a : Fin (p + 2) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
          (lieStructConst bL (a 0) (a 1) d₀ *
            bM.repr (T p (Fin.cons (bL d₀) (fun r ↦ bL (a r.succ.succ))) (bM j)) i) •
            (bvCoordMonomial (fun r ↦ ghostCoord (a r)) * bvGradedAnti i * bvGradedField j) :=
    fun d₀ ↦ by
      rw [bvDerivAnti_ghost_bvModT, zero_mul, add_zero,
        bvDerivCoord_ghost_bvModT, bvDerivAnti_ghost_bvModL,
        show bvCoordParity (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) d₀) = 1 from rfl,
        koszulSign_one_one, Units.neg_smul, one_smul, mul_smul_comm, neg_smul, Finset.sum_mul]
      congr 2
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
      congr 3
      have hpair_mem : ∀ b c : ι₁,
          bvCoord (R := R) (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) b) * bvCoord (ghostCoord c) ∈
            bvGrading R ν₀ (ι₁ ⊕ ν₁) 0 := fun b c ↦ by
        simpa [show (1 + 1 : ZMod 2) = 0 by decide] using SetLike.mul_mem_graded
          (bvCoord_mem (R := R) (ghostCoord b)) (bvCoord_mem (ghostCoord c))
      rw [Finset.sum_mul]
      conv_lhs =>
        arg 2; ext a'; rw [Finset.sum_mul]
        arg 2; ext i; rw [Finset.sum_mul]
        arg 2; ext j; rw [Finset.mul_sum]
        arg 2; ext b; rw [Finset.mul_sum]
      let eFin : ((Fin p → ι₁) × ι₁ × ι₁) ≃ (Fin (p + 2) → ι₁) :=
        { toFun := fun ⟨a', b, c⟩ ↦ Fin.cons b (Fin.cons c a')
          invFun := fun a ↦ (fun r ↦ a r.succ.succ, a 0, a 1)
          left_inv := fun ⟨_, _, _⟩ ↦ Prod.ext (funext fun _ ↦ rfl) (Prod.ext rfl rfl)
          right_inv := fun a ↦ by
            ext k
            cases k using Fin.cases with
            | zero => rfl
            | succ k1 =>
              cases k1 using Fin.cases with
              | zero => rfl
              | succ k2 => rfl }
      trans ∑ t : (Fin p → ι₁) × ι₁ × ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
        (lieStructConst bL t.2.1 t.2.2 d₀ *
          bM.repr (T p (Fin.cons (bL d₀) (fun k ↦ bL (t.1 k))) (bM j)) i) •
          (bvCoordMonomial (R := R) (fun r ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (eFin t r)) *
            bvGradedAnti i * bvGradedField j)
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a' _ ↦ ?_
        conv_rhs => rw [Fintype.sum_prod_type]
        conv_lhs =>
          arg 2; ext i; rw [Finset.sum_comm]
          arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (bM.repr _ _)]
        congr 1
        rw [← (commute_of_mem_zero (hpair_mem b c) _).eq]
        have hmon : bvCoord (R := R) (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) b) *
            bvCoord (ghostCoord c) * bvCoordMonomial (fun k ↦ ghostCoord (a' k)) =
            bvCoordMonomial (fun r ↦ ghostCoord (eFin (a', b, c) r)) := by
          conv_rhs => rw [bvCoordMonomial_succ, bvCoordMonomial_succ]
          rw [mul_assoc]; rfl
        rw [← mul_assoc, ← mul_assoc, hmon]
      · exact Fintype.sum_equiv eFin _ _ fun ⟨_, _, _⟩ ↦ rfl
  simp_rw [hg, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp_rw [← Finset.smul_sum]; congr 3
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  have hbr : ⁅bL (a 0), bL (a 1)⁆ = ∑ d₀ : ι₁, lieStructConst bL (a 0) (a 1) d₀ • bL d₀ :=
    (bL.sum_repr _).symm
  let g : L →ₗ[R] R :=
    (Finsupp.lapply (R := R) i).comp <| bM.repr.toLinearMap.comp <|
      (LinearMap.applyₗ (bM j)).comp <|
        (T p).toMultilinearMap.toLinearMap (Fin.cons 0 (fun r ↦ bL (a r.succ.succ))) 0
  have hg_app : ∀ x : L,
      g x = bM.repr (T p (Fin.cons x (fun r ↦ bL (a r.succ.succ))) (bM j)) i := fun x ↦ by
    have hupd : Function.update
          (Fin.cons (α := fun _ : Fin (p + 1) ↦ L) 0 (fun r ↦ bL (a r.succ.succ))) 0 x =
        Fin.cons (α := fun _ : Fin (p + 1) ↦ L) x (fun r ↦ bL (a r.succ.succ)) := by
      ext k; cases k using Fin.cases <;> simp
    dsimp only [g]
    simp [MultilinearMap.toLinearMap_apply, hupd]
  rw [← hg_app ⁅bL (a 0), bL (a 1)⁆, hbr, map_sum g]
  refine (Finset.sum_congr rfl fun d₀ _ ↦ ?_).symm
  rw [map_smul g, hg_app, smul_eq_mul]

/-- Self-bracket `{S_{T,≤N}, S_{T,≤N}}` encodes pairwise compositions `T r ∘ₗ T s` with Koszul
sign `(-1)^{\binom{r + s}{2} + r}`. -/
theorem bvBracket_bvModT_self {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (deg : ν₀ ⊕ ν₁ → ℤ)
    (hbM : ∀ i, bM i ∈ ℳ (deg i))
    (hdeg : ∀ i, (Even (deg i) ↔ ∃ i₀ : ν₀, i = .inl i₀) ∧
      (Odd (deg i) ↔ ∃ i₁ : ν₁, i = .inr i₁))
    {N : ℕ} {T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))}
    (hT_mem : ∀ p < N, ∀ ⦃q : ℤ⦄ (x : Fin (p + 1) → L) ⦃m : M⦄,
      m ∈ ℳ q → T p x m ∈ ℳ (q - (p : ℤ))) :
    bvBracket (bvModT bL bM N T) (bvModT bL bM N T) =
      (2 : R) • ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
        (((r + 1).factorial : R)⁻¹ * ((s + 1).factorial : R)⁻¹) •
        (-1 : ℤ) ^ ((r + s).choose 2 + r) •
        ∑ a : Fin (r + 1) → ι₁, ∑ b : Fin (s + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
          bM.repr ((T r (fun m ↦ bL (a m)) ∘ₗ T s (fun m ↦ bL (b m))) (bM j)) i •
            (bvCoordMonomial (Fin.append (fun m ↦ ghostCoord (a m)) (fun m ↦ ghostCoord (b m))) *
              bvGradedAnti i * bvGradedField j) := by
  have hT0 := bvModT_mem_zero bL bM deg hbM hdeg hT_mem
  rw [bvBracket_of_mem_zero_left_sum hT0, sum_split_matter_ghost]
  have hg : (∑ a : ι₁,
      koszulSign (bvCoordParity (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) a))
          (bvCoordParity (ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) a)) •
        (bvDerivCoord (R := R) (ghostCoord a) (bvModT bL bM N T) *
            bvDerivAnti (ghostCoord a) (bvModT bL bM N T) +
          bvDerivAnti (ghostCoord a) (bvModT bL bM N T) *
            bvDerivCoord (ghostCoord a) (bvModT bL bM N T))) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by
      rw [bvDerivAnti_ghost_bvModT, mul_zero, zero_mul, add_zero, smul_zero]
  rw [hg, add_zero]
  have hterm : ∀ k : ν₀ ⊕ ν₁,
      koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) k))
          (bvCoordParity (matterCoord (ι₁ := ι₁) k)) •
        (bvDerivCoord (R := R) (matterCoord k) (bvModT bL bM N T) *
            bvDerivAnti (matterCoord k) (bvModT bL bM N T) +
          bvDerivAnti (matterCoord k) (bvModT bL bM N T) *
            bvDerivCoord (matterCoord k) (bvModT bL bM N T)) =
      (2 : R) • ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
        (((r + 1).factorial : R)⁻¹ * ((s + 1).factorial : R)⁻¹) •
        (-1 : ℤ) ^ ((r + s).choose 2 + r) •
        ∑ a : Fin (r + 1) → ι₁, ∑ b : Fin (s + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
          (bM.repr (T r (fun m ↦ bL (a m)) (bM k)) i *
            bM.repr (T s (fun m ↦ bL (b m)) (bM j)) k) •
            (bvCoordMonomial (Fin.append (fun m ↦ ghostCoord (a m)) (fun m ↦ ghostCoord (b m))) *
              bvGradedAnti i * bvGradedField j) := fun k ↦ by
    have hD0 : bvDerivCoord (R := R) (matterCoord (ι₁ := ι₁) k) (bvModT bL bM N T) ∈
        bvGrading R ν₀ (ι₁ ⊕ ν₁) (bvCoordParity (matterCoord (ι₁ := ι₁) k)) := by
      simpa using (isSuperderivation_bvDerivCoord _).map_mem hT0
    have hD1 : bvDerivAnti (R := R) (matterCoord (ι₁ := ι₁) k) (bvModT bL bM N T) ∈
        bvGrading R ν₀ (ι₁ ⊕ ν₁) (bvCoordParity (matterCoord (ι₁ := ι₁) k) + 1) := by
      simpa using (isSuperderivation_bvDerivAnti _).map_mem hT0
    have hcomm : bvDerivAnti (R := R) (matterCoord (ι₁ := ι₁) k) (bvModT bL bM N T) *
        bvDerivCoord (matterCoord k) (bvModT bL bM N T) =
        bvDerivCoord (matterCoord k) (bvModT bL bM N T) *
          bvDerivAnti (matterCoord k) (bvModT bL bM N T) := by
      have hk := IsSuperCommutative.mul_comm_koszul hD1 hD0
      have h0 : koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) k) + 1)
          (bvCoordParity (matterCoord (ι₁ := ι₁) k)) = 1 := by
        rcases eq_zero_or_eq_one (bvCoordParity (matterCoord (ι₁ := ι₁) k)) with hp | hp <;>
          simp [hp, show (1 + 1 : ZMod 2) = 0 by decide]
      simpa [h0] using hk
    rw [hcomm, ← two_smul R,
      bvDerivCoord_matter_bvModT bL bM deg hbM hdeg hT_mem k,
      bvDerivAnti_matter_bvModT bL bM N T k, units_smul_mul_assoc]
    have hsign : ∀ X : BVAlgebra R ν₀ (ι₁ ⊕ ν₁),
        koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) k))
            (bvCoordParity (matterCoord (ι₁ := ι₁) k)) •
          ((2 : R) • koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) k))
            (bvCoordParity (matterCoord (ι₁ := ι₁) k)) • X) =
          (2 : R) • X := fun X ↦ by
      rcases eq_zero_or_eq_one (bvCoordParity (matterCoord (ι₁ := ι₁) k)) with hp | hp <;>
        simp [hp]
    rw [hsign]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrN : r < N := Finset.mem_range.mp hr
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    rw [smul_mul_assoc, mul_smul_comm, units_mul_smul_comm, smul_smul, ← pow_add]
    rw [Finset.sum_mul, Finset.smul_sum, Finset.smul_sum]
    conv_rhs => rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul, Finset.smul_sum, Finset.smul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    conv_rhs => rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
    conv_rhs => rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    by_cases hqr : deg k - (r : ℤ) = deg i
    · have hki : bvCoordParity (matterCoord (ι₁ := ι₁) k) + 1 +
          (bvCoordParity (matterCoord (ι₁ := ι₁) i) + 1) = (r : ZMod 2) := by
        rw [bvCoordParity_matterCoord_eq hdeg i, bvCoordParity_matterCoord_eq hdeg k, ← hqr]
        push_cast
        rcases eq_zero_or_eq_one (r : ZMod 2) with h1 | h1 <;>
          rcases eq_zero_or_eq_one (deg k : ZMod 2) with h2 | h2 <;>
          · rw [h1, h2]; decide
      have hi_mem : bvGradedAnti (R := R) (ι₁ := ι₁) i ∈
          bvGrading R ν₀ (ι₁ ⊕ ν₁) (bvCoordParity (matterCoord (ι₁ := ι₁) i) + 1) :=
        bvAnti_mem _
      have hb_mem := bvGhostMonomial_mem (R := R) (ν₀ := ν₀) (ν₁ := ν₁) b
      have hcm := IsSuperCommutative.mul_comm_koszul hi_mem hb_mem
      have hreorder : (bvCoordMonomial (R := R) (fun m ↦ ghostCoord (a m)) * bvGradedAnti i) *
          (bvCoordMonomial (fun m ↦ ghostCoord (b m)) * bvGradedField j) =
          koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) i) + 1) ((s + 1 : ℕ) : ZMod 2) •
            (bvCoordMonomial (Fin.append (fun m ↦ ghostCoord (a m)) (fun m ↦ ghostCoord (b m))) *
              bvGradedAnti i * bvGradedField j) := by
        calc
          (bvCoordMonomial (R := R) (fun m ↦ ghostCoord (a m)) * bvGradedAnti i) *
              (bvCoordMonomial (fun m ↦ ghostCoord (b m)) * bvGradedField j)
            = bvCoordMonomial (fun m ↦ ghostCoord (a m)) *
                (bvGradedAnti i * bvCoordMonomial (fun m ↦ ghostCoord (b m))) *
                  bvGradedField j := by
              simp only [mul_assoc]
          _ = koszulSign (bvCoordParity (matterCoord (ι₁ := ι₁) i) + 1) ((s + 1 : ℕ) : ZMod 2) •
                (bvCoordMonomial (Fin.append (fun m ↦ ghostCoord (a m))
                  (fun m ↦ ghostCoord (b m))) * bvGradedAnti i * bvGradedField j) := by
              rw [hcm, units_mul_smul_comm, units_smul_mul_assoc,
                ← mul_assoc (bvCoordMonomial _), ← bvCoordMonomial_append]
      rw [hreorder, smul_comm (bM.repr _ _ * _),
        smul_smul (koszulSign _ _) (koszulSign _ _), ← koszulSign_add_left,
        hki, Units.smul_def, koszulSign_nat_nat r (s + 1),
        smul_smul ((-1 : ℤ) ^ _) ((-1 : ℤ) ^ _), ← pow_add,
        choose_two_add r s, show r.choose 2 + s.choose 2 + r * (s + 1) =
          r.choose 2 + s.choose 2 + r * s + r by ring]
    · rw [repr_eq_zero_of_mem_ne bM deg hbM (hT_mem r hrN _ (hbM k)) hqr,
        zero_mul, zero_smul, smul_zero, smul_zero, zero_smul, smul_zero]
  simp_rw [hterm, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [← Finset.smul_sum]; congr 2
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  let fi : M →ₗ[R] R := (Finsupp.lapply (R := R) i).comp bM.repr.toLinearMap
  have hTs : T s (fun m ↦ bL (b m)) (bM j) =
      ∑ k : ν₀ ⊕ ν₁, bM.repr (T s (fun m ↦ bL (b m)) (bM j)) k • bM k := (bM.sum_repr _).symm
  change ∑ k : ν₀ ⊕ ν₁, bM.repr (T r (fun m ↦ bL (a m)) (bM k)) i *
      bM.repr (T s (fun m ↦ bL (b m)) (bM j)) k =
    fi (T r (fun m ↦ bL (a m)) (T s (fun m ↦ bL (b m)) (bM j)))
  conv_rhs => rw [hTs, map_sum (T r _), map_sum fi]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul (T r _), map_smul fi, smul_eq_mul, mul_comm]; rfl

/-- Combined BV antibracket expansion `{S_{M_\infty}, S_{M_\infty}}`: decomposes into the four
surviving summand brackets `{S_Q, S_Q} + 2 {S_Q, S_{T,≤N}} + 2 {S_{T,≤N}, S_L} +
{S_{T,≤N}, S_{T,≤N}}`. -/
theorem bvBracket_bvActionLInfinityModule [CharZero R] {ι₁ ν₀ ν₁ : Type*}
    [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (deg : ν₀ ⊕ ν₁ → ℤ)
    (hbM : ∀ i, bM i ∈ ℳ (deg i))
    (hdeg : ∀ i, (Even (deg i) ↔ ∃ i₀ : ν₀, i = .inl i₀) ∧
      (Odd (deg i) ↔ ∃ i₁ : ν₁, i = .inr i₁))
    {d : Module.End R M} (hd_mem : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → d m ∈ ℳ (q + 1))
    {N : ℕ} {T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))}
    (hT_mem : ∀ p < N, ∀ ⦃q : ℤ⦄ (x : Fin (p + 1) → L) ⦃m : M⦄,
      m ∈ ℳ q → T p x m ∈ ℳ (q - (p : ℤ))) :
    bvBracket (bvActionLInfinityModule bL bM d N T) (bvActionLInfinityModule bL bM d N T) =
      bvBracket (bvModQ (ι₁ := ι₁) bM d) (bvModQ bM d) +
        (2 : R) • bvBracket (bvModQ (ι₁ := ι₁) bM d) (bvModT bL bM N T) +
        (2 : R) • bvBracket (bvModT bL bM N T) (bvModL bL) +
        bvBracket (bvModT bL bM N T) (bvModT bL bM N T) := by
  have hQ0 := bvModQ_mem_zero (ι₁ := ι₁) bM deg hbM hdeg hd_mem
  have hT0 := bvModT_mem_zero bL bM deg hbM hdeg hT_mem
  have hL0 := bvModL_mem_zero (R := R) (ν₀ := ν₀) (ν₁ := ν₁) bL
  have hsymm : ∀ {F G : BVAlgebra R ν₀ (ι₁ ⊕ ν₁)},
      F ∈ bvGrading R ν₀ (ι₁ ⊕ ν₁) 0 → G ∈ bvGrading R ν₀ (ι₁ ⊕ ν₁) 0 →
      bvBracket G F = bvBracket F G := fun hF hG ↦ by
    rw [bvBracket_skew hF hG]; simp [koszulSign_one_one]
  rw [bvActionLInfinityModule_eq_add]
  simp only [map_add, LinearMap.add_apply]
  rw [hsymm hQ0 hT0, hsymm hQ0 hL0, hsymm hT0 hL0,
    bvBracket_bvModQ_bvModL bL bM deg hbM hdeg hd_mem,
    bvBracket_bvModL_self (R := R) (ν₀ := ν₀) (ν₁ := ν₁) bL,
    two_smul R, two_smul R]
  abel


end LInfinityModuleBracket

end DifferentialGraded
