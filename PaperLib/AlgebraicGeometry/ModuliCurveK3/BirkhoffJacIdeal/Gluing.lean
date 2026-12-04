module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffJacIdeal.Jacobian

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Gluing Compatibility of Birkhoff Jacobian Ideals

This module proves that the `(d - 1)`-th Jacobian ideals of the two universal Birkhoff charts
`BirkhoffAlg hr c hc` and `BirkhoffAlg hr (birkhoffRevConst c) hc.rev` agree under the
localization gluing isomorphism `birkhoffGlueEquiv hr hc`.

## Main declarations

* `AlgebraicGeometry.map_birkhoffJacIdeal_glue`: the localized Jacobian ideals of
  `BirkhoffAlg hr c hc` and its reversed partner coincide under `birkhoffGlueEquiv hr hc`.
-/

@[expose] public section

open scoped BigOperators Polynomial Matrix

universe u

namespace AlgebraicGeometry

section BirkhoffJacGluing

variable {R : Type u} [CommRing R] {r s : ℕ}

private theorem birkhoffJacMatrix_glue_le (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) :
    Ideal.map (algebraMap _ (Localization.Away (birkhoffT hr hc.rev)))
        (birkhoffJacIdeal hr hc.rev) ≤
      Ideal.map (birkhoffGlueEquiv hr hc).toRingHom
        (Ideal.map (algebraMap _ (Localization.Away (birkhoffT hr hc)))
          (birkhoffJacIdeal hr hc)) := by
  let A₀ := BirkhoffAlg hr c hc
  let A₁ := BirkhoffAlg hr (birkhoffRevConst c) hc.rev
  let L₀ := Localization.Away (birkhoffT hr hc)
  let L₁ := Localization.Away (birkhoffT hr hc.rev)
  let i0 : Fin (khoslaDegree r s) := ⟨0, khoslaDegree_pos hr⟩
  let t₁ : L₁ := algebraMap A₁ L₁ (birkhoffT hr hc.rev)
  let s₁ : L₁ := IsLocalization.Away.invSelf (birkhoffT hr hc.rev)
  have hst : s₁ * t₁ = 1 := by
    rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (birkhoffT hr hc.rev)
  let w := birkhoffWeight r s
  let v : Fin (khoslaDegree r s) → L₁ := fun m ↦
    if m.val = 0 then t₁ else algebraMap A₁ L₁ (birkhoffGen hr hc.rev m)
  let ψ : A₀ →+* L₁ := (birkhoffToLocRev hr hc).toRingHom
  have hψ_eq : ∀ x : A₀, (birkhoffGlueEquiv hr hc) (algebraMap A₀ L₀ x) = ψ x :=
    fun x ↦ birkhoffGlueEquiv_algebraMap hr hc x
  have hψ_aeval : ∀ p : R[X],
      ψ (algebraMap R[X] (BirkhoffAlg hr c hc) p) = Polynomial.aeval s₁ p := fun p ↦ by
    change birkhoffToLocRev hr hc (algebraMap R[X] A₀ p) = Polynomial.aeval s₁ p
    rw [← aeval_birkhoffT, ← Polynomial.aeval_algHom_apply, birkhoffToLocRev_birkhoffT]
  have hψ_T : ψ (birkhoffT hr hc) = s₁ := birkhoffToLocRev_birkhoffT hr hc
  have hψ_gen : ∀ i,
      ψ (birkhoffGen hr hc i) = s₁ ^ w i * algebraMap A₁ L₁ (birkhoffGen hr hc.rev i) :=
    fun i ↦ birkhoffToLocRev_birkhoffGen hr hc i
  have hA₁_aeval : ∀ p : R[X],
      algebraMap A₁ L₁ (algebraMap R[X] (BirkhoffAlg hr (birkhoffRevConst c) hc.rev) p) =
        Polynomial.aeval t₁ p := fun p ↦ by
    rw [← aeval_birkhoffT]
    exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom R A₁ L₁)
      (birkhoffT hr hc.rev) p).symm
  -- Explicit entries of `ψ (Jac₀ p m)` and `algebraMap (Jac₁ p m)`.
  have hJ0_ne : ∀ (p : NonzeroIdx r s × NonzeroIdx r s) (m : NonzeroIdx r s),
      ψ (birkhoffJacMatrix hr hc p m.1) =
        (if m.1 = p.1.1 then s₁ ^ w p.2.1 * v p.2.1 else 0) +
        (if m.1 = p.2.1 then s₁ ^ w p.1.1 * v p.1.1 else 0) -
        Polynomial.aeval s₁ (c p.1.1 p.2.1 m.1) := fun p m ↦ by
    rw [birkhoffJacMatrix_apply, pderiv_birkhoffRel_ne_zero]
    simp only [map_sub, map_add, map_mul, birkhoffPres_X_nonzero,
      birkhoffPres_aeval_X_zero, hψ_aeval]
    have h1 : ψ (birkhoffGen hr hc p.1.1 * birkhoffPres hr hc (if p.2.1 = m.1 then 1 else 0)) =
        if m.1 = p.2.1 then s₁ ^ w p.1.1 * v p.1.1 else 0 := by
      by_cases h : m.1 = p.2.1
      · simp only [h, ↓reduceIte, map_one, mul_one, hψ_gen, v, p.1.2]
      · simp only [h, Ne.symm h, ↓reduceIte, map_zero, mul_zero]
    have h2 : ψ (birkhoffPres hr hc (if p.1.1 = m.1 then 1 else 0) * birkhoffGen hr hc p.2.1) =
        if m.1 = p.1.1 then s₁ ^ w p.2.1 * v p.2.1 else 0 := by
      by_cases h : m.1 = p.1.1
      · simp only [h, ↓reduceIte, map_one, one_mul, hψ_gen, v, p.2.2]
      · simp only [h, Ne.symm h, ↓reduceIte, map_zero, zero_mul]
    rw [← map_mul, ← map_mul, h1, h2]
    ring
  have hJ0_zero : ∀ p : NonzeroIdx r s × NonzeroIdx r s,
      ψ (birkhoffJacMatrix hr hc p i0) =
        -Polynomial.aeval s₁ (c p.1.1 p.2.1 i0).derivative -
        ∑ l : NonzeroIdx r s,
          Polynomial.aeval s₁ (c p.1.1 p.2.1 l.1).derivative * (s₁ ^ w l.1 * v l.1) := fun p ↦ by
    rw [birkhoffJacMatrix_apply, pderiv_birkhoffRel_zero]
    simp only [map_sub, map_neg, map_sum, map_mul, birkhoffPres_aeval_X_zero,
      birkhoffPres_X_nonzero, hψ_aeval, hψ_gen]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [v, l.2, ↓reduceIte]
  have hJ1_ne : ∀ (p : NonzeroIdx r s × NonzeroIdx r s) (m : NonzeroIdx r s),
      algebraMap A₁ L₁ (birkhoffJacMatrix hr hc.rev p m.1) =
        (if m.1 = p.1.1 then v p.2.1 else 0) +
        (if m.1 = p.2.1 then v p.1.1 else 0) -
        Polynomial.aeval t₁ (birkhoffRevConst c p.1.1 p.2.1 m.1) := fun p m ↦ by
    rw [birkhoffJacMatrix_apply, pderiv_birkhoffRel_ne_zero]
    simp only [map_sub, map_add, map_mul, birkhoffPres_X_nonzero,
      birkhoffPres_aeval_X_zero, hA₁_aeval]
    have h1 : algebraMap A₁ L₁
          (birkhoffGen hr hc.rev p.1.1 * birkhoffPres hr hc.rev (if p.2.1 = m.1 then 1 else 0)) =
        if m.1 = p.2.1 then v p.1.1 else 0 := by
      by_cases h : m.1 = p.2.1
      · simp only [h, ↓reduceIte, map_one, mul_one, v, p.1.2]
      · simp only [h, Ne.symm h, ↓reduceIte, map_zero, mul_zero]
    have h2 : algebraMap A₁ L₁
          (birkhoffPres hr hc.rev (if p.1.1 = m.1 then 1 else 0) * birkhoffGen hr hc.rev p.2.1) =
        if m.1 = p.1.1 then v p.2.1 else 0 := by
      by_cases h : m.1 = p.1.1
      · simp only [h, ↓reduceIte, map_one, one_mul, v, p.2.2]
      · simp only [h, Ne.symm h, ↓reduceIte, map_zero, zero_mul]
    rw [← map_mul, ← map_mul, h1, h2]
    ring
  have hJ1_zero : ∀ p : NonzeroIdx r s × NonzeroIdx r s,
      algebraMap A₁ L₁ (birkhoffJacMatrix hr hc.rev p i0) =
        -Polynomial.aeval t₁ (birkhoffRevConst c p.1.1 p.2.1 i0).derivative -
        ∑ l : NonzeroIdx r s,
          Polynomial.aeval t₁ (birkhoffRevConst c p.1.1 p.2.1 l.1).derivative * v l.1 := fun p ↦ by
    rw [birkhoffJacMatrix_apply, pderiv_birkhoffRel_zero]
    simp only [map_sub, map_neg, map_sum, map_mul, birkhoffPres_aeval_X_zero,
      birkhoffPres_X_nonzero, hA₁_aeval]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [v, l.2, ↓reduceIte]
  -- Explicit change-of-variables Jacobian matrix `B : Fin d → Fin d → L₁`.
  let B : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → L₁ := fun m b ↦
    if b.val = 0 then
      if m.val = 0 then -(s₁ ^ 2) else -((w m : L₁) * s₁ ^ (w m + 1) * v m)
    else
      if m = b then s₁ ^ w m else 0
  -- Key matrix identity: `s₁ ^ (w p.1 + w p.2) * Jac₁ p b = ∑ m, ψ (Jac₀ p m) * B m b`.
  have hmat_id : ∀ (p : NonzeroIdx r s × NonzeroIdx r s) (b : Fin (khoslaDegree r s)),
      s₁ ^ (w p.1.1 + w p.2.1) * algebraMap A₁ L₁ (birkhoffJacMatrix hr hc.rev p b) =
        ∑ m : Fin (khoslaDegree r s), ψ (birkhoffJacMatrix hr hc p m) * B m b := by
    intro p b
    have hpow_c : ∀ l : Fin (khoslaDegree r s),
        s₁ ^ (w p.1.1 + w p.2.1) * Polynomial.aeval t₁ (birkhoffRevConst c p.1.1 p.2.1 l) =
          s₁ ^ w l * Polynomial.aeval s₁ (c p.1.1 p.2.1 l) := fun l ↦ by
      by_cases hle : w l ≤ w p.1.1 + w p.2.1
      · have hrev : birkhoffRevConst c p.1.1 p.2.1 l =
            polyRev (w p.1.1 + w p.2.1 - w l) (c p.1.1 p.2.1 l) := birkhoffRevConst_of_le c hle
        rw [hrev, aeval_polyRev (by rw [mul_comm]; exact hst) ((hc.1 p.1.1 p.2.1 l).2 hle)]
        have hpow_split : s₁ ^ (w p.1.1 + w p.2.1) =
            s₁ ^ w l * s₁ ^ (w p.1.1 + w p.2.1 - w l) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        calc s₁ ^ (w p.1.1 + w p.2.1) *
              (t₁ ^ (w p.1.1 + w p.2.1 - w l) * Polynomial.aeval s₁ (c p.1.1 p.2.1 l))
            = (s₁ ^ w l * (s₁ ^ (w p.1.1 + w p.2.1 - w l) * t₁ ^ (w p.1.1 + w p.2.1 - w l))) *
                Polynomial.aeval s₁ (c p.1.1 p.2.1 l) := by rw [hpow_split]; ring
          _ = s₁ ^ w l * Polynomial.aeval s₁ (c p.1.1 p.2.1 l) := by
              rw [← mul_pow, hst, one_pow, mul_one]
      · have hlt : birkhoffWeight r s p.1.1 + birkhoffWeight r s p.2.1 < birkhoffWeight r s l :=
          Nat.lt_of_not_ge hle
        rw [(hc.1 p.1.1 p.2.1 l).1 hlt, birkhoffRevConst_of_gt c hlt,
          map_zero, map_zero, mul_zero, mul_zero]
    by_cases hb : b.val = 0
    · have hbi0 : b = i0 := Fin.ext hb
      subst hbi0
      rw [hJ1_zero]
      -- Split RHS sum into `m = i0` and `m : NonzeroIdx r s`.
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hsub_sum : ∑ m ∈ Finset.univ.erase i0, ψ (birkhoffJacMatrix hr hc p m) * B m i0 =
          ∑ m : NonzeroIdx r s, ψ (birkhoffJacMatrix hr hc p m.1) *
            (-((w m.1 : L₁) * s₁ ^ (w m.1 + 1) * v m.1)) := by
        rw [Finset.sum_subtype (Finset.univ.erase i0)
          (p := fun l : Fin (khoslaDegree r s) ↦ l.val ≠ 0) (fun l ↦ by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h h0 ↦ h (Fin.ext h0), fun h h0 ↦ h (congrArg Fin.val h0)⟩)
          (fun m ↦ ψ (birkhoffJacMatrix hr hc p m) * B m i0)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [B, i0, m.2, ↓reduceIte]
      rw [hsub_sum]
      simp only [B, i0, ↓reduceIte, hJ0_zero]
      -- Use `aeval_polyRev_derivative` on each term `l`.
      have hder_term : ∀ l : Fin (khoslaDegree r s),
          s₁ ^ (w p.1.1 + w p.2.1) *
            Polynomial.aeval t₁ (birkhoffRevConst c p.1.1 p.2.1 l).derivative =
          ((w p.1.1 + w p.2.1 : ℕ) : L₁) * s₁ * (s₁ ^ w l * Polynomial.aeval s₁ (c p.1.1 p.2.1 l)) -
          (w l : L₁) * s₁ ^ (w l + 1) * Polynomial.aeval s₁ (c p.1.1 p.2.1 l) -
          s₁ ^ 2 * (s₁ ^ w l * Polynomial.aeval s₁ (c p.1.1 p.2.1 l).derivative) := fun l ↦ by
        by_cases hle : w l ≤ w p.1.1 + w p.2.1
        · have hrev : birkhoffRevConst c p.1.1 p.2.1 l =
              polyRev (w p.1.1 + w p.2.1 - w l) (c p.1.1 p.2.1 l) := birkhoffRevConst_of_le c hle
          rw [hrev]
          have hpow_split : s₁ ^ (w p.1.1 + w p.2.1) =
              s₁ ^ w l * s₁ ^ (w p.1.1 + w p.2.1 - w l) := by
            rw [← pow_add, Nat.add_sub_of_le hle]
          have hcast : ((w p.1.1 + w p.2.1 - w l : ℕ) : L₁) =
              ((w p.1.1 + w p.2.1 : ℕ) : L₁) - (w l : L₁) := Nat.cast_sub hle
          calc s₁ ^ (w p.1.1 + w p.2.1) *
                Polynomial.aeval t₁ (polyRev (w p.1.1 + w p.2.1 - w l) (c p.1.1 p.2.1 l)).derivative
              = s₁ ^ w l * (s₁ ^ (w p.1.1 + w p.2.1 - w l) *
                  Polynomial.aeval t₁
                    (polyRev (w p.1.1 + w p.2.1 - w l) (c p.1.1 p.2.1 l)).derivative) := by
                rw [hpow_split, mul_assoc]
            _ = s₁ ^ w l * (((w p.1.1 + w p.2.1 - w l : ℕ) : L₁) * s₁ *
                  Polynomial.aeval s₁ (c p.1.1 p.2.1 l) -
                  s₁ ^ 2 * Polynomial.aeval s₁ (c p.1.1 p.2.1 l).derivative) := by
                rw [aeval_polyRev_derivative hst ((hc.1 p.1.1 p.2.1 l).2 hle)]
            _ = _ := by rw [hcast, pow_succ]; ring
        · have hlt : birkhoffWeight r s p.1.1 + birkhoffWeight r s p.2.1 < birkhoffWeight r s l :=
            Nat.lt_of_not_ge hle
          rw [(hc.1 p.1.1 p.2.1 l).1 hlt, birkhoffRevConst_of_gt c hlt]
          simp only [map_zero, mul_zero, sub_zero]
      -- The `birkhoffRel` relation holds in `L₁`.
      have hrel1 : s₁ ^ (w p.1.1 + w p.2.1) * (v p.1.1 * v p.2.1) =
          Polynomial.aeval s₁ (c p.1.1 p.2.1 i0) +
          ∑ l : NonzeroIdx r s, Polynomial.aeval s₁ (c p.1.1 p.2.1 l.1) * (s₁ ^ w l.1 * v l.1) := by
        have hrel0 := congrArg ψ (birkhoffPres_birkhoffRel (hc := hc) p)
        rw [birkhoffRel_eq] at hrel0
        simp only [map_sub, map_mul, map_sum, birkhoffPres_X_nonzero, birkhoffPres_aeval_X_zero,
          hψ_aeval, hψ_gen, map_zero] at hrel0
        have heq : s₁ ^ w p.1.1 * algebraMap A₁ L₁ (birkhoffGen hr hc.rev p.1.1) *
              (s₁ ^ w p.2.1 * algebraMap A₁ L₁ (birkhoffGen hr hc.rev p.2.1)) =
            Polynomial.aeval s₁ (c p.1.1 p.2.1 i0) +
            ∑ l : NonzeroIdx r s, Polynomial.aeval s₁ (c p.1.1 p.2.1 l.1) *
              (s₁ ^ w l.1 * algebraMap A₁ L₁ (birkhoffGen hr hc.rev l.1)) := by
          linear_combination hrel0
        simp only [v, p.1.2, p.2.2, ↓reduceIte]
        have hl : ∀ l : NonzeroIdx r s,
            (if l.1.val = 0 then t₁ else algebraMap A₁ L₁ (birkhoffGen hr hc.rev l.1)) =
              algebraMap A₁ L₁ (birkhoffGen hr hc.rev l.1) :=
          fun l ↦ by simp only [l.2, ↓reduceIte]
        simp_rw [hl]
        rw [← heq, pow_add]; ring
      -- Expand the `NonzeroIdx` sum on the RHS.
      have hrhs_sum : ∑ m : NonzeroIdx r s, ψ (birkhoffJacMatrix hr hc p m.1) *
            (-((w m.1 : L₁) * s₁ ^ (w m.1 + 1) * v m.1)) =
          -((w p.1.1 + w p.2.1 : ℕ) : L₁) * s₁ * (s₁ ^ (w p.1.1 + w p.2.1) * (v p.1.1 * v p.2.1)) +
          ∑ l : NonzeroIdx r s,
            (w l.1 : L₁) * s₁ ^ (w l.1 + 1) * Polynomial.aeval s₁ (c p.1.1 p.2.1 l.1) * v l.1 := by
        simp_rw [hJ0_ne]
        have hsplit_term : ∀ m : NonzeroIdx r s,
            ((if m.1 = p.1.1 then s₁ ^ w p.2.1 * v p.2.1 else 0) +
              (if m.1 = p.2.1 then s₁ ^ w p.1.1 * v p.1.1 else 0) -
              Polynomial.aeval s₁ (c p.1.1 p.2.1 m.1)) *
              (-((w m.1 : L₁) * s₁ ^ (w m.1 + 1) * v m.1)) =
            (if m = p.1 then -(w p.1.1 : L₁) * s₁ * (s₁ ^ (w p.1.1 + w p.2.1) * (v p.1.1 * v p.2.1))
              else 0) +
            (if m = p.2 then -(w p.2.1 : L₁) * s₁ * (s₁ ^ (w p.1.1 + w p.2.1) * (v p.1.1 * v p.2.1))
              else 0) +
            (w m.1 : L₁) * s₁ ^ (w m.1 + 1) * Polynomial.aeval s₁ (c p.1.1 p.2.1 m.1) * v m.1 := by
          intro m
          have h1 : (if m.1 = p.1.1 then s₁ ^ w p.2.1 * v p.2.1 else 0) *
              (-((w m.1 : L₁) * s₁ ^ (w m.1 + 1) * v m.1)) =
              if m = p.1 then
                -(w p.1.1 : L₁) * s₁ * (s₁ ^ (w p.1.1 + w p.2.1) * (v p.1.1 * v p.2.1))
              else 0 := by
            by_cases hm : m = p.1
            · subst hm; simp only [↓reduceIte, pow_add, pow_succ]; ring
            · have hm' : m.1 ≠ p.1.1 := fun h ↦ hm (Subtype.ext h)
              simp only [hm, hm', ↓reduceIte, zero_mul]
          have h2 : (if m.1 = p.2.1 then s₁ ^ w p.1.1 * v p.1.1 else 0) *
              (-((w m.1 : L₁) * s₁ ^ (w m.1 + 1) * v m.1)) =
              if m = p.2 then
                -(w p.2.1 : L₁) * s₁ * (s₁ ^ (w p.1.1 + w p.2.1) * (v p.1.1 * v p.2.1))
              else 0 := by
            by_cases hm : m = p.2
            · subst hm; simp only [↓reduceIte, pow_add, pow_succ]; ring
            · have hm' : m.1 ≠ p.2.1 := fun h ↦ hm (Subtype.ext h)
              simp only [hm, hm', ↓reduceIte, zero_mul]
          calc ((if m.1 = p.1.1 then s₁ ^ w p.2.1 * v p.2.1 else 0) +
                (if m.1 = p.2.1 then s₁ ^ w p.1.1 * v p.1.1 else 0) -
                Polynomial.aeval s₁ (c p.1.1 p.2.1 m.1)) *
                (-((w m.1 : L₁) * s₁ ^ (w m.1 + 1) * v m.1))
              = (if m.1 = p.1.1 then s₁ ^ w p.2.1 * v p.2.1 else 0) *
                  (-((w m.1 : L₁) * s₁ ^ (w m.1 + 1) * v m.1)) +
                (if m.1 = p.2.1 then s₁ ^ w p.1.1 * v p.1.1 else 0) *
                  (-((w m.1 : L₁) * s₁ ^ (w m.1 + 1) * v m.1)) +
                (w m.1 : L₁) * s₁ ^ (w m.1 + 1) * Polynomial.aeval s₁ (c p.1.1 p.2.1 m.1) * v m.1 :=
                by ring
            _ = _ := by rw [h1, h2]
        simp only [hsplit_term, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Nat.cast_add]
        ring
      rw [hrhs_sum, hrel1]
      rw [mul_sub, mul_neg, Finset.mul_sum]
      have hw0 : w i0 = 0 := birkhoffWeight_zero (khoslaDegree_pos hr)
      have hder0 := hder_term i0
      simp only [hw0, pow_zero, Nat.cast_zero, zero_mul, one_mul, sub_zero] at hder0
      rw [hder0]
      have hder_sum : ∑ l : NonzeroIdx r s,
            s₁ ^ (w p.1.1 + w p.2.1) *
              (Polynomial.aeval t₁ (birkhoffRevConst c p.1.1 p.2.1 l.1).derivative * v l.1) =
          ∑ l : NonzeroIdx r s,
            (((w p.1.1 + w p.2.1 : ℕ) : L₁) * s₁ *
                (Polynomial.aeval s₁ (c p.1.1 p.2.1 l.1) * (s₁ ^ w l.1 * v l.1)) -
              (w l.1 : L₁) * s₁ ^ (w l.1 + 1) * Polynomial.aeval s₁ (c p.1.1 p.2.1 l.1) * v l.1 -
              s₁ ^ 2 * (Polynomial.aeval s₁ (c p.1.1 p.2.1 l.1).derivative *
                (s₁ ^ w l.1 * v l.1))) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        calc s₁ ^ (w p.1.1 + w p.2.1) *
              (Polynomial.aeval t₁ (birkhoffRevConst c p.1.1 p.2.1 l.1).derivative * v l.1)
            = (s₁ ^ (w p.1.1 + w p.2.1) *
                Polynomial.aeval t₁ (birkhoffRevConst c p.1.1 p.2.1 l.1).derivative) * v l.1 :=
              by ring
          _ = _ := by rw [hder_term l.1]; ring
      rw [hder_sum]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    · -- Case `b ≠ 0`: only `m = b` survives on RHS!
      let b' : NonzeroIdx r s := ⟨b, hb⟩
      rw [Finset.sum_eq_single b]
      · simp only [B, hb, ↓reduceIte]
        rw [show b = b'.1 from rfl, hJ0_ne p b', hJ1_ne p b']
        rw [mul_sub, mul_add, hpow_c b]
        have h1 : s₁ ^ (w p.1.1 + w p.2.1) * (if b = p.1.1 then v p.2.1 else 0) =
            (if b = p.1.1 then s₁ ^ w p.2.1 * v p.2.1 else 0) * s₁ ^ w b := by
          by_cases h : b = p.1.1
          · subst h; simp only [↓reduceIte, pow_add]; ring
          · simp only [h, ↓reduceIte, mul_zero, zero_mul]
        have h2 : s₁ ^ (w p.1.1 + w p.2.1) * (if b = p.2.1 then v p.1.1 else 0) =
            (if b = p.2.1 then s₁ ^ w p.1.1 * v p.1.1 else 0) * s₁ ^ w b := by
          by_cases h : b = p.2.1
          · subst h; simp only [↓reduceIte, pow_add]; ring
          · simp only [h, ↓reduceIte, mul_zero, zero_mul]
        rw [h1, h2]; ring
      · intro m _ hmb; simp only [B, hb, hmb, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ b) h
  -- Conclude via `det_mul_col_mem_span_minors`!
  rw [birkhoffJacIdeal_eq_span, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨⟨rows, cols⟩, rfl⟩, rfl⟩
  let K : Ideal L₁ := Ideal.map (birkhoffGlueEquiv hr hc).toRingHom
    (Ideal.map (algebraMap A₀ L₀) (birkhoffJacIdeal hr hc))
  have hunit_scale : (∏ a : Fin (khoslaDegree r s - 1),
        t₁ ^ (w (rows a).1.1 + w (rows a).2.1)) *
      (∏ a : Fin (khoslaDegree r s - 1),
        s₁ ^ (w (rows a).1.1 + w (rows a).2.1)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun a _ ↦ ?_
    rw [← mul_pow, mul_comm, hst, one_pow]
  have hdet_eq : algebraMap A₁ L₁ (((birkhoffJacMatrix hr hc.rev).submatrix rows cols).det) =
      (∏ a : Fin (khoslaDegree r s - 1), t₁ ^ (w (rows a).1.1 + w (rows a).2.1)) *
        (Matrix.of fun a b ↦
          ∑ m : Fin (khoslaDegree r s),
            ψ (birkhoffJacMatrix hr hc (rows a) m) * B m (cols b)).det := by
    rw [RingHom.map_det]
    have hmul_row : (Matrix.of fun a b ↦
          ∑ m : Fin (khoslaDegree r s), ψ (birkhoffJacMatrix hr hc (rows a) m) * B m (cols b)) =
        Matrix.of fun a b ↦ s₁ ^ (w (rows a).1.1 + w (rows a).2.1) *
          algebraMap A₁ L₁ (birkhoffJacMatrix hr hc.rev (rows a) (cols b)) := by
      ext a b; exact (hmat_id (rows a) (cols b)).symm
    rw [hmul_row]
    have hscale : (Matrix.of fun a b ↦ s₁ ^ (w (rows a).1.1 + w (rows a).2.1) *
          algebraMap A₁ L₁ (birkhoffJacMatrix hr hc.rev (rows a) (cols b))).det =
        (∏ a : Fin (khoslaDegree r s - 1), s₁ ^ (w (rows a).1.1 + w (rows a).2.1)) *
          (Matrix.of fun a b ↦
            algebraMap A₁ L₁ (birkhoffJacMatrix hr hc.rev (rows a) (cols b))).det := by
      change (Matrix.detRowAlternating : _).toMultilinearMap
          (fun a ↦ s₁ ^ (w (rows a).1.1 + w (rows a).2.1) •
            fun b ↦ algebraMap A₁ L₁ (birkhoffJacMatrix hr hc.rev (rows a) (cols b))) = _
      rw [MultilinearMap.map_smul_univ, smul_eq_mul]
      rfl
    rw [hscale, ← mul_assoc, hunit_scale, one_mul]
    rfl
  rw [hdet_eq]
  refine Ideal.mul_mem_left K _ ?_
  refine det_mul_col_mem_span_minors (fun a m ↦ ψ (birkhoffJacMatrix hr hc (rows a) m))
    (fun m b ↦ B m (cols b)) fun cols' ↦ ?_
  have hmem0 : ((birkhoffJacMatrix hr hc).submatrix rows cols').det ∈ birkhoffJacIdeal hr hc := by
    rw [birkhoffJacIdeal_eq_span]
    exact Ideal.subset_span ⟨(rows, cols'), rfl⟩
  have hmemK : (birkhoffGlueEquiv hr hc).toRingHom
      (algebraMap A₀ L₀ (((birkhoffJacMatrix hr hc).submatrix rows cols').det)) ∈ K :=
    Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hmem0)
  change (birkhoffGlueEquiv hr hc)
      (algebraMap A₀ L₀ (((birkhoffJacMatrix hr hc).submatrix rows cols').det)) ∈ K at hmemK
  rw [hψ_eq, RingHom.map_det] at hmemK
  exact hmemK

/-- The Jacobian ideals of `BirkhoffAlg hr c hc` and its reversed partner coincide under the
gluing isomorphism `birkhoffGlueEquiv hr hc`. -/
theorem map_birkhoffJacIdeal_glue (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) :
    Ideal.map (birkhoffGlueEquiv hr hc).toRingHom
        (Ideal.map (algebraMap _ (Localization.Away (birkhoffT hr hc)))
          (birkhoffJacIdeal hr hc)) =
      Ideal.map (algebraMap _ (Localization.Away (birkhoffT hr hc.rev)))
        (birkhoffJacIdeal hr hc.rev) := by
  apply le_antisymm
  · -- Apply `birkhoffJacMatrix_glue_le hr hc.rev` and transport along `hc.rev_rev`!
    let A₀ := BirkhoffAlg hr c hc
    let A₁ := BirkhoffAlg hr (birkhoffRevConst c) hc.rev
    let A₂ := BirkhoffAlg hr (birkhoffRevConst (birkhoffRevConst c)) hc.rev.rev
    let L₀ := Localization.Away (birkhoffT hr hc)
    let L₁ := Localization.Away (birkhoffT hr hc.rev)
    let L₂ := Localization.Away (birkhoffT hr hc.rev.rev)
    have hle := birkhoffJacMatrix_glue_le hr hc.rev
    -- Transport `L₂ ≃+* L₀` via `hc.rev_rev`.
    let eRev : A₂ ≃ₐ[R] A₀ :=
      { toFun := fun x ↦ ⟨x.coord⟩
        invFun := fun x ↦ ⟨x.coord⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun x y ↦ BirkhoffAlg.ext fun l ↦ by
          dsimp only [A₂, A₀] at x y ⊢
          change (x * y).coord l =
            (({ coord := x.coord } : BirkhoffAlg hr c hc) * ⟨y.coord⟩).coord l
          simp only [BirkhoffAlg.mul_coord, hc.rev_rev]
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ BirkhoffAlg.ext fun _ ↦ rfl }
    let eLoc : L₂ →ₐ[R] L₀ := IsLocalization.Away.liftAlgHom
      (f := (IsScalarTower.toAlgHom R A₀ L₀).comp eRev.toAlgHom) (birkhoffT hr hc.rev.rev)
      (by
        have hT : eRev (birkhoffT hr hc.rev.rev) = birkhoffT hr hc := BirkhoffAlg.ext fun _ ↦ rfl
        simpa [hT] using IsLocalization.Away.algebraMap_isUnit (birkhoffT hr hc))
    have hle' := Ideal.map_mono (f := (birkhoffGlueEquiv hr hc).toRingHom)
      (Ideal.map_mono (f := eLoc.toRingHom) hle)
    have hcomp_id : ((birkhoffGlueEquiv hr hc).toRingHom.comp eLoc.toRingHom).comp
        (birkhoffGlueEquiv hr hc.rev).toRingHom = RingHom.id L₁ := by
      have halg : ((birkhoffGlueEquiv hr hc).toAlgHom.comp eLoc).comp
          (birkhoffGlueEquiv hr hc.rev).toAlgHom = AlgHom.id R L₁ := by
        apply IsLocalization.algHom_ext (Submonoid.powers (birkhoffT hr hc.rev))
        ext y
        change (birkhoffGlueEquiv hr hc)
            (eLoc ((birkhoffGlueEquiv hr hc.rev) (algebraMap A₁ L₁ y))) =
          algebraMap A₁ L₁ y
        rw [birkhoffGlueEquiv_algebraMap hr hc.rev y]
        have hinv : (birkhoffGlueEquiv hr hc)
              (eLoc (IsLocalization.Away.invSelf (birkhoffT hr hc.rev.rev))) =
            algebraMap A₁ L₁ (birkhoffT hr hc.rev) := by
          have h1 : eLoc (IsLocalization.Away.invSelf (birkhoffT hr hc.rev.rev)) =
              IsLocalization.Away.invSelf (birkhoffT hr hc) := by
            apply (IsLocalization.Away.algebraMap_isUnit (birkhoffT hr hc)).mul_left_cancel
            rw [IsLocalization.Away.mul_invSelf]
            have hT : algebraMap A₀ L₀ (birkhoffT hr hc) =
                eLoc (algebraMap A₂ L₂ (birkhoffT hr hc.rev.rev)) := by
              dsimp only [eLoc]
              rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
              exact congrArg (algebraMap A₀ L₀) (BirkhoffAlg.ext fun _ ↦ rfl)
            rw [hT, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
          rw [h1]
          have hu : IsUnit ((birkhoffGlueEquiv hr hc) (algebraMap A₀ L₀ (birkhoffT hr hc))) := by
            rw [birkhoffGlueEquiv_algebraMap, birkhoffToLocRev_birkhoffT]
            exact IsUnit.of_mul_eq_one (algebraMap A₁ L₁ (birkhoffT hr hc.rev))
              (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _)
          apply hu.mul_left_cancel
          rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one,
            birkhoffGlueEquiv_algebraMap, birkhoffToLocRev_birkhoffT, mul_comm,
            IsLocalization.Away.mul_invSelf]
        have hgen : ∀ i, (birkhoffGlueEquiv hr hc)
              (eLoc (algebraMap A₂ L₂ (birkhoffGen hr hc.rev.rev i))) =
            IsLocalization.Away.invSelf (birkhoffT hr hc.rev) ^ birkhoffWeight r s i *
              algebraMap A₁ L₁ (birkhoffGen hr hc.rev i) := fun i ↦ by
          have he : eLoc (algebraMap A₂ L₂ (birkhoffGen hr hc.rev.rev i)) =
              algebraMap A₀ L₀ (birkhoffGen hr hc i) := by
            dsimp only [eLoc]
            rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
            exact congrArg (algebraMap A₀ L₀) (BirkhoffAlg.ext fun _ ↦ rfl)
          rw [he, birkhoffGlueEquiv_algebraMap, birkhoffToLocRev_birkhoffGen]
        conv_rhs => rw [birkhoffAlg_eq_sum y]
        rw [map_sum, birkhoffToLocRev_apply, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hinv, hgen]
        have hpoly : (birkhoffGlueEquiv hr hc) (eLoc (Polynomial.aeval
              (IsLocalization.Away.invSelf (birkhoffT hr hc.rev.rev)) (y.coord i))) =
            algebraMap A₁ L₁ (algebraMap R[X] A₁ (y.coord i)) := by
          rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, hinv,
            ← aeval_birkhoffT]
          exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom R A₁ L₁)
            (birkhoffT hr hc.rev) (y.coord i)
        rw [hpoly, map_mul]
        have hcancel : algebraMap A₁ L₁ (birkhoffT hr hc.rev) ^ birkhoffWeight r s i *
            IsLocalization.Away.invSelf (birkhoffT hr hc.rev) ^ birkhoffWeight r s i = 1 := by
          rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
        calc algebraMap A₁ L₁ (algebraMap R[X] A₁ (y.coord i)) *
              (algebraMap A₁ L₁ (birkhoffT hr hc.rev) ^ birkhoffWeight r s i *
                (IsLocalization.Away.invSelf (birkhoffT hr hc.rev) ^ birkhoffWeight r s i *
                  algebraMap A₁ L₁ (birkhoffGen hr hc.rev i)))
            = algebraMap A₁ L₁ (algebraMap R[X] A₁ (y.coord i)) *
                ((algebraMap A₁ L₁ (birkhoffT hr hc.rev) ^ birkhoffWeight r s i *
                  IsLocalization.Away.invSelf (birkhoffT hr hc.rev) ^ birkhoffWeight r s i) *
                  algebraMap A₁ L₁ (birkhoffGen hr hc.rev i)) := by ring
          _ = _ := by rw [hcancel, one_mul]
      exact congrArg AlgHom.toRingHom halg
    have hJ2_eq : Ideal.map eLoc.toRingHom
          (Ideal.map (algebraMap A₂ L₂) (birkhoffJacIdeal hr hc.rev.rev)) =
        Ideal.map (algebraMap A₀ L₀) (birkhoffJacIdeal hr hc) := by
      rw [Ideal.map_map]
      have h1 : eLoc.toRingHom.comp (algebraMap A₂ L₂) =
          (algebraMap A₀ L₀).comp eRev.toRingHom :=
        RingHom.ext fun x ↦ by
          change eLoc (algebraMap A₂ L₂ x) = _
          dsimp only [eLoc]
          rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
          rfl
      rw [h1, ← Ideal.map_map]
      congr 1
      -- `eRev` maps `birkhoffJacIdeal hr hc.rev.rev` to `birkhoffJacIdeal hr hc`.
      have hePres : ∀ f : MvPolynomial (Fin (khoslaDegree r s)) R,
          eRev (birkhoffPres hr hc.rev.rev f) = birkhoffPres hr hc f := fun f ↦ by
        induction f using MvPolynomial.induction_on with
        | C a =>
          simp only [birkhoffPres_C]
          change eRev (algebraMap R A₂ a) = algebraMap R A₀ a
          exact eRev.commutes a
        | add p q hp hq =>
          rw [map_add, map_add, map_add, hp, hq]
        | mul_X p m hp =>
          rw [map_mul, map_mul, map_mul, hp]
          congr 1
          simp only [birkhoffPres_X]
          split_ifs <;> exact BirkhoffAlg.ext fun _ ↦ rfl
      have hrel_eq : birkhoffRel hr (birkhoffRevConst (birkhoffRevConst c)) = birkhoffRel hr c := by
        funext p; rw [birkhoffRel_eq, birkhoffRel_eq, hc.rev_rev]
      rw [birkhoffJacIdeal_eq_span, birkhoffJacIdeal_eq_span, Ideal.map_span, ← Set.range_comp]
      congr 1
      ext x
      simp only [Set.mem_range, Function.comp_apply]
      constructor
      · rintro ⟨q, rfl⟩
        refine ⟨q, ?_⟩
        rw [RingHom.map_det]
        congr 1; ext a b
        change birkhoffJacMatrix hr hc (q.1 a) (q.2 b) =
          eRev (birkhoffJacMatrix hr hc.rev.rev (q.1 a) (q.2 b))
        rw [birkhoffJacMatrix_apply, birkhoffJacMatrix_apply, hrel_eq]
        exact (hePres _).symm
      · rintro ⟨q, rfl⟩
        refine ⟨q, ?_⟩
        rw [RingHom.map_det]
        congr 1; ext a b
        change eRev (birkhoffJacMatrix hr hc.rev.rev (q.1 a) (q.2 b)) =
          birkhoffJacMatrix hr hc (q.1 a) (q.2 b)
        rw [birkhoffJacMatrix_apply, birkhoffJacMatrix_apply, hrel_eq]
        exact hePres _
    rw [hJ2_eq] at hle'
    conv_rhs at hle' => rw [Ideal.map_map, Ideal.map_map, hcomp_id, Ideal.map_id]
    exact hle'
  · exact birkhoffJacMatrix_glue_le hr hc

end BirkhoffJacGluing

end AlgebraicGeometry
