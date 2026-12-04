/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import PaperLib.RingTheory.LocalRing.Domination

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Int.Basic

/-!
# Chevalley's One-Step Domination Lemma and Local Homomorphism Extension Theorem

Building on `PaperLib.RingTheory.LocalRing.Domination`, this module proves Chevalley's
constructive one-step domination lemma via minimal-degree polynomial relations in `A[x]` and
`A[x⁻¹]`, establishes Chevalley's theorem extending local homomorphisms from local subrings of a
field into algebraically closed fields to dominating valuation subrings, and constructs the explicit
`ℚ(√2)` / `ZMod 5` counterexample showing that algebraic closedness of the target field is
indispensable. All results are proved unconditionally under standard Lean axioms.

1. **Chevalley's constructive one-step domination lemma**: for a local subring `A` of a field `K`
   and `x ≠ 0`, either `𝔪_A A[x] ≠ ⊤` or `𝔪_A A[x⁻¹] ≠ ⊤` (`Algebra.adjoin` and `Subring.closure`
   forms), yielding a dominating local subring `B ≥ A` containing `x` or `x⁻¹`.
2. **Chevalley's local homomorphism extension theorem**: every local ring homomorphism
   `f : A.toSubring →+* Ω` from a local subring `A` of a field `K` into an algebraically closed
   field `Ω` extends to a local ring homomorphism `g : V.toSubring →+* Ω` on a dominating valuation
   subring `V : ValuationSubring K` (`A ≤ V.toLocalSubring`).
3. **Algebraic-closure sharpness and strict valuation domination on `ℚ(√2)`**: the canonical local
   residue projection `PaperLib.LocalSubring.zLocFiveSubringResidue` from the image of `ℤ_(5)`
   inside `AdjoinRoot (X ^ 2 - 2 : ℚ[X])` onto `ZMod 5` admits no unital ring homomorphism extension
   to any dominating valuation subring, while `PaperLib.LocalSubring.zLocFiveSubring` furnishes
   concrete strict valuation domination and non-domination witnesses.

## Main definitions

* `PaperLib.LocalSubring.zLocFiveToAdjoinRootSqrtTwo`, `PaperLib.LocalSubring.zLocFiveSubring`,
  `PaperLib.LocalSubring.zLocFiveSubringEquiv`, `PaperLib.LocalSubring.zLocFiveToZModFive`,
  `PaperLib.LocalSubring.zLocFiveSubringResidue`

## Main results

* `PaperLib.LocalSubring.map_maximalIdeal_adjoin_ne_top_or_inv`,
  `PaperLib.LocalSubring.map_maximalIdeal_closure_insert_ne_top_or_inv`,
  `PaperLib.LocalSubring.exists_le_and_mem_or_inv_mem`
* `PaperLib.LocalSubring.exists_valuationSubring_extension_of_subring`,
  `PaperLib.LocalSubring.exists_valuationSubring_extension_of_isAlgClosed`
* `PaperLib.LocalSubring.zLocFiveSubringResidue_surjective`,
  `PaperLib.LocalSubring.instIsLocalHomZLocFiveSubringResidue`,
  `PaperLib.LocalSubring.not_exists_valuationSubring_hom_zmod_five`,
  `PaperLib.LocalSubring.exists_lt_valuationSubring_zLocFiveSubring`,
  `PaperLib.LocalSubring.toSubring_le_top_and_not_le_top_zLocFiveSubring`

## References

* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press, §10,
  Theorem 10.2, doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* [N. Bourbaki, *Commutative algebra. Chapters 1--7*][bourbaki1989b] (1989), Springer-Verlag,
  Berlin, Ch. VI, §1, no. 2, Theorem 1, ISBN 3-540-19371-5, Zbl 0666.13001.

## Tags

local subring, domination, valuation subring, Chevalley extension theorem
-/

public section

namespace PaperLib.LocalSubring

open Algebra Polynomial

/-! ### 1. Chevalley's constructive one-step domination lemma -/

section ChevalleyOneStep

variable {K : Type*} [Field K]

private lemma normalize_const_zero (A : LocalSubring K) {z : K} {p : A.toSubring[X]}
    (hp_coeff : ∀ i, p.coeff i ∈ A.maximalIdeal) (hp_eval : aeval z p = 1) :
    ∃ p₁ : A.toSubring[X],
      p₁.coeff 0 = 0 ∧ p₁.natDegree ≤ p.natDegree ∧
      (∀ i, p₁.coeff i ∈ A.maximalIdeal) ∧ aeval z p₁ = 1 := by
  obtain ⟨u, hu⟩ := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (hp_coeff 0)
  let p₁ : A.toSubring[X] := C (↑u⁻¹ : A.toSubring) * (p - C (p.coeff 0))
  refine ⟨p₁, by simp [p₁], ?_, ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
  · intro i
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [p₁]
    · simp only [p₁, coeff_C_mul, coeff_sub, coeff_C_of_ne_zero hi0, sub_zero]
      exact A.maximalIdeal.mul_mem_left _ (hp_coeff i)
  · simp only [p₁, map_mul, aeval_C, map_sub, hp_eval]
    have hmul : (↑u⁻¹ : A.toSubring) * (1 - p.coeff 0) = 1 := by rw [← hu, Units.inv_mul]
    simpa using congrArg (algebraMap A.toSubring K) hmul

private lemma not_mem_ideal_map_adjoin_both (A : LocalSubring K) {x : K} (hx : x ≠ 0)
    (h1 : A.maximalIdeal.map
      (algebraMap A.toSubring (Algebra.adjoin A.toSubring ({x} : Set K))) = ⊤)
    (h2 : A.maximalIdeal.map
      (algebraMap A.toSubring (Algebra.adjoin A.toSubring ({x⁻¹} : Set K))) = ⊤) :
    False := by
  have h1_mem : (1 : Algebra.adjoin A.toSubring ({x} : Set K)) ∈
      A.maximalIdeal.map (algebraMap A.toSubring (Algebra.adjoin A.toSubring ({x} : Set K))) :=
    h1 ▸ Submodule.mem_top
  have h2_mem : (1 : Algebra.adjoin A.toSubring ({x⁻¹} : Set K)) ∈
      A.maximalIdeal.map (algebraMap A.toSubring (Algebra.adjoin A.toSubring ({x⁻¹} : Set K))) :=
    h2 ▸ Submodule.mem_top
  -- Step 1: Extract minimal-degree unit relations in `A[y]` and `A[y⁻¹]` with `deg q ≤ deg p`.
  obtain ⟨p₀, hp₀_coeff, hp₀_eval⟩ := (Algebra.mem_ideal_map_adjoin x A.maximalIdeal).mp h1_mem
  obtain ⟨q₀, hq₀_coeff, hq₀_eval⟩ := (Algebra.mem_ideal_map_adjoin x⁻¹ A.maximalIdeal).mp h2_mem
  let P : ℕ → Prop := fun s ↦
    ∃ (y : K), y ≠ 0 ∧ ∃ (p q : A.toSubring[X]),
      p.natDegree + q.natDegree ≤ s ∧
      (∀ i, p.coeff i ∈ A.maximalIdeal) ∧ aeval y p = 1 ∧
      (∀ j, q.coeff j ∈ A.maximalIdeal) ∧ aeval y⁻¹ q = 1
  classical
  have hP_ex : ∃ s, P s := ⟨p₀.natDegree + q₀.natDegree, x, hx, p₀, q₀, le_rfl,
    hp₀_coeff, by simpa using hp₀_eval, hq₀_coeff, by simpa using hq₀_eval⟩
  let s := Nat.find hP_ex
  obtain ⟨y, hy, p, q, hdeg, hp_coeff, hp_eval, hq_coeff, hq_eval⟩ := Nat.find_spec hP_ex
  have hwlog : ∃ (z : K), z ≠ 0 ∧ ∃ (u v : A.toSubring[X]),
      u.natDegree + v.natDegree ≤ s ∧ v.natDegree ≤ u.natDegree ∧
      (∀ i, u.coeff i ∈ A.maximalIdeal) ∧ aeval z u = 1 ∧
      (∀ j, v.coeff j ∈ A.maximalIdeal) ∧ aeval z⁻¹ v = 1 := by
    rcases le_total q.natDegree p.natDegree with hqp | hpq
    · exact ⟨y, hy, p, q, hdeg, hqp, hp_coeff, hp_eval, hq_coeff, hq_eval⟩
    · exact ⟨y⁻¹, inv_ne_zero hy, q, p, by omega, hpq, hq_coeff, hq_eval, hp_coeff,
        by simpa only [inv_inv] using hp_eval⟩
  clear y hy p q hdeg hp_coeff hp_eval hq_coeff hq_eval
  obtain ⟨z, hz, p, q, hdeg, hqp, hp_coeff, hp_eval, hq_coeff, hq_eval⟩ := hwlog
  -- Step 2: Rule out `deg q = 0` and normalize constant terms of `p` and `q` to zero.
  have hq_pos : 1 ≤ q.natDegree := by
    by_contra hq0
    have hq_eq : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    rw [hq_eq, aeval_C] at hq_eval
    have hq0_one : q.coeff 0 = 1 := Subtype.ext (show (q.coeff 0 : K) = 1 from hq_eval)
    exact (LocalSubring.mem_maximalIdeal_iff A 1).mp (hq0_one ▸ hq_coeff 0) isUnit_one
  have hp_pos : 1 ≤ p.natDegree := le_trans hq_pos hqp
  obtain ⟨p₁, _, hp₁_deg, hp₁_coeff, hp₁_eval⟩ := normalize_const_zero A hp_coeff hp_eval
  obtain ⟨q₁, hq₁_coeff0, hq₁_deg, _, hq₁_eval⟩ := normalize_const_zero A hq_coeff hq_eval
  -- Step 3: Replace the leading term of `p₁` using `q₁(z⁻¹) = 1` to drop total degree.
  let m := p.natDegree
  let n := q.natDegree
  let p_low : A.toSubring[X] := p₁.erase m
  let p_rep : A.toSubring[X] :=
    ∑ j ∈ Finset.Icc 1 n, C (p₁.coeff m * q₁.coeff j) * X ^ (m - j)
  let r : A.toSubring[X] := p_low + p_rep
  have hr_deg : r.natDegree ≤ m - 1 := by
    have hlow : p_low.natDegree ≤ m - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rcases eq_or_lt_of_le (show m ≤ k by omega) with rfl | hlt
      · dsimp [p_low]; exact Finsupp.erase_same
      · dsimp [p_low]; rw [Finsupp.erase_ne hlt.ne']
        exact coeff_eq_zero_of_natDegree_lt (hp₁_deg.trans_lt hlt)
    have hrep : p_rep.natDegree ≤ m - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [coeff_C_mul, coeff_X_pow]
      simp [show k ≠ m - j by omega]
    exact (natDegree_add_le p_low p_rep).trans (max_le hlow hrep)
  have hr_coeff : ∀ i, r.coeff i ∈ A.maximalIdeal := by
    intro i
    simp only [r, coeff_add]
    refine A.maximalIdeal.add_mem ?_ ?_
    · by_cases him : i = m
      · subst him; dsimp [p_low]; rw [Finsupp.erase_same]; exact A.maximalIdeal.zero_mem
      · dsimp [p_low]; rw [Finsupp.erase_ne him]; exact hp₁_coeff i
    · rw [Polynomial.finsetSum_coeff]
      refine A.maximalIdeal.sum_mem fun j _ ↦ ?_
      rw [coeff_C_mul, coeff_X_pow]
      split_ifs
      · simp only [mul_one]; exact A.maximalIdeal.mul_mem_right _ (hp₁_coeff m)
      · simp
  have hr_eval : aeval z r = 1 := by
    have hp₁_split : p₁ = p_low + C (p₁.coeff m) * X ^ m := by
      dsimp [p_low]; rw [add_comm, C_mul_X_pow_eq_monomial, monomial_add_erase]
    have hq₁_sum : q₁ = ∑ j ∈ Finset.Icc 1 n, C (q₁.coeff j) * X ^ j := by
      refine AddMonoidAlgebra.ext_iff.2 (Finsupp.ext fun k ↦ ?_)
      rw [Polynomial.finsetSum_coeff]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [hq₁_coeff0]; symm
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj; rw [coeff_C_mul, coeff_X_pow]; simp [show (0 : ℕ) ≠ j by omega]
      · by_cases hkn : k ≤ n
        · rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; rw [coeff_C_mul, coeff_X_pow]; simp [hjk.symm]
          · intro hk_not; exact (hk_not (Finset.mem_Icc.mpr ⟨by omega, hkn⟩)).elim
        · rw [coeff_eq_zero_of_natDegree_lt (hq₁_deg.trans_lt (by omega))]; symm
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj; rw [coeff_C_mul, coeff_X_pow]; simp [show k ≠ j by omega]
    have hrep_eval : aeval z p_rep = aeval z (C (p₁.coeff m) * X ^ m) := by
      calc aeval z p_rep
        _ = ∑ j ∈ Finset.Icc 1 n,
              (algebraMap A.toSubring K (p₁.coeff m)) *
                (algebraMap A.toSubring K (q₁.coeff j)) * z ^ (m - j) := by
            simp [p_rep, map_sum, mul_assoc]
        _ = (algebraMap A.toSubring K (p₁.coeff m) * z ^ m) *
              ∑ j ∈ Finset.Icc 1 n, (algebraMap A.toSubring K (q₁.coeff j)) * (z⁻¹) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_Icc] at hj
            have hjm : j ≤ m := hj.2.trans hqp
            have hzpow : z ^ m * (z⁻¹) ^ j = z ^ (m - j) := by
              conv_lhs => rw [← Nat.sub_add_cancel hjm, pow_add]
              rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
            rw [← hzpow]; ring
        _ = (algebraMap A.toSubring K (p₁.coeff m) * z ^ m) * aeval z⁻¹ q₁ := by
            congr 1; conv_rhs => rw [hq₁_sum]
            simp [map_sum]
        _ = aeval z (C (p₁.coeff m) * X ^ m) := by rw [hq₁_eval, mul_one]; simp
    calc aeval z r
      _ = aeval z p_low + aeval z p_rep := map_add _ _ _
      _ = aeval z p_low + aeval z (C (p₁.coeff m) * X ^ m) := by rw [hrep_eval]
      _ = aeval z p₁ := by rw [← map_add, ← hp₁_split]
      _ = 1 := hp₁_eval
  exact Nat.find_min hP_ex (show r.natDegree + q.natDegree < s by omega)
    ⟨z, hz, r, q, le_rfl, hr_coeff, hr_eval, hq_coeff, hq_eval⟩

/-- Chevalley's constructive one-step domination lemma (`Algebra.adjoin` form): for any local
subring `A` of a field `K` and nonzero `x ∈ K`, the extension of `A.maximalIdeal` is a proper ideal
either in `A[x]` or in `A[x⁻¹]`. -/
theorem map_maximalIdeal_adjoin_ne_top_or_inv (A : LocalSubring K) {x : K} (hx : x ≠ 0) :
    A.maximalIdeal.map (algebraMap A.toSubring (Algebra.adjoin A.toSubring ({x} : Set K))) ≠ ⊤ ∨
      A.maximalIdeal.map
        (algebraMap A.toSubring (Algebra.adjoin A.toSubring ({x⁻¹} : Set K))) ≠ ⊤ := by
  by_contra h
  push Not at h
  exact not_mem_ideal_map_adjoin_both A hx h.1 h.2

private lemma subring_closure_insert_eq_adjoin (S : Subring K) (y : K) :
    Subring.closure (insert y (S : Set K)) = (Algebra.adjoin S ({y} : Set K)).toSubring := by
  have hrange : Set.range (algebraMap S K) = (S : Set K) := Subtype.range_coe_subtype
  rw [Algebra.adjoin_eq_ring_closure, hrange, Set.union_singleton]

/-- Chevalley's constructive one-step domination lemma (`Subring.closure` form): for any local
subring `A` of a field `K` and nonzero `x ∈ K`, the extension of `A.maximalIdeal` along the
subring inclusion into `Subring.closure (insert y A)` is proper for `y = x` or `y = x⁻¹`. -/
theorem map_maximalIdeal_closure_insert_ne_top_or_inv (A : LocalSubring K) {x : K} (hx : x ≠ 0) :
    A.maximalIdeal.map
        (Subring.inclusion (Subring.subset_closure.trans' (Set.subset_insert x _))) ≠ ⊤ ∨
      A.maximalIdeal.map
        (Subring.inclusion (Subring.subset_closure.trans' (Set.subset_insert x⁻¹ _))) ≠ ⊤ := by
  have transfer : ∀ y : K,
      A.maximalIdeal.map (algebraMap A.toSubring (Algebra.adjoin A.toSubring ({y} : Set K))) ≠ ⊤ →
      A.maximalIdeal.map
        (Subring.inclusion (Subring.subset_closure.trans' (Set.subset_insert y _))) ≠ ⊤ := by
    intro y hne htop
    apply hne
    rw [Ideal.eq_top_iff_one] at htop ⊢
    let e : Subring.closure (insert y (A.toSubring : Set K)) ≃+*
        Algebra.adjoin A.toSubring ({y} : Set K) :=
      RingEquiv.subringCongr (subring_closure_insert_eq_adjoin A.toSubring y)
    have hmap : (A.maximalIdeal.map
        (Subring.inclusion (Subring.subset_closure.trans' (Set.subset_insert y _)))).map
        e.toRingHom =
        A.maximalIdeal.map (algebraMap A.toSubring (Algebra.adjoin A.toSubring ({y} : Set K))) := by
      rw [Ideal.map_map]; rfl
    rw [← hmap, ← map_one e.toRingHom]
    exact Ideal.mem_map_of_mem e.toRingHom htop
  exact (map_maximalIdeal_adjoin_ne_top_or_inv A hx).imp (transfer x) (transfer x⁻¹)

private lemma exists_le_and_mem_of_map_ne_top (A : LocalSubring K) (y : K)
    (hy : A.maximalIdeal.map
      (algebraMap A.toSubring (Algebra.adjoin A.toSubring ({y} : Set K))) ≠ ⊤) :
    ∃ B : LocalSubring K, A ≤ B ∧ y ∈ B.toSubring := by
  let S := Algebra.adjoin A.toSubring ({y} : Set K)
  obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal _ hy
  have : M.IsPrime := hM_max.isPrime
  let B : LocalSubring K := LocalSubring.ofPrime S.toSubring M
  have hAS : A.toSubring ≤ S.toSubring := fun a ha ↦ S.algebraMap_mem ⟨a, ha⟩
  have hAB_sub : A.toSubring ≤ B.toSubring := hAS.trans (LocalSubring.le_ofPrime S.toSubring M)
  have hcomap : M.comap (Subring.inclusion hAS) = A.maximalIdeal :=
    ((LocalSubring.instIsMaximalMaximalIdeal A).eq_of_le (Ideal.comap_ne_top _ hM_max.ne_top)
      (Ideal.map_le_iff_le_comap.mp hM_le)).symm
  have hAB : A ≤ B := by
    refine (LocalSubring.le_iff_comap_maximalIdeal_of_le hAB_sub).mpr ?_
    have hcomp : Subring.inclusion hAB_sub =
        (Subring.inclusion (LocalSubring.le_ofPrime S.toSubring M)).comp
          (Subring.inclusion hAS) := rfl
    rw [hcomp, ← Ideal.comap_comap,
      ← LocalSubring.center_def B (LocalSubring.le_ofPrime S.toSubring M),
      LocalSubring.center_ofPrime S.toSubring M, hcomap]
  exact ⟨B, hAB, LocalSubring.le_ofPrime S.toSubring M (subset_adjoin rfl)⟩

/-- Chevalley's one-step domination consequence: for every local subring `A` of a field `K` and
every `x : K`, there exists a local subring `B` dominating `A` such that `x ∈ B` or `x⁻¹ ∈ B`. -/
theorem exists_le_and_mem_or_inv_mem (A : LocalSubring K) (x : K) :
    ∃ B : LocalSubring K, A ≤ B ∧ (x ∈ B.toSubring ∨ x⁻¹ ∈ B.toSubring) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨A, le_rfl, Or.inl A.toSubring.zero_mem⟩
  · rcases map_maximalIdeal_adjoin_ne_top_or_inv A hx with h1 | h2
    · obtain ⟨B, hAB, hxB⟩ := exists_le_and_mem_of_map_ne_top A x h1
      exact ⟨B, hAB, Or.inl hxB⟩
    · obtain ⟨B, hAB, hxB⟩ := exists_le_and_mem_of_map_ne_top A x⁻¹ h2
      exact ⟨B, hAB, Or.inr hxB⟩

end ChevalleyOneStep

/-! ### 2. Chevalley's local homomorphism extension theorem -/

section ChevalleyExtension

variable {K Ω : Type*} [Field K] [Field Ω]

private lemma exists_maximal_ringHom_extension (A : Subring K) (f : A →+* Ω) :
    ∃ (V_sub : Subring K) (hAV : A ≤ V_sub) (g : V_sub →+* Ω),
      g.comp (Subring.inclusion hAV) = f ∧
      ∀ (B : Subring K) (hVB : V_sub ≤ B) (φ : B →+* Ω),
        φ.comp (Subring.inclusion hVB) = g → B = V_sub := by
  let ExtPair := { p : Σ B : Subring K, (B →+* Ω) //
    ∃ hAB : A ≤ p.1, p.2.comp (Subring.inclusion hAB) = f }
  let rel : ExtPair → ExtPair → Prop := fun p₁ p₂ ↦
    ∃ hle : p₁.1.1 ≤ p₂.1.1, p₂.1.2.comp (Subring.inclusion hle) = p₁.1.2
  have hrefl : ∀ p, rel p p := fun p ↦ ⟨le_rfl, RingHom.ext fun _ ↦ rfl⟩
  have htrans : ∀ {p₁ p₂ p₃}, rel p₁ p₂ → rel p₂ p₃ → rel p₁ p₃ := by
    rintro p₁ p₂ p₃ ⟨h₁₂, e₁₂⟩ ⟨h₂₃, e₂₃⟩
    exact ⟨h₁₂.trans h₂₃, RingHom.ext fun x ↦
      (congr($e₂₃ (Subring.inclusion h₁₂ x))).trans congr($e₁₂ x)⟩
  have hant : ∀ p₁ p₂, rel p₁ p₂ → rel p₂ p₁ → p₁ = p₂ := by
    rintro ⟨⟨B₁, φ₁⟩, h₁⟩ ⟨⟨B₂, φ₂⟩, h₂⟩ ⟨h₁₂, e₁₂⟩ ⟨h₂₁, _⟩
    have hB : B₁ = B₂ := le_antisymm h₁₂ h₂₁
    subst hB
    have hφ : φ₁ = φ₂ := RingHom.ext fun x ↦ (congr($e₁₂ x)).symm
    subst hφ; rfl
  let p₀ : ExtPair := ⟨⟨A, f⟩, ⟨le_rfl, RingHom.ext fun _ ↦ rfl⟩⟩
  have hchain : ∀ c : Set ExtPair, IsChain rel c → ∃ ub : ExtPair, ∀ a ∈ c, rel a ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · have : Nonempty c := hne.to_subtype
      have hdir_rel : Directed rel (fun i : c ↦ i.1) := fun i j ↦ by
        rcases eq_or_ne i j with rfl | hij
        · exact ⟨i, hrefl i.1, hrefl i.1⟩
        · rcases hc i.2 j.2 (Subtype.coe_ne_coe.mpr hij) with hij_rel | hji_rel
          · exact ⟨j, hij_rel, hrefl j.1⟩
          · exact ⟨i, hrefl i.1, hji_rel⟩
      have hdir : Directed (· ≤ ·) (fun i : c ↦ i.1.1.1) := fun i j ↦ by
        obtain ⟨k, hik, hjk⟩ := hdir_rel i j; exact ⟨k, hik.1, hjk.1⟩
      let B : Subring K := ⨆ i : c, i.1.1.1
      have hex : ∀ x : B, ∃ i : c, x.1 ∈ i.1.1.1 := fun x ↦
        (Subring.mem_iSup_of_directed hdir).mp x.2
      let idx : B → c := fun x ↦ Classical.choose (hex x)
      have hidx : ∀ x : B, x.1 ∈ (idx x).1.1.1 := fun x ↦ Classical.choose_spec (hex x)
      let φ_fun : B → Ω := fun x ↦ (idx x).1.1.2 ⟨x.1, hidx x⟩
      have hφ_agree : ∀ (i : c) (x : B) (hx : x.1 ∈ i.1.1.1),
          φ_fun x = i.1.1.2 ⟨x.1, hx⟩ := fun i x hx ↦ by
        obtain ⟨k, hik, hidxk⟩ := hdir_rel i (idx x)
        exact (congr($(hidxk.2) ⟨x.1, hidx x⟩)).symm.trans congr($(hik.2) ⟨x.1, hx⟩)
      obtain ⟨i₀⟩ := ‹Nonempty c›
      let φ : B →+* Ω :=
        { toFun := φ_fun
          map_one' := by rw [hφ_agree i₀ 1 i₀.1.1.1.one_mem]; exact map_one _
          map_zero' := by rw [hφ_agree i₀ 0 i₀.1.1.1.zero_mem]; exact map_zero _
          map_add' := fun x y ↦ by
            obtain ⟨k, hxk, hyk⟩ := hdir_rel (idx x) (idx y)
            have hx_mem : x.1 ∈ k.1.1.1 := hxk.1 (hidx x)
            have hy_mem : y.1 ∈ k.1.1.1 := hyk.1 (hidx y)
            rw [hφ_agree k x hx_mem, hφ_agree k y hy_mem,
              hφ_agree k (x + y) (k.1.1.1.add_mem hx_mem hy_mem)]
            exact map_add k.1.1.2 ⟨x.1, hx_mem⟩ ⟨y.1, hy_mem⟩
          map_mul' := fun x y ↦ by
            obtain ⟨k, hxk, hyk⟩ := hdir_rel (idx x) (idx y)
            have hx_mem : x.1 ∈ k.1.1.1 := hxk.1 (hidx x)
            have hy_mem : y.1 ∈ k.1.1.1 := hyk.1 (hidx y)
            rw [hφ_agree k x hx_mem, hφ_agree k y hy_mem,
              hφ_agree k (x * y) (k.1.1.1.mul_mem hx_mem hy_mem)]
            exact map_mul k.1.1.2 ⟨x.1, hx_mem⟩ ⟨y.1, hy_mem⟩ }
      obtain ⟨hAi₀, eAi₀⟩ := i₀.1.2
      have hAB : A ≤ B := hAi₀.trans (le_iSup (fun i : c ↦ i.1.1.1) i₀)
      have hφA : φ.comp (Subring.inclusion hAB) = f := RingHom.ext fun a ↦
        (hφ_agree i₀ (Subring.inclusion hAB a) (hAi₀ a.2)).trans congr($eAi₀ a)
      exact ⟨⟨⟨B, φ⟩, ⟨hAB, hφA⟩⟩, fun a ha ↦
        ⟨le_iSup (fun i : c ↦ i.1.1.1) ⟨a, ha⟩, RingHom.ext fun x ↦ hφ_agree ⟨a, ha⟩ _ x.2⟩⟩
    · exact ⟨p₀, fun a ha ↦ (hne ⟨a, ha⟩).elim⟩
  obtain ⟨⟨⟨V_sub, g⟩, ⟨hAV, hg⟩⟩, hm⟩ := exists_maximal_of_chains_bounded hchain htrans
  refine ⟨V_sub, hAV, g, hg, fun B hVB φ hφ ↦ ?_⟩
  have hAB : A ≤ B := hAV.trans hVB
  have hφA : φ.comp (Subring.inclusion hAB) = f := RingHom.ext fun a ↦
    (congr($hφ (Subring.inclusion hAV a))).trans congr($hg a)
  let pB : ExtPair := ⟨⟨B, φ⟩, ⟨hAB, hφA⟩⟩
  have heq : pB = ⟨⟨V_sub, g⟩, ⟨hAV, hg⟩⟩ := hant pB _ (hm pB ⟨hVB, hφ⟩) ⟨hVB, hφ⟩
  exact congr(($heq).1.1)

private lemma exists_ringHom_adjoin_of_map_maximalIdeal_ne_top [IsAlgClosed Ω]
    (V_loc : LocalSubring K) (g : V_loc.toSubring →+* Ω) [IsLocalHom g] {y : K}
    (hy_ne_top : V_loc.maximalIdeal.map (algebraMap V_loc.toSubring
      (Algebra.adjoin V_loc.toSubring ({y} : Set K))) ≠ ⊤) :
    ∃ (φ : (Algebra.adjoin V_loc.toSubring ({y} : Set K)).toSubring →+* Ω),
      φ.comp (Subring.inclusion (fun v hv ↦
        (Algebra.adjoin V_loc.toSubring ({y} : Set K)).algebraMap_mem ⟨v, hv⟩)) = g := by
  let S_alg := Algebra.adjoin V_loc.toSubring ({y} : Set K)
  obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal _ hy_ne_top
  let L := S_alg ⧸ M
  let instFieldL : Field L := Ideal.Quotient.field M
  have hcomap_M : M.comap (algebraMap V_loc.toSubring S_alg) = V_loc.maximalIdeal :=
    ((LocalSubring.instIsMaximalMaximalIdeal V_loc).eq_of_le (Ideal.comap_ne_top _ hM_max.ne_top)
      (Ideal.map_le_iff_le_comap.mp hM_le)).symm
  let algΩ : Algebra V_loc.ResidueField Ω := (IsLocalRing.ResidueField.lift g).toAlgebra
  let toL : V_loc.toSubring →+* L :=
    (Ideal.Quotient.mk M).comp (algebraMap V_loc.toSubring S_alg)
  have htoL_local : IsLocalHom toL := ⟨fun v hv_unit ↦ by
    by_contra hv_nonunit
    have hv_max : v ∈ V_loc.maximalIdeal :=
      (LocalSubring.mem_maximalIdeal_iff V_loc v).mpr hv_nonunit
    rw [← hcomap_M, Ideal.mem_comap] at hv_max
    exact not_isUnit_zero (Ideal.Quotient.eq_zero_iff_mem.mpr hv_max ▸ hv_unit)⟩
  let algL : Algebra V_loc.ResidueField L :=
    (@IsLocalRing.ResidueField.lift V_loc.toSubring L _ _ instFieldL toL htoL_local).toAlgebra
  have halg : @Algebra.IsAlgebraic V_loc.ResidueField L _ _ algL := by
    let _ := instFieldL; let _ := algL
    refine ⟨fun z ↦ ?_⟩
    let ybar : L := Ideal.Quotient.mk M ⟨y, subset_adjoin rfl⟩
    let ev : V_loc.ResidueField[X] →ₐ[V_loc.ResidueField] L := Polynomial.aeval ybar
    have hev_map : ∀ p : V_loc.toSubring[X],
        ev (p.map V_loc.residue) = Ideal.Quotient.mk M (aeval ⟨y, subset_adjoin rfl⟩ p) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => rw [Polynomial.map_add, map_add, map_add, map_add, ih₁, ih₂]
      | monomial n a =>
        rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, map_mul, map_pow]; congr 1
    have hev_surj : Function.Surjective ev := by
      intro w
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective w
      obtain ⟨p, hp⟩ := adjoin_eq_exists_aeval V_loc.toSubring y s
      have hs_eq : s = aeval ⟨y, subset_adjoin rfl⟩ p := by ext; simpa using hp.symm
      exact hs_eq ▸ ⟨p.map V_loc.residue, hev_map p⟩
    have hker_ne_bot : RingHom.ker ev.toRingHom ≠ ⊥ := by
      intro hbot
      let e_field : V_loc.ResidueField[X] ≃+* L :=
        RingEquiv.ofBijective ev.toRingHom
          ⟨(RingHom.injective_iff_ker_eq_bot _).mpr hbot, hev_surj⟩
      have hX_unit : IsUnit (e_field X) := Ne.isUnit fun h0 ↦
        X_ne_zero (e_field.injective (h0.trans (map_zero e_field).symm))
      obtain ⟨u, hu⟩ := hX_unit
      exact not_isUnit_X ⟨Units.map e_field.symm.toRingHom.toMonoidHom u,
        show e_field.symm (u : L) = X by rw [hu, e_field.symm_apply_apply]⟩
    obtain ⟨P_pol, hP_mem, hP_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
    have hybar_int : IsIntegral V_loc.ResidueField ybar :=
      (show IsAlgebraic V_loc.ResidueField ybar from ⟨P_pol, hP_ne0, hP_mem⟩).isIntegral
    obtain ⟨q, rfl⟩ := hev_surj z
    have hmem_adjoin : aeval ybar q ∈ Algebra.adjoin V_loc.ResidueField ({ybar} : Set L) :=
      aeval_mem_adjoin_singleton V_loc.ResidueField ybar
    have hint_adjoin : Algebra.IsIntegral V_loc.ResidueField
        (Algebra.adjoin V_loc.ResidueField ({ybar} : Set L)) :=
      Algebra.IsIntegral.adjoin (by simpa using hybar_int)
    exact ((Algebra.IsIntegral.isIntegral (R := V_loc.ResidueField)
      (⟨ev q, hmem_adjoin⟩ : Algebra.adjoin V_loc.ResidueField ({ybar} : Set L))).map
      (Algebra.adjoin V_loc.ResidueField ({ybar} : Set L)).val).isAlgebraic
  let _ := instFieldL; let _ := algL; let _ := algΩ
  have _ : Algebra.IsAlgebraic V_loc.ResidueField L := halg
  let liftL : L →ₐ[V_loc.ResidueField] Ω :=
    IsAlgClosed.lift (R := V_loc.ResidueField) (S := L) (M := Ω)
  refine ⟨liftL.toRingHom.comp (Ideal.Quotient.mk M), RingHom.ext fun v ↦ ?_⟩
  change liftL (algebraMap V_loc.ResidueField L (V_loc.residue v)) = g v
  rw [liftL.commutes]; rfl

/-- Chevalley's local homomorphism extension theorem: given a local subring `A` of a field `K`
and a local ring homomorphism `f : A.toSubring →+* Ω` into an algebraically closed field `Ω`,
there exist a valuation subring `V` of `K` dominating `A` and a local ring homomorphism
`g : V.toSubring →+* Ω` extending `f`. -/
theorem exists_valuationSubring_extension_of_isAlgClosed [IsAlgClosed Ω]
    (A : LocalSubring K) (f : A.toSubring →+* Ω) [IsLocalHom f] :
    ∃ (V : ValuationSubring K) (hAV : A ≤ V.toLocalSubring) (g : V.toSubring →+* Ω),
      IsLocalHom g ∧ g.comp (Subring.inclusion hAV.1) = f := by
  obtain ⟨V_sub, hAV_sub, g, hg_ext, hmax⟩ := exists_maximal_ringHom_extension A.toSubring f
  let P : Ideal V_sub := RingHom.ker g
  have : P.IsPrime := RingHom.ker_isPrime g
  let locMap : Localization.AtPrime P →+* Ω :=
    IsLocalization.lift (M := P.primeCompl) (g := g) (fun u ↦ Ne.isUnit u.2)
  let eLoc := LocalSubring.ofPrimeEquiv V_sub P
  let g' : (LocalSubring.ofPrime V_sub P).toSubring →+* Ω := locMap.comp eLoc.symm.toRingHom
  have hg'_comp : g'.comp (Subring.inclusion (LocalSubring.le_ofPrime V_sub P)) = g :=
      RingHom.ext fun x ↦ by
    change locMap (eLoc.symm (algebraMap V_sub (LocalSubring.ofPrime V_sub P).toSubring x)) = g x
    rw [eLoc.symm.commutes x, IsLocalization.lift_eq]
  have hV_eq_ofPrime : (LocalSubring.ofPrime V_sub P).toSubring = V_sub :=
    hmax (LocalSubring.ofPrime V_sub P).toSubring (LocalSubring.le_ofPrime V_sub P) g' hg'_comp
  have hV_local : IsLocalRing V_sub := hV_eq_ofPrime ▸ (LocalSubring.ofPrime V_sub P).isLocalRing
  let V_loc : LocalSubring K := { toSubring := V_sub, isLocalRing := hV_local }
  have hg_local : IsLocalHom g := by
    refine ⟨fun v hv_unit ↦ ?_⟩
    have hv_not_ker : v ∉ P := fun hv_ker ↦
      not_isUnit_zero (RingHom.mem_ker.mp hv_ker ▸ hv_unit)
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp
      (IsLocalization.map_units (LocalSubring.ofPrime V_sub P).toSubring
        (⟨v, hv_not_ker⟩ : P.primeCompl))
    exact isUnit_iff_exists_inv.mpr
      ⟨⟨w.1, (SetLike.ext_iff.mp hV_eq_ofPrime w.1).mp w.2⟩, Subtype.ext congr(($hw).1)⟩
  have hAV_dom : A ≤ V_loc := by
    refine ⟨hAV_sub, ⟨fun a ha_unit ↦ ?_⟩⟩
    have hfa_unit : IsUnit (f a) := by rw [← hg_ext]; exact ha_unit.map g
    exact IsLocalHom.map_nonunit a hfa_unit
  have hex_ext : ∀ y : K,
      V_loc.maximalIdeal.map (algebraMap V_loc.toSubring
        (Algebra.adjoin V_loc.toSubring ({y} : Set K))) ≠ ⊤ → y ∈ V_sub := by
    intro y hy_ne_top
    obtain ⟨φ_y, hφ_y_ext⟩ :=
      @exists_ringHom_adjoin_of_map_maximalIdeal_ne_top K Ω _ _ _ V_loc g hg_local y hy_ne_top
    have hS_eq : (Algebra.adjoin V_loc.toSubring ({y} : Set K)).toSubring = V_sub :=
      hmax _ (fun v hv ↦ (Algebra.adjoin V_loc.toSubring ({y} : Set K)).algebraMap_mem ⟨v, hv⟩)
        φ_y hφ_y_ext
    exact hS_eq ▸ subset_adjoin rfl
  have hval : ∀ x : K, x ∈ V_sub ∨ x⁻¹ ∈ V_sub := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inl V_sub.zero_mem
    · exact (map_maximalIdeal_adjoin_ne_top_or_inv V_loc hx0).imp (hex_ext x) (hex_ext x⁻¹)
  let V : ValuationSubring K := ValuationSubring.ofSubring V_sub hval
  have hV_toLocal : V.toLocalSubring = V_loc := LocalSubring.ext rfl
  exact ⟨V, hV_toLocal ▸ hAV_dom, g, hg_local, hg_ext⟩

end ChevalleyExtension

/-! ### 3. Algebraic-closure sharpness and concrete domination witnesses on `ℚ(√2)` -/

section SharpnessAndWitnesses

private lemma rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro h
  have hmul : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq, div_pow, div_eq_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr q.pos.ne'))] at h
    exact h
  have hint : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hmul
  have hp2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
  obtain ⟨k, hk⟩ : (2 : ℤ) ∣ q.num := hp2.dvd_of_dvd_pow ⟨(q.den : ℤ) ^ 2, hint⟩
  have hden2 : (q.den : ℤ) ^ 2 = 2 * k ^ 2 := by
    have h4 : 2 * (q.den : ℤ) ^ 2 = 2 * (2 * k ^ 2) := by
      calc 2 * (q.den : ℤ) ^ 2 = q.num ^ 2 := hint.symm
        _ = 2 * (2 * k ^ 2) := by rw [hk]; ring
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h4
  have hdvd_den : (2 : ℤ) ∣ (q.den : ℤ) := hp2.dvd_of_dvd_pow ⟨k ^ 2, hden2⟩
  have hdvd_gcd : (2 : ℕ) ∣ q.num.natAbs.gcd q.den :=
    Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ⟨k, hk⟩) (Int.ofNat_dvd.mp hdvd_den)
  rw [q.reduced] at hdvd_gcd
  omega

private lemma irreducible_X_sq_sub_two_rat : Irreducible (X ^ 2 - 2 : ℚ[X]) := by
  have hdeg : (X ^ 2 - 2 : ℚ[X]).natDegree = 2 := by
    rw [show (2 : ℚ[X]) = C 2 from rfl, natDegree_X_pow_sub_C]
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun q hroot ↦ ?_
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_ofNat] at hroot
  exact rat_sq_ne_two q (sub_eq_zero.mp hroot)

/-- `Fact` instance equipping `AdjoinRoot (X ^ 2 - 2 : ℚ[X])` with its canonical `Field`
structure. -/
scoped instance instFactIrreducibleXSqSubTwoRat : Fact (Irreducible (X ^ 2 - 2 : ℚ[X])) :=
  ⟨irreducible_X_sq_sub_two_rat⟩

/-- `AdjoinRoot (X ^ 2 - 2 : ℚ[X])` has characteristic zero. -/
scoped instance instCharZeroAdjoinRootSqrtTwo : CharZero (AdjoinRoot (X ^ 2 - 2 : ℚ[X])) :=
  ((AdjoinRoot.of (X ^ 2 - 2 : ℚ[X])).charZero_iff (RingHom.injective _)).mp inferInstance

/-- The ideal `(5)` in `ℤ` is prime. -/
scoped instance instIsPrimeSpanFiveIntDomination : (Ideal.span {(5 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by decide)).mpr (Int.prime_iff_natAbs_prime.mpr (by decide))

/-- `5` is prime as a `Fact`, equipping `ZMod 5` with its `Field` structure. -/
local instance instFactPrimeFiveDomination : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The canonical ring embedding `ℤ_(5) →+* ℚ(√2)`. -/
noncomputable def zLocFiveToAdjoinRootSqrtTwo :
    Localization.AtPrime (Ideal.span {(5 : ℤ)}) →+* AdjoinRoot (X ^ 2 - 2 : ℚ[X]) :=
  IsLocalization.lift (M := (Ideal.span {(5 : ℤ)}).primeCompl)
    (g := Int.castRingHom (AdjoinRoot (X ^ 2 - 2 : ℚ[X])))
    (fun u ↦ by
      have hu0 : (u.1 : ℤ) ≠ 0 := fun h0 ↦ u.2 (h0 ▸ (Ideal.span {(5 : ℤ)}).zero_mem)
      have hcast0 : ((u.1 : ℤ) : AdjoinRoot (X ^ 2 - 2 : ℚ[X])) ≠ 0 :=
        Int.cast_ne_zero.mpr hu0
      exact hcast0.isUnit)

/-- On an integer `n : ℤ`, `zLocFiveToAdjoinRootSqrtTwo` evaluates to the integer cast in
`AdjoinRoot (X ^ 2 - 2 : ℚ[X])`. -/
lemma zLocFiveToAdjoinRootSqrtTwo_algebraMap (n : ℤ) :
    zLocFiveToAdjoinRootSqrtTwo (algebraMap ℤ (Localization.AtPrime (Ideal.span {(5 : ℤ)})) n) =
      (n : AdjoinRoot (X ^ 2 - 2 : ℚ[X])) :=
  IsLocalization.lift_eq _ n

/-- The canonical ring homomorphism `zLocFiveToAdjoinRootSqrtTwo` is injective. -/
lemma zLocFiveToAdjoinRootSqrtTwo_injective :
    Function.Injective zLocFiveToAdjoinRootSqrtTwo :=
  (RingHom.injective_iff_ker_eq_bot _).mpr <| by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx.symm ▸ map_zero _⟩
    obtain ⟨⟨a, u⟩, heq⟩ := IsLocalization.surj (Ideal.span {(5 : ℤ)}).primeCompl x
    have hmul : zLocFiveToAdjoinRootSqrtTwo x *
        zLocFiveToAdjoinRootSqrtTwo (algebraMap ℤ _ u.1) =
        zLocFiveToAdjoinRootSqrtTwo (algebraMap ℤ _ a) := by rw [← map_mul, heq]
    rw [hx, zero_mul, zLocFiveToAdjoinRootSqrtTwo_algebraMap] at hmul
    have ha0 : a = 0 := Int.cast_eq_zero.mp hmul.symm
    rw [ha0, map_zero] at heq
    exact (IsLocalization.map_units
      (Localization.AtPrime (Ideal.span {(5 : ℤ)})) u).mul_left_eq_zero.mp heq

/-- The local subring of `ℚ(√2) = AdjoinRoot (X ^ 2 - 2 : ℚ[X])` given by the image of `ℤ_(5)`. -/
@[expose]
noncomputable def zLocFiveSubring : LocalSubring (AdjoinRoot (X ^ 2 - 2 : ℚ[X])) :=
  LocalSubring.range zLocFiveToAdjoinRootSqrtTwo

/-- Definitional unfolding of `LocalSubring.zLocFiveSubring`. -/
lemma zLocFiveSubring_def :
    zLocFiveSubring = LocalSubring.range zLocFiveToAdjoinRootSqrtTwo := rfl

/-- The underlying subring of `zLocFiveSubring` is `zLocFiveToAdjoinRootSqrtTwo.range`. -/
lemma toSubring_zLocFiveSubring :
    zLocFiveSubring.toSubring = zLocFiveToAdjoinRootSqrtTwo.range := rfl

/-- Membership in `zLocFiveSubring.toSubring` agrees with membership in
`zLocFiveToAdjoinRootSqrtTwo.range`. -/
@[simp, grind =]
lemma mem_toSubring_zLocFiveSubring_iff (x : AdjoinRoot (X ^ 2 - 2 : ℚ[X])) :
    x ∈ zLocFiveSubring.toSubring ↔ x ∈ zLocFiveToAdjoinRootSqrtTwo.range := Iff.rfl

/-- Ring equivalence between `ℤ_(5)` and `zLocFiveSubring.toSubring`. -/
@[expose]
noncomputable def zLocFiveSubringEquiv :
    Localization.AtPrime (Ideal.span {(5 : ℤ)}) ≃+* zLocFiveSubring.toSubring :=
  RingEquiv.ofBijective zLocFiveToAdjoinRootSqrtTwo.rangeRestrict
    ⟨fun _ _ hxy ↦ zLocFiveToAdjoinRootSqrtTwo_injective congr(($hxy).1),
     zLocFiveToAdjoinRootSqrtTwo.rangeRestrict_surjective⟩

/-- Coercing `zLocFiveSubringEquiv x` to `AdjoinRoot (X ^ 2 - 2 : ℚ[X])` agrees with
`zLocFiveToAdjoinRootSqrtTwo x`. -/
@[simp]
lemma coe_zLocFiveSubringEquiv_apply (x : Localization.AtPrime (Ideal.span {(5 : ℤ)})) :
    (zLocFiveSubringEquiv x : AdjoinRoot (X ^ 2 - 2 : ℚ[X])) =
      zLocFiveToAdjoinRootSqrtTwo x := rfl

/-- The canonical residue ring homomorphism `ℤ_(5) →+* ZMod 5`. -/
noncomputable def zLocFiveToZModFive :
    Localization.AtPrime (Ideal.span {(5 : ℤ)}) →+* ZMod 5 :=
  IsLocalization.lift (M := (Ideal.span {(5 : ℤ)}).primeCompl)
    (g := Int.castRingHom (ZMod 5))
    (fun u ↦ by
      have hu_not_mem : u.1 ∉ Ideal.span {(5 : ℤ)} := u.2
      rw [Ideal.mem_span_singleton] at hu_not_mem
      have hcast0 : ((u.1 : ℤ) : ZMod 5) ≠ 0 := fun h0 ↦
        hu_not_mem ((ZMod.intCast_zmod_eq_zero_iff_dvd u.1 5).mp h0)
      exact hcast0.isUnit)

/-- On an integer `n : ℤ`, `zLocFiveToZModFive` evaluates to `(n : ZMod 5)`. -/
lemma zLocFiveToZModFive_algebraMap (n : ℤ) :
    zLocFiveToZModFive (algebraMap ℤ (Localization.AtPrime (Ideal.span {(5 : ℤ)})) n) =
      (n : ZMod 5) :=
  IsLocalization.lift_eq _ n

/-- The canonical surjective local residue projection `zLocFiveSubring.toSubring →+* ZMod 5`. -/
@[expose]
noncomputable def zLocFiveSubringResidue : zLocFiveSubring.toSubring →+* ZMod 5 :=
  zLocFiveToZModFive.comp zLocFiveSubringEquiv.symm.toRingHom

/-- Definitional unfolding of `LocalSubring.zLocFiveSubringResidue`. -/
lemma zLocFiveSubringResidue_def :
    zLocFiveSubringResidue = zLocFiveToZModFive.comp zLocFiveSubringEquiv.symm.toRingHom := rfl

/-- Evaluating `zLocFiveSubringResidue` on `zLocFiveSubringEquiv x` yields
`zLocFiveToZModFive x`. -/
@[simp, grind =]
lemma zLocFiveSubringResidue_apply_equiv (x : Localization.AtPrime (Ideal.span {(5 : ℤ)})) :
    zLocFiveSubringResidue (zLocFiveSubringEquiv x) = zLocFiveToZModFive x := by
  rw [zLocFiveSubringResidue_def, RingHom.comp_apply]
  change zLocFiveToZModFive (zLocFiveSubringEquiv.symm (zLocFiveSubringEquiv x)) = _
  rw [zLocFiveSubringEquiv.symm_apply_apply]

/-- Surjectivity of `zLocFiveSubringResidue : zLocFiveSubring.toSubring →+* ZMod 5`. -/
theorem zLocFiveSubringResidue_surjective :
    Function.Surjective zLocFiveSubringResidue :=
  ZMod.ringHom_surjective zLocFiveSubringResidue

/-- Locality of `zLocFiveSubringResidue : zLocFiveSubring.toSubring →+* ZMod 5`. -/
instance instIsLocalHomZLocFiveSubringResidue : IsLocalHom zLocFiveSubringResidue :=
  zLocFiveSubringResidue_surjective.isLocalHom

private lemma root_sq_eq_two :
    (AdjoinRoot.root (X ^ 2 - 2 : ℚ[X])) ^ 2 = 2 := by
  have heval := AdjoinRoot.eval₂_root (X ^ 2 - 2 : ℚ[X])
  simp only [eval₂_sub, eval₂_X_pow, eval₂_ofNat] at heval
  exact sub_eq_zero.mp heval

private lemma root_mem_valuationSubring
    (V : ValuationSubring (AdjoinRoot (X ^ 2 - 2 : ℚ[X]))) :
    AdjoinRoot.root (X ^ 2 - 2 : ℚ[X]) ∈ V.toSubring := by
  have hint : IsIntegral V.toSubring (AdjoinRoot.root (X ^ 2 - 2 : ℚ[X])) := by
    refine ⟨X ^ 2 - 2, ?_, by simp [root_sq_eq_two]⟩
    have h2 : (2 : V.toSubring[X]) = C 2 := rfl
    rw [h2]
    exact monic_X_pow_sub_C 2 (by norm_num)
  exact LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring hint

private lemma root_notMem_zLocFiveSubring :
    AdjoinRoot.root (X ^ 2 - 2 : ℚ[X]) ∉ zLocFiveSubring.toSubring := by
  rintro ⟨x, hx⟩
  obtain ⟨⟨a, u⟩, heq⟩ := IsLocalization.surj (Ideal.span {(5 : ℤ)}).primeCompl x
  have hu0 : (u.1 : ℤ) ≠ 0 := fun h0 ↦ u.2 (h0 ▸ (Ideal.span {(5 : ℤ)}).zero_mem)
  have hmul : zLocFiveToAdjoinRootSqrtTwo x * (u.1 : AdjoinRoot (X ^ 2 - 2 : ℚ[X])) =
      (a : AdjoinRoot (X ^ 2 - 2 : ℚ[X])) := by
    have h1 := congrArg zLocFiveToAdjoinRootSqrtTwo heq
    rwa [map_mul, zLocFiveToAdjoinRootSqrtTwo_algebraMap,
      zLocFiveToAdjoinRootSqrtTwo_algebraMap] at h1
  rw [hx] at hmul
  have hmul_sq : (2 : AdjoinRoot (X ^ 2 - 2 : ℚ[X])) *
      (u.1 : AdjoinRoot (X ^ 2 - 2 : ℚ[X])) ^ 2 =
      (a : AdjoinRoot (X ^ 2 - 2 : ℚ[X])) ^ 2 := by
    calc (2 : AdjoinRoot (X ^ 2 - 2 : ℚ[X])) * (u.1 : AdjoinRoot (X ^ 2 - 2 : ℚ[X])) ^ 2
      _ = (AdjoinRoot.root (X ^ 2 - 2 : ℚ[X]) *
            (u.1 : AdjoinRoot (X ^ 2 - 2 : ℚ[X]))) ^ 2 := by rw [mul_pow, root_sq_eq_two]
      _ = (a : AdjoinRoot (X ^ 2 - 2 : ℚ[X])) ^ 2 := by rw [hmul]
  have hint_eq : (2 * u.1 ^ 2 : ℤ) = a ^ 2 := by exact_mod_cast hmul_sq
  have hrat_eq : ((a : ℚ) / (u.1 : ℚ)) ^ 2 = 2 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (Int.cast_ne_zero.mpr hu0))]
    exact_mod_cast hint_eq.symm
  exact rat_sq_ne_two ((a : ℚ) / (u.1 : ℚ)) hrat_eq

/-- Algebraic-closure sharpness for Chevalley's extension theorem: although
`zLocFiveSubringResidue : zLocFiveSubring.toSubring →+* ZMod 5` is a surjective local homomorphism
into the field `ZMod 5`, no valuation subring `V` of `ℚ(√2)` dominating `zLocFiveSubring` admits
any unital ring homomorphism `V.toSubring →+* ZMod 5`. -/
theorem not_exists_valuationSubring_hom_zmod_five :
    ¬ ∃ (V : ValuationSubring (AdjoinRoot (X ^ 2 - 2 : ℚ[X]))),
        zLocFiveSubring ≤ V.toLocalSubring ∧ Nonempty (V.toSubring →+* ZMod 5) := by
  rintro ⟨V, -, ⟨g⟩⟩
  let α : AdjoinRoot (X ^ 2 - 2 : ℚ[X]) := AdjoinRoot.root (X ^ 2 - 2 : ℚ[X])
  have hα_mem : α ∈ V.toSubring := root_mem_valuationSubring V
  have hg_sq : (g ⟨α, hα_mem⟩) ^ 2 = 2 := by
    rw [← map_pow, show (⟨α, hα_mem⟩ : V.toSubring) ^ 2 = 2 from Subtype.ext root_sq_eq_two,
      map_ofNat]
  revert hg_sq; generalize g ⟨α, hα_mem⟩ = z; revert z; decide

/-- Positive strict domination witness: `zLocFiveSubring` is strictly dominated in `ℚ(√2)` by a
valuation subring `V`. -/
theorem exists_lt_valuationSubring_zLocFiveSubring :
    ∃ V : ValuationSubring (AdjoinRoot (X ^ 2 - 2 : ℚ[X])),
      zLocFiveSubring < V.toLocalSubring := by
  obtain ⟨V, hle⟩ := zLocFiveSubring.exists_le_valuationSubring
  refine ⟨V, lt_of_le_of_ne hle fun heq ↦ root_notMem_zLocFiveSubring ?_⟩
  rw [congr(($heq).toSubring)]
  exact root_mem_valuationSubring V

/-- Negative domination witness: `zLocFiveSubring` is contained as a subring in the ambient field
`⊤`, yet is not dominated by `LocalSubring.mk ⊤`. -/
theorem toSubring_le_top_and_not_le_top_zLocFiveSubring :
    zLocFiveSubring.toSubring ≤ (LocalSubring.mk ⊤).toSubring ∧
      ¬ zLocFiveSubring ≤ LocalSubring.mk ⊤ := by
  refine ⟨le_top, fun ⟨_, hloc⟩ ↦ ?_⟩
  let five_loc : Localization.AtPrime (Ideal.span {(5 : ℤ)}) :=
    algebraMap ℤ (Localization.AtPrime (Ideal.span {(5 : ℤ)})) 5
  let five_elem : zLocFiveSubring.toSubring := zLocFiveSubringEquiv five_loc
  have hfive_val : (five_elem : AdjoinRoot (X ^ 2 - 2 : ℚ[X])) = 5 := by
    rw [coe_zLocFiveSubringEquiv_apply, zLocFiveToAdjoinRootSqrtTwo_algebraMap]
    rfl
  have hunit_top :
      IsUnit (Subring.inclusion (le_top : zLocFiveSubring.toSubring ≤ ⊤) five_elem) := by
    rw [isUnit_iff_exists_inv]
    refine ⟨⟨(5 : AdjoinRoot (X ^ 2 - 2 : ℚ[X]))⁻¹, trivial⟩, ?_⟩
    ext
    change (five_elem : AdjoinRoot (X ^ 2 - 2 : ℚ[X])) * 5⁻¹ = 1
    rw [hfive_val]
    exact mul_inv_cancel₀ (by norm_num)
  have hunit_zmod : IsUnit (zLocFiveSubringResidue five_elem) :=
    (hloc.map_nonunit five_elem hunit_top).map zLocFiveSubringResidue
  have hzero_zmod : zLocFiveSubringResidue five_elem = 0 := by
    rw [zLocFiveSubringResidue_apply_equiv, zLocFiveToZModFive_algebraMap]
    decide
  exact not_isUnit_zero (hzero_zmod ▸ hunit_zmod)

end SharpnessAndWitnesses

end PaperLib.LocalSubring
