/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.ZMod.Basic
import PaperLib.Computability.QueryComplexity.CompressedOracleFiltration
import PaperLib.Computability.QueryComplexity.CompressedOracleStep

/-!
# Quantum Multi-Collision Query Complexity Bounds

This module proves the Hamoudi–Magniez quantum multi-collision upper bound in
`namespace PaperLib.Computability.QueryComplexity` using Zhandry's compressed-oracle filtration from
`PaperLib.Computability.QueryComplexity.CompressedOracleFiltration`, unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): any `T`-query quantum group-addition
algorithm over a uniformly random function `f : ι → Y` (`1 ≤ K`, `8 K ≤ |Y|`) outputs `K` pairwise
disjoint collisions of `f` with probability at most `(10^10 T^3 / (K^2 |Y|))^{K / 2} + 2^{-K}`.

## Main definitions

* `PaperLib.Computability.QueryComplexity.IsDisjointCollisions`: predicate that `K` pairs in
  `ι × ι` form `K` pairwise disjoint collisions of `f : ι → Y`.
* `PaperLib.Computability.QueryComplexity.disjointCollisionsSuccessProb`: expected probability over
  uniform `f : ι → Y` that a `T`-query group-addition algorithm outputs `K` disjoint collisions.

## Main results

* `PaperLib.Computability.QueryComplexity.isDisjointCollisions_iff_injective`: characterization of
  `K` disjoint collisions via injectivity of the `2 K`-endpoint map `Fin K × Bool → ι`.
* `PaperLib.Computability.QueryComplexity.disjointCollisionsSuccessProb_nonneg`,
  `PaperLib.Computability.QueryComplexity.disjointCollisionsSuccessProb_le_one`: basic probability
  bounds `[0, 1]`.
* `PaperLib.Computability.QueryComplexity.disjointCollisionsSuccessProb_le`: unconditional
  `(10^10 T^3 / (K^2 |Y|))^{K / 2} + 2^{-K}` upper bound for finding `K` disjoint collisions in `T`
  quantum queries.

## References

* M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum Indifferentiability*
  (2019), Advances in Cryptology – CRYPTO 2019, Lecture Notes in Computer Science 11693, 239–268,
  doi:10.1007/978-3-030-26951-7_9.
* Y. Hamoudi and F. Magniez, *Quantum Time-Space Tradeoff for Finding Multiple Collisions* (2023),
  ACM Transactions on Computation Theory 15(1–2), Article 4, 1–22, doi:10.1145/3589985.

## Tags

quantum query complexity, multi-collisions, compressed oracle, random function
-/

public section

open Finset Cslib.Quantum

namespace PaperLib.Computability.QueryComplexity

/-- A `K`-tuple of pairs `pairs : Fin K → ι × ι` forms **`K` disjoint collisions** of `f : ι → Y` if
every pair `(x_j, x'_j)` satisfies `x_j ≠ x'_j` and `f x_j = f x'_j`, and the two-element sets
`{x_j, x'_j}` are pairwise disjoint across `j : Fin K`. -/
@[expose]
def IsDisjointCollisions {ι Y : Type*} {K : ℕ} (f : ι → Y) (pairs : Fin K → ι × ι) : Prop :=
  (∀ j : Fin K, (pairs j).1 ≠ (pairs j).2 ∧ f (pairs j).1 = f (pairs j).2) ∧
    Pairwise fun j₁ j₂ : Fin K =>
      Disjoint ({(pairs j₁).1, (pairs j₁).2} : Set ι) {(pairs j₂).1, (pairs j₂).2}

/-- Characterization of `IsDisjointCollisions` via injectivity of the `2 K`-endpoint map
`Fin K × Bool → ι`. -/
theorem isDisjointCollisions_iff_injective {ι Y : Type*} {K : ℕ} (f : ι → Y)
    (pairs : Fin K → ι × ι) :
    IsDisjointCollisions f pairs ↔
      Function.Injective
          (fun jb : Fin K × Bool => if jb.2 then (pairs jb.1).2 else (pairs jb.1).1) ∧
        ∀ j : Fin K, f (pairs j).1 = f (pairs j).2 := by
  refine ⟨fun ⟨hcol, hdisj⟩ => ⟨fun ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ heq => ?_, fun j => (hcol j).2⟩,
    fun ⟨hinj, hfeq⟩ => ⟨fun j => ⟨?_, hfeq j⟩, fun j₁ j₂ hj => ?_⟩⟩
  · by_cases hj : j₁ = j₂
    · subst hj
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd heq (hcol j₁).1
      · exact absurd heq.symm (hcol j₁).1
      · rfl
    · exfalso
      have hm₁ : (if b₁ then (pairs j₁).2 else (pairs j₁).1) ∈
          ({(pairs j₁).1, (pairs j₁).2} : Set ι) := by cases b₁ <;> simp
      have hm₂ : (if b₂ then (pairs j₂).2 else (pairs j₂).1) ∈
          ({(pairs j₂).1, (pairs j₂).2} : Set ι) := by cases b₂ <;> simp
      dsimp only at heq
      rw [heq] at hm₁
      exact Set.disjoint_left.mp (hdisj hj) hm₁ hm₂
  · intro hsame
    have := hinj (a₁ := (j, false)) (a₂ := (j, true)) (by simpa using hsame)
    simp at this
  · dsimp only
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hb₁ : ∃ b₁ : Bool, (if b₁ then (pairs j₁).2 else (pairs j₁).1) = x := by
      rcases Set.mem_insert_iff.mp hx₁ with rfl | hx₁'
      · exact ⟨false, rfl⟩
      · rw [Set.mem_singleton_iff.mp hx₁']
        exact ⟨true, rfl⟩
    have hb₂ : ∃ b₂ : Bool, (if b₂ then (pairs j₂).2 else (pairs j₂).1) = x := by
      rcases Set.mem_insert_iff.mp hx₂ with rfl | hx₂'
      · exact ⟨false, rfl⟩
      · rw [Set.mem_singleton_iff.mp hx₂']
        exact ⟨true, rfl⟩
    obtain ⟨b₁, hb₁⟩ := hb₁
    obtain ⟨b₂, hb₂⟩ := hb₂
    have heq := hinj (a₁ := (j₁, b₁)) (a₂ := (j₂, b₂)) (hb₁.trans hb₂.symm)
    exact hj (Prod.mk.inj heq).1

/-- Expected probability over a uniformly random function `f : ι → Y` that a `T`-query
group-addition value-query algorithm `(U, ψ₀)` followed by computational-basis readout
`out : (ι × Y × W) → Fin K → ι × ι` outputs `K` disjoint collisions of `f`. -/
@[expose]
noncomputable def disjointCollisionsSuccessProb {ι Y W : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Y] [AddGroup Y] [Fintype W] {K : ℕ}
    (U : ℕ → ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W)
    (ψ₀ : ValueState ι Y W) (out : (ι × Y × W) → Fin K → ι × ι) (T : ℕ) : ℝ :=
  (Fintype.card (ι → Y) : ℝ)⁻¹ *
    ∑ f : ι → Y,
      measureProb (runValue addStep U ψ₀ f T)
        (univ.filter fun o => by classical exact decide (IsDisjointCollisions f (out o)) = true)

/-- The disjoint-collision success probability is nonnegative. -/
theorem disjointCollisionsSuccessProb_nonneg {ι Y W : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Y] [AddGroup Y] [Fintype W] {K : ℕ}
    (U : ℕ → ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W)
    (ψ₀ : ValueState ι Y W) (out : (ι × Y × W) → Fin K → ι × ι) (T : ℕ) :
    0 ≤ disjointCollisionsSuccessProb U ψ₀ out T := by
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => measureProb_nonneg _ _)

/-- Pointwise upper bound on per-function collision-finding probabilities implies the corresponding
bound on `disjointCollisionsSuccessProb`. -/
theorem avg_le_disjointCollisionsSuccessProb {ι Y W : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Y] [AddGroup Y] [Fintype W] {K : ℕ}
    (U : ℕ → ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W)
    (ψ₀ : ValueState ι Y W) (out : (ι × Y × W) → Fin K → ι × ι) (T : ℕ)
    (p : (ι → Y) → ℝ)
    (hp : ∀ (f : ι → Y) [DecidablePred fun o => IsDisjointCollisions f (out o)],
      p f ≤ measureProb (runValue addStep U ψ₀ f T)
        (univ.filter fun o => IsDisjointCollisions f (out o))) :
    (Fintype.card (ι → Y) : ℝ)⁻¹ * (∑ f : ι → Y, p f) ≤
      disjointCollisionsSuccessProb U ψ₀ out T := by
  unfold disjointCollisionsSuccessProb
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine (@hp f fun _ => Classical.propDecidable _).trans_eq ?_
  congr 1

/-- For a unit initial state `ψ₀`, the disjoint-collision success probability is at most `1`. -/
theorem disjointCollisionsSuccessProb_le_one {ι Y W : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Y] [AddGroup Y] [Nonempty Y] [Fintype W] {K : ℕ}
    (U : ℕ → ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W)
    {ψ₀ : ValueState ι Y W} (hψ₀ : ‖ψ₀‖ = 1)
    (out : (ι × Y × W) → Fin K → ι × ι) (T : ℕ) :
    disjointCollisionsSuccessProb U ψ₀ out T ≤ 1 := by
  unfold disjointCollisionsSuccessProb
  have hcard_pos : (0 : ℝ) < Fintype.card (ι → Y) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm (f : ι → Y) :
      measureProb (runValue addStep U ψ₀ f T)
        (univ.filter fun o =>
          by classical exact decide (IsDisjointCollisions f (out o)) = true) ≤
      1 := by
    refine (measureProb_le_measureProb_univ _ _).trans_eq ?_
    rw [measureProb_univ, norm_runValue, hψ₀, one_pow]
  calc
    (Fintype.card (ι → Y) : ℝ)⁻¹ * ∑ f : ι → Y, _ ≤
        (Fintype.card (ι → Y) : ℝ)⁻¹ * ∑ _f : ι → Y, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => hterm f) (by positivity)
    _ = 1 := by
      rw [Finset.sum_const, card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard_pos.ne']

/-! ### Elementary binomial and zero-query helpers -/

private theorem two_pow_pred_le_factorial : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ Nat.factorial k
  | 0, hk => nomatch hk
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := two_pow_pred_le_factorial (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at ih
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub, pow_succ', Nat.factorial_succ]
    calc
      2 * 2 ^ k ≤ (k + 2) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (k + 2) * Nat.factorial (k + 1) := Nat.mul_le_mul_left _ ih

private theorem choose_mul_factorial_le_pow (n : ℕ) :
    ∀ k : ℕ, Nat.choose n k * Nat.factorial k ≤ n ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := choose_mul_factorial_le_pow n k
    rw [Nat.factorial_succ, ← mul_assoc, mul_comm (Nat.choose n (k + 1)) (k + 1)]
    have hch : (k + 1) * Nat.choose n (k + 1) = Nat.choose n k * (n - k) := by
      rw [mul_comm, Nat.choose_succ_right_eq]
    rw [hch, mul_right_comm, pow_succ]
    exact Nat.mul_le_mul ih (Nat.sub_le n k)

private theorem pow_self_le_three_pow_mul_factorial :
    ∀ ℓ : ℕ, (ℓ : ℝ) ^ ℓ ≤ (3 : ℝ) ^ ℓ * (Nat.factorial ℓ : ℝ)
  | 0 => by simp
  | 1 => by norm_num
  | ℓ + 1 => by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
    · norm_num
    have ih := pow_self_le_three_pow_mul_factorial ℓ
    have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ_pos
    have h1_inv : (1 + (ℓ : ℝ)⁻¹) ^ ℓ ≤ 3 := by
      rw [add_comm, add_pow]
      simp_rw [one_pow, mul_one]
      have hterm : ∀ k ∈ range (ℓ + 1),
          ((ℓ : ℝ)⁻¹) ^ k * (Nat.choose ℓ k : ℝ) ≤
            if k = 0 then 1 else (1 / 2 : ℝ) ^ (k - 1) := by
        intro k _
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp
        · simp only [hk_pos.ne', ↓reduceIte]
          have hcf : (Nat.choose ℓ k : ℝ) * (Nat.factorial k : ℝ) ≤ (ℓ : ℝ) ^ k := by
            exact_mod_cast choose_mul_factorial_le_pow ℓ k
          have hfac : (2 : ℝ) ^ (k - 1) ≤ (Nat.factorial k : ℝ) := by
            exact_mod_cast two_pow_pred_le_factorial k hk_pos
          calc
            ((ℓ : ℝ)⁻¹) ^ k * (Nat.choose ℓ k : ℝ) =
                ((Nat.choose ℓ k : ℝ) * (Nat.factorial k : ℝ)) /
                  ((ℓ : ℝ) ^ k * (Nat.factorial k : ℝ)) := by
              rw [inv_pow]; field_simp
            _ ≤ (ℓ : ℝ) ^ k / ((ℓ : ℝ) ^ k * (Nat.factorial k : ℝ)) := by gcongr
            _ = 1 / (Nat.factorial k : ℝ) := by field_simp
            _ ≤ 1 / (2 : ℝ) ^ (k - 1) :=
              one_div_le_one_div_of_le (by positivity) hfac
            _ = (1 / 2 : ℝ) ^ (k - 1) := by rw [one_div_pow]
      calc
        (∑ k ∈ range (ℓ + 1), ((ℓ : ℝ)⁻¹) ^ k * (Nat.choose ℓ k : ℝ)) ≤
            ∑ k ∈ range (ℓ + 1), if k = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (k - 1) :=
          Finset.sum_le_sum hterm
        _ = 1 + ∑ j ∈ range ℓ, (1 / 2 : ℝ) ^ j := by
          rw [Finset.sum_range_succ', add_comm]
          simp only [↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel]
        _ ≤ 3 := by
          have hgeom : (∑ j ∈ range ℓ, (1 / 2 : ℝ) ^ j) ≤ 2 := by
            have hid : (1 - (1 / 2 : ℝ)) * ∑ j ∈ range ℓ, (1 / 2 : ℝ) ^ j =
                1 - (1 / 2 : ℝ) ^ ℓ := by
              have := geom_sum_mul_neg (1 / 2 : ℝ) ℓ
              linarith
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ℓ := by positivity
            linarith
          linarith
    have hstep : ((ℓ + 1 : ℕ) : ℝ) ^ ℓ ≤ 3 * (ℓ : ℝ) ^ ℓ := by
      have hrew : ((ℓ + 1 : ℕ) : ℝ) = (ℓ : ℝ) * (1 + (ℓ : ℝ)⁻¹) := by
        push_cast; field_simp
      rw [hrew, mul_pow, mul_comm ((ℓ : ℝ) ^ ℓ)]
      exact mul_le_mul_of_nonneg_right h1_inv (by positivity)
    calc
      ((ℓ + 1 : ℕ) : ℝ) ^ (ℓ + 1) = ((ℓ + 1 : ℕ) : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ ℓ := pow_succ' _ ℓ
      _ ≤ ((ℓ + 1 : ℕ) : ℝ) * (3 * (ℓ : ℝ) ^ ℓ) :=
        mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ ≤ ((ℓ + 1 : ℕ) : ℝ) * (3 * ((3 : ℝ) ^ ℓ * (Nat.factorial ℓ : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (by norm_num)) (Nat.cast_nonneg _)
      _ = (3 : ℝ) ^ (ℓ + 1) * (Nat.factorial (ℓ + 1) : ℝ) := by
        rw [Nat.factorial_succ, pow_succ']
        push_cast
        ring

private theorem choose_le_three_mul_div_pow (m : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (Nat.choose m ℓ : ℝ) ≤ (3 * (m : ℝ) / (ℓ : ℝ)) ^ ℓ := by
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hcf : (Nat.choose m ℓ : ℝ) * (Nat.factorial ℓ : ℝ) ≤ (m : ℝ) ^ ℓ := by
    exact_mod_cast choose_mul_factorial_le_pow m ℓ
  have h3 := pow_self_le_three_pow_mul_factorial ℓ
  rw [div_pow, le_div_iff₀ (pow_pos hℓR ℓ)]
  calc
    (Nat.choose m ℓ : ℝ) * (ℓ : ℝ) ^ ℓ ≤
        (Nat.choose m ℓ : ℝ) * ((3 : ℝ) ^ ℓ * (Nat.factorial ℓ : ℝ)) :=
      mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = (3 : ℝ) ^ ℓ * ((Nat.choose m ℓ : ℝ) * (Nat.factorial ℓ : ℝ)) := by ring
    _ ≤ (3 : ℝ) ^ ℓ * (m : ℝ) ^ ℓ := mul_le_mul_of_nonneg_left hcf (by positivity)
    _ = (3 * (m : ℝ)) ^ ℓ := (mul_pow 3 (m : ℝ) ℓ).symm

private theorem zero_query_disjointCollisions_le {ι Y W : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Y] [AddGroup Y] [Nonempty Y] [Fintype W] {K : ℕ}
    (h8K : 8 * K ≤ Fintype.card Y)
    (U : ℕ → ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W)
    {ψ₀ : ValueState ι Y W} (hψ₀ : ‖ψ₀‖ = 1)
    (out : (ι × Y × W) → Fin K → ι × ι) :
    disjointCollisionsSuccessProb U ψ₀ out 0 ≤ ((2 : ℝ) ^ K)⁻¹ := by
  classical
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · simpa using disjointCollisionsSuccessProb_le_one U hψ₀ out 0
  unfold disjointCollisionsSuccessProb
  simp only [runValue]
  set φ := U 0 ψ₀
  have hφ : ‖φ‖ = 1 := by rw [← hψ₀]; exact (U 0).norm_map ψ₀
  have hswap : (∑ f : ι → Y, measureProb φ
      (univ.filter fun o => decide (IsDisjointCollisions f (out o)) = true)) =
      ∑ o : ι × Y × W, ‖φ.ofLp o‖ ^ 2 *
        ((univ.filter fun f : ι → Y => IsDisjointCollisions f (out o)).card : ℝ) := by
    simp only [measureProb, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    have : (∑ x : ι → Y,
        if (decide (IsDisjointCollisions x (out o)) = true) then ‖φ.ofLp o‖ ^ 2 else 0) =
        ∑ x : ι → Y, (if IsDisjointCollisions x (out o) then (1 : ℝ) else 0) * ‖φ.ofLp o‖ ^ 2 := by
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hf : IsDisjointCollisions f (out o) <;> simp [hf]
    rw [this, ← Finset.sum_mul, Finset.sum_boole, mul_comm]
  rw [hswap]
  have hcount (o : ι × Y × W) :
      ((univ.filter fun f : ι → Y => IsDisjointCollisions f (out o)).card : ℝ) ≤
        (Fintype.card (ι → Y) : ℝ) * ((2 : ℝ) ^ K)⁻¹ := by
    by_cases hinj : Function.Injective (fun jb : Fin K × Bool =>
        if jb.2 then (out o jb.1).2 else (out o jb.1).1)
    · let emb : (Fin K × Bool) ↪ ι :=
        ⟨fun jb => if jb.2 then (out o jb.1).2 else (out o jb.1).1, hinj⟩
      let S_img : Finset ι := univ.map emb
      let eqv : (ι → Y) ≃ ((Fin K → Y × Y) × ({i : ι // i ∉ S_img} → Y)) :=
        { toFun := fun f => (fun j => (f (out o j).1, f (out o j).2), fun i => f i.1)
          invFun := fun ⟨g, h⟩ x =>
            if hx : x ∈ S_img then
              let p := Classical.choose (Finset.mem_map.mp hx)
              if p.2 then (g p.1).2 else (g p.1).1
            else h ⟨x, hx⟩
          left_inv := fun f => by
            ext x
            by_cases hx : x ∈ S_img
            · simp only [hx, ↓reduceDIte]
              have hp := Classical.choose_spec (Finset.mem_map.mp hx)
              set p := Classical.choose (Finset.mem_map.mp hx)
              cases hp2 : p.2
              · have : x = (out o p.1).1 := by simpa [emb, hp2] using hp.2.symm
                simp [this]
              · have : x = (out o p.1).2 := by simpa [emb, hp2] using hp.2.symm
                simp [this]
            · simp [hx]
          right_inv := fun ⟨g, h⟩ => by
            ext1
            · refine funext fun j => Prod.ext ?_ ?_
              · have hm1 : (out o j).1 ∈ S_img :=
                  Finset.mem_map.mpr ⟨(j, false), Finset.mem_univ _, rfl⟩
                have hp1 : Classical.choose (Finset.mem_map.mp hm1) = (j, false) :=
                  emb.injective (show emb (Classical.choose (Finset.mem_map.mp hm1)) =
                    emb (j, false) from (Classical.choose_spec (Finset.mem_map.mp hm1)).2)
                dsimp only
                simp only [hm1, ↓reduceDIte]
                rw [hp1]
                rfl
              · have hm2 : (out o j).2 ∈ S_img :=
                  Finset.mem_map.mpr ⟨(j, true), Finset.mem_univ _, rfl⟩
                have hp2 : Classical.choose (Finset.mem_map.mp hm2) = (j, true) :=
                  emb.injective (show emb (Classical.choose (Finset.mem_map.mp hm2)) =
                    emb (j, true) from (Classical.choose_spec (Finset.mem_map.mp hm2)).2)
                dsimp only
                simp only [hm2, ↓reduceDIte]
                rw [hp2]
                rfl
            · ext ⟨x, hx⟩
              simp [hx] }
      have hcard_tot : Fintype.card (ι → Y) =
          (Fintype.card Y ^ K) *
            (Fintype.card Y ^ K * Fintype.card ({i : ι // i ∉ S_img} → Y)) := by
        rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_fun, Fintype.card_prod,
          Fintype.card_fin, mul_pow, mul_assoc]
      let inj_coll : ↥(univ.filter fun f : ι → Y => IsDisjointCollisions f (out o)) ↪
          (Fin K → Y) × ({i : ι // i ∉ S_img} → Y) :=
        { toFun := fun ⟨f, _⟩ => (fun j => f (out o j).1, fun i => f i.1)
          inj' := fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ h => by
            apply Subtype.ext
            apply eqv.injective
            obtain ⟨hg, hh⟩ := Prod.mk.inj h
            have hf₁' := ((isDisjointCollisions_iff_injective f₁ (out o)).mp
              (Finset.mem_filter.mp hf₁).2).2
            have hf₂' := ((isDisjointCollisions_iff_injective f₂ (out o)).mp
              (Finset.mem_filter.mp hf₂).2).2
            refine Prod.ext (funext fun j => ?_) hh
            have hj := congrFun hg j
            exact Prod.ext hj ((hf₁' j).symm.trans (hj.trans (hf₂' j))) }
      have hcard_coll : (univ.filter fun f : ι → Y => IsDisjointCollisions f (out o)).card ≤
          Fintype.card Y ^ K * Fintype.card ({i : ι // i ∉ S_img} → Y) := by
        have hle := Fintype.card_le_of_embedding inj_coll
        rwa [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun (α := Fin K),
          Fintype.card_fin] at hle
      have h2_le_N : (2 : ℝ) ^ K ≤ (Fintype.card Y : ℝ) ^ K := by
        refine pow_le_pow_left₀ (by norm_num) ?_ K
        have : 2 ≤ 8 * K := by omega
        exact_mod_cast (this.trans h8K)
      have hcollR : ((univ.filter fun f : ι → Y => IsDisjointCollisions f (out o)).card : ℝ) ≤
          (Fintype.card Y : ℝ) ^ K * (Fintype.card ({i : ι // i ∉ S_img} → Y) : ℝ) := by
        exact_mod_cast hcard_coll
      have htotR : (Fintype.card (ι → Y) : ℝ) =
          (Fintype.card Y : ℝ) ^ K *
            ((Fintype.card Y : ℝ) ^ K * (Fintype.card ({i : ι // i ∉ S_img} → Y) : ℝ)) := by
        exact_mod_cast hcard_tot
      rw [htotR, ← div_eq_mul_inv, le_div_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
      exact mul_le_mul h2_le_N hcollR (Nat.cast_nonneg _) (by positivity)
    · have hemp : (univ.filter fun f : ι → Y => IsDisjointCollisions f (out o)) = ∅ := by
        ext f
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro hf
        exact hinj ((isDisjointCollisions_iff_injective f (out o)).mp hf).1
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
  have hcard_pos : (0 : ℝ) < Fintype.card (ι → Y) := Nat.cast_pos.mpr Fintype.card_pos
  calc
    (Fintype.card (ι → Y) : ℝ)⁻¹ * ∑ o : ι × Y × W, ‖φ.ofLp o‖ ^ 2 * _ ≤
        (Fintype.card (ι → Y) : ℝ)⁻¹ *
          ∑ o : ι × Y × W, ‖φ.ofLp o‖ ^ 2 * ((Fintype.card (ι → Y) : ℝ) * ((2 : ℝ) ^ K)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hcount o) (sq_nonneg _))
        (by positivity)
    _ = (∑ o : ι × Y × W, ‖φ.ofLp o‖ ^ 2) * ((2 : ℝ) ^ K)⁻¹ := by
      rw [← Finset.sum_mul]
      linear_combination
        (∑ o : ι × Y × W, ‖φ.ofLp o‖ ^ 2) * ((2 : ℝ) ^ K)⁻¹ * inv_mul_cancel₀ hcard_pos.ne'
    _ = ((2 : ℝ) ^ K)⁻¹ := by
      rw [← EuclideanSpace.norm_sq_eq, hφ, one_pow, one_mul]

/-- **Quantum Multi-Collision Upper Bound** (Hamoudi and Magniez 2020): for any finite domain `ι`,
finite workspace `W`, nonempty finite additive group `Y` of size `N = Fintype.card Y` with
`1 ≤ K` and `8 * K ≤ N`, unit initial state `ψ₀`, and `T`-query group-addition algorithm `(U, ψ₀)`,
the probability of finding `K` disjoint collisions in a uniformly random function `f : ι → Y` is at
most `((10^10 : ℝ) * T^3 / (K^2 * N)) ^ (K / 2) + (2^K)⁻¹`. -/
theorem disjointCollisionsSuccessProb_le {ι Y W : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Y] [AddGroup Y] [Nonempty Y] [Fintype W] {K : ℕ}
    (hK : 1 ≤ K) (h8K : 8 * K ≤ Fintype.card Y)
    (U : ℕ → ValueState ι Y W →ₗᵢ[ℂ] ValueState ι Y W)
    {ψ₀ : ValueState ι Y W} (hψ₀ : ‖ψ₀‖ = 1)
    (out : (ι × Y × W) → Fin K → ι × ι) (T : ℕ) :
    disjointCollisionsSuccessProb U ψ₀ out T ≤
      ((10 ^ 10 : ℝ) * (T : ℝ) ^ 3 / ((K : ℝ) ^ 2 * (Fintype.card Y : ℝ))) ^ ((K : ℝ) / 2) +
        ((2 : ℝ) ^ K)⁻¹ := by
  classical
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · refine (zero_query_disjointCollisions_le h8K U hψ₀ out).trans ?_
    exact le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
  set N : ℝ := (Fintype.card Y : ℝ) with hN_def
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  set ratio : ℝ := (10 ^ 10 : ℝ) * (T : ℝ) ^ 3 / ((K : ℝ) ^ 2 * N)
  by_cases hrat_ge : 1 ≤ ratio
  · have h1 : (1 : ℝ) ≤ ratio ^ ((K : ℝ) / 2) := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hrat_ge (by positivity)
    exact (disjointCollisionsSuccessProb_le_one U hψ₀ out T).trans
      (h1.trans (le_add_of_nonneg_right (by positivity)))
  push Not at hrat_ge
  have hN_4096 : 4096 ≤ Fintype.card Y := by
    by_cases hK512 : 512 ≤ K
    · omega
    · push Not at hK512
      have hT1 : (1 : ℝ) ≤ (T : ℝ) ^ 3 := by
        have : (1 : ℝ) ≤ T := by exact_mod_cast hT_pos
        exact one_le_pow₀ this
      have hlt : (10 ^ 10 : ℝ) < (K : ℝ) ^ 2 * N := by
        have hdenom : 0 < (K : ℝ) ^ 2 * N := by positivity
        have h1 := (div_lt_one hdenom).mp hrat_ge
        nlinarith
      have hKsq : (K : ℝ) ^ 2 ≤ 512 ^ 2 := by
        have : (K : ℝ) ≤ 512 := by exact_mod_cast hK512.le
        exact pow_le_pow_left₀ (Nat.cast_nonneg K) this 2
      have hN_gt : (4096 : ℝ) ≤ N := by
        nlinarith [mul_le_mul_of_nonneg_right hKsq hN_pos.le]
      rw [hN_def] at hN_gt
      exact_mod_cast hN_gt
  have hN2 : 2 ≤ Fintype.card Y := by omega
  have hN4096R : (4096 : ℝ) ≤ N := by rw [hN_def]; exact_mod_cast hN_4096
  let univList : List ι := (univ : Finset ι).toList
  have hnd_univ : univList.Nodup := Finset.nodup_toList univ
  have hall_univ : ∀ x : ι, x ∈ univList := fun x => Finset.mem_toList.mpr (Finset.mem_univ x)
  have hlen_univ : univList.length = Fintype.card ι := Finset.length_toList univ
  set ΨT := runComp U ψ₀ T
  have huncomp : disjointCollisionsSuccessProb U ψ₀ out T =
      ∑ o : ι × Y × W,
        if Function.Injective (fun jb : Fin K × Bool =>
          if jb.2 then (out o jb.1).2 else (out o jb.1).1) then
          ∑ D : ι → Option Y,
            if ∀ j : Fin K, ∃ y : Y, D (out o j).1 = some y ∧ D (out o j).2 = some y then
              ‖(idProdWList univList ΨT).ofLp (o, D)‖ ^ 2
            else 0
        else 0 := by
    unfold disjointCollisionsSuccessProb
    have heq_f (f : ι → Y) (o : ι × Y × W) :
        ‖(idProdWList univList ΨT).ofLp (o, fun x => some (f x))‖ ^ 2 =
          (Fintype.card (ι → Y) : ℝ)⁻¹ * ‖(runValue addStep U ψ₀ f T).ofLp o‖ ^ 2 := by
      rw [idProdWList_uncompress_runComp U ψ₀ hnd_univ hall_univ T o (fun x => some (f x))]
      split_ifs with hD
      · have hget : (fun x => (some (f x)).get (hD x)) = f := rfl
        rw [hget, norm_mul, mul_pow, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← pow_mul, mul_comm _ 2,
          pow_mul, inv_pow, Real.sq_sqrt hN_pos.le, hlen_univ, inv_pow]
        simp [hN_def]
      · exact absurd (fun _ => rfl) hD
    have hD_only_some (o : ι × Y × W) :
        (∑ D : ι → Option Y,
          if ∀ j : Fin K, ∃ y : Y, D (out o j).1 = some y ∧ D (out o j).2 = some y then
            ‖(idProdWList univList ΨT).ofLp (o, D)‖ ^ 2
          else 0) =
        ∑ f : ι → Y,
          if ∀ j : Fin K, f (out o j).1 = f (out o j).2 then
            (Fintype.card (ι → Y) : ℝ)⁻¹ * ‖(runValue addStep U ψ₀ f T).ofLp o‖ ^ 2
          else 0 := by
      let embSome : (ι → Y) ↪ (ι → Option Y) :=
        ⟨fun f x => some (f x), fun _ _ h => funext fun x => Option.some.inj (congrFun h x)⟩
      rw [← Finset.sum_subset (Finset.subset_univ (univ.map embSome))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun f _ => ?_
        have hcond : (∀ j : Fin K, ∃ y : Y,
            some (f (out o j).1) = some y ∧ some (f (out o j).2) = some y) ↔
            ∀ j : Fin K, f (out o j).1 = f (out o j).2 := by
          refine forall_congr' fun j => ⟨fun ⟨y, h₁, h₂⟩ => ?_, fun h => ⟨f (out o j).1, rfl, ?_⟩⟩
          · exact (Option.some.inj h₁).trans (Option.some.inj h₂).symm
          · rw [h]
        have hemb : (embSome f : ι → Option Y) = fun x => some (f x) := rfl
        rw [hemb, heq_f f o]
        exact if_congr hcond rfl rfl
      · intro D _ hnot
        split_ifs with hcol
        · have hnot_some : ¬∀ x : ι, (D x).isSome := by
            intro hall
            exact hnot (Finset.mem_map.mpr
              ⟨fun x => (D x).get (hall x), Finset.mem_univ _,
                funext fun x => Option.some_get (hall x)⟩)
          rw [idProdWList_uncompress_runComp U ψ₀ hnd_univ hall_univ T o D]
          split_ifs
          rw [norm_zero, zero_pow two_ne_zero]
        · rfl
    simp_rw [hD_only_some]
    simp only [measureProb, Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases hinj : Function.Injective (fun jb : Fin K × Bool =>
        if jb.2 then (out o jb.1).2 else (out o jb.1).1)
    · simp only [hinj, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hiff : (decide (IsDisjointCollisions f (out o)) = true) ↔
          ∀ j : Fin K, f (out o j).1 = f (out o j).2 := by
        rw [decide_eq_true_iff, isDisjointCollisions_iff_injective]
        exact ⟨fun h => h.2, fun h => ⟨hinj, h⟩⟩
      split_ifs with hd hf hf
      · rfl
      · exact absurd (hiff.mp hd) hf
      · exact absurd (hiff.mpr hf) hd
      · exact mul_zero _
    · simp only [hinj, ↓reduceIte]
      rw [mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun f _ => ite_eq_right_iff.mpr fun h => ?_
      rw [decide_eq_true_iff, isDisjointCollisions_iff_injective] at h
      exact absurd h.1 hinj
  rw [huncomp]
  have hout_le (o : ι × Y × W) :
      (if Function.Injective (fun jb : Fin K × Bool =>
          if jb.2 then (out o jb.1).2 else (out o jb.1).1) then
        ∑ D : ι → Option Y,
          if ∀ j : Fin K, ∃ y : Y, D (out o j).1 = some y ∧ D (out o j).2 = some y then
            ‖(idProdWList univList ΨT).ofLp (o, D)‖ ^ 2
          else 0
      else 0) ≤
      ∑ ℓ ∈ range (K + 1),
        (2 : ℝ) ^ (ℓ + 1) * (Nat.choose K ℓ : ℝ) * (4 / N) ^ (K - ℓ) *
          (∑ D : ι → Option Y, ‖(projExcessGe ℓ ΨT).ofLp (o, D)‖ ^ 2) := by
    split_ifs with hinj
    · let Φo : EuclideanSpace ℂ (ι → Option Y) := WithLp.toLp 2 fun D => ΨT.ofLp (o, D)
      let pList := pairEndpointsList (out o)
      let rList := univList.filter fun z => decide (z ∉ pList)
      have hnd_p : pList.Nodup := nodup_pairEndpointsList (out o) hinj
      have hnd_r : rList.Nodup := hnd_univ.filter _
      have hnd_app : (pList ++ rList).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd_p, hnd_r, fun a hap b hbr hEq => ?_⟩
        subst hEq
        exact of_decide_eq_true (List.mem_filter.mp hbr).2 hap
      have hw_fact : wList univList Φo = wList pList (wList rList Φo) := by
        have hp := wList_perm_eq hnd_univ hnd_app (fun z => by
          dsimp only [rList]
          simp only [List.mem_append, List.mem_filter, hall_univ z, true_and,
            decide_eq_true_eq]
          tauto) Φo
        rw [hp, wList_append]
      let Ψr := wList rList Φo
      let collSet (D : ι → Option Y) : Finset (Fin K) :=
        univ.filter fun j => decide (∃ y : Y, D (out o j).1 = some y ∧ D (out o j).2 = some y)
      let sliceS (S : Finset (Fin K)) : EuclideanSpace ℂ (ι → Option Y) :=
        WithLp.toLp 2 fun D => if collSet D = S then Ψr.ofLp D else 0
      have hΨr_sum : Ψr = ∑ S : Finset (Fin K), sliceS S := by
        ext D
        rw [WithLp.ofLp_sum, Finset.sum_apply,
          Finset.sum_eq_single (collSet D)
            (fun S _ hS => by dsimp only [sliceS]; simp [hS.symm]) (by simp)]
        dsimp only [sliceS]; simp
      let readVec (Φ : EuclideanSpace ℂ (ι → Option Y)) : EuclideanSpace ℂ (ι → Option Y) :=
        WithLp.toLp 2 fun D =>
          if ∀ j : Fin K, ∃ y : Y, D (out o j).1 = some y ∧ D (out o j).2 = some y then
            (wList pList Φ).ofLp D
          else 0
      have hlhs_norm : (∑ D : ι → Option Y,
          if ∀ j : Fin K, ∃ y : Y, D (out o j).1 = some y ∧ D (out o j).2 = some y then
            ‖(idProdWList univList ΨT).ofLp (o, D)‖ ^ 2
          else 0) = ‖readVec Ψr‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [idProdWList_apply]
        change (if _ then ‖(wList univList Φo).ofLp D‖ ^ 2 else 0) = _
        rw [hw_fact]
        dsimp only [readVec, Ψr]
        split_ifs <;> simp
      have hread_sum : readVec Ψr = ∑ S : Finset (Fin K), readVec (sliceS S) := by
        ext D
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        dsimp only [readVec]
        split_ifs with hcol
        · rw [hΨr_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
        · simp
      have hS_norm (S : Finset (Fin K)) :
          ‖readVec (sliceS S)‖ ≤ (2 / Real.sqrt N) ^ (K - S.card) * ‖sliceS S‖ := by
        refine pairList_readout_norm_le hN2 (out o) hinj S (sliceS S) fun D hnot => ?_
        dsimp only [sliceS]
        simp only [ite_eq_right_iff]
        intro hEq
        exfalso
        apply hnot
        intro j
        rw [← hEq]
        dsimp only [collSet]
        simp
      have hcollSet_upd {z : ι} (hz : z ∈ rList) (D : ι → Option Y) (d : Option Y) :
          collSet (Function.update D z d) = collSet D := by
        have hnotp : z ∉ pList := by
          have := (List.mem_filter.mp hz).2
          simpa using this
        ext j
        obtain ⟨hm1, hm2⟩ := mem_pairEndpointsList_endpoints (out o) j
        have hne1 : (out o j).1 ≠ z := fun h => hnotp (h ▸ hm1)
        have hne2 : (out o j).2 ≠ z := fun h => hnotp (h ▸ hm2)
        dsimp only [collSet]
        simp [hne1, hne2]
      have hlevel_sq (ℓ : ℕ) :
          (∑ S ∈ univ.filter (fun S : Finset (Fin K) => S.card = ℓ), ‖sliceS S‖ ^ 2) ≤
            ∑ D : ι → Option Y, ‖(projExcessGe ℓ ΨT).ofLp (o, D)‖ ^ 2 := by
        let Φlev : EuclideanSpace ℂ (ι → Option Y) :=
          WithLp.toLp 2 fun D => if (collSet D).card = ℓ then Φo.ofLp D else 0
        have hcomm_lev : (∑ S ∈ univ.filter (fun S : Finset (Fin K) => S.card = ℓ), sliceS S) =
            wList rList Φlev := by
          have h1 : Φo = Φlev + (Φo - Φlev) := (add_sub_cancel Φlev Φo).symm
          have hpres1 : ∀ D, (collSet D).card ≠ ℓ → (wList rList Φlev).ofLp D = 0 :=
            wList_preserve_off_support (P := fun D => (collSet D).card = ℓ)
              (fun z hz D d => by rw [hcollSet_upd hz D d])
              Φlev (fun D hne => by dsimp only [Φlev]; simp [hne])
          have hpres2 : ∀ D, (collSet D).card = ℓ → (wList rList (Φo - Φlev)).ofLp D = 0 :=
            wList_preserve_off_support (P := fun D => (collSet D).card ≠ ℓ)
              (fun z hz D d => by rw [hcollSet_upd hz D d])
              (Φo - Φlev) (fun D hnn => by
                have heq : (collSet D).card = ℓ := not_not.mp hnn
                dsimp only [Φlev]; simp [heq])
              |> fun h D heq => h D (not_not.mpr heq)
          ext D
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          have hΨr_split : Ψr.ofLp D =
              (wList rList Φlev).ofLp D + (wList rList (Φo - Φlev)).ofLp D := by
            change (wList rList Φo).ofLp D = _
            conv_lhs => rw [h1, map_add]
            rfl
          by_cases hc : (collSet D).card = ℓ
          · rw [Finset.sum_eq_single (collSet D)
              (fun S _ hS => by dsimp only [sliceS]; simp [hS.symm])
              (fun hnot => by simp [hc] at hnot)]
            dsimp only [sliceS]
            simp only [↓reduceIte]
            rw [hΨr_split, hpres2 D hc, add_zero]
          · rw [Finset.sum_eq_zero fun S hS => by
              have hSc : S.card = ℓ := (Finset.mem_filter.mp hS).2
              have hne : collSet D ≠ S := fun h => hc (h ▸ hSc)
              dsimp only [sliceS]; simp [hne]]
            rw [hpres1 D hc]
        have horth_sum :
            (∑ S ∈ univ.filter (fun S : Finset (Fin K) => S.card = ℓ), ‖sliceS S‖ ^ 2) =
              ‖∑ S ∈ univ.filter (fun S : Finset (Fin K) => S.card = ℓ), sliceS S‖ ^ 2 := by
          simp_rw [EuclideanSpace.norm_sq_eq]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          by_cases hc : (collSet D).card = ℓ
          · rw [Finset.sum_eq_single (collSet D)
                (fun S _ hS => by dsimp only [sliceS]; simp [hS.symm])
                (fun hnot => by simp [hc] at hnot),
              Finset.sum_eq_single (collSet D)
                (fun S _ hS => by dsimp only [sliceS]; simp [hS.symm])
                (fun hnot => by simp [hc] at hnot)]
          · rw [Finset.sum_eq_zero fun S hS => by
                have hne : collSet D ≠ S := fun h => hc (h ▸ (Finset.mem_filter.mp hS).2)
                dsimp only [sliceS]; simp [hne],
              Finset.sum_eq_zero fun S hS => by
                have hne : collSet D ≠ S := fun h => hc (h ▸ (Finset.mem_filter.mp hS).2)
                dsimp only [sliceS]; simp [hne]]
            simp
        rw [horth_sum, hcomm_lev, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun D _ => ?_
        dsimp only [Φlev, Φo]
        simp only [projExcessGe_apply]
        by_cases hc : (collSet D).card = ℓ
        · have hex : ℓ ≤ collExcess D := by
            rw [← hc]
            refine card_colliding_le_collExcess D (out o) hinj (collSet D) fun j hj => ?_
            dsimp only [collSet] at hj
            simpa using hj
          simp [hc, hex]
        · simp [hc]
      rw [hlhs_norm, hread_sum]
      have htri_all : ‖∑ S : Finset (Fin K), readVec (sliceS S)‖ ≤
          ∑ ℓ ∈ range (K + 1),
            Real.sqrt (Nat.choose K ℓ : ℝ) * (2 / Real.sqrt N) ^ (K - ℓ) *
              Real.sqrt (∑ D : ι → Option Y, ‖(projExcessGe ℓ ΨT).ofLp (o, D)‖ ^ 2) := by
        calc
          ‖∑ S : Finset (Fin K), readVec (sliceS S)‖ ≤
              ∑ S : Finset (Fin K), ‖readVec (sliceS S)‖ := norm_sum_le _ _
          _ ≤ ∑ S : Finset (Fin K), (2 / Real.sqrt N) ^ (K - S.card) * ‖sliceS S‖ :=
            Finset.sum_le_sum fun S _ => hS_norm S
          _ = ∑ ℓ ∈ range (K + 1), (2 / Real.sqrt N) ^ (K - ℓ) *
                ∑ S ∈ univ.filter (fun S : Finset (Fin K) => S.card = ℓ), ‖sliceS S‖ := by
            rw [← Finset.sum_fiberwise_of_maps_to
              (g := fun S : Finset (Fin K) => S.card) (t := range (K + 1))
              (fun S _ => Finset.mem_range.mpr
                (Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin K))))]
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [(Finset.mem_filter.mp hS).2]
          _ ≤ ∑ ℓ ∈ range (K + 1),
                Real.sqrt (Nat.choose K ℓ : ℝ) * (2 / Real.sqrt N) ^ (K - ℓ) *
                  Real.sqrt (∑ D : ι → Option Y, ‖(projExcessGe ℓ ΨT).ofLp (o, D)‖ ^ 2) := by
            refine Finset.sum_le_sum fun ℓ _ => ?_
            have hcs_S : (∑ S ∈ univ.filter (fun S : Finset (Fin K) => S.card = ℓ), ‖sliceS S‖) ≤
                Real.sqrt (Nat.choose K ℓ : ℝ) *
                  Real.sqrt (∑ D : ι → Option Y, ‖(projExcessGe ℓ ΨT).ofLp (o, D)‖ ^ 2) := by
              have hsq := Finset.sum_mul_sq_le_sq_mul_sq
                (univ.filter fun S : Finset (Fin K) => S.card = ℓ)
                (fun _ => (1 : ℝ)) (fun S => ‖sliceS S‖)
              simp only [one_mul, mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hsq
              have hcard_filt : (univ.filter fun S : Finset (Fin K) => S.card = ℓ).card =
                  Nat.choose K ℓ := by
                simp [Fintype.card_fin]
              rw [hcard_filt] at hsq
              have hsq' := hsq.trans (mul_le_mul_of_nonneg_left (hlevel_sq ℓ) (Nat.cast_nonneg _))
              exact (Real.le_sqrt_of_sq_le hsq').trans_eq (Real.sqrt_mul (Nat.cast_nonneg _) _)
            calc
              (2 / Real.sqrt N) ^ (K - ℓ) * _ ≤
                  (2 / Real.sqrt N) ^ (K - ℓ) *
                    (Real.sqrt (Nat.choose K ℓ : ℝ) *
                      Real.sqrt (∑ D : ι → Option Y, ‖(projExcessGe ℓ ΨT).ofLp (o, D)‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left hcs_S (by positivity)
              _ = _ := by ring
      have hgeom_le1 : (∑ ℓ ∈ range (K + 1), ((2 : ℝ) ^ (ℓ + 1))⁻¹) ≤ 1 := by
        have hrew : (∑ ℓ ∈ range (K + 1), ((2 : ℝ) ^ (ℓ + 1))⁻¹) =
            (1 / 2 : ℝ) * ∑ ℓ ∈ range (K + 1), (1 / 2 : ℝ) ^ ℓ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [pow_succ', mul_inv, one_div_pow]
          ring
        rw [hrew]
        have hid : (1 - (1 / 2 : ℝ)) * ∑ ℓ ∈ range (K + 1), (1 / 2 : ℝ) ^ ℓ =
            1 - (1 / 2 : ℝ) ^ (K + 1) := by
          have := geom_sum_mul_neg (1 / 2 : ℝ) (K + 1)
          linarith
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
        linarith
      let z (ℓ : ℕ) : ℝ :=
        Real.sqrt (Nat.choose K ℓ : ℝ) * (2 / Real.sqrt N) ^ (K - ℓ) *
          Real.sqrt (∑ D : ι → Option Y, ‖(projExcessGe ℓ ΨT).ofLp (o, D)‖ ^ 2)
      have hcs_geom : (∑ ℓ ∈ range (K + 1), z ℓ) ^ 2 ≤
          ∑ ℓ ∈ range (K + 1), (2 : ℝ) ^ (ℓ + 1) * (z ℓ) ^ 2 := by
        have h1 : (∑ ℓ ∈ range (K + 1), z ℓ) =
            ∑ ℓ ∈ range (K + 1), Real.sqrt (((2 : ℝ) ^ (ℓ + 1))⁻¹) *
              (Real.sqrt ((2 : ℝ) ^ (ℓ + 1)) * z ℓ) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [← mul_assoc, ← Real.sqrt_mul (by positivity),
            inv_mul_cancel₀ (by positivity), Real.sqrt_one, one_mul]
        rw [h1]
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq (range (K + 1))
          (fun ℓ => Real.sqrt (((2 : ℝ) ^ (ℓ + 1))⁻¹))
          (fun ℓ => Real.sqrt ((2 : ℝ) ^ (ℓ + 1)) * z ℓ)
        have ha : (∑ ℓ ∈ range (K + 1), (Real.sqrt (((2 : ℝ) ^ (ℓ + 1))⁻¹)) ^ 2) ≤ 1 := by
          refine le_trans ?_ hgeom_le1
          refine le_of_eq (Finset.sum_congr rfl fun ℓ _ => Real.sq_sqrt (by positivity))
        have hb : (∑ ℓ ∈ range (K + 1), (Real.sqrt ((2 : ℝ) ^ (ℓ + 1)) * z ℓ) ^ 2) =
            ∑ ℓ ∈ range (K + 1), (2 : ℝ) ^ (ℓ + 1) * (z ℓ) ^ 2 := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [hb] at h2
        exact h2.trans (mul_le_of_le_one_left
          (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (sq_nonneg _)) ha)
      calc
        ‖∑ S : Finset (Fin K), readVec (sliceS S)‖ ^ 2 ≤ (∑ ℓ ∈ range (K + 1), z ℓ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri_all 2
        _ ≤ ∑ ℓ ∈ range (K + 1), (2 : ℝ) ^ (ℓ + 1) * (z ℓ) ^ 2 := hcs_geom
        _ = ∑ ℓ ∈ range (K + 1),
              (2 : ℝ) ^ (ℓ + 1) * (Nat.choose K ℓ : ℝ) * (4 / N) ^ (K - ℓ) *
                (∑ D : ι → Option Y, ‖(projExcessGe ℓ ΨT).ofLp (o, D)‖ ^ 2) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          dsimp only [z]
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            ← pow_mul, mul_comm (K - ℓ) 2, pow_mul, div_pow, Real.sq_sqrt hN_pos.le]
          norm_num
          ring
    · exact Finset.sum_nonneg fun ℓ _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by positivity))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsum_o : (∑ o : ι × Y × W,
      if Function.Injective (fun jb : Fin K × Bool =>
        if jb.2 then (out o jb.1).2 else (out o jb.1).1) then
        ∑ D : ι → Option Y,
          if ∀ j : Fin K, ∃ y : Y, D (out o j).1 = some y ∧ D (out o j).2 = some y then
            ‖(idProdWList univList ΨT).ofLp (o, D)‖ ^ 2
          else 0
      else 0) ≤
      ∑ ℓ ∈ range (K + 1),
        (2 : ℝ) ^ (ℓ + 1) * (Nat.choose K ℓ : ℝ) * (4 / N) ^ (K - ℓ) *
          ((Nat.choose T ℓ : ℝ) ^ 2 * (36 * (T : ℝ) / N) ^ ℓ) := by
    calc
      _ ≤ ∑ o : ι × Y × W, ∑ ℓ ∈ range (K + 1),
            (2 : ℝ) ^ (ℓ + 1) * (Nat.choose K ℓ : ℝ) * (4 / N) ^ (K - ℓ) *
              (∑ D : ι → Option Y, ‖(projExcessGe ℓ ΨT).ofLp (o, D)‖ ^ 2) :=
        Finset.sum_le_sum fun o _ => hout_le o
      _ = ∑ ℓ ∈ range (K + 1),
            (2 : ℝ) ^ (ℓ + 1) * (Nat.choose K ℓ : ℝ) * (4 / N) ^ (K - ℓ) *
              ‖projExcessGe ℓ ΨT‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [← Finset.mul_sum]
        conv_rhs => rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      _ ≤ ∑ ℓ ∈ range (K + 1),
            (2 : ℝ) ^ (ℓ + 1) * (Nat.choose K ℓ : ℝ) * (4 / N) ^ (K - ℓ) *
              ((Nat.choose T ℓ : ℝ) ^ 2 * (36 * (T : ℝ) / N) ^ ℓ) := by
        refine Finset.sum_le_sum fun ℓ _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hproj := norm_projExcessGe_runComp_le U hψ₀ T T le_rfl ℓ
        calc
          ‖projExcessGe ℓ ΨT‖ ^ 2 ≤
              ((Nat.choose T ℓ : ℝ) * (6 * Real.sqrt ((T : ℝ) / N)) ^ ℓ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hproj 2
          _ = (Nat.choose T ℓ : ℝ) ^ 2 * (36 * (T : ℝ) / N) ^ ℓ := by
            rw [mul_pow, ← pow_mul, mul_comm ℓ 2, pow_mul, mul_pow,
              Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hN_pos.le)]
            ring
  refine hsum_o.trans ?_
  rw [Finset.sum_range_succ']
  have hterm0 : (2 : ℝ) ^ (0 + 1) * (Nat.choose K 0 : ℝ) * (4 / N) ^ (K - 0) *
      ((Nat.choose T 0 : ℝ) ^ 2 * (36 * (T : ℝ) / N) ^ 0) ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹ := by
    simp only [zero_add, pow_one, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero,
      one_pow, pow_zero]
    have h4N : 4 / N ≤ 1 / 8 := by
      rw [div_le_div_iff₀ hN_pos (by norm_num)]
      linarith
    have h8 : (1 / 8 : ℝ) ^ K = ((2 : ℝ) ^ K)⁻¹ * (1 / 4 : ℝ) ^ K := by
      rw [← inv_pow, ← mul_pow]; norm_num
    calc
      2 * (4 / N) ^ K ≤ 2 * (1 / 8 : ℝ) ^ K :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4N K) (by norm_num)
      _ = 2 * ((2 : ℝ) ^ K)⁻¹ * (1 / 4 : ℝ) ^ K := by rw [h8]; ring
      _ ≤ 2 * ((2 : ℝ) ^ K)⁻¹ * (1 / 4 : ℝ) ^ 1 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by positivity) (by norm_num) hK) (by positivity)
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹ := by ring
  have hterm_pos : ∀ m ∈ range K,
      (2 : ℝ) ^ (m + 1 + 1) * (Nat.choose K (m + 1) : ℝ) * (4 / N) ^ (K - (m + 1)) *
        ((Nat.choose T (m + 1) : ℝ) ^ 2 * (36 * (T : ℝ) / N) ^ (m + 1)) ≤
      ((1 / 2 : ℝ) ^ (m + 1)) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹ + ratio ^ ((K : ℝ) / 2)) := by
    intro m hm
    set ℓ := m + 1
    have hℓ1 : 1 ≤ ℓ := Nat.succ_le_succ (Nat.zero_le m)
    have hℓK : ℓ ≤ K := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
    have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ1
    have hchK := choose_le_three_mul_div_pow K hℓ1
    have hchT := choose_le_three_mul_div_pow T hℓ1
    have hraw : (2 : ℝ) ^ (ℓ + 1) * (Nat.choose K ℓ : ℝ) * (4 / N) ^ (K - ℓ) *
        ((Nat.choose T ℓ : ℝ) ^ 2 * (36 * (T : ℝ) / N) ^ ℓ) ≤
        ((1 / 2 : ℝ) ^ ℓ) *
          (2 * ((4 / N) ^ (K - ℓ) *
            (3888 * (K : ℝ) * (T : ℝ) ^ 3 / ((ℓ : ℝ) ^ 3 * N)) ^ ℓ)) := by
      have hchT2 : (Nat.choose T ℓ : ℝ) ^ 2 ≤ ((3 * (T : ℝ) / (ℓ : ℝ)) ^ 2) ^ ℓ := by
        rw [← pow_mul, mul_comm 2 ℓ, pow_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hchT 2
      calc
        (2 : ℝ) ^ (ℓ + 1) * (Nat.choose K ℓ : ℝ) * (4 / N) ^ (K - ℓ) *
            ((Nat.choose T ℓ : ℝ) ^ 2 * (36 * (T : ℝ) / N) ^ ℓ) ≤
          (2 : ℝ) ^ (ℓ + 1) * (3 * (K : ℝ) / (ℓ : ℝ)) ^ ℓ * (4 / N) ^ (K - ℓ) *
            (((3 * (T : ℝ) / (ℓ : ℝ)) ^ 2) ^ ℓ * (36 * (T : ℝ) / N) ^ ℓ) := by
          gcongr
        _ = ((1 / 2 : ℝ) ^ ℓ) *
            (2 * ((4 / N) ^ (K - ℓ) *
              (3888 * (K : ℝ) * (T : ℝ) ^ 3 / ((ℓ : ℝ) ^ 3 * N)) ^ ℓ)) := by
          rw [pow_succ', ← mul_assoc]
          have hpow : (2 : ℝ) ^ ℓ * (3 * (K : ℝ) / (ℓ : ℝ)) ^ ℓ *
              (((3 * (T : ℝ) / (ℓ : ℝ)) ^ 2) ^ ℓ * (36 * (T : ℝ) / N) ^ ℓ) =
              ((1 / 2 : ℝ) ^ ℓ) *
                (3888 * (K : ℝ) * (T : ℝ) ^ 3 / ((ℓ : ℝ) ^ 3 * N)) ^ ℓ := by
            rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
            congr 1
            field_simp
            ring
          linarith [congrArg (fun x => 2 * (4 / N) ^ (K - ℓ) * x) hpow]
    refine hraw.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have huv_max {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (p q : ℕ) :
        u ^ p * v ^ q ≤ u ^ (p + q) + v ^ (p + q) := by
      rcases le_total u v with huv | hvu
      · calc
          u ^ p * v ^ q ≤ v ^ p * v ^ q :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu huv p) (pow_nonneg hv q)
          _ = v ^ (p + q) := (pow_add v p q).symm
          _ ≤ u ^ (p + q) + v ^ (p + q) := le_add_of_nonneg_left (pow_nonneg hu _)
      · calc
          u ^ p * v ^ q ≤ u ^ p * u ^ q :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvu q) (pow_nonneg hu p)
          _ = u ^ (p + q) := (pow_add u p q).symm
          _ ≤ u ^ (p + q) + v ^ (p + q) := le_add_of_nonneg_right (pow_nonneg hv _)
    by_cases h6 : K < 6 * ℓ
    · have hK_cubed : (K : ℝ) / (ℓ : ℝ) ^ 3 ≤ 216 / (K : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos hℓR 3) (pow_pos hK_pos 2)]
        have hK6 : (K : ℝ) ≤ 6 * (ℓ : ℝ) := by exact_mod_cast h6.le
        calc
          (K : ℝ) * (K : ℝ) ^ 2 = (K : ℝ) ^ 3 := by ring
          _ ≤ (6 * (ℓ : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg K) hK6 3
          _ = 216 * (ℓ : ℝ) ^ 3 := by ring
      have hv_le : 3888 * (K : ℝ) * (T : ℝ) ^ 3 / ((ℓ : ℝ) ^ 3 * N) ≤ ratio / 4 := by
        dsimp only [ratio]
        calc
          3888 * (K : ℝ) * (T : ℝ) ^ 3 / ((ℓ : ℝ) ^ 3 * N) =
              3888 * ((K : ℝ) / (ℓ : ℝ) ^ 3) * ((T : ℝ) ^ 3 / N) := by ring
          _ ≤ 3888 * (216 / (K : ℝ) ^ 2) * ((T : ℝ) ^ 3 / N) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hK_cubed (by norm_num)) (by positivity)
          _ = (3359232 * (T : ℝ) ^ 3 / ((K : ℝ) ^ 2 * N)) / 4 := by ring
          _ ≤ ((10 ^ 10 : ℝ) * (T : ℝ) ^ 3 / ((K : ℝ) ^ 2 * N)) / 4 := by gcongr; norm_num
      calc
        2 * ((4 / N) ^ (K - ℓ) * (3888 * (K : ℝ) * (T : ℝ) ^ 3 / ((ℓ : ℝ) ^ 3 * N)) ^ ℓ) ≤
            2 * ((4 / N) ^ (K - ℓ) * (ratio / 4) ^ ℓ) := by gcongr
        _ ≤ 2 * ((4 / N) ^ K + (ratio / 4) ^ K) := by
          have := huv_max (by positivity : 0 ≤ 4 / N) (by positivity : 0 ≤ ratio / 4) (K - ℓ) ℓ
          rw [Nat.sub_add_cancel hℓK] at this
          linarith
        _ = 2 * (4 / N) ^ K + 2 * (1 / 4 : ℝ) ^ K * ratio ^ K := by
          have h4 : (ratio / 4) ^ K = (1 / 4 : ℝ) ^ K * ratio ^ K := by
            rw [div_eq_inv_mul, one_div, mul_pow]
          rw [h4]; ring
        _ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹ + ratio ^ ((K : ℝ) / 2) := by
          refine add_le_add ?_ ?_
          · have h4N : 4 / N ≤ 1 / 8 := by
              rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
            have h8 : (1 / 8 : ℝ) ^ K = ((2 : ℝ) ^ K)⁻¹ * (1 / 4 : ℝ) ^ K := by
              rw [← inv_pow, ← mul_pow]; norm_num
            calc
              2 * (4 / N) ^ K ≤ 2 * (1 / 8 : ℝ) ^ K :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4N K) (by norm_num)
              _ = 2 * ((2 : ℝ) ^ K)⁻¹ * (1 / 4 : ℝ) ^ K := by rw [h8]; ring
              _ ≤ 2 * ((2 : ℝ) ^ K)⁻¹ * (1 / 4 : ℝ) ^ 1 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one (by positivity) (by norm_num) hK) (by positivity)
              _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹ := by ring
          · have h2_4 : 2 * (1 / 4 : ℝ) ^ K ≤ 1 := by
              calc
                2 * (1 / 4 : ℝ) ^ K ≤ 2 * (1 / 4 : ℝ) ^ 1 :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_of_le_one (by positivity) (by norm_num) hK) (by norm_num)
                _ ≤ 1 := by norm_num
            have hrat_pos : 0 < ratio := by
              dsimp only [ratio]
              have : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
              positivity
            have hrpow : ratio ^ K ≤ ratio ^ ((K : ℝ) / 2) := by
              rw [← Real.rpow_natCast ratio K]
              exact Real.rpow_le_rpow_of_exponent_ge hrat_pos hrat_ge.le (by linarith)
            calc
              2 * (1 / 4 : ℝ) ^ K * ratio ^ K ≤ 1 * ratio ^ K :=
                mul_le_mul_of_nonneg_right h2_4 (by positivity)
              _ ≤ ratio ^ ((K : ℝ) / 2) := by simpa using hrpow
    · push Not at h6
      have h4ℓ_le : 4 * ℓ ≤ K := by omega
      have hsplit_exp : K - ℓ = (K - 4 * ℓ) + 3 * ℓ := by omega
      rw [hsplit_exp, pow_add, mul_assoc ((4 / N) ^ (K - 4 * ℓ)), pow_mul (4 / N) 3 ℓ, ← mul_pow]
      have hv_le2 : (4 / N) ^ 3 * (3888 * (K : ℝ) * (T : ℝ) ^ 3 / ((ℓ : ℝ) ^ 3 * N)) ≤
          ratio / 4 := by
        have h8KR : 8 * (K : ℝ) ≤ N := by rw [hN_def]; exact_mod_cast h8K
        have h1_ℓ : (1 : ℝ) ≤ (ℓ : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hℓ1)
        have hN3 : (8 * (K : ℝ)) ^ 3 ≤ N ^ 3 := pow_le_pow_left₀ (by positivity) h8KR 3
        calc
          (4 / N) ^ 3 * (3888 * (K : ℝ) * (T : ℝ) ^ 3 / ((ℓ : ℝ) ^ 3 * N)) =
              (64 * 3888 * (K : ℝ) * (T : ℝ) ^ 3) / (N ^ 3 * (ℓ : ℝ) ^ 3 * N) := by ring
          _ ≤ (64 * 3888 * (K : ℝ) * (T : ℝ) ^ 3) / ((8 * (K : ℝ)) ^ 3 * 1 * N) := by
            gcongr
          _ = (1944 * (T : ℝ) ^ 3 / ((K : ℝ) ^ 2 * N)) / 4 := by
            have hKne : (K : ℝ) ≠ 0 := hK_pos.ne'
            field_simp
            ring
          _ ≤ ratio / 4 := by
            dsimp only [ratio]
            gcongr
            norm_num
      set M := (K - 4 * ℓ) + ℓ
      have hM_ge : (K : ℝ) / 2 ≤ (M : ℝ) := by
        have : K ≤ 2 * M := by dsimp only [M]; omega
        have hR : (K : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast this
        linarith
      have hM1 : 1 ≤ M := by dsimp only [M]; omega
      calc
        2 * ((4 / N) ^ (K - 4 * ℓ) *
            ((4 / N) ^ 3 * (3888 * (K : ℝ) * (T : ℝ) ^ 3 / ((ℓ : ℝ) ^ 3 * N))) ^ ℓ) ≤
            2 * ((4 / N) ^ (K - 4 * ℓ) * (ratio / 4) ^ ℓ) := by gcongr
        _ ≤ 2 * ((4 / N) ^ M + (ratio / 4) ^ M) := by
          have := huv_max (by positivity : 0 ≤ 4 / N) (by positivity : 0 ≤ ratio / 4)
            (K - 4 * ℓ) ℓ
          linarith
        _ = 2 * (4 / N) ^ M + 2 * (1 / 4 : ℝ) ^ M * ratio ^ M := by
          have h4 : (ratio / 4) ^ M = (1 / 4 : ℝ) ^ M * ratio ^ M := by
            rw [div_eq_inv_mul, one_div, mul_pow]
          rw [h4]; ring
        _ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹ + ratio ^ ((K : ℝ) / 2) := by
          refine add_le_add ?_ ?_
          · have h4N : 4 / N ≤ 1 / 64 := by
              rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
            have h2M : K ≤ 2 * M := by dsimp only [M]; omega
            have h8 : (1 / 8 : ℝ) ^ K = ((2 : ℝ) ^ K)⁻¹ * (1 / 4 : ℝ) ^ K := by
              rw [← inv_pow, ← mul_pow]; norm_num
            calc
              2 * (4 / N) ^ M ≤ 2 * (1 / 64 : ℝ) ^ M :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4N M) (by norm_num)
              _ = 2 * (1 / 8 : ℝ) ^ (2 * M) := by
                have : (1 / 64 : ℝ) = (1 / 8 : ℝ) ^ 2 := by norm_num
                rw [this, ← pow_mul]
              _ ≤ 2 * (1 / 8 : ℝ) ^ K :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one (by positivity) (by norm_num) h2M) (by norm_num)
              _ = 2 * ((2 : ℝ) ^ K)⁻¹ * (1 / 4 : ℝ) ^ K := by rw [h8]; ring
              _ ≤ 2 * ((2 : ℝ) ^ K)⁻¹ * (1 / 4 : ℝ) ^ 1 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one (by positivity) (by norm_num) hK) (by positivity)
              _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹ := by ring
          · have h2_4 : 2 * (1 / 4 : ℝ) ^ M ≤ 1 := by
              calc
                2 * (1 / 4 : ℝ) ^ M ≤ 2 * (1 / 4 : ℝ) ^ 1 :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_of_le_one (by positivity) (by norm_num) hM1) (by norm_num)
                _ ≤ 1 := by norm_num
            have hrat_pos : 0 < ratio := by
              dsimp only [ratio]
              have : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
              positivity
            have hrpow : ratio ^ M ≤ ratio ^ ((K : ℝ) / 2) := by
              rw [← Real.rpow_natCast ratio M]
              exact Real.rpow_le_rpow_of_exponent_ge hrat_pos hrat_ge.le hM_ge
            calc
              2 * (1 / 4 : ℝ) ^ M * ratio ^ M ≤ 1 * ratio ^ M :=
                mul_le_mul_of_nonneg_right h2_4 (by positivity)
              _ ≤ ratio ^ ((K : ℝ) / 2) := by simpa using hrpow
  have hsum_pos : (∑ m ∈ range K,
      (2 : ℝ) ^ (m + 1 + 1) * (Nat.choose K (m + 1) : ℝ) * (4 / N) ^ (K - (m + 1)) *
        ((Nat.choose T (m + 1) : ℝ) ^ 2 * (36 * (T : ℝ) / N) ^ (m + 1))) ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹ + ratio ^ ((K : ℝ) / 2) := by
    calc
      _ ≤ ∑ m ∈ range K, ((1 / 2 : ℝ) ^ (m + 1)) *
            ((1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹ + ratio ^ ((K : ℝ) / 2)) :=
        Finset.sum_le_sum hterm_pos
      _ = (∑ m ∈ range K, (1 / 2 : ℝ) ^ (m + 1)) *
            ((1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹ + ratio ^ ((K : ℝ) / 2)) :=
        (Finset.sum_mul ..).symm
      _ ≤ 1 * ((1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹ + ratio ^ ((K : ℝ) / 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hrew : (∑ m ∈ range K, (1 / 2 : ℝ) ^ (m + 1)) =
            (1 / 2 : ℝ) * ∑ m ∈ range K, (1 / 2 : ℝ) ^ m := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => pow_succ' (1 / 2 : ℝ) m
        rw [hrew]
        have hid : (1 - (1 / 2 : ℝ)) * ∑ m ∈ range K, (1 / 2 : ℝ) ^ m =
            1 - (1 / 2 : ℝ) ^ K := by
          have := geom_sum_mul_neg (1 / 2 : ℝ) K
          linarith
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
        linarith
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ K)⁻¹ + ratio ^ ((K : ℝ) / 2) := one_mul _
  linarith

-- Non-vacuity check on `Fin 2 → ZMod 8`: `K = 1`, `8 * 1 ≤ 8`, `T = 0`.
example : disjointCollisionsSuccessProb (ι := Fin 2) (Y := ZMod 8) (W := Unit) (K := 1)
    (fun _ => LinearIsometry.id) (ket (0, 0, ()))
    (fun _ _ => (0, 1)) 0 ≤ 1 / 2 := by
  have h := disjointCollisionsSuccessProb_le (ι := Fin 2) (Y := ZMod 8) (W := Unit) (K := 1)
    le_rfl (by simp [ZMod.card]) (fun _ => LinearIsometry.id) (norm_ket (0, 0, ()))
    (fun _ _ => (0, 1)) 0
  norm_num at h
  exact h

end PaperLib.Computability.QueryComplexity
