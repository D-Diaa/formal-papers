module

public import PaperLib.Combinatorics.Ramsey.EchelonSkeleton
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Combinatorics.HalesJewett
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Echelon-Skeleton Ramsey Theory and Finite-Field Rado's Theorem

This module develops ring-general echelon-skeleton Ramsey theory over arbitrary finite rings and
commutative rings via the multidimensional Hales–Jewett theorem, and deduces the unconditional
Bergelson–Deuber–Hindman finite-field Rado theorem:

1. **Triangular unit-pivot linear independence**: a general criterion showing that tuples
   `x : Fin t → Fin N → R` admitting unit pivots with vanishing strictly lower-triangular entries
   are `R`-linearly independent over any ring `R`.
2. **Affine and homogeneous echelon-skeleton Ramsey theorems**: over any finite ring `R`,
   combinatorial subspaces yield monochromatic affine spans and monochromatic affine echelon
   skeletons (`Combinatorics.exists_mono_affine_subspace`,
   `Combinatorics.exists_mono_affine_echelonSkeleton`), and multicolor induction on per-color target
   lengths yields monochromatic homogeneous linearly independent echelon skeletons
   (`Combinatorics.exists_mono_echelonSkeleton_multicolor`,
   `Combinatorics.exists_mono_echelonSkeleton`) together with the canonical threshold function
   `Combinatorics.echelonRamseyThreshold` and its boundary and monotonicity laws.
3. **Ring-general monochromatic solutions from Rado's columns condition**: for every finite
   commutative ring `R`, `r`, and `m`, the dimension threshold
   `Combinatorics.echelonRamseyThreshold R r m` (independent of the row index type and matrix)
   forces monochromatic echelon-skeleton solutions—nonzero when `[Nontrivial R]` and of exact
   additive order `n` when `R = ZMod n`—for every matrix satisfying Rado's columns condition.
4. **Finite-field Rado's theorem**: defining vector-space partition regularity
   `Matrix.IsVectorSpacePartitionRegular` over any field `F`, establishing its equivalence with
   nonzero-vector colorings and arbitrary finite palettes, its structural invariance laws, and the
   exact characterization `Matrix.isVectorSpacePartitionRegular_iff_satisfiesColumnsCondition` over
   every finite field `F`, together with single-equation and `[Nontrivial]` `ZMod 3` witnesses.

## Main declarations

- `Combinatorics.linearIndependent_of_unit_pivot`: triangular unit-pivot linear independence over
  any ring `R`.
- `Combinatorics.exists_mono_affine_subspace`,
  `Combinatorics.exists_mono_affine_echelonSkeleton`: monochromatic affine subspaces and affine
  echelon skeletons over any finite ring `R`.
- `Combinatorics.exists_mono_echelonSkeleton_multicolor`,
  `Combinatorics.exists_mono_echelonSkeleton`,
  `Combinatorics.echelonRamseyThreshold`,
  `Combinatorics.exists_mono_echelonSkeleton_of_ge_threshold`,
  `Combinatorics.echelonRamseyThreshold_le_iff`: homogeneous echelon-skeleton Ramsey theory and its
  canonical dimension threshold.
- `Matrix.exists_mono_echelonSkeleton_sol_of_satisfiesColumnsCondition`,
  `Matrix.exists_mono_nonzero_sol_of_satisfiesColumnsCondition`,
  `Matrix.exists_mono_addOrderOf_sol_of_satisfiesColumnsCondition_zmod`: ring-general and modular
  monochromatic solutions from Rado's columns condition.
- `Matrix.IsVectorSpacePartitionRegular`,
  `Matrix.isVectorSpacePartitionRegular_iff_nonzero_coloring`,
  `Matrix.isVectorSpacePartitionRegular_iff_forall_finite`,
  `Matrix.isVectorSpacePartitionRegular_iff_satisfiesColumnsCondition`,
  `Matrix.isVectorSpacePartitionRegular_singleEqMatrix_iff`: vector-space partition regularity and
  the Bergelson–Deuber–Hindman finite-field Rado theorem.
-/

public section

namespace Combinatorics

/-! ### 1. Unit-Pivot Linear Independence and Combinatorial Subspaces -/

section UnitPivotAndSubspace

/-- Triangular unit-pivot linear independence: if `x : Fin t → Fin N → R` over a ring `R`
admits coordinates `p : Fin t → Fin N` with `x i (p i) = 1` for all `i` and `x j (p i) = 0` for
all `i < j`, then `x` is `R`-linearly independent. -/
theorem linearIndependent_of_unit_pivot {R : Type*} {t N : ℕ} [Ring R]
    {x : Fin t → Fin N → R} (p : Fin t → Fin N)
    (hp_one : ∀ i : Fin t, x i (p i) = 1)
    (hp_zero : ∀ i j : Fin t, i < j → x j (p i) = 0) :
    LinearIndependent R x := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hzero : ∀ (k : ℕ) (hk : k < t), g ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let i : Fin t := ⟨k, hk⟩
      have hcoord : ∑ j : Fin t, g j * x j (p i) = 0 := by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg (p i)
      have hsingle : ∑ j : Fin t, g j * x j (p i) = g i := by
        rw [Finset.sum_eq_single i]
        · rw [hp_one i, mul_one]
        · intro j _ hji
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · rw [ih j.1 hlt j.2, zero_mul]
          · rw [hp_zero i j hgt, mul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ i) h
      exact hsingle.symm.trans hcoord
  intro i
  exact hzero i.1 i.2

private def zeroExtendLinearMap (R : Type*) [Ring R] (N₀ N : ℕ) :
    (Fin N₀ → R) →ₗ[R] (Fin N → R) where
  toFun u p := if hp : p.1 < N₀ then u ⟨p.1, hp⟩ else 0
  map_add' u v := by ext p; by_cases hp : p.1 < N₀ <;> simp [hp]
  map_smul' r u := by ext p; by_cases hp : p.1 < N₀ <;> simp [hp]

private lemma zeroExtendLinearMap_injective (R : Type*) [Ring R] {N₀ N : ℕ} (h : N₀ ≤ N) :
    Function.Injective (zeroExtendLinearMap R N₀ N) := by
  intro u v huv
  ext i
  have hpi := congrFun huv (Fin.castLE h i)
  simpa [zeroExtendLinearMap, i.isLt] using hpi

private noncomputable def subspaceDir {R : Type*} [Ring R] {t N : ℕ}
    (l : Combinatorics.Subspace (Fin t) R (Fin N)) (i : Fin t) (p : Fin N) : R :=
  by classical exact if l.idxFun p = Sum.inr i then 1 else 0

private lemma subspace_affine_decomp {R : Type*} [Ring R] {t N : ℕ}
    (l : Combinatorics.Subspace (Fin t) R (Fin N)) :
    (∀ w : Fin t → R, l w = l 0 + ∑ i : Fin t, w i • subspaceDir l i) ∧
      ∃ p : Fin t → Fin N,
        (∀ i : Fin t, subspaceDir l i (p i) = 1) ∧
        (∀ i j : Fin t, j ≠ i → subspaceDir l j (p i) = 0) ∧
        (∀ i : Fin t, l 0 (p i) = 0) := by
  classical
  refine ⟨fun w ↦ ?_, ?_⟩
  · ext q
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, subspaceDir]
    cases hq : l.idxFun q with
    | inl b =>
      simp [Combinatorics.Subspace.apply_inl hq]
    | inr i₀ =>
      rw [Combinatorics.Subspace.apply_inr hq, Combinatorics.Subspace.apply_inr hq,
        Pi.zero_apply, zero_add, Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne
        simp [Ne.symm hne]
      · exact fun h ↦ absurd (Finset.mem_univ i₀) h
  · choose p hp using l.proper
    refine ⟨p, fun i ↦ by simp [subspaceDir, hp i],
      fun i j hji ↦ by simp [subspaceDir, hp i, Ne.symm hji],
      fun i ↦ by simp [Combinatorics.Subspace.apply_inr (hp i)]⟩

private lemma linearIndependent_cons_of_eval_one_zero {R : Type*} {t N : ℕ} [Ring R]
    {x₀ : Fin N → R} {y : Fin t → Fin N → R} (hy : LinearIndependent R y) (p : Fin N)
    (hx₀ : x₀ p = 1) (hy_zero : ∀ i : Fin t, y i p = 0) :
    LinearIndependent R (Fin.cons x₀ y : Fin (t + 1) → Fin N → R) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg0 : g 0 = 0 := by
    have hcoord := congrFun hg p
    rw [Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply, Fin.cons_zero, hx₀, smul_eq_mul,
      mul_one, Finset.sum_apply, Pi.zero_apply] at hcoord
    simpa [hy_zero] using hcoord
  have htail_sum : ∑ i : Fin t, g i.succ • y i = 0 := by
    rw [Fin.sum_univ_succ, hg0, zero_smul, zero_add] at hg
    simpa [Fin.cons_succ] using hg
  have hgtail := Fintype.linearIndependent_iff.mp hy (fun i ↦ g i.succ) htail_sum
  intro j
  refine Fin.cases hg0 (fun i ↦ hgtail i) j

end UnitPivotAndSubspace

/-! ### 2. Affine and Homogeneous Echelon-Skeleton Ramsey Theorems -/

section EchelonSkeletonRamsey

/-- **Affine Subspace Ramsey Theorem** over any finite ring `R`: for every finite color type
`κ` and dimension `t`, there exists `N₀` such that for all `N ≥ N₀` and every coloring
`c : (Fin N → R) → κ`, there exist a color `col`, a basepoint `a`, and an `R`-linearly independent
tuple `x : Fin t → Fin N → R` whose entire affine span `a + span_R(x)` is `col`-monochromatic. -/
theorem exists_mono_affine_subspace (R κ : Type*) [Ring R] [Finite R] [Finite κ] (t : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ c : (Fin N → R) → κ,
      ∃ (col : κ) (a : Fin N → R) (x : Fin t → Fin N → R),
        LinearIndependent R x ∧ ∀ w : Fin t → R, c (a + ∑ i : Fin t, w i • x i) = col := by
  obtain ⟨N₀, hN₀⟩ := Combinatorics.Subspace.exists_mono_in_high_dimension_fin R κ (Fin t)
  refine ⟨N₀, fun N hle c ↦ ?_⟩
  let emb : (Fin N₀ → R) →ₗ[R] (Fin N → R) := zeroExtendLinearMap R N₀ N
  have hemb_inj : Function.Injective emb := zeroExtendLinearMap_injective R hle
  obtain ⟨l, col, hl⟩ := hN₀ (fun u ↦ c (emb u))
  obtain ⟨hdecomp, p, hp_one, hp_zero, _⟩ := subspace_affine_decomp (R := R) l
  have hv_li : LinearIndependent R (subspaceDir l) :=
    linearIndependent_of_unit_pivot p hp_one (fun i j hij ↦ hp_zero i j (ne_of_gt hij))
  refine ⟨col, emb (l 0), emb ∘ subspaceDir l,
    hv_li.map' emb (LinearMap.ker_eq_bot.mpr hemb_inj), fun w ↦ ?_⟩
  have hsum : emb (l 0) + ∑ i : Fin t, w i • emb (subspaceDir l i) = emb (l w) := by
    rw [hdecomp w, map_add, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul emb (w i) (subspaceDir l i)).symm
  simpa [Function.comp_apply, hsum] using hl w

/-- **Affine Echelon-Skeleton Ramsey Theorem** over any finite ring `R`: for every finite color
type `κ` and length `t`, there exists `N₀` such that for all `N ≥ N₀` and every coloring
`c : (Fin N → R) → κ`, there exist a color `col`, a shift `a`, and an `R`-linearly independent
tuple `x : Fin t → Fin N → R` with `c a = col` and `c (a + y) = col` for every
`y ∈ Combinatorics.echelonSkeleton x`. -/
theorem exists_mono_affine_echelonSkeleton (R κ : Type*) [Ring R] [Finite R] [Finite κ]
    (t : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ c : (Fin N → R) → κ,
      ∃ (col : κ) (a : Fin N → R) (x : Fin t → Fin N → R),
        LinearIndependent R x ∧ c a = col ∧
          ∀ y ∈ echelonSkeleton (R := R) x, c (a + y) = col := by
  obtain ⟨N₀, hN₀⟩ := exists_mono_affine_subspace R κ t
  refine ⟨N₀, fun N hle c ↦ ?_⟩
  obtain ⟨col, a, x, hx_li, hspan⟩ := hN₀ N hle c
  refine ⟨col, a, x, hx_li, ?_, fun y hy ↦ ?_⟩
  · simpa using hspan 0
  · obtain ⟨i, d, rfl⟩ := mem_echelonSkeleton_iff.mp hy
    let w : Fin t → R := fun j ↦ if j = i then 1 else if i < j then d j else 0
    have hwy : x i + (∑ j : Fin t, if i < j then d j • x j else 0) = ∑ j : Fin t, w j • x j := by
      symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [w, ↓reduceIte, one_smul]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [lt_irrefl, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]
      split_ifs <;> simp
    rw [hwy]
    exact hspan w

private lemma echelonSkeleton_comp_finCongr {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {a b : ℕ} (h : a = b) (y : Fin b → M) :
    echelonSkeleton (R := R) (y ∘ finCongr h) = echelonSkeleton (R := R) y := by
  subst h; rfl

private lemma mem_echelonSkeleton_cons_cases {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {k : ℕ} {x₀ : M} {y : Fin k → M} {z : M}
    (hz : z ∈ echelonSkeleton (R := R) (Fin.cons x₀ y : Fin (k + 1) → M)) :
    (∃ d : Fin k → R, z = x₀ + ∑ j : Fin k, d j • y j) ∨ z ∈ echelonSkeleton (R := R) y := by
  obtain ⟨i, d, rfl⟩ := mem_echelonSkeleton_iff.mp hz
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · left
    refine ⟨fun j ↦ d j.succ, ?_⟩
    rw [Fin.cons_zero, Fin.sum_univ_succ]
    simp only [lt_irrefl, ↓reduceIte, zero_add]
    exact congrArg (x₀ + ·)
      (Finset.sum_congr rfl fun j _ ↦ by simp [Fin.pos_iff_ne_zero, Fin.cons_succ])
  · right
    rw [mem_echelonSkeleton_iff]
    refine ⟨i', fun j ↦ d j.succ, ?_⟩
    rw [Fin.cons_succ, Fin.sum_univ_succ]
    have hnot : ¬ i'.succ < 0 := Fin.not_lt_zero i'.succ
    simp only [hnot, ↓reduceIte, zero_add]
    exact congrArg (y i' + ·)
      (Finset.sum_congr rfl fun j _ ↦ by simp [Fin.succ_lt_succ_iff, Fin.cons_succ])

private lemma lift_mono_echelonSkeleton_of_le {R κ : Type*} [Ring R] {N₀ N t : ℕ} (hle : N₀ ≤ N)
    {c : (Fin N → R) → κ} {col : κ} {x : Fin t → Fin N₀ → R}
    (hx_li : LinearIndependent R x)
    (hx_mono : ∀ y ∈ echelonSkeleton (R := R) x, c (zeroExtendLinearMap R N₀ N y) = col) :
    ∃ x' : Fin t → Fin N → R,
      LinearIndependent R x' ∧ ∀ z ∈ echelonSkeleton (R := R) x', c z = col := by
  let emb : (Fin N₀ → R) →ₗ[R] (Fin N → R) := zeroExtendLinearMap R N₀ N
  have hemb_inj : Function.Injective emb := zeroExtendLinearMap_injective R hle
  refine ⟨emb ∘ x, hx_li.map' emb (LinearMap.ker_eq_bot.mpr hemb_inj), fun z hz ↦ ?_⟩
  rw [← image_echelonSkeleton_linearMap emb x] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact hx_mono y hy

private lemma exists_mono_echelonSkeleton_multicolor_base (R : Type*) [Ring R] [Finite R] :
    ∀ (S : ℕ) {r : ℕ} (t : Fin r → ℕ), (∑ col : Fin r, t col) = S →
      ∃ N : ℕ, ∀ c : (Fin N → R) → Fin r,
        ∃ (col : Fin r) (x : Fin (t col) → Fin N → R),
          LinearIndependent R x ∧ ∀ y ∈ echelonSkeleton (R := R) x, c y = col := by
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ih =>
    intro r t hS
    by_cases hr : r = 0
    · subst hr
      exact ⟨0, fun c ↦ Fin.elim0 (c 0)⟩
    by_cases hzero : ∃ col : Fin r, t col = 0
    · obtain ⟨col, hcol⟩ := hzero
      refine ⟨0, fun _ ↦ ⟨col, fun i ↦ Fin.elim0 (Fin.cast hcol i), ?_, fun y hy ↦ ?_⟩⟩
      · rw [Fintype.linearIndependent_iff]; intro g _ i; exact Fin.elim0 (Fin.cast hcol i)
      · obtain ⟨i, _, _⟩ := mem_echelonSkeleton_iff.mp hy; exact Fin.elim0 (Fin.cast hcol i)
    push Not at hzero
    have hpos : ∀ col : Fin r, 1 ≤ t col := fun col ↦ Nat.one_le_iff_ne_zero.mpr (hzero col)
    have hstep : ∀ k : Fin r,
        ∃ M : ℕ, ∀ c : (Fin M → R) → Fin r,
          ∃ (col : Fin r) (x : Fin (Function.update t k (t k - 1) col) → Fin M → R),
            LinearIndependent R x ∧ ∀ y ∈ echelonSkeleton (R := R) x, c y = col := fun k ↦ by
      have hlt : ∑ col : Fin r, Function.update t k (t k - 1) col < S := by
        rw [← hS, ← Finset.add_sum_erase Finset.univ (Function.update t k (t k - 1))
          (Finset.mem_univ k), ← Finset.add_sum_erase Finset.univ t (Finset.mem_univ k),
          Function.update_self]
        have htail : ∑ col ∈ Finset.univ.erase k, Function.update t k (t k - 1) col =
            ∑ col ∈ Finset.univ.erase k, t col :=
          Finset.sum_congr rfl fun col hcol ↦
            Function.update_of_ne (Finset.mem_erase.mp hcol).1 _ t
        rw [htail]; have hk := hpos k; omega
      exact ih _ hlt (Function.update t k (t k - 1)) rfl
    choose M hM using hstep
    let T : ℕ := Finset.univ.sup M
    have hM_le_T : ∀ k : Fin r, M k ≤ T := fun k ↦ Finset.le_sup (f := M) (Finset.mem_univ k)
    obtain ⟨N, hN⟩ :=
      Combinatorics.Subspace.exists_mono_in_high_dimension_fin R (Fin r) (Fin (T + 1))
    refine ⟨N, fun c ↦ ?_⟩
    obtain ⟨l, col₀, hl⟩ := hN c
    obtain ⟨hdecomp, p, hp_one, hp_zero, hp_a0⟩ := subspace_affine_decomp (R := R) l
    let x₀ : Fin N → R := l (Pi.single 0 1)
    have hx₀_eq : x₀ = l 0 + subspaceDir l 0 := by
      have hsum : ∑ i : Fin (T + 1),
          (Pi.single 0 (1 : R) : Fin (T + 1) → R) i • subspaceDir l i = subspaceDir l 0 :=
        (Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
          (fun h ↦ absurd (Finset.mem_univ 0) h)).trans (by simp)
      simpa [x₀, hsum] using hdecomp (Pi.single 0 1)
    have hx₀_p0 : x₀ (p 0) = 1 := by
      rw [hx₀_eq, Pi.add_apply, hp_a0 0, zero_add]; exact hp_one 0
    have hl_cons : ∀ w : Fin T → R,
        x₀ + ∑ i : Fin T, w i • subspaceDir l i.succ = l (Fin.cons 1 w) := fun w ↦ by
      rw [hdecomp (Fin.cons 1 w), Fin.sum_univ_succ, Fin.cons_zero, one_smul, ← add_assoc,
        ← hx₀_eq]
      congr 1
    let φ : (Fin (M col₀) → R) →ₗ[R] (Fin N → R) :=
      { toFun := fun w ↦ ∑ i : Fin (M col₀), w i • subspaceDir l (Fin.castLE (hM_le_T col₀) i).succ
        map_add' := fun w₁ w₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun s w ↦ by simp [mul_smul, Finset.smul_sum] }
    have hφ_inj : Function.Injective φ := fun w₁ w₂ hw ↦ by
      ext i
      let idx : Fin (T + 1) := (Fin.castLE (hM_le_T col₀) i).succ
      have heval : ∀ w : Fin (M col₀) → R, φ w (p idx) = w i := fun w ↦ by
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by
          rw [hp_zero idx _ (fun heq ↦ hji (Fin.castLE_injective _ (Fin.succ_injective _ heq))),
            mul_zero]) (fun h ↦ absurd (Finset.mem_univ i) h), hp_one idx, mul_one]
      rw [← heval w₁, ← heval w₂, hw]
    have hφ_p0 : ∀ w : Fin (M col₀) → R, φ w (p 0) = 0 := fun w ↦ by
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hp_zero 0 _ (Fin.succ_ne_zero _), mul_zero]
    have hφ_shift_color : ∀ w : Fin (M col₀) → R, c (x₀ + φ w) = col₀ := fun w ↦ by
      let w' : Fin T → R := zeroExtendLinearMap R (M col₀) T w
      have hsum : φ w = ∑ j : Fin T, w' j • subspaceDir l j.succ := by
        symm
        let emb : Fin (M col₀) ↪ Fin T :=
          ⟨Fin.castLE (hM_le_T col₀), Fin.castLE_injective (hM_le_T col₀)⟩
        have hsub : ∑ j : Fin T, w' j • subspaceDir l j.succ =
            ∑ j ∈ Finset.univ.map emb, w' j • subspaceDir l j.succ := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          have hnot : ¬ j.1 < M col₀ := fun hlt ↦
            hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [w', zeroExtendLinearMap, hnot]
        rw [hsub, Finset.sum_map]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [w', emb, zeroExtendLinearMap, i.isLt]
      rw [hsum, hl_cons w']
      exact hl (Fin.cons 1 w')
    obtain ⟨col₁, y', hy'_li, hy'_mono⟩ := hM col₀ (fun w ↦ c (φ w))
    let y : Fin (Function.update t col₀ (t col₀ - 1) col₁) → Fin N → R := φ ∘ y'
    have hy_li : LinearIndependent R y := hy'_li.map' φ (LinearMap.ker_eq_bot.mpr hφ_inj)
    have hy_mono : ∀ z ∈ echelonSkeleton (R := R) y, c z = col₁ := fun z hz ↦ by
      rw [← image_echelonSkeleton_linearMap φ y'] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      exact hy'_mono z' hz'
    by_cases hcol : col₁ = col₀
    · subst hcol
      have hlen : t col₁ = Function.update t col₁ (t col₁ - 1) col₁ + 1 := by
        rw [Function.update_self]; have := hpos col₁; omega
      let xy : Fin (Function.update t col₁ (t col₁ - 1) col₁ + 1) → Fin N → R := Fin.cons x₀ y
      have hcons_li : LinearIndependent R xy :=
        linearIndependent_cons_of_eval_one_zero hy_li (p 0) hx₀_p0 (fun i ↦ hφ_p0 (y' i))
      refine ⟨col₁, xy ∘ finCongr hlen, hcons_li.comp _ (finCongr hlen).injective, fun z hz ↦ ?_⟩
      rw [echelonSkeleton_comp_finCongr] at hz
      rcases mem_echelonSkeleton_cons_cases hz with ⟨d, rfl⟩ | hmem
      · rw [show ∑ j, d j • y j = φ (∑ j, d j • y' j) by simp [y, map_sum, map_smul]]
        exact hφ_shift_color _
      · exact hy_mono z hmem
    · have hlen : t col₁ = Function.update t col₀ (t col₀ - 1) col₁ :=
        (Function.update_of_ne hcol _ t).symm
      refine ⟨col₁, y ∘ finCongr hlen, hy_li.comp _ (finCongr hlen).injective, fun z hz ↦ ?_⟩
      rw [echelonSkeleton_comp_finCongr] at hz
      exact hy_mono z hz

/-- **Multicolor Homogeneous Echelon-Skeleton Ramsey Theorem** over any finite ring `R`:
for every finite palette `Fin r` and per-color target lengths `t : Fin r → ℕ`, there exists `N₀`
such that for all `N ≥ N₀` and every coloring `c : (Fin N → R) → Fin r`, there exist a color `col`
and an `R`-linearly independent tuple `x : Fin (t col) → Fin N → R` whose entire echelon skeleton
is `col`-monochromatic. -/
theorem exists_mono_echelonSkeleton_multicolor (R : Type*) [Ring R] [Finite R]
    {r : ℕ} (t : Fin r → ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ c : (Fin N → R) → Fin r,
      ∃ (col : Fin r) (x : Fin (t col) → Fin N → R),
        LinearIndependent R x ∧ ∀ y ∈ echelonSkeleton (R := R) x, c y = col := by
  obtain ⟨N₀, hN₀⟩ := exists_mono_echelonSkeleton_multicolor_base R (∑ col : Fin r, t col) t rfl
  refine ⟨N₀, fun N hle c ↦ ?_⟩
  obtain ⟨col, x, hx_li, hx_mono⟩ := hN₀ (fun u ↦ c (zeroExtendLinearMap R N₀ N u))
  obtain ⟨x', hx'_li, hx'_mono⟩ := lift_mono_echelonSkeleton_of_le hle hx_li hx_mono
  exact ⟨col, x', hx'_li, hx'_mono⟩

/-- **Homogeneous Echelon-Skeleton Ramsey Theorem** over any finite ring `R`: for every finite
color type `κ` and length `t`, there exists `N₀` such that for all `N ≥ N₀` and every coloring
`c : (Fin N → R) → κ`, there exist a color `col` and an `R`-linearly independent tuple
`x : Fin t → Fin N → R` such that `c y = col` for every `y ∈ Combinatorics.echelonSkeleton x`. -/
theorem exists_mono_echelonSkeleton (R κ : Type*) [Ring R] [Finite R] [Finite κ] (t : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ c : (Fin N → R) → κ,
      ∃ (col : κ) (x : Fin t → Fin N → R),
        LinearIndependent R x ∧ ∀ y ∈ echelonSkeleton (R := R) x, c y = col := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨N₀, hN₀⟩ := exists_mono_echelonSkeleton_multicolor R (fun _ : Fin r ↦ t)
  refine ⟨N₀, fun N hle c ↦ ?_⟩
  obtain ⟨col, x, hx_li, hx_mono⟩ := hN₀ N hle (e ∘ c)
  exact ⟨e.symm col, x, hx_li, fun y hy ↦ e.injective (by simpa using hx_mono y hy)⟩

/-- The canonical dimension threshold for monochromatic homogeneous echelon skeletons of length `t`
under `r`-colorings of `Fin N → R` over a finite ring `R`. -/
noncomputable def echelonRamseyThreshold (R : Type*) [Ring R] [Finite R] (r t : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_mono_echelonSkeleton R (Fin r) t)

/-- Definitional equality for `Combinatorics.echelonRamseyThreshold`. -/
lemma echelonRamseyThreshold_def (R : Type*) [Ring R] [Finite R] (r t : ℕ) :
    echelonRamseyThreshold R r t =
      @Nat.find _ (Classical.decPred _) (exists_mono_echelonSkeleton R (Fin r) t) := by rfl

/-- Attainment above `Combinatorics.echelonRamseyThreshold`: every
`N ≥ echelonRamseyThreshold R r t` forces a monochromatic linearly independent echelon skeleton
of length `t` under any `r`-coloring of `Fin N → R`. -/
theorem exists_mono_echelonSkeleton_of_ge_threshold {R : Type*} [Ring R] [Finite R]
    {r t N : ℕ} (hN : echelonRamseyThreshold R r t ≤ N) (c : (Fin N → R) → Fin r) :
    ∃ (col : Fin r) (x : Fin t → Fin N → R),
      LinearIndependent R x ∧ ∀ y ∈ echelonSkeleton (R := R) x, c y = col :=
  @Nat.find_spec _ (Classical.decPred _) (exists_mono_echelonSkeleton R (Fin r) t) N hN c

/-- Exact threshold characterization of `Combinatorics.echelonRamseyThreshold`:
`echelonRamseyThreshold R r t ≤ N` iff every `r`-coloring of `Fin N → R` admits a monochromatic
linearly independent echelon skeleton of length `t`. -/
theorem echelonRamseyThreshold_le_iff {R : Type*} [Ring R] [Finite R] {r t N : ℕ} :
    echelonRamseyThreshold R r t ≤ N ↔
      ∀ c : (Fin N → R) → Fin r,
        ∃ (col : Fin r) (x : Fin t → Fin N → R),
          LinearIndependent R x ∧ ∀ y ∈ echelonSkeleton (R := R) x, c y = col := by
  refine ⟨fun hN c ↦ exists_mono_echelonSkeleton_of_ge_threshold hN c, fun hN ↦ ?_⟩
  rw [echelonRamseyThreshold_def]
  refine @Nat.find_min' _ (Classical.decPred _) (exists_mono_echelonSkeleton R (Fin r) t) N
    fun M hle c ↦ ?_
  obtain ⟨col, x, hx_li, hx_mono⟩ := hN (fun u ↦ c (zeroExtendLinearMap R N M u))
  obtain ⟨x', hx'_li, hx'_mono⟩ := lift_mono_echelonSkeleton_of_le hle hx_li hx_mono
  exact ⟨col, x', hx'_li, hx'_mono⟩

/-- Boundary evaluation at `r = 0`: `echelonRamseyThreshold R 0 t = 0`. -/
@[simp, grind =]
theorem echelonRamseyThreshold_zero_left (R : Type*) [Ring R] [Finite R] (t : ℕ) :
    echelonRamseyThreshold R 0 t = 0 :=
  Nat.eq_zero_of_le_zero (echelonRamseyThreshold_le_iff.mpr fun c ↦ Fin.elim0 (c 0))

/-- Boundary evaluation at `t = 0`: `echelonRamseyThreshold R r 0 = 0`. -/
@[simp, grind =]
theorem echelonRamseyThreshold_zero_right (R : Type*) [Ring R] [Finite R] (r : ℕ) :
    echelonRamseyThreshold R r 0 = 0 :=
  Nat.eq_zero_of_le_zero (echelonRamseyThreshold_le_iff.mpr fun c ↦
    ⟨c 0, Fin.elim0, linearIndependent_empty_type, fun y hy ↦ by simp at hy⟩)

/-- Exact `1`-color evaluation over any nontrivial finite ring `R`:
`echelonRamseyThreshold R 1 t = t`. -/
@[simp, grind =]
theorem echelonRamseyThreshold_one_left (R : Type*) [Ring R] [Finite R] [Nontrivial R]
    (t : ℕ) :
    echelonRamseyThreshold R 1 t = t := by
  apply le_antisymm
  · rw [echelonRamseyThreshold_le_iff]
    intro c
    let std : Fin t → Fin t → R := fun i ↦ Pi.single i 1
    have hli : LinearIndependent R std :=
      linearIndependent_of_unit_pivot id (fun i ↦ by simp [std])
        (fun i j hij ↦ by simp [std, ne_of_gt hij])
    exact ⟨0, std, hli, fun y _ ↦ Fin.ext (by omega)⟩
  · by_contra hlt
    have hle : echelonRamseyThreshold R 1 t ≤ t - 1 := by omega
    obtain ⟨_, x, hx_li, _⟩ :=
      exists_mono_echelonSkeleton_of_ge_threshold (N := t - 1) hle (fun _ ↦ 0)
    let φ : (Fin t → R) → (Fin (t - 1) → R) := fun g ↦ ∑ i : Fin t, g i • x i
    have hφ_inj : Function.Injective φ := by
      intro g₁ g₂ h
      have hcard_eq :
          Finsupp.linearCombination R x (Finsupp.equivFunOnFinite.symm g₁) =
          Finsupp.linearCombination R x (Finsupp.equivFunOnFinite.symm g₂) := by
        simpa [φ, Finsupp.linearCombination_apply, Finsupp.sum_fintype] using h
      exact Finsupp.equivFunOnFinite.symm.injective (hx_li hcard_eq)
    have hcard : Nat.card (Fin t → R) ≤ Nat.card (Fin (t - 1) → R) :=
      Nat.card_le_card_of_injective φ hφ_inj
    simp only [Nat.card_fun, Nat.card_fin] at hcard
    have hR : 1 < Nat.card R := Finite.one_lt_card
    have ht_pos : 0 < t := by omega
    have hpow : (Nat.card R) ^ (t - 1) < (Nat.card R) ^ t :=
      Nat.pow_lt_pow_right hR (by omega)
    omega

/-- Monotonicity of `Combinatorics.echelonRamseyThreshold` in the skeleton length `t`. -/
theorem echelonRamseyThreshold_mono_right {R : Type*} [Ring R] [Finite R] {r t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) :
    echelonRamseyThreshold R r t₁ ≤ echelonRamseyThreshold R r t₂ := by
  rw [echelonRamseyThreshold_le_iff]
  intro c
  obtain ⟨col, x, hx_li, hx_mono⟩ := exists_mono_echelonSkeleton_of_ge_threshold le_rfl c
  exact ⟨col, x ∘ Fin.castLE ht, hx_li.comp (Fin.castLE ht) (Fin.castLE_injective ht),
    fun y hy ↦ hx_mono y (echelonSkeleton_mono_castLE ht x hy)⟩

/-- Monotonicity of `Combinatorics.echelonRamseyThreshold` in the color count `r`. -/
theorem echelonRamseyThreshold_mono_left {R : Type*} [Ring R] [Finite R] {r₁ r₂ t : ℕ}
    (hr : r₁ ≤ r₂) :
    echelonRamseyThreshold R r₁ t ≤ echelonRamseyThreshold R r₂ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  rw [echelonRamseyThreshold_le_iff]
  intro c
  obtain ⟨col, x, hx_li, hx_mono⟩ :=
    exists_mono_echelonSkeleton_of_ge_threshold le_rfl (fun v ↦ Fin.castLE hr (c v))
  let y₀ : Fin (echelonRamseyThreshold R r₂ t) → R := x ⟨0, ht⟩
  have hcol : Fin.castLE hr (c y₀) = col := hx_mono y₀ (mem_echelonSkeleton_self x ⟨0, ht⟩)
  exact ⟨c y₀, x, hx_li, fun y hy ↦ Fin.castLE_injective hr ((hx_mono y hy).trans hcol.symm)⟩

end EchelonSkeletonRamsey

end Combinatorics

/-! ### 3. Ring-General Monochromatic Solutions from Rado's Columns Condition -/

namespace Matrix

section RingGeneralColumnsRamsey

/-- Over any finite commutative ring `R`, at any dimension
`N ≥ Combinatorics.echelonRamseyThreshold R r m`, every `r`-coloring of `Fin N → R` admits a
monochromatic solution `y : Fin m → Fin N → R` to `A y = 0` inside the echelon skeleton of an
`R`-linearly independent tuple `x : Fin m → Fin N → R` whenever `A.SatisfiesColumnsCondition`. -/
theorem exists_mono_echelonSkeleton_sol_of_satisfiesColumnsCondition
    {R k : Type*} [CommRing R] [Finite R] {m r N : ℕ}
    (hN : Combinatorics.echelonRamseyThreshold R r m ≤ N)
    {A : Matrix k (Fin m) R} (hA : A.SatisfiesColumnsCondition)
    (c : (Fin N → R) → Fin r) :
    ∃ (col : Fin r) (x : Fin m → Fin N → R) (y : Fin m → Fin N → R),
      LinearIndependent R x ∧
      (∀ j : Fin m, y j ∈ Combinatorics.echelonSkeleton (R := R) x) ∧
      (∀ j : Fin m, c (y j) = col) ∧
      ∀ i : k, ∑ j : Fin m, A i j • y j = 0 := by
  obtain ⟨col, x, hx_li, hx_mono⟩ := Combinatorics.exists_mono_echelonSkeleton_of_ge_threshold hN c
  obtain ⟨y, hy_mem, hy_sol⟩ := exists_sol_in_echelonSkeleton hA x
  exact ⟨col, x, y, hx_li, hy_mem, fun j ↦ hx_mono (y j) (hy_mem j), hy_sol⟩

/-- Uniform ring-general monochromatic nonzero solution existence: for any nontrivial finite
commutative ring `R`, color count `r`, and column count `m`, there exists a dimension `N₀`
(depending only on `R`, `r`, and `m`) such that for every `N ≥ N₀`, every matrix
`A : Matrix k (Fin m) R` satisfying `A.SatisfiesColumnsCondition`, and every `r`-coloring
`c : (Fin N → R) → Fin r`, there exists a monochromatic nonzero solution `y : Fin m → Fin N → R`
to `A y = 0`. -/
theorem exists_mono_nonzero_sol_of_satisfiesColumnsCondition
    (R : Type*) [CommRing R] [Finite R] [Nontrivial R] (r m : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {k : Type*} (A : Matrix k (Fin m) R),
      A.SatisfiesColumnsCondition → ∀ c : (Fin N → R) → Fin r,
        ∃ (col : Fin r) (y : Fin m → Fin N → R),
          (∀ j : Fin m, y j ≠ 0) ∧ (∀ j : Fin m, c (y j) = col) ∧
          ∀ i : k, ∑ j : Fin m, A i j • y j = 0 := by
  refine ⟨Combinatorics.echelonRamseyThreshold R r m, fun N hN k A hA c ↦ ?_⟩
  obtain ⟨col, x, y, hx_li, hy_mem, hy_col, hy_sol⟩ :=
    exists_mono_echelonSkeleton_sol_of_satisfiesColumnsCondition hN hA c
  exact ⟨col, y,
    fun j ↦ Combinatorics.echelonSkeleton_ne_zero_of_linearIndependent hx_li (hy_mem j),
    hy_col, hy_sol⟩

/-- Modular order-`n` monochromatic solution existence: for `n ≥ 1` (`[NeZero n]`), at any dimension
`N ≥ Combinatorics.echelonRamseyThreshold (ZMod n) r m`, every `r`-coloring of `Fin N → ZMod n`
and every matrix `A : Matrix k (Fin m) (ZMod n)` satisfying `A.SatisfiesColumnsCondition` admit a
monochromatic solution `y : Fin m → Fin N → ZMod n` whose entries all have exact additive order
`n`. -/
theorem exists_mono_addOrderOf_sol_of_satisfiesColumnsCondition_zmod
    {k : Type*} {n r m N : ℕ} [NeZero n]
    (hN : Combinatorics.echelonRamseyThreshold (ZMod n) r m ≤ N)
    {A : Matrix k (Fin m) (ZMod n)} (hA : A.SatisfiesColumnsCondition)
    (c : (Fin N → ZMod n) → Fin r) :
    ∃ (col : Fin r) (y : Fin m → Fin N → ZMod n),
      (∀ j : Fin m, addOrderOf (y j) = n) ∧ (∀ j : Fin m, c (y j) = col) ∧
      ∀ i : k, ∑ j : Fin m, A i j • y j = 0 := by
  obtain ⟨col, x, y, hx_li, hy_mem, hy_col, hy_sol⟩ :=
    exists_mono_echelonSkeleton_sol_of_satisfiesColumnsCondition hN hA c
  exact ⟨col, y,
    fun j ↦ Combinatorics.addOrderOf_eq_of_mem_echelonSkeleton_zmod hx_li (hy_mem j),
    hy_col, hy_sol⟩

end RingGeneralColumnsRamsey

/-! ### 4. Vector-Space Partition Regularity and Finite-Field Rado's Theorem -/

section FiniteFieldRado

section VectorSpacePRDefs
variable {k m F : Type*} [Field F] [Fintype m]

/-- A matrix `A : Matrix k m F` over a field `F` is vector-space partition regular if for every
positive number of colors `r ≥ 1`, there exists `N₀` such that for all `N ≥ N₀` and every
`r`-coloring `c : (Fin N → F) → Fin r`, there exists a monochromatic nonzero solution
`y : m → Fin N → F` to `∀ i, ∑ j, A i j • y j = 0`. -/
def IsVectorSpacePartitionRegular (A : Matrix k m F) : Prop :=
  ∀ (r : ℕ), 1 ≤ r → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ c : (Fin N → F) → Fin r,
    ∃ (col : Fin r) (y : m → Fin N → F),
      (∀ j : m, y j ≠ 0) ∧ (∀ j : m, c (y j) = col) ∧ ∀ i : k, ∑ j : m, A i j • y j = 0

/-- Definitional equality for `Matrix.IsVectorSpacePartitionRegular`. -/
lemma isVectorSpacePartitionRegular_def (A : Matrix k m F) :
    A.IsVectorSpacePartitionRegular =
      (∀ (r : ℕ), 1 ≤ r → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ c : (Fin N → F) → Fin r,
        ∃ (col : Fin r) (y : m → Fin N → F),
          (∀ j : m, y j ≠ 0) ∧ (∀ j : m, c (y j) = col) ∧
          ∀ i : k, ∑ j : m, A i j • y j = 0) := by rfl

/-- Unfolding equivalence for `Matrix.IsVectorSpacePartitionRegular`. -/
@[simp, grind =]
lemma isVectorSpacePartitionRegular_iff {A : Matrix k m F} :
    A.IsVectorSpacePartitionRegular ↔
      ∀ (r : ℕ), 1 ≤ r → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ c : (Fin N → F) → Fin r,
        ∃ (col : Fin r) (y : m → Fin N → F),
          (∀ j : m, y j ≠ 0) ∧ (∀ j : m, c (y j) = col) ∧
          ∀ i : k, ∑ j : m, A i j • y j = 0 := by rfl

/-- Vector-space partition regularity is equivalent to the same condition for partial colorings of
the nonzero vectors `{v : Fin N → F // v ≠ 0}`. -/
theorem isVectorSpacePartitionRegular_iff_nonzero_coloring {A : Matrix k m F} :
    A.IsVectorSpacePartitionRegular ↔
      ∀ (r : ℕ), 1 ≤ r → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ c : {v : Fin N → F // v ≠ 0} → Fin r,
        ∃ (col : Fin r) (y : m → Fin N → F) (hy : ∀ j : m, y j ≠ 0),
          (∀ j : m, c ⟨y j, hy j⟩ = col) ∧ ∀ i : k, ∑ j : m, A i j • y j = 0 := by
  classical
  constructor
  · intro hA r hr
    obtain ⟨N₀, hN₀⟩ := hA r hr
    refine ⟨N₀, fun N hle c ↦ ?_⟩
    let c' : (Fin N → F) → Fin r := fun v ↦ if hv : v ≠ 0 then c ⟨v, hv⟩ else ⟨0, hr⟩
    obtain ⟨col, y, hy_ne, hy_col, hy_sol⟩ := hN₀ N hle c'
    exact ⟨col, y, hy_ne, fun j ↦ by simpa [c', hy_ne j] using hy_col j, hy_sol⟩
  · intro hA r hr
    obtain ⟨N₀, hN₀⟩ := hA r hr
    refine ⟨N₀, fun N hle c ↦ ?_⟩
    obtain ⟨col, y, hy_ne, hy_col, hy_sol⟩ := hN₀ N hle (fun v ↦ c v.1)
    exact ⟨col, y, hy_ne, hy_col, hy_sol⟩

/-- Palette normalization for `Matrix.IsVectorSpacePartitionRegular`: equivalence with arbitrary
nonempty finite color types `κ`. -/
theorem isVectorSpacePartitionRegular_iff_forall_finite {A : Matrix k m F} :
    A.IsVectorSpacePartitionRegular ↔
      ∀ (κ : Type) [Finite κ] [Nonempty κ], ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ c : (Fin N → F) → κ,
        ∃ (col : κ) (y : m → Fin N → F),
          (∀ j : m, y j ≠ 0) ∧ (∀ j : m, c (y j) = col) ∧ ∀ i : k, ∑ j : m, A i j • y j = 0 := by
  constructor
  · intro hA κ _ hne
    obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
    have hr : 1 ≤ r := Fin.pos (e hne.some)
    obtain ⟨N₀, hN₀⟩ := hA r hr
    refine ⟨N₀, fun N hle c ↦ ?_⟩
    obtain ⟨col, y, hy_ne, hy_col, hy_sol⟩ := hN₀ N hle (e ∘ c)
    exact ⟨e.symm col, y, hy_ne, fun j ↦ e.injective (by simpa using hy_col j), hy_sol⟩
  · intro hA r hr
    have hne : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    exact hA (Fin r)

private lemma isVectorSpacePartitionRegular_submatrix_of_equiv {m' : Type*} [Fintype m']
    (A : Matrix k m F) (e : m' ≃ m) (hA : A.IsVectorSpacePartitionRegular) :
    (A.submatrix id e).IsVectorSpacePartitionRegular := by
  intro r hr
  obtain ⟨N₀, hN₀⟩ := hA r hr
  refine ⟨N₀, fun N hle c ↦ ?_⟩
  obtain ⟨col, y, hy_ne, hy_col, hy_sol⟩ := hN₀ N hle c
  refine ⟨col, y ∘ e, fun j ↦ hy_ne (e j), fun j ↦ hy_col (e j), fun i ↦ ?_⟩
  simpa [submatrix_apply, Function.comp_apply] using
    (Equiv.sum_comp e (fun j ↦ A i j • y j)).trans (hy_sol i)

/-- Column-permutation invariance of `Matrix.IsVectorSpacePartitionRegular` along `e : m' ≃ m`. -/
theorem isVectorSpacePartitionRegular_submatrix_equiv_iff {m' : Type*} [Fintype m']
    (A : Matrix k m F) (e : m' ≃ m) :
    (A.submatrix id e).IsVectorSpacePartitionRegular ↔ A.IsVectorSpacePartitionRegular := by
  refine ⟨fun h ↦ ?_, isVectorSpacePartitionRegular_submatrix_of_equiv A e⟩
  have h' := isVectorSpacePartitionRegular_submatrix_of_equiv (A.submatrix id e) e.symm h
  have hback : (A.submatrix id e).submatrix id e.symm = A := by ext i j; simp
  rwa [hback] at h'

/-- Row-operation invariance of `Matrix.IsVectorSpacePartitionRegular` under invertible
left-multiplication by `P : (Matrix k k F)ˣ`. -/
theorem isVectorSpacePartitionRegular_mul_unit_iff [Fintype k] [DecidableEq k]
    (P : (Matrix k k F)ˣ) (A : Matrix k m F) :
    ((P : Matrix k k F) * A).IsVectorSpacePartitionRegular ↔ A.IsVectorSpacePartitionRegular := by
  have hsol_iff : ∀ {N : ℕ} (y : m → Fin N → F),
      (∀ i : k, ∑ j : m, ((P : Matrix k k F) * A) i j • y j = 0) ↔
        ∀ i : k, ∑ j : m, A i j • y j = 0 := by
    intro N y
    have hmul : ∀ (B : Matrix k k F) (C : Matrix k m F) (i : k),
        ∑ j : m, (B * C) i j • y j = ∑ l : k, B i l • ∑ j : m, C l j • y j := fun B C i ↦ by
      simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_comm
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · have h1 := hmul (↑P⁻¹ : Matrix k k F) ((P : Matrix k k F) * A) i
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at h1
      rw [h1]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [h l, smul_zero]
    · rw [hmul (P : Matrix k k F) A i]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [h l, smul_zero]
  simp only [isVectorSpacePartitionRegular_iff, hsol_iff]

/-- Nonzero scalar-multiple invariance of `Matrix.IsVectorSpacePartitionRegular`. -/
theorem isVectorSpacePartitionRegular_smul_iff {a : F} (ha : a ≠ 0) (A : Matrix k m F) :
    (a • A).IsVectorSpacePartitionRegular ↔ A.IsVectorSpacePartitionRegular := by
  have hsol_iff : ∀ {N : ℕ} (y : m → Fin N → F),
      (∀ i : k, ∑ j : m, (a • A) i j • y j = 0) ↔ ∀ i : k, ∑ j : m, A i j • y j = 0 := by
    intro N y
    refine forall_congr' fun i ↦ ?_
    have heq : (∑ j : m, (a • A) i j • y j) = a • ∑ j : m, A i j • y j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_smul]
    rw [heq, smul_eq_zero, or_iff_right ha]
  simp only [isVectorSpacePartitionRegular_iff, hsol_iff]

end VectorSpacePRDefs

/-- **Bergelson–Deuber–Hindman Finite-Field Rado Theorem**: a matrix `A : Matrix k m F` over a
finite field `F` (`[Fintype m]`) is vector-space partition regular if and only if it satisfies
Rado's columns condition over `F`. -/
theorem isVectorSpacePartitionRegular_iff_satisfiesColumnsCondition
    {k m F : Type*} [Field F] [Finite F] [Fintype m] {A : Matrix k m F} :
    A.IsVectorSpacePartitionRegular ↔ A.SatisfiesColumnsCondition := by
  classical
  constructor
  · intro hA
    cases nonempty_fintype F
    let r : ℕ := Fintype.card F
    have hr : 1 ≤ r := Fintype.card_pos
    let e : F ≃ Fin r := Fintype.equivFin F
    obtain ⟨N₀, hN₀⟩ := hA r hr
    obtain ⟨col, y, hy_ne, hy_col, hy_sol⟩ :=
      hN₀ N₀ le_rfl (fun v : Fin N₀ → F ↦ e (Combinatorics.leadingCoeff v))
    exact satisfiesColumnsCondition_of_exists_leadingCoeff_mono_nonzero_sol y hy_ne
      (fun j₁ j₂ ↦ e.injective ((hy_col j₁).trans (hy_col j₂).symm)) hy_sol
  · intro hA
    let e : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
    have hA' : (A.submatrix id e).SatisfiesColumnsCondition :=
      (satisfiesColumnsCondition_submatrix_equiv_iff A e).mpr hA
    rw [← isVectorSpacePartitionRegular_submatrix_equiv_iff A e]
    intro r _
    obtain ⟨N₀, hN₀⟩ :=
      exists_mono_nonzero_sol_of_satisfiesColumnsCondition F r (Fintype.card m)
    exact ⟨N₀, fun N hle c ↦ hN₀ N hle (A.submatrix id e) hA' c⟩

/-- Single-equation specialization of finite-field Rado's theorem: for nonzero coefficients
`c : m → F` over a finite field `F` (`[Fintype m] [Nonempty m]`), `singleEqMatrix c` is
vector-space partition regular iff some nonempty subset `J : Finset m` satisfies
`∑ j ∈ J, c j = 0`. -/
theorem isVectorSpacePartitionRegular_singleEqMatrix_iff {m F : Type*} [Field F] [Finite F]
    [Fintype m] [Nonempty m] {c : m → F} (hc : ∀ j : m, c j ≠ 0) :
    (singleEqMatrix c).IsVectorSpacePartitionRegular ↔
      ∃ J : Finset m, J.Nonempty ∧ ∑ j ∈ J, c j = 0 :=
  isVectorSpacePartitionRegular_iff_satisfiesColumnsCondition.trans
    (satisfiesColumnsCondition_singleEqMatrix_iff hc)

/-! ### 5. Nontrivial Finite-Field Witnesses -/

section Witnesses

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Schur's matrix `[1, 1, -1]` is vector-space partition regular over `ZMod 3`. -/
theorem isVectorSpacePartitionRegular_schurMatrix_zmod3 :
    (schurMatrix (ZMod 3)).IsVectorSpacePartitionRegular := by
  rw [schurMatrix_def, isVectorSpacePartitionRegular_singleEqMatrix_iff]
  · exact ⟨{0, 2}, by decide, by rw [Finset.sum_pair (by decide)]; decide⟩
  · intro j; fin_cases j <;> decide

/-- The double-value matrix `[2, -1]` is not vector-space partition regular over `ZMod 3`. -/
theorem not_isVectorSpacePartitionRegular_doubleValueMatrix_zmod3 :
    ¬ (doubleValueMatrix (ZMod 3)).IsVectorSpacePartitionRegular := by
  rw [doubleValueMatrix_def, isVectorSpacePartitionRegular_singleEqMatrix_iff]
  · rintro ⟨J, hne, hsum⟩
    by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
    · rw [show J = {0, 1} by ext j; fin_cases j <;> simp [h0, h1],
        Finset.sum_pair (by decide)] at hsum; exact absurd hsum (by decide)
    · rw [show J = {0} by ext j; fin_cases j <;> simp [h0, h1],
        Finset.sum_singleton] at hsum; exact absurd hsum (by decide)
    · rw [show J = {1} by ext j; fin_cases j <;> simp [h0, h1],
        Finset.sum_singleton] at hsum; exact absurd hsum (by decide)
    · obtain ⟨j, hj⟩ := hne; fin_cases j; exacts [h0 hj, h1 hj]
  · intro j; fin_cases j <;> decide

/-- Separation witness for `Matrix.IsVectorSpacePartitionRegular` on
`Matrix Unit (Fin 2) (ZMod 3)`. -/
theorem exists_nontrivial_isVectorSpacePartitionRegular_separation :
    Nontrivial (Fin 2) ∧ Nontrivial (ZMod 3) ∧
      (∃ A : Matrix Unit (Fin 2) (ZMod 3), A.IsVectorSpacePartitionRegular) ∧
      (∃ B : Matrix Unit (Fin 2) (ZMod 3), ¬ B.IsVectorSpacePartitionRegular) := by
  refine ⟨inferInstance, inferInstance, ⟨singleEqMatrix (![1, -1] : Fin 2 → ZMod 3), ?_⟩,
    ⟨doubleValueMatrix (ZMod 3), not_isVectorSpacePartitionRegular_doubleValueMatrix_zmod3⟩⟩
  rw [isVectorSpacePartitionRegular_singleEqMatrix_iff]
  · exact ⟨{0, 1}, by decide, by rw [Finset.sum_pair (by decide)]; decide⟩
  · intro j; fin_cases j <;> decide

end Witnesses

end FiniteFieldRado

end Matrix
