module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Sort

import PaperLib.Analysis.Convex.Majorization
import PaperLib.Analysis.Convex.SchurConvex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.TFAE
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.DoublyStochasticMatrix
import TauCeti.Analysis.Convex.Majorization
import TauCeti.Analysis.Convex.PermutationOrbit

/-!
# Hardy–Littlewood–Pólya Majorization, Schur–Ostrowski Criterion, and Muirhead's Inequality

This module develops the classical finite-dimensional theory of majorization, doubly stochastic
matrices, Schur convexity, Muirhead's symmetric-mean inequality, Schur's inequality, and weighted
power means in `namespace PaperLib.Analysis.MajorizationEquicont` under standard Lean axioms:

1. **Nonincreasing rearrangement and majorization orders**: `nonincRearrangement`,
   `WeakSubmajorizes` (`x ≺_w y`), and `Majorizes` (`x ≺ y`, active-voice: `Majorizes y x`
   means `y` majorizes `x`), together with rearrangement invariance, `Fin 2` characterization,
   antisymmetry up to permutation, and constant-average majorization.
2. **Robin-Hood `T`-transforms and 4-way Hardy–Littlewood–Pólya equivalence**: `IsRobinHoodStep`,
   `IsRobinHoodChain`, `majorizes_iff_robinHoodChain`, `majorizes_iff_doublyStochastic`,
   `karamata_convexSum_le_of_majorizes`, `majorizes_iff_forall_convex_sum_le`, and
   `hardyLittlewoodPolya_tfae`.
3. **Schur convexity and the Schur–Ostrowski differential criterion**: `IsSchurConvexOn`,
   `IsSchurConcaveOn`, algebraic and monotone closure properties, Karamata separable sums,
   `schurOstrowski_derivCriterion`, and `schurOstrowski_fderivCriterion`.
4. **Muirhead's symmetric-sum theorem (both directions)**: `symmetricMean`,
   `muirhead_symmetricMean_le_of_majorizes`, and the full equivalence
   `muirhead_symmetricMean_le_iff_majorizes`.
5. **Schur's degree-`r` inequality and weighted power-mean monotonicity**:
   `schur_inequality_nonneg`, `schur_inequality_pos`, `weightedPowerMean`, and
   `weightedPowerMean_mono`.
6. **Non-vacuity and sharpness witnesses**: concrete separation and sharpness witnesses across
   majorization, weak submajorization, Schur convexity, Muirhead's inequality, Schur's inequality,
   and weighted power means.
-/

public section

open Filter Finset Function Matrix Topology

namespace PaperLib.Analysis.MajorizationEquicont

/-! ### 1. Nonincreasing Rearrangement and Majorization Orders -/

/-- Nonincreasing rearrangement `x↓` of a finite real vector `x : Fin n → ℝ`,
obtained by composing `x` with its descending sort permutation. -/
@[expose]
noncomputable def nonincRearrangement {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  x ∘ Tuple.sortDesc x

theorem nonincRearrangement_def {n : ℕ} (x : Fin n → ℝ) :
    nonincRearrangement x = x ∘ Tuple.sortDesc x := rfl

private lemma nonincRearrangement_eq_decSort {n : ℕ} (x : Fin n → ℝ) :
    nonincRearrangement x = TauCeti.decSort x :=
  (TauCeti.decSort_eq_comp_sortDesc x).symm

@[simp]
theorem nonincRearrangement_antitone {n : ℕ} (x : Fin n → ℝ) :
    Antitone (nonincRearrangement x) := by
  rw [nonincRearrangement_eq_decSort]; exact TauCeti.decSort_antitone x

@[simp]
theorem nonincRearrangement_comp_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    nonincRearrangement (x ∘ σ) = nonincRearrangement x := by
  simp only [nonincRearrangement_eq_decSort, TauCeti.decSort_comp_perm]

@[simp]
theorem nonincRearrangement_sum_eq {n : ℕ} (x : Fin n → ℝ) :
    ∑ i, nonincRearrangement x i = ∑ i, x i := by
  simp only [nonincRearrangement_eq_decSort, TauCeti.sum_decSort]

theorem nonincRearrangement_eq_self_of_antitone {n : ℕ} {x : Fin n → ℝ} (hx : Antitone x) :
    nonincRearrangement x = x := by
  rw [nonincRearrangement_eq_decSort]; exact TauCeti.decSort_eq_self_of_antitone hx

theorem nonincRearrangement_fin2 (a b : ℝ) :
    nonincRearrangement ![a, b] = ![max a b, min a b] := by
  rw [nonincRearrangement_eq_decSort]; exact TauCeti.decSort_fin2 a b

/-- Weak submajorization (`x ≺_w y`): `WeakSubmajorizes y x` means every top-`k` partial sum
of the nonincreasing rearrangement of `x` is bounded above by that of `y`. -/
def WeakSubmajorizes {n : ℕ} (y x : Fin n → ℝ) : Prop :=
  TauCeti.WeaklySubmajorizedBy x y

theorem weakSubmajorizes_def {n : ℕ} (y x : Fin n → ℝ) :
    WeakSubmajorizes y x ↔
      ∀ k : ℕ, ∑ i : Fin n with i.1 < k, nonincRearrangement x i ≤
        ∑ i : Fin n with i.1 < k, nonincRearrangement y i := by
  rw [WeakSubmajorizes, TauCeti.weaklySubmajorizedBy_def]
  exact forall_congr' fun k ↦ by
    simp only [TauCeti.prefixSum_def, nonincRearrangement_eq_decSort]

theorem weakSubmajorizes_iff {n : ℕ} (y x : Fin n → ℝ) :
    WeakSubmajorizes y x ↔
      ∀ k : ℕ, ∑ i : Fin n with i.1 < k, nonincRearrangement x i ≤
        ∑ i : Fin n with i.1 < k, nonincRearrangement y i :=
  weakSubmajorizes_def y x

theorem WeakSubmajorizes.refl {n : ℕ} (x : Fin n → ℝ) : WeakSubmajorizes x x :=
  TauCeti.WeaklySubmajorizedBy.refl x

@[trans]
theorem WeakSubmajorizes.trans {n : ℕ} {z y x : Fin n → ℝ}
    (hzy : WeakSubmajorizes z y) (hyx : WeakSubmajorizes y x) : WeakSubmajorizes z x :=
  TauCeti.WeaklySubmajorizedBy.trans hyx hzy

theorem WeakSubmajorizes.comp_perm_left {n : ℕ} {y x : Fin n → ℝ}
    (h : WeakSubmajorizes y x) (σ : Equiv.Perm (Fin n)) : WeakSubmajorizes (y ∘ σ) x :=
  TauCeti.WeaklySubmajorizedBy.comp_perm_right h σ

theorem WeakSubmajorizes.comp_perm_right {n : ℕ} {y x : Fin n → ℝ}
    (h : WeakSubmajorizes y x) (σ : Equiv.Perm (Fin n)) : WeakSubmajorizes y (x ∘ σ) :=
  TauCeti.WeaklySubmajorizedBy.comp_perm_left h σ

theorem WeakSubmajorizes.of_le {n : ℕ} {y x : Fin n → ℝ} (h : x ≤ y) :
    WeakSubmajorizes y x :=
  TauCeti.WeaklySubmajorizedBy.of_le h

/-- Hardy–Littlewood–Pólya majorization (`x ≺ y`): `Majorizes y x` means `y` weakly
submajorizes `x` and both vectors have the same total coordinate sum. -/
def Majorizes {n : ℕ} (y x : Fin n → ℝ) : Prop :=
  TauCeti.MajorizedBy x y

theorem majorizes_def {n : ℕ} (y x : Fin n → ℝ) :
    Majorizes y x ↔
      (∀ k : ℕ, ∑ i : Fin n with i.1 < k, nonincRearrangement x i ≤
        ∑ i : Fin n with i.1 < k, nonincRearrangement y i) ∧
        ∑ i, x i = ∑ i, y i := by
  rw [Majorizes, TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  exact and_congr (weakSubmajorizes_def y x) Iff.rfl

theorem majorizes_iff {n : ℕ} (y x : Fin n → ℝ) :
    Majorizes y x ↔
      (∀ k : ℕ, ∑ i : Fin n with i.1 < k, nonincRearrangement x i ≤
        ∑ i : Fin n with i.1 < k, nonincRearrangement y i) ∧
        ∑ i, x i = ∑ i, y i :=
  majorizes_def y x

theorem Majorizes.refl {n : ℕ} (x : Fin n → ℝ) : Majorizes x x :=
  TauCeti.MajorizedBy.refl x

@[trans]
theorem Majorizes.trans {n : ℕ} {z y x : Fin n → ℝ}
    (hzy : Majorizes z y) (hyx : Majorizes y x) : Majorizes z x :=
  TauCeti.MajorizedBy.trans hyx hzy

theorem Majorizes.sum_eq {n : ℕ} {y x : Fin n → ℝ} (h : Majorizes y x) :
    ∑ i, x i = ∑ i, y i :=
  TauCeti.MajorizedBy.sum_eq h

theorem Majorizes.weakSubmajorizes {n : ℕ} {y x : Fin n → ℝ} (h : Majorizes y x) :
    WeakSubmajorizes y x :=
  TauCeti.MajorizedBy.weaklySubmajorizedBy h

theorem Majorizes.comp_perm_left {n : ℕ} {y x : Fin n → ℝ}
    (h : Majorizes y x) (σ : Equiv.Perm (Fin n)) : Majorizes (y ∘ σ) x :=
  TauCeti.MajorizedBy.comp_perm_right h σ

theorem Majorizes.comp_perm_right {n : ℕ} {y x : Fin n → ℝ}
    (h : Majorizes y x) (σ : Equiv.Perm (Fin n)) : Majorizes y (x ∘ σ) :=
  TauCeti.MajorizedBy.comp_perm_left h σ

theorem majorizes_antisymm_iff {n : ℕ} (y x : Fin n → ℝ) :
    Majorizes y x ∧ Majorizes x y ↔ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ :=
  TauCeti.majorizedBy_antisymm_iff

theorem majorizes_fin2_iff (a b c d : ℝ) :
    Majorizes ![c, d] ![a, b] ↔ min c d ≤ min a b ∧ a + b = c + d :=
  TauCeti.majorizedBy_fin2_iff

theorem majorizes_const_average {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) :
    Majorizes z (fun _ : Fin n ↦ (∑ r, z r) / (n : ℝ)) := by
  set μ : ℝ := (∑ r, z r) / (n : ℝ)
  set zBar : Fin n → ℝ := fun _ ↦ μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_bar : ∑ i : Fin n, zBar i = ∑ r, z r := by
    simp only [zBar, μ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hn_pos.ne'
  rw [majorizes_def]
  refine ⟨fun k ↦ ?_, hsum_bar⟩
  set A : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.1 < k
  rw [nonincRearrangement_eq_self_of_antitone fun _ _ _ ↦ le_rfl]
  simp only [zBar, sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos A.card with hA0 | hApos
  · simp [card_eq_zero.mp hA0]
  · set z' := nonincRearrangement z
    have hz' : Antitone z' := nonincRearrangement_antitone z
    obtain ⟨m, hmA, hm_max⟩ : ∃ m ∈ A, ∀ i ∈ A, i ≤ m :=
      ⟨A.max' (card_pos.mp hApos), A.max'_mem _, fun i hi ↦ A.le_max' i hi⟩
    have hA_ge : (A.card : ℝ) * z' m ≤ ∑ i ∈ A, z' i := by
      simpa [nsmul_eq_mul] using card_nsmul_le_sum A z' (z' m) fun i hi ↦ hz' (hm_max i hi)
    have hB_le : ∑ i ∈ univ \ A, z' i ≤ ((univ \ A).card : ℝ) * z' m := by
      simpa [nsmul_eq_mul] using sum_le_card_nsmul (univ \ A) z' (z' m) fun i hi ↦ by
        have hnotA : ¬ i.1 < k := fun hik ↦ (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, hik⟩)
        have hmA' : m.1 < k := (mem_filter.mp hmA).2
        exact hz' (Fin.le_def.mpr (by omega))
    have hcard_sum : (A.card : ℝ) + ((univ \ A).card : ℝ) = (n : ℝ) := by
      exact_mod_cast (by
        have h := card_sdiff_add_card_inter (univ : Finset (Fin n)) A
        rw [univ_inter, card_univ, Fintype.card_fin] at h
        omega : A.card + (univ \ A).card = n)
    have hsplit : ∑ i ∈ A, z' i + ∑ i ∈ univ \ A, z' i = ∑ r, z r := by
      rw [add_comm, sum_sdiff (subset_univ A), nonincRearrangement_sum_eq z]
    set S_A := ∑ i ∈ A, z' i
    set S_B := ∑ i ∈ univ \ A, z' i
    have hmul1 := mul_le_mul_of_nonneg_left hA_ge (Nat.cast_nonneg (univ \ A).card)
    have hmul2 := mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg A.card)
    have ha1 : ((univ \ A).card : ℝ) * ((A.card : ℝ) * z' m) =
        (A.card : ℝ) * (((univ \ A).card : ℝ) * z' m) := by ring
    have ha2 : (A.card : ℝ) * S_A + ((univ \ A).card : ℝ) * S_A = (n : ℝ) * S_A := by
      rw [← add_mul, hcard_sum]
    have ha3 : (A.card : ℝ) * S_A + (A.card : ℝ) * S_B = (A.card : ℝ) * ∑ r, z r := by
      rw [← mul_add, hsplit]
    have hmul_le : (A.card : ℝ) * ∑ r, z r ≤ (n : ℝ) * S_A := by
      linarith [hmul1, hmul2, ha1, ha2, ha3]
    rw [show μ = (∑ r, z r) / (n : ℝ) from rfl, ← mul_div_assoc, div_le_iff₀ hn_pos]
    linarith [hmul_le]

/-! ### 2. Robin-Hood T-Transforms and 4-Way Hardy–Littlewood–Pólya Equivalence -/

/-- Elementary Robin-Hood `T`-transform step: `v` is a convex combination of `u` and
`u ∘ Equiv.swap i j` for some indices `i, j : Fin n` and weight `t ∈ [0, 1]`. -/
def IsRobinHoodStep {n : ℕ} (u v : Fin n → ℝ) : Prop :=
  ∃ (i j : Fin n) (t : ℝ),
    t ∈ Set.Icc (0 : ℝ) 1 ∧ v = t • u + (1 - t) • (u ∘ Equiv.swap i j)

theorem isRobinHoodStep_iff {n : ℕ} (u v : Fin n → ℝ) :
    IsRobinHoodStep u v ↔
      ∃ (i j : Fin n) (t : ℝ),
        t ∈ Set.Icc (0 : ℝ) 1 ∧ v = t • u + (1 - t) • (u ∘ Equiv.swap i j) := by
  rw [IsRobinHoodStep]

theorem IsRobinHoodStep.swap {n : ℕ} (u : Fin n → ℝ) (i j : Fin n) :
    IsRobinHoodStep u (u ∘ Equiv.swap i j) :=
  ⟨i, j, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩

theorem IsRobinHoodStep.majorizes {n : ℕ} {u v : Fin n → ℝ} (h : IsRobinHoodStep u v) :
    Majorizes u v := by
  rcases isRobinHoodStep_iff u v |>.mp h with ⟨i, j, t, ht, rfl⟩
  exact (PaperLib.SchurConvex.convex_setOf_majorizedBy_right u) (TauCeti.MajorizedBy.refl u)
    ((TauCeti.MajorizedBy.refl u).comp_perm_left (Equiv.swap i j))
    ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)

/-- Finite composition of Robin-Hood `T`-transforms: `IsRobinHoodChain y x` holds when `x`
is reached from `y` by finitely many elementary `T`-transform steps. -/
def IsRobinHoodChain {n : ℕ} (y x : Fin n → ℝ) : Prop :=
  Relation.ReflTransGen IsRobinHoodStep y x

theorem isRobinHoodChain_def {n : ℕ} (y x : Fin n → ℝ) :
    IsRobinHoodChain y x ↔ Relation.ReflTransGen IsRobinHoodStep y x :=
  Iff.rfl

theorem IsRobinHoodChain.refl {n : ℕ} (x : Fin n → ℝ) : IsRobinHoodChain x x :=
  Relation.ReflTransGen.refl

@[trans]
theorem IsRobinHoodChain.trans {n : ℕ} {z y x : Fin n → ℝ}
    (hzy : IsRobinHoodChain z y) (hyx : IsRobinHoodChain y x) : IsRobinHoodChain z x :=
  Relation.ReflTransGen.trans hzy hyx

theorem IsRobinHoodChain.single {n : ℕ} {y x : Fin n → ℝ} (h : IsRobinHoodStep y x) :
    IsRobinHoodChain y x :=
  Relation.ReflTransGen.single h

private lemma isRobinHoodChain_of_perm {n : ℕ} (u : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    IsRobinHoodChain u (u ∘ σ) := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => exact IsRobinHoodChain.refl u
  | mul_swap τ a b _ ih =>
    have hstep := IsRobinHoodStep.swap (u ∘ τ) a b
    have hcomp : (u ∘ τ) ∘ Equiv.swap a b = u ∘ (τ * Equiv.swap a b) := by
      ext i; simp [Equiv.Perm.coe_mul]
    rw [hcomp] at hstep
    exact ih.trans (IsRobinHoodChain.single hstep)

theorem IsRobinHoodChain.perm {n : ℕ} (u : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    IsRobinHoodChain u (u ∘ σ) :=
  isRobinHoodChain_of_perm u σ

theorem IsRobinHoodChain.majorizes {n : ℕ} {y x : Fin n → ℝ} (h : IsRobinHoodChain y x) :
    Majorizes y x := by
  induction h with
  | refl => exact Majorizes.refl y
  | tail _ hstep ih => exact ih.trans hstep.majorizes

theorem majorizes_iff_robinHoodChain {n : ℕ} (y x : Fin n → ℝ) :
    Majorizes y x ↔ IsRobinHoodChain y x := by
  refine ⟨fun h ↦ ?_, IsRobinHoodChain.majorizes⟩
  obtain ⟨σy, hσy⟩ := TauCeti.exists_perm_decSort y
  obtain ⟨σx, hσx⟩ := TauCeti.exists_perm_decSort x
  have hdec_maj : TauCeti.MajorizedBy (TauCeti.decSort x) (TauCeti.decSort y) := by
    rw [hσx, hσy]; exact (h.comp_perm_right σx).comp_perm_left σy
  obtain ⟨m, u, _, _, hu0, hulast, _, hustep⟩ :=
    TauCeti.exists_antitone_robinHood_chain_of_majorizedBy
      (TauCeti.decSort_antitone x) (TauCeti.decSort_antitone y) hdec_maj
  have hchain_u : ∀ k : Fin (m + 1), IsRobinHoodChain (u 0) (u k) := fun k ↦ by
    induction k using Fin.induction with
    | zero => exact IsRobinHoodChain.refl (u 0)
    | succ k ih =>
      obtain ⟨i, j, t, ht, huv⟩ := (hustep k).exists_convex_swap
      exact ih.trans (IsRobinHoodChain.single ⟨i, j, t, ht, huv⟩)
  have h1 : IsRobinHoodChain y (TauCeti.decSort y) := hσy ▸ IsRobinHoodChain.perm y σy
  have h2 : IsRobinHoodChain (TauCeti.decSort y) (TauCeti.decSort x) := by
    simpa [hu0, hulast] using hchain_u (Fin.last m)
  have h3 : IsRobinHoodChain (TauCeti.decSort x) x := by
    have hp := IsRobinHoodChain.perm (TauCeti.decSort x) σx⁻¹
    rwa [show TauCeti.decSort x ∘ (σx⁻¹ : Equiv.Perm (Fin n)) = x by rw [hσx]; ext i; simp] at hp
  exact (h1.trans h2).trans h3

private lemma isRobinHoodStep_doublyStochastic {n : ℕ} {u v : Fin n → ℝ}
    (h : IsRobinHoodStep u v) :
    ∃ D ∈ doublyStochastic ℝ (Fin n), v = D *ᵥ u := by
  rcases isRobinHoodStep_iff u v |>.mp h with ⟨i, j, t, ht, rfl⟩
  refine ⟨t • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 - t) • (Equiv.swap i j).permMatrix ℝ,
    convex_doublyStochastic (doublyStochastic ℝ (Fin n)).one_mem
      (permMatrix_mem_doublyStochastic (R := ℝ)) ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1),
    ?_⟩
  rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, permMatrix_mulVec]

theorem majorizes_iff_doublyStochastic {n : ℕ} (y x : Fin n → ℝ) :
    Majorizes y x ↔ ∃ D ∈ doublyStochastic ℝ (Fin n), x = D *ᵥ y := by
  constructor
  · intro h
    rw [majorizes_iff_robinHoodChain] at h
    induction h with
    | refl => exact ⟨1, (doublyStochastic ℝ (Fin n)).one_mem, (one_mulVec y).symm⟩
    | tail _ hstep ih =>
      rcases ih with ⟨D₁, hD₁, rfl⟩
      rcases isRobinHoodStep_doublyStochastic hstep with ⟨D₂, hD₂, rfl⟩
      exact ⟨D₂ * D₁, (doublyStochastic ℝ (Fin n)).mul_mem hD₂ hD₁,
        Matrix.mulVec_mulVec y D₂ D₁⟩
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨σy, hσy⟩ := TauCeti.exists_perm_decSort y
    have hmem : D *ᵥ y ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ y ∘ σ) :=
      Matrix.mulVec_mem_convexHull_range_comp_perm hD y
    have horb : (Set.range fun σ : Equiv.Perm (Fin n) ↦ y ∘ σ) =
        (Set.range fun σ : Equiv.Perm (Fin n) ↦ TauCeti.decSort y ∘ σ) := by
      ext z
      refine ⟨fun ⟨σ, hz⟩ ↦ ⟨σy⁻¹ * σ, by subst hz; rw [hσy]; ext i; simp⟩,
        fun ⟨σ, hz⟩ ↦ ⟨σy * σ, by subst hz; rw [hσy]; ext i; simp⟩⟩
    rw [horb, TauCeti.mem_convexHull_range_comp_perm_iff (TauCeti.decSort_antitone y)] at hmem
    rw [majorizes_def]
    refine ⟨fun k ↦ ?_, hmem.2.trans (TauCeti.sum_decSort y)⟩
    simpa only [TauCeti.prefixSum_def, nonincRearrangement_eq_decSort,
      TauCeti.decSort_eq_comp_sortDesc] using hmem.1 k

theorem karamata_convexSum_le_of_majorizes {n : ℕ} {y x : Fin n → ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (h : Majorizes y x) (hφ : ConvexOn ℝ I φ) (hy : ∀ i, y i ∈ I) :
    ∑ i, φ (x i) ≤ ∑ i, φ (y i) :=
  TauCeti.MajorizedBy.sum_comp_le_of_convexOn h hφ hy

private lemma convexOn_max_sub (t : ℝ) :
    ConvexOn ℝ Set.univ (fun u : ℝ ↦ max (u - t) 0) :=
  ConvexOn.sup
    ⟨convex_univ, fun _ _ _ _ a b _ _ hab ↦ by
      simp only [smul_eq_mul]; linear_combination t * hab⟩
    (convexOn_const 0 convex_univ)

theorem majorizes_iff_forall_convex_sum_le {n : ℕ} (y x : Fin n → ℝ) :
    Majorizes y x ↔
      ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ → ∑ i, φ (x i) ≤ ∑ i, φ (y i) := by
  refine ⟨fun h φ hφ ↦ karamata_convexSum_le_of_majorizes h hφ fun _ ↦ Set.mem_univ _, fun h ↦ ?_⟩
  have hsum : ∑ i, x i = ∑ i, y i := by
    have h1 := h id (convexOn_id convex_univ)
    have h2 := h (fun u ↦ -u) ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [smul_eq_mul]; linarith⟩
    simp only [id_eq, sum_neg_distrib, neg_le_neg_iff] at h1 h2
    exact le_antisymm h1 h2
  rw [majorizes_def]
  refine ⟨fun k ↦ ?_, hsum⟩
  set x' := nonincRearrangement x
  set y' := nonincRearrangement y
  have hy' : Antitone y' := nonincRearrangement_antitone y
  have hconv_sum : ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ → ∑ i, φ (x' i) ≤ ∑ i, φ (y' i) := by
    intro φ hφ
    obtain ⟨σx, hσx⟩ := TauCeti.exists_perm_decSort x
    obtain ⟨σy, hσy⟩ := TauCeti.exists_perm_decSort y
    have hx_eq : ∑ i, φ (x' i) = ∑ i, φ (x i) := by
      rw [show x' = x ∘ σx from (nonincRearrangement_eq_decSort x).trans hσx]
      exact Equiv.sum_comp σx (φ ∘ x)
    have hy_eq : ∑ i, φ (y' i) = ∑ i, φ (y i) := by
      rw [show y' = y ∘ σy from (nonincRearrangement_eq_decSort y).trans hσy]
      exact Equiv.sum_comp σy (φ ∘ y)
    rw [hx_eq, hy_eq]; exact h φ hφ
  set A : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.1 < k
  rcases eq_empty_or_nonempty A with hAe | hAne
  · simp [hAe]
  rcases eq_empty_or_nonempty (univ \ A) with hBe | _
  · rw [Subset.antisymm (subset_univ A) (sdiff_eq_empty_iff_subset.mp hBe)]
    linarith [nonincRearrangement_sum_eq x, nonincRearrangement_sum_eq y]
  obtain ⟨m, hmA, hm_max⟩ : ∃ m ∈ A, ∀ i ∈ A, i ≤ m :=
    ⟨A.max' hAne, A.max'_mem hAne, fun i hi ↦ A.le_max' i hi⟩
  set t : ℝ := y' m
  have hφ := hconv_sum (fun u ↦ max (u - t) 0) (convexOn_max_sub t)
  have hy_A : ∀ i ∈ A, max (y' i - t) 0 = y' i - t := fun i hi ↦
    max_eq_left (sub_nonneg.mpr (hy' (hm_max i hi)))
  have hy_B : ∀ i ∈ univ \ A, max (y' i - t) 0 = 0 := fun i hi ↦ by
    have hnotA : ¬ i.1 < k := fun hik ↦ (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, hik⟩)
    have hmA' : m.1 < k := (mem_filter.mp hmA).2
    exact max_eq_right (sub_nonpos.mpr (hy' (Fin.le_def.mpr (by omega))))
  have hy_eval : ∑ i : Fin n, max (y' i - t) 0 = (∑ i ∈ A, y' i) - (A.card : ℝ) * t := by
    rw [← sum_sdiff (subset_univ A), sum_congr rfl hy_B, sum_congr rfl hy_A, sum_const_zero,
      zero_add, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hx_A : (∑ i ∈ A, x' i) - (A.card : ℝ) * t ≤ ∑ i ∈ A, max (x' i - t) 0 := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact sum_le_sum fun i _ ↦ le_max_left _ _
  have hx_le : ∑ i ∈ A, max (x' i - t) 0 ≤ ∑ i : Fin n, max (x' i - t) 0 :=
    sum_le_univ_sum_of_nonneg fun i ↦ le_max_right _ _
  linarith

theorem hardyLittlewoodPolya_tfae {n : ℕ} (y x : Fin n → ℝ) :
    List.TFAE
      [Majorizes y x,
       IsRobinHoodChain y x,
       ∃ D ∈ doublyStochastic ℝ (Fin n), x = D *ᵥ y,
       ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ → ∑ i, φ (x i) ≤ ∑ i, φ (y i)] := by
  tfae_have 1 ↔ 2 := majorizes_iff_robinHoodChain y x
  tfae_have 1 ↔ 3 := majorizes_iff_doublyStochastic y x
  tfae_have 1 ↔ 4 := majorizes_iff_forall_convex_sum_le y x
  tfae_finish

/-! ### 3. Schur Convexity and the Schur–Ostrowski Differential Criterion -/

/-- A function `f : (Fin n → ℝ) → ℝ` is *Schur-convex on `Ω`* if `Majorizes y x` (`x ≺ y`) with
`x, y ∈ Ω` implies `f x ≤ f y`. -/
def IsSchurConvexOn {n : ℕ} (Ω : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → Majorizes y x → f x ≤ f y

theorem isSchurConvexOn_def {n : ℕ} (Ω : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    IsSchurConvexOn Ω f ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → Majorizes y x → f x ≤ f y := by
  rw [IsSchurConvexOn]

theorem isSchurConvexOn_iff {n : ℕ} (Ω : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    IsSchurConvexOn Ω f ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → Majorizes y x → f x ≤ f y :=
  isSchurConvexOn_def Ω f

/-- A function `f : (Fin n → ℝ) → ℝ` is *Schur-concave on `Ω`* if `Majorizes y x` (`x ≺ y`) with
`x, y ∈ Ω` implies `f y ≤ f x`. -/
def IsSchurConcaveOn {n : ℕ} (Ω : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → Majorizes y x → f y ≤ f x

theorem isSchurConcaveOn_def {n : ℕ} (Ω : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    IsSchurConcaveOn Ω f ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → Majorizes y x → f y ≤ f x := by
  rw [IsSchurConcaveOn]

theorem isSchurConcaveOn_iff {n : ℕ} (Ω : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    IsSchurConcaveOn Ω f ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → Majorizes y x → f y ≤ f x :=
  isSchurConcaveOn_def Ω f

private lemma isSchurConvexOn_iff_schurConvex {n : ℕ} (Ω : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) :
    IsSchurConvexOn Ω f ↔ PaperLib.SchurConvex.SchurConvexOn Ω f := by
  rw [isSchurConvexOn_def, PaperLib.SchurConvex.schurConvexOn_iff]; rfl

private lemma isSchurConcaveOn_iff_schurConcave {n : ℕ} (Ω : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) :
    IsSchurConcaveOn Ω f ↔ PaperLib.SchurConvex.SchurConcaveOn Ω f := by
  rw [isSchurConcaveOn_def, PaperLib.SchurConvex.schurConcaveOn_iff]; rfl

private lemma isPermInvariantSet_iff_schur {n : ℕ} (Ω : Set (Fin n → ℝ)) :
    (∀ x ∈ Ω, ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ Ω) ↔
      PaperLib.SchurConvex.IsPermInvariantSet Ω := by
  rw [PaperLib.SchurConvex.isPermInvariantSet_iff]

private lemma isPermInvariantOn_iff_schur {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (Ω : Set (Fin n → ℝ)) :
    (∀ x ∈ Ω, ∀ σ : Equiv.Perm (Fin n), f (x ∘ σ) = f x) ↔
      PaperLib.SchurConvex.IsPermInvariantOn f Ω := by
  rw [PaperLib.SchurConvex.isPermInvariantOn_iff]

theorem schurConcaveOn_iff_neg {n : ℕ} (Ω : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    IsSchurConcaveOn Ω f ↔ IsSchurConvexOn Ω (-f) := by
  rw [isSchurConcaveOn_iff_schurConcave, isSchurConvexOn_iff_schurConvex]
  exact PaperLib.SchurConvex.schurConcaveOn_iff_neg_schurConvexOn

theorem IsSchurConvexOn.comp_perm_eq {n : ℕ} {Ω : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : IsSchurConvexOn Ω f) (hΩ : ∀ x ∈ Ω, ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ Ω)
    {x : Fin n → ℝ} (hx : x ∈ Ω) (σ : Equiv.Perm (Fin n)) :
    f (x ∘ σ) = f x :=
  (isPermInvariantOn_iff_schur f Ω).mpr
    (PaperLib.SchurConvex.SchurConvexOn.isPermInvariantOn
      ((isSchurConvexOn_iff_schurConvex Ω f).mp hf)
      ((isPermInvariantSet_iff_schur Ω).mp hΩ)) x hx σ

theorem IsSchurConvexOn.add {n : ℕ} {Ω : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsSchurConvexOn Ω f) (hg : IsSchurConvexOn Ω g) :
    IsSchurConvexOn Ω (f + g) :=
  (isSchurConvexOn_iff_schurConvex Ω (f + g)).mpr
    (PaperLib.SchurConvex.SchurConvexOn.add
      ((isSchurConvexOn_iff_schurConvex Ω f).mp hf)
      ((isSchurConvexOn_iff_schurConvex Ω g).mp hg))

theorem IsSchurConvexOn.smul {n : ℕ} {Ω : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : IsSchurConvexOn Ω f) {c : ℝ} (hc : 0 ≤ c) :
    IsSchurConvexOn Ω (c • f) :=
  (isSchurConvexOn_iff_schurConvex Ω (c • f)).mpr
    (PaperLib.SchurConvex.SchurConvexOn.smul ((isSchurConvexOn_iff_schurConvex Ω f).mp hf) hc)

theorem IsSchurConvexOn.comp_monotone {n : ℕ} {Ω : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : IsSchurConvexOn Ω f) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    IsSchurConvexOn Ω (φ ∘ f) :=
  (isSchurConvexOn_iff_schurConvex Ω (φ ∘ f)).mpr
    (PaperLib.SchurConvex.SchurConvexOn.comp_monotone
      ((isSchurConvexOn_iff_schurConvex Ω f).mp hf) hφ)

theorem isSchurConvexOn_of_convexOn_of_permInvariant {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : ConvexOn ℝ Ω f)
    (hΩ : ∀ x ∈ Ω, ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ Ω)
    (hperm : ∀ x ∈ Ω, ∀ σ : Equiv.Perm (Fin n), f (x ∘ σ) = f x) :
    IsSchurConvexOn Ω f :=
  (isSchurConvexOn_iff_schurConvex Ω f).mpr
    (PaperLib.SchurConvex.schurConvexOn_of_convexOn_of_isPermInvariantOn hf
      ((isPermInvariantSet_iff_schur Ω).mp hΩ)
      ((isPermInvariantOn_iff_schur f Ω).mp hperm))

theorem isSchurConvexOn_sum_comp_of_convexOn {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {I : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ I g) (hΩ : ∀ x ∈ Ω, ∀ i, x i ∈ I) :
    IsSchurConvexOn Ω (fun x ↦ ∑ i, g (x i)) :=
  (isSchurConvexOn_iff_schurConvex Ω _).mpr
    (PaperLib.SchurConvex.schurConvexOn_sum_comp_of_convexOn hg hΩ)

/-- **Schur–Ostrowski differential criterion (`fderiv` form):** on a convex, permutation-invariant
domain `Ω ⊆ Fin n → ℝ` with nonempty interior, a function `f` continuous on `Ω` and Fréchet
differentiable on `interior Ω` is Schur-convex on `Ω` iff `f` is permutation-invariant on `Ω` and
`0 ≤ (x i - x j) * (fderiv ℝ f x (Pi.single i 1) - fderiv ℝ f x (Pi.single j 1))` for all
`x ∈ interior Ω` and `i, j : Fin n`. -/
theorem schurOstrowski_fderivCriterion {n : ℕ} {Ω : Set (Fin n → ℝ)} (hconv : Convex ℝ Ω)
    (hperm : ∀ x ∈ Ω, ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ Ω) (hne : (interior Ω).Nonempty)
    {f : (Fin n → ℝ) → ℝ} (hcont : ContinuousOn f Ω)
    (hdiff : DifferentiableOn ℝ f (interior Ω)) :
    IsSchurConvexOn Ω f ↔
      (∀ x ∈ Ω, ∀ σ : Equiv.Perm (Fin n), f (x ∘ σ) = f x) ∧
        ∀ x ∈ interior Ω, ∀ i j : Fin n,
          0 ≤ (x i - x j) *
            (fderiv ℝ f x (Pi.single i 1) - fderiv ℝ f x (Pi.single j 1)) := by
  rw [isSchurConvexOn_iff_schurConvex,
    PaperLib.SchurConvex.schurConvexOn_iff_fderiv hconv ((isPermInvariantSet_iff_schur Ω).mp hperm)
      hne hcont hdiff,
    ← isPermInvariantOn_iff_schur]
  refine and_congr Iff.rfl ⟨fun h x hx i j ↦ ?_, fun h x hx i j _ ↦ h x hx i j⟩
  rcases eq_or_ne i j with rfl | hij
  · simp
  · exact h x hx i j hij

/-- **Schur–Ostrowski differential criterion (partial-derivative form):** on a convex,
permutation-invariant domain `Ω ⊆ Fin n → ℝ` with nonempty interior, a function `f` continuous on
`Ω` and Fréchet differentiable on `interior Ω` is Schur-convex on `Ω` iff `f` is
permutation-invariant on `Ω` and `0 ≤ (x i - x j) * (∂_i f x - ∂_j f x)` for all
`x ∈ interior Ω` and `i, j : Fin n`. -/
theorem schurOstrowski_derivCriterion {n : ℕ} {Ω : Set (Fin n → ℝ)} (hconv : Convex ℝ Ω)
    (hperm : ∀ x ∈ Ω, ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ Ω) (hne : (interior Ω).Nonempty)
    {f : (Fin n → ℝ) → ℝ} (hcont : ContinuousOn f Ω)
    (hdiff : DifferentiableOn ℝ f (interior Ω)) :
    IsSchurConvexOn Ω f ↔
      (∀ x ∈ Ω, ∀ σ : Equiv.Perm (Fin n), f (x ∘ σ) = f x) ∧
        ∀ x ∈ interior Ω, ∀ i j : Fin n,
          0 ≤ (x i - x j) *
            (deriv (fun t ↦ f (Function.update x i t)) (x i) -
              deriv (fun t ↦ f (Function.update x j t)) (x j)) := by
  rw [isSchurConvexOn_iff_schurConvex,
    PaperLib.SchurConvex.schurConvexOn_iff_deriv_update hconv
      ((isPermInvariantSet_iff_schur Ω).mp hperm) hne hcont hdiff,
    ← isPermInvariantOn_iff_schur]
  refine and_congr Iff.rfl ⟨fun h x hx i j ↦ ?_, fun h x hx i j _ ↦ h x hx i j⟩
  rcases eq_or_ne i j with rfl | hij
  · simp
  · exact h x hx i j hij

/-! ### 4. Muirhead's Symmetric-Sum Theorem (Both Directions) -/

/-- The Muirhead symmetric mean `[α](a) = (1 / n!) ∑_{σ ∈ S_n} ∏_i a_{σ(i)}^{α_i}` for real
exponents `α` and coordinates `a : Fin n → ℝ`. -/
@[expose]
noncomputable def symmetricMean {n : ℕ} (α a : Fin n → ℝ) : ℝ :=
  (1 / (Nat.factorial n : ℝ)) * ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (a (σ i)) ^ (α i)

theorem symmetricMean_def {n : ℕ} (α a : Fin n → ℝ) :
    symmetricMean α a =
      (1 / (Nat.factorial n : ℝ)) * ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (a (σ i)) ^ (α i) :=
  rfl

theorem symmetricMean_pos {n : ℕ} (α : Fin n → ℝ) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    0 < symmetricMean α a := by
  rw [symmetricMean_def]
  exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n)))
    (sum_pos (fun σ _ ↦ prod_pos fun i _ ↦ Real.rpow_pos_of_pos (ha (σ i)) (α i)) univ_nonempty)

theorem symmetricMean_const {n : ℕ} (α : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    symmetricMean α (fun _ ↦ c) = c ^ (∑ i, α i) := by
  rw [symmetricMean_def]
  have hprod : ∀ _ : Equiv.Perm (Fin n), ∏ i : Fin n, c ^ (α i) = c ^ (∑ i, α i) :=
    fun _ ↦ (Real.rpow_sum_of_pos hc α univ).symm
  rw [sum_congr rfl fun σ _ ↦ hprod σ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

theorem symmetricMean_perm_left {n : ℕ} (α a : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) :
    symmetricMean (α ∘ τ) a = symmetricMean α a := by
  rw [symmetricMean_def, symmetricMean_def]
  congr 1
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, (a (σ i)) ^ ((α ∘ τ) i) = ∏ i : Fin n, (a ((σ * τ⁻¹) i)) ^ (α i) :=
    fun σ ↦ Fintype.prod_equiv τ _ _ fun i ↦ by simp [Equiv.Perm.coe_mul]
  simp_rw [hterm]
  exact Fintype.sum_bijective (· * τ⁻¹) (Equiv.mulRight τ⁻¹).bijective _ _ fun _ ↦ rfl

theorem symmetricMean_perm_right {n : ℕ} (α a : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) :
    symmetricMean α (a ∘ τ) = symmetricMean α a := by
  rw [symmetricMean_def, symmetricMean_def]
  congr 1
  exact Fintype.sum_bijective (τ * ·) (Equiv.mulLeft τ).bijective _ _ fun _ ↦ rfl

private lemma rpow_pinch_pair_sum_le {x y A B t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    x ^ (t * A + (1 - t) * B) * y ^ (t * B + (1 - t) * A) +
        x ^ ((1 - t) * A + t * B) * y ^ ((1 - t) * B + t * A) ≤
      x ^ A * y ^ B + x ^ B * y ^ A := by
  set P : ℝ := x ^ A * y ^ B
  set Q : ℝ := x ^ B * y ^ A
  have hP : 0 ≤ P := mul_nonneg (Real.rpow_nonneg hx.le A) (Real.rpow_nonneg hy.le B)
  have hQ : 0 ≤ Q := mul_nonneg (Real.rpow_nonneg hx.le B) (Real.rpow_nonneg hy.le A)
  have hpow : ∀ u v s : ℝ, (x ^ u * y ^ v) ^ s = x ^ (s * u) * y ^ (s * v) := fun u v s ↦ by
    rw [Real.mul_rpow (Real.rpow_nonneg hx.le u) (Real.rpow_nonneg hy.le v),
      ← Real.rpow_mul hx.le u s, ← Real.rpow_mul hy.le v s, mul_comm u s, mul_comm v s]
  have hterm1 : x ^ (t * A + (1 - t) * B) * y ^ (t * B + (1 - t) * A) = P ^ t * Q ^ (1 - t) := by
    rw [hpow A B t, hpow B A (1 - t), Real.rpow_add hx, Real.rpow_add hy]; ring
  have hterm2 : x ^ ((1 - t) * A + t * B) * y ^ ((1 - t) * B + t * A) = P ^ (1 - t) * Q ^ t := by
    rw [hpow A B (1 - t), hpow B A t, Real.rpow_add hx, Real.rpow_add hy]; ring
  have hle1 := Real.geom_mean_le_arith_mean2_weighted ht0 (sub_nonneg.mpr ht1) hP hQ
    (add_sub_cancel t 1)
  have hle2 := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht1) ht0 hP hQ
    (sub_add_cancel 1 t)
  rw [hterm1, hterm2]
  linarith

private lemma symmetricMean_le_of_isRobinHoodStep {n : ℕ} {u v a : Fin n → ℝ}
    (hstep : IsRobinHoodStep u v) (ha : ∀ i, 0 < a i) :
    symmetricMean v a ≤ symmetricMean u a := by
  rcases (isRobinHoodStep_iff u v).mp hstep with ⟨p, q, t, ht, rfl⟩
  rcases eq_or_ne p q with rfl | hpq
  · rw [show t • u + (1 - t) • (u ∘ Equiv.swap p p) = u from by ext i; simp; ring]
  · rw [symmetricMean_def, symmetricMean_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set τ : Equiv.Perm (Fin n) := Equiv.swap p q
    set S : Finset (Fin n) := (univ \ {p, q} : Finset (Fin n))
    have hinsert : insert p (insert q S) = (univ : Finset (Fin n)) := by
      ext i
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton]
      simp only [mem_univ, true_and]; tauto
    have hsplit : ∀ (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
        ∏ i : Fin n, (a (σ i)) ^ (w i) =
          (a (σ p)) ^ (w p) * (a (σ q)) ^ (w q) * ∏ i ∈ S, (a (σ i)) ^ (w i) := fun w σ ↦ by
      rw [← hinsert, prod_insert (by simp [hpq, S]), prod_insert (by simp [S]), mul_assoc]
    have hpair : ∀ σ : Equiv.Perm (Fin n),
        (∏ i : Fin n, (a (σ i)) ^ ((t • u + (1 - t) • (u ∘ τ)) i)) +
          (∏ i : Fin n, (a ((σ * τ) i)) ^ ((t • u + (1 - t) • (u ∘ τ)) i)) ≤
        (∏ i : Fin n, (a (σ i)) ^ (u i)) +
          (∏ i : Fin n, (a ((σ * τ) i)) ^ (u i)) := fun σ ↦ by
      rw [hsplit _ σ, hsplit _ (σ * τ), hsplit u σ, hsplit u (σ * τ)]
      have hsp : (σ * τ) p = σ q := by simp [τ, Equiv.Perm.coe_mul]
      have hsq : (σ * τ) q = σ p := by simp [τ, Equiv.Perm.coe_mul]
      have hS_ne : ∀ i ∈ S, i ≠ p ∧ i ≠ q := fun i hi ↦ by
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hi
        exact not_or.mp hi.2
      have hS_perm : ∀ i ∈ S, (σ * τ) i = σ i := fun i hi ↦ by
        obtain ⟨hip, hiq⟩ := hS_ne i hi
        simp [τ, Equiv.Perm.coe_mul, Equiv.swap_apply_of_ne_of_ne hip hiq]
      have hv_p : (t • u + (1 - t) • (u ∘ τ)) p = t * u p + (1 - t) * u q := by simp [τ]
      have hv_q : (t • u + (1 - t) • (u ∘ τ)) q = t * u q + (1 - t) * u p := by simp [τ]
      have hv_S : ∀ i ∈ S, (t • u + (1 - t) • (u ∘ τ)) i = u i := fun i hi ↦ by
        obtain ⟨hip, hiq⟩ := hS_ne i hi
        simp [τ, Equiv.swap_apply_of_ne_of_ne hip hiq]; ring
      set R : ℝ := ∏ i ∈ S, (a (σ i)) ^ (u i)
      have hR_nn : 0 ≤ R := prod_nonneg fun i _ ↦ Real.rpow_nonneg (ha (σ i)).le (u i)
      have hR1 : ∏ i ∈ S, (a (σ i)) ^ ((t • u + (1 - t) • (u ∘ τ)) i) = R :=
        prod_congr rfl fun i hi ↦ by rw [hv_S i hi]
      have hR2 : ∏ i ∈ S, (a ((σ * τ) i)) ^ ((t • u + (1 - t) • (u ∘ τ)) i) = R :=
        prod_congr rfl fun i hi ↦ by rw [hS_perm i hi, hv_S i hi]
      have hR3 : ∏ i ∈ S, (a ((σ * τ) i)) ^ (u i) = R :=
        prod_congr rfl fun i hi ↦ by rw [hS_perm i hi]
      rw [hsp, hsq, hv_p, hv_q, hR1, hR2, hR3]
      have hcore := rpow_pinch_pair_sum_le (A := u p) (B := u q)
        (ha (σ p)) (ha (σ q)) ht.1 ht.2
      have hmul := mul_le_mul_of_nonneg_right hcore hR_nn
      have hcomm1 : (1 - t) * u p + t * u q = t * u q + (1 - t) * u p := by ring
      have hcomm2 : (1 - t) * u q + t * u p = t * u p + (1 - t) * u q := by ring
      have hreord :
          a (σ p) ^ (t * u p + (1 - t) * u q) * a (σ q) ^ (t * u q + (1 - t) * u p) * R +
            a (σ q) ^ (t * u p + (1 - t) * u q) * a (σ p) ^ (t * u q + (1 - t) * u p) * R =
          (a (σ p) ^ (t * u p + (1 - t) * u q) * a (σ q) ^ (t * u q + (1 - t) * u p) +
            a (σ p) ^ ((1 - t) * u p + t * u q) * a (σ q) ^ ((1 - t) * u q + t * u p)) * R := by
        rw [hcomm1, hcomm2]; ring
      rw [hreord]
      exact hmul.trans_eq (by ring)
    have hsum_le := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (Equiv.Perm (Fin n)))) ↦ hpair σ
    have hshift : ∀ w : Fin n → ℝ,
        ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (a ((σ * τ) i)) ^ (w i) =
        ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (a (σ i)) ^ (w i) := fun w ↦
      Fintype.sum_bijective (· * τ) (Equiv.mulRight τ).bijective _ _ fun _ ↦ rfl
    rw [sum_add_distrib, sum_add_distrib, hshift _, hshift u] at hsum_le
    linarith

/-- **Muirhead's symmetric-mean inequality (forward direction):** if `β` majorizes `α`
(`Majorizes β α`) and `a` has strictly positive coordinates, then `[α](a) ≤ [β](a)`. -/
theorem muirhead_symmetricMean_le_of_majorizes {n : ℕ} {β α a : Fin n → ℝ}
    (h : Majorizes β α) (ha : ∀ i, 0 < a i) :
    symmetricMean α a ≤ symmetricMean β a := by
  rw [majorizes_iff_robinHoodChain] at h
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact (symmetricMean_le_of_isRobinHoodStep hstep ha).trans ih

/-- **Muirhead's theorem (both directions):** for real exponent tuples `α, β : Fin n → ℝ`,
`[α](a) ≤ [β](a)` holds for every strictly positive vector `a : Fin n → ℝ` if and only if
`β` majorizes `α` (`Majorizes β α`). -/
theorem muirhead_symmetricMean_le_iff_majorizes {n : ℕ} (β α : Fin n → ℝ) :
    (∀ a : Fin n → ℝ, (∀ i, 0 < a i) → symmetricMean α a ≤ symmetricMean β a) ↔
      Majorizes β α := by
  refine ⟨fun h ↦ ?_, fun h a ha ↦ muirhead_symmetricMean_le_of_majorizes h ha⟩
  set α' : Fin n → ℝ := nonincRearrangement α
  set β' : Fin n → ℝ := nonincRearrangement β
  have hβ' : Antitone β' := nonincRearrangement_antitone β
  have h' : ∀ a : Fin n → ℝ, (∀ i, 0 < a i) → symmetricMean α' a ≤ symmetricMean β' a :=
    fun a ha ↦ by
      rw [show α' = α ∘ Tuple.sortDesc α from nonincRearrangement_def α,
        show β' = β ∘ Tuple.sortDesc β from nonincRearrangement_def β,
        symmetricMean_perm_left α a (Tuple.sortDesc α),
        symmetricMean_perm_left β a (Tuple.sortDesc β)]
      exact h a ha
  have hsum_le1 : ∑ i, α' i ≤ ∑ i, β' i := by
    have h2 := h' (fun _ ↦ (2 : ℝ)) fun _ ↦ by norm_num
    rw [symmetricMean_const α' (by norm_num), symmetricMean_const β' (by norm_num)] at h2
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h2
  have hsum_le2 : ∑ i, β' i ≤ ∑ i, α' i := by
    have h2 := h' (fun _ ↦ (2⁻¹ : ℝ)) fun _ ↦ by norm_num
    rw [symmetricMean_const α' (by norm_num), symmetricMean_const β' (by norm_num)] at h2
    exact (Real.rpow_le_rpow_left_iff_of_base_lt_one (by norm_num) (by norm_num)).mp h2
  have hsum_eq : ∑ i, α' i = ∑ i, β' i := le_antisymm hsum_le1 hsum_le2
  rw [majorizes_def]
  refine ⟨fun k ↦ ?_, ?_⟩
  · change ∑ i : Fin n with i.1 < k, α' i ≤ ∑ i : Fin n with i.1 < k, β' i
    rcases eq_or_ne k 0 with rfl | _
    · simp
    rcases le_or_gt n k with hnk | hkn
    · rw [filter_true_of_mem fun i _ ↦ lt_of_lt_of_le i.isLt hnk, hsum_eq]
    · by_contra! hlt
      set S_α : ℝ := ∑ i : Fin n with i.1 < k, α' i
      set S_β : ℝ := ∑ i : Fin n with i.1 < k, β' i
      set δ : ℝ := S_α - S_β
      have hδ : 0 < δ := sub_pos.mpr hlt
      set M : ℝ := (Nat.factorial n : ℝ)
      have hM_pos : 0 < M := Nat.cast_pos.mpr (Nat.factorial_pos n)
      set t : ℝ := (M + 1) ^ (1 / δ)
      have ht1 : 1 < t := Real.one_lt_rpow (by linarith) (one_div_pos.mpr hδ)
      have ht0 : 0 < t := by linarith
      have htδ : t ^ δ = M + 1 := by
        simp only [t, one_div]; exact Real.rpow_inv_rpow (by positivity) hδ.ne'
      set a : Fin n → ℝ := fun i ↦ if i.1 < k then t else 1
      have ha : ∀ i, 0 < a i := fun i ↦ by by_cases hi : i.1 < k <;> simp [a, hi, ht0]
      have h_ineq := h' a ha
      have hprod_eval : ∀ (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
          ∏ i : Fin n, (a (σ i)) ^ (w i) =
            t ^ (∑ i ∈ univ.filter fun i : Fin n ↦ (σ i).1 < k, w i) := fun w σ ↦ by
        have hterm : ∀ i : Fin n,
            (a (σ i)) ^ (w i) = if (σ i).1 < k then t ^ (w i) else 1 := fun i ↦ by
          by_cases hi : (σ i).1 < k <;> simp [a, hi]
        rw [prod_congr rfl fun i _ ↦ hterm i, prod_ite, prod_const_one, mul_one]
        exact (Real.rpow_sum_of_pos ht0 w _).symm
      have h_lower : t ^ S_α / M ≤ symmetricMean α' a := by
        rw [symmetricMean_def, one_div_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ hM_pos.le
        have h1_le := single_le_sum
          (f := fun σ : Equiv.Perm (Fin n) ↦ ∏ i : Fin n, (a (σ i)) ^ (α' i))
          (fun σ _ ↦ prod_nonneg fun i _ ↦ Real.rpow_nonneg (ha (σ i)).le _)
          (mem_univ (1 : Equiv.Perm (Fin n)))
        have h1_eq : ∏ i : Fin n, (a ((1 : Equiv.Perm (Fin n)) i)) ^ (α' i) = t ^ S_α := by
          rw [hprod_eval α' 1]; rfl
        rwa [h1_eq] at h1_le
      have h_upper : symmetricMean β' a ≤ t ^ S_β := by
        rw [symmetricMean_def]
        have hterm_le : ∀ σ : Equiv.Perm (Fin n),
            ∏ i : Fin n, (a (σ i)) ^ (β' i) ≤ t ^ S_β := fun σ ↦ by
          set Aσ : Finset (Fin n) := univ.filter fun i : Fin n ↦ (σ i).1 < k
          have hAσ_map : Aσ = (univ.filter fun j : Fin n ↦ j.1 < k).map σ.symm.toEmbedding := by
            ext i
            simp only [Aσ, Finset.mem_filter, Finset.mem_map, mem_univ, true_and,
              Equiv.coe_toEmbedding]
            exact ⟨fun hi ↦ ⟨σ i, hi, by simp⟩, fun ⟨j, hj, hji⟩ ↦ by simpa [← hji] using hj⟩
          have hfilter_eq : (univ.filter fun j : Fin n ↦ j.1 < k) =
              univ.map (Fin.castLEEmb (le_of_lt hkn)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_map, mem_univ, true_and, Fin.castLEEmb_apply]
            exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.isLt⟩
          have hAσ_card : Aσ.card = k := by
            rw [hAσ_map, card_map, hfilter_eq, card_map, card_fin]
          have hsum_Aσ : ∑ i ∈ Aσ, β' i ≤ S_β := by
            have h1 := TauCeti.sum_le_prefixSum_decSort β' Aσ
            rwa [hAσ_card, TauCeti.decSort_eq_self_of_antitone hβ', TauCeti.prefixSum_def] at h1
          rw [hprod_eval β' σ]
          exact Real.rpow_le_rpow_of_exponent_le ht1.le hsum_Aσ
        calc (1 / M) * ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (a (σ i)) ^ (β' i)
            ≤ (1 / M) * ∑ _σ : Equiv.Perm (Fin n), t ^ S_β :=
              mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ ↦ hterm_le σ) (by positivity)
          _ = t ^ S_β := by
              rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
              change (1 / M) * (M * t ^ S_β) = t ^ S_β
              have hfac : M ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
              field_simp
      have ht_le : t ^ S_α ≤ M * t ^ S_β := by
        have h1 : t ^ S_α / M ≤ t ^ S_β := h_lower.trans (h_ineq.trans h_upper)
        rwa [div_le_iff₀ hM_pos, mul_comm] at h1
      have hsplit_exp : t ^ S_α = t ^ δ * t ^ S_β := by
        rw [← Real.rpow_add ht0, show δ + S_β = S_α by ring]
      have hδ_le : t ^ δ ≤ M :=
        le_of_mul_le_mul_right (hsplit_exp ▸ ht_le) (Real.rpow_pos_of_pos ht0 S_β)
      linarith
  · simpa only [α', β', nonincRearrangement_sum_eq] using hsum_eq

/-! ### 5. Schur's Degree-`r` Inequality and Weighted Power-Mean Monotonicity -/

private lemma schur_expr_swap12 (a b c r : ℝ) :
    b ^ r * (b - a) * (b - c) + a ^ r * (a - c) * (a - b) + c ^ r * (c - b) * (c - a) =
      a ^ r * (a - b) * (a - c) + b ^ r * (b - c) * (b - a) + c ^ r * (c - a) * (c - b) := by
  ring

private lemma schur_expr_swap23 (a b c r : ℝ) :
    a ^ r * (a - c) * (a - b) + c ^ r * (c - b) * (c - a) + b ^ r * (b - a) * (b - c) =
      a ^ r * (a - b) * (a - c) + b ^ r * (b - c) * (b - a) + c ^ r * (c - a) * (c - b) := by
  ring

private lemma schur_inequality_nonneg_ordered {a b c r : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b)
    (hba : b ≤ a) (hr : 0 ≤ r) :
    0 ≤ a ^ r * (a - b) * (a - c) + b ^ r * (b - c) * (b - a) + c ^ r * (c - a) * (c - b) := by
  rw [show a ^ r * (a - b) * (a - c) + b ^ r * (b - c) * (b - a) + c ^ r * (c - a) * (c - b) =
      (a - b) * (a ^ r * (a - c) - b ^ r * (b - c)) + c ^ r * (a - c) * (b - c) by ring]
  have hb : 0 ≤ b := hc.trans hcb
  have hmul_le : b ^ r * (b - c) ≤ a ^ r * (a - c) :=
    mul_le_mul (Real.rpow_le_rpow hb hba hr) (by linarith) (sub_nonneg.mpr hcb)
      (Real.rpow_nonneg (hb.trans hba) r)
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hmul_le))
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg hc r) (sub_nonneg.mpr (hcb.trans hba)))
      (sub_nonneg.mpr hcb))

/-- **Schur's inequality for nonnegative exponent `r ≥ 0`:** for all `x, y, z ≥ 0` and `r ≥ 0`,
`0 ≤ x^r (x - y)(x - z) + y^r (y - z)(y - x) + z^r (z - x)(z - y)`. -/
theorem schur_inequality_nonneg {x y z r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hr : 0 ≤ r) :
    0 ≤ x ^ r * (x - y) * (x - z) + y ^ r * (y - z) * (y - x) + z ^ r * (z - x) * (z - y) := by
  rcases le_total y x with hyx | hxy
  · rcases le_total z y with hzy | hyz
    · exact schur_inequality_nonneg_ordered hz hzy hyx hr
    · rcases le_total z x with hzx | hxz
      · rw [← schur_expr_swap23 x y z r]; exact schur_inequality_nonneg_ordered hy hyz hzx hr
      · rw [← schur_expr_swap23 x y z r, ← schur_expr_swap12 x z y r]
        exact schur_inequality_nonneg_ordered hy hyx hxz hr
  · rw [← schur_expr_swap12 x y z r]
    rcases le_total z x with hzx | hxz
    · exact schur_inequality_nonneg_ordered hz hzx hxy hr
    · rcases le_total z y with hzy | hyz
      · rw [← schur_expr_swap23 y x z r]; exact schur_inequality_nonneg_ordered hx hxz hzy hr
      · rw [← schur_expr_swap23 y x z r, ← schur_expr_swap12 y z x r]
        exact schur_inequality_nonneg_ordered hx hxy hyz hr

private lemma schur_inequality_neg_ordered {a b c r : ℝ} (hc : 0 < c) (hcb : c ≤ b)
    (hba : b ≤ a) (hr : r ≤ 0) :
    0 ≤ a ^ r * (a - b) * (a - c) + b ^ r * (b - c) * (b - a) + c ^ r * (c - a) * (c - b) := by
  rw [show a ^ r * (a - b) * (a - c) + b ^ r * (b - c) * (b - a) + c ^ r * (c - a) * (c - b) =
      a ^ r * (a - b) * (a - c) + (b - c) * (c ^ r * (a - c) - b ^ r * (a - b)) by ring]
  have ha : 0 < a := lt_of_lt_of_le (lt_of_lt_of_le hc hcb) hba
  have hmul_le : b ^ r * (a - b) ≤ c ^ r * (a - c) :=
    mul_le_mul (Real.rpow_le_rpow_of_nonpos hc hcb hr) (by linarith) (sub_nonneg.mpr hba)
      (Real.rpow_nonneg hc.le r)
  exact add_nonneg
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg ha.le r) (sub_nonneg.mpr hba))
      (sub_nonneg.mpr (hcb.trans hba)))
    (mul_nonneg (sub_nonneg.mpr hcb) (sub_nonneg.mpr hmul_le))

/-- **Schur's inequality for all real exponents `r : ℝ`:** for all strictly positive `x, y, z > 0`
and any `r : ℝ`, `0 ≤ x^r (x - y)(x - z) + y^r (y - z)(y - x) + z^r (z - x)(z - y)`. -/
theorem schur_inequality_pos {x y z r : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 ≤ x ^ r * (x - y) * (x - z) + y ^ r * (y - z) * (y - x) + z ^ r * (z - x) * (z - y) := by
  rcases le_total 0 r with hr | hr
  · exact schur_inequality_nonneg hx.le hy.le hz.le hr
  · rcases le_total y x with hyx | hxy
    · rcases le_total z y with hzy | hyz
      · exact schur_inequality_neg_ordered hz hzy hyx hr
      · rcases le_total z x with hzx | hxz
        · rw [← schur_expr_swap23 x y z r]; exact schur_inequality_neg_ordered hy hyz hzx hr
        · rw [← schur_expr_swap23 x y z r, ← schur_expr_swap12 x z y r]
          exact schur_inequality_neg_ordered hy hyx hxz hr
    · rw [← schur_expr_swap12 x y z r]
      rcases le_total z x with hzx | hxz
      · exact schur_inequality_neg_ordered hz hzx hxy hr
      · rcases le_total z y with hzy | hyz
        · rw [← schur_expr_swap23 y x z r]; exact schur_inequality_neg_ordered hx hxz hzy hr
        · rw [← schur_expr_swap23 y x z r, ← schur_expr_swap12 y z x r]
          exact schur_inequality_neg_ordered hx hxy hyz hr

/-- The weighted power mean `M_p(x; w)` of order `p : ℝ` over `s : Finset ι`, defined as
`∏ i ∈ s, x_i^{w_i}` for `p = 0` and `(∑ i ∈ s, w_i x_i^p)^{1/p}` for `p ≠ 0`. -/
@[expose]
noncomputable def weightedPowerMean {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (p : ℝ) : ℝ :=
  if p = 0 then ∏ i ∈ s, (x i) ^ (w i) else (∑ i ∈ s, w i * (x i) ^ p) ^ (1 / p)

theorem weightedPowerMean_def {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (p : ℝ) :
    weightedPowerMean s w x p =
      if p = 0 then ∏ i ∈ s, (x i) ^ (w i) else (∑ i ∈ s, w i * (x i) ^ p) ^ (1 / p) := rfl

@[simp]
theorem weightedPowerMean_zero {ι : Type*} (s : Finset ι) (w x : ι → ℝ) :
    weightedPowerMean s w x 0 = ∏ i ∈ s, (x i) ^ (w i) := by
  simp [weightedPowerMean_def]

theorem weightedPowerMean_of_ne_zero {ι : Type*} (s : Finset ι) (w x : ι → ℝ) {p : ℝ}
    (hp : p ≠ 0) :
    weightedPowerMean s w x p = (∑ i ∈ s, w i * (x i) ^ p) ^ (1 / p) := by
  rw [weightedPowerMean_def, ite_eq_right_iff]; exact fun h ↦ absurd h hp

@[simp]
theorem weightedPowerMean_one {ι : Type*} (s : Finset ι) (w x : ι → ℝ) :
    weightedPowerMean s w x 1 = ∑ i ∈ s, w i * x i := by
  rw [weightedPowerMean_of_ne_zero s w x one_ne_zero]; simp

theorem weightedPowerMean_neg_one {ι : Type*} (s : Finset ι) (w x : ι → ℝ) :
    weightedPowerMean s w x (-1) = (∑ i ∈ s, w i * (x i)⁻¹)⁻¹ := by
  rw [weightedPowerMean_of_ne_zero s w x (by norm_num)]; simp [Real.rpow_neg_one]

theorem weightedPowerMean_const {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∑ i ∈ s, w i = 1) {c : ℝ} (hc : 0 < c) (p : ℝ) :
    weightedPowerMean s w (fun _ ↦ c) p = c := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [weightedPowerMean_zero, ← Real.rpow_sum_of_pos hc w s, hw, Real.rpow_one]
  · rw [weightedPowerMean_of_ne_zero s w _ hp, ← sum_mul, hw, one_mul, one_div]
    exact Real.rpow_rpow_inv hc.le hp

theorem weightedPowerMean_pos {ι : Type*} (s : Finset ι) {w x : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, 0 < x i) (p : ℝ) :
    0 < weightedPowerMean s w x p := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [weightedPowerMean_zero]; exact prod_pos fun i hi ↦ Real.rpow_pos_of_pos (hx i hi) (w i)
  · rw [weightedPowerMean_of_ne_zero s w x hp]
    refine Real.rpow_pos_of_pos ?_ (1 / p)
    have hnonneg : ∀ i ∈ s, 0 ≤ w i * (x i) ^ p :=
      fun i hi ↦ mul_nonneg (hw i hi) (Real.rpow_pos_of_pos (hx i hi) p).le
    refine lt_of_le_of_ne (sum_nonneg hnonneg) (Ne.symm fun hzero ↦ ?_)
    have hzero' : ∑ i ∈ s, w i * (x i) ^ p = 0 := hzero
    rw [sum_eq_zero_iff_of_nonneg hnonneg] at hzero'
    have hw0 : ∑ i ∈ s, w i = 0 := sum_eq_zero fun i hi ↦ by
      rcases mul_eq_zero.mp (hzero' i hi) with hwi | hxi
      · exact hwi
      · exact absurd hxi (Real.rpow_pos_of_pos (hx i hi) p).ne'
    linarith

theorem weightedPowerMean_inv {ι : Type*} (s : Finset ι) {w x : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i) (p : ℝ) :
    weightedPowerMean s w (fun i ↦ (x i)⁻¹) (-p) = (weightedPowerMean s w x p)⁻¹ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [neg_zero, weightedPowerMean_zero, ← prod_inv_distrib]
    exact prod_congr rfl fun i hi ↦ Real.inv_rpow (hx i hi) (w i)
  · rw [weightedPowerMean_of_ne_zero s w _ (neg_ne_zero.mpr hp),
      weightedPowerMean_of_ne_zero s w x hp]
    have hsum : ∑ i ∈ s, w i * ((x i)⁻¹) ^ (-p) = ∑ i ∈ s, w i * (x i) ^ p :=
      sum_congr rfl fun i hi ↦ by
        rw [Real.rpow_neg (inv_nonneg.mpr (hx i hi)) p, Real.inv_rpow (hx i hi) p, inv_inv]
    have hsum_nn : 0 ≤ ∑ i ∈ s, w i * (x i) ^ p :=
      sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (Real.rpow_nonneg (hx i hi) p)
    rw [hsum, show (1 : ℝ) / (-p) = -(1 / p) by ring, Real.rpow_neg hsum_nn (1 / p)]

private lemma weightedPowerMean_mono_of_pos {ι : Type*} (s : Finset ι) {w x : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, 0 < x i)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    weightedPowerMean s w x p ≤ weightedPowerMean s w x q := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  rw [weightedPowerMean_of_ne_zero s w x hp.ne', weightedPowerMean_of_ne_zero s w x hq.ne']
  set r : ℝ := q / p
  have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow (s := s) (w := w)
    (z := fun i ↦ (x i) ^ p) hw hw1 (fun i hi ↦ Real.rpow_nonneg (hx i hi).le p)
    ((one_le_div hp).mpr hpq)
  have hjensen' : (∑ i ∈ s, w i * (x i) ^ p) ^ r ≤ ∑ i ∈ s, w i * (x i) ^ q :=
    hjensen.trans_eq (sum_congr rfl fun i hi ↦ by
      rw [← Real.rpow_mul (hx i hi).le p r, mul_div_cancel₀ q hp.ne'])
  have hsum_nn : 0 ≤ ∑ i ∈ s, w i * (x i) ^ p :=
    sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (Real.rpow_nonneg (hx i hi).le p)
  have houter := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn r) hjensen'
    (one_div_nonneg.mpr hq.le)
  rwa [← Real.rpow_mul hsum_nn r (1 / q),
    show r * (1 / q) = 1 / p by simp only [r]; field_simp] at houter

private lemma weightedPowerMean_zero_le_of_pos {ι : Type*} (s : Finset ι) {w x : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, 0 < x i)
    {q : ℝ} (hq : 0 < q) :
    weightedPowerMean s w x 0 ≤ weightedPowerMean s w x q := by
  rw [weightedPowerMean_zero, weightedPowerMean_of_ne_zero s w x hq.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted (s := s) (w := w)
    (z := fun i ↦ (x i) ^ q) hw hw1 (fun i hi ↦ Real.rpow_nonneg (hx i hi).le q)
  have hlhs_prod : ∏ i ∈ s, ((x i) ^ q) ^ (w i) = (∏ i ∈ s, (x i) ^ (w i)) ^ q := by
    rw [← Real.finsetProd_rpow s (fun i ↦ (x i) ^ (w i))
      (fun i hi ↦ Real.rpow_nonneg (hx i hi).le (w i)) q]
    exact prod_congr rfl fun i hi ↦ by
      rw [← Real.rpow_mul (hx i hi).le q (w i), ← Real.rpow_mul (hx i hi).le (w i) q, mul_comm]
  have hprod_nn : 0 ≤ ∏ i ∈ s, (x i) ^ (w i) :=
    prod_nonneg fun i hi ↦ Real.rpow_nonneg (hx i hi).le (w i)
  have houter := Real.rpow_le_rpow (Real.rpow_nonneg hprod_nn q) (hlhs_prod ▸ hamgm)
    (one_div_nonneg.mpr hq.le)
  have hinv : ((∏ i ∈ s, (x i) ^ (w i)) ^ q) ^ (1 / q) = ∏ i ∈ s, (x i) ^ (w i) := by
    rw [one_div]; exact Real.rpow_rpow_inv hprod_nn hq.ne'
  rwa [hinv] at houter

private lemma weightedPowerMean_mono_of_nonneg {ι : Type*} (s : Finset ι) {w x : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, 0 < x i)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    weightedPowerMean s w x p ≤ weightedPowerMean s w x q := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · rcases hpq.eq_or_lt with rfl | hq_pos
    · exact le_rfl
    · exact weightedPowerMean_zero_le_of_pos s hw hw1 hx hq_pos
  · exact weightedPowerMean_mono_of_pos s hw hw1 hx hp_pos hpq

/-- **Monotonicity of weighted power means:** if `0 ≤ w i`, `∑ i ∈ s, w i = 1`, `0 < x i` on `s`,
and `p ≤ q`, then `weightedPowerMean s w x p ≤ weightedPowerMean s w x q`. -/
theorem weightedPowerMean_mono {ι : Type*} (s : Finset ι) {w x : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, 0 < x i)
    {p q : ℝ} (hpq : p ≤ q) :
    weightedPowerMean s w x p ≤ weightedPowerMean s w x q := by
  rcases le_or_gt 0 p with hp | hp
  · exact weightedPowerMean_mono_of_nonneg s hw hw1 hx hp hpq
  · have hx_inv : ∀ i ∈ s, 0 < (x i)⁻¹ := fun i hi ↦ inv_pos.mpr (hx i hi)
    have hinv_step : ∀ {r : ℝ}, r ≤ 0 →
        weightedPowerMean s w x r ≤ weightedPowerMean s w x 0 := fun {r} hr ↦ by
      have h1 := weightedPowerMean_mono_of_nonneg s hw hw1 hx_inv le_rfl (neg_nonneg.mpr hr)
      have h0 := weightedPowerMean_inv s hw (fun i hi ↦ (hx i hi).le) 0
      rw [neg_zero] at h0
      rw [h0, weightedPowerMean_inv s hw (fun i hi ↦ (hx i hi).le) r] at h1
      exact (inv_le_inv₀ (weightedPowerMean_pos s hw hw1 hx 0)
        (weightedPowerMean_pos s hw hw1 hx r)).mp h1
    rcases le_or_gt q 0 with hq | hq
    · have h1 := weightedPowerMean_mono_of_nonneg s hw hw1 hx_inv (neg_nonneg.mpr hq)
        (neg_le_neg hpq)
      rw [weightedPowerMean_inv s hw (fun i hi ↦ (hx i hi).le) q,
        weightedPowerMean_inv s hw (fun i hi ↦ (hx i hi).le) p] at h1
      exact (inv_le_inv₀ (weightedPowerMean_pos s hw hw1 hx q)
        (weightedPowerMean_pos s hw hw1 hx p)).mp h1
    · exact (hinv_step hp.le).trans (weightedPowerMean_zero_le_of_pos s hw hw1 hx hq)

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

private theorem exists_majorizes_witness :
    ∃ y x : Fin 3 → ℝ, Majorizes y x ∧ ¬ ∃ σ : Equiv.Perm (Fin 3), x = y ∘ σ := by
  refine ⟨![4, 2, 0], ![3, 2, 1], ?_, ?_⟩
  · rw [majorizes_iff_robinHoodChain]
    refine IsRobinHoodChain.single ⟨0, 2, 3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    ext i
    fin_cases i <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne] <;> norm_num
  · rintro ⟨σ, hσ⟩
    have h0 : (![4, 2, 0] : Fin 3 → ℝ) 0 = (![3, 2, 1] : Fin 3 → ℝ) (σ⁻¹ 0) := by
      simpa using (congr_fun hσ (σ⁻¹ 0)).symm
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, σ⁻¹ 0 = j := ⟨σ⁻¹ 0, rfl⟩
    fin_cases j <;> rw [hj] at h0 <;> norm_num at h0

theorem exists_weakSubmajorizes_not_majorizes :
    ∃ y x : Fin 2 → ℝ, WeakSubmajorizes y x ∧ ¬ Majorizes y x := by
  obtain ⟨x, y, hsub, _, hnot⟩ := TauCeti.exists_weaklySubmajorizedBy_not_majorizedBy
  exact ⟨y, x, hsub, hnot⟩

theorem exists_incomparable_majorizes_fin3 :
    ∃ x y : Fin 3 → ℝ, ∑ i, x i = ∑ i, y i ∧ ¬ Majorizes y x ∧ ¬ Majorizes x y :=
  TauCeti.exists_incomparable_same_sum_fin3

private theorem exists_isRobinHoodStep_witness :
    ∃ u v : Fin 2 → ℝ, IsRobinHoodStep u v ∧ u ≠ v := by
  refine ⟨![4, 0], ![3, 1], ⟨0, 1, 3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · ext i; fin_cases i <;> norm_num
  · intro h; have := congr_fun h 0; norm_num at this

private theorem exists_isSchurConvexOn_witness :
    ∃ f : (Fin 2 → ℝ) → ℝ, IsSchurConvexOn Set.univ f ∧ ¬ IsSchurConcaveOn Set.univ f := by
  refine ⟨fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2, ?_, ?_⟩
  · have h := isSchurConvexOn_sum_comp_of_convexOn (Ω := (Set.univ : Set (Fin 2 → ℝ)))
      ((Even.convexOn_pow (𝕜 := ℝ) ⟨1, rfl⟩)) (fun _ _ _ ↦ Set.mem_univ _)
    simpa only [Fin.sum_univ_two] using h
  · intro hconc
    have hmaj : Majorizes ![2, 0] ![1, 1] := (majorizes_fin2_iff 1 1 2 0).mpr (by norm_num)
    have hle := hconc (Set.mem_univ ![1, 1]) (Set.mem_univ ![2, 0]) hmaj
    norm_num at hle

theorem muirhead_am_gm_inequality {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    ∏ i : Fin n, (a i) ^ ((1 : ℝ) / (n : ℝ)) ≤ (∑ i : Fin n, a i) / (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  set β : Fin (m + 1) → ℝ := Pi.single 0 1
  set α : Fin (m + 1) → ℝ := fun _ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ)
  have hsum_β : ∑ r : Fin (m + 1), β r = 1 := by simp [β]
  have hmaj : Majorizes β α := by
    simpa only [hsum_β] using majorizes_const_average hn β
  have hmuir := muirhead_symmetricMean_le_of_majorizes hmaj ha
  have hgeom : symmetricMean α a = ∏ i : Fin (m + 1), (a i) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    rw [symmetricMean_def]
    have hterm : ∀ σ : Equiv.Perm (Fin (m + 1)),
        ∏ i : Fin (m + 1), (a (σ i)) ^ (α i) = ∏ i : Fin (m + 1), (a i) ^ (α i) :=
      fun σ ↦ Fintype.prod_equiv σ _ _ fun _ ↦ rfl
    simp_rw [hterm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, α]
    have hfac : (Nat.factorial (m + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    field_simp
  have harith : symmetricMean β a = (∑ i : Fin (m + 1), a i) / ((m + 1 : ℕ) : ℝ) := by
    rw [symmetricMean_def]
    have hterm : ∀ σ : Equiv.Perm (Fin (m + 1)),
        ∏ i : Fin (m + 1), (a (σ i)) ^ (β i) = a (σ 0) := fun σ ↦ by
      have hsingle : ∀ i : Fin (m + 1), (a (σ i)) ^ (β i) = if i = 0 then a (σ i) else 1 :=
        fun i ↦ by by_cases hi : i = 0 <;> simp [β, hi]
      rw [prod_congr rfl fun i _ ↦ hsingle i, prod_ite_eq']
      simp
    simp_rw [hterm]
    have hsum_perm : ∑ σ : Equiv.Perm (Fin (m + 1)), a (σ 0) =
        (Nat.factorial m : ℝ) * ∑ j : Fin (m + 1), a j := by
      have hbij := Fintype.sum_equiv (Equiv.Perm.decomposeFin (n := m)).symm
        (fun p : Fin (m + 1) × Equiv.Perm (Fin m) ↦ a p.1)
        (fun σ : Equiv.Perm (Fin (m + 1)) ↦ a (σ 0))
        fun p ↦ Equiv.Perm.decomposeFin_symm_apply_zero p.1 p.2 ▸ rfl
      rw [← hbij, Fintype.sum_prod_type_right]
      simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_perm, Nat.factorial_succ, Nat.cast_mul]
    have hfac_m : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp
  rwa [hgeom, harith] at hmuir

private theorem exists_muirhead_strict_witness :
    ∃ β α a : Fin 2 → ℝ,
      Majorizes β α ∧ (∀ i, 0 < a i) ∧ symmetricMean α a < symmetricMean β a := by
  refine ⟨![2, 0], ![1, 1], ![1, 4], (majorizes_fin2_iff 1 1 2 0).mpr (by norm_num),
    fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  rw [symmetricMean_def, symmetricMean_def]
  have hperm2 : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with h0 | h0
    · left; ext i; fin_cases i
      · exact congrArg Fin.val h0
      · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h0] at hne; exact (by omega : (σ 1 : ℕ) = 1)
    · right; ext i; fin_cases i
      · simp [h0]
      · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h0] at hne; simpa using (by omega : (σ 1 : ℕ) = 0)
  have hne2 : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h ↦ by
    have := Equiv.congr_fun h 0; simp at this
  have hsum1 : ∑ σ : Equiv.Perm (Fin 2), ∏ i : Fin 2, ((![1, 4] : Fin 2 → ℝ) (σ i)) ^
      ((![1, 1] : Fin 2 → ℝ) i) = 8 := by
    rw [hperm2, sum_pair hne2, Fin.prod_univ_two, Fin.prod_univ_two]; norm_num
  have hsum2 : ∑ σ : Equiv.Perm (Fin 2), ∏ i : Fin 2, ((![1, 4] : Fin 2 → ℝ) (σ i)) ^
      ((![2, 0] : Fin 2 → ℝ) i) = 17 := by
    rw [hperm2, sum_pair hne2, Fin.prod_univ_two, Fin.prod_univ_two]; norm_num
  rw [hsum1, hsum2]; norm_num

theorem exists_schur_inequality_eq_and_strict :
    (∀ r : ℝ, 0 ≤ r →
      (2 : ℝ) ^ r * (2 - 2) * (2 - 2) + 2 ^ r * (2 - 2) * (2 - 2) +
        2 ^ r * (2 - 2) * (2 - 2) = 0) ∧
    (0 < (3 : ℝ) ^ (1 : ℝ) * (3 - 2) * (3 - 1) + 2 ^ (1 : ℝ) * (2 - 1) * (2 - 3) +
      1 ^ (1 : ℝ) * (1 - 3) * (1 - 2)) :=
  ⟨fun _ _ ↦ by ring, by norm_num⟩

theorem exists_weightedPowerMean_strict_chain :
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let x : Fin 2 → ℝ := ![1, 4]
    weightedPowerMean univ w x (-1) < weightedPowerMean univ w x 0 ∧
      weightedPowerMean univ w x 0 < weightedPowerMean univ w x 1 ∧
      weightedPowerMean univ w x 1 < weightedPowerMean univ w x 2 := by
  intro w x
  have hm1 : weightedPowerMean univ w x (-1) = 8 / 5 := by
    rw [weightedPowerMean_neg_one, Fin.sum_univ_two]; norm_num [w, x]
  have h0 : weightedPowerMean univ w x 0 = 2 := by
    rw [weightedPowerMean_zero, Fin.prod_univ_two]
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    simpa [w, x] using h4
  have h1 : weightedPowerMean univ w x 1 = 5 / 2 := by
    rw [weightedPowerMean_one, Fin.sum_univ_two]; norm_num [w, x]
  have h2_lt : (5 / 2 : ℝ) < weightedPowerMean univ w x 2 := by
    rw [weightedPowerMean_of_ne_zero univ w x (by norm_num)]
    have hsum : ∑ i : Fin 2, w i * (x i) ^ (2 : ℝ) = 17 / 2 := by
      rw [Fin.sum_univ_two]; norm_num [w, x]
    rw [hsum, show (5 / 2 : ℝ) = ((5 / 2 : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) by
      rw [← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  rw [hm1, h0, h1]
  exact ⟨by norm_num, by norm_num, h2_lt⟩

end PaperLib.Analysis.MajorizationEquicont
