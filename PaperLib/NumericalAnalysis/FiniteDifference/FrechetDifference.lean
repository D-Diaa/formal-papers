module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.Group.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.Group.Basic

/-!
# The Fréchet Difference Operator

This module develops the general algebraic and topological theory of the multivariate
Fréchet-type difference operator `frechetDiff` on functions `f : V → W` from an additive
commutative monoid `V` into an additive commutative group `W`:
$$
  E_n f(x_0, \dots, x_n)
    = \sum_{\emptyset \ne I \subseteq \{0, \dots, n\}}
        (-1)^{|I| + 1 + n}\, f\!\left(\sum_{i \in I} x_i\right).
$$

## Main declarations

* `FiniteDifference.frechetDiff`, `FiniteDifference.frechetDiff_def`,
  `FiniteDifference.frechetDiff_eq_sum_zpow`: definition of the Fréchet difference operator `E_n`
  and its real-scalar integer-power form.
* `FiniteDifference.frechetDiff_zero`, `FiniteDifference.frechetDiff_one`,
  `FiniteDifference.frechetDiff_two`: explicit evaluations at orders `0`, `1`, and `2`.
* `FiniteDifference.frechetDiff_zero_fun`, `FiniteDifference.frechetDiff_zero_pi`,
  `FiniteDifference.frechetDiff_add`, `FiniteDifference.frechetDiff_sub`,
  `FiniteDifference.frechetDiff_neg`, `FiniteDifference.frechetDiff_smul`,
  `FiniteDifference.frechetDiff_zsmul`, `FiniteDifference.frechetDiff_sum`,
  `FiniteDifference.frechetDiff_const`: linearity in `f` and evaluation on constant functions.
* `FiniteDifference.frechetDiff_comp_smul`, `FiniteDifference.frechetDiff_comp_addMonoidHom`:
  compatibility with scalar scaling and additive monoid homomorphisms on the domain.
* `FiniteDifference.frechetDiff_comp_equiv`: full permutation symmetry in the `n + 1` arguments.
* `FiniteDifference.frechetDiff_succ`: unconditional step recursion reducing order `n + 1` to order
  `n` via the increment difference `y ↦ f (y + x_{n+1}) - f y - f (x_{n+1})`.
* `FiniteDifference.frechetDiff_eq_zero_of_exists_eq_zero`: vanishing when `f 0 = 0` and at least
  one coordinate is `0`.
* `FiniteDifference.frechetDiff_pow_eq_zero`,
  `FiniteDifference.frechetDiff_polynomial_eval_eq_zero`: vanishing on monomials `t ↦ t ^ d`
  (`1 ≤ d ≤ n`) and polynomials of degree `≤ n` with zero constant term over any commutative ring.
* `FiniteDifference.frechetDiff_repeat_snoc`, `FiniteDifference.frechetDiff_cons_repeat`:
  binomial expansions on `(u, …, u, v)` and `(v, u, …, u)`.
* `FiniteDifference.tendsto_frechetDiff`: preservation of pointwise limits along a filter.
* `FiniteDifference.frechetDiff_one_sq_real`,
  `FiniteDifference.frechetDiff_one_sq_real_ne_zero`,
  `FiniteDifference.frechetDiff_one_const_real_zero_coord`,
  `FiniteDifference.frechetDiff_one_const_real_zero_coord_ne_zero`: explicit evaluations over `ℝ`
  illustrating sharpness of the degree bound and the `f 0 = 0` hypothesis.
-/

namespace FiniteDifference

section Definition

variable {V W : Type*} [AddCommMonoid V] [AddCommGroup W]

/-- The order-`n` Fréchet difference operator `E_n f (x_0, …, x_n)` of a map `f : V → W` at a
tuple `x : Fin (n + 1) → V`, defined as the alternating sum over all nonempty subsets `I` of
`Fin (n + 1)` of `(-1) ^ (|I| + 1 + n) • f (∑ i ∈ I, x i)`. -/
@[expose]
public def frechetDiff (n : ℕ) (f : V → W) (x : Fin (n + 1) → V) : W :=
  ∑ I ∈ (Finset.univ : Finset (Fin (n + 1))).powerset.erase ∅,
    ((-1 : ℤ) ^ (I.card + 1 + n)) • f (∑ i ∈ I, x i)

/-- Definitional expansion of `frechetDiff`. -/
public theorem frechetDiff_def (n : ℕ) (f : V → W) (x : Fin (n + 1) → V) :
    frechetDiff n f x =
      ∑ I ∈ (Finset.univ : Finset (Fin (n + 1))).powerset.erase ∅,
        ((-1 : ℤ) ^ (I.card + 1 + n)) • f (∑ i ∈ I, x i) :=
  rfl

/-- Over a real vector space `W`, the Fréchet difference operator coincides with the alternating
sum weighted by real integer powers `(-1 : ℝ) ^ ((|I| : ℤ) - n + 1)`. -/
public theorem frechetDiff_eq_sum_zpow [Module ℝ W] (n : ℕ) (f : V → W) (x : Fin (n + 1) → V) :
    frechetDiff n f x =
      ∑ I ∈ (Finset.univ : Finset (Fin (n + 1))).powerset.erase ∅,
        ((-1 : ℝ) ^ ((I.card : ℤ) - (n : ℤ) + 1)) • f (∑ i ∈ I, x i) := by
  rw [frechetDiff_def]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul ℝ]
  congr 1
  have hpow : (-1 : ℝ) ^ ((I.card : ℤ) - (n : ℤ) + 1) = (-1 : ℝ) ^ (I.card + 1 + n) := by
    calc
      (-1 : ℝ) ^ ((I.card : ℤ) - (n : ℤ) + 1)
          = (-1 : ℝ) ^ ((I.card : ℤ) - (n : ℤ) + 1) * (-1 : ℝ) ^ ((2 * n : ℕ) : ℤ) := by
            have h2 : (-1 : ℝ) ^ ((2 * n : ℕ) : ℤ) = 1 := by
              rw [zpow_natCast, pow_mul]
              norm_num
            rw [h2, mul_one]
      _ = (-1 : ℝ) ^ (((I.card : ℤ) - (n : ℤ) + 1) + ((2 * n : ℕ) : ℤ)) :=
            (zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0) _ _).symm
      _ = (-1 : ℝ) ^ ((I.card + 1 + n : ℕ) : ℤ) := by
            congr 1
            push_cast
            ring
      _ = (-1 : ℝ) ^ (I.card + 1 + n) := zpow_natCast _ _
  rw [hpow]
  norm_cast

end Definition

section LinearityAndComposition

variable {V W : Type*} [AddCommMonoid V] [AddCommGroup W]

/-- The Fréchet difference of the constant zero function vanishes. -/
@[simp]
public theorem frechetDiff_zero_fun (n : ℕ) (x : Fin (n + 1) → V) :
    frechetDiff n (fun _ ↦ (0 : W)) x = 0 := by
  simp [frechetDiff_def]

/-- The Fréchet difference of the bundled zero function `(0 : V → W)` vanishes. -/
@[simp]
public theorem frechetDiff_zero_pi (n : ℕ) (x : Fin (n + 1) → V) :
    frechetDiff n (0 : V → W) x = 0 :=
  frechetDiff_zero_fun n x

/-- The Fréchet difference operator is additive in `f`. -/
public theorem frechetDiff_add (n : ℕ) (f g : V → W) (x : Fin (n + 1) → V) :
    frechetDiff n (fun v ↦ f v + g v) x = frechetDiff n f x + frechetDiff n g x := by
  simp only [frechetDiff_def, smul_add, Finset.sum_add_distrib]

/-- The Fréchet difference operator preserves differences in `f`. -/
public theorem frechetDiff_sub (n : ℕ) (f g : V → W) (x : Fin (n + 1) → V) :
    frechetDiff n (fun v ↦ f v - g v) x = frechetDiff n f x - frechetDiff n g x := by
  simp only [frechetDiff_def, smul_sub, Finset.sum_sub_distrib]

/-- The Fréchet difference operator commutes with negation in `f`. -/
public theorem frechetDiff_neg (n : ℕ) (f : V → W) (x : Fin (n + 1) → V) :
    frechetDiff n (fun v ↦ -f v) x = -frechetDiff n f x := by
  simp only [frechetDiff_def, smul_neg, Finset.sum_neg_distrib]

/-- The Fréchet difference operator is homogeneous with respect to distributive scalar actions on
the codomain (in particular, for any `[Ring R] [Module R W]`). -/
public theorem frechetDiff_smul {R : Type*} [DistribSMul R W] (n : ℕ) (r : R) (f : V → W)
    (x : Fin (n + 1) → V) :
    frechetDiff n (fun v ↦ r • f v) x = r • frechetDiff n f x := by
  simp only [frechetDiff_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  exact (map_zsmul (DistribSMul.toAddMonoidHom W r) _ _).symm

/-- The Fréchet difference operator commutes with integer scalar multiplication in `f`. -/
public theorem frechetDiff_zsmul (n : ℕ) (k : ℤ) (f : V → W) (x : Fin (n + 1) → V) :
    frechetDiff n (fun v ↦ k • f v) x = k • frechetDiff n f x :=
  frechetDiff_smul n k f x

/-- The Fréchet difference operator commutes with finite sums of functions. -/
public theorem frechetDiff_sum {ι : Type*} (s : Finset ι) (n : ℕ) (F : ι → V → W)
    (x : Fin (n + 1) → V) :
    frechetDiff n (fun v ↦ ∑ j ∈ s, F j v) x = ∑ j ∈ s, frechetDiff n (F j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, frechetDiff_add, ih]

/-- Scaling the argument of `f` by a distributive scalar action scales every tuple entry in
`frechetDiff`. -/
public theorem frechetDiff_comp_smul {R : Type*} [DistribSMul R V] (n : ℕ) (c : R) (f : V → W)
    (x : Fin (n + 1) → V) :
    frechetDiff n (fun v ↦ f (c • v)) x = frechetDiff n f (fun i ↦ c • x i) := by
  simp only [frechetDiff_def, Finset.smul_sum]

/-- Precomposing `f` with an additive monoid homomorphism maps every tuple entry by that
homomorphism. -/
public theorem frechetDiff_comp_addMonoidHom {U : Type*} [AddCommMonoid U] (n : ℕ) (φ : U →+ V)
    (f : V → W) (x : Fin (n + 1) → U) :
    frechetDiff n (fun u ↦ f (φ u)) x = frechetDiff n f (fun i ↦ φ (x i)) := by
  simp only [frechetDiff_def, map_sum]

/-- Evaluation of `frechetDiff` on a constant function yields `(-1) ^ n • c`. -/
public theorem frechetDiff_const (n : ℕ) (c : W) (x : Fin (n + 1) → V) :
    frechetDiff n (fun _ ↦ c) x = ((-1 : ℤ) ^ n) • c := by
  rw [frechetDiff_def, ← Finset.sum_smul]
  congr 1
  have hfull :
      ∑ I ∈ (Finset.univ : Finset (Fin (n + 1))).powerset, (-1 : ℤ) ^ (I.card + 1 + n) = 0 := by
    calc
      ∑ I ∈ (Finset.univ : Finset (Fin (n + 1))).powerset, (-1 : ℤ) ^ (I.card + 1 + n)
          = ∑ I ∈ (Finset.univ : Finset (Fin (n + 1))).powerset,
              (-1 : ℤ) ^ I.card * (-1 : ℤ) ^ (1 + n) := by
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [add_assoc, pow_add]
      _ = (∑ I ∈ (Finset.univ : Finset (Fin (n + 1))).powerset, (-1 : ℤ) ^ I.card) *
            (-1 : ℤ) ^ (1 + n) := (Finset.sum_mul _ _ _).symm
      _ = 0 := by
        rw [Finset.sum_powerset_neg_one_pow_card_of_nonempty Finset.univ_nonempty, zero_mul]
  have hsplit := Finset.add_sum_erase
    (Finset.univ : Finset (Fin (n + 1))).powerset
    (fun I ↦ (-1 : ℤ) ^ (I.card + 1 + n))
    (Finset.empty_mem_powerset _)
  rw [hfull] at hsplit
  have h0 : (-1 : ℤ) ^ ((∅ : Finset (Fin (n + 1))).card + 1 + n) = -((-1 : ℤ) ^ n) := by
    rw [Finset.card_empty, zero_add, add_comm, pow_succ]
    ring
  linarith

end LinearityAndComposition

section SymmetryAndRecursion

variable {V W : Type*} [AddCommMonoid V] [AddCommGroup W]

/-- The Fréchet difference operator is symmetric under all permutations of its `n + 1`
arguments. -/
public theorem frechetDiff_comp_equiv (n : ℕ) (f : V → W) (x : Fin (n + 1) → V)
    (σ : Equiv.Perm (Fin (n + 1))) :
    frechetDiff n f (x ∘ σ) = frechetDiff n f x := by
  rw [frechetDiff_def, frechetDiff_def]
  refine Finset.sum_bij (fun I _ ↦ I.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro I hI
    rw [Finset.mem_erase, Finset.mem_powerset] at hI ⊢
    refine ⟨?_, Finset.subset_univ _⟩
    intro hmap
    exact hI.1 (Finset.map_eq_empty.mp hmap)
  · intro I₁ _ I₂ _ h
    exact Finset.map_inj.mp h
  · intro J hJ
    refine ⟨J.map σ.symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_erase, Finset.mem_powerset] at hJ ⊢
      refine ⟨?_, Finset.subset_univ _⟩
      intro hmap
      exact hJ.1 (Finset.map_eq_empty.mp hmap)
    · ext i
      simp
  · intro I _
    rw [Finset.card_map, Finset.sum_map]
    rfl

private lemma insert_last_map_castSucc (n : ℕ) :
    insert (Fin.last n) ((Finset.univ : Finset (Fin n)).map Fin.castSuccEmb) = Finset.univ := by
  ext i
  simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
  refine Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i

private lemma last_notMem_map_castSucc (n : ℕ) :
    Fin.last n ∉ (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
  intro j
  exact Fin.castSucc_ne_last j

private lemma sum_powerset_erase_map_castSucc {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : Finset (Fin (n + 2)) → M) :
    ∑ J ∈ ((Finset.univ : Finset (Fin (n + 1))).map Fin.castSuccEmb).powerset.erase ∅, F J =
      ∑ I ∈ (Finset.univ : Finset (Fin (n + 1))).powerset.erase ∅,
        F (I.map Fin.castSuccEmb) := by
  symm
  refine Finset.sum_bij (fun I _ ↦ I.map Fin.castSuccEmb) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro I hI
    rw [Finset.mem_erase, Finset.mem_powerset] at hI ⊢
    refine ⟨fun h ↦ hI.1 (Finset.map_eq_empty.mp h), ?_⟩
    intro a ha
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at ha ⊢
    rcases ha with ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩
  · intro I₁ _ I₂ _ h
    exact Finset.map_inj.mp h
  · intro J hJ
    rw [Finset.mem_erase, Finset.mem_powerset] at hJ
    refine ⟨J.preimage Fin.castSucc (Fin.castSucc_injective _).injOn, ?_, ?_⟩
    · rw [Finset.mem_erase, Finset.mem_powerset]
      refine ⟨?_, Finset.subset_univ _⟩
      intro hpre
      apply hJ.1
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have haS := hJ.2 ha
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at haS
      rcases haS with ⟨i, rfl⟩
      have hi : i ∈ J.preimage Fin.castSucc (Fin.castSucc_injective _).injOn :=
        Finset.mem_preimage.mpr ha
      rw [hpre] at hi
      exact Finset.notMem_empty i hi
    · ext a
      simp only [Finset.mem_map, Finset.mem_preimage]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro ha
        have haS := hJ.2 ha
        simp only [Finset.mem_map, Finset.mem_univ, true_and] at haS
        rcases haS with ⟨i, rfl⟩
        exact ⟨i, ha, rfl⟩

/-- Unconditional step recursion for `frechetDiff`: order `n + 1` reduces to order `n` applied to
the increment difference `y ↦ f (y + x_{n+1}) - f y - f (x_{n+1})`, without requiring `f 0 = 0`. -/
public theorem frechetDiff_succ (n : ℕ) (f : V → W) (x : Fin (n + 2) → V) :
    frechetDiff (n + 1) f x =
      frechetDiff n
        (fun y ↦ f (y + x (Fin.last (n + 1))) - f y - f (x (Fin.last (n + 1))))
        (fun i ↦ x i.castSucc) := by
  let S : Finset (Fin (n + 2)) := (Finset.univ : Finset (Fin (n + 1))).map Fin.castSuccEmb
  let g : Finset (Fin (n + 2)) → W :=
    fun J ↦ ((-1 : ℤ) ^ (J.card + 1 + (n + 1))) • f (∑ j ∈ J, x j)
  have hS_ins : insert (Fin.last (n + 1)) S = Finset.univ := insert_last_map_castSucc (n + 1)
  have hlast : Fin.last (n + 1) ∉ S := last_notMem_map_castSucc (n + 1)
  have hfull :
      ∑ J ∈ (Finset.univ : Finset (Fin (n + 2))).powerset, g J =
        g ∅ + frechetDiff (n + 1) f x := by
    rw [frechetDiff_def]
    exact (Finset.add_sum_erase _ g (Finset.empty_mem_powerset _)).symm
  have hdecomp :
      ∑ J ∈ (Finset.univ : Finset (Fin (n + 2))).powerset, g J =
        (∑ J ∈ S.powerset, g J) + ∑ J ∈ S.powerset, g (insert (Fin.last (n + 1)) J) := by
    rw [← hS_ins, Finset.sum_powerset_insert hlast]
  have h1 : ∑ J ∈ S.powerset, g J = g ∅ - frechetDiff n f (fun i ↦ x i.castSucc) := by
    rw [← Finset.add_sum_erase _ g (Finset.empty_mem_powerset _), sub_eq_add_neg]
    congr 1
    rw [sum_powerset_erase_map_castSucc, frechetDiff_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    dsimp only [g]
    rw [Finset.card_map, Finset.sum_map, ← neg_smul, ← add_assoc, pow_succ]
    congr 1
    ring
  have h2 :
      ∑ J ∈ S.powerset, g (insert (Fin.last (n + 1)) J) =
        frechetDiff n (fun y ↦ f (y + x (Fin.last (n + 1)))) (fun i ↦ x i.castSucc) -
          frechetDiff n (fun _ ↦ f (x (Fin.last (n + 1)))) (fun i ↦ x i.castSucc) := by
    rw [← Finset.add_sum_erase _ (fun J ↦ g (insert (Fin.last (n + 1)) J))
      (Finset.empty_mem_powerset _), sub_eq_add_neg, add_comm]
    congr 1
    · rw [sum_powerset_erase_map_castSucc, frechetDiff_def]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      have hnot : Fin.last (n + 1) ∉ I.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro i _
        exact Fin.castSucc_ne_last i
      dsimp only [g]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.sum_insert hnot,
        Finset.sum_map, add_comm (x (Fin.last (n + 1)))]
      congr 1
      have hexp : I.card + 1 + 1 + (n + 1) = (I.card + 1 + n) + 2 := by omega
      rw [hexp, pow_add]
      norm_num
    · rw [frechetDiff_const, ← neg_smul]
      dsimp only [g]
      have hins : insert (Fin.last (n + 1)) (∅ : Finset (Fin (n + 2))) = {Fin.last (n + 1)} := rfl
      rw [hins, Finset.card_singleton, Finset.sum_singleton]
      congr 1
      have hexp : 1 + 1 + (n + 1) = n + 3 := by omega
      rw [hexp, pow_add]
      norm_num
  have hlin :
      frechetDiff n
          (fun y ↦ f (y + x (Fin.last (n + 1))) - f y - f (x (Fin.last (n + 1))))
          (fun i ↦ x i.castSucc) =
        frechetDiff n (fun y ↦ f (y + x (Fin.last (n + 1)))) (fun i ↦ x i.castSucc) -
          frechetDiff n f (fun i ↦ x i.castSucc) -
          frechetDiff n (fun _ ↦ f (x (Fin.last (n + 1)))) (fun i ↦ x i.castSucc) := by
    rw [frechetDiff_sub, frechetDiff_sub]
  rw [hfull, h1, h2] at hdecomp
  rw [hlin]
  have hcancel :
      frechetDiff (n + 1) f x =
        -frechetDiff n f (fun i ↦ x i.castSucc) +
          (frechetDiff n (fun y ↦ f (y + x (Fin.last (n + 1)))) (fun i ↦ x i.castSucc) -
            frechetDiff n (fun _ ↦ f (x (Fin.last (n + 1)))) (fun i ↦ x i.castSucc)) := by
    apply add_left_cancel (a := g ∅)
    rw [hdecomp]
    abel
  rw [hcancel]
  abel

/-- Order-`0` evaluation: `E_0 f (x_0) = f (x_0)`. -/
@[simp]
public theorem frechetDiff_zero (f : V → W) (x : Fin 1 → V) :
    frechetDiff 0 f x = f (x 0) := by
  have hset : (Finset.univ : Finset (Fin 1)).powerset.erase ∅ = {{0}} := by decide
  rw [frechetDiff_def, hset]
  simp

/-- Order-`1` evaluation: `E_1 f (x_0, x_1) = f (x_0 + x_1) - f (x_0) - f (x_1)`. -/
public theorem frechetDiff_one (f : V → W) (x : Fin 2 → V) :
    frechetDiff 1 f x = f (x 0 + x 1) - f (x 0) - f (x 1) := by
  rw [frechetDiff_succ, frechetDiff_zero]
  rfl

/-- Order-`2` evaluation: explicit `7`-term inclusion-exclusion expansion of `E_2 f`. -/
public theorem frechetDiff_two (f : V → W) (x : Fin 3 → V) :
    frechetDiff 2 f x =
      f (x 0 + x 1 + x 2) - f (x 0 + x 1) - f (x 0 + x 2) - f (x 1 + x 2) +
        f (x 0) + f (x 1) + f (x 2) := by
  rw [frechetDiff_succ, frechetDiff_one]
  change
    (f (x 0 + x 1 + x 2) - f (x 0 + x 1) - f (x 2)) -
        (f (x 0 + x 2) - f (x 0) - f (x 2)) -
        (f (x 1 + x 2) - f (x 1) - f (x 2)) = _
  abel

/-- If `f 0 = 0` and at least one coordinate of `x` vanishes, then `frechetDiff n f x = 0`. -/
public theorem frechetDiff_eq_zero_of_exists_eq_zero (n : ℕ) (f : V → W) (x : Fin (n + 1) → V)
    (hf0 : f 0 = 0) (hx : ∃ j : Fin (n + 1), x j = 0) :
    frechetDiff n f x = 0 := by
  rcases hx with ⟨j, hj⟩
  cases n with
  | zero =>
    rw [frechetDiff_zero, Fin.eq_zero j] at *
    rw [hj, hf0]
  | succ m =>
    let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap j (Fin.last (m + 1))
    rw [← frechetDiff_comp_equiv (m + 1) f x σ, frechetDiff_succ]
    have hlast : x (σ (Fin.last (m + 1))) = 0 := by
      simp [σ, hj]
    simp only [Function.comp_apply, hlast, add_zero, sub_self, hf0, frechetDiff_zero_fun]

end SymmetryAndRecursion

section PolynomialVanishing

/-- The order-`n` Fréchet difference vanishes on every monomial `t ↦ t ^ d` with `1 ≤ d ≤ n`
over any commutative ring `R`. -/
public theorem frechetDiff_pow_eq_zero {R : Type*} [CommRing R] (n d : ℕ) (hd1 : 1 ≤ d)
    (hdn : d ≤ n) (x : Fin (n + 1) → R) :
    frechetDiff n (fun t : R ↦ t ^ d) x = 0 := by
  induction n generalizing d with
  | zero => omega
  | succ m ih =>
    rw [frechetDiff_succ]
    set a : R := x (Fin.last (m + 1))
    have hfun :
        (fun y : R ↦ (y + a) ^ d - y ^ d - a ^ d) =
          fun y : R ↦ ∑ k ∈ Finset.Ico 1 d, (a ^ (d - k) * (d.choose k : R)) • y ^ k := by
      ext y
      rw [add_pow]
      have h0 : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      have hd_mem : d ∈ (Finset.range (d + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (Nat.lt_succ_self d)⟩
      have hsplit1 := Finset.add_sum_erase (Finset.range (d + 1))
        (fun k ↦ y ^ k * a ^ (d - k) * (d.choose k : R)) h0
      have hsplit2 := Finset.add_sum_erase ((Finset.range (d + 1)).erase 0)
        (fun k ↦ y ^ k * a ^ (d - k) * (d.choose k : R)) hd_mem
      have hset : ((Finset.range (d + 1)).erase 0).erase d = Finset.Ico 1 d := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hset] at hsplit2
      rw [← hsplit1, ← hsplit2]
      have hterm0 : y ^ 0 * a ^ (d - 0) * (d.choose 0 : R) = a ^ d := by simp
      have htermd : y ^ d * a ^ (d - d) * (d.choose d : R) = y ^ d := by simp
      rw [hterm0, htermd]
      have hsum :
          ∑ k ∈ Finset.Ico 1 d, y ^ k * a ^ (d - k) * (d.choose k : R) =
            ∑ k ∈ Finset.Ico 1 d, (a ^ (d - k) * (d.choose k : R)) • y ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_eq_mul]
        ring
      rw [hsum]
      ring
    rw [hfun, frechetDiff_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    rw [frechetDiff_smul, ih k hk.1 (by omega), smul_zero]

/-- The order-`n` Fréchet difference vanishes on every polynomial `p : Polynomial R` of degree at
most `n` with zero constant term (`p.eval 0 = 0`) over any commutative ring `R`. -/
public theorem frechetDiff_polynomial_eval_eq_zero {R : Type*} [CommRing R] (n : ℕ)
    (p : Polynomial R) (hp0 : p.eval 0 = 0) (hpdeg : p.natDegree ≤ n) (x : Fin (n + 1) → R) :
    frechetDiff n (fun t ↦ p.eval t) x = 0 := by
  have hfun :
      (fun t : R ↦ p.eval t) = fun t : R ↦ ∑ d ∈ Finset.range (n + 1), p.coeff d • t ^ d := by
    ext t
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hpdeg)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_eq_mul]
  rw [hfun, frechetDiff_sum]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [Finset.mem_range] at hd
  by_cases hd0 : d = 0
  · subst hd0
    have hc0 : p.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hp0]
    simp [hc0]
  · rw [frechetDiff_smul, frechetDiff_pow_eq_zero n d (by omega) (by omega), smul_zero]

end PolynomialVanishing

section BinomialExpansion

variable {V W : Type*} [AddCommMonoid V] [AddCommGroup W]

/-- Binomial expansion of `frechetDiff n f` evaluated at `(u, …, u, v)` (`n` copies of `u`
followed by `v`). -/
public theorem frechetDiff_repeat_snoc (n : ℕ) (f : V → W) (u v : V) :
    frechetDiff n f (Fin.snoc (fun _ : Fin n ↦ u) v) =
      ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ (k + n) * (n.choose k : ℤ)) • f (k • u + v) +
      ∑ j ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ (j + 1 + n) * (n.choose j : ℤ)) • f (j • u) := by
  let x : Fin (n + 1) → V := Fin.snoc (fun _ : Fin n ↦ u) v
  let S : Finset (Fin (n + 1)) := (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb
  let g : Finset (Fin (n + 1)) → W :=
    fun I ↦ ((-1 : ℤ) ^ (I.card + 1 + n)) • f (∑ i ∈ I, x i)
  have hS_ins : insert (Fin.last n) S = Finset.univ := insert_last_map_castSucc n
  have hlast : Fin.last n ∉ S := last_notMem_map_castSucc n
  have hScard : S.card = n := by
    simp [S]
  have hx_cast : ∀ i ∈ S, x i = u := by
    intro i hi
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨j, rfl⟩
    simp [x]
  have hx_last : x (Fin.last n) = v := by
    simp [x]
  have hfull :
      ∑ I ∈ (Finset.univ : Finset (Fin (n + 1))).powerset, g I = g ∅ + frechetDiff n f x := by
    rw [frechetDiff_def]
    exact (Finset.add_sum_erase _ g (Finset.empty_mem_powerset _)).symm
  have hdecomp :
      ∑ I ∈ (Finset.univ : Finset (Fin (n + 1))).powerset, g I =
        (∑ I ∈ S.powerset, g I) + ∑ I ∈ S.powerset, g (insert (Fin.last n) I) := by
    rw [← hS_ins, Finset.sum_powerset_insert hlast]
  have hsum_ins :
      ∑ I ∈ S.powerset, g (insert (Fin.last n) I) =
        ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ (k + n) * (n.choose k : ℤ)) • f (k • u + v) := by
    have hcongr :
        ∑ I ∈ S.powerset, g (insert (Fin.last n) I) =
          ∑ I ∈ S.powerset, ((-1 : ℤ) ^ (I.card + n)) • f (I.card • u + v) := by
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      rw [Finset.mem_powerset] at hI
      have hnot : Fin.last n ∉ I := fun h ↦ hlast (hI h)
      have hsumI : ∑ i ∈ I, x i = I.card • u := by
        rw [Finset.sum_congr rfl fun i hi ↦ hx_cast i (hI hi), Finset.sum_const]
      dsimp only [g]
      rw [Finset.card_insert_of_notMem hnot, Finset.sum_insert hnot, hx_last, hsumI, add_comm v]
      congr 1
      have hexp : I.card + 1 + 1 + n = (I.card + n) + 2 := by omega
      rw [hexp, pow_add]
      norm_num
    rw [hcongr,
      Finset.sum_powerset_apply_card (f := fun k ↦ ((-1 : ℤ) ^ (k + n)) • f (k • u + v)), hScard]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← natCast_zsmul, smul_smul, mul_comm]
  have hsum_noins :
      ∑ I ∈ S.powerset.erase ∅, g I =
        ∑ j ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ (j + 1 + n) * (n.choose j : ℤ)) • f (j • u) := by
    have hcongr :
        ∑ I ∈ S.powerset, g I =
          ∑ I ∈ S.powerset, ((-1 : ℤ) ^ (I.card + 1 + n)) • f (I.card • u) := by
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      rw [Finset.mem_powerset] at hI
      have hsumI : ∑ i ∈ I, x i = I.card • u := by
        rw [Finset.sum_congr rfl fun i hi ↦ hx_cast i (hI hi), Finset.sum_const]
      dsimp only [g]
      rw [hsumI]
    have hcard_sum :
        ∑ I ∈ S.powerset, g I =
          ∑ j ∈ Finset.range (n + 1),
            ((-1 : ℤ) ^ (j + 1 + n) * (n.choose j : ℤ)) • f (j • u) := by
      rw [hcongr,
        Finset.sum_powerset_apply_card (f := fun j ↦ ((-1 : ℤ) ^ (j + 1 + n)) • f (j • u)),
        hScard]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← natCast_zsmul, smul_smul, mul_comm]
    have hsplitL := Finset.add_sum_erase S.powerset g (Finset.empty_mem_powerset S)
    have hsplitR := Finset.add_sum_erase (Finset.range (n + 1))
      (fun j ↦ ((-1 : ℤ) ^ (j + 1 + n) * (n.choose j : ℤ)) • f (j • u))
      (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    have hset : (Finset.range (n + 1)).erase 0 = Finset.Icc 1 n := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hset] at hsplitR
    have hg0 : g ∅ = ((-1 : ℤ) ^ (0 + 1 + n) * (n.choose 0 : ℤ)) • f (0 • u) := by
      simp [g]
    apply add_left_cancel (a := g ∅)
    rw [hsplitL, hcard_sum, ← hsplitR, hg0]
  have hsplitS := Finset.add_sum_erase S.powerset g (Finset.empty_mem_powerset S)
  apply add_left_cancel (a := g ∅)
  rw [← hfull, hdecomp, ← hsplitS, hsum_ins, hsum_noins]
  abel

/-- Binomial expansion of `frechetDiff n f` evaluated at `(v, u, …, u)` (`v` followed by `n`
copies of `u`). -/
public theorem frechetDiff_cons_repeat (n : ℕ) (f : V → W) (u v : V) :
    frechetDiff n f (Fin.cons v (fun _ : Fin n ↦ u)) =
      ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ (k + n) * (n.choose k : ℤ)) • f (k • u + v) +
      ∑ j ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ (j + 1 + n) * (n.choose j : ℤ)) • f (j • u) := by
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 (Fin.last n)
  have hcomp :
      Fin.cons v (fun _ : Fin n ↦ u) = Fin.snoc (fun _ : Fin n ↦ u) v ∘ σ := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [σ, Equiv.swap_apply_left]
    · intro k
      simp only [Fin.cons_succ, Function.comp_apply, σ]
      by_cases hklast : k.succ = Fin.last n
      · rw [hklast, Equiv.swap_apply_right]
        have h0cast : (0 : Fin (n + 1)) = (⟨0, k.pos⟩ : Fin n).castSucc := rfl
        rw [h0cast, Fin.snoc_castSucc]
      · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k) hklast]
        rcases Fin.exists_castSucc_eq.mpr hklast with ⟨j, hj⟩
        rw [← hj, Fin.snoc_castSucc]
  rw [hcomp, frechetDiff_comp_equiv, frechetDiff_repeat_snoc]

end BinomialExpansion

section LimitPreservation

variable {V W : Type*} [AddCommMonoid V] [AddCommGroup W]

/-- Pointwise convergence of `F_m` along a filter `l` on all nonempty subset sums of `x` implies
convergence of `frechetDiff n (F_m m) x` to `frechetDiff n F x`. -/
public theorem tendsto_frechetDiff {α : Type*} {l : Filter α}
    [TopologicalSpace W] [ContinuousAdd W] [ContinuousNeg W]
    (n : ℕ) (F_m : α → V → W) (F : V → W) (x : Fin (n + 1) → V)
    (hF : ∀ I ∈ (Finset.univ : Finset (Fin (n + 1))).powerset.erase ∅,
      Filter.Tendsto (fun m ↦ F_m m (∑ i ∈ I, x i)) l (nhds (F (∑ i ∈ I, x i)))) :
    Filter.Tendsto (fun m ↦ frechetDiff n (F_m m) x) l (nhds (frechetDiff n F x)) := by
  simp only [frechetDiff_def]
  refine tendsto_finsetSum _ fun I hI ↦ ?_
  rcases Nat.even_or_odd (I.card + 1 + n) with he | ho
  · simp only [he.neg_one_pow, one_zsmul]
    exact hF I hI
  · simp only [ho.neg_one_pow, neg_one_zsmul]
    exact (hF I hI).neg

end LimitPreservation

section Witnesses

/-- Non-vacuity witness on `ℝ`: the order-`1` Fréchet difference of `t ↦ t ^ 2` at `(1, 1)` equals
`2`. -/
theorem frechetDiff_one_sq_real :
    frechetDiff 1 (fun t : ℝ ↦ t ^ 2) ![1, 1] = 2 := by
  rw [frechetDiff_one]
  norm_num

/-- Non-vanishing of `frechetDiff 1 (fun t : ℝ ↦ t ^ 2)` at `(1, 1)`, showing that the degree bound
`d ≤ n` in `frechetDiff_pow_eq_zero` is sharp. -/
theorem frechetDiff_one_sq_real_ne_zero :
    frechetDiff 1 (fun t : ℝ ↦ t ^ 2) ![1, 1] ≠ 0 := by
  rw [frechetDiff_one_sq_real]
  norm_num

/-- Hypothesis-sharpness witness on `ℝ`: dropping `f 0 = 0` in
`frechetDiff_eq_zero_of_exists_eq_zero` yields `frechetDiff 1 (fun _ ↦ 1) ![0, 1] = -1`
despite the vanishing coordinate `![0, 1] 0 = 0`. -/
theorem frechetDiff_one_const_real_zero_coord :
    frechetDiff 1 (fun _ : ℝ ↦ (1 : ℝ)) ![0, 1] = -1 := by
  rw [frechetDiff_one]
  norm_num

/-- Non-vanishing of `frechetDiff 1 (fun _ : ℝ ↦ 1)` at `(0, 1)`, showing that `f 0 = 0` cannot be
omitted in `frechetDiff_eq_zero_of_exists_eq_zero`. -/
theorem frechetDiff_one_const_real_zero_coord_ne_zero :
    frechetDiff 1 (fun _ : ℝ ↦ (1 : ℝ)) ![0, 1] ≠ 0 := by
  rw [frechetDiff_one_const_real_zero_coord]
  norm_num

end Witnesses

end FiniteDifference
