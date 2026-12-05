module

public import PaperLib.Algebra.ClusterAlgebra.Subalgebra
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Ice Cluster Seeds, Cluster Automorphisms, and Unimodular Kernel Extensions

Extended (ice) cluster seeds along `row : K ↪ I`, ice mutation, extended cluster algebras,
`clusterAutEquivKerMult`, `kerMultEquivFrozenTorus`, `linearEquivKerInt`, and an $A_2$ plus one
frozen witness (`exists_nontrivial_clusterAut`).
-/

public section

open Matrix

namespace ClusterAlgebra

/-! ### 1. Extended Ice Cluster Seeds and Exchange Monomials -/

/-- A labeled *ice cluster seed* along `row : K ↪ I` with tuple `x : I → F` and extended exchange
matrix `B : Matrix I K ℤ`. -/
@[ext] structure IceSeed (I K F : Type*) (row : K ↪ I) where
  /-- The tuple of mutable and frozen variables indexed by `I`. -/
  x : I → F
  /-- The extended integer exchange matrix with rows `I` and mutable columns `K`. -/
  B : Matrix I K ℤ

namespace IceSeed
variable {I K F : Type*} {row : K ↪ I} (x : I → F) (E : TauCeti.ExchangeMatrix row)
/-- Construct an `IceSeed` from a tuple `x : I → F` and a `TauCeti.ExchangeMatrix`. -/
def ofExchangeMatrix : IceSeed I K F row := ⟨x, E.matrix⟩

theorem ofExchangeMatrix_def : ofExchangeMatrix x E = ⟨x, E.matrix⟩ := by rfl

@[simp, grind =] theorem ofExchangeMatrix_x : (ofExchangeMatrix x E).x = x := by rfl

@[simp, grind =] theorem ofExchangeMatrix_B : (ofExchangeMatrix x E).B = E.matrix := by rfl
end IceSeed

section Monomials
variable {I K F F' : Type*} [Fintype I] [CommSemiring F]
/-- The positive cluster monomial $\prod_{i \in I} x_i^{[B_{i, k}]_+}$ in direction `k`. -/
def posMonomial (x : I → F) (B : Matrix I K ℤ) (k : K) : F :=
  ∏ i : I, x i ^ (B i k)⁺.toNat

/-- The negative cluster monomial $\prod_{i \in I} x_i^{[-B_{i, k}]_+}$ in direction `k`. -/
def negMonomial (x : I → F) (B : Matrix I K ℤ) (k : K) : F :=
  ∏ i : I, x i ^ (B i k)⁻.toNat

/-- The exchange binomial `posMonomial x B k + negMonomial x B k` in direction `k`. -/
def exchangeBinomial (x : I → F) (B : Matrix I K ℤ) (k : K) : F :=
  posMonomial x B k + negMonomial x B k
section
variable (x : I → F) (B : Matrix I K ℤ) (k : K)
theorem posMonomial_def : posMonomial x B k = ∏ i : I, x i ^ (B i k)⁺.toNat := by rfl

theorem negMonomial_def : negMonomial x B k = ∏ i : I, x i ^ (B i k)⁻.toNat := by rfl

theorem exchangeBinomial_def :
    exchangeBinomial x B k = posMonomial x B k + negMonomial x B k := by rfl
end
@[simp, grind =] theorem map_posMonomial [CommSemiring F'] {H : Type*} [FunLike H F F']
    [MonoidHomClass H F F'] (φ : H) (x : I → F) (B : Matrix I K ℤ) (k : K) :
    φ (posMonomial x B k) = posMonomial (φ ∘ x) B k := by simp [posMonomial_def, map_prod]

@[simp, grind =] theorem map_negMonomial [CommSemiring F'] {H : Type*} [FunLike H F F']
    [MonoidHomClass H F F'] (φ : H) (x : I → F) (B : Matrix I K ℤ) (k : K) :
    φ (negMonomial x B k) = negMonomial (φ ∘ x) B k := by simp [negMonomial_def, map_prod]

@[simp, grind =] theorem map_exchangeBinomial [CommSemiring F'] {H : Type*} [FunLike H F F']
    [RingHomClass H F F'] (φ : H) (x : I → F) (B : Matrix I K ℤ) (k : K) :
    φ (exchangeBinomial x B k) = exchangeBinomial (φ ∘ x) B k := by simp [exchangeBinomial_def]

private lemma prod_pow_congr_diag {x y : I → F} {a : I} {e : I → ℕ} (he : e a = 0)
    (hxy : ∀ i, i ≠ a → x i = y i) : (∏ i : I, x i ^ e i) = ∏ i : I, y i ^ e i :=
  Finset.prod_congr rfl fun i _ ↦
    (em (i = a)).elim (fun h ↦ by subst h; simp [he]) fun h ↦ by rw [hxy i h]

/-- When `B (row k) k = 0`, `posMonomial x B k` depends only on `x i` for `i ≠ row k`. -/
theorem posMonomial_congr_of_diag_eq_zero {row : K ↪ I} {x y : I → F} {B : Matrix I K ℤ}
    {k : K} (hB : B (row k) k = 0) (hxy : ∀ i, i ≠ row k → x i = y i) :
    posMonomial x B k = posMonomial y B k := prod_pow_congr_diag (by simp [hB]) hxy

/-- When `B (row k) k = 0`, `negMonomial x B k` depends only on `x i` for `i ≠ row k`. -/
theorem negMonomial_congr_of_diag_eq_zero {row : K ↪ I} {x y : I → F} {B : Matrix I K ℤ}
    {k : K} (hB : B (row k) k = 0) (hxy : ∀ i, i ≠ row k → x i = y i) :
    negMonomial x B k = negMonomial y B k := prod_pow_congr_diag (by simp [hB]) hxy

@[simp, grind =] theorem posMonomial_matrixMutation_same [DecidableEq I] [DecidableEq K]
    (row : K ↪ I) (x : I → F) (B : Matrix I K ℤ) (k : K) :
    posMonomial x (TauCeti.matrixMutation row B k) k = negMonomial x B k := by
  simp [posMonomial_def, negMonomial_def]

@[simp, grind =] theorem negMonomial_matrixMutation_same [DecidableEq I] [DecidableEq K]
    (row : K ↪ I) (x : I → F) (B : Matrix I K ℤ) (k : K) :
    negMonomial x (TauCeti.matrixMutation row B k) k = posMonomial x B k := by
  simp [posMonomial_def, negMonomial_def]
end Monomials

/-- Bridge to `TauCeti.clusterPosMonomial` when `row = Function.Embedding.refl K`. -/
theorem posMonomial_refl_eq {K F : Type*} [Fintype K] [CommSemiring F] (x : K → F)
    (B : Matrix K K ℤ) (k : K) : posMonomial x B k = TauCeti.clusterPosMonomial x B k := by rfl

/-- Bridge to `TauCeti.clusterNegMonomial` when `row = Function.Embedding.refl K`. -/
theorem negMonomial_refl_eq {K F : Type*} [Fintype K] [CommSemiring F] (x : K → F)
    (B : Matrix K K ℤ) (k : K) : negMonomial x B k = TauCeti.clusterNegMonomial x B k := by rfl

/-! ### 2. Ice Tuple and Seed Mutation -/

section Mutation
variable {I K F : Type*} [Fintype I] [DecidableEq I] [Field F]
/-- Mutate a variable tuple `x : I → F` in mutable direction `k : K` along `row : K ↪ I`. -/
def iceTupleMutation (row : K ↪ I) (x : I → F) (B : Matrix I K ℤ) (k : K) : I → F :=
  fun i ↦ if i = row k then (x (row k))⁻¹ * exchangeBinomial x B k else x i
section
variable (row : K ↪ I) (x : I → F) (B : Matrix I K ℤ) (k : K)
theorem iceTupleMutation_def : iceTupleMutation row x B k =
    fun i ↦ if i = row k then (x (row k))⁻¹ * exchangeBinomial x B k else x i := by rfl

@[simp, grind =] theorem iceTupleMutation_apply (i : I) : iceTupleMutation row x B k i =
    if i = row k then (x (row k))⁻¹ * exchangeBinomial x B k else x i := by rfl
end
theorem exchangeBinomial_iceTupleMutation_same [DecidableEq K] {row : K ↪ I} (x : I → F)
    {B : Matrix I K ℤ} {k : K} (hB : B (row k) k = 0) :
    exchangeBinomial (iceTupleMutation row x B k) (TauCeti.matrixMutation row B k) k =
      exchangeBinomial x B k := by
  rw [exchangeBinomial_def, posMonomial_matrixMutation_same, negMonomial_matrixMutation_same,
    negMonomial_congr_of_diag_eq_zero (y := x) hB (fun _ hi ↦ by simp [hi]),
    posMonomial_congr_of_diag_eq_zero (y := x) hB (fun _ hi ↦ by simp [hi]), add_comm]; rfl

namespace IceSeed
variable [DecidableEq K] {row : K ↪ I}
/-- Single-step mutation of an `IceSeed` in mutable direction `k : K`. -/
def mutate (s : IceSeed I K F row) (k : K) : IceSeed I K F row where
  x := iceTupleMutation row s.x s.B k; B := TauCeti.matrixMutation row s.B k

/-- Iterated left-to-right ice seed mutation along a word `w : List K`. -/
def mutateWord (s : IceSeed I K F row) (w : List K) : IceSeed I K F row :=
  w.foldl IceSeed.mutate s
section
variable (s : IceSeed I K F row)
theorem mutate_def (k : K) :
    s.mutate k = ⟨iceTupleMutation row s.x s.B k, TauCeti.matrixMutation row s.B k⟩ := by rfl

@[simp, grind =] theorem mutate_x (k : K) :
    (s.mutate k).x = iceTupleMutation row s.x s.B k := by rfl

@[simp, grind =] theorem mutate_B (k : K) :
    (s.mutate k).B = TauCeti.matrixMutation row s.B k := by rfl

theorem mutateWord_def (w : List K) : s.mutateWord w = w.foldl IceSeed.mutate s := by rfl

@[simp, grind =] theorem mutateWord_nil : s.mutateWord [] = s := by rfl

@[simp, grind =] theorem mutateWord_cons (k : K) (w : List K) :
    s.mutateWord (k :: w) = (s.mutate k).mutateWord w := by rfl

@[simp, grind =] theorem mutateWord_append (w₁ w₂ : List K) :
    s.mutateWord (w₁ ++ w₂) = (s.mutateWord w₁).mutateWord w₂ := List.foldl_append

theorem mutateWord_concat (w : List K) (k : K) :
    s.mutateWord (w ++ [k]) = (s.mutateWord w).mutate k := by simp
end
/-- Away from `row k`, `(s.mutate k).x i = s.x i`. -/
theorem mutate_x_of_ne (s : IceSeed I K F row) {k : K} {i : I} (h : i ≠ row k) :
    (s.mutate k).x i = s.x i := by simp [h]

/-- Every frozen vertex `i ∉ Set.range row` is fixed by `IceSeed.mutate`. -/
theorem mutate_x_frozen (s : IceSeed I K F row) (k : K) {i : I} (hi : i ∉ Set.range row) :
    (s.mutate k).x i = s.x i := s.mutate_x_of_ne fun h ↦ hi ⟨k, h.symm⟩

/-- Exchange relation for an `IceSeed` when `s.x (row k) ≠ 0`. -/
theorem mul_mutate_x_same (s : IceSeed I K F row) {k : K} (hx : s.x (row k) ≠ 0) :
    s.x (row k) * (s.mutate k).x (row k) = exchangeBinomial s.x s.B k := by
  simp [mul_inv_cancel_left₀ hx]

/-- Involutivity of `IceSeed.mutate` when `s.B (row k) k = 0`, `s.x (row k) ≠ 0`, and
`exchangeBinomial s.x s.B k ≠ 0`. -/
theorem mutate_mutate (s : IceSeed I K F row) {k : K} (hB : s.B (row k) k = 0)
    (hx : s.x (row k) ≠ 0) (hE : exchangeBinomial s.x s.B k ≠ 0) : (s.mutate k).mutate k = s := by
  ext i j <;> [by_cases hik : i = row k; simp]
  · subst hik; simp only [mutate_x, mutate_B, iceTupleMutation_apply, ↓reduceIte,
      exchangeBinomial_iceTupleMutation_same s.x hB]
    rw [inv_mul_eq_iff_eq_mul₀ (mul_ne_zero (inv_ne_zero hx) hE), mul_right_comm,
      inv_mul_cancel₀ hx, one_mul]
  · simp [hik]

/-- Every frozen vertex `i ∉ Set.range row` is fixed by `IceSeed.mutateWord`. -/
theorem mutateWord_x_frozen (s : IceSeed I K F row) (w : List K) {i : I}
    (hi : i ∉ Set.range row) : (s.mutateWord w).x i = s.x i := by
  induction w generalizing s with
  | nil => rfl | cons k _ ih => rw [mutateWord_cons, ih, s.mutate_x_frozen k hi]
end IceSeed
end Mutation

/-! ### 3. Extended Cluster Algebras and Cluster Automorphism Groups -/

namespace IceSeed
variable {I K F : Type*} {row : K ↪ I} [Fintype I] [DecidableEq I] [DecidableEq K] [Field F]
/-- All cluster and frozen variables `(s.mutateWord w).x i` reachable from `s`. -/
def clusterVariables (s : IceSeed I K F row) : Set F :=
  { z | ∃ (w : List K) (i : I), (s.mutateWord w).x i = z }

theorem clusterVariables_def (s : IceSeed I K F row) :
    s.clusterVariables = { z | ∃ (w : List K) (i : I), (s.mutateWord w).x i = z } := by rfl

@[simp, grind =] theorem mem_clusterVariables {s : IceSeed I K F row} {z : F} :
    z ∈ s.clusterVariables ↔ ∃ (w : List K) (i : I), (s.mutateWord w).x i = z := Iff.rfl

/-- The extended cluster `R`-algebra generated by `s.clusterVariables` and frozen inverses. -/
def clusterAlgebra (R : Type*) [CommSemiring R] [Algebra R F]
    (s : IceSeed I K F row) : Subalgebra R F :=
  Algebra.adjoin R (s.clusterVariables ∪ { z | ∃ i : I, i ∉ Set.range row ∧ (s.x i)⁻¹ = z })
section
variable (R : Type*) [CommSemiring R] [Algebra R F] (s : IceSeed I K F row)
theorem clusterAlgebra_def : s.clusterAlgebra R = Algebra.adjoin R
    (s.clusterVariables ∪ { z | ∃ i : I, i ∉ Set.range row ∧ (s.x i)⁻¹ = z }) := by rfl

/-- Every cluster variable of `s` lies in `s.clusterAlgebra R`. -/
theorem clusterVariables_subset_clusterAlgebra :
    s.clusterVariables ⊆ (s.clusterAlgebra R : Set F) :=
  Set.Subset.trans Set.subset_union_left Algebra.subset_adjoin

/-- Every initial variable `s.x i` lies in `s.clusterAlgebra R`. -/
theorem x_mem_clusterAlgebra (i : I) : s.x i ∈ s.clusterAlgebra R :=
  s.clusterVariables_subset_clusterAlgebra R ⟨[], i, rfl⟩

/-- Every frozen inverse `(s.x i)⁻¹` (`i ∉ Set.range row`) lies in `s.clusterAlgebra R`. -/
theorem inv_frozen_mem_clusterAlgebra {i : I} (hi : i ∉ Set.range row) :
    (s.x i)⁻¹ ∈ s.clusterAlgebra R := Algebra.subset_adjoin (Or.inr ⟨i, hi, rfl⟩)
end
end IceSeed

section ClusterAutGroup
variable {I K F : Type*} {row : K ↪ I} [Fintype I] [DecidableEq I] [DecidableEq K] [Field F]
/-- The group of `k`-algebra automorphisms of `s.clusterAlgebra k` scaling every cluster variable
by a unit scalar `c ∈ kˣ`. -/
def clusterAutGroup (k : Type*) [Field k] [Algebra k F] (s : IceSeed I K F row) :
    Subgroup (s.clusterAlgebra k ≃ₐ[k] s.clusterAlgebra k) where
  carrier := { φ | ∀ z, (hz : z ∈ s.clusterVariables) → ∃ c : kˣ,
    φ ⟨z, s.clusterVariables_subset_clusterAlgebra k hz⟩ =
      algebraMap k _ (c : k) * ⟨z, s.clusterVariables_subset_clusterAlgebra k hz⟩ }
  one_mem' _ _ := ⟨1, by simp⟩
  mul_mem' {φ₁ φ₂} h₁ h₂ z hz := by
    obtain ⟨c₁, hc₁⟩ := h₁ z hz; obtain ⟨c₂, hc₂⟩ := h₂ z hz; refine ⟨c₂ * c₁, ?_⟩
    change φ₁ (φ₂ ⟨z, _⟩) = _; rw [hc₂, map_mul, AlgEquiv.commutes, hc₁]; simp [mul_assoc]
  inv_mem' {φ} h z hz := by
    obtain ⟨c, hc⟩ := h z hz; refine ⟨c⁻¹, ?_⟩
    have hi := congr_arg (fun a ↦ algebraMap k (s.clusterAlgebra k) ((c⁻¹ : kˣ) : k) * a)
      (congr_arg φ.symm hc).symm
    rw [AlgEquiv.symm_apply_apply, map_mul, AlgEquiv.commutes, ← mul_assoc, ← map_mul] at hi
    simpa using hi

@[simp, grind =] theorem mem_clusterAutGroup {k : Type*} [Field k] [Algebra k F]
    {s : IceSeed I K F row} {φ : s.clusterAlgebra k ≃ₐ[k] s.clusterAlgebra k} :
    φ ∈ clusterAutGroup k s ↔ ∀ z, (hz : z ∈ s.clusterVariables) → ∃ c : kˣ,
      φ ⟨z, s.clusterVariables_subset_clusterAlgebra k hz⟩ =
        algebraMap k _ (c : k) * ⟨z, s.clusterVariables_subset_clusterAlgebra k hz⟩ := Iff.rfl
end ClusterAutGroup

/-! ### 4. Ambient Initial Seed, Automorphism-Kernel Isomorphism, and Unimodular Extension -/

section
variable {I K : Type*} [Fintype I] (B : Matrix I K ℤ) (k : Type*) [CommGroupWithZero k]
/-- The Laurent multiplicity homomorphism `(I → kˣ) →* (K → kˣ)`. -/
def multMap : (I → kˣ) →* (K → kˣ) where
  toFun t j := ∏ i : I, t i ^ B i j
  map_one' := by ext j; simp
  map_mul' t₁ t₂ := by ext j; simp [mul_zpow, Finset.prod_mul_distrib]

theorem multMap_def : multMap B k =
    { toFun := fun t j ↦ ∏ i : I, t i ^ B i j
      map_one' := by ext j; simp
      map_mul' := fun t₁ t₂ ↦ by ext j; simp [mul_zpow, Finset.prod_mul_distrib] } := by rfl

@[simp, grind =] theorem multMap_apply (t : I → kˣ) (j : K) :
    multMap B k t j = ∏ i : I, t i ^ B i j := by rfl
end
section
variable (k : Type*) [Field k] {I K : Type*} {row : K ↪ I} (E : TauCeti.ExchangeMatrix row)
/-- The canonical initial ice seed of `E` in `FractionRing (MvPolynomial I k)`. -/
noncomputable def initialSeed : IceSeed I K (FractionRing (MvPolynomial I k)) row :=
  IceSeed.ofExchangeMatrix
    (fun i ↦ algebraMap (MvPolynomial I k) (FractionRing (MvPolynomial I k)) (MvPolynomial.X i)) E

theorem initialSeed_def : initialSeed k E = IceSeed.ofExchangeMatrix
    (fun i ↦
      algebraMap (MvPolynomial I k) (FractionRing (MvPolynomial I k)) (MvPolynomial.X i)) E := by
  rfl

@[simp, grind =] theorem initialSeed_x (i : I) : (initialSeed k E).x i =
    algebraMap (MvPolynomial I k) (FractionRing (MvPolynomial I k)) (MvPolynomial.X i) := by
  rfl

@[simp, grind =] theorem initialSeed_B : (initialSeed k E).B = E.matrix := by rfl
end

section InitialSeedPos
private noncomputable def intToFrac (k I : Type*) [Field k] :
    MvPolynomial I ℤ →+* FractionRing (MvPolynomial I k) :=
  (algebraMap (MvPolynomial I k) _).comp (MvPolynomial.map (Int.castRingHom k))

private def IsPosRatio (k : Type*) [Field k] {I : Type*}
    (z : FractionRing (MvPolynomial I k)) : Prop :=
  ∃ p q : MvPolynomial I ℤ, 0 < MvPolynomial.eval (fun _ ↦ (1 : ℤ)) p ∧
    0 < MvPolynomial.eval (fun _ ↦ (1 : ℤ)) q ∧ intToFrac k I q * z = intToFrac k I p
variable {k I K : Type*} [Field k]
private lemma IsPosRatio.ne_zero [CharZero k] {z : FractionRing (MvPolynomial I k)}
    (hz : IsPosRatio k z) : z ≠ 0 := fun h0 ↦ by
  obtain ⟨p, _, hp, _, hrel⟩ := hz; rw [h0, mul_zero] at hrel
  have hp0 : p = 0 := ((IsFractionRing.injective (MvPolynomial I k) _).comp
    (MvPolynomial.map_injective _ Int.cast_injective))
      (hrel.symm.trans (map_zero (intToFrac k I)).symm)
  simp [hp0] at hp

private lemma IsPosRatio.mul {x y : FractionRing (MvPolynomial I k)} (hx : IsPosRatio k x)
    (hy : IsPosRatio k y) : IsPosRatio k (x * y) := by
  obtain ⟨px, qx, hpx, hqx, hrx⟩ := hx; obtain ⟨py, qy, hpy, hqy, hry⟩ := hy
  exact ⟨px * py, qx * qy, by simpa using mul_pos hpx hpy, by simpa using mul_pos hqx hqy,
    by rw [map_mul, map_mul, mul_mul_mul_comm, hrx, hry]⟩

private lemma IsPosRatio.add {x y : FractionRing (MvPolynomial I k)} (hx : IsPosRatio k x)
    (hy : IsPosRatio k y) : IsPosRatio k (x + y) := by
  obtain ⟨px, qx, hpx, hqx, hrx⟩ := hx; obtain ⟨py, qy, hpy, hqy, hry⟩ := hy
  refine ⟨px * qy + qx * py, qx * qy, by simpa using add_pos (mul_pos hpx hqy) (mul_pos hqx hpy),
    by simpa using mul_pos hqx hqy,
    by rw [map_add, map_mul, map_mul, map_mul, mul_add, ← hrx, ← hry]; ring⟩

private lemma IsPosRatio.prod_pow [Fintype I] {x : I → FractionRing (MvPolynomial I k)}
    (hx : ∀ i, IsPosRatio k (x i)) (e : I → ℕ) : IsPosRatio k (∏ i : I, x i ^ e i) :=
  Finset.prod_induction _ (IsPosRatio k) (fun _ _ ↦ IsPosRatio.mul) ⟨1, 1, by simp⟩ fun i _ ↦
    Nat.rec ⟨1, 1, by simp⟩ (fun _ ih ↦ ih.mul (hx i)) (e i)

private lemma initialSeed_mutateWord_posAtOne [CharZero k] [Fintype I] [DecidableEq I]
    [DecidableEq K] {row : K ↪ I} (E : TauCeti.ExchangeMatrix row) (w : List K) (i : I) :
    IsPosRatio k (((initialSeed k E).mutateWord w).x i) := by
  induction w using List.reverseRecOn generalizing i with
  | nil => exact ⟨MvPolynomial.X i, 1, by simp [intToFrac]⟩
  | append_singleton u j ih =>
    rw [IceSeed.mutateWord_concat]; by_cases hij : i = row j
    · subst hij; rw [IceSeed.mutate_x, iceTupleMutation_apply]; simp only [↓reduceIte]
      have hz0 := IsPosRatio.ne_zero (ih (row j)); obtain ⟨p, q, hp, hq, hrel⟩ := ih (row j)
      exact IsPosRatio.mul ⟨q, p, hq, hp, by rw [← hrel, mul_assoc, mul_inv_cancel₀ hz0, mul_one]⟩
        ((IsPosRatio.prod_pow ih _).add (IsPosRatio.prod_pow ih _))
    · rw [IceSeed.mutate_x_of_ne _ hij]; exact ih i

/-- Over characteristic zero, every cluster variable along any word from `initialSeed k E`
is nonzero. -/
theorem initialSeed_mutateWord_x_ne_zero [CharZero k] [Fintype I] [DecidableEq I] [DecidableEq K]
    {row : K ↪ I} (E : TauCeti.ExchangeMatrix row) (w : List K) (i : I) :
    ((initialSeed k E).mutateWord w).x i ≠ 0 :=
  IsPosRatio.ne_zero (initialSeed_mutateWord_posAtOne (k := k) E w i)

/-- Over characteristic zero, every exchange binomial along any word from `initialSeed k E`
is nonzero. -/
theorem initialSeed_exchangeBinomial_ne_zero [CharZero k] [Fintype I] [DecidableEq I]
    [DecidableEq K] {row : K ↪ I} (E : TauCeti.ExchangeMatrix row) (w : List K) (j : K) :
    exchangeBinomial ((initialSeed k E).mutateWord w).x ((initialSeed k E).mutateWord w).B j ≠ 0 :=
  have ih := initialSeed_mutateWord_posAtOne (k := k) E w
  IsPosRatio.ne_zero ((IsPosRatio.prod_pow ih _).add (IsPosRatio.prod_pow ih _))
end InitialSeedPos

section LamSpeyer
private noncomputable def scalePolyEquiv {I k : Type*} [Field k] (t : I → kˣ) :
    MvPolynomial I k ≃ₐ[k] MvPolynomial I k :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun i ↦ (t i : k) • MvPolynomial.X i)
    (MvPolynomial.aeval fun i ↦ (t i : k)⁻¹ • MvPolynomial.X i)
    (MvPolynomial.algHom_ext fun _ ↦ by simp [Units.ne_zero])
    (MvPolynomial.algHom_ext fun _ ↦ by simp [Units.ne_zero])

private noncomputable def scaleFracEquiv {I k : Type*} [Field k] (t : I → kˣ) :
    FractionRing (MvPolynomial I k) ≃ₐ[k] FractionRing (MvPolynomial I k) :=
  IsFractionRing.algEquivOfAlgEquiv (scalePolyEquiv t)

private lemma scaleFracEquiv_x {I k K : Type*} [Field k] {row : K ↪ I}
    (E : TauCeti.ExchangeMatrix row) (t : I → kˣ) (i : I) :
    scaleFracEquiv t ((initialSeed k E).x i) =
      algebraMap k (FractionRing (MvPolynomial I k)) (t i : k) * (initialSeed k E).x i := by
  rw [initialSeed_x, scaleFracEquiv, IsFractionRing.algEquivOfAlgEquiv_algebraMap, scalePolyEquiv]
  simp [Algebra.smul_def, IsScalarTower.algebraMap_apply k (MvPolynomial I k)]

private lemma scaleFracEquiv_symm {I k : Type*} [Field k] (t : I → kˣ) :
    (scaleFracEquiv t).symm = scaleFracEquiv t⁻¹ := by
  have hp (p : MvPolynomial I k) : scalePolyEquiv t (scalePolyEquiv t⁻¹ p) = p :=
    DFunLike.congr_fun (MvPolynomial.algHom_ext fun _ ↦ by
      simp [scalePolyEquiv, smul_smul, Units.ne_zero] :
      (scalePolyEquiv t).toAlgHom.comp (scalePolyEquiv t⁻¹).toAlgHom = AlgHom.id k _) p
  ext z; obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial I k) z
  apply (scaleFracEquiv t).injective; rw [AlgEquiv.apply_symm_apply]
  simp [scaleFracEquiv, IsFractionRing.algEquivOfAlgEquiv_algebraMap, hp]

private lemma prod_zpow_pos_eq_neg {I G : Type*} [Fintype I] [CommGroup G] (t : I → G) (v : I → ℤ)
    (hv : ∏ i : I, t i ^ v i = 1) : (∏ i : I, t i ^ (v i)⁺) = ∏ i : I, t i ^ (v i)⁻ := by
  rw [← mul_inv_eq_one, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  exact (Finset.prod_congr rfl fun _ _ ↦ by
    rw [← zpow_neg, ← zpow_add, ← sub_eq_add_neg, posPart_sub_negPart]).trans hv

private lemma prod_zpow_toNat {I G : Type*} [Fintype I] [CommGroup G] (t : I → G) (f : I → ℤ)
    (hf : ∀ i, 0 ≤ f i) : (∏ i : I, t i ^ (f i).toNat) = ∏ i : I, t i ^ f i :=
  Finset.prod_congr rfl fun _ _ ↦ by rw [← zpow_natCast, Int.toNat_of_nonneg (hf _)]

private lemma scale_prod_pow {I k A : Type*} [Fintype I] [CommSemiring k] [CommSemiring A]
    [Algebra k A] (t : I → kˣ) (x : I → A) (e : I → ℕ) :
    (∏ i : I, (algebraMap k A (t i : k) * x i) ^ e i) =
      algebraMap k A ((∏ i : I, t i ^ e i : kˣ) : k) * ∏ i : I, x i ^ e i := by
  have hc : ((∏ i : I, t i ^ e i : kˣ) : k) = ∏ i : I, (t i : k) ^ e i := by simp
  rw [hc, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [mul_pow, map_pow]

private lemma initialSeed_x_ne_zero {I K k : Type*} [Field k] {row : K ↪ I}
    (E : TauCeti.ExchangeMatrix row) (i : I) : (initialSeed k E).x i ≠ 0 := by
  rw [initialSeed_x, ← map_zero (algebraMap (MvPolynomial I k) (FractionRing (MvPolynomial I k)))]
  exact (IsFractionRing.injective (MvPolynomial I k) _).ne (MvPolynomial.X_ne_zero i)

section LamSpeyerCtx
variable {I K k : Type*} [Fintype I] [DecidableEq I] [DecidableEq K] [Field k] {row : K ↪ I}
private lemma scale_monomials_and_step (B : Matrix I K ℤ) (t : I → kˣ)
    (ht : t ∈ (multMap B k).ker) (hdiag : ∀ m : K, B (row m) m = 0) (m : K) :
    Function.update t (row m) ((t (row m))⁻¹ * ∏ i : I, t i ^ (B i m)⁺) ∈
      (multMap (TauCeti.matrixMutation row B m) k).ker := by
  classical
  let c : kˣ := ∏ i : I, t i ^ (B i m)⁺; let t' := Function.update t (row m) ((t (row m))⁻¹ * c)
  have hker j : ∏ i : I, t i ^ B i j = 1 := congr_fun (MonoidHom.mem_ker.mp ht) j
  have hdrop (f : ℤ → ℤ) (hf : f 0 = 0) :
      (∏ i ∈ Finset.univ.erase (row m), t i ^ f (B i m)) = ∏ i : I, t i ^ f (B i m) := by
    have h := Finset.mul_prod_erase Finset.univ (fun i ↦ t i ^ f (B i m)) (Finset.mem_univ (row m))
    rwa [hdiag m, hf, zpow_zero, one_mul] at h
  have hdropPos : (∏ i ∈ Finset.univ.erase (row m), t i ^ (B i m)⁺) = c := hdrop _ posPart_zero
  have hdropNeg : (∏ i ∈ Finset.univ.erase (row m), t i ^ (B i m)⁻) = c :=
    (hdrop _ negPart_zero).trans (prod_zpow_pos_eq_neg t (fun i ↦ B i m) (hker m)).symm
  rw [MonoidHom.mem_ker]; funext j; simp only [multMap_apply, Pi.one_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (row m))]
  by_cases hjm : j = m
  · subst hjm; simp only [Function.update_self, TauCeti.matrixMutation_apply_col, hdiag j,
      neg_zero, zpow_zero, one_mul]
    have hp : (∏ i ∈ Finset.univ.erase (row j), t' i ^ (-B i j)) = ∏ i : I, (t i ^ B i j)⁻¹ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (t i ^ B i j)⁻¹) (Finset.mem_univ (row j)),
        hdiag j, zpow_zero, inv_one, one_mul]
      exact Finset.prod_congr rfl fun i hi ↦ by
        simp only [t', Function.update_of_ne (Finset.ne_of_mem_erase hi), zpow_neg]
    exact hp.trans (by rw [Finset.prod_inv_distrib, hker j, inv_one])
  · have hrowPart : t' (row m) ^ TauCeti.matrixMutation row B m (row m) j =
        t (row m) ^ B (row m) j * c ^ (-B (row m) j) := by simp [t', mul_zpow, mul_comm]
    have hrest : (∏ i ∈ Finset.univ.erase (row m), t' i ^ TauCeti.matrixMutation row B m i j) =
        (∏ i ∈ Finset.univ.erase (row m), t i ^ B i j) * c ^ B (row m) j := by
      have hc : (∏ i ∈ Finset.univ.erase (row m), t' i ^ TauCeti.matrixMutation row B m i j) =
          ∏ i ∈ Finset.univ.erase (row m), (t i ^ B i j * (t i ^ (B i m)⁺) ^ (B (row m) j)⁺ *
            (t i ^ (B i m)⁻) ^ (-(B (row m) j)⁻)) := Finset.prod_congr rfl fun i hi ↦ by
        have him := Finset.ne_of_mem_erase hi
        simp only [t', Function.update_of_ne him, TauCeti.matrixMutation_apply_of_ne him hjm,
          sub_eq_add_neg, zpow_add, ← zpow_mul, mul_neg, mul_assoc]
      rw [hc]; simp only [Finset.prod_mul_distrib, Finset.prod_zpow, hdropPos, hdropNeg, mul_assoc,
        ← zpow_add, ← sub_eq_add_neg, posPart_sub_negPart]
    have hprod : t (row m) ^ B (row m) j * (∏ i ∈ Finset.univ.erase (row m), t i ^ B i j) = 1 :=
      (Finset.mul_prod_erase Finset.univ (fun i ↦ t i ^ B i j) (Finset.mem_univ (row m))).trans
        (hker j)
    rw [hrowPart, hrest, mul_mul_mul_comm, hprod, one_mul, ← zpow_add, neg_add_cancel, zpow_zero]

private lemma initialSeed_isSkewSymmetrizer (E : TauCeti.ExchangeMatrix row) (u : List K) :
    (((initialSeed k E).mutateWord u).B.submatrix row id).IsSkewSymmetrizer E.symmetrizer := by
  induction u using List.reverseRecOn with
  | nil => exact E.isSkewSymmetrizer | append_singleton _ d ihr =>
    rw [IceSeed.mutateWord_concat, IceSeed.mutate_B, ← TauCeti.matrixMutation_refl_submatrix_row]
    exact ihr.matrixMutation d

private lemma scaleFracEquiv_mutateWord (E : TauCeti.ExchangeMatrix row) (t : I → kˣ)
    (ht : t ∈ (multMap E.matrix k).ker) (w : List K) :
    ∃ t_w : I → kˣ, t_w ∈ (multMap ((initialSeed k E).mutateWord w).B k).ker ∧
      ∀ i : I, scaleFracEquiv t (((initialSeed k E).mutateWord w).x i) =
        algebraMap k _ (t_w i : k) * ((initialSeed k E).mutateWord w).x i := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨t, ht, fun i ↦ scaleFracEquiv_x E t i⟩
  | append_singleton u m ih =>
    obtain ⟨t_u, hker_u, hx_u⟩ := ih; let s := (initialSeed k E).mutateWord u
    let c : kˣ := ∏ i : I, t_u i ^ (s.B i m)⁺
    have hc_pos : (∏ i : I, t_u i ^ (s.B i m)⁺.toNat) = c :=
      prod_zpow_toNat t_u _ fun _ ↦ posPart_nonneg _
    have hc_neg : (∏ i : I, t_u i ^ (s.B i m)⁻.toNat) = c :=
      (prod_zpow_toNat t_u _ fun _ ↦ negPart_nonneg _).trans
        (prod_zpow_pos_eq_neg t_u _ (congr_fun (MonoidHom.mem_ker.mp hker_u) m)).symm
    refine ⟨Function.update t_u (row m) ((t_u (row m))⁻¹ * c),
      by rw [IceSeed.mutateWord_concat, IceSeed.mutate_B]
         exact scale_monomials_and_step s.B t_u hker_u
           (fun m' ↦ (initialSeed_isSkewSymmetrizer E u).apply_self m') m, fun i ↦ ?_⟩
    rw [IceSeed.mutateWord_concat]; by_cases him : i = row m
    · subst him; rw [IceSeed.mutate_x, iceTupleMutation_apply]
      simp only [↓reduceIte, Function.update_self, map_mul, map_inv₀, map_exchangeBinomial]
      have hxs : ∀ a, scaleFracEquiv t (s.x a) = algebraMap k _ (t_u a : k) * s.x a := hx_u
      have hpos : posMonomial (scaleFracEquiv t ∘ s.x) s.B m =
          algebraMap k _ (c : k) * posMonomial s.x s.B m := by
        simp only [posMonomial_def, Function.comp_apply, hxs, scale_prod_pow, hc_pos]
      have hneg : negMonomial (scaleFracEquiv t ∘ s.x) s.B m =
          algebraMap k _ (c : k) * negMonomial s.x s.B m := by
        simp only [negMonomial_def, Function.comp_apply, hxs, scale_prod_pow, hc_neg]
      rw [exchangeBinomial_def, hpos, hneg, ← mul_add, ← exchangeBinomial_def, hxs (row m),
        Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]; ring
    · rw [IceSeed.mutate_x_of_ne s him, Function.update_of_ne him, hx_u i]

private lemma scaleFracEquiv_mem_clusterAlgebra (E : TauCeti.ExchangeMatrix row) (t : I → kˣ)
    (ht : t ∈ (multMap E.matrix k).ker) {z : FractionRing (MvPolynomial I k)}
    (hz : z ∈ (initialSeed k E).clusterAlgebra k) :
    scaleFracEquiv t z ∈ (initialSeed k E).clusterAlgebra k := by
  let s₀ := initialSeed k E; refine Algebra.adjoin_induction ?_
    (fun r ↦ by rw [AlgEquiv.commutes]; exact Subalgebra.algebraMap_mem _ r)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Subalgebra.add_mem _ hx hy)
    (fun _ _ _ _ hx hy ↦ by rw [map_mul]; exact Subalgebra.mul_mem _ hx hy) hz
  rintro x (⟨w, i, rfl⟩ | ⟨i, hi, rfl⟩)
  · obtain ⟨t_w, _, hx⟩ := scaleFracEquiv_mutateWord E t ht w; rw [hx i]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (s₀.clusterVariables_subset_clusterAlgebra k ⟨w, i, rfl⟩)
  · rw [map_inv₀, scaleFracEquiv_x, mul_inv, ← map_inv₀]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (s₀.inv_frozen_mem_clusterAlgebra k hi)

private noncomputable def scaleClusterAut (E : TauCeti.ExchangeMatrix row)
    (t : ↥(multMap E.matrix k).ker) : ↥(clusterAutGroup k (initialSeed k E)) :=
  ⟨{ toFun := fun a ↦ ⟨scaleFracEquiv t.1 a.1, scaleFracEquiv_mem_clusterAlgebra E t.1 t.2 a.2⟩
     invFun := fun a ↦ ⟨(scaleFracEquiv t.1).symm a.1, scaleFracEquiv_symm t.1 ▸
       scaleFracEquiv_mem_clusterAlgebra E t.1⁻¹ (Subgroup.inv_mem _ t.2) a.2⟩
     left_inv := fun a ↦ Subtype.ext ((scaleFracEquiv t.1).symm_apply_apply a.1)
     right_inv := fun a ↦ Subtype.ext ((scaleFracEquiv t.1).apply_symm_apply a.1)
     map_mul' := fun a b ↦ Subtype.ext (map_mul (scaleFracEquiv t.1) a.1 b.1)
     map_add' := fun a b ↦ Subtype.ext (map_add (scaleFracEquiv t.1) a.1 b.1)
     commutes' := fun r ↦ Subtype.ext (AlgEquiv.commutes (scaleFracEquiv t.1) r) },
   mem_clusterAutGroup.mpr fun _ ⟨w, i, hw⟩ ↦ by
     subst hw; obtain ⟨t_w, _, hx⟩ := scaleFracEquiv_mutateWord E t.1 t.2 w
     exact ⟨t_w i, Subtype.ext (hx i)⟩⟩

private lemma clusterAut_extractUnit_unique (E : TauCeti.ExchangeMatrix row)
    {φ : (initialSeed k E).clusterAlgebra k ≃ₐ[k] (initialSeed k E).clusterAlgebra k}
    {i : I} {c₁ c₂ : kˣ}
    (h₁ : φ ⟨(initialSeed k E).x i, (initialSeed k E).x_mem_clusterAlgebra k i⟩ = algebraMap k _
      (c₁ : k) * ⟨(initialSeed k E).x i, (initialSeed k E).x_mem_clusterAlgebra k i⟩)
    (h₂ : φ ⟨(initialSeed k E).x i, (initialSeed k E).x_mem_clusterAlgebra k i⟩ = algebraMap k _
      (c₂ : k) * ⟨(initialSeed k E).x i, (initialSeed k E).x_mem_clusterAlgebra k i⟩) : c₁ = c₂ :=
  Units.val_inj.mp (RingHom.injective (algebraMap k (FractionRing (MvPolynomial I k)))
    (mul_right_cancel₀ (initialSeed_x_ne_zero (k := k) E i)
      (congr_arg Subtype.val (h₁.symm.trans h₂))))

private noncomputable def extractUnitTuple (E : TauCeti.ExchangeMatrix row)
    (φ : ↥(clusterAutGroup k (initialSeed k E))) : I → kˣ :=
  fun i ↦ Classical.choose (mem_clusterAutGroup.mp φ.2 ((initialSeed k E).x i) ⟨[], i, rfl⟩)

private lemma extractUnitTuple_spec (E : TauCeti.ExchangeMatrix row)
    (φ : ↥(clusterAutGroup k (initialSeed k E))) (i : I) :
    φ.1 ⟨(initialSeed k E).x i, (initialSeed k E).x_mem_clusterAlgebra k i⟩ =
      algebraMap k _ ((extractUnitTuple E φ i : kˣ) : k) *
        ⟨(initialSeed k E).x i, (initialSeed k E).x_mem_clusterAlgebra k i⟩ :=
  Classical.choose_spec (mem_clusterAutGroup.mp φ.2 ((initialSeed k E).x i) ⟨[], i, rfl⟩)

private lemma exchangeRel_subalgebra {F : Type*} [Field F] [Algebra k F]
    (s₀ s : IceSeed I K F row) (j : K) (hs0 : s.x (row j) ≠ 0)
    (hx : ∀ i, s.x i ∈ s₀.clusterAlgebra k) (hmut : (s.mutate j).x (row j) ∈ s₀.clusterAlgebra k) :
    (⟨s.x (row j), hx (row j)⟩ : s₀.clusterAlgebra k) * ⟨(s.mutate j).x (row j), hmut⟩ =
      exchangeBinomial (fun i ↦ (⟨s.x i, hx i⟩ : s₀.clusterAlgebra k)) s.B j :=
  Subtype.ext (by
    rw [Subalgebra.coe_mul, s.mul_mutate_x_same hs0]
    exact (map_exchangeBinomial (s₀.clusterAlgebra k).subtype
      (fun i ↦ (⟨s.x i, hx i⟩ : s₀.clusterAlgebra k)) s.B j).symm)

private lemma extractUnitTuple_mem_ker (E : TauCeti.ExchangeMatrix row)
    (φ : ↥(clusterAutGroup k (initialSeed k E))) :
    extractUnitTuple E φ ∈ (multMap E.matrix k).ker := by
  let s₀ := initialSeed k E; let c := extractUnitTuple E φ
  rw [MonoidHom.mem_ker]; funext j; simp only [multMap_apply, Pi.one_apply]
  by_cases hcol : ∀ i : I, E.matrix i j = 0
  · simp [hcol]
  · push Not at hcol; obtain ⟨i₀, _⟩ := hcol
    have hx₀ := initialSeed_x_ne_zero (k := k) E (row j)
    have hmut := s₀.clusterVariables_subset_clusterAlgebra k ⟨[j], row j, rfl⟩
    obtain ⟨c', hc'⟩ := mem_clusterAutGroup.mp φ.2 ((s₀.mutate j).x (row j)) ⟨[j], row j, rfl⟩
    let u : kˣ := c (row j) * c'; let cPos : kˣ := ∏ i : I, c i ^ (E.matrix i j)⁺.toNat
    let cNeg : kˣ := ∏ i : I, c i ^ (E.matrix i j)⁻.toNat
    have hex := exchangeRel_subalgebra s₀ s₀ j hx₀ (s₀.x_mem_clusterAlgebra k) hmut
    have hlhs : (s₀.clusterAlgebra k).val (φ.1 (⟨s₀.x (row j),
        s₀.x_mem_clusterAlgebra k (row j)⟩ * ⟨(s₀.mutate j).x (row j), hmut⟩)) =
        algebraMap k _ (u : k) * exchangeBinomial s₀.x E.matrix j := by
      rw [map_mul, extractUnitTuple_spec E φ (row j), hc']
      change (algebraMap k _ (c (row j) : k) * s₀.x (row j)) *
        (algebraMap k _ (c' : k) * (s₀.mutate j).x (row j)) = _
      rw [mul_mul_mul_comm, ← map_mul, ← Units.val_mul, s₀.mul_mutate_x_same hx₀, initialSeed_B]
    have hrhs : (s₀.clusterAlgebra k).val
        (φ.1 (exchangeBinomial (fun i ↦ ⟨s₀.x i, s₀.x_mem_clusterAlgebra k i⟩) s₀.B j)) =
        algebraMap k _ (cPos : k) * posMonomial s₀.x E.matrix j +
          algebraMap k _ (cNeg : k) * negMonomial s₀.x E.matrix j := by
      rw [map_exchangeBinomial, map_exchangeBinomial, exchangeBinomial_def, initialSeed_B]
      have hx i : (s₀.clusterAlgebra k).val (φ.1 ⟨s₀.x i, s₀.x_mem_clusterAlgebra k i⟩) =
          algebraMap k _ (c i : k) * s₀.x i := congr_arg Subtype.val (extractUnitTuple_spec E φ i)
      simp only [posMonomial_def, negMonomial_def, Function.comp_apply, hx, scale_prod_pow, cPos,
        cNeg]
    let mPos : MvPolynomial I k := ∏ i : I, MvPolynomial.X i ^ (E.matrix i j)⁺.toNat
    let mNeg : MvPolynomial I k := ∏ i : I, MvPolynomial.X i ^ (E.matrix i j)⁻.toNat
    have heq_poly : MvPolynomial.C (u : k) * (mPos + mNeg) =
        MvPolynomial.C (cPos : k) * mPos + MvPolynomial.C (cNeg : k) * mNeg :=
      IsFractionRing.injective (MvPolynomial I k) (FractionRing (MvPolynomial I k)) (by
        simpa [mPos, mNeg, posMonomial_def, negMonomial_def, exchangeBinomial_def, s₀,
          IsScalarTower.algebraMap_apply k (MvPolynomial I k) (FractionRing (MvPolynomial I k)),
          MvPolynomial.algebraMap_eq] using
          hlhs.symm.trans ((congr_arg (s₀.clusterAlgebra k).val (congr_arg φ.1 hex)).trans hrhs))
    let ePos := Finsupp.indicator Finset.univ fun i _ ↦ (E.matrix i j)⁺.toNat
    let eNeg := Finsupp.indicator Finset.univ fun i _ ↦ (E.matrix i j)⁻.toNat
    have hne : ePos ≠ eNeg := fun he ↦ by
      have h0 := DFunLike.congr_fun he i₀
      simp only [ePos, eNeg, Finsupp.indicator_apply, Finset.mem_univ, ↓reduceDIte] at h0
      rw [posPart_def, negPart_def] at h0; omega
    have hcpos : (u : k) = cPos := by
      have h := congr_arg (fun p ↦ p.coeff ePos) heq_poly
      simpa [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
        mPos, mNeg, MvPolynomial.coeff_prod_X_pow, ePos, eNeg, hne] using h
    have hcneg : (u : k) = cNeg := by
      have h := congr_arg (fun p ↦ p.coeff eNeg) heq_poly
      simpa [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
        mPos, mNeg, MvPolynomial.coeff_prod_X_pow, ePos, eNeg, hne.symm] using h
    have hsplit : ∏ i : I, c i ^ E.matrix i j = cPos * cNeg⁻¹ := by
      simp_rw [cPos, cNeg, prod_zpow_toNat c _ fun _ ↦ posPart_nonneg _,
        prod_zpow_toNat c _ fun _ ↦ negPart_nonneg _, ← Finset.prod_inv_distrib,
        ← Finset.prod_mul_distrib, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg, posPart_sub_negPart]
    rw [hsplit, Units.val_inj.mp (hcpos.symm.trans hcneg), mul_inv_cancel]

private lemma extractUnitTuple_eq_one_imp_eq_one [CharZero k] (E : TauCeti.ExchangeMatrix row)
    (φ : ↥(clusterAutGroup k (initialSeed k E))) (h1 : extractUnitTuple E φ = 1) : φ = 1 := by
  let s₀ := initialSeed k E
  have hx_fix i : φ.1 ⟨s₀.x i, s₀.x_mem_clusterAlgebra k i⟩ =
      ⟨s₀.x i, s₀.x_mem_clusterAlgebra k i⟩ := by
    have h := extractUnitTuple_spec E φ i
    rw [h1, Pi.one_apply, Units.val_one, map_one, one_mul] at h
    exact h
  have hword (w : List K) (i : I) :
      φ.1 ⟨(s₀.mutateWord w).x i, s₀.clusterVariables_subset_clusterAlgebra k ⟨w, i, rfl⟩⟩ =
      ⟨(s₀.mutateWord w).x i, s₀.clusterVariables_subset_clusterAlgebra k ⟨w, i, rfl⟩⟩ := by
    induction w using List.reverseRecOn generalizing i with
    | nil => exact hx_fix i | append_singleton u m ih =>
      by_cases him : i = row m
      · subst him; let s := s₀.mutateWord u
        let sSub i := (⟨s.x i, s₀.clusterVariables_subset_clusterAlgebra k ⟨u, i, rfl⟩⟩ :
          s₀.clusterAlgebra k)
        have hs0 := initialSeed_mutateWord_x_ne_zero (k := k) E u (row m)
        have hex := exchangeRel_subalgebra s₀ s m hs0
          (fun a ↦ s₀.clusterVariables_subset_clusterAlgebra k ⟨u, a, rfl⟩)
          (s₀.clusterVariables_subset_clusterAlgebra k ⟨u ++ [m], row m, by simp [s]⟩)
        have hbin : φ.1 (exchangeBinomial sSub s.B m) = exchangeBinomial sSub s.B m := by
          rw [map_exchangeBinomial]; exact congr_arg (fun f ↦ exchangeBinomial f s.B m) (funext ih)
        have hmul := congr_arg φ.1 hex; rw [map_mul, ih (row m), hbin, ← hex] at hmul
        exact Subtype.ext (by
          simpa [IceSeed.mutateWord_concat, s] using
            mul_left_cancel₀ hs0 (congr_arg Subtype.val hmul))
      · have hxe : (s₀.mutateWord (u ++ [m])).x i = (s₀.mutateWord u).x i := by
          rw [IceSeed.mutateWord_concat, IceSeed.mutate_x_of_ne _ him]
        simp_rw [hxe]; exact ih i
  have hinv i (hi : i ∉ Set.range row) :
      φ.1 ⟨(s₀.x i)⁻¹, s₀.inv_frozen_mem_clusterAlgebra k hi⟩ =
        ⟨(s₀.x i)⁻¹, s₀.inv_frozen_mem_clusterAlgebra k hi⟩ := by
    have hs0 := initialSeed_x_ne_zero (k := k) E i
    have hmul : (⟨s₀.x i, s₀.x_mem_clusterAlgebra k i⟩ : s₀.clusterAlgebra k) *
        ⟨(s₀.x i)⁻¹, s₀.inv_frozen_mem_clusterAlgebra k hi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hs0)
    have h1 := congr_arg Subtype.val (congr_arg φ.1 hmul)
    rw [map_mul, map_one, Subalgebra.coe_mul, hx_fix i] at h1
    exact Subtype.ext (mul_left_cancel₀ hs0 (h1.trans (mul_inv_cancel₀ hs0).symm))
  ext ⟨z, hz⟩; refine Algebra.adjoin_induction (p := fun z hz ↦ (φ.1 ⟨z, hz⟩).1 = z)
    (fun _ hx ↦ hx.elim (fun ⟨w, i, hw⟩ ↦ hw ▸ congr_arg Subtype.val (hword w i))
      (fun ⟨i, hi, hxi⟩ ↦ hxi ▸ congr_arg Subtype.val (hinv i hi)))
    (fun r ↦ congr_arg Subtype.val (AlgEquiv.commutes φ.1 r))
    (fun _ _ hx hy ix iy ↦
      (congr_arg Subtype.val (map_add φ.1 ⟨_, hx⟩ ⟨_, hy⟩)).trans (congr_arg₂ (· + ·) ix iy))
    (fun _ _ hx hy ix iy ↦
      (congr_arg Subtype.val (map_mul φ.1 ⟨_, hx⟩ ⟨_, hy⟩)).trans (congr_arg₂ (· * ·) ix iy)) hz
end LamSpeyerCtx

/-- **Lam--Speyer Proposition 5.1**: Over characteristic zero, `clusterAutGroup k (initialSeed k E)`
is canonically isomorphic to `ker (multMap E.matrix k)`. -/
noncomputable def clusterAutEquivKerMult {I K k : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq K] [Field k] [CharZero k] {row : K ↪ I}
    (E : TauCeti.ExchangeMatrix row) :
    ↥(clusterAutGroup k (initialSeed k E)) ≃* ↥(multMap E.matrix k).ker :=
  let toFunHom : ↥(clusterAutGroup k (initialSeed k E)) →* ↥(multMap E.matrix k).ker :=
    { toFun := fun φ ↦ ⟨extractUnitTuple E φ, extractUnitTuple_mem_ker E φ⟩
      map_one' := Subtype.ext (funext fun i ↦
        (clusterAut_extractUnit_unique E (by simp) (extractUnitTuple_spec E 1 i)).symm)
      map_mul' := fun φ₁ φ₂ ↦ Subtype.ext (funext fun i ↦ by
        have hm : (φ₁ * φ₂).1 ⟨(initialSeed k E).x i,
            (initialSeed k E).x_mem_clusterAlgebra k i⟩ =
            algebraMap k _ ((extractUnitTuple E φ₁ i * extractUnitTuple E φ₂ i : kˣ) : k) *
              ⟨(initialSeed k E).x i, (initialSeed k E).x_mem_clusterAlgebra k i⟩ := by
          change φ₁.1 (φ₂.1 ⟨_, _⟩) = _
          rw [extractUnitTuple_spec E φ₂ i, map_mul, AlgEquiv.commutes,
            extractUnitTuple_spec E φ₁ i, ← mul_assoc, ← map_mul]; simp [mul_comm]
        exact (clusterAut_extractUnit_unique E hm (extractUnitTuple_spec E (φ₁ * φ₂) i)).symm) }
  have hright t : toFunHom (scaleClusterAut E t) = t := Subtype.ext (funext fun i ↦
    (clusterAut_extractUnit_unique E (Subtype.ext (scaleFracEquiv_x E t.1 i))
      (extractUnitTuple_spec E (scaleClusterAut E t) i)).symm)
  have hinj : Function.Injective toFunHom := fun φ₁ φ₂ h ↦
    inv_mul_eq_one.mp (extractUnitTuple_eq_one_imp_eq_one E (φ₁⁻¹ * φ₂)
      (congr_arg Subtype.val (by simp [h] : toFunHom (φ₁⁻¹ * φ₂) = 1)))
  { toFun := toFunHom, invFun := scaleClusterAut E, left_inv := fun _ ↦ hinj (hright _),
    right_inv := hright, map_mul' := toFunHom.map_mul }

/-- Action of `φ ∈ clusterAutGroup k (initialSeed k E)` on the initial variable `x i`. -/
theorem clusterAutEquivKerMult_apply_x {I K k : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq K] [Field k] [CharZero k] {row : K ↪ I}
    (E : TauCeti.ExchangeMatrix row) (φ : ↥(clusterAutGroup k (initialSeed k E))) (i : I) :
    φ.1 ⟨(initialSeed k E).x i, (initialSeed k E).x_mem_clusterAlgebra k i⟩ =
      algebraMap k _ (((clusterAutEquivKerMult E φ).1 i : kˣ) : k) *
        ⟨(initialSeed k E).x i, (initialSeed k E).x_mem_clusterAlgebra k i⟩ :=
  extractUnitTuple_spec E φ i

/-- Action of `(clusterAutEquivKerMult E).symm t` on the initial variable `x i`. -/
theorem clusterAutEquivKerMult_symm_apply_x {I K k : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq K] [Field k] [CharZero k] {row : K ↪ I}
    (E : TauCeti.ExchangeMatrix row) (t : ↥(multMap E.matrix k).ker) (i : I) :
    ((clusterAutEquivKerMult E).symm t).1
        ⟨(initialSeed k E).x i, (initialSeed k E).x_mem_clusterAlgebra k i⟩ =
      algebraMap k _ ((t.1 i : kˣ) : k) *
        ⟨(initialSeed k E).x i, (initialSeed k E).x_mem_clusterAlgebra k i⟩ :=
  Subtype.ext (scaleFracEquiv_x E t.1 i)
end LamSpeyer

section UnimodularExtension
private lemma prod_zpow_sum_eq {I G : Type*} [CommGroup G] (s : Finset I) (x : G) (e : I → ℤ) :
    ∏ i ∈ s, x ^ e i = x ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]

private lemma prod_zpow_matrix_mul {I G : Type*} [Fintype I] [CommGroup G]
    (M N : Matrix I I ℤ) (t : I → G) (k : I) :
    (∏ i : I, (∏ x : I, t x ^ N i x) ^ M k i) = ∏ x : I, t x ^ ((M * N) k x) := by
  rw [Finset.prod_congr rfl (fun i _ ↦ (Finset.prod_zpow _ _ _).symm.trans
    (Finset.prod_congr rfl fun _ _ ↦ by rw [← zpow_mul, mul_comm])), Finset.prod_comm]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [prod_zpow_sum_eq, Matrix.mul_apply]

private lemma prod_zpow_one_matrix {I G : Type*} [Fintype I] [DecidableEq I] [CommGroup G]
    (t : I → G) (k : I) : (∏ x : I, t x ^ ((1 : Matrix I I ℤ) k x)) = t k :=
  (Finset.prod_eq_single k (fun _ _ hxk ↦ by simp [Matrix.one_apply_ne (Ne.symm hxk)])
    (fun hk ↦ (hk (Finset.mem_univ k)).elim)).trans (by simp)

private lemma subtype_ext_prod {I G : Type*} [Fintype I] [CommGroup G] (p : I → Prop)
    [DecidablePred p] (f : I → G) (hp : ∀ i, ¬p i → f i = 1) :
    (∏ j : {i : I // p i}, f j.1) = ∏ i : I, f i := by
  rw [← Fintype.prod_subtype_mul_prod_subtype p f]
  simp [Finset.prod_eq_one fun (x : {i : I // ¬p i}) _ ↦ hp x.1 x.2]

private lemma subtype_ext_sum {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p]
    (f : I → ℤ) (hp : ∀ i, ¬p i → f i = 0) : (∑ j : {i : I // p i}, f j.1) = ∑ i : I, f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype p f]
  simp [Finset.sum_eq_zero fun (x : {i : I // ¬p i}) _ ↦ hp x.1 x.2]

/-- **Unimodular Extension Theorem (Multiplicative Torus)**: Given `Bhat * Ahat = 1`,
`Ahat * Bhat = 1`, and `Bhat (row j) i = -B i j`, `{i : I // i ∉ Set.range row} → kˣ` is
canonically isomorphic to `(multMap B k).ker`. -/
noncomputable def kerMultEquivFrozenTorus {I K : Type*} [Fintype I] [DecidableEq I]
    {row : K ↪ I} (B : Matrix I K ℤ) (k : Type*) [CommGroupWithZero k]
    (Bhat Ahat : Matrix I I ℤ) (hBA : Bhat * Ahat = 1) (hAB : Ahat * Bhat = 1)
    (hrow : ∀ j i, Bhat (row j) i = -B i j) :
    ({i : I // i ∉ Set.range row} → kˣ) ≃* ↥(multMap B k).ker :=
  let instD : DecidablePred (fun x : I ↦ x ∉ Set.range row) := Classical.decPred _
  let extF (t : {i : I // i ∉ Set.range row} → kˣ) (i : I) : kˣ :=
    if h : i ∉ Set.range row then t ⟨i, h⟩ else 1
  let prodF (t : {i : I // i ∉ Set.range row} → kˣ) (i : I) : kˣ :=
    ∏ j : {i : I // i ∉ Set.range row}, t j ^ Ahat i j.1
  have hprod_eq t i : prodF t i = ∏ x : I, extF t x ^ Ahat i x :=
    (Finset.prod_congr rfl fun j _ ↦ by simp only [extF, eq_true j.2, ↓reduceDIte]).trans
      (subtype_ext_prod _ _ fun x hx ↦ by simp only [extF, eq_false hx, ↓reduceDIte, one_zpow])
  { toFun := fun t ↦ ⟨prodF t, by
      rw [MonoidHom.mem_ker]; funext j; simp only [multMap_apply, Pi.one_apply, hprod_eq]
      have hB i : B i j = -Bhat (row j) i := by rw [hrow j i, neg_neg]
      simp_rw [hB, zpow_neg, Finset.prod_inv_distrib, prod_zpow_matrix_mul, hBA,
        prod_zpow_one_matrix]
      have hnot : ¬ row j ∉ Set.range row := fun h ↦ h ⟨j, rfl⟩
      simp only [extF, eq_false hnot, ↓reduceDIte, inv_one]⟩
    invFun := fun s j ↦ ∏ i : I, s.1 i ^ Bhat j.1 i
    left_inv := fun t ↦ funext fun j ↦ by
      dsimp only; simp_rw [hprod_eq, prod_zpow_matrix_mul, hBA, prod_zpow_one_matrix]
      simp only [extF, eq_true j.2, ↓reduceDIte]
    right_inv := fun s ↦ Subtype.ext (funext fun i ↦ by
      let u x := ∏ y : I, s.1 y ^ Bhat x y
      have hker j : ∏ y : I, s.1 y ^ B y j = 1 := congr_fun (MonoidHom.mem_ker.mp s.2) j
      have hu_ext : extF (fun j ↦ u j.1) = u := by
        ext x; by_cases hx : x ∉ Set.range row
        · simp only [extF, eq_true hx, ↓reduceDIte, u]
        · obtain ⟨j, rfl⟩ := not_not.mp hx
          simp only [extF, eq_false hx, ↓reduceDIte]
          simp [u, hrow j, zpow_neg, Finset.prod_inv_distrib, hker j]
      change prodF _ i = s.1 i; rw [hprod_eq, hu_ext]
      simp [u, prod_zpow_matrix_mul, hAB, prod_zpow_one_matrix])
    map_mul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ by
      simp [prodF, mul_zpow, Finset.prod_mul_distrib]) }

/-- Evaluation formula for `kerMultEquivFrozenTorus`. -/
theorem kerMultEquivFrozenTorus_apply {I K : Type*} [Fintype I] [DecidableEq I]
    {row : K ↪ I} (B : Matrix I K ℤ) (k : Type*) [CommGroupWithZero k]
    (Bhat Ahat : Matrix I I ℤ) (hBA : Bhat * Ahat = 1) (hAB : Ahat * Bhat = 1)
    (hrow : ∀ j i, Bhat (row j) i = -B i j) [Fintype {i : I // i ∉ Set.range row}]
    (t : {i : I // i ∉ Set.range row} → kˣ) (i : I) :
    (kerMultEquivFrozenTorus B k Bhat Ahat hBA hAB hrow t).1 i =
      ∏ j : {i : I // i ∉ Set.range row}, t j ^ Ahat i j.1 := by
  change @Finset.prod {i : I // i ∉ Set.range row} kˣ _
    (@Finset.univ _ (@Subtype.fintype I _ (Classical.decPred _) _)) (fun j ↦ t j ^ Ahat i j.1) = _
  congr 2; exact Subsingleton.elim _ _

/-- **Unimodular Extension Theorem (Integer Kernel)**: Given `Bhat * Ahat = 1`, `Ahat * Bhat = 1`,
and `Bhat (row j) i = -B i j`, `c ↦ fun i ↦ ∑ j, Ahat i j.1 * c j` gives an isomorphism
`({i : I // i ∉ Set.range row} → ℤ) ≃ₗ[ℤ] LinearMap.ker (Matrix.mulVecLin Bᵀ)`. -/
noncomputable def linearEquivKerInt {I K : Type*} [Fintype I] [DecidableEq I]
    {row : K ↪ I} (B : Matrix I K ℤ) (Bhat Ahat : Matrix I I ℤ)
    (hBA : Bhat * Ahat = 1) (hAB : Ahat * Bhat = 1) (hrow : ∀ j i, Bhat (row j) i = -B i j) :
    ({i : I // i ∉ Set.range row} → ℤ) ≃ₗ[ℤ] LinearMap.ker (Matrix.mulVecLin Bᵀ) :=
  let instD : DecidablePred (fun x : I ↦ x ∉ Set.range row) := Classical.decPred _
  let extF (c : {i : I // i ∉ Set.range row} → ℤ) (i : I) : ℤ :=
    if h : i ∉ Set.range row then c ⟨i, h⟩ else 0
  let sumF (c : {i : I // i ∉ Set.range row} → ℤ) (i : I) : ℤ :=
    ∑ j : {i : I // i ∉ Set.range row}, Ahat i j.1 * c j
  have hsum_eq c : sumF c = Ahat *ᵥ extF c := by
    ext i; rw [Matrix.mulVec_apply, dotProduct]; simp only [Matrix.row_apply]
    exact (Finset.sum_congr rfl fun j _ ↦ by simp only [extF, eq_true j.2, ↓reduceDIte]).trans
      (subtype_ext_sum _ _ fun x hx ↦ by simp only [extF, eq_false hx, ↓reduceDIte, mul_zero])
  { toFun := fun c ↦ ⟨sumF c, by
      rw [LinearMap.mem_ker]; ext j
      have hB : Matrix.mulVecLin Bᵀ (sumF c) j = -(Bhat *ᵥ (Ahat *ᵥ extF c)) (row j) := by
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
          Matrix.transpose_apply, hsum_eq, hrow j, neg_mul, Finset.sum_neg_distrib, neg_neg]
      rw [hB, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
      have hnot : ¬ row j ∉ Set.range row := fun h ↦ h ⟨j, rfl⟩
      simp only [extF, eq_false hnot, ↓reduceDIte, neg_zero, Pi.zero_apply]⟩
    map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ by
      simp [sumF, mul_add, Finset.sum_add_distrib])
    map_smul' := fun r c ↦ Subtype.ext (funext fun i ↦ by
      simp only [sumF, zsmul_eq_mul, eq_intCast, Int.cast_eq, SetLike.mk_smul_mk,
        Pi.mul_apply, Pi.intCast_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    invFun := fun v j ↦ (Bhat *ᵥ v.1) j.1
    left_inv := fun c ↦ funext fun j ↦ by
      change (Bhat *ᵥ sumF c) j.1 = c j; rw [hsum_eq, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
      simp only [extF, eq_true j.2, ↓reduceDIte]
    right_inv := fun v ↦ Subtype.ext (by
      let u : I → ℤ := Bhat *ᵥ v.1
      have hu_ext : extF (fun j ↦ u j.1) = u := by
        ext x; by_cases hx : x ∉ Set.range row
        · simp only [extF, eq_true hx, ↓reduceDIte, u]
        · obtain ⟨j, rfl⟩ := not_not.mp hx
          have hsum : u (row j) = -(Bᵀ *ᵥ v.1) j := by
            simp [u, Matrix.mulVec_apply, dotProduct, hrow j, Finset.sum_neg_distrib]
          have hv0 : (Bᵀ *ᵥ v.1) j = 0 := by
            simpa only [Matrix.mulVecLin_apply, Pi.zero_apply] using
              congr_fun (LinearMap.mem_ker.mp v.2) j
          simp only [extF, eq_false hx, ↓reduceDIte, hsum, hv0, neg_zero]
      change sumF (fun j ↦ u j.1) = v.1; rw [hsum_eq, hu_ext]
      simp [u, Matrix.mulVec_mulVec, hAB]) }

/-- Evaluation formula for `linearEquivKerInt`. -/
theorem linearEquivKerInt_apply {I K : Type*} [Fintype I] [DecidableEq I]
    {row : K ↪ I} (B : Matrix I K ℤ) (Bhat Ahat : Matrix I I ℤ) (hBA : Bhat * Ahat = 1)
    (hAB : Ahat * Bhat = 1) (hrow : ∀ j i, Bhat (row j) i = -B i j)
    [Fintype {i : I // i ∉ Set.range row}] (c : {i : I // i ∉ Set.range row} → ℤ) (i : I) :
    (linearEquivKerInt B Bhat Ahat hBA hAB hrow c).1 i =
      ∑ j : {i : I // i ∉ Set.range row}, Ahat i j.1 * c j := by
  change @Finset.sum {i : I // i ∉ Set.range row} ℤ _
    (@Finset.univ _ (@Subtype.fintype I _ (Classical.decPred _) _)) (fun j ↦ Ahat i j.1 * c j) = _
  congr 2; exact Subsingleton.elim _ _
end UnimodularExtension

/-! ### 5. Nontrivial $A_2$ Plus One Frozen Witness -/

section Witnesses
/-- Extended $3 \times 2$ integer exchange matrix adjoining one frozen vertex `2` to $A_2$. -/
def a2FrozenMatrix : Matrix (Fin 3) (Fin 2) ℤ := !![0, 1; -1, 0; 1, 0]

/-- The bundled `TauCeti.ExchangeMatrix` for `a2FrozenMatrix`. -/
def a2FrozenExchangeMatrix : TauCeti.ExchangeMatrix (Fin.castSuccEmb (n := 2)) where
  matrix := a2FrozenMatrix; symmetrizer := fun _ ↦ 1
  isSkewSymmetrizer := ⟨fun _ ↦ zero_lt_one, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩

/-- Unimodular $3 \times 3$ extension `Bhat` of `-a2FrozenMatrixᵀ` with determinant `-1`. -/
def a2FrozenBhat : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, -1; -1, 0, 0; 0, 0, -1]

/-- Inverse $3 \times 3$ integer matrix `Ahat` of `a2FrozenBhat`. -/
def a2FrozenAhat : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 0; 1, 0, -1; 0, 0, -1]

/-- `a2FrozenBhat` has determinant `-1`. -/
theorem a2FrozenBhat_det : a2FrozenBhat.det = -1 := by rw [Matrix.det_fin_three]; decide

/-- Joint non-degeneracy witness: `clusterAutEquivKerMult` and `kerMultEquivFrozenTorus` yield a
non-identity cluster automorphism of `initialSeed ℚ a2FrozenExchangeMatrix`. -/
theorem exists_nontrivial_clusterAut :
    ∃ φ : ↥(clusterAutGroup ℚ (initialSeed ℚ a2FrozenExchangeMatrix)),
      φ ≠ 1 ∧ φ.1 ⟨(initialSeed ℚ a2FrozenExchangeMatrix).x 1,
        (initialSeed ℚ a2FrozenExchangeMatrix).x_mem_clusterAlgebra ℚ 1⟩ =
        algebraMap ℚ _ (1 / 2 : ℚ) * ⟨(initialSeed ℚ a2FrozenExchangeMatrix).x 1,
          (initialSeed ℚ a2FrozenExchangeMatrix).x_mem_clusterAlgebra ℚ 1⟩ := by
  classical
  have hBA : a2FrozenBhat * a2FrozenAhat = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hAB : a2FrozenAhat * a2FrozenBhat = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hrow (j : Fin 2) (i : Fin 3) : a2FrozenBhat (Fin.castSuccEmb j) i = -a2FrozenMatrix i j := by
    fin_cases j <;> fin_cases i <;> decide
  let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  let tKer := kerMultEquivFrozenTorus a2FrozenMatrix ℚ a2FrozenBhat a2FrozenAhat hBA hAB hrow
    fun _ ↦ u2
  let p2 : {i : Fin 3 // i ∉ Set.range Fin.castSuccEmb} :=
    ⟨2, by rintro ⟨j, hj⟩; fin_cases j <;> simp at hj⟩
  have ht1 : tKer.1 1 = u2⁻¹ := by
    rw [kerMultEquivFrozenTorus_apply, Fintype.prod_eq_single p2 fun ⟨i, hi⟩ hne ↦ by
      fin_cases i <;> [exact (hi ⟨0, rfl⟩).elim; exact (hi ⟨1, rfl⟩).elim; exact (hne rfl).elim]]
    simp [p2, show a2FrozenAhat 1 2 = -1 from rfl]
  have hact1 : ((clusterAutEquivKerMult a2FrozenExchangeMatrix).symm tKer).1
      ⟨(initialSeed ℚ a2FrozenExchangeMatrix).x 1,
        (initialSeed ℚ a2FrozenExchangeMatrix).x_mem_clusterAlgebra ℚ 1⟩ =
      algebraMap ℚ _ (1 / 2 : ℚ) * ⟨(initialSeed ℚ a2FrozenExchangeMatrix).x 1,
        (initialSeed ℚ a2FrozenExchangeMatrix).x_mem_clusterAlgebra ℚ 1⟩ := by
    simpa [ht1, u2, one_div] using clusterAutEquivKerMult_symm_apply_x a2FrozenExchangeMatrix tKer 1
  refine ⟨_, fun hφ1 ↦ ?_, hact1⟩
  have hq : (1 / 2 : ℚ) = 1 := RingHom.injective (algebraMap ℚ _)
    (mul_right_cancel₀ (initialSeed_mutateWord_x_ne_zero (k := ℚ) a2FrozenExchangeMatrix [] 1)
      (by simpa [hφ1] using (congr_arg Subtype.val hact1).symm))
  norm_num at hq
end Witnesses

end ClusterAlgebra
