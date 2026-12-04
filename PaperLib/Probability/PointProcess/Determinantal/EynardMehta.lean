/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.Combinatorics.Network.GesselViennot
import PaperLib.LinearAlgebra.Matrix.Adjugate

/-!
# The Discrete Eynard–Mehta Theorem

Formalization of the discrete multi-level determinantal ensemble, its weighted partition function
via iterated Cauchy–Binet, the Borodin–Rains block Schur-complement generating-function determinant
identity, the Eynard–Mehta correlation formula over any commutative ring with unit boundary
determinant (and in field division form), and a concrete `T = 3`, `N = 2`, `X = Fin 3` witness.

## Main declarations

* `PaperLib.EynardMehta.transitionProd`, `transitionProd_self`,
  `transitionProd_succ_right`, `transitionProd_succ_left`, `transitionProd_mul_transitionProd`:
  partial matrix products `M_a * ... * M_{b-1}` of `M : Fin T → Matrix X X R`.
* `PaperLib.EynardMehta.boundaryMatrix`, `weightedTransitionProd`, `sliceTuple`,
  `configWeight`, `pointMemConfig`, `eynardMehtaKernel`: boundary matrix `W`, diagonal-weighted
  transition product, slice configurations, weights, point membership, and correlation kernel.
* `PaperLib.EynardMehta.sum_configWeight_mul_eq_det`,
  `PaperLib.EynardMehta.sum_configWeight_eq_det_boundaryMatrix`: weighted and unweighted
  partition function identities via iterated Cauchy–Binet.
* `PaperLib.EynardMehta.generatingFunction_eq_det_mul_det_one_add`,
  `PaperLib.EynardMehta.generatingFunction_eq_det_one_add_mul_kernel`: generating-function
  determinant identity via the Borodin–Rains block Schur complement.
* `PaperLib.EynardMehta.sum_configWeight_mem_eq_det_mul_det_kernel`,
  `PaperLib.EynardMehta.eynardMehta_correlation`: discrete Eynard–Mehta multi-point
  correlation formula via multivariate polynomial coefficient extraction.
* `PaperLib.EynardMehta.eynardMehta_witness_fin_three`: concrete `T = 3`, `N = 2`,
  `X = Fin 3` rational non-intersecting random-walk witness with explicit two-time correlation.
-/

public section

namespace PaperLib.EynardMehta

open scoped Matrix

/-! ### Partial transition products, boundary matrices, and weighted products -/

section TransitionProducts

variable {X R : Type*} [Fintype X] [DecidableEq X] [Semiring R]

/-- Partial matrix product `M_a * M_{a+1} * ... * M_{b-1}` of a `T`-step transition family
`M : Fin T → Matrix X X R`, equal to the identity matrix when `b ≤ a`. -/
def transitionProd {T : ℕ} (M : Fin T → Matrix X X R) (a : ℕ) : ℕ → Matrix X X R
  | 0 => 1
  | b + 1 =>
    if a ≤ b then
      if h : b < T then transitionProd M a b * M ⟨b, h⟩ else transitionProd M a b
    else 1

@[simp, grind =]
theorem transitionProd_zero {T : ℕ} (M : Fin T → Matrix X X R) (a : ℕ) :
    transitionProd M a 0 = 1 := by rfl

/-- `transitionProd M a b` equals the identity matrix whenever `b ≤ a`. -/
theorem transitionProd_of_le {T : ℕ} (M : Fin T → Matrix X X R) {a b : ℕ} (hba : b ≤ a) :
    transitionProd M a b = 1 := by
  cases b with
  | zero => rfl
  | succ b => simp [transitionProd, show ¬ a ≤ b by omega]

@[simp, grind =]
theorem transitionProd_self {T : ℕ} (M : Fin T → Matrix X X R) (a : ℕ) :
    transitionProd M a a = 1 := transitionProd_of_le M le_rfl

/-- Right-step recursion for `transitionProd`: for `a ≤ b < T`,
`transitionProd M a (b + 1) = transitionProd M a b * M ⟨b, hb⟩`. -/
theorem transitionProd_succ_right {T : ℕ} (M : Fin T → Matrix X X R) {a b : ℕ} (hab : a ≤ b)
    (hb : b < T) : transitionProd M a (b + 1) = transitionProd M a b * M ⟨b, hb⟩ := by
  simp [transitionProd, hab, hb]

@[simp]
theorem transitionProd_succ_self {T : ℕ} (M : Fin T → Matrix X X R) {a : ℕ} (ha : a < T) :
    transitionProd M a (a + 1) = M ⟨a, ha⟩ := by
  rw [transitionProd_succ_right M le_rfl ha, transitionProd_self, Matrix.one_mul]

/-- Multiplicativity of partial transition products: for `a ≤ b ≤ c`,
`transitionProd M a b * transitionProd M b c = transitionProd M a c`. -/
theorem transitionProd_mul_transitionProd {T : ℕ} (M : Fin T → Matrix X X R) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    transitionProd M a b * transitionProd M b c = transitionProd M a c := by
  induction c with
  | zero =>
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    simp
  | succ c ih =>
    rcases eq_or_lt_of_le hbc with rfl | hlt
    · rw [transitionProd_self, Matrix.mul_one]
    · have hbc' : b ≤ c := Nat.lt_succ_iff.mp hlt
      by_cases hc : c < T
      · rw [transitionProd_succ_right M hbc' hc, transitionProd_succ_right M (hab.trans hbc') hc,
          ← Matrix.mul_assoc, ih hbc']
      · simp [transitionProd, hbc', hab.trans hbc', hc, ih hbc']

/-- Left-step recursion for `transitionProd`: for `a < b ≤ T`,
`transitionProd M a b = M ⟨a, _⟩ * transitionProd M (a + 1) b`. -/
theorem transitionProd_succ_left {T : ℕ} (M : Fin T → Matrix X X R) {a b : ℕ} (hab : a < b)
    (hb : b ≤ T) :
    transitionProd M a b = M ⟨a, lt_of_lt_of_le hab hb⟩ * transitionProd M (a + 1) b := by
  rw [← transitionProd_mul_transitionProd M (Nat.le_succ a) hab,
    transitionProd_succ_self M (lt_of_lt_of_le hab hb)]

/-- Partial transition products commute with entrywise application of a ring homomorphism. -/
theorem transitionProd_map {S : Type*} [Semiring S] (f : R →+* S) {T : ℕ}
    (M : Fin T → Matrix X X R) (a b : ℕ) :
    (transitionProd M a b).map f = transitionProd (fun m ↦ (M m).map f) a b := by
  induction b with
  | zero => simp [transitionProd_zero, Matrix.map_one]
  | succ b ih =>
    by_cases hab : a ≤ b
    · by_cases hb : b < T
      · rw [transitionProd_succ_right M hab hb,
          transitionProd_succ_right (fun m ↦ (M m).map f) hab hb, Matrix.map_mul, ih]
      · simp [transitionProd, hab, hb, ih]
    · simp [transitionProd, hab, Matrix.map_one]

/-- The `N × N` boundary matrix `W` with entries `transitionProd M 0 T (x₀ r) (xT s)`. -/
def boundaryMatrix {T N : ℕ} (M : Fin T → Matrix X X R) (x₀ xT : Fin N → X) :
    Matrix (Fin N) (Fin N) R := (transitionProd M 0 T).submatrix x₀ xT

theorem boundaryMatrix_def {T N : ℕ} (M : Fin T → Matrix X X R) (x₀ xT : Fin N → X) :
    boundaryMatrix M x₀ xT = (transitionProd M 0 T).submatrix x₀ xT := by rfl

@[simp, grind =]
theorem boundaryMatrix_apply {T N : ℕ} (M : Fin T → Matrix X X R) (x₀ xT : Fin N → X)
    (r s : Fin N) : boundaryMatrix M x₀ xT r s = transitionProd M 0 T (x₀ r) (xT s) := by rfl

/-- `boundaryMatrix` commutes with entrywise application of a ring homomorphism. -/
theorem boundaryMatrix_map {S : Type*} [Semiring S] (f : R →+* S) {T N : ℕ}
    (M : Fin T → Matrix X X R) (x₀ xT : Fin N → X) :
    (boundaryMatrix M x₀ xT).map f = boundaryMatrix (fun m ↦ (M m).map f) x₀ xT := by
  ext r s; simp [boundaryMatrix_apply, ← transitionProd_map]

/-- The diagonal-weighted transition product `M_0 * D_0 * M_1 * ... * D_{T-2} * M_{T-1}` associated
with interior slice weights `d : Fin (T - 1) → X → R`. -/
def weightedTransitionProd {T : ℕ} (M : Fin T → Matrix X X R) (d : Fin (T - 1) → X → R) :
    Matrix X X R :=
  transitionProd (fun k ↦ if h : k.1 < T - 1 then M k * Matrix.diagonal (d ⟨k.1, h⟩) else M k) 0 T

theorem weightedTransitionProd_def {T : ℕ} (M : Fin T → Matrix X X R) (d : Fin (T - 1) → X → R) :
    weightedTransitionProd M d =
      transitionProd
        (fun k ↦ if h : k.1 < T - 1 then M k * Matrix.diagonal (d ⟨k.1, h⟩) else M k) 0 T := by
  rfl

@[simp]
theorem weightedTransitionProd_one {T : ℕ} (M : Fin T → Matrix X X R) :
    weightedTransitionProd M (fun _ _ ↦ (1 : R)) = transitionProd M 0 T := by
  rw [weightedTransitionProd_def]; congr 1; funext k; split_ifs with h <;> simp

end TransitionProducts

/-! ### Multi-level configurations, weights, and the Eynard–Mehta kernel -/

section Configurations

variable {X : Type*} [LE X]

/-- The particle tuple at time slice `m`: `x₀` for `m = 0`, `S ⟨m - 1, _⟩` for `1 ≤ m ≤ M`,
and `xT` for `m ≥ M + 1`. -/
def sliceTuple {M N : ℕ} (x₀ xT : Fin N → X) (S : Fin M → (Fin N ↪o X)) (m : ℕ) : Fin N → X :=
  if m = 0 then x₀ else if h : m - 1 < M then S ⟨m - 1, h⟩ else xT

theorem sliceTuple_def {M N : ℕ} (x₀ xT : Fin N → X) (S : Fin M → (Fin N ↪o X)) (m : ℕ) :
    sliceTuple x₀ xT S m =
      if m = 0 then x₀ else if h : m - 1 < M then S ⟨m - 1, h⟩ else xT := by rfl

@[simp, grind =]
theorem sliceTuple_zero {M N : ℕ} (x₀ xT : Fin N → X) (S : Fin M → (Fin N ↪o X)) :
    sliceTuple x₀ xT S 0 = x₀ := by simp [sliceTuple_def]

@[simp, grind =]
theorem sliceTuple_succ_of_lt {M N : ℕ} (x₀ xT : Fin N → X) (S : Fin M → (Fin N ↪o X))
    {m : ℕ} (h : m < M) : sliceTuple x₀ xT S (m + 1) = S ⟨m, h⟩ := by simp [sliceTuple_def, h]

/-- At any slice `m ≥ M + 1`, `sliceTuple` returns the terminal configuration `xT`. -/
theorem sliceTuple_of_ge {M N : ℕ} (x₀ xT : Fin N → X) (S : Fin M → (Fin N ↪o X)) {m : ℕ}
    (hm : M + 1 ≤ m) : sliceTuple x₀ xT S m = xT := by
  simp [sliceTuple_def, show m ≠ 0 by omega, show ¬ m - 1 < M by omega]

@[simp, grind =]
theorem sliceTuple_end {M N : ℕ} (x₀ xT : Fin N → X) (S : Fin M → (Fin N ↪o X)) :
    sliceTuple x₀ xT S (M + 1) = xT := sliceTuple_of_ge x₀ xT S le_rfl

/-- Point-membership predicate asserting that configuration `S` visits state `p.2` at interior
time slice `p.1`. -/
def pointMemConfig {M N : ℕ} (p : Fin M × X) (S : Fin M → (Fin N ↪o X)) : Prop :=
  p.2 ∈ Set.range (S p.1)

theorem pointMemConfig_def {M N : ℕ} (p : Fin M × X) (S : Fin M → (Fin N ↪o X)) :
    pointMemConfig p S = (p.2 ∈ Set.range (S p.1)) := by rfl

@[grind =]
theorem pointMemConfig_iff {M N : ℕ} (p : Fin M × X) (S : Fin M → (Fin N ↪o X)) :
    pointMemConfig p S ↔ ∃ r : Fin N, S p.1 r = p.2 := Iff.rfl

/-- Canonical decidability instance for `pointMemConfig` when `X` has decidable equality. -/
instance instDecidablePointMemConfig [DecidableEq X] {M N : ℕ} (p : Fin M × X)
    (S : Fin M → (Fin N ↪o X)) : Decidable (pointMemConfig p S) :=
  decidable_of_iff (∃ r : Fin N, S p.1 r = p.2) (pointMemConfig_iff p S).symm

end Configurations

section WeightAndKernel

variable {X R : Type*} [CommRing R] {T N : ℕ}

/-- Weight of a multi-level particle configuration `S : Fin (T - 1) → (Fin N ↪o X)`, defined as the
product of the `T` consecutive `N × N` transition-matrix minors. -/
def configWeight [LE X] (M : Fin T → Matrix X X R) (x₀ xT : Fin N → X)
    (S : Fin (T - 1) → (Fin N ↪o X)) : R :=
  ∏ m : Fin T, ((M m).submatrix (sliceTuple x₀ xT S m.1) (sliceTuple x₀ xT S (m.1 + 1))).det

theorem configWeight_def [LE X] (M : Fin T → Matrix X X R) (x₀ xT : Fin N → X)
    (S : Fin (T - 1) → (Fin N ↪o X)) :
    configWeight M x₀ xT S =
      ∏ m : Fin T,
        ((M m).submatrix (sliceTuple x₀ xT S m.1) (sliceTuple x₀ xT S (m.1 + 1))).det := by rfl

/-- `configWeight` commutes with ring homomorphisms applied entrywise to the transition matrices. -/
theorem configWeight_map [LE X] {S' : Type*} [CommRing S'] (f : R →+* S')
    (M : Fin T → Matrix X X R) (x₀ xT : Fin N → X) (S : Fin (T - 1) → (Fin N ↪o X)) :
    f (configWeight M x₀ xT S) = configWeight (fun m ↦ (M m).map f) x₀ xT S := by
  simp only [configWeight_def, map_prod]; exact Finset.prod_congr rfl fun m _ ↦ f.map_det _

/-- The discrete Eynard–Mehta correlation kernel on `Fin (T - 1) × X`, where `m : Fin (T - 1)`
indexes interior slice `m.1 + 1 ∈ {1, ..., T - 1}`. -/
noncomputable def eynardMehtaKernel [Fintype X] [DecidableEq X] (M : Fin T → Matrix X X R)
    (x₀ xT : Fin N → X) : Matrix (Fin (T - 1) × X) (Fin (T - 1) × X) R :=
  Matrix.of fun p₁ p₂ ↦
    -(if p₁.1 < p₂.1 then transitionProd M (p₁.1.1 + 1) (p₂.1.1 + 1) p₁.2 p₂.2 else 0) +
      ∑ r : Fin N, ∑ s : Fin N,
        transitionProd M (p₁.1.1 + 1) T p₁.2 (xT s) * (boundaryMatrix M x₀ xT)⁻¹ s r *
          transitionProd M 0 (p₂.1.1 + 1) (x₀ r) p₂.2

theorem eynardMehtaKernel_def [Fintype X] [DecidableEq X] (M : Fin T → Matrix X X R)
    (x₀ xT : Fin N → X) :
    eynardMehtaKernel M x₀ xT =
      Matrix.of fun p₁ p₂ ↦
        -(if p₁.1 < p₂.1 then transitionProd M (p₁.1.1 + 1) (p₂.1.1 + 1) p₁.2 p₂.2 else 0) +
          ∑ r : Fin N, ∑ s : Fin N,
            transitionProd M (p₁.1.1 + 1) T p₁.2 (xT s) * (boundaryMatrix M x₀ xT)⁻¹ s r *
              transitionProd M 0 (p₂.1.1 + 1) (x₀ r) p₂.2 := by rfl

@[simp, grind =]
theorem eynardMehtaKernel_apply [Fintype X] [DecidableEq X] (M : Fin T → Matrix X X R)
    (x₀ xT : Fin N → X) (p₁ p₂ : Fin (T - 1) × X) :
    eynardMehtaKernel M x₀ xT p₁ p₂ =
      -(if p₁.1 < p₂.1 then transitionProd M (p₁.1.1 + 1) (p₂.1.1 + 1) p₁.2 p₂.2 else 0) +
        ∑ r : Fin N, ∑ s : Fin N,
          transitionProd M (p₁.1.1 + 1) T p₁.2 (xT s) * (boundaryMatrix M x₀ xT)⁻¹ s r *
            transitionProd M 0 (p₂.1.1 + 1) (x₀ r) p₂.2 := by rfl

private lemma det_map_eq {n R' S' : Type*} [Fintype n] [DecidableEq n] [CommRing R'] [CommRing S']
    (f : R' →+* S') (A : Matrix n n R') : (A.map f).det = f A.det := (f.map_det A).symm

private lemma map_nonsing_inv {n R' S' : Type*} [Fintype n] [DecidableEq n] [CommRing R']
    [CommRing S'] (f : R' →+* S') (A : Matrix n n R') (hA : IsUnit A.det) :
    (A.map f)⁻¹ = A⁻¹.map f :=
  Matrix.inv_eq_right_inv <| by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A hA, Matrix.map_one f (map_zero f) (map_one f)]

/-- When `boundaryMatrix M x₀ xT` has unit determinant, `eynardMehtaKernel` commutes with
entrywise application of any ring homomorphism `f : R →+* S'`. -/
theorem eynardMehtaKernel_map [Fintype X] [DecidableEq X] {S' : Type*} [CommRing S']
    (f : R →+* S') (M : Fin T → Matrix X X R) (x₀ xT : Fin N → X)
    (hW : IsUnit (boundaryMatrix M x₀ xT).det) :
    (eynardMehtaKernel M x₀ xT).map f = eynardMehtaKernel (fun m ↦ (M m).map f) x₀ xT := by
  ext p₁ p₂
  simp only [Matrix.map_apply, eynardMehtaKernel_apply, map_add, map_neg, map_sum, map_mul]
  refine congrArg₂ (· + ·) (by split_ifs <;> simp [← transitionProd_map]) <|
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← boundaryMatrix_map f M x₀ xT, map_nonsing_inv f _ hW, ← transitionProd_map,
    ← transitionProd_map]; rfl

end WeightAndKernel

/-! ### Partition function via iterated Cauchy–Binet -/

section PartitionFunction

variable {X R : Type*} [Fintype X] [LinearOrder X] [CommRing R]

private lemma weightedTransitionProd_succ {t : ℕ} (M : Fin (t + 2) → Matrix X X R)
    (d : Fin (t + 1) → X → R) :
    weightedTransitionProd M d =
      weightedTransitionProd (fun m : Fin (t + 1) ↦ M m.castSucc) (fun m : Fin t ↦ d m.castSucc) *
        Matrix.diagonal (d (Fin.last t)) * M (Fin.last (t + 1)) := by
  let M' : Fin (t + 2) → Matrix X X R := fun k ↦
    if h : k.1 < t + 1 then M k * Matrix.diagonal (d ⟨k.1, h⟩) else M k
  let Minit' : Fin (t + 1) → Matrix X X R := fun k ↦
    if h : k.1 < t then M k.castSucc * Matrix.diagonal (d ⟨k.1, Nat.lt_succ_of_lt h⟩)
    else M k.castSucc
  have hprefix : ∀ b ≤ t, transitionProd M' 0 b = transitionProd Minit' 0 b := fun b hb ↦ by
    induction b with
    | zero => rfl
    | succ b ih =>
      have hblt : b < t := Nat.lt_of_succ_le hb
      rw [transitionProd_succ_right M' (Nat.zero_le b) (by omega),
        transitionProd_succ_right Minit' (Nat.zero_le b) (by omega), ih hblt.le]
      congr 1; simp only [M', Minit', hblt, Nat.lt_succ_of_lt hblt, ↓reduceDIte, Fin.castSucc_mk]
  change transitionProd M' 0 (t + 2) =
    transitionProd Minit' 0 (t + 1) * Matrix.diagonal (d (Fin.last t)) * M (Fin.last (t + 1))
  rw [transitionProd_succ_right M' (Nat.zero_le (t + 1)) (by omega),
    transitionProd_succ_right M' (Nat.zero_le t) (by omega),
    transitionProd_succ_right Minit' (Nat.zero_le t) (by omega), hprefix t le_rfl]
  simp only [M', Minit', Nat.lt_succ_self, lt_self_iff_false, ↓reduceDIte, Fin.last,
    Fin.castSucc_mk, Matrix.mul_assoc]

private lemma sum_configWeight_mul_eq_det_succ {t N : ℕ} (M : Fin (t + 1) → Matrix X X R)
    (x₀ xT : Fin N → X) (d : Fin t → X → R) :
    ∑ S : Fin t → (Fin N ↪o X),
        configWeight M x₀ xT S * ∏ m : Fin t, ∏ r : Fin N, d m (S m r) =
      ((weightedTransitionProd M d).submatrix x₀ xT).det := by
  induction t generalizing xT with
  | zero =>
    rw [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, mul_one, configWeight_def,
      Fin.prod_univ_one]
    have hW : weightedTransitionProd M d = M 0 := by
      rw [weightedTransitionProd_def, transitionProd_succ_self _ Nat.zero_lt_one]; simp
    simp only [hW, Fin.val_zero, zero_add, sliceTuple_zero, sliceTuple_end]
  | succ t ih =>
    let equiv : (Fin (t + 1) → (Fin N ↪o X)) ≃ (Fin t → (Fin N ↪o X)) × (Fin N ↪o X) :=
      ⟨fun S ↦ (Fin.init S, S (Fin.last t)), fun p ↦ Fin.snoc p.1 p.2,
        Fin.snoc_init_self, fun _ ↦ Prod.ext (by simp) (by simp)⟩
    rw [← equiv.symm.sum_comp, Fintype.sum_prod_type_right]
    let Minit : Fin (t + 1) → Matrix X X R := fun m ↦ M m.castSucc
    let dinit : Fin t → X → R := fun m ↦ d m.castSucc
    let A : Matrix (Fin N) X R :=
      (weightedTransitionProd Minit dinit * Matrix.diagonal (d (Fin.last t))).submatrix x₀ id
    let B : Matrix X (Fin N) R := (M (Fin.last (t + 1))).submatrix id xT
    have hAB : A * B = (weightedTransitionProd M d).submatrix x₀ xT := by
      rw [weightedTransitionProd_succ]; ext i j; simp [A, B, Minit, dinit, Matrix.mul_apply]
    rw [← hAB, Matrix.det_mul_eq_sum_orderEmb A B]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hterm (S' : Fin t → (Fin N ↪o X)) :
        configWeight M x₀ xT (equiv.symm (S', e)) *
            ∏ m : Fin (t + 1), ∏ r : Fin N, d m (equiv.symm (S', e) m r) =
          (configWeight Minit x₀ e S' * ∏ m : Fin t, ∏ r : Fin N, dinit m (S' m r)) *
            ((∏ r : Fin N, d (Fin.last t) (e r)) *
              ((M (Fin.last (t + 1))).submatrix e xT).det) := by
      let S : Fin (t + 1) → (Fin N ↪o X) := equiv.symm (S', e)
      have hSc (m : Fin t) : S m.castSucc = S' m := by simp [S, equiv]
      have hSl : S (Fin.last t) = e := by simp [S, equiv]
      have hslice (m : ℕ) (hm : m ≤ t + 1) : sliceTuple x₀ xT S m = sliceTuple x₀ e S' m := by
        cases m with
        | zero => simp
        | succ m =>
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hlt
          · rw [sliceTuple_succ_of_lt _ _ _ (Nat.lt_succ_self m), sliceTuple_end]
            exact congrArg DFunLike.coe hSl
          · rw [sliceTuple_succ_of_lt _ _ _ (Nat.lt_succ_of_lt hlt),
              sliceTuple_succ_of_lt _ _ _ hlt]
            exact congrArg DFunLike.coe (hSc ⟨m, hlt⟩)
      have hcw : configWeight M x₀ xT S =
          configWeight Minit x₀ e S' * ((M (Fin.last (t + 1))).submatrix e xT).det := by
        rw [configWeight_def, Fin.prod_univ_castSucc, configWeight_def]; congr 1
        · exact Finset.prod_congr rfl fun m _ ↦ by
            rw [Fin.val_castSucc, hslice m.1 (by omega), hslice (m.1 + 1) (by omega)]
        · simp only [Fin.val_last, hslice (t + 1) le_rfl, sliceTuple_end x₀ e S']
          rw [sliceTuple_end x₀ xT S]
      have hprod : ∏ m : Fin (t + 1), ∏ r : Fin N, d m (S m r) =
          (∏ m : Fin t, ∏ r : Fin N, dinit m (S' m r)) * ∏ r : Fin N, d (Fin.last t) (e r) := by
        rw [Fin.prod_univ_castSucc]; congr 1
        · exact Finset.prod_congr rfl fun m _ ↦ Finset.prod_congr rfl fun r _ ↦ by
            simp [dinit, hSc]
        · exact Finset.prod_congr rfl fun r _ ↦ by simp [hSl]
      change configWeight M x₀ xT S * (∏ m : Fin (t + 1), ∏ r : Fin N, d m (S m r)) = _
      rw [hcw, hprod]; ring
    have hAe : A.submatrix id e = (weightedTransitionProd Minit dinit).submatrix x₀ e *
        Matrix.diagonal (fun r : Fin N ↦ d (Fin.last t) (e r)) := by
      ext i j; simp [A, Matrix.mul_diagonal]
    simp_rw [hterm, ← Finset.sum_mul, ih Minit e dinit, hAe, Matrix.det_mul, Matrix.det_diagonal,
      mul_assoc]; rfl

/-- **Weighted partition function via iterated Cauchy–Binet.** For `1 ≤ T` and any interior slice
weights `d : Fin (T - 1) → X → R`, the weighted sum of `configWeight M x₀ xT S` over all tuples
`S : Fin (T - 1) → (Fin N ↪o X)` equals `((weightedTransitionProd M d).submatrix x₀ xT).det`. -/
theorem sum_configWeight_mul_eq_det {T N : ℕ} (M : Fin T → Matrix X X R) (x₀ xT : Fin N → X)
    (d : Fin (T - 1) → X → R) (hT : 1 ≤ T) :
    ∑ S : Fin (T - 1) → (Fin N ↪o X),
        configWeight M x₀ xT S * ∏ m : Fin (T - 1), ∏ r : Fin N, d m (S m r) =
      ((weightedTransitionProd M d).submatrix x₀ xT).det := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  exact sum_configWeight_mul_eq_det_succ M x₀ xT d

/-- **Unweighted partition function identity.** For `1 ≤ T`, the sum of `configWeight M x₀ xT S`
over all multi-level configurations `S : Fin (T - 1) → (Fin N ↪o X)` equals
`(boundaryMatrix M x₀ xT).det`. -/
theorem sum_configWeight_eq_det_boundaryMatrix {T N : ℕ} (M : Fin T → Matrix X X R)
    (x₀ xT : Fin N → X) (hT : 1 ≤ T) :
    ∑ S : Fin (T - 1) → (Fin N ↪o X), configWeight M x₀ xT S = (boundaryMatrix M x₀ xT).det := by
  simpa [weightedTransitionProd_one, boundaryMatrix_def] using
    sum_configWeight_mul_eq_det M x₀ xT (fun _ _ ↦ (1 : R)) hT

end PartitionFunction

/-! ### Generating-function determinant via the Borodin–Rains block Schur complement -/

section BlockAlgebra

variable {X R : Type*} [Fintype X] [DecidableEq X] [CommRing R]

private def blockShift {T : ℕ} (M : Fin T → Matrix X X R) :
    Matrix (Fin (T - 1) × X) (Fin (T - 1) × X) R :=
  Matrix.of fun p₁ p₂ ↦
    if h : p₂.1.1 = p₁.1.1 + 1 then M ⟨p₁.1.1 + 1, by omega⟩ p₁.2 p₂.2 else 0

private def blockUpperInv {T : ℕ} (M : Fin T → Matrix X X R) :
    Matrix (Fin (T - 1) × X) (Fin (T - 1) × X) R :=
  Matrix.of fun p₁ p₂ ↦
    if p₁.1 ≤ p₂.1 then transitionProd M (p₁.1.1 + 1) (p₂.1.1 + 1) p₁.2 p₂.2 else 0

private def blockLeft {T N : ℕ} (hT : 1 ≤ T) (M : Fin T → Matrix X X R) (x₀ : Fin N → X) :
    Matrix (Fin N) (Fin (T - 1) × X) R :=
  Matrix.of fun r p ↦ if p.1.1 = 0 then M ⟨0, by omega⟩ (x₀ r) p.2 else 0

private def blockRight {T N : ℕ} (hT : 1 ≤ T) (M : Fin T → Matrix X X R) (xT : Fin N → X) :
    Matrix (Fin (T - 1) × X) (Fin N) R :=
  Matrix.of fun p s ↦ if p.1.1 + 1 = T - 1 then M ⟨T - 1, by omega⟩ p.2 (xT s) else 0

private lemma sum_prod_single {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (a₀ : α) (f : α × β → M) (h : ∀ a ≠ a₀, ∀ b, f (a, b) = 0) :
    ∑ p : α × β, f p = ∑ b : β, f (a₀, b) := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a₀
    (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ h a ha b) (fun hm ↦ (hm (Finset.mem_univ _)).elim)]

private lemma blockUpperInv_sub_one_apply {T : ℕ} (M : Fin T → Matrix X X R)
    (p₁ p₂ : Fin (T - 1) × X) :
    (blockUpperInv M - 1) p₁ p₂ =
      if p₁.1 < p₂.1 then transitionProd M (p₁.1.1 + 1) (p₂.1.1 + 1) p₁.2 p₂.2 else 0 := by
  rcases p₁ with ⟨m₁, a₁⟩; rcases p₂ with ⟨m₂, a₂⟩; rw [Matrix.sub_apply]
  by_cases hlt : m₁ < m₂
  · simp [blockUpperInv, hlt, hlt.le,
      Matrix.one_apply_ne (show (m₁, a₁) ≠ (m₂, a₂) from fun h ↦ hlt.ne (congrArg Prod.fst h))]
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · by_cases ha : a₁ = a₂
      · subst ha; simp [blockUpperInv]
      · simp [blockUpperInv, Matrix.one_apply_ne ha,
          Matrix.one_apply_ne (show (m₂, a₁) ≠ (m₂, a₂) from fun h ↦ ha (congrArg Prod.snd h))]
    · simp [blockUpperInv, hlt, not_le.mpr hgt,
        Matrix.one_apply_ne (show (m₁, a₁) ≠ (m₂, a₂) from fun h ↦ hgt.ne' (congrArg Prod.fst h))]

private lemma blockShift_mul_blockUpperInv {T : ℕ} (M : Fin T → Matrix X X R) :
    blockShift M * blockUpperInv M = blockUpperInv M - 1 := by
  ext ⟨m₁, a₁⟩ ⟨m₂, a₂⟩
  rw [Matrix.mul_apply, blockUpperInv_sub_one_apply]
  by_cases hlt : m₁ < m₂
  · let m' : Fin (T - 1) := ⟨m₁.1 + 1, by omega⟩
    have hm'le : m' ≤ m₂ := Nat.succ_le_of_lt hlt
    rw [sum_prod_single m' _ (fun m hm b ↦ by
      simp [blockShift, show m.1 ≠ m₁.1 + 1 from fun h ↦ hm (Fin.ext h)])]
    simp only [hlt, ↓reduceIte, blockShift, blockUpperInv, Matrix.of_apply, m', ↓reduceDIte, hm'le]
    change (M ⟨m₁.1 + 1, by omega⟩ * transitionProd M (m₁.1 + 2) (m₂.1 + 1)) a₁ a₂ = _
    rw [← transitionProd_succ_left M (by omega) (by omega)]
  · simp only [hlt, ↓reduceIte]
    refine Finset.sum_eq_zero fun ⟨m, b⟩ _ ↦ ?_
    by_cases hm : m.1 = m₁.1 + 1
    · simp [blockUpperInv, show ¬ m ≤ m₂ by omega]
    · simp [blockShift, hm]

private lemma det_one_sub_blockShift {T : ℕ} (M : Fin T → Matrix X X R) :
    (1 - blockShift M).det = 1 := by
  have htri : (1 - blockShift M).BlockTriangular Prod.fst := fun p₁ p₂ hlt ↦ by
    simp [blockShift, show p₂.1.1 ≠ p₁.1.1 + 1 by omega,
      Matrix.one_apply_ne (show p₁ ≠ p₂ from fun h ↦ hlt.ne (congrArg Prod.fst h.symm))]
  rw [htri.det_fintype]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  rw [show (1 - blockShift M).toSquareBlock Prod.fst k = 1 by
    ext ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
    by_cases hp : p₁ = p₂
    · subst hp; simp [Matrix.toSquareBlock_def, blockShift]
    · simp [Matrix.toSquareBlock_def, blockShift, show p₂.1.1 ≠ p₁.1.1 + 1 by omega,
        Matrix.one_apply_ne hp, Matrix.one_apply_ne
          (show (⟨p₁, hp₁⟩ : {p : Fin (T - 1) × X // p.1 = k}) ≠ ⟨p₂, hp₂⟩
            from fun h ↦ hp (congrArg Subtype.val h))], Matrix.det_one]

private lemma blockLeft_mul_blockUpperInv {T N : ℕ} (hT : 2 ≤ T) (M : Fin T → Matrix X X R)
    (x₀ : Fin N → X) (r : Fin N) (p : Fin (T - 1) × X) :
    (blockLeft (by omega) M x₀ * blockUpperInv M) r p =
      transitionProd M 0 (p.1.1 + 1) (x₀ r) p.2 := by
  rw [Matrix.mul_apply, sum_prod_single (⟨0, by omega⟩ : Fin (T - 1)) _ (fun m hm b ↦ by
    simp [blockLeft, show m.1 ≠ 0 from fun h ↦ hm (Fin.ext h)])]
  simp only [blockLeft, blockUpperInv, Matrix.of_apply,
    show (⟨0, by omega⟩ : Fin (T - 1)) ≤ p.1 from Nat.zero_le _, ↓reduceIte]
  change (M ⟨0, by omega⟩ * transitionProd M 1 (p.1.1 + 1)) (x₀ r) p.2 = _
  rw [← transitionProd_succ_left M (Nat.succ_pos p.1.1) (by omega)]

private lemma blockUpperInv_mul_blockRight {T N : ℕ} (hT : 2 ≤ T) (M : Fin T → Matrix X X R)
    (xT : Fin N → X) (p : Fin (T - 1) × X) (s : Fin N) :
    (blockUpperInv M * blockRight (by omega) M xT) p s =
      transitionProd M (p.1.1 + 1) T p.2 (xT s) := by
  let mLast : Fin (T - 1) := ⟨T - 2, by omega⟩
  rw [Matrix.mul_apply, sum_prod_single mLast _ (fun m hm b ↦ by
    simp [blockRight, show m.1 + 1 ≠ T - 1 from fun h ↦ hm (Fin.ext (by simp [mLast]; omega))])]
  simp only [blockUpperInv, blockRight, Matrix.of_apply,
    show p.1 ≤ mLast by simp [mLast, Fin.le_def]; omega,
    show mLast.1 + 1 = T - 1 by simp [mLast]; omega, ↓reduceIte]
  change (transitionProd M (p.1.1 + 1) (T - 1) * M ⟨T - 1, by omega⟩) p.2 (xT s) = _
  rw [← transitionProd_succ_right M (by omega) (by omega), show T - 1 + 1 = T by omega]

private lemma blockLeft_mul_blockUpperInv_mul_blockRight {T N : ℕ} (hT : 2 ≤ T)
    (M : Fin T → Matrix X X R) (x₀ xT : Fin N → X) :
    blockLeft (by omega) M x₀ * blockUpperInv M * blockRight (by omega) M xT =
      boundaryMatrix M x₀ xT := by
  ext r s; rw [Matrix.mul_assoc, Matrix.mul_apply, sum_prod_single (⟨0, by omega⟩ : Fin (T - 1)) _
    (fun m hm b ↦ by simp [blockLeft, show m.1 ≠ 0 from fun h ↦ hm (Fin.ext h)])]
  simp_rw [blockUpperInv_mul_blockRight hT M xT]
  simp only [blockLeft, Matrix.of_apply, ↓reduceIte]
  change (M ⟨0, by omega⟩ * transitionProd M 1 T) (x₀ r) (xT s) = _
  rw [← transitionProd_succ_left M (by omega) le_rfl, boundaryMatrix_apply]

private lemma det_borodinRainsBlock {T N : ℕ} (hT : 2 ≤ T) (M : Fin T → Matrix X X R)
    (x₀ xT : Fin N → X) :
    (Matrix.fromBlocks (1 - blockShift M) (blockRight (by omega) M xT)
        (-blockLeft (by omega) M x₀) 0).det = (boundaryMatrix M x₀ xT).det := by
  have h1EH : (1 - blockShift M) * blockUpperInv M = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, blockShift_mul_blockUpperInv, sub_sub_cancel]
  have hH1E : blockUpperInv M * (1 - blockShift M) = 1 := by
    rw [← Matrix.inv_eq_right_inv h1EH,
      Matrix.nonsing_inv_mul _ (det_one_sub_blockShift M ▸ isUnit_one)]
  let _ : Invertible (1 - blockShift M) := ⟨blockUpperInv M, hH1E, h1EH⟩
  rw [Matrix.det_fromBlocks₁₁, det_one_sub_blockShift, one_mul, Matrix.neg_mul, Matrix.neg_mul,
    sub_neg_eq_add, zero_add]
  exact congrArg Matrix.det (blockLeft_mul_blockUpperInv_mul_blockRight hT M x₀ xT)

private lemma neg_blockUpperInv_sub_one_add_eq_kernel {T N : ℕ} (hT : 2 ≤ T)
    (M : Fin T → Matrix X X R) (x₀ xT : Fin N → X) :
    -(blockUpperInv M - 1) +
        blockUpperInv M * blockRight (by omega) M xT * (boundaryMatrix M x₀ xT)⁻¹ *
          blockLeft (by omega) M x₀ * blockUpperInv M = eynardMehtaKernel M x₀ xT := by
  ext p₁ p₂
  rw [Matrix.add_apply, Matrix.neg_apply, blockUpperInv_sub_one_apply, eynardMehtaKernel_apply]
  congr 1
  rw [show blockUpperInv M * blockRight (by omega) M xT * (boundaryMatrix M x₀ xT)⁻¹ *
      blockLeft (by omega) M x₀ * blockUpperInv M = (blockUpperInv M * blockRight (by omega) M xT) *
        (boundaryMatrix M x₀ xT)⁻¹ * (blockLeft (by omega) M x₀ * blockUpperInv M) by
      simp only [Matrix.mul_assoc], Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [blockUpperInv_mul_blockRight hT, blockLeft_mul_blockUpperInv hT]

end BlockAlgebra

section GeneratingFunction

/-- **Generating-function determinant identity over a commutative ring.** For `1 ≤ T`, if
`boundaryMatrix M x₀ xT` has unit determinant, then for every `z : Fin (T - 1) × X → R`,
`∑ S, configWeight M x₀ xT S * ∏ m, ∏ r, (1 + z (m, S m r)) = (boundaryMatrix M x₀ xT).det *
(1 + eynardMehtaKernel M x₀ xT * Matrix.diagonal z).det`. -/
theorem generatingFunction_eq_det_mul_det_one_add {X R : Type*} [Fintype X] [LinearOrder X]
    [CommRing R] {T N : ℕ} (M : Fin T → Matrix X X R) (x₀ xT : Fin N → X)
    (z : Fin (T - 1) × X → R) (hT : 1 ≤ T) (hW : IsUnit (boundaryMatrix M x₀ xT).det) :
    ∑ S : Fin (T - 1) → (Fin N ↪o X),
        configWeight M x₀ xT S * ∏ m : Fin (T - 1), ∏ r : Fin N, (1 + z (m, S m r)) =
      (boundaryMatrix M x₀ xT).det *
        (1 + eynardMehtaKernel M x₀ xT * Matrix.diagonal z).det := by
  by_cases hT2 : 2 ≤ T
  · let d : Fin (T - 1) → X → R := fun m a ↦ 1 + z (m, a)
    let M' : Fin T → Matrix X X R := fun k ↦
      if h : k.1 < T - 1 then M k * Matrix.diagonal (d ⟨k.1, h⟩) else M k
    rw [sum_configWeight_mul_eq_det M x₀ xT d hT]
    change (boundaryMatrix M' x₀ xT).det = _
    let E := blockShift M; let H := blockUpperInv M
    let L := blockLeft (by omega : 1 ≤ T) M x₀; let Rbd := blockRight (by omega : 1 ≤ T) M xT
    let W := boundaryMatrix M x₀ xT; let K := eynardMehtaKernel M x₀ xT
    let Z : Matrix (Fin (T - 1) × X) (Fin (T - 1) × X) R := Matrix.diagonal z
    have h1Z : (1 + Z) = Matrix.diagonal (fun p ↦ 1 + z p) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_add]
    have hE' : blockShift M' = E * (1 + Z) := by
      ext ⟨m₁, a₁⟩ ⟨m₂, a₂⟩; rw [h1Z, Matrix.mul_diagonal]
      by_cases hm : m₂.1 = m₁.1 + 1
      · simp [blockShift, E, M', hm, show m₁.1 + 1 < T - 1 by omega,
          show (⟨m₁.1 + 1, by omega⟩ : Fin (T - 1)) = m₂ from Fin.ext hm.symm, d,
          Matrix.mul_diagonal]
      · simp [blockShift, E, hm]
    have hL' : blockLeft (by omega : 1 ≤ T) M' x₀ = L * (1 + Z) := by
      ext r ⟨m, a⟩; rw [h1Z, Matrix.mul_diagonal]
      by_cases hm : m.1 = 0
      · simp [blockLeft, L, M', hm, show 0 < T - 1 by omega,
          show (⟨0, by omega⟩ : Fin (T - 1)) = m from Fin.ext hm.symm, d, Matrix.mul_diagonal]
      · simp [blockLeft, L, hm]
    have hR' : blockRight (by omega : 1 ≤ T) M' xT = Rbd := by
      ext ⟨m, a⟩ s; simp [blockRight, Rbd, M']
    have h1EH : (1 - E) * H = 1 := by
      rw [Matrix.sub_mul, Matrix.one_mul, blockShift_mul_blockUpperInv, sub_sub_cancel]
    have hLHR : L * H * Rbd = W := blockLeft_mul_blockUpperInv_mul_blockRight hT2 M x₀ xT
    have hKeq : K = -(H - 1) + H * Rbd * W⁻¹ * L * H :=
      (neg_blockUpperInv_sub_one_add_eq_kernel hT2 M x₀ xT).symm
    have h1EK : (1 - E) * K = -E + Rbd * W⁻¹ * L * H := by
      rw [hKeq, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_sub, Matrix.mul_one, h1EH,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1EH,
        Matrix.one_mul]; abel
    have hLK : L * K = L := by
      rw [hKeq, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_sub, Matrix.mul_one,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hLHR,
        Matrix.mul_nonsing_inv W hW, Matrix.one_mul]; abel
    let B₀ := Matrix.fromBlocks (1 - E) Rbd (-L) 0
    let U := Matrix.fromBlocks (1 + K * Z) 0 (-(W⁻¹ * L * H * Z)) (1 : Matrix (Fin N) (Fin N) R)
    let BZ := Matrix.fromBlocks (1 - E * (1 + Z)) Rbd (-(L * (1 + Z))) 0
    have hB₀U : B₀ * U = BZ := by
      simp only [B₀, U, BZ, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.mul_one, add_zero, zero_add]
      refine congrArg₂ (fun a c ↦ Matrix.fromBlocks a Rbd c 0) ?_ ?_
      · calc (1 - E) * (1 + K * Z) + Rbd * -(W⁻¹ * L * H * Z)
            = (1 - E) + ((1 - E) * K) * Z - Rbd * W⁻¹ * L * H * Z := by
              simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg, ← sub_eq_add_neg,
                Matrix.mul_assoc]
          _ = 1 - E * (1 + Z) := by
              rw [h1EK, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_one]; abel
      · calc -L * (1 + K * Z) = -L - (L * K) * Z := by
              simp only [Matrix.neg_mul, Matrix.mul_add, Matrix.mul_one, ← sub_eq_add_neg,
                Matrix.mul_assoc]
          _ = -(L * (1 + Z)) := by rw [hLK, Matrix.mul_add, Matrix.mul_one, neg_add]; abel
    calc (boundaryMatrix M' x₀ xT).det
        = BZ.det := by rw [← det_borodinRainsBlock hT2 M' x₀ xT, hE', hL', hR']
      _ = B₀.det * U.det := by rw [← hB₀U, Matrix.det_mul]
      _ = W.det * (1 + K * Z).det := by
            rw [det_borodinRainsBlock hT2 M x₀ xT, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
              mul_one]
  · obtain rfl : T = 1 := by omega
    have : IsEmpty (Fin (1 - 1) × X) := inferInstanceAs (IsEmpty (Fin 0 × X))
    have hdet1 : (1 + eynardMehtaKernel M x₀ xT * Matrix.diagonal z).det = 1 := Matrix.det_isEmpty
    rw [hdet1, mul_one]; simpa using sum_configWeight_eq_det_boundaryMatrix M x₀ xT le_rfl

/-- **Field division form of the generating-function determinant identity.** Over a field `K`,
for `1 ≤ T` and `(boundaryMatrix M x₀ xT).det ≠ 0`, dividing the generating function by
`(boundaryMatrix M x₀ xT).det` equals `(1 + eynardMehtaKernel M x₀ xT * Matrix.diagonal z).det`. -/
theorem generatingFunction_eq_det_one_add_mul_kernel {X K : Type*} [Fintype X] [LinearOrder X]
    [Field K] {T N : ℕ} (M : Fin T → Matrix X X K) (x₀ xT : Fin N → X)
    (z : Fin (T - 1) × X → K) (hT : 1 ≤ T) (hW : (boundaryMatrix M x₀ xT).det ≠ 0) :
    (∑ S : Fin (T - 1) → (Fin N ↪o X),
        configWeight M x₀ xT S * ∏ m : Fin (T - 1), ∏ r : Fin N, (1 + z (m, S m r))) /
        (boundaryMatrix M x₀ xT).det =
      (1 + eynardMehtaKernel M x₀ xT * Matrix.diagonal z).det := by
  rw [div_eq_iff hW, mul_comm]
  exact generatingFunction_eq_det_mul_det_one_add M x₀ xT z hT hW.isUnit

end GeneratingFunction

/-! ### Discrete Eynard–Mehta correlation formula -/

section CorrelationFormula

private noncomputable def indicatorFinsupp {Ω : Type*} (B : Finset Ω) : Ω →₀ ℕ :=
  ∑ p ∈ B, Finsupp.single p 1

private lemma indicatorFinsupp_apply {Ω : Type*} [DecidableEq Ω] (B : Finset Ω) (q : Ω) :
    indicatorFinsupp B q = if q ∈ B then 1 else 0 := by
  induction B using Finset.induction with
  | empty => simp [indicatorFinsupp]
  | insert a s ha ih =>
    rw [indicatorFinsupp, Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply,
      ← indicatorFinsupp, ih]
    by_cases hqa : q = a
    · subst hqa; simp [ha]
    · simp [hqa, Ne.symm hqa]

private lemma indicatorFinsupp_injective {Ω : Type*} :
    Function.Injective (indicatorFinsupp (Ω := Ω)) := by
  classical
  intro B₁ B₂ h; ext q
  have hq := congrArg (fun f : Ω →₀ ℕ ↦ f q) h
  simp only [indicatorFinsupp_apply] at hq
  by_cases h1 : q ∈ B₁ <;> by_cases h2 : q ∈ B₂ <;> simp_all

private lemma prod_X_eq_monomial_indicatorFinsupp {Ω R : Type*} [CommSemiring R] (B : Finset Ω) :
    (∏ p ∈ B, (MvPolynomial.X p : MvPolynomial Ω R)) =
      MvPolynomial.monomial (indicatorFinsupp B) 1 := by
  classical
  induction B using Finset.induction with
  | empty => simp [indicatorFinsupp]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    simp only [indicatorFinsupp, Finset.sum_insert ha]

private lemma coeff_prod_one_add_X {Ω R : Type*} [CommSemiring R] [DecidableEq Ω]
    (A P : Finset Ω) :
    (∏ p ∈ P, (1 + MvPolynomial.X p : MvPolynomial Ω R)).coeff (indicatorFinsupp A) =
      if A ⊆ P then 1 else 0 := by
  rw [Finset.prod_one_add, MvPolynomial.coeff_sum]
  simp_rw [prod_X_eq_monomial_indicatorFinsupp, MvPolynomial.coeff_monomial,
    indicatorFinsupp_injective.eq_iff]
  by_cases hAP : A ⊆ P
  · simp only [hAP, ↓reduceIte]
    rw [Finset.sum_eq_single A (fun _ _ h ↦ by simp [h])
      (fun h ↦ (h (Finset.mem_powerset.mpr hAP)).elim)]; simp
  · simp only [hAP, ↓reduceIte]
    exact Finset.sum_eq_zero fun B hB ↦ by
      simp [show B ≠ A from fun h ↦ hAP (h ▸ Finset.mem_powerset.mp hB)]

private lemma coeff_det_one_add_map_mul_diagonal_X {Ω R : Type*} [Fintype Ω] [DecidableEq Ω]
    [CommRing R] (K : Matrix Ω Ω R) {k : ℕ} (pts : Fin k → Ω) (hpts : Function.Injective pts) :
    ((1 + K.map MvPolynomial.C * Matrix.diagonal MvPolynomial.X).det).coeff
        (indicatorFinsupp (Finset.univ.image pts)) = (K.submatrix pts pts).det := by
  let e : Fin (Fintype.card Ω) ≃ Ω := (Fintype.equivFin Ω).symm
  let Mpoly : Matrix (Fin (Fintype.card Ω)) (Fin (Fintype.card Ω)) (MvPolynomial Ω R) :=
    (K.map MvPolynomial.C * Matrix.diagonal MvPolynomial.X).submatrix e e
  have hdet : (1 + K.map MvPolynomial.C * Matrix.diagonal MvPolynomial.X).det =
      (1 + Mpoly).det := by
    rw [← Matrix.det_submatrix_equiv_self e]; congr 1; ext i j; simp [Mpoly, Matrix.one_apply]
  rw [hdet, Matrix.det_one_add_eq_sum_submatrix Mpoly, MvPolynomial.coeff_sum]
  let B₀ : Finset (Fin (Fintype.card Ω)) := (Finset.univ.image pts).map e.symm.toEmbedding
  have himg (B : Finset (Fin (Fintype.card Ω))) :
      Finset.univ.image (e ∘ B.orderEmbOfFin rfl) = B.map e.toEmbedding := by
    ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, Function.comp_apply]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨B.orderEmbOfFin rfl j, Finset.orderEmbOfFin_mem B rfl j, hj⟩,
      fun ⟨x, hx, hq⟩ ↦ ?_⟩
    obtain ⟨j, hj⟩ := Set.mem_range.mp
      ((Finset.range_orderEmbOfFin B rfl).symm ▸ Finset.mem_coe.mpr hx)
    exact ⟨j, by rw [hj, hq]⟩
  have hterm (B : Finset (Fin (Fintype.card Ω))) :
      (Mpoly.submatrix (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl)).det =
        MvPolynomial.C ((K.submatrix (e ∘ B.orderEmbOfFin rfl) (e ∘ B.orderEmbOfFin rfl)).det) *
          MvPolynomial.monomial (indicatorFinsupp (B.map e.toEmbedding)) 1 := by
    let ιB : Fin B.card → Ω := e ∘ B.orderEmbOfFin rfl
    have hsub : Mpoly.submatrix (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) =
        (K.submatrix ιB ιB).map MvPolynomial.C *
          Matrix.diagonal (fun j ↦ MvPolynomial.X (ιB j)) := by
      ext i j; simp [Mpoly, ιB, Matrix.mul_diagonal]
    rw [hsub, Matrix.det_mul, det_map_eq, Matrix.det_diagonal,
      ← prod_X_eq_monomial_indicatorFinsupp, ← himg B,
      Finset.prod_image (fun _ _ _ _ h ↦ (e.injective.comp (B.orderEmbOfFin rfl).injective) h)]
  simp_rw [hterm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
    indicatorFinsupp_injective.eq_iff]
  rw [Finset.sum_eq_single B₀]
  · have hB₀map : B₀.map e.toEmbedding = Finset.univ.image pts := by ext q; simp [B₀]
    simp only [hB₀map, ↓reduceIte, mul_one]
    let ι₀ : Fin B₀.card → Ω := e ∘ B₀.orderEmbOfFin rfl
    have hι₀_inj : Function.Injective ι₀ := e.injective.comp (B₀.orderEmbOfFin rfl).injective
    have hrange : Set.range pts = Set.range ι₀ := by
      have h1 : (Finset.univ.image ι₀ : Set Ω) = (Finset.univ.image pts : Set Ω) := by
        rw [himg B₀, hB₀map]
      simpa [Finset.coe_image] using h1.symm
    let eRange : Set.range pts ≃ Set.range ι₀ :=
      ⟨fun y ↦ ⟨y.1, hrange ▸ y.2⟩, fun y ↦ ⟨y.1, hrange.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let σ : Fin k ≃ Fin B₀.card :=
      (Equiv.ofInjective pts hpts).trans (eRange.trans (Equiv.ofInjective ι₀ hι₀_inj).symm)
    have hcomp : ι₀ ∘ σ = pts := funext fun i ↦ congrArg Subtype.val
      ((Equiv.ofInjective ι₀ hι₀_inj).apply_symm_apply (eRange (Equiv.ofInjective pts hpts i)))
    rw [← Matrix.det_submatrix_equiv_self σ (K.submatrix ι₀ ι₀), Matrix.submatrix_submatrix, hcomp]
  · exact fun B _ hBB₀ ↦ by
      simp [show B.map e.toEmbedding ≠ Finset.univ.image pts from fun h ↦ hBB₀ <| by
        ext x; simpa [B₀] using Finset.ext_iff.mp h (e x)]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- **Discrete Eynard–Mehta correlation formula over a commutative ring.** For `1 ≤ T`, if
`boundaryMatrix M x₀ xT` has unit determinant, then for every `k : ℕ` and every injective family
of points `pts : Fin k → Fin (T - 1) × X`, the sum of `configWeight M x₀ xT S` over configurations
visiting all `pts i` equals `(boundaryMatrix M x₀ xT).det *
((eynardMehtaKernel M x₀ xT).submatrix pts pts).det`. -/
theorem sum_configWeight_mem_eq_det_mul_det_kernel {X R : Type*} [Fintype X] [LinearOrder X]
    [CommRing R] {T N k : ℕ} (M : Fin T → Matrix X X R) (x₀ xT : Fin N → X)
    (hT : 1 ≤ T) (hW : IsUnit (boundaryMatrix M x₀ xT).det)
    (pts : Fin k → Fin (T - 1) × X) (hpts : Function.Injective pts) :
    ∑ S ∈ Finset.univ.filter (fun S : Fin (T - 1) → (Fin N ↪o X) ↦
          ∀ i : Fin k, pointMemConfig (pts i) S), configWeight M x₀ xT S =
      (boundaryMatrix M x₀ xT).det * ((eynardMehtaKernel M x₀ xT).submatrix pts pts).det := by
  let Ω := Fin (T - 1) × X
  let C : R →+* MvPolynomial Ω R := MvPolynomial.C
  let Mpoly : Fin T → Matrix X X (MvPolynomial Ω R) := fun m ↦ (M m).map C
  have hWpoly : IsUnit (boundaryMatrix Mpoly x₀ xT).det := by
    rw [← boundaryMatrix_map C M x₀ xT, det_map_eq]; exact hW.map C
  have hcoeff := congrArg (fun p : MvPolynomial Ω R ↦
    p.coeff (indicatorFinsupp (Finset.univ.image pts)))
    (generatingFunction_eq_det_mul_det_one_add Mpoly x₀ xT (fun p : Ω ↦ MvPolynomial.X p) hT hWpoly)
  rw [MvPolynomial.coeff_sum, ← boundaryMatrix_map C M x₀ xT, det_map_eq,
    ← eynardMehtaKernel_map C M x₀ xT hW, MvPolynomial.coeff_C_mul,
    coeff_det_one_add_map_mul_diagonal_X (eynardMehtaKernel M x₀ xT) pts hpts] at hcoeff
  rw [← hcoeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← configWeight_map C M x₀ xT S, MvPolynomial.coeff_C_mul]
  let fS : Fin (T - 1) × Fin N → Ω := fun q ↦ (q.1, S q.1 q.2)
  have hfS_inj : Function.Injective fS := by
    rintro ⟨m₁, r₁⟩ ⟨m₂, r₂⟩ h; obtain rfl : m₁ = m₂ := congrArg Prod.fst h
    exact Prod.ext rfl ((S m₁).injective (congrArg Prod.snd h))
  rw [show (∏ m : Fin (T - 1), ∏ r : Fin N, (1 + MvPolynomial.X (m, S m r) : MvPolynomial Ω R)) =
      ∏ p ∈ Finset.univ.image fS, (1 + MvPolynomial.X p) by
    rw [Finset.prod_image (fun _ _ _ _ h ↦ hfS_inj h), Fintype.prod_prod_type],
    coeff_prod_one_add_X]
  have hsub_iff : Finset.univ.image pts ⊆ Finset.univ.image fS ↔
      ∀ i : Fin k, pointMemConfig (pts i) S := by
    simp only [Finset.subset_iff, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, pointMemConfig_iff, fS]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · obtain ⟨⟨m, r⟩, hmr⟩ := h i
      obtain rfl : m = (pts i).1 := congrArg Prod.fst hmr
      exact ⟨r, congrArg Prod.snd hmr⟩
    · obtain ⟨r, hr⟩ := h i; exact ⟨((pts i).1, r), Prod.ext rfl hr⟩
  split_ifs with h1 h2 h3
  · exact (mul_one _).symm
  · exact (h2 (hsub_iff.mpr h1)).elim
  · exact (h1 (hsub_iff.mp h3)).elim
  · exact (mul_zero _).symm

/-- **Discrete Eynard–Mehta correlation theorem (field division form).** Over a field `K`, for
`1 ≤ T` with `(boundaryMatrix M x₀ xT).det ≠ 0`, the multi-point correlation probability at any
injective tuple of interior space-time points `pts : Fin k → Fin (T - 1) × X` equals the
principal minor determinant `((eynardMehtaKernel M x₀ xT).submatrix pts pts).det`. -/
theorem eynardMehta_correlation {X K : Type*} [Fintype X] [LinearOrder X] [Field K] {T N k : ℕ}
    (M : Fin T → Matrix X X K) (x₀ xT : Fin N → X) (hT : 1 ≤ T)
    (hW : (boundaryMatrix M x₀ xT).det ≠ 0) (pts : Fin k → Fin (T - 1) × X)
    (hpts : Function.Injective pts) :
    (∑ S ∈ Finset.univ.filter (fun S : Fin (T - 1) → (Fin N ↪o X) ↦
          ∀ i : Fin k, pointMemConfig (pts i) S), configWeight M x₀ xT S) /
        (boundaryMatrix M x₀ xT).det =
      ((eynardMehtaKernel M x₀ xT).submatrix pts pts).det := by
  rw [div_eq_iff hW, mul_comm]
  exact sum_configWeight_mem_eq_det_mul_det_kernel M x₀ xT hT hW.isUnit pts hpts

end CorrelationFormula

/-! ### Concrete non-vacuous witness (`T = 3`, `N = 2`, `X = Fin 3`) -/

section Witness

/-- Non-vacuous `T = 3`, `N = 2`, `X = Fin 3` witness over `ℚ`: for two non-intersecting random
walkers with unit stay/up-step transitions from `(0, 1)` to `(1, 2)` over `3` time steps, the
boundary determinant and partition function equal `6`, and the two-time correlation for visiting
state `0` at slice `1` and state `1` at slice `2` equals `1 / 2`. -/
theorem eynardMehta_witness_fin_three :
    let M : Fin 3 → Matrix (Fin 3) (Fin 3) ℚ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j ∨ j.1 = i.1 + 1 then 1 else 0
    let x₀ : Fin 2 → Fin 3 := ![0, 1]
    let xT : Fin 2 → Fin 3 := ![1, 2]
    let pts : Fin 2 → Fin 2 × Fin 3 := ![(0, 0), (1, 1)]
    (boundaryMatrix M x₀ xT).det = 6 ∧
      (∑ S : Fin 2 → (Fin 2 ↪o Fin 3), configWeight M x₀ xT S) = 6 ∧
      ((eynardMehtaKernel M x₀ xT).submatrix pts pts).det = 1 / 2 ∧
      (∑ S ∈ Finset.univ.filter (fun S : Fin 2 → (Fin 2 ↪o Fin 3) ↦
            ∀ i : Fin 2, pointMemConfig (pts i) S), configWeight M x₀ xT S) /
          (boundaryMatrix M x₀ xT).det = 1 / 2 := by
  intro M x₀ xT pts
  let step : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of fun i j ↦ if i = j ∨ j.1 = i.1 + 1 then 1 else 0
  have htp1 : transitionProd M 0 1 = step := transitionProd_succ_self M (by decide)
  have htp2 : transitionProd M 0 2 = step * step := by
    rw [transitionProd_succ_right M (by decide) (by decide), htp1]
  have htp3 : transitionProd M 0 3 = step * step * step := by
    rw [transitionProd_succ_right M (by decide) (by decide), htp2]
  have htp12 : transitionProd M 1 2 = step := transitionProd_succ_self M (by decide)
  have htp13 : transitionProd M 1 3 = step * step := by
    rw [transitionProd_succ_right M (by decide) (by decide), htp12]
  have htp23 : transitionProd M 2 3 = step := transitionProd_succ_self M (by decide)
  have hstep2 (i j : Fin 3) : (step * step) i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 2 else if i.1 ≤ j.1 then 1 else 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> norm_num [step]
  have hstep3 (i j : Fin 3) : (step * step * step) i j =
      if (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) then 3
      else if i = j then 1 else 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]; simp_rw [hstep2]
    fin_cases i <;> fin_cases j <;> norm_num [step]
  have hW_entry : boundaryMatrix M x₀ xT =
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (1 : ℚ) else 3 := by
    ext i j; rw [boundaryMatrix_apply, htp3, hstep3]
    fin_cases i <;> fin_cases j <;> norm_num [x₀, xT]
  have hdetW : (boundaryMatrix M x₀ xT).det = 6 := by
    rw [hW_entry, Matrix.det_fin_two]; norm_num
  have hW_ne : (boundaryMatrix M x₀ xT).det ≠ 0 := by rw [hdetW]; norm_num
  let Winv : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℚ) else if i = 0 then -1 / 2 else -1 / 6
  have hW_inv : (boundaryMatrix M x₀ xT)⁻¹ = Winv := Matrix.inv_eq_right_inv <| by
    rw [hW_entry]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [Winv]
  have hdetK : ((eynardMehtaKernel M x₀ xT).submatrix pts pts).det = 1 / 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, pts, Matrix.cons_val_zero, Matrix.cons_val_one,
      eynardMehtaKernel_apply, hW_inv, Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd,
      htp1, htp2, htp12, htp13, htp23, Fin.sum_univ_two, hstep2]
    norm_num [Winv, step, x₀, xT]
  have hpts_inj : Function.Injective pts := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [pts]
  exact ⟨hdetW, (sum_configWeight_eq_det_boundaryMatrix M x₀ xT (by decide)).trans hdetW, hdetK,
    (eynardMehta_correlation M x₀ xT (by decide) hW_ne pts hpts_inj).trans hdetK⟩

end Witness

end PaperLib.EynardMehta
