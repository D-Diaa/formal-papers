/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.LoopedGraph.Basic
public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Chromatic Symmetric Functions and Elementary-Basis Positivity

This module defines Stanley's chromatic symmetric function $X_G(\mathbf{x})$ for finite simple
graphs and finite looped graphs as an element of `TauCeti.SymmetricFunction R`, together with
elementary-basis coordinates `TauCeti.SymmetricFunction.esymmCoeff` and elementary-basis
positivity (`TauCeti.SymmetricFunction.IsEPositive`, `SimpleGraph.IsEPositive`).

## Main declarations

- `TauCeti.SymmetricFunction.esymmCoeff`, `TauCeti.SymmetricFunction.IsEPositive`: elementary-basis
  coordinates and $e$-positivity in `TauCeti.SymmetricFunction R`, including the polynomial-ring
  criterion `TauCeti.SymmetricFunction.isEPositive_iff_esymmAlgEquiv_symm_coeff_nonneg`, the
  Laurent-positivity criteria
  `TauCeti.SymmetricFunction.isEPositive_of_esymm_laurent_nonneg` and
  `TauCeti.SymmetricFunction.isEPositive_of_specialization_eq_esymm_laurent`.
- `SimpleGraph.chromaticSymmetricPoly`, `SimpleGraph.chromaticSymmetricHomog`,
  `SimpleGraph.chromaticSymmetric`, `SimpleGraph.IsEPositive`: chromatic symmetric polynomials in
  $d$ variables, their stable homogeneous chromatic symmetric functions of degree $|V|$,
  isomorphism invariance, evaluation on $\bot$ and $\top$, and $e$-positivity of simple graphs.
- `LoopedGraph.Coloring`, `LoopedGraph.chromaticSymmetricPoly`,
  `LoopedGraph.chromaticSymmetricHomog`, `LoopedGraph.chromaticSymmetric`: chromatic symmetric
  functions of finite looped graphs, vanishing whenever a self-loop is present and coinciding with
  `SimpleGraph.chromaticSymmetric` on loopless graphs.
- Non-vacuity and separation witnesses: `SimpleGraph.isEPositive_completeGraph_fin_two` ($K_2$ has
  $X_{K_2} = 2 e_2$, which is $e$-positive) and
  `SimpleGraph.not_isEPositive_starGraph_fin_four` (the claw $K_{1, 3}$ is not $e$-positive).
-/

public section

open MvPolynomial DirectSum Finset

/-! ### 1. Elementary-Basis Coordinates and `e`-Positivity -/

namespace TauCeti.SymmetricFunction

section EsymmPositivity

variable {R : Type*} [CommRing R]

/-- The coefficient of $e_\mu$ in the elementary-basis expansion of a symmetric function
$f \in \Lambda_R$. -/
noncomputable def esymmCoeff {n : ℕ} (μ : n.Partition) (f : SymmetricFunction R) : R :=
  (TauCeti.stableEsymmBasis R n).repr (f n) μ

/-- Definitional expansion of `esymmCoeff`. -/
theorem esymmCoeff_def {n : ℕ} (μ : n.Partition) (f : SymmetricFunction R) :
    esymmCoeff μ f = (TauCeti.stableEsymmBasis R n).repr (f n) μ := (rfl)

@[simp]
theorem esymmCoeff_zero {n : ℕ} (μ : n.Partition) :
    esymmCoeff (R := R) μ 0 = 0 := by
  simp [esymmCoeff_def]

@[simp]
theorem esymmCoeff_add {n : ℕ} (μ : n.Partition) (f g : SymmetricFunction R) :
    esymmCoeff μ (f + g) = esymmCoeff μ f + esymmCoeff μ g := by
  simp [esymmCoeff_def]

@[simp]
theorem esymmCoeff_smul {n : ℕ} (μ : n.Partition) (c : R) (f : SymmetricFunction R) :
    esymmCoeff μ (c • f) = c * esymmCoeff μ f := by
  rw [esymmCoeff_def, esymmCoeff_def, DirectSum.smul_apply, map_smul, Finsupp.smul_apply,
    smul_eq_mul]

@[simp]
theorem esymmCoeff_of_stableEsymmPart {n m : ℕ} (μ : n.Partition) (ν : m.Partition) :
    esymmCoeff (R := R) μ (DirectSum.of _ m (TauCeti.stableEsymmPart R ν)) =
      if h : m = n then if h ▸ ν = μ then 1 else 0 else 0 := by
  rw [esymmCoeff_def]
  split_ifs with h hν
  · subst h; subst hν
    rw [DirectSum.of_eq_same, TauCeti.stableEsymmBasis_repr_stableEsymmPart, Finsupp.single_eq_same]
  · subst h
    rw [DirectSum.of_eq_same, TauCeti.stableEsymmBasis_repr_stableEsymmPart,
      Finsupp.single_eq_of_ne (Ne.symm hν)]
  · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero, Finsupp.zero_apply]

/-- A symmetric function $f \in \Lambda_R$ over an ordered commutative ring $R$ is
**$e$-positive** if every elementary-basis coefficient $[e_\mu] f$ satisfies $0 \le [e_\mu] f$. -/
def IsEPositive [Preorder R] (f : SymmetricFunction R) : Prop :=
  ∀ ⦃n : ℕ⦄ (μ : n.Partition), 0 ≤ esymmCoeff μ f

/-- Definitional expansion of `IsEPositive`. -/
theorem isEPositive_def [Preorder R] (f : SymmetricFunction R) :
    IsEPositive f = ∀ ⦃n : ℕ⦄ (μ : n.Partition), 0 ≤ esymmCoeff μ f := (rfl)

@[simp, grind =]
theorem isEPositive_iff [Preorder R] {f : SymmetricFunction R} :
    IsEPositive f ↔ ∀ ⦃n : ℕ⦄ (μ : n.Partition), 0 ≤ esymmCoeff μ f := Iff.rfl

theorem IsEPositive.zero [Preorder R] : IsEPositive (0 : SymmetricFunction R) :=
  fun _ _ ↦ by simp

section OrderedRing

variable [PartialOrder R] [IsOrderedRing R]

theorem IsEPositive.add {f g : SymmetricFunction R} (hf : IsEPositive f) (hg : IsEPositive g) :
    IsEPositive (f + g) := fun _ μ ↦ by
  rw [esymmCoeff_add]; exact add_nonneg (hf μ) (hg μ)

theorem IsEPositive.smul_of_nonneg {c : R} (hc : 0 ≤ c) {f : SymmetricFunction R}
    (hf : IsEPositive f) : IsEPositive (c • f) := fun _ μ ↦ by
  rw [esymmCoeff_smul]; exact mul_nonneg hc (hf μ)

theorem IsEPositive.sum {ι : Type*} (s : Finset ι) {f : ι → SymmetricFunction R}
    (hf : ∀ i ∈ s, IsEPositive (f i)) : IsEPositive (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def expParts (s : ℕ →₀ ℕ) : Multiset ℕ :=
  s.sum fun r c ↦ Multiset.replicate c (r + 1)

private def expToPartition (s : ℕ →₀ ℕ) : Σ n : ℕ, n.Partition :=
  ⟨(expParts s).sum, ⟨expParts s, fun {k} hk ↦ by
    rw [expParts, Finsupp.sum, Multiset.mem_sum] at hk
    obtain ⟨r, _, hkr⟩ := hk
    obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hkr
    exact Nat.succ_pos r, rfl⟩⟩

private theorem count_expParts (s : ℕ →₀ ℕ) (r : ℕ) :
    (expParts s).count (r + 1) = s r := by
  classical
  rw [expParts, Finsupp.sum]
  have hsum : ∀ (F : Finset ℕ),
      (∑ i ∈ F, Multiset.replicate (s i) (i + 1)).count (r + 1) = if r ∈ F then s r else 0 := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | insert a F ha ih =>
      rw [Finset.sum_insert ha, Multiset.count_add, Multiset.count_replicate, ih]
      by_cases hra : r = a
      · subst hra; simp [ha]
      · simp [hra, Ne.symm hra]
  rw [hsum]
  by_cases hr : r ∈ s.support
  · simp [hr]
  · simp [hr, Finsupp.notMem_support_iff.mp hr]

private theorem expParts_injective : Function.Injective expParts := by
  intro s₁ s₂ h
  ext r
  rw [← count_expParts s₁ r, ← count_expParts s₂ r, h]

private theorem expToPartition_injective : Function.Injective expToPartition := by
  intro s₁ s₂ h
  apply expParts_injective
  have hparts : ∀ (p q : Σ n : ℕ, n.Partition), p = q → p.2.parts = q.2.parts := by
    rintro p _ rfl; rfl
  exact hparts _ _ h

omit [PartialOrder R] [IsOrderedRing R] in
private theorem esymmAlgHom_monomial_eq (s : ℕ →₀ ℕ) (c : R) :
    esymmAlgHom R (monomial s c) =
      c • DirectSum.of _ (expToPartition s).1 (TauCeti.stableEsymmPart R (expToPartition s).2) := by
  rw [TauCeti.SymmetricFunction.of_stableEsymmPart, monomial_eq, map_mul, map_finsuppProd,
    Algebra.smul_def]
  have hC : esymmAlgHom R (C c) = algebraMap R (SymmetricFunction R) c :=
    (esymmAlgHom R).commutes c
  rw [hC]
  congr 1
  have hmap : (s.prod fun a b ↦ esymmAlgHom R (X a ^ b)) =
      s.prod fun r k ↦ (DirectSum.of _ (r + 1) (TauCeti.stableEsymm R (r + 1))) ^ k := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    dsimp only
    rw [map_pow, esymmAlgHom_X]
  rw [hmap]
  change (s.prod fun r k ↦ (DirectSum.of _ (r + 1) (TauCeti.stableEsymm R (r + 1))) ^ k) =
    ((expParts s).map fun k ↦ DirectSum.of _ k (TauCeti.stableEsymm R k)).prod
  rw [expParts, Finsupp.prod, Finsupp.sum]
  induction s.support using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add,
      Multiset.map_replicate, Multiset.prod_replicate, ih]

omit [PartialOrder R] [IsOrderedRing R] in
private theorem esymmCoeff_esymmAlgHom (p : MvPolynomial ℕ R) (s : ℕ →₀ ℕ) :
    esymmCoeff (expToPartition s).2 (esymmAlgHom R p) = p.coeff s := by
  induction p using MvPolynomial.induction_on' with
  | monomial t c =>
    rw [esymmAlgHom_monomial_eq, esymmCoeff_smul, esymmCoeff_of_stableEsymmPart, coeff_monomial]
    by_cases hst : t = s
    · subst hst; simp
    · have hne : expToPartition t ≠ expToPartition s := fun h ↦ hst (expToPartition_injective h)
      have hite : (if h : (expToPartition t).1 = (expToPartition s).1 then
          if h ▸ (expToPartition t).2 = (expToPartition s).2 then (1 : R) else 0 else 0) = 0 := by
        split_ifs with h1 h2
        · exfalso; apply hne
          refine Sigma.ext h1 ?_
          have hheq : ∀ {a b : ℕ} (ha : a = b) (x : a.Partition) (y : b.Partition),
              ha ▸ x = y → HEq x y := by
            rintro a _ rfl x y hxy; exact heq_of_eq hxy
          exact hheq h1 _ _ h2
        · rfl
        · rfl
      rw [hite, mul_zero, ite_eq_right fun h ↦ absurd h hst]
  | add p q hp hq =>
    rw [map_add, esymmCoeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]

private noncomputable def partitionToExp {n : ℕ} (μ : n.Partition) : ℕ →₀ ℕ :=
  Finsupp.onFinset (μ.parts.toFinset.image (· - 1)) (fun r ↦ μ.parts.count (r + 1)) fun r hr ↦
    Finset.mem_image.mpr ⟨r + 1,
      Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hr)), by omega⟩

private theorem expToPartition_partitionToExp {n : ℕ} (μ : n.Partition) :
    expToPartition (partitionToExp μ) = ⟨n, μ⟩ := by
  have hparts : expParts (partitionToExp μ) = μ.parts := by
    ext k
    rcases k with _ | r
    · have h0 : (0 : ℕ) ∉ μ.parts := fun h ↦ Nat.lt_irrefl 0 (μ.parts_pos h)
      have h0' : (0 : ℕ) ∉ expParts (partitionToExp μ) := by
        rw [expParts, Finsupp.sum, Multiset.mem_sum]
        rintro ⟨a, _, ha⟩
        exact Nat.succ_ne_zero a (Multiset.mem_replicate.mp ha).2.symm
      rw [Multiset.count_eq_zero.mpr h0', Multiset.count_eq_zero.mpr h0]
    · rw [count_expParts, partitionToExp, Finsupp.onFinset_apply]
  have hsum : (expParts (partitionToExp μ)).sum = n := by rw [hparts, μ.parts_sum]
  refine Sigma.ext hsum ?_
  have hpart_eq : ∀ (m : ℕ) (ν : m.Partition) (hm : m = n),
      ν.parts = μ.parts → HEq ν μ := by
    rintro m ν rfl hp; exact heq_of_eq (Nat.Partition.ext hp)
  exact hpart_eq _ _ hsum hparts

omit [PartialOrder R] [IsOrderedRing R] in
private theorem esymmCoeff_congr_sigma {p q : Σ n : ℕ, n.Partition} (h : p = q)
    (f : SymmetricFunction R) : esymmCoeff p.2 f = esymmCoeff q.2 f := by
  cases h; rfl

omit [IsOrderedRing R] in
/-- A symmetric function $f \in \Lambda_R$ is $e$-positive if and only if its polynomial
representative in $R[e_1, e_2, \dots]$ via `TauCeti.SymmetricFunction.esymmAlgEquiv` has
nonnegative coefficients on every monomial. -/
theorem isEPositive_iff_esymmAlgEquiv_symm_coeff_nonneg (f : SymmetricFunction R) :
    IsEPositive f ↔ ∀ s : ℕ →₀ ℕ, 0 ≤ ((esymmAlgEquiv R).symm f).coeff s := by
  constructor
  · intro hf s
    have hcoeff := esymmCoeff_esymmAlgHom ((esymmAlgEquiv R).symm f) s
    rw [← esymmAlgEquiv_apply, AlgEquiv.apply_symm_apply] at hcoeff
    rw [← hcoeff]
    exact hf (expToPartition s).2
  · intro hp n μ
    have hexp := expToPartition_partitionToExp μ
    have hcoeff := esymmCoeff_esymmAlgHom ((esymmAlgEquiv R).symm f) (partitionToExp μ)
    rw [← esymmAlgEquiv_apply, AlgEquiv.apply_symm_apply] at hcoeff
    have hcast := esymmCoeff_congr_sigma hexp f
    rw [← hcast, hcoeff]
    exact hp (partitionToExp μ)

/-- Every elementary-basis product $e_\mu$ is $e$-positive. -/
theorem isEPositive_of_stableEsymmPart {n : ℕ} (μ : n.Partition) :
    IsEPositive (DirectSum.of _ n (TauCeti.stableEsymmPart R μ) : SymmetricFunction R) := by
  intro m ν
  rw [esymmCoeff_of_stableEsymmPart]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact le_rfl

/-- Every elementary generator $e_n$ is $e$-positive. -/
theorem isEPositive_of_stableEsymm (n : ℕ) :
    IsEPositive (DirectSum.of _ n (TauCeti.stableEsymm R n) : SymmetricFunction R) := by
  rcases n with _ | n
  · rw [TauCeti.stableEsymm_zero, ← TauCeti.stableEsymmPart_zero (Nat.Partition.ones 0)]
    exact isEPositive_of_stableEsymmPart (Nat.Partition.ones 0)
  · rw [← TauCeti.stableEsymmPart_indiscrete (Nat.succ_ne_zero n)]
    exact isEPositive_of_stableEsymmPart (Nat.Partition.indiscrete (n + 1))

/-- Product of two $e$-positive symmetric functions is $e$-positive. -/
theorem IsEPositive.mul {f g : SymmetricFunction R} (hf : IsEPositive f) (hg : IsEPositive g) :
    IsEPositive (f * g) := by
  rw [isEPositive_iff_esymmAlgEquiv_symm_coeff_nonneg] at hf hg ⊢
  rw [map_mul]
  intro s
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hf x.1) (hg x.2)

omit [IsOrderedRing R] in
/-- **Laurent-polynomial $e$-positivity criterion in infinitely many variables**: if a symmetric
function $f \in \Lambda_R$ satisfies $m \cdot \Phi_e^{-1}(f) = q$ in $R[e_1, e_2, \dots]$ for a
monomial $m = \prod_r e_{r+1}^{d_r}$ and a polynomial $q \in R[e_1, e_2, \dots]$ with nonnegative
coefficients, then $f$ is $e$-positive. -/
theorem isEPositive_of_monomial_mul_eq_nonneg {f : SymmetricFunction R} (d : ℕ →₀ ℕ)
    {q : MvPolynomial ℕ R} (hq : ∀ s : ℕ →₀ ℕ, 0 ≤ q.coeff s)
    (heq : monomial d (1 : R) * (esymmAlgEquiv R).symm f = q) :
    IsEPositive f := by
  rw [isEPositive_iff_esymmAlgEquiv_symm_coeff_nonneg]
  intro s
  have hc := congrArg (fun p : MvPolynomial ℕ R ↦ p.coeff (d + s)) heq
  rw [MvPolynomial.coeff_monomial_mul', ite_eq_left (le_self_add : d ≤ d + s), one_mul,
    add_tsub_cancel_left] at hc
  rw [hc]
  exact hq (d + s)

omit [IsOrderedRing R] in
/-- **Laurent-polynomial $e$-positivity criterion over the fraction field**: for an ordered integral
domain $R$, if $f \in \Lambda_R$ maps into `FractionRing (MvPolynomial ℕ R)` as a quotient
$q / m$ with $m$ a monomial and $q$ having nonnegative coefficients, then $f$ is $e$-positive. -/
theorem isEPositive_of_esymm_laurent_nonneg [IsDomain R] {f : SymmetricFunction R} (d : ℕ →₀ ℕ)
    {q : MvPolynomial ℕ R} (hq : ∀ s : ℕ →₀ ℕ, 0 ≤ q.coeff s)
    (heq : algebraMap (MvPolynomial ℕ R) (FractionRing (MvPolynomial ℕ R))
        ((esymmAlgEquiv R).symm f) =
      algebraMap (MvPolynomial ℕ R) (FractionRing (MvPolynomial ℕ R)) q /
        algebraMap (MvPolynomial ℕ R) (FractionRing (MvPolynomial ℕ R)) (monomial d (1 : R))) :
    IsEPositive f := by
  have hm_ne : (monomial d (1 : R) : MvPolynomial ℕ R) ≠ 0 := by
    simp [MvPolynomial.monomial_eq_zero]
  have hm_ne' : algebraMap (MvPolynomial ℕ R) (FractionRing (MvPolynomial ℕ R))
      (monomial d (1 : R)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hm_ne
  have hmul : algebraMap (MvPolynomial ℕ R) (FractionRing (MvPolynomial ℕ R))
      (monomial d (1 : R) * (esymmAlgEquiv R).symm f) =
      algebraMap (MvPolynomial ℕ R) (FractionRing (MvPolynomial ℕ R)) q := by
    rw [map_mul, heq, mul_div_cancel₀ _ hm_ne']
  exact isEPositive_of_monomial_mul_eq_nonneg d hq (IsFractionRing.injective _ _ hmul)

omit [IsOrderedRing R] in
/-- **Finite-alphabet Laurent $e$-positivity criterion**: for a homogeneous symmetric function
$f \in \Lambda_R^n$ over an ordered commutative ring $R$, if for some $N \ge n$ the specialization
$f(x_1, \dots, x_N)$ satisfies $m(e_1, \dots, e_N) \cdot f(x_1, \dots, x_N) = q(e_1, \dots, e_N)$
for a monomial $m$ and a polynomial $q \in R[e_1, \dots, e_N]$ with nonnegative coefficients, then
$f$ is $e$-positive in infinitely many variables. -/
theorem isEPositive_of_specialization_eq_esymm_laurent {n N : ℕ} (hN : n ≤ N)
    (f : TauCeti.stableSymmetricSubmodule R n) (d : Fin N →₀ ℕ) {q : MvPolynomial (Fin N) R}
    (hq : ∀ s : Fin N →₀ ℕ, 0 ≤ q.coeff s)
    (heq : aeval (fun i : Fin N ↦ esymm (Fin N) R (i.1 + 1)) (monomial d (1 : R)) *
        specialization R N (DirectSum.of _ n f) =
      aeval (fun i : Fin N ↦ esymm (Fin N) R (i.1 + 1)) q) :
    IsEPositive (DirectSum.of _ n f : SymmetricFunction R) := by
  have hmem : specialization R N (DirectSum.of _ n f) ∈
      MvPolynomial.symmetricSubalgebra (Fin N) R := by
    rw [specialization_of]
    exact (TauCeti.mem_symmetricHomogeneousSubmodule.mp
      (TauCeti.stableSymmetricProj R n N f).2).1
  have hfin_pos : ∀ s : Fin N →₀ ℕ,
      0 ≤ ((MvPolynomial.esymmAlgEquiv (Fin N) R (Fintype.card_fin N)).symm
        ⟨specialization R N (DirectSum.of _ n f), hmem⟩).coeff s := by
    let g : MvPolynomial (Fin N) R :=
      (MvPolynomial.esymmAlgEquiv (Fin N) R (Fintype.card_fin N)).symm
        ⟨specialization R N (DirectSum.of _ n f), hmem⟩
    have hg_eq : monomial d (1 : R) * g = q := by
      apply (MvPolynomial.esymmAlgEquiv (Fin N) R (Fintype.card_fin N)).injective
      apply Subtype.ext
      rw [map_mul, Subalgebra.coe_mul, AlgEquiv.apply_symm_apply,
        MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgEquiv_apply,
        MvPolynomial.esymmAlgHom_apply, MvPolynomial.esymmAlgHom_apply]
      exact heq
    intro s
    have hc := congrArg (fun p : MvPolynomial (Fin N) R ↦ p.coeff (d + s)) hg_eq
    rw [MvPolynomial.coeff_monomial_mul', ite_eq_left (le_self_add : d ≤ d + s), one_mul,
      add_tsub_cancel_left] at hc
    rw [hc]
    exact hq (d + s)
  let eFin (μ : n.Partition) : Fin N →₀ ℕ :=
    Finsupp.onFinset (Finset.univ : Finset (Fin N)) (fun i : Fin N ↦ μ.parts.count (i.1 + 1))
      (fun _ _ ↦ Finset.mem_univ _)
  have hrepr : (DirectSum.of _ n f : SymmetricFunction R) =
      ∑ μ : n.Partition, esymmCoeff μ (DirectSum.of _ n f) •
        DirectSum.of _ n (TauCeti.stableEsymmPart R μ) := by
    have hf := ((TauCeti.stableEsymmBasis R n).sum_repr f).symm
    conv_lhs => rw [hf]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hsmul : DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule R m) n
        (((TauCeti.stableEsymmBasis R n).repr f) μ • (TauCeti.stableEsymmBasis R n) μ) =
        (((TauCeti.stableEsymmBasis R n).repr f) μ) •
          DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule R m) n
            ((TauCeti.stableEsymmBasis R n) μ) :=
      map_smul (DirectSum.lof R ℕ (fun m ↦ TauCeti.stableSymmetricSubmodule R m) n) _ _
    rw [hsmul, TauCeti.stableEsymmBasis_apply, esymmCoeff_def, DirectSum.of_eq_same]
  have hspec : specialization R N (DirectSum.of _ n f) =
      aeval (fun i : Fin N ↦ esymm (Fin N) R (i.1 + 1))
        (∑ μ : n.Partition, monomial (eFin μ) (esymmCoeff μ (DirectSum.of _ n f))) := by
    conv_lhs => rw [hrepr]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [map_smul, specialization_of, TauCeti.coe_stableSymmetricProj_stableEsymmPart,
      aeval_monomial, Algebra.smul_def, MvPolynomial.esymmPart]
    congr 1
    change (μ.parts.map fun k ↦ esymm (Fin N) R k).prod =
      (eFin μ).prod fun i k ↦ esymm (Fin N) R (i.1 + 1) ^ k
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have hparts_eq : μ.parts =
        ∑ i : Fin N, Multiset.replicate (μ.parts.count (i.1 + 1)) (i.1 + 1) := by
      ext k
      classical
      rw [Multiset.count_sum']
      rcases k with _ | r
      · have h0 : (0 : ℕ) ∉ μ.parts := fun h ↦ Nat.lt_irrefl 0 (μ.parts_pos h)
        rw [Multiset.count_eq_zero.mpr h0, Finset.sum_eq_zero]
        intro i _
        rw [Multiset.count_replicate, ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero i.1))]
      · by_cases hr : r < N
        · rw [Finset.sum_eq_single ⟨r, hr⟩]
          · simp
          · intro j _ hj
            rw [Multiset.count_replicate, ite_eq_right]
            intro heq'
            have hval : j.1 = r := by omega
            exact hj (Fin.ext hval)
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hnot : r + 1 ∉ μ.parts := fun hmem' ↦ by
            have hle := Multiset.le_sum_of_mem hmem'
            have hsum := μ.parts_sum
            omega
          rw [Multiset.count_eq_zero.mpr hnot, Finset.sum_eq_zero]
          intro i _
          rw [Multiset.count_replicate, ite_eq_right]
          intro heq'; omega
    conv_lhs => rw [hparts_eq]
    have hprod_sum : ∀ (S : Finset (Fin N)),
        ((∑ i ∈ S, Multiset.replicate (μ.parts.count (i.1 + 1)) (i.1 + 1)).map
          fun k ↦ esymm (Fin N) R k).prod =
        ∏ i ∈ S, esymm (Fin N) R (i.1 + 1) ^ (eFin μ i) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add,
          Multiset.map_replicate, Multiset.prod_replicate, Finset.prod_insert ha, ih]
        simp [eFin]
    exact hprod_sum Finset.univ
  have hspec' :
      ((MvPolynomial.esymmAlgEquiv (Fin N) R (Fintype.card_fin N)).symm
        ⟨specialization R N (DirectSum.of _ n f), hmem⟩) =
      ∑ μ : n.Partition, monomial (eFin μ) (esymmCoeff μ (DirectSum.of _ n f)) := by
    apply (MvPolynomial.esymmAlgEquiv (Fin N) R (Fintype.card_fin N)).injective
    apply Subtype.ext
    rw [AlgEquiv.apply_symm_apply, MvPolynomial.esymmAlgEquiv_apply,
      MvPolynomial.esymmAlgHom_apply]
    exact hspec
  have heFin_inj : Function.Injective eFin := by
    intro μ₁ μ₂ h
    ext k
    rcases k with _ | r
    · have h0₁ : (0 : ℕ) ∉ μ₁.parts := fun h' ↦ Nat.lt_irrefl 0 (μ₁.parts_pos h')
      have h0₂ : (0 : ℕ) ∉ μ₂.parts := fun h' ↦ Nat.lt_irrefl 0 (μ₂.parts_pos h')
      rw [Multiset.count_eq_zero.mpr h0₁, Multiset.count_eq_zero.mpr h0₂]
    · by_cases hr : r < N
      · have := DFunLike.congr_fun h ⟨r, hr⟩
        simpa [eFin] using this
      · have h1 : r + 1 ∉ μ₁.parts := fun hm ↦ by
          have := Multiset.le_sum_of_mem hm; have := μ₁.parts_sum; omega
        have h2 : r + 1 ∉ μ₂.parts := fun hm ↦ by
          have := Multiset.le_sum_of_mem hm; have := μ₂.parts_sum; omega
        rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]
  intro m μ
  by_cases hmn : m = n
  · subst hmn
    have hcoeff_pos := hfin_pos (eFin μ)
    rw [hspec', MvPolynomial.coeff_sum] at hcoeff_pos
    rw [Finset.sum_eq_single μ] at hcoeff_pos
    · simpa [MvPolynomial.coeff_monomial] using hcoeff_pos
    · intro ν _ hν
      rw [MvPolynomial.coeff_monomial, ite_eq_right fun h ↦ hν (heFin_inj h)]
    · intro h; exact (h (Finset.mem_univ μ)).elim
  · rw [esymmCoeff_def, DirectSum.of_eq_of_ne _ _ _ hmn, map_zero, Finsupp.zero_apply]

end OrderedRing

end EsymmPositivity

end TauCeti.SymmetricFunction

/-! ### 2. Chromatic Symmetric Functions of Finite Simple Graphs -/

namespace SimpleGraph

section ChromaticSymmetric

variable {V W : Type*}

/-- The chromatic symmetric polynomial of a finite simple graph `G` in `d` variables over `R`:
$$X_G(x_0, \dots, x_{d-1}) = \sum_{\kappa : G \to_{\mathrm{col}} \mathrm{Fin}\, d}
\prod_{v \in V} x_{\kappa(v)}.$$ -/
noncomputable def chromaticSymmetricPoly [Fintype V] (R : Type*) [CommSemiring R] (d : ℕ)
    (G : SimpleGraph V) : MvPolynomial (Fin d) R :=
  ∑ κ : G.Coloring (Fin d), ∏ v : V, X (κ v)

/-- Definitional expansion of `SimpleGraph.chromaticSymmetricPoly`. -/
theorem chromaticSymmetricPoly_def [Fintype V] (R : Type*) [CommSemiring R] (d : ℕ)
    (G : SimpleGraph V) :
    G.chromaticSymmetricPoly R d = ∑ κ : G.Coloring (Fin d), ∏ v : V, X (κ v) := (rfl)

/-- `chromaticSymmetricPoly` is a symmetric polynomial in `Fin d`. -/
theorem isSymmetric_chromaticSymmetricPoly [Fintype V] {R : Type*} [CommSemiring R] (d : ℕ)
    (G : SimpleGraph V) : (G.chromaticSymmetricPoly R d).IsSymmetric := by
  intro σ
  rw [chromaticSymmetricPoly_def, map_sum]
  refine Fintype.sum_equiv (G.recolorOfEquiv σ) _ _ fun κ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  simp

/-- `chromaticSymmetricPoly` is homogeneous of degree `Fintype.card V`. -/
theorem isHomogeneous_chromaticSymmetricPoly [Fintype V] {R : Type*} [CommSemiring R] (d : ℕ)
    (G : SimpleGraph V) : (G.chromaticSymmetricPoly R d).IsHomogeneous (Fintype.card V) := by
  rw [chromaticSymmetricPoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun κ _ ↦ ?_
  have hprod : (∏ v : V, (X (κ v) : MvPolynomial (Fin d) R)).IsHomogeneous
      (∑ _v : V, 1) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ (fun v ↦ X (κ v)) (fun _ ↦ 1)
      fun v _ ↦ MvPolynomial.isHomogeneous_X R (κ v)
  simpa using hprod

/-- Specializing the last variable $x_d \mapsto 0$ turns $X_G(x_0, \dots, x_d)$ into
$X_G(x_0, \dots, x_{d-1})$. -/
theorem aeval_snoc_zero_chromaticSymmetricPoly [Fintype V] {R : Type*} [CommSemiring R] (d : ℕ)
    (G : SimpleGraph V) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)
      (G.chromaticSymmetricPoly R (d + 1)) = G.chromaticSymmetricPoly R d := by
  classical
  let snocX : Fin (d + 1) → MvPolynomial (Fin d) R :=
    Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0
  rw [chromaticSymmetricPoly_def, chromaticSymmetricPoly_def, map_sum]
  have hsplit : ∀ κ : G.Coloring (Fin (d + 1)),
      aeval snocX (∏ v : V, (X (κ v) : MvPolynomial (Fin (d + 1)) R)) =
        ∏ v : V, snocX (κ v) := fun κ ↦ by
    rw [map_prod]
    exact Finset.prod_congr rfl fun v _ ↦ aeval_X snocX (κ v)
  rw [Finset.sum_congr rfl fun κ _ ↦ hsplit κ]
  let S : Finset (G.Coloring (Fin (d + 1))) := Finset.univ.filter fun κ ↦ ∀ v : V, κ v ≠ Fin.last d
  have hS : (∑ κ : G.Coloring (Fin (d + 1)), ∏ v : V, snocX (κ v)) =
      ∑ κ ∈ S, ∏ v : V, snocX (κ v) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun κ _ hκ ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hκ
    push Not at hκ
    obtain ⟨v₀, hv₀⟩ := hκ
    exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [snocX, hv₀])
  rw [hS]
  symm
  refine Finset.sum_nbij
    (fun κ : G.Coloring (Fin d) ↦ G.recolorOfEmbedding ⟨Fin.castSucc, Fin.castSucc_injective d⟩ κ)
    ?_ ?_ ?_ ?_
  · intro κ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v ↦ Fin.castSucc_ne_last (κ v)⟩
  · intro κ₁ _ κ₂ _ h
    exact (G.recolorOfEmbedding ⟨Fin.castSucc, Fin.castSucc_injective d⟩).injective h
  · intro κ hκ
    have h : ∀ v : V, κ v ≠ Fin.last d := (Finset.mem_filter.mp hκ).2
    simp only [Finset.mem_coe, Set.mem_image, Finset.mem_univ, true_and]
    refine ⟨Coloring.mk (fun v ↦ (κ v).castPred (h v)) fun {u w} hadj heq ↦
      κ.valid hadj (by
        have := congrArg Fin.castSucc heq
        simpa [Fin.castSucc_castPred] using this), ?_⟩
    ext v
    exact congrArg Fin.val (Fin.castSucc_castPred (κ v) (h v))
  · intro κ _
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp [snocX]

/-- The degree-$|V|$ homogeneous chromatic symmetric function of a finite simple graph `G` in
`TauCeti.stableSymmetricSubmodule R (Fintype.card V)`. -/
noncomputable def chromaticSymmetricHomog [Fintype V] (R : Type*) [CommSemiring R]
    (G : SimpleGraph V) : TauCeti.stableSymmetricSubmodule R (Fintype.card V) :=
  ⟨fun d ↦ ⟨G.chromaticSymmetricPoly R d,
      TauCeti.mem_symmetricHomogeneousSubmodule.mpr
        ⟨G.isSymmetric_chromaticSymmetricPoly d, G.isHomogeneous_chromaticSymmetricPoly d⟩⟩,
    TauCeti.mem_stableSymmetricSubmodule.mpr fun d ↦
      G.aeval_snoc_zero_chromaticSymmetricPoly d⟩

/-- **Stanley's chromatic symmetric function** $X_G(\mathbf{x}) \in \Lambda_R$ of a finite simple
graph `G` over a commutative semiring `R`. -/
noncomputable def chromaticSymmetric [Fintype V] (R : Type*) [CommSemiring R]
    (G : SimpleGraph V) : TauCeti.SymmetricFunction R :=
  DirectSum.of _ (Fintype.card V) (G.chromaticSymmetricHomog R)

/-- Definitional expansion of `SimpleGraph.chromaticSymmetric`. -/
theorem chromaticSymmetric_def [Fintype V] (R : Type*) [CommSemiring R] (G : SimpleGraph V) :
    G.chromaticSymmetric R = DirectSum.of _ (Fintype.card V) (G.chromaticSymmetricHomog R) := (rfl)

section ChromaticSymmetricProps

variable {R : Type*} [CommSemiring R]

/-- Specializing `G.chromaticSymmetric R` to `d` variables yields `G.chromaticSymmetricPoly R d`. -/
@[simp, grind =]
theorem specialization_chromaticSymmetric [Fintype V] (d : ℕ) (G : SimpleGraph V) :
    TauCeti.SymmetricFunction.specialization R d (G.chromaticSymmetric R) =
      G.chromaticSymmetricPoly R d := by
  rw [chromaticSymmetric_def, TauCeti.SymmetricFunction.specialization_of, chromaticSymmetricHomog,
    TauCeti.stableSymmetricProj_mk]

/-- Isomorphic finite simple graphs have the same chromatic symmetric polynomial. -/
theorem Iso.chromaticSymmetricPoly_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (d : ℕ) :
    G.chromaticSymmetricPoly R d = H.chromaticSymmetricPoly R d := by
  rw [chromaticSymmetricPoly_def, chromaticSymmetricPoly_def]
  refine Fintype.sum_equiv
    { toFun := fun κ ↦ κ.comap e.symm.toHom
      invFun := fun κ ↦ κ.comap e.toHom
      left_inv := fun κ ↦ by ext v; simp
      right_inv := fun κ ↦ by ext w; simp } _ _ fun κ ↦ ?_
  refine Fintype.prod_equiv e.toEquiv _ _ fun v ↦ ?_
  simp

/-- Isomorphic finite simple graphs have the same chromatic symmetric function. -/
theorem Iso.chromaticSymmetric_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.chromaticSymmetric R = H.chromaticSymmetric R :=
  TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
    rw [specialization_chromaticSymmetric, specialization_chromaticSymmetric]
    exact e.chromaticSymmetricPoly_eq d

/-- The chromatic symmetric function of the edgeless graph $\bot$ on $V$ is $e_1^{|V|}$. -/
theorem chromaticSymmetric_bot [Fintype V] :
    (⊥ : SimpleGraph V).chromaticSymmetric R =
      (DirectSum.of _ 1 (TauCeti.stableEsymm R 1)) ^ (Fintype.card V) := by
  classical
  refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [specialization_chromaticSymmetric, map_pow, TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stableEsymm, MvPolynomial.esymm_one,
    chromaticSymmetricPoly_def]
  have heq : (∑ κ : (⊥ : SimpleGraph V).Coloring (Fin d),
      ∏ v : V, (X (κ v) : MvPolynomial (Fin d) R)) =
      ∑ f : V → Fin d, ∏ v : V, X (f v) :=
    Fintype.sum_equiv
      { toFun := fun (κ : (⊥ : SimpleGraph V).Coloring (Fin d)) ↦ (κ : V → Fin d)
        invFun := fun f ↦ Coloring.mk f fun h ↦ False.elim h
        left_inv := fun κ ↦ by ext v; rfl
        right_inv := fun f ↦ rfl } _ _ fun _ ↦ rfl
  rw [heq, ← Fintype.prod_sum]
  simp

/-- The chromatic symmetric function of the complete graph $\top$ on $V$ is $|V|! \cdot e_{|V|}$. -/
theorem chromaticSymmetric_top [Fintype V] :
    (⊤ : SimpleGraph V).chromaticSymmetric R =
      ((Fintype.card V).factorial : R) •
        DirectSum.of _ (Fintype.card V) (TauCeti.stableEsymm R (Fintype.card V)) := by
  classical
  refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [specialization_chromaticSymmetric, map_smul, TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stableEsymm, chromaticSymmetricPoly_def,
    MvPolynomial.esymm, Finset.smul_sum]
  let eCol : (⊤ : SimpleGraph V).Coloring (Fin d) ≃ (V ↪ Fin d) :=
    { toFun := fun κ ↦ ⟨κ, fun u v h ↦ by by_contra hne; exact κ.valid hne h⟩
      invFun := fun f ↦ Coloring.mk f fun {u v} hne ↦ f.injective.ne hne
      left_inv := fun κ ↦ by ext v; rfl
      right_inv := fun f ↦ by ext v; rfl }
  have hcol : (∑ κ : (⊤ : SimpleGraph V).Coloring (Fin d),
      ∏ v : V, (X (κ v) : MvPolynomial (Fin d) R)) =
      ∑ f : V ↪ Fin d, ∏ v : V, X (f v) :=
    Fintype.sum_equiv eCol _ _ fun _ ↦ rfl
  rw [hcol]
  have hrange : ∀ f : V ↪ Fin d,
      Finset.univ.image f ∈ (Finset.univ : Finset (Fin d)).powersetCard (Fintype.card V) := fun f ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ]⟩
  rw [← Finset.sum_fiberwise_of_maps_to (fun f _ ↦ hrange f)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hcard : s.card = Fintype.card V := (Finset.mem_powersetCard.mp hs).2
  have hprod : ∀ f : V ↪ Fin d, Finset.univ.image f = s →
      (∏ v : V, (X (f v) : MvPolynomial (Fin d) R)) = ∏ i ∈ s, X i := fun f hf ↦ by
    rw [← hf, Finset.prod_image (fun a _ b _ h ↦ f.injective h)]
  rw [Finset.sum_congr rfl fun f hf ↦ hprod f (Finset.mem_filter.mp hf).2,
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul R]
  congr 1
  have hbij : (Finset.univ.filter fun f : V ↪ Fin d ↦ Finset.univ.image f = s).card =
      Fintype.card (V ≃ s) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨f, hf⟩ ↦
          Equiv.ofBijective
            (fun v ↦ ⟨f v, by
              rw [← (Finset.mem_filter.mp hf).2]
              exact Finset.mem_image_of_mem f (Finset.mem_univ v)⟩)
            ⟨fun u v h ↦ f.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
              rw [← (Finset.mem_filter.mp hf).2, Finset.mem_image] at hy
              obtain ⟨v, _, rfl⟩ := hy
              exact ⟨v, rfl⟩⟩
        invFun := fun e ↦
          ⟨⟨fun v ↦ (e v).1, fun u v h ↦ e.injective (Subtype.ext h)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              ext y
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ (e v).2,
                fun hy ↦ ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩⟩⟩⟩
        left_inv := fun ⟨f, hf⟩ ↦ by ext v; rfl
        right_inv := fun e ↦ by ext v; rfl }
  have hcard_eq : Fintype.card (V ≃ s) = (Fintype.card V).factorial := by
    have heq : V ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hcard])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl V) heq.symm), Fintype.card_perm]
  rw [hbij, hcard_eq]

/-- A finite simple graph `G` is **$e$-positive** if its chromatic symmetric function
$X_G(\mathbf{x}) \in \Lambda_\mathbb{Q}$ is $e$-positive. -/
def IsEPositive [Fintype V] (G : SimpleGraph V) : Prop :=
  TauCeti.SymmetricFunction.IsEPositive (G.chromaticSymmetric ℚ)

/-- Definitional expansion of `SimpleGraph.IsEPositive`. -/
theorem isEPositive_def [Fintype V] (G : SimpleGraph V) :
    G.IsEPositive = TauCeti.SymmetricFunction.IsEPositive (G.chromaticSymmetric ℚ) := (rfl)

@[simp, grind =]
theorem isEPositive_iff [Fintype V] (G : SimpleGraph V) :
    G.IsEPositive ↔ TauCeti.SymmetricFunction.IsEPositive (G.chromaticSymmetric ℚ) := Iff.rfl

/-- Isomorphic finite simple graphs preserve and reflect $e$-positivity. -/
theorem Iso.isEPositive_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsEPositive ↔ H.IsEPositive := by
  rw [SimpleGraph.isEPositive_iff, SimpleGraph.isEPositive_iff, e.chromaticSymmetric_eq]

/-- Every complete graph on a finite vertex set is $e$-positive. -/
theorem isEPositive_top [Fintype V] : (⊤ : SimpleGraph V).IsEPositive := by
  rw [isEPositive_iff, chromaticSymmetric_top]
  exact (TauCeti.SymmetricFunction.isEPositive_of_stableEsymm (Fintype.card V)).smul_of_nonneg
    (Nat.cast_nonneg _)

/-- Every edgeless graph on a finite vertex set is $e$-positive. -/
theorem isEPositive_bot [Fintype V] : (⊥ : SimpleGraph V).IsEPositive := by
  rw [isEPositive_iff, chromaticSymmetric_bot]
  induction Fintype.card V with
  | zero =>
    rw [pow_zero, ← TauCeti.SymmetricFunction.of_stableSymmetricOne,
      ← TauCeti.stableEsymm_zero]
    exact TauCeti.SymmetricFunction.isEPositive_of_stableEsymm 0
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul (TauCeti.SymmetricFunction.isEPositive_of_stableEsymm 1)

end ChromaticSymmetricProps

end ChromaticSymmetric

end SimpleGraph

/-! ### 3. Chromatic Symmetric Functions of Finite Looped Graphs -/

namespace PaperLib.SimpleGraph

namespace LoopedGraph

section ChromaticSymmetric

variable {V W α : Type*}

/-- A proper coloring of a `LoopedGraph V` with colors in `α` assigns distinct colors to adjacent
vertices. In particular, any looped graph carrying a self-loop admits no proper colorings. -/
abbrev Coloring (L : LoopedGraph V) (α : Type*) :=
  RelHom L.Adj (_root_.SimpleGraph.completeGraph α).Adj

/-- A coloring of a looped graph sends adjacent vertices to distinct colors. -/
theorem Coloring.valid {L : LoopedGraph V} (κ : L.Coloring α) {u v : V}
    (h : L.Adj u v) : κ u ≠ κ v :=
  κ.map_rel h

/-- A looped graph with a self-loop has no proper colorings. -/
theorem isEmpty_coloring_of_adj_self {L : LoopedGraph V} {v : V} (hv : L.Adj v v) :
    IsEmpty (L.Coloring α) :=
  ⟨fun κ ↦ κ.valid hv rfl⟩

/-- Proper colorings of `toLoopedGraph G` coincide canonically with `G.Coloring α`. -/
def equivColoringToLoopedGraph (G : SimpleGraph V) (α : Type*) :
    (toLoopedGraph G).Coloring α ≃ G.Coloring α where
  toFun κ := _root_.SimpleGraph.Coloring.mk κ fun hadj ↦
    κ.valid ((toLoopedGraph_adj G _ _).mpr hadj)
  invFun κ := ⟨κ, fun hadj ↦ κ.valid ((toLoopedGraph_adj G _ _).mp hadj)⟩
  left_inv κ := RelHom.ext fun _ ↦ rfl
  right_inv κ := by ext v; rfl

/-- Proper colorings of a loopless `LoopedGraph` coincide with colorings of `L.toSimpleGraph`. -/
def equivColoringToSimpleGraph {L : LoopedGraph V} (hL : L.loopSet = ∅) (α : Type*) :
    L.Coloring α ≃ L.toSimpleGraph.Coloring α where
  toFun κ := _root_.SimpleGraph.Coloring.mk κ fun hadj ↦
    κ.valid ((L.toSimpleGraph_adj _ _).mp hadj).1
  invFun κ := ⟨κ, fun {u v} hadj ↦ by
    have hne : u ≠ v := by
      rintro rfl
      have : u ∈ L.loopSet := hadj
      rw [hL] at this
      exact this
    exact κ.valid ((L.toSimpleGraph_adj u v).mpr ⟨hadj, hne⟩)⟩
  left_inv κ := RelHom.ext fun _ ↦ rfl
  right_inv κ := by ext v; rfl

/-- Finite instance on proper colorings of a finite looped graph into a finite color set. -/
noncomputable instance instFintypeLoopedColoring [Fintype V] [Fintype α]
    (L : LoopedGraph V) : Fintype (L.Coloring α) := by
  classical
  exact Fintype.ofInjective (fun κ : L.Coloring α ↦ (κ : V → α)) RelHom.coe_fn_injective

/-- The chromatic symmetric polynomial of a finite looped graph `L` in `d` variables over `R`. -/
noncomputable def chromaticSymmetricPoly [Fintype V] (R : Type*) [CommSemiring R] (d : ℕ)
    (L : LoopedGraph V) : MvPolynomial (Fin d) R :=
  ∑ κ : L.Coloring (Fin d), ∏ v : V, X (κ v)

/-- Definitional expansion of `PaperLib.SimpleGraph.LoopedGraph.chromaticSymmetricPoly`. -/
theorem chromaticSymmetricPoly_def [Fintype V] (R : Type*) [CommSemiring R] (d : ℕ)
    (L : LoopedGraph V) :
    L.chromaticSymmetricPoly R d = ∑ κ : L.Coloring (Fin d), ∏ v : V, X (κ v) := (rfl)

/-- If `L` has a self-loop, its chromatic symmetric polynomial vanishes. -/
theorem chromaticSymmetricPoly_eq_zero_of_adj_self [Fintype V] {R : Type*} [CommSemiring R] (d : ℕ)
    {L : LoopedGraph V} {v : V} (hv : L.Adj v v) : L.chromaticSymmetricPoly R d = 0 := by
  have : IsEmpty (L.Coloring (Fin d)) := isEmpty_coloring_of_adj_self hv
  rw [chromaticSymmetricPoly_def]
  exact Fintype.sum_empty _

/-- If `L` is loopless, its chromatic symmetric polynomial equals that of `L.toSimpleGraph`. -/
theorem chromaticSymmetricPoly_eq_toSimpleGraph [Fintype V] {R : Type*} [CommSemiring R] (d : ℕ)
    {L : LoopedGraph V} (hL : L.loopSet = ∅) :
    L.chromaticSymmetricPoly R d = L.toSimpleGraph.chromaticSymmetricPoly R d := by
  rw [chromaticSymmetricPoly_def, _root_.SimpleGraph.chromaticSymmetricPoly_def]
  exact Fintype.sum_equiv (equivColoringToSimpleGraph hL (Fin d)) _ _ fun _ ↦ rfl

/-- `LoopedGraph.chromaticSymmetricPoly` is symmetric. -/
theorem isSymmetric_chromaticSymmetricPoly [Fintype V] {R : Type*} [CommSemiring R] (d : ℕ)
    (L : LoopedGraph V) : (L.chromaticSymmetricPoly R d).IsSymmetric := by
  by_cases hL : L.loopSet = ∅
  · rw [chromaticSymmetricPoly_eq_toSimpleGraph d hL]
    exact L.toSimpleGraph.isSymmetric_chromaticSymmetricPoly d
  · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hL
    rw [chromaticSymmetricPoly_eq_zero_of_adj_self d hv]
    exact MvPolynomial.IsSymmetric.zero

/-- `LoopedGraph.chromaticSymmetricPoly` is homogeneous of degree `Fintype.card V`. -/
theorem isHomogeneous_chromaticSymmetricPoly [Fintype V] {R : Type*} [CommSemiring R] (d : ℕ)
    (L : LoopedGraph V) : (L.chromaticSymmetricPoly R d).IsHomogeneous (Fintype.card V) := by
  by_cases hL : L.loopSet = ∅
  · rw [chromaticSymmetricPoly_eq_toSimpleGraph d hL]
    exact L.toSimpleGraph.isHomogeneous_chromaticSymmetricPoly d
  · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hL
    rw [chromaticSymmetricPoly_eq_zero_of_adj_self d hv]
    exact MvPolynomial.isHomogeneous_zero _ _ _

/-- Stability of `LoopedGraph.chromaticSymmetricPoly` under setting the last variable to `0`. -/
theorem aeval_snoc_zero_chromaticSymmetricPoly [Fintype V] {R : Type*} [CommSemiring R] (d : ℕ)
    (L : LoopedGraph V) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)
      (L.chromaticSymmetricPoly R (d + 1)) = L.chromaticSymmetricPoly R d := by
  by_cases hL : L.loopSet = ∅
  · rw [chromaticSymmetricPoly_eq_toSimpleGraph (d + 1) hL,
      chromaticSymmetricPoly_eq_toSimpleGraph d hL]
    exact L.toSimpleGraph.aeval_snoc_zero_chromaticSymmetricPoly d
  · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hL
    rw [chromaticSymmetricPoly_eq_zero_of_adj_self (d + 1) hv,
      chromaticSymmetricPoly_eq_zero_of_adj_self d hv, map_zero]

/-- The degree-$|V|$ homogeneous chromatic symmetric function of a finite looped graph `L`. -/
noncomputable def chromaticSymmetricHomog [Fintype V] (R : Type*) [CommSemiring R]
    (L : LoopedGraph V) : TauCeti.stableSymmetricSubmodule R (Fintype.card V) :=
  ⟨fun d ↦ ⟨L.chromaticSymmetricPoly R d,
      TauCeti.mem_symmetricHomogeneousSubmodule.mpr
        ⟨L.isSymmetric_chromaticSymmetricPoly d, L.isHomogeneous_chromaticSymmetricPoly d⟩⟩,
    TauCeti.mem_stableSymmetricSubmodule.mpr fun d ↦
      L.aeval_snoc_zero_chromaticSymmetricPoly d⟩

/-- The chromatic symmetric function $X_L(\mathbf{x}) \in \Lambda_R$ of a finite looped graph
`L`. -/
noncomputable def chromaticSymmetric [Fintype V] (R : Type*) [CommSemiring R]
    (L : LoopedGraph V) : TauCeti.SymmetricFunction R :=
  DirectSum.of _ (Fintype.card V) (L.chromaticSymmetricHomog R)

/-- Definitional expansion of `PaperLib.SimpleGraph.LoopedGraph.chromaticSymmetric`. -/
theorem chromaticSymmetric_def [Fintype V] (R : Type*) [CommSemiring R] (L : LoopedGraph V) :
    L.chromaticSymmetric R = DirectSum.of _ (Fintype.card V) (L.chromaticSymmetricHomog R) := (rfl)

section ChromaticSymmetricProps

variable {R : Type*} [CommSemiring R]

@[simp, grind =]
theorem specialization_chromaticSymmetric [Fintype V] (d : ℕ) (L : LoopedGraph V) :
    TauCeti.SymmetricFunction.specialization R d (L.chromaticSymmetric R) =
      L.chromaticSymmetricPoly R d := by
  rw [chromaticSymmetric_def, TauCeti.SymmetricFunction.specialization_of, chromaticSymmetricHomog,
    TauCeti.stableSymmetricProj_mk]

/-- If `L` has a self-loop, its chromatic symmetric function vanishes. -/
theorem chromaticSymmetric_eq_zero_of_adj_self [Fintype V] {L : LoopedGraph V} {v : V}
    (hv : L.Adj v v) : L.chromaticSymmetric R = 0 :=
  TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
    rw [specialization_chromaticSymmetric, map_zero,
      chromaticSymmetricPoly_eq_zero_of_adj_self d hv]

/-- If `L` is loopless, its chromatic symmetric function equals that of `L.toSimpleGraph`. -/
theorem chromaticSymmetric_eq_toSimpleGraph [Fintype V] {L : LoopedGraph V} (hL : L.loopSet = ∅) :
    L.chromaticSymmetric R = L.toSimpleGraph.chromaticSymmetric R :=
  TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
    rw [specialization_chromaticSymmetric, _root_.SimpleGraph.specialization_chromaticSymmetric,
      chromaticSymmetricPoly_eq_toSimpleGraph d hL]

/-- Isomorphic finite looped graphs have equal chromatic symmetric functions. -/
theorem Iso.chromaticSymmetric_eq [Fintype V] [Fintype W] {L₁ : LoopedGraph V}
    {L₂ : LoopedGraph W} (e : L₁.Iso L₂) :
    L₁.chromaticSymmetric R = L₂.chromaticSymmetric R := by
  by_cases h1 : L₁.loopSet = ∅
  · have h2 : L₂.loopSet = ∅ := by rw [← e.image_loopSet, h1, Set.image_empty]
    rw [chromaticSymmetric_eq_toSimpleGraph h1, chromaticSymmetric_eq_toSimpleGraph h2]
    exact e.toSimpleGraphIso.chromaticSymmetric_eq
  · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr h1
    have hv2 : L₂.Adj (e v) (e v) := e.map_adj_iff.mpr hv
    rw [chromaticSymmetric_eq_zero_of_adj_self hv, chromaticSymmetric_eq_zero_of_adj_self hv2]

end ChromaticSymmetricProps

end ChromaticSymmetric

end LoopedGraph

/-- Embedding a simple graph `G` as a loopless `LoopedGraph` preserves `chromaticSymmetric`. -/
@[simp, grind =]
theorem chromaticSymmetric_toLoopedGraph {V : Type*} [Fintype V] {R : Type*} [CommSemiring R]
    (G : SimpleGraph V) :
    (toLoopedGraph G).chromaticSymmetric R = G.chromaticSymmetric R := by
  rw [LoopedGraph.chromaticSymmetric_eq_toSimpleGraph (loopSet_toLoopedGraph G),
    toSimpleGraph_toLoopedGraph G]

end PaperLib.SimpleGraph

namespace SimpleGraph

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: $X_{K_2}(\mathbf{x}) = 2 e_2$. -/
theorem chromaticSymmetric_completeGraph_fin_two :
    (⊤ : SimpleGraph (Fin 2)).chromaticSymmetric ℚ =
      (2 : ℚ) • DirectSum.of _ 2 (TauCeti.stableEsymm ℚ 2) := by
  refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [chromaticSymmetric_top]
  simp

/-- Positive witness: $K_2$ is $e$-positive. -/
theorem isEPositive_completeGraph_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsEPositive :=
  isEPositive_top

/-- Negative witness (Stanley, 1995): the claw $K_{1, 3}$ (`starGraph (0 : Fin 4)`) is not
$e$-positive because its coefficient of $e_{(2, 2)}$ is $-2 < 0$. -/
theorem not_isEPositive_starGraph_fin_four :
    ¬ (starGraph (0 : Fin 4)).IsEPositive := by
  intro hpos
  let G : SimpleGraph (Fin 4) := starGraph 0
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
    have := x.isLt
    rcases Nat.eq_zero_or_pos x.1 with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by omega))
  have hspec2 : TauCeti.SymmetricFunction.specialization ℚ 2 (G.chromaticSymmetric ℚ) =
      X 0 * X 1 ^ 3 + X 1 * X 0 ^ 3 := by
    rw [specialization_chromaticSymmetric, chromaticSymmetricPoly_def]
    let κ0 : G.Coloring (Fin 2) := Coloring.mk (fun i ↦ if i = 0 then 0 else 1) fun {u v} h ↦ by
      simp only [G, starGraph_adj] at h
      rcases h with ⟨hne, rfl | rfl⟩
      · simp [hne.symm]
      · simp [hne]
    let κ1 : G.Coloring (Fin 2) := Coloring.mk (fun i ↦ if i = 0 then 1 else 0) fun {u v} h ↦ by
      simp only [G, starGraph_adj] at h
      rcases h with ⟨hne, rfl | rfl⟩
      · simp [hne.symm]
      · simp [hne]
    have hne : κ0 ≠ κ1 := fun h ↦ by
      have h0 : κ0 0 = κ1 0 := DFunLike.congr_fun h 0
      change (0 : Fin 2) = 1 at h0
      exact absurd h0 (by decide)
    have huniv : (Finset.univ : Finset (G.Coloring (Fin 2))) = {κ0, κ1} := by
      ext κ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases hfin2 (κ 0) with hc0 | hc1
      · left
        apply RelHom.ext; intro i
        by_cases hi : i = 0
        · subst hi; exact hc0
        · have hadj : G.Adj 0 i := by simp [G, starGraph_adj, Ne.symm hi]
          have hci : κ i ≠ 0 := fun h ↦ κ.valid hadj (hc0.trans h.symm)
          rcases hfin2 (κ i) with h0 | h1
          · exact (hci h0).elim
          · simp [κ0, Coloring.mk, hi, h1]
      · right
        apply RelHom.ext; intro i
        by_cases hi : i = 0
        · subst hi; exact hc1
        · have hadj : G.Adj 0 i := by simp [G, starGraph_adj, Ne.symm hi]
          have hci : κ i ≠ 1 := fun h ↦ κ.valid hadj (hc1.trans h.symm)
          rcases hfin2 (κ i) with h0 | h1
          · simp [κ1, Coloring.mk, hi, h0]
          · exact (hci h1).elim
    rw [huniv, Finset.sum_pair hne, Fin.prod_univ_four, Fin.prod_univ_four]
    change X 0 * X 1 * X 1 * X 1 + X 1 * X 0 * X 0 * X 0 = X 0 * X 1 ^ 3 + X 1 * X 0 ^ 3
    ring
  have heval_lhs : MvPolynomial.aeval (![1, -1] : Fin 2 → ℚ)
      (TauCeti.SymmetricFunction.specialization ℚ 2 (G.chromaticSymmetric ℚ)) = -2 := by
    rw [hspec2]
    norm_num
  have hrepr : G.chromaticSymmetric ℚ =
      ∑ μ : (Fintype.card (Fin 4)).Partition,
        TauCeti.SymmetricFunction.esymmCoeff μ (G.chromaticSymmetric ℚ) •
          DirectSum.of _ (Fintype.card (Fin 4)) (TauCeti.stableEsymmPart ℚ μ) := by
    rw [chromaticSymmetric_def]
    have hf := ((TauCeti.stableEsymmBasis ℚ (Fintype.card (Fin 4))).sum_repr
      (G.chromaticSymmetricHomog ℚ)).symm
    conv_lhs => rw [hf]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hsmul : DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule ℚ m) (Fintype.card (Fin 4))
        (((TauCeti.stableEsymmBasis ℚ (Fintype.card (Fin 4))).repr
            (G.chromaticSymmetricHomog ℚ)) μ •
          (TauCeti.stableEsymmBasis ℚ (Fintype.card (Fin 4))) μ) =
        (((TauCeti.stableEsymmBasis ℚ (Fintype.card (Fin 4))).repr
            (G.chromaticSymmetricHomog ℚ)) μ) •
          DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule ℚ m) (Fintype.card (Fin 4))
            ((TauCeti.stableEsymmBasis ℚ (Fintype.card (Fin 4))) μ) :=
      map_smul (DirectSum.lof ℚ ℕ (fun m ↦ TauCeti.stableSymmetricSubmodule ℚ m)
        (Fintype.card (Fin 4))) _ _
    rw [hsmul, TauCeti.stableEsymmBasis_apply, TauCeti.SymmetricFunction.esymmCoeff_def,
      DirectSum.of_eq_same]
  have heval_esymm : ∀ k : ℕ, MvPolynomial.aeval (![1, -1] : Fin 2 → ℚ)
      (MvPolynomial.esymm (Fin 2) ℚ k) = if k = 0 then 1 else if k = 2 then -1 else 0 := by
    intro k
    rcases k with _ | _ | _ | k
    · simp
    · simp [MvPolynomial.esymm_one, Fin.sum_univ_two]
    · have hp : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by decide
      simp [MvPolynomial.esymm, hp, Fin.prod_univ_two]
    · have hpow : (Finset.univ : Finset (Fin 2)).powersetCard (k + 3) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [MvPolynomial.esymm, hpow]
  have hpart_nonneg : ∀ μ : (Fintype.card (Fin 4)).Partition,
      0 ≤ MvPolynomial.aeval (![1, -1] : Fin 2 → ℚ)
        (MvPolynomial.esymmPart (Fin 2) ℚ μ) := by
    intro μ
    rw [MvPolynomial.esymmPart, map_multiset_prod, Multiset.map_map]
    by_cases hall2 : ∀ k ∈ μ.parts, k = 2
    · have hrep_any : μ.parts = Multiset.replicate μ.parts.card 2 :=
        Multiset.eq_replicate.mpr ⟨rfl, hall2⟩
      have hcard : μ.parts.card = 2 := by
        have hsum : μ.parts.sum = 4 := μ.parts_sum.trans (Fintype.card_fin 4)
        rw [hrep_any, Multiset.sum_replicate, smul_eq_mul] at hsum
        omega
      have hrep : μ.parts = Multiset.replicate 2 2 := by
        calc μ.parts = Multiset.replicate μ.parts.card 2 := hrep_any
          _ = Multiset.replicate 2 2 := by rw [hcard]
      rw [hrep, Multiset.map_replicate, Multiset.prod_replicate]
      have h2 :
          (MvPolynomial.aeval (![1, -1] : Fin 2 → ℚ) ∘ MvPolynomial.esymm (Fin 2) ℚ) 2 = -1 := by
        change MvPolynomial.aeval (![1, -1] : Fin 2 → ℚ) (MvPolynomial.esymm (Fin 2) ℚ 2) = -1
        rw [heval_esymm]
        norm_num
      rw [h2]
      norm_num
    · push Not at hall2
      obtain ⟨k, hk, hk2⟩ := hall2
      have hk0 : k ≠ 0 := (μ.parts_pos hk).ne'
      have hzero : MvPolynomial.aeval (![1, -1] : Fin 2 → ℚ)
          (MvPolynomial.esymm (Fin 2) ℚ k) = 0 := by
        rw [heval_esymm, ite_eq_right fun h ↦ absurd h hk0, ite_eq_right fun h ↦ absurd h hk2]
      have h0mem : (0 : ℚ) ∈ μ.parts.map
          (MvPolynomial.aeval (![1, -1] : Fin 2 → ℚ) ∘ MvPolynomial.esymm (Fin 2) ℚ) :=
        Multiset.mem_map.mpr ⟨k, hk, hzero⟩
      rw [Multiset.prod_eq_zero h0mem]
  have heval_nonneg : 0 ≤ MvPolynomial.aeval (![1, -1] : Fin 2 → ℚ)
      (TauCeti.SymmetricFunction.specialization ℚ 2 (G.chromaticSymmetric ℚ)) := by
    rw [hrepr, map_sum, map_sum]
    refine Finset.sum_nonneg fun μ _ ↦ ?_
    rw [map_smul, TauCeti.SymmetricFunction.specialization_of,
      TauCeti.coe_stableSymmetricProj_stableEsymmPart, map_smul, smul_eq_mul]
    exact mul_nonneg (hpos μ) (hpart_nonneg μ)
  linarith

end Witnesses

end SimpleGraph
