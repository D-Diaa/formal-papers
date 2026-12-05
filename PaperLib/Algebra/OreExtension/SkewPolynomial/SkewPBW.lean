module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Ring.Centralizer
import Mathlib.Data.List.FinRange
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Bijective Skew PBW Extensions and Total-Degree Filtration

This module develops bijective skew Poincaré–Birkhoff–Witt (PBW) extensions over an arbitrary
associative unital ring `R`, following Gallego–Lezama (2010) and
Fajardo–Gallego–Lezama–Reyes–Suárez–Venegas (2020).

Under `PaperLib.SkewPBW`, we define ordered PBW monomials (`PaperLib.SkewPBW.pbwMonomial`) and
total degree (`PaperLib.SkewPBW.totalDeg`), the `PaperLib.SkewPBW.BijectiveSkewPBWExtension`
structure, the canonical total-degree filtration, exact degree shifting by central generator
powers, top-degree multiplication laws, and a concrete instantiation on univariate polynomial
rings (`PaperLib.SkewPBW.polynomialExtension`).

## References

- C. Gallego and O. Lezama, *Gröbner bases for ideals of σ-PBW extensions*, Communications in
  Algebra 39 (2011), 50–75 (published online 2010), doi:10.1080/00927870903431209.
- W. Fajardo, C. Gallego, O. Lezama, A. Reyes, H. Suárez, and H. Venegas,
  *Skew PBW Extensions: Ring and Module-theoretic Properties, Matrix and Gröbner Methods, and
  Applications*, Springer, 2020, doi:10.1007/978-3-030-53378-6.
-/

public section

noncomputable section

namespace PaperLib.SkewPBW

universe u v

/-! ### Ordered PBW monomials and total degree -/

private theorem finRange_split {n : ℕ} (j : Fin n) :
    List.finRange n =
      (List.finRange n).take j.1 ++ [j] ++ (List.finRange n).drop (j.1 + 1) := by
  have hlt : j.1 < (List.finRange n).length := by simp
  have h1 := List.take_append_drop j.1 (List.finRange n)
  have h2 := List.drop_eq_getElem_cons hlt
  simp only [List.getElem_finRange] at h2
  rw [h2] at h1
  simpa [List.append_assoc] using h1.symm

private theorem lt_of_mem_take_finRange {n : ℕ} {j k : Fin n}
    (hk : k ∈ (List.finRange n).take j.1) : k < j := by
  rcases List.mem_iff_getElem.mp hk with ⟨m, hm, rfl⟩
  rw [List.getElem_take, List.getElem_finRange]
  exact Fin.lt_def.mpr (lt_of_lt_of_le hm (List.length_take_le j.1 (List.finRange n)))

private theorem gt_of_mem_drop_finRange {n : ℕ} {j k : Fin n}
    (hk : k ∈ (List.finRange n).drop (j.1 + 1)) : j < k := by
  rcases List.mem_iff_getElem.mp hk with ⟨m, hm, rfl⟩
  rw [List.getElem_drop, List.getElem_finRange]
  change j.1 < j.1 + 1 + m; omega

/-- The ordered PBW monomial `x₀^{α₀} x₁^{α₁} ⋯ x_{n-1}^{α_{n-1}}`. -/
def pbwMonomial {n : ℕ} {A : Type*} [Monoid A] (x : Fin n → A) (α : Fin n → ℕ) : A :=
  (List.finRange n).foldl (fun acc i ↦ acc * x i ^ α i) 1

/-- Definitional unfolding of `pbwMonomial`. -/
theorem pbwMonomial_def {n : ℕ} {A : Type*} [Monoid A] (x : Fin n → A) (α : Fin n → ℕ) :
    pbwMonomial x α = (List.finRange n).foldl (fun acc i ↦ acc * x i ^ α i) 1 := by rfl

private theorem pbwMonomial_eq_prod {n : ℕ} {A : Type*} [Monoid A]
    (x : Fin n → A) (α : Fin n → ℕ) :
    pbwMonomial x α = ((List.finRange n).map fun i ↦ x i ^ α i).prod := by
  rw [pbwMonomial_def, List.prod_eq_foldl, List.foldl_map]

private theorem pbwMonomial_split_at {n : ℕ} {A : Type*} [Monoid A]
    (x : Fin n → A) (α : Fin n → ℕ) (j : Fin n) :
    pbwMonomial x α =
      (((List.finRange n).take j.1).map fun k ↦ x k ^ α k).prod * x j ^ α j *
        (((List.finRange n).drop (j.1 + 1)).map fun k ↦ x k ^ α k).prod := by
  rw [pbwMonomial_eq_prod]
  conv_lhs => rw [finRange_split j]
  rw [List.map_append, List.map_append, List.prod_append, List.prod_append]
  simp

/-- The PBW monomial of the zero multi-index is `1`. -/
@[simp] theorem pbwMonomial_zero {n : ℕ} {A : Type*} [Monoid A] (x : Fin n → A) :
    pbwMonomial x 0 = 1 := by
  rw [pbwMonomial_eq_prod]
  exact List.prod_eq_one fun a ha ↦ by rcases List.mem_map.mp ha with ⟨i, _, rfl⟩; simp

/-- The PBW monomial of `Pi.single i k` is `x i ^ k`. -/
@[simp] theorem pbwMonomial_single {n : ℕ} {A : Type*} [Monoid A]
    (x : Fin n → A) (i : Fin n) (k : ℕ) : pbwMonomial x (Pi.single i k) = x i ^ k := by
  rw [pbwMonomial_split_at x _ i,
    List.prod_eq_one (fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨j, hj, rfl⟩
      simp [Pi.single_eq_of_ne (ne_of_lt (lt_of_mem_take_finRange hj))]),
    List.prod_eq_one (fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨j, hj, rfl⟩
      simp [Pi.single_eq_of_ne (ne_of_gt (gt_of_mem_drop_finRange hj))])]
  simp

/-- Splitting a PBW monomial in `n + 1` variables at the last coordinate. -/
theorem pbwMonomial_split_last {n : ℕ} {A : Type*} [Monoid A]
    (x : Fin (n + 1) → A) (α : Fin (n + 1) → ℕ) :
    pbwMonomial x α =
      pbwMonomial (fun i : Fin n ↦ x i.castSucc) (fun i ↦ α i.castSucc) *
        x (Fin.last n) ^ α (Fin.last n) := by
  rw [pbwMonomial_eq_prod, pbwMonomial_eq_prod, List.finRange_succ_last, List.map_append,
    List.prod_append, List.map_map]
  simp [Function.comp_def]

/-- Left multiplication by `x j` preserves PBW order when all coordinates `< j` vanish. -/
theorem pbwMonomial_mul_left_of_le {n : ℕ} {A : Type*} [Monoid A]
    (x : Fin n → A) {α : Fin n → ℕ} {j : Fin n} (h : ∀ k < j, α k = 0) :
    x j * pbwMonomial x α = pbwMonomial x (α + Pi.single j 1) := by
  let α' : Fin n → ℕ := α + Pi.single j 1
  have hL1 : (((List.finRange n).take j.1).map fun k ↦ x k ^ α k).prod = 1 :=
    List.prod_eq_one fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨k, hk, rfl⟩
      rw [h k (lt_of_mem_take_finRange hk), pow_zero]
  have hL2 : (((List.finRange n).take j.1).map fun k ↦ x k ^ α' k).prod = 1 :=
    List.prod_eq_one fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨k, hk, rfl⟩
      have hlt := lt_of_mem_take_finRange hk
      simp [α', h k hlt, Pi.single_eq_of_ne (ne_of_lt hlt)]
  have hR : (((List.finRange n).drop (j.1 + 1)).map fun k ↦ x k ^ α k) =
      (((List.finRange n).drop (j.1 + 1)).map fun k ↦ x k ^ α' k) :=
    List.map_congr_left fun k hk ↦ by
      simp [α', Pi.single_eq_of_ne (ne_of_gt (gt_of_mem_drop_finRange hk))]
  change _ = pbwMonomial x α'
  rw [pbwMonomial_split_at x α j, pbwMonomial_split_at x α' j, hL1, hL2, hR]
  simp [α', Pi.add_apply, pow_succ', mul_assoc]

/-- Right multiplication by `x j ^ m` preserves PBW order when all coordinates `> j` vanish. -/
theorem pbwMonomial_mul_right_pow_of_ge {n : ℕ} {A : Type*} [Monoid A]
    (x : Fin n → A) {α : Fin n → ℕ} {j : Fin n} (h : ∀ k, j < k → α k = 0) (m : ℕ) :
    pbwMonomial x α * x j ^ m = pbwMonomial x (α + Pi.single j m) := by
  let α' : Fin n → ℕ := α + Pi.single j m
  have hL : (((List.finRange n).take j.1).map fun k ↦ x k ^ α k) =
      (((List.finRange n).take j.1).map fun k ↦ x k ^ α' k) :=
    List.map_congr_left fun k hk ↦ by
      simp [α', Pi.single_eq_of_ne (ne_of_lt (lt_of_mem_take_finRange hk))]
  have hR1 : (((List.finRange n).drop (j.1 + 1)).map fun k ↦ x k ^ α k).prod = 1 :=
    List.prod_eq_one fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨k, hk, rfl⟩
      rw [h k (gt_of_mem_drop_finRange hk), pow_zero]
  have hR2 : (((List.finRange n).drop (j.1 + 1)).map fun k ↦ x k ^ α' k).prod = 1 :=
    List.prod_eq_one fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨k, hk, rfl⟩
      have hgt := gt_of_mem_drop_finRange hk
      simp [α', h k hgt, Pi.single_eq_of_ne (ne_of_gt hgt)]
  change _ = pbwMonomial x α'
  rw [pbwMonomial_split_at x α j, pbwMonomial_split_at x α' j, hL, hR1, hR2]
  simp [α', Pi.add_apply, pow_add, mul_assoc]

/-- Right multiplication by `x i ^ m` merges into coordinate `i` when `x i ^ m` commutes with
all later generators `x k` (`i < k`). -/
theorem pbwMonomial_mul_right_pow_of_commute {n : ℕ} {A : Type*} [Monoid A]
    (x : Fin n → A) (α : Fin n → ℕ) (i : Fin n) (m : ℕ)
    (hcomm : ∀ k, i < k → Commute (x k) (x i ^ m)) :
    pbwMonomial x α * x i ^ m = pbwMonomial x (α + Pi.single i m) := by
  let α' : Fin n → ℕ := α + Pi.single i m
  have hL : (((List.finRange n).take i.1).map fun k ↦ x k ^ α k) =
      (((List.finRange n).take i.1).map fun k ↦ x k ^ α' k) :=
    List.map_congr_left fun k hk ↦ by
      simp [α', Pi.single_eq_of_ne (ne_of_lt (lt_of_mem_take_finRange hk))]
  have hR : (((List.finRange n).drop (i.1 + 1)).map fun k ↦ x k ^ α k) =
      (((List.finRange n).drop (i.1 + 1)).map fun k ↦ x k ^ α' k) :=
    List.map_congr_left fun k hk ↦ by
      simp [α', Pi.single_eq_of_ne (ne_of_gt (gt_of_mem_drop_finRange hk))]
  have hc : Commute (((List.finRange n).drop (i.1 + 1)).map fun k ↦ x k ^ α k).prod (x i ^ m) :=
    Commute.list_prod_left _ _ fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨k, hk, rfl⟩
      exact (hcomm k (gt_of_mem_drop_finRange hk)).pow_left _
  change _ = pbwMonomial x α'
  rw [pbwMonomial_split_at x α i, pbwMonomial_split_at x α' i, mul_assoc, hc.eq,
    ← mul_assoc, hL, hR]
  simp [α', Pi.add_apply, pow_add, mul_assoc]

/-- The total degree `∑ i, α i` of a multi-index `α : Fin n → ℕ`. -/
def totalDeg {n : ℕ} (α : Fin n → ℕ) : ℕ := ∑ i : Fin n, α i

/-- Definitional unfolding of `totalDeg`. -/
theorem totalDeg_def {n : ℕ} (α : Fin n → ℕ) : totalDeg α = ∑ i : Fin n, α i := by rfl

@[simp] theorem totalDeg_zero {n : ℕ} : totalDeg (0 : Fin n → ℕ) = 0 := by simp [totalDeg_def]

@[simp] theorem totalDeg_single {n : ℕ} (i : Fin n) (k : ℕ) :
    totalDeg (Pi.single i k : Fin n → ℕ) = k := by simp [totalDeg_def]

@[simp] theorem totalDeg_add {n : ℕ} (α β : Fin n → ℕ) :
    totalDeg (α + β) = totalDeg α + totalDeg β := by simp [totalDeg_def, Finset.sum_add_distrib]

@[simp] theorem totalDeg_eq_zero_iff {n : ℕ} {α : Fin n → ℕ} : totalDeg α = 0 ↔ α = 0 := by
  simp [totalDeg_def, Finset.sum_eq_zero_iff, funext_iff]

/-! ### Bijective skew PBW extensions and total-degree filtration -/

/-- A bijective skew PBW extension `A` of a ring `R` in `n` generators. -/
structure BijectiveSkewPBWExtension (R : Type u) [Ring R] (A : Type v) [Ring A]
    [Module R A] (n : ℕ) where
  /-- Canonical ring homomorphism from the base ring `R` into `A`. -/
  baseHom : R →+* A
  /-- Compatibility of the left `R`-module action on `A` with `baseHom`. -/
  smul_eq_mul : ∀ (r : R) (a : A), r • a = baseHom r * a
  /-- The `n` skew PBW generators `x₀, …, x_{n-1}`. -/
  gen : Fin n → A
  /-- Ordered PBW monomial basis of `A` as a free left `R`-module. -/
  basis : Module.Basis (Fin n → ℕ) R A
  /-- Each basis element `basis α` equals `pbwMonomial gen α`. -/
  basis_apply : ∀ α : Fin n → ℕ, basis α = pbwMonomial gen α
  /-- Bijective twisting ring automorphisms `σᵢ : R ≃+* R`. -/
  sigma : Fin n → (R ≃+* R)
  /-- Skew derivation maps `δᵢ : R → R`. -/
  delta : Fin n → R → R
  /-- Generator-base commutation law `xᵢ r = σᵢ(r) xᵢ + δᵢ(r)`. -/
  comm_base : ∀ (i : Fin n) (r : R),
    gen i * baseHom r = baseHom (sigma i r) * gen i + baseHom (delta i r)
  /-- Invertible commutation units `qᵢⱼ ∈ Rˣ` for `i < j`. -/
  qUnit : ∀ (i j : Fin n), i < j → Rˣ
  /-- Generator-generator commutation law for `i < j`. -/
  comm_gen : ∀ (i j : Fin n) (hij : i < j), ∃ (p₀ : R) (p₁ : Fin n → R),
    gen j * gen i = baseHom (qUnit i j hij : R) * gen i * gen j +
      baseHom p₀ + ∑ k : Fin n, baseHom (p₁ k) * gen k

namespace BijectiveSkewPBWExtension

variable {R : Type u} [Ring R] {A : Type v} [Ring A] [Module R A] {n : ℕ}

@[simp] theorem basis_repr_baseHom_mul_pbwMonomial (E : BijectiveSkewPBWExtension R A n)
    (r : R) (α : Fin n → ℕ) :
    E.basis.repr (E.baseHom r * pbwMonomial E.gen α) = Finsupp.single α r := by
  rw [← E.smul_eq_mul, ← E.basis_apply, map_smul, E.basis.repr_self, Finsupp.smul_single]; simp

@[simp] theorem basis_repr_pbwMonomial (E : BijectiveSkewPBWExtension R A n) (α : Fin n → ℕ) :
    E.basis.repr (pbwMonomial E.gen α) = Finsupp.single α 1 := by
  rw [← E.basis_apply, E.basis.repr_self]

@[simp] theorem basis_repr_baseHom (E : BijectiveSkewPBWExtension R A n) (r : R) :
    E.basis.repr (E.baseHom r) = Finsupp.single 0 r := by
  simpa using E.basis_repr_baseHom_mul_pbwMonomial r 0

/-- Expansion of any element of `A` as a finite `R`-linear combination of PBW monomials. -/
theorem sum_basis_repr (E : BijectiveSkewPBWExtension R A n) (a : A) :
    ∑ α ∈ (E.basis.repr a).support, E.baseHom (E.basis.repr a α) * pbwMonomial E.gen α = a := by
  have h := E.basis.linearCombination_repr a
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
  simpa [E.smul_eq_mul, E.basis_apply] using h

private def suppSubgroup (E : BijectiveSkewPBWExtension R A n) (P : (Fin n → ℕ) → Prop) :
    AddSubgroup A where
  carrier := {a : A | ∀ α : Fin n → ℕ, E.basis.repr a α ≠ 0 → P α}
  add_mem' {a b} ha hb α hα := by
    rw [map_add, Finsupp.add_apply] at hα
    by_cases h1 : E.basis.repr a α = 0
    · rw [h1, zero_add] at hα; exact hb α hα
    · exact ha α h1
  zero_mem' α hα := by simp at hα
  neg_mem' {a} ha α hα := by rw [map_neg, Finsupp.neg_apply, neg_ne_zero] at hα; exact ha α hα

/-- The degree-`d` homogeneous additive subgroup of `A`. -/
def degreeComp (E : BijectiveSkewPBWExtension R A n) (d : ℕ) : AddSubgroup A :=
  E.suppSubgroup (fun α ↦ totalDeg α = d)

theorem mem_degreeComp_iff (E : BijectiveSkewPBWExtension R A n) {d : ℕ} {a : A} :
    a ∈ E.degreeComp d ↔ ∀ α : Fin n → ℕ, E.basis.repr a α ≠ 0 → totalDeg α = d := by rfl

/-- The total-degree `≤ d` filtration subgroup `F_d` of `A`. -/
def filtSubgroup (E : BijectiveSkewPBWExtension R A n) (d : ℕ) : AddSubgroup A :=
  E.suppSubgroup (fun α ↦ totalDeg α ≤ d)

theorem mem_filtSubgroup_iff (E : BijectiveSkewPBWExtension R A n) {d : ℕ} {a : A} :
    a ∈ E.filtSubgroup d ↔ ∀ α : Fin n → ℕ, E.basis.repr a α ≠ 0 → totalDeg α ≤ d := by rfl

/-- The strict total-degree `< d` filtration subgroup `F_{< d}` of `A`. -/
def strictFiltSubgroup (E : BijectiveSkewPBWExtension R A n) (d : ℕ) : AddSubgroup A :=
  E.suppSubgroup (fun α ↦ totalDeg α < d)

theorem mem_strictFiltSubgroup_iff (E : BijectiveSkewPBWExtension R A n) {d : ℕ} {a : A} :
    a ∈ E.strictFiltSubgroup d ↔ ∀ α : Fin n → ℕ, E.basis.repr a α ≠ 0 → totalDeg α < d := by rfl

@[simp] theorem strictFiltSubgroup_zero (E : BijectiveSkewPBWExtension R A n) :
    E.strictFiltSubgroup 0 = ⊥ := by
  ext a
  simp only [mem_strictFiltSubgroup_iff, Nat.not_lt_zero, imp_false, not_not, AddSubgroup.mem_bot]
  exact ⟨fun h ↦ E.basis.repr.injective (by ext α; simpa using h α), fun h ↦ by simp [h]⟩

@[simp] theorem strictFiltSubgroup_succ (E : BijectiveSkewPBWExtension R A n) (d : ℕ) :
    E.strictFiltSubgroup (d + 1) = E.filtSubgroup d := by
  ext a; simp only [mem_strictFiltSubgroup_iff, mem_filtSubgroup_iff, Nat.lt_succ_iff]

theorem degreeComp_le_filtSubgroup (E : BijectiveSkewPBWExtension R A n) (d : ℕ) :
    E.degreeComp d ≤ E.filtSubgroup d := fun _ ha α hα ↦ le_of_eq (ha α hα)

theorem filtSubgroup_mono (E : BijectiveSkewPBWExtension R A n) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    E.filtSubgroup d₁ ≤ E.filtSubgroup d₂ := fun _ ha α hα ↦ le_trans (ha α hα) h

theorem baseHom_mul_pbwMonomial_mem_degreeComp (E : BijectiveSkewPBWExtension R A n)
    (r : R) (α : Fin n → ℕ) : E.baseHom r * pbwMonomial E.gen α ∈ E.degreeComp (totalDeg α) := by
  intro β hβ
  rw [E.basis_repr_baseHom_mul_pbwMonomial] at hβ
  by_cases h : α = β
  · rw [h]
  · simp [h] at hβ

theorem degreeComp_eq_closure (E : BijectiveSkewPBWExtension R A n) (d : ℕ) :
    E.degreeComp d = AddSubgroup.closure
      {a : A | ∃ (r : R) (α : Fin n → ℕ), totalDeg α = d ∧
        a = E.baseHom r * pbwMonomial E.gen α} := by
  apply le_antisymm
  · intro a ha; rw [← E.sum_basis_repr a]
    exact sum_mem fun α hα ↦ AddSubgroup.subset_closure
      ⟨E.basis.repr a α, α, ha α (Finsupp.mem_support_iff.mp hα), rfl⟩
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨r, α, rfl, rfl⟩; exact E.baseHom_mul_pbwMonomial_mem_degreeComp r α

theorem filtSubgroup_eq_closure (E : BijectiveSkewPBWExtension R A n) (d : ℕ) :
    E.filtSubgroup d = AddSubgroup.closure
      {a : A | ∃ (r : R) (α : Fin n → ℕ), totalDeg α ≤ d ∧
        a = E.baseHom r * pbwMonomial E.gen α} := by
  apply le_antisymm
  · intro a ha; rw [← E.sum_basis_repr a]
    exact sum_mem fun α hα ↦ AddSubgroup.subset_closure
      ⟨E.basis.repr a α, α, ha α (Finsupp.mem_support_iff.mp hα), rfl⟩
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨r, α, hα, rfl⟩
    exact E.filtSubgroup_mono hα (E.degreeComp_le_filtSubgroup _
      (E.baseHom_mul_pbwMonomial_mem_degreeComp r α))

private theorem baseHom_mul_mem_supp (E : BijectiveSkewPBWExtension R A n)
    {P : (Fin n → ℕ) → Prop} (r : R) {a : A} (ha : a ∈ E.suppSubgroup P) :
    E.baseHom r * a ∈ E.suppSubgroup P := by
  intro α hα
  rw [← E.smul_eq_mul, map_smul, Finsupp.smul_apply] at hα
  exact ha α (fun h ↦ hα (by simp [h]))

theorem baseHom_mul_mem_filtSubgroup (E : BijectiveSkewPBWExtension R A n)
    (r : R) {d : ℕ} {a : A} (ha : a ∈ E.filtSubgroup d) :
    E.baseHom r * a ∈ E.filtSubgroup d := E.baseHom_mul_mem_supp r ha

theorem baseHom_mul_mem_strictFiltSubgroup (E : BijectiveSkewPBWExtension R A n)
    (r : R) {d : ℕ} {a : A} (ha : a ∈ E.strictFiltSubgroup d) :
    E.baseHom r * a ∈ E.strictFiltSubgroup d := E.baseHom_mul_mem_supp r ha

/-- Left multiplication by a central power `gen i ^ m` shifts `degreeComp d` to
`degreeComp (d + m)`. -/
theorem central_pow_mul_mem_degreeComp (E : BijectiveSkewPBWExtension R A n)
    {i : Fin n} {m d : ℕ} (hc : E.gen i ^ m ∈ Subring.center A) {a : A}
    (ha : a ∈ E.degreeComp d) : E.gen i ^ m * a ∈ E.degreeComp (d + m) := by
  rw [← E.sum_basis_repr a, Finset.mul_sum]
  refine sum_mem fun α hα ↦ ?_
  have hdeg : totalDeg α = d := ha α (Finsupp.mem_support_iff.mp hα)
  rw [← mul_assoc, (Subring.mem_center_iff.mp hc _).symm, mul_assoc,
    (Subring.mem_center_iff.mp hc (pbwMonomial E.gen α)).symm,
    pbwMonomial_mul_right_pow_of_commute E.gen α i m
      (fun k _ ↦ Subring.mem_center_iff.mp hc (E.gen k))]
  have hmem := E.baseHom_mul_pbwMonomial_mem_degreeComp (E.basis.repr a α) (α + Pi.single i m)
  rwa [totalDeg_add, totalDeg_single, hdeg] at hmem

/-- Right multiplication by a central power `gen i ^ m` shifts `degreeComp d` to
`degreeComp (d + m)`. -/
theorem mul_central_pow_mem_degreeComp (E : BijectiveSkewPBWExtension R A n)
    {i : Fin n} {m d : ℕ} (hc : E.gen i ^ m ∈ Subring.center A) {a : A}
    (ha : a ∈ E.degreeComp d) : a * E.gen i ^ m ∈ E.degreeComp (d + m) := by
  rw [Subring.mem_center_iff.mp hc a]; exact E.central_pow_mul_mem_degreeComp hc ha

/-! ### Top-degree multiplication laws -/

/-- Any nonzero exponent vector `α` splits off its least nonzero coordinate as
`pbwMonomial x α = x i * pbwMonomial x β`. -/
theorem peel_left_pbwMonomial {M : Type*} [Monoid M] (x : Fin n → M)
    {α : Fin n → ℕ} (hα : α ≠ 0) :
    ∃ (i : Fin n) (β : Fin n → ℕ), (∀ k < i, β k = 0) ∧ α = β + Pi.single i 1 ∧
      totalDeg α = totalDeg β + 1 ∧ pbwMonomial x α = x i * pbwMonomial x β := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun k ↦ α k ≠ 0)
  have hs : s.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; apply hα; ext k; by_contra hk
    exact Finset.notMem_empty k (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  let i : Fin n := s.min' hs
  have hi : α i ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have hmin : ∀ k < i, α k = 0 := fun k hk ↦ by
    by_contra hne
    exact not_le_of_gt hk (Finset.min'_le s k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩))
  let β : Fin n → ℕ := Function.update α i (α i - 1)
  have hβ_lt : ∀ k < i, β k = 0 := fun k hk ↦ by
    simp [β, Function.update_of_ne (ne_of_lt hk), hmin k hk]
  have hadd : α = β + Pi.single i 1 := by
    ext k; by_cases hk : k = i
    · subst hk; simp [β, Pi.add_apply, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
    · simp [β, Pi.add_apply, Function.update_of_ne hk, Pi.single_eq_of_ne hk]
  exact ⟨i, β, hβ_lt, hadd, by rw [hadd, totalDeg_add, totalDeg_single],
    by rw [pbwMonomial_mul_left_of_le x hβ_lt, ← hadd]⟩

private theorem gen_mul_filt_of_top (E : BijectiveSkewPBWExtension R A n) {d : ℕ}
    (htop : ∀ (k : Fin n) (γ : Fin n → ℕ), totalDeg γ ≤ d →
      ∃ u : Rˣ, E.gen k * pbwMonomial E.gen γ -
        E.baseHom (u : R) * pbwMonomial E.gen (γ + Pi.single k 1) ∈
          E.strictFiltSubgroup (totalDeg γ + 1))
    (k : Fin n) {a : A} (ha : a ∈ E.filtSubgroup d) : E.gen k * a ∈ E.filtSubgroup (d + 1) := by
  rw [← E.sum_basis_repr a, Finset.mul_sum]
  refine sum_mem fun γ hγ ↦ ?_
  have hdeg : totalDeg γ ≤ d := ha γ (Finsupp.mem_support_iff.mp hγ)
  rcases htop k γ hdeg with ⟨u, herr⟩
  rw [E.strictFiltSubgroup_succ] at herr
  have hmon : E.gen k * pbwMonomial E.gen γ ∈ E.filtSubgroup (d + 1) := by
    have h1 : E.baseHom (u : R) * pbwMonomial E.gen (γ + Pi.single k 1) ∈ E.filtSubgroup (d + 1) :=
      E.filtSubgroup_mono (show totalDeg (γ + Pi.single k 1) ≤ d + 1 by simp; omega)
        (E.degreeComp_le_filtSubgroup _ (E.baseHom_mul_pbwMonomial_mem_degreeComp (u : R)
          (γ + Pi.single k 1)))
    have h2 : E.gen k * pbwMonomial E.gen γ -
        E.baseHom (u : R) * pbwMonomial E.gen (γ + Pi.single k 1) ∈ E.filtSubgroup (d + 1) :=
      E.filtSubgroup_mono (le_trans hdeg (Nat.le_succ d)) herr
    simpa [add_sub_cancel] using add_mem h1 h2
  rw [← mul_assoc, E.comm_base, add_mul, mul_assoc]
  exact add_mem (E.baseHom_mul_mem_filtSubgroup _ hmon)
    (E.filtSubgroup_mono (le_trans hdeg (Nat.le_succ d))
      (E.degreeComp_le_filtSubgroup _ (E.baseHom_mul_pbwMonomial_mem_degreeComp _ _)))

private theorem gen_mul_pbwMonomial_top_aux (E : BijectiveSkewPBWExtension R A n) :
    ∀ d : ℕ, ∀ (j : Fin n) (α : Fin n → ℕ), totalDeg α ≤ d →
      ∃ u : Rˣ, E.gen j * pbwMonomial E.gen α -
        E.baseHom (u : R) * pbwMonomial E.gen (α + Pi.single j 1) ∈
          E.strictFiltSubgroup (totalDeg α + 1) := by
  intro d
  induction d with
  | zero =>
    intro j α hα
    have h0 : α = 0 := totalDeg_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hα)
    subst h0; exact ⟨1, by simp⟩
  | succ d ih =>
    intro j α hα
    by_cases hle : totalDeg α ≤ d
    · exact ih j α hle
    · have heq : totalDeg α = d + 1 := by omega
      have hne : α ≠ 0 := by intro h; subst h; simp at heq
      rcases peel_left_pbwMonomial E.gen hne with ⟨i, β, hβ_lt, hα_eq, hdeg_eq, hmon_eq⟩
      have hβ_deg : totalDeg β = d := by omega
      by_cases hji : j ≤ i
      · refine ⟨1, ?_⟩
        have hlt : ∀ k < j, α k = 0 := fun k hk ↦ by
          have hki := lt_of_lt_of_le hk hji
          rw [hα_eq]; change β k + Pi.single (M := fun _ ↦ ℕ) i 1 k = 0
          simp [hβ_lt k hki, Pi.single_eq_of_ne (ne_of_lt hki)]
        rw [pbwMonomial_mul_left_of_le E.gen hlt]; simp
      · have hij : i < j := lt_of_not_ge hji
        rcases E.comm_gen i j hij with ⟨p₀, p₁, hcomm⟩
        rcases ih j β (le_of_eq hβ_deg) with ⟨u₁, herr₁⟩
        let e₁ : A := E.gen j * pbwMonomial E.gen β -
          E.baseHom (u₁ : R) * pbwMonomial E.gen (β + Pi.single j 1)
        have he₁ : e₁ ∈ E.filtSubgroup d := by rwa [hβ_deg, E.strictFiltSubgroup_succ] at herr₁
        have hβj_lt : ∀ k < i, (β + Pi.single j 1 : Fin n → ℕ) k = 0 := fun k hk ↦ by
          simp [hβ_lt k hk, Pi.single_eq_of_ne (ne_of_lt (lt_trans hk hij))]
        have hstep1 : E.gen j * pbwMonomial E.gen β =
            E.baseHom (u₁ : R) * pbwMonomial E.gen (β + Pi.single j 1) + e₁ := by simp [e₁]
        have hstep2 : E.gen i * (E.gen j * pbwMonomial E.gen β) =
            E.baseHom (E.sigma i (u₁ : R)) * pbwMonomial E.gen (α + Pi.single j 1) +
              (E.baseHom (E.delta i (u₁ : R)) * pbwMonomial E.gen (β + Pi.single j 1) +
                E.gen i * e₁) := by
          have hαj : β + Pi.single j 1 + Pi.single i 1 = α + Pi.single j 1 := by
            rw [hα_eq, add_right_comm]
          rw [hstep1, mul_add, ← mul_assoc, E.comm_base, add_mul, mul_assoc,
            pbwMonomial_mul_left_of_le E.gen hβj_lt, hαj, add_assoc]
        let u : Rˣ := E.qUnit i j hij * Units.map (E.sigma i : R →* R) u₁
        refine ⟨u, ?_⟩
        have hdiff : E.gen j * pbwMonomial E.gen α -
            E.baseHom (u : R) * pbwMonomial E.gen (α + Pi.single j 1) =
            E.baseHom (E.qUnit i j hij : R) *
              (E.baseHom (E.delta i (u₁ : R)) * pbwMonomial E.gen (β + Pi.single j 1) +
                E.gen i * e₁) +
            E.baseHom p₀ * pbwMonomial E.gen β +
            ∑ k : Fin n, E.baseHom (p₁ k) * (E.gen k * pbwMonomial E.gen β) := by
          have hq : E.gen j * pbwMonomial E.gen α =
              E.baseHom (E.qUnit i j hij : R) * (E.gen i * (E.gen j * pbwMonomial E.gen β)) +
                E.baseHom p₀ * pbwMonomial E.gen β +
                ∑ k : Fin n, E.baseHom (p₁ k) * (E.gen k * pbwMonomial E.gen β) := by
            rw [hmon_eq, ← mul_assoc, hcomm, add_mul, add_mul, Finset.sum_mul]
            simp only [mul_assoc]
          rw [hq, hstep2, mul_add, ← mul_assoc, ← map_mul]
          change _ - E.baseHom ((E.qUnit i j hij : R) * E.sigma i (u₁ : R)) * _ = _; abel
        rw [hdiff, heq, E.strictFiltSubgroup_succ]
        refine add_mem (add_mem (E.baseHom_mul_mem_filtSubgroup _
            (add_mem ?_ (E.gen_mul_filt_of_top ih i he₁))) ?_)
          (sum_mem fun k _ ↦ E.baseHom_mul_mem_filtSubgroup _ (E.gen_mul_filt_of_top ih k ?_))
        · have hm := E.degreeComp_le_filtSubgroup _
            (E.baseHom_mul_pbwMonomial_mem_degreeComp (E.delta i (u₁ : R)) (β + Pi.single j 1))
          rwa [totalDeg_add, totalDeg_single, hβ_deg] at hm
        · have hm := E.degreeComp_le_filtSubgroup _
            (E.baseHom_mul_pbwMonomial_mem_degreeComp p₀ β)
          rw [hβ_deg] at hm; exact E.filtSubgroup_mono (Nat.le_succ d) hm
        · rw [← one_mul (pbwMonomial E.gen β), ← map_one E.baseHom]
          have hm := E.degreeComp_le_filtSubgroup _ (E.baseHom_mul_pbwMonomial_mem_degreeComp 1 β)
          rwa [hβ_deg] at hm

/-- Left multiplication of a PBW monomial by a generator has a unit leading coefficient. -/
theorem gen_mul_pbwMonomial_top_term (E : BijectiveSkewPBWExtension R A n)
    (j : Fin n) (α : Fin n → ℕ) :
    ∃ u : Rˣ, E.gen j * pbwMonomial E.gen α -
      E.baseHom (u : R) * pbwMonomial E.gen (α + Pi.single j 1) ∈
        E.strictFiltSubgroup (totalDeg α + 1) :=
  E.gen_mul_pbwMonomial_top_aux (totalDeg α) j α le_rfl

/-- Left multiplication by a generator shifts `filtSubgroup d` into `filtSubgroup (d + 1)`. -/
theorem gen_mul_mem_filtSubgroup (E : BijectiveSkewPBWExtension R A n)
    (j : Fin n) {d : ℕ} {a : A} (ha : a ∈ E.filtSubgroup d) :
    E.gen j * a ∈ E.filtSubgroup (d + 1) :=
  E.gen_mul_filt_of_top (fun k γ _ ↦ E.gen_mul_pbwMonomial_top_term k γ) j ha

/-- Left multiplication by a generator shifts `strictFiltSubgroup d` by `+ 1`. -/
theorem gen_mul_mem_strictFiltSubgroup (E : BijectiveSkewPBWExtension R A n)
    (j : Fin n) {d : ℕ} {a : A} (ha : a ∈ E.strictFiltSubgroup d) :
    E.gen j * a ∈ E.strictFiltSubgroup (d + 1) := by
  cases d with
  | zero => rw [E.strictFiltSubgroup_zero, AddSubgroup.mem_bot] at ha; simp [ha]
  | succ d => rw [E.strictFiltSubgroup_succ] at ha ⊢; exact E.gen_mul_mem_filtSubgroup j ha

/-- The total-degree filtration is multiplicative: `F_{d₁} · F_{d₂} ⊆ F_{d₁ + d₂}`. -/
theorem pbwMonomial_mul_mem_filt (E : BijectiveSkewPBWExtension R A n)
    {d₁ d₂ : ℕ} {a b : A} (ha : a ∈ E.filtSubgroup d₁) (hb : b ∈ E.filtSubgroup d₂) :
    a * b ∈ E.filtSubgroup (d₁ + d₂) := by
  have hmon : ∀ k : ℕ, ∀ α : Fin n → ℕ, totalDeg α = k →
      pbwMonomial E.gen α * b ∈ E.filtSubgroup (k + d₂) := by
    intro k; induction k with
    | zero =>
      intro α hα; have h0 : α = 0 := totalDeg_eq_zero_iff.mp hα; subst h0; simpa using hb
    | succ k ih =>
      intro α hα
      have hne : α ≠ 0 := by intro h; subst h; simp at hα
      rcases peel_left_pbwMonomial E.gen hne with ⟨i, β, _, _, hdeg, hEq⟩
      rw [hEq, mul_assoc, show k + 1 + d₂ = k + d₂ + 1 by omega]
      exact E.gen_mul_mem_filtSubgroup i (ih β (by omega))
  rw [← E.sum_basis_repr a, Finset.sum_mul]
  refine sum_mem fun α hα ↦ ?_
  rw [mul_assoc]
  exact E.baseHom_mul_mem_filtSubgroup _ (E.filtSubgroup_mono
    (Nat.add_le_add_right (ha α (Finsupp.mem_support_iff.mp hα)) d₂) (hmon (totalDeg α) α rfl))

theorem strictFilt_mul_filt_mem (E : BijectiveSkewPBWExtension R A n)
    {d₁ d₂ : ℕ} {a b : A} (ha : a ∈ E.strictFiltSubgroup d₁) (hb : b ∈ E.filtSubgroup d₂) :
    a * b ∈ E.strictFiltSubgroup (d₁ + d₂) := by
  cases d₁ with
  | zero => rw [E.strictFiltSubgroup_zero, AddSubgroup.mem_bot] at ha; simp [ha]
  | succ d₁ =>
    rw [E.strictFiltSubgroup_succ] at ha
    rw [show d₁ + 1 + d₂ = d₁ + d₂ + 1 by omega, E.strictFiltSubgroup_succ]
    exact E.pbwMonomial_mul_mem_filt ha hb

theorem filt_mul_strictFilt_mem (E : BijectiveSkewPBWExtension R A n)
    {d₁ d₂ : ℕ} {a b : A} (ha : a ∈ E.filtSubgroup d₁) (hb : b ∈ E.strictFiltSubgroup d₂) :
    a * b ∈ E.strictFiltSubgroup (d₁ + d₂) := by
  cases d₂ with
  | zero => rw [E.strictFiltSubgroup_zero, AddSubgroup.mem_bot] at hb; simp [hb]
  | succ d₂ =>
    rw [E.strictFiltSubgroup_succ] at hb
    rw [show d₁ + (d₂ + 1) = d₁ + d₂ + 1 by omega, E.strictFiltSubgroup_succ]
    exact E.pbwMonomial_mul_mem_filt ha hb

/-- Moving a base scalar left past a PBW monomial twists it by a ring automorphism modulo
strictly lower total degree. -/
theorem pbwMonomial_mul_baseHom_top_term (E : BijectiveSkewPBWExtension R A n) (α : Fin n → ℕ) :
    ∃ σ : R ≃+* R, ∀ r : R, pbwMonomial E.gen α * E.baseHom r -
      E.baseHom (σ r) * pbwMonomial E.gen α ∈ E.strictFiltSubgroup (totalDeg α) := by
  have aux : ∀ k : ℕ, ∀ α : Fin n → ℕ, totalDeg α = k →
      ∃ σ : R ≃+* R, ∀ r : R, pbwMonomial E.gen α * E.baseHom r -
        E.baseHom (σ r) * pbwMonomial E.gen α ∈ E.strictFiltSubgroup k := by
    intro k; induction k with
    | zero =>
      intro α hα; have h0 : α = 0 := totalDeg_eq_zero_iff.mp hα; subst h0
      exact ⟨RingEquiv.refl R, fun _ ↦ by simp⟩
    | succ k ih =>
      intro α hα
      have hne : α ≠ 0 := by intro h; subst h; simp at hα
      rcases peel_left_pbwMonomial E.gen hne with ⟨i, β, _, _, hdeg, hmon⟩
      have hβ : totalDeg β = k := by omega
      rcases ih β hβ with ⟨σ, hσ⟩
      refine ⟨σ.trans (E.sigma i), fun r ↦ ?_⟩
      let e : A := pbwMonomial E.gen β * E.baseHom r - E.baseHom (σ r) * pbwMonomial E.gen β
      have hβ_mul : pbwMonomial E.gen β * E.baseHom r =
          E.baseHom (σ r) * pbwMonomial E.gen β + e := by simp [e]
      have hdiff : pbwMonomial E.gen α * E.baseHom r -
          E.baseHom ((σ.trans (E.sigma i)) r) * pbwMonomial E.gen α =
          E.baseHom (E.delta i (σ r)) * pbwMonomial E.gen β + E.gen i * e := by
        rw [hmon, mul_assoc, hβ_mul, mul_add, ← mul_assoc, E.comm_base, add_mul, mul_assoc]
        change _ - E.baseHom (E.sigma i (σ r)) * _ = _; abel
      rw [hdiff]
      refine add_mem ?_ (E.gen_mul_mem_strictFiltSubgroup i (hσ r))
      rw [E.strictFiltSubgroup_succ, ← hβ]
      exact E.degreeComp_le_filtSubgroup _ (E.baseHom_mul_pbwMonomial_mem_degreeComp _ _)
  exact aux (totalDeg α) α rfl

/-- The product of two PBW monomials has top-degree term a unit multiple of the summed PBW
monomial, modulo strictly lower total degree. -/
theorem pbwMonomial_mul_top_term (E : BijectiveSkewPBWExtension R A n) (α β : Fin n → ℕ) :
    ∃ u : Rˣ, pbwMonomial E.gen α * pbwMonomial E.gen β -
      E.baseHom (u : R) * pbwMonomial E.gen (α + β) ∈
        E.strictFiltSubgroup (totalDeg α + totalDeg β) := by
  have aux : ∀ k : ℕ, ∀ α : Fin n → ℕ, totalDeg α = k →
      ∃ u : Rˣ, pbwMonomial E.gen α * pbwMonomial E.gen β -
        E.baseHom (u : R) * pbwMonomial E.gen (α + β) ∈ E.strictFiltSubgroup (k + totalDeg β) := by
    intro k; induction k with
    | zero =>
      intro α hα; have h0 : α = 0 := totalDeg_eq_zero_iff.mp hα; subst h0; exact ⟨1, by simp⟩
    | succ k ih =>
      intro α hα
      have hne : α ≠ 0 := by intro h; subst h; simp at hα
      rcases peel_left_pbwMonomial E.gen hne with ⟨i, α', _, hα_eq, hdeg, hmon⟩
      have hα' : totalDeg α' = k := by omega
      rcases ih α' hα' with ⟨u₁, herr₁⟩
      rcases E.gen_mul_pbwMonomial_top_term i (α' + β) with ⟨u₂, herr₂⟩
      let e₁ : A := pbwMonomial E.gen α' * pbwMonomial E.gen β -
        E.baseHom (u₁ : R) * pbwMonomial E.gen (α' + β)
      let e₂ : A := E.gen i * pbwMonomial E.gen (α' + β) -
        E.baseHom (u₂ : R) * pbwMonomial E.gen (α' + β + Pi.single i 1)
      have hαβ : α' + β + Pi.single i 1 = α + β := by rw [hα_eq, add_right_comm]
      let u : Rˣ := Units.map (E.sigma i : R →* R) u₁ * u₂
      refine ⟨u, ?_⟩
      have h1 : pbwMonomial E.gen α' * pbwMonomial E.gen β =
          E.baseHom (u₁ : R) * pbwMonomial E.gen (α' + β) + e₁ := by simp [e₁]
      have h2 : E.gen i * pbwMonomial E.gen (α' + β) =
          E.baseHom (u₂ : R) * pbwMonomial E.gen (α + β) + e₂ := by rw [← hαβ]; simp [e₂]
      have hdiff : pbwMonomial E.gen α * pbwMonomial E.gen β -
          E.baseHom (u : R) * pbwMonomial E.gen (α + β) =
          E.baseHom (E.sigma i (u₁ : R)) * e₂ +
            E.baseHom (E.delta i (u₁ : R)) * pbwMonomial E.gen (α' + β) + E.gen i * e₁ := by
        rw [hmon, mul_assoc, h1, mul_add, ← mul_assoc, E.comm_base, add_mul, mul_assoc,
          h2, mul_add, ← mul_assoc, ← map_mul]
        change _ - E.baseHom (E.sigma i (u₁ : R) * (u₂ : R)) * _ = _; abel
      rw [hdiff, show k + 1 + totalDeg β = k + totalDeg β + 1 by omega]
      refine add_mem (add_mem (E.baseHom_mul_mem_strictFiltSubgroup _ ?_) ?_)
        (E.gen_mul_mem_strictFiltSubgroup i herr₁)
      · rw [totalDeg_add, hα'] at herr₂; exact herr₂
      · rw [E.strictFiltSubgroup_succ]
        have hm := E.degreeComp_le_filtSubgroup _
          (E.baseHom_mul_pbwMonomial_mem_degreeComp (E.delta i (u₁ : R)) (α' + β))
        rwa [totalDeg_add, hα'] at hm
  exact aux (totalDeg α) α rfl

end BijectiveSkewPBWExtension


/-! ### Concrete instantiation on univariate polynomials -/

/-- The univariate polynomial ring `Polynomial R` over any ring `R` is a 1-variable bijective
skew PBW extension of `R`. -/
def polynomialExtension (R : Type u) [Ring R] :
    BijectiveSkewPBWExtension R (Polynomial R) 1 where
  baseHom := Polynomial.C
  smul_eq_mul r _ := Polynomial.smul_eq_C_mul r
  gen _ := Polynomial.X
  basis := (Polynomial.basisMonomials R).reindex (Equiv.funUnique (Fin 1) ℕ).symm
  basis_apply α := by simp [pbwMonomial_def, List.finRange_succ, Polynomial.X_pow_eq_monomial]
  sigma _ := RingEquiv.refl R
  delta _ _ := 0
  comm_base _ r := by simp [Polynomial.X_mul_C]
  qUnit i j hij := absurd hij (by omega)
  comm_gen i j hij := absurd hij (by omega)

@[simp] theorem polynomialExtension_baseHom (R : Type u) [Ring R] :
    (polynomialExtension R).baseHom = Polynomial.C := by rfl

@[simp] theorem polynomialExtension_gen (R : Type u) [Ring R] (i : Fin 1) :
    (polynomialExtension R).gen i = Polynomial.X := by rfl

@[simp] theorem polynomialExtension_sigma (R : Type u) [Ring R] (i : Fin 1) :
    (polynomialExtension R).sigma i = RingEquiv.refl R := by rfl

end PaperLib.SkewPBW

end
