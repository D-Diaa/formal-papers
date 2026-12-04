module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Term Exponents and Speh Residual Segments on All-Rank $\mathrm{GL}_n(\mathbb{A}_F)$

This module formalizes Langlands' parabolic constant-term criterion and the Moeglin--Waldspurger
constant-term exponent geometry separating cuspidal automorphic representations from iterated
Eisenstein residues $\Delta(\sigma, d)$ on $\mathrm{GL}_n(\mathbb{A}_F)$ ($n = r d \ge 2$) over an
arbitrary number field $F$, following C. Moeglin and J.-L. Waldspurger (1989), *Le spectre résiduel
de $\mathrm{GL}(n)$*, Ann. Sci. École Norm. Sup. (4) 22, 605--674, and J. Arthur (2013), *The
Endoscopic Classification of Representations: Orthogonal and Symplectic Groups*, Amer. Math. Soc.
Colloq. Publ. 61, §§1.2--1.4.

## Main declarations

- `AutomorphicForm.IsProperLeviPartition`, `AutomorphicForm.leviBlockParabolic`,
  `AutomorphicForm.leviBlockUnipotent`, `AutomorphicForm.uniformBlockMap`,
  `AutomorphicForm.spehDiagBlock`, `AutomorphicForm.leviDetTwistChar`
- `AutomorphicForm.unipotentConstantTerm`, `AutomorphicForm.IsUnipotentCuspidal`,
  `AutomorphicForm.adelicConstantTerm`, `AutomorphicForm.cornerDipoleCuspFun`,
  `AutomorphicForm.isUnipotentCuspidal_cornerDipoleCuspFun`
- `AutomorphicForm.spehExponent`, `AutomorphicForm.exponentPrefixSum`,
  `AutomorphicForm.InLanglandsObtuseCone`, `AutomorphicForm.exponentPrefixSum_spehExponent`,
  `AutomorphicForm.inLanglandsObtuseCone_spehExponent`,
  `AutomorphicForm.not_inLanglandsObtuseCone_rev_spehExponent`,
  `AutomorphicForm.eq_spehExponent_of_zero_sum_unit_step`
- `AutomorphicForm.CuspAutomorphicRep`, `AutomorphicForm.IsNormalizedCuspRep`,
  `AutomorphicForm.SpehSegment`, `AutomorphicForm.SpehSegment.IsCuspidalSegment`,
  `AutomorphicForm.SpehSegment.IsResidualSegment`,
  `AutomorphicForm.SpehSegment.cuspRank_and_segLength_eq_of_totalRank_and_leadingExponent_eq`,
  `AutomorphicForm.gl3DyadicCuspRepQ`, `AutomorphicForm.gl4SpehResidualSegmentQ`,
  `AutomorphicForm.gl6SpehResidualSegmentQ`

-/

@[expose] public section

open Finset IsDedekindDomain MeasureTheory NumberField
open scoped ENNReal Matrix.GeneralLinearGroup NumberField

namespace AutomorphicForm

/-! ### 1. Standard Block Parabolics, Uniform $(r, \dots, r)$ Partitions, and Levi Twists -/

section UniformBlockParabolic

/-- Proper standard Levi block partition predicate. -/
def IsProperLeviPartition {n k : ℕ} (b : Fin n → Fin k) : Prop :=
  2 ≤ k ∧ Monotone b ∧ Function.Surjective b
/-- Unfolding iff for `IsProperLeviPartition`. -/
@[scoped simp] theorem isProperLeviPartition_iff {n k : ℕ} (b : Fin n → Fin k) :
    IsProperLeviPartition b ↔ 2 ≤ k ∧ Monotone b ∧ Function.Surjective b := Iff.rfl

private lemma blockUpper_mul_eq_zero {n k : ℕ} (b : Fin n → Fin k) {A : Type*} [CommRing A]
    {M₁ M₂ : Matrix (Fin n) (Fin n) A} (h₁ : ∀ i j, b j < b i → M₁ i j = 0)
    (h₂ : ∀ i j, b j < b i → M₂ i j = 0) (i j : Fin n) (hij : b j < b i) :
    (M₁ * M₂) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases him : b m < b i
  · rw [h₁ i m him, zero_mul]
  · rw [h₂ m j (lt_of_lt_of_le hij (not_lt.mp him)), mul_zero]

private lemma blockUnitri_mul_diag {n k : ℕ} (b : Fin n → Fin k) {A : Type*} [CommRing A]
    {M₁ M₂ : Matrix (Fin n) (Fin n) A}
    (hd₁ : ∀ i j, b i = b j → M₁ i j = (1 : Matrix (Fin n) (Fin n) A) i j)
    (hl₁ : ∀ i j, b j < b i → M₁ i j = 0)
    (hd₂ : ∀ i j, b i = b j → M₂ i j = (1 : Matrix (Fin n) (Fin n) A) i j)
    (hl₂ : ∀ i j, b j < b i → M₂ i j = 0) (i j : Fin n) (hij : b i = b j) :
    (M₁ * M₂) i j = (1 : Matrix (Fin n) (Fin n) A) i j := by
  suffices hsum :
      ∑ m : Fin n, M₁ i m * M₂ m j =
        ∑ m : Fin n, (1 : Matrix (Fin n) (Fin n) A) i m * (1 : Matrix (Fin n) (Fin n) A) m j by
    rw [Matrix.mul_apply, hsum, ← Matrix.mul_apply, mul_one]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rcases lt_trichotomy (b m) (b i) with hlt | heq | hgt
  · have hI : (1 : Matrix (Fin n) (Fin n) A) i m = 0 :=
      Matrix.one_apply_ne fun h ↦ hlt.ne (congrArg b h.symm)
    rw [hl₁ i m hlt, hI, zero_mul, zero_mul]
  · rw [hd₁ i m heq.symm, hd₂ m j (heq.trans hij)]
  · have hI : (1 : Matrix (Fin n) (Fin n) A) m j = 0 :=
      Matrix.one_apply_ne fun h ↦ (hij ▸ hgt).ne' (congrArg b h)
    rw [hl₂ m j (hij ▸ hgt), hI, mul_zero, mul_zero]
/-- Upper block-parabolic subgroup $P_b(A)$. -/
def leviBlockParabolic {n k : ℕ} (b : Fin n → Fin k) (A : Type*) [CommRing A] :
    Subgroup (GL (Fin n) A) :=
  ⟨⟨⟨{g | (∀ i j, b j < b i → g.val i j = 0) ∧
      ∀ i j, b j < b i → (g⁻¹).val i j = 0},
    fun {g₁ g₂} hg₁ hg₂ ↦ by
      refine ⟨blockUpper_mul_eq_zero b hg₁.1 hg₂.1, fun i j hij ↦ ?_⟩
      rw [mul_inv_rev, Units.val_mul]
      exact blockUpper_mul_eq_zero b hg₂.2 hg₁.2 i j hij⟩,
    ⟨fun _ _ hij ↦ Matrix.one_apply_ne (fun h ↦ lt_irrefl _ (h ▸ hij)),
      fun _ _ hij ↦ by
        rw [inv_one]
        exact Matrix.one_apply_ne (fun h ↦ lt_irrefl _ (h ▸ hij))⟩⟩,
    fun {_} hg ↦ ⟨hg.2, by simpa using hg.1⟩⟩
/-- Membership iff for `leviBlockParabolic`. -/
@[scoped simp]
theorem mem_leviBlockParabolic_iff {n k : ℕ} {b : Fin n → Fin k} {A : Type*} [CommRing A]
    {g : GL (Fin n) A} :
    g ∈ leviBlockParabolic b A ↔
      (∀ i j, b j < b i → g.val i j = 0) ∧ ∀ i j, b j < b i → (g⁻¹).val i j = 0 := Iff.rfl
/-- Unipotent radical $N_b(A) \le \mathrm{GL}_n(A)$. -/
def leviBlockUnipotent {n k : ℕ} (b : Fin n → Fin k) (A : Type*) [CommRing A] :
    Subgroup (GL (Fin n) A) :=
  ⟨⟨⟨{u |
      (∀ i j, b i = b j → u.val i j = (1 : Matrix (Fin n) (Fin n) A) i j) ∧
      (∀ i j, b j < b i → u.val i j = 0) ∧
      (∀ i j, b i = b j → (u⁻¹).val i j = (1 : Matrix (Fin n) (Fin n) A) i j) ∧
      ∀ i j, b j < b i → (u⁻¹).val i j = 0},
    fun {u₁ u₂} ha hb ↦ by
      rcases ha with ⟨ha1, ha2, ha3, ha4⟩
      rcases hb with ⟨hb1, hb2, hb3, hb4⟩
      refine ⟨blockUnitri_mul_diag b ha1 ha2 hb1 hb2, blockUpper_mul_eq_zero b ha2 hb2,
        fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
      · rw [mul_inv_rev, Units.val_mul]
        exact blockUnitri_mul_diag b hb3 hb4 ha3 ha4 i j hij
      · rw [mul_inv_rev, Units.val_mul]
        exact blockUpper_mul_eq_zero b hb4 ha4 i j hij⟩,
    ⟨fun _ _ _ ↦ rfl,
      fun _ _ hij ↦ Matrix.one_apply_ne (fun h ↦ lt_irrefl _ (h ▸ hij)),
      fun _ _ _ ↦ by
        rw [inv_one]
        rfl,
      fun _ _ hij ↦ by
        rw [inv_one]
        exact Matrix.one_apply_ne (fun h ↦ lt_irrefl _ (h ▸ hij))⟩⟩,
    fun {_} hu ↦ by
      rcases hu with ⟨h1, h2, h3, h4⟩
      exact ⟨h3, h4, by simpa using h1, by simpa using h2⟩⟩
/-- Membership iff for `leviBlockUnipotent`. -/
@[scoped simp]
theorem mem_leviBlockUnipotent_iff {n k : ℕ} {b : Fin n → Fin k} {A : Type*} [CommRing A]
    {u : GL (Fin n) A} :
    u ∈ leviBlockUnipotent b A ↔
      (∀ i j, b i = b j → u.val i j = (1 : Matrix (Fin n) (Fin n) A) i j) ∧
      (∀ i j, b j < b i → u.val i j = 0) ∧
      (∀ i j, b i = b j → (u⁻¹).val i j = (1 : Matrix (Fin n) (Fin n) A) i j) ∧
      ∀ i j, b j < b i → (u⁻¹).val i j = 0 := Iff.rfl
/-- Inclusion $N_b(A) \le P_b(A)$. -/
theorem leviBlockUnipotent_le_parabolic {n k : ℕ} (b : Fin n → Fin k) (A : Type*) [CommRing A] :
    leviBlockUnipotent b A ≤ leviBlockParabolic b A :=
  fun _ hu ↦ ⟨hu.2.1, hu.2.2.2⟩
/-- Block coordinate $\iota_{r, d}(m, c) = m r + c$. -/
def spehBlockIndex (r d : ℕ) (m : Fin d) (c : Fin r) : Fin (r * d) :=
  ⟨m.1 * r + c.1, by
    have hm : (m.1 + 1) * r ≤ d * r := Nat.mul_le_mul_right r m.2
    have hc : c.1 < r := c.2
    nlinarith⟩
/-- Value of `spehBlockIndex`. -/
@[scoped simp] theorem spehBlockIndex_val (r d : ℕ) (m : Fin d) (c : Fin r) :
    (spehBlockIndex r d m c).1 = m.1 * r + c.1 := rfl
/-- Uniform $(r, \dots, r)$ block map $i \mapsto \lfloor i / r \rfloor$. -/
def uniformBlockMap (r d : ℕ) (i : Fin (r * d)) : Fin d :=
  ⟨i.1 / r, Nat.div_lt_of_lt_mul i.2⟩
/-- Coordinate value of `uniformBlockMap`. -/
@[scoped simp] theorem uniformBlockMap_apply (r d : ℕ) (i : Fin (r * d)) :
    (uniformBlockMap r d i).1 = i.1 / r := rfl
/-- `spehBlockIndex` maps intra-block coordinates of block $m$ to fiber $m$. -/
@[scoped simp] theorem uniformBlockMap_spehBlockIndex {r d : ℕ} (m : Fin d) (c : Fin r) :
    uniformBlockMap r d (spehBlockIndex r d m c) = m := by
  have hr : 0 < r := Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (h ▸ c))
  ext
  rw [uniformBlockMap_apply, spehBlockIndex_val, add_comm, Nat.add_mul_div_right _ _ hr,
    Nat.div_eq_of_lt c.2, zero_add]
/-- For $r \ge 1$, `uniformBlockMap r d` is proper iff $2 \le d$. -/
theorem isProperLeviPartition_uniformBlockMap {r d : ℕ} (hr : 0 < r) :
    IsProperLeviPartition (uniformBlockMap r d) ↔ 2 ≤ d := by
  rw [isProperLeviPartition_iff]
  refine ⟨fun h ↦ h.1, fun hd ↦ ⟨hd, fun _ _ hij ↦ Nat.div_le_div_right hij, fun m ↦ ?_⟩⟩
  exact ⟨spehBlockIndex r d m ⟨0, hr⟩, uniformBlockMap_spehBlockIndex m ⟨0, hr⟩⟩
/-- Closed $(2, 2)$ block map on $\mathrm{GL}_4$. -/
def gl4TwoBlockMap : Fin 4 → Fin 2 := uniformBlockMap 2 2
/-- Closed $(2, 2, 2)$ Levi block map on $\mathrm{GL}_6$. -/
def gl6ThreeBlockMap : Fin 6 → Fin 3 := uniformBlockMap 2 3
/-- `gl4TwoBlockMap` is proper. -/
theorem isProperLeviPartition_gl4TwoBlockMap : IsProperLeviPartition gl4TwoBlockMap :=
  (isProperLeviPartition_uniformBlockMap (r := 2) (d := 2) (by decide)).mpr (by decide)
/-- `gl6ThreeBlockMap` is proper. -/
theorem isProperLeviPartition_gl6ThreeBlockMap : IsProperLeviPartition gl6ThreeBlockMap :=
  (isProperLeviPartition_uniformBlockMap (r := 2) (d := 3) (by decide)).mpr (by decide)
/-- At $d = 1$, `uniformBlockMap r 1` is not proper. -/
theorem not_isProperLeviPartition_uniformBlockMap_one {r : ℕ} (hr : 0 < r) :
    ¬ IsProperLeviPartition (uniformBlockMap r 1) := by
  rw [isProperLeviPartition_uniformBlockMap hr]
  omega
/-- Extraction $M^{[m]} \in \mathrm{M}_r(A)$ of the $m$-th $r \times r$ diagonal Levi block. -/
def spehDiagBlock {r d : ℕ} {A : Type*} (M : Matrix (Fin (r * d)) (Fin (r * d)) A)
    (m : Fin d) : Matrix (Fin r) (Fin r) A :=
  Matrix.of fun k₁ k₂ ↦ M (spehBlockIndex r d m k₁) (spehBlockIndex r d m k₂)
/-- Entry evaluation of `spehDiagBlock`. -/
@[scoped simp]
theorem spehDiagBlock_apply {r d : ℕ} {A : Type*} (M : Matrix (Fin (r * d)) (Fin (r * d)) A)
    (m : Fin d) (k₁ k₂ : Fin r) :
    spehDiagBlock M m k₁ k₂ = M (spehBlockIndex r d m k₁) (spehBlockIndex r d m k₂) := rfl

private lemma spehBlockIndex_injective {r d : ℕ} (m : Fin d) :
    Function.Injective (spehBlockIndex r d m) := fun _ _ h ↦ by
  have hv := congrArg Fin.val h
  dsimp [spehBlockIndex] at hv
  ext
  omega
/-- Each $r \times r$ diagonal block of $I_{r d}$ is $I_r$. -/
@[scoped simp] theorem spehDiagBlock_one {r d : ℕ} {A : Type*} [CommRing A] (m : Fin d) :
    spehDiagBlock (1 : Matrix (Fin (r * d)) (Fin (r * d)) A) m = 1 := by
  ext k₁ k₂
  rw [spehDiagBlock_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    simp
  · rw [Matrix.one_apply_ne (fun h ↦ hk (spehBlockIndex_injective m h)), Matrix.one_apply_ne hk]
/-- Every unipotent $u \in N_{r, d}(A)$ has identity diagonal blocks $u^{[m]} = I_r$. -/
theorem spehDiagBlock_of_mem_unipotent {r d : ℕ} {A : Type*} [CommRing A]
    {u : GL (Fin (r * d)) A} (hu : u ∈ leviBlockUnipotent (uniformBlockMap r d) A) (m : Fin d) :
    spehDiagBlock u.val m = 1 := by
  rw [mem_leviBlockUnipotent_iff] at hu
  ext k₁ k₂
  rw [spehDiagBlock_apply]
  have hblk : uniformBlockMap r d (spehBlockIndex r d m k₁) =
      uniformBlockMap r d (spehBlockIndex r d m k₂) := by simp
  exact (hu.1 _ _ hblk).trans
    (congrFun (congrFun (spehDiagBlock_one (r := r) (d := d) (A := A) m) k₁) k₂)
/-- Block-diagonal projection $p \mapsto p^{[m]}$ is multiplicative on $P_{r, d}(A)$. -/
theorem spehDiagBlock_parabolic_mul {r d : ℕ} (hr : 0 < r) {A : Type*} [CommRing A]
    {p₁ p₂ : GL (Fin (r * d)) A}
    (hp₁ : p₁ ∈ leviBlockParabolic (uniformBlockMap r d) A)
    (hp₂ : p₂ ∈ leviBlockParabolic (uniformBlockMap r d) A) (m : Fin d) :
    spehDiagBlock (p₁ * p₂).val m = spehDiagBlock p₁.val m * spehDiagBlock p₂.val m := by
  rw [mem_leviBlockParabolic_iff] at hp₁ hp₂
  ext k₁ k₂
  rw [spehDiagBlock_apply, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply]
  have hsub :
      ∑ idx : Fin (r * d),
        p₁.val (spehBlockIndex r d m k₁) idx * p₂.val idx (spehBlockIndex r d m k₂) =
      ∑ idx : Fin (r * d) with uniformBlockMap r d idx = m,
        p₁.val (spehBlockIndex r d m k₁) idx * p₂.val idx (spehBlockIndex r d m k₂) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hidx ↦ ?_
    rw [Finset.mem_filter] at hidx
    rcases lt_or_gt_of_ne (fun h ↦ hidx ⟨Finset.mem_univ idx, h⟩) with hlt | hgt
    · have hlt' : uniformBlockMap r d idx < uniformBlockMap r d (spehBlockIndex r d m k₁) := by
        rwa [uniformBlockMap_spehBlockIndex]
      rw [hp₁.1 _ _ hlt', zero_mul]
    · have hgt' : uniformBlockMap r d (spehBlockIndex r d m k₂) < uniformBlockMap r d idx := by
        rwa [uniformBlockMap_spehBlockIndex]
      rw [hp₂.1 _ _ hgt', mul_zero]
  rw [hsub]
  symm
  refine Finset.sum_bij (fun c _ ↦ spehBlockIndex r d m c)
    (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, uniformBlockMap_spehBlockIndex m c⟩)
    (fun _ _ _ _ hEq ↦ spehBlockIndex_injective m hEq) ?_ (fun _ _ ↦ rfl)
  intro idx hidx
  have hdiv : idx.1 / r = m.1 := congrArg Fin.val (Finset.mem_filter.mp hidx).2
  refine ⟨⟨idx.1 % r, Nat.mod_lt idx.1 hr⟩, Finset.mem_univ _, ?_⟩
  ext
  rw [spehBlockIndex_val, ← hdiv, mul_comm, Nat.div_add_mod]
/-- Block determinants multiply across products in $P_{r, d}(A)$. -/
theorem det_spehDiagBlock_parabolic_mul {r d : ℕ} (hr : 0 < r) {A : Type*} [CommRing A]
    {p₁ p₂ : GL (Fin (r * d)) A}
    (hp₁ : p₁ ∈ leviBlockParabolic (uniformBlockMap r d) A)
    (hp₂ : p₂ ∈ leviBlockParabolic (uniformBlockMap r d) A) (m : Fin d) :
    (spehDiagBlock (p₁ * p₂).val m).det =
      (spehDiagBlock p₁.val m).det * (spehDiagBlock p₂.val m).det := by
  rw [spehDiagBlock_parabolic_mul hr hp₁ hp₂ m, Matrix.det_mul]
/-- Block determinants of parabolic elements $p \in P_{r, d}(A)$ have $v(\det p^{[m]}) \ne 0$
under any multiplicative map $v : A \to \mathbb{R}$ with $v(1) = 1$. -/
theorem v_det_spehDiagBlock_ne_zero_of_mem_parabolic {r d : ℕ} (hr : 0 < r) {A : Type*}
    [CommRing A] {v : A → ℝ} (hv1 : v 1 = 1) (hvmul : ∀ x y : A, v (x * y) = v x * v y)
    {p : GL (Fin (r * d)) A} (hp : p ∈ leviBlockParabolic (uniformBlockMap r d) A) (m : Fin d) :
    v (spehDiagBlock p.val m).det ≠ 0 := fun h0 ↦ by
  have hp_inv : p⁻¹ ∈ leviBlockParabolic (uniformBlockMap r d) A :=
    (leviBlockParabolic (uniformBlockMap r d) A).inv_mem hp
  have hdet := det_spehDiagBlock_parabolic_mul hr hp hp_inv m
  rw [mul_inv_cancel, Units.val_one, spehDiagBlock_one, Matrix.det_one] at hdet
  have hv := congrArg v hdet
  rw [hv1, hvmul, h0, zero_mul] at hv
  exact one_ne_zero hv
/-- Levi block-determinant twist character $\chi_{v, e}(M)$. -/
noncomputable def leviDetTwistChar {r d : ℕ} {A : Type*} [CommRing A] (v : A → ℝ) (e : Fin d → ℝ)
    (M : Matrix (Fin (r * d)) (Fin (r * d)) A) : ℝ :=
  ∏ b : Fin d, |v (spehDiagBlock M b).det| ^ (e b)
/-- Definitional formula for `leviDetTwistChar`. -/
theorem leviDetTwistChar_def {r d : ℕ} {A : Type*} [CommRing A] (v : A → ℝ) (e : Fin d → ℝ)
    (M : Matrix (Fin (r * d)) (Fin (r * d)) A) :
    leviDetTwistChar v e M = ∏ b : Fin d, |v (spehDiagBlock M b).det| ^ (e b) := rfl
/-- At $I_{r d}$, `leviDetTwistChar v e 1 = 1` whenever $v(1) = 1$. -/
theorem leviDetTwistChar_one {r d : ℕ} {A : Type*} [CommRing A] {v : A → ℝ} (hv1 : v 1 = 1)
    (e : Fin d → ℝ) :
    leviDetTwistChar v e (1 : Matrix (Fin (r * d)) (Fin (r * d)) A) = 1 := by
  rw [leviDetTwistChar_def]
  refine Finset.prod_eq_one fun b _ ↦ ?_
  rw [spehDiagBlock_one, Matrix.det_one, hv1, abs_one, Real.one_rpow]
/-- Left $N_{r, d}(A)$-invariance of `leviDetTwistChar` on $P_{r, d}(A)$. -/
theorem leviDetTwistChar_unipotent_mul {r d : ℕ} (hr : 0 < r) {A : Type*} [CommRing A]
    (v : A → ℝ) (e : Fin d → ℝ) {u p : GL (Fin (r * d)) A}
    (hu : u ∈ leviBlockUnipotent (uniformBlockMap r d) A)
    (hp : p ∈ leviBlockParabolic (uniformBlockMap r d) A) :
    leviDetTwistChar v e (u * p).val = leviDetTwistChar v e p.val := by
  rw [leviDetTwistChar_def, leviDetTwistChar_def]
  have huP := leviBlockUnipotent_le_parabolic (uniformBlockMap r d) A hu
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [spehDiagBlock_parabolic_mul hr huP hp b, spehDiagBlock_of_mem_unipotent hu b, one_mul]

private lemma prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) {a : ℝ} (ha : 0 < a)
    (f : ι → ℝ) : ∏ i ∈ s, a ^ f i = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, Real.rpow_add ha, ih]
/-- Central scalar law $\chi_{v, e}(z I_{r d} M) = |v(z)|^{r \sum_b e_b} \chi_{v, e}(M)$
for matrices with non-vanishing block-determinant valuations. -/
theorem leviDetTwistChar_scalar_mul {r d : ℕ} {A : Type*} [CommRing A] {v : A → ℝ}
    (hv1 : v 1 = 1) (hvmul : ∀ x y : A, v (x * y) = v x * v y) (e : Fin d → ℝ) {z : A}
    (hz : v z ≠ 0) {M : Matrix (Fin (r * d)) (Fin (r * d)) A}
    (hM : ∀ b : Fin d, v (spehDiagBlock M b).det ≠ 0) :
    leviDetTwistChar v e (Matrix.scalar (Fin (r * d)) z * M) =
      |v z| ^ ((r : ℝ) * ∑ b : Fin d, e b) * leviDetTwistChar v e M := by
  have hv_pow : ∀ m : ℕ, v (z ^ m) = (v z) ^ m := fun m ↦ by
    induction m with
    | zero => simpa using hv1
    | succ m ih => rw [pow_succ, pow_succ, hvmul, ih]
  have hblk : ∀ b : Fin d,
      spehDiagBlock (Matrix.scalar (Fin (r * d)) z * M) b = z • spehDiagBlock M b := fun b ↦ by
    ext k₁ k₂
    simp [spehDiagBlock_apply]
  have hterm : ∀ b : Fin d,
      |v (spehDiagBlock (Matrix.scalar (Fin (r * d)) z * M) b).det| ^ (e b) =
        |v z| ^ ((r : ℝ) * e b) * |v (spehDiagBlock M b).det| ^ (e b) := fun b ↦ by
    rw [hblk b, Matrix.det_smul, Fintype.card_fin, hvmul, hv_pow r, abs_mul, abs_pow,
      Real.mul_rpow (pow_nonneg (abs_nonneg _) r) (abs_pos.mpr (hM b)).le, ← Real.rpow_natCast,
      ← Real.rpow_mul (abs_nonneg _)]
  rw [leviDetTwistChar_def, leviDetTwistChar_def]
  calc
    ∏ b : Fin d, |v (spehDiagBlock (Matrix.scalar (Fin (r * d)) z * M) b).det| ^ (e b)
        = ∏ b : Fin d, (|v z| ^ ((r : ℝ) * e b) * |v (spehDiagBlock M b).det| ^ (e b)) :=
      Finset.prod_congr rfl fun b _ ↦ hterm b
    _ = (∏ b : Fin d, |v z| ^ ((r : ℝ) * e b)) *
          ∏ b : Fin d, |v (spehDiagBlock M b).det| ^ (e b) := Finset.prod_mul_distrib
    _ = |v z| ^ ((r : ℝ) * ∑ b : Fin d, e b) *
          ∏ b : Fin d, |v (spehDiagBlock M b).det| ^ (e b) := by
      rw [prod_rpow_eq_rpow_sum Finset.univ (abs_pos.mpr hz), ← Finset.mul_sum]
/-- Zero-sum exponent tuples yield central-scalar-invariant Levi determinant twists
on matrices with non-vanishing block-determinant valuations. -/
theorem leviDetTwistChar_scalar_mul_of_sum_eq_zero {r d : ℕ} {A : Type*} [CommRing A]
    {v : A → ℝ} (hv1 : v 1 = 1) (hvmul : ∀ x y : A, v (x * y) = v x * v y) {e : Fin d → ℝ}
    (hsum : ∑ b : Fin d, e b = 0) {z : A} (hz : v z ≠ 0)
    {M : Matrix (Fin (r * d)) (Fin (r * d)) A}
    (hM : ∀ b : Fin d, v (spehDiagBlock M b).det ≠ 0) :
    leviDetTwistChar v e (Matrix.scalar (Fin (r * d)) z * M) = leviDetTwistChar v e M := by
  rw [leviDetTwistChar_scalar_mul hv1 hvmul e hz hM, hsum, mul_zero, Real.rpow_zero, one_mul]

end UniformBlockParabolic

/-! ### 2. Parabolic Constant-Term Operators, Adelic Quotients, and Corner Dipoles -/

section ConstantTermAndCuspidality

/-- Unipotent constant-term operator $\int_{N_b(A)} \varphi(u g)\,\mathrm{d}\mu(u)$. -/
noncomputable def unipotentConstantTerm {n k : ℕ} {A : Type*} [CommRing A] (b : Fin n → Fin k)
    [MeasurableSpace (leviBlockUnipotent b A)] (μ : Measure (leviBlockUnipotent b A))
    (φ : GL (Fin n) A → ℂ) (g : GL (Fin n) A) : ℂ :=
  ∫ u : leviBlockUnipotent b A, φ (u.1 * g) ∂μ
/-- Integral formula for `unipotentConstantTerm`. -/
theorem unipotentConstantTerm_def {n k : ℕ} {A : Type*} [CommRing A] (b : Fin n → Fin k)
    [MeasurableSpace (leviBlockUnipotent b A)] (μ : Measure (leviBlockUnipotent b A))
    (φ : GL (Fin n) A → ℂ) (g : GL (Fin n) A) :
    unipotentConstantTerm b μ φ g = ∫ u : leviBlockUnipotent b A, φ (u.1 * g) ∂μ := rfl
/-- Constant term of $0$ is $0$. -/
@[scoped simp]
theorem unipotentConstantTerm_zero {n k : ℕ} {A : Type*} [CommRing A] (b : Fin n → Fin k)
    [MeasurableSpace (leviBlockUnipotent b A)] (μ : Measure (leviBlockUnipotent b A))
    (g : GL (Fin n) A) : unipotentConstantTerm b μ 0 g = 0 := by simp [unipotentConstantTerm_def]
/-- Scalar linearity of `unipotentConstantTerm`. -/
theorem unipotentConstantTerm_smul {n k : ℕ} {A : Type*} [CommRing A] (b : Fin n → Fin k)
    [MeasurableSpace (leviBlockUnipotent b A)] (μ : Measure (leviBlockUnipotent b A))
    (c : ℂ) (φ : GL (Fin n) A → ℂ) (g : GL (Fin n) A) :
    unipotentConstantTerm b μ (c • φ) g = c * unipotentConstantTerm b μ φ g := by
  simp only [unipotentConstantTerm_def, Pi.smul_apply, smul_eq_mul, integral_const_mul]
/-- Probability measures reproduce left-$N_b(A)$-invariant functions. -/
theorem unipotentConstantTerm_of_leftInvariant {n k : ℕ} {A : Type*} [CommRing A]
    (b : Fin n → Fin k) [MeasurableSpace (leviBlockUnipotent b A)]
    (μ : Measure (leviBlockUnipotent b A)) [IsProbabilityMeasure μ]
    {ψ : GL (Fin n) A → ℂ} (hψ : ∀ u ∈ leviBlockUnipotent b A, ∀ g, ψ (u * g) = ψ g)
    (g : GL (Fin n) A) : unipotentConstantTerm b μ ψ g = ψ g := by
  rw [unipotentConstantTerm_def]
  have hcongr : (fun u : leviBlockUnipotent b A ↦ ψ (u.1 * g)) = fun _ ↦ ψ g :=
    funext fun u ↦ hψ u.1 u.2 g
  rw [hcongr, integral_const, probReal_univ, one_smul]
/-- Right-invariant unipotent measures make `unipotentConstantTerm` left-$N_b(A)$-invariant. -/
theorem unipotentConstantTerm_unipotent_mul_left {n k : ℕ} {A : Type*} [CommRing A]
    (b : Fin n → Fin k) [MeasurableSpace (leviBlockUnipotent b A)]
    [MeasurableMul (leviBlockUnipotent b A)]
    (μ : Measure (leviBlockUnipotent b A)) [μ.IsMulRightInvariant]
    (φ : GL (Fin n) A → ℂ) (u₀ : leviBlockUnipotent b A) (g : GL (Fin n) A) :
    unipotentConstantTerm b μ φ (u₀.1 * g) = unipotentConstantTerm b μ φ g := by
  rw [unipotentConstantTerm_def, unipotentConstantTerm_def]
  have hassoc : (fun u : leviBlockUnipotent b A ↦ φ (u.1 * (u₀.1 * g))) =
      fun u : leviBlockUnipotent b A ↦ φ ((u * u₀).1 * g) :=
    funext fun u ↦ by rw [Subgroup.coe_mul, mul_assoc]
  rw [hassoc, integral_mul_right_eq_self (fun v : leviBlockUnipotent b A ↦ φ (v.1 * g)) u₀]
/-- Idempotence $\mathcal{C}_{b, \mu} \circ \mathcal{C}_{b, \mu} = \mathcal{C}_{b, \mu}$. -/
theorem unipotentConstantTerm_idem {n k : ℕ} {A : Type*} [CommRing A]
    (b : Fin n → Fin k) [MeasurableSpace (leviBlockUnipotent b A)]
    [MeasurableMul (leviBlockUnipotent b A)]
    (μ : Measure (leviBlockUnipotent b A)) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (φ : GL (Fin n) A → ℂ) (g : GL (Fin n) A) :
    unipotentConstantTerm b μ (unipotentConstantTerm b μ φ) g = unipotentConstantTerm b μ φ g :=
  unipotentConstantTerm_of_leftInvariant b μ
    (fun u hu x ↦ unipotentConstantTerm_unipotent_mul_left b μ φ ⟨u, hu⟩ x) g
/-- Diagonal group embedding $\mathrm{GL}_n(F) \to \mathrm{GL}_n(\mathbb{A}_F)$. -/
noncomputable def adelicGLDiagHom (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    GL (Fin n) F →* GL (Fin n) (AdeleRing (𝓞 F) F) :=
  Units.map (RingHom.mapMatrix (algebraMap F (AdeleRing (𝓞 F) F))).toMonoidHom
/-- Rational unipotent subgroup $N_b(F) \le N_b(\mathbb{A}_F)$. -/
noncomputable def adelicRationalUnipotentSubgroup (F : Type*) [Field F] [NumberField F] {n k : ℕ}
    (b : Fin n → Fin k) : Subgroup (leviBlockUnipotent b (AdeleRing (𝓞 F) F)) :=
  ((leviBlockUnipotent b F).map (adelicGLDiagHom F n)).subgroupOf
    (leviBlockUnipotent b (AdeleRing (𝓞 F) F))
/-- Adelic unipotent quotient $N_b(F) \backslash N_b(\mathbb{A}_F)$. -/
noncomputable abbrev adelicUnipotentQuotient (F : Type*) [Field F] [NumberField F] {n k : ℕ}
    (b : Fin n → Fin k) :=
  Quotient (QuotientGroup.rightRel (adelicRationalUnipotentSubgroup F b))
/-- Coset integrand $\dot{u} \mapsto \Phi(u_{\mathrm{out}} g)$ on $Q_b(F)$. -/
noncomputable def adelicConstantTermIntegrand (F : Type*) [Field F] [NumberField F] {n k : ℕ}
    (b : Fin n → Fin k) (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (z : adelicUnipotentQuotient F b) : ℂ :=
  Φ ((Quotient.out z).1 * g)
/-- Adelic parabolic constant term $\Phi_b(g)$ on $\mathrm{GL}_n(\mathbb{A}_F)$. -/
noncomputable def adelicConstantTerm (F : Type*) [Field F] [NumberField F] {n k : ℕ}
    (b : Fin n → Fin k) [MeasurableSpace (adelicUnipotentQuotient F b)]
    (μQ : Measure (adelicUnipotentQuotient F b)) (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) : ℂ :=
  ∫ z : adelicUnipotentQuotient F b, adelicConstantTermIntegrand F b Φ g z ∂μQ
/-- Integral formula for `adelicConstantTerm`. -/
theorem adelicConstantTerm_def (F : Type*) [Field F] [NumberField F] {n k : ℕ}
    (b : Fin n → Fin k) [MeasurableSpace (adelicUnipotentQuotient F b)]
    (μQ : Measure (adelicUnipotentQuotient F b)) (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    adelicConstantTerm F b μQ Φ g =
      ∫ z : adelicUnipotentQuotient F b, adelicConstantTermIntegrand F b Φ g z ∂μQ := rfl
/-- Adelic constant-term reproduction on left-$N_b(\mathbb{A}_F)$-invariant functions. -/
theorem adelicConstantTerm_of_leftUnipotentInvariant (F : Type*) [Field F] [NumberField F]
    {n k : ℕ} (b : Fin n → Fin k) [MeasurableSpace (adelicUnipotentQuotient F b)]
    (μQ : Measure (adelicUnipotentQuotient F b)) [IsProbabilityMeasure μQ]
    {Ψ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ}
    (hΨ : ∀ u ∈ leviBlockUnipotent b (AdeleRing (𝓞 F) F), ∀ g, Ψ (u * g) = Ψ g)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    adelicConstantTerm F b μQ Ψ g = Ψ g := by
  rw [adelicConstantTerm_def]
  have hconst : adelicConstantTermIntegrand F b Ψ g = fun _ ↦ Ψ g :=
    funext fun z ↦ hΨ (Quotient.out z).1 (Quotient.out z).2 g
  rw [hconst, integral_const, probReal_univ, one_smul]
/-- Unipotent fiber orthogonality between a zero-constant-term function and a
left-$N_b(A)$-invariant section. -/
theorem integral_unipotent_mul_conj_eq_zero {n k : ℕ} {A : Type*} [CommRing A]
    (b : Fin n → Fin k) [MeasurableSpace (leviBlockUnipotent b A)]
    (μ : Measure (leviBlockUnipotent b A)) {φ ψ : GL (Fin n) A → ℂ} {g : GL (Fin n) A}
    (hφ : unipotentConstantTerm b μ φ g = 0)
    (hψ : ∀ u ∈ leviBlockUnipotent b A, ψ (u * g) = ψ g) :
    ∫ u : leviBlockUnipotent b A, φ (u.1 * g) * starRingEnd ℂ (ψ (u.1 * g)) ∂μ = 0 := by
  have hcongr : (fun u : leviBlockUnipotent b A ↦ φ (u.1 * g) * starRingEnd ℂ (ψ (u.1 * g))) =
      fun u : leviBlockUnipotent b A ↦ φ (u.1 * g) * starRingEnd ℂ (ψ g) :=
    funext fun u ↦ by rw [hψ u.1 u.2]
  rw [hcongr, integral_mul_const, ← unipotentConstantTerm_def, hφ, zero_mul]
/-- Adelic unipotent quotient orthogonality against left-$N_b(\mathbb{A}_F)$-invariant sections. -/
theorem integral_adelicConstantTerm_mul_conj_eq_zero (F : Type*) [Field F] [NumberField F]
    {n k : ℕ} (b : Fin n → Fin k) [MeasurableSpace (adelicUnipotentQuotient F b)]
    (μQ : Measure (adelicUnipotentQuotient F b))
    {φ Ψ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} {g : GL (Fin n) (AdeleRing (𝓞 F) F)}
    (hφ : adelicConstantTerm F b μQ φ g = 0)
    (hΨ : ∀ u ∈ leviBlockUnipotent b (AdeleRing (𝓞 F) F), Ψ (u * g) = Ψ g) :
    ∫ z : adelicUnipotentQuotient F b,
      adelicConstantTermIntegrand F b φ g z *
        starRingEnd ℂ (adelicConstantTermIntegrand F b Ψ g z) ∂μQ = 0 := by
  have hcongr :
      (fun z ↦ adelicConstantTermIntegrand F b φ g z *
          starRingEnd ℂ (adelicConstantTermIntegrand F b Ψ g z)) =
        fun z ↦ adelicConstantTermIntegrand F b φ g z * starRingEnd ℂ (Ψ g) := by
    ext z
    have hz : adelicConstantTermIntegrand F b Ψ g z = Ψ g :=
      hΨ (Quotient.out z).1 (Quotient.out z).2
    rw [hz]
  rw [hcongr, integral_mul_const, ← adelicConstantTerm_def, hφ, zero_mul]
/-- Langlands parabolic-cuspidality predicate across all proper Levi block partitions. -/
def IsUnipotentCuspidal {n : ℕ} {A : Type*} [CommRing A]
    {ms : ∀ (k : ℕ) (b : Fin n → Fin k), MeasurableSpace (leviBlockUnipotent b A)}
    (μ : ∀ (k : ℕ) (b : Fin n → Fin k), @Measure (leviBlockUnipotent b A) (ms k b))
    (φ : GL (Fin n) A → ℂ) : Prop :=
  ∀ (k : ℕ) (b : Fin n → Fin k), IsProperLeviPartition b →
    ∀ g : GL (Fin n) A,
      @unipotentConstantTerm n k A inferInstance b (ms k b) (μ k b) φ g = 0
/-- Definitional equality for `IsUnipotentCuspidal`. -/
theorem isUnipotentCuspidal_def {n : ℕ} {A : Type*} [CommRing A]
    {ms : ∀ (k : ℕ) (b : Fin n → Fin k), MeasurableSpace (leviBlockUnipotent b A)}
    (μ : ∀ (k : ℕ) (b : Fin n → Fin k), @Measure (leviBlockUnipotent b A) (ms k b))
    (φ : GL (Fin n) A → ℂ) :
    IsUnipotentCuspidal μ φ =
      (∀ (k : ℕ) (b : Fin n → Fin k), IsProperLeviPartition b →
        ∀ g : GL (Fin n) A,
          @unipotentConstantTerm n k A inferInstance b (ms k b) (μ k b) φ g = 0) := rfl
/-- Equivalence characterization of `IsUnipotentCuspidal`. -/
@[scoped simp] theorem isUnipotentCuspidal_iff {n : ℕ} {A : Type*} [CommRing A]
    {ms : ∀ (k : ℕ) (b : Fin n → Fin k), MeasurableSpace (leviBlockUnipotent b A)}
    (μ : ∀ (k : ℕ) (b : Fin n → Fin k), @Measure (leviBlockUnipotent b A) (ms k b))
    (φ : GL (Fin n) A → ℂ) :
    IsUnipotentCuspidal μ φ ↔
      ∀ (k : ℕ) (b : Fin n → Fin k), IsProperLeviPartition b →
        ∀ g : GL (Fin n) A,
          @unipotentConstantTerm n k A inferInstance b (ms k b) (μ k b) φ g = 0 := Iff.rfl
/-- Scalar multiple closure of `IsUnipotentCuspidal`. -/
theorem IsUnipotentCuspidal.smul {n : ℕ} {A : Type*} [CommRing A]
    {ms : ∀ (k : ℕ) (b : Fin n → Fin k), MeasurableSpace (leviBlockUnipotent b A)}
    {μ : ∀ (k : ℕ) (b : Fin n → Fin k), @Measure (leviBlockUnipotent b A) (ms k b)}
    {φ : GL (Fin n) A → ℂ} (hφ : IsUnipotentCuspidal μ φ) (c : ℂ) :
    IsUnipotentCuspidal μ (c • φ) := fun k b hb g ↦ by
  rw [@unipotentConstantTerm_smul n k A inferInstance b (ms k b) (μ k b), hφ k b hb g, mul_zero]
/-- Right $\mathrm{GL}_n(A)$-translation closure of `IsUnipotentCuspidal`. -/
theorem IsUnipotentCuspidal.right_translate {n : ℕ} {A : Type*} [CommRing A]
    {ms : ∀ (k : ℕ) (b : Fin n → Fin k), MeasurableSpace (leviBlockUnipotent b A)}
    {μ : ∀ (k : ℕ) (b : Fin n → Fin k), @Measure (leviBlockUnipotent b A) (ms k b)}
    {φ : GL (Fin n) A → ℂ} (hφ : IsUnipotentCuspidal μ φ) (h : GL (Fin n) A) :
    IsUnipotentCuspidal μ (fun x ↦ φ (x * h)) := fun k b hb g ↦ by
  simpa only [@unipotentConstantTerm_def n k A inferInstance b (ms k b), mul_assoc] using
    hφ k b hb (g * h)
/-- Disjointness between cuspidal functions and nonzero proper constant-term functions. -/
theorem ne_of_isUnipotentCuspidal_of_constantTerm_ne_zero {n k : ℕ} {A : Type*} [CommRing A]
    {ms : ∀ (m : ℕ) (b : Fin n → Fin m), MeasurableSpace (leviBlockUnipotent b A)}
    {μ : ∀ (m : ℕ) (b : Fin n → Fin m), @Measure (leviBlockUnipotent b A) (ms m b)}
    {φ ψ : GL (Fin n) A → ℂ} (hφ : IsUnipotentCuspidal μ φ) {b : Fin n → Fin k}
    (hb : IsProperLeviPartition b) {g : GL (Fin n) A}
    (hψ : @unipotentConstantTerm n k A inferInstance b (ms k b) (μ k b) ψ g ≠ 0) :
    φ ≠ ψ := fun hEq ↦
  hψ (hEq ▸ hφ k b hb g)
/-- Every proper Levi block partition $b$ of $n \ge 2$ satisfies $b(0) < b(n - 1)$. -/
theorem blockOf_zero_lt_blockOf_last_of_isProper {n k : ℕ} (hn : 2 ≤ n)
    {b : Fin n → Fin k} (hb : IsProperLeviPartition b) :
    b ⟨0, by omega⟩ < b ⟨n - 1, by omega⟩ := by
  rcases hb with ⟨hk, hmono, hsurj⟩
  refine lt_of_le_of_ne (hmono (Nat.zero_le (n - 1))) fun hEq ↦ ?_
  have hconst : ∀ i : Fin n, b i = b ⟨0, by omega⟩ := fun i ↦
    le_antisymm ((hmono (Nat.le_sub_one_of_lt i.2)).trans_eq hEq.symm) (hmono (Nat.zero_le i.1))
  obtain ⟨i₀, hi₀⟩ := hsurj ⟨0, by omega⟩
  obtain ⟨i₁, hi₁⟩ := hsurj ⟨1, by omega⟩
  have hb01 : (⟨0, by omega⟩ : Fin k) = ⟨1, by omega⟩ := by
    rw [← hi₀, ← hi₁, hconst i₀, hconst i₁]
  have hv := congrArg Fin.val hb01
  dsimp at hv
  omega
/-- Elementary corner transvection matrix $I_n + x e_{0, n - 1}$ ($n \ge 2$). -/
def cornerTransvectionMat {n : ℕ} (hn : 2 ≤ n) {A : Type*} [CommRing A] (x : A) :
    Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j ↦ (1 : Matrix (Fin n) (Fin n) A) i j +
    if i.1 = 0 ∧ j.1 = (⟨n - 1, by omega⟩ : Fin n).1 then x else 0
/-- Additive group law for `cornerTransvectionMat` ($n \ge 2$). -/
theorem cornerTransvectionMat_mul {n : ℕ} (hn : 2 ≤ n) {A : Type*} [CommRing A] (x y : A) :
    cornerTransvectionMat hn x * cornerTransvectionMat hn y =
      cornerTransvectionMat hn (x + y) := by
  ext i j
  simp only [cornerTransvectionMat, Matrix.mul_apply, Matrix.of_apply]
  let I : Matrix (Fin n) (Fin n) A := 1
  have hsum :
      ∑ m : Fin n,
        (I i m + if i.1 = 0 ∧ m.1 = n - 1 then x else 0) *
          (I m j + if m.1 = 0 ∧ j.1 = n - 1 then y else 0) =
      ∑ m : Fin n,
        (I i m * I m j + I i m * (if m.1 = 0 ∧ j.1 = n - 1 then y else 0) +
          (if i.1 = 0 ∧ m.1 = n - 1 then x else 0) * I m j) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hzero :
        (if i.1 = 0 ∧ m.1 = n - 1 then x else 0) *
          (if m.1 = 0 ∧ j.1 = n - 1 then y else 0) = 0 := by
      by_cases hm : m.1 = 0
      · have hne : m.1 ≠ n - 1 := by omega
        simp [hne]
      · simp [hm]
    linear_combination hzero
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ m : Fin n, I i m * I m j = I i j := by rw [← Matrix.mul_apply, mul_one]
  have h2 : ∑ m : Fin n, I i m * (if m.1 = 0 ∧ j.1 = n - 1 then y else 0) =
      if i.1 = 0 ∧ j.1 = n - 1 then y else 0 := by
    rw [Finset.sum_eq_single i]
    · simp [I]
    · intro m _ hmi
      have hI : I i m = 0 := Matrix.one_apply_ne hmi.symm
      rw [hI, zero_mul]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  have h3 : ∑ m : Fin n, (if i.1 = 0 ∧ m.1 = n - 1 then x else 0) * I m j =
      if i.1 = 0 ∧ j.1 = n - 1 then x else 0 := by
    rw [Finset.sum_eq_single j]
    · simp [I]
    · intro m _ hmj
      have hI : I m j = 0 := Matrix.one_apply_ne hmj
      rw [hI, mul_zero]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  rw [h1, h2, h3]
  by_cases hij : i.1 = 0 ∧ j.1 = n - 1
  · simp [I, hij]
    ring
  · simp [I, hij]
/-- Corner root unipotent element $u_{\mathrm{cor}}(n, x) \in \mathrm{GL}_n(A)$ ($n \ge 2$). -/
def cornerUnipotentElem {n : ℕ} (hn : 2 ≤ n) {A : Type*} [CommRing A] (x : A) : GL (Fin n) A where
  val := cornerTransvectionMat hn x
  inv := cornerTransvectionMat hn (-x)
  val_inv := by
    rw [cornerTransvectionMat_mul hn, add_neg_cancel]
    ext i j
    simp [cornerTransvectionMat]
  inv_val := by
    rw [cornerTransvectionMat_mul hn, neg_add_cancel]
    ext i j
    simp [cornerTransvectionMat]
/-- `cornerUnipotentElem hn x` lies in $N_b(A)$ for every proper Levi partition $b$ ($n \ge 2$). -/
theorem cornerUnipotentElem_mem_leviBlockUnipotent {n k : ℕ} (hn : 2 ≤ n)
    {b : Fin n → Fin k} (hb : IsProperLeviPartition b) {A : Type*} [CommRing A] (x : A) :
    cornerUnipotentElem hn x ∈ leviBlockUnipotent b A := by
  have hlt0 := blockOf_zero_lt_blockOf_last_of_isProper hn hb
  have hmat : ∀ y : A,
      (∀ i j : Fin n, b i = b j →
        cornerTransvectionMat hn y i j = (1 : Matrix (Fin n) (Fin n) A) i j) ∧
      ∀ i j : Fin n, b j < b i → cornerTransvectionMat hn y i j = 0 := fun y ↦ ⟨fun i j hblk ↦ by
    have hnot : ¬ (i.1 = 0 ∧ j.1 = n - 1) := fun ⟨hi, hj⟩ ↦ by
      have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
      have hj' : j = ⟨n - 1, by omega⟩ := Fin.ext hj
      exact hlt0.ne (hi' ▸ hj' ▸ hblk)
    simp [cornerTransvectionMat, hnot], fun i j hblk ↦ by
    have hij_ne : i ≠ j := fun h ↦ hblk.ne (congrArg b h.symm)
    have hnot : ¬ (i.1 = 0 ∧ j.1 = n - 1) := fun ⟨hi, hj⟩ ↦ by
      have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
      have hj' : j = ⟨n - 1, by omega⟩ := Fin.ext hj
      exact not_lt_of_gt hlt0 (hi' ▸ hj' ▸ hblk)
    simp [cornerTransvectionMat, Matrix.one_apply_ne hij_ne, hnot]⟩
  exact ⟨(hmat x).1, (hmat x).2, (hmat (-x)).1, (hmat (-x)).2⟩
/-- Over a nontrivial ring $A$, `cornerUnipotentElem hn 1 ≠ 1` ($n \ge 2$). -/
theorem cornerUnipotentElem_ne_one {n : ℕ} (hn : 2 ≤ n) {A : Type*} [CommRing A] [Nontrivial A] :
    cornerUnipotentElem hn (1 : A) ≠ 1 := fun hEq ↦ by
  have hent := congrArg (fun g : GL (Fin n) A ↦ g.val ⟨0, by omega⟩ ⟨n - 1, by omega⟩) hEq
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  simp only [cornerUnipotentElem, cornerTransvectionMat, Matrix.of_apply, Units.val_one,
    Matrix.one_apply_ne hne, zero_add, and_self, ↓reduceIte] at hent
  exact one_ne_zero hent
/-- Corner-dipole test function
$\varphi^{\mathrm{dip}}_{n, A, h} : \mathrm{GL}_n(A) \to \mathbb{C}$. -/
noncomputable def cornerDipoleCuspFun (n : ℕ) (hn : 2 ≤ n) {A : Type*} [CommRing A] [DecidableEq A]
    (h : GL (Fin n) A) (g : GL (Fin n) A) : ℂ :=
  if g = h then 1 else if g = cornerUnipotentElem hn (1 : A) * h then -1 else 0
/-- Evaluation `cornerDipoleCuspFun n hn h h = 1`. -/
@[scoped simp] theorem cornerDipoleCuspFun_apply_self (n : ℕ) (hn : 2 ≤ n) {A : Type*} [CommRing A]
    [DecidableEq A] (h : GL (Fin n) A) :
    cornerDipoleCuspFun n hn h h = 1 := by simp [cornerDipoleCuspFun]
/-- Non-vanishing `cornerDipoleCuspFun n hn h ≠ 0`. -/
theorem cornerDipoleCuspFun_ne_zero (n : ℕ) (hn : 2 ≤ n) {A : Type*} [CommRing A] [DecidableEq A]
    (h : GL (Fin n) A) : cornerDipoleCuspFun n hn h ≠ 0 := fun hzero ↦ by
  have hev := congrFun hzero h
  rw [cornerDipoleCuspFun_apply_self, Pi.zero_apply] at hev
  exact one_ne_zero hev
/-- Normalized uniform Haar measure $|H|^{-1} \cdot \mu_{\mathrm{count}}$ on a finite space $H$. -/
noncomputable abbrev finiteSubgroupHaarMeasure (H : Type*) [MeasurableSpace H] : Measure H :=
  (Nat.card H : ℝ≥0∞)⁻¹ • Measure.count
/-- `finiteSubgroupHaarMeasure H` is a probability measure on any nonempty finite discrete space. -/
theorem isProbabilityMeasure_finiteSubgroupHaarMeasure (H : Type*) [Finite H] [Nonempty H]
    [MeasurableSpace H] :
    IsProbabilityMeasure (finiteSubgroupHaarMeasure H) := by
  refine ⟨?_⟩
  rw [finiteSubgroupHaarMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_natCard, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _)
/-- Every `cornerDipoleCuspFun n hn h` ($n \ge 2$) over a nontrivial finite commutative ring $A$ is
parabolic-cuspidal. -/
theorem isUnipotentCuspidal_cornerDipoleCuspFun {n : ℕ} (hn : 2 ≤ n) {A : Type*} [CommRing A]
    [Nontrivial A] [Finite A] [DecidableEq A]
    [∀ (k : ℕ) (b : Fin n → Fin k), MeasurableSpace (leviBlockUnipotent b A)]
    [∀ (k : ℕ) (b : Fin n → Fin k), MeasurableSingletonClass (leviBlockUnipotent b A)]
    (h : GL (Fin n) A) :
    IsUnipotentCuspidal
      (fun (k : ℕ) (b : Fin n → Fin k) ↦ finiteSubgroupHaarMeasure (leviBlockUnipotent b A))
      (cornerDipoleCuspFun n hn h) := by
  intro k b hb g
  cases nonempty_fintype (leviBlockUnipotent b A)
  rw [unipotentConstantTerm_def, integral_smul_measure, integral_count]
  suffices hsum : ∑ u : leviBlockUnipotent b A, cornerDipoleCuspFun n hn h (u.1 * g) = 0 by
    rw [hsum, smul_zero]
  let z₀ : GL (Fin n) A := cornerUnipotentElem hn (1 : A)
  have hz₀_mem : z₀ ∈ leviBlockUnipotent b A := cornerUnipotentElem_mem_leviBlockUnipotent hn hb 1
  have hz₀_ne : z₀ ≠ 1 := cornerUnipotentElem_ne_one hn
  by_cases hmem : h * g⁻¹ ∈ leviBlockUnipotent b A
  · let u₁ : leviBlockUnipotent b A := ⟨h * g⁻¹, hmem⟩
    let u₂ : leviBlockUnipotent b A :=
      ⟨z₀ * (h * g⁻¹), (leviBlockUnipotent b A).mul_mem hz₀_mem hmem⟩
    have hu12 : u₁ ≠ u₂ := fun hEq ↦ by
      have hz1 : 1 * (h * g⁻¹) = z₀ * (h * g⁻¹) := by simpa [u₁, u₂] using congrArg Subtype.val hEq
      exact hz₀_ne (mul_right_cancel hz1).symm
    have hval1 : cornerDipoleCuspFun n hn h (u₁.1 * g) = 1 := by simp [u₁]
    have hval2 : cornerDipoleCuspFun n hn h (u₂.1 * g) = -1 := by
      have hug : u₂.1 * g = z₀ * h := by simp [u₂, mul_assoc]
      have hne_zh : z₀ * h ≠ h := fun hEq ↦ hz₀_ne (mul_right_cancel (hEq.trans (one_mul h).symm))
      simp [cornerDipoleCuspFun, hug, z₀, hne_zh]
    have hother : ∀ u : leviBlockUnipotent b A, u ≠ u₁ → u ≠ u₂ →
        cornerDipoleCuspFun n hn h (u.1 * g) = 0 := fun u hu1 hu2 ↦ by
      have hne1 : u.1 * g ≠ h := fun hEq ↦ hu1 <| Subtype.ext <| by
        calc
          u.1 = (u.1 * g) * g⁻¹ := by group
          _ = h * g⁻¹ := by rw [hEq]
      have hne2 : u.1 * g ≠ z₀ * h := fun hEq ↦ hu2 <| Subtype.ext <| by
        calc
          u.1 = (u.1 * g) * g⁻¹ := by group
          _ = z₀ * (h * g⁻¹) := by rw [hEq, mul_assoc]
      simp [cornerDipoleCuspFun, z₀, hne1, hne2]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₁),
      ← Finset.add_sum_erase (Finset.univ.erase u₁) _
        (Finset.mem_erase.mpr ⟨hu12.symm, Finset.mem_univ u₂⟩)]
    have hrest :
        ∑ u ∈ (Finset.univ.erase u₁).erase u₂, cornerDipoleCuspFun n hn h (u.1 * g) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hu
      exact hother u hu.2.1 hu.1
    rw [hrest, add_zero, hval1, hval2, add_neg_cancel]
  · refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hne1 : u.1 * g ≠ h := fun hEq ↦ hmem <| by
      have huEq : h * g⁻¹ = u.1 := by
        calc
          h * g⁻¹ = (u.1 * g) * g⁻¹ := by rw [hEq]
          _ = u.1 := by group
      exact huEq ▸ u.2
    have hne2 : u.1 * g ≠ z₀ * h := fun hEq ↦ hmem <| by
      have huEq : h * g⁻¹ = z₀⁻¹ * u.1 := by
        calc
          h * g⁻¹ = z₀⁻¹ * ((z₀ * h) * g⁻¹) := by group
          _ = z₀⁻¹ * ((u.1 * g) * g⁻¹) := by rw [hEq]
          _ = z₀⁻¹ * u.1 := by group
      exact huEq ▸ (leviBlockUnipotent b A).mul_mem
        ((leviBlockUnipotent b A).inv_mem hz₀_mem) u.2
    simp [cornerDipoleCuspFun, z₀, hne1, hne2]
/-- Closed rank-$2$ corner dipole on $\mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z})$. -/
noncomputable def gl2ZMod2CornerCusp : GL (Fin 2) (ZMod 2) → ℂ :=
  cornerDipoleCuspFun 2 (by decide) 1
/-- Closed rank-$3$ corner dipole on $\mathrm{GL}_3(\mathbb{Z}/3\mathbb{Z})$. -/
noncomputable def gl3ZMod3CornerCusp : GL (Fin 3) (ZMod 3) → ℂ :=
  cornerDipoleCuspFun 3 (by decide) 1
/-- `gl2ZMod2CornerCusp` is parabolic-cuspidal. -/
theorem isUnipotentCuspidal_gl2ZMod2CornerCusp :
    IsUnipotentCuspidal
      (fun (k : ℕ) (b : Fin 2 → Fin k) ↦
        @finiteSubgroupHaarMeasure (leviBlockUnipotent b (ZMod 2)) ⊤)
      gl2ZMod2CornerCusp :=
  @isUnipotentCuspidal_cornerDipoleCuspFun 2 (by decide) (ZMod 2) _ _ _ _ ⊤
    (fun _ b ↦ @MeasurableSingletonClass.mk (leviBlockUnipotent b (ZMod 2)) ⊤ fun _ ↦ trivial) 1
/-- `gl3ZMod3CornerCusp` is parabolic-cuspidal. -/
theorem isUnipotentCuspidal_gl3ZMod3CornerCusp :
    IsUnipotentCuspidal
      (fun (k : ℕ) (b : Fin 3 → Fin k) ↦
        @finiteSubgroupHaarMeasure (leviBlockUnipotent b (ZMod 3)) ⊤)
      gl3ZMod3CornerCusp :=
  @isUnipotentCuspidal_cornerDipoleCuspFun 3 (by decide) (ZMod 3) _ _ _ _ ⊤
    (fun _ b ↦ @MeasurableSingletonClass.mk (leviBlockUnipotent b (ZMod 3)) ⊤ fun _ ↦ trivial) 1
/-- Non-cuspidality: for $n \ge 2$, the constant function $1$ on $\mathrm{GL}_{1 \cdot n}(A)$ is
not parabolic-cuspidal. -/
theorem not_isUnipotentCuspidal_const_one {n : ℕ} (hn : 2 ≤ n) {A : Type*} [CommRing A]
    [∀ (k : ℕ) (b : Fin (1 * n) → Fin k), MeasurableSpace (leviBlockUnipotent b A)]
    (μ : ∀ (k : ℕ) (b : Fin (1 * n) → Fin k), Measure (leviBlockUnipotent b A))
    [∀ (k : ℕ) (b : Fin (1 * n) → Fin k), IsProbabilityMeasure (μ k b)] :
    ¬ IsUnipotentCuspidal μ 1 := fun hcusp ↦ by
  let b₀ : Fin (1 * n) → Fin n := uniformBlockMap 1 n
  have h0 := hcusp n b₀ ((isProperLeviPartition_uniformBlockMap Nat.one_pos).mpr hn) 1
  have h1 : unipotentConstantTerm b₀ (μ n b₀) (fun _ ↦ (1 : ℂ)) 1 = 1 :=
    unipotentConstantTerm_of_leftInvariant b₀ (μ n b₀) (fun _ _ _ ↦ rfl) 1
  exact one_ne_zero (h1.symm.trans h0)

end ConstantTermAndCuspidality

/-! ### 3. Speh Residual Exponents, Positive Obtuse Cone Inequalities, and Step Rigidity -/

section SpehExponents

/-- Speh residual constant-term exponent $\nu_j(d) = (d - 1)/2 - j$. -/
noncomputable def spehExponent (d : ℕ) (j : Fin d) : ℝ := ((d : ℝ) - 1) / 2 - (j.1 : ℝ)
/-- Formula for `spehExponent`. -/
@[scoped simp] theorem spehExponent_def (d : ℕ) (j : Fin d) :
    spehExponent d j = ((d : ℝ) - 1) / 2 - (j.1 : ℝ) := rfl
/-- At $d = 1$, $\nu_0(1) = 0$. -/
@[scoped simp] theorem spehExponent_one (j : Fin 1) : spehExponent 1 j = 0 := by
  rw [spehExponent_def, Nat.lt_one_iff.mp j.2]
  norm_num
/-- Leading Speh exponent $\nu_0(d) = (d - 1)/2$. -/
@[scoped simp] theorem spehExponent_leading {d : ℕ} (hd : 0 < d) :
    spehExponent d ⟨0, hd⟩ = ((d : ℝ) - 1) / 2 := by simp [spehExponent_def]
/-- Strict positivity $\nu_0(d) > 0 \iff 2 \le d$. -/
theorem spehExponent_leading_pos_iff {d : ℕ} (hd : 0 < d) : 0 < spehExponent d ⟨0, hd⟩ ↔ 2 ≤ d := by
  rw [spehExponent_leading hd]
  refine ⟨fun hpos ↦ ?_, fun hd2 ↦ ?_⟩
  · have hd1 : (1 : ℝ) < (d : ℝ) := by linarith
    exact_mod_cast hd1
  · linarith [Nat.ofNat_le_cast (α := ℝ).mpr hd2]
/-- Trailing Speh exponent $\nu_{d - 1}(d) = (1 - d)/2$. -/
@[scoped simp] theorem spehExponent_trailing {d : ℕ} (hd : 0 < d) :
    spehExponent d ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = (1 - (d : ℝ)) / 2 := by
  rw [spehExponent_def, Nat.cast_sub hd]
  push_cast
  ring
/-- Strict negativity $\nu_{d - 1}(d) < 0 \iff 2 \le d$. -/
theorem spehExponent_trailing_neg_iff {d : ℕ} (hd : 0 < d) :
    spehExponent d ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ < 0 ↔ 2 ≤ d := by
  rw [spehExponent_trailing hd]
  refine ⟨fun hneg ↦ ?_, fun hd2 ↦ ?_⟩
  · have hd1 : (1 : ℝ) < (d : ℝ) := by linarith
    exact_mod_cast hd1
  · linarith [Nat.ofNat_le_cast (α := ℝ).mpr hd2]
/-- Unit adjacent step spacing $\nu_j(d) - \nu_{j + 1}(d) = 1$. -/
theorem spehExponent_step {d j : ℕ} (hj : j + 1 < d) :
    spehExponent d ⟨j, Nat.lt_of_succ_lt hj⟩ - spehExponent d ⟨j + 1, hj⟩ = 1 := by
  rw [spehExponent_def, spehExponent_def]
  push_cast
  ring
/-- Strict antitonicity of `spehExponent`. -/
theorem strictAnti_spehExponent (d : ℕ) : StrictAnti (spehExponent d) := fun i j hij ↦ by
  rw [spehExponent_def, spehExponent_def]
  linarith [Nat.cast_lt (α := ℝ).mpr hij]
/-- Reversal symmetry $\nu_{d - 1 - j}(d) = -\nu_j(d)$. -/
@[scoped simp] theorem spehExponent_rev {d : ℕ} (j : Fin d) :
    spehExponent d j.rev = -spehExponent d j := by
  rw [spehExponent_def, spehExponent_def, Fin.val_rev, Nat.cast_sub j.2]
  push_cast
  ring
/-- Zero-sum trace $\sum_{j = 0}^{d - 1} \nu_j(d) = 0$. -/
@[scoped simp] theorem sum_spehExponent_eq_zero (d : ℕ) : ∑ j : Fin d, spehExponent d j = 0 := by
  have hrev : ∑ j : Fin d, spehExponent d j = -∑ j : Fin d, spehExponent d j := by
    calc
      ∑ j : Fin d, spehExponent d j = ∑ j : Fin d, spehExponent d (Fin.revPerm j) :=
        (Equiv.sum_comp Fin.revPerm (spehExponent d)).symm
      _ = ∑ j : Fin d, (-spehExponent d j) := Finset.sum_congr rfl fun j _ ↦ spehExponent_rev j
      _ = -∑ j : Fin d, spehExponent d j := by simp
  linarith
/-- Partial prefix sum $S_m(e) = \sum_{j < m} e_j$. -/
noncomputable def exponentPrefixSum {d : ℕ} (e : Fin d → ℝ) (m : ℕ) : ℝ :=
  ∑ j : Fin d with j.1 < m, e j
/-- Formula for `exponentPrefixSum`. -/
theorem exponentPrefixSum_def {d : ℕ} (e : Fin d → ℝ) (m : ℕ) :
    exponentPrefixSum e m = ∑ j : Fin d with j.1 < m, e j := rfl
/-- Langlands positive obtuse Weyl-cone predicate. -/
def InLanglandsObtuseCone {d : ℕ} (e : Fin d → ℝ) : Prop :=
  (∑ j : Fin d, e j = 0) ∧ ∀ m : ℕ, 1 ≤ m → m < d → 0 < exponentPrefixSum e m
/-- Definitional equality for `InLanglandsObtuseCone`. -/
theorem inLanglandsObtuseCone_def {d : ℕ} (e : Fin d → ℝ) : InLanglandsObtuseCone e =
      ((∑ j : Fin d, e j = 0) ∧ ∀ m : ℕ, 1 ≤ m → m < d → 0 < exponentPrefixSum e m) := rfl
/-- Equivalence characterization of `InLanglandsObtuseCone`. -/
@[scoped simp] theorem inLanglandsObtuseCone_iff {d : ℕ} (e : Fin d → ℝ) : InLanglandsObtuseCone e ↔
      (∑ j : Fin d, e j = 0) ∧ ∀ m : ℕ, 1 ≤ m → m < d → 0 < exponentPrefixSum e m := Iff.rfl
/-- Closed-form prefix sum $S_m(\nu(d)) = m(d - m)/2$ for $0 \le m \le d$. -/
theorem exponentPrefixSum_spehExponent {d m : ℕ} (hm : m ≤ d) :
    exponentPrefixSum (spehExponent d) m = (m : ℝ) * ((d : ℝ) - (m : ℝ)) / 2 := by
  induction m with
  | zero => simp [exponentPrefixSum_def]
  | succ k ih =>
    let j₀ : Fin d := ⟨k, hm⟩
    have hfilt :
        ({j : Fin d | j.1 < k + 1} : Finset (Fin d)) =
          insert j₀ ({j : Fin d | j.1 < k} : Finset (Fin d)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim Or.inr (fun heq ↦ Or.inl (Fin.ext heq)),
        fun h ↦ h.elim (fun heq ↦ heq ▸ Nat.lt_succ_self k) Nat.lt_succ_of_lt⟩
    have hnotmem : j₀ ∉ ({j : Fin d | j.1 < k} : Finset (Fin d)) := by simp [j₀]
    rw [exponentPrefixSum_def, hfilt, Finset.sum_insert hnotmem, ← exponentPrefixSum_def,
      ih (Nat.le_of_lt hm), spehExponent_def]
    dsimp [j₀]
    push_cast
    ring
/-- Every Speh exponent tuple $\nu(d)$ lies in `InLanglandsObtuseCone`. -/
theorem inLanglandsObtuseCone_spehExponent (d : ℕ) : InLanglandsObtuseCone (spehExponent d) := by
  refine ⟨sum_spehExponent_eq_zero d, fun m hm1 hmd ↦ ?_⟩
  rw [exponentPrefixSum_spehExponent (Nat.le_of_lt hmd)]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hdiff_pos : (0 : ℝ) < (d : ℝ) - (m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hmd)
  positivity
/-- Positive scalar closure of `InLanglandsObtuseCone`. -/
theorem inLanglandsObtuseCone_smul_pos {d : ℕ} {e : Fin d → ℝ} (he : InLanglandsObtuseCone e)
    {c : ℝ} (hc : 0 < c) : InLanglandsObtuseCone (fun j ↦ c * e j) := by
  refine ⟨by rw [← Finset.mul_sum, he.1, mul_zero], fun m hm1 hmd ↦ ?_⟩
  rw [exponentPrefixSum_def, ← Finset.mul_sum, ← exponentPrefixSum_def]
  exact mul_pos hc (he.2 m hm1 hmd)
/-- Closed length-$3$ Speh exponent vector $(1, 0, -1)$. -/
noncomputable def spehThreeExponents : Fin 3 → ℝ := spehExponent 3
/-- Closed scaled length-$4$ obtuse-cone vector $(3, 1, -1, -3)$. -/
noncomputable def scaledSpehFourExponents : Fin 4 → ℝ := fun j ↦ 2 * spehExponent 4 j
/-- `spehThreeExponents` lies in `InLanglandsObtuseCone`. -/
theorem inLanglandsObtuseCone_spehThreeExponents : InLanglandsObtuseCone spehThreeExponents :=
  inLanglandsObtuseCone_spehExponent 3
/-- `scaledSpehFourExponents` lies in `InLanglandsObtuseCone`. -/
theorem inLanglandsObtuseCone_scaledSpehFourExponents :
    InLanglandsObtuseCone scaledSpehFourExponents :=
  inLanglandsObtuseCone_smul_pos (inLanglandsObtuseCone_spehExponent 4) zero_lt_two
/-- Reversing `spehExponent d` ($d \ge 2$) violates `InLanglandsObtuseCone`. -/
theorem not_inLanglandsObtuseCone_rev_spehExponent {d : ℕ} (hd : 2 ≤ d) :
    ¬ InLanglandsObtuseCone (fun j : Fin d ↦ spehExponent d j.rev) := fun hcone ↦ by
  have h1 := hcone.2 1 le_rfl hd
  let z₀ : Fin d := ⟨0, by omega⟩
  have hfilt : ({j : Fin d | j.1 < 1} : Finset (Fin d)) = {z₀} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj ↦ Fin.ext (Nat.lt_one_iff.mp hj), fun hEq ↦ hEq ▸ Nat.zero_lt_one⟩
  rw [exponentPrefixSum_def, hfilt, Finset.sum_singleton, spehExponent_rev,
    spehExponent_leading (by omega)] at h1
  linarith [Nat.ofNat_le_cast (α := ℝ).mpr hd]
/-- Unit-step zero-trace rigidity of `spehExponent d` ($d \ge 1$). -/
theorem eq_spehExponent_of_zero_sum_unit_step {d : ℕ} (hd : 0 < d) {e : Fin d → ℝ}
    (hsum : ∑ j : Fin d, e j = 0)
    (hstep : ∀ k : ℕ, (hk : k + 1 < d) → e ⟨k, Nat.lt_of_succ_lt hk⟩ - e ⟨k + 1, hk⟩ = 1) :
    e = spehExponent d := by
  have hformula : ∀ (k : ℕ) (hk : k < d), e ⟨k, hk⟩ = e ⟨0, hd⟩ - (k : ℝ) := fun k ↦ by
    induction k with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm1
      have hst := hstep m hm1
      have ihm := ih (Nat.lt_of_succ_lt hm1)
      push_cast
      linarith
  have hconst_diff : ∀ j : Fin d, e j - spehExponent d j = e ⟨0, hd⟩ - ((d : ℝ) - 1) / 2 :=
    fun j ↦ by
      rw [hformula j.1 j.2, spehExponent_def]
      ring
  have hsum_diff : ∑ j : Fin d, (e j - spehExponent d j) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sum_spehExponent_eq_zero, sub_zero]
  have hsum_const :
      ∑ j : Fin d, (e j - spehExponent d j) = (d : ℝ) * (e ⟨0, hd⟩ - ((d : ℝ) - 1) / 2) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hconst_diff j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have he0 : e ⟨0, hd⟩ - ((d : ℝ) - 1) / 2 = 0 :=
    (mul_eq_zero.mp (hsum_const.symm.trans hsum_diff)).resolve_left hd_ne
  ext j
  linarith [hconst_diff j]

end SpehExponents

/-! ### 4. Cuspidal Representations and Speh Segments Over Number Fields -/

section SpehSegments

/-- LRS exponent $\theta_r = 1/2 - 1/(r^2 + 1)$. -/
noncomputable def cuspLRSBound (r : ℕ) : ℝ := 1 / 2 - 1 / ((r : ℝ) ^ 2 + 1)
/-- Formula for `cuspLRSBound`. -/
theorem cuspLRSBound_def (r : ℕ) : cuspLRSBound r = 1 / 2 - 1 / ((r : ℝ) ^ 2 + 1) := rfl
/-- Nonnegativity $0 \le \theta_r$ ($r \ge 1$). -/
theorem cuspLRSBound_nonneg {r : ℕ} (hr : 1 ≤ r) : 0 ≤ cuspLRSBound r := by
  rw [cuspLRSBound_def]
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hden : (2 : ℝ) ≤ (r : ℝ) ^ 2 + 1 := by nlinarith
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hden]
/-- Local Satake, archimedean Langlands, and integral conductor parameters of a cuspidal
automorphic representation on $\mathrm{GL}_r(\mathbb{A}_F)$. -/
structure CuspAutomorphicRep (F : Type*) [Field F] [NumberField F] (r : ℕ) where
  /-- Integral arithmetic conductor ideal $\mathfrak{q}_\sigma \subseteq \mathcal{O}_F$. -/
  conductor : Ideal (𝓞 F)
  /-- Local Satake parameters $\alpha_{j, \sigma}(\mathfrak{p}) \in \mathbb{C}$. -/
  satake : HeightOneSpectrum (𝓞 F) → Fin r → ℂ
  /-- Archimedean Langlands parameters $\mu_{j, \sigma}(v) \in \mathbb{C}$. -/
  archParam : InfinitePlace F → Fin r → ℂ

namespace CuspAutomorphicRep

variable {F : Type*} [Field F] [NumberField F] {r : ℕ}

/-- Extensionality for `CuspAutomorphicRep`. -/
@[scoped ext] theorem ext {σ₁ σ₂ : CuspAutomorphicRep F r} (hc : σ₁.conductor = σ₂.conductor)
    (hs : σ₁.satake = σ₂.satake) (ha : σ₁.archParam = σ₂.archParam) : σ₁ = σ₂ := by
  cases σ₁
  cases σ₂
  dsimp at hc hs ha
  subst hc
  subst hs
  subst ha
  rfl
/-- Contragredient cuspidal representation $\sigma^\vee$. -/
noncomputable def contragredient (σ : CuspAutomorphicRep F r) : CuspAutomorphicRep F r where
  conductor := σ.conductor
  satake p j := starRingEnd ℂ (σ.satake p j)
  archParam v j := starRingEnd ℂ (σ.archParam v j)
/-- Global analytic conductor $C(\sigma)$. -/
noncomputable def analyticConductor (σ : CuspAutomorphicRep F r) : ℝ :=
  (|(NumberField.discr F : ℝ)|) ^ r * (Ideal.absNorm σ.conductor : ℝ) *
    ∏ v : InfinitePlace F, ∏ j : Fin r, (3 + ‖σ.archParam v j‖)
/-- Strict positivity $0 < C(\sigma)$ when $\mathfrak{q}_\sigma \ne \bot$. -/
theorem analyticConductor_pos (σ : CuspAutomorphicRep F r) (hc : σ.conductor ≠ ⊥) :
    0 < σ.analyticConductor := by
  rw [analyticConductor]
  have hdiscr : (0 : ℝ) < |(NumberField.discr F : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
  have hnorm_pos : (0 : ℝ) < (Ideal.absNorm σ.conductor : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hc))
  have hprod_pos : 0 < ∏ v : InfinitePlace F, ∏ j : Fin r, (3 + ‖σ.archParam v j‖) :=
    Finset.prod_pos fun v _ ↦ Finset.prod_pos fun j _ ↦ by linarith [norm_nonneg (σ.archParam v j)]
  positivity

end CuspAutomorphicRep

/-- Normalized cuspidal automorphic representation predicate. -/
def IsNormalizedCuspRep {F : Type*} [Field F] [NumberField F] {r : ℕ}
    (σ : CuspAutomorphicRep F r) : Prop :=
  0 < r ∧ σ.conductor ≠ ⊥ ∧
    (∀ p j, ‖σ.satake p j‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ cuspLRSBound r) ∧
    (∀ v j, -cuspLRSBound r ≤ (σ.archParam v j).re) ∧
    ∀ p, ¬ (σ.conductor ≤ p.asIdeal) → ∀ j, σ.satake p j ≠ 0
/-- Equivalence characterization of `IsNormalizedCuspRep`. -/
@[scoped simp] theorem isNormalizedCuspRep_iff {F : Type*} [Field F] [NumberField F] {r : ℕ}
    (σ : CuspAutomorphicRep F r) :
    IsNormalizedCuspRep σ ↔
      0 < r ∧ σ.conductor ≠ ⊥ ∧
        (∀ p j, ‖σ.satake p j‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ cuspLRSBound r) ∧
        (∀ v j, -cuspLRSBound r ≤ (σ.archParam v j).re) ∧
        ∀ p, ¬ (σ.conductor ≤ p.asIdeal) → ∀ j, σ.satake p j ≠ 0 := Iff.rfl
/-- Discrete-spectrum Speh segment $\Delta(\sigma, d)$. -/
structure SpehSegment (F : Type*) [Field F] [NumberField F] where
  /-- Rank $r$ of the underlying cuspidal representation $\sigma$. -/
  cuspRank : ℕ
  /-- Length $d$ of the Speh segment $\Delta(\sigma, d)$. -/
  segLength : ℕ
  /-- Underlying cuspidal representation $\sigma$ of $\mathrm{GL}_r(\mathbb{A}_F)$. -/
  cuspRep : CuspAutomorphicRep F cuspRank

namespace SpehSegment

variable {F : Type*} [Field F] [NumberField F]

/-- Extensionality for `SpehSegment`. -/
theorem ext {Δ₁ Δ₂ : SpehSegment F} (hr : Δ₁.cuspRank = Δ₂.cuspRank)
    (hd : Δ₁.segLength = Δ₂.segLength) (hσ : HEq Δ₁.cuspRep Δ₂.cuspRep) : Δ₁ = Δ₂ := by
  cases Δ₁
  cases Δ₂
  dsimp at hr hd hσ
  subst hr
  subst hd
  rw [eq_of_heq hσ]
/-- Ambient rank $n(\Delta) = r \cdot d$. -/
abbrev totalRank (Δ : SpehSegment F) : ℕ := Δ.cuspRank * Δ.segLength
/-- Formula for `SpehSegment.totalRank`. -/
@[scoped simp]
theorem totalRank_def (Δ : SpehSegment F) : Δ.totalRank = Δ.cuspRank * Δ.segLength := rfl
/-- Cuspidal Speh segment predicate ($d = 1$). -/
def IsCuspidalSegment (Δ : SpehSegment F) : Prop :=
  IsNormalizedCuspRep Δ.cuspRep ∧ Δ.segLength = 1
/-- Equivalence for `IsCuspidalSegment`. -/
@[scoped simp] theorem isCuspidalSegment_iff (Δ : SpehSegment F) :
    Δ.IsCuspidalSegment ↔ IsNormalizedCuspRep Δ.cuspRep ∧ Δ.segLength = 1 := Iff.rfl
/-- Residual Speh segment predicate ($d \ge 2$). -/
def IsResidualSegment (Δ : SpehSegment F) : Prop :=
  IsNormalizedCuspRep Δ.cuspRep ∧ 2 ≤ Δ.segLength
/-- Equivalence for `IsResidualSegment`. -/
@[scoped simp] theorem isResidualSegment_iff (Δ : SpehSegment F) :
    Δ.IsResidualSegment ↔ IsNormalizedCuspRep Δ.cuspRep ∧ 2 ≤ Δ.segLength := Iff.rfl
/-- Leading constant-term exponent $\nu_{\max}(\Delta) = (d - 1)/2$. -/
noncomputable def leadingExponent (Δ : SpehSegment F) : ℝ := ((Δ.segLength : ℝ) - 1) / 2
/-- Formula for `leadingExponent`. -/
@[scoped simp] theorem leadingExponent_def (Δ : SpehSegment F) :
    Δ.leadingExponent = ((Δ.segLength : ℝ) - 1) / 2 := rfl
/-- Trailing constant-term exponent $\nu_{\min}(\Delta) = (1 - d)/2$. -/
noncomputable def trailingExponent (Δ : SpehSegment F) : ℝ := (1 - (Δ.segLength : ℝ)) / 2
/-- Formula for `trailingExponent`. -/
@[scoped simp] theorem trailingExponent_def (Δ : SpehSegment F) :
    Δ.trailingExponent = (1 - (Δ.segLength : ℝ)) / 2 := rfl
/-- Constant-term exponent multiset $\mathcal{E}(\Delta)$. -/
noncomputable def exponentMultiset (Δ : SpehSegment F) : Multiset ℝ :=
  (Finset.univ : Finset (Fin Δ.segLength)).val.map (spehExponent Δ.segLength)
/-- Formula for `exponentMultiset`. -/
theorem exponentMultiset_def (Δ : SpehSegment F) : Δ.exponentMultiset =
      (Finset.univ : Finset (Fin Δ.segLength)).val.map (spehExponent Δ.segLength) := rfl
/-- Contragredient Speh segment $\Delta^\vee = \Delta(\sigma^\vee, d)$. -/
noncomputable def contragredient (Δ : SpehSegment F) : SpehSegment F where
  cuspRank := Δ.cuspRank
  segLength := Δ.segLength
  cuspRep := Δ.cuspRep.contragredient
/-- Standard cuspidal-support block assignment $u_{r, d}$. -/
def parabolicBlockMap (Δ : SpehSegment F) : Fin Δ.totalRank → Fin Δ.segLength :=
  uniformBlockMap Δ.cuspRank Δ.segLength
/-- Contragredient invariance of $\mathcal{E}$. -/
@[scoped simp] theorem exponentMultiset_contragredient (Δ : SpehSegment F) :
    Δ.contragredient.exponentMultiset = Δ.exponentMultiset := rfl
/-- Exhaustive dichotomy on normalized Speh segments ($d \ge 1$). -/
theorem isCuspidalSegment_or_isResidualSegment (Δ : SpehSegment F)
    (hσ : IsNormalizedCuspRep Δ.cuspRep) (hd : 0 < Δ.segLength) :
    Δ.IsCuspidalSegment ∨ Δ.IsResidualSegment := by
  by_cases hd1 : Δ.segLength = 1
  · exact Or.inl ⟨hσ, hd1⟩
  · exact Or.inr ⟨hσ, by omega⟩
/-- Mutual exclusivity of cuspidal and residual Speh segments. -/
theorem not_isCuspidalSegment_and_isResidualSegment (Δ : SpehSegment F) :
    ¬ (Δ.IsCuspidalSegment ∧ Δ.IsResidualSegment) := by
  rintro ⟨⟨_, hd1⟩, ⟨_, hd2⟩⟩
  omega
/-- Cuspidality iff $\nu_{\max}(\Delta) = 0$ for normalized $\sigma$. -/
theorem isCuspidalSegment_iff_leadingExponent_eq_zero (Δ : SpehSegment F)
    (hσ : IsNormalizedCuspRep Δ.cuspRep) :
    Δ.IsCuspidalSegment ↔ Δ.leadingExponent = 0 := by
  rw [isCuspidalSegment_iff, leadingExponent_def]
  refine ⟨fun h ↦ ?_, fun h0 ↦ ?_⟩
  · rw [h.2]
    norm_num
  · have hd1 : (Δ.segLength : ℝ) = 1 := by linarith
    exact ⟨hσ, by exact_mod_cast hd1⟩
/-- Residuality iff $0 < \nu_{\max}(\Delta)$ for normalized $\sigma$. -/
theorem isResidualSegment_iff_leadingExponent_pos (Δ : SpehSegment F)
    (hσ : IsNormalizedCuspRep Δ.cuspRep) :
    Δ.IsResidualSegment ↔ 0 < Δ.leadingExponent := by
  rw [isResidualSegment_iff, leadingExponent_def]
  refine ⟨fun h ↦ ?_, fun hpos ↦ ?_⟩
  · linarith [Nat.ofNat_le_cast (α := ℝ).mpr h.2]
  · have hd1 : (1 : ℝ) < (Δ.segLength : ℝ) := by linarith
    exact ⟨hσ, by exact_mod_cast hd1⟩
/-- Every residual Speh segment has ambient rank $n(\Delta) \ge 2$. -/
theorem two_le_totalRank_of_isResidualSegment {Δ : SpehSegment F} (hΔ : Δ.IsResidualSegment) :
    2 ≤ Δ.totalRank := by
  rw [totalRank_def]
  have hr : 0 < Δ.cuspRank := ((isNormalizedCuspRep_iff Δ.cuspRep).mp hΔ.1).1
  have hd : 2 ≤ Δ.segLength := hΔ.2
  nlinarith
/-- `Δ.parabolicBlockMap` is proper iff `Δ.IsResidualSegment` (for normalized $\sigma$). -/
theorem isProperLeviPartition_parabolicBlockMap_iff_isResidualSegment (Δ : SpehSegment F)
    (hσ : IsNormalizedCuspRep Δ.cuspRep) :
    IsProperLeviPartition Δ.parabolicBlockMap ↔ Δ.IsResidualSegment := by
  have hr : 0 < Δ.cuspRank := ((isNormalizedCuspRep_iff Δ.cuspRep).mp hσ).1
  rw [parabolicBlockMap, isProperLeviPartition_uniformBlockMap hr, isResidualSegment_iff]
  exact ⟨fun hd ↦ ⟨hσ, hd⟩, fun h ↦ h.2⟩
/-- Identity $2 \nu_{\max}(\Delta) + 1 = d$. -/
theorem two_mul_leadingExponent_add_one (Δ : SpehSegment F) :
    2 * Δ.leadingExponent + 1 = (Δ.segLength : ℝ) := by
  rw [leadingExponent_def]
  ring
/-- Unique recovery of $(r, d)$ from $n = r d$ and $\nu_{\max}$. -/
theorem cuspRank_and_segLength_eq_of_totalRank_and_leadingExponent_eq
    {Δ₁ Δ₂ : SpehSegment F} (hd₁ : 0 < Δ₁.segLength) (hn : Δ₁.totalRank = Δ₂.totalRank)
    (hlead : Δ₁.leadingExponent = Δ₂.leadingExponent) :
    Δ₁.cuspRank = Δ₂.cuspRank ∧ Δ₁.segLength = Δ₂.segLength := by
  have hd_real : (Δ₁.segLength : ℝ) = (Δ₂.segLength : ℝ) := by
    rw [← Δ₁.two_mul_leadingExponent_add_one, ← Δ₂.two_mul_leadingExponent_add_one, hlead]
  have hd_eq : Δ₁.segLength = Δ₂.segLength := Nat.cast_injective hd_real
  rw [totalRank_def, totalRank_def, ← hd_eq] at hn
  exact ⟨Nat.eq_of_mul_eq_mul_right hd₁ hn, hd_eq⟩

end SpehSegment

/-- Adelic constant term of the Speh Levi twist at $1 \in \mathrm{GL}_{r d}(\mathbb{A}_F)$
equals $1 \ne 0$. -/
theorem adelicConstantTerm_spehLeviTwist_one {F : Type*} [Field F] [NumberField F]
    (Δ : SpehSegment F) (hr : 0 < Δ.cuspRank)
    [MeasurableSpace (adelicUnipotentQuotient F Δ.parabolicBlockMap)]
    (μQ : Measure (adelicUnipotentQuotient F Δ.parabolicBlockMap))
    [IsProbabilityMeasure μQ] {v : AdeleRing (𝓞 F) F → ℝ} (hv1 : v 1 = 1) :
    adelicConstantTerm F Δ.parabolicBlockMap μQ
      (fun g : GL (Fin (Δ.cuspRank * Δ.segLength)) (AdeleRing (𝓞 F) F) ↦
        (leviDetTwistChar v (spehExponent Δ.segLength) g.val : ℂ)) 1 = 1 := by
  rw [adelicConstantTerm_def]
  have hconst :
      adelicConstantTermIntegrand F Δ.parabolicBlockMap
        (fun g : GL (Fin (Δ.cuspRank * Δ.segLength)) (AdeleRing (𝓞 F) F) ↦
          (leviDetTwistChar v (spehExponent Δ.segLength) g.val : ℂ)) 1 = fun _ ↦ (1 : ℂ) := by
    ext z
    rw [adelicConstantTermIntegrand]
    have hw : leviDetTwistChar v (spehExponent Δ.segLength) ((Quotient.out z).1 * 1).val =
        leviDetTwistChar v (spehExponent Δ.segLength)
          (1 : GL (Fin (Δ.cuspRank * Δ.segLength)) (AdeleRing (𝓞 F) F)).val :=
      leviDetTwistChar_unipotent_mul hr v (spehExponent Δ.segLength)
        (Quotient.out z).2 (Subgroup.one_mem _)
    rw [hw, Units.val_one, leviDetTwistChar_one hv1, Complex.ofReal_one]
  rw [hconst, integral_const, probReal_univ, one_smul]

/-! ### 5. General Number-Field & Higher-Rank Specializations -/

private lemma two_ringOfIntegers_ne_zero (F : Type*) [Field F] [NumberField F] :
    (2 : 𝓞 F) ≠ 0 := fun h2 ↦ by
  have hinj := congrArg (algebraMap (𝓞 F) F) h2
  simp only [map_ofNat, map_zero] at hinj
  exact two_ne_zero hinj

private lemma span_two_ringOfIntegers_ne_top (F : Type*) [Field F] [NumberField F] :
    Ideal.span {(2 : 𝓞 F)} ≠ ⊤ := fun htop ↦ by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : 𝓞 F) ∈ _)
  have hnorm := congrArg (Algebra.norm ℤ) hc
  have htwo : Algebra.norm ℤ (2 : 𝓞 F) = (2 : ℤ) ^ Module.finrank ℤ (𝓞 F) := by
    simpa using Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 F) (2 : ℤ)
  rw [map_one, map_mul, htwo] at hnorm
  have hrank : 0 < Module.finrank ℤ (𝓞 F) := by
    rw [RingOfIntegers.rank F]
    exact Module.finrank_pos
  have hdvd : (2 : ℤ) ∣ 1 := by
    refine ⟨(2 : ℤ) ^ (Module.finrank ℤ (𝓞 F) - 1) * Algebra.norm ℤ c, ?_⟩
    have hexp : Module.finrank ℤ (𝓞 F) = (Module.finrank ℤ (𝓞 F) - 1) + 1 := by omega
    rw [hexp, pow_succ'] at hnorm
    linarith
  omega
/-- Unramified trivial cuspidal parameter on $\mathrm{GL}_r(\mathbb{A}_F)$. -/
noncomputable def unramifiedTrivialCuspRep (F : Type*) [Field F] [NumberField F] (r : ℕ) :
    CuspAutomorphicRep F r where
  conductor := ⊤
  satake _ _ := 1
  archParam _ _ := 0
/-- Dyadically ramified cuspidal parameter on $\mathrm{GL}_r(\mathbb{A}_F)$. -/
noncomputable def dyadicRamifiedCuspRep (F : Type*) [Field F] [NumberField F] (r : ℕ) :
    CuspAutomorphicRep F r where
  conductor := Ideal.span {(2 : 𝓞 F)}
  satake _ _ := 1
  archParam _ _ := Complex.I
/-- Degenerate zero-conductor parameter. -/
noncomputable def zeroConductorCuspRep (F : Type*) [Field F] [NumberField F] (r : ℕ) :
    CuspAutomorphicRep F r where
  conductor := ⊥
  satake _ _ := 1
  archParam _ _ := 0
/-- Distinctness of `unramifiedTrivialCuspRep F r` and `dyadicRamifiedCuspRep F r`. -/
theorem unramifiedTrivialCuspRep_ne_dyadicRamifiedCuspRep (F : Type*) [Field F] [NumberField F]
    (r : ℕ) : unramifiedTrivialCuspRep F r ≠ dyadicRamifiedCuspRep F r := fun hEq ↦
  span_two_ringOfIntegers_ne_top F (congrArg CuspAutomorphicRep.conductor hEq).symm
namespace CuspAutomorphicRep

/-- `CuspAutomorphicRep F r` is nontrivial. -/
scoped instance instNontrivial (F : Type*) [Field F] [NumberField F] (r : ℕ) :
    Nontrivial (CuspAutomorphicRep F r) :=
  ⟨unramifiedTrivialCuspRep F r, dyadicRamifiedCuspRep F r,
    unramifiedTrivialCuspRep_ne_dyadicRamifiedCuspRep F r⟩

end CuspAutomorphicRep
/-- `unramifiedTrivialCuspRep F r` is normalized for $r \ge 1$. -/
theorem isNormalizedCuspRep_unramifiedTrivialCuspRep (F : Type*) [Field F] [NumberField F]
    {r : ℕ} (hr : 0 < r) : IsNormalizedCuspRep (unramifiedTrivialCuspRep F r) := by
  refine ⟨hr, top_ne_bot, fun p _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ _ ↦ one_ne_zero⟩
  · have hp1 : (1 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)
    simpa [unramifiedTrivialCuspRep] using Real.one_le_rpow hp1 (cuspLRSBound_nonneg hr)
  · simpa [unramifiedTrivialCuspRep] using cuspLRSBound_nonneg hr
/-- `dyadicRamifiedCuspRep F r` is normalized for $r \ge 1$. -/
theorem isNormalizedCuspRep_dyadicRamifiedCuspRep (F : Type*) [Field F] [NumberField F]
    {r : ℕ} (hr : 0 < r) : IsNormalizedCuspRep (dyadicRamifiedCuspRep F r) := by
  have hc_ne : (Ideal.span {(2 : 𝓞 F)} : Ideal (𝓞 F)) ≠ ⊥ := fun hbot ↦
    two_ringOfIntegers_ne_zero F
      (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self (2 : 𝓞 F)))
  refine ⟨hr, hc_ne, fun p j ↦ ?_, fun _ _ ↦ ?_, fun _ _ _ ↦ one_ne_zero⟩
  · exact (isNormalizedCuspRep_unramifiedTrivialCuspRep F hr).2.2.1 p j
  · simpa [dyadicRamifiedCuspRep] using cuspLRSBound_nonneg hr
/-- Closed rank-$2$ unramified cuspidal representation over $\mathbb{Q}$. -/
noncomputable def gl2UnramifiedCuspRepQ : CuspAutomorphicRep ℚ 2 := unramifiedTrivialCuspRep ℚ 2
/-- Closed rank-$2$ dyadic cuspidal representation over $\mathbb{Q}$. -/
noncomputable def gl2DyadicCuspRepQ : CuspAutomorphicRep ℚ 2 := dyadicRamifiedCuspRep ℚ 2
/-- Closed rank-$3$ dyadic cuspidal representation over $\mathbb{Q}$. -/
noncomputable def gl3DyadicCuspRepQ : CuspAutomorphicRep ℚ 3 := dyadicRamifiedCuspRep ℚ 3
/-- `gl2UnramifiedCuspRepQ` is normalized. -/
theorem isNormalizedCuspRep_gl2UnramifiedCuspRepQ : IsNormalizedCuspRep gl2UnramifiedCuspRepQ :=
  isNormalizedCuspRep_unramifiedTrivialCuspRep ℚ (by decide)
/-- `gl2DyadicCuspRepQ` is normalized. -/
theorem isNormalizedCuspRep_gl2DyadicCuspRepQ : IsNormalizedCuspRep gl2DyadicCuspRepQ :=
  isNormalizedCuspRep_dyadicRamifiedCuspRep ℚ (by decide)
/-- `gl3DyadicCuspRepQ` is normalized. -/
theorem isNormalizedCuspRep_gl3DyadicCuspRepQ : IsNormalizedCuspRep gl3DyadicCuspRepQ :=
  isNormalizedCuspRep_dyadicRamifiedCuspRep ℚ (by decide)
/-- `zeroConductorCuspRep` is not normalized. -/
theorem not_isNormalizedCuspRep_zeroConductorCuspRep (F : Type*) [Field F] [NumberField F]
    (r : ℕ) : ¬ IsNormalizedCuspRep (zeroConductorCuspRep F r) := fun h ↦ h.2.1 rfl
/-- Unramified Speh segment $\Delta(\sigma^{\mathrm{unr}}_{F, r}, d)$. -/
noncomputable def unramifiedSpehSegment (F : Type*) [Field F] [NumberField F] (r d : ℕ) :
    SpehSegment F where
  cuspRank := r
  segLength := d
  cuspRep := unramifiedTrivialCuspRep F r
/-- Dyadic Speh segment $\Delta(\sigma^{(2)}_{F, r}, d)$. -/
noncomputable def dyadicSpehSegment (F : Type*) [Field F] [NumberField F] (r d : ℕ) :
    SpehSegment F where
  cuspRank := r
  segLength := d
  cuspRep := dyadicRamifiedCuspRep F r
namespace SpehSegment

/-- `SpehSegment F` is nontrivial. -/
scoped instance instNontrivial (F : Type*) [Field F] [NumberField F] :
    Nontrivial (SpehSegment F) :=
  ⟨unramifiedSpehSegment F 2 1, unramifiedSpehSegment F 2 2, fun h ↦ by
    have hd := congrArg SpehSegment.segLength h
    dsimp [unramifiedSpehSegment] at hd
    omega⟩

end SpehSegment
/-- Closed cuspidal segment on $\mathrm{GL}_2(\mathbb{A}_{\mathbb{Q}})$ ($r = 2, d = 1$). -/
noncomputable def gl2CuspidalSegmentQ : SpehSegment ℚ := unramifiedSpehSegment ℚ 2 1
/-- Closed dyadic cuspidal segment on $\mathrm{GL}_3(\mathbb{A}_{\mathbb{Q}})$ ($r = 3, d = 1$). -/
noncomputable def gl3DyadicCuspidalSegmentQ : SpehSegment ℚ := dyadicSpehSegment ℚ 3 1
/-- Closed residual Speh segment on $\mathrm{GL}_4(\mathbb{A}_{\mathbb{Q}})$ ($r = 2, d = 2$). -/
noncomputable def gl4SpehResidualSegmentQ : SpehSegment ℚ := unramifiedSpehSegment ℚ 2 2
/-- Closed residual Speh segment on $\mathrm{GL}_6(\mathbb{A}_{\mathbb{Q}})$ ($r = 2, d = 3$). -/
noncomputable def gl6SpehResidualSegmentQ : SpehSegment ℚ := dyadicSpehSegment ℚ 2 3
/-- `gl2CuspidalSegmentQ` is cuspidal. -/
theorem isCuspidalSegment_gl2CuspidalSegmentQ : gl2CuspidalSegmentQ.IsCuspidalSegment :=
  ⟨isNormalizedCuspRep_unramifiedTrivialCuspRep ℚ (by decide), rfl⟩
/-- `gl3DyadicCuspidalSegmentQ` is cuspidal. -/
theorem isCuspidalSegment_gl3DyadicCuspidalSegmentQ : gl3DyadicCuspidalSegmentQ.IsCuspidalSegment :=
  ⟨isNormalizedCuspRep_dyadicRamifiedCuspRep ℚ (by decide), rfl⟩
/-- `gl4SpehResidualSegmentQ` is residual. -/
theorem isResidualSegment_gl4SpehResidualSegmentQ : gl4SpehResidualSegmentQ.IsResidualSegment :=
  ⟨isNormalizedCuspRep_unramifiedTrivialCuspRep ℚ (by decide), by decide⟩
/-- `gl6SpehResidualSegmentQ` is residual. -/
theorem isResidualSegment_gl6SpehResidualSegmentQ : gl6SpehResidualSegmentQ.IsResidualSegment :=
  ⟨isNormalizedCuspRep_dyadicRamifiedCuspRep ℚ (by decide), by decide⟩
/-- `gl4SpehResidualSegmentQ ≠ gl6SpehResidualSegmentQ`. -/
theorem gl4SpehResidualSegmentQ_ne_gl6SpehResidualSegmentQ :
    gl4SpehResidualSegmentQ ≠ gl6SpehResidualSegmentQ := fun h ↦ by
  have hd := congrArg SpehSegment.segLength h
  dsimp [gl4SpehResidualSegmentQ, gl6SpehResidualSegmentQ, unramifiedSpehSegment,
    dyadicSpehSegment] at hd
  omega
/-- `gl4SpehResidualSegmentQ` is not cuspidal. -/
theorem not_isCuspidalSegment_gl4SpehResidualSegmentQ :
    ¬ gl4SpehResidualSegmentQ.IsCuspidalSegment := fun h ↦
  gl4SpehResidualSegmentQ.not_isCuspidalSegment_and_isResidualSegment
    ⟨h, isResidualSegment_gl4SpehResidualSegmentQ⟩
/-- `gl2CuspidalSegmentQ` is not residual. -/
theorem not_isResidualSegment_gl2CuspidalSegmentQ :
    ¬ gl2CuspidalSegmentQ.IsResidualSegment := fun h ↦
  gl2CuspidalSegmentQ.not_isCuspidalSegment_and_isResidualSegment
    ⟨isCuspidalSegment_gl2CuspidalSegmentQ, h⟩

end SpehSegments

end AutomorphicForm
