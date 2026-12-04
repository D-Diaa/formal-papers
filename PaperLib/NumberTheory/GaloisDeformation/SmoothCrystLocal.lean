module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import Mathlib.RingTheory.ZMod.LocalRing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.RingTheory.Deformation.ArtinLocalAlg

/-!
# Smooth Crystalline Local Lifting Rings and Fontaine–Laffaille Tangent Formulas
Formal smoothness, Euler–Poincaré tangent cancellation to $n^2 + f_K n(n-1)/2$, formal power-series
cotangent and Artinian evaluation structure, split-place polarization equivalence, multi-rank ground
instances, and sharpness counterexamples after Fontaine–Laffaille (1982) and Clozel–Harris–Taylor
(2008, Section 2.4.1).
-/

@[expose] public section
open CategoryTheory IsLocalRing Matrix Module TauCeti.Deformation
universe u v

namespace NumberTheory.GaloisDeformation.SmoothCrystLocal
section AdjointFiltration

/-- Fontaine–Laffaille short-range condition $3 \le \ell$ and $w(j) - w(i) \le \ell - 2$. -/
def IsFontaineLaffailleWeight {n : ℕ} (ℓ : ℕ) (w : Fin n → ℤ) : Prop :=
  3 ≤ ℓ ∧ ∀ i j : Fin n, w j - w i ≤ (ℓ : ℤ) - 2
/-- Strictly increasing weight family satisfying the Fontaine–Laffaille short-range bound. -/
def IsStrictlyOrderedFLWeight {n : ℕ} (ℓ : ℕ) (w : Fin n → ℤ) : Prop :=
  StrictMono w ∧ IsFontaineLaffailleWeight ℓ w
/-- Endpoint criterion for strictly ordered Fontaine–Laffaille weights when $1 \le n$. -/
theorem isStrictlyOrderedFLWeight_of_endpoints {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 3 ≤ ℓ) {w : Fin n → ℤ}
    (hw : StrictMono w) (hend : w ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ - w ⟨0, hn⟩ ≤ (ℓ : ℤ) - 2)
    : IsStrictlyOrderedFLWeight ℓ w := by
  refine ⟨hw, hℓ, fun i j ↦ ?_⟩
  have hi : w ⟨0, hn⟩ ≤ w i := hw.monotone (Nat.zero_le i.val)
  have hj : w j ≤ w ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :=
    hw.monotone (Nat.le_sub_one_of_lt j.isLt)
  omega
/-- Step $r$ of the adjoint Hodge–Tate filtration on $n \times n$ matrices over $R$. -/
def adjointFilSubmodule {n : ℕ} (w : Fin n → ℤ) (r : ℤ) (R : Type*) [CommRing R] : Submodule R
    (Matrix (Fin n) (Fin n) R) where
  carrier := { A | ∀ i j : Fin n, w j - w i < r → A i j = 0 }
  zero_mem' _ _ _ := rfl
  add_mem' {A B} hA hB i j hij := by rw [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]
  smul_mem' c {A} hA i j hij := by rw [Matrix.smul_apply, hA i j hij, smul_zero]
/-- Entrywise membership characterization for step $r$ of the adjoint filtration. -/
@[scoped simp]
theorem mem_adjointFilSubmodule_iff {n : ℕ} {w : Fin n → ℤ} {r : ℤ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} :
    A ∈ adjointFilSubmodule w r R ↔ ∀ i j : Fin n, w j - w i < r → A i j = 0 := Iff.rfl
/-- Submultiplicativity of the adjoint filtration and membership of the identity in degree zero. -/
theorem mul_and_one_mem_adjointFilSubmodule {n : ℕ} {w : Fin n → ℤ} {r s : ℤ} {R : Type*} [CommRing
    R] {A B : Matrix (Fin n) (Fin n) R} (hA : A ∈ adjointFilSubmodule w r R) (hB : B ∈
    adjointFilSubmodule w s R) : A * B ∈ adjointFilSubmodule w (r + s) R ∧ (1 : Matrix (Fin n) (Fin
    n) R) ∈ adjointFilSubmodule w 0 R := by
  refine ⟨fun i k hik ↦ ?_, fun i j hij ↦ Matrix.one_apply_ne (fun h ↦ absurd (h ▸ hij) (by simp))⟩
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun j _ ↦ if hij : w j - w i < r then by rw [hA i j hij, zero_mul]
    else by rw [hB j k (by omega), mul_zero]
/-- Degree-zero parabolic associative subalgebra of endomorphism matrices over $R$. -/
def adjointParabolicSubalgebra {n : ℕ} (w : Fin n → ℤ) (R : Type*) [CommRing R] : Subalgebra R
    (Matrix (Fin n) (Fin n) R) where
  carrier := adjointFilSubmodule w 0 R
  mul_mem' {A B} hA hB := by simpa using (mul_and_one_mem_adjointFilSubmodule hA hB).1
  one_mem' := (mul_and_one_mem_adjointFilSubmodule (w := w) (r := 0) (s := 0) (R := R)
    (adjointFilSubmodule w 0 R).zero_mem (adjointFilSubmodule w 0 R).zero_mem).2
  add_mem' hA hB := (adjointFilSubmodule w 0 R).add_mem hA hB
  zero_mem' := (adjointFilSubmodule w 0 R).zero_mem
  algebraMap_mem' r i j hij := by
    simp [Algebra.algebraMap_eq_smul_one,
      Matrix.one_apply_ne (fun h : i = j ↦ absurd (h ▸ hij) (by simp))]
/-- Entrywise membership characterization for the degree-zero parabolic subalgebra. -/
@[scoped simp]
theorem mem_adjointParabolicSubalgebra_iff {n : ℕ} {w : Fin n → ℤ} {R : Type*} [CommRing R] {A :
    Matrix (Fin n) (Fin n) R} : A ∈ adjointParabolicSubalgebra w R ↔ ∀ i j : Fin n, w j < w i → A i
    j = 0 := by
  change (∀ i j : Fin n, w j - w i < 0 → A i j = 0) ↔ _
  exact forall₂_congr fun _ _ ↦ ⟨fun h hij ↦ h (by omega), fun h hij ↦ h (by omega)⟩
/-- Commutator closure and Borel and radical characterizations for strictly increasing weights. -/
theorem parabolic_borel_lie_of_strictMono {n : ℕ} {w : Fin n → ℤ} (hw : StrictMono w) {R : Type*}
    [CommRing R] (A B : Matrix (Fin n) (Fin n) R) : (A ∈ adjointParabolicSubalgebra w R → B ∈
    adjointParabolicSubalgebra w R → A * B - B * A ∈ adjointParabolicSubalgebra w R) ∧ (A ∈
    adjointParabolicSubalgebra w R ↔ A.BlockTriangular id) ∧ (A ∈ adjointFilSubmodule w 1 R ↔ ∀ i j
    : Fin n, j ≤ i → A i j = 0) := by
  refine ⟨fun hA hB ↦ (adjointParabolicSubalgebra w R).sub_mem
    ((adjointParabolicSubalgebra w R).mul_mem hA hB)
    ((adjointParabolicSubalgebra w R).mul_mem hB hA), ?_, ?_⟩
  · rw [mem_adjointParabolicSubalgebra_iff]
    refine forall₂_congr fun i j ↦ ?_
    rw [hw.lt_iff_lt]
    rfl
  · rw [mem_adjointFilSubmodule_iff]
    refine forall₂_congr fun i j ↦ ⟨fun h hij ↦ ?_, fun h hij ↦ h (hw.le_iff_le.mp (by omega))⟩
    have hle := hw.monotone hij
    exact h (by omega)
private theorem index_shift_of_pow_ne_zero {n : ℕ} {w : Fin n → ℤ} (hw : StrictMono w)
    {R : Type*} [CommRing R] {A : Matrix (Fin n) (Fin n) R} (hA : A ∈ adjointFilSubmodule w 1 R) :
    ∀ (m : ℕ) (i j : Fin n), (A ^ m) i j ≠ 0 → i.val + m ≤ j.val
  | 0, i, j, hne => by
      rw [pow_zero] at hne
      exact if hij : i = j then hij ▸ Nat.le_refl _ else False.elim (hne (Matrix.one_apply_ne hij))
  | m + 1, i, k, hne => by
      rw [pow_succ, Matrix.mul_apply] at hne
      obtain ⟨j, _, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hij := index_shift_of_pow_ne_zero hw hA m i j (left_ne_zero_of_mul hmul)
      have hjk_not : ¬ (w k - w j < 1) := fun hlt ↦ right_ne_zero_of_mul hmul (hA j k hlt)
      have hjk : j.val < k.val := hw.lt_iff_lt.mp (by omega)
      omega
/-- Nilpotency $A^n = 0$ on degree-one filtration matrices for strictly increasing weights. -/
theorem pow_eq_zero_of_mem_adjointFilOne {n : ℕ} {w : Fin n → ℤ} (hw : StrictMono w)
    {R : Type*} [CommRing R] {A : Matrix (Fin n) (Fin n) R}
    (hA : A ∈ adjointFilSubmodule w 1 R) : A ^ n = 0 := Matrix.ext fun i j ↦ by
  rw [Matrix.zero_apply]
  exact Classical.byContradiction fun hne ↦
    absurd (index_shift_of_pow_ne_zero hw hA n i j hne) (by omega)
/-- Linear Levi projection onto equal-weight matrix entries $w(i) = w(j)$. -/
def leviEndoProj {n : ℕ} (w : Fin n → ℤ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R →ₗ[R]
    Matrix (Fin n) (Fin n) R where
  toFun A := Matrix.of fun i j ↦ if w i = w j then A i j else 0
  map_add' A B := Matrix.ext fun i j ↦
    if h : w i = w j then by simp [h] else by simp [h]
  map_smul' c A := Matrix.ext fun i j ↦
    if h : w i = w j then by simp [h] else by simp [h]
/-- Entrywise formula for the equal-weight Levi projection. -/
@[scoped simp] theorem leviEndoProj_apply {n : ℕ} (w : Fin n → ℤ) (R : Type*) [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    leviEndoProj w R A i j = if w i = w j then A i j else 0 := rfl
/-- Multiplicativity and kernel characterization of the Levi projection on the parabolic. -/
theorem leviEndoProj_mul_and_ker_on_parabolic {n : ℕ} {w : Fin n → ℤ} {R : Type*} [CommRing R] {A B
    : Matrix (Fin n) (Fin n) R} (hA : A ∈ adjointParabolicSubalgebra w R) (hB : B ∈
    adjointParabolicSubalgebra w R) : leviEndoProj w R (A * B) = leviEndoProj w R A * leviEndoProj
    w R B ∧ (leviEndoProj w R A = 0 ↔ A ∈ adjointFilSubmodule w 1 R) := by
  rw [mem_adjointParabolicSubalgebra_iff] at hA hB
  refine ⟨Matrix.ext fun i k ↦ ?_, ⟨fun h0 i j hij ↦ ?_, fun h1 ↦ Matrix.ext fun i j ↦ ?_⟩⟩
  · simp only [leviEndoProj_apply, Matrix.mul_apply]
    split_ifs with hik
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : w i = w j
      · simp [hij, hij.symm.trans hik]
      · simp only [hij, ↓reduceIte, zero_mul]
        exact (lt_or_gt_of_ne hij).elim (fun _ ↦ by rw [hB j k (by omega), mul_zero])
          fun hgt ↦ by rw [hA i j hgt, zero_mul]
    · exact (Finset.sum_eq_zero fun j _ ↦ if hij : w i = w j then by
        simp [hij, show w j ≠ w k from fun h ↦ hik (hij.trans h)] else by simp [hij]).symm
  · exact if heq : w i = w j then by
      simpa [leviEndoProj_apply, heq] using congrFun (congrFun h0 i) j else hA i j (by omega)
  · exact if heq : w i = w j then by simpa [leviEndoProj_apply, heq] using h1 i j (by omega)
    else by simp [leviEndoProj_apply, heq]
/-- Opposite nilpotent submodule supported on strictly decreasing weight pairs $w(j) < w(i)$. -/
def oppNilpotentSubmodule {n : ℕ} (w : Fin n → ℤ) (R : Type*) [CommRing R] : Submodule R (Matrix
    (Fin n) (Fin n) R) where
  carrier := { L | ∀ i j : Fin n, w i ≤ w j → L i j = 0 }
  zero_mem' _ _ _ := rfl
  add_mem' {A B} hA hB i j hij := by rw [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]
  smul_mem' c {A} hA i j hij := by rw [Matrix.smul_apply, hA i j hij, smul_zero]
/-- Multiplicative closure of the opposite nilpotent submodule and $\mathrm{Fil}^0$ complement. -/
theorem oppNilpotent_mul_and_isCompl {n : ℕ} (w : Fin n → ℤ) (R : Type*) [CommRing R] (L₁ L₂ :
    Matrix (Fin n) (Fin n) R) : (L₁ ∈ oppNilpotentSubmodule w R → L₂ ∈ oppNilpotentSubmodule w R →
    L₁ * L₂ ∈ oppNilpotentSubmodule w R) ∧ IsCompl (adjointFilSubmodule w 0 R)
    (oppNilpotentSubmodule w R) := by
  refine ⟨fun h₁ h₂ i k hik ↦ ?_, IsCompl.of_eq (eq_bot_iff.mpr fun M hM ↦ (Submodule.mem_bot R).mpr
    (Matrix.ext fun i j ↦ (le_or_gt (w i) (w j)).elim (hM.2 i j) fun _ ↦ hM.1 i j (by omega))) ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ ↦ if hij : w i ≤ w j then by rw [h₁ i j hij, zero_mul]
      else by rw [h₂ j k (by omega), mul_zero]
  · refine eq_top_iff.mpr fun M _ ↦ ?_
    let Mpos : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ if w i ≤ w j then M i j else 0
    let Mneg : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ if w i ≤ w j then 0 else M i j
    have hpos : Mpos ∈ adjointFilSubmodule w 0 R := fun i j _ ↦ by
      simp [Mpos, show ¬ (w i ≤ w j) by omega]
    have hsum : Mpos + Mneg = M := Matrix.ext fun i j ↦
      if h : w i ≤ w j then by simp [Mpos, Mneg, h] else by simp [Mpos, Mneg, h]
    exact hsum ▸ Submodule.add_mem_sup hpos (fun i j hij ↦ by simp [Mneg, hij])
/-- Finite set of matrix index pairs $(i, j)$ at filtration step $r \le w(j) - w(i)$. -/
def filPairFinset {n : ℕ} (w : Fin n → ℤ) (r : ℤ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ r ≤ w p.2 - w p.1
/-- Finite set of strictly decreasing weight index pairs $(i, j)$ satisfying $w(j) < w(i)$. -/
def negWeightPairFinset {n : ℕ} (w : Fin n → ℤ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ w p.2 < w p.1
private def eqWeightPairFinset {n : ℕ} (w : Fin n → ℤ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ w p.1 = w p.2
/-- Coordinate linear equivalence for step $r$ of the adjoint filtration. -/
def adjointFilCoordEquiv {n : ℕ} (w : Fin n → ℤ) (r : ℤ) (R : Type*) [CommRing R] :
    adjointFilSubmodule w r R ≃ₗ[R] (filPairFinset w r → R) where
  toFun A p := A.1 p.1.1 p.1.2
  invFun v := ⟨Matrix.of fun i j ↦ if h : (i, j) ∈ filPairFinset w r then v ⟨(i, j), h⟩ else 0,
    fun i j hij ↦ by
      have hnot : (i, j) ∉ filPairFinset w r := by
        simp only [filPairFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      simp [hnot]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := Subtype.ext <| Matrix.ext fun i j ↦ if h : (i, j) ∈ filPairFinset w r then by simp
    [h]
    else by
      simp only [filPairFinset, Finset.mem_filter, Finset.mem_univ, true_and] at h
      simp [show (i, j) ∉ filPairFinset w r by simp [filPairFinset, h], A.2 i j (by omega)]
  right_inv v := funext fun ⟨⟨i, j⟩, h⟩ ↦ by simp [h]
/-- Coordinate linear equivalence for the adjoint quotient modulo $\mathrm{Fil}^0$. -/
def adjointQuotientCoordEquiv {n : ℕ} (w : Fin n → ℤ) (R : Type*) [CommRing R] : (Matrix (Fin n)
    (Fin n) R ⧸ adjointFilSubmodule w 0 R) ≃ₗ[R] (negWeightPairFinset w → R) := by
  let proj : Matrix (Fin n) (Fin n) R →ₗ[R] (negWeightPairFinset w → R) :=
    { toFun := fun A p ↦ A p.1.1 p.1.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hker : adjointFilSubmodule w 0 R ≤ LinearMap.ker proj := fun A hA ↦
    funext fun ⟨⟨i, j⟩, h⟩ ↦ hA i j (by
      simp only [negWeightPairFinset, Finset.mem_filter, Finset.mem_univ, true_and] at h
      omega)
  refine
    { toFun := Submodule.liftQ _ proj hker, map_add' := map_add _, map_smul' := map_smul _
      invFun := fun v ↦ Submodule.Quotient.mk
        (Matrix.of fun i j ↦ if h : (i, j) ∈ negWeightPairFinset w then v ⟨(i, j), h⟩ else 0)
      left_inv := fun q ↦ by
        obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [Submodule.liftQ_apply, Submodule.Quotient.eq]
        intro i j hij
        have hm : (i, j) ∈ negWeightPairFinset w := by
          simp only [negWeightPairFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        change (if h : (i, j) ∈ negWeightPairFinset w then A i j else 0) - A i j = 0
        simp [hm]
      right_inv := fun v ↦ funext fun ⟨⟨i, j⟩, h⟩ ↦ by
        rw [Submodule.liftQ_apply]
        change (Matrix.of fun a b ↦
          if hab : (a, b) ∈ negWeightPairFinset w then v ⟨(a, b), hab⟩ else 0) i j = v ⟨(i, j), h⟩
        simp [h] }
/-- Evaluation formulas for the filtration and adjoint-quotient coordinate equivalences. -/
@[scoped simp]
theorem coordEquiv_apply_pair {n : ℕ} (w : Fin n → ℤ) (r : ℤ) (R : Type*) [CommRing R]
    (A : adjointFilSubmodule w r R) (p : filPairFinset w r)
    (C : Matrix (Fin n) (Fin n) R) (s : negWeightPairFinset w) :
    adjointFilCoordEquiv w r R A p = A.1 p.1.1 p.1.2 ∧
      adjointQuotientCoordEquiv w R (Submodule.Quotient.mk C) s = C s.1.1 s.1.2 := ⟨rfl, rfl⟩
private theorem card_eqWeight_identities {n : ℕ} (w : Fin n → ℤ) : (filPairFinset w 1).card =
    (negWeightPairFinset w).card ∧ (filPairFinset w 0).card + (negWeightPairFinset w).card = n ^ 2
    ∧ 2 * (negWeightPairFinset w).card + (eqWeightPairFinset w).card = n ^ 2 ∧ Finset.univ.image
    (fun i : Fin n ↦ (i, i)) ⊆ eqWeightPairFinset w := by
  have hswap : (filPairFinset w 1).card = (negWeightPairFinset w).card :=
    Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        simp only [filPairFinset, negWeightPairFinset, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp ⊢
        omega)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1), by
        simp only [filPairFinset, negWeightPairFinset, Finset.mem_filter, Finset.mem_univ,
          true_and] at hq ⊢
        omega, Prod.ext rfl rfl⟩)
  have hneg_eq : negWeightPairFinset w = Finset.univ.filter (fun p ↦ ¬ (0 ≤ w p.2 - w p.1)) :=
    Finset.ext fun p ↦ by
      simp only [negWeightPairFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have h0_neg : (filPairFinset w 0).card + (negWeightPairFinset w).card = n ^ 2 := by
    rw [filPairFinset, hneg_eq, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, sq]
  have heq_sub : (filPairFinset w 0).filter (fun p ↦ w p.1 = w p.2) = eqWeightPairFinset w :=
    Finset.ext fun p ↦ by
      simp only [filPairFinset, eqWeightPairFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have h1_sub : (filPairFinset w 0).filter (fun p ↦ ¬ (w p.1 = w p.2)) = filPairFinset w 1 :=
    Finset.ext fun p ↦ by
      simp only [filPairFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := filPairFinset w 0) (p := fun p ↦ w
    p.1 = w p.2)
  rw [heq_sub, h1_sub] at hsplit
  refine ⟨hswap, h0_neg, by omega, fun p hp ↦ ?_⟩
  rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
  simp [eqWeightPairFinset]
private theorem nat_sq_split_identities {n : ℕ} (hn : 1 ≤ n) : n ^ 2 = n * (n - 1) + n ∧ 2 * n ^ 2
    = n * (n - 1) + n * (n + 1) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    exact ⟨by ring, by ring⟩
/-- Cardinality partition of matrix index pairs and upper bound $n(n-1)/2$. -/
theorem card_weightPair_partition {n : ℕ} (w : Fin n → ℤ) : (filPairFinset w 1).card =
    (negWeightPairFinset w).card ∧ (filPairFinset w 0).card + (negWeightPairFinset w).card = n ^ 2
    ∧ (1 ≤ n → (negWeightPairFinset w).card ≤ n * (n - 1) / 2) := by
  obtain ⟨hswap, h0_neg, htwo, hsub⟩ := card_eqWeight_identities w
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h), Finset.card_univ,
    Fintype.card_fin] at hle
  refine ⟨hswap, h0_neg, fun hn ↦ ?_⟩
  have hsq := (nat_sq_split_identities hn).1
  omega
/-- Exact cardinalities of negative, parabolic, and positive weight pairs ($1 \le n$). -/
theorem card_weightPairs_of_injective {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℤ} (hw : Function.Injective
    w) : (negWeightPairFinset w).card = n * (n - 1) / 2 ∧ (filPairFinset w 0).card = n * (n + 1) /
    2 ∧ (filPairFinset w 1).card = n * (n - 1) / 2 := by
  obtain ⟨hswap, h0_neg, htwo, hsub⟩ := card_eqWeight_identities w
  have heq : eqWeightPairFinset w = Finset.univ.image (fun i : Fin n ↦ (i, i)) :=
    Finset.Subset.antisymm (fun ⟨i, j⟩ hp ↦ by
      simp only [eqWeightPairFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Prod.ext rfl (hw hp)⟩) hsub
  have hcard_eq : (eqWeightPairFinset w).card = n := by
    rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h),
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨hsq, h2sq⟩ := nat_sq_split_identities hn
  exact ⟨by omega, by omega, by omega⟩
/-- Ranks of $\mathrm{Fil}^0$, $\mathrm{Fil}^1$, and $M_n(R) / \mathrm{Fil}^0$ ($1 \le n$). -/
theorem finrank_fil_and_quotient_of_injective {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℤ} (hw :
    Function.Injective w) (R : Type*) [CommRing R] [StrongRankCondition R] : finrank R
    (adjointFilSubmodule w 0 R) = n * (n + 1) / 2 ∧ finrank R (adjointFilSubmodule w 1 R) = n * (n -
    1) / 2 ∧ finrank R (Matrix (Fin n) (Fin n) R ⧸ adjointFilSubmodule w 0 R) = n * (n - 1) / 2 :=
  let ⟨hneg, h0, h1⟩ := card_weightPairs_of_injective hn hw
  ⟨by rw [LinearEquiv.finrank_eq (adjointFilCoordEquiv w 0 R), finrank_pi, Fintype.card_coe, h0],
   by rw [LinearEquiv.finrank_eq (adjointFilCoordEquiv w 1 R), finrank_pi, Fintype.card_coe, h1],
   by rw [LinearEquiv.finrank_eq (adjointQuotientCoordEquiv w R), finrank_pi, Fintype.card_coe,
     hneg]⟩
/-- Total rank $f_K \cdot n(n-1)/2$ of the multi-embedding adjoint quotient ($1 \le n$). -/
theorem finrank_multiEmb_adjointQuotient {fK n : ℕ} (hn : 1 ≤ n) {w : Fin fK → Fin n → ℤ} (hw : ∀ τ
    : Fin fK, Function.Injective (w τ)) (R : Type*) [CommRing R] [StrongRankCondition R] : finrank
    R (∀ τ : Fin fK, Matrix (Fin n) (Fin n) R ⧸ adjointFilSubmodule (w τ) 0 R) = fK * (n * (n - 1)
    / 2) := by
  rw [LinearEquiv.finrank_eq (LinearEquiv.piCongrRight fun τ ↦ adjointQuotientCoordEquiv (w τ) R),
    finrank_pi_fintype]
  have hterm : ∀ τ : Fin fK, finrank R (negWeightPairFinset (w τ) → R) =
      n * (n - 1) / 2 := fun τ ↦ by
    rw [finrank_pi, Fintype.card_coe, (card_weightPairs_of_injective hn (hw τ)).1]
  simp [hterm]

end AdjointFiltration

section UnobstructedFrobeniusLifts

/-- Adapted Fontaine–Laffaille filtered Frobenius module of degree $f_K$ and rank $n$. -/
structure FilteredFrobMod (A : Type*) [CommRing A] (fK n : ℕ) where
  /-- Adapted Hodge-filtration basis frame at each unramified embedding. -/
  filFrame : Fin fK → GeneralLinearGroup (Fin n) A
  /-- Strongly divisible adapted divided-Frobenius matrix at each embedding. -/
  divFrob : Fin fK → GeneralLinearGroup (Fin n) A
/-- Extensionality for adapted filtered Frobenius modules. -/
@[scoped ext]
theorem filteredFrobMod_ext {A : Type*} [CommRing A] {fK n : ℕ} {M₁ M₂ : FilteredFrobMod A fK n}
    (hfil : M₁.filFrame = M₂.filFrame) (hfrob : M₁.divFrob = M₂.divFrob) : M₁ = M₂ := by
  cases M₁
  cases M₂
  congr
/-- Base change of an adapted filtered Frobenius module along a ring homomorphism. -/
def mapFilteredFrobMod {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B) {fK n : ℕ} (M :
    FilteredFrobMod A fK n) : FilteredFrobMod B fK n where
  filFrame τ := GeneralLinearGroup.map π (M.filFrame τ)
  divFrob τ := GeneralLinearGroup.map π (M.divFrob τ)
/-- Composition functoriality of base change on filtered Frobenius modules. -/
@[scoped simp]
theorem mapFilteredFrobMod_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (ψ : B →+* C) (π : A →+* B) {fK n : ℕ} (M : FilteredFrobMod A fK n) :
    mapFilteredFrobMod ψ (mapFilteredFrobMod π M) = mapFilteredFrobMod (ψ.comp π) M :=
  filteredFrobMod_ext (funext fun _ ↦ Units.ext (Matrix.ext fun _ _ ↦ rfl))
    (funext fun _ ↦ Units.ext (Matrix.ext fun _ _ ↦ rfl))
/-- Predicate that a filtered Frobenius module lifts a base module along $\pi$. -/
def IsFilteredFrobLift {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B) {fK n : ℕ}
    (M₀ : FilteredFrobMod B fK n) (M : FilteredFrobMod A fK n) : Prop :=
  (∀ τ : Fin fK, GeneralLinearGroup.map π (M.filFrame τ) = M₀.filFrame τ) ∧
    ∀ τ : Fin fK, GeneralLinearGroup.map π (M.divFrob τ) = M₀.divFrob τ
/-- Principal congruence unit $1 + E$ attached to a square-zero kernel matrix $E$. -/
def oneAddKerUnit {A' A : Type*} [CommRing A'] [CommRing A] {π : A' →+* A}
    (hsq : RingHom.ker π ^ 2 = ⊥) {n : ℕ} (E : Matrix (Fin n) (Fin n) A')
    (hE : ∀ i j, E i j ∈ RingHom.ker π) : GeneralLinearGroup (Fin n) A' :=
  have hE2 : E * E = 0 := Matrix.ext fun i k ↦ by
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hprod : E i j * E j k ∈ RingHom.ker π ^ 2 :=
      sq (RingHom.ker π) ▸ Ideal.mul_mem_mul (hE i j) (hE j k)
    rwa [hsq, Ideal.mem_bot] at hprod
  ⟨1 + E, 1 - E, by
    rw [add_mul, one_mul, mul_sub, mul_one, hE2]
    exact Matrix.ext fun i j ↦ by
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply]
      ring, by
    rw [sub_mul, one_mul, mul_add, mul_one, hE2]
    exact Matrix.ext fun i j ↦ by
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply]
      ring⟩
/-- Underlying matrix value and trivial reduction modulo $\pi$ of a principal congruence unit. -/
@[scoped simp]
theorem val_and_map_oneAddKerUnit {A' A : Type*} [CommRing A'] [CommRing A] {π : A' →+* A} (hsq :
    RingHom.ker π ^ 2 = ⊥) {n : ℕ} (E : Matrix (Fin n) (Fin n) A') (hE : ∀ i j, E i j ∈ RingHom.ker
    π) : ((oneAddKerUnit hsq E hE : GeneralLinearGroup (Fin n) A') : Matrix (Fin n) (Fin n) A') = 1
    + E ∧ GeneralLinearGroup.map π (oneAddKerUnit hsq E hE) = 1 := by
  refine ⟨rfl, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
  simp only [GeneralLinearGroup.map_apply, oneAddKerUnit, Matrix.add_apply, map_add,
    RingHom.mem_ker.mp (hE i j), add_zero]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.one_apply_ne hij]
/-- Surjectivity of $\mathrm{GL}_n(\pi)$ across any surjection with square-zero kernel. -/
theorem gl_map_surjective_of_ker_sq_eq_bot {A' A : Type*} [CommRing A'] [CommRing A] {π : A' →+* A}
    (hsurj : Function.Surjective π) (hsq : RingHom.ker π ^ 2 = ⊥) (n : ℕ) :
    Function.Surjective (GeneralLinearGroup.map (n := Fin n) π) := fun u ↦ by
  let M : Matrix (Fin n) (Fin n) A' := Matrix.of fun i j ↦ (hsurj ((u : Matrix _ _ A) i j)).choose
  let N : Matrix (Fin n) (Fin n) A' := Matrix.of fun i j ↦ (hsurj ((↑u⁻¹ : Matrix _ _ A) i
    j)).choose
  have hM : π.mapMatrix M = (u : Matrix _ _ A) := Matrix.ext fun i j ↦ (hsurj _).choose_spec
  have hN : π.mapMatrix N = (↑u⁻¹ : Matrix _ _ A) := Matrix.ext fun i j ↦ (hsurj _).choose_spec
  let E : Matrix (Fin n) (Fin n) A' := M * N - 1
  have hE : ∀ i j, E i j ∈ RingHom.ker π := fun i j ↦ RingHom.mem_ker.mpr <|
    congrFun (congrFun (by simp [E, map_sub, map_mul, hM, hN] : π.mapMatrix E = 0) i) j
  have hright : M * (N * (1 - E)) = 1 := by
    rw [← Matrix.mul_assoc, show M * N = 1 + E from Matrix.ext fun i j ↦ by simp [E]]
    exact (oneAddKerUnit hsq E hE).val_inv
  refine ⟨GeneralLinearGroup.mk'' M ⟨⟨M.det, (N * (1 - E)).det, ?_, ?_⟩, rfl⟩,
    Units.ext (Matrix.ext fun i j ↦ congrFun (congrFun hM i) j)⟩
  · rw [← Matrix.det_mul, hright, Matrix.det_one]
  · rw [mul_comm, ← Matrix.det_mul, hright, Matrix.det_one]
/-- Unobstructedness of adapted filtered Frobenius modules across square-zero ring surjections. -/
theorem exists_filteredFrobLift_of_sqZero {A' A : Type*} [CommRing A'] [CommRing A] {π : A' →+* A}
    (hsurj : Function.Surjective π) (hsq : RingHom.ker π ^ 2 = ⊥) {fK n : ℕ} (M₀ : FilteredFrobMod
    A fK n) : ∃ M' : FilteredFrobMod A' fK n, IsFilteredFrobLift π M₀ M' := by
  have hgl := gl_map_surjective_of_ker_sq_eq_bot hsurj hsq n
  exact ⟨{ filFrame := fun τ ↦ (hgl (M₀.filFrame τ)).choose
           divFrob := fun τ ↦ (hgl (M₀.divFrob τ)).choose },
    fun τ ↦ (hgl (M₀.filFrame τ)).choose_spec, fun τ ↦ (hgl (M₀.divFrob τ)).choose_spec⟩
/-- Perturbation of a lifted filtered Frobenius module by kernel-valued matrix families. -/
def twistFilteredFrobMod {A' A : Type*} [CommRing A'] [CommRing A] {π : A' →+* A} (hsq :
    RingHom.ker π ^ 2 = ⊥) {fK n : ℕ} (M : FilteredFrobMod A' fK n) (ΔP ΔΦ : Fin fK → { E : Matrix
    (Fin n) (Fin n) A' // ∀ i j, E i j ∈ RingHom.ker π }) : FilteredFrobMod A' fK n where
  filFrame τ := oneAddKerUnit hsq (ΔP τ).1 (ΔP τ).2 * M.filFrame τ
  divFrob τ := oneAddKerUnit hsq (ΔΦ τ).1 (ΔΦ τ).2 * M.divFrob τ
/-- Affine torsor bijection for square-zero filtered Frobenius lifts. -/
theorem filteredFrobLift_torsor_bijective {A' A : Type*} [CommRing A'] [CommRing A] {π : A' →+* A}
    (hsq : RingHom.ker π ^ 2 = ⊥) {fK n : ℕ} {M₀ : FilteredFrobMod A fK n}
    {M : FilteredFrobMod A' fK n} (hM : IsFilteredFrobLift π M₀ M) :
    Function.Bijective
      (fun p : (Fin fK → { E : Matrix (Fin n) (Fin n) A' // ∀ i j, E i j ∈ RingHom.ker π }) ×
          (Fin fK → { E : Matrix (Fin n) (Fin n) A' // ∀ i j, E i j ∈ RingHom.ker π }) ↦
        (⟨twistFilteredFrobMod hsq M p.1 p.2, ⟨fun τ ↦ by
          dsimp only [twistFilteredFrobMod]
          rw [map_mul, (val_and_map_oneAddKerUnit hsq _ _).2, one_mul, hM.1 τ], fun τ ↦ by
          dsimp only [twistFilteredFrobMod]
          rw [map_mul, (val_and_map_oneAddKerUnit hsq _ _).2, one_mul, hM.2 τ]⟩⟩ :
          { N : FilteredFrobMod A' fK n // IsFilteredFrobLift π M₀ N })) := by
  refine ⟨fun ⟨ΔP₁, ΔΦ₁⟩ ⟨ΔP₂, ΔΦ₂⟩ heq ↦ ?_, fun ⟨N, hN⟩ ↦ ?_⟩
  · have hv := congrArg Subtype.val heq
    refine Prod.ext (funext fun τ ↦ Subtype.ext ?_) (funext fun τ ↦ Subtype.ext ?_)
    · exact add_left_cancel (a := (1 : Matrix (Fin n) (Fin n) A'))
        (congrArg Units.val (mul_right_cancel (congrFun (congrArg FilteredFrobMod.filFrame hv) τ)))
    · exact add_left_cancel (a := (1 : Matrix (Fin n) (Fin n) A'))
        (congrArg Units.val (mul_right_cancel (congrFun (congrArg FilteredFrobMod.divFrob hv) τ)))
  · let mkD : ∀ (u₁ u₂ : GeneralLinearGroup (Fin n) A'),
        GeneralLinearGroup.map π u₁ = GeneralLinearGroup.map π u₂ →
        { E : Matrix (Fin n) (Fin n) A' // ∀ i j, E i j ∈ RingHom.ker π } := fun u₁ u₂ heq ↦
      ⟨(u₁ * u₂⁻¹).1 - (1 : Matrix (Fin n) (Fin n) A'), fun i j ↦ by
        rw [RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero]
        have hmap : GeneralLinearGroup.map π (u₁ * u₂⁻¹) = 1 := by
          rw [map_mul, map_inv, heq, mul_inv_cancel]
        have he := congrFun (congrFun (congrArg (fun g : GeneralLinearGroup (Fin n) A ↦ g.1) hmap)
          i) j
        simp only [GeneralLinearGroup.map_apply, GeneralLinearGroup.coe_one,
          Matrix.one_apply] at he ⊢
        exact if hij : i = j then by simpa [hij] using he else by simpa [hij] using he⟩
    let ΔP := fun τ ↦ mkD (N.filFrame τ) (M.filFrame τ) ((hN.1 τ).trans (hM.1 τ).symm)
    let ΔΦ := fun τ ↦ mkD (N.divFrob τ) (M.divFrob τ) ((hN.2 τ).trans (hM.2 τ).symm)
    refine ⟨(ΔP, ΔΦ), Subtype.ext (filteredFrobMod_ext (funext fun τ ↦ ?_) (funext fun τ ↦ ?_))⟩
    · dsimp only [twistFilteredFrobMod]
      rw [show oneAddKerUnit hsq (ΔP τ).1 (ΔP τ).2 = N.filFrame τ * (M.filFrame τ)⁻¹ from
        Units.ext (Matrix.ext fun i j ↦ by simp [oneAddKerUnit, ΔP, mkD]), inv_mul_cancel_right]
    · dsimp only [twistFilteredFrobMod]
      rw [show oneAddKerUnit hsq (ΔΦ τ).1 (ΔΦ τ).2 = N.divFrob τ * (M.divFrob τ)⁻¹ from
        Units.ext (Matrix.ext fun i j ↦ by simp [oneAddKerUnit, ΔΦ, mkD]), inv_mul_cancel_right]
/-- Framed crystalline lifting carrier over an Artinian local augmented algebra. -/
structure FramedCrystModLift {O : Type u} [CommRing O] {k : Type v} [Field k] [Algebra O k] (fK n :
    ℕ) (A : ArtinLocalAlg O k) where
  /-- Adapted filtered Frobenius module over the Artinian coefficient algebra. -/
  frobMod : FilteredFrobMod A.obj.left fK n
  /-- Ambient representation framing matrix over the Artinian coefficient algebra. -/
  frameGL : GeneralLinearGroup (Fin n) A.obj.left
/-- Extensionality for framed crystalline lifting carriers. -/
@[scoped ext]
theorem framedCrystModLift_ext {O : Type u} [CommRing O] {k : Type v} [Field k] [Algebra O k] {fK n
    : ℕ} {A : ArtinLocalAlg O k} {L₁ L₂ : FramedCrystModLift fK n A} (hfrob : L₁.frobMod =
    L₂.frobMod) (hframe : L₁.frameGL = L₂.frameGL) : L₁ = L₂ := by
  cases L₁
  cases L₂
  congr
/-- Predicate that a framed crystalline carrier lifts a residual module with identity framing. -/
def IsFramedCrystModLift {O : Type u} [CommRing O] {k : Type v} [Field k] [Algebra O k]
    {fK n : ℕ} (M₀ : FilteredFrobMod k fK n) (A : ArtinLocalAlg O k)
    (L : FramedCrystModLift fK n A) : Prop :=
  mapFilteredFrobMod A.augmentation.toRingHom L.frobMod = M₀ ∧
    GeneralLinearGroup.map A.augmentation.toRingHom L.frameGL = 1
/-- Covariant framed crystalline lifting functor on Artinian local augmented algebras. -/
def framedCrystLiftFunctor (O : Type u) [CommRing O] {k : Type v} [Field k] [Algebra O k] {fK n :
    ℕ} (M₀ : FilteredFrobMod k fK n) : ArtinLocalAlg O k ⥤ Type v where
  obj A := { L : FramedCrystModLift fK n A // IsFramedCrystModLift M₀ A L }
  map {A B} f := TypeCat.ofHom fun L ↦
    ⟨{ frobMod := mapFilteredFrobMod f.hom.left.hom.toRingHom L.1.frobMod
       frameGL := GeneralLinearGroup.map f.hom.left.hom.toRingHom L.1.frameGL }, by
      have hcomp : B.augmentation.toRingHom.comp f.hom.left.hom.toRingHom =
          A.augmentation.toRingHom := congrArg AlgHom.toRingHom (ArtinLocalAlg.augmentation_comp f)
      refine ⟨by rw [mapFilteredFrobMod_comp, hcomp, L.2.1], ?_⟩
      change ((GeneralLinearGroup.map B.augmentation.toRingHom).comp
        (GeneralLinearGroup.map f.hom.left.hom.toRingHom)) L.1.frameGL = 1
      rw [← GeneralLinearGroup.map_comp, hcomp, L.2.2]⟩
  map_id _ := by
    ext
    · rfl
    · rfl
    · rfl
  map_comp _ _ := by
    ext
    · rfl
    · rfl
    · rfl
private theorem gl_surjective_artinLocalAlg {O : Type u} [CommRing O] {k : Type v} [Field k]
    [Algebra O k] {A' A : ArtinLocalAlg O k} (f : A' ⟶ A)
    (hf : Function.Surjective f.hom.left.hom) (n : ℕ) :
    Function.Surjective (GeneralLinearGroup.map (n := Fin n) f.hom.left.hom.toRingHom) :=
  fun u ↦ by
    let M : Matrix (Fin n) (Fin n) A'.obj.left :=
      Matrix.of fun i j ↦ (hf ((u : Matrix (Fin n) (Fin n) A.obj.left) i j)).choose
    have hM : f.hom.left.hom.toRingHom.mapMatrix M = (u : Matrix (Fin n) (Fin n) A.obj.left) :=
      Matrix.ext fun i j ↦ (hf ((u : Matrix (Fin n) (Fin n) A.obj.left) i j)).choose_spec
    have hdet : IsUnit M.det := by
      rw [ArtinLocalAlg.isUnit_iff_augmentation_ne_zero, ← ArtinLocalAlg.augmentation_hom_apply f]
      change A.augmentation (f.hom.left.hom.toRingHom M.det) ≠ 0
      rw [RingHom.map_det, hM]
      exact ArtinLocalAlg.isUnit_iff_augmentation_ne_zero.mp u.det.isUnit
    exact ⟨GeneralLinearGroup.mk'' M hdet,
      Units.ext (Matrix.ext fun i j ↦ congrFun (congrFun hM i) j)⟩
/-- Formal smoothness of the framed crystalline lifting functor on Artinian local algebras. -/
theorem framedCrystLiftFunctor_smooth {O : Type u} [CommRing O] {k : Type v} [Field k] [Algebra O
    k] {fK n : ℕ} (M₀ : FilteredFrobMod k fK n) {A' A : ArtinLocalAlg O k} (f : A' ⟶ A) (hf :
    Function.Surjective f.hom.left.hom) : Nonempty ((framedCrystLiftFunctor O M₀).obj
    (ArtinLocalAlg.residue O k)) ∧ Subsingleton ((framedCrystLiftFunctor O M₀).obj
    (ArtinLocalAlg.residue O k)) ∧ Function.Surjective ((framedCrystLiftFunctor O M₀).map f) := by
  have haug_id : ∀ x : k, (ArtinLocalAlg.residue O k).augmentation.toRingHom x = x :=
    fun x ↦ DFunLike.congr_fun (congrArg AlgHom.toRingHom ArtinLocalAlg.augmentation_residue) x
  have hgl_eq : ∀ {u : GeneralLinearGroup (Fin n) (ArtinLocalAlg.residue O k).obj.left}
      {v : GeneralLinearGroup (Fin n) k},
      GeneralLinearGroup.map (ArtinLocalAlg.residue O k).augmentation.toRingHom u = v →
      u = v := fun h ↦ Units.ext <| Matrix.ext fun i j ↦ (haug_id _).symm.trans
    (congrFun (congrFun (congrArg (fun g : GeneralLinearGroup (Fin n) k ↦ g.1) h) i) j)
  refine ⟨⟨⟨{ frobMod := M₀, frameGL := 1 },
    filteredFrobMod_ext (funext fun _ ↦ Units.ext (Matrix.ext fun _ _ ↦ haug_id _))
      (funext fun _ ↦ Units.ext (Matrix.ext fun _ _ ↦ haug_id _)), map_one _⟩⟩,
    ⟨fun L₁ L₂ ↦ Subtype.ext ?_⟩, fun L ↦ ?_⟩
  · have hfrob : ∀ L : { L : FramedCrystModLift fK n (ArtinLocalAlg.residue O k) //
        IsFramedCrystModLift M₀ (ArtinLocalAlg.residue O k) L }, L.1.frobMod = M₀ := fun L ↦
      filteredFrobMod_ext
        (funext fun τ ↦ hgl_eq (congrFun (congrArg FilteredFrobMod.filFrame L.2.1) τ))
        (funext fun τ ↦ hgl_eq (congrFun (congrArg FilteredFrobMod.divFrob L.2.1) τ))
    exact framedCrystModLift_ext ((hfrob L₁).trans (hfrob L₂).symm)
      ((hgl_eq L₁.2.2).trans (hgl_eq L₂.2.2).symm)
  · have hgl := gl_surjective_artinLocalAlg f hf n
    let frob' : FilteredFrobMod A'.obj.left fK n :=
      { filFrame := fun τ ↦ (hgl (L.1.frobMod.filFrame τ)).choose
        divFrob := fun τ ↦ (hgl (L.1.frobMod.divFrob τ)).choose }
    let frame' : GeneralLinearGroup (Fin n) A'.obj.left := (hgl L.1.frameGL).choose
    have hfrob_eq : mapFilteredFrobMod f.hom.left.hom.toRingHom frob' = L.1.frobMod :=
      filteredFrobMod_ext (funext fun τ ↦ (hgl _).choose_spec) (funext fun τ ↦ (hgl _).choose_spec)
    have hcomp : A.augmentation.toRingHom.comp f.hom.left.hom.toRingHom =
        A'.augmentation.toRingHom := congrArg AlgHom.toRingHom (ArtinLocalAlg.augmentation_comp f)
    refine ⟨⟨{ frobMod := frob', frameGL := frame' }, ?_, ?_⟩,
      Subtype.ext (framedCrystModLift_ext hfrob_eq (hgl L.1.frameGL).choose_spec)⟩
    · dsimp only
      rw [← hcomp, ← mapFilteredFrobMod_comp, hfrob_eq, L.2.1]
    · dsimp only
      rw [← hcomp, GeneralLinearGroup.map_comp, MonoidHom.comp_apply,
        (hgl L.1.frameGL).choose_spec, L.2.2]

end UnobstructedFrobeniusLifts

section TangentDimensionAndSmoothHull

/-- Framed crystalline relative dimension $n^2 + f_K \cdot n(n-1)/2$. -/
def crystFramedRelDim (fK n : ℕ) : ℕ := n ^ 2 + fK * (n * (n - 1) / 2)
/-- Unframed crystalline relative dimension $1 + f_K \cdot n(n-1)/2$ under scalar centralizer. -/
def crystUnframedRelDim (fK n : ℕ) : ℕ := 1 + fK * (n * (n - 1) / 2)
/-- Unrestricted local framed relative dimension $n^2 + f_K \cdot n^2$ when local $H^2$ vanishes.
-/
def unrestrFramedRelDim (fK n : ℕ) : ℕ := n ^ 2 + fK * n ^ 2
/-- Framed fiber dimension $n^2 - 1$ and parabolic codimension $f_K n(n+1)/2$ ($1 \le n$). -/
theorem crystFramedRelDim_identities {fK n : ℕ} (hn : 1 ≤ n) : crystFramedRelDim fK n =
    crystUnframedRelDim fK n + (n ^ 2 - 1) ∧ unrestrFramedRelDim fK n = crystFramedRelDim fK n + fK
    * (n * (n + 1) / 2) := by
  unfold crystFramedRelDim crystUnframedRelDim unrestrFramedRelDim
  have h1 : 1 ≤ n ^ 2 := sq n ▸ Nat.mul_le_mul hn hn
  obtain ⟨hneg, hpar, _⟩ := card_weightPairs_of_injective hn (w := fun i : Fin n ↦ (i.val : ℤ))
    (fun _ _ hij ↦ Fin.ext (Int.ofNat.inj hij))
  have hp := (card_weightPair_partition (fun i : Fin n ↦ (i.val : ℤ))).2.1
  have hsum : n * (n - 1) / 2 + n * (n + 1) / 2 = n ^ 2 := by omega
  refine ⟨by omega, ?_⟩
  rw [← hsum]
  ring
/-- Cyclic Frobenius shift $\tau \mapsto (\tau + 1) \bmod f_K$ on embeddings ($1 \le f_K$). -/
def frobShift {fK : ℕ} (hfK : 1 ≤ fK) (τ : Fin fK) : Fin fK := ⟨(τ.val + 1) % fK, Nat.mod_lt _ hfK⟩
/-- Fontaine–Laffaille tangent differential on degree-zero parabolic endomorphism tuples. -/
def flDiff {R : Type*} [CommRing R] {fK n : ℕ} (w : Fin fK → Fin n → ℤ) (hfK : 1 ≤ fK) (M :
    FilteredFrobMod R fK n) : (∀ τ : Fin fK, adjointFilSubmodule (w τ) 0 R) →ₗ[R] (Fin fK → Matrix
    (Fin n) (Fin n) R) where
  toFun X τ := (X (frobShift hfK τ)).1 -
      (M.divFrob τ : Matrix (Fin n) (Fin n) R) * leviEndoProj (w τ) R (X τ).1 *
        (↑(M.divFrob τ)⁻¹ : Matrix (Fin n) (Fin n) R)
  map_add' X Y := funext fun τ ↦ by
    simp only [Pi.add_apply, Submodule.coe_add, map_add, mul_add, add_mul]
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.sub_apply, Matrix.add_apply]
    ring
  map_smul' c X := funext fun τ ↦ by
    simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, RingHom.id_apply, map_smul,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
/-- Componentwise formula for the Fontaine–Laffaille tangent differential at embedding $\tau$. -/
@[scoped simp] theorem flDiff_apply {R : Type*} [CommRing R] {fK n : ℕ} (w : Fin fK → Fin n → ℤ)
    (hfK : 1 ≤ fK) (M : FilteredFrobMod R fK n)
    (X : ∀ τ : Fin fK, adjointFilSubmodule (w τ) 0 R) (τ : Fin fK) :
    flDiff w hfK M X τ = (X (frobShift hfK τ)).1 -
        (M.divFrob τ : Matrix (Fin n) (Fin n) R) * leviEndoProj (w τ) R (X τ).1 *
          (↑(M.divFrob τ)⁻¹ : Matrix (Fin n) (Fin n) R) := rfl
/-- Framed Fontaine–Laffaille tangent differential with base evaluation at embedding zero. -/
def framedFLDiff {R : Type*} [CommRing R] {fK n : ℕ} (w : Fin fK → Fin n → ℤ) (hfK : 1 ≤ fK) (M :
    FilteredFrobMod R fK n) : (∀ τ : Fin fK, adjointFilSubmodule (w τ) 0 R) →ₗ[R] (Fin fK → Matrix
    (Fin n) (Fin n) R) × Matrix (Fin n) (Fin n) R where
  toFun X := (flDiff w hfK M X, (X ⟨0, hfK⟩).1)
  map_add' X Y := Prod.ext (map_add (flDiff w hfK M) X Y) rfl
  map_smul' c X := Prod.ext (map_smul (flDiff w hfK M) c X) rfl
private theorem flDiff_ker_vanishes_from_zero {R : Type*} [CommRing R] {fK n : ℕ}
    (w : Fin fK → Fin n → ℤ) (hfK : 1 ≤ fK) (M : FilteredFrobMod R fK n)
    {X : ∀ τ : Fin fK, adjointFilSubmodule (w τ) 0 R} (hfl : flDiff w hfK M X = 0)
    (h0 : (X ⟨0, hfK⟩).1 = 0) : ∀ (m : ℕ) (hm : m < fK), (X ⟨m, hm⟩).1 = 0
  | 0, _ => h0
  | m + 1, hm1 => by
      have hm : m < fK := Nat.lt_of_succ_lt hm1
      have ih : (X ⟨m, hm⟩).1 = 0 := flDiff_ker_vanishes_from_zero w hfK M hfl h0 m hm
      have hshift : frobShift hfK ⟨m, hm⟩ = ⟨m + 1, hm1⟩ := Fin.ext (Nat.mod_eq_of_lt hm1)
      have hstep := congrFun hfl ⟨m, hm⟩
      rwa [flDiff_apply, hshift, ih, map_zero, mul_zero, zero_mul, sub_zero, Pi.zero_apply] at hstep
/-- Unconditional injectivity and trivial kernel of `framedFLDiff` ($1 \le f_K$). -/
theorem framedFLDiff_injective {R : Type*} [CommRing R] {fK n : ℕ} (w : Fin fK → Fin n → ℤ) (hfK :
    1 ≤ fK) (M : FilteredFrobMod R fK n) : Function.Injective (framedFLDiff w hfK M) ∧
    LinearMap.ker (framedFLDiff w hfK M) = ⊥ := by
  have hker : LinearMap.ker (framedFLDiff w hfK M) = ⊥ := eq_bot_iff.mpr fun X hX ↦
    (Submodule.mem_bot R).mpr <| funext fun τ ↦ Subtype.ext <|
      flDiff_ker_vanishes_from_zero w hfK M (congrArg Prod.fst hX) (congrArg Prod.snd hX)
        τ.val τ.isLt
  exact ⟨LinearMap.ker_eq_bot.mp hker, hker⟩
/-- Fontaine–Laffaille Euler–Poincaré tangent formula over a field $k$. -/
theorem finrank_flExt1_euler_poincare {k : Type*} [Field k] {fK n : ℕ} (w : Fin fK → Fin n → ℤ)
    (hfK : 1 ≤ fK) (M : FilteredFrobMod k fK n) : finrank k ((Fin fK → Matrix (Fin n) (Fin n) k) ⧸
    LinearMap.range (flDiff w hfK M)) = finrank k (LinearMap.ker (flDiff w hfK M)) + ∑ τ : Fin fK,
    finrank k (Matrix (Fin n) (Fin n) k ⧸ adjointFilSubmodule (w τ) 0 k) ∧ (1 ≤ n → (∀ τ : Fin fK,
    Function.Injective (w τ)) → finrank k ((Fin fK → Matrix (Fin n) (Fin n) k) ⧸ LinearMap.range
    (flDiff w hfK M)) = finrank k (LinearMap.ker (flDiff w hfK M)) + fK * (n * (n - 1) / 2)) := by
  let δ := flDiff w hfK M
  have hrn_dom : finrank k (LinearMap.range δ) + finrank k (LinearMap.ker δ) =
      ∑ τ : Fin fK, finrank k (adjointFilSubmodule (w τ) 0 k) := by
    have hq := (LinearMap.ker δ).finrank_quotient_add_finrank
    rwa [LinearEquiv.finrank_eq δ.quotKerEquivRange, finrank_pi_fintype] at hq
  have hrn_cod : finrank k ((Fin fK → Matrix (Fin n) (Fin n) k) ⧸ LinearMap.range δ) +
      finrank k (LinearMap.range δ) = ∑ τ : Fin fK,
        (finrank k (Matrix (Fin n) (Fin n) k ⧸ adjointFilSubmodule (w τ) 0 k) +
          finrank k (adjointFilSubmodule (w τ) 0 k)) := by
    have hq := (LinearMap.range δ).finrank_quotient_add_finrank
    rw [finrank_pi_fintype] at hq
    exact hq.trans (Finset.sum_congr rfl fun τ _ ↦
      ((adjointFilSubmodule (w τ) 0 k).finrank_quotient_add_finrank).symm)
  rw [Finset.sum_add_distrib] at hrn_cod
  have hmain : finrank k ((Fin fK → Matrix (Fin n) (Fin n) k) ⧸ LinearMap.range δ) =
      finrank k (LinearMap.ker δ) + ∑ τ : Fin fK,
        finrank k (Matrix (Fin n) (Fin n) k ⧸ adjointFilSubmodule (w τ) 0 k) := by omega
  refine ⟨hmain, fun hn hw ↦ ?_⟩
  have hterm : ∀ τ : Fin fK, finrank k (Matrix _ _ k ⧸ adjointFilSubmodule (w τ) 0 k) =
      n * (n - 1) / 2 := fun τ ↦ (finrank_fil_and_quotient_of_injective hn (hw τ) k).2.2
  simp [δ, hmain, hterm]
/-- Framed crystalline tangent dimension cancellation and unframed Schur specialization. -/
theorem finrank_framedCrystTangent_eq {k : Type*} [Field k] {fK n : ℕ} (w : Fin fK → Fin n → ℤ)
    (hfK : 1 ≤ fK) (M : FilteredFrobMod k fK n) : finrank k (((Fin fK → Matrix (Fin n) (Fin n) k) ×
    Matrix (Fin n) (Fin n) k) ⧸ LinearMap.range (framedFLDiff w hfK M)) = n ^ 2 + ∑ τ : Fin fK,
    finrank k (Matrix (Fin n) (Fin n) k ⧸ adjointFilSubmodule (w τ) 0 k) ∧ (1 ≤ n → (∀ τ : Fin fK,
    Function.Injective (w τ)) → finrank k (((Fin fK → Matrix (Fin n) (Fin n) k) × Matrix (Fin n)
    (Fin n) k) ⧸ LinearMap.range (framedFLDiff w hfK M)) = crystFramedRelDim fK n) ∧ (1 ≤ n → (∀ τ
    : Fin fK, Function.Injective (w τ)) → finrank k (LinearMap.ker (flDiff w hfK M)) = 1 → finrank
    k ((Fin fK → Matrix (Fin n) (Fin n) k) ⧸ LinearMap.range (flDiff w hfK M)) =
    crystUnframedRelDim fK n) := by
  let dsq := framedFLDiff w hfK M
  have hrn_dom : finrank k (LinearMap.range dsq) =
      ∑ τ : Fin fK, finrank k (adjointFilSubmodule (w τ) 0 k) := by
    rw [(LinearEquiv.ofInjective dsq (framedFLDiff_injective w hfK M).1).symm.finrank_eq,
      finrank_pi_fintype]
  have hmat_rk : finrank k (Matrix (Fin n) (Fin n) k) = n ^ 2 := by
    rw [finrank_matrix, Fintype.card_fin, finrank_self, mul_one, sq]
  have hrn_cod : finrank k (((Fin fK → Matrix _ _ k) × Matrix _ _ k) ⧸ LinearMap.range dsq) +
      finrank k (LinearMap.range dsq) = (∑ τ : Fin fK,
        (finrank k (Matrix _ _ k ⧸ adjointFilSubmodule (w τ) 0 k) +
          finrank k (adjointFilSubmodule (w τ) 0 k))) + n ^ 2 := by
    have hq := (LinearMap.range dsq).finrank_quotient_add_finrank
    rw [finrank_prod, finrank_pi_fintype, hmat_rk] at hq
    exact hq.trans (congrArg (· + n ^ 2) (Finset.sum_congr rfl fun τ _ ↦
      hmat_rk ▸ ((adjointFilSubmodule (w τ) 0 k).finrank_quotient_add_finrank).symm))
  rw [Finset.sum_add_distrib] at hrn_cod
  have hgen : finrank k (((Fin fK → Matrix _ _ k) × Matrix _ _ k) ⧸ LinearMap.range dsq) =
      n ^ 2 + ∑ τ : Fin fK, finrank k (Matrix _ _ k ⧸ adjointFilSubmodule (w τ) 0 k) := by omega
  refine ⟨hgen, fun hn hw ↦ ?_, fun hn hw hschur ↦ ?_⟩
  · rw [hgen]
    have hterm : ∀ τ : Fin fK, finrank k (Matrix _ _ k ⧸ adjointFilSubmodule (w τ) 0 k) =
        n * (n - 1) / 2 := fun τ ↦ (finrank_fil_and_quotient_of_injective hn (hw τ) k).2.2
    simp [crystFramedRelDim, hterm]
  · rw [(finrank_flExt1_euler_poincare w hfK M).2 hn hw, hschur, crystUnframedRelDim]
/-- Domain, reducedness, and generic-fiber injectivity for formal power series over $O$. -/
theorem mvPowerSeries_domain_and_map_inj (O : Type*) [CommRing O] [IsDomain O] {K : Type*}
    [CommRing K] [Algebra O K] (hinj : Function.Injective (algebraMap O K)) (d : ℕ) : IsDomain
    (MvPowerSeries (Fin d) O) ∧ IsReduced (MvPowerSeries (Fin d) O) ∧ Function.Injective
    (MvPowerSeries.map (σ := Fin d) (algebraMap O K)) := by
  have hdom : IsDomain (MvPowerSeries (Fin d) O) := NoZeroDivisors.to_isDomain _
  refine ⟨hdom, inferInstance, fun F G hFG ↦ MvPowerSeries.ext fun m ↦ hinj ?_⟩
  simpa [MvPowerSeries.coeff_map] using congrArg (MvPowerSeries.coeff m) hFG
/-- Augmentation ideal of formal power series with zero constant term in $d$ variables. -/
noncomputable def augIdealMvPowerSeries (R : Type*) [CommRing R] (d : ℕ) :
    Ideal (MvPowerSeries (Fin d) R) :=
  RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin d) (R := R))
/-- Linear isomorphism between the cotangent module of `augIdealMvPowerSeries R d` and $R^d$. -/
noncomputable def augIdealCotangentEquiv (R : Type*) [CommRing R] (d : ℕ) : (augIdealMvPowerSeries
    R d).Cotangent ≃ₗ[R] (Fin d → R) := by
  let I := augIdealMvPowerSeries R d
  have hXmul : ∀ (i : Fin d) (H : MvPowerSeries (Fin d) R) (m : Fin d →₀ ℕ),
      MvPowerSeries.coeff m (MvPowerSeries.X i * H) =
        if i ∈ m.support then MvPowerSeries.coeff (m - Finsupp.single i 1) H else 0 := fun i H m ↦
          by
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
    have hiff : Finsupp.single i 1 ≤ m ↔ i ∈ m.support := by
      rw [Finsupp.single_le_iff, Finsupp.mem_support_iff]
      omega
    exact if hm : i ∈ m.support then by simp [hiff.mpr hm, hm] else by simp [mt hiff.mp hm, hm]
  let linMap : I →ₗ[R] (Fin d → R) :=
    { toFun := fun x i ↦ MvPowerSeries.coeff (Finsupp.single i 1) x.1
      map_add' := fun x y ↦ funext fun i ↦ map_add (MvPowerSeries.coeff (Finsupp.single i 1)) x.1
        y.1
      map_smul' := fun r x ↦ funext fun i ↦ map_smul (MvPowerSeries.coeff (Finsupp.single i 1)) r
        x.1 }
  have hsq_zero : ∀ {F : MvPowerSeries (Fin d) R}, F ∈ I ^ 2 →
      ∀ i : Fin d, MvPowerSeries.coeff (Finsupp.single i 1) F = 0 := fun {F} hF i ↦ by
    rw [sq] at hF
    refine Submodule.mul_induction_on hF (fun f hf g hg ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [Finset.mem_antidiagonal] at hpq
    have hle0 : ∀ u : Fin d →₀ ℕ, (∀ j ≠ i, u j = 0) → u i = 0 → u = 0 :=
      fun u hj hi0 ↦ Finsupp.ext fun j ↦ if hji : j = i then hji ▸ hi0 else hj j hji
    have hoff : ∀ j ≠ i, pq.1 j = 0 ∧ pq.2 j = 0 := fun j hji ↦ by
      have hj := congrArg (fun m : Fin d →₀ ℕ ↦ m j) hpq
      simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hji] at hj
      omega
    by_cases h1 : pq.1 i = 0
    · have hf0 : MvPowerSeries.coeff 0 f = 0 := hf
      rw [hle0 pq.1 (fun j hj ↦ (hoff j hj).1) h1, hf0, zero_mul]
    · have hi_sum : pq.1 i + pq.2 i = 1 := by simpa using congrArg (fun m : Fin d →₀ ℕ ↦ m i) hpq
      have hg0 : MvPowerSeries.coeff 0 g = 0 := hg
      rw [hle0 pq.2 (fun j hj ↦ (hoff j hj).2) (by omega), hg0, mul_zero]
  have hmem_sq : ∀ {F : MvPowerSeries (Fin d) R}, F ∈ I →
      (∀ i : Fin d, MvPowerSeries.coeff (Finsupp.single i 1) F = 0) → F ∈ I ^ 2 := fun {F} h0 h1 ↦
        by
    let G : Fin d → MvPowerSeries (Fin d) R := fun i n ↦
      if ∀ j : Fin d, j < i → n j = 0 then MvPowerSeries.coeff (n + Finsupp.single i 1) F else 0
    have hG_mem : ∀ i : Fin d, G i ∈ I := fun i ↦ by
      change MvPowerSeries.constantCoeff (G i) = 0
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
      change G i 0 = 0
      simpa [G] using h1 i
    have hsum_eq : F = ∑ i : Fin d, MvPowerSeries.X i * G i := MvPowerSeries.ext fun m ↦ by
      rw [map_sum]
      by_cases hm0 : m = 0
      · subst hm0
        have hF0 : MvPowerSeries.coeff 0 F = 0 := h0
        rw [hF0]
        exact (Finset.sum_eq_zero fun i _ ↦ MvPowerSeries.coeff_zero_X_mul (G i) i).symm
      · have hsupp : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm0
        let i₀ : Fin d := m.support.min' hsupp
        have hi₀_mem : i₀ ∈ m.support := Finset.min'_mem m.support hsupp
        have hi₀_nz : m i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀_mem
        have hi₀_min : ∀ j < i₀, m j = 0 := fun j hj ↦ Classical.byContradiction fun hj_nz ↦
          not_le_of_gt hj (Finset.min'_le m.support j (Finsupp.mem_support_iff.mpr hj_nz))
        have hterm0 : ∀ i ≠ i₀, MvPowerSeries.coeff m (MvPowerSeries.X i * G i) = 0 := fun i hi ↦ by
          rw [hXmul]
          split_ifs with him
          · have hgt : i₀ < i := lt_of_le_of_ne (Finset.min'_le m.support i him) hi.symm
            change G i (m - Finsupp.single i (1 : ℕ)) = 0
            exact ite_eq_right_iff.mpr fun hj0 ↦ False.elim (hi₀_nz
              (by simpa [Finsupp.single_eq_of_ne (ne_of_lt hgt)] using hj0 i₀ hgt))
          · rfl
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ hterm0 i hi) (by simp), hXmul]
        simp only [hi₀_mem, ↓reduceIte]
        change MvPowerSeries.coeff m F = G i₀ (m - Finsupp.single i₀ (1 : ℕ))
        have hj_min : ∀ j < i₀, (m - Finsupp.single i₀ (1 : ℕ) : Fin d →₀ ℕ) j = 0 :=
          fun j hj ↦ by simp [Finsupp.single_eq_of_ne (ne_of_lt hj), hi₀_min j hj]
        have hadd : m - Finsupp.single i₀ (1 : ℕ) + Finsupp.single i₀ 1 = m := Finsupp.ext fun j ↦
          if hji : j = i₀ then by
            subst hji
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          else by simp [Finsupp.single_eq_of_ne hji]
        dsimp only [G]
        rw [hadd]
        exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h hj_min)).symm
    rw [hsum_eq, sq]
    refine Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_mul ?_ (hG_mem i)
    change MvPowerSeries.constantCoeff (MvPowerSeries.X i) = 0
    simp
  have hker : (I • ⊤ : Submodule (MvPowerSeries (Fin d) R) I).restrictScalars R ≤
      LinearMap.ker linMap := fun x hx ↦
    funext (hsq_zero (I.mem_toCotangent_ker.mp (by rwa [Ideal.toCotangent, Submodule.ker_mkQ])))
  let secFun : (Fin d → R) → I := fun v ↦ ⟨∑ i : Fin d, MvPowerSeries.C (v i) * MvPowerSeries.X i,
    I.sum_mem fun i _ ↦ I.mul_mem_left _ (MvPowerSeries.constantCoeff_X i)⟩
  have hsec : ∀ (v : Fin d → R) (j : Fin d), linMap (secFun v) j = v j := fun v j ↦ by
    change MvPowerSeries.coeff (Finsupp.single j 1) (secFun v).1 = v j
    simp only [secFun, map_sum]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [MvPowerSeries.coeff_X, show Finsupp.single j 1 ≠ Finsupp.single i 1 from fun heq ↦ by
        have hval := congrArg (fun m : Fin d →₀ ℕ ↦ m j) heq
        simp [Finsupp.single_eq_of_ne hij.symm] at hval]
    · simp
  refine
    { toFun := Submodule.liftQ _ linMap hker, map_add' := map_add _, map_smul' := map_smul _
      invFun := fun v ↦ I.toCotangent (secFun v), right_inv := fun v ↦ funext (hsec v)
      left_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := I.toCotangent_surjective q
        rw [I.toCotangent_eq]
        exact hmem_sq (I.sub_mem (secFun _).2 x.2) fun j ↦ by
          rw [map_sub]
          exact sub_eq_zero.mpr (hsec (linMap x) j) }
/-- Linear-coefficient formula and exact crystalline rank of the augmentation cotangent. -/
theorem finrank_augIdealCotangent_cryst (R : Type*) [CommRing R] [StrongRankCondition R] (fK n : ℕ)
    (x : augIdealMvPowerSeries R (crystFramedRelDim fK n)) (i : Fin (crystFramedRelDim fK n)) :
    augIdealCotangentEquiv R (crystFramedRelDim fK n) ((augIdealMvPowerSeries R (crystFramedRelDim
    fK n)).toCotangent x) i = MvPowerSeries.coeff (Finsupp.single i 1) x.1 ∧ finrank R
    (augIdealMvPowerSeries R (crystFramedRelDim fK n)).Cotangent = crystFramedRelDim fK n := by
  refine ⟨rfl, ?_⟩
  rw [LinearEquiv.finrank_eq (augIdealCotangentEquiv R (crystFramedRelDim fK n)), finrank_fin_fun]
/-- Local $O$-algebra evaluation of formal power series on the Artinian maximal ideal. -/
noncomputable def artinMaxIdealEval {O : Type u} [CommRing O] {k : Type v} [Field k] [Algebra O k]
    {d : ℕ} (A : ArtinLocalAlg O k) (x : Fin d → maximalIdeal A.obj.left) : MvPowerSeries (Fin d) O
    →ₐ[O] A.obj.left := by
  have hnil : IsNilpotent (maximalIdeal A.obj.left) :=
    IsLocalRing.ringJacobson_eq_maximalIdeal A.obj.left ▸
      IsArtinianRing.isNilpotent_jacobson A.obj.left
  let K : ℕ := hnil.choose
  have hK : maximalIdeal A.obj.left ^ K = ⊥ := hnil.choose_spec.trans Ideal.zero_eq_bot
  let N : ℕ := K + 2
  have hprod : ∀ (s : Finset (Fin d)) (m : Fin d →₀ ℕ),
      (∏ i ∈ s, (x i : A.obj.left) ^ m i) ∈ maximalIdeal A.obj.left ^ (∑ i ∈ s, m i) := fun s m ↦
    Finset.induction_on s (by simp [Ideal.one_eq_top]) fun j t hjt ih ↦ by
      rw [Finset.prod_insert hjt, Finset.sum_insert hjt, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (x j).2 (m j)) ih
  refine
    { toFun := fun F ↦ MvPolynomial.aeval (fun i ↦ (x i : A.obj.left)) (F.truncTotal N)
      map_one' := by rw [MvPowerSeries.truncTotal_one (by omega), map_one]
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun F G ↦ by rw [map_add, map_add]
      map_mul' := fun F G ↦ by
        rw [← map_mul, ← sub_eq_zero, ← map_sub, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        by_cases hlt : m.degree < K
        · refine False.elim ((MvPolynomial.mem_support_iff.mp hm) ?_)
          rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_truncTotal _ (by omega : m.degree < N),
            MvPowerSeries.coeff_truncTotal_mul_truncTotal_eq_coeff_mul F G (by omega), sub_self]
        · have hm_mem := Ideal.pow_le_pow_right (not_lt.mp hlt) (hprod m.support m)
          rw [hK, Ideal.mem_bot] at hm_mem
          rw [hm_mem, mul_zero]
      commutes' := fun r ↦ by
        have hC :
            (MvPowerSeries.C r : MvPowerSeries (Fin d) O).truncTotal N = MvPolynomial.C r := by
          rw [← MvPolynomial.coe_C, (MvPowerSeries.truncTotal_coe_eq_self_iff _ (by omega)).mpr]
          rw [MvPolynomial.totalDegree_C]
          omega
        rw [← MvPowerSeries.c_eq_algebraMap, hC, MvPolynomial.aeval_C] }
private theorem artinMaxIdeal_nilpotent_bound {O : Type u} [CommRing O] {k : Type v} [Field k]
    [Algebra O k] {d : ℕ} (B : ArtinLocalAlg O k) (y : Fin d → maximalIdeal B.obj.left) :
    ∀ m : Fin d →₀ ℕ,
      (IsLocalRing.ringJacobson_eq_maximalIdeal B.obj.left ▸
        IsArtinianRing.isNilpotent_jacobson B.obj.left).choose + 2 ≤ m.degree →
      (∏ i ∈ m.support, (y i : B.obj.left) ^ m i) = 0 := fun m hm ↦ by
  have hall : ∀ s : Finset (Fin d),
      (∏ i ∈ s, (y i : B.obj.left) ^ m i) ∈ maximalIdeal B.obj.left ^ (∑ i ∈ s, m i) := fun s ↦
    Finset.induction_on s (by simp [Ideal.one_eq_top]) fun j t hjt ih ↦ by
      rw [Finset.prod_insert hjt, Finset.sum_insert hjt, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (y j).2 (m j)) ih
  let hnil : IsNilpotent (maximalIdeal B.obj.left) :=
    IsLocalRing.ringJacobson_eq_maximalIdeal B.obj.left ▸
      IsArtinianRing.isNilpotent_jacobson B.obj.left
  have hdeg : m.degree = ∑ i ∈ m.support, m i := rfl
  have hm_mem := Ideal.pow_le_pow_right (by omega : hnil.choose ≤ ∑ i ∈ m.support, m i)
    (hall m.support)
  rwa [hnil.choose_spec, Ideal.zero_eq_bot, Ideal.mem_bot] at hm_mem
private theorem artinMaxIdealEval_eq_truncTotal {O : Type u} [CommRing O] {k : Type v} [Field k]
    [Algebra O k] {d : ℕ} (A : ArtinLocalAlg O k) (x : Fin d → maximalIdeal A.obj.left) (M : ℕ) (hM
    : ∀ m : Fin d →₀ ℕ, M ≤ m.degree → (∏ i ∈ m.support, (x i : A.obj.left) ^ m i) = 0) (F :
    MvPowerSeries (Fin d) O) : artinMaxIdealEval A x F = MvPolynomial.aeval (fun i ↦ (x i :
    A.obj.left)) (F.truncTotal M) := by
  let N : ℕ := (IsLocalRing.ringJacobson_eq_maximalIdeal A.obj.left ▸
    IsArtinianRing.isNilpotent_jacobson A.obj.left).choose + 2
  have hN := artinMaxIdeal_nilpotent_bound A x
  change MvPolynomial.aeval (fun i ↦ (x i : A.obj.left)) (F.truncTotal N) = _
  rw [← sub_eq_zero, ← map_sub, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  by_cases hlt : m.degree < min N M
  · refine False.elim ((MvPolynomial.mem_support_iff.mp hm) ?_)
    rw [MvPolynomial.coeff_sub,
      MvPowerSeries.coeff_truncTotal F (lt_of_lt_of_le hlt (min_le_left N M)),
      MvPowerSeries.coeff_truncTotal F (lt_of_lt_of_le hlt (min_le_right N M)), sub_self]
  · rcases le_total N M with hNM | hMN
    · rw [hN m (le_trans (min_eq_left hNM).symm.le (not_lt.mp hlt)), mul_zero]
    · rw [hM m (le_trans (min_eq_right hMN).symm.le (not_lt.mp hlt)), mul_zero]
/-- Variable evaluation and formal smoothness of `artinMaxIdealEval` on `ArtinLocalAlg O k`. -/
theorem artinMaxIdealEval_smooth {O : Type u} [CommRing O] {k : Type v} [Field k] [Algebra O k] {d
    : ℕ} {A' A : ArtinLocalAlg O k} (f : A' ⟶ A) (hf : Function.Surjective f.hom.left.hom) (x : Fin
    d → maximalIdeal A.obj.left) : (∀ i : Fin d, artinMaxIdealEval A x (MvPowerSeries.X i) = (x i :
    A.obj.left)) ∧ Subsingleton (Fin d → maximalIdeal (ArtinLocalAlg.residue O k).obj.left) ∧ (∃ x'
    : Fin d → maximalIdeal A'.obj.left, f.hom.left.hom.comp (artinMaxIdealEval A' x') =
    artinMaxIdealEval A x) := by
  refine ⟨fun i ↦ ?_, ⟨fun y₁ y₂ ↦ funext fun i ↦ Subtype.ext ?_⟩, ?_⟩
  · let L : ℕ := (IsLocalRing.ringJacobson_eq_maximalIdeal A.obj.left ▸
      IsArtinianRing.isNilpotent_jacobson A.obj.left).choose + 2
    rw [artinMaxIdealEval_eq_truncTotal A x L (artinMaxIdeal_nilpotent_bound A x)]
    have hX : (MvPowerSeries.X i : MvPowerSeries (Fin d) O).truncTotal L = MvPolynomial.X i := by
      rw [← MvPolynomial.coe_X, (MvPowerSeries.truncTotal_coe_eq_self_iff _ (by omega)).mpr]
      have hle1 : (MvPolynomial.X i : MvPolynomial (Fin d) O).totalDegree ≤ 1 := by
        rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
        intro m hm
        have hmeq : m = Finsupp.single i 1 := Classical.byContradiction fun hne ↦
          (MvPolynomial.mem_support_iff.mp hm) (by
            rw [MvPolynomial.coeff_X]
            exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne h.symm))
        subst hmeq
        change (Finsupp.single i (1 : ℕ)).sum (fun _ e ↦ e) ≤ 1
        rw [Finsupp.sum_single_index rfl]
      omega
    rw [hX, MvPolynomial.aeval_X]
  · have hy : ∀ y : Fin d → maximalIdeal (ArtinLocalAlg.residue O k).obj.left, (y i).1 = 0 :=
      fun y ↦ by
        have h0 := ArtinLocalAlg.augmentation_eq_zero_iff.mpr (y i).2
        rwa [DFunLike.congr_fun ArtinLocalAlg.augmentation_residue (y i).1] at h0
    exact (hy y₁).trans (hy y₂).symm
  · let x' : Fin d → maximalIdeal A'.obj.left := fun i ↦
      ⟨(hf (x i).1).choose, ArtinLocalAlg.augmentation_eq_zero_iff.mp (by
        rw [← ArtinLocalAlg.augmentation_hom_apply f, (hf (x i).1).choose_spec]
        exact ArtinLocalAlg.augmentation_eq_zero_iff.mpr (x i).2)⟩
    let L₁ : ℕ := (IsLocalRing.ringJacobson_eq_maximalIdeal A'.obj.left ▸
      IsArtinianRing.isNilpotent_jacobson A'.obj.left).choose + 2
    let L₂ : ℕ := (IsLocalRing.ringJacobson_eq_maximalIdeal A.obj.left ▸
      IsArtinianRing.isNilpotent_jacobson A.obj.left).choose + 2
    let M := max L₁ L₂
    refine ⟨x', AlgHom.ext fun F ↦ ?_⟩
    rw [AlgHom.comp_apply, artinMaxIdealEval_eq_truncTotal A' x' M (fun m hm ↦
        artinMaxIdeal_nilpotent_bound A' x' m (le_trans (le_max_left L₁ L₂) hm)),
      artinMaxIdealEval_eq_truncTotal A x M (fun m hm ↦
        artinMaxIdeal_nilpotent_bound A x m (le_trans (le_max_right L₁ L₂) hm)),
      MvPolynomial.comp_aeval_apply,
      show (fun i ↦ f.hom.left.hom (x' i : A'.obj.left)) = fun i ↦ (x i : A.obj.left) from
        funext fun i ↦ (hf (x i).1).choose_spec]
/-- Polarized split-place lifting pair $(\rho_w, \rho_{\bar{w}})$ over a commutative ring $A$. -/
structure SplitPlacePolLift (G : Type*) [Group G] (A : Type*) [CommRing A] (n : ℕ) where
  /-- Representation at the chosen factor $w$ above a split place. -/
  repLeft : G →* GeneralLinearGroup (Fin n) A
  /-- Representation at the conjugate factor $\bar{w}$ above a split place. -/
  repRight : G →* GeneralLinearGroup (Fin n) A
/-- Extensionality for split-place lifting pairs. -/
@[scoped ext]
theorem splitPlacePolLift_ext {G : Type*} [Group G] {A : Type*} [CommRing A] {n : ℕ} {L₁ L₂ :
    SplitPlacePolLift G A n} (hL : L₁.repLeft = L₂.repLeft) (hR : L₁.repRight = L₂.repRight) : L₁ =
    L₂ := by
  cases L₁
  cases L₂
  congr
/-- Conjugate-self-dual polarization relation at a split place. -/
def IsSplitPlacePolarized {G : Type*} [Group G] {A : Type*} [CommRing A] {n : ℕ}
    (nu : G →* Aˣ) (L : SplitPlacePolLift G A n) : Prop :=
  ∀ g : G, (L.repRight g : Matrix (Fin n) (Fin n) A) =
    (nu g : A) • (↑(L.repLeft g)⁻¹ : Matrix (Fin n) (Fin n) A).transpose
/-- Multiplier-twisted contragredient representation $g \mapsto \nu(g) \cdot (\rho(g)^{-1})^T$. -/
def contragredientTwistHom {G : Type*} [Group G] {A : Type*} [CommRing A] {n : ℕ} (nu : G →* Aˣ) (ρ
    : G →* GeneralLinearGroup (Fin n) A) : G →* GeneralLinearGroup (Fin n) A where
  toFun g := ⟨((nu g : Aˣ) : A) • (↑(ρ g)⁻¹ : Matrix (Fin n) (Fin n) A).transpose,
     (((nu g)⁻¹ : Aˣ) : A) • (ρ g : Matrix (Fin n) (Fin n) A).transpose,
     by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, one_smul, ← Matrix.transpose_mul, Units.mul_inv,
          Matrix.transpose_one],
     by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_smul, ← Matrix.transpose_mul, Units.inv_mul,
          Matrix.transpose_one]⟩
  map_one' := Units.ext (Matrix.ext fun _ _ ↦ by simp)
  map_mul' g h := Units.ext <| by
    change ((nu (g * h) : Aˣ) : A) • (↑(ρ (g * h))⁻¹ : Matrix (Fin n) (Fin n) A).transpose =
      (((nu g : Aˣ) : A) • (↑(ρ g)⁻¹ : Matrix (Fin n) (Fin n) A).transpose) *
        (((nu h : Aˣ) : A) • (↑(ρ h)⁻¹ : Matrix (Fin n) (Fin n) A).transpose)
    rw [map_mul, map_mul, _root_.mul_inv_rev, Units.val_mul ((ρ h)⁻¹) ((ρ g)⁻¹),
      Matrix.transpose_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Units.val_mul]
/-- Equivalence between polarized split-place lifts and $\mathrm{GL}_n(A)$ homomorphisms. -/
def splitPlacePolLiftEquiv {G : Type*} [Group G] {A : Type*} [CommRing A] {n : ℕ} (nu : G →* Aˣ) :
    { L : SplitPlacePolLift G A n // IsSplitPlacePolarized nu L } ≃ (G →* GeneralLinearGroup (Fin
    n) A) where
  toFun L := L.1.repLeft
  invFun ρ := ⟨{ repLeft := ρ, repRight := contragredientTwistHom nu ρ }, fun _ ↦ rfl⟩
  left_inv L := Subtype.ext <| splitPlacePolLift_ext rfl <|
    MonoidHom.ext fun g ↦ Units.ext (L.2 g).symm
  right_inv _ := rfl
/-- Components of the inverse split-place polarization equivalence. -/
@[scoped simp] theorem splitPlacePolLiftEquiv_symm {G : Type*} [Group G] {A : Type*} [CommRing A]
    {n : ℕ} (nu : G →* Aˣ) (ρ : G →* GeneralLinearGroup (Fin n) A) :
    ((splitPlacePolLiftEquiv nu).symm ρ).1.repLeft = ρ ∧
      ((splitPlacePolLiftEquiv nu).symm ρ).1.repRight = contragredientTwistHom nu ρ := ⟨rfl, rfl⟩
/-- Dual twisted Hodge–Tate weight family $i \mapsto m - w(n - 1 - i)$. -/
def dualFLWeight {n : ℕ} (m : ℤ) (w : Fin n → ℤ) : Fin n → ℤ := fun i ↦ m - w i.rev
/-- Preservation of strictly ordered Fontaine–Laffaille weights under dual weight twisting. -/
theorem isStrictlyOrderedFLWeight_dual {n ℓ : ℕ} (m : ℤ) {w : Fin n → ℤ} (hw :
    IsStrictlyOrderedFLWeight ℓ w) : IsStrictlyOrderedFLWeight ℓ (dualFLWeight m w) :=
  ⟨fun _ _ hij ↦ sub_lt_sub_left (hw.1 (Fin.rev_lt_rev.mpr hij)) m, hw.2.1, fun i j ↦ by
    simpa [dualFLWeight, sub_sub_sub_cancel_left] using hw.2.2 j.rev i.rev⟩
end TangentDimensionAndSmoothHull
section GroundRealizationsAndSharpness
/-- Trivial adapted filtered Frobenius module with identity frames and identity Frobenius. -/
def trivialFrobMod (R : Type*) [CommRing R] (fK n : ℕ) : FilteredFrobMod R fK n :=
  ⟨fun _ ↦ 1, fun _ ↦ 1⟩
/-- Permutation-matrix homomorphism $\mathrm{Perm}(\mathrm{Fin}\,n) \to \mathrm{GL}_n(R)$. -/
def permGLHom (R : Type*) [CommRing R] (n : ℕ) :
    Equiv.Perm (Fin n) →* GeneralLinearGroup (Fin n) R :=
  let pm : Equiv.Perm (Fin n) → Matrix (Fin n) (Fin n) R :=
    fun σ ↦ Matrix.of fun i j ↦ if i = σ j then 1 else 0
  have hmul : ∀ σ τ : Equiv.Perm (Fin n), pm (σ * τ) = pm σ * pm τ := fun σ τ ↦
    Matrix.ext fun i k ↦ by
      simp only [pm, Matrix.of_apply, Matrix.mul_apply, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [Finset.sum_eq_single (τ k)]
      · exact if h : i = σ (τ k) then by simp [h] else by simp [h]
      · exact fun j _ hj ↦ by simp [show j ≠ τ k from hj]
      · simp
  have hone : pm 1 = 1 := Matrix.ext fun i j ↦
    if h : i = j then by simp [pm, h, Matrix.one_apply] else by simp [pm, h, Matrix.one_apply_ne h]
  { toFun := fun σ ↦ ⟨pm σ, pm σ⁻¹, by rw [← hmul, mul_inv_cancel, hone],
      by rw [← hmul, inv_mul_cancel, hone]⟩
    map_one' := Units.ext hone, map_mul' := fun σ τ ↦ Units.ext (hmul σ τ) }
/-- Cyclic coordinate-shift permutation on $\mathrm{Fin}\,n$. -/
def cyclicPerm (n : ℕ) : Equiv.Perm (Fin n) := match n with
  | 0 => 1
  | _ + 1 =>
    { toFun := fun i ↦ i + 1, invFun := fun i ↦ i - 1
      left_inv := fun i ↦ add_sub_cancel_right i 1, right_inv := fun i ↦ sub_add_cancel i 1 }
/-- Cyclic-Frobenius adapted filtered module with cyclic permutation Frobenius matrix. -/
def cyclicFrobMod (R : Type*) [CommRing R] (fK n : ℕ) : FilteredFrobMod R fK n :=
  ⟨fun _ ↦ 1, fun _ ↦ permGLHom R n (cyclicPerm n)⟩
private theorem leviEndoProj_eq_diagonal {n : ℕ} {w₀ : Fin n → ℤ} (hw₀ : Function.Injective w₀)
    (R : Type*) [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    leviEndoProj w₀ R A = Matrix.diagonal (fun i ↦ A i i) := Matrix.ext fun i j ↦ by
  rw [leviEndoProj_apply]
  exact if hij : i = j then by simp [hij] else by
    rw [Matrix.diagonal_apply_ne _ hij]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (hw₀ h) hij
private theorem trivialFrobMod_ker_const {k : Type*} [Field k] {fK n : ℕ} (hfK : 1 ≤ fK)
    {M : Fin fK → Matrix (Fin n) (Fin n) k}
    (hrel : ∀ τ : Fin fK, M (frobShift hfK τ) = Matrix.diagonal (fun i ↦ M τ i i)) :
    ∀ (m : ℕ) (hm : m < fK), M ⟨m, hm⟩ = Matrix.diagonal (fun i ↦ M ⟨0, hfK⟩ i i)
  | 0, _ => by
      let prev : Fin fK := ⟨fK - 1, Nat.sub_lt hfK Nat.zero_lt_one⟩
      have hsh : frobShift hfK prev = ⟨0, hfK⟩ := Fin.ext <| by
        simp only [frobShift, prev]
        rw [show fK - 1 + 1 = fK by omega, Nat.mod_self]
      have hp := hsh ▸ hrel prev
      exact Matrix.ext fun i j ↦ if hij : i = j then by simp [hij] else by
        rw [hp, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]
  | m + 1, hm1 => by
      have hm : m < fK := Nat.lt_of_succ_lt hm1
      have hsh : frobShift hfK ⟨m, hm⟩ = ⟨m + 1, hm1⟩ := Fin.ext (Nat.mod_eq_of_lt hm1)
      have hp := hrel ⟨m, hm⟩
      rw [hsh, trivialFrobMod_ker_const hfK hrel m hm] at hp
      simpa using hp
/-- Kernel dimension $n$ of `flDiff` on the split trivial Frobenius module ($1 \le f_K$). -/
theorem finrank_ker_flDiff_trivialFrobMod {k : Type*} [Field k] {fK n : ℕ} (hfK : 1 ≤ fK) {w₀ : Fin
    n → ℤ} (hw₀ : Function.Injective w₀) : finrank k (LinearMap.ker (flDiff (fun _ : Fin fK ↦ w₀)
    hfK (trivialFrobMod k fK n))) = n := by
  let w : Fin fK → Fin n → ℤ := fun _ ↦ w₀
  let e : LinearMap.ker (flDiff w hfK (trivialFrobMod k fK n)) ≃ₗ[k] (Fin n → k) :=
    { toFun := fun X i ↦ (X.1 ⟨0, hfK⟩).1 i i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun d ↦ ⟨fun _ ↦ ⟨Matrix.diagonal d, fun i j hij ↦
          Matrix.diagonal_apply_ne d (fun h ↦ absurd (h ▸ hij) (by simp))⟩, by
          ext τ i j
          simp only [flDiff_apply, trivialFrobMod, Units.val_one, inv_one, one_mul, mul_one,
            w, leviEndoProj_eq_diagonal hw₀, Matrix.diagonal_apply_eq, sub_self, Pi.zero_apply]⟩
      left_inv := fun X ↦ by
        have hrel : ∀ τ : Fin fK, (X.1 (frobShift hfK τ)).1 =
            Matrix.diagonal (fun i ↦ (X.1 τ).1 i i) := fun τ ↦ by
          have hτ := congrFun X.2 τ
          simpa [flDiff_apply, trivialFrobMod, w, leviEndoProj_eq_diagonal hw₀, sub_eq_zero]
            using hτ
        ext τ i j
        exact (trivialFrobMod_ker_const hfK (M := fun t ↦ (X.1 t).1) hrel τ.val τ.isLt) ▸ rfl
      right_inv := fun d ↦ funext fun i ↦ by simp }
  rw [LinearEquiv.finrank_eq e, finrank_fin_fun]
/-- Rank-three regular Hodge–Tate weights `[0, 1, 2]` in the unitary rank-three setting. -/
def flWeightThree : Fin 3 → ℤ := ![0, 1, 2]
/-- Rank-four regular Hodge–Tate weights `[0, 1, 2, 3]`. -/
def flWeightFour : Fin 4 → ℤ := ![0, 1, 2, 3]
private theorem strictMono_flWeightThree : StrictMono flWeightThree :=
  Fin.strictMono_iff_lt_succ.mpr (by simp [Fin.forall_fin_two, flWeightThree])
private theorem strictMono_flWeightFour : StrictMono flWeightFour :=
  Fin.strictMono_iff_lt_succ.mpr (Fin.forall_fin_succ.mpr ⟨by simp [flWeightFour],
    by simp [Fin.forall_fin_two, flWeightFour]⟩)
private theorem strictMono_pair0b {b : ℤ} (hb : 0 < b) : StrictMono (![0, b] : Fin 2 → ℤ) :=
  Fin.strictMono_iff_lt_succ.mpr
    (Fin.cases (by simpa using hb) fun i ↦ (Nat.not_lt_zero _ i.2).elim)
private theorem prime_of_small {p : ℕ} (hp : p = 5 ∨ p = 7 ∨ p = 11) : Nat.Prime p :=
  Nat.prime_def_lt.mpr ⟨by omega, fun m hmp ⟨k, hk⟩ ↦ by
    rcases (by omega : k ≤ 1 ∨ 2 ≤ k) with hk1 | hk2
    · have := Nat.mul_le_mul_left m hk1
      omega
    · rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | rfl | rfl | hm4
      · omega
      · rfl
      · omega
      · omega
      · rcases (by omega : k = 2 ∨ 3 ≤ k) with rfl | hk3
        · omega
        · have := Nat.mul_le_mul hm4 hk3
          omega⟩
private theorem prime_small : Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 11 :=
  ⟨prime_of_small (Or.inl rfl), prime_of_small (Or.inr (Or.inl rfl)),
    prime_of_small (Or.inr (Or.inr rfl))⟩
/-- Scalar centralizer dimension $1$ on the rank-three cyclic Frobenius module ($f_K = 1$). -/
theorem finrank_ker_flDiff_cyclicThree {k : Type*} [Field k] : finrank k (LinearMap.ker (flDiff
    (fun _ : Fin 1 ↦ flWeightThree) (le_refl 1) (cyclicFrobMod k 1 3))) = 1 := by
  have hw₀ : Function.Injective flWeightThree := strictMono_flWeightThree.injective
  let P := permGLHom k 3 (cyclicPerm 3)
  let e : LinearMap.ker (flDiff (fun _ : Fin 1 ↦ flWeightThree) (le_refl 1)
      (cyclicFrobMod k 1 3)) ≃ₗ[k] k :=
    { toFun := fun X ↦ (X.1 0).1 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨fun _ ↦ ⟨c • 1, (adjointFilSubmodule flWeightThree 0 k).smul_mem c
        (mul_and_one_mem_adjointFilSubmodule (w := flWeightThree) (r := 0) (s := 0) (R := k)
          (adjointFilSubmodule flWeightThree 0 k).zero_mem
          (adjointFilSubmodule flWeightThree 0 k).zero_mem).2⟩, by
        ext τ i j
        have hlevi : leviEndoProj flWeightThree k (c • (1 : Matrix (Fin 3) (Fin 3) k)) = c • 1 :=
          Matrix.ext fun a b ↦ by
            rw [leviEndoProj_eq_diagonal hw₀]
            exact if hab : a = b then by simp [hab] else
              (Matrix.diagonal_apply_ne _ hab).trans (by simp [Matrix.one_apply_ne hab])
        change ((c • (1 : Matrix (Fin 3) (Fin 3) k)) -
          (P : Matrix (Fin 3) (Fin 3) k) * leviEndoProj flWeightThree k (c • 1) *
            (↑P⁻¹ : Matrix (Fin 3) (Fin 3) k)) i j = 0
        rw [hlevi, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, Units.mul_inv, sub_self,
          Matrix.zero_apply]⟩
      left_inv := fun X ↦ by
        have h0 := congrFun X.2 0
        rw [flDiff_apply, Subsingleton.elim (frobShift (le_refl 1) 0) 0, Pi.zero_apply,
          sub_eq_zero] at h0
        have hcomm : (P : Matrix (Fin 3) (Fin 3) k) * Matrix.diagonal (fun a ↦ (X.1 0).1 a a) =
            Matrix.diagonal (fun a ↦ (X.1 0).1 (a - 1) (a - 1)) *
              (P : Matrix (Fin 3) (Fin 3) k) := Matrix.ext fun i j ↦ by
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
          change (if i = j + 1 then (1 : k) else 0) * (X.1 0).1 j j =
            (X.1 0).1 (i - 1) (i - 1) * (if i = j + 1 then (1 : k) else 0)
          exact if h : i = j + 1 then by simp [h] else by simp [h]
        have hX_diag : (X.1 0).1 = Matrix.diagonal (fun a ↦ (X.1 0).1 (a - 1) (a - 1)) := by
          change (X.1 0).1 = (P : Matrix (Fin 3) (Fin 3) k) *
            leviEndoProj flWeightThree k (X.1 0).1 * (↑P⁻¹ : Matrix (Fin 3) (Fin 3) k) at h0
          calc (X.1 0).1 = (P : Matrix (Fin 3) (Fin 3) k) *
                leviEndoProj flWeightThree k (X.1 0).1 * (↑P⁻¹ : Matrix (Fin 3) (Fin 3) k) := h0
            _ = _ := by rw [leviEndoProj_eq_diagonal hw₀, hcomm, Matrix.mul_assoc, Units.mul_inv,
              mul_one]
        have hd0 : (X.1 0).1 0 0 = (X.1 0).1 2 2 := congrFun (congrFun hX_diag 0) 0
        have hd1 : (X.1 0).1 1 1 = (X.1 0).1 0 0 := congrFun (congrFun hX_diag 1) 1
        ext τ i j
        rw [Subsingleton.elim τ 0]
        by_cases hij : i = j
        · subst hij
          fin_cases i
          · simp
          · simpa using hd1.symm
          · simpa using hd0
        · rw [congrFun (congrFun hX_diag i) j, Matrix.diagonal_apply_ne _ hij]
          simp [Matrix.one_apply_ne hij]
      right_inv := fun _ ↦ by simp }
  rw [LinearEquiv.finrank_eq e, finrank_self]
/-- Canonical untwisted square-zero lift over $\mathbb{Z}/25\mathbb{Z}$ in rank two. -/
def frobModLiftZMod25A : FilteredFrobMod (ZMod 25) 1 2 := cyclicFrobMod (ZMod 25) 1 2
/-- Perturbed square-zero lift over $\mathbb{Z}/25\mathbb{Z}$ in rank two. -/
def frobModLiftZMod25B : FilteredFrobMod (ZMod 25) 1 2 :=
  ⟨fun _ ↦ 1, fun _ ↦ ⟨Matrix.of ![![1, 5], ![0, 1]], Matrix.of ![![1, -5], ![0, 1]],
    Matrix.ext (by simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]),
    Matrix.ext (by simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two])⟩ *
      permGLHom (ZMod 25) 2 (cyclicPerm 2)⟩
/-- Perturbed square-zero lift over $\mathbb{Z}/49\mathbb{Z}$ in rank two. -/
def frobModLiftZMod49 : FilteredFrobMod (ZMod 49) 1 2 :=
  ⟨fun _ ↦ 1, fun _ ↦ ⟨Matrix.of ![![1, 7], ![0, 1]], Matrix.of ![![1, -7], ![0, 1]],
    Matrix.ext (by simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]),
    Matrix.ext (by simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two])⟩ *
      permGLHom (ZMod 49) 2 (cyclicPerm 2)⟩
/-- Ground framed crystalline lift over the rational residue algebra in rank two. -/
def framedLiftRankTwoQ : FramedCrystModLift 1 2 (ArtinLocalAlg.residue ℤ ℚ) :=
  ⟨cyclicFrobMod ℚ 1 2, 1⟩
/-- Ground framed crystalline lift over the rational dual numbers in rank three. -/
def framedLiftRankThreeDualQ : FramedCrystModLift 1 3 (ArtinLocalAlg.dualNumbers ℤ ℚ) :=
  ⟨cyclicFrobMod (ArtinLocalAlg.dualNumbers ℤ ℚ).obj.left 1 3, 1⟩
/-- Ground split-place polarized lifting pair over $\mathbb{Z}$ in rank two. -/
def splitPolLiftIntTwo : SplitPlacePolLift (Equiv.Perm (Fin 2)) ℤ 2 :=
  ((splitPlacePolLiftEquiv (1 : Equiv.Perm (Fin 2) →* ℤˣ)).symm (permGLHom ℤ 2)).1
/-- Ground split-place polarized lifting pair over $\mathbb{Q}$ in rank three. -/
def splitPolLiftRatThree : SplitPlacePolLift (Equiv.Perm (Fin 3)) ℚ 3 :=
  ((splitPlacePolLiftEquiv (1 : Equiv.Perm (Fin 3) →* ℚˣ)).symm (permGLHom ℚ 3)).1
/-- Ground $12$-variable formal power series over $\mathbb{Z}$ in the unitary rank-three case. -/
noncomputable def crystPowerSeriesU3 : MvPowerSeries (Fin 12) ℤ :=
  MvPowerSeries.X 0 + MvPowerSeries.C 2 * MvPowerSeries.X 11
/-- Ground verification of Fontaine–Laffaille weights in ranks one through four. -/
theorem ground_ordered_flWeights : IsFontaineLaffailleWeight 5 (![0, 1] : Fin 2 → ℤ) ∧
    IsStrictlyOrderedFLWeight 5 (![0] : Fin 1 → ℤ) ∧ IsStrictlyOrderedFLWeight 5 flWeightThree ∧
    IsStrictlyOrderedFLWeight 7 flWeightFour :=
  ⟨(isStrictlyOrderedFLWeight_of_endpoints (by omega) (by omega)
      (strictMono_pair0b (by omega)) (by simp)).2,
   isStrictlyOrderedFLWeight_of_endpoints (le_refl 1) (by omega)
     (fun i j hij ↦ absurd hij (Subsingleton.elim i j ▸ lt_irrefl j)) (by simp),
   isStrictlyOrderedFLWeight_of_endpoints (by omega) (by omega)
     strictMono_flWeightThree (by simp [flWeightThree]),
   isStrictlyOrderedFLWeight_of_endpoints (by omega) (by omega)
     strictMono_flWeightFour (by simp [flWeightFour])⟩
/-- Ground crystalline relative dimensions in ranks one and two. -/
theorem ground_crystRelDims_lowRank :
    crystFramedRelDim 1 1 = 1 ∧ crystFramedRelDim 1 2 = 5 ∧ crystFramedRelDim 2 2 = 6 :=
  ⟨rfl, rfl, rfl⟩
/-- Ground crystalline relative dimensions in ranks three and four. -/
theorem ground_crystRelDims_u3_and_gl4 : crystFramedRelDim 1 3 = 12 ∧ crystUnframedRelDim 1 3 = 4 ∧
    crystFramedRelDim 2 3 = 15 ∧ crystFramedRelDim 1 4 = 22 := ⟨rfl, rfl, rfl, rfl⟩
/-- Ground `finrank` evaluations of crystalline tangent spaces in ranks three and four. -/
theorem ground_finrank_crystTangent : finrank (ZMod 5) (((Fin 1 → Matrix (Fin 3) (Fin 3) (ZMod 5))
    × Matrix (Fin 3) (Fin 3) (ZMod 5)) ⧸ LinearMap.range (framedFLDiff (fun _ ↦ flWeightThree)
    (le_refl 1) (cyclicFrobMod (ZMod 5) 1 3))) = 12 ∧ finrank (ZMod 5) ((Fin 1 → Matrix (Fin 3)
    (Fin 3) (ZMod 5)) ⧸ LinearMap.range (flDiff (fun _ ↦ flWeightThree) (le_refl 1) (cyclicFrobMod
    (ZMod 5) 1 3))) = 4 ∧ finrank (ZMod 7) (((Fin 2 → Matrix (Fin 3) (Fin 3) (ZMod 7)) × Matrix
    (Fin 3) (Fin 3) (ZMod 7)) ⧸ LinearMap.range (framedFLDiff (fun _ ↦ flWeightThree) (by omega)
    (cyclicFrobMod (ZMod 7) 2 3))) = 15 ∧ finrank (ZMod 11) (((Fin 1 → Matrix (Fin 4) (Fin 4) (ZMod
    11)) × Matrix (Fin 4) (Fin 4) (ZMod 11)) ⧸ LinearMap.range (framedFLDiff (fun _ ↦ flWeightFour)
    (le_refl 1) (cyclicFrobMod (ZMod 11) 1 4))) = 22 := by
  let f5 : Field (ZMod 5) := @ZMod.instField 5 ⟨prime_small.1⟩
  let f7 : Field (ZMod 7) := @ZMod.instField 7 ⟨prime_small.2.1⟩
  let f11 : Field (ZMod 11) := @ZMod.instField 11 ⟨prime_small.2.2⟩
  have hinj3 : Function.Injective flWeightThree := strictMono_flWeightThree.injective
  have hinj4 : Function.Injective flWeightFour := strictMono_flWeightFour.injective
  have hker1 := @finrank_ker_flDiff_cyclicThree (ZMod 5) f5
  exact ⟨(@finrank_framedCrystTangent_eq (ZMod 5) f5 1 3 (fun _ ↦ flWeightThree) (le_refl 1)
      (cyclicFrobMod (ZMod 5) 1 3)).2.1 (by omega) (fun _ ↦ hinj3),
    (@finrank_framedCrystTangent_eq (ZMod 5) f5 1 3 (fun _ ↦ flWeightThree) (le_refl 1)
      (cyclicFrobMod (ZMod 5) 1 3)).2.2 (by omega) (fun _ ↦ hinj3) hker1,
    (@finrank_framedCrystTangent_eq (ZMod 7) f7 2 3 (fun _ ↦ flWeightThree) (by omega)
      (cyclicFrobMod (ZMod 7) 2 3)).2.1 (by omega) (fun _ ↦ hinj3),
    (@finrank_framedCrystTangent_eq (ZMod 11) f11 1 4 (fun _ ↦ flWeightFour) (le_refl 1)
      (cyclicFrobMod (ZMod 11) 1 4)).2.1 (by omega) (fun _ ↦ hinj4)⟩
private theorem map_permGL2_cast {p q : ℕ} (h : p ∣ q) :
    GeneralLinearGroup.map (ZMod.castHom h (ZMod p)) (permGLHom (ZMod q) 2 (cyclicPerm 2)) =
      permGLHom (ZMod p) 2 (cyclicPerm 2) := by
  ext i j
  simp only [GeneralLinearGroup.map_apply, permGLHom, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.of_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _
private theorem map_upperTransvec_cast {p q : ℕ} (h : p ∣ q)
    (u : GeneralLinearGroup (Fin 2) (ZMod q))
    (hu : (u : Matrix (Fin 2) (Fin 2) (ZMod q)) = Matrix.of ![![1, (p : ZMod q)], ![0, 1]]) :
    GeneralLinearGroup.map (ZMod.castHom h (ZMod p)) u = 1 :=
  Units.ext <| Matrix.ext <| Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr
      ⟨by
         rw [GeneralLinearGroup.map_apply, hu]
         exact map_one _,
       by simp [GeneralLinearGroup.map_apply, hu]⟩,
     Fin.forall_fin_two.mpr
      ⟨by simp [GeneralLinearGroup.map_apply, hu],
       by
         rw [GeneralLinearGroup.map_apply, hu]
         exact map_one _⟩⟩
/-- Ground verification of distinct square-zero filtered Frobenius lifts modulo $25$ and $49$. -/
theorem ground_squareZero_frobLifts : IsFilteredFrobLift (ZMod.castHom (by omega : 5 ∣ 25) (ZMod
    5)) (cyclicFrobMod (ZMod 5) 1 2) frobModLiftZMod25A ∧ IsFilteredFrobLift (ZMod.castHom (by
    omega : 5 ∣ 25) (ZMod 5)) (cyclicFrobMod (ZMod 5) 1 2) frobModLiftZMod25B ∧ frobModLiftZMod25A
    ≠ frobModLiftZMod25B ∧ IsFilteredFrobLift (ZMod.castHom (by omega : 7 ∣ 49) (ZMod 7))
    (cyclicFrobMod (ZMod 7) 1 2) frobModLiftZMod49 := by
  have hne25 : (frobModLiftZMod25A.divFrob 0 : Matrix (Fin 2) (Fin 2) (ZMod 25)) 0 0 ≠
      (frobModLiftZMod25B.divFrob 0 : Matrix (Fin 2) (Fin 2) (ZMod 25)) 0 0 := by
    intro h
    have hv : ((0 : ZMod 25)).val = ((5 : ZMod 25)).val := by
      simpa [frobModLiftZMod25A, frobModLiftZMod25B, cyclicFrobMod, permGLHom,
        cyclicPerm, Matrix.mul_apply, Fin.sum_univ_two] using congrArg ZMod.val h
    change 0 = 5 at hv
    omega
  refine ⟨⟨fun _ ↦ map_one _, fun _ ↦ map_permGL2_cast _⟩,
    ⟨fun _ ↦ map_one _, fun _ ↦ by
      rw [frobModLiftZMod25B, cyclicFrobMod, map_mul,
        map_upperTransvec_cast (p := 5) (q := 25) _ _ (by simp), one_mul, map_permGL2_cast]⟩,
    fun heq ↦ hne25 (congrArg (fun M : FilteredFrobMod (ZMod 25) 1 2 ↦
      (M.divFrob 0 : Matrix (Fin 2) (Fin 2) (ZMod 25)) 0 0) heq),
    ⟨fun _ ↦ map_one _, fun _ ↦ by
      rw [frobModLiftZMod49, cyclicFrobMod, map_mul,
        map_upperTransvec_cast (p := 7) (q := 49) _ _ (by simp), one_mul, map_permGL2_cast]⟩⟩
/-- Ground framed crystalline lifts over $\mathbb{Q}$ and polarized split-place lifts. -/
theorem ground_framed_and_polarized_lifts : IsFramedCrystModLift (cyclicFrobMod ℚ 1 2)
    (ArtinLocalAlg.residue ℤ ℚ) framedLiftRankTwoQ ∧ IsFramedCrystModLift (cyclicFrobMod ℚ 1 3)
    (ArtinLocalAlg.dualNumbers ℤ ℚ) framedLiftRankThreeDualQ ∧ IsSplitPlacePolarized 1
    splitPolLiftIntTwo ∧ IsSplitPlacePolarized 1 splitPolLiftRatThree := by
  have hq : ∀ x : ℚ, (ArtinLocalAlg.residue ℤ ℚ).augmentation.toRingHom x = x :=
    fun x ↦ DFunLike.congr_fun (congrArg AlgHom.toRingHom ArtinLocalAlg.augmentation_residue) x
  refine ⟨⟨filteredFrobMod_ext (funext fun _ ↦ Units.ext (Matrix.ext fun _ _ ↦ hq _))
      (funext fun _ ↦ Units.ext (Matrix.ext fun _ _ ↦ hq _)), map_one _⟩,
    ⟨filteredFrobMod_ext (funext fun _ ↦ map_one _) (funext fun _ ↦ Units.ext ?_), map_one _⟩,
    ((splitPlacePolLiftEquiv (1 : Equiv.Perm (Fin 2) →* ℤˣ)).symm (permGLHom ℤ 2)).2,
    ((splitPlacePolLiftEquiv (1 : Equiv.Perm (Fin 3) →* ℚˣ)).symm (permGLHom ℚ 3)).2⟩
  ext i j
  simp only [mapFilteredFrobMod, framedLiftRankThreeDualQ, cyclicFrobMod, permGLHom,
    GeneralLinearGroup.map_apply, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _
/-- Ground verification of `crystPowerSeriesU3` and `permGLHom ℤ 2 (cyclicPerm 2)`. -/
theorem ground_crystPowerSeries_u3 : crystPowerSeriesU3 ∈ augIdealMvPowerSeries ℤ 12 ∧
    MvPowerSeries.coeff (Finsupp.single 0 1) crystPowerSeriesU3 = 1 ∧ MvPowerSeries.coeff
    (Finsupp.single 11 1) crystPowerSeriesU3 = 2 ∧ (permGLHom ℤ 2 (cyclicPerm 2) : Matrix (Fin 2)
    (Fin 2) ℤ) 1 0 = 1 := by
  have hmem : crystPowerSeriesU3 ∈ augIdealMvPowerSeries ℤ 12 := by
    change MvPowerSeries.constantCoeff crystPowerSeriesU3 = 0
    simp [crystPowerSeriesU3]
  have hne0 : Finsupp.single (0 : Fin 12) (1 : ℕ) ≠ Finsupp.single (11 : Fin 12) 1 := fun h ↦ by
    have h0 := congrArg (fun m : Fin 12 →₀ ℕ ↦ m 0) h
    simp at h0
  refine ⟨hmem, ?_, ?_, by simp [permGLHom, cyclicPerm]⟩
  · rw [crystPowerSeriesU3, map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X,
    MvPowerSeries.coeff_X]
    simp [hne0]
  · rw [crystPowerSeriesU3, map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X,
    MvPowerSeries.coeff_X]
    simp [hne0.symm]
private theorem card_negWeightPairs_001 :
    (negWeightPairFinset (![0, 0, 1] : Fin 3 → ℤ)).card = 2 := by
  have heq : negWeightPairFinset (![0, 0, 1] : Fin 3 → ℤ) = {((2 : Fin 3), 0), (2, 1)} :=
    Finset.ext <| Prod.forall.mpr <| (Fin.forall_fin_succ (n := 2)).mpr
      ⟨by simp [Fin.forall_fin_succ, negWeightPairFinset], (Fin.forall_fin_succ (n := 1)).mpr
        ⟨by simp [Fin.forall_fin_succ, negWeightPairFinset],
          by simp [Fin.forall_fin_succ, negWeightPairFinset]⟩⟩
  rw [heq, Finset.card_pair (fun h ↦ by simpa using congrArg Prod.snd h)]
/-- Sharpness counterexample (a): repeated Hodge–Tate weights drop the framed tangent dimension. -/
theorem sharpness_weight_collision_drop {k : Type*} [Field k] {fK n : ℕ} (hfK : 1 ≤ fK) (hn : 1 ≤
    n) {w : Fin fK → Fin n → ℤ} (hcoll : ¬ Function.Injective (w ⟨0, hfK⟩)) (M : FilteredFrobMod k
    fK n) : n * (n + 1) / 2 < finrank k (adjointFilSubmodule (w ⟨0, hfK⟩) 0 k) ∧ finrank k (Matrix
    (Fin n) (Fin n) k ⧸ adjointFilSubmodule (w ⟨0, hfK⟩) 0 k) < n * (n - 1) / 2 ∧ finrank k (((Fin
    fK → Matrix (Fin n) (Fin n) k) × Matrix (Fin n) (Fin n) k) ⧸ LinearMap.range (framedFLDiff w
    hfK M)) < crystFramedRelDim fK n ∧ finrank (ZMod 5) (((Fin 1 → Matrix (Fin 3) (Fin 3) (ZMod 5))
    × Matrix (Fin 3) (Fin 3) (ZMod 5)) ⧸ LinearMap.range (framedFLDiff (fun _ ↦ (![0, 0, 1] : Fin 3
    → ℤ)) (le_refl 1) (cyclicFrobMod (ZMod 5) 1 3))) = 11 := by
  obtain ⟨hneg_std, hpar_std, _⟩ := card_weightPairs_of_injective hn
    (w := fun i : Fin n ↦ (i.val : ℤ)) (fun _ _ h ↦ Fin.ext (Int.ofNat.inj h))
  obtain ⟨_, h0neg_std, htwo_std, _⟩ := card_eqWeight_identities (fun i : Fin n ↦ (i.val : ℤ))
  obtain ⟨hsq, h2sq⟩ := nat_sq_split_identities hn
  obtain ⟨_, h0neg0, htwo0, hsub0⟩ := card_eqWeight_identities (w ⟨0, hfK⟩)
  simp only [Function.Injective, not_forall, exists_prop] at hcoll
  obtain ⟨i₀, j₀, hw_eq, hne⟩ := hcoll
  have hdiag : (Finset.univ.image (fun i : Fin n ↦ (i, i))).card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h), Finset.card_univ,
      Fintype.card_fin]
  have hlt_eq : n < (eqWeightPairFinset (w ⟨0, hfK⟩)).card :=
    lt_of_eq_of_lt hdiag.symm <| Finset.card_lt_card <|
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub0, fun heq ↦ by
        have hmem : (i₀, j₀) ∈ Finset.univ.image (fun i : Fin n ↦ (i, i)) := by
          rw [heq]
          simp [eqWeightPairFinset, hw_eq]
        rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
        exact hne ((congrArg Prod.fst ha).symm.trans (congrArg Prod.snd ha))⟩
  have hpar_gt : n * (n + 1) / 2 < finrank k (adjointFilSubmodule (w ⟨0, hfK⟩) 0 k) := by
    rw [LinearEquiv.finrank_eq (adjointFilCoordEquiv _ 0 k), finrank_pi, Fintype.card_coe]
    omega
  have hneg_lt0 : finrank k (Matrix _ _ k ⧸ adjointFilSubmodule (w ⟨0, hfK⟩) 0 k) <
      n * (n - 1) / 2 := by
    rw [LinearEquiv.finrank_eq (adjointQuotientCoordEquiv _ k), finrank_pi, Fintype.card_coe]
    omega
  have hsum_lt : (∑ τ : Fin fK, finrank k (Matrix _ _ k ⧸ adjointFilSubmodule (w τ) 0 k)) <
      fK * (n * (n - 1) / 2) := by
    rw [show fK * (n * (n - 1) / 2) = ∑ _ : Fin fK, (n * (n - 1) / 2) by simp]
    refine Finset.sum_lt_sum (fun τ _ ↦ ?_) ⟨⟨0, hfK⟩, Finset.mem_univ _, hneg_lt0⟩
    rw [LinearEquiv.finrank_eq (adjointQuotientCoordEquiv (w τ) k), finrank_pi, Fintype.card_coe]
    exact (card_weightPair_partition (w τ)).2.2 hn
  have hframed_lt : finrank k (((Fin fK → Matrix _ _ k) × Matrix _ _ k) ⧸
      LinearMap.range (framedFLDiff w hfK M)) < crystFramedRelDim fK n := by
    rw [(finrank_framedCrystTangent_eq w hfK M).1, crystFramedRelDim]
    omega
  let f5 : Field (ZMod 5) := @ZMod.instField 5 ⟨prime_small.1⟩
  have h11 : finrank (ZMod 5) (((Fin 1 → Matrix (Fin 3) (Fin 3) (ZMod 5)) ×
      Matrix (Fin 3) (Fin 3) (ZMod 5)) ⧸ LinearMap.range (framedFLDiff
        (fun _ ↦ (![0, 0, 1] : Fin 3 → ℤ)) (le_refl 1) (cyclicFrobMod (ZMod 5) 1 3))) = 11 := by
    rw [(@finrank_framedCrystTangent_eq (ZMod 5) f5 1 3 (fun _ ↦ (![0, 0, 1] : Fin 3 → ℤ))
      (le_refl 1) (cyclicFrobMod (ZMod 5) 1 3)).1, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, LinearEquiv.finrank_eq (adjointQuotientCoordEquiv _ (ZMod 5)),
      finrank_pi, Fintype.card_coe, card_negWeightPairs_001]
    norm_num
  exact ⟨hpar_gt, hneg_lt0, hframed_lt, h11⟩
/-- Sharpness counterexample (b): positive parabolic codimension $f_K n(n+1)/2 > 0$. -/
theorem sharpness_unrestricted_codim {fK n : ℕ} (hfK : 1 ≤ fK) (hn : 1 ≤ n) : 0 < fK * (n * (n + 1)
    / 2) ∧ crystFramedRelDim fK n < unrestrFramedRelDim fK n ∧ unrestrFramedRelDim 1 2 -
    crystFramedRelDim 1 2 = 3 ∧ unrestrFramedRelDim 1 3 - crystFramedRelDim 1 3 = 6 := by
  have h2 : 2 ≤ n * (n + 1) := le_trans (by omega : 2 ≤ 1 * 2) (Nat.mul_le_mul hn (by omega))
  have hpos : 0 < fK * (n * (n + 1) / 2) := Nat.mul_pos hfK (by omega)
  have hid := (crystFramedRelDim_identities (fK := fK) hn).2
  exact ⟨hpos, by omega, rfl, rfl⟩
/-- Sharpness counterexample (c): non-scalar centralizer jumps unframed $\mathrm{Ext}^1$ only. -/
theorem sharpness_nonscalar_centralizer {k : Type*} [Field k] {fK n : ℕ} (hfK : 1 ≤ fK) (hn2 : 2 ≤
    n) {w₀ : Fin n → ℤ} (hw₀ : Function.Injective w₀) : 1 < finrank k (LinearMap.ker (flDiff (fun _
    : Fin fK ↦ w₀) hfK (trivialFrobMod k fK n))) ∧ crystUnframedRelDim fK n < finrank k ((Fin fK →
    Matrix (Fin n) (Fin n) k) ⧸ LinearMap.range (flDiff (fun _ : Fin fK ↦ w₀) hfK (trivialFrobMod k
    fK n))) ∧ finrank k (((Fin fK → Matrix (Fin n) (Fin n) k) × Matrix (Fin n) (Fin n) k) ⧸
    LinearMap.range (framedFLDiff (fun _ : Fin fK ↦ w₀) hfK (trivialFrobMod k fK n))) =
    crystFramedRelDim fK n := by
  have hker := finrank_ker_flDiff_trivialFrobMod (k := k) hfK hw₀
  have hext := (finrank_flExt1_euler_poincare (fun _ : Fin fK ↦ w₀) hfK
    (trivialFrobMod k fK n)).2 (by omega) (fun _ ↦ hw₀)
  rw [hker] at hext ⊢
  unfold crystUnframedRelDim
  exact ⟨hn2, by omega, (finrank_framedCrystTangent_eq (fun _ : Fin fK ↦ w₀) hfK
    (trivialFrobMod k fK n)).2.1 (by omega) (fun _ ↦ hw₀)⟩
/-- Sharpness counterexample (d): failure of short-range and square-zero hypotheses. -/
theorem sharpness_fl_short_range : StrictMono (![0, 4] : Fin 2 → ℤ) ∧ ¬ IsFontaineLaffailleWeight 5
    (![0, 4] : Fin 2 → ℤ) ∧ IsStrictlyOrderedFLWeight 7 (![0, 4] : Fin 2 → ℤ) ∧ RingHom.ker
    (ZMod.castHom (by omega : 5 ∣ 125) (ZMod 5)) ^ 2 ≠ ⊥ := by
  have hmono : StrictMono (![0, 4] : Fin 2 → ℤ) := strictMono_pair0b (by omega)
  let π125 := ZMod.castHom (by omega : 5 ∣ 125) (ZMod 5)
  refine ⟨hmono, fun h ↦ absurd (h.2 0 1) (by simp),
    isStrictlyOrderedFLWeight_of_endpoints (by omega) (by omega) hmono (by simp), fun hbot ↦ ?_⟩
  have h5 : (5 : ZMod 125) ∈ RingHom.ker π125 := RingHom.mem_ker.mpr <| by
    rw [← Nat.cast_ofNat (R := ZMod 125) (n := 5), map_natCast, ZMod.natCast_self]
  have h25 : (5 : ZMod 125) * 5 ∈ RingHom.ker π125 ^ 2 :=
    sq (RingHom.ker π125) ▸ Ideal.mul_mem_mul h5 h5
  rw [hbot, Ideal.mem_bot] at h25
  have hv : ((5 : ZMod 125) * 5).val = (0 : ZMod 125).val := congrArg ZMod.val h25
  change 25 = 0 at hv
  omega

end GroundRealizationsAndSharpness

end NumberTheory.GaloisDeformation.SmoothCrystLocal
