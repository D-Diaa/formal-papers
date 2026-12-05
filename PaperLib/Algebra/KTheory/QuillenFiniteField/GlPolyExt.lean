/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Ring

/-!
# Finite-Rank Polynomial–Exterior Graded Algebra and Exterior Matrix Actions

This module constructs the finite-rank polynomial–exterior graded $R$-algebra
`PolyExtAlg R m` modeling $R[x_0, \dots, x_{m-1}] \otimes_R \Lambda_R(y_0, \dots, y_{m-1})$
over an arbitrary commutative ring $R$, together with its universal lifting property, canonical
tensor-product algebra isomorphism `PolyExtAlg.equivTensor`, and exterior matrix endomorphisms
`PolyExtAlg.extMap`:

* `finExtInv`, `finExtSign`: inversion counts and Koszul exterior signs on `Finset (Fin m)`.
* `PolyExtAlg`, `PolyExtAlg.single`, `PolyExtAlg.polyIncl`, `PolyExtAlg.xGen`,
  `PolyExtAlg.yGen`, `PolyExtAlg.yMonom`, `PolyExtAlg.extIncl`: free `MvPolynomial (Fin m) R`-
  module presentation with Koszul-signed multiplication.
* `PolyExtAlg.lift`, `PolyExtAlg.equivTensor`: universal property and $R$-algebra isomorphism
  `MvPolynomial (Fin m) R ⊗[R] ExteriorAlgebra R (Fin m → R) ≃ₐ[R] PolyExtAlg R m`.
* `PolyExtAlg.extMap`, `PolyExtAlg.extMap_mul`, `PolyExtAlg.extMap_injective_of_det_ne_zero`,
  `PolyExtAlg.submatrixDet`, `PolyExtAlg.extMap_yMonom_coeff_eq_submatrixDet`: exterior matrix
  endomorphisms, functoriality (Cauchy–Binet on exterior powers), adjugate injectivity over
  integral domains, and explicit submatrix determinant coordinates.
* `PolyExtAlg.polyBaseMap`: componentwise polynomial base-change endomorphism.

## References

* L. Solomon, *Invariants of finite reflection groups*, Nagoya Math. J. **22** (1963), 57–64.
* N. Bourbaki, *Algebra I*, Chapters 1–3, Springer, 1989, Chapter III §7 (Exterior Algebras).
-/

public noncomputable section

open Finset Matrix MvPolynomial
open scoped BigOperators TensorProduct

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Koszul Exterior Inversion Counts and Signs -/

section KoszulSigns

/-- Inversion count `|{(i, j) ∈ I × J | j < i}|` for exterior multiplication on `Fin m`. -/
def finExtInv {m : ℕ} (I J : Finset (Fin m)) : ℕ :=
  ((I ×ˢ J).filter fun p ↦ p.2 < p.1).card

theorem finExtInv_eq_card {m : ℕ} (I J : Finset (Fin m)) :
    finExtInv I J = ((I ×ˢ J).filter fun p ↦ p.2 < p.1).card := by rfl

/-- Koszul exterior multiplication sign `(-1)^{finExtInv I J} ∈ ℤˣ`. -/
def finExtSign {m : ℕ} (I J : Finset (Fin m)) : ℤˣ :=
  (finExtInv I J : ℤ).negOnePow

theorem finExtSign_eq_negOnePow {m : ℕ} (I J : Finset (Fin m)) :
    finExtSign I J = (finExtInv I J : ℤ).negOnePow := by rfl

lemma finExtInv_empty_left {m : ℕ} (J : Finset (Fin m)) : finExtInv ∅ J = 0 := by
  simp [finExtInv]

lemma finExtInv_empty_right {m : ℕ} (I : Finset (Fin m)) : finExtInv I ∅ = 0 := by
  simp [finExtInv]

lemma finExtInv_singleton_eq_zero_of_le {m : ℕ} {a : Fin m} {J : Finset (Fin m)}
    (h : ∀ b ∈ J, a ≤ b) : finExtInv {a} J = 0 := by
  unfold finExtInv
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hlt
  simp only [Finset.mem_product, Finset.mem_singleton] at hp
  rw [hp.1] at hlt
  exact not_lt_of_ge (h p.2 hp.2) hlt

@[simp]
lemma finExtSign_empty_left {m : ℕ} (J : Finset (Fin m)) : finExtSign ∅ J = 1 := by
  simp [finExtSign, finExtInv_empty_left]

@[simp]
lemma finExtSign_empty_right {m : ℕ} (I : Finset (Fin m)) : finExtSign I ∅ = 1 := by
  simp [finExtSign, finExtInv_empty_right]

lemma finExtInv_union_left {m : ℕ} {I₁ I₂ J : Finset (Fin m)} (h : Disjoint I₁ I₂) :
    finExtInv (I₁ ∪ I₂) J = finExtInv I₁ J + finExtInv I₂ J := by
  unfold finExtInv
  rw [Finset.union_product, Finset.filter_union]
  refine Finset.card_union_of_disjoint (Finset.disjoint_filter_filter ?_)
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  exact Finset.disjoint_left.mp h (Finset.mem_product.mp hp₁).1 (Finset.mem_product.mp hp₂).1

lemma finExtInv_union_right {m : ℕ} {I J₁ J₂ : Finset (Fin m)} (h : Disjoint J₁ J₂) :
    finExtInv I (J₁ ∪ J₂) = finExtInv I J₁ + finExtInv I J₂ := by
  unfold finExtInv
  rw [Finset.product_union, Finset.filter_union]
  refine Finset.card_union_of_disjoint (Finset.disjoint_filter_filter ?_)
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  exact Finset.disjoint_left.mp h (Finset.mem_product.mp hp₁).2 (Finset.mem_product.mp hp₂).2

lemma finExtSign_union_left {m : ℕ} {I₁ I₂ J : Finset (Fin m)} (h : Disjoint I₁ I₂) :
    finExtSign (I₁ ∪ I₂) J = finExtSign I₁ J * finExtSign I₂ J := by
  simp only [finExtSign, finExtInv_union_left h, Nat.cast_add, Int.negOnePow_add]

lemma finExtSign_union_right {m : ℕ} {I J₁ J₂ : Finset (Fin m)} (h : Disjoint J₁ J₂) :
    finExtSign I (J₁ ∪ J₂) = finExtSign I J₁ * finExtSign I J₂ := by
  simp only [finExtSign, finExtInv_union_right h, Nat.cast_add, Int.negOnePow_add]

lemma finExtInv_add_comm_of_disjoint {m : ℕ} {I J : Finset (Fin m)} (h : Disjoint I J) :
    finExtInv I J + finExtInv J I = I.card * J.card := by
  have hswap : finExtInv J I = ((I ×ˢ J).filter fun p ↦ p.1 < p.2).card := by
    unfold finExtInv
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨(q.2, q.1), ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
  rw [hswap]
  unfold finExtInv
  rw [← Finset.card_union_of_disjoint]
  · have hunion : ((I ×ˢ J).filter fun p ↦ p.2 < p.1) ∪ ((I ×ˢ J).filter fun p ↦ p.1 < p.2) =
        I ×ˢ J := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        have hne : p.1 ≠ p.2 := fun heq ↦ Finset.disjoint_left.mp h hp.1 (heq ▸ hp.2)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨hp, hlt⟩
        · exact Or.inl ⟨hp, hgt⟩
    rw [hunion, Finset.card_product]
  · rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact lt_asymm hp₁.2 hp₂.2

lemma finExtSign_comm_of_disjoint {m : ℕ} {I J : Finset (Fin m)} (h : Disjoint I J) :
    finExtSign I J = ((I.card * J.card : ℕ) : ℤ).negOnePow * finExtSign J I := by
  have hsum : finExtSign I J * finExtSign J I = ((I.card * J.card : ℕ) : ℤ).negOnePow := by
    simp only [finExtSign, ← Int.negOnePow_add, ← Nat.cast_add, finExtInv_add_comm_of_disjoint h]
  calc finExtSign I J
      = finExtSign I J * (finExtSign J I * finExtSign J I) := by
          rw [Int.units_mul_self, mul_one]
    _ = (finExtSign I J * finExtSign J I) * finExtSign J I := by rw [mul_assoc]
    _ = ((I.card * J.card : ℕ) : ℤ).negOnePow * finExtSign J I := by rw [hsum]

end KoszulSigns

/-! ### 2. The Finite-Rank Polynomial–Exterior Algebra `PolyExtAlg R m` -/

/-- Finite-rank polynomial–exterior algebra
`R[x_0, …, x_{m-1}] ⊗_R Λ_R(y_0, …, y_{m-1})`, represented by its free `MvPolynomial (Fin m) R`-
module coordinates indexed by subsets `I : Finset (Fin m)`. -/
structure PolyExtAlg (R : Type*) (m : ℕ) [CommRing R] where
  /-- Polynomial coefficient of the exterior monomial `y_I`. -/
  coeff : Finset (Fin m) → MvPolynomial (Fin m) R

namespace PolyExtAlg

variable {R : Type*} {m : ℕ} [CommRing R]

@[ext]
theorem ext {f g : PolyExtAlg R m} (h : ∀ I, f.coeff I = g.coeff I) : f = g := by
  cases f; cases g; congr; funext I; exact h I

instance instZero : Zero (PolyExtAlg R m) := ⟨⟨0⟩⟩

instance instAdd : Add (PolyExtAlg R m) := ⟨fun f g ↦ ⟨f.coeff + g.coeff⟩⟩

instance instNeg : Neg (PolyExtAlg R m) := ⟨fun f ↦ ⟨-f.coeff⟩⟩

instance instSub : Sub (PolyExtAlg R m) := ⟨fun f g ↦ ⟨f.coeff - g.coeff⟩⟩

instance instSMulNat : SMul ℕ (PolyExtAlg R m) := ⟨fun n f ↦ ⟨n • f.coeff⟩⟩

instance instSMulInt : SMul ℤ (PolyExtAlg R m) := ⟨fun n f ↦ ⟨n • f.coeff⟩⟩

instance instSMulR : SMul R (PolyExtAlg R m) := ⟨fun r f ↦ ⟨fun I ↦ r • f.coeff I⟩⟩

@[simp] theorem zero_coeff (I : Finset (Fin m)) : (0 : PolyExtAlg R m).coeff I = 0 := by rfl

@[simp] theorem add_coeff (f g : PolyExtAlg R m) (I : Finset (Fin m)) :
    (f + g).coeff I = f.coeff I + g.coeff I := by rfl

@[simp] theorem neg_coeff (f : PolyExtAlg R m) (I : Finset (Fin m)) :
    (-f).coeff I = -f.coeff I := by rfl

@[simp] theorem sub_coeff (f g : PolyExtAlg R m) (I : Finset (Fin m)) :
    (f - g).coeff I = f.coeff I - g.coeff I := by rfl

@[simp] theorem smul_coeff (r : R) (f : PolyExtAlg R m) (I : Finset (Fin m)) :
    (r • f).coeff I = r • f.coeff I := by rfl

instance instAddCommGroup : AddCommGroup (PolyExtAlg R m) where
  add_assoc _ _ _ := by exact ext fun _ ↦ add_assoc _ _ _
  zero_add _ := by exact ext fun _ ↦ zero_add _
  add_zero _ := by exact ext fun _ ↦ add_zero _
  sub_eq_add_neg _ _ := by exact ext fun _ ↦ sub_eq_add_neg _ _
  nsmul := (· • ·)
  nsmul_zero _ := by exact ext fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := by exact ext fun _ ↦ succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' _ := by exact ext fun _ ↦ zero_zsmul _
  zsmul_succ' n a := by
    refine ext fun I ↦ ?_
    change ((n.succ : ℤ) • a.coeff I) = ((n : ℤ) • a.coeff I) + a.coeff I
    push_cast
    rw [add_zsmul, one_zsmul]
  zsmul_neg' n a := by
    refine ext fun I ↦ ?_
    change (Int.negSucc n • a.coeff I) = -(((n.succ : ℕ) : ℤ) • a.coeff I)
    rw [Int.negSucc_eq, neg_zsmul]
    push_cast
    rfl
  neg_add_cancel _ := by exact ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := by exact ext fun _ ↦ add_comm _ _

instance instModule : Module R (PolyExtAlg R m) where
  one_smul _ := by exact ext fun _ ↦ one_smul _ _
  mul_smul _ _ _ := by exact ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := by exact ext fun _ ↦ smul_zero _
  smul_add _ _ _ := by exact ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := by exact ext fun _ ↦ add_smul _ _ _
  zero_smul _ := by exact ext fun _ ↦ zero_smul _ _

@[simp]
theorem sum_coeff {ι : Type*} (s : Finset ι) (f : ι → PolyExtAlg R m) (I : Finset (Fin m)) :
    (∑ i ∈ s, f i).coeff I = ∑ i ∈ s, (f i).coeff I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Elementary term `p · y_I` in `PolyExtAlg R m`. -/
def single (I : Finset (Fin m)) (p : MvPolynomial (Fin m) R) : PolyExtAlg R m :=
  ⟨fun K ↦ if K = I then p else 0⟩

@[simp]
theorem single_coeff (I K : Finset (Fin m)) (p : MvPolynomial (Fin m) R) :
    (single I p).coeff K = if K = I then p else 0 := by rfl

theorem single_add (I : Finset (Fin m)) (p q : MvPolynomial (Fin m) R) :
    single I (p + q) = single I p + single I q := by
  ext1 K; by_cases h : K = I <;> simp [h]

theorem single_zero (I : Finset (Fin m)) : single (R := R) I 0 = 0 := by
  ext1 K; simp

theorem single_smul (r : R) (I : Finset (Fin m)) (p : MvPolynomial (Fin m) R) :
    single I (r • p) = r • single I p := by
  ext1 K; by_cases h : K = I <;> simp [h]

theorem eq_sum_single (f : PolyExtAlg R m) :
    f = ∑ I : Finset (Fin m), single I (f.coeff I) := by
  ext1 K; rw [sum_coeff]; simp [single]

instance instOne : One (PolyExtAlg R m) := ⟨single ∅ 1⟩

/-- Koszul-signed exterior multiplication on `PolyExtAlg R m`. -/
def mul (f g : PolyExtAlg R m) : PolyExtAlg R m :=
  ⟨fun K ↦ ∑ I ∈ K.powerset, ((finExtSign I (K \ I) : ℤ) : MvPolynomial (Fin m) R) *
    f.coeff I * g.coeff (K \ I)⟩

instance instMul : Mul (PolyExtAlg R m) := ⟨mul⟩

theorem mul_coeff (f g : PolyExtAlg R m) (K : Finset (Fin m)) :
    (f * g).coeff K = ∑ I ∈ K.powerset,
      ((finExtSign I (K \ I) : ℤ) : MvPolynomial (Fin m) R) *
        f.coeff I * g.coeff (K \ I) := by rfl

theorem single_mul_single (I J : Finset (Fin m)) (p q : MvPolynomial (Fin m) R) :
    single I p * single J q =
      if Disjoint I J then
        single (I ∪ J) (((finExtSign I J : ℤ) : MvPolynomial (Fin m) R) * (p * q))
      else 0 := by
  ext1 K
  rw [mul_coeff]
  split_ifs with hdisj
  · by_cases hK : K = I ∪ J
    · subst hK
      have hI : I ∈ (I ∪ J).powerset := Finset.mem_powerset.mpr Finset.subset_union_left
      rw [Finset.sum_eq_single I]
      · have hdiff : (I ∪ J) \ I = J := Finset.union_sdiff_cancel_left hdisj
        simp [hdiff, mul_assoc]
      · intro L _ hLI; simp [single, hLI]
      · intro hnot; exact False.elim (hnot hI)
    · simp only [single_coeff, hK, ↓reduceIte]
      refine Finset.sum_eq_zero fun L hL ↦ ?_
      by_cases hLI : L = I
      · subst hLI
        have hLJ : K \ L ≠ J := fun heq ↦ hK (by
          rw [← Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hL), heq])
        simp [hLJ]
      · simp [hLI]
  · rw [zero_coeff]
    refine Finset.sum_eq_zero fun L _ ↦ ?_
    by_cases hLI : L = I
    · subst hLI
      have hLJ : K \ L ≠ J := fun heq ↦ hdisj (heq ▸ Finset.disjoint_sdiff)
      simp [single, hLJ]
    · simp [single, hLI]

private theorem mul_add_left (f g h : PolyExtAlg R m) : (f + g) * h = f * h + g * h := by
  ext1 K; simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem mul_add_right (f g h : PolyExtAlg R m) : f * (g + h) = f * g + f * h := by
  ext1 K; simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem mul_zero_left (f : PolyExtAlg R m) : (0 : PolyExtAlg R m) * f = 0 := by
  ext1 K; simp [mul_coeff]

private theorem mul_zero_right (f : PolyExtAlg R m) : f * (0 : PolyExtAlg R m) = 0 := by
  ext1 K; simp [mul_coeff]

private theorem sum_mul_left {ι : Type*} (s : Finset ι) (f : ι → PolyExtAlg R m)
    (g : PolyExtAlg R m) : (∑ i ∈ s, f i) * g = ∑ i ∈ s, f i * g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mul_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, mul_add_left, ih]

private theorem mul_sum_right {ι : Type*} (f : PolyExtAlg R m) (s : Finset ι)
    (g : ι → PolyExtAlg R m) : f * (∑ i ∈ s, g i) = ∑ i ∈ s, f * g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mul_zero_right]
  | insert a s ha ih => simp [Finset.sum_insert ha, mul_add_right, ih]

private theorem single_mul_assoc (I J K : Finset (Fin m)) (p q r : MvPolynomial (Fin m) R) :
    (single I p * single J q) * single K r = single I p * (single J q * single K r) := by
  rw [single_mul_single, single_mul_single]
  by_cases hIJ : Disjoint I J <;> by_cases hJK : Disjoint J K <;> by_cases hIK : Disjoint I K
  · have h1 : Disjoint (I ∪ J) K := Finset.disjoint_union_left.mpr ⟨hIK, hJK⟩
    have h2 : Disjoint I (J ∪ K) := Finset.disjoint_union_right.mpr ⟨hIJ, hIK⟩
    simp only [hIJ, hJK, h1, h2, ↓reduceIte, single_mul_single, Finset.union_assoc]
    congr 1; rw [finExtSign_union_left hIJ, finExtSign_union_right hJK]; push_cast; ring
  · have h1 : ¬ Disjoint (I ∪ J) K := fun h ↦ hIK (Finset.disjoint_union_left.mp h).1
    have h2 : ¬ Disjoint I (J ∪ K) := fun h ↦ hIK (Finset.disjoint_union_right.mp h).2
    simp [hIJ, hJK, h1, h2, single_mul_single]
  · have h1 : ¬ Disjoint (I ∪ J) K := fun h ↦ hJK (Finset.disjoint_union_left.mp h).2
    simp [hIJ, hJK, h1, single_mul_single, mul_zero_right]
  · have h1 : ¬ Disjoint (I ∪ J) K := fun h ↦ hJK (Finset.disjoint_union_left.mp h).2
    simp [hIJ, hJK, h1, single_mul_single, mul_zero_right]
  · have h2 : ¬ Disjoint I (J ∪ K) := fun h ↦ hIJ (Finset.disjoint_union_right.mp h).1
    simp [hIJ, hJK, h2, single_mul_single, mul_zero_left]
  · have h2 : ¬ Disjoint I (J ∪ K) := fun h ↦ hIJ (Finset.disjoint_union_right.mp h).1
    simp [hIJ, hJK, h2, single_mul_single, mul_zero_left]
  · simp [hIJ, hJK, mul_zero_left, mul_zero_right]
  · simp [hIJ, hJK, mul_zero_left, mul_zero_right]

instance instRing : Ring (PolyExtAlg R m) where
  __ := instAddCommGroup (R := R) (m := m)
  mul_assoc f g h := by
    rw [eq_sum_single f, eq_sum_single g, eq_sum_single h]
    have hL : ((∑ I : Finset (Fin m), single I (f.coeff I)) *
        (∑ J : Finset (Fin m), single J (g.coeff J))) *
        (∑ K : Finset (Fin m), single K (h.coeff K)) =
        ∑ I : Finset (Fin m), ∑ J : Finset (Fin m), ∑ K : Finset (Fin m),
          (single I (f.coeff I) * single J (g.coeff J)) * single K (h.coeff K) := by
      rw [sum_mul_left, sum_mul_left]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [mul_sum_right (single I (f.coeff I)), sum_mul_left]
      refine Finset.sum_congr rfl fun J _ ↦ mul_sum_right _ _ _
    have hR : (∑ I : Finset (Fin m), single I (f.coeff I)) *
        ((∑ J : Finset (Fin m), single J (g.coeff J)) *
          (∑ K : Finset (Fin m), single K (h.coeff K))) =
        ∑ I : Finset (Fin m), ∑ J : Finset (Fin m), ∑ K : Finset (Fin m),
          single I (f.coeff I) * (single J (g.coeff J) * single K (h.coeff K)) := by
      rw [sum_mul_left]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [sum_mul_left, mul_sum_right]
      refine Finset.sum_congr rfl fun J _ ↦ by rw [mul_sum_right, mul_sum_right]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦
      Finset.sum_congr rfl fun K _ ↦ single_mul_assoc I J K _ _ _
  one_mul f := by
    ext1 K; rw [mul_coeff, Finset.sum_eq_single ∅]
    · change ((finExtSign ∅ (K \ ∅) : ℤ) : MvPolynomial (Fin m) R) *
        (single ∅ (1 : MvPolynomial (Fin m) R)).coeff ∅ * f.coeff (K \ ∅) = f.coeff K
      simp
    · intro I _ hI
      change ((finExtSign I (K \ I) : ℤ) : MvPolynomial (Fin m) R) *
        (single ∅ (1 : MvPolynomial (Fin m) R)).coeff I * f.coeff (K \ I) = 0
      simp [hI]
    · intro hnot; exact False.elim (hnot (Finset.mem_powerset.mpr (Finset.empty_subset K)))
  mul_one f := by
    ext1 K; rw [mul_coeff, Finset.sum_eq_single K]
    · change ((finExtSign K (K \ K) : ℤ) : MvPolynomial (Fin m) R) * f.coeff K *
        (single ∅ (1 : MvPolynomial (Fin m) R)).coeff (K \ K) = f.coeff K
      simp
    · intro I hI hIK
      have hne : K \ I ≠ ∅ := fun h0 ↦
        hIK (Finset.Subset.antisymm (Finset.mem_powerset.mp hI)
          (Finset.sdiff_eq_empty_iff_subset.mp h0))
      change ((finExtSign I (K \ I) : ℤ) : MvPolynomial (Fin m) R) * f.coeff I *
        (single ∅ (1 : MvPolynomial (Fin m) R)).coeff (K \ I) = 0
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_powerset.mpr Finset.Subset.rfl))
  left_distrib f g h := by exact mul_add_right f g h
  right_distrib f g h := by exact mul_add_left f g h
  zero_mul f := by exact mul_zero_left f
  mul_zero f := by exact mul_zero_right f
  natCast n := single ∅ (n : MvPolynomial (Fin m) R)
  natCast_zero := by simp [single_zero]
  natCast_succ n := by
    ext1 K
    change (single ∅ ((n + 1 : ℕ) : MvPolynomial (Fin m) R)).coeff K =
      (single ∅ (n : MvPolynomial (Fin m) R)).coeff K +
        (single ∅ (1 : MvPolynomial (Fin m) R)).coeff K
    by_cases h : K = ∅ <;> simp [h]
  intCast n := single ∅ (n : MvPolynomial (Fin m) R)
  intCast_ofNat n := by
    ext1 K
    change (single ∅ ((Int.ofNat n : ℤ) : MvPolynomial (Fin m) R)).coeff K =
      (single ∅ (n : MvPolynomial (Fin m) R)).coeff K
    by_cases h : K = ∅ <;> simp [h]
  intCast_negSucc n := by
    ext1 K
    change (single ∅ ((Int.negSucc n : ℤ) : MvPolynomial (Fin m) R)).coeff K =
      -(single ∅ ((n + 1 : ℕ) : MvPolynomial (Fin m) R)).coeff K
    by_cases h : K = ∅ <;> simp [h]

instance instAlgebra : Algebra R (PolyExtAlg R m) where
  algebraMap :=
    { toFun := fun r ↦ single ∅ (MvPolynomial.C r)
      map_one' := by simp; rfl
      map_mul' := fun r s ↦ by simp [single_mul_single]
      map_zero' := by simp [single_zero]
      map_add' := fun r s ↦ by simp [single_add] }
  commutes' r f := by
    rw [eq_sum_single f]
    simp only [mul_sum_right, sum_mul_left, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    refine Finset.sum_congr rfl fun _ _ ↦ by simp [single_mul_single, mul_comm]
  smul_def' r f := by
    rw [eq_sum_single f]
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_sum_right]
    ext1 K; rw [smul_coeff, sum_coeff]; simp [single_mul_single, MvPolynomial.C_mul']

/-- Polynomial subalgebra inclusion `R[x_0, …, x_{m-1}] →ₐ[R] PolyExtAlg R m`. -/
def polyIncl : MvPolynomial (Fin m) R →ₐ[R] PolyExtAlg R m where
  toFun p := single ∅ p
  map_one' := by rfl
  map_mul' p q := by simp [single_mul_single]
  map_zero' := by exact single_zero ∅
  map_add' p q := by exact single_add ∅ p q
  commutes' _ := by rfl

@[simp]
theorem polyIncl_coeff (p : MvPolynomial (Fin m) R) (K : Finset (Fin m)) :
    (polyIncl p).coeff K = if K = ∅ then p else 0 := by rfl

theorem polyIncl_mul (p : MvPolynomial (Fin m) R) (f : PolyExtAlg R m) :
    polyIncl p * f = ⟨fun K ↦ p * f.coeff K⟩ := by
  ext1 K; rw [mul_coeff]
  have h0 : (∅ : Finset (Fin m)) ∈ K.powerset := Finset.mem_powerset.mpr (Finset.empty_subset K)
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro I _ hI; simp [hI]
  · intro hnot; exact False.elim (hnot h0)

@[simp]
theorem polyIncl_mul_coeff (p : MvPolynomial (Fin m) R) (f : PolyExtAlg R m)
    (K : Finset (Fin m)) : (polyIncl p * f).coeff K = p * f.coeff K := by
  rw [polyIncl_mul]

theorem mul_polyIncl (f : PolyExtAlg R m) (p : MvPolynomial (Fin m) R) :
    f * polyIncl p = polyIncl p * f := by
  conv_lhs => rw [eq_sum_single f]
  rw [polyIncl_mul, Finset.sum_mul]
  ext1 K; rw [sum_coeff]
  change ∑ I : Finset (Fin m), (single I (f.coeff I) * single ∅ p).coeff K = p * f.coeff K
  simp only [single_mul_single, Finset.disjoint_empty_right, ↓reduceIte, Finset.union_empty,
    finExtSign_empty_right, Units.val_one, Int.cast_one, one_mul, single_coeff]
  simp [mul_comm]

theorem single_eq_polyIncl_mul (I : Finset (Fin m)) (p : MvPolynomial (Fin m) R) :
    single I p = polyIncl p * single I 1 := by
  rw [polyIncl_mul]; ext1 K; by_cases h : K = I <;> simp [h]

/-- Polynomial generator `x_a` in `PolyExtAlg R m`. -/
@[expose] def xGen (a : Fin m) : PolyExtAlg R m := polyIncl (MvPolynomial.X a)

theorem xGen_eq_polyIncl (a : Fin m) : (xGen a : PolyExtAlg R m) = polyIncl (MvPolynomial.X a) :=
  rfl

/-- Exterior generator `y_a` in `PolyExtAlg R m`. -/
def yGen (a : Fin m) : PolyExtAlg R m := single {a} 1

/-- Exterior basis monomial `y_I = ∏_{a ∈ I} y_a` in increasing order of `a ∈ I`. -/
def yMonom (I : Finset (Fin m)) : PolyExtAlg R m := single I 1

theorem yGen_eq_single (a : Fin m) : (yGen a : PolyExtAlg R m) = single {a} 1 := by rfl

@[simp]
theorem yGen_coeff (a : Fin m) (K : Finset (Fin m)) :
    (yGen a : PolyExtAlg R m).coeff K = if K = {a} then 1 else 0 := by rfl

theorem yMonom_eq_single (I : Finset (Fin m)) : (yMonom I : PolyExtAlg R m) = single I 1 := by rfl

@[simp]
theorem yMonom_coeff (I K : Finset (Fin m)) :
    (yMonom I : PolyExtAlg R m).coeff K = if K = I then 1 else 0 := by rfl

@[simp]
theorem yMonom_empty : (yMonom ∅ : PolyExtAlg R m) = 1 := by rfl

theorem yGen_mul_self (a : Fin m) : (yGen a : PolyExtAlg R m) * yGen a = 0 := by
  simp [yGen, single_mul_single]

theorem yGen_mul_comm (a b : Fin m) :
    (yGen a : PolyExtAlg R m) * yGen b = -(yGen b * yGen a) := by
  by_cases hab : a = b
  · subst hab; simp [yGen_mul_self]
  · have hdisj : Disjoint ({a} : Finset (Fin m)) {b} := Finset.disjoint_singleton.mpr hab
    simp only [yGen, single_mul_single, hdisj, hdisj.symm, ↓reduceIte, mul_one]
    rw [Finset.union_comm {b} {a}, finExtSign_comm_of_disjoint hdisj]
    ext1 K
    simp only [single_coeff, neg_coeff, Finset.card_singleton, mul_one, Nat.cast_one,
      Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul,
      Int.cast_neg, Int.cast_one]
    split_ifs <;> ring

theorem yGen_mul_yMonom_of_notMem {a : Fin m} {I : Finset (Fin m)} (ha : a ∉ I) :
    (yGen a : PolyExtAlg R m) * yMonom I =
      ((finExtSign {a} I : ℤ) : R) • yMonom (insert a I) := by
  have hdisj : Disjoint ({a} : Finset (Fin m)) I := Finset.disjoint_singleton_left.mpr ha
  simp only [yGen, yMonom, single_mul_single, hdisj, ↓reduceIte, Finset.singleton_union, mul_one]
  ext1 K; simp only [single_coeff, smul_coeff]; split_ifs <;> simp [Algebra.smul_def]

theorem yMonom_eq_list_prod (I : Finset (Fin m)) :
    (yMonom I : PolyExtAlg R m) = ((I.sort (· ≤ ·)).map yGen).prod := by
  induction hn : I.card generalizing I with
  | zero =>
    have hI : I = ∅ := Finset.card_eq_zero.mp hn
    subst hI; simp [yMonom]; rfl
  | succ k ih =>
    have hne : I.Nonempty := Finset.card_pos.mp (by omega)
    let a := I.min' hne
    have haI : a ∈ I := Finset.min'_mem I hne
    let J := I.erase a
    have haJ : a ∉ J := Finset.notMem_erase a I
    have hIJ : insert a J = I := Finset.insert_erase haI
    have hJcard : J.card = k := by rw [Finset.card_erase_of_mem haI, hn]; omega
    have hsort : I.sort (· ≤ ·) = a :: J.sort (· ≤ ·) := by
      rw [← hIJ, Finset.sort_insert (· ≤ ·)
        (fun b hb ↦ Finset.min'_le I b (Finset.mem_of_mem_erase hb)) haJ]
    rw [hsort, List.map_cons, List.prod_cons, ← ih J hJcard, yGen_mul_yMonom_of_notMem haJ, hIJ]
    have hinv : finExtInv {a} J = 0 :=
      finExtInv_singleton_eq_zero_of_le fun b hb ↦ Finset.min'_le I b (Finset.mem_of_mem_erase hb)
    simp [finExtSign, hinv]

/-- Canonical exterior algebra inclusion `Λ_R(R^m) →ₐ[R] PolyExtAlg R m`. -/
def extIncl : ExteriorAlgebra R (Fin m → R) →ₐ[R] PolyExtAlg R m :=
  ExteriorAlgebra.lift R
    ⟨{ toFun := fun v ↦ ∑ a : Fin m, v a • yGen a
       map_add' := fun v w ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
       map_smul' := fun r v ↦ by
         simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] },
     fun v ↦ by
       simp only [LinearMap.coe_mk, AddHom.coe_mk]
       rw [Finset.sum_mul]
       simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
       have hswap_mul : ∀ a b : Fin m, (v b * v a) • (yGen a * yGen b : PolyExtAlg R m) =
           (v a * v b) • (yGen a * yGen b : PolyExtAlg R m) := fun a b ↦ by rw [mul_comm]
       have hsplit : ∀ a : Fin m,
           ∑ b : Fin m, (v a * v b) • (yGen a * yGen b : PolyExtAlg R m) =
             (∑ b ∈ Finset.univ.filter (a < ·), (v a * v b) • (yGen a * yGen b)) +
             (∑ b ∈ Finset.univ.filter (· < a), (v a * v b) • (yGen a * yGen b)) := fun a ↦ by
         rw [← Finset.sum_union]
         · refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_).symm
           simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
             not_or, not_lt] at hb
           have hab : a = b := le_antisymm hb.2 hb.1
           subst hab; simp [yGen_mul_self]
         · rw [Finset.disjoint_left]
           intro b hb₁ hb₂
           simp only [Finset.mem_filter] at hb₁ hb₂
           exact lt_asymm hb₁.2 hb₂.2
       rw [Finset.sum_congr rfl fun a _ ↦ (Finset.sum_congr rfl fun b _ ↦ hswap_mul a b).trans
         (hsplit a), Finset.sum_add_distrib]
       have hcomm : ∑ a : Fin m, ∑ b ∈ Finset.univ.filter (· < a),
             (v a * v b) • (yGen a * yGen b : PolyExtAlg R m) =
           ∑ a : Fin m, ∑ b ∈ Finset.univ.filter (a < ·),
             (v a * v b) • (yGen b * yGen a : PolyExtAlg R m) := by
         simp only [Finset.sum_filter]
         rw [Finset.sum_comm]
         refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
         split_ifs <;> simp [mul_comm]
       rw [hcomm, ← Finset.sum_add_distrib]
       refine Finset.sum_eq_zero fun a _ ↦ ?_
       rw [← Finset.sum_add_distrib]
       refine Finset.sum_eq_zero fun b _ ↦ ?_
       rw [← smul_add, yGen_mul_comm a b, neg_add_cancel, smul_zero]⟩

@[simp]
theorem extIncl_iota_single (a : Fin m) :
    extIncl (ExteriorAlgebra.ι R (Pi.single a (1 : R))) = (yGen a : PolyExtAlg R m) := by
  simp only [extIncl, ExteriorAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [Pi.single_eq_of_ne hba]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

/-- Ordered product `∏_{a ∈ I} ye a` in a ring `A` with respect to the increasing order on `Fin m`.
-/
@[expose] def orderedProd {A : Type*} [Ring A] (ye : Fin m → A) (I : Finset (Fin m)) : A :=
  ((I.sort (· ≤ ·)).map ye).prod

theorem orderedProd_eq {A : Type*} [Ring A] (ye : Fin m → A) (I : Finset (Fin m)) :
    orderedProd ye I = ((I.sort (· ≤ ·)).map ye).prod := rfl

@[simp] theorem orderedProd_empty {A : Type*} [Ring A] (ye : Fin m → A) :
    orderedProd ye (∅ : Finset (Fin m)) = 1 := by simp [orderedProd]

private theorem orderedProd_insert_of_notMem {A : Type*} [Ring A] {ye : Fin m → A}
    (hyc : ∀ a b, ye a * ye b = -(ye b * ye a)) {a : Fin m} {I : Finset (Fin m)} (ha : a ∉ I) :
    ye a * orderedProd ye I = ((finExtSign {a} I : ℤ) : A) * orderedProd ye (insert a I) := by
  induction hn : I.card generalizing I with
  | zero =>
    have hI : I = ∅ := Finset.card_eq_zero.mp hn
    subst hI; simp [orderedProd, finExtSign, finExtInv]
  | succ k ih =>
    have hne : I.Nonempty := Finset.card_pos.mp (by omega)
    let b := I.min' hne
    have hbI : b ∈ I := Finset.min'_mem I hne
    let J := I.erase b
    have hbJ : b ∉ J := Finset.notMem_erase b I
    have hIJ : insert b J = I := Finset.insert_erase hbI
    have haJ : a ∉ J := fun h ↦ ha (Finset.mem_of_mem_erase h)
    have hJcard : J.card = k := by rw [Finset.card_erase_of_mem hbI, hn]; omega
    have hsortI : I.sort (· ≤ ·) = b :: J.sort (· ≤ ·) := by
      rw [← hIJ, Finset.sort_insert (· ≤ ·)
        (fun c hc ↦ Finset.min'_le I c (Finset.mem_of_mem_erase hc)) hbJ]
    have hab : a ≠ b := fun h ↦ ha (h ▸ hbI)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hmin : ∀ c ∈ I, a ≤ c := fun c hc ↦ le_trans hlt.le (Finset.min'_le I c hc)
      have hsortIns : (insert a I).sort (· ≤ ·) = a :: I.sort (· ≤ ·) :=
        Finset.sort_insert (· ≤ ·) hmin ha
      have hinv : finExtInv {a} I = 0 := finExtInv_singleton_eq_zero_of_le hmin
      simp [orderedProd, hsortIns, finExtSign, hinv]
    · have hmin : ∀ c ∈ insert a J, b ≤ c := by
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hcJ
        · exact hgt.le
        · exact Finset.min'_le I c (Finset.mem_of_mem_erase hcJ)
      have hinsEq : insert a I = insert b (insert a J) := by rw [← hIJ, Finset.insert_comm]
      have hsortIns : (insert a I).sort (· ≤ ·) = b :: (insert a J).sort (· ≤ ·) := by
        rw [hinsEq, Finset.sort_insert (· ≤ ·) hmin (by simp [hab.symm, hbJ])]
      have hdisj : Disjoint ({b} : Finset (Fin m)) J := Finset.disjoint_singleton_left.mpr hbJ
      have hinv : finExtInv {a} I = 1 + finExtInv {a} J := by
        rw [← hIJ, ← Finset.singleton_union, finExtInv_union_right hdisj]
        congr 1; unfold finExtInv
        simp [Finset.filter_singleton, hgt]
      have hsign : ((finExtSign {a} I : ℤ) : A) = -((finExtSign {a} J : ℤ) : A) := by
        simp only [finExtSign, hinv, Nat.cast_add, Nat.cast_one, Int.negOnePow_add,
          Int.negOnePow_one, Units.val_neg, Int.cast_neg, neg_mul, one_mul]
      calc ye a * orderedProd ye I
          = ye a * (ye b * orderedProd ye J) := by simp [orderedProd, hsortI]
        _ = (ye a * ye b) * orderedProd ye J := (mul_assoc _ _ _).symm
        _ = -(ye b * ye a) * orderedProd ye J := by rw [hyc a b]
        _ = -(ye b * (ye a * orderedProd ye J)) := by rw [neg_mul, mul_assoc]
        _ = -(ye b * (((finExtSign {a} J : ℤ) : A) * orderedProd ye (insert a J))) := by
            rw [ih haJ hJcard]
        _ = -((finExtSign {a} J : ℤ) : A) * (ye b * orderedProd ye (insert a J)) := by
            have hc : Commute (ye b) ((finExtSign {a} J : ℤ) : A) := Commute.intCast_right
            rw [← mul_assoc, hc.eq, mul_assoc, neg_mul]
        _ = ((finExtSign {a} I : ℤ) : A) * orderedProd ye (insert a I) := by
            rw [← hsign]; simp [orderedProd, hsortIns]

private theorem orderedProd_mul_orderedProd {A : Type*} [Ring A] {ye : Fin m → A}
    (hyy : ∀ a, ye a * ye a = 0) (hyc : ∀ a b, ye a * ye b = -(ye b * ye a))
    (I J : Finset (Fin m)) :
    orderedProd ye I * orderedProd ye J =
      if Disjoint I J then ((finExtSign I J : ℤ) : A) * orderedProd ye (I ∪ J) else 0 := by
  induction hn : I.card generalizing I with
  | zero =>
    have hI : I = ∅ := Finset.card_eq_zero.mp hn
    subst hI; simp [orderedProd]
  | succ k ih =>
    have hne : I.Nonempty := Finset.card_pos.mp (by omega)
    let a := I.min' hne
    have haI : a ∈ I := Finset.min'_mem I hne
    let I' := I.erase a
    have haI' : a ∉ I' := Finset.notMem_erase a I
    have hII' : insert a I' = I := Finset.insert_erase haI
    have hI'card : I'.card = k := by rw [Finset.card_erase_of_mem haI, hn]; omega
    have hsort : I.sort (· ≤ ·) = a :: I'.sort (· ≤ ·) := by
      rw [← hII', Finset.sort_insert (· ≤ ·)
        (fun b hb ↦ Finset.min'_le I b (Finset.mem_of_mem_erase hb)) haI']
    have hstep : orderedProd ye I = ye a * orderedProd ye I' := by simp [orderedProd, hsort]
    rw [hstep, mul_assoc, ih I' hI'card]
    by_cases hI'J : Disjoint I' J
    · simp only [hI'J, ↓reduceIte]
      by_cases haJ : a ∈ J
      · have hnotDisj : ¬ Disjoint I J := fun h ↦ Finset.disjoint_left.mp h haI haJ
        simp only [hnotDisj, ↓reduceIte]
        have haU : a ∈ I' ∪ J := Finset.mem_union_right _ haJ
        let K := (I' ∪ J).erase a
        have haK : a ∉ K := Finset.notMem_erase a _
        have hKeq : insert a K = I' ∪ J := Finset.insert_erase haU
        have h1 : ye a * orderedProd ye K =
            ((finExtSign {a} K : ℤ) : A) * orderedProd ye (I' ∪ J) := by
          rw [← hKeq]; exact orderedProd_insert_of_notMem hyc haK
        have hunit : (((finExtSign {a} K : ℤ) : A) * ((finExtSign {a} K : ℤ) : A)) = 1 := by
          norm_cast
          rw [Int.units_mul_self]; simp
        have h2 : orderedProd ye (I' ∪ J) =
            ((finExtSign {a} K : ℤ) : A) * (ye a * orderedProd ye K) := by
          rw [h1, ← mul_assoc, hunit, one_mul]
        have hcomm1 : Commute (ye a) ((finExtSign I' J : ℤ) : A) := Commute.intCast_right
        have hcomm2 : Commute (ye a) ((finExtSign {a} K : ℤ) : A) := Commute.intCast_right
        calc ye a * (((finExtSign I' J : ℤ) : A) * orderedProd ye (I' ∪ J))
            = ((finExtSign I' J : ℤ) : A) * (ye a * orderedProd ye (I' ∪ J)) := by
                rw [← mul_assoc, hcomm1.eq, mul_assoc]
          _ = ((finExtSign I' J : ℤ) : A) *
                (ye a * (((finExtSign {a} K : ℤ) : A) * (ye a * orderedProd ye K))) := by rw [h2]
          _ = ((finExtSign I' J : ℤ) : A) * (((finExtSign {a} K : ℤ) : A) *
                ((ye a * ye a) * orderedProd ye K)) := by
                rw [← mul_assoc (ye a), hcomm2.eq, mul_assoc, mul_assoc]
          _ = 0 := by simp [hyy a]
      · have hdisj : Disjoint I J := by
          rw [← hII', Finset.disjoint_insert_left]; exact ⟨haJ, hI'J⟩
        simp only [hdisj, ↓reduceIte]
        have haU : a ∉ I' ∪ J := by simp [haI', haJ]
        have hcomm1 : Commute (ye a) ((finExtSign I' J : ℤ) : A) := Commute.intCast_right
        have hinvI' : finExtInv {a} I' = 0 :=
          finExtInv_singleton_eq_zero_of_le fun b hb ↦
            Finset.min'_le I b (Finset.mem_of_mem_erase hb)
        have hsignEq : finExtSign I J = finExtSign {a} (I' ∪ J) * finExtSign I' J := by
          have hdisjA : Disjoint ({a} : Finset (Fin m)) I' :=
            Finset.disjoint_singleton_left.mpr haI'
          rw [← hII', ← Finset.singleton_union, finExtSign_union_left hdisjA,
            finExtSign_union_right hI'J]
          simp [finExtSign, hinvI']
        rw [← mul_assoc, hcomm1.eq, mul_assoc, orderedProd_insert_of_notMem hyc haU,
          ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, mul_comm (finExtSign I' J), ← hsignEq,
          ← hII', Finset.insert_union]
    · have hnotDisj : ¬ Disjoint I J := fun h ↦ hI'J (h.mono_left (Finset.erase_subset a I))
      simp [hI'J, hnotDisj]

/-- Universal lifting property of `PolyExtAlg R m` into any `R`-algebra `A`. -/
def lift {A : Type*} [Ring A] [Algebra R A]
    (φ : MvPolynomial (Fin m) R →ₐ[R] A) (ye : Fin m → A)
    (hxy : ∀ p a, φ p * ye a = ye a * φ p)
    (hyy : ∀ a, ye a * ye a = 0)
    (hyc : ∀ a b, ye a * ye b = -(ye b * ye a)) :
    PolyExtAlg R m →ₐ[R] A where
  toFun f := ∑ I : Finset (Fin m), φ (f.coeff I) * orderedProd ye I
  map_one' := by
    change ∑ I : Finset (Fin m), φ ((single ∅ 1).coeff I) * orderedProd ye I = 1
    rw [Finset.sum_eq_single ∅]
    · simp [orderedProd]
    · intro I _ hI; simp [single, hI]
    · intro h0; exact False.elim (h0 (Finset.mem_univ ∅))
  map_zero' := by simp
  map_add' f g := by simp only [add_coeff, map_add, add_mul, Finset.sum_add_distrib]
  map_mul' f g := by
    have hcommProd : ∀ (p : MvPolynomial (Fin m) R) (I : Finset (Fin m)),
        φ p * orderedProd ye I = orderedProd ye I * φ p := fun p I ↦ by
      unfold orderedProd
      induction (I.sort (· ≤ ·)) with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [← mul_assoc, hxy p a, mul_assoc, ih, mul_assoc]
    have hsingle : ∀ (I J : Finset (Fin m)) (p q : MvPolynomial (Fin m) R),
        (∑ K : Finset (Fin m), φ ((single I p * single J q).coeff K) * orderedProd ye K) =
          (φ p * orderedProd ye I) * (φ q * orderedProd ye J) := fun I J p q ↦ by
      rw [single_mul_single]
      split_ifs with hdisj
      · rw [Finset.sum_eq_single (I ∪ J)]
        · simp only [single_coeff, ↓reduceIte, map_mul, map_intCast]
          rw [mul_assoc (φ p), ← mul_assoc (orderedProd ye I), ← hcommProd q I,
            mul_assoc (φ q), ← mul_assoc (φ p), orderedProd_mul_orderedProd hyy hyc]
          simp only [hdisj, ↓reduceIte]
          have hc : Commute (φ p * φ q) ((finExtSign I J : ℤ) : A) := Commute.intCast_right
          rw [← mul_assoc (φ p * φ q), hc.eq, mul_assoc]
        · intro K _ hK; simp [single, hK]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · simp only [zero_coeff, map_zero, zero_mul, Finset.sum_const_zero]
        rw [mul_assoc (φ p), ← mul_assoc (orderedProd ye I), ← hcommProd q I,
          mul_assoc (φ q), ← mul_assoc (φ p), orderedProd_mul_orderedProd hyy hyc]
        simp only [hdisj, ↓reduceIte, mul_zero]
    have hL : (∑ K : Finset (Fin m), φ ((f * g).coeff K) * orderedProd ye K) =
        ∑ I : Finset (Fin m), ∑ J : Finset (Fin m),
          ∑ K : Finset (Fin m), φ ((single I (f.coeff I) * single J (g.coeff J)).coeff K) *
            orderedProd ye K := by
      conv_lhs =>
        arg 2; ext K
        rw [eq_sum_single f, eq_sum_single g, Finset.sum_mul]
        simp only [Finset.mul_sum, sum_coeff, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun I _ ↦ Finset.sum_comm
    rw [hL, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ ↦ hsingle I J (f.coeff I) (g.coeff J)
  commutes' r := by
    change ∑ I : Finset (Fin m), φ ((single ∅ (MvPolynomial.C r)).coeff I) * orderedProd ye I =
      algebraMap R A r
    rw [Finset.sum_eq_single ∅]
    · simp [orderedProd]
    · intro I _ hI; simp [single, hI]
    · intro h0; exact False.elim (h0 (Finset.mem_univ ∅))

@[simp]
theorem lift_single {A : Type*} [Ring A] [Algebra R A]
    (φ : MvPolynomial (Fin m) R →ₐ[R] A) (ye : Fin m → A)
    (hxy : ∀ p a, φ p * ye a = ye a * φ p) (hyy : ∀ a, ye a * ye a = 0)
    (hyc : ∀ a b, ye a * ye b = -(ye b * ye a))
    (I : Finset (Fin m)) (p : MvPolynomial (Fin m) R) :
    lift φ ye hxy hyy hyc (single I p) = φ p * orderedProd ye I := by
  change ∑ K : Finset (Fin m), φ ((single I p).coeff K) * orderedProd ye K = _
  rw [Finset.sum_eq_single I]
  · simp
  · intro K _ hK; simp [single, hK]
  · intro hI; exact False.elim (hI (Finset.mem_univ I))

@[simp]
theorem lift_polyIncl {A : Type*} [Ring A] [Algebra R A]
    (φ : MvPolynomial (Fin m) R →ₐ[R] A) (ye : Fin m → A)
    (hxy : ∀ p a, φ p * ye a = ye a * φ p) (hyy : ∀ a, ye a * ye a = 0)
    (hyc : ∀ a b, ye a * ye b = -(ye b * ye a)) (p : MvPolynomial (Fin m) R) :
    lift φ ye hxy hyy hyc (polyIncl p) = φ p := by
  change lift φ ye hxy hyy hyc (single ∅ p) = φ p
  rw [lift_single]; simp [orderedProd]

@[simp]
theorem lift_yGen {A : Type*} [Ring A] [Algebra R A]
    (φ : MvPolynomial (Fin m) R →ₐ[R] A) (ye : Fin m → A)
    (hxy : ∀ p a, φ p * ye a = ye a * φ p) (hyy : ∀ a, ye a * ye a = 0)
    (hyc : ∀ a b, ye a * ye b = -(ye b * ye a)) (a : Fin m) :
    lift φ ye hxy hyy hyc (yGen a) = ye a := by
  change lift φ ye hxy hyy hyc (single {a} 1) = ye a
  rw [lift_single]; simp [orderedProd]

/-- Extensionality for `R`-algebra homomorphisms out of `PolyExtAlg R m`: two homomorphisms
agree iff they agree on every polynomial generator `xGen a` and exterior generator `yGen a`. -/
theorem algHom_ext {A : Type*} [Ring A] [Algebra R A] {f g : PolyExtAlg R m →ₐ[R] A}
    (hx : ∀ a, f (xGen a) = g (xGen a)) (hy : ∀ a, f (yGen a) = g (yGen a)) : f = g := by
  have hpoly : f.comp polyIncl = g.comp polyIncl :=
    MvPolynomial.algHom_ext fun a ↦ hx a
  refine AlgHom.ext fun u ↦ ?_
  rw [eq_sum_single u, map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [single_eq_polyIncl_mul, map_mul, map_mul,
    show f (polyIncl (u.coeff I)) = g (polyIncl (u.coeff I)) from
      AlgHom.congr_fun hpoly (u.coeff I)]
  congr 1
  change f (yMonom I) = g (yMonom I)
  rw [yMonom_eq_list_prod, map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ ↦ hy a

/-- Graded `R`-algebra isomorphism
`MvPolynomial (Fin m) R ⊗[R] ExteriorAlgebra R (Fin m → R) ≃ₐ[R] PolyExtAlg R m`. -/
def equivTensor :
    MvPolynomial (Fin m) R ⊗[R] ExteriorAlgebra R (Fin m → R) ≃ₐ[R] PolyExtAlg R m :=
  let fwd : MvPolynomial (Fin m) R ⊗[R] ExteriorAlgebra R (Fin m → R) →ₐ[R] PolyExtAlg R m :=
    Algebra.TensorProduct.lift polyIncl extIncl fun p x ↦
      show Commute (polyIncl p) (extIncl x) from (mul_polyIncl (extIncl x) p).symm
  let ye : Fin m → MvPolynomial (Fin m) R ⊗[R] ExteriorAlgebra R (Fin m → R) :=
    fun a ↦ 1 ⊗ₜ[R] ExteriorAlgebra.ι R (Pi.single a (1 : R))
  have hfwd : ∀ (p : MvPolynomial (Fin m) R) (x : ExteriorAlgebra R (Fin m → R)),
      fwd (p ⊗ₜ[R] x) = polyIncl p * extIncl x := fun p x ↦ by
    dsimp only [fwd]
    rw [Algebra.TensorProduct.lift_tmul]
  have hyy : ∀ a, ye a * ye a = 0 := fun a ↦ by
    simp [ye, Algebra.TensorProduct.tmul_mul_tmul]
  have hyc : ∀ a b, ye a * ye b = -(ye b * ye a) := fun a b ↦ by
    simp only [ye, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.tmul_neg]
    congr 1
    let ea : Fin m → R := Pi.single a (1 : R)
    let eb : Fin m → R := Pi.single b (1 : R)
    have h0 : (ExteriorAlgebra.ι R ea + ExteriorAlgebra.ι R eb) *
        (ExteriorAlgebra.ι R ea + ExteriorAlgebra.ι R eb) = 0 := by
      rw [← map_add]; exact ExteriorAlgebra.ι_sq_zero _
    simp only [add_mul, mul_add, ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_right h0
  let bwd : PolyExtAlg R m →ₐ[R] MvPolynomial (Fin m) R ⊗[R] ExteriorAlgebra R (Fin m → R) :=
    lift Algebra.TensorProduct.includeLeft ye
      (fun p a ↦ by simp [ye, Algebra.TensorProduct.tmul_mul_tmul]) hyy hyc
  AlgEquiv.ofAlgHom fwd bwd
    (by
      refine AlgHom.ext fun f ↦ ?_
      change fwd (bwd f) = f
      rw [eq_sum_single f, map_sum, map_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [single_eq_polyIncl_mul, map_mul, map_mul]
      congr 1
      · rw [lift_polyIncl]
        change fwd (f.coeff I ⊗ₜ[R] 1) = polyIncl (f.coeff I)
        rw [hfwd, map_one, mul_one]
      · change fwd (bwd (yMonom I)) = yMonom I
        rw [yMonom_eq_list_prod, map_list_prod, map_list_prod, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun a _ ↦ ?_
        change fwd (bwd (yGen a)) = yGen a
        rw [lift_yGen]
        change fwd (1 ⊗ₜ[R] ExteriorAlgebra.ι R (Pi.single a (1 : R))) = yGen a
        rw [hfwd, map_one, one_mul, extIncl_iota_single])
    (by
      apply Algebra.TensorProduct.ext
      · refine MvPolynomial.algHom_ext fun a ↦ ?_
        change bwd (fwd (MvPolynomial.X a ⊗ₜ[R] 1)) = MvPolynomial.X a ⊗ₜ[R] 1
        rw [hfwd, map_one, mul_one]
        exact lift_polyIncl _ _ _ _ _ (MvPolynomial.X a)
      · refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v ↦ ?_)
        have hv : v = ∑ a : Fin m, v a • Pi.single a (1 : R) := by
          ext b; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv]
        conv_rhs => rw [hv]
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
          map_sum, map_smul, Algebra.TensorProduct.includeRight_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        change bwd (fwd (1 ⊗ₜ[R] ExteriorAlgebra.ι R (Pi.single a (1 : R)))) = ye a
        rw [hfwd, map_one, one_mul, extIncl_iota_single]
        exact lift_yGen _ _ _ _ _ a)

@[simp]
theorem equivTensor_tmul (p : MvPolynomial (Fin m) R) (x : ExteriorAlgebra R (Fin m → R)) :
    equivTensor (p ⊗ₜ[R] x) = polyIncl p * extIncl x :=
  Algebra.TensorProduct.lift_tmul polyIncl extIncl
    (fun p x ↦ show Commute (polyIncl p) (extIncl x) from (mul_polyIncl (extIncl x) p).symm) p x

theorem equivTensor_tmul_one (p : MvPolynomial (Fin m) R) :
    equivTensor (p ⊗ₜ[R] (1 : ExteriorAlgebra R (Fin m → R))) = polyIncl p := by
  rw [equivTensor_tmul, map_one, mul_one]

theorem equivTensor_one_tmul_ι (v : Fin m → R) :
    equivTensor ((1 : MvPolynomial (Fin m) R) ⊗ₜ[R] ExteriorAlgebra.ι R v) =
      ∑ a : Fin m, v a • yGen a := by
  rw [equivTensor_tmul, map_one, one_mul]
  change ExteriorAlgebra.lift R _ (ExteriorAlgebra.ι R v) = _
  rw [ExteriorAlgebra.lift_ι_apply]
  rfl

@[simp]
theorem equivTensor_symm_polyIncl (p : MvPolynomial (Fin m) R) :
    equivTensor.symm (polyIncl p) = p ⊗ₜ[R] (1 : ExteriorAlgebra R (Fin m → R)) := by
  rw [← equivTensor_tmul_one, AlgEquiv.symm_apply_apply]

@[simp]
theorem equivTensor_symm_xGen (a : Fin m) :
    equivTensor.symm (xGen a : PolyExtAlg R m) =
      MvPolynomial.X a ⊗ₜ[R] (1 : ExteriorAlgebra R (Fin m → R)) := by
  rw [xGen_eq_polyIncl, equivTensor_symm_polyIncl]

@[simp]
theorem equivTensor_symm_yGen (a : Fin m) :
    equivTensor.symm (yGen a : PolyExtAlg R m) =
      (1 : MvPolynomial (Fin m) R) ⊗ₜ[R] ExteriorAlgebra.ι R (Pi.single a (1 : R)) := by
  apply (equivTensor (R := R) (m := m)).injective
  rw [AlgEquiv.apply_symm_apply, equivTensor_tmul, map_one, one_mul, extIncl_iota_single]

/-! ### 3. Exterior Matrix Endomorphisms and Submatrix Determinants -/

/-- Algebra endomorphism of `PolyExtAlg R m` fixing `R[x]` and sending
`y_j ↦ ∑ a, A a j · y_a`. -/
def extMap (A : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) R)) :
    PolyExtAlg R m →ₐ[R] PolyExtAlg R m :=
  lift polyIncl (fun j ↦ ∑ a : Fin m, polyIncl (A a j) * yGen a)
    (fun p j ↦ by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← mul_assoc, ← map_mul, mul_comm p, map_mul, mul_assoc, ← mul_polyIncl (yGen a) p,
        ← mul_assoc])
    (fun j ↦ by
      rw [Finset.sum_mul]; simp only [Finset.mul_sum]
      have hterm : ∀ a b : Fin m,
          (polyIncl (A a j) * yGen a) * (polyIncl (A b j) * yGen b) =
            polyIncl (A a j * A b j) * (yGen a * yGen b) := fun a b ↦ by
        rw [mul_assoc, ← mul_assoc (yGen a), mul_polyIncl (yGen a), mul_assoc, ← mul_assoc,
          ← map_mul]
      simp_rw [hterm]
      have hsplit : ∀ a : Fin m,
          ∑ b : Fin m, polyIncl (A a j * A b j) * (yGen a * yGen b) =
            (∑ b ∈ Finset.univ.filter (a < ·), polyIncl (A a j * A b j) * (yGen a * yGen b)) +
            (∑ b ∈ Finset.univ.filter (· < a), polyIncl (A a j * A b j) * (yGen a * yGen b)) :=
        fun a ↦ by
          rw [← Finset.sum_union]
          · refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_).symm
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              not_or, not_lt] at hb
            have hab : a = b := le_antisymm hb.2 hb.1
            subst hab; simp [yGen_mul_self]
          · rw [Finset.disjoint_left]
            intro b hb₁ hb₂; simp only [Finset.mem_filter] at hb₁ hb₂; exact lt_asymm hb₁.2 hb₂.2
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hcomm : ∑ a : Fin m, ∑ b ∈ Finset.univ.filter (· < a),
            polyIncl (A a j * A b j) * (yGen a * yGen b) =
          ∑ a : Fin m, ∑ b ∈ Finset.univ.filter (a < ·),
            polyIncl (A a j * A b j) * (yGen b * yGen a) := by
        simp only [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        split_ifs <;> simp [mul_comm]
      rw [hcomm, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [← mul_add, yGen_mul_comm a b, neg_add_cancel, mul_zero])
    (fun i j ↦ by
      rw [Finset.sum_mul, Finset.sum_mul]; simp only [Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      simp_rw [← Finset.sum_neg_distrib]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have h1 : (polyIncl (A a i) * yGen a) * (polyIncl (A b j) * yGen b) =
          polyIncl (A a i * A b j) * (yGen a * yGen b) := by
        rw [mul_assoc, ← mul_assoc (yGen a), mul_polyIncl (yGen a), mul_assoc, ← mul_assoc,
          ← map_mul]
      have h2 : (polyIncl (A b j) * yGen b) * (polyIncl (A a i) * yGen a) =
          polyIncl (A a i * A b j) * (yGen b * yGen a) := by
        rw [mul_assoc, ← mul_assoc (yGen b), mul_polyIncl (yGen b), mul_assoc, ← mul_assoc,
          ← map_mul, mul_comm (A b j)]
      rw [h1, h2, yGen_mul_comm a b, mul_neg])

@[simp]
theorem extMap_polyIncl (A : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) R))
    (p : MvPolynomial (Fin m) R) : extMap A (polyIncl p) = polyIncl p :=
  lift_polyIncl _ _ _ _ _ p

@[simp]
theorem extMap_yGen (A : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) R)) (j : Fin m) :
    extMap A (yGen j) = ∑ a : Fin m, polyIncl (A a j) * yGen a :=
  lift_yGen _ _ _ _ _ j

theorem extMap_one : extMap (1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) R)) =
    AlgHom.id R (PolyExtAlg R m) := by
  refine AlgHom.ext fun f ↦ ?_
  rw [eq_sum_single f, map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [single_eq_polyIncl_mul, map_mul, extMap_polyIncl]
  congr 1
  change extMap 1 (yMonom I) = yMonom I
  rw [yMonom_eq_list_prod, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ ↦ ?_
  change extMap 1 (yGen a) = yGen a
  rw [extMap_yGen, Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [Matrix.one_apply_ne hba]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

theorem extMap_mul (A B : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) R)) :
    extMap (A * B) = (extMap A).comp (extMap B) := by
  refine AlgHom.ext fun f ↦ ?_
  rw [eq_sum_single f, map_sum, AlgHom.comp_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [single_eq_polyIncl_mul, map_mul, map_mul, map_mul, extMap_polyIncl, extMap_polyIncl,
    extMap_polyIncl]
  congr 1
  change extMap (A * B) (yMonom I) = extMap A (extMap B (yMonom I))
  rw [yMonom_eq_list_prod, map_list_prod, map_list_prod, map_list_prod,
    List.map_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  change extMap (A * B) (yGen j) = extMap A (extMap B (yGen j))
  rw [extMap_yGen, extMap_yGen, map_sum]
  simp_rw [map_mul, extMap_polyIncl, extMap_yGen, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ by rw [mul_comm (A a b)]

theorem extMap_yMonom_coeff_card_ne (A : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) R))
    (I J : Finset (Fin m)) (h : I.card ≠ J.card) :
    (extMap A (yMonom J)).coeff I = 0 := by
  induction hn : J.card generalizing J I with
  | zero =>
    have hJ : J = ∅ := Finset.card_eq_zero.mp hn
    subst hJ
    have hI : I ≠ ∅ := fun h0 ↦ h (by simp [h0])
    have : extMap A (yMonom ∅) = (1 : PolyExtAlg R m) := map_one _
    rw [this]; change (single ∅ 1).coeff I = 0; simp [hI]
  | succ k ih =>
    have hne : J.Nonempty := Finset.card_pos.mp (by omega)
    let j := J.min' hne
    have hjJ : j ∈ J := Finset.min'_mem J hne
    let J' := J.erase j
    have hjJ' : j ∉ J' := Finset.notMem_erase j J
    have hJJ' : insert j J' = J := Finset.insert_erase hjJ
    have hJ'card : J'.card = k := by rw [Finset.card_erase_of_mem hjJ, hn]; omega
    have hinv0 : finExtInv {j} J' = 0 :=
      finExtInv_singleton_eq_zero_of_le fun b hb ↦ Finset.min'_le J b (Finset.mem_of_mem_erase hb)
    have hprod : (yMonom J : PolyExtAlg R m) = yGen j * yMonom J' := by
      rw [yGen_mul_yMonom_of_notMem hjJ', hJJ']; simp [finExtSign, hinv0]
    rw [hprod, map_mul, extMap_yGen, Finset.sum_mul, sum_coeff]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [mul_assoc, polyIncl_mul]
    change A a j * (yGen a * extMap A (yMonom J')).coeff I = 0
    rw [mul_coeff]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun L hL ↦ ?_)
    by_cases hLa : L = {a}
    · subst hLa
      have haI : a ∈ I := Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hL)
      have hcard : (I \ {a}).card ≠ J'.card := by
        have hdiff : I \ {a} = I.erase a := by ext x; simp [Finset.mem_erase, and_comm]
        rw [hdiff, Finset.card_erase_of_mem haI, hJ'card]
        have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨a, haI⟩
        omega
      rw [ih (I \ {a}) J' hcard hJ'card, mul_zero]
    · simp [yGen, single, hLa]

theorem extMap_smul_one_coeff (d : MvPolynomial (Fin m) R) (f : PolyExtAlg R m)
    (I : Finset (Fin m)) :
    (extMap (d • (1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) R))) f).coeff I =
      d ^ I.card * f.coeff I := by
  have hy : ∀ J : Finset (Fin m),
      extMap (d • (1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) R))) (yMonom J) =
        polyIncl (d ^ J.card) * yMonom J := fun J ↦ by
    rw [yMonom_eq_list_prod, map_list_prod]
    have hlen : (J.sort (· ≤ ·)).length = J.card := Finset.length_sort _
    rw [← hlen]
    induction (J.sort (· ≤ ·)) with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', map_mul, ih]
      rw [extMap_yGen, Finset.sum_eq_single a]
      · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        rw [mul_assoc, ← mul_assoc (yGen a), mul_polyIncl (yGen a), mul_assoc, ← mul_assoc]
      · intro b _ hba; simp [Matrix.one_apply_ne hba]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
  rw [eq_sum_single f, map_sum, sum_coeff]
  rw [Finset.sum_eq_single I]
  · rw [single_eq_polyIncl_mul, map_mul, extMap_polyIncl]
    change (polyIncl (f.coeff I) * extMap (d • 1) (yMonom I)).coeff I = _
    rw [hy I, ← mul_assoc, ← map_mul, polyIncl_mul]
    simp [yMonom, mul_comm]
  · intro J _ hJI
    rw [single_eq_polyIncl_mul, map_mul, extMap_polyIncl]
    change (polyIncl (f.coeff J) * extMap (d • 1) (yMonom J)).coeff I = 0
    rw [hy J, ← mul_assoc, ← map_mul, polyIncl_mul]
    simp [yMonom, hJI.symm]
  · intro hI; exact False.elim (hI (Finset.mem_univ I))

theorem extMap_injective_of_det_ne_zero [IsDomain R]
    (A : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) R)) (hdet : A.det ≠ 0) :
    Function.Injective (extMap A) := by
  intro f g hfg
  have h0 : extMap (A.adjugate * A) f = extMap (A.adjugate * A) g := by
    rw [extMap_mul, AlgHom.comp_apply, AlgHom.comp_apply, hfg]
  rw [Matrix.adjugate_mul] at h0
  ext1 I
  have hI := congrArg (fun u : PolyExtAlg R m ↦ u.coeff I) h0
  rw [extMap_smul_one_coeff, extMap_smul_one_coeff] at hI
  exact mul_left_cancel₀ (pow_ne_zero I.card hdet) hI

/-- Submatrix determinant `det (A (I_a, J_b))` for `k`-element subsets `I, J ⊆ Fin m`. -/
def submatrixDet {S : Type*} [CommRing S] (A : Matrix (Fin m) (Fin m) S)
    {k : ℕ} (I J : Finset (Fin m)) (hI : I.card = k) (hJ : J.card = k) : S :=
  Matrix.det fun a b : Fin k ↦ A (I.orderEmbOfFin hI a) (J.orderEmbOfFin hJ b)

theorem submatrixDet_eq_det {S : Type*} [CommRing S] (A : Matrix (Fin m) (Fin m) S)
    {k : ℕ} (I J : Finset (Fin m)) (hI : I.card = k) (hJ : J.card = k) :
    submatrixDet A I J hI hJ =
      Matrix.det (Matrix.of fun a b : Fin k ↦
        A (I.orderEmbOfFin hI a) (J.orderEmbOfFin hJ b)) := by rfl

/-- Explicit determinant formula `(extMap A (yMonom J)).coeff I = submatrixDet A I J`. -/
theorem extMap_yMonom_coeff_eq_submatrixDet (A : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) R))
    {k : ℕ} (I J : Finset (Fin m)) (hI : I.card = k) (hJ : J.card = k) :
    (extMap A (yMonom J)).coeff I = submatrixDet A I J hI hJ := by
  induction k generalizing I J with
  | zero =>
    have hI0 : I = ∅ := Finset.card_eq_zero.mp hI
    have hJ0 : J = ∅ := Finset.card_eq_zero.mp hJ
    subst hI0; subst hJ0
    have : extMap A (yMonom ∅) = (1 : PolyExtAlg R m) := map_one _
    rw [this]; simp [submatrixDet]; rfl
  | succ k ih =>
    let j0 : Fin m := J.orderEmbOfFin hJ 0
    have hj0J : j0 ∈ J := Finset.orderEmbOfFin_mem J hJ 0
    let J' := J.erase j0
    have hj0J' : j0 ∉ J' := Finset.notMem_erase j0 J
    have hJJ' : insert j0 J' = J := Finset.insert_erase hj0J
    have hJ'card : J'.card = k := by rw [Finset.card_erase_of_mem hj0J, hJ]; omega
    have hj0_le : ∀ b ∈ J, j0 ≤ b := fun b hb ↦ by
      let idx := (J.orderIsoOfFin hJ).symm ⟨b, hb⟩
      have h1 : J.orderEmbOfFin hJ 0 ≤ J.orderEmbOfFin hJ idx :=
        (J.orderEmbOfFin hJ).monotone (Fin.zero_le idx)
      have h2 : J.orderEmbOfFin hJ idx = b := by
        change ((J.orderIsoOfFin hJ idx : {x // x ∈ J}) : Fin m) = b
        simp [idx]
      exact h2 ▸ h1
    have hinvJ' : finExtInv {j0} J' = 0 :=
      finExtInv_singleton_eq_zero_of_le fun b hb ↦ hj0_le b (Finset.mem_of_mem_erase hb)
    have hprod : (yMonom J : PolyExtAlg R m) = yGen j0 * yMonom J' := by
      rw [yGen_mul_yMonom_of_notMem hj0J', hJJ']; simp [finExtSign, hinvJ']
    rw [hprod, map_mul, extMap_yGen, Finset.sum_mul, sum_coeff]
    have hlhs : ∑ a : Fin m, (polyIncl (A a j0) * yGen a * extMap A (yMonom J')).coeff I =
        ∑ r : Fin (k + 1), ((-1 : MvPolynomial (Fin m) R) ^ (r : ℕ)) *
          A (I.orderEmbOfFin hI r) j0 *
            (extMap A (yMonom J')).coeff (I.erase (I.orderEmbOfFin hI r)) := by
      have hsub : ∑ a : Fin m, (polyIncl (A a j0) * yGen a * extMap A (yMonom J')).coeff I =
          ∑ a ∈ I, (polyIncl (A a j0) * yGen a * extMap A (yMonom J')).coeff I := by
        refine (Finset.sum_subset (Finset.subset_univ I) fun a _ haI ↦ ?_).symm
        rw [mul_assoc, polyIncl_mul]
        change A a j0 * (yGen a * extMap A (yMonom J')).coeff I = 0
        rw [mul_coeff]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun L hL ↦ ?_)
        by_cases hLa : L = {a}
        · subst hLa
          exact False.elim (haI (Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hL)))
        · simp [yGen, single, hLa]
      rw [hsub]
      refine (Finset.sum_bij (fun (r : Fin (k + 1)) _ ↦ I.orderEmbOfFin hI r)
        (fun r _ ↦ Finset.orderEmbOfFin_mem I hI r)
        (fun r₁ _ r₂ _ heq ↦ (I.orderEmbOfFin hI).injective heq)
        (fun a ha ↦ ⟨(I.orderIsoOfFin hI).symm ⟨a, ha⟩, Finset.mem_univ _, by
          change ((I.orderIsoOfFin hI ((I.orderIsoOfFin hI).symm ⟨a, ha⟩) : {x // x ∈ I}) : Fin m) =
            a
          simp⟩)
        fun r _ ↦ ?_).symm
      symm
      set a := I.orderEmbOfFin hI r
      have haI : a ∈ I := Finset.orderEmbOfFin_mem I hI r
      rw [mul_assoc, polyIncl_mul]
      change A a j0 * (yGen a * extMap A (yMonom J')).coeff I = _
      rw [mul_coeff, Finset.sum_eq_single {a}]
      · have hdiff : I \ {a} = I.erase a := by ext x; simp [Finset.mem_erase, and_comm]
        rw [hdiff]
        simp only [yGen, single_coeff, ↓reduceIte, mul_one]
        have hinv : finExtInv {a} (I.erase a) = (r : ℕ) := by
          unfold finExtInv
          have hbij : ((({a} : Finset (Fin m)) ×ˢ I.erase a).filter fun p ↦ p.2 < p.1).card =
              (Finset.Iio r).card := by
            refine Finset.card_bij
              (fun p hp ↦ (I.orderIsoOfFin hI).symm ⟨p.2,
                Finset.mem_of_mem_erase (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩)
              ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp
              rw [Finset.mem_Iio]
              have hlt : ((I.orderIsoOfFin hI)
                  ((I.orderIsoOfFin hI).symm ⟨p.2, Finset.mem_of_mem_erase hp.1.2⟩) : Fin m) <
                  (I.orderIsoOfFin hI r : Fin m) := by
                simpa [a, Finset.orderEmbOfFin_apply, hp.1.1] using hp.2
              exact (I.orderIsoOfFin hI).strictMono.lt_iff_lt.mp hlt
            · intro p₁ hp₁ p₂ hp₂ heq
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
              have h2 : p₁.2 = p₂.2 :=
                congrArg Subtype.val ((I.orderIsoOfFin hI).symm.injective heq)
              exact Prod.ext (hp₁.1.1.trans hp₂.1.1.symm) h2
            · intro s hs
              rw [Finset.mem_Iio] at hs
              have hlt : I.orderEmbOfFin hI s < a := (I.orderEmbOfFin hI).strictMono hs
              refine ⟨(a, I.orderEmbOfFin hI s), ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
                  Finset.mem_erase, true_and]
                exact ⟨⟨ne_of_lt hlt, Finset.orderEmbOfFin_mem I hI s⟩, hlt⟩
              · apply (I.orderIsoOfFin hI).injective
                rw [OrderIso.apply_symm_apply]
                rfl
          rw [hbij, Fin.card_Iio]
        rw [finExtSign, hinv]
        have hneg : ∀ n : ℕ, (((n : ℤ).negOnePow : ℤ) : MvPolynomial (Fin m) R) =
            (-1 : MvPolynomial (Fin m) R) ^ n := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ihn =>
            push_cast
            rw [Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_neg,
              Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one, ihn, pow_succ]
        rw [hneg (r : ℕ)]
        ring
      · intro L _ hLa; simp [yGen, single, hLa]
      · intro hnot; exact False.elim (hnot (Finset.mem_powerset.mpr
          (Finset.singleton_subset_iff.mpr haI)))
    rw [hlhs]
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial (Fin m) R) :=
      Matrix.of fun a b ↦ A (I.orderEmbOfFin hI a) (J.orderEmbOfFin hJ b)
    change _ = M.det
    rw [Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hI'card : (I.erase (I.orderEmbOfFin hI r)).card = k := by
      rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I hI r), hI]; omega
    rw [ih (I.erase (I.orderEmbOfFin hI r)) J' hI'card hJ'card]
    unfold submatrixDet
    have hmat : (fun (s t : Fin k) ↦
        A ((I.erase (I.orderEmbOfFin hI r)).orderEmbOfFin hI'card s)
          (J'.orderEmbOfFin hJ'card t)) =
        (fun (s t : Fin k) ↦
          A (I.orderEmbOfFin hI (r.succAbove s)) (J.orderEmbOfFin hJ t.succ)) := by
      funext s t
      have hIemb : (I.erase (I.orderEmbOfFin hI r)).orderEmbOfFin hI'card s =
          I.orderEmbOfFin hI (r.succAbove s) := by
        have hcomp : (⇑(I.orderEmbOfFin hI) ∘ ⇑(Fin.succAboveOrderEmb (n := k) r)) =
            ⇑((I.erase (I.orderEmbOfFin hI r)).orderEmbOfFin hI'card) := by
          refine Finset.orderEmbOfFin_unique hI'card (fun u ↦ ?_)
            ((I.orderEmbOfFin hI).strictMono.comp (Fin.succAboveOrderEmb (n := k) r).strictMono)
          simp only [Function.comp_apply, Fin.succAboveOrderEmb_apply, Finset.mem_erase]
          exact ⟨fun heq ↦ Fin.succAbove_ne r u ((I.orderEmbOfFin hI).injective heq),
            Finset.orderEmbOfFin_mem I hI _⟩
        exact (congrFun hcomp s).symm
      have hJemb : J'.orderEmbOfFin hJ'card t = J.orderEmbOfFin hJ t.succ := by
        have hcomp : (⇑(J.orderEmbOfFin hJ) ∘ ⇑(Fin.succAboveOrderEmb (n := k) 0)) =
            ⇑(J'.orderEmbOfFin hJ'card) := by
          refine Finset.orderEmbOfFin_unique hJ'card (fun u ↦ ?_)
            ((J.orderEmbOfFin hJ).strictMono.comp (Fin.succAboveOrderEmb (n := k) 0).strictMono)
          simp only [Function.comp_apply, Fin.succAboveOrderEmb_apply, Finset.mem_erase, J', j0]
          exact ⟨fun heq ↦ Fin.succAbove_ne 0 u ((J.orderEmbOfFin hJ).injective heq),
            Finset.orderEmbOfFin_mem J hJ _⟩
        have h0 := congrFun hcomp t
        simpa [Fin.succAbove_zero] using h0.symm
      rw [hIemb, hJemb]
    rw [hmat]
    rfl

/-- Componentwise polynomial algebra endomorphism on `PolyExtAlg R m`. -/
def polyBaseMap (ψ : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin m) R) :
    PolyExtAlg R m →ₐ[R] PolyExtAlg R m where
  toFun f := ⟨fun I ↦ ψ (f.coeff I)⟩
  map_one' := by
    ext1 K; change ψ ((single ∅ 1).coeff K) = (single ∅ 1).coeff K
    by_cases h : K = ∅ <;> simp [h]
  map_zero' := by ext1 K; simp
  map_add' f g := by ext1 K; simp
  map_mul' f g := by
    ext1 K; simp only [mul_coeff, map_sum, map_mul, map_intCast]
  commutes' r := by
    ext1 K
    change ψ ((single ∅ (MvPolynomial.C r)).coeff K) = (single ∅ (MvPolynomial.C r)).coeff K
    by_cases h : K = ∅ <;> simp [h]

@[simp]
theorem polyBaseMap_coeff (ψ : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin m) R)
    (f : PolyExtAlg R m) (I : Finset (Fin m)) :
    (polyBaseMap ψ f).coeff I = ψ (f.coeff I) := by rfl

theorem polyBaseMap_injective {ψ : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin m) R}
    (hψ : Function.Injective ψ) : Function.Injective (polyBaseMap ψ) := fun _ _ hfg ↦
  ext fun I ↦ hψ (congrArg (fun u : PolyExtAlg R m ↦ u.coeff I) hfg)

theorem extMap_mem_subalgebra {S : Subalgebra R (MvPolynomial (Fin m) R)}
    (A : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) R))
    (hA : ∀ i j, A i j ∈ S) (f : PolyExtAlg R m) (hf : ∀ I, f.coeff I ∈ S) (K : Finset (Fin m)) :
    (extMap A f).coeff K ∈ S := by
  have hy : ∀ J : Finset (Fin m), ∀ I : Finset (Fin m), (extMap A (yMonom J)).coeff I ∈ S := by
    intro J I
    by_cases hcard : I.card = J.card
    · rw [extMap_yMonom_coeff_eq_submatrixDet A I J hcard rfl]
      let M : Matrix (Fin J.card) (Fin J.card) (MvPolynomial (Fin m) R) :=
        Matrix.of fun a b ↦ A (I.orderEmbOfFin hcard a) (J.orderEmbOfFin rfl b)
      change M.det ∈ S
      rw [Matrix.det_apply]
      refine Subalgebra.sum_mem S fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
      exact Subalgebra.mul_mem S (Subalgebra.intCast_mem S _)
        (Subalgebra.prod_mem S fun i _ ↦ hA _ _)
    · rw [extMap_yMonom_coeff_card_ne A I J hcard]
      exact Subalgebra.zero_mem S
  rw [eq_sum_single f, map_sum, sum_coeff]
  refine Subalgebra.sum_mem S fun J _ ↦ ?_
  rw [single_eq_polyIncl_mul, map_mul, extMap_polyIncl, polyIncl_mul]
  exact Subalgebra.mul_mem S (hf J) (hy J K)

end PolyExtAlg

end PaperLib.Algebra.KTheory.QuillenFiniteField
