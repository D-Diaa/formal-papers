/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Green--Deligne--Lusztig Cuspidal Characters, Orthogonality, and Invariant-Subspace Density

Standalone textbook formalization of Green and Deligne--Lusztig character theory for `GL_n(𝔽_q)`
and `U_n(𝔽_q)` together with sharp symmetric-group invariant-subspace density bounds.

For `GL_n(𝔽_q)` (`ε = 1`, all `n ≥ 1`) and odd-rank `U_n(𝔽_q)` (`ε = -1`, odd `n`), the `n`-cycle
torus of order `q^n - ε^n` is minisotropic (Coxeter) and `∏_{i=1}^{n-1} (q^i - ε^i)` is its
cuspidal character degree; for even-rank `U_{2m}(𝔽_q)` (`ε = -1`, even `n`), the `n`-cycle torus
embeds in the Siegel Levi `GL_m(𝔽_{q^2})` and yields Ennola-dual non-cuspidal characters.

## References
* J. A. Green, *The characters of the finite general linear groups*, Trans. AMS **80** (1955),
  402--447, MR0072878, Zbl 0068.25605.
* V. Ennola, *On the characters of the finite unitary groups*, Ann. Acad. Sci. Fenn. Ser. A I
  **323** (1963), 1--35, MR0153753.
* P. Deligne and G. Lusztig, *Representations of reductive groups over finite fields*, Ann. of
  Math. (2) **103** (1976), 103--161, MR0393266, Zbl 0336.20029.
* G. Lusztig and B. Srinivasan, *The characters of the finite unitary groups*, J. Algebra **49**
  (1977), 167--171, MR0453885.
* R. W. Carter, *Finite Groups of Lie Type*, Wiley-Interscience, 1985, ISBN 978-0-471-90554-7,
  MR0794307, Zbl 0567.20023.
* T. Łuczak and L. Pyber, *On random generation of the symmetric group*, Combin. Probab. Comput.
  **2** (1993), 505--512, MR1264722.
-/
public section
namespace PaperLib.RepresentationTheory.SemisimpleLocal
open Polynomial Matrix

/-! ### Order and `n`-cycle character degree polynomials for `GL_n(𝔽_q)` and `U_n(𝔽_q)` -/
section DegreePolynomials
/-- Order polynomial `q^(n.choose 2) * ∏_{i=1}^n (q^i - ε^i)` of `GL_n` (`1`) and `U_n` (`-1`). -/
@[expose] noncomputable def glUnitaryOrderPoly (ε : ℤ) (n : ℕ) : Polynomial ℤ :=
  X ^ (n.choose 2) * ∏ i ∈ Finset.Icc 1 n, (X ^ i - C (ε ^ i))

/-- Semisimple (`p'`-part) order polynomial `∏_{i=1}^n (q^i - ε^i)` for `GL_n` and `U_n`. -/
@[expose] noncomputable def glUnitarySemisimplePartPoly (ε : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.Icc 1 n, (X ^ i - C (ε ^ i))

/-- `n`-cycle torus order polynomial `q^n - ε^n` (Coxeter for `GL_n` & odd-`n` `U_n`). -/
@[expose] noncomputable def coxeterTorusOrderPoly (ε : ℤ) (n : ℕ) : Polynomial ℤ :=
  X ^ n - C (ε ^ n)

/-- Degree polynomial `∏_{i=1}^{n-1} (q^i - ε^i)` (cuspidal for `GL_n` & odd-`n` `U_n`). -/
@[expose] noncomputable def greenCuspidalDegPoly (ε : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.Icc 1 (n - 1), (X ^ i - C (ε ^ i))

/-- Factoring the semisimple order polynomial as `greenCuspidalDegPoly * coxeterTorusOrderPoly`. -/
theorem greenCuspidalDegPoly_mul_coxeterTorusOrderPoly (ε : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    greenCuspidalDegPoly ε n * coxeterTorusOrderPoly ε n = glUnitarySemisimplePartPoly ε n := by
  unfold greenCuspidalDegPoly coxeterTorusOrderPoly glUnitarySemisimplePartPoly
  cases n with | zero => omega | succ m =>
    rw [Nat.add_sub_cancel, Finset.prod_Icc_succ_top (by omega)]

private lemma monic_X_pow_sub_C {i : ℕ} (hi : 1 ≤ i) (c : ℤ) : (X ^ i - C c : Polynomial ℤ).Monic :=
  Polynomial.monic_X_pow_sub <|
    Polynomial.degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < i))

private lemma sum_Icc_eq_choose_two (n : ℕ) : ∑ i ∈ Finset.Icc 1 (n - 1), i = n.choose 2 := by
  induction n with | zero => simp | succ m ih =>
    cases m with | zero => simp | succ k =>
      change ∑ i ∈ Finset.Icc 1 (k + 1), i = (k + 2).choose 2
      rw [Finset.sum_Icc_succ_top (by omega), show ∑ i ∈ Finset.Icc 1 k, i = (k + 1).choose 2
        from ih, Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right, add_comm]

/-- The cuspidal degree polynomial `greenCuspidalDegPoly ε n` is monic. -/
@[simp] theorem greenCuspidalDegPoly_monic (ε : ℤ) (n : ℕ) : (greenCuspidalDegPoly ε n).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ hi ↦ monic_X_pow_sub_C (Finset.mem_Icc.mp hi).1 _

/-- The degree of `greenCuspidalDegPoly ε n` is `n.choose 2`. -/
@[simp] theorem greenCuspidalDegPoly_natDegree (ε : ℤ) (n : ℕ) :
    (greenCuspidalDegPoly ε n).natDegree = n.choose 2 := by
  unfold greenCuspidalDegPoly; rw [Polynomial.natDegree_prod_of_monic _ _
      fun _ hi ↦ monic_X_pow_sub_C (Finset.mem_Icc.mp hi).1 _, Finset.sum_congr rfl fun i hi ↦ by
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega),
        Polynomial.natDegree_X_pow], sum_Icc_eq_choose_two]

/-- For `q ≥ 2` and `ε ∈ {1, -1}`, `(greenCuspidalDegPoly ε n).eval q > 0`. -/
theorem greenCuspidalDegPoly_eval_pos {ε q : ℤ} (hε : ε = 1 ∨ ε = -1) (hq : 2 ≤ q) (n : ℕ) :
    0 < (greenCuspidalDegPoly ε n).eval q := by
  unfold greenCuspidalDegPoly; rw [Polynomial.eval_prod]; refine Finset.prod_pos fun i hi ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have hqi : (2 : ℤ) ≤ q ^ i :=
    hq.trans ((pow_one q).symm.trans_le (pow_le_pow_right₀ (by omega) (Finset.mem_Icc.mp hi).1))
  have hεi : ε ^ i ≤ 1 := by
    rcases hε with rfl | rfl; · simp
    rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
      [rw [← two_mul, pow_mul]; rw [pow_add, pow_mul]] <;> norm_num
  omega

/-- **Ennola duality**: `(-1)^(n.choose 2)` times `GL_n` at `-q` equals `U_n` at `q`. -/
theorem greenCuspidalDegPoly_ennolaDuality (n : ℕ) (q : ℤ) :
    (greenCuspidalDegPoly (-1) n).eval q =
      (-1 : ℤ) ^ (n.choose 2) * (greenCuspidalDegPoly 1 n).eval (-q) := by
  unfold greenCuspidalDegPoly; rw [Polynomial.eval_prod, Polynomial.eval_prod,
    ← sum_Icc_eq_choose_two n, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    one_pow]; rw [mul_sub, ← mul_pow]; ring
end DegreePolynomials

/-! ### Exact group orders of `GL_n(𝔽_q)`, `U_n(𝔽_q)`, and the Coxeter torus -/
section FiniteClassicalOrdersAndCuspidalDegree
/-- Exact order of `GL_n(F)` over any finite field `F` of size `q`. -/
theorem card_generalLinearGroup_eq_orderPoly (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (Nat.card (GL (Fin n) F) : ℤ) = (glUnitaryOrderPoly 1 n).eval (Fintype.card F : ℤ) := by
  rw [Matrix.card_GL_field (n := n) (𝔽 := F)]; unfold glUnitaryOrderPoly
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod]
  set q : ℕ := Fintype.card F
  have hcast : (↑(∏ i : Fin n, (q ^ n - q ^ (i : ℕ))) : ℤ) =
      ∏ i : Fin n, ((q : ℤ) ^ (i : ℕ) * ((q : ℤ) ^ (n - (i : ℕ)) - 1)) := by
    rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos (le_of_lt i.2)), Nat.cast_pow,
        Nat.cast_pow, mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt i.2)]
  have hsum : ∑ i : Fin n, (i : ℕ) = n.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n]
    cases n with | zero => simp | succ m =>
      rw [Finset.range_eq_Ico, show Finset.Ico 0 (m + 1) = insert 0 (Finset.Icc 1 m) by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), zero_add]; exact sum_Icc_eq_choose_two (m + 1)
  rw [hcast, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]; congr 1
  exact Finset.prod_bij (fun (i : Fin n) _ ↦ n - (i : ℕ)) (fun i _ ↦ by simp; omega)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun b hb ↦ ⟨⟨n - b, by simp only [Finset.mem_Icc] at hb; omega⟩, Finset.mem_univ _,
      by simp only [Finset.mem_Icc] at hb; dsimp only; omega⟩) (fun _ _ ↦ by simp)

private lemma hermConj_one {n : ℕ} {E : Type*} [Field E] (σ : E ≃+* E) :
    ((1 : Matrix (Fin n) (Fin n) E).map σ)ᵀ = 1 := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply]
  by_cases h : j = i <;> [subst h; skip] <;> simp [Ne.symm, *]

private lemma hermConj_mul {n : ℕ} {E : Type*} [Field E] (σ : E ≃+* E)
    (A B : Matrix (Fin n) (Fin n) E) : ((A * B).map σ)ᵀ = (B.map σ)ᵀ * (A.map σ)ᵀ := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The finite unitary group `U_n(E, σ)` of `A ∈ GL_n(E)` satisfying `(A.map σ)ᵀ * A = 1`. -/
@[expose] def finiteUnitaryGroup (n : ℕ) {E : Type*} [Field E] (σ : E ≃+* E) :
    Subgroup (GL (Fin n) E) where
  carrier := {A | (A.1.map σ)ᵀ * A.1 = 1}
  one_mem' := by change ((1 : Matrix _ _ E).map σ)ᵀ * 1 = 1; rw [hermConj_one, Matrix.mul_one]
  mul_mem' {A B} hA hB := by
    change ((A.1 * B.1).map σ)ᵀ * (A.1 * B.1) = 1
    rw [hermConj_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (A.1.map σ)ᵀ, hA, Matrix.one_mul, hB]
  inv_mem' {A} hA := by
    have hmul : A.1 * (A⁻¹ : GL (Fin n) E).1 = 1 := A.val_inv
    have h2 : ((A⁻¹ : GL (Fin n) E).1.map σ)ᵀ * (A.1.map σ)ᵀ = 1 := by
      rw [← hermConj_mul, hmul, hermConj_one]
    change ((A⁻¹ : GL (Fin n) E).1.map σ)ᵀ * (A⁻¹ : GL (Fin n) E).1 = 1
    rw [show ((A⁻¹ : GL (Fin n) E).1.map σ)ᵀ = A.1 by
      rw [← Matrix.mul_one ((A⁻¹ : GL (Fin n) E).1.map σ)ᵀ, ← hA, ← Matrix.mul_assoc, h2,
        Matrix.one_mul], hmul]

/-- Exact order `|U_1(E, σ)| = q + 1` for `|E| = q^2` (`q ≥ 2`) and `σ(x) = x^q`. -/
theorem card_finiteUnitaryGroup_one {E : Type*} [Field E] [Fintype E] (σ : E ≃+* E) (q : ℕ)
    (hq : 2 ≤ q) (hcard : Fintype.card E = q ^ 2) (hσ : ∀ x : E, σ x = x ^ q) :
    (Nat.card (finiteUnitaryGroup 1 σ) : ℤ) = (glUnitaryOrderPoly (-1) 1).eval (q : ℤ) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  have hordζ : orderOf (g ^ (q - 1)) = q + 1 := by
    have hordg : orderOf g = (q - 1) * (q + 1) := by
      rw [hg, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
      zify [show 1 ≤ q ^ 2 by nlinarith, show 1 ≤ q by omega]; ring
    rw [orderOf_pow g, hordg, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by omega)]
  have hcardS : (Finset.univ.filter fun a : Eˣ ↦ a ^ (q + 1) = 1).card = q + 1 := by
    refine le_antisymm (IsCyclic.card_pow_eq_one_le (Nat.succ_pos q)) ?_
    have hle := Finset.card_le_card (s := Finset.univ.image fun u : Subgroup.zpowers (g ^ (q - 1))
        ↦ u.1) (t := Finset.univ.filter fun a : Eˣ ↦ a ^ (q + 1) = 1) fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨⟨_, m, rfl⟩, -, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hordζ,
        pow_orderOf_eq_one, one_zpow]
    rwa [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Nat.card_zpowers, hordζ] at hle
  let mat : E → Matrix (Fin 1) (Fin 1) E := fun a ↦ Matrix.of fun _ _ ↦ a
  have hmat : (∀ a b, mat a * mat b = mat (a * b)) ∧ mat 1 = 1 :=
    ⟨fun a b ↦ Matrix.ext fun i j ↦ by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [mat, Matrix.mul_apply],
     Matrix.ext fun i j ↦ by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl⟩
  have heq : finiteUnitaryGroup 1 σ ≃ {a : Eˣ // a ^ (q + 1) = 1} :=
    { toFun := fun A ↦
        have hA : σ (A.1.1 0 0) * A.1.1 0 0 = 1 := by
          simpa [Matrix.mul_apply] using congrFun (congrFun (A.2 : (A.1.1.map σ)ᵀ * A.1.1 = 1) 0) 0
        ⟨Units.mk0 (A.1.1 0 0) (fun h0 ↦ by simp [h0] at hA), Units.ext <| by
          change (A.1.1 0 0) ^ (q + 1) = 1; rwa [pow_succ, ← hσ]⟩
      invFun := fun u ↦
        have hu : σ (u.1 : E) * (u.1 : E) = 1 := by
          rw [hσ, ← pow_succ]; exact (Units.val_pow_eq_pow_val u.1 _).symm.trans (congrArg _ u.2)
        ⟨⟨mat u.1, mat (u.1⁻¹ : Eˣ), by rw [hmat.1, Units.mul_inv, hmat.2],
          by rw [hmat.1, Units.inv_mul, hmat.2]⟩, by
          change ((mat (u.1 : E)).map σ)ᵀ * mat (u.1 : E) = 1
          rw [show ((mat (u.1 : E)).map σ)ᵀ = mat (σ u.1) by ext i j; rfl, hmat.1, hu, hmat.2]⟩
      left_inv := fun _ ↦ Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl
      right_inv := fun _ ↦ Subtype.ext <| Units.ext rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card,
    Fintype.card_of_subtype (Finset.univ.filter fun a : Eˣ ↦ a ^ (q + 1) = 1) (fun _ ↦ by simp),
    hcardS]; unfold glUnitaryOrderPoly; simp

/-- The concrete Coxeter (Singer) maximal torus `Eˣ ↪ GL_n(F)` attached to `E / F`. -/
@[expose] noncomputable def coxeterTorusGL (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] : Subgroup (GL (Fin (Module.finrank F E)) F) :=
  (Units.map ((LinearMap.toMatrixAlgEquiv (Module.finBasis F E)).toMonoidHom.comp
    (Algebra.lmul F E).toMonoidHom)).range

/-- The Coxeter maximal torus `coxeterTorusGL F E` is commutative. -/
theorem isMulCommutative_coxeterTorusGL (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] : IsMulCommutative (coxeterTorusGL F E) := by
  refine ⟨⟨fun a b ↦ ?_⟩⟩; rcases a.2 with ⟨x, hx⟩; rcases b.2 with ⟨y, hy⟩; apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hx, ← hy, ← map_mul, ← map_mul, mul_comm x y]

/-- Exact order of `coxeterTorusGL F E ≤ GL_n(F)`: `|T| = q^n - 1` (`q = |F|`, `n = [E : F]`). -/
@[simp] theorem card_coxeterTorusGL (F E : Type*) [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] : Nat.card (coxeterTorusGL F E) = Fintype.card F ^ Module.finrank F E - 1 := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let φ := Units.map ((LinearMap.toMatrixAlgEquiv (Module.finBasis F E)).toMonoidHom.comp
    (Algebra.lmul F E).toMonoidHom)
  have hinj : Function.Injective φ := fun x y h ↦ Units.ext <| by
    simpa using congrArg (fun f : E →ₗ[F] E ↦ f 1)
      ((LinearMap.toMatrixAlgEquiv (Module.finBasis F E)).injective (congrArg Units.val h))
  rw [Nat.card_congr (Equiv.ofBijective (fun x ↦ (⟨φ x, ⟨x, rfl⟩⟩ : coxeterTorusGL F E))
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩).symm,
    Nat.card_eq_fintype_card, Fintype.card_units, Module.card_eq_pow_finrank (K := F) (V := E)]

private lemma not_dvd_pow_sub_sign {p k i : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hi : 1 ≤ i)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : ¬ (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) ^ i - ε ^ i := fun hdvd ↦ by
  have hp_pow : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) ^ i :=
    dvd_pow (by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)) (by omega)
  have hp_eps : (p : ℤ) ∣ ε ^ i := by simpa using dvd_sub hp_pow hdvd
  have h1 : (p : ℤ) ∣ 1 := by
    rcases hε with rfl | rfl; · simpa using hp_eps
    rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, pow_mul] at hp_eps; simpa using hp_eps
    · rw [pow_add, pow_mul] at hp_eps; exact dvd_neg.mp (by simpa using hp_eps)
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have := Int.le_of_dvd zero_lt_one h1; omega

private lemma prime_dvd_finset_prod_int {p : ℕ} (hp : p.Prime) {ι : Type*}
    (s : Finset ι) (f : ι → ℤ) (h : (p : ℤ) ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, (p : ℤ) ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    have := Int.le_of_dvd zero_lt_one (by simpa using h); omega
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hfi⟩; exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

/-- Exact `p'`-index identity `ordCompl[p] [G : T] = ∏_{i=1}^{n-1} (q^i - ε^i)` (cuspidal
character degree for `GL_n(𝔽_q)` and odd-`n` `U_n(𝔽_q)`; Ennola-dual `n`-cycle degree for even). -/
theorem greenDeligneLusztig_cuspidal_character_deg {G : Type*} [Group G] [Finite G]
    {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hn : 1 ≤ n) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (T : Subgroup G) (hG : (Nat.card G : ℤ) = (glUnitaryOrderPoly ε n).eval ((p ^ k : ℕ) : ℤ))
    (hT : (Nat.card T : ℤ) = (coxeterTorusOrderPoly ε n).eval ((p ^ k : ℕ) : ℤ)) :
    ((ordCompl[p] T.index : ℕ) : ℤ) =
      ∏ i ∈ Finset.Icc 1 (n - 1), (((p ^ k : ℕ) : ℤ) ^ i - ε ^ i) := by
  set D : ℤ := (greenCuspidalDegPoly ε n).eval ((p ^ k : ℕ) : ℤ)
  have hD_pos : 0 < D := greenCuspidalDegPoly_eval_pos hε
    (by exact_mod_cast hp.two_le.trans (Nat.le_self_pow (by omega) p)) n
  have hD_eq : D = ∏ i ∈ Finset.Icc 1 (n - 1), (((p ^ k : ℕ) : ℤ) ^ i - ε ^ i) := by
    simp [D, greenCuspidalDegPoly, Polynomial.eval_prod]
  have hT_pos : 0 < (Nat.card T : ℤ) := by exact_mod_cast Nat.card_pos (α := T)
  have hprod : (Nat.card G : ℤ) = ((p ^ (k * n.choose 2) : ℕ) : ℤ) * D * (Nat.card T : ℤ) := by
    rw [hG, hT]; change (X ^ n.choose 2 * glUnitarySemisimplePartPoly ε n).eval _ = _
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      ← greenCuspidalDegPoly_mul_coxeterTorusOrderPoly ε hn, Polynomial.eval_mul]
    simp only [D, Nat.cast_pow, pow_mul, mul_assoc]
  have hidx_nat : T.index = p ^ (k * n.choose 2) * D.toNat := by
    have hlag : (Nat.card T : ℤ) * (T.index : ℤ) = (Nat.card G : ℤ) := by
      exact_mod_cast Subgroup.card_mul_index T
    exact_mod_cast (show (T.index : ℤ) = ((p ^ (k * n.choose 2) * D.toNat : ℕ) : ℤ) by
      rw [Nat.cast_mul, Int.toNat_of_nonneg (le_of_lt hD_pos)]; nlinarith)
  have hp_ndvd : ¬ p ∣ D.toNat := fun hdvd ↦ by
    have hdvd_int : (p : ℤ) ∣ D := by
      have : (p : ℤ) ∣ (D.toNat : ℤ) := by exact_mod_cast hdvd
      rwa [Int.toNat_of_nonneg (le_of_lt hD_pos)] at this
    obtain ⟨i, hi, hi_dvd⟩ := prime_dvd_finset_prod_int hp _ _ (hD_eq ▸ hdvd_int)
    exact not_dvd_pow_sub_sign hp hk (Finset.mem_Icc.mp hi).1 hε hi_dvd
  rw [hidx_nat, Nat.ordCompl_self_pow_mul D.toNat (k * n.choose 2) hp,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd D.toNat hp).mpr (Or.inr hp_ndvd),
    Int.toNat_of_nonneg (le_of_lt hD_pos), hD_eq]

/-- Unconditional specialization of `greenDeligneLusztig_cuspidal_character_deg` to `GL_n(F)`. -/
theorem greenDeligneLusztig_cuspidal_character_deg_gl (F E : Type*) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (hn : 1 ≤ Module.finrank F E) :
    ((ordCompl[ringChar F] (coxeterTorusGL F E).index : ℕ) : ℤ) =
      ∏ i ∈ Finset.Icc 1 (Module.finrank F E - 1), ((Fintype.card F : ℤ) ^ i - 1) := by
  obtain ⟨k, hp, hcardF⟩ := FiniteField.card F (ringChar F)
  rw [greenDeligneLusztig_cuspidal_character_deg hp k.2 hn (Or.inl rfl) (coxeterTorusGL F E)
      (by rw [card_generalLinearGroup_eq_orderPoly, hcardF]; rfl)
      (by rw [card_coxeterTorusGL, hcardF]; unfold coxeterTorusOrderPoly
          simp [Nat.cast_sub (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)))]
          rfl), hcardF]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp only [one_pow, Nat.cast_pow]; rfl
end FiniteClassicalOrdersAndCuspidalDegree

/-! ### `p`-Jordan decomposition, Deligne--Lusztig characters, and orthogonality -/
section DeligneLusztigCharacters
private lemma card_filter_mem_eq_natCard {α : Type*} [Fintype α] (S : Set α)
    [DecidablePred (· ∈ S)] : (Finset.univ.filter (· ∈ S)).card = Nat.card S := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
    fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The Hermitian class-function inner product `⟨f, h⟩_G = |G|⁻¹ ∑_g conj(f g) * h g`. -/
@[expose] noncomputable def dlClassInnerProd {G : Type*} [Fintype G] (f h : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, starRingEnd ℂ (f g) * h g

/-- Conjugation invariance predicate (`f (x g x⁻¹) = f g`). -/
@[expose] def IsDLClassFn {G : Type*} [Group G] (f : G → ℂ) : Prop :=
  ∀ x g : G, f (x * g * x⁻¹) = f g

private lemma star_hom_complexUnits {T : Type*} [Group T] [Finite T] (θ : T →* ℂˣ) (t : T) :
    starRingEnd ℂ (θ t : ℂ) = ((θ t)⁻¹ : ℂˣ) := by
  let _ : Fintype T := Fintype.ofFinite T
  have hnorm : ‖(θ t : ℂ)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp (by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one,
        Units.val_one, norm_one])
  exact mul_left_cancel₀ (Units.ne_zero (θ t))
    ((by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num :
        (θ t : ℂ) * starRingEnd ℂ (θ t : ℂ) = 1).trans
      (by exact_mod_cast (Units.mul_inv (θ t)).symm))

private lemma sum_hom_complexUnits_self {T : Type*} [Group T] [Fintype T] (θ : T →* ℂˣ) :
    ∑ t : T, starRingEnd ℂ (θ t : ℂ) * (θ t : ℂ) = (Fintype.card T : ℂ) := by
  simp_rw [star_hom_complexUnits, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

private lemma sum_hom_complexUnits_ne {T : Type*} [Group T] [Fintype T] {θ₁ θ₂ : T →* ℂˣ}
    (hne : θ₁ ≠ θ₂) : ∑ t : T, starRingEnd ℂ (θ₁ t : ℂ) * (θ₂ t : ℂ) = 0 := by
  simp_rw [star_hom_complexUnits, ← Units.val_mul]
  have hex : ∃ t₀ : T, (((θ₁ t₀)⁻¹ * θ₂ t₀ : ℂˣ) : ℂ) ≠ 1 := by
    by_contra hall; push Not at hall
    exact hne (MonoidHom.ext fun t ↦ inv_mul_eq_one.mp (Units.ext (hall t)))
  rcases hex with ⟨t₀, ht₀⟩; set S : ℂ := ∑ t : T, (((θ₁ t)⁻¹ * θ₂ t : ℂˣ) : ℂ)
  have hshift : (((θ₁ t₀)⁻¹ * θ₂ t₀ : ℂˣ) : ℂ) * S = S := by
    rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.mulLeft t₀) _ _ fun t ↦ ?_
    change (((θ₁ t₀)⁻¹ * θ₂ t₀ : ℂˣ) : ℂ) * (((θ₁ t)⁻¹ * θ₂ t : ℂˣ) : ℂ) =
      (((θ₁ (t₀ * t))⁻¹ * θ₂ (t₀ * t) : ℂˣ) : ℂ)
    simp only [map_mul, _root_.mul_inv_rev, Units.val_mul]; ring
  exact (mul_eq_zero.mp (by linear_combination hshift :
    ((((θ₁ t₀)⁻¹ * θ₂ t₀ : ℂˣ) : ℂ) - 1) * S = 0)).resolve_left (sub_ne_zero.mpr ht₀)

/-- `p`-regular (`p`-semisimple) element predicate: `p ∤ orderOf g`. -/
@[expose] def IsPRegularElem (p : ℕ) {G : Type*} [Group G] (g : G) : Prop := ¬ p ∣ orderOf g

/-- `p`-unipotent (`p`-element) predicate: `ordCompl[p] (orderOf g) = 1`. -/
@[expose] def IsPUnipotentElem (p : ℕ) {G : Type*} [Group G] (g : G) : Prop :=
  ordCompl[p] (orderOf g) = 1

/-- The `p`-regular (`p`-semisimple) part of `g` in the `p`-Jordan decomposition. -/
@[expose] noncomputable def pRegularPart (p : ℕ) {G : Type*} [Group G] (g : G) : G :=
  let a := ordProj[p] (orderOf g); let b := ordCompl[p] (orderOf g); g ^ ((a : ℤ) * Nat.gcdA a b)

/-- The `p`-unipotent (`p`-power order) part of `g` in the `p`-Jordan decomposition. -/
@[expose] noncomputable def pUnipotentPart (p : ℕ) {G : Type*} [Group G] (g : G) : G :=
  let a := ordProj[p] (orderOf g); let b := ordCompl[p] (orderOf g); g ^ ((b : ℤ) * Nat.gcdB a b)

/-- Group-theoretic `p`-Jordan decomposition: unique commuting factorization `g = s * u`. -/
theorem pJordan_decomp_spec {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (g : G) :
    g = pRegularPart p g * pUnipotentPart p g ∧ Commute (pRegularPart p g) (pUnipotentPart p g) ∧
    IsPRegularElem p (pRegularPart p g) ∧ IsPUnipotentElem p (pUnipotentPart p g) ∧
    (∀ s' u' : G, g = s' * u' → Commute s' u' → IsPRegularElem p s' → IsPUnipotentElem p u' →
      s' = pRegularPart p g ∧ u' = pUnipotentPart p g) := by
  set m := orderOf g; have hm : m ≠ 0 := (orderOf_pos_iff.mpr (isOfFinOrder_of_finite g)).ne'
  set a := ordProj[p] m; set b := ordCompl[p] m
  have hab : a * b = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hbez : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
    have hcop := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hm)).pow_left
      (m.factorization p)
    have h := Nat.gcd_eq_gcd_ab a b; rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h.symm
  have hmul : g = pRegularPart p g * pUnipotentPart p g := by
    unfold pRegularPart pUnipotentPart; rw [← zpow_add, hbez, zpow_one]
  have hkill : ∀ (c d : ℕ) (k : ℤ), c * d = m → (g ^ ((c : ℤ) * k)) ^ d = 1 := fun c d k hcd ↦ by
    rw [← zpow_natCast, ← zpow_mul, show (c : ℤ) * k * (d : ℤ) = (m : ℤ) * k by
      rw [← hcd, Nat.cast_mul]; ring, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  have hss : IsPRegularElem p (pRegularPart p g) := fun hp' ↦ Nat.not_dvd_ordCompl hp hm
    (hp'.trans (orderOf_dvd_of_pow_eq_one (hkill a b (Nat.gcdA a b) hab)))
  have hunip : IsPUnipotentElem p (pUnipotentPart p g) := by
    have hpow : (pUnipotentPart p g) ^ a = 1 := hkill b a (Nat.gcdB a b) (mul_comm a b ▸ hab)
    obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hpow)
    change ordCompl[p] (orderOf (pUnipotentPart p g)) = 1; rw [hr, Nat.ordCompl_self_pow hp]
  refine ⟨hmul, Commute.zpow_zpow_self g _ _, hss, hunip, fun s' u' hg hsu' hss' hunip' ↦ ?_⟩
  have hcs : Commute s' (pRegularPart p g) :=
    (by rw [hg]; exact (Commute.refl s').mul_right hsu' : Commute s' g).zpow_right _
  have hcu : Commute u' (pUnipotentPart p g) :=
    (by rw [hg]; exact hsu'.symm.mul_right (Commute.refl u') : Commute u' g).zpow_right _
  have heq : s'⁻¹ * pRegularPart p g = u' * (pUnipotentPart p g)⁻¹ := by
    rw [show s'⁻¹ * pRegularPart p g = s'⁻¹ * (pRegularPart p g * pUnipotentPart p g) *
      (pUnipotentPart p g)⁻¹ by group, ← hmul, hg]; group
  have hnot_p : ¬ p ∣ orderOf (s'⁻¹ * pRegularPart p g) := fun hp' ↦
    (hp.dvd_mul.mp (hp'.trans (orderOf_dvd_of_pow_eq_one <| by
      rw [(hcs.inv_left).mul_pow, inv_pow, pow_mul, pow_orderOf_eq_one, one_pow, inv_one, one_mul,
        mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]))).elim hss' hss
  have hord : ∀ v : G, IsPUnipotentElem p v → orderOf v = p ^ ((orderOf v).factorization p) :=
    fun v hv ↦ by
      have h := Nat.ordProj_mul_ordCompl_eq_self (orderOf v) p; rw [hv, mul_one] at h; exact h.symm
  have hpow_u : (u' * (pUnipotentPart p g)⁻¹) ^ (p ^ ((orderOf u').factorization p +
      (orderOf (pUnipotentPart p g)).factorization p)) = 1 := by
    rw [(hcu.inv_right).mul_pow, pow_add, pow_mul, ← hord u' hunip', pow_orderOf_eq_one, one_pow,
      one_mul, inv_pow, mul_comm (orderOf u'), pow_mul, ← hord _ hunip, pow_orderOf_eq_one,
      one_pow, inv_one]
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp).mp (heq ▸ orderOf_dvd_of_pow_eq_one hpow_u)
  have hr0 : r = 0 := by by_contra hne; exact hnot_p (hr ▸ dvd_pow_self p hne)
  have hs_eq : s' = pRegularPart p g :=
    inv_mul_eq_one.mp (orderOf_eq_one_iff.mp (by rw [hr, hr0, pow_zero]))
  exact ⟨hs_eq, mul_left_cancel (by rw [← hg, hs_eq, ← hmul])⟩

private lemma pJordan_conj {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (x g : G) :
    pRegularPart p (x * g * x⁻¹) = x * pRegularPart p g * x⁻¹ ∧
    pUnipotentPart p (x * g * x⁻¹) = x * pUnipotentPart p g * x⁻¹ := by
  have ⟨hmul, hcomm, hss, hunip, _⟩ := pJordan_decomp_spec hp g
  have h1 := (pJordan_decomp_spec hp (x * g * x⁻¹)).2.2.2.2
    (x * pRegularPart p g * x⁻¹) (x * pUnipotentPart p g * x⁻¹)
    (by rw [show x * pRegularPart p g * x⁻¹ * (x * pUnipotentPart p g * x⁻¹) =
      x * (pRegularPart p g * pUnipotentPart p g) * x⁻¹ by group, ← hmul])
    (by simpa [MulAut.conj_apply] using hcomm.map (MulAut.conj x))
    (by unfold IsPRegularElem; rwa [show x * pRegularPart p g * x⁻¹ = MulAut.conj x _ from rfl,
      MulEquiv.orderOf_eq])
    (by unfold IsPUnipotentElem; rwa [show x * pUnipotentPart p g * x⁻¹ = MulAut.conj x _ from rfl,
      MulEquiv.orderOf_eq])
  exact ⟨h1.1.symm, h1.2.symm⟩

/-- Transporter `{n ∈ G | n T₁ n⁻¹ = T₂}` between subgroups `T₁, T₂ ≤ G`. -/
@[expose] def dlTorusTransporter {G : Type*} [Group G] (T₁ T₂ : Subgroup G) : Set G :=
  {n : G | ∀ g : G, g ∈ T₁ ↔ n * g * n⁻¹ ∈ T₂}

/-- Character transporter `{n ∈ G | n T₁ n⁻¹ = T₂ ∧ ∀ t ∈ T₁, θ₂ (n t n⁻¹) = θ₁ t}`. -/
@[expose] def dlCharTransporter {G : Type*} [Group G] (T₁ : Subgroup G) (θ₁ : T₁ →* ℂˣ)
    (T₂ : Subgroup G) (θ₂ : T₂ →* ℂˣ) : Set G :=
  {n : G | ∃ hn : n ∈ dlTorusTransporter T₁ T₂,
    ∀ t : T₁, θ₂ ⟨n * t * n⁻¹, (hn t.1).mp t.2⟩ = θ₁ t}

/-- General-position predicate: `dlCharTransporter T θ T θ ⊆ T`. -/
@[expose] def IsDLGeneralPosition {G : Type*} [Group G] (T : Subgroup G) (θ : T →* ℂˣ) : Prop :=
  ∀ n ∈ dlCharTransporter T θ T θ, n ∈ T

/-- Unipotent Green-function orthogonality on centralizers `C_G(s)` for subgroups `T₁, T₂`. -/
@[expose] def IsGreenFnOrthogonal (p : ℕ) {G : Type*} [Group G] [Fintype G]
    (Q : Subgroup G → Subgroup G → G → ℂ) (T₁ T₂ : Subgroup G) : Prop :=
  ∀ (s x y : G), IsPRegularElem p s → x⁻¹ * s * x ∈ T₁ → y⁻¹ * s * y ∈ T₂ →
    let H := Subgroup.centralizer ({s} : Set G)
    let T₁' := T₁.map (MulAut.conj x).toMonoidHom
    let T₂' := T₂.map (MulAut.conj y).toMonoidHom
    let _ := Classical.decPred (fun u : G ↦ u ∈ H ∧ IsPUnipotentElem p u)
    ∑ u ∈ Finset.univ.filter (fun u : G ↦ u ∈ H ∧ IsPUnipotentElem p u),
        starRingEnd ℂ (Q H T₁' u) * Q H T₂' u =
      (Nat.card H : ℂ) * (Nat.card ↥((H : Set G) ∩ dlTorusTransporter T₁' T₂') : ℂ) /
        ((Nat.card T₁ : ℂ) * (Nat.card T₂ : ℂ))

/-- Deligne--Lusztig virtual character `R_{T, θ}` attached to `Q`, `T`, and `θ`. -/
@[expose] noncomputable def deligneLusztigChar (p : ℕ) {G : Type*} [Group G] [Fintype G]
    (Q : Subgroup G → Subgroup G → G → ℂ) (T : Subgroup G) (θ : T →* ℂˣ) (g : G) : ℂ :=
  (Nat.card (Subgroup.centralizer ({pRegularPart p g} : Set G)) : ℂ)⁻¹ *
    ∑ x : G, @dite ℂ (x⁻¹ * pRegularPart p g * x ∈ T) (Classical.propDecidable _)
      (fun hx ↦ Q (Subgroup.centralizer ({pRegularPart p g} : Set G))
        (T.map (MulAut.conj x).toMonoidHom) (pUnipotentPart p g) *
        (θ ⟨x⁻¹ * pRegularPart p g * x, hx⟩ : ℂ)) (fun _ ↦ 0)

private noncomputable def extChar {G : Type*} [Group G] (T : Subgroup G) (θ : T →* ℂˣ) (g : G) :
    ℂ := @dite ℂ (g ∈ T) (Classical.propDecidable _) (fun h ↦ (θ ⟨g, h⟩ : ℂ)) (fun _ ↦ 0)

private lemma mem_conj_subgroup_iff {G : Type*} [Group G] (H : Subgroup G) (x z : G) :
    z ∈ H.map (MulAut.conj x).toMonoidHom ↔ x⁻¹ * z * x ∈ H :=
  ⟨fun ⟨w, hw, hwz⟩ ↦ by
    have hwz' : x * w * x⁻¹ = z := hwz; rw [show x⁻¹ * z * x = w by rw [← hwz']; group]; exact hw,
   fun hz ↦ ⟨x⁻¹ * z * x, hz, by change x * (x⁻¹ * z * x) * x⁻¹ = z; group⟩⟩

private lemma conj_centralizer_singleton {G : Type*} [Group G] (y s : G) :
    (Subgroup.centralizer ({s} : Set G)).map (MulAut.conj y).toMonoidHom =
      Subgroup.centralizer ({y * s * y⁻¹} : Set G) := by
  ext z; simp only [mem_conj_subgroup_iff, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff,
    forall_eq]
  exact ⟨fun h ↦ by rw [show y * s * y⁻¹ * z = y * (s * (y⁻¹ * z * y)) * y⁻¹ by group, h]; group,
    fun h ↦ by rw [show s * (y⁻¹ * z * y) = y⁻¹ * (y * s * y⁻¹ * z) * y by group, h]; group⟩

private lemma card_conj_subgroup {G : Type*} [Group G] (H : Subgroup G) (y : G) :
    Nat.card (H.map (MulAut.conj y).toMonoidHom) = Nat.card H :=
  (Nat.card_congr (Equiv.ofBijective
    (fun w : H ↦ (⟨MulAut.conj y w.1, ⟨w.1, w.2, rfl⟩⟩ : H.map (MulAut.conj y).toMonoidHom))
    ⟨fun _ _ h ↦ Subtype.ext ((MulAut.conj y).injective (congrArg Subtype.val h)),
     fun ⟨_, w, hw, hz⟩ ↦ ⟨⟨w, hw⟩, Subtype.ext hz⟩⟩)).symm

private lemma mem_dlTorusTransporter_conj_iff {G : Type*} [Group G] (T₁ T₂ : Subgroup G)
    (x y h : G) : h ∈ dlTorusTransporter (T₁.map (MulAut.conj x).toMonoidHom)
      (T₂.map (MulAut.conj y).toMonoidHom) ↔ y⁻¹ * h * x ∈ dlTorusTransporter T₁ T₂ :=
  ⟨fun hh a ↦ by
    have h1 := hh (x * a * x⁻¹); rw [mem_conj_subgroup_iff, mem_conj_subgroup_iff] at h1
    rwa [show x⁻¹ * (x * a * x⁻¹) * x = a by group, show y⁻¹ * (h * (x * a * x⁻¹) * h⁻¹) * y =
      (y⁻¹ * h * x) * a * (y⁻¹ * h * x)⁻¹ by group] at h1,
   fun hn g ↦ by
    rw [mem_conj_subgroup_iff, mem_conj_subgroup_iff]; have h1 := hn (x⁻¹ * g * x)
    rwa [show (y⁻¹ * h * x) * (x⁻¹ * g * x) * (y⁻¹ * h * x)⁻¹ =
      y⁻¹ * (h * g * h⁻¹) * y by group] at h1⟩

/-- Conjugation-invariant Green functions yield class functions `deligneLusztigChar p Q T θ`. -/
theorem isClassFn_deligneLusztigChar {G : Type*} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (Q : Subgroup G → Subgroup G → G → ℂ)
    (hQconj : ∀ (y : G) (H T' : Subgroup G) (u : G), Q (H.map (MulAut.conj y).toMonoidHom)
      (T'.map (MulAut.conj y).toMonoidHom) (y * u * y⁻¹) = Q H T' u)
    (T : Subgroup G) (θ : T →* ℂˣ) : IsDLClassFn (deligneLusztigChar p Q T θ) := by
  intro y g; unfold deligneLusztigChar; rw [(pJordan_conj hp y g).1, (pJordan_conj hp y g).2]
  set s := pRegularPart p g; set u := pUnipotentPart p g
  set H := Subgroup.centralizer ({s} : Set G)
  rw [(conj_centralizer_singleton y s).symm, card_conj_subgroup]; congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun x ↦ ?_; dsimp only [Equiv.coe_mulLeft]
  have hconj : (y⁻¹ * x)⁻¹ * s * (y⁻¹ * x) = x⁻¹ * (y * s * y⁻¹) * x := by group
  have hmap : T.map (MulAut.conj x).toMonoidHom =
      (T.map (MulAut.conj (y⁻¹ * x)).toMonoidHom).map (MulAut.conj y).toMonoidHom := by
    ext z; simp only [mem_conj_subgroup_iff]
    rw [show (y⁻¹ * x)⁻¹ * (y⁻¹ * z * y) * (y⁻¹ * x) = x⁻¹ * z * x by group]
  by_cases h1 : x⁻¹ * (y * s * y⁻¹) * x ∈ T
  · have h2 : (y⁻¹ * x)⁻¹ * s * (y⁻¹ * x) ∈ T := hconj.symm ▸ h1
    simp only [h1, h2, ↓reduceDIte]
    rw [hmap, hQconj y H _ u,
      show (⟨x⁻¹ * (y * s * y⁻¹) * x, h1⟩ : T) = ⟨_, h2⟩ from Subtype.ext hconj.symm]
  · simp only [h1, show (y⁻¹ * x)⁻¹ * s * (y⁻¹ * x) ∉ T from fun hh ↦ h1 (hconj ▸ hh), ↓reduceDIte]

/-- Evaluation at `1 ∈ G`: when `Q ⊤` is conjugation-invariant, `R_{T, θ}(1) = Q ⊤ T 1`. -/
theorem deligneLusztigChar_one {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (Q : Subgroup G → Subgroup G → G → ℂ) (T : Subgroup G)
    (hQ1 : ∀ x : G, Q ⊤ (T.map (MulAut.conj x).toMonoidHom) 1 = Q ⊤ T 1) (θ : T →* ℂˣ) :
    deligneLusztigChar p Q T θ 1 = Q ⊤ T 1 := by
  unfold deligneLusztigChar
  rw [show pRegularPart p (1 : G) = 1 by unfold pRegularPart; simp,
    show pUnipotentPart p (1 : G) = 1 by unfold pUnipotentPart; simp,
    show Subgroup.centralizer ({(1 : G)} : Set G) = ⊤ by ext z; simp [Subgroup.mem_centralizer_iff],
    Finset.sum_congr rfl fun x _ ↦ show @dite ℂ (x⁻¹ * 1 * x ∈ T) (Classical.propDecidable _)
      (fun hx ↦ Q ⊤ (T.map (MulAut.conj x).toMonoidHom) 1 * (θ ⟨_, hx⟩ : ℂ)) (fun _ ↦ 0) = _ by
      have hx1 : x⁻¹ * 1 * x = 1 := by group
      split_ifs with hmem
      · rw [hQ1 x, show (⟨x⁻¹ * 1 * x, hmem⟩ : T) = 1 from Subtype.ext hx1, map_one, Units.val_one,
          mul_one]
      · exact absurd (hx1.symm ▸ T.one_mem) hmem,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Subgroup.card_top, Nat.card_eq_fintype_card,
    inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]

/-- Regular semisimple trace evaluation for `R_{T, θ}` (Deligne--Lusztig, Cor 7.2; Carter 7.5.3). -/
theorem deligneLusztigChar_regularSemisimple {G : Type*} [Group G] [Fintype G] {p : ℕ}
    (hp : p.Prime) (Q : Subgroup G → Subgroup G → G → ℂ) (T : Subgroup G) (θ : T →* ℂˣ)
    (g : G) (hss : IsPRegularElem p g)
    (hreg : ∀ x : G, x⁻¹ * g * x ∈ T → Subgroup.centralizer ({x⁻¹ * g * x} : Set G) = T)
    (hQtt : ∀ x : G,
      Q (T.map (MulAut.conj x).toMonoidHom) (T.map (MulAut.conj x).toMonoidHom) 1 = 1) :
    (deligneLusztigChar p Q T θ g = let _ := Classical.decPred (· ∈ T); (Nat.card T : ℂ)⁻¹ *
      ∑ x : G, if hx : x⁻¹ * g * x ∈ T then (θ ⟨x⁻¹ * g * x, hx⟩ : ℂ) else 0) ∧
    ((∀ x : G, x⁻¹ * g * x ∉ T) → deligneLusztigChar p Q T θ g = 0) ∧
    (∀ (x₀ : G) (t₀ : T), g = x₀ * t₀.1 * x₀⁻¹ → deligneLusztigChar p Q T θ g =
      let _ := Classical.decPred (· ∈ dlTorusTransporter T T); (Nat.card T : ℂ)⁻¹ *
        ∑ n : G, if hn : n ∈ dlTorusTransporter T T then (θ ⟨n⁻¹ * t₀.1 * n, (hn _).mpr
          (by rw [show n * (n⁻¹ * t₀.1 * n) * n⁻¹ = t₀.1 by group]; exact t₀.2)⟩ : ℂ) else 0) := by
  classical
  have hgu : pRegularPart p g = g ∧ pUnipotentPart p g = 1 := by
    have h1 := (pJordan_decomp_spec hp g).2.2.2.2 g 1 (mul_one g).symm (Commute.one_right g) hss
      (by unfold IsPUnipotentElem; simp); exact ⟨h1.1.symm, h1.2.symm⟩
  have hcent : ∀ x : G, x⁻¹ * g * x ∈ T →
      Subgroup.centralizer ({g} : Set G) = T.map (MulAut.conj x).toMonoidHom := fun x hx ↦ by
    have hc := conj_centralizer_singleton x (x⁻¹ * g * x)
    rw [hreg x hx, show x * (x⁻¹ * g * x) * x⁻¹ = g by group] at hc; exact hc.symm
  have hmain : deligneLusztigChar p Q T θ g =
      (Nat.card T : ℂ)⁻¹ * ∑ x : G, extChar T θ (x⁻¹ * g * x) := by
    unfold deligneLusztigChar; rw [hgu.1, hgu.2]
    by_cases hex : ∃ x : G, x⁻¹ * g * x ∈ T
    · rcases hex with ⟨x₁, hx₁⟩; rw [hcent x₁ hx₁, card_conj_subgroup]; congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_; unfold extChar
      split_ifs with hx
      · rw [← hcent x₁ hx₁, hcent x hx, hQtt x, one_mul]
      · rfl
    · push Not at hex
      rw [Finset.sum_eq_zero fun x _ ↦ dite_eq_right_of_eq_false (eq_false (hex x)),
        Finset.sum_eq_zero fun x _ ↦ by
          unfold extChar; exact dite_eq_right_of_eq_false (eq_false (hex x)), mul_zero, mul_zero]
  refine ⟨hmain.trans (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ rfl)), fun hno ↦ by
      rw [hmain, Finset.sum_eq_zero fun x _ ↦ by
        unfold extChar; exact dite_eq_right_of_eq_false (eq_false (hno x)), mul_zero],
    fun x₀ t₀ hg ↦ ?_⟩
  rw [hmain]; congr 1; refine Fintype.sum_equiv (Equiv.mulLeft x₀⁻¹) _ _ fun x ↦ ?_
  dsimp only [Equiv.coe_mulLeft]
  have hx₀T : x₀⁻¹ * g * x₀ ∈ T := by rw [show x₀⁻¹ * g * x₀ = t₀.1 by rw [hg]; group]; exact t₀.2
  have heqx : x⁻¹ * g * x = (x₀⁻¹ * x)⁻¹ * t₀.1 * (x₀⁻¹ * x) := by rw [hg]; group
  have hiff : x⁻¹ * g * x ∈ T ↔ x₀⁻¹ * x ∈ dlTorusTransporter T T :=
    ⟨fun hx ↦ by
      have h1 : (1 : G) ∈ dlTorusTransporter (T.map (MulAut.conj x).toMonoidHom)
          (T.map (MulAut.conj x₀).toMonoidHom) := fun a ↦ by
        rw [one_mul, inv_one, mul_one, ← hcent x hx, ← hcent x₀ hx₀T]
      simpa using (mem_dlTorusTransporter_conj_iff T T x x₀ 1).mp h1,
     fun hn ↦ heqx.symm ▸ (hn _).mpr (by rw [show (x₀⁻¹ * x) * ((x₀⁻¹ * x)⁻¹ * t₀.1 *
       (x₀⁻¹ * x)) * (x₀⁻¹ * x)⁻¹ = t₀.1 by group]; exact t₀.2)⟩
  unfold extChar; by_cases h1 : x⁻¹ * g * x ∈ T
  · simp only [h1, hiff.mp h1, ↓reduceDIte]
    exact congrArg (fun z : T ↦ (θ z : ℂ)) (Subtype.ext heqx)
  · simp only [h1, show x₀⁻¹ * x ∉ dlTorusTransporter T T from fun hh ↦ h1 (hiff.mpr hh),
      ↓reduceDIte]

/-- Deligne--Lusztig orthogonality relations (`⟨R_{T₁,θ₁}, R_{T₂,θ₂}⟩ = |N_G(T₁,θ₁;T₂,θ₂)| / |T₁|`,
Deligne--Lusztig 1976, Theorem 6.8; Carter 1985, Theorems 7.3.4 & 7.6.2). -/
theorem greenRegularCharacters_orthogonality {G : Type*} [Group G] [Fintype G] {p : ℕ}
    (hp : p.Prime) (Q : Subgroup G → Subgroup G → G → ℂ) (T₁ T₂ : Subgroup G)
    (hT₁ss : ∀ t ∈ T₁, IsPRegularElem p t) (hQorth : IsGreenFnOrthogonal p Q T₁ T₂)
    (θ₁ : T₁ →* ℂˣ) (θ₂ : T₂ →* ℂˣ) :
    dlClassInnerProd (deligneLusztigChar p Q T₁ θ₁) (deligneLusztigChar p Q T₂ θ₂) =
      (Nat.card (dlCharTransporter T₁ θ₁ T₂ θ₂) : ℂ) / (Nat.card T₁ : ℂ) := by
  classical
  let _ : Fintype T₁ := Fintype.ofFinite _
  let C : G → Subgroup G := fun s ↦ Subgroup.centralizer ({s} : Set G)
  let cMap : G → Subgroup G → Subgroup G := fun x T ↦ T.map (MulAut.conj x).toMonoidHom
  let ssSet : Finset G := Finset.univ.filter (IsPRegularElem p)
  let unipC : G → Finset G := fun s ↦ Finset.univ.filter fun u : G ↦ u ∈ C s ∧ IsPUnipotentElem p u
  have hsu : ∀ s ∈ ssSet, ∀ u ∈ unipC s,
      pRegularPart p (s * u) = s ∧ pUnipotentPart p (s * u) = u := fun s hs u hu ↦ by
    rcases Finset.mem_filter.mp hu with ⟨_, hc, hun⟩
    have h1 := (pJordan_decomp_spec hp (s * u)).2.2.2.2 s u rfl
      (Subgroup.mem_centralizer_iff.mp hc s rfl) (Finset.mem_filter.mp hs).2 hun
    exact ⟨h1.1.symm, h1.2.symm⟩
  have hsum_j : ∀ F : G → ℂ, ∑ g : G, F g = ∑ s ∈ ssSet, ∑ u ∈ unipC s, F (s * u) := fun F ↦ by
    rw [Finset.sum_sigma']; symm
    refine Finset.sum_bij (fun (q : Σ _ : G, G) _ ↦ q.1 * q.2) (fun _ _ ↦ Finset.mem_univ _)
      (fun ⟨s₁, u₁⟩ h₁ ⟨s₂, u₂⟩ h₂ heq ↦ by
        rcases Finset.mem_sigma.mp h₁ with ⟨hs₁, hu₁⟩; rcases Finset.mem_sigma.mp h₂ with ⟨hs₂, hu₂⟩
        have h1 := hsu s₁ hs₁ u₁ hu₁; have h2 := hsu s₂ hs₂ u₂ hu₂
        have hs : s₁ = s₂ := by rw [← h1.1, ← h2.1, heq]
        have hu : u₁ = u₂ := by rw [← h1.2, ← h2.2, heq]
        subst hs; subst hu; rfl)
      (fun g _ ↦ by
        have ⟨hmul, hc, hss, hun, _⟩ := pJordan_decomp_spec hp g
        exact ⟨⟨pRegularPart p g, pUnipotentPart p g⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hss⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Subgroup.mem_centralizer_iff.mpr fun _ hz ↦ Set.mem_singleton_iff.mp hz ▸ hc, hun⟩⟩,
          hmul.symm⟩) (fun _ _ ↦ rfl)
  let K : G → G → G → G → ℂ := fun x s h y ↦
    if IsPRegularElem p s ∧ x⁻¹ * s * x ∈ T₁ ∧ y⁻¹ * s * y ∈ T₂ ∧
        h ∈ C s ∧ h ∈ dlTorusTransporter (cMap x T₁) (cMap y T₂) then (Nat.card (C s) : ℂ)⁻¹ *
      (starRingEnd ℂ (extChar T₁ θ₁ (x⁻¹ * s * x)) * extChar T₂ θ₂ (y⁻¹ * s * y)) else 0
  have hstep1 : ∑ s ∈ ssSet, ∑ u ∈ unipC s, starRingEnd ℂ (deligneLusztigChar p Q T₁ θ₁ (s * u)) *
        deligneLusztigChar p Q T₂ θ₂ (s * u) = ((Nat.card T₁ : ℂ) * (Nat.card T₂ : ℂ))⁻¹ *
        ∑ x : G, ∑ s : G, ∑ h : G, ∑ y : G, K x s h y := by
    have hdl : ∀ (T : Subgroup G) (θ : T →* ℂˣ) (s u : G), s ∈ ssSet → u ∈ unipC s →
        deligneLusztigChar p Q T θ (s * u) =
          (Nat.card (C s) : ℂ)⁻¹ * ∑ x : G, Q (C s) (cMap x T) u * extChar T θ (x⁻¹ * s * x) :=
      fun T θ s u hs hu ↦ by
        unfold deligneLusztigChar; rw [(hsu s hs u hu).1, (hsu s hs u hu).2]; congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_; unfold extChar; split_ifs <;> simp [C, cMap]
    rw [Finset.sum_congr rfl fun s hs ↦ show ∑ u ∈ unipC s,
          starRingEnd ℂ (deligneLusztigChar p Q T₁ θ₁ (s * u)) *
            deligneLusztigChar p Q T₂ θ₂ (s * u) =
          ((Nat.card T₁ : ℂ) * (Nat.card T₂ : ℂ))⁻¹ * ∑ x : G, ∑ h : G, ∑ y : G, K x s h y by
        have hHne : (Nat.card (C s) : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := C s)).ne'
        have hss : IsPRegularElem p s := (Finset.mem_filter.mp hs).2
        rw [Finset.sum_congr rfl fun u hu ↦ show starRingEnd ℂ (deligneLusztigChar p Q T₁ θ₁
              (s * u)) * deligneLusztigChar p Q T₂ θ₂ (s * u) =
              ((Nat.card (C s) : ℂ)⁻¹ * (Nat.card (C s) : ℂ)⁻¹) * ∑ x : G, ∑ y : G,
                (starRingEnd ℂ (Q (C s) (cMap x T₁) u) * Q (C s) (cMap y T₂) u) *
                (starRingEnd ℂ (extChar T₁ θ₁ (x⁻¹ * s * x)) * extChar T₂ θ₂ (y⁻¹ * s * y)) by
            rw [hdl T₁ θ₁ s u hs hu, hdl T₂ θ₂ s u hs hu]
            simp only [map_mul, map_inv₀, Complex.conj_natCast, map_sum, Finset.sum_mul,
              Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
          ← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Finset.mul_sum,
          Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hx : x⁻¹ * s * x ∈ T₁
        · by_cases hy : y⁻¹ * s * y ∈ T₂
          · simp only [K, hx, hy, hss, true_and, ← Finset.sum_mul, ← Finset.sum_filter,
              Finset.sum_const, nsmul_eq_mul]
            rw [(Finset.sum_congr (by ext u; simp [unipC, C]) fun _ _ ↦ rfl).trans
                (hQorth s x y hss hx hy), show ((Finset.univ.filter fun h : G ↦ h ∈ C s ∧
                  h ∈ dlTorusTransporter (cMap x T₁) (cMap y T₂)).card : ℂ) =
                (Nat.card ↥((C s : Set G) ∩ dlTorusTransporter (cMap x T₁) (cMap y T₂)) : ℂ) by
                exact_mod_cast card_filter_mem_eq_natCard
                  ((C s : Set G) ∩ dlTorusTransporter (cMap x T₁) (cMap y T₂))]
            dsimp only [C, cMap]; field_simp [hHne]
          · simp [K, hy, extChar]
        · simp [K, hx, extChar], ← Finset.mul_sum, Finset.sum_filter]; congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ by by_cases hss : IsPRegularElem p s <;> simp [K, hss]
  have hinner_x : ∀ x : G, ∑ s : G, ∑ h : G, ∑ y : G, K x s h y =
      (Nat.card T₁ : ℂ) * (Nat.card (dlCharTransporter T₁ θ₁ T₂ θ₂) : ℂ) := fun x ↦ by
    rw [(Fintype.sum_equiv (MulAut.conj x).toEquiv (fun t ↦ ∑ h : G, ∑ y : G, K x (x * t * x⁻¹) h y)
      (fun s ↦ ∑ h : G, ∑ y : G, K x s h y) (fun _ ↦ rfl)).symm,
      Finset.sum_congr rfl fun t _ ↦ show ∑ h : G, ∑ y : G, K x (x * t * x⁻¹) h y =
        ∑ n : G, if t ∈ T₁ ∧ n ∈ dlTorusTransporter T₁ T₂ then
          starRingEnd ℂ (extChar T₁ θ₁ t) * extChar T₂ θ₂ (n * t * n⁻¹) else 0 by
        rw [Finset.sum_congr rfl fun h _ ↦
            Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight (h * x))) _
              (fun n ↦ if t ∈ T₁ ∧ n ∈ dlTorusTransporter T₁ T₂ ∧ h ∈ C (x * t * x⁻¹) then
                (Nat.card (C (x * t * x⁻¹)) : ℂ)⁻¹ *
                  (starRingEnd ℂ (extChar T₁ θ₁ t) * extChar T₂ θ₂ (n * t * n⁻¹)) else 0) fun y ↦ by
            have hxt : x⁻¹ * (x * t * x⁻¹) * x = t := by group
            have hyhx : y⁻¹ * (h * x) = y⁻¹ * h * x := (mul_assoc y⁻¹ h x).symm
            have hyc : h ∈ C (x * t * x⁻¹) →
                y⁻¹ * (x * t * x⁻¹) * y = (y⁻¹ * (h * x)) * t * (y⁻¹ * (h * x))⁻¹ := fun hh ↦ by
              rw [show y⁻¹ * (x * t * x⁻¹) * y = y⁻¹ * ((x * t * x⁻¹) * h) * h⁻¹ * y by group,
                Subgroup.mem_centralizer_iff.mp hh _ rfl]; group
            have hiff : (IsPRegularElem p (x * t * x⁻¹) ∧ x⁻¹ * (x * t * x⁻¹) * x ∈ T₁ ∧
                  y⁻¹ * (x * t * x⁻¹) * y ∈ T₂ ∧ h ∈ C (x * t * x⁻¹) ∧
                  h ∈ dlTorusTransporter (cMap x T₁) (cMap y T₂)) ↔
                (t ∈ T₁ ∧ y⁻¹ * (h * x) ∈ dlTorusTransporter T₁ T₂ ∧ h ∈ C (x * t * x⁻¹)) :=
              ⟨fun ⟨_, ht1, _, hh, htr⟩ ↦ ⟨hxt ▸ ht1,
                hyhx.symm ▸ (mem_dlTorusTransporter_conj_iff T₁ T₂ x y h).mp htr, hh⟩,
               fun ⟨ht1, hn, hh⟩ ↦ ⟨by unfold IsPRegularElem; rw [show x * t * x⁻¹ = MulAut.conj x t
                 from rfl, MulEquiv.orderOf_eq]; exact hT₁ss t ht1, hxt.symm ▸ ht1,
                 (hyc hh).symm ▸ (hn t).mp ht1, hh,
                 (mem_dlTorusTransporter_conj_iff T₁ T₂ x y h).mpr (hyhx ▸ hn)⟩⟩
            simp only [K, Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight]
            split_ifs with h1 h2 h2
            · rw [hxt, hyc h2.2.2]
            · exact absurd (hiff.mp h1) h2
            · exact absurd (hiff.mpr h2) h1
            · rfl, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases htn : t ∈ T₁ ∧ n ∈ dlTorusTransporter T₁ T₂
        · have hHne : (Nat.card (C (x * t * x⁻¹)) : ℂ) ≠ 0 := by
            exact_mod_cast (Nat.card_pos (α := C (x * t * x⁻¹))).ne'
          simp only [htn.1, htn.2, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const,
            nsmul_eq_mul]
          rw [show ((Finset.univ.filter fun h : G ↦ h ∈ C (x * t * x⁻¹)).card : ℂ) =
            (Nat.card (C (x * t * x⁻¹)) : ℂ) by exact_mod_cast card_filter_mem_eq_natCard _,
            ← mul_assoc, mul_inv_cancel₀ hHne, one_mul]
        · simp [htn, show ∀ h : G, ¬ (t ∈ T₁ ∧ n ∈ dlTorusTransporter T₁ T₂ ∧ h ∈ C (x * t * x⁻¹))
            from fun _ ⟨h1, h2, _⟩ ↦ htn ⟨h1, h2⟩], Finset.sum_comm,
      Finset.sum_congr rfl fun n _ ↦ show (∑ t : G, if t ∈ T₁ ∧ n ∈ dlTorusTransporter T₁ T₂ then
          starRingEnd ℂ (extChar T₁ θ₁ t) * extChar T₂ θ₂ (n * t * n⁻¹) else 0) =
        if n ∈ dlCharTransporter T₁ θ₁ T₂ θ₂ then (Nat.card T₁ : ℂ) else 0 by
        by_cases hr : n ∈ dlTorusTransporter T₁ T₂
        · let θ₂n : T₁ →* ℂˣ := ⟨⟨fun t ↦ θ₂ ⟨n * t.1 * n⁻¹, (hr t.1).mp t.2⟩,
            (congrArg θ₂ (Subtype.ext (by change n * 1 * n⁻¹ = 1; group))).trans (map_one θ₂)⟩,
            fun a b ↦ (congrArg θ₂ (Subtype.ext (by
              change n * (a.1 * b.1) * n⁻¹ = (n * a.1 * n⁻¹) * (n * b.1 * n⁻¹); group))).trans
              (map_mul θ₂ _ _)⟩
          rw [show (∑ t : G, if t ∈ T₁ ∧ n ∈ dlTorusTransporter T₁ T₂ then
                starRingEnd ℂ (extChar T₁ θ₁ t) * extChar T₂ θ₂ (n * t * n⁻¹) else 0) =
              ∑ t : T₁, starRingEnd ℂ (θ₁ t : ℂ) * (θ₂n t : ℂ) by
            trans (∑ t ∈ Finset.univ.filter (· ∈ T₁),
              starRingEnd ℂ (extChar T₁ θ₁ t) * extChar T₂ θ₂ (n * t * n⁻¹))
            · rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun t _ ↦ by
                by_cases ht : t ∈ T₁ <;> simp [ht, hr]
            · symm; exact Finset.sum_bij (fun (t : T₁) _ ↦ t.1)
                (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun g hg ↦ ⟨⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩)
                (fun t _ ↦ by unfold extChar; rw [dite_eq_left_of_eq_true (eq_true t.2),
                  dite_eq_left_of_eq_true (eq_true ((hr t.1).mp t.2))]; rfl)]
          split_ifs with hct
          · rw [show θ₁ = θ₂n from MonoidHom.ext fun t ↦ (hct.2 t).symm,
              sum_hom_complexUnits_self, Nat.card_eq_fintype_card]
          · exact sum_hom_complexUnits_ne (fun heq ↦ hct ⟨hr, fun t ↦ (congrArg (· t) heq).symm⟩)
        · simp [hr, show n ∉ dlCharTransporter T₁ θ₁ T₂ θ₂ from fun ⟨hr', _⟩ ↦ hr hr'],
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1; exact_mod_cast card_filter_mem_eq_natCard (dlCharTransporter T₁ θ₁ T₂ θ₂)
  unfold dlClassInnerProd; rw [hsum_j, hstep1]
  simp_rw [hinner_x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hGne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := G)
  have hT₁ne : (Nat.card T₁ : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := T₁)).ne'
  by_cases hct : (dlCharTransporter T₁ θ₁ T₂ θ₂).Nonempty
  · rcases hct with ⟨n₀, hn₀, _⟩
    have hmap : T₁.map (MulAut.conj n₀).toMonoidHom = T₂ := by
      ext z; rw [mem_conj_subgroup_iff]; have h1 := hn₀ (n₀⁻¹ * z * n₀)
      rwa [show n₀ * (n₀⁻¹ * z * n₀) * n₀⁻¹ = z by group] at h1
    rw [show Nat.card T₂ = Nat.card T₁ by rw [← hmap, card_conj_subgroup]]; field_simp [hGne, hT₁ne]
  · rw [Set.not_nonempty_iff_eq_empty.mp hct, Nat.card_eq_fintype_card]; simp

/-- Disjointness of Deligne--Lusztig characters for non-conjugate pairs `(T₁, θ₁), (T₂, θ₂)`. -/
theorem greenRegularCharacters_orthogonality_of_not_conjugate {G : Type*} [Group G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (Q : Subgroup G → Subgroup G → G → ℂ) (T₁ T₂ : Subgroup G)
    (hT₁ss : ∀ t ∈ T₁, IsPRegularElem p t) (hQorth : IsGreenFnOrthogonal p Q T₁ T₂)
    (θ₁ : T₁ →* ℂˣ) (θ₂ : T₂ →* ℂˣ) (hdisj : dlCharTransporter T₁ θ₁ T₂ θ₂ = ∅) :
    dlClassInnerProd (deligneLusztigChar p Q T₁ θ₁) (deligneLusztigChar p Q T₂ θ₂) = 0 := by
  rw [greenRegularCharacters_orthogonality hp Q T₁ T₂ hT₁ss hQorth θ₁ θ₂, hdisj]; simp

/-- Irreducibility norm-one criterion: `θ` in general position implies `⟨R_{T,θ}, R_{T,θ}⟩ = 1`. -/
theorem greenRegularCharacters_norm_sq_eq_one_of_generalPosition {G : Type*} [Group G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (Q : Subgroup G → Subgroup G → G → ℂ)
    (T : Subgroup G) [IsMulCommutative T] (hTss : ∀ t ∈ T, IsPRegularElem p t)
    (hQorth : IsGreenFnOrthogonal p Q T T) (θ : T →* ℂˣ) (hgp : IsDLGeneralPosition T θ) :
    dlClassInnerProd (deligneLusztigChar p Q T θ) (deligneLusztigChar p Q T θ) = 1 := by
  rw [greenRegularCharacters_orthogonality hp Q T T hTss hQorth θ θ,
    show dlCharTransporter T θ T θ = (T : Set G) by
      ext n; refine ⟨hgp n, fun hn ↦ ⟨fun g ↦
        ⟨fun hg ↦ T.mul_mem (T.mul_mem hn hg) (T.inv_mem hn),
         fun hg ↦ (show g = n⁻¹ * (n * g * n⁻¹) * n by group).symm ▸
           T.mul_mem (T.mul_mem (T.inv_mem hn) hg) hn⟩,
        fun t ↦ congrArg θ (Subtype.ext <| by
          change n * t.1 * n⁻¹ = t.1
          have h1 : n * t.1 = t.1 * n :=
            congrArg Subtype.val (IsMulCommutative.is_comm.comm ⟨n, hn⟩ t)
          rw [h1]; group)⟩⟩]
  exact div_self (by exact_mod_cast (Nat.card_pos (α := T)).ne')
end DeligneLusztigCharacters

/-! ### Symmetric-group invariant-subspace density bounds -/
section SymmetricInvariantSubspaceDensity
/-- The set `C_k(d) ⊆ S_d` of permutations preserving some `k`-element subset of `Fin d`. -/
@[expose] def permInvariantSubsetSet (d k : ℕ) : Finset (Equiv.Perm (Fin d)) :=
  Finset.univ.filter fun σ ↦ ∃ A : Finset (Fin d), A.card = k ∧ ∀ x ∈ A, σ x ∈ A

/-- The coordinate subspace `{v : Fin d → K | ∀ i ∉ A, v i = 0}` supported on `A ⊆ Fin d`. -/
@[expose] def permCoordSubmodule (K : Type*) [Field K] {d : ℕ} (A : Finset (Fin d)) :
    Submodule K (Fin d → K) where
  carrier := {v | ∀ i, i ∉ A → v i = 0}; zero_mem' _ _ := rfl
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  smul_mem' _ _ ha i hi := by simp [ha i hi]

/-- The permutation operator `P_σ : (Fin d → K) →ₗ[K] (Fin d → K)`, `(P_σ v) i = v (σ⁻¹ i)`. -/
@[expose] def permCoordLinearMap (K : Type*) [Field K] {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (Fin d → K) →ₗ[K] (Fin d → K) where
  toFun v i := v (σ⁻¹ i); map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma perm_inv_mem_iff {α : Type*} {σ : Equiv.Perm α} {A : Finset α}
    (hA : ∀ x ∈ A, σ x ∈ A) (x : α) : σ x ∈ A ↔ x ∈ A := by
  classical
  have himg : A.image σ = A := Finset.eq_of_subset_of_card_le
    (fun _ hy ↦ by rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩; exact hA z hz)
    (by rw [Finset.card_image_of_injective _ σ.injective])
  refine ⟨fun hx ↦ ?_, hA x⟩
  rw [← himg] at hx; rcases Finset.mem_image.mp hx with ⟨z, hz, hzx⟩; exact σ.injective hzx ▸ hz

/-- `σ ∈ permInvariantSubsetSet d k` iff `permCoordLinearMap K σ` fixes a `k`-dim subspace. -/
theorem mem_permInvariantSubsetSet_iff_exists_invariant_coordSubmodule (K : Type*) [Field K]
    {d k : ℕ} (σ : Equiv.Perm (Fin d)) :
    σ ∈ permInvariantSubsetSet d k ↔
      ∃ A : Finset (Fin d), Module.finrank K (permCoordSubmodule K A) = k ∧
        ∀ v ∈ permCoordSubmodule K A, permCoordLinearMap K σ v ∈ permCoordSubmodule K A := by
  have hfin : ∀ A : Finset (Fin d), Module.finrank K (permCoordSubmodule K A) = A.card := fun A ↦ by
    let e : permCoordSubmodule K A ≃ₗ[K] (A → K) :=
      { toFun := fun v i ↦ v.1 i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun w ↦ ⟨fun i ↦ if hi : i ∈ A then w ⟨i, hi⟩ else 0, fun _ hi ↦ by simp [hi]⟩
        left_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by
          by_cases hi : i ∈ A <;> simp [hi, v.2 i]
        right_inv := fun _ ↦ funext fun ⟨_, hi⟩ ↦ by simp [hi] }
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  simp only [permInvariantSubsetSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine exists_congr fun A ↦ and_congr (by rw [hfin A])
    ⟨fun hA v hv i hi ↦ hv (σ⁻¹ i) fun hm ↦ hi (by simpa using hA (σ⁻¹ i) hm), fun hsub x hx ↦ ?_⟩
  by_contra hnot; let v : Fin d → K := fun i ↦ if i = x then 1 else 0
  have h0 := hsub v (fun i hi ↦ by simp only [v, ite_eq_right_iff]; rintro rfl; exact absurd hx hi)
    (σ x) hnot
  change v (σ⁻¹ (σ x)) = 0 at h0; simp [v] at h0

private lemma permInvariantSubsetSet_compl (d k : ℕ) (hk : k ≤ d) :
    permInvariantSubsetSet d k = permInvariantSubsetSet d (d - k) := by
  ext σ; simp only [permInvariantSubsetSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcomp : ∀ A : Finset (Fin d), (∀ x ∈ A, σ x ∈ A) → ∀ x ∈ Aᶜ, σ x ∈ Aᶜ := fun A hAi x hx ↦
    Finset.mem_compl.mpr fun hm ↦ Finset.mem_compl.mp hx ((perm_inv_mem_iff hAi x).mp hm)
  exact ⟨fun ⟨A, hAc, hAi⟩ ↦ ⟨Aᶜ, by rw [Finset.card_compl, Fintype.card_fin, hAc], hcomp A hAi⟩,
    fun ⟨A, hAc, hAi⟩ ↦ ⟨Aᶜ, by rw [Finset.card_compl, Fintype.card_fin, hAc]; omega, hcomp A hAi⟩⟩

private lemma minimalPeriod_pos_and_le {d : ℕ} (hd : 0 < d) (σ : Equiv.Perm (Fin d)) :
    1 ≤ Function.minimalPeriod σ ⟨0, hd⟩ ∧ Function.minimalPeriod σ ⟨0, hd⟩ ≤ d := by
  have hper : Function.IsPeriodicPt σ (orderOf σ) ⟨0, hd⟩ := by
    change (σ ^ orderOf σ) ⟨0, hd⟩ = ⟨0, hd⟩; rw [pow_orderOf_eq_one]; rfl
  exact ⟨hper.minimalPeriod_pos (orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)),
    (Function.minimalPeriod_le_card (f := σ) (x := ⟨0, hd⟩)).trans_eq (Fintype.card_fin d)⟩

private lemma orbit_subset_or_disjoint {d ℓ : ℕ} (hd : 0 < d) {σ : Equiv.Perm (Fin d)}
    (hmp : Function.minimalPeriod σ ⟨0, hd⟩ = ℓ) {A : Finset (Fin d)} (hAinv : ∀ x ∈ A, σ x ∈ A) :
    (⟨0, hd⟩ ∈ A → ℓ ≤ A.card) ∧
    (⟨0, hd⟩ ∉ A → (∀ j : ℕ, σ^[j] ⟨0, hd⟩ ∉ A) ∧ ℓ + A.card ≤ d) := by
  let orb : Finset (Fin d) := (Finset.range ℓ).image fun i ↦ σ^[i] ⟨0, hd⟩
  have horb : orb.card = ℓ := by
    rw [Finset.card_image_of_injOn (fun a ha b hb hab ↦ Function.iterate_injOn_Iio_minimalPeriod
      (hmp ▸ Finset.mem_range.mp ha) (hmp ▸ Finset.mem_range.mp hb) hab), Finset.card_range]
  refine ⟨fun h0 ↦ horb ▸ Finset.card_le_card fun _ hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      have hin : ∀ j : ℕ, σ^[j] ⟨0, hd⟩ ∈ A := fun j ↦ by
        induction j with | zero => exact h0 | succ m ih =>
          rw [Function.iterate_succ_apply']; exact hAinv _ ih
      exact hin i, fun h0 ↦ ?_⟩
  have hnot : ∀ j : ℕ, σ^[j] ⟨0, hd⟩ ∉ A := fun j ↦ by
    induction j with | zero => exact h0 | succ m ih =>
      rw [Function.iterate_succ_apply']; exact fun hm ↦ ih ((perm_inv_mem_iff hAinv _).mp hm)
  have hdisj : Disjoint orb A := Finset.disjoint_left.mpr fun _ hx hA ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hnot i hA
  have hle : (orb ∪ A).card ≤ d := by simpa using Finset.card_le_univ (orb ∪ A)
  rw [Finset.card_union_of_disjoint hdisj, horb] at hle; exact ⟨hnot, hle⟩

private lemma firstCycle_slice_cards {d ℓ : ℕ} (hd : 0 < d) (hℓ : 1 ≤ ℓ) (hℓd : ℓ ≤ d) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦
      Function.minimalPeriod σ ⟨0, hd⟩ = ℓ).card = (d - 1).factorial ∧
    (∀ k : ℕ, k < ℓ → ℓ < d - k →
      (Finset.filter (fun σ : Equiv.Perm (Fin d) ↦ Function.minimalPeriod σ ⟨0, hd⟩ = ℓ)
        (permInvariantSubsetSet d k)).card * (d - ℓ).factorial =
      (d - 1).factorial * (permInvariantSubsetSet (d - ℓ) k).card) := by
  classical
  cases ℓ with | zero => omega | succ m =>
    let Path := {f : Fin (m + 1) ↪ Fin d // f 0 = ⟨0, hd⟩}
    have hrem : ∀ p : Path, Fintype.card {x : Fin d // x ∉ Set.range p.1} = d - (m + 1) := fun p ↦
      by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_of_subtype
        (Finset.univ.image p.1) (fun _ ↦ by simp), Finset.card_image_of_injective _ p.1.injective,
        Finset.card_univ, Fintype.card_fin]
    have hpath_prod : Fintype.card Path * (d - (m + 1)).factorial = (d - 1).factorial := by
      let e : Path ≃ (Fin m ↪ {x : Fin d // x ≠ ⟨0, hd⟩}) :=
        { toFun := fun p ↦ ⟨fun i ↦ ⟨p.1 i.succ, fun h0 ↦
              Fin.succ_ne_zero i (p.1.injective (h0.trans p.2.symm))⟩,
            fun _ _ h ↦ Fin.succ_injective _ (p.1.injective (congrArg Subtype.val h))⟩
          invFun := fun g ↦ ⟨⟨Fin.cases ⟨0, hd⟩ (fun i ↦ (g i).1), fun i j ↦
            Fin.cases (Fin.cases (fun _ ↦ rfl) (fun j' h ↦ absurd h.symm (g j').2) j)
              (fun i' ↦ Fin.cases (fun h ↦ absurd h (g i').2)
                (fun j' h ↦ congrArg Fin.succ (g.injective (Subtype.ext h))) j) i⟩, rfl⟩
          left_inv := fun p ↦ Subtype.ext <| DFunLike.ext _ _ fun i ↦ by
            refine Fin.cases ?_ (fun _ ↦ rfl) i; exact p.2.symm
          right_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl }
      rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin,
        show Fintype.card {x : Fin d // x ≠ ⟨0, hd⟩} = d - 1 by
          rw [Fintype.card_of_subtype (Finset.univ.erase ⟨0, hd⟩) (fun _ ↦ by simp),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin],
        mul_comm]
      have hfac := Nat.factorial_mul_descFactorial (show m ≤ d - 1 by omega)
      rwa [show d - 1 - m = d - (m + 1) by omega] at hfac
    let eRem : ∀ p : Path, {x : Fin d // x ∉ Set.range p.1} ≃ Fin (d - (m + 1)) :=
      fun p ↦ Fintype.equivFinOfCardEq (hrem p)
    let fullE : ∀ p : Path, Fin (m + 1) ⊕ Fin (d - (m + 1)) ≃ Fin d := fun p ↦
      ((Equiv.ofInjective p.1 p.1.injective).sumCongr (eRem p).symm).trans
        (Equiv.sumCompl (· ∈ Set.range p.1))
    let cyc : Equiv.Perm (Fin (m + 1)) :=
      ⟨(· + 1), (· - 1), fun i ↦ add_sub_cancel_right i 1, fun i ↦ sub_add_cancel i 1⟩
    let mkP : Path × Equiv.Perm (Fin (d - (m + 1))) → Equiv.Perm (Fin d) :=
      fun ⟨p, τ⟩ ↦ (fullE p).permCongr (Equiv.sumCongr cyc τ)
    have hmk_inl : ∀ p τ (i : Fin (m + 1)), mkP (p, τ) (p.1 i) = p.1 (i + 1) := fun p τ i ↦ by
      change fullE p (Equiv.sumCongr cyc τ ((fullE p).symm (fullE p (Sum.inl i)))) = _
      rw [(fullE p).symm_apply_apply]; rfl
    have hmk_inr : ∀ p τ (j : Fin (d - (m + 1))),
        mkP (p, τ) ((eRem p).symm j).1 = ((eRem p).symm (τ j)).1 := fun p τ j ↦ by
      change fullE p (Equiv.sumCongr cyc τ ((fullE p).symm (fullE p (Sum.inr j)))) = _
      rw [(fullE p).symm_apply_apply]; rfl
    have hiter : ∀ p τ (k : ℕ), (mkP (p, τ))^[k] ⟨0, hd⟩ = p.1 (Fin.ofNat (m + 1) k) :=
      fun p τ k ↦ by induction k with | zero => exact p.2.symm | succ r ih =>
        rw [Function.iterate_succ_apply', ih, hmk_inl,
          show Fin.ofNat (m + 1) r + 1 = Fin.ofNat (m + 1) (r + 1) by ext; simp [Fin.val_add]]
    have hmp : ∀ p τ, Function.minimalPeriod (mkP (p, τ)) ⟨0, hd⟩ = m + 1 := fun p τ ↦ by
      have hper : Function.IsPeriodicPt (mkP (p, τ)) (m + 1) ⟨0, hd⟩ := by
        change (mkP (p, τ))^[m + 1] ⟨0, hd⟩ = ⟨0, hd⟩
        rw [hiter, show Fin.ofNat (m + 1) (m + 1) = 0 by ext; simp]; exact p.2
      refine le_antisymm (hper.minimalPeriod_le (Nat.succ_pos m)) ?_; by_contra hlt; push Not at hlt
      have hval := congrArg Fin.val (p.1.injective
        ((hiter p τ _).symm.trans (Function.iterate_minimalPeriod.trans p.2.symm)))
      simp only [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt hlt] at hval
      exact (hper.minimalPeriod_pos (Nat.succ_pos m)).ne' hval
    have hinj : Function.Injective mkP := fun ⟨p₁, τ₁⟩ ⟨p₂, τ₂⟩ h ↦ by
      have hp : p₁ = p₂ := Subtype.ext <| DFunLike.ext _ _ fun i ↦ by
        have hi := congrArg (fun σ : Equiv.Perm (Fin d) ↦ σ^[i.1] ⟨0, hd⟩) h
        rwa [hiter, hiter, show Fin.ofNat (m + 1) i.1 = i by ext; simp] at hi
      subst hp; congr 1; exact Equiv.ext fun j ↦ by
        have hj := congrArg (fun f : Equiv.Perm (Fin d) ↦ f ((eRem p₁).symm j).1) h
        rw [hmk_inr, hmk_inr] at hj; exact (eRem p₁).symm.injective (Subtype.ext hj)
    have hsurj : ∀ σ : Equiv.Perm (Fin d), Function.minimalPeriod σ ⟨0, hd⟩ = m + 1 →
        ∃ q : Path × Equiv.Perm (Fin (d - (m + 1))), mkP q = σ := fun σ hσ ↦ by
      have hstep : ∀ i : Fin (m + 1), σ^[(i + 1 : Fin (m + 1)).1] ⟨0, hd⟩ = σ (σ^[i.1] ⟨0, hd⟩) :=
        fun i ↦ by
          by_cases hi : i.1 + 1 < m + 1
          · rw [show (i + 1 : Fin (m + 1)).1 = i.1 + 1 by
              rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hi],
              Function.iterate_succ_apply']
          · have hi' : i.1 + 1 = m + 1 := by omega
            have h0 : (i + 1 : Fin (m + 1)).1 = 0 := by
              rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hi', Nat.mod_self]
            rw [h0, show σ (σ^[i.1] ⟨0, hd⟩) = σ^[i.1 + 1] ⟨0, hd⟩ from
              (Function.iterate_succ_apply' σ i.1 ⟨0, hd⟩).symm, hi', ← hσ]
            exact (Function.iterate_minimalPeriod (f := σ) (x := ⟨0, hd⟩)).symm
      let p : Path := ⟨⟨fun i ↦ σ^[i.1] ⟨0, hd⟩, fun i j hij ↦ Fin.ext <|
        Function.iterate_injOn_Iio_minimalPeriod
          (show i.1 < Function.minimalPeriod σ ⟨0, hd⟩ by omega)
          (show j.1 < Function.minimalPeriod σ ⟨0, hd⟩ by omega) hij⟩, rfl⟩
      have hinv : ∀ x : Fin d, x ∈ Set.range p.1 ↔ σ x ∈ Set.range p.1 := fun x ↦
        ⟨fun ⟨i, hi⟩ ↦ ⟨i + 1, hi ▸ hstep i⟩, fun ⟨i, hi⟩ ↦ ⟨i - 1, σ.injective <| by
          have := hstep (i - 1); rw [sub_add_cancel] at this; exact this.symm.trans hi⟩⟩
      let τ0 : Equiv.Perm {x : Fin d // x ∉ Set.range p.1} :=
        ⟨fun x ↦ ⟨σ x.1, fun h ↦ x.2 ((hinv x.1).mpr h)⟩,
         fun x ↦ ⟨σ⁻¹ x.1, fun h ↦ x.2 (by simpa using (hinv (σ⁻¹ x.1)).mp h)⟩,
         fun x ↦ Subtype.ext (σ.symm_apply_apply x.1), fun x ↦ Subtype.ext (σ.apply_symm_apply x.1)⟩
      refine ⟨⟨p, (eRem p).permCongr τ0⟩, Equiv.ext fun x ↦ ?_⟩
      obtain ⟨u, rfl⟩ := (fullE p).surjective x
      cases u with
      | inl i => exact (hmk_inl p _ i).trans (hstep i)
      | inr j =>
        change mkP (p, (eRem p).permCongr τ0) ((eRem p).symm j).1 = σ ((eRem p).symm j).1
        rw [hmk_inr]; simp [τ0]
    refine ⟨?_, fun k hkℓ hℓdk ↦ ?_⟩
    · symm; rw [← hpath_prod, ← Fintype.card_fin (d - (m + 1)), ← Fintype.card_perm,
        ← Fintype.card_prod]
      exact Finset.card_bij (fun q _ ↦ mkP q)
        (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmp q.1 q.2⟩) (fun _ _ _ _ h ↦ hinj h)
        (fun σ hσ ↦ by rcases hsurj σ (Finset.mem_filter.mp hσ).2 with ⟨q, hq⟩
                       exact ⟨q, Finset.mem_univ _, hq⟩)
    · have hceq : (Finset.filter (fun σ : Equiv.Perm (Fin d) ↦
          Function.minimalPeriod σ ⟨0, hd⟩ = m + 1) (permInvariantSubsetSet d k)).card =
          Fintype.card Path * (permInvariantSubsetSet (d - (m + 1)) k).card := by
        rw [← Finset.card_univ, ← Finset.card_product]; symm
        refine Finset.card_bij (fun q _ ↦ mkP q) (fun ⟨p, τ⟩ hq ↦ ?_) (fun _ _ _ _ h ↦ hinj h)
          (fun σ hσ ↦ ?_)
        · rcases (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2 with ⟨B, hBc, hBi⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨B.image (fun j ↦ ((eRem p).symm j).1),
              by rw [Finset.card_image_of_injective B
                (fun _ _ h ↦ (eRem p).symm.injective (Subtype.ext h)), hBc], fun x hx ↦ by
                rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
                rw [hmk_inr]; exact Finset.mem_image.mpr ⟨τ j, hBi j hj, rfl⟩⟩⟩, hmp p τ⟩
        · rcases Finset.mem_filter.mp hσ with ⟨hCk, hmpσ⟩; rcases hsurj σ hmpσ with ⟨⟨p, τ⟩, rfl⟩
          rcases (Finset.mem_filter.mp hCk).2 with ⟨A, hAc, hAi⟩
          have horb := orbit_subset_or_disjoint hd hmpσ hAi
          have h0 : ⟨0, hd⟩ ∉ A := fun h0 ↦ by have := horb.1 h0; omega
          have hdisj : ∀ x ∈ A, x ∉ Set.range p.1 := fun x hx ⟨i, hi⟩ ↦ by
            have := (horb.2 h0).1 i.1
            rw [hiter, show Fin.ofNat (m + 1) i.1 = i by ext; simp, hi] at this; exact this hx
          refine ⟨(p, τ), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨A.attach.image (fun x ↦ eRem p ⟨x.1, hdisj x.1 x.2⟩),
              by rw [Finset.card_image_of_injective A.attach (fun (a b : {x // x ∈ A}) h ↦
                  Subtype.ext (congrArg (Subtype.val : {x : Fin d // x ∉ Set.range p.1} → Fin d)
                    ((eRem p).injective h))), Finset.card_attach, hAc], fun j hj ↦ by
                rcases Finset.mem_image.mp hj with ⟨⟨x, hx⟩, _, rfl⟩
                rw [show τ (eRem p ⟨x, hdisj x hx⟩) = eRem p ⟨mkP (p, τ) x, hdisj _ (hAi x hx)⟩ by
                  apply (eRem p).symm.injective; apply Subtype.ext
                  rw [Equiv.symm_apply_apply, ← hmk_inr, Equiv.symm_apply_apply]]
                exact Finset.mem_image.mpr ⟨⟨_, hAi x hx⟩, Finset.mem_attach _ _, rfl⟩⟩⟩⟩, rfl⟩
      rw [hceq, mul_right_comm, hpath_prod]

/-- Sharp symmetric-group invariant-subspace bound: `3 * |C_k(d)| ≤ 2 * d!` for `1 ≤ k < d`. -/
theorem card_permInvariantSubsetSet_le :
    ∀ (d k : ℕ), 2 ≤ d → 1 ≤ k → k < d →
      3 * (permInvariantSubsetSet d k).card ≤ 2 * d.factorial := by
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
    intro k hd2 hk1 hkd
    wlog h2k : 2 * k ≤ d generalizing k
    · rw [permInvariantSubsetSet_compl d k (le_of_lt hkd)]
      exact this (d - k) (by omega) (by omega) (by omega)
    have hd0 : 0 < d := by omega
    let Sl : ℕ → Finset (Equiv.Perm (Fin d)) := fun ℓ ↦
      Finset.filter (fun σ : Equiv.Perm (Fin d) ↦ Function.minimalPeriod σ ⟨0, hd0⟩ = ℓ)
        (permInvariantSubsetSet d k)
    have hle : ∀ ℓ ∈ Finset.Icc 1 d, (Sl ℓ).card ≤ (d - 1).factorial := fun ℓ hℓ ↦
      (Finset.card_le_card fun σ hσ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩).trans
        (firstCycle_slice_cards hd0 (Finset.mem_Icc.mp hℓ).1 (Finset.mem_Icc.mp hℓ).2).1.le
    have hzero : ∀ ℓ ∈ Finset.Icc 1 d, d - k < ℓ → (Sl ℓ).card = 0 := fun ℓ _ hgt ↦ by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro σ hσ; rcases Finset.mem_filter.mp hσ with ⟨hCk, hmp⟩
      rcases (Finset.mem_filter.mp hCk).2 with ⟨A, hAc, hAi⟩
      have horb := orbit_subset_or_disjoint hd0 hmp hAi
      by_cases h0 : ⟨0, hd0⟩ ∈ A; · have := horb.1 h0; omega
      · have := (horb.2 h0).2; omega
    have hmid : ∀ ℓ ∈ Finset.Ioo k (d - k), 3 * (Sl ℓ).card ≤ 2 * (d - 1).factorial := fun ℓ hℓ ↦ by
      rcases Finset.mem_Ioo.mp hℓ with ⟨hkℓ, hℓdk⟩
      have heq := (firstCycle_slice_cards hd0 (by omega : 1 ≤ ℓ) (by omega : ℓ ≤ d)).2 k hkℓ hℓdk
      have hih := ih (d - ℓ) (by omega) k (by omega) hk1 (by omega)
      have hmul : 3 * (Sl ℓ).card * (d - ℓ).factorial ≤ 2 * (d - 1).factorial * (d - ℓ).factorial :=
        calc 3 * (Sl ℓ).card * (d - ℓ).factorial
            = (d - 1).factorial * (3 * (permInvariantSubsetSet (d - ℓ) k).card) := by
              rw [mul_assoc, heq]; ring
          _ ≤ (d - 1).factorial * (2 * (d - ℓ).factorial) := Nat.mul_le_mul_left _ hih
          _ = 2 * (d - 1).factorial * (d - ℓ).factorial := by ring
      exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos _)
    let f : ℕ → ℕ := fun ℓ ↦ (if ℓ ≤ k then 3 else 0) +
      (if k < ℓ ∧ ℓ < d - k then 2 else 0) + (if k < ℓ ∧ ℓ = d - k then 3 else 0)
    have hpt : ∀ ℓ ∈ Finset.Icc 1 d, 3 * (Sl ℓ).card ≤ f ℓ * (d - 1).factorial := fun ℓ hℓ ↦ by
      by_cases h1 : ℓ ≤ k
      · rw [show f ℓ = 3 by dsimp [f]; split_ifs <;> omega]; exact Nat.mul_le_mul_left 3 (hle ℓ hℓ)
      · by_cases h2 : ℓ < d - k
        · rw [show f ℓ = 2 by dsimp [f]; split_ifs <;> omega]
          exact hmid ℓ (Finset.mem_Ioo.mpr ⟨by omega, h2⟩)
        · by_cases h3 : ℓ = d - k
          · rw [show f ℓ = 3 by dsimp [f]; split_ifs <;> omega]
            exact Nat.mul_le_mul_left 3 (hle ℓ hℓ)
          · simp [f, hzero ℓ hℓ (by omega)]
    have hfsum : ∑ ℓ ∈ Finset.Icc 1 d, f ℓ ≤ 2 * d := by
      simp only [f, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have h1 : ((Finset.Icc 1 d).filter (· ≤ k)).card = k := by
        rw [show (Finset.Icc 1 d).filter (· ≤ k) = Finset.Icc 1 k by
          ext ℓ; simp only [Finset.mem_filter, Finset.mem_Icc]; omega, Nat.card_Icc]; omega
      have h2 : ((Finset.Icc 1 d).filter fun ℓ ↦ k < ℓ ∧ ℓ < d - k).card = d - 2 * k - 1 := by
        rw [show (Finset.Icc 1 d).filter (fun ℓ ↦ k < ℓ ∧ ℓ < d - k) =
          Finset.Icc (k + 1) (d - k - 1) by
          ext ℓ; simp only [Finset.mem_filter, Finset.mem_Icc]; omega, Nat.card_Icc]; omega
      have h3 : ((Finset.Icc 1 d).filter fun ℓ ↦ k < ℓ ∧ ℓ = d - k).card ≤
          if 2 * k < d then 1 else 0 := by
        split_ifs with hlt
        · exact (Finset.card_le_card (t := {d - k}) fun ℓ hℓ ↦
            Finset.mem_singleton.mpr (Finset.mem_filter.mp hℓ).2.2).trans (by simp)
        · exact (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun ℓ _ ↦ by
            simp only [not_and]; omega)).le
      rw [h1, h2]; split_ifs at h3 <;> omega
    have hfac_d : d.factorial = d * (d - 1).factorial := by
      cases d with | zero => omega | succ m => exact Nat.factorial_succ m
    rw [Finset.card_eq_sum_card_fiberwise
      fun σ _ ↦ Finset.mem_Icc.mpr (minimalPeriod_pos_and_le hd0 σ), Finset.mul_sum]
    calc ∑ ℓ ∈ Finset.Icc 1 d, 3 * (Sl ℓ).card
        ≤ ∑ ℓ ∈ Finset.Icc 1 d, f ℓ * (d - 1).factorial := Finset.sum_le_sum hpt
      _ = (∑ ℓ ∈ Finset.Icc 1 d, f ℓ) * (d - 1).factorial := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * d) * (d - 1).factorial := Nat.mul_le_mul_right _ hfsum
      _ = 2 * d.factorial := by rw [hfac_d]; ring

/-- Rational density form: `|C_k(d)| / d! ≤ 2 / 3` for all `d ≥ 2` and `1 ≤ k < d`. -/
theorem permInvariantSubset_density_le_two_thirds {d k : ℕ} (hd : 2 ≤ d) (hk1 : 1 ≤ k)
    (hkd : k < d) : ((permInvariantSubsetSet d k).card : ℚ) / (d.factorial : ℚ) ≤ 2 / 3 := by
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos d) (by norm_num : (0 : ℚ) < 3)]
  have hnat : (3 * (permInvariantSubsetSet d k).card : ℚ) ≤ (2 * d.factorial : ℚ) := by
    exact_mod_cast card_permInvariantSubsetSet_le d k hd hk1 hkd
  linarith

/-- The set `C_s(d) ⊆ S_d` of permutations preserving a block decomposition of type `s`. -/
@[expose] noncomputable def permInvariantPartitionSet (d : ℕ) (s : Nat.Partition d) :
    Finset (Equiv.Perm (Fin d)) :=
  let P : Equiv.Perm (Fin d) → Prop := fun σ ↦
    ∃ B : List (Finset (Fin d)), B.Pairwise Disjoint ∧ (∀ x : Fin d, ∃ A ∈ B, x ∈ A) ∧
      (∀ A ∈ B, ∀ x ∈ A, σ x ∈ A) ∧ (B.map Finset.card : Multiset ℕ) = s.parts
  let _ := Classical.decPred P; Finset.univ.filter P

/-- Sharp invariant-subspace density bound: `|C_s(d)| / d! ≤ 2 / 3` for nontrivial `s`. -/
theorem permInvariantPartition_density_le_two_thirds {d : ℕ} (s : Nat.Partition d)
    (hs : 2 ≤ s.parts.card) :
    ((permInvariantPartitionSet d s).card : ℚ) / (d.factorial : ℚ) ≤ 2 / 3 := by
  classical
  rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < s.parts.card))
    with ⟨k, hk⟩
  have hk1 : 1 ≤ k := s.parts_pos hk
  have hrest_pos : 1 ≤ (s.parts.erase k).sum := by
    rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by
      rw [Multiset.card_erase_of_mem hk, Nat.pred_eq_sub_one]; omega)) with ⟨m, hm⟩
    exact Nat.lt_of_lt_of_le (s.parts_pos (Multiset.mem_of_mem_erase hm))
      (Multiset.le_sum_of_mem hm)
  have hsum : k + (s.parts.erase k).sum = d := by
    rw [← Multiset.sum_cons, Multiset.cons_erase hk, s.parts_sum]
  have hsub : permInvariantPartitionSet d s ⊆ permInvariantSubsetSet d k := fun σ hσ ↦ by
    unfold permInvariantPartitionSet at hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨B, _, _, hBinv, hBcard⟩
    rcases List.mem_map.mp (Multiset.mem_coe.mp (hBcard ▸ hk)) with ⟨A, hAB, hAcard⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hAcard, hBinv A hAB⟩
  exact (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
    (by exact_mod_cast (Nat.factorial_pos d).le)).trans
    (permInvariantSubset_density_le_two_thirds (by omega) hk1 (by omega))
end SymmetricInvariantSubspaceDensity

/-! ### Ground witnesses, unconditional `GL_2(𝔽_2)` model, and drop-one sharpness counterexamples -/
section GroundWitnessesAndSharpness
/-- The Coxeter maximal torus `T_e ≤ GL_2(𝔽_2)` of order `3 = 2^2 - 1`. -/
@[expose] def gl2F2CoxeterTorus : Subgroup (GL (Fin 2) (ZMod 2)) :=
  Subgroup.zpowers ⟨!![0, 1; 1, 1], !![1, 1; 1, 0], by decide, by decide⟩

/-- Explicit Green function on `GL_2(𝔽_2)` for `gl2F2CoxeterTorus`. -/
@[expose] noncomputable def gl2F2GreenFn (H _T' : Subgroup (GL (Fin 2) (ZMod 2)))
    (u : GL (Fin 2) (ZMod 2)) : ℂ :=
  let _ := Classical.propDecidable (H = ⊤); if H = ⊤ then if u = 1 then -1 else 1 else 1

private def gl2C : GL (Fin 2) (ZMod 2) := ⟨!![0, 1; 1, 1], !![1, 1; 1, 0], by decide, by decide⟩

private def gl2W : GL (Fin 2) (ZMod 2) := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩

private lemma gl2F2_exhaust (g : GL (Fin 2) (ZMod 2)) :
    g = 1 ∨ g = gl2C ∨ g = gl2C ^ 2 ∨ g = gl2W ∨ g = gl2C * gl2W ∨ g = gl2C ^ 2 * gl2W := by
  have hd : g.1.det = 1 := (by decide : ∀ a b : ZMod 2, a * b = 1 → a = 1) _ _
    (by have h := congrArg Matrix.det g.val_inv; rwa [Matrix.det_mul, Matrix.det_one] at h)
  have hM : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), M.det = 1 → M = 1 ∨ M = gl2C.1 ∨
      M = (gl2C ^ 2).1 ∨ M = gl2W.1 ∨ M = (gl2C * gl2W).1 ∨ M = (gl2C ^ 2 * gl2W).1 := by decide
  simp only [Units.ext_iff]; exact hM g.1 hd

private lemma mem_gl2F2CoxeterTorus_iff (g : GL (Fin 2) (ZMod 2)) :
    g ∈ gl2F2CoxeterTorus ↔ g = 1 ∨ g = gl2C ∨ g = gl2C ^ 2 := by
  refine ⟨fun hg ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;>
    [exact gl2F2CoxeterTorus.one_mem; exact Subgroup.mem_zpowers gl2C;
     exact gl2F2CoxeterTorus.pow_mem (Subgroup.mem_zpowers gl2C) 2]⟩
  rcases Subgroup.mem_zpowers_iff.mp hg with ⟨m, rfl⟩
  have h3 : (gl2C ^ m) ^ 3 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      show gl2C ^ 3 = 1 by decide, one_zpow]
  rcases gl2F2_exhaust (gl2C ^ m) with h | h | h | h | h | h <;>
    try (rw [h] at h3; exact absurd h3 (by decide))
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]

private lemma gl2F2CoxeterTorus_normal (z : GL (Fin 2) (ZMod 2)) :
    gl2F2CoxeterTorus.map (MulAut.conj z).toMonoidHom = gl2F2CoxeterTorus ∧
    z ∈ dlTorusTransporter gl2F2CoxeterTorus gl2F2CoxeterTorus := by
  have htr : z ∈ dlTorusTransporter gl2F2CoxeterTorus gl2F2CoxeterTorus := fun g ↦ by
    rw [mem_gl2F2CoxeterTorus_iff, mem_gl2F2CoxeterTorus_iff]
    rcases gl2F2_exhaust z with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases gl2F2_exhaust g with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨?_, htr⟩; ext w; rw [mem_conj_subgroup_iff]
  exact ⟨fun h ↦ by simpa [show z * (z⁻¹ * w * z) * z⁻¹ = w by group] using (htr _).mp h,
    fun h ↦ (htr _).mpr (by simpa [show z * (z⁻¹ * w * z) * z⁻¹ = w by group] using h)⟩

private lemma card_gl2F2 : Fintype.card (GL (Fin 2) (ZMod 2)) = 6 := by
  rw [← Finset.card_univ, show (Finset.univ : Finset (GL (Fin 2) (ZMod 2))) =
    {1, gl2C, gl2C ^ 2, gl2W, gl2C * gl2W, gl2C ^ 2 * gl2W} by
    ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact gl2F2_exhaust g]; decide

private lemma card_gl2F2CoxeterTorus : Nat.card gl2F2CoxeterTorus = 3 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype {1, gl2C, gl2C ^ 2}
    (fun g ↦ by simp [mem_gl2F2CoxeterTorus_iff])]; decide

private lemma gl2F2CoxeterTorus_ne_top : gl2F2CoxeterTorus ≠ ⊤ := fun htop ↦ by
  have h1 : Nat.card gl2F2CoxeterTorus = 6 := by
    rw [htop, Subgroup.card_top, Nat.card_eq_fintype_card, card_gl2F2]
  have h2 := card_gl2F2CoxeterTorus; omega

private lemma isPRegularElem_gl2F2CoxeterTorus :
    ∀ t ∈ gl2F2CoxeterTorus, IsPRegularElem 2 t := fun t ht h2 ↦ by
  have h3 : t ^ 3 = 1 := by
    rcases (mem_gl2F2CoxeterTorus_iff t).mp ht with rfl | rfl | rfl <;> decide
  have := h2.trans (orderOf_dvd_of_pow_eq_one h3); omega

/-- Unconditional Green-function orthogonality for `gl2F2GreenFn` on `gl2F2CoxeterTorus`. -/
theorem isGreenFnOrthogonal_gl2F2 :
    IsGreenFnOrthogonal 2 gl2F2GreenFn gl2F2CoxeterTorus gl2F2CoxeterTorus := by
  classical
  have h2U : ∀ u : GL (Fin 2) (ZMod 2), IsPUnipotentElem 2 u ↔ u ^ 2 = 1 := fun u ↦ by
    refine ⟨fun hu ↦ ?_, fun h2 ↦ by
      obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (orderOf_dvd_of_pow_eq_one (by simpa using h2 : u ^ 2 ^ 1 = 1))
      change ordCompl[2] (orderOf u) = 1; rw [hr, Nat.ordCompl_self_pow Nat.prime_two]⟩
    have hno : ∀ v ∈ gl2F2CoxeterTorus, v ≠ 1 → ¬ IsPUnipotentElem 2 v := fun v hv h1 hU ↦ by
      have h1' := Nat.ordProj_mul_ordCompl_eq_self (orderOf v) 2
      rw [hU, mul_one, Nat.factorization_eq_zero_of_not_dvd
        (isPRegularElem_gl2F2CoxeterTorus v hv), pow_zero] at h1'
      exact h1 (orderOf_eq_one_iff.mp h1'.symm)
    rcases gl2F2_exhaust u with rfl | rfl | rfl | rfl | rfl | rfl <;>
      [decide; exact absurd hu (hno _ ((mem_gl2F2CoxeterTorus_iff _).mpr (by decide)) (by decide));
       exact absurd hu (hno _ ((mem_gl2F2CoxeterTorus_iff _).mpr (by decide)) (by decide));
       decide; decide; decide]
  intro s x y _ hxs _; dsimp only
  rw [(gl2F2CoxeterTorus_normal x).1, (gl2F2CoxeterTorus_normal y).1, card_gl2F2CoxeterTorus]
  set H := Subgroup.centralizer ({s} : Set (GL (Fin 2) (ZMod 2)))
  rw [show Nat.card ↥((H : Set _) ∩ dlTorusTransporter gl2F2CoxeterTorus gl2F2CoxeterTorus) =
    Nat.card H by rw [Set.inter_eq_left.mpr fun g _ ↦ (gl2F2CoxeterTorus_normal g).2]; rfl]
  have hs_mem : s ∈ gl2F2CoxeterTorus := by
    have : s ∈ gl2F2CoxeterTorus.map (MulAut.conj x).toMonoidHom :=
      ⟨x⁻¹ * s * x, hxs, by change x * (x⁻¹ * s * x) * x⁻¹ = s; group⟩
    rwa [(gl2F2CoxeterTorus_normal x).1] at this
  by_cases hs1 : s = 1
  · have hHtop : H = ⊤ := by ext z; simp [H, hs1, Subgroup.mem_centralizer_iff]
    have hunip : (Finset.univ.filter fun u : GL (Fin 2) (ZMod 2) ↦ u ∈ H ∧ IsPUnipotentElem 2 u) =
        {1, gl2W, gl2C * gl2W, gl2C ^ 2 * gl2W} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hHtop, Subgroup.mem_top,
        h2U, Finset.mem_insert, Finset.mem_singleton]
      rcases gl2F2_exhaust u with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [show Nat.card H = 6 by rw [hHtop, Subgroup.card_top, Nat.card_eq_fintype_card, card_gl2F2]]
    refine (Finset.sum_congr (s₂ := {1, gl2W, gl2C * gl2W, gl2C ^ 2 * gl2W}) (by convert hunip)
      fun u _ ↦ show starRingEnd ℂ (gl2F2GreenFn H _ u) * gl2F2GreenFn H _ u = 1 by
        rw [hHtop]; unfold gl2F2GreenFn; by_cases hu : u = 1 <;> simp [hu]).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one,
      show ({1, gl2W, gl2C * gl2W, gl2C ^ 2 * gl2W} : Finset _).card = 4 by decide]; norm_num
  · have hH_eq : H = gl2F2CoxeterTorus := by
      have hs_c := ((mem_gl2F2CoxeterTorus_iff s).mp hs_mem).resolve_left hs1
      ext w; simp only [H, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq,
        mem_gl2F2CoxeterTorus_iff]
      rcases hs_c with rfl | rfl <;>
        rcases gl2F2_exhaust w with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hunip1 : (Finset.univ.filter fun u : GL (Fin 2) (ZMod 2) ↦
        u ∈ H ∧ IsPUnipotentElem 2 u) = {1} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hH_eq,
        mem_gl2F2CoxeterTorus_iff, h2U, Finset.mem_singleton]
      rcases gl2F2_exhaust u with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine (Finset.sum_congr (s₂ := {1}) (by convert hunip1) fun _ _ ↦ rfl).trans ?_
    rw [Finset.sum_singleton, hH_eq, card_gl2F2CoxeterTorus]; unfold gl2F2GreenFn
    simp [gl2F2CoxeterTorus_ne_top]

/-- Unconditional verification of Deligne--Lusztig orthogonality on `GL_2(𝔽_2)`. -/
theorem gl2F2_greenRegularCharacters_orthogonality (θ₁ θ₂ : gl2F2CoxeterTorus →* ℂˣ) :
    dlClassInnerProd (deligneLusztigChar 2 gl2F2GreenFn gl2F2CoxeterTorus θ₁)
      (deligneLusztigChar 2 gl2F2GreenFn gl2F2CoxeterTorus θ₂) =
      (Nat.card (dlCharTransporter gl2F2CoxeterTorus θ₁ gl2F2CoxeterTorus θ₂) : ℂ) / 3 := by
  have h := greenRegularCharacters_orthogonality Nat.prime_two gl2F2GreenFn gl2F2CoxeterTorus
    gl2F2CoxeterTorus isPRegularElem_gl2F2CoxeterTorus isGreenFnOrthogonal_gl2F2 θ₁ θ₂
  rw [h, card_gl2F2CoxeterTorus]; norm_num

/-- Zero-binder ground witness: orders of `GL_2(𝔽_2)`, `GL_3(𝔽_2)`, `GL_2(𝔽_3)` and degrees. -/
theorem gdl_groundWitness_order_and_cuspidal_deg :
    Nat.card (GL (Fin 2) (ZMod 2)) = 6 ∧ Nat.card (GL (Fin 3) (ZMod 2)) = 168 ∧
    Nat.card (GL (Fin 2) (ZMod 3)) = 48 ∧ (greenCuspidalDegPoly 1 3).eval 2 = 3 ∧
    (greenCuspidalDegPoly (-1) 3).eval 2 = 9 ∧ (greenCuspidalDegPoly 1 3).eval 3 = 16 ∧
    (greenCuspidalDegPoly (-1) 3).eval 3 = 32 := by
  have hgl : ∀ (q n m : ℕ) [Fact q.Prime], (glUnitaryOrderPoly 1 n).eval (q : ℤ) = (m : ℤ) →
      Nat.card (GL (Fin n) (ZMod q)) = m := fun q n m _ hm ↦ by
    have h := card_generalLinearGroup_eq_orderPoly (ZMod q) n; rw [ZMod.card, hm] at h
    exact_mod_cast h
  refine ⟨hgl 2 2 6 ?_, hgl 2 3 168 ?_, hgl 3 2 48 ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [glUnitaryOrderPoly, greenCuspidalDegPoly, Finset.prod_Icc_succ_top]

/-- Zero-binder ground witness: exact `C_k(d)` counts and sharp `2/3` at `(3, 1)` & `(2, 1) ⊢ 3`. -/
theorem gdl_groundWitness_symInvariantSubspace_sharp :
    (permInvariantSubsetSet 2 1).card = 1 ∧ (permInvariantSubsetSet 3 1).card = 4 ∧
    ((permInvariantSubsetSet 3 1).card : ℚ) / (Nat.factorial 3 : ℚ) = 2 / 3 ∧
    (permInvariantSubsetSet 4 2).card = 10 ∧
    ((permInvariantPartitionSet 3 ⟨{2, 1}, by simp, by simp⟩).card : ℚ) /
      (Nat.factorial 3 : ℚ) = 2 / 3 := by
  have h31 : (permInvariantSubsetSet 3 1).card = 4 := by decide
  have heq : permInvariantPartitionSet 3 ⟨{2, 1}, by simp, by simp⟩ =
      permInvariantSubsetSet 3 1 := by
    ext σ; simp only [permInvariantPartitionSet, permInvariantSubsetSet, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨B, _, _, hBinv, hBcard⟩ ↦ ?_, fun ⟨A, hA1, hAinv⟩ ↦ ?_⟩
    · have h1m : (1 : ℕ) ∈ ({2, 1} : Multiset ℕ) := by simp
      rcases List.mem_map.mp (Multiset.mem_coe.mp (hBcard ▸ h1m)) with ⟨A, hAB, hA1⟩
      exact ⟨A, hA1, hBinv A hAB⟩
    · refine ⟨[Aᶜ, A], by simp [disjoint_compl_left],
        fun x ↦ by by_cases hx : x ∈ A <;> [exact ⟨A, by simp, hx⟩; exact ⟨Aᶜ, by simp, by simpa⟩],
        fun B hB x hx ↦ ?_, by simp [Finset.card_compl, hA1]; rfl⟩
      rcases List.mem_cons.mp hB with rfl | hB'
      · exact Finset.mem_compl.mpr fun hm ↦
          Finset.mem_compl.mp hx ((perm_inv_mem_iff hAinv x).mp hm)
      · rw [List.mem_singleton.mp hB'] at hx ⊢; exact hAinv x hx
  exact ⟨by decide, h31, by rw [h31]; norm_num [Nat.factorial], by decide,
    by rw [heq, h31]; norm_num [Nat.factorial]⟩

/-- Drop-one counterexample: trivial partition `indiscrete d` (`d ≥ 1`) has density `1 > 2/3`. -/
theorem gdl_dropOne_trivialPartition_density_gt_two_thirds {d : ℕ} (hd : 1 ≤ d) : (2 : ℚ) / 3 <
    ((permInvariantPartitionSet d (Nat.Partition.indiscrete d)).card : ℚ) / (d.factorial : ℚ) := by
  have hall : permInvariantPartitionSet d (Nat.Partition.indiscrete d) = Finset.univ := by
    ext σ; simp only [permInvariantPartitionSet, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    refine ⟨[Finset.univ], List.pairwise_singleton _ _, fun _ ↦ ⟨Finset.univ, by simp⟩,
      fun A hA _ _ ↦ by rw [List.mem_singleton.mp hA]; exact Finset.mem_univ _, ?_⟩
    simp [Nat.Partition.indiscrete, Nat.Partition.ofSums, Multiset.filter_singleton,
      show d ≠ 0 by omega]
  rw [hall, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    div_self (by exact_mod_cast (Nat.factorial_pos d).ne')]; norm_num

/-- Drop-one counterexample: `θ = 1` on `gl2F2CoxeterTorus` fails general position, norm `2 ≠ 1`. -/
theorem gdl_dropOne_nonRegularChar_norm_sq_ne_one :
    ¬ IsDLGeneralPosition gl2F2CoxeterTorus 1 ∧
    dlClassInnerProd (deligneLusztigChar 2 gl2F2GreenFn gl2F2CoxeterTorus 1)
      (deligneLusztigChar 2 gl2F2GreenFn gl2F2CoxeterTorus 1) = 2 := by
  have hct : dlCharTransporter gl2F2CoxeterTorus 1 gl2F2CoxeterTorus 1 = Set.univ := by
    ext g; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(gl2F2CoxeterTorus_normal g).2, fun _ ↦ rfl⟩⟩
  refine ⟨fun hgp ↦ absurd ((mem_gl2F2CoxeterTorus_iff gl2W).mp (hgp gl2W (by rw [hct]; trivial)))
    (by decide), ?_⟩
  rw [gl2F2_greenRegularCharacters_orthogonality 1 1, hct,
    show Nat.card (Set.univ : Set (GL (Fin 2) (ZMod 2))) = 6 by
      rw [← card_filter_mem_eq_natCard]; simp [card_gl2F2]]; norm_num

/-- Drop-one counterexample for `deligneLusztigChar_regularSemisimple`: at `1 ∈ GL_2(𝔽_2)`, `hss`
and `hQtt` hold, `hreg` fails, and `R_{T_e, 1}(1) = -1 ≠ 2` (the Weyl-group sum). -/
theorem gdl_dropOne_nonRegularElem_trace_ne_weylSum :
    IsPRegularElem 2 (1 : GL (Fin 2) (ZMod 2)) ∧
    (∀ x : GL (Fin 2) (ZMod 2),
      gl2F2GreenFn (gl2F2CoxeterTorus.map (MulAut.conj x).toMonoidHom)
        (gl2F2CoxeterTorus.map (MulAut.conj x).toMonoidHom) 1 = 1) ∧
    (¬ ∀ x : GL (Fin 2) (ZMod 2),
      x⁻¹ * (1 : GL (Fin 2) (ZMod 2)) * x ∈ gl2F2CoxeterTorus →
        Subgroup.centralizer ({x⁻¹ * (1 : GL (Fin 2) (ZMod 2)) * x} : Set _) =
          gl2F2CoxeterTorus) ∧
    deligneLusztigChar 2 gl2F2GreenFn gl2F2CoxeterTorus 1 1 = -1 ∧
    deligneLusztigChar 2 gl2F2GreenFn gl2F2CoxeterTorus 1 1 ≠
      (let _ := Classical.decPred (· ∈ dlTorusTransporter gl2F2CoxeterTorus gl2F2CoxeterTorus)
       (Nat.card gl2F2CoxeterTorus : ℂ)⁻¹ * ∑ n : GL (Fin 2) (ZMod 2),
         if hn : n ∈ dlTorusTransporter gl2F2CoxeterTorus gl2F2CoxeterTorus then
           ((1 : gl2F2CoxeterTorus →* ℂˣ) ⟨n⁻¹ * (1 : gl2F2CoxeterTorus).1 * n,
             (hn _).mpr (by simp)⟩ : ℂ) else 0) := by
  classical
  have hval : deligneLusztigChar 2 gl2F2GreenFn gl2F2CoxeterTorus 1 1 = -1 := by
    rw [deligneLusztigChar_one 2 gl2F2GreenFn gl2F2CoxeterTorus (fun _ ↦ rfl) 1]
    unfold gl2F2GreenFn; simp
  refine ⟨by unfold IsPRegularElem; simp, fun x ↦ by
      rw [(gl2F2CoxeterTorus_normal x).1]; unfold gl2F2GreenFn; simp [gl2F2CoxeterTorus_ne_top],
    fun hreg ↦ gl2F2CoxeterTorus_ne_top <| by
      have h1 := hreg 1 (by simp); simp only [inv_one, one_mul] at h1
      rw [← h1]; ext z; simp [Subgroup.mem_centralizer_iff], hval, ?_⟩
  dsimp only; rw [hval, card_gl2F2CoxeterTorus,
    Finset.sum_congr rfl fun n _ ↦ show (if hn : n ∈ dlTorusTransporter gl2F2CoxeterTorus
      gl2F2CoxeterTorus then ((1 : gl2F2CoxeterTorus →* ℂˣ) _ : ℂ) else 0) = 1 by
      simp [(gl2F2CoxeterTorus_normal n).2],
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_gl2F2]; norm_num

/-- Drop-one counterexample: at `q = 1`, `(greenCuspidalDegPoly 1 2).eval 1 = 0`. -/
theorem gdl_dropOne_degPoly_not_pos_at_one : ¬ (0 < (greenCuspidalDegPoly 1 2).eval 1) := by
  unfold greenCuspidalDegPoly; simp
end GroundWitnessesAndSharpness
end PaperLib.RepresentationTheory.SemisimpleLocal
