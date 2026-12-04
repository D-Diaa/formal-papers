module

public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.HermitianSiegelSeries
public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.SiegelPolyCombinatorics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Primitive Representation Decomposition for Local Hermitian Siegel Series

This module proves the exact primitive representation decomposition for local Hermitian
representation densities over an unramified quadratic étale algebra $E/F$ (both split and inert
cases, all residue characteristics, and all ranks $0 \le n \le k$), bridging representation
densities to the canonical Shimura--Ikeda local Hermitian Siegel polynomial.

## Main Results

* `UnitarySiegel.exists_prim_mul_factor`: Primitive-right-divisor factorization $X = Y G$ over
  $\mathcal{O}_E$ with left-invertible $Y$ for every $k \times n$ matrix ($n \le k$).
* `UnitarySiegel.smith_square_OE`: Diagonal Smith normal form $P G Q = \mathrm{diag}(d)$ over
  $\mathcal{O}_E$ (both split and inert cases).
* `UnitarySiegel.card_ker_mul_right_mat_quotOE` and `UnitarySiegel.card_ker_conj_hermQuot`:
  Exact kernel cardinalities for right matrix multiplication and Hermitian congruence on
  $\mathcal{O}_{E, e}$.
* `UnitarySiegel.exists_leftInv_of_isPrimitiveMat`: Hensel-type lifting of a modulo-$\varpi$ left
  inverse for a primitive matrix over $\mathcal{O}_{E, e}$.
* `UnitarySiegel.repDensity_eq_siegelPoly_eval`: Exact primitive representation decomposition
  relating local representation densities $\alpha_e(I_k, B)$ to
  $(E_n \cdot F_B)((\epsilon q^{-1})^k)$ for all $k \ge n$ and $e \ge 2 v(\det B) + 1$.

All theorems are proved under standard Lean axioms.
-/

public section

namespace UnitarySiegel

open scoped Matrix BigOperators

section SmithAndKernels

variable {O F O_E E : Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F]
  [CommRing O_E] [StarRing O_E] [Algebra O O_E]
  [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
  [IsScalarTower O O_E E] [IsScalarTower O F E]

/-! ### Section 1: Rectangular Smith Normal Form and Quotient Kernel Counts -/

private def permGL {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) : GL (Fin n) R where
  val := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  inv := Matrix.of fun i j ↦ if σ i = j then 1 else 0
  val_inv := Matrix.ext fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases hij : i = j <;> simp [hij]
    · intro k _ hk; have : i ≠ σ k := fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  inv_val := Matrix.ext fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j <;> simp [hij]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem permGL_inv_mul {R : Type*} [CommRing R] {k n : ℕ} (σ : Equiv.Perm (Fin k))
    (A : Matrix (Fin k) (Fin n) R) (i : Fin k) (j : Fin n) :
    ((permGL σ (R := R)).inv * A) i j = A (σ i) j := by
  simp only [permGL, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro l _ hl; simp [Ne.symm hl]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem mul_permGL_val {R : Type*} [CommRing R] {k n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin k) (Fin n) R) (i : Fin k) (j : Fin n) :
    (A * (permGL σ (R := R)).val) i j = A i (σ j) := by
  simp only [permGL, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro l _ hl; simp [hl]
  · intro h; exact absurd (Finset.mem_univ _) h

private def blockGL {R : Type*} [CommRing R] {m : ℕ} (g : GL (Fin m) R) :
    GL (Fin (m + 1)) R where
  val := Matrix.of fun i j ↦ Fin.cases
    (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ g.val i' j') j) i
  inv := Matrix.of fun i j ↦ Fin.cases
    (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ g.inv i' j') j) i
  val_inv := Matrix.ext fun i j ↦ by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_succ,
        Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, Fin.succ_inj]
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun g.val_inv i') j'
  inv_val := Matrix.ext fun i j ↦ by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_succ,
        Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, Fin.succ_inj]
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun g.inv_val i') j'

private def clearRow0GL {R : Type*} [CommRing R] {m : ℕ} (q : Fin m → R) :
    GL (Fin (m + 1)) R where
  val := Matrix.of fun i j ↦
    (if i = j then 1 else 0) + Fin.cases (Fin.cases 0 (fun j' ↦ -q j') j) (fun _ ↦ 0) i
  inv := Matrix.of fun i j ↦
    (if i = j then 1 else 0) + Fin.cases (Fin.cases 0 (fun j' ↦ q j') j) (fun _ ↦ 0) i
  val_inv := Matrix.ext fun i j ↦ by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm]
  inv_val := Matrix.ext fun i j ↦ by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm]

private def clearCol0GL {R : Type*} [CommRing R] {m : ℕ} (p : Fin m → R) :
    GL (Fin (m + 1)) R where
  val := Matrix.of fun i j ↦
    (if i = j then 1 else 0) + Fin.cases 0 (fun i' ↦ Fin.cases (-p i') (fun _ ↦ 0) j) i
  inv := Matrix.of fun i j ↦
    (if i = j then 1 else 0) + Fin.cases 0 (fun i' ↦ Fin.cases (p i') (fun _ ↦ 0) j) i
  val_inv := Matrix.ext fun i j ↦ by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm]
  inv_val := Matrix.ext fun i j ↦ by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm]

private def swapFstHom {R : Type*} [CommRing R] : SwapProd R →+* R where
  toFun x := x.fst
  map_one' := SwapProd.fst_one
  map_mul' := SwapProd.fst_mul
  map_zero' := SwapProd.fst_zero
  map_add' := SwapProd.fst_add

private def swapSndHom {R : Type*} [CommRing R] : SwapProd R →+* R where
  toFun x := x.snd
  map_one' := SwapProd.snd_one
  map_mul' := SwapProd.snd_mul
  map_zero' := SwapProd.snd_zero
  map_add' := SwapProd.snd_add

private theorem smith_rect_dvr {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    ∀ {n k : ℕ}, n ≤ k → ∀ (X : Matrix (Fin k) (Fin n) R),
      ∃ (P : GL (Fin k) R) (Q : GL (Fin n) R) (d : Fin n → R),
        P.val * X * Q.val =
          Matrix.of fun (i : Fin k) (j : Fin n) ↦ if (i : ℕ) = (j : ℕ) then d j else 0
  | 0, _, _, _ => ⟨1, 1, Fin.elim0, Matrix.ext fun _ j ↦ Fin.elim0 j⟩
  | n + 1, 0, hnk, _ => absurd hnk (by omega)
  | n + 1, k + 1, hnk, X => by
    classical
    by_cases hX0 : X = 0
    · refine ⟨1, 1, 0, ?_⟩; subst hX0; ext i j; simp
    · have hne : (Finset.univ : Finset (Fin (k + 1) × Fin (n + 1))).Nonempty :=
        ⟨(0, 0), Finset.mem_univ _⟩
      obtain ⟨⟨i₀, j₀⟩, _, hmin⟩ :=
        Finset.exists_min_image Finset.univ
          (fun p : Fin (k + 1) × Fin (n + 1) ↦ IsDiscreteValuationRing.addVal R (X p.1 p.2)) hne
      let P₀ : GL (Fin (k + 1)) R := (permGL (Equiv.swap 0 i₀))⁻¹
      let Q₀ : GL (Fin (n + 1)) R := permGL (Equiv.swap 0 j₀)
      let X₁ : Matrix (Fin (k + 1)) (Fin (n + 1)) R := P₀.val * X * Q₀.val
      have hX₁_eq : ∀ i j, X₁ i j = X (Equiv.swap 0 i₀ i) (Equiv.swap 0 j₀ j) := fun i j ↦ by
        change (((permGL (Equiv.swap 0 i₀) (R := R)).inv * X) *
          (permGL (Equiv.swap 0 j₀) (R := R)).val) i j = _
        rw [mul_permGL_val, permGL_inv_mul]
      have hdvd : ∀ i j, X₁ 0 0 ∣ X₁ i j := fun i j ↦ by
        rw [hX₁_eq, hX₁_eq, Equiv.swap_apply_left, Equiv.swap_apply_left]
        exact IsDiscreteValuationRing.addVal_le_iff_dvd.mp
          (hmin (Equiv.swap 0 i₀ i, Equiv.swap 0 j₀ j) (Finset.mem_univ _))
      choose p hp using fun i : Fin k ↦ hdvd i.succ 0
      choose q hq using fun j : Fin n ↦ hdvd 0 j.succ
      let P₁ : GL (Fin (k + 1)) R := clearCol0GL p
      let Q₁ : GL (Fin (n + 1)) R := clearRow0GL q
      let X₂ : Matrix (Fin (k + 1)) (Fin (n + 1)) R := P₁.val * X₁ * Q₁.val
      have hX₂_00 : X₂ 0 0 = X₁ 0 0 := by
        simp [X₂, P₁, Q₁, clearCol0GL, clearRow0GL, Matrix.mul_apply, Fin.sum_univ_succ]
      have hX₂_0s : ∀ j : Fin n, X₂ 0 j.succ = 0 := fun j ↦ by
        simp only [X₂, P₁, Q₁, clearCol0GL, clearRow0GL, Matrix.mul_apply, Matrix.of_apply,
          Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero _).symm,
          ↓reduceIte, add_zero, zero_add, one_mul, zero_mul, Finset.sum_const_zero, Fin.succ_inj,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
        rw [hq j]; ring
      have hX₂_s0 : ∀ i : Fin k, X₂ i.succ 0 = 0 := fun i ↦ by
        simp only [X₂, P₁, Q₁, clearCol0GL, clearRow0GL, Matrix.mul_apply, Matrix.of_apply,
          Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte,
          add_zero, zero_add, one_mul, zero_mul, Finset.sum_const_zero, Fin.succ_inj, ite_mul,
          mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
        rw [hp i]; ring
      let X₂' : Matrix (Fin k) (Fin n) R := Matrix.of fun i j ↦ X₂ i.succ j.succ
      obtain ⟨P₂, Q₂, d₂, hdiag⟩ := smith_rect_dvr (Nat.le_of_succ_le_succ hnk) X₂'
      refine ⟨blockGL P₂ * P₁ * P₀, Q₀ * Q₁ * blockGL Q₂, Fin.cases (X₁ 0 0) d₂, ?_⟩
      have hassoc : (blockGL P₂ * P₁ * P₀).val * X * (Q₀ * Q₁ * blockGL Q₂).val =
          (blockGL P₂).val * X₂ * (blockGL Q₂).val := by
        simp only [Units.val_mul, X₂, X₁, Matrix.mul_assoc]
      rw [hassoc]
      ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [blockGL, Matrix.mul_apply, Fin.sum_univ_succ, hX₂_00]
      · simp only [blockGL, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
          Fin.cases_zero, Fin.cases_succ, one_mul, zero_mul, mul_zero, add_zero,
          Finset.sum_const_zero, hX₂_0s, Fin.val_zero, Fin.val_succ, Nat.zero_ne_add_one,
          ↓reduceIte]
      · simp only [blockGL, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
          Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul, add_zero, zero_add, mul_one,
          Finset.sum_const_zero, hX₂_s0, Fin.val_zero, Fin.val_succ, Nat.add_one_ne_zero,
          ↓reduceIte]
      · have hij := congrFun (congrFun hdiag i') j'
        simp only [X₂', Matrix.mul_apply, Matrix.of_apply] at hij
        simp only [blockGL, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
          Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, zero_add, Fin.val_succ,
          Nat.add_right_cancel_iff]
        rw [← hij]

private theorem exists_prim_mul_factor_dvr {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {k n : ℕ} (hnk : n ≤ k) (X : Matrix (Fin k) (Fin n) R) :
    ∃ (Y : Matrix (Fin k) (Fin n) R) (L : Matrix (Fin n) (Fin k) R)
      (G : Matrix (Fin n) (Fin n) R), L * Y = 1 ∧ Y * G = X := by
  obtain ⟨P, Q, d, hdiag⟩ := smith_rect_dvr hnk X
  let Y : Matrix (Fin k) (Fin n) R := Matrix.of fun i j ↦ P.inv i (Fin.castLE hnk j)
  let L : Matrix (Fin n) (Fin k) R := Matrix.of fun i j ↦ P.val (Fin.castLE hnk i) j
  let G : Matrix (Fin n) (Fin n) R := Matrix.diagonal d * Q.inv
  refine ⟨Y, L, G, ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun P.val_inv (Fin.castLE hnk i)) (Fin.castLE hnk j)
    simpa [L, Y, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h
  · have hX : X = P.inv *
        (Matrix.of fun (i : Fin k) (j : Fin n) ↦ if (i : ℕ) = (j : ℕ) then d j else 0) *
        Q.inv := by
      rw [← hdiag, Matrix.mul_assoc, Matrix.mul_assoc, Q.val_inv, Matrix.mul_one,
        ← Matrix.mul_assoc, P.inv_val, Matrix.one_mul]
    rw [hX]
    ext i j
    simp only [Y, G, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply]
    calc ∑ r : Fin n, P.inv i (Fin.castLE hnk r) *
            ∑ l : Fin n, (if r = l then d r else 0) * Q.inv l j
        = ∑ r : Fin n, P.inv i (Fin.castLE hnk r) * (d r * Q.inv r j) := by
            refine Finset.sum_congr rfl fun r _ ↦ congrArg _ ?_
            rw [Finset.sum_eq_single r]
            · simp
            · intro b _ hb; simp [hb.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ r : Fin n,
            (∑ l : Fin k, P.inv i l * (if (l : ℕ) = (r : ℕ) then d r else 0)) * Q.inv r j := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_eq_single (Fin.castLE hnk r)]
            · simp [mul_assoc]
            · intro l _ hl
              have hne : (l : ℕ) ≠ (r : ℕ) := fun h ↦ hl (Fin.ext h)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h

/-- Every `k × n` matrix `X` over `O_E` with `n ≤ k` admits a primitive-right-divisor
factorization `X = Y * G` where `Y` has a left inverse `L * Y = 1`. -/
theorem exists_prim_mul_factor (U : UnramifiedQuadEtale O F O_E E) {k n : ℕ}
    (hnk : n ≤ k) (X : Matrix (Fin k) (Fin n) O_E) :
    ∃ (Y : Matrix (Fin k) (Fin n) O_E) (L : Matrix (Fin n) (Fin k) O_E)
      (G : Matrix (Fin n) (Fin n) O_E), L * Y = 1 ∧ Y * G = X := by
  rcases U.quadSign_eq with hsplit | hinert
  · obtain ⟨eO, _, _⟩ := U.split_compat hsplit
    let f₁ : O_E →+* O := swapFstHom.comp eO.toRingHom
    let f₂ : O_E →+* O := swapSndHom.comp eO.toRingHom
    obtain ⟨Y₁, L₁, G₁, hLY₁, hYG₁⟩ := exists_prim_mul_factor_dvr hnk (X.map f₁)
    obtain ⟨Y₂, L₂, G₂, hLY₂, hYG₂⟩ := exists_prim_mul_factor_dvr hnk (X.map f₂)
    have hf₁ : ∀ a b, f₁ (eO.symm ⟨a, b⟩) = a := fun a b ↦ by
      change (eO (eO.symm ⟨a, b⟩)).fst = a; rw [StarAlgEquiv.apply_symm_apply]
    have hf₂ : ∀ a b, f₂ (eO.symm ⟨a, b⟩) = b := fun a b ↦ by
      change (eO (eO.symm ⟨a, b⟩)).snd = b; rw [StarAlgEquiv.apply_symm_apply]
    refine ⟨Matrix.of fun i j ↦ eO.symm ⟨Y₁ i j, Y₂ i j⟩,
      Matrix.of fun i j ↦ eO.symm ⟨L₁ i j, L₂ i j⟩,
      Matrix.of fun i j ↦ eO.symm ⟨G₁ i j, G₂ i j⟩, ?_, ?_⟩
    · ext i j; apply eO.injective; apply SwapProd.ext
      · change f₁ _ = f₁ _
        simpa [Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul, hf₁, apply_ite] using
          congrFun (congrFun hLY₁ i) j
      · change f₂ _ = f₂ _
        simpa [Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul, hf₂, apply_ite] using
          congrFun (congrFun hLY₂ i) j
    · ext i j; apply eO.injective; apply SwapProd.ext
      · change f₁ _ = f₁ _
        simpa [Matrix.mul_apply, map_sum, map_mul, hf₁] using congrFun (congrFun hYG₁ i) j
      · change f₂ _ = f₂ _
        simpa [Matrix.mul_apply, map_sum, map_mul, hf₂] using congrFun (congrFun hYG₂ i) j
  · let _ : IsDomain O_E := U.inert_isDomain hinert
    let _ : IsDiscreteValuationRing O_E := U.inert_dvr hinert
    exact exists_prim_mul_factor_dvr hnk X

/-- Diagonal Smith normal form over `O_E`: every `n × n` matrix `G` over `O_E` satisfies
`P * G * Q = diag(d)` for invertible matrices `P, Q ∈ GL_n(O_E)` (in both split and inert cases). -/
theorem smith_square_OE (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (G : Matrix (Fin n) (Fin n) O_E) :
    ∃ (P Q : GL (Fin n) O_E) (d : Fin n → O_E), P.val * G * Q.val = Matrix.diagonal d := by
  rcases U.quadSign_eq with hsplit | hinert
  · obtain ⟨eO, _, _⟩ := U.split_compat hsplit
    let f₁ : O_E →+* O := swapFstHom.comp eO.toRingHom
    let f₂ : O_E →+* O := swapSndHom.comp eO.toRingHom
    have hf₁ : ∀ a b, f₁ (eO.symm ⟨a, b⟩) = a := fun a b ↦ by
      change (eO (eO.symm ⟨a, b⟩)).fst = a; rw [StarAlgEquiv.apply_symm_apply]
    have hf₂ : ∀ a b, f₂ (eO.symm ⟨a, b⟩) = b := fun a b ↦ by
      change (eO (eO.symm ⟨a, b⟩)).snd = b; rw [StarAlgEquiv.apply_symm_apply]
    obtain ⟨P₁, Q₁, d₁, h₁⟩ := smith_rect_dvr le_rfl (G.map f₁)
    obtain ⟨P₂, Q₂, d₂, h₂⟩ := smith_rect_dvr le_rfl (G.map f₂)
    let liftGL : GL (Fin n) O → GL (Fin n) O → GL (Fin n) O_E := fun A B ↦
      { val := Matrix.of fun i j ↦ eO.symm ⟨A.val i j, B.val i j⟩
        inv := Matrix.of fun i j ↦ eO.symm ⟨A.inv i j, B.inv i j⟩
        val_inv := Matrix.ext fun i j ↦ eO.injective (SwapProd.ext
          (by change f₁ _ = f₁ _
              simpa [Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul, hf₁, apply_ite] using
                congrFun (congrFun A.val_inv i) j)
          (by change f₂ _ = f₂ _
              simpa [Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul, hf₂, apply_ite] using
                congrFun (congrFun B.val_inv i) j))
        inv_val := Matrix.ext fun i j ↦ eO.injective (SwapProd.ext
          (by change f₁ _ = f₁ _
              simpa [Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul, hf₁, apply_ite] using
                congrFun (congrFun A.inv_val i) j)
          (by change f₂ _ = f₂ _
              simpa [Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul, hf₂, apply_ite] using
                congrFun (congrFun B.inv_val i) j)) }
    refine ⟨liftGL P₁ P₂, liftGL Q₁ Q₂, fun i ↦ eO.symm ⟨d₁ i, d₂ i⟩, Matrix.ext fun i j ↦ ?_⟩
    apply eO.injective; apply SwapProd.ext
    · change f₁ _ = f₁ _
      have h := congrFun (congrFun h₁ i) j
      simp only [liftGL, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, map_sum,
        map_mul, hf₁, apply_ite, map_zero] at h ⊢
      by_cases hij : i = j
      · subst hij; simpa using h
      · have hne : (i : ℕ) ≠ (j : ℕ) := fun h' ↦ hij (Fin.ext h')
        simpa [hij, hne] using h
    · change f₂ _ = f₂ _
      have h := congrFun (congrFun h₂ i) j
      simp only [liftGL, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, map_sum,
        map_mul, hf₂, apply_ite, map_zero] at h ⊢
      by_cases hij : i = j
      · subst hij; simpa using h
      · have hne : (i : ℕ) ≠ (j : ℕ) := fun h' ↦ hij (Fin.ext h')
        simpa [hij, hne] using h
  · let _ : IsDomain O_E := U.inert_isDomain hinert
    let _ : IsDiscreteValuationRing O_E := U.inert_dvr hinert
    obtain ⟨P, Q, d, hdiag⟩ := smith_rect_dvr le_rfl G
    refine ⟨P, Q, d, Matrix.ext fun i j ↦ ?_⟩
    have h := congrFun (congrFun hdiag i) j
    by_cases hij : i = j
    · subst hij; simpa using h
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h' ↦ hij (Fin.ext h')
      simpa [hij, hne] using h

/-! #### Quotient kernel counts for scalar and diagonal multiplications -/

private theorem mul_pow_varpi_cancel_OE (U : UnramifiedQuadEtale O F O_E E) (k : ℕ) {x y : O_E}
    (h : algebraMap O O_E (U.ϖ ^ k) * x = algebraMap O O_E (U.ϖ ^ k) * y) : x = y := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    exact ih (U.mul_varpi_cancel_OE (by simpa [pow_succ', map_mul, mul_assoc] using h))

private theorem card_ker_mul_quotO (U : UnramifiedQuadEtale O F O_E E) {e : ℕ} {a : O}
    (ha : a ≠ 0) (hle : valO U a ≤ e) :
    Nat.card { x : QuotO U e // QuotO.mk U e a * x = 0 } = U.resCard ^ valO U a := by
  obtain ⟨k, u, hau⟩ := exists_unit_mul_pow_varpi U ha
  have hk : valO U a = k := (valO_eq_iff U ha k).mpr ⟨u, hau⟩
  rw [hk] at hle ⊢
  let f : QuotO U k → { x : QuotO U e // QuotO.mk U e a * x = 0 } :=
    fun y ↦ Quotient.liftOn' y
      (fun c ↦ ⟨QuotO.mk U e (U.ϖ ^ (e - k) * c), by
        rw [← map_mul]; apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [Ideal.mem_span_singleton]
        refine ⟨(u : O) * c, ?_⟩
        rw [hau]
        calc (u : O) * U.ϖ ^ k * (U.ϖ ^ (e - k) * c)
            = U.ϖ ^ k * U.ϖ ^ (e - k) * ((u : O) * c) := by ring
          _ = U.ϖ ^ e * ((u : O) * c) := by rw [← pow_add, Nat.add_sub_of_le hle]⟩)
      (fun c₁ c₂ hrel ↦ Subtype.ext (by
        rcases Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hrel) with ⟨t, ht⟩
        apply Ideal.Quotient.eq.mpr
        rw [Ideal.mem_span_singleton]
        refine ⟨t, ?_⟩
        calc U.ϖ ^ (e - k) * c₁ - U.ϖ ^ (e - k) * c₂
            = U.ϖ ^ (e - k) * (c₁ - c₂) := by ring
          _ = U.ϖ ^ (e - k) * (U.ϖ ^ k * t) := by rw [ht]
          _ = U.ϖ ^ e * t := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]))
  have hbij : Function.Bijective f := by
    refine ⟨fun y₁ y₂ h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · obtain ⟨c₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
      obtain ⟨c₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
      have h1 : QuotO.mk U e (U.ϖ ^ (e - k) * c₁) = QuotO.mk U e (U.ϖ ^ (e - k) * c₂) :=
        congrArg Subtype.val h
      rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h1) with ⟨t, ht⟩
      apply Ideal.Quotient.eq.mpr; rw [Ideal.mem_span_singleton]; refine ⟨t, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero (e - k) U.hϖ.ne_zero)
      calc U.ϖ ^ (e - k) * (c₁ - c₂)
          = U.ϖ ^ (e - k) * c₁ - U.ϖ ^ (e - k) * c₂ := by ring
        _ = U.ϖ ^ e * t := ht
        _ = U.ϖ ^ (e - k) * (U.ϖ ^ k * t) := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x
      have hr' : QuotO.mk U e r = x := hr
      rw [← hr', ← map_mul] at hx
      rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx) with ⟨s, hs⟩
      have h1 : U.ϖ ^ k * ((u : O) * r) = U.ϖ ^ k * (U.ϖ ^ (e - k) * s) := by
        calc U.ϖ ^ k * ((u : O) * r) = a * r := by rw [hau]; ring
          _ = U.ϖ ^ e * s := hs
          _ = U.ϖ ^ k * (U.ϖ ^ (e - k) * s) := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
      have h2 : (u : O) * r = U.ϖ ^ (e - k) * s :=
        mul_left_cancel₀ (pow_ne_zero k U.hϖ.ne_zero) h1
      refine ⟨QuotO.mk U k (((u⁻¹ : Oˣ) : O) * s), Subtype.ext ?_⟩
      change QuotO.mk U e (U.ϖ ^ (e - k) * (((u⁻¹ : Oˣ) : O) * s)) = x
      rw [← hr']; congr 1
      have h3 := congrArg (fun z : O ↦ ((u⁻¹ : Oˣ) : O) * z) h2
      have h4 : ((u⁻¹ : Oˣ) : O) * ((u : O) * r) = r := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      rw [h4] at h3; rw [h3]; ring
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), QuotO.card]

private noncomputable def quotOESplitEquiv (U : UnramifiedQuadEtale O F O_E E)
    (hsplit : U.quadSign = 1) (e : ℕ) :
    QuotOE U e ≃+* SwapProd (QuotO U e) := by
  let eO := (U.split_compat hsplit).choose
  let φ : O_E →+* SwapProd (QuotO U e) := (SwapProd.mapRingHom (QuotO.mk U e)).comp eO.toRingHom
  have hker : Ideal.span {algebraMap O O_E (U.ϖ ^ e)} ≤ RingHom.ker φ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    apply SwapProd.ext
    · change QuotO.mk U e (eO (algebraMap O O_E (U.ϖ ^ e))).fst = 0
      rw [AlgHomClass.commutes, SwapProd.fst_algebraMap, Algebra.algebraMap_self, RingHom.id_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    · change QuotO.mk U e (eO (algebraMap O O_E (U.ϖ ^ e))).snd = 0
      rw [AlgHomClass.commutes, SwapProd.snd_algebraMap, Algebra.algebraMap_self, RingHom.id_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let ψ : QuotOE U e →+* SwapProd (QuotO U e) :=
    Ideal.Quotient.lift (Ideal.span {algebraMap O O_E (U.ϖ ^ e)}) φ hker
  refine RingEquiv.ofBijective ψ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := (Ideal.Quotient.mk_surjective x : ∃ r, QuotOE.mk U e r = x)
    change φ r = 0 at hx
    have h1 : U.ϖ ^ e ∣ (eO r).fst := Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg SwapProd.fst hx))
    have h2 : U.ϖ ^ e ∣ (eO r).snd := Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg SwapProd.snd hx))
    rcases h1 with ⟨c₁, hc₁⟩; rcases h2 with ⟨c₂, hc₂⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mpr; rw [Ideal.mem_span_singleton]
    refine ⟨eO.symm ⟨c₁, c₂⟩, eO.injective (SwapProd.ext ?_ ?_)⟩
    · change (eO r).fst = (eO _).fst
      rw [hc₁, map_mul, AlgHomClass.commutes, StarAlgEquiv.apply_symm_apply, SwapProd.fst_mul,
        SwapProd.fst_algebraMap, Algebra.algebraMap_self, RingHom.id_apply]
    · change (eO r).snd = (eO _).snd
      rw [hc₂, map_mul, AlgHomClass.commutes, StarAlgEquiv.apply_symm_apply, SwapProd.snd_mul,
        SwapProd.snd_algebraMap, Algebra.algebraMap_self, RingHom.id_apply]
  · intro ⟨y₁, y₂⟩
    obtain ⟨c₁, rfl⟩ := (Ideal.Quotient.mk_surjective y₁ : ∃ c₁, QuotO.mk U e c₁ = y₁)
    obtain ⟨c₂, rfl⟩ := (Ideal.Quotient.mk_surjective y₂ : ∃ c₂, QuotO.mk U e c₂ = y₂)
    refine ⟨QuotOE.mk U e (eO.symm ⟨c₁, c₂⟩), SwapProd.ext ?_ ?_⟩
    · change QuotO.mk U e (eO (eO.symm ⟨c₁, c₂⟩)).fst = QuotO.mk U e c₁
      rw [StarAlgEquiv.apply_symm_apply]
    · change QuotO.mk U e (eO (eO.symm ⟨c₁, c₂⟩)).snd = QuotO.mk U e c₂
      rw [StarAlgEquiv.apply_symm_apply]

private theorem card_ker_mul_quotOE (U : UnramifiedQuadEtale O F O_E E) {e : ℕ} {d : O_E}
    (hd : U.quadNormInt d ≠ 0) (hle : valO U (U.quadNormInt d) ≤ e) :
    Nat.card { x : QuotOE U e // QuotOE.mk U e d * x = 0 } =
      U.resCard ^ valO U (U.quadNormInt d) := by
  rcases U.quadSign_eq with hsplit | hinert
  · let eO := (U.split_compat hsplit).choose
    let a := (eO d).fst
    let b := (eO d).snd
    have hnorm : U.quadNormInt d = a * b := by
      have h := congrArg (fun z ↦ (eO z).fst) (U.algebraMap_O_OE_quadNormInt d)
      rw [AlgHomClass.commutes, SwapProd.fst_algebraMap, Algebra.algebraMap_self, RingHom.id_apply,
        map_mul, map_star, SwapProd.fst_mul, SwapProd.fst_star] at h
      exact h
    have ha : a ≠ 0 := fun h ↦ hd (by rw [hnorm, h, zero_mul])
    have hb : b ≠ 0 := fun h ↦ hd (by rw [hnorm, h, mul_zero])
    have hval : valO U (U.quadNormInt d) = valO U a + valO U b := by
      rw [hnorm, valO_mul U ha hb]
    have hle_a : valO U a ≤ e := by omega
    have hle_b : valO U b ≤ e := by omega
    let eqv := quotOESplitEquiv U hsplit e
    have heqv_d : eqv (QuotOE.mk U e d) = ⟨QuotO.mk U e a, QuotO.mk U e b⟩ := rfl
    let eprod : { x : QuotOE U e // QuotOE.mk U e d * x = 0 } ≃
        { x₁ : QuotO U e // QuotO.mk U e a * x₁ = 0 } ×
        { x₂ : QuotO U e // QuotO.mk U e b * x₂ = 0 } :=
      { toFun := fun ⟨x, hx⟩ ↦
          have hx' : eqv (QuotOE.mk U e d) * eqv x = 0 := by rw [← map_mul, hx, map_zero]
          (⟨(eqv x).fst, by simpa [heqv_d, SwapProd.fst_mul] using congrArg SwapProd.fst hx'⟩,
           ⟨(eqv x).snd, by simpa [heqv_d, SwapProd.snd_mul] using congrArg SwapProd.snd hx'⟩)
        invFun := fun ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ ↦
          ⟨eqv.symm ⟨x₁, x₂⟩, eqv.injective (by
            rw [map_mul, map_zero, heqv_d, eqv.apply_symm_apply]
            exact SwapProd.ext (by simpa [SwapProd.fst_mul] using hx₁)
              (by simpa [SwapProd.snd_mul] using hx₂))⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (eqv.symm_apply_apply x)
        right_inv := fun ⟨⟨x₁, _⟩, ⟨x₂, _⟩⟩ ↦ by
          ext <;> simp [eqv.apply_symm_apply] }
    rw [Nat.card_congr eprod, Nat.card_prod, card_ker_mul_quotO U ha hle_a,
      card_ker_mul_quotO U hb hle_b, ← pow_add, ← hval]
  · let _ : IsDomain O_E := U.inert_isDomain hinert
    let _ : IsDiscreteValuationRing O_E := U.inert_dvr hinert
    have hd0 : d ≠ 0 := fun h ↦ hd (U.algebraMap_O_OE_inj (by
      rw [U.algebraMap_O_OE_quadNormInt, h, zero_mul, map_zero]))
    obtain ⟨m, u, hdu⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd0 (U.inert_irr hinert)
    have hnorm : U.quadNormInt d = U.quadNormInt (u : O_E) * U.ϖ ^ (2 * m) := by
      rw [hdu, map_mul, map_pow, U.quadNormInt_algebraMap, ← pow_mul, mul_comm 2 m]
    have hu_unit : IsUnit (U.quadNormInt (u : O_E)) := u.isUnit.map U.quadNormInt
    have hval : valO U (U.quadNormInt d) = 2 * m := by
      rw [valO_eq_iff U hd (2 * m)]
      exact ⟨hu_unit.unit, hnorm⟩
    have hm_le : m ≤ e := by omega
    let f : QuotOE U m → { x : QuotOE U e // QuotOE.mk U e d * x = 0 } :=
      fun y ↦ Quotient.liftOn' y
        (fun c ↦ ⟨QuotOE.mk U e (algebraMap O O_E (U.ϖ ^ (e - m)) * c), by
          rw [← map_mul]; apply Ideal.Quotient.eq_zero_iff_mem.mpr
          rw [Ideal.mem_span_singleton]
          refine ⟨(u : O_E) * c, ?_⟩
          rw [hdu, ← map_pow]
          calc (u : O_E) * algebraMap O O_E (U.ϖ ^ m) *
                (algebraMap O O_E (U.ϖ ^ (e - m)) * c)
              = algebraMap O O_E (U.ϖ ^ m * U.ϖ ^ (e - m)) * ((u : O_E) * c) := by
                  rw [map_mul]; ring
            _ = algebraMap O O_E (U.ϖ ^ e) * ((u : O_E) * c) := by
                  rw [← pow_add, Nat.add_sub_of_le hm_le]⟩)
        (fun c₁ c₂ hrel ↦ Subtype.ext (by
          rcases Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hrel) with ⟨t, ht⟩
          apply Ideal.Quotient.eq.mpr; rw [Ideal.mem_span_singleton]
          refine ⟨t, ?_⟩
          calc algebraMap O O_E (U.ϖ ^ (e - m)) * c₁ - algebraMap O O_E (U.ϖ ^ (e - m)) * c₂
              = algebraMap O O_E (U.ϖ ^ (e - m)) * (c₁ - c₂) := by ring
            _ = algebraMap O O_E (U.ϖ ^ (e - m)) * (algebraMap O O_E (U.ϖ ^ m) * t) := by rw [ht]
            _ = algebraMap O O_E (U.ϖ ^ e) * t := by
                  rw [← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel hm_le]))
    have hbij : Function.Bijective f := by
      refine ⟨fun y₁ y₂ h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · obtain ⟨c₁, rfl⟩ := (Ideal.Quotient.mk_surjective y₁ : ∃ c₁, QuotOE.mk U m c₁ = y₁)
        obtain ⟨c₂, rfl⟩ := (Ideal.Quotient.mk_surjective y₂ : ∃ c₂, QuotOE.mk U m c₂ = y₂)
        have h1 : QuotOE.mk U e (algebraMap O O_E (U.ϖ ^ (e - m)) * c₁) =
            QuotOE.mk U e (algebraMap O O_E (U.ϖ ^ (e - m)) * c₂) := congrArg Subtype.val h
        rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h1) with ⟨t, ht⟩
        apply Ideal.Quotient.eq.mpr; rw [Ideal.mem_span_singleton]; refine ⟨t, ?_⟩
        apply mul_pow_varpi_cancel_OE U (e - m)
        calc algebraMap O O_E (U.ϖ ^ (e - m)) * (c₁ - c₂)
            = algebraMap O O_E (U.ϖ ^ (e - m)) * c₁ - algebraMap O O_E (U.ϖ ^ (e - m)) * c₂ := by
                ring
          _ = algebraMap O O_E (U.ϖ ^ e) * t := ht
          _ = algebraMap O O_E (U.ϖ ^ (e - m)) * (algebraMap O O_E (U.ϖ ^ m) * t) := by
                rw [← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel hm_le]
      · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x
        have hr' : QuotOE.mk U e r = x := hr
        have hx' : QuotOE.mk U e (d * r) = 0 := by rw [map_mul, hr']; exact hx
        rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx') with ⟨s, hs⟩
        have h1 : algebraMap O O_E (U.ϖ ^ m) * ((u : O_E) * r) =
            algebraMap O O_E (U.ϖ ^ m) * (algebraMap O O_E (U.ϖ ^ (e - m)) * s) := by
          calc algebraMap O O_E (U.ϖ ^ m) * ((u : O_E) * r) = d * r := by
                rw [hdu, map_pow]; ring
            _ = algebraMap O O_E (U.ϖ ^ e) * s := hs
            _ = algebraMap O O_E (U.ϖ ^ m) * (algebraMap O O_E (U.ϖ ^ (e - m)) * s) := by
                rw [← mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_of_le hm_le]
        have h2 : (u : O_E) * r = algebraMap O O_E (U.ϖ ^ (e - m)) * s :=
          mul_pow_varpi_cancel_OE U m h1
        refine ⟨QuotOE.mk U m (((u⁻¹ : O_Eˣ) : O_E) * s), Subtype.ext ?_⟩
        change QuotOE.mk U e (algebraMap O O_E (U.ϖ ^ (e - m)) * (((u⁻¹ : O_Eˣ) : O_E) * s)) = x
        rw [← hr']; congr 1
        have h3 := congrArg (fun z : O_E ↦ ((u⁻¹ : O_Eˣ) : O_E) * z) h2
        have h4 : ((u⁻¹ : O_Eˣ) : O_E) * ((u : O_E) * r) = r := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
        rw [h4] at h3; rw [h3]; ring
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), QuotOE.card, hval]

private theorem valO_quadNormInt_prod (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {d : Fin n → O_E} (hd : ∀ i, U.quadNormInt (d i) ≠ 0) :
    valO U (U.quadNormInt (∏ i, d i)) = ∑ i, valO U (U.quadNormInt (d i)) := by
  rw [map_prod]
  induction n with
  | zero => simp [valO_one]
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hprod_ne : (∏ i : Fin n, U.quadNormInt (d i.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i.succ
    rw [valO_mul U (hd 0) hprod_ne, ih fun i ↦ hd i.succ]

/-- Kernel cardinality for right matrix multiplication modulo `ϖ^e`: if `Nm(det G) ≠ 0` and
`v(Nm(det G)) ≤ e`, then `|{ Z ∈ M_{k × n}(O_{E,e}) | Z * G = 0 }| = q^(k * v(Nm(det G)))`. -/
theorem card_ker_mul_right_mat_quotOE (U : UnramifiedQuadEtale O F O_E E) {e k n : ℕ}
    {G : Matrix (Fin n) (Fin n) O_E} (hG : U.quadNormInt G.det ≠ 0)
    (hle : valO U (U.quadNormInt G.det) ≤ e) :
    Nat.card { Z : Matrix (Fin k) (Fin n) (QuotOE U e) // Z * G.map (QuotOE.mk U e) = 0 } =
      U.resCard ^ (k * valO U (U.quadNormInt G.det)) := by
  classical
  obtain ⟨P, Q, d, hdiag⟩ := smith_square_OE U G
  let Pq := Matrix.GeneralLinearGroup.map (QuotOE.mk U e) P
  let Qq := Matrix.GeneralLinearGroup.map (QuotOE.mk U e) Q
  let dq : Fin n → QuotOE U e := fun j ↦ QuotOE.mk U e (d j)
  have hdiag_q : Pq.val * G.map (QuotOE.mk U e) * Qq.val = Matrix.diagonal dq := by
    have := congrArg (Matrix.map · (QuotOE.mk U e)) hdiag
    simpa [Pq, Qq, dq, Matrix.map_mul, Matrix.diagonal_map] using this
  have hdet_eq : U.quadNormInt (∏ i, d i) =
      U.quadNormInt P.val.det * U.quadNormInt G.det * U.quadNormInt Q.val.det := by
    have := congrArg (fun M ↦ U.quadNormInt M.det) hdiag
    simpa [Matrix.det_diagonal, Matrix.det_mul, map_mul] using this.symm
  have huP : IsUnit (U.quadNormInt P.val.det) :=
    (Matrix.isUnit_det_of_invertible P.val).map U.quadNormInt
  have huQ : IsUnit (U.quadNormInt Q.val.det) :=
    (Matrix.isUnit_det_of_invertible Q.val).map U.quadNormInt
  have hd_ne : ∀ i, U.quadNormInt (d i) ≠ 0 := fun i hi ↦ by
    have hprod0 : U.quadNormInt (∏ j, d j) = 0 := by
      rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ i) hi]
    rw [hdet_eq] at hprod0
    exact mul_ne_zero (mul_ne_zero huP.ne_zero hG) huQ.ne_zero hprod0
  have hval_sum : valO U (U.quadNormInt G.det) = ∑ i, valO U (U.quadNormInt (d i)) := by
    rw [← valO_quadNormInt_prod U hd_ne, hdet_eq,
      valO_mul U (mul_ne_zero huP.ne_zero hG) huQ.ne_zero, valO_unit U huQ, add_zero,
      valO_mul U huP.ne_zero hG, valO_unit U huP, zero_add]
  let e1 : { Z : Matrix (Fin k) (Fin n) (QuotOE U e) // Z * G.map (QuotOE.mk U e) = 0 } ≃
      { W : Matrix (Fin k) (Fin n) (QuotOE U e) // W * Matrix.diagonal dq = 0 } :=
    { toFun := fun ⟨Z, hZ⟩ ↦ ⟨Z * Pq.inv, by
        rw [← hdiag_q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Z Pq.inv Pq.val,
          Pq.inv_val, Matrix.mul_one, hZ, Matrix.zero_mul]⟩
      invFun := fun ⟨W, hW⟩ ↦ ⟨W * Pq.val, by
        have h1 : W * Pq.val * G.map (QuotOE.mk U e) * Qq.val = 0 := by
          simpa [Matrix.mul_assoc, hdiag_q] using hW
        have h2 := congrArg (· * Qq.inv) h1
        simpa [Matrix.mul_assoc, Qq.val_inv] using h2⟩
      left_inv := fun ⟨Z, _⟩ ↦ Subtype.ext (by simp [Matrix.mul_assoc])
      right_inv := fun ⟨W, _⟩ ↦ Subtype.ext (by simp [Matrix.mul_assoc]) }
  let e2 : { W : Matrix (Fin k) (Fin n) (QuotOE U e) // W * Matrix.diagonal dq = 0 } ≃
      ((p : Fin k × Fin n) → { x : QuotOE U e // dq p.2 * x = 0 }) :=
    { toFun := fun ⟨W, hW⟩ p ↦ ⟨W p.1 p.2, by
        have h := congrFun (congrFun hW p.1) p.2
        simpa [Matrix.mul_diagonal, mul_comm] using h⟩
      invFun := fun f ↦ ⟨Matrix.of fun i j ↦ (f (i, j)).1, Matrix.ext fun i j ↦ by
        simpa [Matrix.mul_diagonal, mul_comm] using (f (i, j)).2⟩
      left_inv := fun ⟨W, _⟩ ↦ Subtype.ext (Matrix.ext fun _ _ ↦ rfl)
      right_inv := fun f ↦ funext fun ⟨_, _⟩ ↦ Subtype.ext rfl }
  rw [Nat.card_congr (e1.trans e2), Nat.card_pi]
  have hterm : ∀ p : Fin k × Fin n,
      Nat.card { x : QuotOE U e // dq p.2 * x = 0 } = U.resCard ^ valO U (U.quadNormInt (d p.2)) :=
    fun p ↦ card_ker_mul_quotOE U (hd_ne p.2) (by
      have h1 : valO U (U.quadNormInt (d p.2)) ≤ ∑ i, valO U (U.quadNormInt (d i)) :=
        Finset.single_le_sum (f := fun i ↦ valO U (U.quadNormInt (d i)))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.2)
      omega)
  simp_rw [hterm]
  rw [Fintype.prod_prod_type]
  dsimp only
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
    ← pow_mul, mul_comm _ k, hval_sum]

/-- Kernel cardinality for Hermitian congruence modulo `ϖ^e`: if `Nm(det G) ≠ 0` and
`v(Nm(det G)) ≤ e`, then `|{ H ∈ Herm_n(O_{E,e}) | Gᴴ * H * G = 0 }| = q^(n * v(Nm(det G)))`. -/
theorem card_ker_conj_hermQuot (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    {G : Matrix (Fin n) (Fin n) O_E} (hG : U.quadNormInt G.det ≠ 0)
    (hle : valO U (U.quadNormInt G.det) ≤ e) :
    Nat.card { H : HermQuot U e n //
        (G.map (QuotOE.mk U e))ᴴ * H.1 * G.map (QuotOE.mk U e) = 0 } =
      U.resCard ^ (n * valO U (U.quadNormInt G.det)) := by
  classical
  obtain ⟨P, Q, d, hdiag⟩ := smith_square_OE U G
  let Pq := Matrix.GeneralLinearGroup.map (QuotOE.mk U e) P
  let Qq := Matrix.GeneralLinearGroup.map (QuotOE.mk U e) Q
  let dq : Fin n → QuotOE U e := fun j ↦ QuotOE.mk U e (d j)
  have hdiag_q : Pq.val * G.map (QuotOE.mk U e) * Qq.val = Matrix.diagonal dq := by
    have := congrArg (Matrix.map · (QuotOE.mk U e)) hdiag
    simpa [Pq, Qq, dq, Matrix.map_mul, Matrix.diagonal_map] using this
  have hdet_eq : U.quadNormInt (∏ i, d i) =
      U.quadNormInt P.val.det * U.quadNormInt G.det * U.quadNormInt Q.val.det := by
    have := congrArg (fun M ↦ U.quadNormInt M.det) hdiag
    simpa [Matrix.det_diagonal, Matrix.det_mul, map_mul] using this.symm
  have huP : IsUnit (U.quadNormInt P.val.det) :=
    (Matrix.isUnit_det_of_invertible P.val).map U.quadNormInt
  have huQ : IsUnit (U.quadNormInt Q.val.det) :=
    (Matrix.isUnit_det_of_invertible Q.val).map U.quadNormInt
  have hd_ne : ∀ i, U.quadNormInt (d i) ≠ 0 := fun i hi ↦ by
    have hprod0 : U.quadNormInt (∏ j, d j) = 0 := by
      rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ i) hi]
    rw [hdet_eq] at hprod0
    exact mul_ne_zero (mul_ne_zero huP.ne_zero hG) huQ.ne_zero hprod0
  have hval_sum : valO U (U.quadNormInt G.det) = ∑ i, valO U (U.quadNormInt (d i)) := by
    rw [← valO_quadNormInt_prod U hd_ne, hdet_eq,
      valO_mul U (mul_ne_zero huP.ne_zero hG) huQ.ne_zero, valO_unit U huQ, add_zero,
      valO_mul U huP.ne_zero hG, valO_unit U huP, zero_add]
  have hPinvH : Pq.invᴴ * Pq.valᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Pq.val_inv, Matrix.conjTranspose_one]
  have hPvalH : Pq.valᴴ * Pq.invᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Pq.inv_val, Matrix.conjTranspose_one]
  let conjP : HermQuot U e n → HermQuot U e n := fun H ↦
    ⟨Pq.invᴴ * H.1 * Pq.inv, by
      rw [mem_hermQuotAddSubgroup]
      have hH := (mem_hermQuotAddSubgroup U e n H.1).mp H.2
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hH, Matrix.mul_assoc]⟩
  let conjPinv : HermQuot U e n → HermQuot U e n := fun K ↦
    ⟨Pq.valᴴ * K.1 * Pq.val, by
      rw [mem_hermQuotAddSubgroup]
      have hK := (mem_hermQuotAddSubgroup U e n K.1).mp K.2
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hK, Matrix.mul_assoc]⟩
  let e1 : { H : HermQuot U e n //
        (G.map (QuotOE.mk U e))ᴴ * H.1 * G.map (QuotOE.mk U e) = 0 } ≃
      { K : HermQuot U e n // (Matrix.diagonal dq)ᴴ * K.1 * Matrix.diagonal dq = 0 } :=
    { toFun := fun ⟨H, hH⟩ ↦ ⟨conjP H, by
        have h1 : (Matrix.diagonal dq)ᴴ * (conjP H).1 * Matrix.diagonal dq =
            Qq.valᴴ * ((G.map (QuotOE.mk U e))ᴴ * H.1 * G.map (QuotOE.mk U e)) * Qq.val := by
          rw [← hdiag_q, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
          simp only [conjP, Matrix.mul_assoc]
          have hL : Pq.valᴴ * (Pq.invᴴ * (H.1 * (Pq.inv * (Pq.val *
              (G.map (QuotOE.mk U e) * Qq.val))))) =
              H.1 * (G.map (QuotOE.mk U e) * Qq.val) := by
            rw [← Matrix.mul_assoc Pq.valᴴ Pq.invᴴ, hPvalH, Matrix.one_mul,
              ← Matrix.mul_assoc Pq.inv Pq.val, Pq.inv_val, Matrix.one_mul]
          rw [hL]
        rw [h1, hH, Matrix.mul_zero, Matrix.zero_mul]⟩
      invFun := fun ⟨K, hK⟩ ↦ ⟨conjPinv K, by
        have h1 : Qq.valᴴ * ((G.map (QuotOE.mk U e))ᴴ * (conjPinv K).1 * G.map (QuotOE.mk U e)) *
            Qq.val = (Matrix.diagonal dq)ᴴ * K.1 * Matrix.diagonal dq := by
          rw [← hdiag_q, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
          simp only [conjPinv, Matrix.mul_assoc]
        rw [hK] at h1
        have h2 := congrArg (fun M ↦ Qq.invᴴ * M * Qq.inv) h1
        have hQinvH : Qq.invᴴ * Qq.valᴴ = 1 := by
          rw [← Matrix.conjTranspose_mul, Qq.val_inv, Matrix.conjTranspose_one]
        rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc, Matrix.mul_assoc, Qq.val_inv,
          Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQinvH, Matrix.one_mul] at h2
        simpa only [Matrix.mul_assoc] using h2⟩
      left_inv := fun ⟨H, _⟩ ↦ Subtype.ext (Subtype.ext (by
        simp only [conjPinv, conjP, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Pq.valᴴ Pq.invᴴ, hPvalH, Matrix.one_mul, Pq.inv_val,
          Matrix.mul_one]))
      right_inv := fun ⟨K, _⟩ ↦ Subtype.ext (Subtype.ext (by
        simp only [conjPinv, conjP, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Pq.invᴴ Pq.valᴴ, hPinvH, Matrix.one_mul, Pq.val_inv,
          Matrix.mul_one])) }
  let Upper := { p : Fin n × Fin n // p.1 < p.2 }
  have hdiag_entry : ∀ (K : Matrix (Fin n) (Fin n) (QuotOE U e)) (i j : Fin n),
      ((Matrix.diagonal dq)ᴴ * K * Matrix.diagonal dq) i j = star (dq i) * dq j * K i j :=
    fun K i j ↦ by
      rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
      dsimp only [Pi.star_apply]; ring
  let e2 : { K : HermQuot U e n // (Matrix.diagonal dq)ᴴ * K.1 * Matrix.diagonal dq = 0 } ≃
      ((i : Fin n) → { x : QuotO U e // QuotO.mk U e (U.quadNormInt (d i)) * x = 0 }) ×
      ((p : Upper) → { x : QuotOE U e // QuotOE.mk U e (star (d p.1.1) * d p.1.2) * x = 0 }) :=
    { toFun := fun ⟨K, hK⟩ ↦
        (fun i ↦
          let x := ((QuotOE.star_eq_self_iff U e (K.1 i i)).mp
            (((mem_hermQuotAddSubgroup U e n K.1).mp K.2).apply i i)).choose
          have hx : QuotOE.ofQuotO U e x = K.1 i i :=
            ((QuotOE.star_eq_self_iff U e (K.1 i i)).mp
              (((mem_hermQuotAddSubgroup U e n K.1).mp K.2).apply i i)).choose_spec
          ⟨x, QuotOE.ofQuotO_injective U e (by
            rw [map_mul, map_zero, QuotOE.ofQuotO_mk, U.algebraMap_O_OE_quadNormInt, map_mul,
              ← QuotOE.mk_star, hx]
            have h := congrFun (congrFun hK i) i
            rw [hdiag_entry] at h
            simpa [dq, mul_comm (dq i)] using h)⟩,
         fun p ↦ ⟨K.1 p.1.1 p.1.2, by
            have h := congrFun (congrFun hK p.1.1) p.1.2
            rw [hdiag_entry] at h
            simpa [dq, map_mul, QuotOE.mk_star] using h⟩)
      invFun := fun ⟨fdiag, fup⟩ ↦
        let M : Matrix (Fin n) (Fin n) (QuotOE U e) := Matrix.of fun i j ↦
          if h : i = j then QuotOE.ofQuotO U e (fdiag i).1
          else if hlt : i < j then (fup ⟨(i, j), hlt⟩).1
          else star (fup ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)⟩).1
        have hM : M.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
          by_cases h : j = i
          · subst h; simp only [M, Matrix.of_apply, ↓reduceDIte]
            exact (QuotOE.star_eq_self_iff U e _).mpr ⟨(fdiag j).1, rfl⟩
          · by_cases hlt : j < i
            · simp only [M, Matrix.of_apply, h, ↓reduceDIte, hlt, Ne.symm h,
                not_lt.mpr (le_of_lt hlt)]
            · simp only [M, Matrix.of_apply, h, ↓reduceDIte, hlt, Ne.symm h,
                lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h), star_star]
        ⟨⟨M, (mem_hermQuotAddSubgroup U e n M).mpr hM⟩, Matrix.ext fun i j ↦ by
          rw [hdiag_entry]; dsimp only [Matrix.zero_apply]
          by_cases h : i = j
          · subst h; simp only [M, Matrix.of_apply, ↓reduceDIte]
            have h1 := congrArg (QuotOE.ofQuotO U e) (fdiag i).2
            rw [map_mul, map_zero, QuotOE.ofQuotO_mk, U.algebraMap_O_OE_quadNormInt, map_mul,
              ← QuotOE.mk_star] at h1
            simpa [dq, mul_comm (dq i)] using h1
          · by_cases hlt : i < j
            · simp only [M, Matrix.of_apply, h, ↓reduceDIte, hlt]
              simpa [dq, map_mul, QuotOE.mk_star] using (fup ⟨(i, j), hlt⟩).2
            · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)
              simp only [M, Matrix.of_apply, h, ↓reduceDIte, hlt]
              have h1 := congrArg star (fup ⟨(j, i), hgt⟩).2
              simp only [map_mul, QuotOE.mk_star, star_mul, star_star, star_zero] at h1
              simpa [dq, mul_comm, mul_left_comm, mul_assoc] using h1⟩
      left_inv := fun ⟨K, _⟩ ↦ Subtype.ext (Subtype.ext (Matrix.ext fun i j ↦ by
        by_cases h : i = j
        · subst h; simp only [Matrix.of_apply, ↓reduceDIte]
          exact ((QuotOE.star_eq_self_iff U e (K.1 i i)).mp
            (((mem_hermQuotAddSubgroup U e n K.1).mp K.2).apply i i)).choose_spec
        · by_cases hlt : i < j
          · simp only [Matrix.of_apply, h, ↓reduceDIte, hlt]
          · simp only [Matrix.of_apply, h, ↓reduceDIte, hlt]
            exact ((mem_hermQuotAddSubgroup U e n K.1).mp K.2).apply i j))
      right_inv := fun ⟨fdiag, fup⟩ ↦ Prod.ext
        (funext fun i ↦ Subtype.ext (QuotOE.ofQuotO_injective U e (by
          simpa using ((QuotOE.star_eq_self_iff U e (QuotOE.ofQuotO U e (fdiag i).1)).mp
            ((QuotOE.star_eq_self_iff U e _).mpr ⟨(fdiag i).1, rfl⟩)).choose_spec)))
        (funext fun ⟨⟨i, j⟩, hlt⟩ ↦ Subtype.ext (by simp [ne_of_lt hlt, hlt])) }
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod, Nat.card_pi, Nat.card_pi]
  have hdiag_card : ∀ i : Fin n,
      Nat.card { x : QuotO U e // QuotO.mk U e (U.quadNormInt (d i)) * x = 0 } =
        U.resCard ^ valO U (U.quadNormInt (d i)) := fun i ↦
    card_ker_mul_quotO U (hd_ne i) (by
      have := Finset.single_le_sum (f := fun j ↦ valO U (U.quadNormInt (d j)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega)
  have hup_card : ∀ p : Upper,
      Nat.card { x : QuotOE U e // QuotOE.mk U e (star (d p.1.1) * d p.1.2) * x = 0 } =
        U.resCard ^ (valO U (U.quadNormInt (d p.1.1)) + valO U (U.quadNormInt (d p.1.2))) := by
    intro ⟨⟨i, j⟩, hlt⟩
    have hnorm : U.quadNormInt (star (d i) * d j) = U.quadNormInt (d i) * U.quadNormInt (d j) := by
      rw [map_mul, U.quadNormInt_star]
    have hne : U.quadNormInt (star (d i) * d j) ≠ 0 := by
      rw [hnorm]; exact mul_ne_zero (hd_ne i) (hd_ne j)
    have hval : valO U (U.quadNormInt (star (d i) * d j)) =
        valO U (U.quadNormInt (d i)) + valO U (U.quadNormInt (d j)) := by
      rw [hnorm, valO_mul U (hd_ne i) (hd_ne j)]
    have hle_ij : valO U (U.quadNormInt (star (d i) * d j)) ≤ e := by
      rw [hval]
      have hpair : valO U (U.quadNormInt (d i)) + valO U (U.quadNormInt (d j)) ≤
          ∑ l : Fin n, valO U (U.quadNormInt (d l)) := by
        have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun l ↦ valO U (U.quadNormInt (d l))) hsub (fun _ _ _ ↦ Nat.zero_le _)
        rwa [Finset.sum_pair (ne_of_lt hlt)] at hsum
      omega
    rw [← hval]
    exact card_ker_mul_quotOE U hne hle_ij
  simp_rw [hdiag_card, hup_card]
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add]
  congr 1
  set v : Fin n → ℕ := fun i ↦ valO U (U.quadNormInt (d i))
  change (∑ i : Fin n, v i) + (∑ p : Upper, (v p.1.1 + v p.1.2)) =
    n * valO U (U.quadNormInt G.det)
  rw [hval_sum]
  have h2sum : 2 * ∑ p : Upper, (v p.1.1 + v p.1.2) =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≠ p.2), (v p.1 + v p.2) := by
    have hlt_eq : ∑ p : Upper, (v p.1.1 + v p.1.2) =
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2), (v p.1 + v p.2) :=
      (Finset.sum_subtype ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2))
        (fun p ↦ by simp) (fun p ↦ v p.1 + v p.2)).symm
    have hgt_eq : ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.2 < p.1),
        (v p.1 + v p.2) =
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
          (v p.1 + v p.2) := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa using hp)
        (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp ↦ ⟨(p.2, p.1), by simpa using hp, rfl⟩) (fun p _ ↦ add_comm _ _)
    have hsplit : (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≠ p.2) =
        ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)) ∪
        ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.2 < p.1)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2))
        ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    rw [hsplit, Finset.sum_union hdisj, hgt_eq, ← two_mul, hlt_eq]
  have hdiag_add : ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 = p.2),
      (v p.1 + v p.2) = 2 * ∑ i : Fin n, v i := by
    have heq : ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 = p.2),
        (v p.1 + v p.2) = ∑ i : Fin n, (v i + v i) := by
      refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext h (hp₁.symm.trans (h.trans hp₂)))
        (fun i _ ↦ ⟨(i, i), by simp, rfl⟩)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; rw [hp])
    rw [heq, Finset.sum_add_distrib, two_mul]
  have hall : ∑ p : Fin n × Fin n, (v p.1 + v p.2) = 2 * (n * ∑ i : Fin n, v i) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    rw [← Finset.mul_sum]; ring
  have hpart : ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 = p.2),
      (v p.1 + v p.2) +
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≠ p.2),
      (v p.1 + v p.2) = ∑ p : Fin n × Fin n, (v p.1 + v p.2) := by
    simpa [not_ne_iff] using Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin n × Fin n)) (fun p : Fin n × Fin n ↦ p.1 = p.2)
      (fun p ↦ v p.1 + v p.2)
  change ∑ i, v i + ∑ p : Upper, (v p.1.1 + v p.1.2) = n * ∑ i, v i
  omega

end SmithAndKernels

/-! ### Section 2: Exact Primitive Representation Decomposition -/

section PrimitiveDecomposition

variable {O F O_E E : Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F]
  [CommRing O_E] [StarRing O_E] [Algebra O O_E]
  [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
  [IsScalarTower O O_E E] [IsScalarTower O F E]

private theorem card_eq_mul_of_fiber_card {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (c : ℕ) (hf : ∀ b : β, Nat.card { a : α // f a = b } = c) :
    Nat.card α = Nat.card β * c := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  let e : α ≃ Σ b : β, { a : α // f a = b } :=
    { toFun := fun a ↦ ⟨f a, ⟨a, rfl⟩⟩
      invFun := fun s ↦ s.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨_, h⟩⟩ ↦ by cases h; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
  have hterm : ∀ b : β, Fintype.card { a : α // f a = b } = c := fun b ↦ by
    rw [← Nat.card_eq_fintype_card]; exact hf b
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem isUnit_sub_pow_varpi_mul_O (U : UnramifiedQuadEtale O F O_E E)
    (u : Oˣ) {m : ℕ} (hm : 1 ≤ m) (t : O) : IsUnit ((u : O) - U.ϖ ^ m * t) := by
  have hdvd_term : U.ϖ ∣ U.ϖ ^ m * t := dvd_mul_of_dvd_left (dvd_pow_self U.ϖ (by omega)) t
  by_cases h0 : (u : O) - U.ϖ ^ m * t = 0
  · have hu : U.ϖ ∣ (u : O) := by
      have : (u : O) = U.ϖ ^ m * t := sub_eq_zero.mp h0
      rw [this]; exact hdvd_term
    exact absurd (isUnit_of_dvd_unit hu u.isUnit) U.hϖ.not_isUnit
  · obtain ⟨k, v, hv⟩ := exists_unit_mul_pow_varpi U h0
    cases k with
    | zero => rw [hv, pow_zero, mul_one]; exact v.isUnit
    | succ k' =>
      have hdvd_sub : U.ϖ ∣ (u : O) - U.ϖ ^ m * t := by
        rw [hv, pow_succ']; exact ⟨(v : O) * U.ϖ ^ k', by ring⟩
      have hu : U.ϖ ∣ (u : O) := by
        simpa using dvd_add hdvd_sub hdvd_term
      exact absurd (isUnit_of_dvd_unit hu u.isUnit) U.hϖ.not_isUnit

private theorem isUnit_quotOE_of_projLe_one (U : UnramifiedQuadEtale O F O_E E) {e : ℕ}
    (he : 1 ≤ e) {x : QuotOE U e} (hx : QuotOE.projLe U he x = 1) : IsUnit x := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x
  have h1 : QuotOE.mk U 1 (1 - a) = 0 := by
    rw [map_sub, map_one, ← QuotOE.projLe_mk U he a, show QuotOE.mk U e a = x from ha, hx, sub_self]
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1) with ⟨b, hb⟩
  rw [pow_one] at hb
  let y : QuotOE U e := QuotOE.mk U e (algebraMap O O_E U.ϖ * b)
  have hx_eq : x = 1 - y := by
    rw [← ha]; change QuotOE.mk U e a = 1 - QuotOE.mk U e (algebraMap O O_E U.ϖ * b)
    rw [← hb, map_sub, map_one]; ring
  have hy_nil : y ^ e = 0 := by
    dsimp only [y]; rw [← map_pow, mul_pow, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨b ^ e, rfl⟩)
  have hmul : (1 - y) * ∑ j ∈ Finset.range e, y ^ j = 1 := by
    have hgeom : ∀ m : ℕ, (1 - y) * ∑ j ∈ Finset.range m, y ^ j = 1 - y ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    rw [hgeom e, hy_nil, sub_zero]
  rw [hx_eq]
  exact isUnit_iff_exists_inv.mpr ⟨_, hmul⟩

/-- Lifting of left inverses for primitive matrices: every primitive `k × n` matrix `Y` over
`O_{E, e}` (`e ≥ 1`) admits a left inverse `L` over `O_{E, e}` with `L * Y = 1`. -/
theorem exists_leftInv_of_isPrimitiveMat (U : UnramifiedQuadEtale O F O_E E) {e k n : ℕ}
    (he : 1 ≤ e) {Y : Matrix (Fin k) (Fin n) (QuotOE U e)} (hY : IsPrimitiveMat U Y) :
    ∃ L : Matrix (Fin n) (Fin k) (QuotOE U e), L * Y = 1 := by
  obtain ⟨L₁, hL₁⟩ := (isPrimitiveMat_iff U Y).mp hY he
  choose L_ent hL_ent using fun p : Fin n × Fin k ↦ QuotOE.projLe_surjective U he (L₁ p.1 p.2)
  let L₀ : Matrix (Fin n) (Fin k) (QuotOE U e) := Matrix.of fun i j ↦ L_ent (i, j)
  have hL₀_proj : L₀.map (QuotOE.projLe U he) = L₁ := Matrix.ext fun i j ↦ hL_ent (i, j)
  let M : Matrix (Fin n) (Fin n) (QuotOE U e) := L₀ * Y
  have hM_proj : M.map (QuotOE.projLe U he) = 1 := by
    dsimp only [M]; rw [Matrix.map_mul, hL₀_proj, hL₁]
  have hdet_proj : QuotOE.projLe U he M.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hM_proj, Matrix.det_one]
  have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr
    (isUnit_quotOE_of_projLe_one U he hdet_proj)
  obtain ⟨u, hu⟩ := hM_unit
  refine ⟨u.inv * L₀, ?_⟩
  rw [Matrix.mul_assoc]; change u.inv * M = 1; rw [← hu, u.inv_val]

private theorem exists_adj_mul_eq_pow_varpi (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {G : Matrix (Fin n) (Fin n) O_E} (hG : U.quadNormInt G.det ≠ 0) :
    ∃ A : Matrix (Fin n) (Fin n) O_E,
      A * G = algebraMap O O_E (U.ϖ ^ valO U (U.quadNormInt G.det)) • 1 ∧
      G * A = algebraMap O O_E (U.ϖ ^ valO U (U.quadNormInt G.det)) • 1 := by
  obtain ⟨v, u, hu⟩ := exists_unit_mul_pow_varpi U hG
  have hv : valO U (U.quadNormInt G.det) = v := (valO_eq_iff U hG v).mpr ⟨u, hu⟩
  rw [hv]
  have hpow : algebraMap O O_E (U.ϖ ^ v) =
      algebraMap O O_E ((u⁻¹ : Oˣ) : O) * star G.det * G.det := by
    have h1 : U.ϖ ^ v = ((u⁻¹ : Oˣ) : O) * U.quadNormInt G.det := by
      rw [hu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [h1, map_mul, U.algebraMap_O_OE_quadNormInt]; ring
  refine ⟨(algebraMap O O_E ((u⁻¹ : Oˣ) : O) * star G.det) • G.adjugate, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hpow]
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hpow]

private theorem exists_prim_factor_divisorSublattice (U : UnramifiedQuadEtale O F O_E E)
    {e k n : ℕ} (hnk : n ≤ k) {B : Matrix (Fin n) (Fin n) O_E}
    (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) (he : 2 * hermDetVal U B + 1 ≤ e)
    {X : Matrix (Fin k) (Fin n) (QuotOE U e)} (hX : Xᴴ * X = B.map (QuotOE.mk U e)) :
    ∃ (Y₀ : Matrix (Fin k) (Fin n) O_E) (L₀ : Matrix (Fin n) (Fin k) O_E)
      (G B' : Matrix (Fin n) (Fin n) O_E),
      L₀ * Y₀ = 1 ∧ (Y₀ * G).map (QuotOE.mk U e) = X ∧ B'.IsHermitian ∧ Gᴴ * B' * G = B := by
  set d := hermDetVal U B
  choose X₀_ent hX₀_ent using fun p : Fin k × Fin n ↦ Ideal.Quotient.mk_surjective (X p.1 p.2)
  let X₀ : Matrix (Fin k) (Fin n) O_E := Matrix.of fun i j ↦ X₀_ent (i, j)
  have hX₀_map : X₀.map (QuotOE.mk U e) = X := Matrix.ext fun i j ↦ hX₀_ent (i, j)
  obtain ⟨Y₀, L₀, G, hLY, hYG⟩ := exists_prim_mul_factor U hnk X₀
  let H₀ : Matrix (Fin n) (Fin n) O_E := Y₀ᴴ * Y₀
  have hH₀ : H₀.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Y₀
  have hcongr : (B - Gᴴ * H₀ * G).map (QuotOE.mk U e) = 0 := by
    have h1 : (Gᴴ * H₀ * G).map (QuotOE.mk U e) = Xᴴ * X := by
      have hX₀H : Gᴴ * H₀ * G = X₀ᴴ * X₀ := by
        dsimp only [H₀]; rw [← hYG, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      have hX₀H_map : X₀ᴴ.map (QuotOE.mk U e) = (X₀.map (QuotOE.mk U e))ᴴ := by
        ext i j; simp [Matrix.conjTranspose_apply, QuotOE.mk_star]
      rw [hX₀H, Matrix.map_mul, hX₀H_map, hX₀_map]
    rw [Matrix.map_sub _ (map_sub _), h1, hX, sub_self]
  choose Δ_ent hΔ_ent using fun p : Fin n × Fin n ↦
    Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (congrFun hcongr p.1) p.2))
  let Δ : Matrix (Fin n) (Fin n) O_E := Matrix.of fun i j ↦ Δ_ent (i, j)
  have hΔ_eq : B - Gᴴ * H₀ * G = algebraMap O O_E (U.ϖ ^ e) • Δ := Matrix.ext fun i j ↦ by
    simpa [Δ, Matrix.smul_apply, smul_eq_mul] using hΔ_ent (i, j)
  have hΔ_herm : Δ.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    apply mul_pow_varpi_cancel_OE U e
    have hdiff_herm : (B - Gᴴ * H₀ * G).IsHermitian := by
      refine hB.sub ?_
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hH₀, Matrix.mul_assoc]
      simp only [H₀, Matrix.mul_assoc]
    have h := hdiff_herm.apply i j
    rw [hΔ_eq] at h
    simp only [Matrix.smul_apply, smul_eq_mul, star_mul, U.star_algebraMap_O_OE] at h
    simpa [mul_comm] using h
  have hdet_congr : QuotOE.mk U e (B.det - (Gᴴ * H₀ * G).det) = 0 := by
    rw [map_sub, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
    have hmap : (Gᴴ * H₀ * G).map (QuotOE.mk U e) = B.map (QuotOE.mk U e) := by
      have := congrArg (fun M ↦ M + (Gᴴ * H₀ * G).map (QuotOE.mk U e)) hcongr
      simpa [Matrix.map_sub _ (map_sub _)] using this.symm
    rw [hmap, sub_self]
  have hdet_GHG : (Gᴴ * H₀ * G).det =
      algebraMap O O_E (U.quadNormInt G.det * hermDetInt U H₀) := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, map_mul,
      algebraMap_hermDetInt U hH₀, U.algebraMap_O_OE_quadNormInt]; ring
  have hdvd_det : U.ϖ ^ e ∣ (hermDetInt U B - U.quadNormInt G.det * hermDetInt U H₀) := by
    rw [← U.algebraMap_mem_span_pow_iff e, map_sub, algebraMap_hermDetInt U hB, ← hdet_GHG]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hdet_congr
  rcases hdvd_det with ⟨t, ht⟩
  obtain ⟨d', u₀, hu₀⟩ := exists_unit_mul_pow_varpi U hdet
  have hd' : d = d' := by
    dsimp only [d]; rw [hermDetVal_def]; exact (valO_eq_iff U hdet d').mpr ⟨u₀, hu₀⟩
  let u₁_val : O := (u₀ : O) - U.ϖ ^ (e - d) * t
  have hu₁ : IsUnit u₁_val := isUnit_sub_pow_varpi_mul_O U u₀ (by omega) t
  have hfactor : U.quadNormInt G.det * hermDetInt U H₀ = U.ϖ ^ d * u₁_val := by
    dsimp only [u₁_val]
    calc U.quadNormInt G.det * hermDetInt U H₀
        = hermDetInt U B - U.ϖ ^ e * t := by linear_combination -ht
      _ = (u₀ : O) * U.ϖ ^ d - U.ϖ ^ d * U.ϖ ^ (e - d) * t := by
            rw [hu₀, ← hd', ← pow_add, Nat.add_sub_of_le (by omega)]
      _ = U.ϖ ^ d * ((u₀ : O) - U.ϖ ^ (e - d) * t) := by ring
  let u₁ : Oˣ := hu₁.unit
  have hpow_d : algebraMap O O_E (U.ϖ ^ d) =
      algebraMap O O_E (((u₁⁻¹ : Oˣ) : O) * hermDetInt U H₀) * star G.det * G.det := by
    have h1 : U.ϖ ^ d = ((u₁⁻¹ : Oˣ) : O) * (U.quadNormInt G.det * hermDetInt U H₀) := by
      rw [hfactor, mul_comm (U.ϖ ^ d), ← mul_assoc]
      change U.ϖ ^ d = ((u₁⁻¹ : Oˣ) : O) * (u₁ : O) * U.ϖ ^ d
      rw [Units.inv_mul, one_mul]
    rw [h1, map_mul, map_mul, map_mul, U.algebraMap_O_OE_quadNormInt]; ring
  let A : Matrix (Fin n) (Fin n) O_E :=
    (algebraMap O O_E (((u₁⁻¹ : Oˣ) : O) * hermDetInt U H₀) * star G.det) • G.adjugate
  have hAG : A * G = algebraMap O O_E (U.ϖ ^ d) • 1 := by
    dsimp only [A]; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hpow_d]
  have hGAH : Gᴴ * Aᴴ = algebraMap O O_E (U.ϖ ^ d) • 1 := by
    rw [← Matrix.conjTranspose_mul, hAG, Matrix.conjTranspose_smul, U.star_algebraMap_O_OE,
      Matrix.conjTranspose_one]
  let B' : Matrix (Fin n) (Fin n) O_E :=
    H₀ + algebraMap O O_E (U.ϖ ^ (e - 2 * d)) • (Aᴴ * Δ * A)
  refine ⟨Y₀, L₀, G, B', hLY, by rw [hYG, hX₀_map], ?_, ?_⟩
  · refine hH₀.add ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, U.star_algebraMap_O_OE,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hΔ_herm, Matrix.mul_assoc]
  · dsimp only [B']
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hmid : Gᴴ * (Aᴴ * Δ * A) * G = algebraMap O O_E (U.ϖ ^ (2 * d)) • Δ := by
      calc Gᴴ * (Aᴴ * Δ * A) * G
          = (Gᴴ * Aᴴ) * Δ * (A * G) := by simp only [Matrix.mul_assoc]
        _ = (algebraMap O O_E (U.ϖ ^ d) • (1 : Matrix (Fin n) (Fin n) O_E)) * Δ *
              (algebraMap O O_E (U.ϖ ^ d) • (1 : Matrix (Fin n) (Fin n) O_E)) := by rw [hGAH, hAG]
        _ = algebraMap O O_E (U.ϖ ^ (2 * d)) • Δ := by
              rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
                ← map_mul, ← pow_add, two_mul]
    rw [hmid, smul_smul, ← map_mul, ← pow_add, Nat.sub_add_cancel (by omega), ← hΔ_eq]
    abel

private theorem range_transpose_mul_of_leftInv {R : Type*} [CommRing R] {k n : ℕ}
    {Y : Matrix (Fin k) (Fin n) R} {L : Matrix (Fin n) (Fin k) R} (hLY : L * Y = 1)
    (G : Matrix (Fin n) (Fin n) R) :
    LinearMap.range (Y * G)ᵀ.mulVecLin = LinearMap.range Gᵀ.mulVecLin := by
  have hmul : (Y * G)ᵀ.mulVecLin = Gᵀ.mulVecLin.comp Yᵀ.mulVecLin := by
    ext v i; simp [Matrix.transpose_mul]
  have hsurj : Function.Surjective Yᵀ.mulVecLin := fun v ↦ ⟨Lᵀ.mulVec v, by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hLY,
      Matrix.transpose_one, Matrix.one_mulVec]⟩
  rw [hmul, LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]

private theorem card_stratum_mul_pow (U : UnramifiedQuadEtale O F O_E E) {e k n : ℕ}
    (hnk : n ≤ k) {B : Matrix (Fin n) (Fin n) O_E}
    (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) (he : 2 * hermDetVal U B + 1 ≤ e)
    (M : DivisorSublattice U B) :
    let hde : hermDetVal U B + 1 ≤ e := by omega
    Nat.card { X : { X : Matrix (Fin k) (Fin n) (QuotOE U e) // Xᴴ * X = B.map (QuotOE.mk U e) } //
      LinearMap.range (X.1.map (QuotOE.projLe U hde))ᵀ.mulVecLin = M.1 } *
        U.resCard ^ (k * divisorExp U B M) =
      U.resCard ^ (n * divisorExp U B M) * primRepCount U e k (divisorSublatticeHerm M) := by
  intro hde
  have h1e : 1 ≤ e := by omega
  have h1d : 1 ≤ hermDetVal U B + 1 := Nat.succ_le_succ (Nat.zero_le _)
  set G := divisorSublatticeMat M
  set B' := divisorSublatticeHerm M
  set v := divisorExp U B M
  obtain ⟨hB', hGB'G, hM_eq⟩ := divisorSublattice_witness_spec M
  have hG_ne : U.quadNormInt G.det ≠ 0 := by
    intro h0; apply hdet; apply U.algebraMap_O_OE_inj
    rw [algebraMap_hermDetInt U hB, ← hGB'G, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_conjTranspose, map_zero]
    have hnorm0 : G.det * star G.det = 0 := by
      rw [← U.algebraMap_O_OE_quadNormInt, h0, map_zero]
    calc star G.det * B'.det * G.det = (G.det * star G.det) * B'.det := by ring
      _ = 0 := by rw [hnorm0, zero_mul]
  have hv_le_d : v ≤ hermDetVal U B := divisorExp_le_hermDetVal U M hB hdet
  have hv_eq : valO U (U.quadNormInt G.det) = v :=
    (divisorExp_eq U M hB hdet hB' hGB'G hM_eq).symm
  obtain ⟨AG, hAG_left, hAG_right⟩ := exists_adj_mul_eq_pow_varpi U hG_ne
  rw [hv_eq] at hAG_left hAG_right
  set Ge : Matrix (Fin n) (Fin n) (QuotOE U e) := G.map (QuotOE.mk U e)
  have hmap_conj : ∀ (A : Matrix (Fin n) (Fin n) O_E),
      (Aᴴ).map (QuotOE.mk U e) = (A.map (QuotOE.mk U e))ᴴ := fun A ↦ by
    ext i j; simp [Matrix.conjTranspose_apply, QuotOE.mk_star]
  have hB'_eq_mod : Geᴴ * B'.map (QuotOE.mk U e) * Ge = B.map (QuotOE.mk U e) := by
    rw [← hGB'G, Matrix.map_mul, Matrix.map_mul, hmap_conj]
  -- Step A: HSet has cardinality q^(n * v) and every H ∈ HSet is congruent to B' mod ϖ
  let HSet := { H : HermQuot U e n // Geᴴ * H.1 * Ge = B.map (QuotOE.mk U e) }
  let B'q : HermQuot U e n := ⟨B'.map (QuotOE.mk U e), (mem_hermQuotAddSubgroup U e n _).mpr
    (Matrix.IsHermitian.ext fun i j ↦ by
      rw [Matrix.map_apply, Matrix.map_apply, QuotOE.mk_star]
      exact congrArg (QuotOE.mk U e) (hB'.apply i j))⟩
  have hHSet_card : Nat.card HSet = U.resCard ^ (n * v) := by
    let eH : HSet ≃ { K : HermQuot U e n // Geᴴ * K.1 * Ge = 0 } :=
      { toFun := fun ⟨H, hH⟩ ↦ ⟨H - B'q, by
          change Geᴴ * (H.1 - B'q.1) * Ge = 0
          rw [Matrix.mul_sub, Matrix.sub_mul, hH, hB'_eq_mod, sub_self]⟩
        invFun := fun ⟨K, hK⟩ ↦ ⟨K + B'q, by
          change Geᴴ * (K.1 + B'q.1) * Ge = B.map (QuotOE.mk U e)
          rw [Matrix.mul_add, Matrix.add_mul, hK, zero_add, hB'_eq_mod]⟩
        left_inv := fun ⟨H, _⟩ ↦ Subtype.ext (sub_add_cancel H B'q)
        right_inv := fun ⟨K, _⟩ ↦ Subtype.ext (add_sub_cancel_right K B'q) }
    rw [Nat.card_congr eH, ← hv_eq]
    exact card_ker_conj_hermQuot U hG_ne (by omega)
  have hH_mod1 : ∀ H : HSet,
      ∃ H_int : Matrix (Fin n) (Fin n) O_E,
        H_int.IsHermitian ∧ H_int.map (QuotOE.mk U e) = H.1.1 ∧
        H_int.map (QuotOE.mk U 1) = B'.map (QuotOE.mk U 1) := by
    intro ⟨H, hH⟩
    obtain ⟨H_int, hH_herm, hH_map⟩ := exists_herm_lift_quot U H
    refine ⟨H_int, hH_herm, hH_map, ?_⟩
    have hzero : (Gᴴ * (H_int - B') * G).map (QuotOE.mk U e) = 0 := by
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_sub _ (map_sub _), hmap_conj, hH_map,
        Matrix.mul_sub, Matrix.sub_mul, hH, hB'_eq_mod, sub_self]
    choose R_ent hR_ent using fun p : Fin n × Fin n ↦
      Ideal.mem_span_singleton.mp
        (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (congrFun hzero p.1) p.2))
    let R : Matrix (Fin n) (Fin n) O_E := Matrix.of fun i j ↦ R_ent (i, j)
    have hR_eq : Gᴴ * (H_int - B') * G = algebraMap O O_E (U.ϖ ^ e) • R := Matrix.ext fun i j ↦ by
      simpa [R, Matrix.smul_apply, smul_eq_mul] using hR_ent (i, j)
    have hAGH : AGᴴ * Gᴴ = algebraMap O O_E (U.ϖ ^ v) • 1 := by
      rw [← Matrix.conjTranspose_mul, hAG_right, Matrix.conjTranspose_smul, U.star_algebraMap_O_OE,
        Matrix.conjTranspose_one]
    have hscaled : algebraMap O O_E (U.ϖ ^ (2 * v)) • (H_int - B') =
        algebraMap O O_E (U.ϖ ^ e) • (AGᴴ * R * AG) := by
      calc algebraMap O O_E (U.ϖ ^ (2 * v)) • (H_int - B')
          = (algebraMap O O_E (U.ϖ ^ v) • (1 : Matrix (Fin n) (Fin n) O_E)) * (H_int - B') *
              (algebraMap O O_E (U.ϖ ^ v) • (1 : Matrix (Fin n) (Fin n) O_E)) := by
              rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
                ← map_mul, ← pow_add, two_mul]
        _ = (AGᴴ * Gᴴ) * (H_int - B') * (G * AG) := by rw [hAGH, hAG_right]
        _ = AGᴴ * (Gᴴ * (H_int - B') * G) * AG := by simp only [Matrix.mul_assoc]
        _ = algebraMap O O_E (U.ϖ ^ e) • (AGᴴ * R * AG) := by
              rw [hR_eq, Matrix.mul_smul, Matrix.smul_mul]
    have hdiff : H_int - B' = algebraMap O O_E (U.ϖ ^ (e - 2 * v)) • (AGᴴ * R * AG) :=
      Matrix.ext fun i j ↦ mul_pow_varpi_cancel_OE U (2 * v) (by
        have h := congrFun (congrFun hscaled i) j
        simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
        rw [h, ← mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_of_le (by omega)])
    ext i j
    have hij : H_int i j - B' i j ∈ Ideal.span {algebraMap O O_E (U.ϖ ^ 1)} := by
      have h := congrFun (congrFun hdiff i) j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
      rw [h, pow_one, Ideal.mem_span_singleton]
      have hpow : U.ϖ ^ (e - 2 * v) = U.ϖ * U.ϖ ^ (e - 2 * v - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hpow, map_mul, mul_assoc]; exact ⟨_, rfl⟩
    exact Ideal.Quotient.eq.mpr hij
  -- Step B: YSet has cardinality q^(n * v) * primRepCount U e k B'
  let YSet := { Y : Matrix (Fin k) (Fin n) (QuotOE U e) //
    IsPrimitiveMat U Y ∧ (Y * Ge)ᴴ * (Y * Ge) = B.map (QuotOE.mk U e) }
  have hYSet_card : Nat.card YSet = U.resCard ^ (n * v) * primRepCount U e k B' := by
    let projH : YSet → HSet := fun ⟨Y, _, hY⟩ ↦
      ⟨⟨Yᴴ * Y, (mem_hermQuotAddSubgroup U e n _).mpr
        (Matrix.isHermitian_conjTranspose_mul_self Y)⟩,
       by simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hY⟩
    rw [← hHSet_card]
    refine card_eq_mul_of_fiber_card projH (primRepCount U e k B') fun H ↦ ?_
    obtain ⟨H_int, hH_herm, hH_map, hH_mod1⟩ := hH_mod1 H
    have hcount_eq : primRepCount U e k H_int = primRepCount U e k B' := by
      have hd : primRepDensity U e k H_int = primRepDensity U e k B' := by
        rw [primRepDensity_eq_one U h1e k hH_herm, primRepDensity_eq_one U h1e k hB',
          primRepDensity_congr_mod_varpi U k hH_mod1]
      rw [primRepDensity_def, primRepDensity_def] at hd
      have hq0 : (U.resCard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt U.resCard_pos)
      have hc0 : ((U.resCard : ℂ) ^ (n ^ 2 * e) / (U.resCard : ℂ) ^ (2 * n * k * e)) ≠ 0 :=
        div_ne_zero (pow_ne_zero _ hq0) (pow_ne_zero _ hq0)
      exact Nat.cast_injective (mul_left_cancel₀ hc0 hd)
    rw [← hcount_eq, primRepCount_def]
    refine Nat.card_congr
      { toFun := fun ⟨⟨Y, hprim, _⟩, hproj⟩ ↦
          ⟨Y, hprim, by
            have h1 : Yᴴ * Y = H.1.1 := congrArg (fun x : HSet ↦ x.1.1) hproj
            rw [h1, hH_map]⟩
        invFun := fun ⟨Y, hprim, hYY⟩ ↦
          ⟨⟨Y, hprim, by
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᴴ Y, hYY, hH_map]
            simpa [Matrix.mul_assoc] using H.2⟩,
           Subtype.ext (Subtype.ext (by change Yᴴ * Y = H.1.1; rw [hYY, hH_map]))⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  -- Step C: Y ↦ Y * Ge maps YSet onto S_M with every fiber of size q^(k * v)
  let S_M := { X : { X : Matrix (Fin k) (Fin n) (QuotOE U e) // Xᴴ * X = B.map (QuotOE.mk U e) } //
    LinearMap.range (X.1.map (QuotOE.projLe U hde))ᵀ.mulVecLin = M.1 }
  let φ : YSet → S_M := fun ⟨Y, hprim, hY⟩ ↦
    ⟨⟨Y * Ge, hY⟩, by
      obtain ⟨L, hLY⟩ := exists_leftInv_of_isPrimitiveMat U h1e hprim
      have hmap_mul : (Y * Ge).map (QuotOE.projLe U hde) =
          Y.map (QuotOE.projLe U hde) * G.map (QuotOE.mk U (hermDetVal U B + 1)) := by
        rw [Matrix.map_mul]; congr 1
        ext i j; simp [Ge, QuotOE.projLe_mk]
      have hLY_d : L.map (QuotOE.projLe U hde) * Y.map (QuotOE.projLe U hde) = 1 := by
        rw [← Matrix.map_mul, hLY, Matrix.map_one _ (map_zero _) (map_one _)]
      rw [hmap_mul, range_transpose_mul_of_leftInv hLY_d, ← hM_eq]⟩
  have hφ_surj : Function.Surjective φ := fun ⟨⟨X, hX⟩, hXM⟩ ↦ by
    obtain ⟨Y₀, L₀, G₀, B₀', hL₀Y₀, hY₀G₀, hB₀', hG₀⟩ :=
      exists_prim_factor_divisorSublattice U hnk hB hdet he hX
    have hM₀ : LinearMap.range (G₀.map (QuotOE.mk U (hermDetVal U B + 1)))ᵀ.mulVecLin =
        LinearMap.range (G.map (QuotOE.mk U (hermDetVal U B + 1)))ᵀ.mulVecLin := by
      rw [← hM_eq, ← hXM]
      have hX_d : X.map (QuotOE.projLe U hde) =
          Y₀.map (QuotOE.mk U (hermDetVal U B + 1)) * G₀.map (QuotOE.mk U (hermDetVal U B +
            1)) := by
        rw [← hY₀G₀, Matrix.map_mul, Matrix.map_mul]
        congr 1 <;> (ext i j; simp [QuotOE.projLe_mk])
      have hLY_d : L₀.map (QuotOE.mk U (hermDetVal U B + 1)) *
          Y₀.map (QuotOE.mk U (hermDetVal U B + 1)) = 1 := by
        rw [← Matrix.map_mul, hL₀Y₀, Matrix.map_one _ (map_zero _) (map_one _)]
      rw [hX_d, range_transpose_mul_of_leftInv hLY_d]
    obtain ⟨u, huG, _⟩ := divisorSublattice_coset_unique U hB hdet hB' hGB'G hB₀' hG₀ hM₀.symm
    let Y₁ : Matrix (Fin k) (Fin n) O_E := Y₀ * u.val
    let L₁ : Matrix (Fin n) (Fin k) O_E := u.inv * L₀
    have hL₁Y₁ : L₁ * Y₁ = 1 := by
      dsimp only [L₁, Y₁]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc L₀ Y₀, hL₀Y₀, Matrix.one_mul, u.inv_val]
    have hY₁G : Y₁ * G = Y₀ * G₀ := by
      dsimp only [Y₁]; rw [Matrix.mul_assoc, ← huG]
    have hY₁_prim : IsPrimitiveMat U (Y₁.map (QuotOE.mk U e)) := by
      rw [isPrimitiveMat_iff]; intro _
      refine ⟨L₁.map (QuotOE.mk U 1), ?_⟩
      have hproj : (Y₁.map (QuotOE.mk U e)).map (QuotOE.projLe U h1e) = Y₁.map (QuotOE.mk U 1) := by
        ext i j; simp [QuotOE.projLe_mk]
      rw [hproj, ← Matrix.map_mul, hL₁Y₁, Matrix.map_one _ (map_zero _) (map_one _)]
    have hY₁Ge : Y₁.map (QuotOE.mk U e) * Ge = X := by
      rw [← Matrix.map_mul, hY₁G, hY₀G₀]
    refine ⟨⟨Y₁.map (QuotOE.mk U e), hY₁_prim, by rwa [hY₁Ge]⟩, Subtype.ext (Subtype.ext hY₁Ge)⟩
  have hker_mod1 : ∀ Z : Matrix (Fin k) (Fin n) (QuotOE U e),
      Z * Ge = 0 → Z.map (QuotOE.projLe U h1e) = 0 := by
    intro Z hZ
    choose Z_ent hZ_ent using fun p : Fin k × Fin n ↦ Ideal.Quotient.mk_surjective (Z p.1 p.2)
    let Z_int : Matrix (Fin k) (Fin n) O_E := Matrix.of fun i j ↦ Z_ent (i, j)
    have hZ_map : Z_int.map (QuotOE.mk U e) = Z := Matrix.ext fun i j ↦ hZ_ent (i, j)
    have hZG_zero : (Z_int * G).map (QuotOE.mk U e) = 0 := by rw [Matrix.map_mul, hZ_map]; exact hZ
    choose R_ent hR_ent using fun p : Fin k × Fin n ↦
      Ideal.mem_span_singleton.mp
        (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (congrFun hZG_zero p.1) p.2))
    let R : Matrix (Fin k) (Fin n) O_E := Matrix.of fun i j ↦ R_ent (i, j)
    have hZG_eq : Z_int * G = algebraMap O O_E (U.ϖ ^ e) • R := Matrix.ext fun i j ↦ by
      simpa [R, Matrix.smul_apply, smul_eq_mul] using hR_ent (i, j)
    have hscaled : algebraMap O O_E (U.ϖ ^ v) • Z_int =
        algebraMap O O_E (U.ϖ ^ e) • (R * AG) := by
      calc algebraMap O O_E (U.ϖ ^ v) • Z_int
          = Z_int * (algebraMap O O_E (U.ϖ ^ v) • (1 : Matrix (Fin n) (Fin n) O_E)) := by
              rw [Matrix.mul_smul, Matrix.mul_one]
        _ = (Z_int * G) * AG := by rw [← hAG_right, Matrix.mul_assoc]
        _ = algebraMap O O_E (U.ϖ ^ e) • (R * AG) := by rw [hZG_eq, Matrix.smul_mul]
    have hZ_div : Z_int = algebraMap O O_E (U.ϖ ^ (e - v)) • (R * AG) :=
      Matrix.ext fun i j ↦ mul_pow_varpi_cancel_OE U v (by
        have h := congrFun (congrFun hscaled i) j
        simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
        rw [h, ← mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_of_le (by omega)])
    ext i j
    rw [← hZ_map, Matrix.map_apply, Matrix.map_apply, QuotOE.projLe_mk, Matrix.zero_apply]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr; rw [pow_one, Ideal.mem_span_singleton]
    have h := congrFun (congrFun hZ_div i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at h
    have hpow : U.ϖ ^ (e - v) = U.ϖ * U.ϖ ^ (e - v - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [h, hpow, map_mul, mul_assoc]; exact ⟨_, rfl⟩
  have hYSet_eq : Nat.card YSet = Nat.card S_M * U.resCard ^ (k * v) := by
    refine card_eq_mul_of_fiber_card φ (U.resCard ^ (k * v)) fun s ↦ ?_
    obtain ⟨Y₀, rfl⟩ := hφ_surj s
    let eF : { Y : YSet // φ Y = φ Y₀ } ≃
        { Z : Matrix (Fin k) (Fin n) (QuotOE U e) // Z * Ge = 0 } :=
      { toFun := fun ⟨Y, hY⟩ ↦ ⟨Y.1 - Y₀.1, by
          have h1 : Y.1 * Ge = Y₀.1 * Ge := congrArg (fun x : S_M ↦ x.1.1) hY
          rw [Matrix.sub_mul, h1, sub_self]⟩
        invFun := fun ⟨Z, hZ⟩ ↦
          have hprim' : IsPrimitiveMat U (Y₀.1 + Z) := by
            rw [isPrimitiveMat_iff]; intro _
            obtain ⟨L₁, hL₁⟩ := (isPrimitiveMat_iff U Y₀.1).mp Y₀.2.1 h1e
            refine ⟨L₁, ?_⟩
            rw [Matrix.map_add _ (map_add _), hker_mod1 Z hZ, add_zero, hL₁]
          have hmul : (Y₀.1 + Z) * Ge = Y₀.1 * Ge := by rw [Matrix.add_mul, hZ, add_zero]
          ⟨⟨Y₀.1 + Z, hprim', by rw [hmul]; exact Y₀.2.2⟩, Subtype.ext (Subtype.ext hmul)⟩
        left_inv := fun ⟨Y, _⟩ ↦ Subtype.ext (Subtype.ext (by simp))
        right_inv := fun ⟨Z, _⟩ ↦ Subtype.ext (by simp) }
    rw [Nat.card_congr eF, ← hv_eq]
    exact card_ker_mul_right_mat_quotOE U hG_ne (by omega)
  rw [← hYSet_eq, hYSet_card]

/-- **Exact primitive representation decomposition**: for every rank `n ≤ k`, nondegenerate integral
Hermitian matrix `B`, and level `e ≥ 2 v(det B) + 1`, the local representation density equals
the product of the local Euler factor and the canonical local Hermitian Siegel polynomial
evaluated at `T = (ε q⁻¹)^k`. -/
theorem repDensity_eq_siegelPoly_eval (U : UnramifiedQuadEtale O F O_E E) {e k n : ℕ}
    (hnk : n ≤ k) {B : Matrix (Fin n) (Fin n) O_E}
    (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) (he : 2 * hermDetVal U B + 1 ≤ e) :
    repDensity U e k B =
      ((siegelEulerPoly U n * siegelPoly U B).map (Int.castRingHom ℂ)).eval
        (((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹) ^ k) := by
  classical
  let _ : Fintype (DivisorSublattice U B) := Fintype.ofFinite _
  have h1e : 1 ≤ e := by omega
  have hde : hermDetVal U B + 1 ≤ e := by omega
  let S := { X : Matrix (Fin k) (Fin n) (QuotOE U e) // Xᴴ * X = B.map (QuotOE.mk U e) }
  let _ : Fintype S := Fintype.ofFinite _
  let sublatOf : S → DivisorSublattice U B := fun ⟨X, hX⟩ ↦
    ⟨LinearMap.range (X.map (QuotOE.projLe U hde))ᵀ.mulVecLin, by
      obtain ⟨Y₀, L₀, G, B', hLY, hYG, hB', hG⟩ :=
        exists_prim_factor_divisorSublattice U hnk hB hdet he hX
      rw [isDivisorSublattice_iff]
      refine ⟨G, B', hB', hG, ?_⟩
      have hX_d : X.map (QuotOE.projLe U hde) =
          Y₀.map (QuotOE.mk U (hermDetVal U B + 1)) * G.map (QuotOE.mk U (hermDetVal U B + 1)) := by
        rw [← hYG, Matrix.map_mul, Matrix.map_mul]
        congr 1 <;> (ext i j; simp [QuotOE.projLe_mk])
      have hLY_d : L₀.map (QuotOE.mk U (hermDetVal U B + 1)) *
          Y₀.map (QuotOE.mk U (hermDetVal U B + 1)) = 1 := by
        rw [← Matrix.map_mul, hLY, Matrix.map_one _ (map_zero _) (map_one _)]
      rw [hX_d, range_transpose_mul_of_leftInv hLY_d]⟩
  have hS_part : Nat.card S =
      ∑ M : DivisorSublattice U B, Nat.card { X : S // sublatOf X = M } := by
    let ePart : S ≃ Σ M : DivisorSublattice U B, { X : S // sublatOf X = M } :=
      { toFun := fun X ↦ ⟨sublatOf X, ⟨X, rfl⟩⟩
        invFun := fun s ↦ s.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨_, h⟩⟩ ↦ by cases h; rfl }
    rw [Nat.card_congr ePart, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun M _ ↦ (Nat.card_eq_fintype_card).symm
  rw [siegelPoly_eval_primRep_sum U hnk hB hdet, repDensity_def, repCount_def]
  change ((U.resCard : ℂ) ^ (n ^ 2 * e) / (U.resCard : ℂ) ^ (2 * n * k * e)) *
      (Nat.card S : ℂ) = _
  rw [hS_part, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hstrat : Nat.card { X : S // sublatOf X = M } * U.resCard ^ (k * divisorExp U B M) =
      U.resCard ^ (n * divisorExp U B M) * primRepCount U e k (divisorSublatticeHerm M) := by
    have heq : { X : S // sublatOf X = M } =
        { X : { X : Matrix (Fin k) (Fin n) (QuotOE U e) // Xᴴ * X = B.map (QuotOE.mk U e) } //
          LinearMap.range (X.1.map (QuotOE.projLe U hde))ᵀ.mulVecLin = M.1 } := by
      congr 1; funext X; exact propext Subtype.ext_iff
    rw [heq]
    exact card_stratum_mul_pow U hnk hB hdet he M
  have hstratC : (Nat.card { X : S // sublatOf X = M } : ℂ) *
      ((U.resCard : ℂ) ^ k) ^ divisorExp U B M =
      ((U.resCard : ℂ) ^ n) ^ divisorExp U B M *
        (primRepCount U e k (divisorSublatticeHerm M) : ℂ) := by
    have := congrArg (Nat.cast (R := ℂ)) hstrat
    simpa [Nat.cast_mul, Nat.cast_pow, pow_mul] using this
  have hq0 : (U.resCard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt U.resCard_pos)
  have hqk0 : ((U.resCard : ℂ) ^ k) ^ divisorExp U B M ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hq0)
  have hsign : ((U.quadSign : ℂ) ^ k) ^ divisorExp U B M = 1 := by
    rcases U.quadSign_eq with hsplit | hinert
    · simp [hsplit]
    · obtain ⟨m, hm⟩ := even_divisorExp_of_inert U hinert B M
      rw [hinert, Int.cast_neg, Int.cast_one, hm, ← two_mul, ← pow_mul,
        show k * (2 * m) = 2 * (k * m) by ring, pow_mul, neg_one_sq, one_pow]
  have hB'_herm : (divisorSublatticeHerm M).IsHermitian := (divisorSublattice_witness_spec M).1
  rw [← primRepDensity_eq_one U h1e k hB'_herm, primRepDensity_def]
  have hpow : ((U.resCard : ℂ) ^ n * ((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹) ^ k) ^
      divisorExp U B M =
      ((U.resCard : ℂ) ^ n) ^ divisorExp U B M * (((U.resCard : ℂ) ^ k) ^ divisorExp U B M)⁻¹ := by
    rw [mul_pow, mul_pow, inv_pow, mul_pow, inv_pow, mul_comm (((U.quadSign : ℂ) ^ k) ^ _),
      ← mul_assoc, hsign, mul_one]
  rw [hpow]
  apply mul_right_cancel₀ hqk0
  calc ((U.resCard : ℂ) ^ (n ^ 2 * e) / (U.resCard : ℂ) ^ (2 * n * k * e)) *
        (Nat.card { X : S // sublatOf X = M } : ℂ) *
        ((U.resCard : ℂ) ^ k) ^ divisorExp U B M
      = ((U.resCard : ℂ) ^ (n ^ 2 * e) / (U.resCard : ℂ) ^ (2 * n * k * e)) *
          ((Nat.card { X : S // sublatOf X = M } : ℂ) *
            ((U.resCard : ℂ) ^ k) ^ divisorExp U B M) := by ring
    _ = ((U.resCard : ℂ) ^ (n ^ 2 * e) / (U.resCard : ℂ) ^ (2 * n * k * e)) *
          (((U.resCard : ℂ) ^ n) ^ divisorExp U B M *
            (primRepCount U e k (divisorSublatticeHerm M) : ℂ)) := by rw [hstratC]
    _ = ((U.resCard : ℂ) ^ n) ^ divisorExp U B M *
          (((U.resCard : ℂ) ^ k) ^ divisorExp U B M)⁻¹ *
          (((U.resCard : ℂ) ^ (n ^ 2 * e) / (U.resCard : ℂ) ^ (2 * n * k * e)) *
            (primRepCount U e k (divisorSublatticeHerm M) : ℂ)) *
          ((U.resCard : ℂ) ^ k) ^ divisorExp U B M := by
          field_simp [hqk0]

end PrimitiveDecomposition

end UnitarySiegel
