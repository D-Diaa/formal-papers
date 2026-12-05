module

public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.BlockParabolic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.RingTheory.Valuation.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.Ring

/-!
# Rankin–Selberg Embeddings, Weyl Conjugation, and Mirabolic Congruence Subgroups

Purely algebraic matrix, group, and congruence-subgroup infrastructure for $\mathrm{GL}_n
\hookrightarrow \mathrm{GL}_{n+1}$ Rankin–Selberg embeddings over an arbitrary commutative ring $R$:
mirabolic block embeddings, the longest Weyl involution and contragredient Whittaker operator, the
last-two Weyl swap $w_{12}$ with its core reciprocity and column-unipotent conjugation identities,
the mirabolic congruence subgroup $K_0(I) \le \mathrm{GL}_{n+1}(R)$ with its exact finite-field
index, and the bottom-row Iwasawa factorization with valuation split.

## Main declarations

- `mirabolicEmbed`, `diagLastUnit`, `det_mirabolicEmbed`, `mirabolicEmbed_injective`,
  `map_mirabolicEmbed`, `det_diagLastUnit`, `map_diagLastUnit`.
- `longestWeylGL`, `glOuterInvolution`, `contragredientWhittaker`,
  `contragredientWhittaker_involutive`, `superdiagSum_inv`,
  `longestWeylGL_mul_glOuterInvolution_mem_maxUnipotent`,
  `superdiagSum_longestWeylGL_mul_glOuterInvolution`,
  `contragredientWhittaker_unipotent_mul`, `contragredientWhittaker_unipotent_mul_coe`.
- `lastTwoSwapWeyl`, `det_lastTwoSwapWeyl`, `mirabolicEmbed_scalar_mul_mirabolicEmbed_eq`,
  `det_eq_one_of_mem_maxUnipotentSubgroup`, `mirabolicColUnipotent`, `penultimateColUnipotent`,
  `lastColUnipotent`, `lastTwoSwapWeyl_conj_penultimateColUnipotent`,
  `lastTwoSwapWeyl_conj_lastColUnipotent`, `mirabolicEmbed_mul_mirabolicColUnipotent`,
  `superdiagSum_mirabolicColUnipotent`,
  `exists_unipotent_mul_mirabolicEmbed_eq_mul_mirabolicColUnipotent`,
  `exists_unipotent_mul_mirabolicEmbed_eq_mul_lastColUnipotent`.
- `mirabolicCongruenceSubgroup`, `mirabolicCongruenceSubgroup_top`,
  `mirabolicCongruenceSubgroup_mono`, `mirabolicCongruenceSubgroup_antitone`,
  `lastTwoSwapWeyl_not_mem_mirabolicCongruenceSubgroup`, `mirabolicCongruenceBotEquiv`,
  `mirabolicCongruenceSubgroup_bot_index`, `mirabolicCongruenceSubgroup_bot_index_fin_two`,
  `mirabolicCongruenceSubgroup_bot_index_zmod_two`, `iwasawa_bottomRow_apply`,
  `valuation_iwasawa_bottomRow_apply`, `valuation_iwasawa_bottomRow_le_iff`,
  `valuation_iwasawa_bottomRow_le_pow_of_split`, `valuation_iwasawa_bottomRow_le_pow_iff_split`,
  `intValuation_iwasawa_bottomRow_le_iff_split`.
-/

@[expose] public section

namespace AutomorphicForm

open scoped Matrix

private lemma blockUpper_one (R : Type*) [CommRing R] (n : ℕ) :
    (Matrix.of fun i j : Fin (n + 1) ↦
      Fin.lastCases (motive := fun _ ↦ R) (Fin.lastCases (motive := fun _ ↦ R) 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) 0
          (fun j' ↦ (1 : Matrix (Fin n) (Fin n) R) i' j') j) i) = 1 := by
  ext i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.one_apply, Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last _)]

private lemma blockUpper_mul {R : Type*} [CommRing R] {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) R)
    (b₁ b₂ : Fin n → R) (d₁ d₂ : R) :
    (Matrix.of fun i j : Fin (n + 1) ↦
      Fin.lastCases (motive := fun _ ↦ R) (Fin.lastCases (motive := fun _ ↦ R) d₁ (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) (b₁ i') (fun j' ↦ A₁ i' j') j) i) *
    (Matrix.of fun i j : Fin (n + 1) ↦
      Fin.lastCases (motive := fun _ ↦ R) (Fin.lastCases (motive := fun _ ↦ R) d₂ (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) (b₂ i') (fun j' ↦ A₂ i' j') j) i) =
    Matrix.of fun i j : Fin (n + 1) ↦
      Fin.lastCases (motive := fun _ ↦ R) (Fin.lastCases (motive := fun _ ↦ R) (d₁ * d₂)
        (fun _ ↦ 0) j) (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) ((A₁ *ᵥ b₂ + d₂ • b₁) i')
        (fun j' ↦ (A₁ * A₂) i' j') j) i := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.mulVec, dotProduct, mul_comm, Matrix.mul_apply]

private lemma perm_invol_mul_self {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, σ (σ i) = i) :
    (Matrix.of fun i j : Fin n ↦ if j = σ i then (1 : R) else 0) *
      (Matrix.of fun i j : Fin n ↦ if j = σ i then (1 : R) else 0) = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (σ i)]; simp [hσ, eq_comm]

private lemma perm_invol_conj_apply {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, σ (σ i) = i) (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ((Matrix.of fun a b : Fin n ↦ if b = σ a then (1 : R) else 0) * M *
      (Matrix.of fun a b : Fin n ↦ if b = σ a then (1 : R) else 0)) i j = M (σ i) (σ j) := by
  rw [Matrix.mul_apply]
  have hleft : ∀ k : Fin n,
      ((Matrix.of fun a b : Fin n ↦ if b = σ a then (1 : R) else 0) * M) i k = M (σ i) k := by
    intro k; rw [Matrix.mul_apply]; simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (σ i)]; simp
  have hiff : ∀ k : Fin n, (j = σ k) ↔ k = σ j := fun _ ↦
    ⟨fun h ↦ by rw [h, hσ], fun h ↦ by rw [h, hσ]⟩
  simp_rw [hleft, Matrix.of_apply, mul_ite, mul_one, mul_zero, hiff]
  rw [Finset.sum_ite_eq' Finset.univ (σ j)]; simp

/-! ### 1. Mirabolic Block Embedding and Last-Coordinate Scaling -/

/-- Mirabolic block embedding $h \mapsto \mathrm{diag}(h, 1)$ from $\mathrm{GL}_n(R)$ into
$\mathrm{GL}_{n+1}(R)$. -/
def mirabolicEmbed (R : Type*) [CommRing R] (n : ℕ) : GL (Fin n) R →* GL (Fin (n + 1)) R where
  toFun h :=
    { val := Matrix.of fun i j ↦
        Fin.lastCases (motive := fun _ ↦ R) (Fin.lastCases (motive := fun _ ↦ R) 1 (fun _ ↦ 0) j)
          (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) 0 (fun j' ↦ h.val i' j') j) i
      inv := Matrix.of fun i j ↦
        Fin.lastCases (motive := fun _ ↦ R) (Fin.lastCases (motive := fun _ ↦ R) 1 (fun _ ↦ 0) j)
          (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) 0 (fun j' ↦ (h⁻¹).val i' j') j) i
      val_inv := by
        have hm := blockUpper_mul h.val (h⁻¹).val 0 0 1 1
        simp only [Pi.zero_apply, Matrix.mulVec_zero, smul_zero, add_zero, mul_one,
          Units.mul_inv] at hm; exact hm.trans (blockUpper_one R n)
      inv_val := by
        have hm := blockUpper_mul (h⁻¹).val h.val 0 0 1 1
        simp only [Pi.zero_apply, Matrix.mulVec_zero, smul_zero, add_zero, mul_one,
          Units.inv_mul] at hm; exact hm.trans (blockUpper_one R n) }
  map_one' := Units.ext (by exact blockUpper_one R n)
  map_mul' a b := Units.ext <| by
    have hm := blockUpper_mul a.val b.val 0 0 1 1
    simp only [Pi.zero_apply, Matrix.mulVec_zero, smul_zero, add_zero, mul_one] at hm; exact hm.symm

/-- Underlying matrix formula for `AutomorphicForm.mirabolicEmbed`. -/
lemma mirabolicEmbed_def {R : Type*} [CommRing R] {n : ℕ} (h : GL (Fin n) R) :
    (mirabolicEmbed R n h).val = Matrix.of fun i j ↦
      Fin.lastCases (motive := fun _ ↦ R) (Fin.lastCases (motive := fun _ ↦ R) 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) 0 (fun j' ↦ h.val i' j') j) i := rfl

@[simp, grind =] lemma mirabolicEmbed_val_castSucc_castSucc {R : Type*} [CommRing R] {n : ℕ}
    (h : GL (Fin n) R) (i j : Fin n) :
    (mirabolicEmbed R n h).val i.castSucc j.castSucc = h.val i j := by simp [mirabolicEmbed_def]

@[simp, grind =] lemma mirabolicEmbed_val_castSucc_last {R : Type*} [CommRing R] {n : ℕ}
    (h : GL (Fin n) R) (i : Fin n) :
    (mirabolicEmbed R n h).val i.castSucc (Fin.last n) = 0 := by simp [mirabolicEmbed_def]

@[simp, grind =] lemma mirabolicEmbed_val_last_castSucc {R : Type*} [CommRing R] {n : ℕ}
    (h : GL (Fin n) R) (j : Fin n) :
    (mirabolicEmbed R n h).val (Fin.last n) j.castSucc = 0 := by simp [mirabolicEmbed_def]

@[simp, grind =] lemma mirabolicEmbed_val_last_last {R : Type*} [CommRing R] {n : ℕ}
    (h : GL (Fin n) R) :
    (mirabolicEmbed R n h).val (Fin.last n) (Fin.last n) = 1 := by simp [mirabolicEmbed_def]

/-- The mirabolic block embedding preserves the determinant. -/
@[simp, grind =] theorem det_mirabolicEmbed {R : Type*} [CommRing R] {n : ℕ} (h : GL (Fin n) R) :
    Matrix.GeneralLinearGroup.det (mirabolicEmbed R n h) = Matrix.GeneralLinearGroup.det h := by
  apply Units.ext; change (mirabolicEmbed R n h).val.det = h.val.det
  rw [Matrix.det_succ_row (mirabolicEmbed R n h).val (Fin.last n), Fin.sum_univ_castSucc,
    Finset.sum_eq_zero fun j _ ↦ by simp, zero_add, mirabolicEmbed_val_last_last, Fin.val_last,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, one_mul]
  congr 1; ext i j; simp [Matrix.submatrix_apply, Fin.succAbove_last]

/-- The mirabolic block embedding $\mathrm{GL}_n(R) \to \mathrm{GL}_{n+1}(R)$ is injective. -/
theorem mirabolicEmbed_injective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Injective (mirabolicEmbed R n) := fun _ _ hab ↦ Units.ext <| Matrix.ext fun i j ↦ by
  simpa using congrArg (fun g : GL (Fin (n + 1)) R ↦ g.val i.castSucc j.castSucc) hab

/-- The mirabolic block embedding commutes with ring-homomorphism base change on $\mathrm{GL}$. -/
theorem map_mirabolicEmbed {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (h : GL (Fin n) R) : Matrix.GeneralLinearGroup.map f (mirabolicEmbed R n h) =
      mirabolicEmbed S n (Matrix.GeneralLinearGroup.map f h) := by
  apply Units.ext; ext i j; change f ((mirabolicEmbed R n h).val i j) = _
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

/-- Diagonal last-coordinate embedding $u \mapsto \mathrm{diag}(1, \dots, 1, u)$ from $R^\times$
into $\mathrm{GL}_{n+1}(R)$. -/
def diagLastUnit (R : Type*) [CommRing R] (n : ℕ) : Rˣ →* GL (Fin (n + 1)) R where
  toFun u :=
    { val := Matrix.diagonal fun i : Fin (n + 1) ↦ if i = Fin.last n then (u : R) else 1
      inv := Matrix.diagonal fun i : Fin (n + 1) ↦
        if i = Fin.last n then ((u⁻¹ : Rˣ) : R) else 1
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; split_ifs <;> simp
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; ext i; split_ifs <;> simp }
  map_one' := Units.ext <| by
    change Matrix.diagonal _ = (1 : Matrix _ _ R); rw [← Matrix.diagonal_one]
    congr 1; ext i; split_ifs <;> simp
  map_mul' u v := Units.ext <| by
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp

/-- Underlying diagonal matrix formula for `AutomorphicForm.diagLastUnit`. -/
lemma diagLastUnit_def {R : Type*} [CommRing R] {n : ℕ} (u : Rˣ) : (diagLastUnit R n u).val =
    Matrix.diagonal fun i : Fin (n + 1) ↦ if i = Fin.last n then (u : R) else 1 := rfl

@[simp, grind =] lemma diagLastUnit_val_apply {R : Type*} [CommRing R] {n : ℕ} (u : Rˣ)
    (i j : Fin (n + 1)) : (diagLastUnit R n u).val i j =
      if i = j then (if i = Fin.last n then (u : R) else 1) else 0 := by
  rw [diagLastUnit_def, Matrix.diagonal_apply]

/-- The determinant of `AutomorphicForm.diagLastUnit` equals the input unit. -/
@[simp, grind =] theorem det_diagLastUnit {R : Type*} [CommRing R] {n : ℕ} (u : Rˣ) :
    Matrix.GeneralLinearGroup.det (diagLastUnit R n u) = u := by
  apply Units.ext; change (diagLastUnit R n u).val.det = (u : R)
  rw [diagLastUnit_def, Matrix.det_diagonal, Fin.prod_univ_castSucc]; simp [Fin.castSucc_ne_last]

/-- `AutomorphicForm.diagLastUnit` commutes with ring-homomorphism base change. -/
theorem map_diagLastUnit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) (u : Rˣ) :
    Matrix.GeneralLinearGroup.map f (diagLastUnit R n u) = diagLastUnit S n (Units.map f u) := by
  apply Units.ext; ext i j; change f ((diagLastUnit R n u).val i j) = _
  rw [diagLastUnit_val_apply, diagLastUnit_val_apply]; split_ifs <;> simp

/-! ### 2. Longest Weyl Element, Outer Involution, and Contragredient Whittaker Operator -/

/-- Longest Weyl element $w_0 \in \mathrm{GL}_n(R)$ given by the anti-diagonal permutation matrix
$(w_0)_{i, j} = \delta_{j, \mathrm{rev}(i)}$. -/
def longestWeylGL (R : Type*) [CommRing R] (n : ℕ) : GL (Fin n) R where
  val := Matrix.of fun i j : Fin n ↦ if j = Fin.rev i then 1 else 0
  inv := Matrix.of fun i j : Fin n ↦ if j = Fin.rev i then 1 else 0
  val_inv := by exact perm_invol_mul_self Fin.revPerm Fin.rev_rev
  inv_val := by exact perm_invol_mul_self Fin.revPerm Fin.rev_rev

/-- Underlying matrix formula for `AutomorphicForm.longestWeylGL`. -/
lemma longestWeylGL_def (R : Type*) [CommRing R] (n : ℕ) :
    (longestWeylGL R n).val = Matrix.of fun i j : Fin n ↦ if j = Fin.rev i then 1 else 0 := rfl

@[simp, grind =] lemma longestWeylGL_val_apply (R : Type*) [CommRing R] (n : ℕ) (i j : Fin n) :
    (longestWeylGL R n).val i j = if j = Fin.rev i then 1 else 0 := rfl

/-- The longest Weyl element satisfies $w_0^2 = 1$. -/
@[simp, grind =] theorem longestWeylGL_mul_self (R : Type*) [CommRing R] (n : ℕ) :
    longestWeylGL R n * longestWeylGL R n = 1 :=
  Units.ext (perm_invol_mul_self Fin.revPerm Fin.rev_rev)

/-- The longest Weyl element is self-inverse: $w_0^{-1} = w_0$. -/
@[simp, grind =] theorem longestWeylGL_inv (R : Type*) [CommRing R] (n : ℕ) :
    (longestWeylGL R n)⁻¹ = longestWeylGL R n :=
  inv_eq_of_mul_eq_one_right (longestWeylGL_mul_self R n)

/-- `AutomorphicForm.longestWeylGL` is preserved under ring-homomorphism base change. -/
theorem map_longestWeylGL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    Matrix.GeneralLinearGroup.map f (longestWeylGL R n) = longestWeylGL S n := by
  apply Units.ext; ext i j; change f ((longestWeylGL R n).val i j) = _
  rw [longestWeylGL_val_apply, longestWeylGL_val_apply]; split_ifs <;> simp

/-- Outer Cartan involution $\iota(g) = (g^{-1})^{\mathsf{T}}$ on $\mathrm{GL}_n(R)$. -/
def glOuterInvolution (R : Type*) [CommRing R] (n : ℕ) : GL (Fin n) R →* GL (Fin n) R where
  toFun g :=
    { val := (g⁻¹).valᵀ, inv := g.valᵀ
      val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  map_one' := Units.ext <| by simp
  map_mul' a b := Units.ext <| by
    change ((a * b)⁻¹).valᵀ = (a⁻¹).valᵀ * (b⁻¹).valᵀ
    rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

/-- Underlying matrix formula for `AutomorphicForm.glOuterInvolution`. -/
lemma glOuterInvolution_def {R : Type*} [CommRing R] {n : ℕ} (g : GL (Fin n) R) :
    (glOuterInvolution R n g).val = (g⁻¹).valᵀ := rfl

@[simp, grind =] lemma glOuterInvolution_val_apply {R : Type*} [CommRing R] {n : ℕ}
    (g : GL (Fin n) R) (i j : Fin n) : (glOuterInvolution R n g).val i j = (g⁻¹).val j i := rfl

/-- The outer Cartan involution $\iota(g) = (g^{-1})^{\mathsf{T}}$ is an involution. -/
@[simp, grind =] theorem glOuterInvolution_involutive {R : Type*} [CommRing R] {n : ℕ}
    (g : GL (Fin n) R) : glOuterInvolution R n (glOuterInvolution R n g) = g := by
  apply Units.ext; change ((glOuterInvolution R n g)⁻¹).valᵀ = g.val
  have hinv : ((glOuterInvolution R n g)⁻¹).val = g.valᵀ := rfl
  rw [hinv, Matrix.transpose_transpose]

/-- The outer Cartan involution inverts the determinant. -/
@[simp, grind =] theorem det_glOuterInvolution {R : Type*} [CommRing R] {n : ℕ}
    (g : GL (Fin n) R) : Matrix.GeneralLinearGroup.det (glOuterInvolution R n g) =
      (Matrix.GeneralLinearGroup.det g)⁻¹ := by
  apply Units.ext; change (g⁻¹).valᵀ.det = (g⁻¹).val.det; rw [Matrix.det_transpose]

/-- `AutomorphicForm.glOuterInvolution` commutes with ring-homomorphism base change. -/
theorem map_glOuterInvolution {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (g : GL (Fin n) R) : Matrix.GeneralLinearGroup.map f (glOuterInvolution R n g) =
      glOuterInvolution S n (Matrix.GeneralLinearGroup.map f g) := by
  apply Units.ext; ext i j; change f ((glOuterInvolution R n g).val i j) = _
  rw [glOuterInvolution_val_apply, glOuterInvolution_val_apply, ← Matrix.GeneralLinearGroup.map_inv]
  rfl

/-- The longest Weyl element is fixed by `AutomorphicForm.glOuterInvolution`. -/
@[simp, grind =] theorem glOuterInvolution_longestWeylGL (R : Type*) [CommRing R] (n : ℕ) :
    glOuterInvolution R n (longestWeylGL R n) = longestWeylGL R n := by
  apply Units.ext; ext i j; rw [glOuterInvolution_val_apply, longestWeylGL_inv,
    longestWeylGL_val_apply, longestWeylGL_val_apply]
  simp [show i = Fin.rev j ↔ j = Fin.rev i from
    ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩]

/-- Contragredient Whittaker operator $\widetilde{W}(g) = W(w_0 (g^{-1})^{\mathsf{T}})$ on
functions $W \colon \mathrm{GL}_n(R) \to \alpha$. -/
def contragredientWhittaker {R α : Type*} [CommRing R] {n : ℕ} (W : GL (Fin n) R → α)
    (g : GL (Fin n) R) : α := W (longestWeylGL R n * glOuterInvolution R n g)

section ContragredientAPI
variable {R : Type*} [CommRing R]

private lemma longestWeylGL_conj_val_apply {n : ℕ} (g : GL (Fin n) R) (i j : Fin n) :
    (longestWeylGL R n * g * longestWeylGL R n).val i j = g.val (Fin.rev i) (Fin.rev j) :=
  perm_invol_conj_apply Fin.revPerm Fin.rev_rev g.val i j

/-- Definitional formula for `AutomorphicForm.contragredientWhittaker`. -/
lemma contragredientWhittaker_def {α : Type*} {n : ℕ} (W : GL (Fin n) R → α) :
    contragredientWhittaker W = fun g ↦ W (longestWeylGL R n * glOuterInvolution R n g) := rfl

@[simp, grind =] lemma contragredientWhittaker_apply {α : Type*} {n : ℕ} (W : GL (Fin n) R → α)
    (g : GL (Fin n) R) :
    contragredientWhittaker W g = W (longestWeylGL R n * glOuterInvolution R n g) := rfl

/-- The contragredient Whittaker operator is an involution. -/
@[simp] theorem contragredientWhittaker_involutive {α : Type*} {n : ℕ} (W : GL (Fin n) R → α) :
    contragredientWhittaker (contragredientWhittaker W) = W := by
  funext g; simp only [contragredientWhittaker_apply, map_mul, glOuterInvolution_longestWeylGL,
    glOuterInvolution_involutive, ← mul_assoc, longestWeylGL_mul_self, one_mul]

/-- Inversion negates `AutomorphicForm.superdiagSum` on the maximal unipotent subgroup $U_n(R)$. -/
theorem superdiagSum_inv {n : ℕ} (u : maxUnipotentSubgroup R n) :
    superdiagSum (u⁻¹).1.val = -superdiagSum u.1.val := by
  have h := superdiagSum_mul u u⁻¹
  rw [mul_inv_cancel, Subgroup.coe_one, Units.val_one, superdiagSum_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Conjugating the outer involution of a maximal unipotent matrix by $w_0$ preserves $U_n(R)$. -/
theorem longestWeylGL_mul_glOuterInvolution_mem_maxUnipotent {n : ℕ}
    (u : maxUnipotentSubgroup R n) :
    longestWeylGL R n * glOuterInvolution R n u.1 * longestWeylGL R n ∈
      maxUnipotentSubgroup R n := by
  set g : GL (Fin n) R := u.1; have hu : g ∈ maxUnipotentSubgroup R n := u.2
  rw [maxUnipotentSubgroup_def, mem_blockUnipotentSubgroup_iff] at hu ⊢
  rcases hu with ⟨hd, hl, hdi, hli⟩
  have hinv : (longestWeylGL R n * glOuterInvolution R n g * longestWeylGL R n)⁻¹ =
      longestWeylGL R n * glOuterInvolution R n g⁻¹ * longestWeylGL R n := by
    simp [mul_inv_rev, mul_assoc]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only [ParabolicBlockPartition.mk_blockOf, id_eq] at hij; subst hij
    rw [longestWeylGL_conj_val_apply, glOuterInvolution_val_apply,
      hdi (Fin.rev i) (Fin.rev i) rfl, Matrix.one_apply_eq, Matrix.one_apply_eq]
  · rw [longestWeylGL_conj_val_apply, glOuterInvolution_val_apply]
    exact hli (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)
  · dsimp only [ParabolicBlockPartition.mk_blockOf, id_eq] at hij; subst hij
    rw [hinv, longestWeylGL_conj_val_apply, glOuterInvolution_val_apply, inv_inv,
      hd (Fin.rev i) (Fin.rev i) rfl, Matrix.one_apply_eq, Matrix.one_apply_eq]
  · rw [hinv, longestWeylGL_conj_val_apply, glOuterInvolution_val_apply, inv_inv]
    exact hl (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)

private lemma superdiagSum_rev_transpose {A : Type*} [AddCommMonoid A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) :
    superdiagSum (Matrix.of fun i j : Fin n ↦ M (Fin.rev j) (Fin.rev i)) = superdiagSum M := by
  rw [superdiagSum_def, superdiagSum_def]
  have hrw : ∀ N : Matrix (Fin n) (Fin n) A,
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 = i.1 + 1), N i j =
        ∑ p : Fin n × Fin n, if p.2.1 = p.1.1 + 1 then N p.1 p.2 else 0 := fun N ↦ by
    rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
  rw [hrw, hrw]
  refine Fintype.sum_equiv ⟨fun p ↦ (Fin.rev p.2, Fin.rev p.1),
    fun p ↦ (Fin.rev p.2, Fin.rev p.1), fun ⟨_, _⟩ ↦ by simp [Fin.rev_rev],
    fun ⟨_, _⟩ ↦ by simp [Fin.rev_rev]⟩ _ _ fun ⟨i, j⟩ ↦ ?_
  simp only [Equiv.coe_fn_mk, Matrix.of_apply,
    show j.1 = i.1 + 1 ↔ (Fin.rev i).1 = (Fin.rev j).1 + 1 by simp only [Fin.val_rev]; omega]

/-- The superdiagonal sum of $w_0 (u^{-1})^{\mathsf{T}} w_0$ equals $-\sigma_{\mathrm{sup}}(u)$
for every $u \in U_n(R)$. -/
theorem superdiagSum_longestWeylGL_mul_glOuterInvolution {n : ℕ} (u : maxUnipotentSubgroup R n) :
    superdiagSum (longestWeylGL R n * glOuterInvolution R n u.1 * longestWeylGL R n).val =
      -superdiagSum u.1.val := by
  rw [show (longestWeylGL R n * glOuterInvolution R n u.1 * longestWeylGL R n).val =
      Matrix.of fun i j : Fin n ↦ (u⁻¹).1.val (Fin.rev j) (Fin.rev i) by
    ext i j; rw [longestWeylGL_conj_val_apply, glOuterInvolution_val_apply, Matrix.of_apply]; rfl,
    superdiagSum_rev_transpose, superdiagSum_inv]

/-- Left unipotent equivariance of `AutomorphicForm.contragredientWhittaker`: if $W(u g) =
\psi_U(u) \cdot W(g)$, then $\widetilde{W}(u g) = \psi_U(u)^{-1} \cdot \widetilde{W}(g)$. -/
theorem contragredientWhittaker_unipotent_mul {C α : Type*} [CommGroup C] [SMul C α] {n : ℕ}
    (ψ : AddChar R C) {W : GL (Fin n) R → α}
    (hW : ∀ (u : maxUnipotentSubgroup R n) (g : GL (Fin n) R),
      W (u.1 * g) = genericUnipotentChar n ψ u • W g)
    (u : maxUnipotentSubgroup R n) (g : GL (Fin n) R) :
    contragredientWhittaker W (u.1 * g) =
      (genericUnipotentChar n ψ u)⁻¹ • contragredientWhittaker W g := by
  let u' : maxUnipotentSubgroup R n :=
    ⟨longestWeylGL R n * glOuterInvolution R n u.1 * longestWeylGL R n,
      longestWeylGL_mul_glOuterInvolution_mem_maxUnipotent u⟩
  rw [contragredientWhittaker_apply, show longestWeylGL R n * glOuterInvolution R n (u.1 * g) =
      u'.1 * (longestWeylGL R n * glOuterInvolution R n g) by
    simp only [u', map_mul, mul_assoc, ← mul_assoc (longestWeylGL R n) (longestWeylGL R n),
      longestWeylGL_mul_self, one_mul],
    hW u', contragredientWhittaker_apply, genericUnipotentChar_apply, genericUnipotentChar_apply,
    superdiagSum_longestWeylGL_mul_glOuterInvolution u, AddChar.map_neg_eq_inv]

/-- Multiplicative-homomorphism form of `AutomorphicForm.contragredientWhittaker_unipotent_mul`,
specializing to complex-valued Whittaker functions via `ι : C →* ℂ`. -/
theorem contragredientWhittaker_unipotent_mul_coe {C M : Type*} [CommGroup C] [Monoid M]
    (ι : C →* M) {n : ℕ} (ψ : AddChar R C) {W : GL (Fin n) R → M}
    (hW : ∀ (u : maxUnipotentSubgroup R n) (g : GL (Fin n) R),
      W (u.1 * g) = ι (genericUnipotentChar n ψ u) * W g)
    (u : maxUnipotentSubgroup R n) (g : GL (Fin n) R) :
    contragredientWhittaker W (u.1 * g) =
      ι (genericUnipotentChar n ψ u)⁻¹ * contragredientWhittaker W g := by
  let _ : SMul C M := ⟨fun c x ↦ ι c * x⟩; exact contragredientWhittaker_unipotent_mul ψ hW u g
end ContragredientAPI

/-! ### 3. Last-Two Weyl Swap, Core Reciprocity, and Column-Unipotent Identities -/

private abbrev lastTwoPerm (m : ℕ) : Equiv.Perm (Fin (m + 2)) :=
  Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1))

private lemma lastTwoPerm_castSucc_castSucc {m : ℕ} (i : Fin m) :
    lastTwoPerm m i.castSucc.castSucc = i.castSucc.castSucc :=
  Equiv.swap_apply_of_ne_of_ne (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega)
    (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega)

/-- Weyl transposition matrix $w_{12} \in \mathrm{GL}_{m+2}(R)$ swapping the last two coordinates
`Fin.castSucc (Fin.last m)` and `Fin.last (m + 1)` while fixing all $i < m$. -/
def lastTwoSwapWeyl (R : Type*) [CommRing R] (m : ℕ) : GL (Fin (m + 2)) R where
  val := Matrix.of fun i j : Fin (m + 2) ↦
    if j = Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)) i then 1 else 0
  inv := Matrix.of fun i j : Fin (m + 2) ↦
    if j = Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)) i then 1 else 0
  val_inv := by exact perm_invol_mul_self (lastTwoPerm m) (Equiv.swap_apply_self _ _)
  inv_val := by exact perm_invol_mul_self (lastTwoPerm m) (Equiv.swap_apply_self _ _)

/-- Underlying matrix formula for `AutomorphicForm.lastTwoSwapWeyl`. -/
lemma lastTwoSwapWeyl_def (R : Type*) [CommRing R] (m : ℕ) :
    (lastTwoSwapWeyl R m).val = Matrix.of fun i j : Fin (m + 2) ↦
      if j = Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)) i then 1 else 0 := rfl

@[simp, grind =] lemma lastTwoSwapWeyl_val_apply (R : Type*) [CommRing R] (m : ℕ)
    (i j : Fin (m + 2)) : (lastTwoSwapWeyl R m).val i j =
      if j = Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)) i then 1 else 0 := rfl

/-- The last-two Weyl swap satisfies $w_{12}^2 = 1$. -/
@[simp, grind =] theorem lastTwoSwapWeyl_mul_self (R : Type*) [CommRing R] (m : ℕ) :
    lastTwoSwapWeyl R m * lastTwoSwapWeyl R m = 1 :=
  Units.ext (perm_invol_mul_self (lastTwoPerm m) (Equiv.swap_apply_self _ _))

/-- The last-two Weyl swap is self-inverse: $w_{12}^{-1} = w_{12}$. -/
@[simp, grind =] theorem lastTwoSwapWeyl_inv (R : Type*) [CommRing R] (m : ℕ) :
    (lastTwoSwapWeyl R m)⁻¹ = lastTwoSwapWeyl R m :=
  inv_eq_of_mul_eq_one_right (lastTwoSwapWeyl_mul_self R m)

/-- `AutomorphicForm.lastTwoSwapWeyl` is preserved under ring-homomorphism base change. -/
theorem map_lastTwoSwapWeyl {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) :
    Matrix.GeneralLinearGroup.map f (lastTwoSwapWeyl R m) = lastTwoSwapWeyl S m := by
  apply Units.ext; ext i j; change f ((lastTwoSwapWeyl R m).val i j) = _
  rw [lastTwoSwapWeyl_val_apply, lastTwoSwapWeyl_val_apply]; split_ifs <;> simp

/-- The determinant of `AutomorphicForm.lastTwoSwapWeyl` equals $-1$. -/
@[simp, grind =] theorem det_lastTwoSwapWeyl (R : Type*) [CommRing R] (m : ℕ) :
    Matrix.GeneralLinearGroup.det (lastTwoSwapWeyl R m) = -1 := by
  apply Units.ext; change (lastTwoSwapWeyl R m).val.det = (-1 : R)
  have hsub : (lastTwoSwapWeyl R m).val =
      (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) R).submatrix (lastTwoPerm m) id := by
    ext i j; simp [lastTwoSwapWeyl_val_apply, Matrix.one_apply, eq_comm]
  rw [hsub, Matrix.det_permute, Matrix.det_one, mul_one,
    Equiv.Perm.sign_swap (Fin.castSucc_ne_last (Fin.last m))]; simp

private lemma lastTwoSwapWeyl_conj_val_apply {R : Type*} [CommRing R] {m : ℕ}
    (g : GL (Fin (m + 2)) R) (i j : Fin (m + 2)) :
    (lastTwoSwapWeyl R m * g * lastTwoSwapWeyl R m).val i j =
      g.val (lastTwoPerm m i) (lastTwoPerm m j) :=
  perm_invol_conj_apply (lastTwoPerm m) (Equiv.swap_apply_self _ _) g.val i j

/-- Core Rankin–Selberg reciprocity matrix identity relating central scaling on $\mathrm{GL}_{m+1}$
to last-coordinate inverse scaling conjugated by `AutomorphicForm.lastTwoSwapWeyl` on
$\mathrm{GL}_{m+2}$. -/
theorem mirabolicEmbed_scalar_mul_mirabolicEmbed_eq {R : Type*} [CommRing R] {m : ℕ} (u : Rˣ)
    (h : GL (Fin m) R) : mirabolicEmbed R (m + 1)
        (Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) u * mirabolicEmbed R m h) =
      Matrix.GeneralLinearGroup.scalar (Fin (m + 2)) u * lastTwoSwapWeyl R m *
        mirabolicEmbed R (m + 1) (mirabolicEmbed R m h * diagLastUnit R m u⁻¹) *
        lastTwoSwapWeyl R m := by
  apply Units.ext; ext i j; set g' := mirabolicEmbed R (m + 1)
    (mirabolicEmbed R m h * diagLastUnit R m u⁻¹)
  rw [show Matrix.GeneralLinearGroup.scalar (Fin (m + 2)) u * lastTwoSwapWeyl R m * g' *
        lastTwoSwapWeyl R m = Matrix.GeneralLinearGroup.scalar (Fin (m + 2)) u *
        (lastTwoSwapWeyl R m * g' * lastTwoSwapWeyl R m) by simp only [mul_assoc],
    Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_mul, lastTwoSwapWeyl_conj_val_apply]
  have hi : ∀ a b, (mirabolicEmbed R m h * diagLastUnit R m u⁻¹).val a b =
      (mirabolicEmbed R m h).val a b * (if b = Fin.last m then ((u⁻¹ : Rˣ) : R) else 1) :=
    fun _ _ ↦ by rw [Units.val_mul, diagLastUnit_def, Matrix.mul_diagonal]
  have hl : ∀ a b, (Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) u * mirabolicEmbed R m h).val a b
      = (u : R) * (mirabolicEmbed R m h).val a b := fun _ _ ↦ by
    rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.diagonal_mul]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp only [g', lastTwoPerm, Equiv.swap_apply_right, mirabolicEmbed_val_last_last,
      mirabolicEmbed_val_castSucc_castSucc, hi, ↓reduceIte, one_mul, Units.mul_inv]
  · rename_i j₁; induction j₁ using Fin.lastCases <;>
      simp only [g', lastTwoPerm, Equiv.swap_apply_right, Equiv.swap_apply_left,
        lastTwoPerm_castSucc_castSucc, mirabolicEmbed_val_last_castSucc,
        mirabolicEmbed_val_castSucc_last, mirabolicEmbed_val_castSucc_castSucc, hi,
        Fin.castSucc_ne_last, ↓reduceIte, mul_one, mul_zero]
  · rename_i i₁; induction i₁ using Fin.lastCases <;>
      simp only [g', lastTwoPerm, Equiv.swap_apply_left, Equiv.swap_apply_right,
        lastTwoPerm_castSucc_castSucc, mirabolicEmbed_val_castSucc_last,
        mirabolicEmbed_val_last_castSucc, mirabolicEmbed_val_castSucc_castSucc, hi, ↓reduceIte,
        zero_mul, mul_zero]
  · rename_i i₁ j₁; induction i₁ using Fin.lastCases <;> induction j₁ using Fin.lastCases <;>
      simp only [g', lastTwoPerm, Equiv.swap_apply_left, lastTwoPerm_castSucc_castSucc,
        mirabolicEmbed_val_castSucc_castSucc, mirabolicEmbed_val_last_last,
        mirabolicEmbed_val_last_castSucc, mirabolicEmbed_val_castSucc_last, hl, hi,
        Fin.castSucc_ne_last, ↓reduceIte, mul_one, mul_zero]

/-- Every matrix in the maximal unipotent subgroup $U_n(R)$ has determinant $1$. -/
theorem det_eq_one_of_mem_maxUnipotentSubgroup {R : Type*} [CommRing R] {n : ℕ} {u : GL (Fin n) R}
    (hu : u ∈ maxUnipotentSubgroup R n) : Matrix.GeneralLinearGroup.det u = 1 := by
  rw [maxUnipotentSubgroup_def, mem_blockUnipotentSubgroup_iff] at hu
  apply Units.ext; change u.val.det = 1
  rw [Matrix.det_of_isUpperTriangular (fun i j hij ↦ hu.2.1 i j hij)]
  exact Finset.prod_eq_one fun i _ ↦ by rw [hu.1 i i rfl, Matrix.one_apply_eq]

private lemma mirabolicColMat_mul {R : Type*} [CommRing R] {m : ℕ} (β γ : Fin m → R) :
    (Matrix.of fun i j : Fin (m + 1) ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i j +
      if j = Fin.last m then Fin.lastCases (motive := fun _ ↦ R) 0 β i else 0) *
    (Matrix.of fun i j : Fin (m + 1) ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i j +
      if j = Fin.last m then Fin.lastCases (motive := fun _ ↦ R) 0 γ i else 0) =
    Matrix.of fun i j : Fin (m + 1) ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i j +
      if j = Fin.last m then Fin.lastCases (motive := fun _ ↦ R) 0 (β + γ) i else 0 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.one_apply, Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last _), add_comm]

/-- Mirabolic column-unipotent matrix $\begin{pmatrix} I_m & \beta \\ 0 & 1 \end{pmatrix} \in
\mathrm{GL}_{m+1}(R)$. -/
def mirabolicColUnipotent (R : Type*) [CommRing R] {m : ℕ} (β : Fin m → R) :
    GL (Fin (m + 1)) R where
  val := Matrix.of fun i j : Fin (m + 1) ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i j +
    if j = Fin.last m then Fin.lastCases (motive := fun _ ↦ R) 0 β i else 0
  inv := Matrix.of fun i j : Fin (m + 1) ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i j +
    if j = Fin.last m then Fin.lastCases (motive := fun _ ↦ R) 0 (-β) i else 0
  val_inv := by
    rw [mirabolicColMat_mul, add_neg_cancel]; ext i j; induction i using Fin.lastCases <;> simp
  inv_val := by
    rw [mirabolicColMat_mul, neg_add_cancel]; ext i j; induction i using Fin.lastCases <;> simp

/-- Penultimate-column unipotent shift matrix in $\mathrm{GL}_{m+2}(R)$ placing $\beta \in R^m$
in column $m$ and rows $i < m$. -/
def penultimateColUnipotent (R : Type*) [CommRing R] {m : ℕ} (β : Fin m → R) :
    GL (Fin (m + 2)) R := mirabolicEmbed R (m + 1) (mirabolicColUnipotent R β)

/-- Last-column unipotent shift matrix in $\mathrm{GL}_{m+2}(R)$ placing $\beta \in R^m$ in column
$m + 1$ and rows $i < m$. -/
def lastColUnipotent (R : Type*) [CommRing R] {m : ℕ} (β : Fin m → R) : GL (Fin (m + 2)) R :=
  mirabolicColUnipotent R (Fin.lastCases (motive := fun _ ↦ R) 0 β)

section ColumnUnipotentAPI
variable {R : Type*} [CommRing R]

/-- Underlying matrix formula for `AutomorphicForm.mirabolicColUnipotent`. -/
lemma mirabolicColUnipotent_def {m : ℕ} (β : Fin m → R) :
    (mirabolicColUnipotent R β).val = Matrix.of fun i j : Fin (m + 1) ↦
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i j +
        if j = Fin.last m then Fin.lastCases (motive := fun _ ↦ R) 0 β i else 0 := rfl

@[simp, grind =] lemma mirabolicColUnipotent_val_apply {m : ℕ} (β : Fin m → R)
    (i j : Fin (m + 1)) : (mirabolicColUnipotent R β).val i j =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i j +
        if j = Fin.last m then Fin.lastCases (motive := fun _ ↦ R) 0 β i else 0 := rfl

@[simp, grind =] lemma mirabolicColUnipotent_zero (m : ℕ) :
    mirabolicColUnipotent R (0 : Fin m → R) = 1 := by
  apply Units.ext; ext i j; induction i using Fin.lastCases <;> simp

@[simp, grind =] lemma mirabolicColUnipotent_mul {m : ℕ} (β γ : Fin m → R) :
    mirabolicColUnipotent R β * mirabolicColUnipotent R γ = mirabolicColUnipotent R (β + γ) :=
  Units.ext (mirabolicColMat_mul β γ)

@[simp, grind =] lemma mirabolicColUnipotent_inv {m : ℕ} (β : Fin m → R) :
    (mirabolicColUnipotent R β)⁻¹ = mirabolicColUnipotent R (-β) :=
  inv_eq_of_mul_eq_one_right (by rw [mirabolicColUnipotent_mul, add_neg_cancel,
    mirabolicColUnipotent_zero])

/-- Every `AutomorphicForm.mirabolicColUnipotent` matrix lies in $U_{m+1}(R)$. -/
theorem mem_maxUnipotentSubgroup_mirabolicColUnipotent {m : ℕ} (β : Fin m → R) :
    mirabolicColUnipotent R β ∈ maxUnipotentSubgroup R (m + 1) := by
  rw [maxUnipotentSubgroup_def, mem_blockUnipotentSubgroup_iff, mirabolicColUnipotent_inv]
  have hchk : ∀ γ : Fin m → R,
      (∀ i j, i = j → (mirabolicColUnipotent R γ).val i j = (1 : Matrix _ _ R) i j) ∧
      (∀ i j, j < i → (mirabolicColUnipotent R γ).val i j = 0) := fun γ ↦
    ⟨fun i j hij ↦ by
      subst hij; rw [mirabolicColUnipotent_val_apply]; split_ifs with h <;> simp [h],
     fun i j hij ↦ by
      rw [mirabolicColUnipotent_val_apply, Matrix.one_apply_ne (ne_of_gt hij), zero_add]
      split_ifs with h; · subst h; exact absurd (Fin.le_last i) (not_le_of_gt hij)
      · rfl⟩
  exact ⟨(hchk β).1, (hchk β).2, (hchk (-β)).1, (hchk (-β)).2⟩

@[simp, grind =] lemma det_mirabolicColUnipotent {m : ℕ} (β : Fin m → R) :
    Matrix.GeneralLinearGroup.det (mirabolicColUnipotent R β) = 1 :=
  det_eq_one_of_mem_maxUnipotentSubgroup (mem_maxUnipotentSubgroup_mirabolicColUnipotent β)

/-- Definitional formula for `AutomorphicForm.penultimateColUnipotent`. -/
lemma penultimateColUnipotent_def {m : ℕ} (β : Fin m → R) :
    penultimateColUnipotent R β = mirabolicEmbed R (m + 1) (mirabolicColUnipotent R β) := rfl

@[simp, grind =] lemma mirabolicEmbed_mirabolicColUnipotent {m : ℕ} (β : Fin m → R) :
    mirabolicEmbed R (m + 1) (mirabolicColUnipotent R β) = penultimateColUnipotent R β := rfl

@[simp, grind =] lemma penultimateColUnipotent_val_apply {m : ℕ} (β : Fin m → R)
    (i j : Fin (m + 2)) : (penultimateColUnipotent R β).val i j =
      (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) R) i j +
        if j = Fin.castSucc (Fin.last m) then
          Fin.lastCases (motive := fun _ ↦ R) 0 (Fin.lastCases (motive := fun _ ↦ R) 0 β) i
        else 0 := by
  rw [penultimateColUnipotent_def]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · rw [mirabolicEmbed_val_last_last]; simp [Ne.symm (Fin.castSucc_ne_last _)]
  · rename_i j₁; rw [mirabolicEmbed_val_last_castSucc]
    induction j₁ using Fin.lastCases <;> simp [Ne.symm (Fin.castSucc_ne_last _)]
  · rename_i i₁; rw [mirabolicEmbed_val_castSucc_last]
    induction i₁ using Fin.lastCases <;>
      simp [Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last _)]
  · rename_i i₁ j₁; rw [mirabolicEmbed_val_castSucc_castSucc, mirabolicColUnipotent_val_apply]
    induction i₁ using Fin.lastCases <;> induction j₁ using Fin.lastCases <;>
      simp [Matrix.one_apply, Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last _)]

@[simp, grind =] lemma penultimateColUnipotent_zero (m : ℕ) :
    penultimateColUnipotent R (0 : Fin m → R) = 1 := by
  rw [penultimateColUnipotent_def, mirabolicColUnipotent_zero, map_one]

@[simp, grind =] lemma penultimateColUnipotent_mul {m : ℕ} (β γ : Fin m → R) :
    penultimateColUnipotent R β * penultimateColUnipotent R γ =
      penultimateColUnipotent R (β + γ) := by
  rw [penultimateColUnipotent_def, penultimateColUnipotent_def, ← map_mul,
    mirabolicColUnipotent_mul, penultimateColUnipotent_def]

@[simp, grind =] lemma penultimateColUnipotent_inv {m : ℕ} (β : Fin m → R) :
    (penultimateColUnipotent R β)⁻¹ = penultimateColUnipotent R (-β) := by
  rw [penultimateColUnipotent_def, ← map_inv, mirabolicColUnipotent_inv,
    penultimateColUnipotent_def]

/-- Every `AutomorphicForm.penultimateColUnipotent` matrix lies in $U_{m+2}(R)$. -/
theorem mem_maxUnipotentSubgroup_penultimateColUnipotent {m : ℕ} (β : Fin m → R) :
    penultimateColUnipotent R β ∈ maxUnipotentSubgroup R (m + 2) := by
  have hu := mem_maxUnipotentSubgroup_mirabolicColUnipotent β
  rw [maxUnipotentSubgroup_def, mem_blockUnipotentSubgroup_iff] at hu ⊢
  have hm : ∀ g : GL (Fin (m + 1)) R,
      (∀ i j, i = j → g.val i j = (1 : Matrix _ _ R) i j) → (∀ i j, j < i → g.val i j = 0) →
      (∀ i j, i = j → (mirabolicEmbed R (m + 1) g).val i j = (1 : Matrix _ _ R) i j) ∧
      (∀ i j, j < i → (mirabolicEmbed R (m + 1) g).val i j = 0) := fun g hd hl ↦
    ⟨fun i j hij ↦ by subst hij; induction i using Fin.lastCases <;> simp [hd _ _ rfl],
     fun i j hij ↦ by
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · exact absurd hij (lt_irrefl _)
      · simp
      · rename_i i₁; exact absurd (Fin.castSucc_lt_last i₁) (not_lt_of_gt hij)
      · rename_i i₁ j₁; simp [hl i₁ j₁ (Fin.castSucc_lt_castSucc_iff.mp hij)]⟩
  rw [penultimateColUnipotent_def, ← map_inv]
  exact ⟨(hm _ hu.1 hu.2.1).1, (hm _ hu.1 hu.2.1).2,
    (hm _ hu.2.2.1 hu.2.2.2).1, (hm _ hu.2.2.1 hu.2.2.2).2⟩

@[simp, grind =] lemma det_penultimateColUnipotent {m : ℕ} (β : Fin m → R) :
    Matrix.GeneralLinearGroup.det (penultimateColUnipotent R β) = 1 := by
  rw [penultimateColUnipotent_def, det_mirabolicEmbed, det_mirabolicColUnipotent]

/-- Definitional formula for `AutomorphicForm.lastColUnipotent`. -/
lemma lastColUnipotent_def {m : ℕ} (β : Fin m → R) :
    lastColUnipotent R β = mirabolicColUnipotent R (Fin.lastCases (motive := fun _ ↦ R) 0 β) := rfl

@[simp, grind =] lemma lastColUnipotent_val_apply {m : ℕ} (β : Fin m → R) (i j : Fin (m + 2)) :
    (lastColUnipotent R β).val i j = (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) R) i j +
      if j = Fin.last (m + 1) then
        Fin.lastCases (motive := fun _ ↦ R) 0 (Fin.lastCases (motive := fun _ ↦ R) 0 β) i else 0 :=
  rfl

@[simp, grind =] lemma lastColUnipotent_zero (m : ℕ) :
    lastColUnipotent R (0 : Fin m → R) = 1 := by
  rw [lastColUnipotent_def, show (Fin.lastCases (motive := fun _ ↦ R) 0 (0 : Fin m → R)) = 0 by
    ext i; induction i using Fin.lastCases <;> simp, mirabolicColUnipotent_zero]

@[simp, grind =] lemma lastColUnipotent_mul {m : ℕ} (β γ : Fin m → R) :
    lastColUnipotent R β * lastColUnipotent R γ = lastColUnipotent R (β + γ) := by
  rw [lastColUnipotent_def, lastColUnipotent_def, mirabolicColUnipotent_mul, lastColUnipotent_def]
  congr 1; ext i; induction i using Fin.lastCases <;> simp

@[simp, grind =] lemma lastColUnipotent_inv {m : ℕ} (β : Fin m → R) :
    (lastColUnipotent R β)⁻¹ = lastColUnipotent R (-β) :=
  inv_eq_of_mul_eq_one_right (by rw [lastColUnipotent_mul, add_neg_cancel, lastColUnipotent_zero])

/-- Every `AutomorphicForm.lastColUnipotent` matrix lies in $U_{m+2}(R)$. -/
theorem mem_maxUnipotentSubgroup_lastColUnipotent {m : ℕ} (β : Fin m → R) :
    lastColUnipotent R β ∈ maxUnipotentSubgroup R (m + 2) :=
  mem_maxUnipotentSubgroup_mirabolicColUnipotent _

@[simp, grind =] lemma det_lastColUnipotent {m : ℕ} (β : Fin m → R) :
    Matrix.GeneralLinearGroup.det (lastColUnipotent R β) = 1 := det_mirabolicColUnipotent _

/-- Conjugating `AutomorphicForm.penultimateColUnipotent` by $w_{12}$ gives
`AutomorphicForm.lastColUnipotent`. -/
@[simp, grind =] theorem lastTwoSwapWeyl_conj_penultimateColUnipotent {m : ℕ} (β : Fin m → R) :
    lastTwoSwapWeyl R m * penultimateColUnipotent R β * lastTwoSwapWeyl R m =
      lastColUnipotent R β := by
  apply Units.ext; ext i j
  rw [lastTwoSwapWeyl_conj_val_apply, penultimateColUnipotent_val_apply, lastColUnipotent_val_apply]
  have hcol : lastTwoPerm m j = Fin.castSucc (Fin.last m) ↔ j = Fin.last (m + 1) :=
    ⟨fun h ↦ by
      rw [← Equiv.swap_apply_self (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)) j,
        show Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)) j =
          Fin.castSucc (Fin.last m) from h, Equiv.swap_apply_left],
     fun h ↦ h ▸ Equiv.swap_apply_right _ _⟩
  have hrow : Fin.lastCases (motive := fun _ ↦ R) 0
      (Fin.lastCases (motive := fun _ ↦ R) 0 β) (lastTwoPerm m i) =
      Fin.lastCases (motive := fun _ ↦ R) 0 (Fin.lastCases (motive := fun _ ↦ R) 0 β) i := by
    induction i using Fin.lastCases with
    | last => simp [lastTwoPerm, Equiv.swap_apply_right]
    | cast i₁ => induction i₁ using Fin.lastCases <;>
        simp [lastTwoPerm, Equiv.swap_apply_left, lastTwoPerm_castSucc_castSucc]
  simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, hcol, hrow]

/-- Conjugating `AutomorphicForm.lastColUnipotent` by $w_{12}$ gives
`AutomorphicForm.penultimateColUnipotent`. -/
@[simp, grind =] theorem lastTwoSwapWeyl_conj_lastColUnipotent {m : ℕ} (β : Fin m → R) :
    lastTwoSwapWeyl R m * lastColUnipotent R β * lastTwoSwapWeyl R m =
      penultimateColUnipotent R β := by
  rw [← lastTwoSwapWeyl_conj_penultimateColUnipotent, mul_assoc, mul_assoc,
    lastTwoSwapWeyl_mul_self, mul_one, ← mul_assoc, lastTwoSwapWeyl_mul_self, one_mul]

/-- Commutation law $\mathrm{diag}(h, 1)\, u_{\mathrm{col}}(\beta) =
u_{\mathrm{col}}(h \beta)\, \mathrm{diag}(h, 1)$ in $\mathrm{GL}_{n+1}(R)$. -/
theorem mirabolicEmbed_mul_mirabolicColUnipotent {n : ℕ} (h : GL (Fin n) R) (β : Fin n → R) :
    mirabolicEmbed R n h * mirabolicColUnipotent R β =
      mirabolicColUnipotent R (h.val *ᵥ β) * mirabolicEmbed R n h := by
  apply Units.ext; ext i j; rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.one_apply, Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last _),
      Matrix.mulVec, dotProduct]

/-- Superdiagonal sum of `AutomorphicForm.mirabolicColUnipotent` in $\mathrm{GL}_{m+2}(R)$ equals
its last coordinate $\beta_m$. -/
@[simp, grind =] theorem superdiagSum_mirabolicColUnipotent {m : ℕ} (β : Fin (m + 1) → R) :
    superdiagSum (mirabolicColUnipotent R β).val = β (Fin.last m) := by
  rw [superdiagSum_def]
  have hterm : ∀ i : Fin (m + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) ↦ j.1 = i.1 + 1),
      (mirabolicColUnipotent R β).val i j =
      if i = Fin.castSucc (Fin.last m) then β (Fin.last m) else 0 := fun i ↦ by
    induction i using Fin.lastCases with
    | last =>
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm (Fin.castSucc_ne_last _)))]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hlt := j.2; have hv := (Finset.mem_filter.mp hj).2; simp at hv; omega
    | cast i₁ =>
      induction i₁ using Fin.lastCases with
      | last =>
        have hflt : Finset.univ.filter (fun j : Fin (m + 2) ↦
            j.1 = (Fin.castSucc (Fin.last m)).1 + 1) = {Fin.last (m + 1)} := by
          ext j; simp [Fin.ext_iff]
        rw [hflt, Finset.sum_singleton, mirabolicColUnipotent_val_apply,
          Matrix.one_apply_ne (Fin.castSucc_ne_last _)]; simp
      | cast i₂ =>
        rw [ite_eq_right_iff.mpr (fun h ↦
          absurd h (fun e ↦ Fin.castSucc_ne_last i₂ (Fin.castSucc_injective _ e)))]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjv : j.1 = i₂.1 + 1 := by simpa [Fin.val_castSucc] using (Finset.mem_filter.mp hj).2
        rw [mirabolicColUnipotent_val_apply,
          Matrix.one_apply_ne (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega),
          ite_eq_right_iff.mpr (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega),
          add_zero]
  simp_rw [hterm]; simp

/-- Left-unipotent commutation and superdiagonal sum for `AutomorphicForm.mirabolicColUnipotent`
on $\mathrm{GL}_{m+2}(R)$. -/
theorem exists_unipotent_mul_mirabolicEmbed_eq_mul_mirabolicColUnipotent {m : ℕ}
    (h : GL (Fin (m + 1)) R) (β : Fin (m + 1) → R) :
    ∃ u : maxUnipotentSubgroup R (m + 2),
      mirabolicEmbed R (m + 1) h * mirabolicColUnipotent R β = u.1 * mirabolicEmbed R (m + 1) h ∧
        superdiagSum u.1.val = ∑ i : Fin (m + 1), h.val (Fin.last m) i * β i :=
  ⟨⟨mirabolicColUnipotent R (h.val *ᵥ β), mem_maxUnipotentSubgroup_mirabolicColUnipotent _⟩,
    mirabolicEmbed_mul_mirabolicColUnipotent h β, by
      rw [superdiagSum_mirabolicColUnipotent, Matrix.mulVec, dotProduct]⟩

/-- Left-unipotent commutation and superdiagonal sum for `AutomorphicForm.lastColUnipotent` on
$\mathrm{GL}_{m+2}(R)$. -/
theorem exists_unipotent_mul_mirabolicEmbed_eq_mul_lastColUnipotent {m : ℕ}
    (h : GL (Fin (m + 1)) R) (β : Fin m → R) :
    ∃ u : maxUnipotentSubgroup R (m + 2),
      mirabolicEmbed R (m + 1) h * lastColUnipotent R β = u.1 * mirabolicEmbed R (m + 1) h ∧
        superdiagSum u.1.val = ∑ i : Fin m, h.val (Fin.last m) i.castSucc * β i := by
  rw [lastColUnipotent_def]
  obtain ⟨u, hcomm, hsum⟩ := exists_unipotent_mul_mirabolicEmbed_eq_mul_mirabolicColUnipotent h
    (Fin.lastCases (motive := fun _ ↦ R) 0 β)
  exact ⟨u, hcomm, by rw [hsum, Fin.sum_univ_castSucc]; simp⟩
end ColumnUnipotentAPI

/-! ### 4. Mirabolic Congruence Subgroup $K_0(I)$ and Bottom-Row Iwasawa Factorization -/

/-- Mirabolic congruence subgroup $K_0(I) \le \mathrm{GL}_{n+1}(R)$ consisting of matrices whose
first $n$ entries in the bottom row lie in the ideal $I$. -/
def mirabolicCongruenceSubgroup {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    Subgroup (GL (Fin (n + 1)) R) where
  carrier := {k | ∀ i : Fin n, k.val (Fin.last n) i.castSucc ∈ I}
  one_mem' i := by
    change (1 : Matrix _ _ R) (Fin.last n) i.castSucc ∈ I
    rw [Matrix.one_apply_ne (Ne.symm (Fin.castSucc_ne_last i))]; exact I.zero_mem
  mul_mem' {a b} ha hb i := by
    change (a.val * b.val) (Fin.last n) i.castSucc ∈ I; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    exact I.add_mem (I.sum_mem fun j _ ↦ I.mul_mem_right _ (ha j)) (I.mul_mem_left _ (hb i))
  inv_mem' {k} hk i := by
    set x := k.val (Fin.last n) (Fin.last n); set y := (k⁻¹).val (Fin.last n) (Fin.last n)
    have hlast : (k.val * (k⁻¹).val) (Fin.last n) (Fin.last n) = 1 := by
      rw [Units.mul_inv, Matrix.one_apply_eq]
    have hoff : (k.val * (k⁻¹).val) (Fin.last n) i.castSucc = 0 := by
      rw [Units.mul_inv, Matrix.one_apply_ne (Ne.symm (Fin.castSucc_ne_last i))]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at hlast hoff
    have h1 : 1 - x * y ∈ I := by
      rw [show 1 - x * y = ∑ j : Fin n, k.val (Fin.last n) j.castSucc *
        (k⁻¹).val j.castSucc (Fin.last n) by rw [← hlast]; ring]
      exact I.sum_mem fun j _ ↦ I.mul_mem_right _ (hk j)
    have h2 : x * (k⁻¹).val (Fin.last n) i.castSucc ∈ I := by
      rw [eq_neg_of_add_eq_zero_right hoff]
      exact I.neg_mem (I.sum_mem fun j _ ↦ I.mul_mem_right _ (hk j))
    rw [show (k⁻¹).val (Fin.last n) i.castSucc =
      (1 - x * y) * (k⁻¹).val (Fin.last n) i.castSucc + y * (x * (k⁻¹).val (Fin.last n) i.castSucc)
      by ring]
    exact I.add_mem (I.mul_mem_right _ h1) (I.mul_mem_left _ h2)

/-- Carrier formula for `AutomorphicForm.mirabolicCongruenceSubgroup`. -/
lemma mirabolicCongruenceSubgroup_def {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    (mirabolicCongruenceSubgroup I n : Set (GL (Fin (n + 1)) R)) =
      {k | ∀ i : Fin n, k.val (Fin.last n) i.castSucc ∈ I} := rfl

@[simp, grind =] lemma mem_mirabolicCongruenceSubgroup_iff {R : Type*} [CommRing R] {I : Ideal R}
    {n : ℕ} {k : GL (Fin (n + 1)) R} :
    k ∈ mirabolicCongruenceSubgroup I n ↔ ∀ i : Fin n, k.val (Fin.last n) i.castSucc ∈ I := Iff.rfl

/-- For the unit ideal $I = \top$, $K_0(\top) = \mathrm{GL}_{n+1}(R)$. -/
@[simp, grind =] theorem mirabolicCongruenceSubgroup_top (R : Type*) [CommRing R] (n : ℕ) :
    mirabolicCongruenceSubgroup (⊤ : Ideal R) n = ⊤ := eq_top_iff.mpr fun _ _ _ ↦ trivial

/-- `AutomorphicForm.mirabolicCongruenceSubgroup` is monotone in the ideal $I$. -/
theorem mirabolicCongruenceSubgroup_mono (R : Type*) [CommRing R] (n : ℕ) :
    Monotone (fun I : Ideal R ↦ mirabolicCongruenceSubgroup I n) := fun _ _ hIJ _ hk i ↦ hIJ (hk i)

/-- For a fixed ideal $I$, the congruence tower $m \mapsto K_0(I^m)$ is antitone in the exponent
$m \in \mathbb{N}$. -/
theorem mirabolicCongruenceSubgroup_antitone {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) :
    Antitone (fun m : ℕ ↦ mirabolicCongruenceSubgroup (I ^ m) n) :=
  fun _ _ hmn ↦ mirabolicCongruenceSubgroup_mono R n (Ideal.pow_le_pow_right hmn)

/-- For any proper ideal $I \ne \top$ and rank $m + 2 \ge 2$, the last-two Weyl swap $w_{12}$
does not lie in $K_0(I)$. -/
theorem lastTwoSwapWeyl_not_mem_mirabolicCongruenceSubgroup {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ≠ ⊤) (m : ℕ) : lastTwoSwapWeyl R m ∉ mirabolicCongruenceSubgroup I (m + 1) := by
  intro hmem; have h1 := hmem (Fin.last m)
  rw [lastTwoSwapWeyl_val_apply, Equiv.swap_apply_right, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    at h1
  exact hI (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)

/-- Explicit block-coordinate bijection $K_0(\bot) \simeq \mathrm{GL}_n(R) \times R^n \times
R^\times$ for the mirabolic parabolic subgroup over any commutative ring $R$. -/
def mirabolicCongruenceBotEquiv (R : Type*) [CommRing R] (n : ℕ) :
    mirabolicCongruenceSubgroup (⊥ : Ideal R) n ≃ GL (Fin n) R × (Fin n → R) × Rˣ where
  toFun k :=
    let hk0 : ∀ g ∈ mirabolicCongruenceSubgroup (⊥ : Ideal R) n,
        ∀ j : Fin n, g.val (Fin.last n) j.castSucc = 0 := fun _ hg j ↦ Ideal.mem_bot.mp (hg j)
    let hki := (mirabolicCongruenceSubgroup (⊥ : Ideal R) n).inv_mem k.2
    ({ val := Matrix.of fun i j ↦ k.1.val i.castSucc j.castSucc
       inv := Matrix.of fun i j ↦ (k.1⁻¹).val i.castSucc j.castSucc
       val_inv := by
         ext i j; have h := congrArg (fun M : Matrix _ _ R ↦ M i.castSucc j.castSucc) k.1.mul_inv
         rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hk0 _ hki j, mul_zero, add_zero] at h
         simpa [Matrix.mul_apply, Matrix.one_apply] using h
       inv_val := by
         ext i j; have h := congrArg (fun M : Matrix _ _ R ↦ M i.castSucc j.castSucc) k.1.inv_mul
         rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hk0 _ k.2 j, mul_zero, add_zero] at h
         simpa [Matrix.mul_apply, Matrix.one_apply] using h },
     fun i ↦ k.1.val i.castSucc (Fin.last n),
     { val := k.1.val (Fin.last n) (Fin.last n), inv := (k.1⁻¹).val (Fin.last n) (Fin.last n)
       val_inv := by
         have h := congrArg (fun M : Matrix _ _ R ↦ M (Fin.last n) (Fin.last n)) k.1.mul_inv
         rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply_eq,
           Finset.sum_eq_zero fun l _ ↦ by rw [hk0 _ k.2 l, zero_mul], zero_add] at h; exact h
       inv_val := by
         have h := congrArg (fun M : Matrix _ _ R ↦ M (Fin.last n) (Fin.last n)) k.1.inv_mul
         rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply_eq,
           Finset.sum_eq_zero fun l _ ↦ by rw [hk0 _ hki l, zero_mul], zero_add] at h; exact h })
  invFun p :=
    let A := p.1; let b := p.2.1; let d := p.2.2
    let b' : Fin n → R := -(((d⁻¹ : Rˣ) : R) • ((A⁻¹).val *ᵥ b))
    ⟨{ val := Matrix.of fun i j ↦ Fin.lastCases (motive := fun _ ↦ R)
           (Fin.lastCases (motive := fun _ ↦ R) (d : R) (fun _ ↦ 0) j)
           (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) (b i') (fun j' ↦ A.val i' j') j) i
       inv := Matrix.of fun i j ↦ Fin.lastCases (motive := fun _ ↦ R)
           (Fin.lastCases (motive := fun _ ↦ R) ((d⁻¹ : Rˣ) : R) (fun _ ↦ 0) j)
           (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) (b' i') (fun j' ↦ (A⁻¹).val i' j') j) i
       val_inv := by
         rw [blockUpper_mul, Units.mul_inv, Units.mul_inv, show A.val *ᵥ b' + ((d⁻¹ : Rˣ) : R) • b =
           0 by simp only [b', Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
             Units.mul_inv, Matrix.one_mulVec, neg_add_cancel]]; exact blockUpper_one R n
       inv_val := by
         rw [blockUpper_mul, Units.inv_mul, Units.inv_mul, show (A⁻¹).val *ᵥ b + (d : R) • b' = 0 by
           simp only [b', smul_neg, smul_smul, Units.mul_inv, one_smul, add_neg_cancel]]
         exact blockUpper_one R n }, fun _ ↦ by simp⟩
  left_inv k := Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [Ideal.mem_bot.mp (k.2 _)]
  right_inv := fun ⟨A, b, d⟩ ↦ Prod.ext (Units.ext <| Matrix.ext fun _ _ ↦ by simp)
    (Prod.ext (funext fun _ ↦ by simp) (Units.ext <| by simp))

private lemma geom_sum_mul_sub_one_nat (q n : ℕ) (hq : 1 ≤ q) :
    (∑ i : Fin (n + 1), q ^ i.1) * (q - 1) = q ^ (n + 1) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, add_mul]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
    have hq1 : 1 ≤ q ^ (n + 1) := Nat.one_le_pow _ _ hq
    have hq2 : q ^ (n + 1) ≤ q ^ (n + 1 + 1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hq
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]; omega

/-- Exact index $[\mathrm{GL}_{n+1}(K) : K_0(\bot)] = \sum_{i=0}^{n} |K|^i = |\mathbb{P}^n(K)|$
over any finite field $K$. -/
theorem mirabolicCongruenceSubgroup_bot_index (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    (mirabolicCongruenceSubgroup (⊥ : Ideal K) n).index =
      ∑ i : Fin (n + 1), (Fintype.card K) ^ i.1 := by
  set H := mirabolicCongruenceSubgroup (⊥ : Ideal K) n; set q := Fintype.card K
  have hcardH : Nat.card H = Nat.card (GL (Fin n) K) * (q ^ n * (q - 1)) := by
    rw [Nat.card_congr (mirabolicCongruenceBotEquiv K n), Nat.card_prod, Nat.card_prod,
      Nat.card_fun, Nat.card_units]; simp [Nat.card_eq_fintype_card, q]
  have hcardG : Nat.card (GL (Fin (n + 1)) K) = (∑ i : Fin (n + 1), q ^ i.1) * Nat.card H := by
    rw [hcardH, Matrix.card_GL_field (n + 1), Matrix.card_GL_field n, Fin.prod_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    have hprod : ∏ j : Fin n, (q ^ (n + 1) - q ^ (j.1 + 1)) =
        q ^ n * ∏ j : Fin n, (q ^ n - q ^ j.1) := by
      simp_rw [show ∀ j : Fin n, q ^ (n + 1) - q ^ (j.1 + 1) = q * (q ^ n - q ^ j.1) from
        fun j ↦ by rw [pow_succ', pow_succ', ← Nat.mul_sub], Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod, ← geom_sum_mul_sub_one_nat q n Fintype.card_pos]; ring
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (H.index_mul_card.trans hcardG)

/-- Over any finite field $K$, the index of $K_0(\bot)$ in $\mathrm{GL}_2(K)$ equals $|K| + 1$. -/
theorem mirabolicCongruenceSubgroup_bot_index_fin_two (K : Type*) [Field K] [Fintype K] :
    (mirabolicCongruenceSubgroup (⊥ : Ideal K) 1).index = Fintype.card K + 1 := by
  rw [mirabolicCongruenceSubgroup_bot_index, Fin.sum_univ_two]; simp [add_comm]

/-- Concrete witness over $\mathbb{F}_2 = \mathrm{ZMod}\,2$: $[\mathrm{GL}_2(\mathbb{F}_2) :
K_0(\bot)] = 3$. -/
theorem mirabolicCongruenceSubgroup_bot_index_zmod_two :
    (mirabolicCongruenceSubgroup (⊥ : Ideal (ZMod 2)) 1).index = 3 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [mirabolicCongruenceSubgroup_bot_index_fin_two, ZMod.card]

section IwasawaBottomRow
variable {R : Type*} [CommRing R]

private lemma bottomRow_mul {n : ℕ} {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hM : ∀ i : Fin n, M (Fin.last n) i.castSucc = 0) (j : Fin (n + 1)) :
    (M * N) (Fin.last n) j = M (Fin.last n) (Fin.last n) * N (Fin.last n) j := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc,
    Finset.sum_eq_zero fun i _ ↦ by rw [hM i, zero_mul], zero_add]

/-- Iwasawa bottom-row factorization lemma: for central scalar $z$, unipotent $u \in U_{n+1}(R)$,
diagonal $a$ with $a_{n, n} = 1$, and any $k \in \mathrm{GL}_{n+1}(R)$, the bottom row of
$z u a k$ equals $z$ times the bottom row of $k$. -/
theorem iwasawa_bottomRow_apply {n : ℕ} (z : Rˣ) (u : maxUnipotentSubgroup R (n + 1))
    {a : GL (Fin (n + 1)) R} (ha_diag : a.val.IsDiag)
    (ha_last : a.val (Fin.last n) (Fin.last n) = 1) (k : GL (Fin (n + 1)) R) (j : Fin (n + 1)) :
    (Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) z * u.1 * a * k).val (Fin.last n) j =
      (z : R) * k.val (Fin.last n) j := by
  set u₀ : GL (Fin (n + 1)) R := u.1; have hu : u₀ ∈ maxUnipotentSubgroup R (n + 1) := u.2
  rw [maxUnipotentSubgroup_def, mem_blockUnipotentSubgroup_iff] at hu
  have h1 : ∀ i : Fin n, (Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) z).val
      (Fin.last n) i.castSucc = 0 := fun i ↦ by
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.diagonal_apply_ne _ (Ne.symm (Fin.castSucc_ne_last i))]
  rw [show (Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) z * u₀ * a * k).val =
      (Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) z).val * (u₀.val * (a.val * k.val)) by
    simp [mul_assoc], bottomRow_mul h1,
    bottomRow_mul (fun i ↦ hu.2.1 _ _ (Fin.castSucc_lt_last i)),
    bottomRow_mul (fun i ↦ ha_diag (Ne.symm (Fin.castSucc_ne_last i))),
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    hu.1 (Fin.last n) (Fin.last n) rfl, Matrix.one_apply_eq, ha_last, one_mul, one_mul]

/-- Valuation evaluation on the bottom row of an Iwasawa product $z u a k$. -/
theorem valuation_iwasawa_bottomRow_apply {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]
    (v : Valuation R Γ₀) {n : ℕ} (z : Rˣ) (u : maxUnipotentSubgroup R (n + 1))
    {a : GL (Fin (n + 1)) R} (ha_diag : a.val.IsDiag)
    (ha_last : a.val (Fin.last n) (Fin.last n) = 1) (k : GL (Fin (n + 1)) R) (j : Fin (n + 1)) :
    v ((Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) z * u.1 * a * k).val (Fin.last n) j) =
      v (z : R) * v (k.val (Fin.last n) j) := by
  rw [iwasawa_bottomRow_apply z u ha_diag ha_last k j, map_mul]

/-- Valuation threshold equivalence on the bottom row of $z u a k$: since $z \in R^\times$, the
scalar factor $v(z)$ cancels strictly from valuation inequalities. -/
theorem valuation_iwasawa_bottomRow_le_iff {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation R Γ₀) {n : ℕ} (z : Rˣ) (u : maxUnipotentSubgroup R (n + 1))
    {a : GL (Fin (n + 1)) R} (ha_diag : a.val.IsDiag)
    (ha_last : a.val (Fin.last n) (Fin.last n) = 1) (k : GL (Fin (n + 1)) R)
    (j : Fin (n + 1)) (γ : Γ₀) :
    v ((Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) z * u.1 * a * k).val (Fin.last n) j) ≤
        v (z : R) * γ ↔ v (k.val (Fin.last n) j) ≤ γ := by
  rw [valuation_iwasawa_bottomRow_apply v z u ha_diag ha_last k j]
  have hzne : v (z : R) ≠ 0 := fun h0 ↦ by
    have h1 : v ((z : R) * ((z⁻¹ : Rˣ) : R)) = 1 := by rw [Units.mul_inv, map_one]
    rw [map_mul, h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_le_mul_iff_right₀ (zero_lt_iff.mpr hzne)

/-- Sufficient valuation bound from the split $a_1 = \min(m, \nu)$ and $a_2 = m - a_1$: if
$v(z) \le \gamma^\nu$ and $v(k_{n, j}) \le \gamma^{a_2}$ with $\gamma \le 1$, then
$v((z u a k)_{n, j}) \le \gamma^m$. -/
theorem valuation_iwasawa_bottomRow_le_pow_of_split {Γ₀ : Type*}
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀) {n : ℕ} (z : Rˣ)
    (u : maxUnipotentSubgroup R (n + 1)) {a : GL (Fin (n + 1)) R} (ha_diag : a.val.IsDiag)
    (ha_last : a.val (Fin.last n) (Fin.last n) = 1) (k : GL (Fin (n + 1)) R)
    (j : Fin (n + 1)) {γ : Γ₀} (hγ : γ ≤ 1) (m ν : ℕ)
    (hz : v (z : R) ≤ γ ^ ν) (hk : v (k.val (Fin.last n) j) ≤ γ ^ (m - min m ν)) :
    v ((Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) z * u.1 * a * k).val (Fin.last n) j) ≤
      γ ^ m := by
  rw [valuation_iwasawa_bottomRow_apply v z u ha_diag ha_last k j]
  have hpow : γ ^ ν ≤ γ ^ min m ν := pow_le_pow_of_le_one (zero_le (α := Γ₀)) hγ (min_le_right m ν)
  exact (mul_le_mul' (hz.trans hpow) hk).trans_eq
    (by rw [← pow_add, Nat.add_sub_cancel' (min_le_left m ν)])

/-- Sharp valuation criterion for the split $a_1 = \min(m, \nu)$, $a_2 = m - a_1$: for any
$0 < \gamma \le 1$, any unit $z \in R^\times$ with $v(z) = \gamma^\nu$, and any integral bottom-row
entry $v(k_{n, j}) \le 1$ (including $k_{n, j} = 0$), we have
$v((z u a k)_{n, j}) \le \gamma^m \iff v(k_{n, j}) \le \gamma^{m - \min(m, \nu)}$. -/
theorem valuation_iwasawa_bottomRow_le_pow_iff_split {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀) {n : ℕ} (z : Rˣ)
    (u : maxUnipotentSubgroup R (n + 1)) {a : GL (Fin (n + 1)) R} (ha_diag : a.val.IsDiag)
    (ha_last : a.val (Fin.last n) (Fin.last n) = 1) (k : GL (Fin (n + 1)) R)
    (j : Fin (n + 1)) {γ : Γ₀} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (m ν : ℕ)
    (hz : v (z : R) = γ ^ ν) (hk_le : v (k.val (Fin.last n) j) ≤ 1) :
    v ((Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) z * u.1 * a * k).val (Fin.last n) j) ≤
        γ ^ m ↔ v (k.val (Fin.last n) j) ≤ γ ^ (m - min m ν) := by
  rw [valuation_iwasawa_bottomRow_apply v z u ha_diag ha_last k j, hz]
  by_cases hle : ν ≤ m
  · have hmin : min m ν = ν := min_eq_right hle
    rw [hmin]
    have hpow : γ ^ m = γ ^ ν * γ ^ (m - ν) := by rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hpow]
    exact mul_le_mul_iff_right₀ (pow_pos hγ0 ν)
  · have hmle : m ≤ ν := le_of_not_ge hle
    have hmin : min m ν = m := min_eq_left hmle
    rw [hmin, Nat.sub_self, pow_zero]
    refine ⟨fun _ ↦ hk_le, fun _ ↦ ?_⟩
    have hγpow : γ ^ ν ≤ γ ^ m := pow_le_pow_of_le_one (zero_le (α := Γ₀)) hγ1 hmle
    exact (mul_le_mul_of_nonneg_left hk_le (zero_le (α := Γ₀))).trans (by simpa using hγpow)

/-- Specialization of `AutomorphicForm.valuation_iwasawa_bottomRow_le_pow_iff_split` to integer
valuations $v \colon R \to \mathbb{Z}_{\mathrm{mult}}^0$, covering all integral bottom-row entries
$v(k_{n, j}) \le 1$ including $k_{n, j} = 0$. -/
theorem intValuation_iwasawa_bottomRow_le_iff_split
    (v : Valuation R (WithZero (Multiplicative ℤ))) {n : ℕ} (z : Rˣ)
    (u : maxUnipotentSubgroup R (n + 1)) {a : GL (Fin (n + 1)) R} (ha_diag : a.val.IsDiag)
    (ha_last : a.val (Fin.last n) (Fin.last n) = 1) (k : GL (Fin (n + 1)) R)
    (j : Fin (n + 1)) (m ν : ℕ)
    (hz : v (z : R) = WithZero.coe (Multiplicative.ofAdd (-(ν : ℤ))))
    (hk_le : v (k.val (Fin.last n) j) ≤ 1) :
    v ((Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) z * u.1 * a * k).val (Fin.last n) j) ≤
        WithZero.coe (Multiplicative.ofAdd (-(m : ℤ))) ↔
      v (k.val (Fin.last n) j) ≤
        WithZero.coe (Multiplicative.ofAdd (-((m - min m ν : ℕ) : ℤ))) := by
  let γ : WithZero (Multiplicative ℤ) := WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))
  have hpow : ∀ t : ℕ, γ ^ t = WithZero.coe (Multiplicative.ofAdd (-(t : ℤ))) := fun t ↦ by
    change (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ t = _
    rw [← WithZero.coe_pow, ← ofAdd_nsmul, nsmul_eq_mul]; congr 2; ring
  have hγ1 : γ ≤ 1 := WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by omega))
  rw [← hpow m, ← hpow (m - min m ν)]
  exact valuation_iwasawa_bottomRow_le_pow_iff_split v z u ha_diag ha_last k j
    (WithZero.zero_lt_coe _) hγ1 m ν (by rw [hz, hpow]) hk_le

end IwasawaBottomRow

end AutomorphicForm
