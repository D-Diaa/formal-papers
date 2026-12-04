module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Group.Submonoid.Pointwise
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Submodule
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bernstein–Zelevinsky Mirabolic Functors and the Kirillov Realization

Develops the mirabolic subgroup $P_n(F) = U_{n-1}(F) \rtimes \mathrm{GL}_{n-1}(F)$ (`2 ≤ n`), the
Whittaker character $\psi_N : N_n(F) \to C^\times$, the Bernstein–Zelevinsky functors
$\Psi^-, \Psi^+, \Phi^-, \Phi^+$ and exact filtration, Bernstein's faithful Kirillov realization,
inclusion of compactly supported coset functions, constant-$1$ Laurent polynomial test vectors
avoiding every finite set of poles, ground realizations over $\mathbb{Q}$, and sharpness examples.

## Main declarations

* `mirabolicSubgroup`, `mirabolicLeviProj`, `mirabolicLeviInclusion`, `mirabolicUnipotentCol`,
  `mirabolic_semidirect_decomp`, `mirabolic_levi_comm_unipotentCol`, `whittakerGenericChar`.
* `bzPsiMinusRep`, `bzPsiPlusRep`, `bzPsiAdjunctionEquiv`, `bzPhiMinusRep`, `bzPhiPlusRep`,
  `mirabolicTwistedDualEquiv`, `MirabolicFiltration`, `finrank_exactMirabolicFiltration`.
* `kirillovMap`, `bernstein_kirillov_injective`, `KirillovRealization`, `compactCosetSubmodule`,
  `constantOneTestVector`, `universal_pole_avoidance_finset`, `eulerDenominator_pole_genuine`.
* `steinbergMirabolicFiltrationQ`, `cuspidalF3KirillovQ`, `principalSeriesKirillovQ`,
  `signGL2ZMod2Rep`, `sharpness_trivialGLRep_gl3_zmod2`, `compactCoset_lt_principalRange`.

## References

* I. N. Bernstein and A. V. Zelevinsky (1976), Russian Math. Surveys **31**(3), 1–68, §5 & Thm. 4.9.
* I. N. Bernstein and A. V. Zelevinsky (1977), Ann. Sci. ÉNS (4) **10**, 441–472, §§3–4.
* J. N. Bernstein (1984), Lecture Notes in Math. **1041**, Springer, 50–102, §5 & Theorem A.
-/

@[expose] public section
open Matrix Polynomial
namespace RepresentationTheory.PAdicGroups.BernsteinKirillov
universe u v w

/-! ### 1. Concrete Mirabolic Subgroup `P_n(F) = U_{n-1}(F) ⋊ GL_{n-1}(F)` -/

/-- Bottom index `n - 1` inside `Fin n` for rank `2 ≤ n`. -/
def lastFinIdx (n : ℕ) (hn : 2 ≤ n) : Fin n := ⟨n - 1, by omega⟩
/-- Sub-bottom index `n - 2` inside `Fin (n - 1)` for rank `2 ≤ n`. -/
def subLastFinIdx (n : ℕ) (hn : 2 ≤ n) : Fin (n - 1) := ⟨n - 2, by omega⟩
/-- Order-preserving inclusion of the top-left `Fin (n - 1)` indices into `Fin n`. -/
def embedPredFin {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) : Fin n := ⟨i.1, by omega⟩
@[scoped simp] theorem embedPredFin_ne_lastFinIdx {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    embedPredFin hn i ≠ lastFinIdx n hn := Fin.ne_of_lt i.2
private theorem embedPredFin_eq_iff {n : ℕ} (hn : 2 ≤ n) (i j : Fin (n - 1)) : embedPredFin hn i =
    embedPredFin hn j ↔ i = j := by simp [embedPredFin, Fin.ext_iff]
private theorem fin_eq_last_of_not_lt {n : ℕ} (hn : 2 ≤ n) {k : Fin n} (hk : ¬ k.1 < n - 1) : k =
    lastFinIdx n hn := Fin.ext (Nat.le_antisymm (Nat.le_sub_one_of_lt k.2) (Nat.not_lt.1 hk))
private def finOptionEquiv {n : ℕ} (hn : 2 ≤ n) : Option (Fin (n - 1)) ≃ Fin n where
  toFun o := Option.casesOn o (lastFinIdx n hn) (embedPredFin hn)
  invFun k := if hk : k.1 < n - 1 then some ⟨k.1, hk⟩ else none
  left_inv o := Option.casesOn o (by simp [lastFinIdx]) (fun _ => by simp [embedPredFin])
  right_inv k := by
    by_cases hk : k.1 < n - 1
    · simp [hk, embedPredFin]
    · simp [hk, (fin_eq_last_of_not_lt hn hk).symm]
private theorem sum_fin_split {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 2 ≤ n) (f : Fin n → M) :
    (∑ k : Fin n, f k) = f (lastFinIdx n hn) + ∑ i : Fin (n - 1), f (embedPredFin hn i) := by
  rw [← Fintype.sum_equiv (finOptionEquiv hn) _ f (fun _ => rfl)]
  simp [finOptionEquiv]
private theorem matrix_ext_mirabolic {α : Type*} {n : ℕ} (hn : 2 ≤ n) {A B : Matrix (Fin n) (Fin n)
    α} (hTL : ∀ i j, A (embedPredFin hn i) (embedPredFin hn j) = B (embedPredFin hn i) (embedPredFin
    hn j)) (hCol : ∀ i, A (embedPredFin hn i) (lastFinIdx n hn) = B (embedPredFin hn i) (lastFinIdx
    n hn)) (hBot : ∀ j, A (lastFinIdx n hn) j = B (lastFinIdx n hn) j) : A = B :=
  Matrix.ext fun i j => by
    by_cases hi : i.1 < n - 1
    · rw [show i = embedPredFin hn ⟨i.1, hi⟩ from Fin.ext rfl]
      by_cases hj : j.1 < n - 1
      · rw [show j = embedPredFin hn ⟨j.1, hj⟩ from Fin.ext rfl]
        exact hTL ⟨i.1, hi⟩ ⟨j.1, hj⟩
      · exact fin_eq_last_of_not_lt hn hj ▸ hCol ⟨i.1, hi⟩
    · exact fin_eq_last_of_not_lt hn hi ▸ hBot j
/-- Predicate characterizing `n × n` mirabolic matrices whose bottom row is `(0, ..., 0, 1)`. -/
def IsMirabolicMatrix {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) F) :
    Prop :=
  ∀ j : Fin n, A (lastFinIdx n hn) j = if j = lastFinIdx n hn then 1 else 0
theorem isMirabolicMatrix_one {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) : IsMirabolicMatrix n hn
    (1 : Matrix (Fin n) (Fin n) F) := fun j => by
  by_cases hj : j = lastFinIdx n hn
  · subst hj
    simp
  · simp [hj, Ne.symm hj]
theorem isMirabolicMatrix_mul {F : Type u} [Field F] {n : ℕ} {hn : 2 ≤ n} {A B : Matrix (Fin n) (Fin
    n) F} (hA : IsMirabolicMatrix n hn A) (hB : IsMirabolicMatrix n hn B) : IsMirabolicMatrix n hn
    (A * B) := fun j => by
  rw [Matrix.mul_apply, sum_fin_split hn]
  have hZ : ∑ i : Fin (n - 1), A (lastFinIdx n hn) (embedPredFin hn i) * B (embedPredFin hn i) j =
      0 := Finset.sum_eq_zero (fun i _ => by simp [hA (embedPredFin hn i)])
  have hDiag : A (lastFinIdx n hn) (lastFinIdx n hn) = 1 := by simpa using hA (lastFinIdx n hn)
  rw [hZ, add_zero, hDiag, one_mul, hB j]
theorem isMirabolicMatrix_inv_gl {F : Type u} [Field F] {n : ℕ} {hn : 2 ≤ n} (g : GL (Fin n) F) (hg
    : IsMirabolicMatrix n hn (g : Matrix (Fin n) (Fin n) F)) : IsMirabolicMatrix n hn g.inv := fun j
    => by
  have hMul : ((g : Matrix (Fin n) (Fin n) F) * g.inv) (lastFinIdx n hn) j =
      (1 : Matrix (Fin n) (Fin n) F) (lastFinIdx n hn) j := by rw [g.val_inv]
  rw [Matrix.mul_apply, sum_fin_split hn] at hMul
  have hZ : ∑ i : Fin (n - 1), (g : Matrix (Fin n) (Fin n) F) (lastFinIdx n hn) (embedPredFin hn i)
      * g.inv (embedPredFin hn i) j = 0 :=
    Finset.sum_eq_zero (fun i _ => by simp [hg (embedPredFin hn i)])
  have hDiag : (g : Matrix (Fin n) (Fin n) F) (lastFinIdx n hn) (lastFinIdx n hn) = 1 := by
    simpa using hg (lastFinIdx n hn)
  rw [hZ, add_zero, hDiag, one_mul] at hMul
  exact hMul.trans (isMirabolicMatrix_one n hn j)
/-- Concrete mirabolic subgroup `P_n(F) ≤ GL_n(F)` fixing the bottom standard covector. -/
def mirabolicSubgroup (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) : Subgroup (GL (Fin n) F) :=
  ⟨⟨⟨{g : GL (Fin n) F | IsMirabolicMatrix n hn (g : Matrix (Fin n) (Fin n) F)},
      fun ha hb => isMirabolicMatrix_mul ha hb⟩, isMirabolicMatrix_one n hn⟩,
   fun ha => isMirabolicMatrix_inv_gl _ ha⟩
/-- Top-left `(n - 1) × (n - 1)` Levi matrix block extracted from an `n × n` matrix. -/
def mirabolicTopLeftBlock {F : Type u} {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) F) : Matrix
    (Fin (n - 1)) (Fin (n - 1)) F := fun i j => A (embedPredFin hn i) (embedPredFin hn j)
theorem mirabolicTopLeftBlock_one {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) :
    mirabolicTopLeftBlock hn (1 : Matrix (Fin n) (Fin n) F) = 1 :=
  Matrix.ext fun i j => by simp [mirabolicTopLeftBlock, Matrix.one_apply, embedPredFin_eq_iff hn]
theorem mirabolicTopLeftBlock_mul {F : Type u} [Field F] {n : ℕ} (hn : 2 ≤ n) {A B : Matrix (Fin n)
    (Fin n) F} (hB : IsMirabolicMatrix n hn B) : mirabolicTopLeftBlock hn (A * B) =
    mirabolicTopLeftBlock hn A * mirabolicTopLeftBlock hn B := by
  ext i j
  simp only [mirabolicTopLeftBlock, Matrix.mul_apply]
  rw [sum_fin_split hn]
  have hLast : B (lastFinIdx n hn) (embedPredFin hn j) = 0 := by simp [hB (embedPredFin hn j)]
  rw [hLast, mul_zero, zero_add]
/-- Surjective Levi block homomorphism `P_n(F) →* GL_{n-1}(F)`. -/
def mirabolicLeviProj (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) : mirabolicSubgroup F n hn →* GL
    (Fin (n - 1)) F where
  toFun p :=
    { val := mirabolicTopLeftBlock hn (p.1 : Matrix (Fin n) (Fin n) F)
      inv := mirabolicTopLeftBlock hn p.1.inv
      val_inv := by rw [← mirabolicTopLeftBlock_mul hn (isMirabolicMatrix_inv_gl p.1 p.2),
        p.1.val_inv, mirabolicTopLeftBlock_one n hn]
      inv_val := by rw [← mirabolicTopLeftBlock_mul hn p.2, p.1.inv_val,
        mirabolicTopLeftBlock_one n hn] }
  map_one' := Units.ext (mirabolicTopLeftBlock_one n hn)
  map_mul' _ q := Units.ext (mirabolicTopLeftBlock_mul hn q.2)
/-- Block-diagonal matrix `diag(M, 1)` embedding `(n - 1) × (n - 1)` matrices into `n × n`. -/
def blockDiagMat {F : Type u} [Field F] {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin (n - 1)) (Fin (n - 1))
    F) : Matrix (Fin n) (Fin n) F :=
  fun i j => if hi : i.1 < n - 1 then (if hj : j.1 < n - 1 then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0)
    else if j = lastFinIdx n hn then 1 else 0
private theorem blockDiagMat_tl {F : Type u} [Field F] {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin (n -
    1)) (Fin (n - 1)) F) (i j : Fin (n - 1)) : blockDiagMat hn M (embedPredFin hn i) (embedPredFin
    hn j) = M i j := by simp [blockDiagMat, embedPredFin]
private theorem blockDiagMat_col {F : Type u} [Field F] {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin (n -
    1)) (Fin (n - 1)) F) (i : Fin (n - 1)) : blockDiagMat hn M (embedPredFin hn i) (lastFinIdx n hn)
    = 0 := by simp [blockDiagMat, embedPredFin, lastFinIdx]
theorem blockDiagMat_mirabolic {F : Type u} [Field F] {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin (n - 1))
    (Fin (n - 1)) F) : IsMirabolicMatrix n hn (blockDiagMat hn M) :=
  fun _ => by simp [blockDiagMat, lastFinIdx]
private theorem blockDiagMat_one {F : Type u} [Field F] {n : ℕ} (hn : 2 ≤ n) : blockDiagMat hn (1 :
    Matrix (Fin (n - 1)) (Fin (n - 1)) F) = 1 :=
  matrix_ext_mirabolic hn
    (fun i j => by simp [blockDiagMat_tl, Matrix.one_apply, embedPredFin_eq_iff hn])
    (fun i => by rw [blockDiagMat_col, Matrix.one_apply_ne (embedPredFin_ne_lastFinIdx hn i)])
    (fun j => by rw [blockDiagMat_mirabolic hn 1 j, isMirabolicMatrix_one n hn j])
private theorem blockDiagMat_mul {F : Type u} [Field F] {n : ℕ} (hn : 2 ≤ n) (M₁ M₂ : Matrix (Fin (n
    - 1)) (Fin (n - 1)) F) : blockDiagMat hn (M₁ * M₂) = blockDiagMat hn M₁ * blockDiagMat hn M₂ :=
  matrix_ext_mirabolic hn
    (fun i j => by
      rw [blockDiagMat_tl, Matrix.mul_apply, Matrix.mul_apply, sum_fin_split hn, blockDiagMat_col,
        zero_mul, zero_add]
      exact Finset.sum_congr rfl (fun _ _ => by rw [blockDiagMat_tl, blockDiagMat_tl]))
    (fun i => by
      rw [blockDiagMat_col, Matrix.mul_apply, sum_fin_split hn, blockDiagMat_col, zero_mul,
        zero_add]
      exact (Finset.sum_eq_zero (fun _ _ => by rw [blockDiagMat_col, mul_zero])).symm)
    (fun j => by
      rw [blockDiagMat_mirabolic hn _ j,
        isMirabolicMatrix_mul (blockDiagMat_mirabolic hn M₁) (blockDiagMat_mirabolic hn M₂) j])
/-- Canonical right-splitting Levi inclusion `GL_{n-1}(F) →* P_n(F)` via `diag(h, 1)`. -/
def mirabolicLeviInclusion (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) : GL (Fin (n - 1)) F →*
    mirabolicSubgroup F n hn where
  toFun h :=
    ⟨{ val := blockDiagMat hn (h : Matrix (Fin (n - 1)) (Fin (n - 1)) F)
       inv := blockDiagMat hn h.inv
       val_inv := by rw [← blockDiagMat_mul hn, h.val_inv, blockDiagMat_one hn]
       inv_val := by rw [← blockDiagMat_mul hn, h.inv_val, blockDiagMat_one hn] },
     blockDiagMat_mirabolic hn _⟩
  map_one' := by exact Subtype.ext (Units.ext (blockDiagMat_one hn))
  map_mul' _ _ := by exact Subtype.ext (Units.ext (blockDiagMat_mul hn _ _))
@[scoped simp] theorem mirabolicLeviProj_inclusion {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) (h :
    GL (Fin (n - 1)) F) : mirabolicLeviProj F n hn (mirabolicLeviInclusion F n hn h) = h :=
  Units.ext (Matrix.ext fun i j => blockDiagMat_tl hn _ i j)
theorem mirabolicLeviProj_surjective {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) :
    Function.Surjective (mirabolicLeviProj F n hn) :=
  fun h => ⟨mirabolicLeviInclusion F n hn h, mirabolicLeviProj_inclusion n hn h⟩
/-- Extracts the right-hand unipotent column vector `u ∈ F^{n-1}` of `p ∈ P_n(F)`. -/
def mirabolicUnipotentVec (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) (p : mirabolicSubgroup F n hn)
    : Fin (n - 1) → F :=
  fun i => (p.1 : Matrix (Fin n) (Fin n) F) (embedPredFin hn i) (lastFinIdx n hn)
/-- Elementary unipotent column matrix `I_n + (0 | u)` in `Matrix (Fin n) (Fin n) F`. -/
def unipotentColMat {F : Type u} [Field F] {n : ℕ} (hn : 2 ≤ n) (u : Fin (n - 1) → F) : Matrix (Fin
    n) (Fin n) F :=
  fun i j => (1 : Matrix (Fin n) (Fin n) F) i j +
    if hi : i.1 < n - 1 then if j = lastFinIdx n hn then u ⟨i.1, hi⟩ else 0 else 0
private theorem unipotentColMat_tl {F : Type u} [Field F] {n : ℕ} (hn : 2 ≤ n) (u : Fin (n - 1) → F)
    (i j : Fin (n - 1)) : unipotentColMat hn u (embedPredFin hn i) (embedPredFin hn j) = (1 : Matrix
    (Fin (n - 1)) (Fin (n - 1)) F) i j := by
  simp [unipotentColMat, Matrix.one_apply, embedPredFin_eq_iff hn]
private theorem unipotentColMat_col {F : Type u} [Field F] {n : ℕ} (hn : 2 ≤ n) (u : Fin (n - 1) →
    F) (i : Fin (n - 1)) : unipotentColMat hn u (embedPredFin hn i) (lastFinIdx n hn) = u i := by
  rw [unipotentColMat, Matrix.one_apply_ne (embedPredFin_ne_lastFinIdx hn i), zero_add]
  simp [embedPredFin]
theorem unipotentColMat_mirabolic {F : Type u} [Field F] {n : ℕ} (hn : 2 ≤ n) (u : Fin (n - 1) → F)
    : IsMirabolicMatrix n hn (unipotentColMat hn u) := fun j => by
  have hFalse : ¬ ((lastFinIdx n hn).1 < n - 1) := by simp [lastFinIdx]
  simp only [unipotentColMat, hFalse, ↓reduceDIte, add_zero]
  exact isMirabolicMatrix_one n hn j
private theorem unipotentColMat_zero {F : Type u} [Field F] {n : ℕ} (hn : 2 ≤ n) : unipotentColMat
    hn (0 : Fin (n - 1) → F) = 1 := Matrix.ext fun _ _ => by simp [unipotentColMat]
private theorem unipotentColMat_add {F : Type u} [Field F] {n : ℕ} (hn : 2 ≤ n) (u v : Fin (n - 1) →
    F) : unipotentColMat hn (u + v) = unipotentColMat hn u * unipotentColMat hn v :=
  matrix_ext_mirabolic hn
    (fun i j => by
      let I₁ : Matrix (Fin (n - 1)) (Fin (n - 1)) F := 1
      have hBotV : unipotentColMat hn v (lastFinIdx n hn) (embedPredFin hn j) = 0 := by
        simpa using unipotentColMat_mirabolic hn v (embedPredFin hn j)
      rw [unipotentColMat_tl, Matrix.mul_apply, sum_fin_split hn, unipotentColMat_col, hBotV,
        mul_zero, zero_add]
      have hId : (∑ k : Fin (n - 1), unipotentColMat hn u (embedPredFin hn i) (embedPredFin hn k) *
          unipotentColMat hn v (embedPredFin hn k) (embedPredFin hn j)) = (I₁ * I₁) i j := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl (fun _ _ => by rw [unipotentColMat_tl, unipotentColMat_tl])
      rw [hId, mul_one])
    (fun i => by
      have hLast : unipotentColMat hn v (lastFinIdx n hn) (lastFinIdx n hn) = 1 := by
        simpa using unipotentColMat_mirabolic hn v (lastFinIdx n hn)
      rw [unipotentColMat_col, Pi.add_apply, Matrix.mul_apply, sum_fin_split hn,
        unipotentColMat_col, hLast, mul_one, Finset.sum_eq_single i]
      · rw [unipotentColMat_tl, unipotentColMat_col, Matrix.one_apply_eq, one_mul]
      · intro k _ hkNe
        rw [unipotentColMat_tl, Matrix.one_apply_ne (Ne.symm hkNe), zero_mul]
      · exact fun h => False.elim (h (Finset.mem_univ _)))
    (fun j => by
      rw [unipotentColMat_mirabolic hn _ j,
        isMirabolicMatrix_mul (unipotentColMat_mirabolic hn u) (unipotentColMat_mirabolic hn v) j])
/-- Unipotent column embedding `F^{n-1} → P_n(F)` realizing `U_{n-1}(F) ≤ P_n(F)`. -/
def mirabolicUnipotentCol (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) (u : Fin (n - 1) → F) :
    mirabolicSubgroup F n hn :=
  ⟨{ val := unipotentColMat hn u
     inv := unipotentColMat hn (-u)
     val_inv := by rw [← unipotentColMat_add hn, add_neg_cancel, unipotentColMat_zero hn]
     inv_val := by rw [← unipotentColMat_add hn, neg_add_cancel, unipotentColMat_zero hn] },
   unipotentColMat_mirabolic hn u⟩
/-- Normal unipotent radical `U_{n-1}(F) = ker(mirabolicLeviProj)` inside `P_n(F)`. -/
def mirabolicUnipotentSubgroup (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) : Subgroup
    (mirabolicSubgroup F n hn) := (mirabolicLeviProj F n hn).ker
@[scoped simp] theorem mirabolicUnipotentCol_zero {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) :
    mirabolicUnipotentCol F n hn 0 = 1 := by exact Subtype.ext (Units.ext (unipotentColMat_zero hn))
theorem mirabolicUnipotentCol_add {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) (u v : Fin (n - 1) →
    F) : mirabolicUnipotentCol F n hn (u + v) = mirabolicUnipotentCol F n hn u *
    mirabolicUnipotentCol F n hn v :=
  Subtype.ext (Units.ext (unipotentColMat_add hn u v))
@[scoped simp] theorem mirabolicLeviProj_unipotentCol {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) (u
    : Fin (n - 1) → F) : mirabolicLeviProj F n hn (mirabolicUnipotentCol F n hn u) = 1 :=
  Units.ext (Matrix.ext fun i j => unipotentColMat_tl hn u i j)
theorem mirabolicUnipotentCol_mem_ker {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) (u : Fin (n - 1) →
    F) : mirabolicUnipotentCol F n hn u ∈ mirabolicUnipotentSubgroup F n hn :=
  mirabolicLeviProj_unipotentCol n hn u
@[scoped simp] theorem mirabolicUnipotentVec_col {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) (u :
    Fin (n - 1) → F) : mirabolicUnipotentVec F n hn (mirabolicUnipotentCol F n hn u) = u :=
  funext fun i => unipotentColMat_col hn u i
theorem mirabolic_semidirect_decomp {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) (p :
    mirabolicSubgroup F n hn) : mirabolicUnipotentCol F n hn (mirabolicUnipotentVec F n hn p) *
    mirabolicLeviInclusion F n hn (mirabolicLeviProj F n hn p) = p := by
  let PMat : Matrix (Fin n) (Fin n) F := p.1
  have hp : IsMirabolicMatrix n hn (p.1 : Matrix (Fin n) (Fin n) F) := p.2
  refine Subtype.ext (Units.ext (matrix_ext_mirabolic hn ?_ ?_ ?_))
  · intro i j
    have hBotB : blockDiagMat hn (mirabolicTopLeftBlock hn PMat) (lastFinIdx n hn)
        (embedPredFin hn j) = 0 := by
      simpa using blockDiagMat_mirabolic hn (mirabolicTopLeftBlock hn PMat) (embedPredFin hn j)
    change (unipotentColMat hn (mirabolicUnipotentVec F n hn p) *
      blockDiagMat hn (mirabolicTopLeftBlock hn PMat)) (embedPredFin hn i) (embedPredFin hn j) = _
    rw [Matrix.mul_apply, sum_fin_split hn, unipotentColMat_col, hBotB, mul_zero, zero_add,
      Finset.sum_eq_single i]
    · rw [unipotentColMat_tl, Matrix.one_apply_eq, one_mul, blockDiagMat_tl, mirabolicTopLeftBlock]
    · intro k _ hkNe
      rw [unipotentColMat_tl, Matrix.one_apply_ne (Ne.symm hkNe), zero_mul]
    · exact fun h => False.elim (h (Finset.mem_univ _))
  · intro i
    have hLast : blockDiagMat hn (mirabolicTopLeftBlock hn PMat) (lastFinIdx n hn)
        (lastFinIdx n hn) = 1 := by
      simpa using blockDiagMat_mirabolic hn (mirabolicTopLeftBlock hn PMat) (lastFinIdx n hn)
    change (unipotentColMat hn (mirabolicUnipotentVec F n hn p) *
      blockDiagMat hn (mirabolicTopLeftBlock hn PMat)) (embedPredFin hn i) (lastFinIdx n hn) = _
    rw [Matrix.mul_apply, sum_fin_split hn, unipotentColMat_col, hLast, mul_one]
    have hZ : ∑ k : Fin (n - 1), unipotentColMat hn (mirabolicUnipotentVec F n hn p)
        (embedPredFin hn i) (embedPredFin hn k) * blockDiagMat hn (mirabolicTopLeftBlock hn PMat)
          (embedPredFin hn k) (lastFinIdx n hn) = 0 :=
      Finset.sum_eq_zero (fun _ _ => by rw [blockDiagMat_col, mul_zero])
    rw [hZ, add_zero, mirabolicUnipotentVec]
  · intro j
    change (unipotentColMat hn (mirabolicUnipotentVec F n hn p) *
      blockDiagMat hn (mirabolicTopLeftBlock hn PMat)) (lastFinIdx n hn) j = _
    rw [isMirabolicMatrix_mul (unipotentColMat_mirabolic hn _) (blockDiagMat_mirabolic hn _) j,
      hp j]
theorem mirabolic_levi_comm_unipotentCol {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) (h : GL (Fin (n
    - 1)) F) (u : Fin (n - 1) → F) : mirabolicLeviInclusion F n hn h * mirabolicUnipotentCol F n hn
    u = mirabolicUnipotentCol F n hn (Matrix.mulVec (h : Matrix (Fin (n - 1)) (Fin (n - 1)) F) u) *
    mirabolicLeviInclusion F n hn h := by
  let HMat : Matrix (Fin (n - 1)) (Fin (n - 1)) F := h
  refine Subtype.ext (Units.ext (matrix_ext_mirabolic hn ?_ ?_ ?_))
  · intro i j
    have hBotH : blockDiagMat hn HMat (lastFinIdx n hn) (embedPredFin hn j) = 0 := by
      simpa using blockDiagMat_mirabolic hn HMat (embedPredFin hn j)
    change (blockDiagMat hn HMat * unipotentColMat hn u) (embedPredFin hn i) (embedPredFin hn j) =
      (unipotentColMat hn (Matrix.mulVec HMat u) * blockDiagMat hn HMat)
        (embedPredFin hn i) (embedPredFin hn j)
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin_split hn, sum_fin_split hn,
      blockDiagMat_col, zero_mul, zero_add, hBotH, mul_zero, zero_add,
      Finset.sum_eq_single j, Finset.sum_eq_single i]
    · rw [blockDiagMat_tl, unipotentColMat_tl, Matrix.one_apply_eq, mul_one,
        unipotentColMat_tl, Matrix.one_apply_eq, one_mul]
    · intro k _ hkNe
      rw [unipotentColMat_tl, Matrix.one_apply_ne (Ne.symm hkNe), zero_mul]
    · exact fun hM => False.elim (hM (Finset.mem_univ _))
    · intro k _ hkNe
      rw [unipotentColMat_tl, Matrix.one_apply_ne hkNe, mul_zero]
    · exact fun hM => False.elim (hM (Finset.mem_univ _))
  · intro i
    have hLast : blockDiagMat hn HMat (lastFinIdx n hn) (lastFinIdx n hn) = 1 := by
      simpa using blockDiagMat_mirabolic hn HMat (lastFinIdx n hn)
    change (blockDiagMat hn HMat * unipotentColMat hn u) (embedPredFin hn i) (lastFinIdx n hn) =
      (unipotentColMat hn (Matrix.mulVec HMat u) * blockDiagMat hn HMat)
        (embedPredFin hn i) (lastFinIdx n hn)
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin_split hn, sum_fin_split hn,
      blockDiagMat_col, zero_mul, zero_add, unipotentColMat_col, hLast, mul_one]
    have hZ : ∑ k : Fin (n - 1), unipotentColMat hn (Matrix.mulVec HMat u) (embedPredFin hn i)
        (embedPredFin hn k) * blockDiagMat hn HMat (embedPredFin hn k) (lastFinIdx n hn) = 0 :=
      Finset.sum_eq_zero (fun _ _ => by rw [blockDiagMat_col, mul_zero])
    rw [hZ, add_zero, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl (fun _ _ => by rw [blockDiagMat_tl, unipotentColMat_col])
  · intro j
    change (blockDiagMat hn HMat * unipotentColMat hn u) (lastFinIdx n hn) j =
      (unipotentColMat hn (Matrix.mulVec HMat u) * blockDiagMat hn HMat) (lastFinIdx n hn) j
    rw [isMirabolicMatrix_mul (blockDiagMat_mirabolic hn _) (unipotentColMat_mirabolic hn _) j,
      isMirabolicMatrix_mul (unipotentColMat_mirabolic hn _) (blockDiagMat_mirabolic hn _) j]

/-! ### 2. Upper Unitriangular Subgroup `N_n(F)` and Generic Whittaker Character -/

/-- Predicate for upper unitriangular `n × n` matrices (`1` on diagonal, `0` below diagonal). -/
def IsUpperUnitriangularMatrix {F : Type u} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : Prop
    := (∀ i : Fin n, A i i = 1) ∧ ∀ i j : Fin n, j < i → A i j = 0
theorem isUpperUnitriangularMatrix_one {F : Type u} [Field F] (n : ℕ) : IsUpperUnitriangularMatrix
    (1 : Matrix (Fin n) (Fin n) F) :=
  ⟨fun _ => by simp, fun _ _ hij => by simp [ne_of_gt hij]⟩
theorem isUpperUnitriangularMatrix_mul {F : Type u} [Field F] {n : ℕ} {A B : Matrix (Fin n) (Fin n)
    F} (hA : IsUpperUnitriangularMatrix A) (hB : IsUpperUnitriangularMatrix B) :
    IsUpperUnitriangularMatrix (A * B) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.1 i, hB.1 i, mul_one]
    · intro k _ hkNe
      rcases lt_or_gt_of_ne hkNe with hki | hik
      · rw [hA.2 i k hki, zero_mul]
      · rw [hB.2 k i hik, mul_zero]
    · exact fun hMem => False.elim (hMem (Finset.mem_univ _))
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rcases lt_or_ge k i with hki | hik
    · rw [hA.2 i k hki, zero_mul]
    · rw [hB.2 k j (lt_of_lt_of_le hij hik), mul_zero]
private theorem upperUnitriangular_inv_zero_below {F : Type u} [Field F] {n : ℕ} (g : GL (Fin n) F)
    (hg : IsUpperUnitriangularMatrix (g : Matrix (Fin n) (Fin n) F)) : ∀ d : ℕ, ∀ i j : Fin n, n -
    i.1 = d → j < i → g.inv i j = 0 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i j hd hij
    have hProd : ((g : Matrix (Fin n) (Fin n) F) * g.inv) i j = 0 := by
      rw [g.val_inv]
      simp [ne_of_gt hij]
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at hProd
    · rw [hg.1 i, one_mul] at hProd
      exact hProd
    · intro k _ hkNe
      rcases lt_or_gt_of_ne hkNe with hki | hik
      · rw [hg.2 i k hki, zero_mul]
      · have hkd : n - k.1 < d := by
          have hkLtN : k.1 < n := k.2
          have hiLtK : i.1 < k.1 := hik
          omega
        rw [ih (n - k.1) hkd k j rfl (lt_trans hij hik), mul_zero]
    · exact fun hMem => False.elim (hMem (Finset.mem_univ _))
theorem isUpperUnitriangularMatrix_inv_gl {F : Type u} [Field F] {n : ℕ} (g : GL (Fin n) F) (hg :
    IsUpperUnitriangularMatrix (g : Matrix (Fin n) (Fin n) F)) : IsUpperUnitriangularMatrix g.inv :=
    by
  have hBelow : ∀ i j : Fin n, j < i → g.inv i j = 0 :=
    fun i j hij => upperUnitriangular_inv_zero_below g hg (n - i.1) i j rfl hij
  refine ⟨fun i => ?_, hBelow⟩
  have hDiag : ((g : Matrix (Fin n) (Fin n) F) * g.inv) i i = 1 := by
    rw [g.val_inv, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at hDiag
  · rw [hg.1 i, one_mul] at hDiag
    exact hDiag
  · intro k _ hkNe
    rcases lt_or_gt_of_ne hkNe with hki | hik
    · rw [hg.2 i k hki, zero_mul]
    · rw [hBelow k i hik, mul_zero]
  · exact fun hMem => False.elim (hMem (Finset.mem_univ _))
/-- Maximal upper unitriangular subgroup `N_n(F) ≤ GL_n(F)`. -/
def upperUnitriangularSubgroup (F : Type u) [Field F] (n : ℕ) : Subgroup (GL (Fin n) F) :=
  ⟨⟨⟨{g : GL (Fin n) F | IsUpperUnitriangularMatrix (g : Matrix (Fin n) (Fin n) F)},
      fun ha hb => isUpperUnitriangularMatrix_mul ha hb⟩, isUpperUnitriangularMatrix_one n⟩,
   fun ha => isUpperUnitriangularMatrix_inv_gl _ ha⟩
/-- Inclusion homomorphism `N_n(F) →* P_n(F)` for `2 ≤ n`. -/
def upperToMirabolic (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) : upperUnitriangularSubgroup F n →*
    mirabolicSubgroup F n hn where
  toFun u := ⟨u.1, fun j => by
    have hu : IsUpperUnitriangularMatrix (u.1 : Matrix (Fin n) (Fin n) F) := u.2
    by_cases hj : j = lastFinIdx n hn
    · subst hj
      simpa using hu.1 (lastFinIdx n hn)
    · have hjLt : j < lastFinIdx n hn :=
        Fin.lt_def.2 (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt j.2) (mt Fin.ext hj))
      simpa [hj] using hu.2 (lastFinIdx n hn) j hjLt⟩
  map_one' := rfl
  map_mul' _ _ := rfl
/-- Lifts a unipotent column vector `u ∈ F^{n-1}` into `N_n(F)`. -/
def unipotentColInUpper (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) (u : Fin (n - 1) → F) :
    upperUnitriangularSubgroup F n :=
  ⟨(mirabolicUnipotentCol F n hn u).1, by
    change IsUpperUnitriangularMatrix (unipotentColMat hn u)
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · by_cases hi : i.1 < n - 1
      · have hiNe : i ≠ lastFinIdx n hn := fun h => hi.ne (congrArg Fin.val h)
        simp [unipotentColMat, hi, hiNe]
      · simp [unipotentColMat, hi]
    · have hne : i ≠ j := ne_of_gt hij
      have hjNeLast : j ≠ lastFinIdx n hn :=
        Fin.ne_of_lt (lt_of_lt_of_le hij (Nat.le_sub_one_of_lt i.2))
      by_cases hi : i.1 < n - 1
      · simp [unipotentColMat, hi, hne, hjNeLast]
      · simp [unipotentColMat, hi, hne]⟩
@[scoped simp] theorem upperToMirabolic_unipotentCol {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) (u
    : Fin (n - 1) → F) : upperToMirabolic F n hn (unipotentColInUpper F n hn u) =
    mirabolicUnipotentCol F n hn u := rfl
/-- Superdiagonal additive trace `∑_{i=0}^{n-2} u_{i, i+1}` on `N_n(F)`. -/
def superdiagTrace {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) (u : upperUnitriangularSubgroup F n)
    : F :=
  ∑ i : Fin (n - 1), (u.1 : Matrix (Fin n) (Fin n) F) (embedPredFin hn i) ⟨i.1 + 1, by omega⟩
theorem superdiagTrace_one {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) : superdiagTrace n hn (1 :
    upperUnitriangularSubgroup F n) = 0 :=
  Finset.sum_eq_zero fun i _ => Matrix.one_apply_ne (Fin.ne_of_lt (Nat.lt_succ_self i.1))
theorem superdiagTrace_mul {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) (u v :
    upperUnitriangularSubgroup F n) : superdiagTrace n hn (u * v) = superdiagTrace n hn u +
    superdiagTrace n hn v := by
  let U : Matrix (Fin n) (Fin n) F := u.1
  let V : Matrix (Fin n) (Fin n) F := v.1
  have hu : IsUpperUnitriangularMatrix U := u.2
  have hv : IsUpperUnitriangularMatrix V := v.2
  simp only [superdiagTrace, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let i₀ : Fin n := embedPredFin hn i
  let i₁ : Fin n := ⟨i.1 + 1, by omega⟩
  have hi₀Ne : i₀ ≠ i₁ := Fin.ne_of_lt (Nat.lt_succ_self i.1)
  change (U * V) i₀ i₁ = U i₀ i₁ + V i₀ i₁
  rw [Matrix.mul_apply, ← show ({i₀, i₁} : Finset (Fin n)).sum (fun k => U i₀ k * V k i₁) =
      U i₀ i₁ + V i₀ i₁ by rw [Finset.sum_pair hi₀Ne, hu.1 i₀, hv.1 i₁, one_mul, mul_one, add_comm]]
  refine (Finset.sum_subset (Finset.subset_univ _) (fun k _ hkNotMem => ?_)).symm
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hkNotMem
  by_cases hki : k < i₀
  · rw [hu.2 i₀ k hki, zero_mul]
  · have hik : i₁ < k := by
      rw [Fin.lt_def] at hki ⊢
      have hne₀ : k.1 ≠ i.1 := fun h => hkNotMem.1 (Fin.ext h)
      have hne₁ : k.1 ≠ i.1 + 1 := fun h => hkNotMem.2 (Fin.ext h)
      change i.1 + 1 < k.1
      change ¬ (k.1 < i.1) at hki
      omega
    rw [hv.2 k i₁ hik, mul_zero]
/-- Standard nondegenerate Whittaker character `ψ_N : N_n(F) →* Cˣ` from `ψ : AddChar F Cˣ`. -/
def whittakerGenericChar (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) {C : Type v} [Field C] (ψ :
    AddChar F Cˣ) : upperUnitriangularSubgroup F n →* Cˣ where
  toFun u := ψ (superdiagTrace n hn u)
  map_one' := by rw [superdiagTrace_one n hn, AddChar.map_zero_eq_one]
  map_mul' u v := by rw [superdiagTrace_mul n hn u v, AddChar.map_add_eq_mul]
@[scoped simp] theorem whittakerGenericChar_unipotentCol {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n)
    {C : Type v} [Field C] (ψ : AddChar F Cˣ) (u : Fin (n - 1) → F) : whittakerGenericChar F n hn ψ
    (unipotentColInUpper F n hn u) = ψ (u (subLastFinIdx n hn)) := by
  simp only [whittakerGenericChar, MonoidHom.coe_mk, OneHom.coe_mk, superdiagTrace]
  congr 1
  rw [Finset.sum_eq_single (subLastFinIdx n hn)]
  · have hLast : (⟨(subLastFinIdx n hn).1 + 1, by omega⟩ : Fin n) = lastFinIdx n hn := Fin.ext (by
      simp only [subLastFinIdx, lastFinIdx]
      omega)
    change unipotentColMat hn u (embedPredFin hn (subLastFinIdx n hn))
      ⟨(subLastFinIdx n hn).1 + 1, _⟩ = u (subLastFinIdx n hn)
    rw [hLast, unipotentColMat_col]
  · intro i _ hiNe
    have hLt : i.1 + 1 < n - 1 := by
      have hiVal : i.1 ≠ n - 2 := fun h => hiNe (Fin.ext h)
      omega
    have hNext : (⟨i.1 + 1, by omega⟩ : Fin n) = embedPredFin hn ⟨i.1 + 1, hLt⟩ := Fin.ext rfl
    change unipotentColMat hn u (embedPredFin hn i) ⟨i.1 + 1, _⟩ = 0
    rw [hNext, unipotentColMat_tl, Matrix.one_apply_ne (Fin.ne_of_lt (Nat.lt_succ_self i.1))]
  · exact fun hMem => False.elim (hMem (Finset.mem_univ _))

/-! ### 3. Bernstein–Zelevinsky Mirabolic Functors `Ψ⁻, Ψ⁺, Φ⁻, Φ⁺` and Exact Filtration -/

/-- Untwisted `U_{n-1}(F)`-coinvariant kernel submodule `V(U_{n-1}, 1)` for `Ψ⁻`. -/
def untwistedUnipotentSubmodule (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) (C : Type v) [Field C]
    {V : Type w} [AddCommGroup V] [Module C V] (τ : Representation C (mirabolicSubgroup F n hn) V) :
    Submodule C V :=
  Submodule.span C {w | ∃ (u : Fin (n - 1) → F) (v : V),
    τ (mirabolicUnipotentCol F n hn u) v - v = w}
theorem untwistedUnipotent_le_comap (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) (C : Type v) [Field
    C] {V : Type w} [AddCommGroup V] [Module C V] (τ : Representation C (mirabolicSubgroup F n hn)
    V) (h : GL (Fin (n - 1)) F) : untwistedUnipotentSubmodule F n hn C τ ≤ Submodule.comap (τ
    (mirabolicLeviInclusion F n hn h)) (untwistedUnipotentSubmodule F n hn C τ) := by
  rw [untwistedUnipotentSubmodule, Submodule.span_le]
  rintro w ⟨u, v, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, map_sub]
  let u' := Matrix.mulVec (h : Matrix (Fin (n - 1)) (Fin (n - 1)) F) u
  have hComm : τ (mirabolicLeviInclusion F n hn h) (τ (mirabolicUnipotentCol F n hn u) v) =
      τ (mirabolicUnipotentCol F n hn u') (τ (mirabolicLeviInclusion F n hn h) v) := by
    change (τ (mirabolicLeviInclusion F n hn h) * τ (mirabolicUnipotentCol F n hn u)) v =
      (τ (mirabolicUnipotentCol F n hn u') * τ (mirabolicLeviInclusion F n hn h)) v
    rw [← map_mul, mirabolic_levi_comm_unipotentCol, map_mul]
  rw [hComm]
  exact Submodule.subset_span ⟨_, _, rfl⟩
/-- Bernstein–Zelevinsky Jacquet coinvariant functor `Ψ⁻(τ)` on `V / V(U_{n-1}, 1)`. -/
def bzPsiMinusRep (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) (C : Type v) [Field C] {V : Type w}
    [AddCommGroup V] [Module C V] (τ : Representation C (mirabolicSubgroup F n hn) V) :
    Representation C (GL (Fin (n - 1)) F) (V ⧸ untwistedUnipotentSubmodule F n hn C τ) where
  toFun h := Submodule.mapQ (untwistedUnipotentSubmodule F n hn C τ)
    (untwistedUnipotentSubmodule F n hn C τ) (τ (mirabolicLeviInclusion F n hn h))
    (untwistedUnipotent_le_comap F n hn C τ h)
  map_one' := LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun _ => by simp
  map_mul' h₁ h₂ := LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun v => by
    simp only [Submodule.mapQ_apply]
    change Submodule.Quotient.mk (τ (mirabolicLeviInclusion F n hn (h₁ * h₂)) v) =
      Submodule.Quotient.mk
        ((τ (mirabolicLeviInclusion F n hn h₁) * τ (mirabolicLeviInclusion F n hn h₂)) v)
    rw [← map_mul, ← map_mul]
/-- Bernstein–Zelevinsky inflation functor `Ψ⁺(ρ)` along `mirabolicLeviProj`. -/
def bzPsiPlusRep (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) (C : Type v) [Field C] {W : Type w}
    [AddCommGroup W] [Module C W] (ρ : Representation C (GL (Fin (n - 1)) F) W) : Representation C
    (mirabolicSubgroup F n hn) W := ρ.comp (mirabolicLeviProj F n hn)
/-- Space of `G`-intertwining `C`-linear maps between two representations. -/
def IntertwiningSubmodule (C : Type v) [Field C] {G : Type u} [Group G] {V W : Type w} [AddCommGroup
    V] [Module C V] [AddCommGroup W] [Module C W] (τ₁ : Representation C G V) (τ₂ : Representation C
    G W) : Submodule C (V →ₗ[C] W) :=
  ⟨⟨⟨{T : V →ₗ[C] W | ∀ (g : G) (v : V), T (τ₁ g v) = τ₂ g (T v)},
      fun hS hT g v => by simp [hS g v, hT g v]⟩, fun _ _ => by simp⟩,
   fun _ {_} hT g v => by simp [hT g v]⟩
/-- Frobenius reciprocity `Hom_{P_n}(τ, Ψ⁺(ρ)) ≃ₗ[C] Hom_{GL_{n-1}}(Ψ⁻(τ), ρ)` for `(Ψ⁻, Ψ⁺)`. -/
def bzPsiAdjunctionEquiv (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) (C : Type v) [Field C] {V W :
    Type w} [AddCommGroup V] [Module C V] [AddCommGroup W] [Module C W] (τ : Representation C
    (mirabolicSubgroup F n hn) V) (ρ : Representation C (GL (Fin (n - 1)) F) W) :
    IntertwiningSubmodule C τ (bzPsiPlusRep F n hn C ρ) ≃ₗ[C] IntertwiningSubmodule C (bzPsiMinusRep
    F n hn C τ) ρ where
  toFun T :=
    ⟨Submodule.liftQ (untwistedUnipotentSubmodule F n hn C τ) T.1 (by
        rw [untwistedUnipotentSubmodule, Submodule.span_le]
        rintro w ⟨u, v, rfl⟩
        have hT : ∀ g x, T.1 (τ g x) = bzPsiPlusRep F n hn C ρ g (T.1 x) := T.2
        simp [hT, bzPsiPlusRep]),
     fun h q => Submodule.Quotient.induction_on _ q fun v => by
       have hT : ∀ g x, T.1 (τ g x) = bzPsiPlusRep F n hn C ρ g (T.1 x) := T.2
       change T.1 (τ (mirabolicLeviInclusion F n hn h) v) = ρ h (T.1 v)
       rw [hT (mirabolicLeviInclusion F n hn h) v]
       simp [bzPsiPlusRep]⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun q =>
    Submodule.Quotient.induction_on _ q fun _ => rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun q =>
    Submodule.Quotient.induction_on _ q fun _ => rfl)
  invFun L :=
    ⟨L.1.comp (Submodule.mkQ (untwistedUnipotentSubmodule F n hn C τ)), fun p v => by
      have hL : ∀ g x, L.1 (bzPsiMinusRep F n hn C τ g x) = ρ g (L.1 x) := L.2
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
      conv_lhs => rw [← mirabolic_semidirect_decomp n hn p]
      have hAct : τ (mirabolicUnipotentCol F n hn (mirabolicUnipotentVec F n hn p) *
          mirabolicLeviInclusion F n hn (mirabolicLeviProj F n hn p)) v =
          τ (mirabolicUnipotentCol F n hn (mirabolicUnipotentVec F n hn p))
            (τ (mirabolicLeviInclusion F n hn (mirabolicLeviProj F n hn p)) v) :=
        LinearMap.congr_fun (τ.map_mul _ _) v
      rw [hAct, (Submodule.Quotient.eq (untwistedUnipotentSubmodule F n hn C τ)).2
        (Submodule.subset_span ⟨_, _, rfl⟩)]
      simpa [bzPsiMinusRep, bzPsiPlusRep] using
        hL (mirabolicLeviProj F n hn p) (Submodule.Quotient.mk v)⟩
  left_inv _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  right_inv _ := Subtype.ext (LinearMap.ext fun q =>
    Submodule.Quotient.induction_on _ q fun _ => rfl)
theorem bzPsiAdjunctionEquiv_bijective (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) (C : Type v)
    [Field C] {V W : Type w} [AddCommGroup V] [Module C V] [AddCommGroup W] [Module C W] (τ :
    Representation C (mirabolicSubgroup F n hn) V) (ρ : Representation C (GL (Fin (n - 1)) F) W) :
    Function.Bijective (bzPsiAdjunctionEquiv F n hn C τ ρ) :=
  (bzPsiAdjunctionEquiv F n hn C τ ρ).bijective
/-- Twisted `(U_{n-1}(F), ψ)`-coinvariant kernel submodule `V(U_{n-1}, ψ)` for `Φ⁻`. -/
def twistedUnipotentSubmodule (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) {C : Type v} [Field C] (ψ
    : AddChar F Cˣ) {V : Type w} [AddCommGroup V] [Module C V] (τ : Representation C
    (mirabolicSubgroup F n hn) V) : Submodule C V :=
  Submodule.span C {w | ∃ (u : Fin (n - 1) → F) (v : V),
    τ (mirabolicUnipotentCol F n hn u) v - (ψ (u (subLastFinIdx n hn)) : C) • v = w}
private theorem mulVec_mirabolic_subLast {F : Type u} [Field F] {n : ℕ} (hn3 : 3 ≤ n) (h :
    mirabolicSubgroup F (n - 1) (by omega)) (u : Fin (n - 1) → F) : Matrix.mulVec (h.1 : Matrix (Fin
    (n - 1)) (Fin (n - 1)) F) u (subLastFinIdx n (by omega)) = u (subLastFinIdx n (by omega)) := by
  have hn2 : 2 ≤ n - 1 := by omega
  have hh : IsMirabolicMatrix (n - 1) hn2 (h.1 : Matrix (Fin (n - 1)) (Fin (n - 1)) F) := h.2
  have hIdx : subLastFinIdx n (by omega) = lastFinIdx (n - 1) hn2 := Fin.ext (by
    simp only [subLastFinIdx, lastFinIdx]
    omega)
  rw [hIdx, Matrix.mulVec, dotProduct, Finset.sum_eq_single (lastFinIdx (n - 1) hn2)]
  · have hD : (h.1 : Matrix (Fin (n - 1)) (Fin (n - 1)) F)
        (lastFinIdx (n - 1) hn2) (lastFinIdx (n - 1) hn2) = 1 := by
      simpa using hh (lastFinIdx (n - 1) hn2)
    rw [hD, one_mul]
  · intro j _ hjNe
    have hOff : (h.1 : Matrix (Fin (n - 1)) (Fin (n - 1)) F) (lastFinIdx (n - 1) hn2) j = 0 := by
      simpa [hjNe] using hh j
    rw [hOff, zero_mul]
  · exact fun hMem => False.elim (hMem (Finset.mem_univ _))
theorem twistedUnipotent_le_comap {F : Type u} [Field F] {n : ℕ} (hn3 : 3 ≤ n) {C : Type v} [Field
    C] (ψ : AddChar F Cˣ) {V : Type w} [AddCommGroup V] [Module C V] (τ : Representation C
    (mirabolicSubgroup F n (by omega)) V) (h : mirabolicSubgroup F (n - 1) (by omega)) :
    twistedUnipotentSubmodule F n (by omega) ψ τ ≤ Submodule.comap (τ (mirabolicLeviInclusion F n
    (by omega) h.1)) (twistedUnipotentSubmodule F n (by omega) ψ τ) := by
  rw [twistedUnipotentSubmodule, Submodule.span_le]
  rintro w ⟨u, v, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, map_sub, map_smul]
  let u' := Matrix.mulVec (h.1 : Matrix (Fin (n - 1)) (Fin (n - 1)) F) u
  have hComm : τ (mirabolicLeviInclusion F n (by omega) h.1)
      (τ (mirabolicUnipotentCol F n (by omega) u) v) =
      τ (mirabolicUnipotentCol F n (by omega) u')
        (τ (mirabolicLeviInclusion F n (by omega) h.1) v) := by
    change (τ (mirabolicLeviInclusion F n (by omega) h.1) *
        τ (mirabolicUnipotentCol F n (by omega) u)) v =
      (τ (mirabolicUnipotentCol F n (by omega) u') *
        τ (mirabolicLeviInclusion F n (by omega) h.1)) v
    rw [← map_mul, mirabolic_levi_comm_unipotentCol, map_mul]
  rw [hComm, ← mulVec_mirabolic_subLast hn3 h u]
  exact Submodule.subset_span ⟨_, _, rfl⟩
/-- Bernstein–Zelevinsky twisted coinvariant functor `Φ⁻(τ)` for `3 ≤ n`. -/
def bzPhiMinusRep (F : Type u) [Field F] (n : ℕ) (hn3 : 3 ≤ n) {C : Type v} [Field C] (ψ : AddChar F
    Cˣ) {V : Type w} [AddCommGroup V] [Module C V] (τ : Representation C (mirabolicSubgroup F n (by
    omega)) V) : Representation C (mirabolicSubgroup F (n - 1) (by omega)) (V ⧸
    twistedUnipotentSubmodule F n (by omega) ψ τ) where
  toFun h := Submodule.mapQ (twistedUnipotentSubmodule F n (by omega) ψ τ)
    (twistedUnipotentSubmodule F n (by omega) ψ τ) (τ (mirabolicLeviInclusion F n (by omega) h.1))
    (twistedUnipotent_le_comap hn3 ψ τ h)
  map_one' := LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun _ => by simp
  map_mul' h₁ h₂ := LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun v => by
    simp only [Submodule.mapQ_apply]
    have hSub : (h₁ * h₂).1 = h₁.1 * h₂.1 := rfl
    rw [hSub, (mirabolicLeviInclusion F n (by omega)).map_mul, map_mul]
    rfl
@[scoped simp] theorem bzPhiMinusRep_quotient_mk {F : Type u} [Field F] (n : ℕ) (hn3 : 3 ≤ n) {C :
    Type v} [Field C] (ψ : AddChar F Cˣ) {V : Type w} [AddCommGroup V] [Module C V] (τ :
    Representation C (mirabolicSubgroup F n (by omega)) V) (h : mirabolicSubgroup F (n - 1) (by
    omega)) (v : V) : bzPhiMinusRep F n hn3 ψ τ h (Submodule.Quotient.mk v) = Submodule.Quotient.mk
    (τ (mirabolicLeviInclusion F n (by omega) h.1) v) := rfl
/-- Function submodule realizing the Bernstein–Zelevinsky induced space `Φ⁺(σ)` for `3 ≤ n`. -/
def bzPhiPlusSubspace (F : Type u) [Field F] (n : ℕ) (hn3 : 3 ≤ n) {C : Type v} [Field C] (ψ :
    AddChar F Cˣ) {W : Type w} [AddCommGroup W] [Module C W] (σ : Representation C
    (mirabolicSubgroup F (n - 1) (by omega)) W) : Submodule C (mirabolicSubgroup F n (by omega) → W)
    :=
  ⟨⟨⟨{f | ∀ (u : Fin (n - 1) → F) (h : mirabolicSubgroup F (n - 1) (by omega))
      (p : mirabolicSubgroup F n (by omega)),
      f (mirabolicUnipotentCol F n (by omega) u * mirabolicLeviInclusion F n (by omega) h.1 * p) =
        (ψ (u (subLastFinIdx n (by omega))) : C) • σ h (f p)},
      fun hf₁ hf₂ u h p => by simp [hf₁ u h p, hf₂ u h p, smul_add]⟩, fun _ _ _ => by simp⟩,
   fun _ {_} hf u h p => by
    simp only [Pi.smul_apply, hf u h p, map_smul]
    rw [smul_comm]⟩
/-- Right-translation `P_n(F)`-representation on `bzPhiPlusSubspace` (`3 ≤ n`). -/
def bzPhiPlusRep (F : Type u) [Field F] (n : ℕ) (hn3 : 3 ≤ n) {C : Type v} [Field C] (ψ : AddChar F
    Cˣ) {W : Type w} [AddCommGroup W] [Module C W] (σ : Representation C (mirabolicSubgroup F (n -
    1) (by omega)) W) : Representation C (mirabolicSubgroup F n (by omega)) (bzPhiPlusSubspace F n
    hn3 ψ σ) where
  toFun q :=
    { toFun := fun f => ⟨fun p => f.1 (p * q), fun u h p => by
        dsimp only
        rw [mul_assoc (mirabolicUnipotentCol F n _ u * mirabolicLeviInclusion F n _ h.1) p q]
        exact f.2 u h (p * q)⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => rfl)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => rfl) }
  map_one' := LinearMap.ext fun _ => Subtype.ext (funext fun _ => by simp)
  map_mul' q₁ q₂ := LinearMap.ext fun f => Subtype.ext (funext fun p => by
    change f.1 (p * (q₁ * q₂)) = f.1 (p * q₁ * q₂)
    rw [mul_assoc])
@[scoped simp] theorem bzPhiPlusRep_apply_one {F : Type u} [Field F] (n : ℕ) (hn3 : 3 ≤ n) {C : Type
    v} [Field C] (ψ : AddChar F Cˣ) {W : Type w} [AddCommGroup W] [Module C W] (σ : Representation C
    (mirabolicSubgroup F (n - 1) (by omega)) W) (q : mirabolicSubgroup F n (by omega)) (f :
    bzPhiPlusSubspace F n hn3 ψ σ) : (bzPhiPlusRep F n hn3 ψ σ q f).1 1 = f.1 q := by
  change f.1 (1 * q) = f.1 q
  rw [one_mul]
/-- Space of `(U_{n-1}(F), ψ)`-twisted linear functionals on a `P_n(F)`-representation. -/
def MirabolicTwistedFunctional (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) {C : Type v} [Field C] (ψ
    : AddChar F Cˣ) {V : Type w} [AddCommGroup V] [Module C V] (τ : Representation C
    (mirabolicSubgroup F n hn) V) : Submodule C (V →ₗ[C] C) :=
  ⟨⟨⟨{Λ : V →ₗ[C] C | ∀ (u : Fin (n - 1) → F) (v : V),
      Λ (τ (mirabolicUnipotentCol F n hn u) v) = (ψ (u (subLastFinIdx n hn)) : C) * Λ v},
      fun h₁ h₂ u v => by simp [h₁ u v, h₂ u v, mul_add]⟩, fun _ _ => by simp⟩,
   fun _ {_} hΛ u v => by
    simp only [LinearMap.smul_apply, hΛ u v, smul_eq_mul]
    ring⟩
/-- Linear equivalence `(V / V(U_{n-1}, ψ) →ₗ[C] C) ≃ₗ[C] MirabolicTwistedFunctional`. -/
def mirabolicTwistedDualEquiv (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) {C : Type v} [Field C] (ψ
    : AddChar F Cˣ) {V : Type w} [AddCommGroup V] [Module C V] (τ : Representation C
    (mirabolicSubgroup F n hn) V) : ((V ⧸ twistedUnipotentSubmodule F n hn ψ τ) →ₗ[C] C) ≃ₗ[C]
    MirabolicTwistedFunctional F n hn ψ τ where
  toFun α :=
    ⟨α.comp (Submodule.mkQ (twistedUnipotentSubmodule F n hn ψ τ)), fun u v => by
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
      have hEq : Submodule.Quotient.mk (p := twistedUnipotentSubmodule F n hn ψ τ)
          (τ (mirabolicUnipotentCol F n hn u) v) =
          (ψ (u (subLastFinIdx n hn)) : C) • Submodule.Quotient.mk v := by
        rw [← Submodule.Quotient.mk_smul]
        exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨u, v, rfl⟩)
      rw [hEq, map_smul, smul_eq_mul]⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  invFun Λ := Submodule.liftQ (twistedUnipotentSubmodule F n hn ψ τ) Λ.1 (by
    rw [twistedUnipotentSubmodule, Submodule.span_le]
    rintro w ⟨u, v, rfl⟩
    have hΛ : ∀ u' v', Λ.1 (τ (mirabolicUnipotentCol F n hn u') v') =
      (ψ (u' (subLastFinIdx n hn)) : C) * Λ.1 v' := Λ.2
    simp [hΛ u v])
  left_inv _ := LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun _ => rfl
  right_inv _ := Subtype.ext (LinearMap.ext fun _ => rfl)
theorem mirabolicTwistedDual_bijective (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) {C : Type v}
    [Field C] (ψ : AddChar F Cˣ) {V : Type w} [AddCommGroup V] [Module C V] (τ : Representation C
    (mirabolicSubgroup F n hn) V) : Function.Bijective (mirabolicTwistedDualEquiv F n hn ψ τ) :=
  (mirabolicTwistedDualEquiv F n hn ψ τ).bijective
/-- Concrete mirabolic filtration step `0 → Φ⁺ Φ⁻(τ) → τ → Ψ⁺ Ψ⁻(τ) → 0` with Whittaker forms. -/
structure MirabolicFiltration (C : Type u) [Field C] (VPhi V VPsi : Type v)
    [AddCommGroup VPhi] [Module C VPhi] [AddCommGroup V] [Module C V]
    [AddCommGroup VPsi] [Module C VPsi] where
  /-- Inclusion `Φ⁺ Φ⁻(τ) →ₗ[C] τ` of the compactly induced bottom mirabolic layer. -/
  phiPlusEmbed : VPhi →ₗ[C] V
  /-- Normalized Jacquet projection `τ →ₗ[C] Ψ⁺ Ψ⁻(τ)`. -/
  psiPlusQuot : V →ₗ[C] VPsi
  /-- Whittaker evaluation functional on the bottom compactly induced layer `VPhi`. -/
  compactWhittaker : VPhi →ₗ[C] C
  /-- Ambient Whittaker functional on `V` extending `compactWhittaker`. -/
  totalWhittaker : V →ₗ[C] C
/-- Exactness and Whittaker compatibility predicate for `MirabolicFiltration`. -/
def IsExactMirabolicFiltration {C : Type u} [Field C] {VPhi V VPsi : Type v} [AddCommGroup VPhi]
    [Module C VPhi] [AddCommGroup V] [Module C V] [AddCommGroup VPsi] [Module C VPsi] (M :
    MirabolicFiltration C VPhi V VPsi) : Prop :=
  Function.Injective M.phiPlusEmbed ∧ Function.Exact M.phiPlusEmbed M.psiPlusQuot ∧
    Function.Surjective M.psiPlusQuot ∧ M.totalWhittaker.comp M.phiPlusEmbed = M.compactWhittaker
/-- Canonical quotient isomorphism `(V ⧸ range(phiPlusEmbed)) ≃ₗ[C] VPsi`. -/
noncomputable def exactMirabolicQuotEquiv {C : Type u} [Field C] {VPhi V VPsi : Type v}
    [AddCommGroup VPhi] [Module C VPhi] [AddCommGroup V] [Module C V] [AddCommGroup VPsi] [Module C
    VPsi] (M : MirabolicFiltration C VPhi V VPsi) (hM : IsExactMirabolicFiltration M) : (V ⧸
    LinearMap.range M.phiPlusEmbed) ≃ₗ[C] VPsi :=
  (Submodule.quotEquivOfEq (LinearMap.range M.phiPlusEmbed) (LinearMap.ker M.psiPlusQuot)
    hM.2.1.linearMap_ker_eq.symm).trans
    (LinearMap.quotKerEquivOfSurjective M.psiPlusQuot hM.2.2.1)
theorem exactMirabolicQuotEquiv_bijective {C : Type u} [Field C] {VPhi V VPsi : Type v}
    [AddCommGroup VPhi] [Module C VPhi] [AddCommGroup V] [Module C V] [AddCommGroup VPsi] [Module C
    VPsi] (M : MirabolicFiltration C VPhi V VPsi) (hM : IsExactMirabolicFiltration M) :
    Function.Bijective (exactMirabolicQuotEquiv M hM) :=
  (exactMirabolicQuotEquiv M hM).bijective
theorem finrank_exactMirabolicFiltration {C : Type u} [Field C] {VPhi V VPsi : Type v} [AddCommGroup
    VPhi] [Module C VPhi] [AddCommGroup V] [Module C V] [AddCommGroup VPsi] [Module C VPsi]
    [FiniteDimensional C V] (M : MirabolicFiltration C VPhi V VPsi) (hM : IsExactMirabolicFiltration
    M) : Module.finrank C V = Module.finrank C VPhi + Module.finrank C VPsi := by
  have hRange : Module.finrank C (LinearMap.range M.phiPlusEmbed) = Module.finrank C VPhi :=
    (LinearEquiv.ofInjective M.phiPlusEmbed hM.1).symm.finrank_eq
  have hQuot : Module.finrank C (V ⧸ LinearMap.range M.phiPlusEmbed) = Module.finrank C VPsi :=
    (exactMirabolicQuotEquiv M hM).finrank_eq
  have hSum := Submodule.finrank_quotient_add_finrank (LinearMap.range M.phiPlusEmbed)
  omega
theorem supercuspidal_embed_bijective {C : Type u} [Field C] {VPhi V VPsi : Type v} [AddCommGroup
    VPhi] [Module C VPhi] [AddCommGroup V] [Module C V] [AddCommGroup VPsi] [Module C VPsi]
    [Subsingleton VPsi] (M : MirabolicFiltration C VPhi V VPsi) (hM : IsExactMirabolicFiltration M)
    : Function.Bijective M.phiPlusEmbed :=
  ⟨hM.1, fun v => (hM.2.1 v).1 (Subsingleton.elim _ _)⟩
theorem totalWhittaker_ne_zero_of_compact {C : Type u} [Field C] {VPhi V VPsi : Type v}
    [AddCommGroup VPhi] [Module C VPhi] [AddCommGroup V] [Module C V] [AddCommGroup VPsi] [Module C
    VPsi] (M : MirabolicFiltration C VPhi V VPsi) (hM : IsExactMirabolicFiltration M) (hNe :
    M.compactWhittaker ≠ 0) : M.totalWhittaker ≠ 0 := by
  intro hZero
  apply hNe
  rw [← hM.2.2.2, hZero, LinearMap.zero_comp]

/-! ### 4. Faithful Kirillov Realization and Inclusion of Compactly Supported Coset Functions -/

/-- Induced Kirillov function submodule `Ind_{N_n(F)}^{P_n(F)}(ψ_N)` inside `P_n(F) → C`. -/
def kirillovInducedSubspace (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) {C : Type v} [Field C] (ψ :
    AddChar F Cˣ) : Submodule C (mirabolicSubgroup F n hn → C) :=
  ⟨⟨⟨{f | ∀ (u : upperUnitriangularSubgroup F n) (p : mirabolicSubgroup F n hn),
      f (upperToMirabolic F n hn u * p) = (whittakerGenericChar F n hn ψ u : C) * f p},
      fun hf₁ hf₂ u p => by simp [hf₁ u p, hf₂ u p, mul_add]⟩, fun _ _ => by simp⟩,
   fun _ {_} hf u p => by
    simp only [Pi.smul_apply, hf u p, smul_eq_mul]
    ring⟩
/-- Right-translation `P_n(F)`-representation on `kirillovInducedSubspace`. -/
def kirillovInducedRep (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) {C : Type v} [Field C] (ψ :
    AddChar F Cˣ) : Representation C (mirabolicSubgroup F n hn) (kirillovInducedSubspace F n hn ψ)
    where
  toFun q :=
    { toFun := fun f => ⟨fun p => f.1 (p * q), fun u p => by
        have hf : ∀ u' p', f.1 (upperToMirabolic F n hn u' * p') =
          (whittakerGenericChar F n hn ψ u' : C) * f.1 p' := f.2
        simpa [mul_assoc] using hf u (p * q)⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => rfl)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => rfl) }
  map_one' := LinearMap.ext fun _ => Subtype.ext (funext fun _ => by simp)
  map_mul' q₁ q₂ := LinearMap.ext fun f => Subtype.ext (funext fun p => by
    change f.1 (p * (q₁ * q₂)) = f.1 (p * q₁ * q₂)
    rw [mul_assoc])
/-- Predicate for `(N_n(F), ψ_N)`-Whittaker linear functionals on a `GL_n(F)`-representation. -/
def IsWhittakerFunctional (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) {C : Type v} [Field C] (ψ :
    AddChar F Cˣ) {V : Type w} [AddCommGroup V] [Module C V] (π : Representation C (GL (Fin n) F) V)
    (Λ : V →ₗ[C] C) : Prop :=
  ∀ (u : upperUnitriangularSubgroup F n) (v : V),
    Λ (π u.1 v) = (whittakerGenericChar F n hn ψ u : C) * Λ v
/-- Concrete Kirillov intertwining map `v ↦ (p ↦ Λ(π(p) v))` into `Ind_{N_n(F)}^{P_n(F)}(ψ_N)`. -/
def kirillovMap (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) {C : Type v} [Field C] (ψ : AddChar F
    Cˣ) {V : Type w} [AddCommGroup V] [Module C V] (π : Representation C (GL (Fin n) F) V) (Λ : V
    →ₗ[C] C) (hΛ : IsWhittakerFunctional F n hn ψ π Λ) : V →ₗ[C] kirillovInducedSubspace F n hn ψ
    where
  toFun v := ⟨fun p => Λ (π p.1 v), fun u p => by
    dsimp only
    rw [show π (upperToMirabolic F n hn u * p).1 v = π u.1 (π p.1 v) from
      LinearMap.congr_fun (π.map_mul u.1 p.1) v, hΛ u (π p.1 v)]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => by simp)
  map_smul' _ _ := Subtype.ext (funext fun _ => by simp)
@[scoped simp] theorem kirillovMap_eval_one {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) {C : Type v}
    [Field C] (ψ : AddChar F Cˣ) {V : Type w} [AddCommGroup V] [Module C V] (π : Representation C
    (GL (Fin n) F) V) (Λ : V →ₗ[C] C) (hΛ : IsWhittakerFunctional F n hn ψ π Λ) (v : V) :
    (kirillovMap F n hn ψ π Λ hΛ v).1 1 = Λ v := by simp [kirillovMap]
theorem kirillovMap_intertwines {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) {C : Type v} [Field C]
    (ψ : AddChar F Cˣ) {V : Type w} [AddCommGroup V] [Module C V] (π : Representation C (GL (Fin n)
    F) V) (Λ : V →ₗ[C] C) (hΛ : IsWhittakerFunctional F n hn ψ π Λ) (p : mirabolicSubgroup F n hn)
    (v : V) : kirillovMap F n hn ψ π Λ hΛ (π p.1 v) = kirillovInducedRep F n hn ψ p (kirillovMap F n
    hn ψ π Λ hΛ v) :=
  Subtype.ext <| funext fun x => congrArg Λ (LinearMap.congr_fun (π.map_mul x.1 p.1) v).symm
theorem kirillovMap_ne_zero_iff {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) {C : Type v} [Field C]
    (ψ : AddChar F Cˣ) {V : Type w} [AddCommGroup V] [Module C V] (π : Representation C (GL (Fin n)
    F) V) (Λ : V →ₗ[C] C) (hΛ : IsWhittakerFunctional F n hn ψ π Λ) : kirillovMap F n hn ψ π Λ hΛ ≠
    0 ↔ Λ ≠ 0 := by
  refine ⟨fun hK hZero => hK (LinearMap.ext fun _ => Subtype.ext (funext fun _ => ?_)),
    fun hNe hK => hNe (LinearMap.ext fun v => ?_)⟩
  · subst hZero
    rfl
  · have hAtOne : (kirillovMap F n hn ψ π Λ hΛ v).1 1 = 0 := by
      rw [hK]
      rfl
    rw [kirillovMap_eval_one] at hAtOne
    exact hAtOne
theorem ker_kirillovMap_mirabolic_inv {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) {C : Type v}
    [Field C] (ψ : AddChar F Cˣ) {V : Type w} [AddCommGroup V] [Module C V] (π : Representation C
    (GL (Fin n) F) V) (Λ : V →ₗ[C] C) (hΛ : IsWhittakerFunctional F n hn ψ π Λ) {v : V} (hv : v ∈
    LinearMap.ker (kirillovMap F n hn ψ π Λ hΛ)) (p : mirabolicSubgroup F n hn) : π p.1 v ∈
    LinearMap.ker (kirillovMap F n hn ψ π Λ hΛ) := by
  rw [LinearMap.mem_ker] at hv ⊢
  rw [kirillovMap_intertwines, hv, map_zero]
theorem ker_kirillovMap_ne_top {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) {C : Type v} [Field C] (ψ
    : AddChar F Cˣ) {V : Type w} [AddCommGroup V] [Module C V] (π : Representation C (GL (Fin n) F)
    V) (Λ : V →ₗ[C] C) (hΛ : IsWhittakerFunctional F n hn ψ π Λ) (hNe : Λ ≠ 0) : LinearMap.ker
    (kirillovMap F n hn ψ π Λ hΛ) ≠ ⊤ := fun hTop =>
  (kirillovMap_ne_zero_iff n hn ψ π Λ hΛ).2 hNe <| LinearMap.ext fun _ =>
    LinearMap.mem_ker.1 (hTop ▸ Submodule.mem_top)
/-- Irreducibility predicate for a `C`-linear representation of `GL_n(F)`. -/
def IsIrreducibleGLRep {F : Type u} [Field F] {n : ℕ} {C : Type v} [Field C] {V : Type w}
    [AddCommGroup V] [Module C V] (π : Representation C (GL (Fin n) F) V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule C V, (∀ (g : GL (Fin n) F), ∀ w ∈ W, π g w ∈ W) → W = ⊥ ∨ W = ⊤
/-- Mirabolic Whittaker essentiality: every `P_n(F)`-submodule annihilated by `Λ` is `⊥`. -/
def IsMirabolicWhittakerEssential (F : Type u) [Field F] (n : ℕ) (hn : 2 ≤ n) {C : Type v} [Field C]
    {V : Type w} [AddCommGroup V] [Module C V] (π : Representation C (GL (Fin n) F) V) (Λ : V →ₗ[C]
    C) : Prop :=
  ∀ W : Submodule C V,
    (∀ (p : mirabolicSubgroup F n hn), ∀ w ∈ W, π p.1 w ∈ W) → (∀ w ∈ W, Λ w = 0) → W = ⊥
theorem mirabolicEssential_iff_ker_bot {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) {C : Type v}
    [Field C] (ψ : AddChar F Cˣ) {V : Type w} [AddCommGroup V] [Module C V] (π : Representation C
    (GL (Fin n) F) V) (Λ : V →ₗ[C] C) (hΛ : IsWhittakerFunctional F n hn ψ π Λ) :
    IsMirabolicWhittakerEssential F n hn π Λ ↔ LinearMap.ker (kirillovMap F n hn ψ π Λ hΛ) = ⊥ := by
  refine ⟨fun hEss => hEss (LinearMap.ker (kirillovMap F n hn ψ π Λ hΛ))
    (fun p _ hw => ker_kirillovMap_mirabolic_inv n hn ψ π Λ hΛ hw p) (fun w hw => ?_),
    fun hBot W hInv hVanish => (Submodule.eq_bot_iff W).2 fun w hw => ?_⟩
  · rw [LinearMap.mem_ker] at hw
    rw [← kirillovMap_eval_one n hn ψ π Λ hΛ w, hw]
    rfl
  · have hMemKer : w ∈ LinearMap.ker (kirillovMap F n hn ψ π Λ hΛ) :=
      LinearMap.mem_ker.2 (Subtype.ext (funext fun p => hVanish (π p.1 w) (hInv p w hw)))
    rw [hBot, Submodule.mem_bot] at hMemKer
    exact hMemKer
theorem bernstein_kirillov_injective {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) {C : Type v} [Field
    C] (ψ : AddChar F Cˣ) {V : Type w} [AddCommGroup V] [Module C V] (π : Representation C (GL (Fin
    n) F) V) (Λ : V →ₗ[C] C) (hΛ : IsWhittakerFunctional F n hn ψ π Λ) (hIrr : IsIrreducibleGLRep π)
    (hNe : Λ ≠ 0) (S : Set (GL (Fin n) F)) (hGen : Submonoid.closure ((mirabolicSubgroup F n hn :
    Set (GL (Fin n) F)) ∪ S) = ⊤) (hSInv : ∀ g ∈ S, ∀ v ∈ LinearMap.ker (kirillovMap F n hn ψ π Λ
    hΛ), π g v ∈ LinearMap.ker (kirillovMap F n hn ψ π Λ hΛ)) : Function.Injective (kirillovMap F n
    hn ψ π Λ hΛ) := by
  rw [← LinearMap.ker_eq_bot]
  let KSub := LinearMap.ker (kirillovMap F n hn ψ π Λ hΛ)
  let MStab : Submonoid (GL (Fin n) F) :=
    ⟨⟨{g : GL (Fin n) F | ∀ v ∈ KSub, π g v ∈ KSub}, fun {a b} ha hb v hv => by
        rw [LinearMap.congr_fun (π.map_mul a b) v]
        exact ha _ (hb v hv)⟩, fun v hv => by simpa using hv⟩
  have hSub : (mirabolicSubgroup F n hn : Set (GL (Fin n) F)) ∪ S ≤ MStab := by
    rintro g (hgP | hgS)
    · exact fun v hv => ker_kirillovMap_mirabolic_inv n hn ψ π Λ hΛ hv ⟨g, hgP⟩
    · exact hSInv g hgS
  have hTop : MStab = ⊤ := top_unique (hGen ▸ Submonoid.closure_le.2 hSub)
  have hGLInv : ∀ (g : GL (Fin n) F), ∀ w ∈ KSub, π g w ∈ KSub := fun g =>
    Eq.mp (congrArg (fun M : Submonoid (GL (Fin n) F) => g ∈ M) hTop.symm) (Submonoid.mem_top g)
  exact (hIrr.2 KSub hGLInv).resolve_right (ker_kirillovMap_ne_top n hn ψ π Λ hΛ hNe)
/-- Coset-indexed Kirillov realization equipping `V` with evaluation and compact section maps. -/
structure KirillovRealization (C : Type u) [Field C] (Ω : Type v) (V : Type w)
    [AddCommGroup V] [Module C V] where
  /-- Distinguished identity coset `N_{n-1}(F) · 1 · K_0` in `Ω`. -/
  identityCoset : Ω
  /-- Determinant / valuation degree `Ω → ℤ` vanishing at `identityCoset`. -/
  valuationDeg : Ω → ℤ
  /-- Kirillov linear map `V →ₗ[C] (Ω → C)` into coset functions on `Ω`. -/
  kirillovEmbed : V →ₗ[C] (Ω → C)
  /-- Compactly supported Kirillov section `(Ω →₀ C) →ₗ[C] V`. -/
  compactLift : (Ω →₀ C) →ₗ[C] V
/-- Faithfulness and compact-support section laws for `KirillovRealization`. -/
def IsFaithfulKirillovRealization {C : Type u} [Field C] {Ω : Type v} {V : Type w} [AddCommGroup V]
    [Module C V] (K : KirillovRealization C Ω V) : Prop :=
  K.valuationDeg K.identityCoset = 0 ∧ Function.Injective K.kirillovEmbed ∧
    ∀ φ : Ω →₀ C, K.kirillovEmbed (K.compactLift φ) = (φ : Ω → C)
/-- Submodule of finitely supported coset functions `C_c^∞(Ω, C)` inside `Ω → C`. -/
noncomputable def compactCosetSubmodule (C : Type u) [Field C] (Ω : Type v) : Submodule C (Ω → C) :=
    LinearMap.range (Finsupp.lcoeFun : (Ω →₀ C) →ₗ[C] (Ω → C))
theorem compactLift_injective {C : Type u} [Field C] {Ω : Type v} {V : Type w} [AddCommGroup V]
    [Module C V] {K : KirillovRealization C Ω V} (hK : IsFaithfulKirillovRealization K) :
    Function.Injective K.compactLift :=
  fun φ₁ φ₂ hEq => DFunLike.coe_injective (by rw [← hK.2.2 φ₁, ← hK.2.2 φ₂, hEq])
theorem compactCosetSubmodule_le_range {C : Type u} [Field C] {Ω : Type v} {V : Type w}
    [AddCommGroup V] [Module C V] {K : KirillovRealization C Ω V} (hK :
    IsFaithfulKirillovRealization K) : compactCosetSubmodule C Ω ≤ LinearMap.range K.kirillovEmbed
    := by
  rintro _ ⟨φ, rfl⟩
  exact ⟨K.compactLift φ, hK.2.2 φ⟩
/-- Bottom mirabolic submodule `range(compactLift) ≤ V` realizing `(Φ⁺)^{n-1} Ψ⁺(π^{(n)})`. -/
noncomputable def compactKirillovSubmodule {C : Type u} [Field C] {Ω : Type v} {V : Type w}
    [AddCommGroup V] [Module C V] (K : KirillovRealization C Ω V) : Submodule C V :=
  LinearMap.range K.compactLift
/-- Linear isomorphism `(Ω →₀ C) ≃ₗ[C] compactKirillovSubmodule K`. -/
noncomputable def compactKirillovEquivFinsupp {C : Type u} [Field C] {Ω : Type v} {V : Type w}
    [AddCommGroup V] [Module C V] (K : KirillovRealization C Ω V) (hK :
    IsFaithfulKirillovRealization K) : (Ω →₀ C) ≃ₗ[C] compactKirillovSubmodule K :=
  LinearEquiv.ofInjective K.compactLift (compactLift_injective hK)
theorem compactKirillovEquiv_bijective {C : Type u} [Field C] {Ω : Type v} {V : Type w}
    [AddCommGroup V] [Module C V] (K : KirillovRealization C Ω V) (hK :
    IsFaithfulKirillovRealization K) : Function.Bijective (compactKirillovEquivFinsupp K hK) :=
  (compactKirillovEquivFinsupp K hK).bijective
/-- Canonical Whittaker evaluation functional `v ↦ K.kirillovEmbed v K.identityCoset` on `V`. -/
def whittakerFunctionalOfKirillov {C : Type u} [Field C] {Ω : Type v} {V : Type w} [AddCommGroup V]
    [Module C V] (K : KirillovRealization C Ω V) : V →ₗ[C] C :=
  (LinearMap.proj K.identityCoset).comp K.kirillovEmbed
theorem supercuspidal_kirillovRange_eq {C : Type u} [Field C] {Ω : Type v} {V : Type w}
    [AddCommGroup V] [Module C V] {K : KirillovRealization C Ω V} (hK :
    IsFaithfulKirillovRealization K) : compactKirillovSubmodule K = ⊤ ↔ LinearMap.range
    K.kirillovEmbed = compactCosetSubmodule C Ω := by
  refine ⟨fun hTop => le_antisymm ?_ (compactCosetSubmodule_le_range hK),
    fun hEq => eq_top_iff.2 fun v _ => ?_⟩
  · rintro _ ⟨v, rfl⟩
    rcases (hTop ▸ Submodule.mem_top : v ∈ compactKirillovSubmodule K) with ⟨φ, rfl⟩
    exact ⟨φ, (hK.2.2 φ).symm⟩
  · rcases (hEq ▸ ⟨v, rfl⟩ : K.kirillovEmbed v ∈ compactCosetSubmodule C Ω) with ⟨φ, hφ⟩
    exact ⟨φ, hK.2.1 ((hK.2.2 φ).trans hφ)⟩

/-! ### 5. Constant-`1` Kirillov Test Vectors and Universal Pole Avoidance -/

/-- Local zeta / Mellin Laurent polynomial `(Ω →₀ C) →ₗ[C] LaurentPolynomial C`. -/
noncomputable def kirillovZetaLaurent {C : Type u} [Field C] {Ω : Type v} {V : Type w} [AddCommGroup
    V] [Module C V] (K : KirillovRealization C Ω V) : (Ω →₀ C) →ₗ[C] LaurentPolynomial C :=
  Finsupp.lsum C fun ω => (LinearMap.mulRight C (LaurentPolynomial.T (K.valuationDeg ω))).comp
    (Algebra.linearMap C (LaurentPolynomial C))
/-- Evaluates a Laurent polynomial `P : LaurentPolynomial C` at a nonzero scalar `x ≠ 0`. -/
noncomputable def evalLaurentAtNonzero {C : Type u} [Field C] (x : C) (hx : x ≠ 0) (P :
    LaurentPolynomial C) : C :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id C)
    ((Units.coeHom C).comp (zpowersHom Cˣ (Units.mk0 x hx))) (fun _ _ => Commute.all _ _) P
@[scoped simp] theorem evalLaurentAtNonzero_one {C : Type u} [Field C] {x : C} (hx : x ≠ 0) :
    evalLaurentAtNonzero x hx 1 = 1 :=
  map_one (AddMonoidAlgebra.liftNCRingHom (RingHom.id C)
    ((Units.coeHom C).comp (zpowersHom Cˣ (Units.mk0 x hx))) (fun _ _ => Commute.all _ _))
@[scoped simp] theorem evalLaurentAtNonzero_C {C : Type u} [Field C] {x : C} (hx : x ≠ 0) (c : C) :
    evalLaurentAtNonzero x hx (LaurentPolynomial.C c) = c :=
  (AddMonoidAlgebra.liftNCRingHom_single _ _ _ (0 : ℤ) c).trans (by simp)
theorem evalLaurentAtNonzero_mul {C : Type u} [Field C] {x : C} (hx : x ≠ 0) (P Q :
    LaurentPolynomial C) : evalLaurentAtNonzero x hx (P * Q) = evalLaurentAtNonzero x hx P *
    evalLaurentAtNonzero x hx Q :=
  map_mul (AddMonoidAlgebra.liftNCRingHom (RingHom.id C)
    ((Units.coeHom C).comp (zpowersHom Cˣ (Units.mk0 x hx))) (fun _ _ => Commute.all _ _)) P Q
/-- Elementary indicator function `1_{identityCoset}` in `Ω →₀ C`. -/
noncomputable def identityCosetIndicator {C : Type u} [Field C] {Ω : Type v} {V : Type w}
    [AddCommGroup V] [Module C V] (K : KirillovRealization C Ω V) : Ω →₀ C :=
  Finsupp.single K.identityCoset 1
/-- Constant-`1` Kirillov test vector `v_0 ∈ V` lifting `identityCosetIndicator K`. -/
noncomputable def constantOneTestVector {C : Type u} [Field C] {Ω : Type v} {V : Type w}
    [AddCommGroup V] [Module C V] (K : KirillovRealization C Ω V) : V :=
  K.compactLift (identityCosetIndicator K)
theorem kirillovEmbed_constantOne {C : Type u} [Field C] {Ω : Type v} {V : Type w} [AddCommGroup V]
    [Module C V] {K : KirillovRealization C Ω V} (hK : IsFaithfulKirillovRealization K) :
    whittakerFunctionalOfKirillov K (constantOneTestVector K) = 1 ∧ constantOneTestVector K ≠ 0 :=
    by
  have hAtId : whittakerFunctionalOfKirillov K (constantOneTestVector K) = 1 := by
    simp only [whittakerFunctionalOfKirillov, constantOneTestVector, identityCosetIndicator,
      LinearMap.comp_apply, LinearMap.proj_apply]
    rw [hK.2.2]
    simp
  exact ⟨hAtId, fun hZero => by simp [hZero] at hAtId⟩
@[scoped simp] theorem kirillovZeta_identityIndicator {C : Type u} [Field C] {Ω : Type v} {V : Type
    w} [AddCommGroup V] [Module C V] {K : KirillovRealization C Ω V} (hK :
    IsFaithfulKirillovRealization K) : kirillovZetaLaurent K (identityCosetIndicator K) = 1 := by
  simp only [kirillovZetaLaurent, identityCosetIndicator]
  rw [Finsupp.lsum_single]
  simp [hK.1]
theorem universal_pole_avoidance_finset {C : Type u} [Field C] {Ω : Type v} {V : Type w}
    [AddCommGroup V] [Module C V] {K : KirillovRealization C Ω V} (hK :
    IsFaithfulKirillovRealization K) (S_bad : Finset C) : constantOneTestVector K ∈
    compactKirillovSubmodule K ∧ whittakerFunctionalOfKirillov K (constantOneTestVector K) = 1 ∧
    kirillovZetaLaurent K (identityCosetIndicator K) = 1 ∧ ∀ x ∈ S_bad, ∀ (hx : x ≠ 0),
    evalLaurentAtNonzero x hx (kirillovZetaLaurent K (identityCosetIndicator K)) = 1 := by
  refine ⟨⟨identityCosetIndicator K, rfl⟩, (kirillovEmbed_constantOne hK).1,
    kirillovZeta_identityIndicator hK, fun x _ hx => ?_⟩
  rw [kirillovZeta_identityIndicator hK, evalLaurentAtNonzero_one hx]
theorem eulerDenominator_pole_genuine {C : Type u} [Field C] {Ω : Type v} {V : Type w} [AddCommGroup
    V] [Module C V] {K : KirillovRealization C Ω V} (hK : IsFaithfulKirillovRealization K) (N : V
    →ₗ[C] LaurentPolynomial C) (hExt : ∀ φ : Ω →₀ C, N (K.compactLift φ) = kirillovZetaLaurent K φ)
    (D : Polynomial C) (hD0 : D.eval 0 = 1) : Ideal.span (Set.range N) = ⊤ ∧ N
    (constantOneTestVector K) = 1 ∧ D ≠ 0 ∧ ∀ (x : C) (hx : x ≠ 0), D.eval x = 0 →
    evalLaurentAtNonzero x hx (N (constantOneTestVector K)) ≠ 0 := by
  have hN1 : N (constantOneTestVector K) = 1 := by
    rw [constantOneTestVector, hExt, kirillovZeta_identityIndicator hK]
  refine ⟨(Ideal.eq_top_iff_one (Ideal.span (Set.range N))).2
    (Ideal.subset_span ⟨constantOneTestVector K, hN1⟩), hN1,
    fun hZero => by simp [hZero] at hD0, fun x hx _ => ?_⟩
  rw [hN1, evalLaurentAtNonzero_one hx]
  exact one_ne_zero

/-! ### 6. Closed `0`-Binder Ground Producers over `ℚ` and Sharpness Counterexamples -/

/-- First `0`-binder exact mirabolic filtration over `ℚ` (`0 → ℚ² → ℚ³ → ℚ → 0`). -/
def steinbergMirabolicFiltrationQ : MirabolicFiltration ℚ (ℚ × ℚ) ((ℚ × ℚ) × ℚ) ℚ where
  phiPlusEmbed := LinearMap.prod (LinearMap.prod (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ))
    (-(LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ))
  psiPlusQuot := (LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.fst ℚ (ℚ × ℚ) ℚ) +
    (LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.fst ℚ (ℚ × ℚ) ℚ) + LinearMap.snd ℚ (ℚ × ℚ) ℚ
  compactWhittaker := LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ
  totalWhittaker := (LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.fst ℚ (ℚ × ℚ) ℚ) -
    (LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.fst ℚ (ℚ × ℚ) ℚ)
/-- Second distinct `0`-binder exact mirabolic filtration over `ℚ` with weighted Jacquet map. -/
def skewMirabolicFiltrationQ : MirabolicFiltration ℚ (ℚ × ℚ) ((ℚ × ℚ) × ℚ) ℚ where
  phiPlusEmbed := LinearMap.prod (LinearMap.prod (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ))
    (-(LinearMap.fst ℚ ℚ ℚ + LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ))
  psiPlusQuot := (LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.fst ℚ (ℚ × ℚ) ℚ) +
    (LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.fst ℚ (ℚ × ℚ) ℚ) +
    (LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.fst ℚ (ℚ × ℚ) ℚ) + LinearMap.snd ℚ (ℚ × ℚ) ℚ
  compactWhittaker :=
    LinearMap.fst ℚ ℚ ℚ + LinearMap.fst ℚ ℚ ℚ + LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ
  totalWhittaker :=
    (LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.fst ℚ (ℚ × ℚ) ℚ) - LinearMap.snd ℚ (ℚ × ℚ) ℚ
theorem exact_steinbergFiltrationQ : IsExactMirabolicFiltration steinbergMirabolicFiltrationQ := by
  refine ⟨fun ⟨_, _⟩ ⟨_, _⟩ hEq => congrArg Prod.fst hEq, ?_,
    fun y => ⟨((y, 0), 0), by simp [steinbergMirabolicFiltrationQ]⟩,
    LinearMap.ext fun ⟨_, _⟩ => rfl⟩
  rintro ⟨⟨x, y⟩, z⟩
  simp only [steinbergMirabolicFiltrationQ, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, Set.mem_range]
  refine ⟨fun _ => ⟨(x, y), Prod.ext rfl (show -(x + y) = z by linarith)⟩, fun ⟨⟨a, b⟩, hEq⟩ => ?_⟩
  have h1 : a = x := congrArg (fun p => p.1.1) hEq
  have h2 : b = y := congrArg (fun p => p.1.2) hEq
  have h3 : -(a + b) = z := congrArg Prod.snd hEq
  linarith
theorem exact_skewFiltrationQ : IsExactMirabolicFiltration skewMirabolicFiltrationQ := by
  refine ⟨fun ⟨_, _⟩ ⟨_, _⟩ hEq => congrArg Prod.fst hEq, ?_,
    fun y => ⟨((0, 0), y), by simp [skewMirabolicFiltrationQ]⟩,
    LinearMap.ext fun ⟨a, b⟩ => show a - -(a + a + b) = a + a + a + b by ring⟩
  rintro ⟨⟨x, y⟩, z⟩
  simp only [skewMirabolicFiltrationQ, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, Set.mem_range]
  refine ⟨fun _ => ⟨(x, y), Prod.ext rfl (show -(x + x + y) = z by linarith)⟩,
    fun ⟨⟨a, b⟩, hEq⟩ => ?_⟩
  have h1 : a = x := congrArg (fun p => p.1.1) hEq
  have h2 : b = y := congrArg (fun p => p.1.2) hEq
  have h3 : -(a + a + b) = z := congrArg Prod.snd hEq
  linarith
theorem steinbergFiltrationQ_eval : (steinbergMirabolicFiltrationQ.phiPlusEmbed (2, 3)).2 = -5 ∧
    steinbergMirabolicFiltrationQ.psiPlusQuot ((1, 2), 4) = 7 ∧
    steinbergMirabolicFiltrationQ.compactWhittaker (5, 2) = 3 ∧
    steinbergMirabolicFiltrationQ.totalWhittaker ((6, 1), 9) = 5 :=
  ⟨by norm_num [steinbergMirabolicFiltrationQ], by norm_num [steinbergMirabolicFiltrationQ],
    by norm_num [steinbergMirabolicFiltrationQ], by norm_num [steinbergMirabolicFiltrationQ]⟩
theorem skewFiltrationQ_eval : (skewMirabolicFiltrationQ.phiPlusEmbed (2, 3)).2 = -7 ∧
    skewMirabolicFiltrationQ.psiPlusQuot ((1, 2), 4) = 8 ∧ skewMirabolicFiltrationQ.compactWhittaker
    (2, 3) = 9 ∧ skewMirabolicFiltrationQ.totalWhittaker ((6, 1), 2) = 4 :=
  ⟨by norm_num [skewMirabolicFiltrationQ], by norm_num [skewMirabolicFiltrationQ],
    by norm_num [skewMirabolicFiltrationQ], by norm_num [skewMirabolicFiltrationQ]⟩
theorem steinbergFiltrationQ_ne_skew : steinbergMirabolicFiltrationQ ≠ skewMirabolicFiltrationQ :=
    fun hEq => by
  have hVal : steinbergMirabolicFiltrationQ.psiPlusQuot ((1, 2), 4) =
      skewMirabolicFiltrationQ.psiPlusQuot ((1, 2), 4) := by rw [hEq]
  norm_num [steinbergMirabolicFiltrationQ, skewMirabolicFiltrationQ] at hVal
scoped instance instNontrivialMirabolicFiltration : Nontrivial (MirabolicFiltration ℚ (ℚ × ℚ) ((ℚ ×
    ℚ) × ℚ) ℚ) :=
  ⟨⟨steinbergMirabolicFiltrationQ, skewMirabolicFiltrationQ, steinbergFiltrationQ_ne_skew⟩⟩
/-- First `0`-binder faithful Kirillov realization over `ℚ` on `Fin 2` (`GL_1(𝔽_3)`, `2 ≤ 3`). -/
noncomputable def cuspidalF3KirillovQ : KirillovRealization ℚ (Fin 2) (ℚ × ℚ) where
  identityCoset := 0
  valuationDeg := fun i => if i = 0 then 0 else 1
  kirillovEmbed := LinearMap.pi fun i =>
    if i = 0 then LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ
    else LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ
  compactLift := LinearMap.prod ((2⁻¹ : ℚ) • (Finsupp.lapply 0 + Finsupp.lapply 1))
    ((2⁻¹ : ℚ) • (Finsupp.lapply 0 - Finsupp.lapply 1))
/-- Second distinct `0`-binder faithful Kirillov realization on `ℚ × ℚ`. -/
noncomputable def shiftedCosetKirillovQ : KirillovRealization ℚ (Fin 2) (ℚ × ℚ) where
  identityCoset := 1
  valuationDeg := fun i => if i = 1 then 0 else 2
  kirillovEmbed := LinearMap.pi fun i =>
    if i = 0 then LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ
    else LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ
  compactLift := LinearMap.prod
    ((3⁻¹ : ℚ) • (Finsupp.lapply 0 + Finsupp.lapply 1 + Finsupp.lapply 1))
    ((3⁻¹ : ℚ) • (Finsupp.lapply 0 - Finsupp.lapply 1))
theorem faithful_cuspidalF3KirillovQ : IsFaithfulKirillovRealization cuspidalF3KirillovQ := by
  have h10 : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
  refine ⟨by simp [cuspidalF3KirillovQ], ?_, fun φ => ?_⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
    have h0 : a₁ + b₁ = a₂ + b₂ := by simpa [cuspidalF3KirillovQ] using congrFun hEq 0
    have h1 : a₁ - b₁ = a₂ - b₂ := by simpa [cuspidalF3KirillovQ, h10] using congrFun hEq 1
    exact Prod.ext (by linarith) (by linarith)
  · ext i
    fin_cases i
    · exact show ((2⁻¹ : ℚ) * (φ 0 + φ 1)) + ((2⁻¹ : ℚ) * (φ 0 - φ 1)) = φ 0 by ring
    · exact show ((2⁻¹ : ℚ) * (φ 0 + φ 1)) - ((2⁻¹ : ℚ) * (φ 0 - φ 1)) = φ 1 by ring
theorem faithful_shiftedCosetKirillovQ : IsFaithfulKirillovRealization shiftedCosetKirillovQ := by
  have h10 : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
  refine ⟨by simp [shiftedCosetKirillovQ], ?_, fun φ => ?_⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
    have h0 : a₁ + b₁ + b₁ = a₂ + b₂ + b₂ := by simpa [shiftedCosetKirillovQ] using congrFun hEq 0
    have h1 : a₁ - b₁ = a₂ - b₂ := by simpa [shiftedCosetKirillovQ, h10] using congrFun hEq 1
    exact Prod.ext (by linarith) (by linarith)
  · ext i
    fin_cases i
    · exact show ((3⁻¹ : ℚ) * (φ 0 + φ 1 + φ 1)) +
        ((3⁻¹ : ℚ) * (φ 0 - φ 1)) + ((3⁻¹ : ℚ) * (φ 0 - φ 1)) = φ 0 by ring
    · exact show ((3⁻¹ : ℚ) * (φ 0 + φ 1 + φ 1)) - ((3⁻¹ : ℚ) * (φ 0 - φ 1)) = φ 1 by ring
theorem cuspidalF3KirillovQ_eval : cuspidalF3KirillovQ.identityCoset = 0 ∧
    cuspidalF3KirillovQ.valuationDeg 1 = 1 ∧ cuspidalF3KirillovQ.kirillovEmbed (2, 1) 0 = 3 ∧
    (cuspidalF3KirillovQ.compactLift (Finsupp.single 0 2)).1 = 1 :=
  ⟨rfl, by decide, by norm_num [cuspidalF3KirillovQ], by simp [cuspidalF3KirillovQ]⟩
theorem shiftedCosetKirillovQ_eval : shiftedCosetKirillovQ.identityCoset = 1 ∧
    shiftedCosetKirillovQ.valuationDeg 0 = 2 ∧ shiftedCosetKirillovQ.kirillovEmbed (1, 2) 0 = 5 ∧
    (shiftedCosetKirillovQ.compactLift (Finsupp.single 0 3)).1 = 1 :=
  ⟨rfl, by decide, by norm_num [shiftedCosetKirillovQ], by simp [shiftedCosetKirillovQ]⟩
theorem cuspidalF3KirillovQ_ne_shifted : cuspidalF3KirillovQ ≠ shiftedCosetKirillovQ :=
  fun hEq => Fin.zero_ne_one (congrArg KirillovRealization.identityCoset hEq)
scoped instance instNontrivialKirillovRealization : Nontrivial (KirillovRealization ℚ (Fin 2) (ℚ ×
    ℚ)) :=
  ⟨⟨cuspidalF3KirillovQ, shiftedCosetKirillovQ, cuspidalF3KirillovQ_ne_shifted⟩⟩
theorem cuspidalF3KirillovQ_compact_top : compactKirillovSubmodule cuspidalF3KirillovQ = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨a, b⟩ _
  have h01 : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
  refine ⟨Finsupp.single 0 (a + b) + Finsupp.single 1 (a - b), Prod.ext ?_ ?_⟩
  · change (2⁻¹ : ℚ) * ((Finsupp.single 0 (a + b) 0 + Finsupp.single 1 (a - b) 0) +
      (Finsupp.single 0 (a + b) 1 + Finsupp.single 1 (a - b) 1)) = a
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01.symm,
      Finsupp.single_eq_of_ne h01, Finsupp.single_eq_same]
    ring
  · change (2⁻¹ : ℚ) * ((Finsupp.single 0 (a + b) 0 + Finsupp.single 1 (a - b) 0) -
      (Finsupp.single 0 (a + b) 1 + Finsupp.single 1 (a - b) 1)) = b
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01.symm,
      Finsupp.single_eq_of_ne h01, Finsupp.single_eq_same]
    ring
/-- Truncated geometric spherical Whittaker tail `m ↦ 1_{m ≥ 0} · 2^m` on `ℤ`. -/
def sphericalTailQ (m : ℤ) : ℚ := match m with
  | Int.ofNat k => (2 : ℚ) ^ k
  | Int.negSucc _ => 0
/-- Non-supercuspidal generic principal series `(ℤ →₀ ℚ) × ℚ` on `ℤ` with spherical tail. -/
noncomputable def principalSeriesKirillovQ : KirillovRealization ℚ ℤ ((ℤ →₀ ℚ) × ℚ) where
  identityCoset := 0
  valuationDeg := id
  kirillovEmbed :=
    { toFun := fun p m => p.1 m + p.2 * sphericalTailQ m
      map_add' := fun p q => funext fun m => by
        simp only [Prod.fst_add, Prod.snd_add, Finsupp.coe_add, Pi.add_apply]
        ring
      map_smul' := fun r p => funext fun m => by
        simp only [Prod.smul_fst, Prod.smul_snd, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  compactLift := LinearMap.inl ℚ (ℤ →₀ ℚ) ℚ
private theorem exists_nat_outside_finsupp (φ : ℤ →₀ ℚ) : ∃ N : ℕ, φ (N : ℤ) = 0 := by
  refine ⟨φ.support.sup Int.natAbs + 1, ?_⟩
  by_contra hNe
  have hLe : Int.natAbs ((φ.support.sup Int.natAbs + 1 : ℕ) : ℤ) ≤
      φ.support.sup Int.natAbs := Finset.le_sup (Finsupp.mem_support_iff.2 hNe)
  simp only [Int.natAbs_natCast] at hLe
  omega
theorem faithful_principalSeriesKirillovQ : IsFaithfulKirillovRealization principalSeriesKirillovQ
    := by
  refine ⟨rfl, ?_, fun φ => funext fun m => by simp [principalSeriesKirillovQ]⟩
  rintro ⟨φ₁, c₁⟩ ⟨φ₂, c₂⟩ hEq
  rcases exists_nat_outside_finsupp (φ₁ - φ₂) with ⟨N, hOut⟩
  have hAtN : φ₁ (N : ℤ) + c₁ * ((2 : ℚ) ^ N) = φ₂ (N : ℤ) + c₂ * ((2 : ℚ) ^ N) :=
    congrFun hEq (N : ℤ)
  have hPhiEq : φ₁ (N : ℤ) = φ₂ (N : ℤ) := sub_eq_zero.1 (by simpa using hOut)
  rw [hPhiEq] at hAtN
  have hcEq : c₁ = c₂ := mul_right_cancel₀ (pow_ne_zero N (by norm_num)) (add_left_cancel hAtN)
  subst hcEq
  exact Prod.ext (Finsupp.ext fun m => add_right_cancel (congrFun hEq m)) rfl
theorem sphericalTailQ_not_mem_compact : sphericalTailQ ∉ compactCosetSubmodule ℚ ℤ := by
  rintro ⟨φ, hφ⟩
  rcases exists_nat_outside_finsupp φ with ⟨N, hOut⟩
  have hVal : φ (N : ℤ) = (2 : ℚ) ^ N := congrFun hφ (N : ℤ)
  rw [hOut] at hVal
  exact pow_ne_zero N (by norm_num) hVal.symm
theorem compactCoset_lt_principalRange : compactCosetSubmodule ℚ ℤ < LinearMap.range
    principalSeriesKirillovQ.kirillovEmbed := by
  refine lt_of_le_of_ne
    (compactCosetSubmodule_le_range faithful_principalSeriesKirillovQ) (fun hEq => ?_)
  apply sphericalTailQ_not_mem_compact
  rw [hEq]
  exact ⟨(0, 1), funext fun m => by simp [principalSeriesKirillovQ]⟩
/-- Asymptotic Jacquet quotient isomorphism `((ℤ →₀ ℚ) × ℚ ⧸ compactKirillovSubmodule) ≃ₗ[ℚ] ℚ`. -/
noncomputable def principalAsymptoticQuotEquiv : (((ℤ →₀ ℚ) × ℚ) ⧸ compactKirillovSubmodule
    principalSeriesKirillovQ) ≃ₗ[ℚ] ℚ :=
  (Submodule.quotEquivOfEq (compactKirillovSubmodule principalSeriesKirillovQ)
    (LinearMap.ker (LinearMap.snd ℚ (ℤ →₀ ℚ) ℚ)) (by
      ext ⟨φ, c⟩
      simp only [compactKirillovSubmodule, principalSeriesKirillovQ, LinearMap.mem_range,
        LinearMap.inl_apply, Prod.mk.injEq, LinearMap.mem_ker, LinearMap.snd_apply]
      exact ⟨fun ⟨_, _, hc⟩ => hc.symm, fun hc => ⟨φ, rfl, hc.symm⟩⟩)).trans
    (LinearMap.quotKerEquivOfSurjective (LinearMap.snd ℚ (ℤ →₀ ℚ) ℚ) (fun c => ⟨(0, c), rfl⟩))
theorem principalAsymptoticQuot_bijective : Function.Bijective principalAsymptoticQuotEquiv :=
  principalAsymptoticQuotEquiv.bijective
private theorem zmod2_eq_one_of_ne_zero : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
/-- Nontrivial additive character `ψ_2 : AddChar (ZMod 2) ℚˣ` sending `0 ↦ 1` and `1 ↦ -1`. -/
def nontrivialAddCharZMod2 : AddChar (ZMod 2) ℚˣ where
  toFun x := if x = 0 then 1 else -1
  map_zero_eq_one' := rfl
  map_add_eq_mul' a b := by
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    by_cases ha : a = 0
    · simp [ha]
    · rw [zmod2_eq_one_of_ne_zero a ha]
      by_cases hb : b = 0
      · simp [hb]
      · rw [zmod2_eq_one_of_ne_zero b hb]
        refine Units.ext ?_
        change ((if (1 + 1 : ZMod 2) = 0 then (1 : ℚˣ) else -1) : ℚ) = (-1 : ℚ) * (-1)
        simp [h11]
theorem nontrivialAddCharZMod2_one_ne_one : nontrivialAddCharZMod2 (1 : ZMod 2) ≠ 1 := by
  intro hEq
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hVal : ((if (1 : ZMod 2) = 0 then (1 : ℚˣ) else -1) : ℚ) = 1 := congrArg Units.val hEq
  rw [ite_eq_right h10] at hVal
  exact absurd hVal (by norm_num)
theorem mirabolic_gl3_zmod2_ground : whittakerGenericChar (ZMod 2) 3 (by decide)
    nontrivialAddCharZMod2 (unipotentColInUpper (ZMod 2) 3 (by decide) ![0, 1]) = -1 ∧
    mirabolicLeviProj (ZMod 2) 3 (by decide) (mirabolicUnipotentCol (ZMod 2) 3 (by decide) ![0, 1])
    = 1 := by
  refine ⟨?_, mirabolicLeviProj_unipotentCol 3 (by decide) ![0, 1]⟩
  rw [whittakerGenericChar_unipotentCol]
  rfl
/-- Permutation action homomorphism `GL_2(𝔽_2) →* Perm(𝔽_2²)` by matrix-vector multiplication. -/
def gl2PermZMod2 : GL (Fin 2) (ZMod 2) →* Equiv.Perm (Fin 2 → ZMod 2) where
  toFun g :=
    { toFun := fun v => Matrix.mulVec (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) v
      invFun := fun v => Matrix.mulVec g.inv v
      left_inv := fun v => by simp [Matrix.mulVec_mulVec]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec] }
  map_one' := Equiv.ext fun v => by simp
  map_mul' _ _ := Equiv.ext fun v => by simp [Matrix.mulVec_mulVec]
@[scoped simp] theorem gl2PermZMod2_one : gl2PermZMod2 1 = 1 := map_one gl2PermZMod2
/-- Irreducible generic sign representation of `GL_2(𝔽_2) ≃ S_3` over `ℚ`. -/
def signGL2ZMod2Rep : Representation ℚ (GL (Fin 2) (ZMod 2)) ℚ where
  toFun g := LinearMap.mulLeft ℚ
    (((Units.map (Int.castRingHom ℚ).toMonoidHom) (Equiv.Perm.sign (gl2PermZMod2 g)) : ℚˣ) : ℚ)
  map_one' := LinearMap.ext fun _ => by simp
  map_mul' _ _ := LinearMap.ext fun _ => by simp
/-- Evaluation functional `x ↦ x` on `ℚ` for `signGL2ZMod2Rep`. -/
def signGL2WhittakerForm : ℚ →ₗ[ℚ] ℚ := LinearMap.mulRight ℚ 1
private theorem mat2_ext_upper {A B : Matrix (Fin 2) (Fin 2) (ZMod 2)} (h00 : A 0 0 = B 0 0) (h01 :
    A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B :=
  Matrix.ext fun i j => by
    fin_cases i
    · fin_cases j
      · exact h00
      · exact h01
    · fin_cases j
      · exact h10
      · exact h11
theorem isWhittaker_signGL2ZMod2Rep : IsWhittakerFunctional (ZMod 2) 2 (by decide)
    nontrivialAddCharZMod2 signGL2ZMod2Rep signGL2WhittakerForm := by
  intro u v
  have huD : ∀ i : Fin 2, (u.1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i i = 1 := u.2.1
  have huL : (u.1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 0 :=
    u.2.2 1 0 (show (0 : Fin 2) < 1 by decide)
  by_cases h01 : (u.1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 = 0
  · rw [show u = 1 from Subtype.ext (Units.ext (mat2_ext_upper (huD 0) h01 huL (huD 1)))]
    simp [signGL2WhittakerForm]
  · rw [show u = unipotentColInUpper (ZMod 2) 2 (by decide) ![1] from Subtype.ext (Units.ext
        (mat2_ext_upper (huD 0) (zmod2_eq_one_of_ne_zero _ h01) huL (huD 1))),
      whittakerGenericChar_unipotentCol]
    have hSwap : gl2PermZMod2 (unipotentColInUpper (ZMod 2) 2 (by decide) ![1]).1 =
        Equiv.swap ![0, 1] ![1, 1] := by decide
    have hNeSwap : (![0, 1] : Fin 2 → ZMod 2) ≠ ![1, 1] := by decide
    have hChar : ((nontrivialAddCharZMod2 1 : ℚˣ) : ℚ) = -1 := rfl
    simp [signGL2ZMod2Rep, signGL2WhittakerForm, hSwap, Equiv.Perm.sign_swap hNeSwap,
      subLastFinIdx, hChar]
theorem mirabolicEssential_signGL2ZMod2 : IsMirabolicWhittakerEssential (ZMod 2) 2 (by decide)
    signGL2ZMod2Rep signGL2WhittakerForm := by
  rw [mirabolicEssential_iff_ker_bot 2 (by decide) nontrivialAddCharZMod2
    signGL2ZMod2Rep signGL2WhittakerForm isWhittaker_signGL2ZMod2Rep]
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  rw [LinearMap.mem_ker] at hv
  have hAtOne : (kirillovMap (ZMod 2) 2 (by decide) nontrivialAddCharZMod2
      signGL2ZMod2Rep signGL2WhittakerForm isWhittaker_signGL2ZMod2Rep v).1 1 = 0 := by
    rw [hv]
    rfl
  rw [kirillovMap_eval_one] at hAtOne
  simpa [signGL2WhittakerForm] using hAtOne
/-- One-dimensional trivial representation `1_{GL_n(F)}` of `GL_n(F)` on `C`. -/
def trivialGLRep (F : Type u) [Field F] (n : ℕ) (C : Type v) [Field C] : Representation C (GL (Fin
    n) F) C := 1
theorem isIrreducibleGLRep_trivialGLRep (F : Type u) [Field F] (n : ℕ) (C : Type v) [Field C] :
    IsIrreducibleGLRep (trivialGLRep F n C) := by
  refine ⟨inferInstance, fun W _ => ?_⟩
  by_cases hNe : ∃ c ∈ W, c ≠ 0
  · right
    rcases hNe with ⟨c, hcW, hc0⟩
    rw [eq_top_iff]
    intro x _
    have hInv : (Units.mk0 c hc0).inv * c = 1 := (Units.mk0 c hc0).inv_val
    have hOne : (1 : C) ∈ W := hInv ▸ W.smul_mem (Units.mk0 c hc0).inv hcW
    simpa using W.smul_mem x hOne
  · exact Or.inl ((Submodule.eq_bot_iff W).2 fun x hxW => by
      by_contra hx0
      exact hNe ⟨x, hxW, hx0⟩)
theorem whittaker_eq_zero_of_trivialGLRep {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) {C : Type v}
    [Field C] (ψ : AddChar F Cˣ) {a : F} (ha : ψ a ≠ 1) (Λ : C →ₗ[C] C) (hΛ : IsWhittakerFunctional
    F n hn ψ (trivialGLRep F n C) Λ) : Λ = 0 := by
  classical
  let uVec : Fin (n - 1) → F := Function.update 0 (subLastFinIdx n hn) a
  have hAct : Λ (trivialGLRep F n C (unipotentColInUpper F n hn uVec).1 (1 : C)) = Λ 1 := rfl
  have hWhit := hΛ (unipotentColInUpper F n hn uVec) (1 : C)
  rw [hAct, whittakerGenericChar_unipotentCol, show uVec (subLastFinIdx n hn) = a by simp [uVec]]
    at hWhit
  have hDiff : (1 - (ψ a : C)) * Λ 1 = 0 := by linear_combination hWhit
  have hSubNe : (1 : C) - (ψ a : C) ≠ 0 := fun hZero => ha (Units.ext ((sub_eq_zero.1 hZero).symm))
  ext
  exact (mul_eq_zero.1 hDiff).resolve_left hSubNe
theorem not_injective_kirillov_trivialGLRep {F : Type u} [Field F] (n : ℕ) (hn : 2 ≤ n) {C : Type v}
    [Field C] (ψ : AddChar F Cˣ) {a : F} (ha : ψ a ≠ 1) (Λ : C →ₗ[C] C) (hΛ : IsWhittakerFunctional
    F n hn ψ (trivialGLRep F n C) Λ) : ¬ Function.Injective (kirillovMap F n hn ψ (trivialGLRep F n
    C) Λ hΛ) := fun hInj => by
  have hZeroL : Λ = 0 := whittaker_eq_zero_of_trivialGLRep n hn ψ ha Λ hΛ
  have hEq : kirillovMap F n hn ψ (trivialGLRep F n C) Λ hΛ (1 : C) =
      kirillovMap F n hn ψ (trivialGLRep F n C) Λ hΛ (0 : C) :=
    Subtype.ext (funext fun _ => by simp [kirillovMap, hZeroL])
  exact one_ne_zero (hInj hEq)
theorem sharpness_trivialGLRep_gl3_zmod2 : IsIrreducibleGLRep (trivialGLRep (ZMod 2) 3 ℚ) ∧ ¬
    Function.Injective (kirillovMap (ZMod 2) 3 (by decide) nontrivialAddCharZMod2 (trivialGLRep
    (ZMod 2) 3 ℚ) 0 (fun _ _ => by simp)) :=
  ⟨isIrreducibleGLRep_trivialGLRep (ZMod 2) 3 ℚ,
    not_injective_kirillov_trivialGLRep 3 (by decide) nontrivialAddCharZMod2
      nontrivialAddCharZMod2_one_ne_one 0 (fun _ _ => by simp)⟩
end RepresentationTheory.PAdicGroups.BernsteinKirillov
