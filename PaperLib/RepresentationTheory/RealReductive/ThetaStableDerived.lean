module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theta-Stable Borel Subalgebras, Cohomological Induction, and Relative Lie Algebra Cohomology
This module formalizes cohomological induction from theta-stable Borel subalgebras for the
indefinite unitary group $U(p, q)$ and complexified Lie algebra $\mathfrak{gl}_{p+q}(\mathbb{C})$,
following D. A. Vogan and G. J. Zuckerman (1984), Compos. Math. 53, 51--90, Theorem 5.3 and
Proposition 6.19, and A. W. Knapp and D. A. Vogan (1995), Cohomological Induction and Unitary
Representations, Princeton Univ. Press, Chapters V and XI (Theorem 11.129).
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.ThetaStableDerived

/-! ## Section 1: Concrete $U(p, q)$ Cartan Involution and Symmetric Lie Decomposition -/
/-- Diagonal signature entries $+1$ on $\{0, \dots, p-1\}$ and $-1$ on $\{p, \dots, p+q-1\}$. -/
def sigDiag (p q : ℕ) (K : Type*) [Ring K] (i : Fin (p + q)) : K := if i.val < p then 1 else -1
/-- The signature matrix $J_{p,q} = \mathrm{diag}(I_p, -I_q)$ of $U(p, q)$ over $K$. -/
def sigMatrix (p q : ℕ) (K : Type*) [CommRing K] : Matrix (Fin (p + q)) (Fin (p + q)) K :=
  Matrix.diagonal (sigDiag p q K)
private theorem sigDiag_mul_self (p q : ℕ) (K : Type*) [Ring K] (i : Fin (p + q)) :
    sigDiag p q K i * sigDiag p q K i = 1 := by
  unfold sigDiag
  split_ifs
  · exact mul_one 1
  · rw [neg_mul_neg, one_mul]
/-- Entrywise evaluation of the signature matrix $J_{p,q}$ on diagonal and off-diagonal indices. -/
@[simp] theorem sigMatrix_apply (p q : ℕ) (K : Type*) [CommRing K] (i j : Fin (p + q)) :
    sigMatrix p q K i j = if i = j then sigDiag p q K i else 0 :=
  Matrix.diagonal_apply (sigDiag p q K) i j
/-- Involution identity $J_{p,q}^2 = 1$ for the signature matrix. -/
@[simp] theorem sigMatrix_sq (p q : ℕ) (K : Type*) [CommRing K] :
    sigMatrix p q K * sigMatrix p q K = 1 := by
  rw [sigMatrix, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun i : Fin (p + q) => sigDiag p q K i * sigDiag p q K i) = fun _ => (1 : K) :=
    funext (sigDiag_mul_self p q K)
  rw [hdiag, Matrix.diagonal_one]
/-- Exact determinant formula $\det J_{p,q} = (-1)^q$ for the $U(p, q)$ signature matrix. -/
theorem det_sigMatrix (p q : ℕ) (K : Type*) [CommRing K] :
    (sigMatrix p q K).det = (-1 : K) ^ q := by
  rw [sigMatrix, Matrix.det_diagonal, ← Equiv.prod_comp finSumFinEquiv (sigDiag p q K),
    Fintype.prod_sum_type]
  have hleft : (∏ a : Fin p, sigDiag p q K (finSumFinEquiv (Sum.inl a))) = 1 :=
    Finset.prod_eq_one (fun a _ => by simp [sigDiag, a.isLt])
  have hright : (∏ b : Fin q, sigDiag p q K (finSumFinEquiv (Sum.inr b))) = (-1 : K) ^ q := by
    have hconst : ∀ b : Fin q, sigDiag p q K (finSumFinEquiv (Sum.inr b)) = (-1 : K) := fun b => by
      have hge : ¬ (p + b.val < p) := by omega
      simp [sigDiag, hge]
    simp_rw [hconst]
    simp
  rw [hleft, hright, one_mul]
/-- The determinant of $J_{p,q}$ is a unit in every commutative ring $K$. -/
theorem isUnit_det_sigMatrix (p q : ℕ) (K : Type*) [CommRing K] : IsUnit (sigMatrix p q K).det :=
  det_sigMatrix p q K ▸ IsUnit.pow q isUnit_one.neg
/-- Concrete $K$-linear Cartan involution $\theta(X) = J_{p,q} X J_{p,q}$. -/
def cartanInv (p q : ℕ) (K : Type*) [CommRing K] :
    Matrix (Fin (p + q)) (Fin (p + q)) K →ₗ[K] Matrix (Fin (p + q)) (Fin (p + q)) K where
  toFun X := sigMatrix p q K * X * sigMatrix p q K
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp
/-- Matrix formula $\theta(X) = J_{p,q} X J_{p,q}$ for the Cartan involution. -/
@[simp] theorem cartanInv_apply (p q : ℕ) (K : Type*) [CommRing K]
    (X : Matrix (Fin (p + q)) (Fin (p + q)) K) :
    cartanInv p q K X = sigMatrix p q K * X * sigMatrix p q K := rfl
/-- Entrywise action $(\theta(X))_{i,j} = \epsilon_i X_{i,j} \epsilon_j$ of $\theta$. -/
theorem cartanInv_entry (p q : ℕ) (K : Type*) [CommRing K]
    (X : Matrix (Fin (p + q)) (Fin (p + q)) K) (i j : Fin (p + q)) :
    cartanInv p q K X i j = sigDiag p q K i * X i j * sigDiag p q K j := by
  rw [cartanInv_apply, Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [sigMatrix_apply]
    · exact fun m _ hmi => by simp [sigMatrix_apply, hmi.symm]
    · exact fun h => absurd (Finset.mem_univ i) h
  · exact fun m _ hmj => by simp [sigMatrix_apply, hmj]
  · exact fun h => absurd (Finset.mem_univ j) h
/-- Involutivity $\theta(\theta(X)) = X$ and $\mathrm{id} = \theta \circ \theta$ of $\theta$. -/
theorem cartanInv_involutive (p q : ℕ) (K : Type*) [CommRing K]
    (X : Matrix (Fin (p + q)) (Fin (p + q)) K) :
    cartanInv p q K (cartanInv p q K X) = X ∧ (LinearMap.id :
          Matrix (Fin (p + q)) (Fin (p + q)) K →ₗ[K] Matrix (Fin (p + q)) (Fin (p + q)) K) =
        cartanInv p q K ∘ₗ cartanInv p q K := by
  have hpoint : ∀ Y : Matrix (Fin (p + q)) (Fin (p + q)) K,
      cartanInv p q K (cartanInv p q K Y) = Y := by
    intro Y
    ext i j
    rw [cartanInv_entry, cartanInv_entry]
    calc
      sigDiag p q K i * (sigDiag p q K i * Y i j * sigDiag p q K j) * sigDiag p q K j
          = (sigDiag p q K i * sigDiag p q K i) * Y i j *
              (sigDiag p q K j * sigDiag p q K j) := by ring
      _ = 1 * Y i j * 1 := by rw [sigDiag_mul_self, sigDiag_mul_self]
      _ = Y i j := by ring
  refine ⟨hpoint X, ?_⟩
  ext Y i j
  exact (congrArg (fun M => M i j) (hpoint Y)).symm
/-- Lie bracket preservation $\theta(X Y - Y X) = \theta(X)\theta(Y) - \theta(Y)\theta(X)$. -/
theorem cartanInv_lieBracket (p q : ℕ) (K : Type*) [CommRing K]
    (X Y : Matrix (Fin (p + q)) (Fin (p + q)) K) :
    cartanInv p q K (X * Y - Y * X) =
      cartanInv p q K X * cartanInv p q K Y - cartanInv p q K Y * cartanInv p q K X := by
  have hmul : ∀ A B : Matrix (Fin (p + q)) (Fin (p + q)) K,
      cartanInv p q K (A * B) = cartanInv p q K A * cartanInv p q K B := by
    intro A B
    simp only [cartanInv_apply]
    calc
      sigMatrix p q K * (A * B) * sigMatrix p q K
          = sigMatrix p q K * A * 1 * B * sigMatrix p q K := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = sigMatrix p q K * A * (sigMatrix p q K * sigMatrix p q K) * B *
            sigMatrix p q K := by rw [sigMatrix_sq]
      _ = (sigMatrix p q K * A * sigMatrix p q K) *
            (sigMatrix p q K * B * sigMatrix p q K) := by simp only [Matrix.mul_assoc]
  rw [map_sub, hmul X Y, hmul Y X]
/-- Compact $+1$ eigenspace projector $\pi_{\mathfrak{k}}(X) = 2^{-1}(X + \theta(X))$. -/
noncomputable def projK (p q : ℕ) (K : Type*) [Field K] [CharZero K] :
    Matrix (Fin (p + q)) (Fin (p + q)) K →ₗ[K] Matrix (Fin (p + q)) (Fin (p + q)) K :=
  ((Units.mk0 (2 : K) two_ne_zero)⁻¹ : K) • (LinearMap.id + cartanInv p q K)
/-- Noncompact $-1$ eigenspace projector $\pi_{\mathfrak{p}}(X) = 2^{-1}(X - \theta(X))$. -/
noncomputable def projP (p q : ℕ) (K : Type*) [Field K] [CharZero K] :
    Matrix (Fin (p + q)) (Fin (p + q)) K →ₗ[K] Matrix (Fin (p + q)) (Fin (p + q)) K :=
  ((Units.mk0 (2 : K) two_ne_zero)⁻¹ : K) • (LinearMap.id - cartanInv p q K)
private theorem projK_eq (p q : ℕ) (K : Type*) [Field K] [CharZero K] :
    projK p q K = (2 : K)⁻¹ • (LinearMap.id + cartanInv p q K) := rfl
private theorem projP_eq (p q : ℕ) (K : Type*) [Field K] [CharZero K] :
    projP p q K = (2 : K)⁻¹ • (LinearMap.id - cartanInv p q K) := rfl
private theorem cartanInv_invol_point (p q : ℕ) (K : Type*) [CommRing K]
    (X : Matrix (Fin (p + q)) (Fin (p + q)) K) :
    cartanInv p q K (cartanInv p q K X) = X := (cartanInv_involutive p q K X).1
/-- Eigenspace equations $\theta(\pi_{\mathfrak{k}}(X)) = \pi_{\mathfrak{k}}(X)$ and
$\theta(\pi_{\mathfrak{p}}(X)) = -\pi_{\mathfrak{p}}(X)$. -/
theorem cartanInv_projK_projP (p q : ℕ) (K : Type*) [Field K] [CharZero K]
    (X : Matrix (Fin (p + q)) (Fin (p + q)) K) :
    cartanInv p q K (projK p q K X) = projK p q K X ∧
      cartanInv p q K (projP p q K X) = -(projP p q K X) := by
  constructor
  · rw [projK_eq]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add,
      cartanInv_invol_point]
    rw [add_comm ((cartanInv p q K) X) X]
  · rw [projP_eq]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_sub,
      cartanInv_invol_point]
    rw [← smul_neg, neg_sub]
/-- Idempotence $\pi_{\mathfrak{k}} \circ \pi_{\mathfrak{k}} = \pi_{\mathfrak{k}}$ and
$\pi_{\mathfrak{p}} \circ \pi_{\mathfrak{p}} = \pi_{\mathfrak{p}}$. -/
theorem projK_projP_idempotent (p q : ℕ) (K : Type*) [Field K] [CharZero K] :
    projK p q K ∘ₗ projK p q K = projK p q K ∧ projP p q K ∘ₗ projP p q K = projP p q K := by
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  refine ⟨LinearMap.ext (fun X => ?_), LinearMap.ext (fun X => ?_)⟩
  · change (2 : K)⁻¹ • (projK p q K X + cartanInv p q K (projK p q K X)) = projK p q K X
    rw [(cartanInv_projK_projP p q K X).1, ← two_smul K (projK p q K X), smul_smul,
      inv_mul_cancel₀ htwo, one_smul]
  · change (2 : K)⁻¹ • (projP p q K X - cartanInv p q K (projP p q K X)) = projP p q K X
    rw [(cartanInv_projK_projP p q K X).2, sub_neg_eq_add, ← two_smul K (projP p q K X),
      smul_smul, inv_mul_cancel₀ htwo, one_smul]
/-- Mutual orthogonality $\pi_{\mathfrak{k}} \circ \pi_{\mathfrak{p}} = 0$ and
$\pi_{\mathfrak{p}} \circ \pi_{\mathfrak{k}} = 0$. -/
theorem projK_projP_orthogonal (p q : ℕ) (K : Type*) [Field K] [CharZero K] :
    (0 : Matrix (Fin (p + q)) (Fin (p + q)) K →ₗ[K] Matrix (Fin (p + q)) (Fin (p + q)) K) =
        projK p q K ∘ₗ projP p q K ∧
      (0 : Matrix (Fin (p + q)) (Fin (p + q)) K →ₗ[K] Matrix (Fin (p + q)) (Fin (p + q)) K) =
        projP p q K ∘ₗ projK p q K := by
  refine ⟨(LinearMap.ext (fun X => ?_)).symm, (LinearMap.ext (fun X => ?_)).symm⟩
  · change (2 : K)⁻¹ • (projP p q K X + cartanInv p q K (projP p q K X)) = 0
    rw [(cartanInv_projK_projP p q K X).2, add_neg_cancel, smul_zero]
  · change (2 : K)⁻¹ • (projK p q K X - cartanInv p q K (projK p q K X)) = 0
    rw [(cartanInv_projK_projP p q K X).1, sub_self, smul_zero]
/-- Direct-sum decomposition $X = \pi_{\mathfrak{k}}(X) + \pi_{\mathfrak{p}}(X)$ over $K$. -/
theorem cartan_direct_sum (p q : ℕ) (K : Type*) [Field K] [CharZero K]
    (X : Matrix (Fin (p + q)) (Fin (p + q)) K) :
    X = projK p q K X + projP p q K X := by
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  ext i j
  rw [projK_eq, projP_eq]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [htwo]
  ring
private theorem mem_range_projK_iff (p q : ℕ) (K : Type*) [Field K] [CharZero K]
    (X : Matrix (Fin (p + q)) (Fin (p + q)) K) :
    X ∈ LinearMap.range (projK p q K) ↔ cartanInv p q K X = X := by
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  refine ⟨fun ⟨Y, hY⟩ => hY ▸ (cartanInv_projK_projP p q K Y).1, fun hX => ⟨X, ?_⟩⟩
  rw [projK_eq]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
  rw [hX, ← two_smul K X, smul_smul, inv_mul_cancel₀ htwo, one_smul]
private theorem mem_range_projP_iff (p q : ℕ) (K : Type*) [Field K] [CharZero K]
    (X : Matrix (Fin (p + q)) (Fin (p + q)) K) :
    X ∈ LinearMap.range (projP p q K) ↔ cartanInv p q K X = -X := by
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  refine ⟨fun ⟨Y, hY⟩ => hY ▸ (cartanInv_projK_projP p q K Y).2, fun hX => ⟨X, ?_⟩⟩
  rw [projP_eq]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
  rw [hX, sub_neg_eq_add, ← two_smul K X, smul_smul, inv_mul_cancel₀ htwo, one_smul]
/-- Symmetric $\mathbb{Z}/2\mathbb{Z}$ Cartan Lie grading $[\mathfrak{k}, \mathfrak{k}] \subseteq
\mathfrak{k}$, $[\mathfrak{k}, \mathfrak{p}] \subseteq \mathfrak{p}$, and
$[\mathfrak{p}, \mathfrak{p}] \subseteq \mathfrak{k}$. -/
theorem cartan_lie_grading (p q : ℕ) (K : Type*) [Field K] [CharZero K]
    (X Y : Matrix (Fin (p + q)) (Fin (p + q)) K) :
    (X ∈ LinearMap.range (projK p q K) → Y ∈ LinearMap.range (projK p q K) →
        X * Y - Y * X ∈ LinearMap.range (projK p q K)) ∧
      (X ∈ LinearMap.range (projK p q K) → Y ∈ LinearMap.range (projP p q K) →
        X * Y - Y * X ∈ LinearMap.range (projP p q K)) ∧
      (X ∈ LinearMap.range (projP p q K) → Y ∈ LinearMap.range (projP p q K) →
        X * Y - Y * X ∈ LinearMap.range (projK p q K)) := by
  refine ⟨fun hX hY => ?_, fun hX hY => ?_, fun hX hY => ?_⟩
  · rw [mem_range_projK_iff] at hX hY ⊢
    rw [cartanInv_lieBracket, hX, hY]
  · rw [mem_range_projK_iff] at hX
    rw [mem_range_projP_iff] at hY ⊢
    rw [cartanInv_lieBracket, hX, hY, mul_neg, neg_mul, sub_neg_eq_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply]
    ring
  · rw [mem_range_projP_iff] at hX hY
    rw [mem_range_projK_iff, cartanInv_lieBracket, hX, hY, neg_mul_neg, neg_mul_neg]
/-- Compact root pairs $\Delta(\mathfrak{k}_{\mathbb{C}})$ of $\mathfrak{gl}_{p+q}(\mathbb{C})$. -/
def cptRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) := Finset.filter
    (fun r => r.1 ≠ r.2 ∧ ((r.1.val < p ∧ r.2.val < p) ∨ (p ≤ r.1.val ∧ p ≤ r.2.val)))
    Finset.univ
/-- Upper-right holomorphic noncompact root pairs $\Delta(\mathfrak{p}^+)$. -/
def pPlusRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) :=
  Finset.filter (fun r => r.1.val < p ∧ p ≤ r.2.val) Finset.univ
/-- Lower-left antiholomorphic noncompact root pairs $\Delta(\mathfrak{p}^-)$. -/
def pMinusRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) :=
  Finset.filter (fun r => p ≤ r.1.val ∧ r.2.val < p) Finset.univ
/-- Full noncompact root set $\Delta(\mathfrak{p}_{\mathbb{C}}) =
\Delta(\mathfrak{p}^+) \cup \Delta(\mathfrak{p}^-)$. -/
def pRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) := pPlusRoots p q ∪ pMinusRoots p q
private theorem mem_pRoots_iff (p q : ℕ) (r : Fin (p + q) × Fin (p + q)) :
    r ∈ pRoots p q ↔ (r.1.val < p ∧ p ≤ r.2.val) ∨ (p ≤ r.1.val ∧ r.2.val < p) := by
  simp [pRoots, pPlusRoots, pMinusRoots]
private theorem sigDiag_mul_dichotomy (p q : ℕ) (K : Type*) [Ring K] (i j : Fin (p + q)) :
    ((i, j) ∈ pRoots p q → sigDiag p q K i * sigDiag p q K j = -1) ∧
      ((i, j) ∉ pRoots p q → sigDiag p q K i * sigDiag p q K j = 1) := by
  rw [mem_pRoots_iff]
  dsimp only
  unfold sigDiag
  constructor
  · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
    · have hnj : ¬ (j.val < p) := by omega
      simp [hi, hnj]
    · have hni : ¬ (i.val < p) := by omega
      simp [hni, hj]
  · intro hnot
    by_cases hi : i.val < p
    · by_cases hj : j.val < p
      · simp [hi, hj]
      · exact False.elim (hnot (Or.inl ⟨hi, Nat.le_of_not_lt hj⟩))
    · by_cases hj : j.val < p
      · exact False.elim (hnot (Or.inr ⟨Nat.le_of_not_lt hi, hj⟩))
      · simp [hi, hj]
/-- Explicit $K$-linear isomorphism between $\mathfrak{p}_K = \mathrm{range}(\pi_{\mathfrak{p}})$
and coordinate functions on $\Delta(\mathfrak{p}_{\mathbb{C}})$. -/
noncomputable def projPRangeEquiv (p q : ℕ) (K : Type*) [Field K] [CharZero K] :
    LinearMap.range (projP p q K) ≃ₗ[K] ({r // r ∈ pRoots p q} → K) where
  toFun X r := X.1 r.1.1 r.1.2
  invFun f := ⟨Matrix.of (fun i j => if h : (i, j) ∈ pRoots p q then f ⟨(i, j), h⟩ else 0), by
      rw [mem_range_projP_iff]
      ext i j
      rw [cartanInv_entry, Matrix.neg_apply]
      simp only [Matrix.of_apply]
      split_ifs with h
      · have hsig := (sigDiag_mul_dichotomy p q K i j).1 h
        calc
          sigDiag p q K i * f ⟨(i, j), h⟩ * sigDiag p q K j
              = (sigDiag p q K i * sigDiag p q K j) * f ⟨(i, j), h⟩ := by ring
          _ = -1 * f ⟨(i, j), h⟩ := by rw [hsig]
          _ = -f ⟨(i, j), h⟩ := by ring
      · ring⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv X := by
    have htwo : (2 : K) ≠ 0 := two_ne_zero
    have hθ : cartanInv p q K X.1 = -X.1 := (mem_range_projP_iff p q K X.1).1 X.2
    apply Subtype.ext
    ext i j
    dsimp only
    rw [Matrix.of_apply]
    split_ifs with h
    · rfl
    · have hentry : sigDiag p q K i * X.1 i j * sigDiag p q K j = -(X.1 i j) := by
        rw [← cartanInv_entry, hθ, Matrix.neg_apply]
      have hprod1 := (sigDiag_mul_dichotomy p q K i j).2 h
      have hdouble : (2 : K) * X.1 i j = 0 := by
        calc
          (2 : K) * X.1 i j
              = X.1 i j + (sigDiag p q K i * sigDiag p q K j) * X.1 i j := by
                rw [hprod1]
                ring
          _ = X.1 i j + sigDiag p q K i * X.1 i j * sigDiag p q K j := by ring
          _ = X.1 i j + -(X.1 i j) := by rw [hentry]
          _ = 0 := by ring
      exact ((mul_eq_zero.1 hdouble).resolve_left htwo).symm
  right_inv f := by
    funext r
    dsimp only
    rw [Matrix.of_apply]
    simp [r.2]
private theorem card_filter_compl_univ {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Finset.filter P Finset.univ).card + (Finset.filter (fun x => ¬ P x) Finset.univ).card =
      Fintype.card α := by
  classical
  have hu : (Finset.univ : Finset α) =
      Finset.filter P Finset.univ ∪ Finset.filter (fun x => ¬ P x) Finset.univ :=
    Finset.ext (fun x => by simp [em (P x)])
  have hd : Disjoint (Finset.filter P Finset.univ) (Finset.filter (fun x => ¬ P x) Finset.univ) :=
    Finset.disjoint_filter.2 (fun _ _ h1 h2 => h2 h1)
  have hc := congrArg Finset.card hu
  rw [Finset.card_univ, Finset.card_union_of_disjoint hd] at hc
  exact hc.symm
private theorem card_offDiag_fin (n : ℕ) :
    (Finset.filter (fun ab : Fin n × Fin n => ab.1 ≠ ab.2) Finset.univ).card =
      2 * Nat.choose n 2 := by
  have hpart := card_filter_compl_univ (fun ab : Fin n × Fin n => ab.1 ≠ ab.2)
  have heq : Finset.filter (fun ab : Fin n × Fin n => ¬ ab.1 ≠ ab.2) Finset.univ =
      Finset.image (fun i : Fin n => (i, i)) Finset.univ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_image,
      Prod.mk.injEq]
    exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, h1, h2⟩ => h1.symm.trans h2⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_fin,
    Fintype.card_prod, Fintype.card_fin] at hpart
  have hchoose : 2 * Nat.choose n 2 = n * (n - 1) :=
    Nat.choose_two_right n ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  rw [hchoose]
  cases n with
  | zero => simp at hpart ⊢
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega
/-- Exact noncompact root counts $|\Delta(\mathfrak{p}^+)| = p q$,
$|\Delta(\mathfrak{p}^-)| = p q$, and $|\Delta(\mathfrak{p}_{\mathbb{C}})| = 2 p q$. -/
theorem card_pRoots (p q : ℕ) : (pPlusRoots p q).card = p * q ∧ (pMinusRoots p q).card = p * q ∧
      (pRoots p q).card = 2 * p * q ∧ Disjoint (pPlusRoots p q) (pMinusRoots p q) := by
  have hplus : (pPlusRoots p q).card = p * q := by
    rw [← (by simp : (Finset.univ : Finset (Fin p × Fin q)).card = p * q)]
    symm
    refine Finset.card_bij (fun ab : Fin p × Fin q => fun _ =>
        (finSumFinEquiv (Sum.inl ab.1), finSumFinEquiv (Sum.inr ab.2))) ?_ ?_ ?_
    · exact fun ab _ => by
        simp [pPlusRoots, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, ab.1.isLt]
    · exact fun _ _ _ _ heq => Prod.ext (Sum.inl.inj (finSumFinEquiv.injective (Prod.mk.inj heq).1))
        (Sum.inr.inj (finSumFinEquiv.injective (Prod.mk.inj heq).2))
    · intro r hr
      simp only [pPlusRoots, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨(⟨r.1.val, hr.1⟩, ⟨r.2.val - p, by omega⟩), Finset.mem_univ _,
        Prod.ext (Fin.ext (by simp [finSumFinEquiv_apply_left])) (Fin.ext ?_)⟩
      simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]
      omega
  have hminus : (pMinusRoots p q).card = p * q := by
    rw [← hplus]
    refine Finset.card_bij (fun r _ => (r.2, r.1)) ?_ ?_ ?_
    · intro r hr
      simp only [pMinusRoots, pPlusRoots, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨hr.2, hr.1⟩
    · exact fun _ _ _ _ heq => Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
    · intro r hr
      simp only [pMinusRoots, pPlusRoots, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨(r.2, r.1), ⟨hr.2, hr.1⟩, rfl⟩
  have hdisj : Disjoint (pPlusRoots p q) (pMinusRoots p q) := Finset.disjoint_left.2 (fun _ h1 h2 =>
    by simp only [pPlusRoots, pMinusRoots, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
       omega)
  have htot : (pRoots p q).card = 2 * p * q := by
    rw [pRoots, Finset.card_union_of_disjoint hdisj, hplus, hminus]
    ring
  exact ⟨hplus, hminus, htot, hdisj⟩
/-- Unconditional compact root cardinality $|\Delta(\mathfrak{k}_{\mathbb{C}})| =
2(\binom{p}{2} + \binom{q}{2})$. -/
theorem card_cptRoots_uncond (p q : ℕ) :
    (cptRoots p q).card = 2 * (Nat.choose p 2 + Nat.choose q 2) := by
  have hoff := card_offDiag_fin (p + q)
  have hunion : Finset.filter (fun r : Fin (p + q) × Fin (p + q) => r.1 ≠ r.2) Finset.univ =
      cptRoots p q ∪ pRoots p q := by
    ext ⟨i, j⟩
    simp only [cptRoots, pRoots, pPlusRoots, pMinusRoots, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union]
    refine ⟨fun hne => ?_, fun h => h.elim (fun h1 => h1.1) (fun h2 => fun heq => by
      rw [heq] at h2
      omega)⟩
    by_cases hi : i.val < p
    · exact (lt_or_ge j.val p).elim (fun hj => Or.inl ⟨hne, Or.inl ⟨hi, hj⟩⟩)
        (fun hj => Or.inr (Or.inl ⟨hi, hj⟩))
    · exact (lt_or_ge j.val p).elim (fun hj => Or.inr (Or.inr ⟨Nat.le_of_not_lt hi, hj⟩))
        (fun hj => Or.inl ⟨hne, Or.inr ⟨Nat.le_of_not_lt hi, hj⟩⟩)
  have hdisj : Disjoint (cptRoots p q) (pRoots p q) := Finset.disjoint_left.2 (fun _ h1 h2 => by
    simp only [cptRoots, pRoots, pPlusRoots, pMinusRoots, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union] at h1 h2
    omega)
  rw [hunion, Finset.card_union_of_disjoint hdisj, (card_pRoots p q).2.2.1] at hoff
  have hc1 : 2 * Nat.choose p 2 = p * (p - 1) :=
    Nat.choose_two_right p ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd
  have hc2 : 2 * Nat.choose q 2 = q * (q - 1) :=
    Nat.choose_two_right q ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd
  have hc3 : 2 * Nat.choose (p + q) 2 = (p + q) * (p + q - 1) :=
    Nat.choose_two_right (p + q) ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self (p + q)).two_dvd
  have hident : p * (p - 1) + q * (q - 1) + 2 * p * q = (p + q) * (p + q - 1) := by
    rcases p with _ | p'
    · simp
    · rcases q with _ | q'
      · simp
      · change (p' + 1) * p' + (q' + 1) * q' + 2 * (p' + 1) * (q' + 1) =
            (p' + 1 + (q' + 1)) * (p' + 1 + q')
        ring
  omega
/-- Guarded compact root count $|\Delta(\mathfrak{k}_{\mathbb{C}})| = p(p - 1) + q(q - 1)$ when
$1 \le p$ and $1 \le q$. -/
theorem card_cptRoots {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (cptRoots p q).card = p * (p - 1) + q * (q - 1) := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
  have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq
  rw [card_cptRoots_uncond, Nat.mul_add, ← hp1, ← hq1, Nat.choose_two_right, Nat.choose_two_right,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]

/-! ## Section 2: Theta-Stable Borel Subalgebras, Middle Degree, and Good-Range Shifts -/
/-- Filtration rank permutation parameterizing a $\theta$-stable Borel subalgebra of $U(p, q)$. -/
structure ThetaBorelOrder (p q : ℕ) where
  /-- Bijection sending each coordinate $i \in \mathrm{Fin}(p + q)$ to its filtration rank. -/
  rank : Equiv.Perm (Fin (p + q))
/-- Standard holomorphic $\theta$-stable Borel subalgebra given by the identity ordering. -/
def stdBorel (p q : ℕ) : ThetaBorelOrder p q := ⟨Equiv.refl (Fin (p + q))⟩
/-- Matrix membership in the $\theta$-stable Borel subalgebra $\mathfrak{b}_K(B)$. -/
def InBorelSubalg {p q : ℕ} {K : Type*} [Zero K] (B : ThetaBorelOrder p q)
    (X : Matrix (Fin (p + q)) (Fin (p + q)) K) : Prop :=
  ∀ i j : Fin (p + q), (B.rank j).val < (B.rank i).val → X i j = 0
/-- Stability of $\mathfrak{b}_K(B)$ under $\theta$, $\pi_{\mathfrak{k}}$, $\pi_{\mathfrak{p}}$,
and the Lie bracket $[X, Y] = X Y - Y X$. -/
theorem inBorelSubalg_theta_lie {p q : ℕ} (K : Type*) [Field K] [CharZero K]
    (B : ThetaBorelOrder p q) (X Y : Matrix (Fin (p + q)) (Fin (p + q)) K)
    (hX : InBorelSubalg B X) (hY : InBorelSubalg B Y) :
    InBorelSubalg B (cartanInv p q K X) ∧ InBorelSubalg B (projK p q K X) ∧
      InBorelSubalg B (projP p q K X) ∧
      InBorelSubalg B (X * Y - Y * X) := by
  have hθ : InBorelSubalg B (cartanInv p q K X) := fun i j hij => by
    rw [cartanInv_entry, hX i j hij]
    ring
  have hK : InBorelSubalg B (projK p q K X) := fun i j hij => by
    simp only [projK, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      Matrix.smul_apply, Matrix.add_apply, hX i j hij, hθ i j hij, add_zero, smul_zero]
  have hP : InBorelSubalg B (projP p q K X) := fun i j hij => by
    simp only [projP, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Matrix.smul_apply, Matrix.sub_apply, hX i j hij, hθ i j hij, sub_zero, smul_zero]
  have hmul : ∀ A C : Matrix (Fin (p + q)) (Fin (p + q)) K,
      InBorelSubalg B A → InBorelSubalg B C → InBorelSubalg B (A * C) := by
    intro A C hA hC i j hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro m _
    by_cases him : (B.rank m).val < (B.rank i).val
    · rw [hA i m him, zero_mul]
    · have hmj : (B.rank j).val < (B.rank m).val := by omega
      rw [hC m j hmj, mul_zero]
  refine ⟨hθ, hK, hP, fun i j hij => ?_⟩
  rw [Matrix.sub_apply, hmul X Y hX hY i j hij, hmul Y X hY hX i j hij, sub_zero]
/-- Full set $\Delta^+(\mathfrak{u})$ of $\mathfrak{b}$-positive roots of $B$. -/
def posRoots {p q : ℕ} (B : ThetaBorelOrder p q) : Finset (Fin (p + q) × Fin (p + q)) :=
  Finset.filter (fun r => (B.rank r.1).val < (B.rank r.2).val) Finset.univ
/-- Compact $\mathfrak{b}$-positive roots of $B$. -/
def cptPosRoots {p q : ℕ} (B : ThetaBorelOrder p q) : Finset (Fin (p + q) × Fin (p + q)) :=
  Finset.filter (fun r => r ∈ cptRoots p q) (posRoots B)
/-- Holomorphic noncompact $\mathfrak{b}$-positive roots of $B$. -/
def upPlusRoots {p q : ℕ} (B : ThetaBorelOrder p q) : Finset (Fin (p + q) × Fin (p + q)) :=
  Finset.filter (fun r => r ∈ pPlusRoots p q) (posRoots B)
/-- Antiholomorphic noncompact $\mathfrak{b}$-positive roots of $B$. -/
def upMinusRoots {p q : ℕ} (B : ThetaBorelOrder p q) : Finset (Fin (p + q) × Fin (p + q)) :=
  Finset.filter (fun r => r ∈ pMinusRoots p q) (posRoots B)
/-- Noncompact $\mathfrak{b}$-positive roots of $B$. -/
def upRoots {p q : ℕ} (B : ThetaBorelOrder p q) : Finset (Fin (p + q) × Fin (p + q)) :=
  Finset.filter (fun r => r ∈ pRoots p q) (posRoots B)
/-- Cohomological induction middle degree $S(p, q) = \binom{p}{2} + \binom{q}{2}$. -/
def middleDeg (p q : ℕ) : ℕ := Nat.choose p 2 + Nat.choose q 2
/-- Holomorphic Hodge degree $r(\mathfrak{b}) = |\Delta^+(\mathfrak{u} \cap \mathfrak{p}^+)|$. -/
def holDeg {p q : ℕ} (B : ThetaBorelOrder p q) : ℕ := (upPlusRoots B).card
/-- Antiholomorphic Hodge degree $s(\mathfrak{b})$ of $B$. -/
def antiDeg {p q : ℕ} (B : ThetaBorelOrder p q) : ℕ := (upMinusRoots B).card
/-- Disjoint positive-root partitions into compact, holomorphic, and antiholomorphic roots. -/
theorem posRoots_partition {p q : ℕ} (B : ThetaBorelOrder p q) :
    posRoots B = cptPosRoots B ∪ upRoots B ∧ Disjoint (cptPosRoots B) (upRoots B) ∧
      upRoots B = upPlusRoots B ∪ upMinusRoots B ∧ Disjoint (upPlusRoots B) (upMinusRoots B) := by
  have h1 : posRoots B = cptPosRoots B ∪ upRoots B := by
    ext ⟨i, j⟩
    simp only [posRoots, cptPosRoots, upRoots, cptRoots, pRoots, pPlusRoots, pMinusRoots,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨fun hlt => ?_, fun h => h.elim (fun h' => h'.1) (fun h' => h'.1)⟩
    have hne : i ≠ j := fun heq => Nat.lt_irrefl _ (heq ▸ hlt)
    by_cases hi : i.val < p
    · exact (lt_or_ge j.val p).elim (fun hj => Or.inl ⟨hlt, hne, Or.inl ⟨hi, hj⟩⟩)
        (fun hj => Or.inr ⟨hlt, Or.inl ⟨hi, hj⟩⟩)
    · exact (lt_or_ge j.val p).elim (fun hj => Or.inr ⟨hlt, Or.inr ⟨Nat.le_of_not_lt hi, hj⟩⟩)
        (fun hj => Or.inl ⟨hlt, hne, Or.inr ⟨Nat.le_of_not_lt hi, hj⟩⟩)
  have h2 : Disjoint (cptPosRoots B) (upRoots B) := Finset.disjoint_left.2 (fun _ hr1 hr2 => by
    simp only [cptPosRoots, upRoots, cptRoots, pRoots, pPlusRoots, pMinusRoots,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hr1 hr2
    omega)
  have h3 : upRoots B = upPlusRoots B ∪ upMinusRoots B := Finset.ext (fun r => by
    simp only [upRoots, upPlusRoots, upMinusRoots, pRoots, Finset.mem_filter, Finset.mem_union]
    tauto)
  have h4 : Disjoint (upPlusRoots B) (upMinusRoots B) := Finset.disjoint_left.2 (fun _ h1 h2 => by
    simp only [upPlusRoots, upMinusRoots, pPlusRoots, pMinusRoots, Finset.mem_filter,
      Finset.mem_univ, true_and] at h1 h2
    omega)
  exact ⟨h1, h2, h3, h4⟩
private theorem two_mul_card_pos_half {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n × Fin n))
    (hirr : ∀ r ∈ S, r.1 ≠ r.2) (hsym : ∀ r ∈ S, (r.2, r.1) ∈ S) :
    2 * (Finset.filter (fun r => (σ r.1).val < (σ r.2).val) S).card = S.card := by
  let posS := Finset.filter (fun r => (σ r.1).val < (σ r.2).val) S
  let negS := Finset.filter (fun r => (σ r.2).val < (σ r.1).val) S
  have hunion : S = posS ∪ negS := by
    ext r
    simp only [posS, negS, Finset.mem_filter, Finset.mem_union]
    refine ⟨fun hr => ?_, fun h => h.elim (fun h' => h'.1) (fun h' => h'.1)⟩
    exact (Nat.lt_or_gt_of_ne (fun hv => hirr r hr (σ.injective (Fin.ext hv)))).elim
      (fun hlt => Or.inl ⟨hr, hlt⟩) (fun hgt => Or.inr ⟨hr, hgt⟩)
  have hdisj : Disjoint posS negS := Finset.disjoint_left.2 (fun _ h1 h2 => by
    simp only [posS, negS, Finset.mem_filter] at h1 h2
    omega)
  have hswap : posS.card = negS.card := Finset.card_bij (fun r _ => (r.2, r.1))
    (fun r hr => Finset.mem_filter.2 ⟨hsym r (Finset.mem_filter.1 hr).1,
      (Finset.mem_filter.1 hr).2⟩)
    (fun _ _ _ _ heq => Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
    (fun r hr => ⟨(r.2, r.1), Finset.mem_filter.2
      ⟨hsym r (Finset.mem_filter.1 hr).1, (Finset.mem_filter.1 hr).2⟩, rfl⟩)
  have hcardS : S.card = posS.card + posS.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, ← hswap]
  change 2 * posS.card = S.card
  omega
/-- Every $\theta$-stable Borel $B$ of $U(p, q)$ has $\binom{p + q}{2}$ positive roots. -/
theorem card_posRoots {p q : ℕ} (B : ThetaBorelOrder p q) :
    Nat.choose (p + q) 2 = (posRoots B).card := by
  let offd := Finset.filter (fun r : Fin (p + q) × Fin (p + q) => r.1 ≠ r.2) Finset.univ
  have heq : posRoots B = Finset.filter (fun r => (B.rank r.1).val < (B.rank r.2).val) offd :=
    Finset.ext (fun r => by
      simp only [posRoots, offd, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨fun heq => Nat.lt_irrefl _ (heq ▸ h), h⟩, fun h => h.2⟩)
  have hhalf := two_mul_card_pos_half B.rank offd (fun r hr => (Finset.mem_filter.1 hr).2)
    (fun r hr => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hr).2.symm⟩)
  have hoff : offd.card = 2 * Nat.choose (p + q) 2 := card_offDiag_fin (p + q)
  rw [heq]
  omega
/-- Universal compact nilradical dimension $|\Delta^+(\mathfrak{u} \cap \mathfrak{k}_{\mathbb{C}})|
= S(p, q) = \binom{p}{2} + \binom{q}{2}$. -/
theorem card_cptPosRoots {p q : ℕ} (B : ThetaBorelOrder p q) :
    (cptPosRoots B).card = middleDeg p q := by
  have hcomm : cptPosRoots B =
      Finset.filter (fun r => (B.rank r.1).val < (B.rank r.2).val) (cptRoots p q) :=
    Finset.ext (fun r => by
      simp only [cptPosRoots, posRoots, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm)
  have hhalf := two_mul_card_pos_half B.rank (cptRoots p q)
    (fun r hr => (Finset.mem_filter.1 hr).2.1) (fun r hr => by
      simp only [cptRoots, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨hr.1.symm, hr.2.elim (fun h => Or.inl ⟨h.2, h.1⟩) (fun h => Or.inr ⟨h.2, h.1⟩)⟩)
  have htot : (cptRoots p q).card = 2 * middleDeg p q := card_cptRoots_uncond p q
  rw [hcomm]
  omega
/-- Guarded formula $S(p, q) = \frac{p(p - 1)}{2} + \frac{q(q - 1)}{2}$ for $1 \le p$ and
$1 \le q$. -/
theorem middleDeg_nat_sub {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (B : ThetaBorelOrder p q) :
    middleDeg p q = p * (p - 1) / 2 + q * (q - 1) / 2 ∧
      (cptPosRoots B).card = p * (p - 1) / 2 + q * (q - 1) / 2 := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
  have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq
  have hmid : middleDeg p q = p * (p - 1) / 2 + q * (q - 1) / 2 := by
    rw [middleDeg, ← hp1, ← hq1, Nat.choose_two_right, Nat.choose_two_right]
  exact ⟨hmid, (card_cptPosRoots B).trans hmid⟩
/-- Noncompact nilradical dimension $|\Delta^+(\mathfrak{u} \cap \mathfrak{p}_{\mathbb{C}})| =
p q = r(\mathfrak{b}) + s(\mathfrak{b})$ and standard holomorphic values $(p q, 0)$. -/
theorem card_upRoots_hodge {p q : ℕ} (B : ThetaBorelOrder p q) : (upRoots B).card = p * q ∧
      p * q = holDeg B + antiDeg B ∧ p * q = holDeg (stdBorel p q) ∧
      0 = antiDeg (stdBorel p q) := by
  have hcomm : upRoots B =
      Finset.filter (fun r => (B.rank r.1).val < (B.rank r.2).val) (pRoots p q) :=
    Finset.ext (fun r => by
      simp only [upRoots, posRoots, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm)
  have hhalf := two_mul_card_pos_half B.rank (pRoots p q)
    (fun r hr heq => by
      rw [mem_pRoots_iff, heq] at hr
      omega)
    (fun r hr => by
      rw [mem_pRoots_iff] at hr ⊢
      exact hr.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩))
  have htot : (pRoots p q).card = 2 * (p * q) := by
    rw [(card_pRoots p q).2.2.1]
    ring
  have hup : (upRoots B).card = p * q := by
    rw [← hcomm, htot] at hhalf
    omega
  have hhodge : p * q = holDeg B + antiDeg B := by
    rw [holDeg, antiDeg, ← hup, (posRoots_partition B).2.2.1,
      Finset.card_union_of_disjoint (posRoots_partition B).2.2.2]
  have hstdPlus : upPlusRoots (stdBorel p q) = pPlusRoots p q := by
    ext ⟨i, j⟩
    rw [upPlusRoots, posRoots, pPlusRoots, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    change (_ ∧ i.val < j.val) ∧ _ ∧ (i.val < p ∧ p ≤ j.val) ↔ _ ∧ (i.val < p ∧ p ≤ j.val)
    simp only [Finset.mem_univ, true_and]
    omega
  have hstdMinus : upMinusRoots (stdBorel p q) = ∅ := by
    ext ⟨i, j⟩
    rw [upMinusRoots, posRoots, pMinusRoots, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter]
    change (_ ∧ i.val < j.val) ∧ _ ∧ (p ≤ i.val ∧ j.val < p) ↔
      (i, j) ∈ (∅ : Finset (Fin (p + q) × Fin (p + q)))
    simp only [Finset.mem_univ, Finset.notMem_empty, true_and, iff_false]
    omega
  exact ⟨hup, hhodge, by rw [holDeg, hstdPlus, (card_pRoots p q).1],
    by rw [antiDeg, hstdMinus, Finset.card_empty]⟩
/-- Vandermonde nilradical identity $S(p, q) + p q = \binom{p}{2} + \binom{q}{2} + p q =
\binom{p + q}{2}$. -/
theorem vandermonde_middleDeg (p q : ℕ) : middleDeg p q + p * q = Nat.choose (p + q) 2 ∧
      Nat.choose p 2 + Nat.choose q 2 + p * q = Nat.choose (p + q) 2 := by
  have hpart := posRoots_partition (stdBorel p q)
  have hpos := card_posRoots (stdBorel p q)
  rw [hpart.1, Finset.card_union_of_disjoint hpart.2.1, card_cptPosRoots,
    (card_upRoots_hodge (stdBorel p q)).1] at hpos
  exact ⟨hpos.symm, hpos.symm⟩
/-- Dominance condition $\lambda_i \ge \lambda_j$ for $i \le j$ on integral torus weights. -/
def DominantWt {n : ℕ} (lam : Fin n → ℤ) : Prop := ∀ i j : Fin n, i ≤ j → lam j ≤ lam i
/-- Transport $\lambda_{\mathfrak{b}}(i) = \lambda(\mathrm{rank}(i))$ to the $B$-chamber. -/
def borelWt {p q : ℕ} (B : ThetaBorelOrder p q) (lam : Fin (p + q) → ℤ) : Fin (p + q) → ℤ :=
  fun i => lam (B.rank i)
/-- Coordinate root vector $e_i - e_j : \mathrm{Fin}\, n \to \mathbb{Z}$ for $r = (i, j)$. -/
def rootVec {n : ℕ} (r : Fin n × Fin n) (a : Fin n) : ℤ :=
  (if a = r.1 then 1 else 0) - (if a = r.2 then 1 else 0)
/-- Sum of root vectors $\sum_{r \in S} (e_{r_1} - e_{r_2})$ over a finite root set $S$. -/
def rootSetSum {n : ℕ} (S : Finset (Fin n × Fin n)) (a : Fin n) : ℤ := ∑ r ∈ S, rootVec r a
/-- Full positive-root sum $2\rho(\mathfrak{u})$ of a $\theta$-stable Borel $B$. -/
def twoRhoU {p q : ℕ} (B : ThetaBorelOrder p q) : Fin (p + q) → ℤ := rootSetSum (posRoots B)
/-- Compact positive-root sum $2\rho(\mathfrak{u} \cap \mathfrak{k}_{\mathbb{C}})$ of $B$. -/
def twoRhoUk {p q : ℕ} (B : ThetaBorelOrder p q) : Fin (p + q) → ℤ := rootSetSum (cptPosRoots B)
/-- Noncompact positive-root sum $2\rho(\mathfrak{u} \cap \mathfrak{p}_{\mathbb{C}})$ of $B$. -/
def twoRhoUp {p q : ℕ} (B : ThetaBorelOrder p q) : Fin (p + q) → ℤ := rootSetSum (upRoots B)
/-- Rational half-sum $\rho(\mathfrak{u}) = \frac{1}{2}(2\rho(\mathfrak{u}))$. -/
def rhoU {p q : ℕ} (B : ThetaBorelOrder p q) (a : Fin (p + q)) : ℚ := (twoRhoU B a : ℚ) / 2
/-- Shifted Harish-Chandra weight $\mu + \rho(\mathfrak{u})$ in $\mathbb{Q}^{p+q}$. -/
def ratShift {p q : ℕ} (B : ThetaBorelOrder p q) (mu : Fin (p + q) → ℤ) (a : Fin (p + q)) : ℚ :=
  (mu a : ℚ) + rhoU B a
/-- Additive split $2\rho(\mathfrak{u}) = 2\rho(\mathfrak{u} \cap \mathfrak{k}_{\mathbb{C}}) +
2\rho(\mathfrak{u} \cap \mathfrak{p}_{\mathbb{C}})$ and standard-Borel identity. -/
theorem twoRhoU_split {p q : ℕ} (B : ThetaBorelOrder p q) (lam : Fin (p + q) → ℤ) :
    twoRhoU B = twoRhoUk B + twoRhoUp B ∧ lam = borelWt (stdBorel p q) lam := by
  refine ⟨funext (fun a => ?_), rfl⟩
  unfold twoRhoU twoRhoUk twoRhoUp rootSetSum
  have hpart := posRoots_partition B
  rw [hpart.1, Finset.sum_union hpart.2.1, Pi.add_apply]
private theorem rootSetSum_eq_card_sub {n : ℕ} (S : Finset (Fin n × Fin n)) (a : Fin n) :
    rootSetSum S a = ((Finset.filter (fun m => (a, m) ∈ S) Finset.univ).card : ℤ) -
      ((Finset.filter (fun m => (m, a) ∈ S) Finset.univ).card : ℤ) := by
  unfold rootSetSum rootVec
  rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  have h1 : Finset.filter (fun x => a = x.1) S =
      Finset.image (fun m => (a, m)) (Finset.filter (fun m => (a, m) ∈ S) Finset.univ) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨hS, ha⟩ => ⟨j, ha.symm ▸ hS, ha, rfl⟩,
      fun ⟨m, hm, hi, hj⟩ => ⟨hi ▸ hj ▸ hm, hi⟩⟩
  have h2 : Finset.filter (fun x => a = x.2) S =
      Finset.image (fun m => (m, a)) (Finset.filter (fun m => (m, a) ∈ S) Finset.univ) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨hS, ha⟩ => ⟨i, ha.symm ▸ hS, rfl, ha⟩,
      fun ⟨m, hm, hi, hj⟩ => ⟨hi ▸ hj ▸ hm, hj⟩⟩
  rw [h1, h2, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
private theorem card_lt_gt_fin {n : ℕ} (x : Fin n) :
    (Finset.filter (fun y : Fin n => y.val < x.val) Finset.univ).card = x.val ∧
      (Finset.filter (fun y : Fin n => x.val < y.val) Finset.univ).card + x.val + 1 = n := by
  have hlt : (Finset.filter (fun y : Fin n => y.val < x.val) Finset.univ).card = x.val := by
    have heq : Finset.filter (fun y : Fin n => y.val < x.val) Finset.univ = Finset.Iio x :=
      Finset.ext (fun y => by simp)
    rw [heq, Fin.card_Iio]
  have hpart := card_filter_compl_univ (fun y : Fin n => x.val < y.val)
  have hunion : Finset.filter (fun y : Fin n => ¬ x.val < y.val) Finset.univ =
      insert x (Finset.filter (fun y : Fin n => y.val < x.val) Finset.univ) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hunion, Finset.card_insert_of_notMem (by simp), hlt, Fintype.card_fin] at hpart
  exact ⟨hlt, by omega⟩
/-- Closed coordinate formula $(2\rho(\mathfrak{u}))(a) = (p + q - 1) - 2\,\mathrm{rank}_B(a)$. -/
theorem twoRhoU_formula {p q : ℕ} (B : ThetaBorelOrder p q) (a : Fin (p + q)) :
    twoRhoU B a = ((p + q : ℤ) - 1) - 2 * ((B.rank a).val : ℤ) := by
  rw [twoRhoU, rootSetSum_eq_card_sub]
  have hL : Finset.filter (fun m => (a, m) ∈ posRoots B) Finset.univ =
      Finset.image B.rank.symm
        (Finset.filter (fun y : Fin (p + q) => (B.rank a).val < y.val) Finset.univ) := by
    ext m
    simp only [posRoots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun h => ⟨B.rank m, h, B.rank.symm_apply_apply m⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    simpa only [B.rank.apply_symm_apply] using hy
  have hR : Finset.filter (fun m => (m, a) ∈ posRoots B) Finset.univ =
      Finset.image B.rank.symm
        (Finset.filter (fun y : Fin (p + q) => y.val < (B.rank a).val) Finset.univ) := by
    ext m
    simp only [posRoots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun h => ⟨B.rank m, h, B.rank.symm_apply_apply m⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    simpa only [B.rank.apply_symm_apply] using hy
  have hcards := card_lt_gt_fin (B.rank a)
  rw [hL, hR, Finset.card_image_of_injective _ B.rank.symm.injective,
    Finset.card_image_of_injective _ B.rank.symm.injective, hcards.1]
  have hgt : ((Finset.filter (fun y : Fin (p + q) => (B.rank a).val < y.val) Finset.univ).card :
      ℤ) + ((B.rank a).val : ℤ) + 1 = (p + q : ℤ) := by exact_mod_cast hcards.2
  linarith
/-- Vogan--Zuckerman and Knapp--Vogan good-range positivity $\langle \lambda_{\mathfrak{b}} +
\rho(\mathfrak{u}), e_i - e_j \rangle \ge 1 > 0$ for every dominant $\lambda$. -/
theorem good_range_positivity {p q : ℕ} (B : ThetaBorelOrder p q) (lam : Fin (p + q) → ℤ)
    (hlam : DominantWt lam) (r : Fin (p + q) × Fin (p + q)) (hr : r ∈ posRoots B) :
    1 ≤ ratShift B (borelWt B lam) r.1 - ratShift B (borelWt B lam) r.2 ∧
      0 < ratShift B (borelWt B lam) r.1 - ratShift B (borelWt B lam) r.2 := by
  have hlt : (B.rank r.1).val < (B.rank r.2).val := (Finset.mem_filter.1 hr).2
  have hdomQ : (borelWt B lam r.2 : ℚ) ≤ (borelWt B lam r.1 : ℚ) := by
    exact_mod_cast hlam (B.rank r.1) (B.rank r.2) (Fin.le_of_lt hlt)
  have hrho : rhoU B r.1 - rhoU B r.2 = ((B.rank r.2).val : ℚ) - ((B.rank r.1).val : ℚ) := by
    rw [rhoU, rhoU, twoRhoU_formula, twoRhoU_formula]
    push_cast
    ring
  have hq : ((B.rank r.1).val : ℚ) + 1 ≤ ((B.rank r.2).val : ℚ) := by
    exact_mod_cast (hlt : (B.rank r.1).val + 1 ≤ (B.rank r.2).val)
  have hge1 : 1 ≤ ratShift B (borelWt B lam) r.1 - ratShift B (borelWt B lam) r.2 := by
    unfold ratShift
    linarith
  exact ⟨hge1, by linarith⟩
private theorem twoRhoUp_coord {p q : ℕ} (B : ThetaBorelOrder p q) (a : Fin (p + q)) :
    twoRhoUp B a = ∑ m ∈ Finset.filter
        (fun m : Fin (p + q) => if a.val < p then p ≤ m.val else m.val < p) Finset.univ,
      ((if (B.rank a).val < (B.rank m).val then (1 : ℤ) else 0) -
        (if (B.rank m).val < (B.rank a).val then (1 : ℤ) else 0)) := by
  let opp := Finset.filter (fun m : Fin (p + q) => if a.val < p then p ≤ m.val else m.val < p)
    Finset.univ
  change twoRhoUp B a = ∑ m ∈ opp, ((if (B.rank a).val < (B.rank m).val then (1 : ℤ) else 0) -
    (if (B.rank m).val < (B.rank a).val then (1 : ℤ) else 0))
  rw [twoRhoUp, rootSetSum_eq_card_sub, Finset.sum_sub_distrib, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpos : Finset.filter (fun m => (a, m) ∈ upRoots B) Finset.univ =
      Finset.filter (fun m => (B.rank a).val < (B.rank m).val) opp := by
    ext m
    simp only [opp, upRoots, posRoots, mem_pRoots_iff, Finset.mem_filter, Finset.mem_univ,
      true_and]
    split_ifs with ha
    all_goals omega
  have hneg : Finset.filter (fun m => (m, a) ∈ upRoots B) Finset.univ =
      Finset.filter (fun m => (B.rank m).val < (B.rank a).val) opp := by
    ext m
    simp only [opp, upRoots, posRoots, mem_pRoots_iff, Finset.mem_filter, Finset.mem_univ,
      true_and]
    split_ifs with ha
    all_goals omega
  rw [hpos, hneg]
/-- Noncompact root-sum compact dominance $\langle 2\rho(\mathfrak{u} \cap
\mathfrak{p}_{\mathbb{C}}), e_i - e_j \rangle \ge 0$ on compact positive roots. -/
theorem twoRhoUp_cpt_nonneg {p q : ℕ} (B : ThetaBorelOrder p q) (r : Fin (p + q) × Fin (p + q))
    (hr : r ∈ cptPosRoots B) : 0 ≤ twoRhoUp B r.1 - twoRhoUp B r.2 := by
  simp only [cptPosRoots, posRoots, cptRoots, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  have hsame : Finset.filter (fun m : Fin (p + q) => if r.1.val < p then p ≤ m.val else m.val < p)
          Finset.univ =
        Finset.filter (fun m : Fin (p + q) => if r.2.val < p then p ≤ m.val else m.val < p)
          Finset.univ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs
    all_goals omega
  rw [twoRhoUp_coord B r.1, twoRhoUp_coord B r.2, ← hsame, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg (fun m _ => ?_)
  split_ifs
  all_goals omega

/-! ## Section 3: Cohomological Induction and Relative Lie Algebra Cohomology -/
/-- Standard Harish-Chandra parameter $\lambda + \rho_{\mathrm{std}}$ of $E_\lambda$. -/
def stdShift {p q : ℕ} (lam : Fin (p + q) → ℤ) : Fin (p + q) → ℚ := ratShift (stdBorel p q) lam
/-- Monic Harish-Chandra spectral polynomial $\prod_i (X - \gamma_i) \in K[X]$. -/
noncomputable def hcPoly (K : Type*) [Field K] [CharZero K] {n : ℕ} (gam : Fin n → ℚ) :
    Polynomial K := ∏ i : Fin n, (Polynomial.X - Polynomial.C (Rat.castHom K (gam i)))
/-- Computable rational evaluation $\prod_i (x - \gamma_i)$ at $x \in \mathbb{Q}$. -/
def hcEvalQ {n : ℕ} (gam : Fin n → ℚ) (x : ℚ) : ℚ := ∏ i : Fin n, (x - gam i)
private theorem hcPoly_eval_rat (K : Type*) [Field K] [CharZero K] {n : ℕ} (gam : Fin n → ℚ)
    (x : ℚ) : (hcPoly K gam).eval (x : K) = (hcEvalQ gam x : K) := by
  rw [hcPoly, hcEvalQ, Polynomial.eval_prod]
  push_cast
  exact congrArg _ (funext (fun i => by simp))
private theorem ratShift_borelWt_eq_comp {p q : ℕ} (B : ThetaBorelOrder p q)
    (lam : Fin (p + q) → ℤ) (i : Fin (p + q)) :
    ratShift B (borelWt B lam) i = stdShift lam (B.rank i) := by
  simp only [stdShift, ratShift, borelWt, rhoU]
  rw [twoRhoU_formula B i, twoRhoU_formula (stdBorel p q) (B.rank i)]
  rfl
/-- Harish-Chandra infinitesimal character invariance across all $\theta$-stable Borels $B$. -/
theorem hcPoly_borel_eq_std (K : Type*) [Field K] [CharZero K] {p q : ℕ} (B : ThetaBorelOrder p q)
    (lam : Fin (p + q) → ℤ) : hcPoly K (stdShift lam) = hcPoly K (ratShift B (borelWt B lam)) := by
  unfold hcPoly
  simp_rw [fun i => congrArg (fun z : ℚ => Polynomial.X - Polynomial.C (Rat.castHom K z))
    (ratShift_borelWt_eq_comp B lam i)]
  exact (Equiv.prod_comp B.rank
    (fun a : Fin (p + q) => Polynomial.X - Polynomial.C (Rat.castHom K (stdShift lam a)))).symm
/-- Bott--Borel--Weil admissible compact positive-root subsets of degree $j$ on $K_0 / T$. -/
def bottBasisSet {p q : ℕ} (B : ThetaBorelOrder p q) (mu : Fin (p + q) → ℤ) (j : ℕ) :
    Finset (Finset (Fin (p + q) × Fin (p + q))) :=
  Finset.filter (fun J => (∀ r ∈ cptPosRoots B, ratShift B mu r.1 - ratShift B mu r.2 ≠ 0) ∧
      ∀ r ∈ cptPosRoots B, r ∈ J ↔ 0 < ratShift B mu r.1 - ratShift B mu r.2)
    (Finset.powersetCard j (cptPosRoots B))
/-- Derived Zuckerman bottom-layer multiplicity in degree $j$. -/
def zuckermanDegRank {p q : ℕ} (B : ThetaBorelOrder p q) (lam : Fin (p + q) → ℤ) (j : ℕ) : ℕ :=
  (bottBasisSet B (borelWt B lam) j).card
/-- Concrete parameter record of the cohomologically induced module $A_{\mathfrak{b}}(\lambda)$. -/
structure ZuckermanModule (p q : ℕ) where
  /-- Underlying $\theta$-stable Borel subalgebra $B$ of $U(p, q)$. -/
  borel : ThetaBorelOrder p q
  /-- Highest weight $\lambda$ of the matching finite-dimensional representation $E_\lambda$. -/
  domWt : Fin (p + q) → ℤ
/-- Vogan bottom $K_0$-type highest weight $\lambda_{\mathfrak{b}} +
2\rho(\mathfrak{u} \cap \mathfrak{p}_{\mathbb{C}})$. -/
def bottomKType {p q : ℕ} (M : ZuckermanModule p q) : Fin (p + q) → ℤ :=
  borelWt M.borel M.domWt + twoRhoUp M.borel
/-- Knapp--Vogan Theorem 11.129 derived Zuckerman degree profile in the good range. -/
theorem zuckerman_deg_conc {p q : ℕ} (M : ZuckermanModule p q) (hdom : DominantWt M.domWt) :
    {cptPosRoots M.borel} = bottBasisSet M.borel (borelWt M.borel M.domWt) (middleDeg p q) ∧
      zuckermanDegRank M.borel M.domWt (middleDeg p q) = 1 ∧
      (∀ j : ℕ, j ≠ middleDeg p q → zuckermanDegRank M.borel M.domWt j = 0) ∧
      (∀ r ∈ cptPosRoots M.borel, 0 ≤ bottomKType M r.1 - bottomKType M r.2) := by
  have hall_pos : ∀ r ∈ cptPosRoots M.borel, 0 < ratShift M.borel (borelWt M.borel M.domWt) r.1 -
          ratShift M.borel (borelWt M.borel M.domWt) r.2 :=
    fun r hr => (good_range_positivity M.borel M.domWt hdom r (Finset.mem_filter.1 hr).1).2
  have hmem_iff : ∀ j : ℕ, ∀ J : Finset (Fin (p + q) × Fin (p + q)),
      J ∈ bottBasisSet M.borel (borelWt M.borel M.domWt) j ↔
        J = cptPosRoots M.borel ∧ j = middleDeg p q := fun j J => by
    simp only [bottBasisSet, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨fun ⟨⟨hsub, hcard⟩, _, hiff⟩ => ?_, fun ⟨hJ, hj⟩ => ?_⟩
    · have heq : J = cptPosRoots M.borel :=
        Finset.ext (fun r => ⟨fun hrJ => hsub hrJ, fun hrK => (hiff r hrK).2 (hall_pos r hrK)⟩)
      rw [heq, card_cptPosRoots] at hcard
      exact ⟨heq, hcard.symm⟩
    · subst hJ hj
      exact ⟨⟨Finset.Subset.refl _, card_cptPosRoots M.borel⟩, fun r hr => ne_of_gt (hall_pos r hr),
        fun r hr => ⟨fun _ => hall_pos r hr, fun _ => hr⟩⟩
  have hsing : ({cptPosRoots M.borel} : Finset (Finset (Fin (p + q) × Fin (p + q)))) =
      bottBasisSet M.borel (borelWt M.borel M.domWt) (middleDeg p q) := Finset.ext (fun J => by
    rw [Finset.mem_singleton, hmem_iff]
    simp)
  have hmid : zuckermanDegRank M.borel M.domWt (middleDeg p q) = 1 := by
    rw [zuckermanDegRank, ← hsing, Finset.card_singleton]
  have hout : ∀ j : ℕ, j ≠ middleDeg p q → zuckermanDegRank M.borel M.domWt j = 0 := fun j hj => by
    rw [zuckermanDegRank, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun J hJ => hj ((hmem_iff j J).1 hJ).2
  have hbot : ∀ r ∈ cptPosRoots M.borel, 0 ≤ bottomKType M r.1 - bottomKType M r.2 := fun r hr => by
    unfold bottomKType borelWt
    simp only [Pi.add_apply]
    have hlam_ge := hdom (M.borel.rank r.1) (M.borel.rank r.2)
      (Fin.le_of_lt (Finset.mem_filter.1 (Finset.mem_filter.1 hr).1).2)
    have hup_ge := twoRhoUp_cpt_nonneg M.borel r hr
    linarith
  exact ⟨hsing, hmid, hout, hbot⟩
private theorem dot_twoRhoU_rootSetSum {p q : ℕ} (B : ThetaBorelOrder p q)
    (S : Finset (Fin (p + q) × Fin (p + q))) :
    (∑ a : Fin (p + q), twoRhoU B a * rootSetSum S a) =
      ∑ r ∈ S, (twoRhoU B r.1 - twoRhoU B r.2) := by
  unfold rootSetSum rootVec
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine congrArg _ (funext (fun r => ?_))
  simp_rw [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
  simp
private theorem twoRhoU_diff_sign_on_pRoots {p q : ℕ} (B : ThetaBorelOrder p q)
    (r : Fin (p + q) × Fin (p + q)) (hr : r ∈ pRoots p q) :
    (r ∈ upRoots B → 0 < twoRhoU B r.1 - twoRhoU B r.2) ∧
      (r ∉ upRoots B → twoRhoU B r.1 - twoRhoU B r.2 < 0) := by
  rw [twoRhoU_formula B r.1, twoRhoU_formula B r.2]
  have hrkne : (B.rank r.1).val ≠ (B.rank r.2).val := fun hv => by
    rw [mem_pRoots_iff, B.rank.injective (Fin.ext hv)] at hr
    omega
  refine ⟨fun hup => ?_, fun hnup => ?_⟩
  · have hpos := (Finset.mem_filter.1 (Finset.mem_filter.1 hup).1).2
    omega
  · have hnlt : ¬ ((B.rank r.1).val < (B.rank r.2).val) := fun hlt =>
      hnup (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, hr⟩)
    omega
/-- Vogan--Zuckerman extremal exterior weight uniqueness: among subsets $I \subseteq
\Delta(\mathfrak{p}_{\mathbb{C}})$, $\sum_{\alpha \in I} \alpha = 2\rho(\mathfrak{u} \cap
\mathfrak{p}_{\mathbb{C}})$ iff $I = \Delta^+(\mathfrak{u} \cap \mathfrak{p}_{\mathbb{C}})$. -/
theorem extremal_pRoot_subset_iff {p q : ℕ} (B : ThetaBorelOrder p q)
    (I : Finset (Fin (p + q) × Fin (p + q))) (hI : I ⊆ pRoots p q) :
    rootSetSum I = twoRhoUp B ↔ I = upRoots B := by
  refine ⟨fun hsum => ?_, fun heq => heq ▸ rfl⟩
  have hdot : (∑ r ∈ I, (twoRhoU B r.1 - twoRhoU B r.2)) =
      ∑ r ∈ upRoots B, (twoRhoU B r.1 - twoRhoU B r.2) := by
    rw [← dot_twoRhoU_rootSetSum B I, ← dot_twoRhoU_rootSetSum B (upRoots B), hsum]
    rfl
  have hsplit (A C : Finset (Fin (p + q) × Fin (p + q))) :
      (∑ r ∈ A, (twoRhoU B r.1 - twoRhoU B r.2)) =
        (∑ r ∈ A ∩ C, (twoRhoU B r.1 - twoRhoU B r.2)) +
          ∑ r ∈ A \ C, (twoRhoU B r.1 - twoRhoU B r.2) := by
    have hu : A = (A ∩ C) ∪ (A \ C) := Finset.ext (fun x => by
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto)
    conv_lhs => rw [hu]
    exact Finset.sum_union (Finset.disjoint_left.2
      (fun _ h1 h2 => (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2))
  rw [hsplit I (upRoots B), hsplit (upRoots B) I, Finset.inter_comm (upRoots B) I] at hdot
  have hsdiff_eq : (∑ r ∈ I \ upRoots B, (twoRhoU B r.1 - twoRhoU B r.2)) =
      ∑ r ∈ upRoots B \ I, (twoRhoU B r.1 - twoRhoU B r.2) := by linarith
  have hneg_all : ∀ r ∈ I \ upRoots B, twoRhoU B r.1 - twoRhoU B r.2 < 0 := fun r hr =>
    (twoRhoU_diff_sign_on_pRoots B r (hI (Finset.mem_sdiff.1 hr).1)).2 (Finset.mem_sdiff.1 hr).2
  have hpos_all : ∀ r ∈ upRoots B \ I, 0 < twoRhoU B r.1 - twoRhoU B r.2 := fun r hr =>
    (twoRhoU_diff_sign_on_pRoots B r (Finset.mem_filter.1 (Finset.mem_sdiff.1 hr).1).2).1
      (Finset.mem_sdiff.1 hr).1
  have hnonpos := Finset.sum_nonpos (fun r hr => le_of_lt (hneg_all r hr))
  have hnonneg := Finset.sum_nonneg (fun r hr => le_of_lt (hpos_all r hr))
  have hempty1 : I \ upRoots B = ∅ := by
    by_contra hne
    have hlt0 := Finset.sum_neg hneg_all (Finset.nonempty_iff_ne_empty.2 hne)
    linarith
  have hempty2 : upRoots B \ I = ∅ := by
    by_contra hne
    have hgt0 := Finset.sum_pos hpos_all (Finset.nonempty_iff_ne_empty.2 hne)
    linarith
  exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 hempty1)
    (Finset.sdiff_eq_empty_iff_subset.1 hempty2)
/-- Exterior degree-$k$ noncompact root basis subsets of size $k$. -/
def extBasis (p q k : ℕ) : Finset (Finset (Fin (p + q) × Fin (p + q))) :=
  Finset.powersetCard k (pRoots p q)
/-- Harmonic relative cohomology submodule inside exterior $k$-cochains over $K$. -/
noncomputable def vzHarmonicSubmod (K : Type*) [Field K] [CharZero K] {p q : ℕ}
    (B : ThetaBorelOrder p q) (lam mu : Fin (p + q) → ℤ) (k : ℕ) :
    Submodule K ({I // I ∈ extBasis p q k} → K) where
  carrier := {c | (∀ z : K, ∀ I, (hcPoly K (ratShift B (borelWt B lam))).eval z * c I =
          (hcPoly K (stdShift mu)).eval z * c I) ∧
        ∀ I, ∀ a : Fin (p + q), ((borelWt B mu a + rootSetSum I.1 a : ℤ) : K) * c I =
          ((borelWt B lam a + twoRhoUp B a : ℤ) : K) * c I}
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  add_mem' {c₁ c₂} hc₁ hc₂ := by
    refine ⟨fun z I => ?_, fun I a => ?_⟩
    · change _ * (c₁ I + c₂ I) = _ * (c₁ I + c₂ I)
      rw [mul_add, mul_add, hc₁.1 z I, hc₂.1 z I]
    · change _ * (c₁ I + c₂ I) = _ * (c₁ I + c₂ I)
      rw [mul_add, mul_add, hc₁.2 I a, hc₂.2 I a]
  smul_mem' r {c} hc := by
    refine ⟨fun z I => ?_, fun I a => ?_⟩
    · change _ * (r * c I) = _ * (r * c I)
      rw [mul_left_comm, hc.1 z I, mul_left_comm]
    · change _ * (r * c I) = _ * (r * c I)
      rw [mul_left_comm, hc.2 I a, mul_left_comm]
/-- Explicit $K$-linear isomorphism between the middle-degree harmonic relative cohomology
submodule and $K$, evaluating at $\Delta^+(\mathfrak{u} \cap \mathfrak{p}_{\mathbb{C}})$. -/
noncomputable def vzHarmonicEquiv (K : Type*) [Field K] [CharZero K] {p q : ℕ}
    (B : ThetaBorelOrder p q) (lam : Fin (p + q) → ℤ) :
    vzHarmonicSubmod K B lam lam (p * q) ≃ₗ[K] K where
  toFun c := c.1 ⟨upRoots B, Finset.mem_powersetCard.2
    ⟨fun _ hr => (Finset.mem_filter.1 hr).2, (card_upRoots_hodge B).1⟩⟩
  invFun x := ⟨fun I => if I.1 = upRoots B then x else 0, by
      refine ⟨fun z I => ?_, fun I a => ?_⟩
      · rw [← hcPoly_borel_eq_std K B lam]
      · dsimp only
        split_ifs with hI
        · rw [hI]
          rfl
        · rw [mul_zero, mul_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv c := by
    apply Subtype.ext
    funext I
    dsimp only
    split_ifs with hI
    · exact congrArg c.1 (Subtype.ext hI).symm
    · by_contra hcz
      have hwt : rootSetSum I.1 = twoRhoUp B := by
        funext a
        have hdiff : (((borelWt B lam a + rootSetSum I.1 a : ℤ) : K) -
            ((borelWt B lam a + twoRhoUp B a : ℤ) : K)) * c.1 I = 0 := by
          rw [sub_mul, c.2.2 I a, sub_self]
        have hint : borelWt B lam a + rootSetSum I.1 a = borelWt B lam a + twoRhoUp B a :=
          Int.cast_injective (sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_right (Ne.symm hcz)))
        linarith
      exact hI ((extremal_pRoot_subset_iff B I.1 (Finset.mem_powersetCard.1 I.2).1).1 hwt)
  right_inv x := by simp
/-- Computable harmonic exterior basis subsets of degree $k$ for relative cohomology. -/
def vzBasisSet {p q : ℕ} (B : ThetaBorelOrder p q) (lam mu : Fin (p + q) → ℤ) (k : ℕ) :
    Finset (Finset (Fin (p + q) × Fin (p + q))) :=
  Finset.filter
    (fun I => (∀ b : Fin (p + q), hcEvalQ (ratShift B (borelWt B lam)) (stdShift lam b) =
            hcEvalQ (stdShift mu) (stdShift lam b)) ∧
        (∀ b : Fin (p + q), hcEvalQ (ratShift B (borelWt B lam)) (stdShift mu b) =
            hcEvalQ (stdShift mu) (stdShift mu b)) ∧
        (∀ a : Fin (p + q), borelWt B mu a + rootSetSum I a = borelWt B lam a + twoRhoUp B a) ∧
        ∀ r ∈ cptPosRoots B, 0 < ratShift B (borelWt B lam) r.1 - ratShift B (borelWt B lam) r.2)
    (extBasis p q k)
/-- Dimension of relative $(\mathfrak{g}, K_0)$-cohomology in total degree $k$. -/
def cohomDim {p q : ℕ} (B : ThetaBorelOrder p q) (lam mu : Fin (p + q) → ℤ) (k : ℕ) : ℕ :=
  (vzBasisSet B lam mu k).card
/-- Dimension of the $(r, s)$ Hodge bidegree summand of relative cohomology. -/
def hodgeCohomDim {p q : ℕ} (B : ThetaBorelOrder p q) (lam mu : Fin (p + q) → ℤ) (r s : ℕ) : ℕ :=
  (Finset.filter (fun I => (I ∩ pPlusRoots p q).card = r ∧ (I ∩ pMinusRoots p q).card = s)
    (vzBasisSet B lam mu (r + s))).card
/-- Euler--Poincare characteristic $\sum_{k=0}^{2pq} (-1)^k \dim H^k$ of relative cohomology. -/
def eulerChar {p q : ℕ} (B : ThetaBorelOrder p q) (lam mu : Fin (p + q) → ℤ) : ℤ :=
  ∑ k ∈ Finset.range (2 * (p * q) + 1), (-1 : ℤ) ^ k * (cohomDim B lam mu k : ℤ)
private theorem hcEvalQ_borel_eq_std {p q : ℕ} (B : ThetaBorelOrder p q)
    (lam : Fin (p + q) → ℤ) (x : ℚ) :
    hcEvalQ (ratShift B (borelWt B lam)) x = hcEvalQ (stdShift lam) x := by
  unfold hcEvalQ
  have hcomp : ∀ i : Fin (p + q), x - ratShift B (borelWt B lam) i = x - stdShift lam (B.rank i) :=
    fun i => by rw [ratShift_borelWt_eq_comp]
  simp_rw [hcomp]
  exact Equiv.prod_comp B.rank (fun a : Fin (p + q) => x - stdShift lam a)
private theorem vzBasisSet_diag_iff {p q : ℕ} (B : ThetaBorelOrder p q) (lam : Fin (p + q) → ℤ)
    (hlam : DominantWt lam) (k : ℕ) (I : Finset (Fin (p + q) × Fin (p + q))) :
    I ∈ vzBasisSet B lam lam k ↔ I = upRoots B ∧ k = p * q := by
  simp only [vzBasisSet, extBasis, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨fun ⟨⟨hsub, hcard⟩, _, _, hwt, _⟩ => ?_, fun ⟨hI, hk⟩ => ?_⟩
  · have hsum : rootSetSum I = twoRhoUp B := funext (fun a => by
      have ha := hwt a
      linarith)
    have heq : I = upRoots B := (extremal_pRoot_subset_iff B I hsub).1 hsum
    rw [heq, (card_upRoots_hodge B).1] at hcard
    exact ⟨heq, hcard.symm⟩
  · subst hI hk
    exact ⟨⟨fun _ hr => (Finset.mem_filter.1 hr).2, (card_upRoots_hodge B).1⟩,
      fun b => hcEvalQ_borel_eq_std B lam (stdShift lam b),
      fun b => hcEvalQ_borel_eq_std B lam (stdShift lam b), fun _ => rfl,
      fun r hr => (good_range_positivity B lam hlam r (Finset.mem_filter.1 hr).1).2⟩
/-- Vogan--Zuckerman Theorem 5.3 and Proposition 6.19: exact cohomology concentration of
dimension $1$ in middle degree $k = p q$ and $0$ in every degree $k \ne p q$. -/
theorem vogan_zuckerman_cohom {p q : ℕ} (B : ThetaBorelOrder p q) (lam : Fin (p + q) → ℤ)
    (hlam : DominantWt lam) (k : ℕ) :
    {upRoots B} = vzBasisSet B lam lam (p * q) ∧ cohomDim B lam lam (p * q) = 1 ∧
      (k ≠ p * q → cohomDim B lam lam k = 0) ∧
      cohomDim B lam lam k = (if k = p * q then 1 else 0) := by
  have hsing : ({upRoots B} : Finset (Finset (Fin (p + q) × Fin (p + q)))) =
      vzBasisSet B lam lam (p * q) := Finset.ext (fun I => by
    rw [Finset.mem_singleton, vzBasisSet_diag_iff B lam hlam]
    simp)
  have hmid : cohomDim B lam lam (p * q) = 1 := by rw [cohomDim, ← hsing, Finset.card_singleton]
  have hout : ∀ m : ℕ, m ≠ p * q → cohomDim B lam lam m = 0 := fun m hm => by
    rw [cohomDim, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun I hI => hm ((vzBasisSet_diag_iff B lam hlam m I).1 hI).2
  refine ⟨hsing, hmid, hout k, ?_⟩
  split_ifs with hk
  · exact hk ▸ hmid
  · exact hout k hk
/-- Hodge bidegree concentration in $(r(\mathfrak{b}), s(\mathfrak{b}))$ with $r + s = p q$, and
antidiagonal Hodge sum decomposition. -/
theorem hodge_bidegree_conc {p q : ℕ} (B : ThetaBorelOrder p q) (lam mu : Fin (p + q) → ℤ)
    (hlam : DominantWt lam) (k : ℕ) :
    hodgeCohomDim B lam lam (holDeg B) (antiDeg B) = 1 ∧
      (∀ r s : ℕ, (r, s) ≠ (holDeg B, antiDeg B) → hodgeCohomDim B lam lam r s = 0) ∧
      (∑ rs ∈ Finset.antidiagonal k, hodgeCohomDim B lam mu rs.1 rs.2) = cohomDim B lam mu k := by
  have hinterPlus : upRoots B ∩ pPlusRoots p q = upPlusRoots B := Finset.ext (fun x => by
    simp only [upRoots, upPlusRoots, pRoots, Finset.mem_inter, Finset.mem_filter, Finset.mem_union]
    tauto)
  have hinterMinus : upRoots B ∩ pMinusRoots p q = upMinusRoots B := Finset.ext (fun x => by
    simp only [upRoots, upMinusRoots, pRoots, Finset.mem_inter, Finset.mem_filter, Finset.mem_union]
    tauto)
  have hconc1 : hodgeCohomDim B lam lam (holDeg B) (antiDeg B) = 1 := by
    rw [hodgeCohomDim, (card_upRoots_hodge B).2.1.symm, ← (vogan_zuckerman_cohom B lam hlam 0).1]
    have hfilt : Finset.filter
        (fun I => (I ∩ pPlusRoots p q).card = holDeg B ∧ (I ∩ pMinusRoots p q).card = antiDeg B)
        ({upRoots B} : Finset (Finset (Fin (p + q) × Fin (p + q)))) = {upRoots B} := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      exact ⟨congrArg Finset.card hinterPlus, congrArg Finset.card hinterMinus⟩
    rw [hfilt, Finset.card_singleton]
  have hconc0 : ∀ r s : ℕ, (r, s) ≠ (holDeg B, antiDeg B) → hodgeCohomDim B lam lam r s = 0 := by
    intro r s hrs
    rw [hodgeCohomDim, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro I hI
    simp only [Finset.mem_filter, vzBasisSet_diag_iff B lam hlam] at hI
    rcases hI with ⟨⟨rfl, _⟩, hr, hs⟩
    rw [hinterPlus] at hr
    rw [hinterMinus] at hs
    exact hrs (Prod.ext hr.symm hs.symm)
  have hanti : (∑ rs ∈ Finset.antidiagonal k, hodgeCohomDim B lam mu rs.1 rs.2) =
      cohomDim B lam mu k := by
    unfold hodgeCohomDim cohomDim
    have hrew : ∀ rs ∈ Finset.antidiagonal k, (Finset.filter
            (fun I => (I ∩ pPlusRoots p q).card = rs.1 ∧ (I ∩ pMinusRoots p q).card = rs.2)
            (vzBasisSet B lam mu (rs.1 + rs.2))).card =
          (Finset.filter (fun I => ((I ∩ pPlusRoots p q).card, (I ∩ pMinusRoots p q).card) = rs)
            (vzBasisSet B lam mu k)).card := fun rs hrs => by
      rw [Finset.mem_antidiagonal.1 hrs]
      exact congrArg Finset.card (Finset.ext (fun I => by simp [Prod.ext_iff]))
    rw [Finset.sum_congr rfl hrew, ← Finset.card_biUnion]
    · apply congrArg Finset.card
      ext I
      simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_filter]
      refine ⟨fun ⟨_, _, hI, _⟩ => hI, fun hI =>
        ⟨((I ∩ pPlusRoots p q).card, (I ∩ pMinusRoots p q).card), ?_, hI, rfl⟩⟩
      have hsub := Finset.mem_powersetCard.1 (Finset.mem_filter.1 hI).1
      have hunionI : I = (I ∩ pPlusRoots p q) ∪ (I ∩ pMinusRoots p q) := by
        rw [← Finset.inter_union_distrib_left]
        exact (Finset.inter_eq_left.2 hsub.1).symm
      have hdisjI : Disjoint (I ∩ pPlusRoots p q) (I ∩ pMinusRoots p q) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (card_pRoots p q).2.2.2
      rw [← Finset.card_union_of_disjoint hdisjI, ← hunionI, hsub.2]
    · intro rs₁ _ rs₂ _ hne
      change Disjoint _ _
      exact Finset.disjoint_left.2
        (fun _ h1 h2 => hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2))
  exact ⟨hconc1, hconc0, hanti⟩
/-- Poincare self-duality across $\dim_{\mathbb{C}} \mathfrak{p}_{\mathbb{C}} = 2 p q$ fixing the
middle degree $(2 p q) - p q = p q$. -/
theorem poincare_self_duality {p q : ℕ} (B : ThetaBorelOrder p q) (lam : Fin (p + q) → ℤ)
    (hlam : DominantWt lam) (hpq : p * q ≤ 2 * (p * q)) (k₁ k₂ : ℕ) (hk : k₁ + k₂ = 2 * (p * q)) :
    (2 * (p * q)) - (p * q) = p * q ∧
      cohomDim B lam lam ((2 * (p * q)) - (p * q)) = cohomDim B lam lam (p * q) ∧
      cohomDim B lam lam k₁ = cohomDim B lam lam k₂ := by
  have hsub : (2 * (p * q)) - (p * q) = p * q :=
    Nat.add_right_cancel ((Nat.sub_add_cancel hpq).trans (two_mul (p * q)))
  refine ⟨hsub, by rw [hsub], ?_⟩
  rw [(vogan_zuckerman_cohom B lam hlam k₁).2.2.2, (vogan_zuckerman_cohom B lam hlam k₂).2.2.2]
  by_cases h1 : k₁ = p * q
  · have h2 : k₂ = p * q := by omega
    simp [h1, h2]
  · have h2 : k₂ ≠ p * q := by omega
    simp [h1, h2]
/-- Nonzero Euler--Poincare characteristic $\sum_{k=0}^{2pq} (-1)^k \dim H^k = (-1)^{pq} \ne 0$. -/
theorem euler_poincare_char {p q : ℕ} (B : ThetaBorelOrder p q) (lam : Fin (p + q) → ℤ)
    (hlam : DominantWt lam) :
    eulerChar B lam lam = (-1 : ℤ) ^ (p * q) ∧ eulerChar B lam lam ≠ 0 := by
  have heval : eulerChar B lam lam = (-1 : ℤ) ^ (p * q) := by
    rw [eulerChar, Finset.sum_eq_single (p * q)]
    · simp [(vogan_zuckerman_cohom B lam hlam 0).2.1]
    · exact fun k _ hne => by simp [(vogan_zuckerman_cohom B lam hlam k).2.2.1 hne]
    · exact fun hnot => absurd (Finset.mem_range.2 (by omega)) hnot
  exact ⟨heval, heval ▸ pow_ne_zero (p * q) (by norm_num)⟩

/-! ## Section 4: Closed Ground Realizations on $U(2, 1)$ and $U(2, 2)$ and Sharpness Theorems -/
/-- Closed holomorphic $\theta$-stable Borel subalgebra of $U(2, 1)$ with $(r, s) = (2, 0)$. -/
def holBorelU21 : ThetaBorelOrder 2 1 := stdBorel 2 1
/-- Closed mixed $\theta$-stable Borel subalgebra of $U(2, 1)$ with $(r, s) = (1, 1)$. -/
def mixBorelU21 : ThetaBorelOrder 2 1 := ⟨Equiv.swap 1 2⟩
/-- Closed holomorphic $\theta$-stable Borel subalgebra of $U(2, 2)$ with $(r, s) = (4, 0)$. -/
def holBorelU22 : ThetaBorelOrder 2 2 := stdBorel 2 2
/-- Closed self-conjugate $\theta$-stable Borel subalgebra of $U(2, 2)$ with $(r, s) = (2, 2)$. -/
def mixBorelU22 : ThetaBorelOrder 2 2 := ⟨(Equiv.swap 1 2).trans (Equiv.swap 2 3)⟩
/-- Regular dominant highest weight $(2, 1, 0)$ for $U(2, 1)$. -/
def wtU21 : Fin (2 + 1) → ℤ := ![2, 1, 0]
/-- Distinct dominant highest weight $(3, 1, 0) \ne (2, 1, 0)$ for $U(2, 1)$. -/
def altWtU21 : Fin (2 + 1) → ℤ := ![3, 1, 0]
/-- Regular dominant highest weight $(3, 2, 1, 0)$ for $U(2, 2)$. -/
def wtU22 : Fin (2 + 2) → ℤ := ![3, 2, 1, 0]
/-- Closed Zuckerman module realization on $U(2, 1)$ at mixed Borel and weight $(2, 1, 0)$. -/
def zuckModU21 : ZuckermanModule 2 1 := ⟨mixBorelU21, wtU21⟩
/-- Closed Zuckerman module realization on $U(2, 2)$ at self-conjugate Borel and $(3, 2, 1, 0)$. -/
def zuckModU22 : ZuckermanModule 2 2 := ⟨mixBorelU22, wtU22⟩
/-- Closed complex Cartan decomposition and matrix Borel verification on $U(2, 1)$. -/
theorem ground_cartan_u21 : (1 : ℂ) = sigDiag 2 1 ℂ 0 ∧ (-1 : ℂ) = sigDiag 2 1 ℂ 2 ∧
      (-1 : ℂ) = (sigMatrix 2 1 ℂ).det ∧
      InBorelSubalg holBorelU21 (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  refine ⟨by simp [sigDiag], by simp [sigDiag], ?_,
    fun i j hij => Matrix.one_apply_ne (fun heq => Nat.lt_irrefl _ (heq ▸ hij))⟩
  rw [det_sigMatrix]
  ring
/-- Closed evaluation of noncompact coordinate isomorphism and root counts on $U(2, 1)$. -/
theorem ground_projP_u21 :
    2 = (cptRoots 2 1).card ∧ 2 = (pPlusRoots 2 1).card ∧ 2 = (pMinusRoots 2 1).card ∧
      (1 : ℂ) = projPRangeEquiv 2 1 ℂ
        ⟨projP 2 1 ℂ (Matrix.single 0 2 (1 : ℂ)), LinearMap.mem_range_self _ _⟩
        ⟨(0, 2), by decide⟩ := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  symm
  change (projP 2 1 ℂ (Matrix.single 0 2 (1 : ℂ))) 0 2 = 1
  rw [projP_eq]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, Matrix.smul_apply,
    Matrix.sub_apply, cartanInv_entry, Matrix.single_apply_same, sigDiag]
  norm_num
/-- Closed verification of $\theta$-stable Borel invariants and Hodge bidegree on $U(2, 1)$. -/
theorem ground_borel_u21 : (2 : Fin 3) = ThetaBorelOrder.rank mixBorelU21 1 ∧ 1 = middleDeg 2 1 ∧
      1 = holDeg mixBorelU21 ∧ 1 = antiDeg mixBorelU21 :=
  ⟨by decide, by decide, by decide, by decide⟩
/-- Closed verification of positive-root partitions and exterior basis size on $U(2, 1)$. -/
theorem ground_roots_u21 : 3 = (posRoots holBorelU21).card ∧ 6 = (extBasis 2 1 2).card ∧
      1 = (upPlusRoots mixBorelU21).card ∧ 1 = (upMinusRoots mixBorelU21).card :=
  ⟨by decide, by decide, by decide, by decide⟩
/-- Closed verification of $2\rho(\mathfrak{u})$ and $\rho(\mathfrak{u})$ on $U(2, 1)$. -/
theorem ground_rho_u21 : (1 : ℤ) = rootVec ((0 : Fin 3), (2 : Fin 3)) 0 ∧
      (0 : ℤ) = rootSetSum (∅ : Finset (Fin 3 × Fin 3)) 0 ∧
      ![2, -2, 0] = twoRhoU mixBorelU21 ∧ (1 : ℚ) = rhoU mixBorelU21 0 := by
  refine ⟨by decide, by decide, funext (by decide), ?_⟩
  rw [rhoU, (by decide : twoRhoU mixBorelU21 0 = 2)]
  norm_num
/-- Closed verification of compact/noncompact root sums on $U(2, 1)$ and $U(2, 2)$ Hodge degree. -/
theorem ground_borel_u22 :
    ![1, -1, 0] = twoRhoUk mixBorelU21 ∧ ![1, -1, 0] = twoRhoUp mixBorelU21 ∧
      (3 : Fin 4) = ThetaBorelOrder.rank holBorelU22 3 ∧ 2 = holDeg mixBorelU22 :=
  ⟨funext (by decide), funext (by decide), by decide, by decide⟩
/-- Closed dominance proofs for the ground highest weights on $U(2, 1)$ and $U(2, 2)$. -/
theorem ground_dominant_weights :
    2 = antiDeg mixBorelU22 ∧ DominantWt wtU21 ∧ DominantWt altWtU21 ∧ DominantWt wtU22 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · unfold DominantWt
    decide
  · unfold DominantWt
    decide
  · unfold DominantWt
    decide
/-- Closed evaluation of Zuckerman module fields, bottom $K_0$-type, and shift on $U(2, 1)$. -/
theorem ground_zuck_u21 : mixBorelU21 = ZuckermanModule.borel zuckModU21 ∧
      wtU21 = ZuckermanModule.domWt zuckModU21 ∧ ![3, -1, 1] = bottomKType zuckModU21 ∧
      (3 : ℚ) = ratShift mixBorelU21 (borelWt mixBorelU21 wtU21) 0 := by
  refine ⟨rfl, rfl, funext (by decide), ?_⟩
  rw [ratShift, borelWt, rhoU, (by decide : twoRhoU mixBorelU21 0 = 2),
    (by decide : wtU21 (mixBorelU21.rank 0) = 2)]
  norm_num
/-- Closed evaluation of standard shift, spectral polynomial root, and harmonic isomorphism on
$U(2, 1)$. -/
theorem ground_cohom_u21 : (3 : ℚ) = stdShift wtU21 0 ∧ (0 : ℚ) = hcEvalQ (stdShift wtU21) 3 ∧
      (0 : ℂ) = (hcPoly ℂ (stdShift wtU21)).eval 3 ∧
      (1 : ℂ) = vzHarmonicEquiv ℂ mixBorelU21 wtU21
        ((vzHarmonicEquiv ℂ mixBorelU21 wtU21).symm 1) := by
  have hs0 : stdShift wtU21 0 = 3 := by
    rw [stdShift, ratShift, rhoU, (by decide : twoRhoU (stdBorel 2 1) 0 = 2),
      (by decide : wtU21 0 = 2)]
    norm_num
  have hevQ : hcEvalQ (stdShift wtU21) 3 = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) (by rw [hs0, sub_self])
  refine ⟨hs0.symm, hevQ.symm, ?_, by simp⟩
  rw [(by norm_num : (3 : ℂ) = ((3 : ℚ) : ℂ)), hcPoly_eval_rat ℂ (stdShift wtU21) 3, hevQ]
  simp
/-- Closed evaluation of $U(2, 2)$ Zuckerman module fields, middle cohomology, and Euler char. -/
theorem ground_zuck_u22 : mixBorelU22 = ZuckermanModule.borel zuckModU22 ∧
      wtU22 = ZuckermanModule.domWt zuckModU22 ∧ 1 = cohomDim mixBorelU22 wtU22 wtU22 4 ∧
      (1 : ℤ) = eulerChar mixBorelU22 wtU22 wtU22 := by
  have hdom22 : DominantWt wtU22 := ground_dominant_weights.2.2.2
  refine ⟨rfl, rfl, (vogan_zuckerman_cohom mixBorelU22 wtU22 hdom22 4).2.1.symm, ?_⟩
  have heul := (euler_poincare_char mixBorelU22 wtU22 hdom22).1
  norm_num at heul
  exact heul.symm
/-- Sharpness Theorem I: strict vanishing outside middle degree $p q$. -/
theorem sharpness_outside_midDeg (K : Type*) [Field K] [CharZero K] {p q : ℕ}
    (B : ThetaBorelOrder p q) (lam : Fin (p + q) → ℤ) (hlam : DominantWt lam) (k : ℕ)
    (hk : k ≠ p * q) : cohomDim B lam lam k = 0 ∧ cohomDim B lam lam (p * q) = 1 ∧
      cohomDim B lam lam k ≠ cohomDim B lam lam (p * q) ∧ vzHarmonicSubmod K B lam lam k = ⊥ := by
  have hvz := vogan_zuckerman_cohom B lam hlam k
  refine ⟨hvz.2.2.1 hk, hvz.2.1, by omega,
    (Submodule.eq_bot_iff _).2 (fun c hc => funext (fun I => ?_))⟩
  change c I = 0
  by_contra hcz
  have hwt : rootSetSum I.1 = twoRhoUp B := funext (fun a => by
    have hdiff : (((borelWt B lam a + rootSetSum I.1 a : ℤ) : K) -
        ((borelWt B lam a + twoRhoUp B a : ℤ) : K)) * c I = 0 := by
      rw [sub_mul, hc.2 I a, sub_self]
    have hint : borelWt B lam a + rootSetSum I.1 a = borelWt B lam a + twoRhoUp B a :=
      Int.cast_injective (sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_right hcz))
    linarith)
  have hmem := Finset.mem_powersetCard.1 I.2
  rw [(extremal_pRoot_subset_iff B I.1 hmem.1).1 hwt, (card_upRoots_hodge B).1] at hmem
  exact hk hmem.2.symm
private theorem stdShift_strictAnti {p q : ℕ} {lam : Fin (p + q) → ℤ} (hlam : DominantWt lam)
    {a b : Fin (p + q)} (hab : a < b) : stdShift lam b < stdShift lam a := by
  have hdomQ : (lam b : ℚ) ≤ (lam a : ℚ) := by exact_mod_cast hlam a b (Fin.le_of_lt hab)
  unfold stdShift ratShift rhoU
  rw [twoRhoU_formula (stdBorel p q) a, twoRhoU_formula (stdBorel p q) b]
  simp only [stdBorel, Equiv.refl_apply]
  have habQ : (a.val : ℚ) + 1 ≤ (b.val : ℚ) := by exact_mod_cast (hab : a.val + 1 ≤ b.val)
  push_cast
  linarith
private theorem eval_sep_of_lt_at_min {p q : ℕ} {u v : Fin (p + q) → ℤ} (hu : DominantWt u)
    (hv : DominantWt v) (a₀ : Fin (p + q)) (hlt : u a₀ < v a₀)
    (hbef : ∀ a : Fin (p + q), a < a₀ → u a = v a) :
    hcEvalQ (stdShift u) (stdShift v a₀) ≠ hcEvalQ (stdShift v) (stdShift v a₀) := by
  have hrhs0 : hcEvalQ (stdShift v) (stdShift v a₀) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ a₀) (sub_self _)
  rw [hrhs0, hcEvalQ, Finset.prod_ne_zero_iff]
  intro a _
  have hltQ : (u a₀ : ℚ) < (v a₀ : ℚ) := by exact_mod_cast hlt
  rcases lt_trichotomy a a₀ with h1 | rfl | h2
  · have hstrict := stdShift_strictAnti hv h1
    have hsame : stdShift u a = stdShift v a := by
      unfold stdShift ratShift
      rw [hbef a h1]
    linarith
  · unfold stdShift ratShift
    linarith
  · have hstrict := stdShift_strictAnti hu h2
    have hlt0 : stdShift u a₀ < stdShift v a₀ := by
      unfold stdShift ratShift
      linarith
    linarith
private theorem exists_eval_sep_of_ne_dominant {p q : ℕ} {lam mu : Fin (p + q) → ℤ}
    (hlam : DominantWt lam) (hmu : DominantWt mu) (hne : lam ≠ mu) :
    (∃ b : Fin (p + q),
        hcEvalQ (stdShift lam) (stdShift lam b) ≠ hcEvalQ (stdShift mu) (stdShift lam b)) ∨
      ∃ b : Fin (p + q),
        hcEvalQ (stdShift lam) (stdShift mu b) ≠ hcEvalQ (stdShift mu) (stdShift mu b) := by
  let diffSet : Finset (Fin (p + q)) := Finset.filter (fun a => lam a ≠ mu a) Finset.univ
  have hnonempty : diffSet.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hemp
    exact hne (funext (fun a => by_contra (fun ha => hemp a (Finset.mem_filter.2
      ⟨Finset.mem_univ a, ha⟩))))
  let a₀ : Fin (p + q) := diffSet.min' hnonempty
  have ha₀_ne : lam a₀ ≠ mu a₀ := (Finset.mem_filter.1 (Finset.min'_mem diffSet hnonempty)).2
  have hbefore_eq : ∀ a : Fin (p + q), a < a₀ → lam a = mu a := fun a ha =>
    by_contra (fun hane => not_lt_of_ge
      (Finset.min'_le diffSet a (Finset.mem_filter.2 ⟨Finset.mem_univ a, hane⟩)) ha)
  exact (lt_or_gt_of_ne ha₀_ne).elim
    (fun hlt => Or.inr ⟨a₀, eval_sep_of_lt_at_min hlam hmu a₀ hlt hbefore_eq⟩)
    (fun hgt => Or.inl ⟨a₀, (eval_sep_of_lt_at_min hmu hlam a₀ hgt
      (fun a ha => (hbefore_eq a ha).symm)).symm⟩)
/-- Sharpness Theorem II: Wigner central-character mismatch kills cohomology in all degrees. -/
theorem sharpness_wigner_mismatch (K : Type*) [Field K] [CharZero K] {p q : ℕ}
    (B : ThetaBorelOrder p q) {lam mu : Fin (p + q) → ℤ} (hlam : DominantWt lam)
    (hmu : DominantWt mu) (hne : lam ≠ mu) :
    hcPoly K (ratShift B (borelWt B lam)) ≠ hcPoly K (stdShift mu) ∧
      (∀ k : ℕ, vzHarmonicSubmod K B lam mu k = ⊥) ∧ (∀ k : ℕ, cohomDim B lam mu k = 0) ∧
      cohomDim B lam mu (p * q) = 0 := by
  have hsep := exists_eval_sep_of_ne_dominant hlam hmu hne
  have hexK : ∃ z : K, (hcPoly K (ratShift B (borelWt B lam))).eval z ≠
      (hcPoly K (stdShift mu)).eval z := by
    rcases hsep with ⟨b, hb⟩ | ⟨b, hb⟩
    · refine ⟨(stdShift lam b : K), fun hcast => hb (Rat.cast_injective (α := K) ?_)⟩
      rwa [← hcPoly_borel_eq_std K B lam, hcPoly_eval_rat, hcPoly_eval_rat] at hcast
    · refine ⟨(stdShift mu b : K), fun hcast => hb (Rat.cast_injective (α := K) ?_)⟩
      rwa [← hcPoly_borel_eq_std K B lam, hcPoly_eval_rat, hcPoly_eval_rat] at hcast
  have hpoly_ne : hcPoly K (ratShift B (borelWt B lam)) ≠ hcPoly K (stdShift mu) := by
    rcases hexK with ⟨z, hz⟩
    exact fun heq => hz (congrArg (Polynomial.eval z) heq)
  have hsub_bot : ∀ k : ℕ, vzHarmonicSubmod K B lam mu k = ⊥ := fun k => by
    rcases hexK with ⟨z, hz⟩
    refine (Submodule.eq_bot_iff _).2 (fun c hc => funext (fun I => ?_))
    change c I = 0
    have hdiff : ((hcPoly K (ratShift B (borelWt B lam))).eval z -
        (hcPoly K (stdShift mu)).eval z) * c I = 0 := by rw [sub_mul, hc.1 z I, sub_self]
    exact (mul_eq_zero.1 hdiff).resolve_left (sub_ne_zero.2 hz)
  have hdim0 : ∀ k : ℕ, cohomDim B lam mu k = 0 := fun k => by
    rw [cohomDim, vzBasisSet, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro I hI
    have hcond := (Finset.mem_filter.1 hI).2
    rcases hsep with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact hb ((hcEvalQ_borel_eq_std B lam (stdShift lam b)).symm.trans (hcond.1 b))
    · exact hb ((hcEvalQ_borel_eq_std B lam (stdShift mu b)).symm.trans (hcond.2.1 b))
  exact ⟨hpoly_ne, hsub_bot, hdim0, hdim0 (p * q)⟩
/-- Closed evaluation of $U(2, 1)$ derived Zuckerman rank, Hodge $(1, 1)$ rank, and Wigner
vanishing against $\mu = (3, 1, 0)$. -/
theorem ground_hodge_u21 : 1 = zuckermanDegRank mixBorelU21 wtU21 1 ∧
      1 = hodgeCohomDim mixBorelU21 wtU21 wtU21 1 1 ∧ 0 = cohomDim mixBorelU21 wtU21 altWtU21 2 :=
  by
  have hdom21 : DominantWt wtU21 := ground_dominant_weights.2.1
  have halt21 : DominantWt altWtU21 := ground_dominant_weights.2.2.1
  have hzuck := (zuckerman_deg_conc zuckModU21 hdom21).2.1
  rw [(by decide : middleDeg 2 1 = 1)] at hzuck
  have hhodge := (hodge_bidegree_conc mixBorelU21 wtU21 wtU21 hdom21 2).1
  rw [(by decide : holDeg mixBorelU21 = 1), (by decide : antiDeg mixBorelU21 = 1)] at hhodge
  have hne : wtU21 ≠ altWtU21 := fun h =>
    (by decide : wtU21 0 ≠ altWtU21 0) (congrFun h 0)
  exact ⟨hzuck.symm, hhodge.symm,
    (sharpness_wigner_mismatch ℚ mixBorelU21 hdom21 halt21 hne).2.2.2.symm⟩
/-- Sharpness Theorem III: compact collapse at $q = 0$ versus noncompact degree-zero vanishing
for $1 \le p, 1 \le q$. -/
theorem sharpness_cpt_noncpt_deg0 (K : Type*) [Field K] [CharZero K] {p₀ p q : ℕ}
    (B₀ : ThetaBorelOrder p₀ 0) (lam₀ : Fin (p₀ + 0) → ℤ) (hlam₀ : DominantWt lam₀) (hp : 1 ≤ p)
    (hq : 1 ≤ q) (B : ThetaBorelOrder p q) (lam : Fin (p + q) → ℤ) (hlam : DominantWt lam) :
    cohomDim B₀ lam₀ lam₀ 0 = 1 ∧ 1 ≤ p * q ∧ cohomDim B lam lam 0 = 0 ∧
      vzHarmonicSubmod K B lam lam 0 = ⊥ := by
  have hcpt : cohomDim B₀ lam₀ lam₀ 0 = 1 := by
    simpa only [Nat.mul_zero] using (vogan_zuckerman_cohom B₀ lam₀ hlam₀ 0).2.1
  have hpq_pos : 1 ≤ p * q := Nat.mul_le_mul hp hq
  have hsharp := sharpness_outside_midDeg K B lam hlam 0 (by omega)
  exact ⟨hcpt, hpq_pos, hsharp.1, hsharp.2.2.2⟩

end RepresentationTheory.RealReductive.ThetaStableDerived
