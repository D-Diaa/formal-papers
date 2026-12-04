module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Parabolic Realization of Tempered Representations of U(p, q) From Discrete Series

Algebraic and spectral development of Harish-Chandra's cuspidal parabolic induction framework
(1975, *J. Funct. Anal.* 19, and 1976, *Acta Math.* 137) and the classification of irreducible
tempered basic parameters of `U(p, q)` due to A. W. Knapp and G. J. Zuckerman (1982, *Ann. of
Math.* 116, Part I, Theorem 8.7) and A. W. Knapp (1986, Chapter XIV, Theorem 14.91).
-/
@[expose] public section
namespace RepresentationTheory.RealReductive.CuspidalLeviInduce

section LeviGeometry
/-- Block-diagonal signature matrix `J_{p,q} = diag(I_p, -I_q)` on `Fin p ⊕ Fin q`. -/
def sigMatrix (R : Type*) [CommRing R] (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R :=
  Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) R) 0 0 (-(1 : Matrix (Fin q) (Fin q) R))
/-- Positive-positive block evaluation of `sigMatrix`. -/
@[scoped simp]
theorem sigMatrix_inl_inl (R : Type*) [CommRing R] (p q : ℕ) (i₁ i₂ : Fin p) :
    sigMatrix R p q (Sum.inl i₁) (Sum.inl i₂) = (1 : Matrix (Fin p) (Fin p) R) i₁ i₂ := rfl
/-- Involutivity, conjugate-symmetry, determinant, and trace of `sigMatrix`. -/
theorem sigMatrix_algebraic_props (R : Type*) [CommRing R] [StarRing R] (p q : ℕ) :
    sigMatrix R p q * sigMatrix R p q = 1 ∧
      Matrix.conjTranspose (sigMatrix R p q) = sigMatrix R p q ∧
      (sigMatrix R p q).det = (-1 : R) ^ q ∧ (sigMatrix R p q).trace = (p : R) - (q : R) := by
  refine ⟨by simp [sigMatrix, Matrix.fromBlocks_multiply],
    by simp [sigMatrix, Matrix.fromBlocks_conjTranspose], ?_,
    by simp [sigMatrix, Matrix.trace, Fintype.sum_sum_type, sub_eq_add_neg]⟩
  rw [sigMatrix, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_neg,
    Fintype.card_fin, Matrix.det_one, mul_one]
/-- Signature sesquilinear form on `Fin p ⊕ Fin q → R`. -/
def sigForm {R : Type*} [CommRing R] [StarRing R] (p q : ℕ) (u v : Fin p ⊕ Fin q → R) : R :=
  (∑ i : Fin p, star (u (Sum.inl i)) * v (Sum.inl i)) -
    (∑ j : Fin q, star (u (Sum.inr j)) * v (Sum.inr j))
/-- Matrix bilinear representation `⟨u, v⟩_{p,q} = star u ⬝ᵥ (J_{p,q} *ᵥ v)`. -/
theorem sigForm_eq_dotProduct {R : Type*} [CommRing R] [StarRing R] (p q : ℕ)
    (u v : Fin p ⊕ Fin q → R) :
    sigForm p q u v = dotProduct (star u) (Matrix.mulVec (sigMatrix R p q) v) := by
  have hinl : ∀ i : Fin p, Matrix.mulVec (sigMatrix R p q) v (Sum.inl i) = v (Sum.inl i) :=
    fun i => by simp [sigMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  have hinr : ∀ j : Fin q, Matrix.mulVec (sigMatrix R p q) v (Sum.inr j) = -v (Sum.inr j) :=
    fun j => by simp [sigMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  simp [sigForm, dotProduct, Fintype.sum_sum_type, hinl, hinr, sub_eq_add_neg]
/-- Pseudo-unitary matrix predicate `gᴴ * J_{p,q} * g = J_{p,q}` defining `U(p, q)`. -/
def IsPseudoUnitary {R : Type*} [CommRing R] [StarRing R] (p q : ℕ)
    (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R) : Prop :=
  g.conjTranspose * sigMatrix R p q * g = sigMatrix R p q
/-- Identity, product, and unit-group inverse closure of `IsPseudoUnitary`. -/
theorem isPseudoUnitary_group_ops {R : Type*} [CommRing R] [StarRing R] (p q : ℕ)
    (g : (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R)ˣ)
    {h : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R}
    (hg : IsPseudoUnitary p q g.val) (hh : IsPseudoUnitary p q h) :
    IsPseudoUnitary p q (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R) ∧
      IsPseudoUnitary p q (g.val * h) ∧ IsPseudoUnitary p q g.inv ∧
      star g.val.det * g.val.det = 1 := by
  refine ⟨by simp [IsPseudoUnitary], ?_, ?_, ?_⟩
  · unfold IsPseudoUnitary at hg hh ⊢
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc g.val.conjTranspose, ← Matrix.mul_assoc (g.val.conjTranspose * _), hg,
      ← Matrix.mul_assoc, hh]
  · unfold IsPseudoUnitary at hg ⊢
    have hr : g.val * g.inv = 1 := g.val_inv
    have hl : g.inv.conjTranspose * g.val.conjTranspose = 1 := by
      rw [← Matrix.conjTranspose_mul, hr, Matrix.conjTranspose_one]
    conv_lhs => rw [← hg]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc g.inv.conjTranspose, hl, Matrix.one_mul, hr, Matrix.mul_one]
  · have hJ : IsUnit (sigMatrix R p q).det :=
      (sigMatrix_algebraic_props R p q).2.2.1 ▸ IsUnit.pow q isUnit_one.neg
    have hd := congrArg Matrix.det hg
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
      show star g.val.det * (sigMatrix R p q).det * g.val.det =
        (star g.val.det * g.val.det) * (sigMatrix R p q).det by ring] at hd
    exact hJ.mul_right_cancel (hd.trans (one_mul _).symm)
/-- Real Witt split index `r = min(p, q)` bounding isotropic flag rank in `U(p, q)`. -/
def wittIndex (p q : ℕ) : ℕ := min p q
/-- Guarded cusp-rank dimension conservation `2k + ((p - k) + (q - k)) = p + q` and Witt shift. -/
theorem cuspRank_conservation {p q k : ℕ} (hk : k ≤ wittIndex p q) :
    k ≤ p ∧ k ≤ q ∧ 2 * k + ((p - k) + (q - k)) = p + q ∧
      wittIndex (p - k) (q - k) = wittIndex p q - k := by
  unfold wittIndex at hk ⊢
  exact ⟨le_trans hk (Nat.min_le_left p q), le_trans hk (Nat.min_le_right p q), by omega, by omega⟩
/-- `j`-th split isotropic basis vector `e_j^+ + e_j^-` in `Fin p ⊕ Fin q → R` for `k ≤ min p q`. -/
def isotropicVec (R : Type*) [CommRing R] (p q k : ℕ) (hk : k ≤ wittIndex p q)
    (j : Fin k) : Fin p ⊕ Fin q → R
  | Sum.inl i => if i = ⟨j.1, lt_of_lt_of_le j.2 (le_trans hk (Nat.min_le_left p q))⟩ then 1 else 0
  | Sum.inr l => if l = ⟨j.1, lt_of_lt_of_le j.2 (le_trans hk (Nat.min_le_right p q))⟩ then 1 else 0
/-- Total isotropy and linear independence of `{isotropicVec K p q k hk j}_{j < k}`. -/
theorem isotropicVec_null_and_indep (K : Type*) [Field K] [StarRing K] {p q k : ℕ}
    (hk : k ≤ wittIndex p q) :
    (∀ a b : Fin k, sigForm p q (isotropicVec K p q k hk a) (isotropicVec K p q k hk b) = 0) ∧
      LinearIndependent K (isotropicVec K p q k hk) := by
  have hkp : k ≤ p := le_trans hk (Nat.min_le_left p q)
  have hkq : k ≤ q := le_trans hk (Nat.min_le_right p q)
  have hδ : ∀ {n : ℕ} (hn : k ≤ n) (a b : Fin k),
      (∑ i : Fin n, star (if i = ⟨a.1, lt_of_lt_of_le a.2 hn⟩ then (1 : K) else 0) *
        (if i = ⟨b.1, lt_of_lt_of_le b.2 hn⟩ then (1 : K) else 0)) = if a = b then 1 else 0 :=
    fun hn a b => by
      let ia : Fin _ := ⟨a.1, lt_of_lt_of_le a.2 hn⟩
      let ib : Fin _ := ⟨b.1, lt_of_lt_of_le b.2 hn⟩
      change (∑ i, star (if i = ia then (1 : K) else 0) * (if i = ib then 1 else 0)) = _
      rw [Finset.sum_eq_single ia (fun _ _ hne => by simp [hne])
        (fun h => absurd (Finset.mem_univ _) h)]
      by_cases hab : a = b
      · subst hab
        simp [ia, ib]
      · simp [hab, show ia ≠ ib from
          fun h => hab (Fin.ext (by simpa [ia, ib] using congrArg Fin.val h))]
  refine ⟨fun a b => by unfold sigForm isotropicVec
                        dsimp only
                        rw [hδ hkp a b, hδ hkq a b, sub_self],
    Fintype.linearIndependent_iff.mpr fun g hg a => ?_⟩
  let ia : Fin p := ⟨a.1, lt_of_lt_of_le a.2 hkp⟩
  have hev := congrFun hg (Sum.inl ia)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, isotropicVec] at hev
  rw [Finset.sum_eq_single a (fun b _ hba => by
    simp [show ia ≠ ⟨b.1, lt_of_lt_of_le b.2 hkp⟩ from
      fun h => hba (Fin.ext (by simpa [ia] using (congrArg Fin.val h).symm))])
    (fun h => absurd (Finset.mem_univ a) h)] at hev
  simpa [ia] using hev
/-- Cayley hyperbolic split `2k × 2k` block matrix for `(z : Fin k → Kˣ)` in `U(k, k)`. -/
noncomputable def hyperbolicSplitMat (K : Type*) [Field K] [CharZero K] [StarRing K]
    (k : ℕ) (z : Fin k → Kˣ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K :=
  Matrix.fromBlocks (Matrix.diagonal fun j => ((z j : K) + star (z j).inv) * ⅟(2 : K))
    (Matrix.diagonal fun j => ((z j : K) - star (z j).inv) * ⅟(2 : K))
    (Matrix.diagonal fun j => ((z j : K) - star (z j).inv) * ⅟(2 : K))
    (Matrix.diagonal fun j => ((z j : K) + star (z j).inv) * ⅟(2 : K))
private theorem conjTranspose_diag {R : Type*} [CommRing R] [StarRing R] {k : ℕ} (d : Fin k → R) :
    (Matrix.diagonal d).conjTranspose = Matrix.diagonal (fun j => star (d j)) :=
  Matrix.ext fun i j => by
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]
private theorem cayley_conj_hyperbolic (K : Type*) [Field K] [CharZero K] [StarRing K]
    (k : ℕ) (z : Fin k → Kˣ) :
    let P : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K := Matrix.fromBlocks 1 1 1 (-1)
    let Pinv : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K := (⅟(2 : K)) • P
    P * Pinv = 1 ∧ Pinv * P = 1 ∧ hyperbolicSplitMat K k z =
      Pinv * Matrix.fromBlocks (Matrix.diagonal fun j => (z j : K)) 0 0
        (Matrix.diagonal fun j => star (z j).inv) * P := by
  intro P Pinv
  have htwo : (2 : K) * ⅟(2 : K) = 1 := mul_invOf_self (2 : K)
  have hP2 : P * P = (2 : K) • (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) := by
    rw [← Matrix.fromBlocks_one]
    simp only [P, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_neg, neg_neg,
      add_neg_cancel, two_smul, Matrix.fromBlocks_add, add_zero]
  have hd_lin : ∀ (s : K) (a b : Fin k → K),
      Matrix.diagonal (fun j => (a j + s * b j) * ⅟(2 : K)) =
        ⅟(2 : K) • (Matrix.diagonal a + s • Matrix.diagonal b) :=
    fun s a b => Matrix.ext fun i j => by
      by_cases hij : i = j
      · subst hij
        simp [mul_comm]
      · simp [Matrix.diagonal_apply_ne _ hij]
  have hd_add : ∀ a b : Fin k → K, Matrix.diagonal (fun j => (a j + b j) * ⅟(2 : K)) =
      ⅟(2 : K) • (Matrix.diagonal a + Matrix.diagonal b) := fun a b => by simpa using hd_lin 1 a b
  have hd_sub : ∀ a b : Fin k → K, Matrix.diagonal (fun j => (a j - b j) * ⅟(2 : K)) =
      ⅟(2 : K) • (Matrix.diagonal a + -Matrix.diagonal b) :=
    fun a b => by simpa [sub_eq_add_neg, neg_smul] using hd_lin (-1) a b
  refine ⟨by change P * (⅟(2 : K) • P) = 1
             rw [Matrix.mul_smul, hP2, smul_smul, mul_comm, htwo, one_smul],
    by change (⅟(2 : K) • P) * P = 1
       rw [Matrix.smul_mul, hP2, smul_smul, mul_comm, htwo, one_smul], ?_⟩
  change hyperbolicSplitMat K k z =
    (⅟(2 : K) • P) * Matrix.fromBlocks (Matrix.diagonal fun j => (z j : K)) 0 0
      (Matrix.diagonal fun j => star (z j).inv) * P
  rw [Matrix.smul_mul, Matrix.smul_mul]
  simp only [hyperbolicSplitMat, P, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
    Matrix.fromBlocks_smul, hd_add, hd_sub]
/-- Index equivalence `(Fin k ⊕ Fin k) ⊕ (Fin (p - k) ⊕ Fin (q - k)) ≃ Fin p ⊕ Fin q`. -/
def leviIndexEquiv (p q k : ℕ) (hkp : k ≤ p) (hkq : k ≤ q) :
    (Fin k ⊕ Fin k) ⊕ (Fin (p - k) ⊕ Fin (q - k)) ≃ Fin p ⊕ Fin q where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inl ⟨a.1, lt_of_lt_of_le a.2 hkp⟩
    | Sum.inl (Sum.inr b) => Sum.inr ⟨b.1, lt_of_lt_of_le b.2 hkq⟩
    | Sum.inr (Sum.inl c) => Sum.inl ⟨k + c.1, by omega⟩
    | Sum.inr (Sum.inr d) => Sum.inr ⟨k + d.1, by omega⟩
  invFun
    | Sum.inl i =>
      if hi : i.1 < k then Sum.inl (Sum.inl ⟨i.1, hi⟩) else Sum.inr (Sum.inl ⟨i.1 - k, by omega⟩)
    | Sum.inr j =>
      if hj : j.1 < k then Sum.inl (Sum.inr ⟨j.1, hj⟩) else Sum.inr (Sum.inr ⟨j.1 - k, by omega⟩)
  left_inv x := by
    rcases x with (a | b) | (c | d)
    · simp [a.2]
    · simp [b.2]
    · simp [show ¬ k + c.1 < k by omega]
    · simp [show ¬ k + d.1 < k by omega]
  right_inv y := by
    rcases y with i | j
    · by_cases hi : i.1 < k
      · simp [hi]
      · simpa [hi] using Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hi))
    · by_cases hj : j.1 < k
      · simp [hj]
      · simpa [hj] using Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hj))
/-- Cuspidal Levi block embedding `(Kˣ)^k × U(p - k, q - k) → U(p, q)` on `Fin p ⊕ Fin q`. -/
noncomputable def leviEmbed (K : Type*) [Field K] [CharZero K] [StarRing K]
    (p q k : ℕ) (hkp : k ≤ p) (hkq : k ≤ q) (z : Fin k → Kˣ)
    (U₀ : Matrix (Fin (p - k) ⊕ Fin (q - k)) (Fin (p - k) ⊕ Fin (q - k)) K) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) K :=
  Matrix.reindex (leviIndexEquiv p q k hkp hkq) (leviIndexEquiv p q k hkp hkq)
    (Matrix.fromBlocks (hyperbolicSplitMat K k z) 0 0 U₀)
private theorem reindex_self_mul {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A B : Matrix ι ι R) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B :=
  Matrix.ext fun x y => by
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp e.symm fun a => A (e.symm x) a * B a (e.symm y)).symm
private theorem sigMatrix_reindex_levi (R : Type*) [CommRing R] (p q k : ℕ)
    (hkp : k ≤ p) (hkq : k ≤ q) :
    Matrix.reindex (leviIndexEquiv p q k hkp hkq) (leviIndexEquiv p q k hkp hkq)
      (Matrix.fromBlocks (sigMatrix R k k) 0 0 (sigMatrix R (p - k) (q - k))) =
      sigMatrix R p q := by
  have hne0 : ∀ {m n : ℕ} {x y : Fin m ⊕ Fin n}, x ≠ y → sigMatrix R m n x y = 0 := by
    rintro m n (i | j) (i' | j') hne
    · exact Matrix.one_apply_ne fun h => hne (congrArg Sum.inl h)
    · rfl
    · rfl
    · simp [sigMatrix, Matrix.one_apply_ne fun h => hne (congrArg Sum.inr h)]
  let e := leviIndexEquiv p q k hkp hkq
  ext x y
  rcases e.surjective x with ⟨u, rfl⟩
  rcases e.surjective y with ⟨v, rfl⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [e.symm_apply_apply, e.symm_apply_apply]
  by_cases huv : u = v
  · subst huv
    rcases u with (a | b) | (c | d)
    · simp [e, leviIndexEquiv, sigMatrix]
    · simp [e, leviIndexEquiv, sigMatrix]
    · simp [e, leviIndexEquiv, sigMatrix]
    · simp [e, leviIndexEquiv, sigMatrix]
  · rw [hne0 (e.injective.ne huv)]
    rcases u with u₁ | u₂
    · rcases v with v₁ | v₂
      · exact hne0 fun h => huv (congrArg Sum.inl h)
      · rfl
    · rcases v with v₁ | v₂
      · rfl
      · exact hne0 fun h => huv (congrArg Sum.inr h)
/-- Pseudo-unitarity of `hyperbolicSplitMat` on the split torus `(Kˣ)^k`. -/
theorem hyperbolicSplitMat_pseudoUnitary (K : Type*) [Field K] [CharZero K] [StarRing K]
    {k : ℕ} (z : Fin k → Kˣ) (h2 : star (⅟(2 : K)) = ⅟(2 : K)) :
    IsPseudoUnitary k k (hyperbolicSplitMat K k z) := by
  unfold IsPseudoUnitary hyperbolicSplitMat sigMatrix
  set pP : Fin k → K := fun j => ((z j : K) + star (z j).inv) * ⅟(2 : K)
  set pM : Fin k → K := fun j => ((z j : K) - star (z j).inv) * ⅟(2 : K)
  simp only [Matrix.fromBlocks_conjTranspose, conjTranspose_diag, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.diagonal_mul_diagonal]
  have ht : (2 : K) * ⅟(2 : K) = 1 := mul_invOf_self (2 : K)
  have hcay : ∀ (s : K) (i : Fin k),
      star (pP i) * (((z i : K) + s * star (z i).inv) * ⅟(2 : K)) +
        -(star (pM i) * (((z i : K) - s * star (z i).inv) * ⅟(2 : K))) = (1 + s) * ⅟(2 : K) :=
    fun s i => by
      have hst : star (z i : K) * star (z i).inv = 1 := by
        rw [← star_mul, (z i).inv_val, star_one]
      dsimp only [pP, pM]
      rw [star_mul, star_mul, star_add, star_sub, star_star, h2,
        show ⅟(2 : K) * (star (z i : K) + (z i).inv) *
            (((z i : K) + s * star (z i).inv) * ⅟(2 : K)) +
          -(⅟(2 : K) * (star (z i : K) - (z i).inv) *
            (((z i : K) - s * star (z i).inv) * ⅟(2 : K))) =
          (⅟(2 : K) * ⅟(2 : K)) *
            (2 * s * (star (z i : K) * star (z i).inv) + 2 * ((z i).inv * (z i : K))) by
          ring, hst, (z i).inv_val]
      linear_combination (1 + s) * ⅟(2 : K) * ht
  have hd1 : (Matrix.diagonal fun i => star (pP i) * pP i) +
      -(Matrix.diagonal fun i => star (pM i) * pM i) = 1 := Matrix.ext fun i j => by
    by_cases hij : i = j
    · subst hij
      simpa [pP, pM, one_add_one_eq_two, ht] using hcay 1 i
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hd0 : (Matrix.diagonal fun i => star (pP i) * pM i) +
      -(Matrix.diagonal fun i => star (pM i) * pP i) = 0 := Matrix.ext fun i j => by
    by_cases hij : i = j
    · subst hij
      simpa [pP, pM, sub_eq_add_neg] using hcay (-1) i
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hd0' : (Matrix.diagonal fun i => star (pM i) * pP i) +
      -(Matrix.diagonal fun i => star (pP i) * pM i) = 0 := by
    simpa [add_comm] using congrArg Neg.neg hd0
  have hd1' : (Matrix.diagonal fun i => star (pM i) * pM i) +
      -(Matrix.diagonal fun i => star (pP i) * pP i) = -1 := by
    simpa [add_comm] using congrArg Neg.neg hd1
  rw [hd1, hd0, hd0', hd1']
/-- Block multiplicativity, determinant, trace, and `U(p, q)` preservation of `leviEmbed`. -/
theorem leviEmbed_mul_det_trace (K : Type*) [Field K] [CharZero K] [StarRing K]
    {p q k : ℕ} (hkp : k ≤ p) (hkq : k ≤ q) (z₁ z₂ : Fin k → Kˣ)
    (h2 : star (⅟(2 : K)) = ⅟(2 : K))
    {U₁ U₂ : Matrix (Fin (p - k) ⊕ Fin (q - k)) (Fin (p - k) ⊕ Fin (q - k)) K}
    (hU₁ : IsPseudoUnitary (p - k) (q - k) U₁) :
    leviEmbed K p q k hkp hkq (z₁ * z₂) (U₁ * U₂) =
        leviEmbed K p q k hkp hkq z₁ U₁ * leviEmbed K p q k hkp hkq z₂ U₂ ∧
      (leviEmbed K p q k hkp hkq z₁ U₁).det =
        (∏ j : Fin k, (z₁ j : K) * star (z₁ j).inv) * U₁.det ∧
      (leviEmbed K p q k hkp hkq z₁ U₁).trace =
        (∑ j : Fin k, ((z₁ j : K) + star (z₁ j).inv)) + U₁.trace ∧
      IsPseudoUnitary p q (leviEmbed K p q k hkp hkq z₁ U₁) := by
  rcases cayley_conj_hyperbolic K k z₁ with ⟨hPPinv, hPinvP, hC₁⟩
  rcases cayley_conj_hyperbolic K k z₂ with ⟨_, _, hC₂⟩
  rcases cayley_conj_hyperbolic K k (z₁ * z₂) with ⟨_, _, hC₁₂⟩
  let e := leviIndexEquiv p q k hkp hkq
  set P : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K := Matrix.fromBlocks 1 1 1 (-1)
  set Pinv : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K := (⅟(2 : K)) • P
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold leviEmbed
    rw [← reindex_self_mul]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 2
    rw [hC₁₂, hC₁, hC₂]
    set D₁ := Matrix.fromBlocks (Matrix.diagonal fun j => (z₁ j : K)) 0 0
      (Matrix.diagonal fun j => star (z₁ j).inv)
    set D₂ := Matrix.fromBlocks (Matrix.diagonal fun j => (z₂ j : K)) 0 0
      (Matrix.diagonal fun j => star (z₂ j).inv)
    have hD : Matrix.fromBlocks (Matrix.diagonal fun j => ((z₁ * z₂) j : K)) 0 0
        (Matrix.diagonal fun j => star ((z₁ * z₂) j).inv) = D₁ * D₂ := by
      simp only [D₁, D₂, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, Matrix.diagonal_mul_diagonal]
      congr 2
      exact funext fun j => star_mul (z₂ j).inv (z₁ j).inv
    rw [hD, show Pinv * (D₁ * D₂) * P = Pinv * D₁ * (P * Pinv) * D₂ * P by
      rw [hPPinv, Matrix.mul_one]
      simp only [Matrix.mul_assoc]]
    simp only [Matrix.mul_assoc]
  · unfold leviEmbed
    have hdetP : Pinv.det * P.det = 1 := by rw [← Matrix.det_mul, hPinvP, Matrix.det_one]
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, hC₁, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal, Matrix.det_diagonal,
      ← Finset.prod_mul_distrib]
    linear_combination (∏ x : Fin k, (z₁ x : K) * star (z₁ x).inv) * U₁.det * hdetP
  · unfold leviEmbed
    let B₀ := Matrix.fromBlocks (hyperbolicSplitMat K k z₁) 0 0 U₁
    rw [show (Matrix.reindex e e B₀).trace = B₀.trace from Equiv.sum_comp e.symm fun x => B₀ x x]
    simp only [B₀, Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
    congr 1
    simp only [hyperbolicSplitMat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
      Matrix.diagonal_apply_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      linear_combination ((z₁ j : K) + star (z₁ j).inv) * mul_invOf_self (2 : K)
  · unfold IsPseudoUnitary leviEmbed
    have hhyp : (hyperbolicSplitMat K k z₁).conjTranspose * sigMatrix K k k *
        hyperbolicSplitMat K k z₁ = sigMatrix K k k := hyperbolicSplitMat_pseudoUnitary K z₁ h2
    have hU₁' : U₁.conjTranspose * sigMatrix K (p - k) (q - k) * U₁ =
        sigMatrix K (p - k) (q - k) := hU₁
    rw [← sigMatrix_reindex_levi K p q k hkp hkq]
    let B₀ := Matrix.fromBlocks (hyperbolicSplitMat K k z₁) 0 0 U₁
    change Matrix.conjTranspose (Matrix.reindex e e B₀) *
      Matrix.reindex e e (Matrix.fromBlocks (sigMatrix K k k) 0 0 (sigMatrix K (p - k) (q - k))) *
      Matrix.reindex e e B₀ = _
    rw [show Matrix.conjTranspose (Matrix.reindex e e B₀) =
      Matrix.reindex e e (Matrix.conjTranspose B₀) from Matrix.ext fun _ _ => rfl,
      ← reindex_self_mul, ← reindex_self_mul]
    congr 1
    simp only [B₀, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hhyp, hU₁']
end LeviGeometry

section DiscreteAndLimits
/-- Top Harish-Chandra half-sum shift `ρ_{p,q} = (p + q - 1) / 2` over `[Field K] [CharZero K]`. -/
noncomputable def halfRhoSpan (K : Type*) [Field K] [CharZero K] (p q : ℕ) : K :=
  ((p : K) + (q : K) - 1) * ⅟(2 : K)
/-- Elliptic compact-Cartan parameter with noncompact wall orientation on `U(p, q)`. -/
structure EllipticCoreParam where
  /-- Positive signature `p`. -/
  posRank : ℕ
  /-- Negative signature `q`. -/
  negRank : ℕ
  /-- Unshifted integral weight coordinates on the positive `U(p)` compact torus. -/
  posInt : Fin posRank → ℤ
  /-- Unshifted integral weight coordinates on the negative `U(q)` compact torus. -/
  negInt : Fin negRank → ℤ
  /-- Noncompact root orientation indicator on `Fin posRank × Fin negRank`. -/
  wallSign : Fin posRank → Fin negRank → ZMod 2
/-- Shifted positive Harish-Chandra weight `λ^+_i = a^+_i + ρ_{p,q}` in `K`. -/
noncomputable def ellipticPosShift (K : Type*) [Field K] [CharZero K]
    (E : EllipticCoreParam) (i : Fin E.posRank) : K :=
  (E.posInt i : K) + halfRhoSpan K E.posRank E.negRank
/-- Shifted negative Harish-Chandra weight `λ^-_j = a^-_j + ρ_{p,q}` in `K`. -/
noncomputable def ellipticNegShift (K : Type*) [Field K] [CharZero K]
    (E : EllipticCoreParam) (j : Fin E.negRank) : K :=
  (E.negInt j : K) + halfRhoSpan K E.posRank E.negRank
/-- Compact Weyl denominator `∏_{i < i'} (a^+_i - a^+_{i'}) ∏_{j < j'} (a^-_j - a^-_{j'})`. -/
def compactWeylDenom (E : EllipticCoreParam) : ℤ :=
  (∏ p : {x : Fin E.posRank × Fin E.posRank // x.1 < x.2}, (E.posInt p.1.1 - E.posInt p.1.2)) *
    (∏ q : {y : Fin E.negRank × Fin E.negRank // y.1 < y.2}, (E.negInt q.1.1 - E.negInt q.1.2))
/-- Full Harish-Chandra Plancherel formal-degree polynomial across compact and noncompact roots. -/
def hcFormalDegree (E : EllipticCoreParam) : ℤ :=
  compactWeylDenom E * ∏ r : Fin E.posRank × Fin E.negRank, (E.posInt r.1 - E.negInt r.2)
/-- Knapp-Zuckerman nondegenerate limit-of-discrete-series condition (`⟨λ, α_cpt⟩ > 0`). -/
def IsNondegLimit (E : EllipticCoreParam) : Prop :=
  StrictAnti E.posInt ∧ StrictAnti E.negInt ∧ ∀ (i : Fin E.posRank) (j : Fin E.negRank),
    E.posInt i ≠ E.negInt j → E.wallSign i j = (if E.negInt j ≤ E.posInt i then 0 else 1)
/-- Pure Harish-Chandra discrete-series condition: `IsNondegLimit` and noncompact regularity. -/
def IsEllipticRegular (E : EllipticCoreParam) : Prop :=
  IsNondegLimit E ∧ ∀ (i : Fin E.posRank) (j : Fin E.negRank), E.posInt i ≠ E.negInt j
/-- Compact Weyl alternating character functional `∑_{σ ∈ S_m} sgn(σ) f(λ ∘ σ)` over `K`. -/
def compactWeylAlt (K : Type*) [CommRing K] {m : ℕ} (lam : Fin m → ℤ) (f : (Fin m → ℤ) → K) : K :=
  ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : K) * f (lam ∘ σ)
/-- Exact vanishing dichotomy for `compactWeylAlt`: vanishes for all `f` iff `lam` collides. -/
theorem compactWeylAlt_eq_zero_iff (K : Type*) [Field K] [CharZero K] {m : ℕ} (lam : Fin m → ℤ) :
    (∀ f : (Fin m → ℤ) → K, compactWeylAlt K lam f = 0) ↔ ¬ Function.Injective lam := by
  classical
  refine ⟨fun hzero hinj => ?_, fun hnot f => ?_⟩
  · have hev := hzero (fun μ => if μ = lam then 1 else 0)
    unfold compactWeylAlt at hev
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))] at hev
    · simp at hev
    · exact fun σ _ hne => by
        simp [show lam ∘ σ ≠ lam from fun heq => hne (Equiv.ext fun i => hinj (congrFun heq i))]
    · exact fun h => absurd (Finset.mem_univ 1) h
  · rcases Function.not_injective_iff.mp hnot with ⟨i, j, hij, hne⟩
    let τ : Equiv.Perm (Fin m) := Equiv.swap i j
    have hlam_τ : ∀ σ : Equiv.Perm (Fin m), lam ∘ (τ * σ) = lam ∘ σ := fun σ => funext fun x => by
      simp only [Function.comp_apply, Equiv.Perm.mul_apply, τ]
      by_cases hxi : σ x = i
      · rw [hxi, Equiv.swap_apply_left, hij]
      · by_cases hxj : σ x = j
        · rw [hxj, Equiv.swap_apply_right, hij]
        · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
    have hneg : compactWeylAlt K lam f = -compactWeylAlt K lam f := by
      unfold compactWeylAlt
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change ((Equiv.Perm.sign (τ * σ) : ℤ) : K) * f (lam ∘ ⇑(τ * σ)) = _
      rw [hlam_τ σ, map_mul, Equiv.Perm.sign_swap hne]
      push_cast
      ring
    exact (mul_eq_zero.mp (show (2 : K) * compactWeylAlt K lam f = 0 by
      linear_combination hneg)).resolve_left two_ne_zero
/-- Nonvanishing of `compactWeylDenom`, `hcFormalDegree`, and `compactWeylAlt` under regularity. -/
theorem elliptic_denom_and_wall_props (K : Type*) [Field K] [CharZero K]
    {E : EllipticCoreParam} (hlim : IsNondegLimit E) :
    0 < compactWeylDenom E ∧
      (∃ f : (Fin E.posRank → ℤ) → K, compactWeylAlt K E.posInt f ≠ 0) ∧
      (IsEllipticRegular E ↔ hcFormalDegree E ≠ 0) ∧
      ((Finset.univ.filter fun r : Fin E.posRank × Fin E.negRank =>
        E.posInt r.1 = E.negInt r.2).card ≤ wittIndex E.posRank E.negRank) := by
  rcases hlim with ⟨hpos, hneg, horient⟩
  have hprod_pos : ∀ {α : Type} (s : Finset α) (g : α → ℤ),
      (∀ x ∈ s, 0 < g x) → 0 < ∏ x ∈ s, g x := fun s g hg =>
    Finset.prod_induction g (fun v => 0 < v) (fun _ _ ha hb => mul_pos ha hb) zero_lt_one hg
  have hcpt : 0 < compactWeylDenom E := mul_pos
    (hprod_pos Finset.univ _ fun p _ => sub_pos.mpr (hpos p.2))
    (hprod_pos Finset.univ _ fun q _ => sub_pos.mpr (hneg q.2))
  refine ⟨hcpt, ?_, ?_, le_min ?_ ?_⟩
  · by_contra hall
    exact ((compactWeylAlt_eq_zero_iff K E.posInt).mp fun f =>
      not_ne_iff.mp (forall_not_of_not_exists hall f)) hpos.injective
  · unfold hcFormalDegree
    refine ⟨fun ⟨_, hreg⟩ => mul_ne_zero (ne_of_gt hcpt)
      (Finset.prod_ne_zero_iff.mpr fun r _ => sub_ne_zero.mpr (hreg r.1 r.2)), fun hne =>
      ⟨⟨hpos, hneg, horient⟩, fun i j hij => hne ?_⟩⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ (i, j)) (sub_eq_zero.mpr hij), mul_zero]
  · exact (Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _)
      fun r₁ hr₁ r₂ hr₂ hf => Prod.ext hf (hneg.injective (by
        rw [← (Finset.mem_filter.mp hr₁).2, ← (Finset.mem_filter.mp hr₂).2, hf]))).trans_eq
      (Fintype.card_fin E.posRank)
  · exact (Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _)
      fun r₁ hr₁ r₂ hr₂ hs => Prod.ext (hpos.injective (by
        rw [(Finset.mem_filter.mp hr₁).2, (Finset.mem_filter.mp hr₂).2, hs])) hs).trans_eq
      (Fintype.card_fin E.negRank)
end DiscreteAndLimits

section SplitWeylAndTempered
/-- Signed permutation `(σ, ε) ∈ (ℤ/2ℤ)^I ⋊ Perm(I)` modeling the real Weyl group `W(G, A_k)`. -/
structure SplitWeylElem (I : Type*) where
  /-- Coordinate permutation `σ ∈ Perm(I)`. -/
  perm : Equiv.Perm I
  /-- Coordinate sign-flip indicator `ε : I → ZMod 2` (`0 ↦ +1`, `1 ↦ -1`). -/
  flip : I → ZMod 2
/-- Extensionality for `SplitWeylElem`. -/
@[scoped ext]
theorem SplitWeylElem_ext {I : Type*} {w₁ w₂ : SplitWeylElem I}
    (hp : w₁.perm = w₂.perm) (hf : w₁.flip = w₂.flip) : w₁ = w₂ := by
  rcases w₁ with ⟨p₁, f₁⟩
  rcases w₂ with ⟨p₂, f₂⟩
  congr
private theorem zmod_two_cases : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
/-- Multiplicative sign `±1 : ℤ` attached to `s : ZMod 2`. -/
def zmodSign (s : ZMod 2) : ℤ := if s = 0 then 1 else -1
/-- Homomorphism and square-one identities of `zmodSign`. -/
theorem zmodSign_mul_props (s t : ZMod 2) :
    zmodSign 0 = 1 ∧ zmodSign 1 = -1 ∧ zmodSign (s + t) = zmodSign s * zmodSign t ∧
      zmodSign s * zmodSign s = 1 := by
  have hall : ∀ a b : ZMod 2, zmodSign (a + b) = zmodSign a * zmodSign b ∧
      zmodSign a * zmodSign a = 1 := by decide
  exact ⟨rfl, by decide, (hall s t).1, (hall s t).2⟩
/-- Hyperoctahedral semidirect-product `Group` structure on `SplitWeylElem I`. -/
scoped instance instGroupSplitWeyl {I : Type*} : Group (SplitWeylElem I) where
  one := ⟨1, fun _ => 0⟩
  mul w₁ w₂ := ⟨w₁.perm * w₂.perm, fun i => w₁.flip i + w₂.flip (w₁.perm.symm i)⟩
  inv w := ⟨w.perm⁻¹, fun i => -(w.flip (w.perm i))⟩
  mul_assoc a b c := SplitWeylElem_ext (mul_assoc a.perm b.perm c.perm) (funext fun i => by
    change (a.flip i + b.flip (a.perm.symm i)) + c.flip ((a.perm * b.perm).symm i) =
      a.flip i + (b.flip (a.perm.symm i) + c.flip (b.perm.symm (a.perm.symm i)))
    rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, add_assoc])
  one_mul a := SplitWeylElem_ext (one_mul a.perm) (funext fun i => zero_add (a.flip i))
  mul_one a := SplitWeylElem_ext (mul_one a.perm) (funext fun i => add_zero (a.flip i))
  inv_mul_cancel a := SplitWeylElem_ext (inv_mul_cancel a.perm) (funext fun i => by
    change -(a.flip (a.perm i)) + a.flip ((a.perm⁻¹).symm i) = 0
    rw [show (a.perm⁻¹).symm i = a.perm i from rfl, neg_add_cancel])
/-- Decidable equality on `SplitWeylElem I` over finite decidable index types. -/
scoped instance instDecSplitWeyl {I : Type*} [Fintype I] [DecidableEq I] :
    DecidableEq (SplitWeylElem I) := fun a b =>
  if hp : a.perm = b.perm then
    if hf : a.flip = b.flip then isTrue (SplitWeylElem_ext hp hf)
    else isFalse (fun h => hf (congrArg SplitWeylElem.flip h))
  else isFalse (fun h => hp (congrArg SplitWeylElem.perm h))
/-- Finite enumeration of `SplitWeylElem I` via `Equiv.Perm I × (I → ZMod 2)`. -/
scoped instance instFintypeSplitWeyl {I : Type*} [Fintype I] [DecidableEq I] :
    Fintype (SplitWeylElem I) :=
  Fintype.ofEquiv (Equiv.Perm I × (I → ZMod 2))
    ⟨fun p => ⟨p.1, p.2⟩, fun w => (w.perm, w.flip), fun _ => rfl, fun _ => rfl⟩
/-- Exact hyperoctahedral order `|W(G, A_k)| = 2^k · k!`. -/
theorem card_splitWeylElem (k : ℕ) :
    Fintype.card (SplitWeylElem (Fin k)) = 2 ^ k * Nat.factorial k := by
  rw [Fintype.card_congr ⟨fun (w : SplitWeylElem (Fin k)) => (w.perm, w.flip),
    fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_comm]
/-- Linear signed-permutation action of `SplitWeylElem I` on split dual vectors `ν : I → R`. -/
def splitWeylAct (R : Type*) [Ring R] {I : Type*} (w : SplitWeylElem I) (ν : I → R) : I → R :=
  fun i => (zmodSign (w.flip i) : R) * ν (w.perm.symm i)
/-- Group action law and Euclidean norm-square invariance of `splitWeylAct`. -/
theorem splitWeylAct_mul_and_normSq (R : Type*) [CommRing R] {I : Type*} [Fintype I]
    (w₁ w₂ : SplitWeylElem I) (ν : I → R) :
    splitWeylAct R (1 : SplitWeylElem I) ν = ν ∧
      splitWeylAct R (w₁ * w₂) ν = splitWeylAct R w₁ (splitWeylAct R w₂ ν) ∧
      (∑ i : I, (splitWeylAct R w₁ ν i) ^ 2) = ∑ i : I, (ν i) ^ 2 := by
  refine ⟨funext fun i => by change (zmodSign 0 : R) * ν i = ν i
                             simp [zmodSign], funext fun i => ?_, ?_⟩
  · change (zmodSign (w₁.flip i + w₂.flip (w₁.perm.symm i)) : R) * ν ((w₁.perm * w₂.perm).symm i) =
      (zmodSign (w₁.flip i) : R) * ((zmodSign (w₂.flip (w₁.perm.symm i)) : R) *
        ν (w₂.perm.symm (w₁.perm.symm i)))
    rw [(zmodSign_mul_props _ _).2.2.1, Int.cast_mul, mul_assoc]
    rfl
  · have hsq : ∀ i : I, (splitWeylAct R w₁ ν i) ^ 2 = (ν (w₁.perm.symm i)) ^ 2 := fun i => by
      unfold splitWeylAct
      rw [show ((zmodSign (w₁.flip i) : R) * ν (w₁.perm.symm i)) ^ 2 =
        ((zmodSign (w₁.flip i) * zmodSign (w₁.flip i) : ℤ) : R) * (ν (w₁.perm.symm i)) ^ 2 by
        push_cast
        ring, (zmodSign_mul_props (w₁.flip i) 0).2.2.2, Int.cast_one, one_mul]
    simp_rw [hsq]
    exact Equiv.sum_comp w₁.perm.symm fun j => (ν j) ^ 2
/-- Dominant closed `BC_k`-Weyl chamber predicate `ν_0 ≥ ν_1 ≥ ... ≥ ν_{k-1} ≥ 0`. -/
def IsSplitDominant {R : Type*} [CommRing R] [LinearOrder R] {k : ℕ} (ν : Fin k → R) : Prop :=
  Antitone ν ∧ ∀ i : Fin k, 0 ≤ ν i
private theorem antitone_fin_eq_of_perm {α : Type*} [LinearOrder α] {k : ℕ}
    {f g : Fin k → α} (hf : Antitone f) (hg : Antitone g)
    (σ : Equiv.Perm (Fin k)) (hfg : ∀ i : Fin k, f i = g (σ i)) : f = g := by
  have hperm : (List.ofFn f).Perm (List.ofFn g) :=
    (congrArg List.ofFn (funext hfg)) ▸ Equiv.Perm.ofFn_comp_perm σ g
  have hpf : (List.ofFn f).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr fun _ _ hij => hf (le_of_lt hij)
  have hpg : (List.ofFn g).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr fun _ _ hij => hg (le_of_lt hij)
  have hle_antisymm : Std.Antisymm (α := α) (· ≥ ·) := ⟨fun _ _ h₁ h₂ => le_antisymm h₂ h₁⟩
  exact List.ofFn_injective (hperm.eq_of_pairwise' hpf hpg)
/-- Existence and uniqueness of the dominant `W(G, A_k)`-chamber representative in `(Fin k → R)`. -/
theorem exists_unique_splitDominant {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (k : ℕ) (ν : Fin k → R) :
    ∃! μ : Fin k → R, (∃ w : SplitWeylElem (Fin k), splitWeylAct R w ν = μ) ∧
      IsSplitDominant μ := by
  let a : Fin k → R := fun i => |ν i|
  let τ : Equiv.Perm (Fin k) := Tuple.sort a * Fin.revPerm
  let μ₀ : Fin k → R := a ∘ τ
  have hanti : Antitone μ₀ := fun _ _ hij => Tuple.monotone_sort a (Fin.rev_le_rev.mpr hij)
  let w₀ : SplitWeylElem (Fin k) := ⟨τ⁻¹, fun i => if 0 ≤ ν (τ i) then 0 else 1⟩
  have hw₀ : splitWeylAct R w₀ ν = μ₀ := funext fun i => by
    simp only [splitWeylAct, w₀, μ₀, a, Function.comp_apply, show (τ⁻¹).symm i = τ i from rfl]
    by_cases h0 : 0 ≤ ν (τ i)
    · simp [h0, zmodSign, abs_of_nonneg h0]
    · simp [h0, zmodSign, abs_of_neg (lt_of_not_ge h0), show (1 : ZMod 2) ≠ 0 by decide]
  refine ⟨μ₀, ⟨⟨w₀, hw₀⟩, ⟨hanti, fun i => abs_nonneg (ν (τ i))⟩⟩, ?_⟩
  rintro μ₁ ⟨⟨w₁, rfl⟩, ⟨hanti₁, hnn₁⟩⟩
  refine antitone_fin_eq_of_perm hanti₁ hanti (w₁.perm.symm.trans τ.symm) fun i => ?_
  rw [← abs_of_nonneg (hnn₁ i), splitWeylAct, abs_mul]
  rcases zmod_two_cases (w₁.flip i) with hfl | hfl
  · simp [hfl, zmodSign, μ₀, a]
  · simp [hfl, zmodSign, show (1 : ZMod 2) ≠ 0 by decide, μ₀, a]
/-- Radial Harish-Chandra Casimir polynomial `C(cptNormSq) - X^2` in `Polynomial K`. -/
noncomputable def radialCasimirPoly (K : Type*) [CommRing K] (cptNormSq : K) : Polynomial K :=
  Polynomial.C cptNormSq - Polynomial.X ^ 2
/-- Multi-rank Casimir eigenvalue `∑_j λ_j^2 - ∑_a ν_a^2` over `[CommRing K]`. -/
def infCasimirVal (K : Type*) [CommRing K] {d k : ℕ}
    (lam : Fin d → K) (nu : Fin k → K) : K :=
  (∑ j : Fin d, (lam j) ^ 2) - (∑ a : Fin k, (nu a) ^ 2)
/-- `W(G, A_k)`-invariance and `radialCasimirPoly` evaluation of `infCasimirVal`. -/
theorem infCasimirVal_weyl_and_poly (K : Type*) [CommRing K] {d k : ℕ}
    (lam : Fin d → K) (nu : Fin k → K) (w : SplitWeylElem (Fin k)) (r : K) :
    infCasimirVal K lam (splitWeylAct K w nu) = infCasimirVal K lam nu ∧
      (radialCasimirPoly K (∑ j : Fin d, (lam j) ^ 2)).eval r =
        (∑ j : Fin d, (lam j) ^ 2) - r ^ 2 :=
  ⟨congrArg (fun s => (∑ j : Fin d, (lam j) ^ 2) - s) (splitWeylAct_mul_and_normSq K w 1 nu).2.2,
   by rw [radialCasimirPoly, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]⟩
/-- Regular `W(G, A_k)` Weyl-chamber intertwining operator on `SplitWeylElem (Fin k) → ℂ`. -/
def induceWeylOp {k : ℕ} (w : SplitWeylElem (Fin k)) :
    Module.End ℂ (SplitWeylElem (Fin k) → ℂ) where
  toFun f u := f (w⁻¹ * u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Hermitian inner product `∑_{u ∈ W(G, A_k)} star(f u) * g u` on induced Weyl sections. -/
def sectionInner {k : ℕ} (f g : SplitWeylElem (Fin k) → ℂ) : ℂ :=
  ∑ u : SplitWeylElem (Fin k), star (f u) * g u
/-- Normalized Casselman leading matrix-coefficient exponent `⟨u • γ, H⟩` on `a_k`. -/
def casselmanExp {k : ℕ} (gamma : Fin k → ℝ) (u : SplitWeylElem (Fin k)) (H : Fin k → ℝ) : ℝ :=
  ∑ a : Fin k, splitWeylAct ℝ u gamma a * H a
/-- Homomorphism and unitary `sectionInner` isometry of `induceWeylOp`. -/
theorem induceWeylOp_unitary {k : ℕ} (w₁ w₂ : SplitWeylElem (Fin k))
    (f g : SplitWeylElem (Fin k) → ℂ) :
    induceWeylOp (1 : SplitWeylElem (Fin k)) = LinearMap.id ∧
      induceWeylOp (w₁ * w₂) = induceWeylOp w₁ * induceWeylOp w₂ ∧
      sectionInner (induceWeylOp w₁ f) (induceWeylOp w₁ g) = sectionInner f g :=
  ⟨LinearMap.ext fun h => funext fun u => by simp [induceWeylOp],
   LinearMap.ext fun h => funext fun u => by simp [induceWeylOp, mul_inv_rev, mul_assoc],
   Equiv.sum_comp (Equiv.mulLeft w₁⁻¹) fun u => star (f u) * g u⟩
/-- **Langlands-Casselman Temperedness Criterion**: `gamma = 0` iff bounded normalized
matrix-coefficient growth `casselmanExp gamma u H ≤ 0` across all Weyl chambers on `a_k^+`. -/
theorem casselman_tempered_iff {k : ℕ} (gamma : Fin k → ℝ) :
    gamma = 0 ↔ ∀ (u : SplitWeylElem (Fin k)) (H : Fin k → ℝ),
      (∀ a : Fin k, 0 ≤ H a) → casselmanExp gamma u H ≤ 0 := by
  have h_eb : ∀ (g : Fin k → ℝ) (b : Fin k), (∑ a : Fin k, g a * (if a = b then 1 else 0)) = g b :=
    fun g b => by
      rw [Finset.sum_eq_single b (fun _ _ hab => by simp [hab])
        (fun h => absurd (Finset.mem_univ b) h)]
      simp
  refine ⟨fun h u H _ => by subst h
                            simp [casselmanExp, splitWeylAct], fun hbound => ?_⟩
  ext b
  change gamma b = 0
  let Hb : Fin k → ℝ := fun a => if a = b then 1 else 0
  have hHb : ∀ a : Fin k, 0 ≤ Hb a := fun a => by
    by_cases h : a = b
    · simp [Hb, h]
    · simp [Hb, h]
  have hpos := hbound 1 Hb hHb
  have hneg := hbound ⟨1, fun _ => 1⟩ Hb hHb
  rw [casselmanExp, h_eb _ b, (splitWeylAct_mul_and_normSq ℝ 1 1 gamma).1] at hpos
  rw [casselmanExp, h_eb _ b, show splitWeylAct ℝ ⟨1, fun _ => 1⟩ gamma b = -gamma b by
    change (zmodSign 1 : ℝ) * gamma b = -gamma b
    simp [zmodSign, show (1 : ZMod 2) ≠ 0 by decide]] at hneg
  linarith
end SplitWeylAndTempered

section BasicClassification
/-- Cayley-Cartan basic parabolic induction parameter for `U(p, q)` at cusp rank `k`. -/
structure CuspidalBasicParam where
  /-- Positive signature `p`. -/
  posRank : ℕ
  /-- Negative signature `q`. -/
  negRank : ℕ
  /-- Cuspidal split-torus rank `k = dim_ℝ a_k`. -/
  cuspRank : ℕ
  /-- Positive-block complexified Cartan eigenvalues on `Fin posRank`. -/
  posSpec : Fin posRank → ℂ
  /-- Negative-block complexified Cartan eigenvalues on `Fin negRank`. -/
  negSpec : Fin negRank → ℂ
/-- Extensionality for `CuspidalBasicParam`. -/
@[scoped ext]
theorem CuspidalBasicParam_ext {B₁ B₂ : CuspidalBasicParam}
    (hp : B₁.posRank = B₂.posRank) (hq : B₁.negRank = B₂.negRank)
    (hk : B₁.cuspRank = B₂.cuspRank) (hpos : HEq B₁.posSpec B₂.posSpec)
    (hneg : HEq B₁.negSpec B₂.negSpec) : B₁ = B₂ := by
  rcases B₁ with ⟨p₁, q₁, k₁, s₁, t₁⟩
  rcases B₂ with ⟨p₂, q₂, k₂, s₂, t₂⟩
  dsimp only at hp hq hk hpos hneg
  subst hp hq hk
  simp_all
/-- Real split-torus growth projection `(Re(z^+_a) - Re(z^-_a)) / 2` on `Fin B.cuspRank`. -/
noncomputable def splitRealPart (B : CuspidalBasicParam)
    (hk : B.cuspRank ≤ wittIndex B.posRank B.negRank) (a : Fin B.cuspRank) : ℝ :=
  ((B.posSpec ⟨a.1, lt_of_lt_of_le a.2 (le_trans hk (Nat.min_le_left _ _))⟩).re -
    (B.negSpec ⟨a.1, lt_of_lt_of_le a.2 (le_trans hk (Nat.min_le_right _ _))⟩).re) * ⅟(2 : ℝ)
/-- Continuous imaginary split-torus projection `Im(z^+_a)` on `Fin B.cuspRank`. -/
def splitImagPart (B : CuspidalBasicParam)
    (hk : B.cuspRank ≤ wittIndex B.posRank B.negRank) (a : Fin B.cuspRank) : ℝ :=
  (B.posSpec ⟨a.1, lt_of_lt_of_le a.2 (le_trans hk (Nat.min_le_left _ _))⟩).im
/-- Tempered conjugate-pair and Knapp-Zuckerman parity condition on the `k` split Cayley slots. -/
def IsSplitConjugate (B : CuspidalBasicParam) : Prop :=
  B.cuspRank ≤ wittIndex B.posRank B.negRank ∧
    (∀ (i : Fin B.posRank) (j : Fin B.negRank),
      i.1 = j.1 → i.1 < B.cuspRank → B.negSpec j = star (B.posSpec i)) ∧
    ∀ (i : Fin B.posRank), i.1 < B.cuspRank →
      ((B.posSpec i).im ≠ 0 ∧ ∃ m : ℤ, 2 * (B.posSpec i).re = (m : ℝ)) ∨
        ((B.posSpec i).im = 0 ∧
          ∃ m : ℤ, (B.posSpec i).re = (m : ℝ) + ((B.posRank : ℝ) + (B.negRank : ℝ)) * ⅟(2 : ℝ))
/-- Nondegenerate limit-of-discrete-series core condition on the `U(p - k, q - k)` slots `≥ k`. -/
def IsCoreNondeg (B : CuspidalBasicParam) : Prop :=
  (∀ i : Fin B.posRank, B.cuspRank ≤ i.1 → (B.posSpec i).im = 0 ∧
      ∃ a : ℤ, (B.posSpec i).re = (a : ℝ) + halfRhoSpan ℝ B.posRank B.negRank) ∧
    (∀ j : Fin B.negRank, B.cuspRank ≤ j.1 → (B.negSpec j).im = 0 ∧
      ∃ b : ℤ, (B.negSpec j).re = (b : ℝ) + halfRhoSpan ℝ B.posRank B.negRank) ∧
    (∀ i₁ i₂ : Fin B.posRank, B.cuspRank ≤ i₁.1 → i₁.1 < i₂.1 →
      (B.posSpec i₂).re < (B.posSpec i₁).re) ∧
    ∀ j₁ j₂ : Fin B.negRank, B.cuspRank ≤ j₁.1 → j₁.1 < j₂.1 →
      (B.negSpec j₂).re < (B.negSpec j₁).re
/-- Full Knapp-Zuckerman basic tempered datum predicate on `U(p, q)`. -/
def IsBasicParam (B : CuspidalBasicParam) : Prop := IsSplitConjugate B ∧ IsCoreNondeg B
/-- Every `IsSplitConjugate` basic parameter has `splitRealPart = 0` and Casselman bound `≤ 0`. -/
theorem splitRealPart_zero_of_conjugate {B : CuspidalBasicParam} (h : IsSplitConjugate B) :
    splitRealPart B h.1 = 0 ∧ ∀ (u : SplitWeylElem (Fin B.cuspRank)) (H : Fin B.cuspRank → ℝ),
      (∀ a : Fin B.cuspRank, 0 ≤ H a) → casselmanExp (splitRealPart B h.1) u H ≤ 0 := by
  have hk : B.cuspRank ≤ wittIndex B.posRank B.negRank := h.1
  have hzero : splitRealPart B hk = 0 := funext fun a => by
    let i₀ : Fin B.posRank := ⟨a.1, lt_of_lt_of_le a.2 (le_trans hk (Nat.min_le_left _ _))⟩
    let j₀ : Fin B.negRank := ⟨a.1, lt_of_lt_of_le a.2 (le_trans hk (Nat.min_le_right _ _))⟩
    change ((B.posSpec i₀).re - (B.negSpec j₀).re) * ⅟(2 : ℝ) = 0
    rw [h.2.1 i₀ j₀ rfl a.2, Complex.star_def, Complex.conj_re, sub_self, zero_mul]
  exact ⟨hzero, (casselman_tempered_iff (splitRealPart B hk)).mp hzero⟩
/-- Canonical `k = 0` embedding of an `EllipticCoreParam` as a `CuspidalBasicParam`. -/
noncomputable def ellipticToBasic (E : EllipticCoreParam) : CuspidalBasicParam :=
  { posRank := E.posRank, negRank := E.negRank, cuspRank := 0,
    posSpec := fun i => (ellipticPosShift ℝ E i : ℂ),
    negSpec := fun j => (ellipticNegShift ℝ E j : ℂ) }
/-- Compatibility between `ellipticToBasic`, `IsNondegLimit`, and `IsBasicParam`. -/
theorem ellipticToBasic_isBasic_iff (E : EllipticCoreParam) :
    (IsNondegLimit E → IsBasicParam (ellipticToBasic E)) ∧
      (IsBasicParam (ellipticToBasic E) ↔ StrictAnti E.posInt ∧ StrictAnti E.negInt) := by
  have hiff : IsBasicParam (ellipticToBasic E) ↔ StrictAnti E.posInt ∧ StrictAnti E.negInt := by
    unfold IsBasicParam IsSplitConjugate IsCoreNondeg ellipticToBasic
    dsimp only
    refine ⟨fun ⟨_, _, _, hp, hq⟩ =>
      ⟨fun i₁ i₂ hij => by simpa [ellipticPosShift] using hp i₁ i₂ (Nat.zero_le _) hij,
       fun j₁ j₂ hjj => by simpa [ellipticNegShift] using hq j₁ j₂ (Nat.zero_le _) hjj⟩,
      fun ⟨hp, hq⟩ => ⟨⟨Nat.zero_le _, fun _ _ _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ hi => absurd hi (Nat.not_lt_zero _)⟩,
        fun i _ => ⟨Complex.ofReal_im _, E.posInt i, by simp [ellipticPosShift]⟩,
        fun j _ => ⟨Complex.ofReal_im _, E.negInt j, by simp [ellipticNegShift]⟩,
        fun _ _ _ hij => by simpa [ellipticPosShift] using hp hij,
        fun _ _ _ hjj => by simpa [ellipticNegShift] using hq hjj⟩⟩
  exact ⟨fun ⟨hp, hq, _⟩ => hiff.mpr ⟨hp, hq⟩, hiff⟩
/-- Harish-Chandra infinitesimal characteristic polynomial in `Polynomial ℂ`. -/
noncomputable def hcCharPoly (B : CuspidalBasicParam) : Polynomial ℂ :=
  (∏ i : Fin B.posRank, (Polynomial.X - Polynomial.C (B.posSpec i))) *
    (∏ j : Fin B.negRank, (Polynomial.X - Polynomial.C (B.negSpec j)))
/-- Infinitesimal quadratic Casimir eigenvalue `∑ (z^+_i)^2 + ∑ (z^-_j)^2` in `ℂ`. -/
def basicCasimir (B : CuspidalBasicParam) : ℂ :=
  (∑ i : Fin B.posRank, (B.posSpec i) ^ 2) + (∑ j : Fin B.negRank, (B.negSpec j) ^ 2)
/-- Intrinsic elliptic-eigenvalue predicate `Im(z) = 0 ∧ Re(z) - ρ_{p,q} ∈ ℤ`. -/
def IsEllipticEigen (p q : ℕ) (z : ℂ) : Prop :=
  z.im = 0 ∧ ∃ m : ℤ, z.re = (m : ℝ) + halfRhoSpan ℝ p q
/-- Multiplicity of non-elliptic (Cayley split) roots of a polynomial `P ∈ Polynomial ℂ`. -/
noncomputable def splitRootMult (p q : ℕ) (P : Polynomial ℂ) : ℕ := by
  classical
  exact (P.roots.filter fun z => ¬ IsEllipticEigen p q z).card
private theorem fin_split_prod {M : Type*} [CommMonoid M] {n k : ℕ} (hk : k ≤ n) (f : Fin n → M) :
    (∏ i : Fin n, f i) = (∏ a : Fin k, f ⟨a.1, lt_of_lt_of_le a.2 hk⟩) *
      (∏ c : Fin (n - k), f ⟨k + c.1, by omega⟩) := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    { toFun := fun x => Sum.casesOn x (fun a => ⟨a.1, lt_of_lt_of_le a.2 hk⟩)
        (fun c => ⟨k + c.1, by omega⟩)
      invFun := fun i => if hi : i.1 < k then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨i.1 - k, by omega⟩
      left_inv := fun x => by
        rcases x with a | c
        · simp [a.2]
        · simp [show ¬ k + c.1 < k by omega]
      right_inv := fun i => by
        by_cases hi : i.1 < k
        · simp [hi]
        · simpa [hi] using Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hi)) }
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  rfl
/-- Monicity, degree, root multiset, and power-sum `basicCasimir` identity of `hcCharPoly`. -/
theorem hcCharPoly_roots_and_casimir (B : CuspidalBasicParam) :
    (hcCharPoly B).Monic ∧ (hcCharPoly B).natDegree = B.posRank + B.negRank ∧
      (hcCharPoly B).roots = Finset.univ.val.map B.posSpec + Finset.univ.val.map B.negSpec ∧
      basicCasimir B = ((hcCharPoly B).roots.map (fun z : ℂ => z ^ 2)).sum := by
  have hlin : ∀ {n : ℕ} (f : Fin n → ℂ),
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (f i))).Monic ∧
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f :=
    fun f => by
      have hm := Polynomial.monic_prod_of_monic Finset.univ
        (fun i => Polynomial.X - Polynomial.C (f i)) fun i _ => Polynomial.monic_X_sub_C (f i)
      exact ⟨hm, (Polynomial.roots_prod _ Finset.univ hm.ne_zero).trans
        (by simp [Polynomial.roots_X_sub_C])⟩
  rcases hlin B.posSpec with ⟨hm₁, hr₁⟩
  rcases hlin B.negSpec with ⟨hm₂, hr₂⟩
  have hroots : (hcCharPoly B).roots =
      Finset.univ.val.map B.posSpec + Finset.univ.val.map B.negSpec := by
    unfold hcCharPoly
    rw [Polynomial.roots_mul ((hm₁.mul hm₂).ne_zero), hr₁, hr₂]
  refine ⟨hm₁.mul hm₂, ?_, hroots, ?_⟩
  · unfold hcCharPoly
    rw [Polynomial.natDegree_mul hm₁.ne_zero hm₂.ne_zero,
      Polynomial.natDegree_prod_of_monic Finset.univ
        (fun i => Polynomial.X - Polynomial.C (B.posSpec i))
        (fun i _ => Polynomial.monic_X_sub_C (B.posSpec i)),
      Polynomial.natDegree_prod_of_monic Finset.univ
        (fun j => Polynomial.X - Polynomial.C (B.negSpec j))
        (fun j _ => Polynomial.monic_X_sub_C (B.negSpec j))]
    simp
  · rw [hroots, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map]
    rfl
private theorem not_isEllipticEigen_of_cotangent {p q : ℕ} {z : ℂ}
    (hm : ∃ m : ℤ, z.re = (m : ℝ) + ((p : ℝ) + (q : ℝ)) * ⅟(2 : ℝ)) : ¬ IsEllipticEigen p q z := by
  rcases hm with ⟨m, hre⟩
  rintro ⟨_, n, hn⟩
  unfold halfRhoSpan at hn
  rw [invOf_eq_inv] at hre hn
  have hint : 2 * (m - n) = -1 := Int.cast_injective (show ((2 * (m - n) : ℤ) : ℝ) = (-1 : ℤ) by
    push_cast
    linarith)
  omega
/-- Exact split-root multiplicity `splitRootMult p q (hcCharPoly B) = 2 * B.cuspRank`. -/
theorem splitRootMult_hcCharPoly {B : CuspidalBasicParam} (hB : IsBasicParam B) :
    splitRootMult B.posRank B.negRank (hcCharPoly B) = 2 * B.cuspRank := by
  classical
  rcases hB with ⟨⟨hk, hconj, hpar⟩, hcore_p, hcore_q, _, _⟩
  have hkp : B.cuspRank ≤ B.posRank := le_trans hk (Nat.min_le_left _ _)
  have hkq : B.cuspRank ≤ B.negRank := le_trans hk (Nat.min_le_right _ _)
  have hpos_iff : ∀ i : Fin B.posRank,
      ¬ IsEllipticEigen B.posRank B.negRank (B.posSpec i) ↔ i.1 < B.cuspRank := fun i =>
    ⟨fun hnot => by by_contra hge
                    exact hnot (hcore_p i (Nat.le_of_not_lt hge)),
     fun hlt => (hpar i hlt).elim (fun ⟨him, _⟩ he => him he.1)
       (fun ⟨_, hm⟩ => not_isEllipticEigen_of_cotangent hm)⟩
  have hneg_iff : ∀ j : Fin B.negRank,
      ¬ IsEllipticEigen B.posRank B.negRank (B.negSpec j) ↔ j.1 < B.cuspRank := fun j => by
    refine ⟨fun hnot => by by_contra hge
                           exact hnot (hcore_q j (Nat.le_of_not_lt hge)), fun hlt => ?_⟩
    let i₀ : Fin B.posRank := ⟨j.1, lt_of_lt_of_le hlt hkp⟩
    rw [hconj i₀ j rfl hlt]
    exact (hpar i₀ hlt).elim
      (fun ⟨him, _⟩ he => him (neg_eq_zero.mp ((Complex.conj_im _).symm.trans he.1)))
      (fun ⟨_, m, hm_eq⟩ => not_isEllipticEigen_of_cotangent ⟨m, (Complex.conj_re _).trans hm_eq⟩)
  have hcard_fn : ∀ {n : ℕ} (g : Fin n → ℂ),
      (∀ x : Fin n, ¬ IsEllipticEigen B.posRank B.negRank (g x) ↔ x.1 < B.cuspRank) →
      B.cuspRank ≤ n →
      ((Finset.univ.val.map g).filter fun z => ¬ IsEllipticEigen B.posRank B.negRank z).card =
        B.cuspRank := fun {n} g hg hkn => by
    rw [Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter fun x : Fin n =>
      ¬ IsEllipticEigen B.posRank B.negRank (g x)).card = B.cuspRank
    rw [show (Finset.univ.filter fun x : Fin n => ¬ IsEllipticEigen B.posRank B.negRank (g x)) =
      Finset.univ.filter (fun x : Fin n => x.1 < B.cuspRank) from
      Finset.ext fun x => by simp [hg x]]
    exact (Finset.card_bij (fun x hx => (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : Fin B.cuspRank))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun a _ => ⟨⟨a.1, lt_of_lt_of_le a.2 hkn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)).trans (Fintype.card_fin _)
  change ((hcCharPoly B).roots.filter fun z => ¬ IsEllipticEigen B.posRank B.negRank z).card = _
  rw [(hcCharPoly_roots_and_casimir B).2.2.1, Multiset.filter_add, Multiset.card_add,
    hcard_fn B.posSpec hpos_iff hkp, hcard_fn B.negSpec hneg_iff hkq, two_mul]
/-- **Knapp-Zuckerman Cusp-Rank Disjointness**: matching `hcCharPoly` forces equal `cuspRank`. -/
theorem knappZuckerman_cuspRank_unique {B₁ B₂ : CuspidalBasicParam}
    (h₁ : IsBasicParam B₁) (h₂ : IsBasicParam B₂)
    (hp : B₁.posRank = B₂.posRank) (hq : B₁.negRank = B₂.negRank) :
    (hcCharPoly B₁ = hcCharPoly B₂ → B₁.cuspRank = B₂.cuspRank) ∧
      (B₁.cuspRank ≠ B₂.cuspRank → hcCharPoly B₁ ≠ hcCharPoly B₂) := by
  have hmain : hcCharPoly B₁ = hcCharPoly B₂ → B₁.cuspRank = B₂.cuspRank := fun hpoly => by
    have hm₁ := splitRootMult_hcCharPoly h₁
    have hm₂ := splitRootMult_hcCharPoly h₂
    rw [hp, hq, hpoly, hm₂] at hm₁
    omega
  exact ⟨hmain, fun hne hpoly => hne (hmain hpoly)⟩
/-- `ZMod 2`-indexed complex conjugation action `0 ↦ z`, `1 ↦ star z`. -/
def zmodConj (s : ZMod 2) (z : ℂ) : ℂ := if s = 0 then z else star z
private theorem zmodConj_props (s t : ZMod 2) (z : ℂ) :
    zmodConj 0 z = z ∧ zmodConj (s + t) z = zmodConj s (zmodConj t z) ∧
      (zmodConj s z).re = z.re ∧ (zmodConj s z).im = (zmodSign s : ℝ) * z.im := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod_two_cases s with rfl | rfl
  · simp [zmodConj, zmodSign]
  · rcases zmod_two_cases t with rfl | rfl
    · simp [zmodConj, zmodSign, h10]
    · simp [zmodConj, zmodSign, h10, h11]
/-- Split-slot signed-permutation and conjugation action on a Cartan vector `Fin n → ℂ`. -/
def weylActVec {n k : ℕ} (hkn : k ≤ n) (w : SplitWeylElem (Fin k))
    (spec : Fin n → ℂ) (i : Fin n) : ℂ :=
  if hi : i.1 < k then
    let a' := w.perm.symm ⟨i.1, hi⟩
    zmodConj (w.flip ⟨i.1, hi⟩) (spec ⟨a'.1, lt_of_lt_of_le a'.2 hkn⟩)
  else spec i
private theorem weylActVec_lt {n k : ℕ} (hkn : k ≤ n) (w : SplitWeylElem (Fin k))
    (spec : Fin n → ℂ) (i : Fin n) (hi : i.1 < k) :
    weylActVec hkn w spec i = zmodConj (w.flip ⟨i.1, hi⟩)
      (spec ⟨(w.perm.symm ⟨i.1, hi⟩).1, lt_of_lt_of_le (w.perm.symm ⟨i.1, hi⟩).2 hkn⟩) := by
  simp [weylActVec, hi]
private theorem weylActVec_ge {n k : ℕ} (hkn : k ≤ n) (w : SplitWeylElem (Fin k))
    (spec : Fin n → ℂ) (i : Fin n) (hi : k ≤ i.1) : weylActVec hkn w spec i = spec i := by
  simp [weylActVec, not_lt.mpr hi]
private theorem weylActVec_comp {n k : ℕ} (hkn : k ≤ n)
    (w₁ w₂ : SplitWeylElem (Fin k)) (spec : Fin n → ℂ) :
    weylActVec hkn w₁ (weylActVec hkn w₂ spec) = weylActVec hkn (w₁ * w₂) spec := funext fun i => by
  by_cases hi : i.1 < k
  · rw [weylActVec_lt hkn w₁ _ i hi, weylActVec_lt hkn w₂ spec _ (w₁.perm.symm ⟨i.1, hi⟩).2,
      weylActVec_lt hkn (w₁ * w₂) spec i hi]
    exact ((zmodConj_props (w₁.flip ⟨i.1, hi⟩) (w₂.flip (w₁.perm.symm ⟨i.1, hi⟩)) _).2.1).symm
  · rw [weylActVec_ge hkn w₁ _ i (Nat.le_of_not_lt hi),
      weylActVec_ge hkn w₂ spec i (Nat.le_of_not_lt hi),
      weylActVec_ge hkn (w₁ * w₂) spec i (Nat.le_of_not_lt hi)]
private theorem weylActVec_one {n k : ℕ} (hkn : k ≤ n) (spec : Fin n → ℂ) :
    weylActVec hkn 1 spec = spec := funext fun i => by
  by_cases hi : i.1 < k
  · exact (weylActVec_lt hkn 1 spec i hi).trans (zmodConj_props 0 0 _).1
  · exact weylActVec_ge hkn 1 spec i (Nat.le_of_not_lt hi)
/-- Real Weyl group `W(G, A_k)` action on `CuspidalBasicParam` permuting and conjugating the
`k` split Cayley slots while fixing the `U(p - k, q - k)` elliptic core. -/
def basicWeylAct (B : CuspidalBasicParam) (hk : B.cuspRank ≤ wittIndex B.posRank B.negRank)
    (w : SplitWeylElem (Fin B.cuspRank)) : CuspidalBasicParam :=
  { posRank := B.posRank, negRank := B.negRank, cuspRank := B.cuspRank,
    posSpec := weylActVec (le_trans hk (Nat.min_le_left _ _)) w B.posSpec,
    negSpec := weylActVec (le_trans hk (Nat.min_le_right _ _)) w B.negSpec }
/-- Composition, identity, `hcCharPoly` / `basicCasimir` invariance, and `IsBasicParam`
preservation under `basicWeylAct`. -/
theorem basicWeylAct_invariants (B : CuspidalBasicParam)
    (hk : B.cuspRank ≤ wittIndex B.posRank B.negRank) (w₁ w₂ : SplitWeylElem (Fin B.cuspRank)) :
    basicWeylAct (basicWeylAct B hk w₂) hk w₁ = basicWeylAct B hk (w₁ * w₂) ∧
      basicWeylAct B hk 1 = B ∧
      (IsSplitConjugate B → hcCharPoly (basicWeylAct B hk w₁) = hcCharPoly B ∧
        basicCasimir (basicWeylAct B hk w₁) = basicCasimir B ∧
        splitImagPart (basicWeylAct B hk w₁) hk = splitWeylAct ℝ w₁ (splitImagPart B hk)) ∧
      (IsBasicParam B → IsBasicParam (basicWeylAct B hk w₁)) := by
  have hkp : B.cuspRank ≤ B.posRank := le_trans hk (Nat.min_le_left _ _)
  have hkq : B.cuspRank ≤ B.negRank := le_trans hk (Nat.min_le_right _ _)
  let embP (a : Fin B.cuspRank) : Fin B.posRank := ⟨a.1, lt_of_lt_of_le a.2 hkp⟩
  let embQ (a : Fin B.cuspRank) : Fin B.negRank := ⟨a.1, lt_of_lt_of_le a.2 hkq⟩
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  refine ⟨CuspidalBasicParam_ext rfl rfl rfl (heq_of_eq (weylActVec_comp hkp w₁ w₂ B.posSpec))
      (heq_of_eq (weylActVec_comp hkq w₁ w₂ B.negSpec)),
    CuspidalBasicParam_ext rfl rfl rfl (heq_of_eq (weylActVec_one hkp B.posSpec))
      (heq_of_eq (weylActVec_one hkq B.negSpec)),
    fun ⟨_, hconj, _⟩ => ?_, fun ⟨⟨_, hconj, hpar⟩, hcp, hcq, hap, haq⟩ => ?_⟩
  · let linC : ℂ → Polynomial ℂ := fun z => Polynomial.X - Polynomial.C z
    have htail : ∀ {n : ℕ} (hkn : B.cuspRank ≤ n) (sp : Fin n → ℂ),
        (∏ c : Fin (n - B.cuspRank), linC (weylActVec hkn w₁ sp ⟨B.cuspRank + c.1, by omega⟩)) =
          ∏ c : Fin (n - B.cuspRank), linC (sp ⟨B.cuspRank + c.1, by omega⟩) :=
      fun hkn sp => Finset.prod_congr rfl fun c _ => by
        rw [weylActVec_ge hkn w₁ sp _ (Nat.le_add_right _ _)]
    have hpoly : hcCharPoly (basicWeylAct B hk w₁) = hcCharPoly B := by
      change (∏ i, linC (weylActVec hkp w₁ B.posSpec i)) *
          (∏ j, linC (weylActVec hkq w₁ B.negSpec j)) =
        (∏ i, linC (B.posSpec i)) * (∏ j, linC (B.negSpec j))
      rw [fin_split_prod hkp, fin_split_prod hkq, fin_split_prod hkp, fin_split_prod hkq,
        htail hkp B.posSpec, htail hkq B.negSpec, mul_mul_mul_comm,
        mul_mul_mul_comm (∏ a : Fin B.cuspRank, linC (B.posSpec (embP a)))]
      congr 1
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      let f_pair : Fin B.cuspRank → Polynomial ℂ :=
        fun b => linC (B.posSpec (embP b)) * linC (B.negSpec (embQ b))
      have hterm : ∀ a : Fin B.cuspRank, linC (weylActVec hkp w₁ B.posSpec (embP a)) *
          linC (weylActVec hkq w₁ B.negSpec (embQ a)) = f_pair (w₁.perm.symm a) := fun a => by
        rw [weylActVec_lt hkp w₁ B.posSpec _ a.2, weylActVec_lt hkq w₁ B.negSpec _ a.2]
        dsimp only [embP, embQ, f_pair, linC]
        simp only [Fin.eta]
        rcases zmod_two_cases (w₁.flip a) with hfl | hfl
        · simp [hfl, zmodConj]
        · simp only [hfl, zmodConj, h10, ↓reduceIte]
          rw [hconj (embP (w₁.perm.symm a)) (embQ (w₁.perm.symm a)) rfl
            (w₁.perm.symm a).2, star_star]
          dsimp only [embP]
          ring
      exact (Finset.prod_congr rfl fun a _ => hterm a).trans (Equiv.prod_comp w₁.perm.symm f_pair)
    refine ⟨hpoly, by rw [(hcCharPoly_roots_and_casimir _).2.2.2,
      (hcCharPoly_roots_and_casimir B).2.2.2, hpoly], funext fun a => ?_⟩
    change (weylActVec hkp w₁ B.posSpec (embP a)).im = _
    rw [weylActVec_lt hkp w₁ B.posSpec _ a.2]
    exact (zmodConj_props (w₁.flip a) 0 _).2.2.2
  · unfold IsBasicParam IsSplitConjugate IsCoreNondeg basicWeylAct
    dsimp only
    refine ⟨⟨hk, fun i j hij hlt => ?_, fun i hlt => ?_⟩,
      fun i hge => weylActVec_ge hkp w₁ B.posSpec i hge ▸ hcp i hge,
      fun j hge => weylActVec_ge hkq w₁ B.negSpec j hge ▸ hcq j hge,
      fun i₁ i₂ hge hij => by
        rw [weylActVec_ge hkp w₁ _ i₁ hge, weylActVec_ge hkp w₁ _ i₂ (le_trans hge (le_of_lt hij))]
        exact hap i₁ i₂ hge hij,
      fun j₁ j₂ hge hjj => by
        rw [weylActVec_ge hkq w₁ _ j₁ hge, weylActVec_ge hkq w₁ _ j₂ (le_trans hge (le_of_lt hjj))]
        exact haq j₁ j₂ hge hjj⟩
    · have hjlt : j.1 < B.cuspRank := hij ▸ hlt
      rw [weylActVec_lt hkq w₁ B.negSpec j hjlt, weylActVec_lt hkp w₁ B.posSpec i hlt,
        show (⟨j.1, hjlt⟩ : Fin B.cuspRank) = ⟨i.1, hlt⟩ from Fin.ext hij.symm,
        hconj (embP (w₁.perm.symm ⟨i.1, hlt⟩)) (embQ (w₁.perm.symm ⟨i.1, hlt⟩)) rfl
          (w₁.perm.symm ⟨i.1, hlt⟩).2]
      dsimp only [embP]
      rcases zmod_two_cases (w₁.flip ⟨i.1, hlt⟩) with hfl | hfl
      · simp [hfl, zmodConj]
      · simp [hfl, zmodConj, h10]
    · rw [weylActVec_lt hkp w₁ B.posSpec i hlt]
      let b := w₁.perm.symm ⟨i.1, hlt⟩
      let s := w₁.flip ⟨i.1, hlt⟩
      rcases zmodConj_props s 0 (B.posSpec (embP b)) with ⟨_, _, hre, him⟩
      rcases hpar (embP b) b.2 with ⟨hb_im, hb_m⟩ | ⟨hb_im, hb_m⟩
      · refine Or.inl ⟨him ▸ mul_ne_zero (by
          rcases zmod_two_cases s with hfl | hfl
          · norm_num [hfl, zmodSign]
          · norm_num [hfl, zmodSign, h10]) hb_im, hre.symm ▸ hb_m⟩
      · exact Or.inr ⟨by rw [him, hb_im, mul_zero], hre.symm ▸ hb_m⟩
/-- `W(G, A_k)`-orbit equivalence relation on `CuspidalBasicParam`. -/
def BasicWeylEquiv (B₁ B₂ : CuspidalBasicParam) : Prop :=
  ∃ (hk : B₁.cuspRank ≤ wittIndex B₁.posRank B₁.negRank)
    (w : SplitWeylElem (Fin B₁.cuspRank)), B₂ = basicWeylAct B₁ hk w
/-- Lexicographic key `(|Im(z)|, Re(z)) ∈ ℝ ×ₗ ℝ` invariant under `zmodConj`. -/
def splitLexKey (z : ℂ) : ℝ ×ₗ ℝ := toLex (|z.im|, z.re)
/-- Dominant chamber normalization on split Cayley slots of `CuspidalBasicParam`. -/
def IsDominantBasic (B : CuspidalBasicParam) : Prop :=
  (∀ i : Fin B.posRank, i.1 < B.cuspRank → 0 ≤ (B.posSpec i).im) ∧
    ∀ i₁ i₂ : Fin B.posRank, i₁.1 ≤ i₂.1 → i₂.1 < B.cuspRank →
      splitLexKey (B.posSpec i₂) ≤ splitLexKey (B.posSpec i₁)
private theorem splitLexKey_zmodConj (s : ZMod 2) (z : ℂ) :
    splitLexKey (zmodConj s z) = splitLexKey z := by
  rcases zmod_two_cases s with rfl | rfl
  · rfl
  · simp [splitLexKey, zmodConj, show (1 : ZMod 2) ≠ 0 by decide]
/-- **Knapp-Zuckerman Part I Theorem 8.7 (Parabolic Realization & Uniqueness up to
`W(G, A_k)`-Conjugacy)**: every `IsBasicParam B` admits a unique dominant representative `B₀` in
its `BasicWeylEquiv` class, preserving `cuspRank`, `hcCharPoly`, and `basicCasimir`. -/
theorem knappZuckerman_basic_classification {B : CuspidalBasicParam} (hB : IsBasicParam B) :
    (∃! B₀ : CuspidalBasicParam, BasicWeylEquiv B B₀ ∧ IsBasicParam B₀ ∧ IsDominantBasic B₀) ∧
    ∀ B' : CuspidalBasicParam, BasicWeylEquiv B B' →
      B'.cuspRank = B.cuspRank ∧ hcCharPoly B' = hcCharPoly B ∧
        basicCasimir B' = basicCasimir B := by
  have hk : B.cuspRank ≤ wittIndex B.posRank B.negRank := hB.1.1
  have hkp : B.cuspRank ≤ B.posRank := le_trans hk (Nat.min_le_left _ _)
  have hkq : B.cuspRank ≤ B.negRank := le_trans hk (Nat.min_le_right _ _)
  let embP (a : Fin B.cuspRank) : Fin B.posRank := ⟨a.1, lt_of_lt_of_le a.2 hkp⟩
  let key : Fin B.cuspRank → ℝ ×ₗ ℝ := fun a => splitLexKey (B.posSpec (embP a))
  let τ : Equiv.Perm (Fin B.cuspRank) := Tuple.sort key * Fin.revPerm
  let w₀ : SplitWeylElem (Fin B.cuspRank) :=
    ⟨τ⁻¹, fun a => if 0 ≤ (B.posSpec (embP (τ a))).im then 0 else 1⟩
  let B₀ : CuspidalBasicParam := basicWeylAct B hk w₀
  have hB₀_bas : IsBasicParam B₀ := (basicWeylAct_invariants B hk w₀ 1).2.2.2 hB
  have hkey_anti : Antitone (key ∘ τ) :=
    fun _ _ hle => Tuple.monotone_sort key (Fin.rev_le_rev.mpr hle)
  have hB₀_key : ∀ a : Fin B.cuspRank,
      splitLexKey (weylActVec hkp w₀ B.posSpec (embP a)) = (key ∘ τ) a := fun a => by
    rw [weylActVec_lt hkp w₀ B.posSpec _ a.2, splitLexKey_zmodConj]
    rfl
  have hB₀_dom : IsDominantBasic B₀ := ⟨fun i hi => by
    change 0 ≤ (weylActVec hkp w₀ B.posSpec i).im
    rw [weylActVec_lt hkp w₀ B.posSpec i hi]
    set z := B.posSpec (embP (τ ⟨i.1, hi⟩))
    change 0 ≤ (zmodConj (if 0 ≤ z.im then 0 else 1) z).im
    by_cases hz : 0 ≤ z.im
    · simp [hz, zmodConj]
    · simp only [hz, ↓reduceIte, zmodConj, show (1 : ZMod 2) ≠ 0 by decide,
        Complex.star_def, Complex.conj_im]
      linarith, fun i₁ i₂ hle hi₂ => by
    have hi₁ : i₁.1 < B.cuspRank := lt_of_le_of_lt hle hi₂
    change splitLexKey (weylActVec hkp w₀ B.posSpec (embP ⟨i₂.1, hi₂⟩)) ≤
      splitLexKey (weylActVec hkp w₀ B.posSpec (embP ⟨i₁.1, hi₁⟩))
    rw [hB₀_key ⟨i₁.1, hi₁⟩, hB₀_key ⟨i₂.1, hi₂⟩]
    exact hkey_anti (show (⟨i₁.1, hi₁⟩ : Fin B.cuspRank) ≤ ⟨i₂.1, hi₂⟩ from hle)⟩
  refine ⟨⟨B₀, ⟨⟨hk, w₀, rfl⟩, hB₀_bas, hB₀_dom⟩, ?_⟩, ?_⟩
  · rintro B₁ ⟨⟨hk₁, w₁, rfl⟩, hB₁_bas, ⟨hnn₁, hdom₁⟩⟩
    have h₁_anti : Antitone (fun a => splitLexKey (weylActVec hkp w₁ B.posSpec (embP a))) :=
      fun a₁ a₂ hle => hdom₁ (embP a₁) (embP a₂) hle a₂.2
    have hfn_eq := antitone_fin_eq_of_perm h₁_anti hkey_anti (w₁.perm.symm.trans τ.symm) fun a => by
      rw [weylActVec_lt hkp w₁ B.posSpec _ a.2, splitLexKey_zmodConj]
      simp [embP, key]
    have hpos_eq : weylActVec hkp w₁ B.posSpec = weylActVec hkp w₀ B.posSpec := funext fun i => by
      by_cases hi : i.1 < B.cuspRank
      · have h1 := Prod.mk.inj (congrArg ofLex
          ((congrFun hfn_eq ⟨i.1, hi⟩).trans (hB₀_key ⟨i.1, hi⟩).symm))
        simp only [embP, Fin.eta] at h1
        have hnn₁' : 0 ≤ (weylActVec hkp w₁ B.posSpec i).im := hnn₁ i hi
        have hnn₀' : 0 ≤ (weylActVec hkp w₀ B.posSpec i).im := hB₀_dom.1 i hi
        rw [abs_of_nonneg hnn₁', abs_of_nonneg hnn₀'] at h1
        exact Complex.ext h1.2 h1.1
      · rw [weylActVec_ge hkp w₁ _ i (Nat.le_of_not_lt hi),
          weylActVec_ge hkp w₀ _ i (Nat.le_of_not_lt hi)]
    have hneg_eq : weylActVec hkq w₁ B.negSpec = weylActVec hkq w₀ B.negSpec := funext fun j => by
      by_cases hj : j.1 < B.cuspRank
      · rw [show weylActVec hkq w₁ B.negSpec j = star (weylActVec hkp w₁ B.posSpec (embP ⟨j.1, hj⟩))
          from hB₁_bas.1.2.1 _ j rfl hj,
          show weylActVec hkq w₀ B.negSpec j = star (weylActVec hkp w₀ B.posSpec (embP ⟨j.1, hj⟩))
          from hB₀_bas.1.2.1 _ j rfl hj, hpos_eq]
      · rw [weylActVec_ge hkq w₁ _ j (Nat.le_of_not_lt hj),
          weylActVec_ge hkq w₀ _ j (Nat.le_of_not_lt hj)]
    exact CuspidalBasicParam_ext rfl rfl rfl (heq_of_eq hpos_eq) (heq_of_eq hneg_eq)
  · rintro B' ⟨hk', w', rfl⟩
    exact ⟨rfl, ((basicWeylAct_invariants B hk' w' 1).2.2.1 hB.1).1,
      ((basicWeylAct_invariants B hk' w' 1).2.2.1 hB.1).2.1⟩
/-- Explicit basic-parameter constructor from split half-integers and core weights on `U(p, q)`. -/
noncomputable def cuspidalFromInt (p q k : ℕ) (hk : k ≤ wittIndex p q)
    (re2 imP aCore : Fin p → ℤ) (bCore : Fin q → ℤ) : CuspidalBasicParam :=
  { posRank := p, negRank := q, cuspRank := k,
    posSpec := fun i =>
      if i.1 < k then (((re2 i : ℝ) * ⅟(2 : ℝ) : ℝ) : ℂ) + ((imP i : ℝ) : ℂ) * Complex.I
      else (((aCore i : ℝ) + halfRhoSpan ℝ p q : ℝ) : ℂ),
    negSpec := fun j =>
      if hj : j.1 < k then
        let i₀ : Fin p := ⟨j.1, lt_of_lt_of_le hj (le_trans hk (Nat.min_le_left _ _))⟩
        (((re2 i₀ : ℝ) * ⅟(2 : ℝ) : ℝ) : ℂ) - ((imP i₀ : ℝ) : ℂ) * Complex.I
      else (((bCore j : ℝ) + halfRhoSpan ℝ p q : ℝ) : ℂ) }
private theorem cuspidalFromInt_isBasic {p q k : ℕ} (hk : k ≤ wittIndex p q)
    {re2 imP aCore : Fin p → ℤ} {bCore : Fin q → ℤ} (him : ∀ i : Fin p, i.1 < k → imP i ≠ 0)
    (ha : ∀ i₁ i₂ : Fin p, k ≤ i₁.1 → i₁.1 < i₂.1 → aCore i₂ < aCore i₁)
    (hb : ∀ j₁ j₂ : Fin q, k ≤ j₁.1 → j₁.1 < j₂.1 → bCore j₂ < bCore j₁) :
    IsBasicParam (cuspidalFromInt p q k hk re2 imP aCore bCore) := by
  unfold IsBasicParam IsSplitConjugate IsCoreNondeg cuspidalFromInt
  dsimp only
  refine ⟨⟨hk, fun i j hij hlt => ?_, fun i hlt => ?_⟩,
    fun i hge => ⟨by simp [not_lt.mpr hge], aCore i, by simp [not_lt.mpr hge]⟩,
    fun j hge => ⟨by simp [not_lt.mpr hge], bCore j, by simp [not_lt.mpr hge]⟩,
    fun i₁ i₂ hge hij =>
      by simp [not_lt.mpr hge, not_lt.mpr (le_trans hge (le_of_lt hij)), ha i₁ i₂ hge hij],
    fun j₁ j₂ hge hjj =>
      by simp [not_lt.mpr hge, not_lt.mpr (le_trans hge (le_of_lt hjj)), hb j₁ j₂ hge hjj]⟩
  · have hj : j.1 < k := hij ▸ hlt
    have hi₀ : (⟨j.1, lt_of_lt_of_le hj (le_trans hk (Nat.min_le_left _ _))⟩ : Fin p) = i :=
      Fin.ext hij.symm
    simp only [hlt, hj, hi₀, ↓reduceIte, ↓reduceDIte, star_add, star_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  · refine Or.inl ⟨by simp [hlt, him i hlt], re2 i, ?_⟩
    simp only [hlt, ↓reduceIte, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    linear_combination (re2 i : ℝ) * mul_invOf_self (2 : ℝ)
end BasicClassification

section GroundAndSharpness
private theorem strictAnti_of_dec {m : ℕ} {f : Fin m → ℤ}
    (h : ∀ i j : Fin m, i < j → f j < f i) : StrictAnti f := fun i j hij => h i j hij
/-- Closed `0`-binder discrete-series ground producer on `U(2, 2)` (`k = 0`). -/
def u22DiscCore : EllipticCoreParam :=
  { posRank := 2, negRank := 2, posInt := ![4, 1], negInt := ![2, -3],
    wallSign := fun i j => if (![2, -3] : Fin 2 → ℤ) j ≤ (![4, 1] : Fin 2 → ℤ) i then 0 else 1 }
/-- Closed `0`-binder nondegenerate limit-of-discrete-series producer on `U(2, 2)`. -/
def u22LimitCore : EllipticCoreParam :=
  { posRank := 2, negRank := 2, posInt := ![3, 0], negInt := ![3, -2],
    wallSign := fun i j => if i.1 = 0 ∧ j.1 = 0 then 1
      else if (![3, -2] : Fin 2 → ℤ) j ≤ (![3, 0] : Fin 2 → ℤ) i then 0 else 1 }
/-- Closed `0`-binder discrete-series ground producer on `U(3, 2)` (`k = 0`). -/
def u32DiscCore : EllipticCoreParam :=
  { posRank := 3, negRank := 2, posInt := ![5, 2, -1], negInt := ![3, -4],
    wallSign := fun i j =>
      if (![3, -4] : Fin 2 → ℤ) j ≤ (![5, 2, -1] : Fin 3 → ℤ) i then 0 else 1 }
/-- Closed `0`-binder degenerate wall parameter on `U(2, 2)` orthogonal to `e_0^+ - e_1^+`. -/
def u22DegenerateCore : EllipticCoreParam :=
  { posRank := 2, negRank := 2, posInt := ![2, 2], negInt := ![1, -2],
    wallSign := fun i j => if (![1, -2] : Fin 2 → ℤ) j ≤ (![2, 2] : Fin 2 → ℤ) i then 0 else 1 }
/-- Ground verification of `u22DiscCore`, `u22LimitCore`, `u32DiscCore`, and `hcFormalDegree`. -/
theorem ground_elliptic_cores_eval :
    IsEllipticRegular u22DiscCore ∧ IsNondegLimit u22LimitCore ∧
      hcFormalDegree u22LimitCore = 0 ∧ IsEllipticRegular u32DiscCore := by
  have hlim : IsNondegLimit u22LimitCore :=
    ⟨strictAnti_of_dec (by decide), strictAnti_of_dec (by decide), by decide⟩
  have hnr : ¬ IsEllipticRegular u22LimitCore := fun h => h.2 ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  exact ⟨⟨⟨strictAnti_of_dec (by decide), strictAnti_of_dec (by decide), fun _ _ _ => rfl⟩,
      by decide⟩, hlim,
    not_ne_iff.mp ((elliptic_denom_and_wall_props ℚ hlim).2.2.1.not.mp hnr),
    ⟨⟨strictAnti_of_dec (by decide), strictAnti_of_dec (by decide), fun _ _ _ => rfl⟩, by decide⟩⟩
/-- Ground rational shift evaluations for `compactWeylDenom`, `u22DegenerateCore`,
`ellipticPosShift`, `ellipticNegShift`, and `halfRhoSpan`. -/
theorem ground_rho_shift_eval :
    compactWeylDenom u22DegenerateCore = 0 ∧
      ellipticPosShift ℚ u22DiscCore ⟨0, by decide⟩ = 11 / 2 ∧
      ellipticNegShift ℚ u22DiscCore ⟨1, by decide⟩ = -3 / 2 ∧ halfRhoSpan ℚ 2 2 = 3 / 2 := by
  refine ⟨by decide, ?_, ?_, by norm_num [halfRhoSpan, invOf_eq_inv]⟩
  · simp only [ellipticPosShift, u22DiscCore, halfRhoSpan, invOf_eq_inv]
    norm_num
  · simp only [ellipticNegShift, u22DiscCore, halfRhoSpan, invOf_eq_inv]
    norm_num
/-- **Sharpness (a)**: `u22DegenerateCore` satisfies `⟨λ, e_0^+ - e_1^+⟩ = 0` on the compact
simple root, violating `IsNondegLimit` and annihilating `compactWeylAlt`. -/
theorem u22DegenerateCore_fails_nondeg :
    ¬ IsNondegLimit u22DegenerateCore ∧ compactWeylDenom u22DiscCore = 15 ∧
      (∀ f : (Fin u22DegenerateCore.posRank → ℤ) → ℚ,
        compactWeylAlt ℚ u22DegenerateCore.posInt f = 0) ∧
      ∃ f : (Fin u22DiscCore.posRank → ℤ) → ℚ, compactWeylAlt ℚ u22DiscCore.posInt f ≠ 0 :=
  ⟨fun h => absurd (h.1 (show (⟨0, by decide⟩ : Fin u22DegenerateCore.posRank) <
      ⟨1, by decide⟩ by decide)) (by decide), by decide,
   (compactWeylAlt_eq_zero_iff ℚ u22DegenerateCore.posInt).mpr fun hinj =>
     absurd (hinj rfl : (⟨0, by decide⟩ : Fin u22DegenerateCore.posRank) = ⟨1, by decide⟩)
       (by decide),
   (elliptic_denom_and_wall_props ℚ ground_elliptic_cores_eval.1.1).2.1⟩
/-- Concrete `2 × 2` integral similarity matrix `[[5, 4], [4, 5]]` over `ℤ`. -/
def intSimilTwo : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![5, 4], ![4, 5]]
/-- Concrete `4 × 4` block-diagonal Levi matrix in `M_4(ℤ)` with distinct `SL_2(ℤ)` blocks. -/
def intBlockFour : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  Matrix.fromBlocks (Matrix.of ![![2, 1], ![1, 1]]) 0 0 (Matrix.of ![![3, 2], ![1, 1]])
/-- Concrete `2 × 2` rational Lorentz boost `[[5/4, 3/4], [3/4, 5/4]]` over `ℚ`. -/
def ratBoostTwo : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![5 / 4, 3 / 4], ![3 / 4, 5 / 4]]
/-- Concrete `4 × 4` rational cuspidal Levi matrix in `U(2, 2)(ℚ)`. -/
noncomputable def ratLeviFour : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  leviEmbed ℚ 2 2 2 (by decide) (by decide)
    ![⟨2, 1 / 2, by norm_num, by norm_num⟩, ⟨3, 1 / 3, by norm_num, by norm_num⟩] 1
/-- Ground matrix evaluations for `intSimilTwo`, `intBlockFour`, `ratBoostTwo`, and `sigForm`. -/
theorem ground_block_matrices_eval :
    Matrix.det intSimilTwo = 9 ∧ Matrix.det intBlockFour = 1 ∧ Matrix.det ratBoostTwo = 1 ∧
      sigForm 2 2 (isotropicVec ℚ 2 2 2 (by decide) 0) (isotropicVec ℚ 2 2 2 (by decide) 1) = 0 :=
  ⟨by simp [intSimilTwo, Matrix.det_fin_two],
   by rw [intBlockFour, Matrix.det_fromBlocks_zero₂₁]
      simp [Matrix.det_fin_two],
   by norm_num [ratBoostTwo, Matrix.det_fin_two],
   (isotropicVec_null_and_indep ℚ (p := 2) (q := 2) (k := 2) (by decide)).1 0 1⟩
/-- Ground pseudo-unitary evaluations for `ratLeviFour`, `hyperbolicSplitMat`, `sigMatrix`,
and `leviIndexEquiv`. -/
theorem ground_levi_unitary_eval :
    IsPseudoUnitary 2 2 ratLeviFour ∧
      (hyperbolicSplitMat ℚ 2
        ![⟨2, 1 / 2, by norm_num, by norm_num⟩, ⟨3, 1 / 3, by norm_num, by norm_num⟩]).trace =
        35 / 6 ∧
      (sigMatrix ℤ 2 2).det = 1 ∧
      leviIndexEquiv 3 2 2 (by decide) (by decide) (Sum.inr (Sum.inl ⟨0, by decide⟩)) =
        Sum.inl 2 := by
  let z23 : Fin 2 → ℚˣ :=
    ![⟨2, 1 / 2, by norm_num, by norm_num⟩, ⟨3, 1 / 3, by norm_num, by norm_num⟩]
  refine ⟨(leviEmbed_mul_det_trace ℚ (p := 2) (q := 2) (k := 2) (by decide) (by decide)
    z23 z23 rfl (U₁ := 1) (U₂ := 1) (by simp [IsPseudoUnitary])).2.2.2,
    ?_, by simpa using (sigMatrix_algebraic_props ℤ 2 2).2.2.1, rfl⟩
  simp only [hyperbolicSplitMat, Matrix.trace, Fintype.sum_sum_type, Matrix.diag_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, invOf_eq_inv]
  norm_num
/-- Ground Coxeter element of `SplitWeylElem (Fin 2)` (`B_2` order-4 signed transposition). -/
def swapFlipTwo : SplitWeylElem (Fin 2) := { perm := Equiv.swap 0 1, flip := ![1, 0] }
/-- Ground signed 3-cycle element of `SplitWeylElem (Fin 3)` in `B_3`. -/
def cycleFlipThree : SplitWeylElem (Fin 3) :=
  { perm := Equiv.swap 0 1 * Equiv.swap 1 2, flip := ![1, 0, 1] }
/-- Ground evaluations of `swapFlipTwo`, `cycleFlipThree`, `zmodSign`, `splitWeylAct`, and
`IsSplitDominant`. -/
theorem ground_splitWeyl_eval :
    zmodSign (swapFlipTwo.flip 0) = -1 ∧ splitWeylAct ℤ swapFlipTwo ![-2, 5] = ![-5, -2] ∧
      IsSplitDominant (![5, 2] : Fin 2 → ℤ) ∧ SplitWeylElem.perm cycleFlipThree 0 = 1 :=
  ⟨by decide, List.ofFn_injective (by decide),
    ⟨(strictAnti_of_dec (by decide)).antitone, by decide⟩, by decide⟩
/-- Ground evaluations of `radialCasimirPoly`, `infCasimirVal`, `casselmanExp`, `sectionInner`,
and `induceWeylOp`. -/
theorem ground_induced_casimir_eval :
    (radialCasimirPoly ℚ 10).eval 3 = 1 ∧ infCasimirVal ℚ ![3, 1] ![2, 1] = 5 ∧
      casselmanExp ![0, 0] swapFlipTwo ![3, 2] = 0 ∧
      sectionInner (induceWeylOp swapFlipTwo (fun _ => 1))
        (fun u => if u = 1 then 1 else 0) = 1 := by
  refine ⟨by rw [radialCasimirPoly, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow,
                 Polynomial.eval_X]
             norm_num,
    by simp only [infCasimirVal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
       norm_num,
    by simp [casselmanExp, splitWeylAct, swapFlipTwo, Fin.sum_univ_two], ?_⟩
  unfold sectionInner induceWeylOp
  rw [Finset.sum_eq_single (1 : SplitWeylElem (Fin 2)) (fun u _ hu => by simp [hu])
    (fun h => absurd (Finset.mem_univ 1) h)]
  simp
/-- Ground `CuspidalBasicParam` for `U(2, 2)` at `k = 0` (pure discrete series). -/
noncomputable def u22RankZeroBasic : CuspidalBasicParam := ellipticToBasic u22DiscCore
/-- Ground `CuspidalBasicParam` for `U(2, 2)` at `k = 1` (`ℂˣ × U(1, 1)` cuspidal Levi). -/
noncomputable def u22RankOneBasic : CuspidalBasicParam :=
  cuspidalFromInt 2 2 1 (by decide) ![5, 0] ![2, 0] ![0, 2] ![0, -2]
/-- Ground `CuspidalBasicParam` for `U(2, 2)` at `k = 2` (minimal principal series on `(ℂˣ)^2`). -/
noncomputable def u22RankTwoBasic : CuspidalBasicParam :=
  cuspidalFromInt 2 2 2 (by decide) ![7, 1] ![3, 1] ![0, 0] ![0, 0]
/-- Ground `CuspidalBasicParam` for `U(3, 2)` at `k = 0` (pure discrete series). -/
noncomputable def u32RankZeroBasic : CuspidalBasicParam := ellipticToBasic u32DiscCore
/-- Ground `CuspidalBasicParam` for `U(3, 2)` at `k = 1` (`ℂˣ × U(2, 1)` cuspidal Levi). -/
noncomputable def u32RankOneBasic : CuspidalBasicParam :=
  cuspidalFromInt 3 2 1 (by decide) ![2, 0, 0] ![2, 0, 0] ![0, 2, -2] ![0, 0]
/-- Ground `CuspidalBasicParam` for `U(3, 2)` at `k = 2` (`(ℂˣ)^2 × U(1, 0)` maximal cuspidal). -/
noncomputable def u32RankTwoBasic : CuspidalBasicParam :=
  cuspidalFromInt 3 2 2 (by decide) ![6, -2, 0] ![4, 1, 0] ![0, 0, 0] ![0, 0]
/-- Ground non-tempered Kostant trivial-representation parameter `ρ_4` on `U(2, 2)` at `k = 2`. -/
noncomputable def u22KostantUntempered : CuspidalBasicParam :=
  { posRank := 2, negRank := 2, cuspRank := 2, posSpec := ![3 / 2, 1 / 2],
    negSpec := ![-3 / 2, -1 / 2] }
/-- Ground validity of `u22RankZeroBasic`, `u22RankOneBasic`, `u22RankTwoBasic`, and
`IsDominantBasic`. -/
theorem u22_basic_params_valid :
    IsBasicParam u22RankZeroBasic ∧ IsBasicParam u22RankOneBasic ∧
      IsBasicParam u22RankTwoBasic ∧ IsDominantBasic u22RankTwoBasic := by
  refine ⟨(ellipticToBasic_isBasic_iff u22DiscCore).1 ground_elliptic_cores_eval.1.1,
    cuspidalFromInt_isBasic (by decide) (by decide) (by decide) (by decide),
    cuspidalFromInt_isBasic (by decide) (by decide) (by decide) (by decide),
    ⟨Fin.forall_fin_two.mpr ⟨fun _ => by simp [u22RankTwoBasic, cuspidalFromInt],
       fun _ => by simp [u22RankTwoBasic, cuspidalFromInt]⟩,
     Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun _ _ => le_rfl,
       fun _ _ => Prod.Lex.le_iff.mpr (Or.inl
         (by simp [splitLexKey, u22RankTwoBasic, cuspidalFromInt]))⟩,
       Fin.forall_fin_two.mpr ⟨fun hle _ => absurd hle (by decide), fun _ _ => le_rfl⟩⟩⟩⟩
/-- Ground cusp-rank disjointness and Casimir evaluation across `k = 0, 1, 2` on `U(2, 2)`. -/
theorem u22_cusp_disjoint_eval :
    hcCharPoly u22RankZeroBasic ≠ hcCharPoly u22RankOneBasic ∧
      hcCharPoly u22RankOneBasic ≠ hcCharPoly u22RankTwoBasic ∧
      splitRootMult 2 2 (hcCharPoly u22RankOneBasic) = 2 ∧
      basicCasimir u22KostantUntempered = 5 := by
  rcases u22_basic_params_valid with ⟨hb0, hb1, hb2, _⟩
  refine ⟨(knappZuckerman_cuspRank_unique hb0 hb1 rfl rfl).2 (by decide),
    (knappZuckerman_cuspRank_unique hb1 hb2 rfl rfl).2 (by decide),
    splitRootMult_hcCharPoly hb1, ?_⟩
  unfold basicCasimir u22KostantUntempered
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num
/-- Ground evaluations of `splitRealPart`, `splitImagPart`, `weylActVec`, and `cuspidalFromInt`. -/
theorem u22_split_proj_and_weyl_eval :
    splitRealPart u22RankTwoBasic (by decide) ⟨0, by decide⟩ = 0 ∧
      splitImagPart u22RankTwoBasic (by decide) ⟨0, by decide⟩ = 3 ∧
      weylActVec (by decide) swapFlipTwo u22RankTwoBasic.posSpec ⟨0, by decide⟩ =
        (1 / 2 : ℂ) - Complex.I ∧
      IsBasicParam (cuspidalFromInt 2 2 1 (by decide) ![5, 0] ![2, 0] ![0, 2] ![0, -2]) := by
  refine ⟨congrFun (splitRealPart_zero_of_conjugate u22_basic_params_valid.2.2.1.1).1
      ⟨0, by decide⟩, by simp [splitImagPart, u22RankTwoBasic, cuspidalFromInt], ?_,
      u22_basic_params_valid.2.1⟩
  rw [weylActVec_lt (by decide) swapFlipTwo u22RankTwoBasic.posSpec ⟨0, by decide⟩ (by decide)]
  change zmodConj (swapFlipTwo.flip 0)
    (u22RankTwoBasic.posSpec ⟨(swapFlipTwo.perm.symm 0).1, _⟩) = _
  simp [swapFlipTwo, zmodConj, u22RankTwoBasic, cuspidalFromInt, invOf_eq_inv,
    show (1 : ZMod 2) ≠ 0 by decide, sub_eq_add_neg]
/-- Ground evaluations of `zmodConj`, `IsEllipticEigen`, `BasicWeylEquiv`, `basicWeylAct`, and
`splitLexKey`. -/
theorem u22_orbit_and_eigen_eval :
    zmodConj 1 Complex.I = -Complex.I ∧
      IsEllipticEigen 2 2 (u22RankZeroBasic.posSpec ⟨0, by decide⟩) ∧
      BasicWeylEquiv u22RankTwoBasic (basicWeylAct u22RankTwoBasic (by decide) swapFlipTwo) ∧
      splitLexKey (u22RankTwoBasic.posSpec ⟨1, by decide⟩) ≤
        splitLexKey (u22RankTwoBasic.posSpec ⟨0, by decide⟩) :=
  ⟨by simp [zmodConj, show (1 : ZMod 2) ≠ 0 by decide],
   ⟨by simp [u22RankZeroBasic, ellipticToBasic], 4,
     by simp [u22RankZeroBasic, ellipticToBasic, ellipticPosShift, u22DiscCore]⟩,
   ⟨by decide, swapFlipTwo, rfl⟩,
   u22_basic_params_valid.2.2.2.2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)⟩
/-- Ground classification verification on `U(3, 2)` across cusp ranks `k = 0, 1, 2`. -/
theorem u32_cusp_hierarchy_eval :
    IsBasicParam u32RankZeroBasic ∧ IsSplitConjugate u32RankOneBasic ∧
      IsCoreNondeg u32RankOneBasic ∧ IsBasicParam u32RankTwoBasic := by
  have hb1 : IsBasicParam u32RankOneBasic :=
    cuspidalFromInt_isBasic (by decide) (by decide) (by decide) (by decide)
  exact ⟨(ellipticToBasic_isBasic_iff u32DiscCore).1 ground_elliptic_cores_eval.2.2.2.1,
    hb1.1, hb1.2, cuspidalFromInt_isBasic (by decide) (by decide) (by decide) (by decide)⟩
/-- **Sharpness (b)**: the Kostant parameter `u22KostantUntempered` has `splitRealPart ≠ 0`,
giving positive `casselmanExp` on `a_2^+` and violating `IsSplitConjugate`. -/
theorem u22KostantUntempered_violates_casselman :
    splitRealPart u22KostantUntempered (by decide) ⟨0, by decide⟩ = 3 / 2 ∧
      0 < casselmanExp (splitRealPart u22KostantUntempered (by decide)) 1 ![1, 0] ∧
      ¬ IsSplitConjugate u22KostantUntempered := by
  have hr0 : splitRealPart u22KostantUntempered (by decide) ⟨0, by decide⟩ = 3 / 2 := by
    simp only [splitRealPart, u22KostantUntempered, invOf_eq_inv]
    norm_num
  refine ⟨hr0, ?_, fun hsp => by
    have h1 := congrFun (splitRealPart_zero_of_conjugate hsp).1 ⟨0, by decide⟩
    change splitRealPart u22KostantUntempered (by decide) ⟨0, by decide⟩ = 0 at h1
    linarith⟩
  unfold casselmanExp
  rw [(splitWeylAct_mul_and_normSq ℝ 1 1 _).1]
  change 0 < ∑ a : Fin 2, splitRealPart u22KostantUntempered (by decide) a * (![1, 0] : Fin 2 → ℝ) a
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
  change 0 < splitRealPart u22KostantUntempered (by decide) ⟨0, by decide⟩
  linarith
/-- **Sharpness (c)**: for `wittIndex p q < k`, no `ℂ`-linearly independent family
`v : Fin k → (Fin p ⊕ Fin q → ℂ)` can be pairwise isotropic for `sigForm p q`. -/
theorem no_isotropic_family_of_wittIndex_lt {p q k : ℕ} (hk : wittIndex p q < k)
    (v : Fin k → (Fin p ⊕ Fin q → ℂ)) (hind : LinearIndependent ℂ v)
    (hiso : ∀ a b : Fin k, sigForm p q (v a) (v b) = 0) : False := by
  have hswap : ∀ {n : ℕ} (c : Fin k → ℂ) (f : Fin k → Fin n → ℂ),
      (∑ i : Fin n, (∑ a : Fin k, star (f a i) * star (c a)) * (∑ b : Fin k, c b * f b i)) =
        ∑ a : Fin k, ∑ b : Fin k, star (c a) * c b * (∑ i : Fin n, star (f a i) * f b i) :=
    fun c f => by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans ?_
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hquad : ∀ c : Fin k → ℂ, sigForm p q (∑ a, c a • v a) (∑ b, c b • v b) = 0 := fun c => by
    have hbilin : sigForm p q (∑ a, c a • v a) (∑ b, c b • v b) =
        ∑ a : Fin k, ∑ b : Fin k, star (c a) * c b * sigForm p q (v a) (v b) := by
      simp only [sigForm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul]
      rw [hswap c (fun a i => v a (Sum.inl i)), hswap c (fun a j => v a (Sum.inr j)),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => (Finset.sum_sub_distrib ..).symm.trans ?_
      exact Finset.sum_congr rfl fun _ _ => by ring
    simpa [hiso] using hbilin
  have hre_sum : ∀ {α : Type} (s : Finset α) (g : α → ℂ), (∑ x ∈ s, g x).re = ∑ x ∈ s, (g x).re :=
    fun s g => by
      classical
      induction s using Finset.induction_on with
      | empty => exact Complex.zero_re
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]
  have hzero_vec : ∀ {n : ℕ} (w : Fin n → ℂ), (∑ i : Fin n, star (w i) * w i) = 0 →
      ∀ i : Fin n, w i = 0 := fun {n} w hw i => by
    have hns : (∑ x : Fin n, Complex.normSq (w x)) = 0 :=
      (Finset.sum_congr rfl fun x _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]).trans
          ((hre_sum Finset.univ _).symm.trans ((congrArg Complex.re hw).trans Complex.zero_re))
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      Complex.normSq_nonneg (w x)).mp hns i (Finset.mem_univ i))
  have hle_side : ∀ {n m : ℕ} (inj : Fin n → Fin p ⊕ Fin q) (oth : Fin m → Fin p ⊕ Fin q),
      (∀ x : Fin p ⊕ Fin q, (∃ i, x = inj i) ∨ (∃ j, x = oth j)) →
      (∀ u : Fin p ⊕ Fin q → ℂ, sigForm p q u u = 0 → (∀ i, u (inj i) = 0) →
        (∑ j : Fin m, star (u (oth j)) * u (oth j)) = 0) → k ≤ n := fun inj oth hcov hvan => by
    have hcard := (Fintype.linearIndependent_iff.mpr fun c hc => by
      let u : Fin p ⊕ Fin q → ℂ := ∑ a : Fin k, c a • v a
      have hu_in : ∀ i, u (inj i) = 0 := fun i => by simpa [u, Finset.sum_apply] using congrFun hc i
      have hu_ot := hzero_vec (fun j => u (oth j)) (hvan u (hquad c) hu_in)
      exact Fintype.linearIndependent_iff.mp hind c (funext fun x =>
        (hcov x).elim (fun ⟨i, hx⟩ => hx ▸ hu_in i) (fun ⟨j, hx⟩ => hx ▸ hu_ot j)) :
      LinearIndependent ℂ (fun a i => v a (inj i))).fintype_card_le_finrank
    rwa [Fintype.card_fin, Module.finrank_fin_fun] at hcard
  exact not_le_of_gt hk (le_min
    (hle_side Sum.inl Sum.inr (fun x => Sum.casesOn x (fun i => Or.inl ⟨i, rfl⟩)
      (fun j => Or.inr ⟨j, rfl⟩)) fun u h0 hi => by unfold sigForm at h0
                                                    simpa [hi] using h0)
    (hle_side Sum.inr Sum.inl (fun x => Sum.casesOn x (fun i => Or.inr ⟨i, rfl⟩)
      (fun j => Or.inl ⟨j, rfl⟩)) fun u h0 hj => by unfold sigForm at h0
                                                    simpa [hj] using h0))
/-- Ground Witt-index sharpness on `U(3, 2)`: no `3`-dimensional isotropic family or `k = 3`
basic parameter exists since `wittIndex 3 2 = 2 < 3`. -/
theorem u32_no_rank_three_isotropic :
    wittIndex 3 2 = 2 ∧
      (∀ v : Fin 3 → (Fin 3 ⊕ Fin 2 → ℂ),
        ¬ (LinearIndependent ℂ v ∧ ∀ a b : Fin 3, sigForm 3 2 (v a) (v b) = 0)) ∧
      ∀ B : CuspidalBasicParam,
        B.posRank = 3 → B.negRank = 2 → B.cuspRank = 3 → ¬ IsBasicParam B := by
  refine ⟨rfl, fun v ⟨hind, hiso⟩ =>
    no_isotropic_family_of_wittIndex_lt (by decide) v hind hiso, fun B hp hq hk hbas => ?_⟩
  have hle := hbas.1.1
  rw [hp, hq, hk] at hle
  exact absurd hle (by decide)
end GroundAndSharpness

end RepresentationTheory.RealReductive.CuspidalLeviInduce
