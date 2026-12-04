module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Unitary Doubling Factors, Pure-Inner Vogan Packets, and Base-Change Matching
This module formalizes the local and global comparison between Lapid-Rallis-Yamana doubling
invariants for unitary groups and Godement-Jacquet standard invariants for quadratic base change
to general linear groups, following W. T. Gan (2012, Sections 4-5 and Theorem 1.1) and
C. P. Mok (2015, Section 3.2, with Kaletha-Minguez-Shin-White).
Over a characteristic-zero field $K$ at residue cardinality $q_v \ge 2$, we work with
unipotent-inertia (monodromy-only) Weil-Deligne pairs $(\Phi, N)$ of rank $n$ (without an
explicit finite-image inertia action or Frobenius-semisimplicity axiom) and the reciprocal local
Euler polynomial $P(X) = \det(I - X \Phi|_{\ker N})$ on $\ker N$, establishing $P(0) = 1$,
$P \neq 0$, Tate-Deligne trace vanishing $\mathrm{tr}(N^k) = 0$, basis invariance, and the
exact monodromy degree dichotomy ($\deg P = n$ iff $N = 0$, with $\deg P < n$ for $N \neq 0$).
We then prove unique recovery of normalized coprime Euler triples from $\gamma_v$ via polynomial
coprimality, deduce the Gan-Mok-KMSW matching theorem and Hasse-sign independence across
pure-inner unitary Vogan packets $(\pi_v^+, \pi_v^-)$, and establish the global Rallis ramified
completion bridge over number fields with rational rank-$2$/$3$ realizations and counterexamples.
-/

@[expose] public section

open Matrix Polynomial
open scoped BigOperators

namespace RepresentationTheory.ClassicalGroups.DoublingShahidiMatch

/-! ### 1. Reciprocal Determinant Polynomials -/

section RecipDet

/-- Reciprocal characteristic polynomial $\det(I - X A) \in K[X]$ of a square matrix $A$. -/
noncomputable def recipDetPoly {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K]
    (A : Matrix ι ι K) : Polynomial K :=
  (1 - (Polynomial.X : Polynomial K) • A.map Polynomial.C).det
private theorem sum_coeff_eq {α : Type*} {K : Type*} [Semiring K]
    (s : Finset α) (f : α → Polynomial K) (k : ℕ) :
    (∑ a ∈ s, f a).coeff k = ∑ a ∈ s, (f a).coeff k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]
private theorem linear_prod_deg_and_top {ι : Type*} {K : Type*} [CommRing K]
    (s : Finset ι) (c d : ι → K) : (∏ i ∈ s, (C (c i) + C (d i) * X)).natDegree ≤ s.card ∧
      (∏ i ∈ s, (C (c i) + C (d i) * X)).coeff s.card = ∏ i ∈ s, d i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons]
    set P := ∏ i ∈ s, (C (c i) + C (d i) * X)
    have hdx : (C (d a) * X).natDegree ≤ 1 :=
      le_trans Polynomial.natDegree_mul_le (by simpa using Polynomial.natDegree_X_le)
    have hlin : (C (c a) + C (d a) * X).natDegree ≤ 1 :=
      Polynomial.natDegree_add_le_of_degree_le (by simp) hdx
    refine ⟨le_trans Polynomial.natDegree_mul_le (by omega), ?_⟩
    have hc0 : P.coeff (s.card + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ih.1)
    rw [mul_comm, mul_add, coeff_add, coeff_mul_C, hc0, zero_mul, zero_add,
      ← mul_assoc, coeff_mul_X, coeff_mul_C, ih.2, mul_comm]
private theorem det_perm_prod_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K]
    (A : Matrix ι ι K) (σ : Equiv.Perm ι) :
    (∏ i : ι, ((1 : Matrix ι ι (Polynomial K)) - (X : Polynomial K) • A.map C) (σ i) i) =
      ∏ i : ι, (C ((1 : Matrix ι ι K) (σ i) i) + C (-A (σ i) i) * X) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : σ i = i
  · rw [hij]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, C_1, C_neg, mul_neg, sub_eq_add_neg, mul_comm]
  · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, map_zero, C_neg, mul_neg, zero_sub, zero_add, mul_comm]
@[scoped simp]
theorem eval_zero_recipDetPoly {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K]
    (A : Matrix ι ι K) : (recipDetPoly A).eval 0 = 1 := by
  unfold recipDetPoly
  rw [← coe_evalRingHom, RingHom.map_det, map_sub, map_one]
  have hzero : (evalRingHom (0 : K)).mapMatrix ((X : Polynomial K) • A.map C) = 0 := by
    ext i j
    simp
  rw [hzero, sub_zero, Matrix.det_one]
@[scoped simp]
theorem coeff_zero_recipDetPoly {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K]
    (A : Matrix ι ι K) : (recipDetPoly A).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_recipDetPoly]
theorem recipDetPoly_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K]
    [Nontrivial K] (A : Matrix ι ι K) : recipDetPoly A ≠ 0 := fun hzero => by
  have h0 := coeff_zero_recipDetPoly A
  rw [hzero, Polynomial.coeff_zero] at h0
  exact zero_ne_one h0
theorem recipDetPoly_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K]
    (d : ι → K) : recipDetPoly (Matrix.diagonal d) = ∏ i : ι, (1 - C (d i) * X) := by
  unfold recipDetPoly
  have hdiag : (1 : Matrix ι ι (Polynomial K)) - (X : Polynomial K) • (Matrix.diagonal d).map C =
      Matrix.diagonal (fun i => 1 - C (d i) * X) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul, mul_comm]
    · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  rw [hdiag, Matrix.det_diagonal]
@[scoped simp]
theorem recipDetPoly_one {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K] :
    recipDetPoly (1 : Matrix ι ι K) = (1 - X) ^ Fintype.card ι := by
  rw [← Matrix.diagonal_one, recipDetPoly_diagonal, Finset.prod_const, Finset.card_univ,
    C_1, one_mul]
theorem natDegree_recipDetPoly_le {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K]
    (A : Matrix ι ι K) : (recipDetPoly A).natDegree ≤ Fintype.card ι := by
  unfold recipDetPoly
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [det_perm_prod_eq A σ]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hpos | hneg
  · rw [hpos, one_smul, ← Finset.card_univ]
    exact (linear_prod_deg_and_top Finset.univ _ _).1
  · rw [hneg, Units.neg_smul, one_smul, Polynomial.natDegree_neg, ← Finset.card_univ]
    exact (linear_prod_deg_and_top Finset.univ _ _).1
theorem coeff_card_recipDetPoly {ι : Type*} [DecidableEq ι] [Fintype ι] {K : Type*} [CommRing K]
    (A : Matrix ι ι K) :
    (recipDetPoly A).coeff (Fintype.card ι) = (-1) ^ Fintype.card ι * A.det := by
  unfold recipDetPoly
  rw [Matrix.det_apply, Matrix.det_apply, sum_coeff_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change (Equiv.Perm.sign σ •
    ∏ i : ι, ((1 : Matrix ι ι (Polynomial K)) - (X : Polynomial K) • A.map C) (σ i) i).coeff
      (Fintype.card ι) = (-1) ^ Fintype.card ι * (Equiv.Perm.sign σ • ∏ i : ι, A (σ i) i)
  rw [det_perm_prod_eq A σ]
  have htop := (linear_prod_deg_and_top (Finset.univ : Finset ι)
    (fun i => (1 : Matrix ι ι K) (σ i) i) (fun i => -A (σ i) i)).2
  rw [Finset.card_univ] at htop
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hpos | hneg
  · rw [hpos, one_smul, one_smul, htop, Finset.prod_neg, Finset.card_univ]
  · rw [hneg, Units.neg_smul, one_smul, Units.neg_smul, one_smul, Polynomial.coeff_neg,
      htop, Finset.prod_neg, Finset.card_univ]
    ring
theorem recipDetPoly_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K]
    (c : K) (A : Matrix ι ι K) : recipDetPoly (c • A) = (recipDetPoly A).comp (C c * X) := by
  unfold recipDetPoly
  change (1 - (X : Polynomial K) • (c • A).map C).det =
    Polynomial.compRingHom (C c * X) ((1 - (X : Polynomial K) • A.map C).det)
  rw [RingHom.map_det, map_sub, map_one]
  congr 2
  refine Matrix.ext fun i j => ?_
  change X * C (c * A i j) = (X * C (A i j)).comp (C c * X)
  simp only [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.C_comp, C_mul]
  ring
private theorem toMatrix_toLin_std {n : ℕ} {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K) :
    LinearMap.toMatrix (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) A.toLin' = A := by
  ext i j
  simp [Matrix.toLin'_apply, Matrix.mulVec_single]
/-- **Basis and Linear-Equivalence Invariance of $\det(I - X f)$.** -/
theorem recipDetPoly_equiv_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {K : Type*} [Field K]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (b₁ : Module.Basis ι₁ K M₁) (b₂ : Module.Basis ι₂ K M₂)
    (e : M₁ ≃ₗ[K] M₂) (f₁ : Module.End K M₁) (f₂ : Module.End K M₂)
    (hcomm : ∀ v : M₁, e (f₁ v) = f₂ (e v)) : recipDetPoly (LinearMap.toMatrix b₁ b₁ f₁) =
      recipDetPoly (LinearMap.toMatrix b₂ b₂ f₂) := by
  have heq_f : f₁ = e.symm.toLinearMap.comp (f₂.comp e.toLinearMap) := by
    ext v
    exact (e.symm_apply_apply (f₁ v)).symm.trans (congrArg e.symm (hcomm v))
  let eIdx : ι₁ ≃ ι₂ := Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis b₁, ← Module.finrank_eq_card_basis b₂,
      LinearEquiv.finrank_eq e])
  let b₁' : Module.Basis ι₂ K M₁ := b₁.reindex eIdx
  have hreindex : recipDetPoly (LinearMap.toMatrix b₁ b₁ f₁) =
      recipDetPoly (LinearMap.toMatrix b₁' b₁' f₁) := by
    unfold recipDetPoly
    rw [show (1 : Matrix ι₂ ι₂ (Polynomial K)) -
        (X : Polynomial K) • (LinearMap.toMatrix b₁' b₁' f₁).map C =
        Matrix.reindex eIdx eIdx ((1 : Matrix ι₁ ι₁ (Polynomial K)) -
          (X : Polynomial K) • (LinearMap.toMatrix b₁ b₁ f₁).map C) by
      ext i j
      simp [b₁', LinearMap.toMatrix_apply, Matrix.one_apply], Matrix.det_reindex_self]
  rw [hreindex]
  let μ : Matrix ι₂ ι₂ K →+* Matrix ι₂ ι₂ (Polynomial K) := Polynomial.C.mapMatrix
  let P : Matrix ι₂ ι₂ K := LinearMap.toMatrix b₁' b₂ e.toLinearMap
  let Q : Matrix ι₂ ι₂ K := LinearMap.toMatrix b₂ b₁' e.symm.toLinearMap
  have hQPc : μ Q * μ P = 1 := by
    rw [← map_mul, ← LinearMap.toMatrix_comp, e.symm_comp, LinearMap.toMatrix_id, map_one]
  have hA : LinearMap.toMatrix b₁' b₁' f₁ = Q * LinearMap.toMatrix b₂ b₂ f₂ * P := by
    rw [heq_f, LinearMap.toMatrix_comp b₁' b₂ b₁', LinearMap.toMatrix_comp b₁' b₂ b₂, mul_assoc]
  unfold recipDetPoly
  change (1 - (X : Polynomial K) • μ (LinearMap.toMatrix b₁' b₁' f₁)).det =
    (1 - (X : Polynomial K) • μ (LinearMap.toMatrix b₂ b₂ f₂)).det
  rw [hA, map_mul, map_mul, show 1 - (X : Polynomial K) •
      (μ Q * μ (LinearMap.toMatrix b₂ b₂ f₂) * μ P) =
      μ Q * (1 - (X : Polynomial K) • μ (LinearMap.toMatrix b₂ b₂ f₂)) * μ P by
    rw [mul_sub, sub_mul, mul_one, hQPc, mul_smul_comm, smul_mul_assoc],
    Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hQPc, Matrix.det_one, one_mul]

end RecipDet

/-! ### 2. Unipotent-Inertia Weil-Deligne Pairs and Monodromy Degree Drop -/

section WeilDeligne

/-- Unipotent-inertia (monodromy-only) Weil-Deligne pair $(\Phi, N)$ of rank $n$ over $K$
at residue cardinality $q_v$, without an explicit finite-image inertia action or
Frobenius-semisimplicity condition. -/
@[scoped ext]
structure WeilDelignePair (n : ℕ) (K : Type*) where
  /-- Residue field cardinality $q_v$. -/
  qv : ℕ
  /-- Geometric Frobenius operator $\Phi \in M_n(K)$. -/
  frob : Matrix (Fin n) (Fin n) K
  /-- Monodromy endomorphism $N \in M_n(K)$. -/
  monodromy : Matrix (Fin n) (Fin n) K
/-- Twist of a Weil-Deligne pair by an unramified character scalar $\chi(\varpi_v) \in K$. -/
def twistFrob {n : ℕ} {K : Type*} [Semiring K] (χ : K) (W : WeilDelignePair n K) :
    WeilDelignePair n K := ⟨W.qv, χ • W.frob, W.monodromy⟩
/-- Monodromy-invariant kernel subspace $\ker N \le K^n$. -/
def inertKer {n : ℕ} {K : Type*} [CommRing K] (W : WeilDelignePair n K) :
    Submodule K (Fin n → K) := LinearMap.ker W.monodromy.toLin'
@[scoped simp]
theorem mem_inertKer_iff {n : ℕ} {K : Type*} [CommRing K]
    {W : WeilDelignePair n K} {v : Fin n → K} :
    v ∈ inertKer W ↔ W.monodromy.mulVec v = 0 := Iff.rfl
/-- Restricted geometric Frobenius endomorphism on $\ker N$. -/
noncomputable def inertFrobEndo {n : ℕ} {K : Type*} [CommRing K]
    (W : WeilDelignePair n K) : Module.End K (inertKer W) := by
  classical
  exact if h : ∀ x ∈ inertKer W, W.frob.toLin' x ∈ inertKer W then W.frob.toLin'.restrict h else 0
/-- Reciprocal local Euler polynomial $P(X) = \det(I - X \Phi|_{\ker N}) \in K[X]$. -/
noncomputable def eulerRecipPoly {n : ℕ} {K : Type*} [Field K]
    (W : WeilDelignePair n K) : Polynomial K :=
  recipDetPoly (LinearMap.toMatrix (Module.finBasis K (inertKer W))
    (Module.finBasis K (inertKer W)) (inertFrobEndo W))
/-- Monodromy-only Weil-Deligne axioms for a unipotent-inertia pair $(\Phi, N)$:
$q_v \ge 2$, $\det \Phi \in K^\times$, $N^n = 0$, and $q_v (\Phi N) = N \Phi$.
Frobenius semisimplicity and a finite-image inertia action are not assumed. -/
def IsWeilDeligne {n : ℕ} {K : Type*} [CommRing K] (W : WeilDelignePair n K) : Prop :=
  2 ≤ W.qv ∧ IsUnit W.frob.det ∧ W.monodromy ^ n = 0 ∧
    (W.qv : K) • (W.frob * W.monodromy) = W.monodromy * W.frob
/-- Predicate for a Weil-Deligne pair with nontrivial monodromy ($N \neq 0$, i.e.,
unipotently ramified). -/
def IsRamifiedPair {n : ℕ} {K : Type*} [CommRing K] (W : WeilDelignePair n K) : Prop :=
  IsWeilDeligne W ∧ W.monodromy ≠ 0
/-- Predicate for a monodromy-trivial Weil-Deligne pair ($N = 0$, i.e., unramified in the
unipotent-inertia model). -/
def IsUnramifiedPair {n : ℕ} {K : Type*} [CommRing K] (W : WeilDelignePair n K) : Prop :=
  IsWeilDeligne W ∧ W.monodromy = 0
theorem frob_mem_inertKer {n : ℕ} {K : Type*} [CommRing K]
    {W : WeilDelignePair n K} (hW : IsWeilDeligne W) {v : Fin n → K} (hv : v ∈ inertKer W) :
    W.frob.toLin' v ∈ inertKer W := by
  rw [mem_inertKer_iff] at hv ⊢
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← hW.2.2.2,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, smul_zero]
theorem coe_inertFrobEndo_apply {n : ℕ} {K : Type*} [CommRing K]
    {W : WeilDelignePair n K} (hW : IsWeilDeligne W) (v : inertKer W) :
    (inertFrobEndo W v : Fin n → K) = W.frob.mulVec v.1 := by
  unfold inertFrobEndo
  split_ifs with h
  · rfl
  · exact absurd (fun _ hx => frob_mem_inertKer hW hx) h
theorem isWeilDeligne_twistFrob {n : ℕ} {K : Type*} [Field K]
    {χ : K} (hχ : χ ≠ 0) {W : WeilDelignePair n K} (hW : IsWeilDeligne W) :
    IsWeilDeligne (twistFrob χ W) := by
  refine ⟨hW.1, ?_, hW.2.2.1, ?_⟩
  · change IsUnit (χ • W.frob).det
    rw [Matrix.det_smul, Fintype.card_fin]
    exact IsUnit.mul (IsUnit.pow n (Ne.isUnit hχ)) hW.2.1
  · change (W.qv : K) • ((χ • W.frob) * W.monodromy) = W.monodromy * (χ • W.frob)
    rw [smul_mul_assoc, mul_smul_comm, smul_comm (W.qv : K) χ, hW.2.2.2]
private theorem monodromy_pow_comm_frob {n : ℕ} {K : Type*} [CommRing K]
    {W : WeilDelignePair n K} (hW : IsWeilDeligne W) (k : ℕ) :
    ((W.qv : K) ^ k) • (W.frob * W.monodromy ^ k) = W.monodromy ^ k * W.frob := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ((W.qv : K) ^ (k + 1)) • (W.frob * W.monodromy ^ (k + 1))
          = (W.qv : K) • (((W.qv : K) ^ k • (W.frob * W.monodromy ^ k)) * W.monodromy) := by
            rw [pow_succ, pow_succ, mul_comm ((W.qv : K) ^ k), mul_smul,
              ← mul_assoc, smul_mul_assoc]
      _ = W.monodromy ^ k * ((W.qv : K) • (W.frob * W.monodromy)) := by
            rw [ih, mul_assoc, mul_smul_comm]
      _ = W.monodromy ^ (k + 1) * W.frob := by rw [hW.2.2.2, ← mul_assoc, ← pow_succ]
/-- **Tate-Deligne Monodromy Trace Vanishing.** Every positive power of $N$ has trace $0$. -/
theorem trace_monodromy_pow_eq_zero {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {W : WeilDelignePair n K} (hW : IsWeilDeligne W) {k : ℕ} (hk : 1 ≤ k) :
    (W.monodromy ^ k).trace = 0 := by
  have htr := congrArg Matrix.trace (show ((W.qv : K) ^ k) •
      (W.frob * W.monodromy ^ k * W.frob⁻¹) = W.monodromy ^ k by
    rw [← smul_mul_assoc, monodromy_pow_comm_frob hW k, mul_assoc,
      Matrix.mul_nonsing_inv W.frob hW.2.1, mul_one])
  rw [Matrix.trace_smul, Matrix.trace_mul_cycle W.frob (W.monodromy ^ k) W.frob⁻¹,
    Matrix.nonsing_inv_mul W.frob hW.2.1, one_mul, smul_eq_mul] at htr
  have hpow_ne : (W.qv : K) ^ k - 1 ≠ 0 := fun hsub0 => by
    have hgt : 1 < W.qv ^ k := Nat.one_lt_pow (by omega) hW.1
    have hpow_eq : ((W.qv ^ k : ℕ) : K) = ((1 : ℕ) : K) := by
      rw [Nat.cast_pow, Nat.cast_one]
      exact sub_eq_zero.mp hsub0
    have h1 := Nat.cast_injective hpow_eq
    omega
  exact (mul_eq_zero.mp (by linear_combination htr)).resolve_left hpow_ne
@[scoped simp]
theorem coeff_zero_eulerRecipPoly {n : ℕ} {K : Type*} [Field K] (W : WeilDelignePair n K) :
    (eulerRecipPoly W).coeff 0 = 1 := coeff_zero_recipDetPoly _
@[scoped simp]
theorem eval_zero_eulerRecipPoly {n : ℕ} {K : Type*} [Field K] (W : WeilDelignePair n K) :
    (eulerRecipPoly W).eval 0 = 1 := eval_zero_recipDetPoly _
theorem eulerRecipPoly_ne_zero {n : ℕ} {K : Type*} [Field K] (W : WeilDelignePair n K) :
    eulerRecipPoly W ≠ 0 := recipDetPoly_ne_zero _
theorem natDegree_eulerRecipPoly_le {n : ℕ} {K : Type*} [Field K] (W : WeilDelignePair n K) :
    (eulerRecipPoly W).natDegree ≤ Module.finrank K (inertKer W) := by
  simpa [eulerRecipPoly, Fintype.card_fin] using
    natDegree_recipDetPoly_le (LinearMap.toMatrix (Module.finBasis K (inertKer W))
      (Module.finBasis K (inertKer W)) (inertFrobEndo W))
theorem finrank_inertKer_le {n : ℕ} {K : Type*} [Field K] (W : WeilDelignePair n K) :
    Module.finrank K (inertKer W) ≤ n :=
  (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun K)
theorem eulerRecipPoly_of_monodromy_zero {n : ℕ} {K : Type*} [Field K]
    {W : WeilDelignePair n K} (h0 : W.monodromy = 0) :
    eulerRecipPoly W = recipDetPoly W.frob := by
  have hker_top : inertKer W = ⊤ := LinearMap.ker_eq_top.mpr (by rw [h0, map_zero])
  let eTop : inertKer W ≃ₗ[K] (Fin n → K) :=
    (LinearEquiv.ofEq (inertKer W) ⊤ hker_top).trans Submodule.topEquiv
  have hcomm : ∀ v : inertKer W, eTop (inertFrobEndo W v) = W.frob.toLin' (eTop v) := fun v => by
    unfold inertFrobEndo
    split_ifs with h
    · rfl
    · exact absurd (fun x _ => by rw [mem_inertKer_iff, h0, Matrix.zero_mulVec]) h
  unfold eulerRecipPoly
  rw [recipDetPoly_equiv_eq (Module.finBasis K (inertKer W)) (Pi.basisFun K (Fin n))
    eTop (inertFrobEndo W) W.frob.toLin' hcomm, toMatrix_toLin_std]
theorem natDegree_eq_of_unramified {n : ℕ} {K : Type*} [Field K]
    {W : WeilDelignePair n K} (hU : IsUnramifiedPair W) : (eulerRecipPoly W).natDegree = n := by
  rw [eulerRecipPoly_of_monodromy_zero hU.2]
  refine le_antisymm (by simpa [Fintype.card_fin] using natDegree_recipDetPoly_le W.frob)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  have htop := coeff_card_recipDetPoly W.frob
  rw [Fintype.card_fin] at htop
  rw [htop]
  exact mul_ne_zero (pow_ne_zero n (by norm_num)) (IsUnit.ne_zero hU.1.2.1)
theorem finrank_inertKer_lt_of_ne_zero {n : ℕ} {K : Type*} [Field K]
    {W : WeilDelignePair n K} (hN : W.monodromy ≠ 0) : Module.finrank K (inertKer W) < n := by
  have hlt_top : inertKer W < ⊤ := lt_top_iff_ne_top.mpr fun htop =>
    hN (Matrix.toLin'.injective ((LinearMap.ker_eq_top.mp htop).trans (map_zero _).symm))
  exact (Submodule.finrank_lt_finrank_of_lt hlt_top).trans_eq
    ((finrank_top K (Fin n → K)).trans (Module.finrank_fin_fun K))
/-- **Monodromy Degree-Drop Theorem.** Every pair with $N \neq 0$ satisfies $\deg P(X) < n$. -/
theorem natDegree_lt_of_ramified {n : ℕ} {K : Type*} [Field K]
    {W : WeilDelignePair n K} (hR : IsRamifiedPair W) : (eulerRecipPoly W).natDegree < n :=
  lt_of_le_of_lt (natDegree_eulerRecipPoly_le W) (finrank_inertKer_lt_of_ne_zero hR.2)
/-- **Exact Monodromy Degree Dichotomy.** $\deg P(X) = n$ holds if and only if $N = 0$. -/
theorem natDegree_eq_iff_monodromy_zero {n : ℕ} {K : Type*} [Field K]
    {W : WeilDelignePair n K} (hW : IsWeilDeligne W) :
    (eulerRecipPoly W).natDegree = n ↔ W.monodromy = 0 :=
  ⟨fun hdeg => by
    by_contra hne
    exact absurd hdeg (ne_of_lt (natDegree_lt_of_ramified ⟨hW, hne⟩)),
    fun h0 => natDegree_eq_of_unramified ⟨hW, h0⟩⟩
theorem eulerRecipPoly_twistFrob {n : ℕ} {K : Type*} [Field K]
    {χ : K} (hχ : χ ≠ 0) {W : WeilDelignePair n K} (hW : IsWeilDeligne W) :
    eulerRecipPoly (twistFrob χ W) = (eulerRecipPoly W).comp (C χ * X) := by
  have hendo : inertFrobEndo (twistFrob χ W) = χ • inertFrobEndo W := by
    ext v i
    have hvW := coe_inertFrobEndo_apply hW v
    have hvT := coe_inertFrobEndo_apply (isWeilDeligne_twistFrob hχ hW) v
    change (inertFrobEndo (twistFrob χ W) v : Fin n → K) i =
      (χ • (inertFrobEndo W v : Fin n → K)) i
    rw [hvT]
    change ((χ • W.frob).mulVec v.1) i = (χ • (inertFrobEndo W v : Fin n → K)) i
    rw [hvW, Matrix.smul_mulVec]
  unfold eulerRecipPoly
  change recipDetPoly (LinearMap.toMatrix (Module.finBasis K (inertKer W))
      (Module.finBasis K (inertKer W)) (inertFrobEndo (twistFrob χ W))) =
    (recipDetPoly (LinearMap.toMatrix (Module.finBasis K (inertKer W))
      (Module.finBasis K (inertKer W)) (inertFrobEndo W))).comp (C χ * X)
  rw [hendo, map_smul, recipDetPoly_smul]

end WeilDeligne

/-! ### 3. Local Euler/Epsilon/Gamma Triples and Tempered Coprimality Recovery -/

section EulerTriples

/-- Local Euler, epsilon, and gamma triple $(P, P^\vee, \varepsilon_0, c)$ over $K$ at $q_v$. -/
@[scoped ext]
structure EulerTriple (K : Type*) [Semiring K] where
  /-- Residue field cardinality $q_v$. -/
  qv : ℕ
  /-- Reciprocal local Euler polynomial $P(X) \in K[X]$. -/
  eulerPoly : Polynomial K
  /-- Dual reciprocal local Euler polynomial $P^\vee(X) \in K[X]$. -/
  dualPoly : Polynomial K
  /-- Root number scalar $\varepsilon_0 \in K$. -/
  epsRoot : K
  /-- Conductor exponent $c \in \mathbb{N}$. -/
  conductorExp : ℕ
/-- Monomial local $\varepsilon$-factor $\varepsilon(X) = \varepsilon_0 X^c \in K[X]$. -/
noncomputable def epsMonom {K : Type*} [Semiring K] (T : EulerTriple K) : Polynomial K :=
  Polynomial.C T.epsRoot * Polynomial.X ^ T.conductorExp
@[scoped simp]
theorem eval_epsMonom {K : Type*} [CommSemiring K] (T : EulerTriple K) (x : K) :
    (epsMonom T).eval x = T.epsRoot * x ^ T.conductorExp := by simp [epsMonom]
/-- Functional-equation reflected argument $q_v^{-1} x^{-1}$. -/
def dualArg {K : Type*} [Field K] (qv : ℕ) (x : K) : K := (qv : K)⁻¹ * x⁻¹
/-- Local $L$-value $L(x) = P(x)^{-1}$. -/
def localLVal {K : Type*} [Field K] (T : EulerTriple K) (x : K) : K := (T.eulerPoly.eval x)⁻¹
/-- Contragredient local $L$-value $L^\vee(q_v^{-1} x^{-1}) = P^\vee(q_v^{-1} x^{-1})^{-1}$. -/
def dualLVal {K : Type*} [Field K] (T : EulerTriple K) (x : K) : K :=
  (T.dualPoly.eval (dualArg T.qv x))⁻¹
/-- Local $\gamma$-value $\gamma(x) = \varepsilon(x) P(x) P^\vee(q_v^{-1} x^{-1})^{-1}$. -/
noncomputable def gammaVal {K : Type*} [Field K] (T : EulerTriple K) (x : K) : K :=
  (epsMonom T).eval x * T.eulerPoly.eval x * (T.dualPoly.eval (dualArg T.qv x))⁻¹
/-- Reflected dual polynomial $\widetilde{P}^\vee(X) = X^{\deg P^\vee} P^\vee(q_v^{-1} X^{-1})$. -/
noncomputable def dualReflectedPoly {K : Type*} [Field K] (qv : ℕ) (P : Polynomial K) :
    Polynomial K := (P.comp (C (qv : K)⁻¹ * X)).reverse
@[scoped simp]
theorem dualReflectedPoly_mul {K : Type*} [Field K] (qv : ℕ) (P Q : Polynomial K) :
    dualReflectedPoly qv (P * Q) = dualReflectedPoly qv P * dualReflectedPoly qv Q := by
  unfold dualReflectedPoly
  rw [Polynomial.mul_comp, Polynomial.reverse_mul_of_domain]
/-- Cleared polynomial numerator $\varepsilon_0 X^{c + \deg P^\vee} P(X)$ of $\gamma(X)$. -/
noncomputable def gammaNumerPoly {K : Type*} [Field K] (T : EulerTriple K) : Polynomial K :=
  C T.epsRoot * X ^ (T.conductorExp + T.dualPoly.natDegree) * T.eulerPoly
/-- Cleared monic polynomial denominator $\widetilde{P}^\vee(X)$ of $\gamma(X)$. -/
noncomputable def gammaDenomPoly {K : Type*} [Field K] (T : EulerTriple K) : Polynomial K :=
  dualReflectedPoly T.qv T.dualPoly
/-- Unramified character twist $X \mapsto \alpha X$ of a local Euler triple. -/
noncomputable def twistTriple {K : Type*} [Field K] (α : K) (T : EulerTriple K) : EulerTriple K :=
  ⟨T.qv, T.eulerPoly.comp (C α * X), T.dualPoly.comp (C α⁻¹ * X),
    T.epsRoot * α ^ T.conductorExp, T.conductorExp⟩
/-- Normalization predicate: $q_v \ge 2$, $P(0) = 1$, $P^\vee(0) = 1$, $\varepsilon_0 \neq 0$. -/
def IsNormalizedTriple {K : Type*} [Field K] (T : EulerTriple K) : Prop :=
  2 ≤ T.qv ∧ T.eulerPoly.coeff 0 = 1 ∧ T.dualPoly.coeff 0 = 1 ∧ T.epsRoot ≠ 0
/-- Tempered coprimality predicate: normalized triple with $\gcd(P, \widetilde{P}^\vee) = 1$. -/
def IsTemperedTriple {K : Type*} [Field K] (T : EulerTriple K) : Prop :=
  IsNormalizedTriple T ∧ IsCoprime T.eulerPoly (gammaDenomPoly T)
/-- Pointwise $\gamma$-equality on all punctured non-polar points $x \in K^\times$. -/
def HasSameGamma {K : Type*} [Field K] (T₁ T₂ : EulerTriple K) : Prop := T₁.qv = T₂.qv ∧
    ∀ x : K, x ≠ 0 → T₁.eulerPoly.eval x ≠ 0 → T₂.eulerPoly.eval x ≠ 0 →
      T₁.dualPoly.eval (dualArg T₁.qv x) ≠ 0 → T₂.dualPoly.eval (dualArg T₂.qv x) ≠ 0 →
      gammaVal T₁ x = gammaVal T₂ x
private theorem ne_zero_of_coeff_zero_one {K : Type*} [Semiring K] [Nontrivial K]
    {P : Polynomial K} (h0 : P.coeff 0 = 1) : P ≠ 0 := fun hP => by
  rw [hP, Polynomial.coeff_zero] at h0
  exact zero_ne_one h0
theorem gammaVal_twistTriple {K : Type*} [Field K] [CharZero K]
    {α : K} (hα : α ≠ 0) (T : EulerTriple K) {x : K} (hq : 2 ≤ T.qv) (hx : x ≠ 0) :
    gammaVal (twistTriple α T) x = gammaVal T (α * x) := by
  have hqv_ne : (T.qv : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdual_arg : α⁻¹ * dualArg T.qv x = dualArg T.qv (α * x) := by
    unfold dualArg
    field_simp [hqv_ne, hα, hx]
  unfold gammaVal twistTriple
  simp only [eval_epsMonom, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, hdual_arg, mul_pow, mul_assoc]
private theorem coeff_comp_scale {K : Type*} [Field K] (c : K) (P : Polynomial K) (j : ℕ) :
    (P.comp (C c * X)).coeff j = P.coeff j * c ^ j := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.add_comp, coeff_add, coeff_add, hp, hq, add_mul]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
    simp only [C_mul_X_pow_eq_monomial, coeff_monomial]
    by_cases hnj : n = j
    · subst hnj
      simp
    · simp [hnj]
private theorem natDegree_comp_scale {K : Type*} [Field K]
    {c : K} (hc : c ≠ 0) (P : Polynomial K) : (P.comp (C c * X)).natDegree = P.natDegree := by
  by_cases hP : P = 0
  · subst hP
    simp
  · refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_)
      (Polynomial.le_natDegree_of_ne_zero ?_)
    · rw [coeff_comp_scale, Polynomial.coeff_eq_zero_of_natDegree_lt hN, zero_mul]
    · rw [coeff_comp_scale]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP) (pow_ne_zero _ hc)
private theorem natDegree_reverse_le_self {K : Type*} [Semiring K] (Q : Polynomial K) :
    Q.reverse.natDegree ≤ Q.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
  rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt hN]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hN
theorem dualReflectedPoly_props {K : Type*} [Field K] [CharZero K]
    {qv : ℕ} (hq : 2 ≤ qv) {P : Polynomial K} (hP0 : P.coeff 0 = 1) :
    (dualReflectedPoly qv P).Monic ∧ (dualReflectedPoly qv P).natDegree = P.natDegree ∧
      (dualReflectedPoly qv P).coeff 0 ≠ 0 := by
  have hqinv_ne : (qv : K)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  unfold dualReflectedPoly
  set Q := P.comp (C (qv : K)⁻¹ * X)
  have hQdeg : Q.natDegree = P.natDegree := natDegree_comp_scale hqinv_ne P
  have hrev_top : Q.reverse.coeff P.natDegree = 1 := by
    rw [Polynomial.coeff_reverse, hQdeg, Polynomial.revAt_le (le_refl _), Nat.sub_self,
      coeff_comp_scale, pow_zero, mul_one, hP0]
  have hrev_deg : Q.reverse.natDegree = P.natDegree :=
    le_antisymm (hQdeg ▸ natDegree_reverse_le_self Q)
      (Polynomial.le_natDegree_of_ne_zero (hrev_top.symm ▸ one_ne_zero))
  refine ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hrev_deg, hrev_top], hrev_deg, ?_⟩
  rw [Polynomial.coeff_reverse, Polynomial.revAt_zero, hQdeg, coeff_comp_scale]
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (ne_zero_of_coeff_zero_one hP0))
    (pow_ne_zero _ hqinv_ne)
theorem eval_dualReflectedPoly {K : Type*} [Field K] [CharZero K]
    {qv : ℕ} (hq : 2 ≤ qv) (P : Polynomial K) {x : K} (hx : x ≠ 0) :
    (dualReflectedPoly qv P).eval x = x ^ P.natDegree * P.eval (dualArg qv x) := by
  have hqinv_ne : (qv : K)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  unfold dualReflectedPoly dualArg
  set Q := P.comp (C (qv : K)⁻¹ * X)
  have hQdeg : Q.natDegree = P.natDegree := natDegree_comp_scale hqinv_ne P
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hQdeg ▸ natDegree_reverse_le_self Q)),
    show P.eval ((qv : K)⁻¹ * x⁻¹) = Q.eval x⁻¹ by simp [Q, Polynomial.eval_comp],
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_of_eq hQdeg)),
    Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hrev_coeff : Q.reverse.coeff (P.natDegree - j) = Q.coeff j := by
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by omega), hQdeg, Nat.sub_sub_self hle]
  have hpow : x ^ P.natDegree * (x⁻¹) ^ j = x ^ (P.natDegree - j) := by
    rw [show x ^ P.natDegree = x ^ (P.natDegree - j) * x ^ j by
      rw [← pow_add, Nat.sub_add_cancel hle], mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hx, one_pow, mul_one]
  rw [Nat.succ_sub_one, hrev_coeff, ← hpow]
  ring
theorem gammaVal_mul_denom_eq_numer {K : Type*} [Field K] [CharZero K]
    (T : EulerTriple K) (hq : 2 ≤ T.qv) {x : K} (hx : x ≠ 0)
    (hPd : T.dualPoly.eval (dualArg T.qv x) ≠ 0) :
    gammaVal T x * (gammaDenomPoly T).eval x = (gammaNumerPoly T).eval x := by
  unfold gammaVal gammaDenomPoly gammaNumerPoly
  rw [eval_dualReflectedPoly hq T.dualPoly hx]
  simp only [eval_epsMonom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, pow_add]
  field_simp [hPd]
/-- **Local Functional Equation Identity.** -/
theorem dualLVal_mul_eps_eq_gamma_mul_L {K : Type*} [Field K] [CharZero K]
    (T : EulerTriple K) {x : K} (hq : 2 ≤ T.qv) (hx : x ≠ 0)
    (hP : T.eulerPoly.eval x ≠ 0) (hPd : T.dualPoly.eval (dualArg T.qv x) ≠ 0) :
    dualLVal T x * (epsMonom T).eval x = gammaVal T x * localLVal T x := by
  have hden : (gammaDenomPoly T).eval x ≠ 0 := by
    unfold gammaDenomPoly
    rw [eval_dualReflectedPoly hq T.dualPoly hx]
    exact mul_ne_zero (pow_ne_zero _ hx) hPd
  apply mul_left_cancel₀ hden
  calc
    (gammaDenomPoly T).eval x * (dualLVal T x * (epsMonom T).eval x)
        = (gammaNumerPoly T).eval x * localLVal T x := by
          unfold gammaDenomPoly dualLVal gammaNumerPoly localLVal
          rw [eval_dualReflectedPoly hq T.dualPoly hx]
          simp only [eval_epsMonom, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X, pow_add]
          field_simp [hP, hPd]
    _ = gammaVal T x * (gammaDenomPoly T).eval x * localLVal T x := by
          rw [← gammaVal_mul_denom_eq_numer T hq hx hPd]
    _ = (gammaDenomPoly T).eval x * (gammaVal T x * localLVal T x) := by ring
theorem gamma_cross_poly_eq {K : Type*} [Field K] [CharZero K]
    {T₁ T₂ : EulerTriple K} (hN₁ : IsNormalizedTriple T₁) (hN₂ : IsNormalizedTriple T₂)
    (hγ : HasSameGamma T₁ T₂) :
    gammaNumerPoly T₁ * gammaDenomPoly T₂ = gammaNumerPoly T₂ * gammaDenomPoly T₁ := by
  set Δ := gammaNumerPoly T₁ * gammaDenomPoly T₂ - gammaNumerPoly T₂ * gammaDenomPoly T₁
  set B := X * T₁.eulerPoly * T₂.eulerPoly * gammaDenomPoly T₁ * gammaDenomPoly T₂
  have hB_ne : B ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero Polynomial.X_ne_zero (ne_zero_of_coeff_zero_one hN₁.2.1))
    (ne_zero_of_coeff_zero_one hN₂.2.1)) (dualReflectedPoly_props hN₁.1 hN₁.2.2.1).1.ne_zero)
    (dualReflectedPoly_props hN₂.1 hN₂.2.2.1).1.ne_zero
  have hprod_eval : ∀ x : K, (Δ * B).IsRoot x := fun x => by
    rw [Polynomial.IsRoot.def, Polynomial.eval_mul]
    by_cases hBx : B.eval x = 0
    · rw [hBx, mul_zero]
    · have hBmul : ((((x * T₁.eulerPoly.eval x) * T₂.eulerPoly.eval x) *
          (gammaDenomPoly T₁).eval x) * (gammaDenomPoly T₂).eval x) ≠ 0 := by simpa [B] using hBx
      have hB1234 := left_ne_zero_of_mul hBmul
      have hB123 := left_ne_zero_of_mul hB1234
      have hB12 := left_ne_zero_of_mul hB123
      have hx : x ≠ 0 := left_ne_zero_of_mul hB12
      have hPd₁x : T₁.dualPoly.eval (dualArg T₁.qv x) ≠ 0 := fun h0 => right_ne_zero_of_mul hB1234
        ((eval_dualReflectedPoly hN₁.1 T₁.dualPoly hx).trans (by rw [h0, mul_zero]))
      have hPd₂x : T₂.dualPoly.eval (dualArg T₂.qv x) ≠ 0 := fun h0 => right_ne_zero_of_mul hBmul
        ((eval_dualReflectedPoly hN₂.1 T₂.dualPoly hx).trans (by rw [h0, mul_zero]))
      have hsame := hγ.2 x hx (right_ne_zero_of_mul hB12) (right_ne_zero_of_mul hB123) hPd₁x hPd₂x
      rw [show Δ.eval x = 0 by
        simp only [Δ, Polynomial.eval_sub, Polynomial.eval_mul]
        rw [← gammaVal_mul_denom_eq_numer T₁ hN₁.1 hx hPd₁x,
          ← gammaVal_mul_denom_eq_numer T₂ hN₂.1 hx hPd₂x, hsame]
        ring, zero_mul]
  have hinf : {x : K | (Δ * B).IsRoot x}.Infinite :=
    (Set.infinite_range_of_injective Nat.cast_injective).mono fun x _ => hprod_eval x
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot (Δ * B) hinf)).resolve_right hB_ne)
private theorem eq_of_dvd_symm_coeff_zero_one {K : Type*} [Field K]
    {P₁ P₂ : Polynomial K} (h0₁ : P₁.coeff 0 = 1) (h0₂ : P₂.coeff 0 = 1)
    (h12 : P₁ ∣ P₂) (h21 : P₂ ∣ P₁) : P₁ = P₂ := by
  rcases h12 with ⟨U, hU⟩
  rcases h21 with ⟨V, hV⟩
  have hUV_one : U * V = 1 := mul_left_cancel₀ (ne_zero_of_coeff_zero_one h0₁)
    (by rw [← mul_assoc, ← hU, ← hV, mul_one])
  have hdeg_sum := Polynomial.natDegree_mul (left_ne_zero_of_mul_eq_one hUV_one)
    (right_ne_zero_of_mul_eq_one hUV_one)
  rw [hUV_one, Polynomial.natDegree_one] at hdeg_sum
  have hUc : U = C (U.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  rw [hUc] at hU
  have hc0 := congrArg (fun p => p.coeff 0) hU
  rw [h0₂, Polynomial.coeff_mul_C, h0₁, one_mul] at hc0
  rw [hU, ← hc0, C_1, mul_one]
private theorem dualPoly_eq_of_reflected_eq {K : Type*} [Field K] [CharZero K]
    {qv : ℕ} (hq : 2 ≤ qv) {P₁ P₂ : Polynomial K} (h0₁ : P₁.coeff 0 = 1) (h0₂ : P₂.coeff 0 = 1)
    (href : dualReflectedPoly qv P₁ = dualReflectedPoly qv P₂) : P₁ = P₂ := by
  have hqinv_ne : (qv : K)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hd : P₁.natDegree = P₂.natDegree := by
    rw [← (dualReflectedPoly_props hq h0₁).2.1, href, (dualReflectedPoly_props hq h0₂).2.1]
  have hQ₁ := natDegree_comp_scale hqinv_ne P₁
  have hQ₂ := natDegree_comp_scale hqinv_ne P₂
  ext j
  by_cases hj : j ≤ P₁.natDegree
  · have hcoeff := congrArg (fun p => p.coeff (P₁.natDegree - j)) href
    unfold dualReflectedPoly at hcoeff
    rw [Polynomial.coeff_reverse, Polynomial.coeff_reverse,
      Polynomial.revAt_le (by omega), Polynomial.revAt_le (by omega),
      hQ₁, hQ₂, ← hd, Nat.sub_sub_self hj, coeff_comp_scale, coeff_comp_scale] at hcoeff
    exact mul_right_cancel₀ (pow_ne_zero j hqinv_ne) hcoeff
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
private theorem not_lt_of_cross {K : Type*} [Field K]
    {m₁ m₂ : ℕ} {e₁ e₂ : K} {P₁ P₂ R₁ R₂ : Polynomial K}
    (he₁ : e₁ ≠ 0) (hP₁ : P₁.eval (0 : K) = 1) (hR₂ : R₂.eval (0 : K) ≠ 0)
    (hcross : C e₁ * X ^ m₁ * P₁ * R₂ = C e₂ * X ^ m₂ * P₂ * R₁) : ¬ m₁ < m₂ := fun hlt => by
  have hsplit : (X : Polynomial K) ^ m₂ = X ^ m₁ * X ^ (m₂ - m₁) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
  have hfactor : X ^ m₁ * (C e₁ * P₁ * R₂) = X ^ m₁ * (C e₂ * X ^ (m₂ - m₁) * P₂ * R₁) := by
    rw [hsplit] at hcross
    linear_combination hcross
  have hev := congrArg (Polynomial.eval (0 : K))
    (mul_left_cancel₀ (pow_ne_zero m₁ Polynomial.X_ne_zero) hfactor)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    zero_pow (show m₂ - m₁ ≠ 0 by omega), mul_zero, zero_mul, hP₁, mul_one] at hev
  exact mul_ne_zero he₁ hR₂ hev
private theorem dvd_of_reduced_coprime {K : Type*} [Field K]
    {e₁ e₂ : K} {P₁ P₂ R₁ R₂ : Polynomial K} (he₂ : e₂ ≠ 0) (hcop : IsCoprime P₁ R₁)
    (hred : C e₁ * P₁ * R₂ = C e₂ * P₂ * R₁) : P₁ ∣ P₂ := by
  have hdvd : P₁ ∣ R₁ * (C e₂ * P₂) := ⟨C e₁ * R₂, by linear_combination -hred⟩
  rcases hcop.dvd_of_dvd_mul_left hdvd with ⟨W, hW⟩
  refine ⟨C e₂⁻¹ * W, ?_⟩
  calc
    P₂ = C e₂⁻¹ * (C e₂ * P₂) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ he₂, C_1, one_mul]
    _ = C e₂⁻¹ * (P₁ * W) := by rw [hW]
    _ = P₁ * (C e₂⁻¹ * W) := by ring
/-- **Unique Recovery of Normalized Tempered Euler Triples from $\gamma_v$.** -/
theorem eq_of_tempered_hasSameGamma {K : Type*} [Field K] [CharZero K]
    {T₁ T₂ : EulerTriple K} (hT₁ : IsTemperedTriple T₁) (hT₂ : IsTemperedTriple T₂)
    (hγ : HasSameGamma T₁ T₂) : T₁ = T₂ := by
  have hcross := gamma_cross_poly_eq hT₁.1 hT₂.1 hγ
  unfold gammaNumerPoly at hcross
  set m₁ := T₁.conductorExp + T₁.dualPoly.natDegree
  set m₂ := T₂.conductorExp + T₂.dualPoly.natDegree
  have hR₁ := dualReflectedPoly_props hT₁.1.1 hT₁.1.2.2.1
  have hR₂ := dualReflectedPoly_props hT₂.1.1 hT₂.1.2.2.1
  have hnlt₁ := not_lt_of_cross hT₁.1.2.2.2
    (by rw [← Polynomial.coeff_zero_eq_eval_zero, hT₁.1.2.1])
    (Polynomial.coeff_zero_eq_eval_zero (gammaDenomPoly T₂) ▸ hR₂.2.2) hcross
  have hnlt₂ := not_lt_of_cross hT₂.1.2.2.2
    (by rw [← Polynomial.coeff_zero_eq_eval_zero, hT₂.1.2.1])
    (Polynomial.coeff_zero_eq_eval_zero (gammaDenomPoly T₁) ▸ hR₁.2.2) hcross.symm
  have hm_eq : m₁ = m₂ := by omega
  have hreduced : C T₁.epsRoot * T₁.eulerPoly * gammaDenomPoly T₂ =
      C T₂.epsRoot * T₂.eulerPoly * gammaDenomPoly T₁ := by
    apply mul_left_cancel₀ (pow_ne_zero m₁ Polynomial.X_ne_zero)
    rw [hm_eq] at hcross ⊢
    linear_combination hcross
  have hP_eq : T₁.eulerPoly = T₂.eulerPoly := eq_of_dvd_symm_coeff_zero_one hT₁.1.2.1 hT₂.1.2.1
      (dvd_of_reduced_coprime hT₂.1.2.2.2 hT₁.2 hreduced)
      (dvd_of_reduced_coprime hT₁.1.2.2.2 hT₂.2 hreduced.symm)
  have hR_scale : C T₁.epsRoot * gammaDenomPoly T₂ = C T₂.epsRoot * gammaDenomPoly T₁ := by
    apply mul_left_cancel₀ (ne_zero_of_coeff_zero_one hT₁.1.2.1)
    rw [← hP_eq] at hreduced
    linear_combination hreduced
  have heps_eq : T₁.epsRoot = T₂.epsRoot := by
    have hlead := congrArg Polynomial.leadingCoeff hR_scale
    unfold gammaDenomPoly at hlead
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_C, hR₁.1.leadingCoeff, hR₂.1.leadingCoeff, mul_one, mul_one] at hlead
    exact hlead
  have hR_eq : gammaDenomPoly T₁ = gammaDenomPoly T₂ :=
    (mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hT₁.1.2.2.2) (by rw [hR_scale, heps_eq])).symm
  have href_eq : dualReflectedPoly T₁.qv T₁.dualPoly = dualReflectedPoly T₁.qv T₂.dualPoly := by
    unfold gammaDenomPoly at hR_eq
    rwa [← hγ.1] at hR_eq
  have hPd_eq := dualPoly_eq_of_reflected_eq hT₁.1.1 hT₁.1.2.2.1 hT₂.1.2.2.1 href_eq
  have hdeg_eq : T₁.dualPoly.natDegree = T₂.dualPoly.natDegree := congrArg _ hPd_eq
  exact EulerTriple.ext hγ.1 hP_eq hPd_eq heps_eq (by omega)
theorem euler_and_eps_eq_of_sameGamma {K : Type*} [Field K] [CharZero K]
    {T₁ T₂ : EulerTriple K} (hT₁ : IsTemperedTriple T₁) (hT₂ : IsTemperedTriple T₂)
    (hγ : HasSameGamma T₁ T₂) :
    T₁.eulerPoly = T₂.eulerPoly ∧ T₁.dualPoly = T₂.dualPoly ∧ epsMonom T₁ = epsMonom T₂ := by
  rcases eq_of_tempered_hasSameGamma hT₁ hT₂ hγ with rfl
  exact ⟨rfl, rfl, rfl⟩

end EulerTriples

/-! ### 4. Pure-Inner Unitary Vogan Packets and Gan-Mok-KMSW Local Matching -/

section PureInnerPackets

/-- Local unitary representation on a rank-$n$ Hermitian space with Hasse sign $\eta_v \in
\mathbb{Z}^\times$, Gram matrix, base-change Weil-Deligne pairs, and doubling triple. -/
@[scoped ext]
structure UnitaryLocalRep (n : ℕ) (K : Type*) [Semiring K] where
  /-- Kottwitz-Landherr Hasse sign $\eta_v \in \mathbb{Z}^\times$. -/
  hasseEps : ℤˣ
  /-- Nondegenerate Hermitian Gram matrix on $V_v$. -/
  hermitianGram : Matrix (Fin n) (Fin n) K
  /-- Local base-change Weil-Deligne parameter $\mathrm{BC}(\pi_v)$. -/
  baseChangeWD : WeilDelignePair n K
  /-- Contragredient base-change parameter $\mathrm{BC}(\pi_v)^\vee$. -/
  dualBaseChangeWD : WeilDelignePair n K
  /-- Lapid-Rallis-Yamana local doubling standard triple. -/
  doublingTriple : EulerTriple K
  /-- Godement-Jacquet base-change root number $\varepsilon_0^{\mathrm{GJ}}$. -/
  gjEpsRoot : K
  /-- Godement-Jacquet base-change conductor exponent $c^{\mathrm{GJ}}$. -/
  gjConductor : ℕ
/-- Godement-Jacquet local base-change Euler triple built from `eulerRecipPoly`. -/
noncomputable def gjBaseChangeTriple {n : ℕ} {K : Type*} [Field K]
    (π : UnitaryLocalRep n K) : EulerTriple K :=
  ⟨π.baseChangeWD.qv, eulerRecipPoly π.baseChangeWD, eulerRecipPoly π.dualBaseChangeWD,
    π.gjEpsRoot, π.gjConductor⟩
/-- Unramified character twist $\pi_v \times \chi_v$ of a local unitary representation. -/
noncomputable def twistLocalRep {n : ℕ} {K : Type*} [Field K]
    (χ : K) (π : UnitaryLocalRep n K) : UnitaryLocalRep n K :=
  ⟨π.hasseEps, π.hermitianGram, twistFrob χ π.baseChangeWD, twistFrob χ⁻¹ π.dualBaseChangeWD,
    twistTriple χ π.doublingTriple, π.gjEpsRoot * χ ^ π.gjConductor, π.gjConductor⟩
/-- Local pure-inner unitary Vogan $L$-packet $(\pi_v^+, \pi_v^-)$ across $(V_v^+, V_v^-)$. -/
@[scoped ext]
structure PureInnerPacket (n : ℕ) (K : Type*) [Semiring K] where
  /-- Quasi-split packet member $\pi_v^+$ ($\eta_v = +1$). -/
  quasiSplitRep : UnitaryLocalRep n K
  /-- Pure-inner non-quasi-split packet member $\pi_v^-$ ($\eta_v = -1$). -/
  innerFormRep : UnitaryLocalRep n K
/-- Selects the local Vogan packet member indexed by $\eta \in \mathbb{Z}^\times$. -/
def packetMember {n : ℕ} {K : Type*} [Semiring K]
    (pkt : PureInnerPacket n K) (η : ℤˣ) : UnitaryLocalRep n K :=
  if η = 1 then pkt.quasiSplitRep else pkt.innerFormRep
@[scoped simp]
theorem packetMember_one {n : ℕ} {K : Type*} [Semiring K] (pkt : PureInnerPacket n K) :
    packetMember pkt 1 = pkt.quasiSplitRep := rfl
@[scoped simp]
theorem packetMember_neg_one {n : ℕ} {K : Type*} [Semiring K] (pkt : PureInnerPacket n K) :
    packetMember pkt (-1) = pkt.innerFormRep := by
  unfold packetMember
  split_ifs with h
  · exact absurd h (by decide)
  · rfl
/-- Admissibility predicate for a local unitary representation. -/
def IsAdmissibleRep {n : ℕ} {K : Type*} [Field K] (π : UnitaryLocalRep n K) : Prop :=
  IsWeilDeligne π.baseChangeWD ∧ IsWeilDeligne π.dualBaseChangeWD ∧
    π.dualBaseChangeWD.qv = π.baseChangeWD.qv ∧ IsUnit π.hermitianGram.det
/-- Temperedness predicate for a local unitary representation. -/
def IsTemperedRep {n : ℕ} {K : Type*} [Field K] (π : UnitaryLocalRep n K) : Prop :=
  IsAdmissibleRep π ∧ IsTemperedTriple π.doublingTriple ∧
    IsTemperedTriple (gjBaseChangeTriple π) ∧ π.doublingTriple.qv = π.baseChangeWD.qv
/-- Kottwitz-Landherr opposite Hasse-sign classification across $(V_v^+, V_v^-)$. -/
def HasOppositeHasse {n : ℕ} {K : Type*} [CommRing K] (pkt : PureInnerPacket n K) : Prop :=
  pkt.quasiSplitRep.hasseEps = 1 ∧ pkt.innerFormRep.hasseEps = -1 ∧
    pkt.quasiSplitRep.hermitianGram.det ≠ pkt.innerFormRep.hermitianGram.det
/-- Well-formedness of a local pure-inner unitary Vogan $L$-packet sharing a common base change. -/
def IsPureInnerPacket {n : ℕ} {K : Type*} [Field K] (pkt : PureInnerPacket n K) : Prop :=
  HasOppositeHasse pkt ∧ IsTemperedRep pkt.quasiSplitRep ∧ IsTemperedRep pkt.innerFormRep ∧
    gjBaseChangeTriple pkt.quasiSplitRep = gjBaseChangeTriple pkt.innerFormRep
/-- Local $\gamma$-matching hypothesis across both members of a pure-inner Vogan packet. -/
def HasPacketGammaMatch {n : ℕ} {K : Type*} [Field K] (pkt : PureInnerPacket n K) : Prop :=
  IsPureInnerPacket pkt ∧
    HasSameGamma pkt.quasiSplitRep.doublingTriple (gjBaseChangeTriple pkt.quasiSplitRep) ∧
    HasSameGamma pkt.innerFormRep.doublingTriple (gjBaseChangeTriple pkt.innerFormRep)
theorem gjBaseChangeTriple_twist {n : ℕ} {K : Type*} [Field K]
    {χ : K} (hχ : χ ≠ 0) {π : UnitaryLocalRep n K} (hA : IsAdmissibleRep π) :
    gjBaseChangeTriple (twistLocalRep χ π) = twistTriple χ (gjBaseChangeTriple π) :=
  EulerTriple.ext rfl (eulerRecipPoly_twistFrob hχ hA.1)
    (eulerRecipPoly_twistFrob (inv_ne_zero hχ) hA.2.1) rfl rfl
/-- **Gan-Mok-KMSW Local Doubling-to-Base-Change Matching Theorem.** -/
theorem doublingTriple_eq_gj {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {π : UnitaryLocalRep n K} (hT : IsTemperedRep π)
    (hγ : HasSameGamma π.doublingTriple (gjBaseChangeTriple π)) :
    π.doublingTriple = gjBaseChangeTriple π :=
  eq_of_tempered_hasSameGamma hT.2.1 hT.2.2.1 hγ
theorem local_factors_match {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {π : UnitaryLocalRep n K} (hT : IsTemperedRep π)
    (hγ : HasSameGamma π.doublingTriple (gjBaseChangeTriple π)) (x : K) :
    π.doublingTriple.eulerPoly = eulerRecipPoly π.baseChangeWD ∧
      epsMonom π.doublingTriple = epsMonom (gjBaseChangeTriple π) ∧
      localLVal π.doublingTriple x = localLVal (gjBaseChangeTriple π) x ∧
      gammaVal π.doublingTriple x = gammaVal (gjBaseChangeTriple π) x := by
  rw [doublingTriple_eq_gj hT hγ]
  exact ⟨rfl, rfl, rfl, rfl⟩
theorem twist_doubling_eq_twist_gj {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {χ : K} (hχ : χ ≠ 0) {π : UnitaryLocalRep n K} (hT : IsTemperedRep π)
    (hγ : HasSameGamma π.doublingTriple (gjBaseChangeTriple π)) :
    (twistLocalRep χ π).doublingTriple = gjBaseChangeTriple (twistLocalRep χ π) := by
  rw [gjBaseChangeTriple_twist hχ hT.1]
  change twistTriple χ π.doublingTriple = twistTriple χ (gjBaseChangeTriple π)
  rw [doublingTriple_eq_gj hT hγ]
theorem packetMember_hasse_and_tempered {n : ℕ} {K : Type*} [Field K]
    {pkt : PureInnerPacket n K} (hpkt : IsPureInnerPacket pkt) (η : ℤˣ) :
    (packetMember pkt η).hasseEps = η ∧ IsTemperedRep (packetMember pkt η) := by
  rcases Int.units_eq_one_or η with rfl | rfl
  · exact ⟨hpkt.1.1, hpkt.2.1⟩
  · rw [packetMember_neg_one]
    exact ⟨hpkt.1.2.1, hpkt.2.2.1⟩
/-- **Pure-Inner Vogan Packet Invariance of Local Doubling Triples.** -/
theorem packetMember_doubling_eq_gj {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {pkt : PureInnerPacket n K} (hM : HasPacketGammaMatch pkt) (η : ℤˣ) :
    (packetMember pkt η).doublingTriple = gjBaseChangeTriple pkt.quasiSplitRep := by
  rcases Int.units_eq_one_or η with rfl | rfl
  · exact doublingTriple_eq_gj hM.1.2.1 hM.2.1
  · rw [packetMember_neg_one, hM.1.2.2.2]
    exact doublingTriple_eq_gj hM.1.2.2.1 hM.2.2
/-- **Hasse-Sign Independence of Local Doubling $L$- and $\varepsilon$-Factors.** -/
theorem doubling_indep_of_hasse {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {pkt : PureInnerPacket n K} (hM : HasPacketGammaMatch pkt) (η₁ η₂ : ℤˣ) (x : K) :
    (packetMember pkt η₁).doublingTriple.eulerPoly =
        (packetMember pkt η₂).doublingTriple.eulerPoly ∧
      epsMonom (packetMember pkt η₁).doublingTriple =
        epsMonom (packetMember pkt η₂).doublingTriple ∧
      localLVal (packetMember pkt η₁).doublingTriple x =
        localLVal (packetMember pkt η₂).doublingTriple x := by
  rw [packetMember_doubling_eq_gj hM η₁, packetMember_doubling_eq_gj hM η₂]
  exact ⟨rfl, rfl, rfl⟩

end PureInnerPackets

/-! ### 5. Global Rallis Inner-Product Ramified Completion over Number Fields -/

section GlobalRallisBridge

/-- Global unitary doubling lift over a base number field $F$ with quadratic discriminant,
Archimedean Hasse sign, finite ramified set $S$, local Vogan packets, and partial $L$-value. -/
@[scoped ext]
structure GlobalDoublingLift (ι : Type*) (n : ℕ) (F K : Type*) [Semiring K] where
  /-- Quadratic extension discriminant element $d \in F$. -/
  quadDisc : F
  /-- Archimedean Hasse-Landherr sign $\eta_\infty \in \mathbb{Z}^\times$. -/
  archHasse : ℤˣ
  /-- Finite set $S$ of bad / ramified finite places. -/
  ramifiedPlaces : Finset ι
  /-- Local pure-inner unitary Vogan packet at each place $v$. -/
  localPacket : ι → PureInnerPacket n K
  /-- Local Kottwitz-Landherr Hasse sign $\eta_v \in \mathbb{Z}^\times$. -/
  localHasse : ι → ℤˣ
  /-- Local evaluation point $x_v = q_v^{-s} \in K$. -/
  localEvalPt : ι → K
  /-- Unramified partial $L$-value $L^S(s, \Pi \times \chi)$. -/
  partialLVal : K
/-- Active local unitary representation $\pi_v = \Pi_v(\eta_v)$ at place $v$. -/
def activeLocalRep {ι : Type*} {n : ℕ} {F K : Type*} [Semiring K]
    (G : GlobalDoublingLift ι n F K) (v : ι) : UnitaryLocalRep n K :=
  packetMember (G.localPacket v) (G.localHasse v)
/-- Global Hasse-Landherr reciprocity product $\eta_\infty \prod_{v \in S} \eta_v$. -/
def globalHasseSign {ι : Type*} {n : ℕ} {F K : Type*} [Semiring K]
    (G : GlobalDoublingLift ι n F K) : ℤˣ := G.archHasse * ∏ v ∈ G.ramifiedPlaces, G.localHasse v
/-- Finite ramified product $\prod_{v \in S} L_v^{\mathrm{doub}}(s, \pi_v \times \chi_v)$. -/
def ramifiedDoublingProd {ι : Type*} {n : ℕ} {F K : Type*} [Field K]
    (G : GlobalDoublingLift ι n F K) : K :=
  ∏ v ∈ G.ramifiedPlaces, localLVal (activeLocalRep G v).doublingTriple (G.localEvalPt v)
/-- Completed Rallis doubling $L$-value $L^S(s) \cdot \prod_{v \in S} L_v^{\mathrm{doub}}(s)$. -/
def completedDoublingLVal {ι : Type*} {n : ℕ} {F K : Type*} [Field K]
    (G : GlobalDoublingLift ι n F K) : K := G.partialLVal * ramifiedDoublingProd G
/-- Finite ramified base-change product $\prod_{v \in S} L_v^{\mathrm{GJ}}(s)$. -/
noncomputable def ramifiedBaseChangeProd {ι : Type*} {n : ℕ} {F K : Type*} [Field K]
    (G : GlobalDoublingLift ι n F K) : K :=
  ∏ v ∈ G.ramifiedPlaces,
    localLVal (gjBaseChangeTriple (G.localPacket v).quasiSplitRep) (G.localEvalPt v)
/-- Completed $\mathrm{GL}_n(\mathbb{A}_E)$ base-change $L$-value. -/
noncomputable def completedBaseChangeLVal {ι : Type*} {n : ℕ} {F K : Type*} [Field K]
    (G : GlobalDoublingLift ι n F K) : K := G.partialLVal * ramifiedBaseChangeProd G
/-- Genuine quadratic number-field extension condition over $F$. -/
def IsNonsquareExt {ι : Type*} {n : ℕ} {F K : Type*} [Field F] [NumberField F] [Semiring K]
    (G : GlobalDoublingLift ι n F K) : Prop :=
  1 ≤ Module.finrank ℚ F ∧ NumberField.discr F ≠ 0 ∧ ∀ a : F, a ^ 2 ≠ G.quadDisc
/-- Global coherence of a Hermitian inner-form lift over $F$. -/
def IsCoherentLift {ι : Type*} {n : ℕ} {F K : Type*} [Field F] [NumberField F] [Field K]
    (G : GlobalDoublingLift ι n F K) : Prop :=
  IsNonsquareExt G ∧ globalHasseSign G = 1 ∧
    (∀ v ∈ G.ramifiedPlaces, IsPureInnerPacket (G.localPacket v)) ∧
    (∀ v ∈ G.ramifiedPlaces, G.localEvalPt v ≠ 0)
/-- Global ramified $\gamma$-matching hypothesis across every bad place $v \in S$. -/
def HasGlobalGammaMatch {ι : Type*} {n : ℕ} {F K : Type*} [Field F] [NumberField F] [Field K]
    (G : GlobalDoublingLift ι n F K) : Prop :=
  IsCoherentLift G ∧ ∀ v ∈ G.ramifiedPlaces, HasPacketGammaMatch (G.localPacket v)
theorem ramifiedDoublingProd_eq_bc {ι : Type*} {n : ℕ} {F K : Type*}
    [Field F] [NumberField F] [Field K] [CharZero K]
    {G : GlobalDoublingLift ι n F K} (hG : HasGlobalGammaMatch G) :
    ramifiedDoublingProd G = ramifiedBaseChangeProd G := by
  unfold ramifiedDoublingProd ramifiedBaseChangeProd activeLocalRep
  exact Finset.prod_congr rfl fun v hv => by
    rw [packetMember_doubling_eq_gj (hG.2 v hv) (G.localHasse v)]
/-- **Global Rallis Inner-Product Ramified Completion Bridge.** -/
theorem completedDoubling_eq_bc {ι : Type*} {n : ℕ} {F K : Type*}
    [Field F] [NumberField F] [Field K] [CharZero K]
    {G : GlobalDoublingLift ι n F K} (hG : HasGlobalGammaMatch G) :
    completedDoublingLVal G = completedBaseChangeLVal G := by
  unfold completedDoublingLVal completedBaseChangeLVal
  rw [ramifiedDoublingProd_eq_bc hG]
/-- **Global Pure-Inner Transfer Invariance.** -/
theorem completedDoubling_hasse_indep {ι : Type*} {n : ℕ} {F K : Type*}
    [Field F] [NumberField F] [Field K] [CharZero K] {G₁ G₂ : GlobalDoublingLift ι n F K}
    (hG₁ : HasGlobalGammaMatch G₁) (hG₂ : HasGlobalGammaMatch G₂)
    (hS : G₁.ramifiedPlaces = G₂.ramifiedPlaces)
    (hPkt : ∀ v ∈ G₁.ramifiedPlaces, G₁.localPacket v = G₂.localPacket v)
    (hPt : ∀ v ∈ G₁.ramifiedPlaces, G₁.localEvalPt v = G₂.localEvalPt v)
    (hPart : G₁.partialLVal = G₂.partialLVal) :
    completedDoublingLVal G₁ = completedDoublingLVal G₂ := by
  rw [completedDoubling_eq_bc hG₁, completedDoubling_eq_bc hG₂]
  unfold completedBaseChangeLVal ramifiedBaseChangeProd
  rw [hPart, ← hS]
  congr 1
  exact Finset.prod_congr rfl fun v hv => by rw [hPkt v hv, hPt v hv]
/-- **Nonvanishing Preservation of Ramified Doubling Completion.** -/
theorem completedDoubling_ne_zero_iff {ι : Type*} {n : ℕ} {F K : Type*}
    [Field F] [NumberField F] [Field K] [CharZero K]
    {G : GlobalDoublingLift ι n F K} (hG : HasGlobalGammaMatch G) (hP : ∀ v ∈ G.ramifiedPlaces,
      (eulerRecipPoly (G.localPacket v).quasiSplitRep.baseChangeWD).eval (G.localEvalPt v) ≠ 0) :
    ramifiedDoublingProd G ≠ 0 ∧ (completedDoublingLVal G ≠ 0 ↔ G.partialLVal ≠ 0) ∧
      (completedDoublingLVal G ≠ 0 ↔ completedBaseChangeLVal G ≠ 0) := by
  have hprod_ne : ramifiedDoublingProd G ≠ 0 := by
    rw [ramifiedDoublingProd_eq_bc hG]
    exact Finset.prod_ne_zero_iff.mpr fun v hv => inv_ne_zero (hP v hv)
  refine ⟨hprod_ne, mul_ne_zero_iff_right hprod_ne, ?_⟩
  rw [completedDoubling_eq_bc hG]

end GlobalRallisBridge

/-! ### 6. Non-Scalar Ground Producers over $\mathbb{Q}$ and Sharpness Counterexamples -/

section GroundProducersAndSharpness

/-- Rank-$2$ unramified non-triangular Weil-Deligne pair at $q_v = 5$. -/
def unramOffDiagWD2 : WeilDelignePair 2 ℚ := ⟨5, Matrix.of ![![(3 : ℚ), 2], ![-1, 0]], 0⟩
/-- Rank-$2$ ramified Steinberg Weil-Deligne pair at $q_v = 3$ with $N \neq 0$. -/
def steinbergWD2 : WeilDelignePair 2 ℚ :=
  ⟨3, Matrix.of ![![(1 : ℚ), 2], ![0, 3]], Matrix.of ![![(0 : ℚ), 1], ![0, 0]]⟩
/-- Rank-$3$ ramified Jordan-shear Weil-Deligne pair at $q_v = 5$ with $N = E_{0,2} \neq 0$. -/
def jordanShearWD3 : WeilDelignePair 3 ℚ :=
  ⟨5, Matrix.of ![![(1 : ℚ), 2, 1], ![0, 3, 4], ![0, 0, 5]],
    Matrix.of ![![(0 : ℚ), 0, 1], ![0, 0, 0], ![0, 0, 0]]⟩
theorem isWeilDeligne_steinbergWD2 : IsWeilDeligne steinbergWD2 := by
  refine ⟨by decide, Ne.isUnit (by simp [steinbergWD2, Matrix.det_fin_two]), ?_, ?_⟩
  · ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [steinbergWD2, sq, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [steinbergWD2, Matrix.mul_apply, Fin.sum_univ_two]
theorem isRamifiedPair_steinbergWD2 : IsRamifiedPair steinbergWD2 := by
  refine ⟨isWeilDeligne_steinbergWD2, fun h0 => ?_⟩
  have h01 : steinbergWD2.monodromy 0 1 = 0 := congr_fun (congr_fun h0 0) 1
  norm_num [steinbergWD2] at h01
theorem isUnramifiedPair_unramWD2 : IsUnramifiedPair unramOffDiagWD2 :=
  ⟨⟨by decide, Ne.isUnit (by simp [unramOffDiagWD2, Matrix.det_fin_two]),
    by simp [unramOffDiagWD2], by simp [unramOffDiagWD2]⟩, rfl⟩
theorem isWeilDeligne_jordanShearWD3 : IsWeilDeligne jordanShearWD3 := by
  refine ⟨by decide, Ne.isUnit (by simp [jordanShearWD3, Matrix.det_fin_three]), ?_, ?_⟩
  · have hsq : jordanShearWD3.monodromy * jordanShearWD3.monodromy = 0 := by
      ext i j
      fin_cases i
      all_goals fin_cases j
      all_goals simp [jordanShearWD3, Matrix.mul_apply, Fin.sum_univ_three]
    rw [pow_three, ← mul_assoc, hsq, zero_mul]
  · ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [jordanShearWD3, Matrix.mul_apply, Fin.sum_univ_three]
private theorem one_mat2_eq :
    (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) = Matrix.of ![![1, 0], ![0, 1]] := by
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp
private theorem vec2_ext {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
theorem eulerRecipPoly_unramOffDiagWD2 :
    unramOffDiagWD2.qv = 5 ∧ unramOffDiagWD2.frob 0 1 = 2 ∧ steinbergWD2.monodromy 0 1 = 1 ∧
      eulerRecipPoly unramOffDiagWD2 = (1 - C 1 * X) * (1 - C 2 * X) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [eulerRecipPoly_of_monodromy_zero (rfl : unramOffDiagWD2.monodromy = 0)]
  unfold recipDetPoly unramOffDiagWD2
  rw [one_mat2_eq]
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    map_ofNat, C_1, map_neg, map_zero]
  ring
private theorem natDegree_one_sub_C_mul_X {a : ℚ} (ha : a ≠ 0) :
    (1 - C a * X : Polynomial ℚ).natDegree = 1 := by
  have hsub : (1 - C a * X : Polynomial ℚ) = C (-a) * (X - C a⁻¹) := by
    have hainv : C a * C a⁻¹ = (1 : Polynomial ℚ) := by rw [← C_mul, mul_inv_cancel₀ ha, C_1]
    rw [C_neg]
    linear_combination -hainv
  rw [hsub, Polynomial.natDegree_C_mul (neg_ne_zero.mpr ha), Polynomial.natDegree_X_sub_C]
theorem eulerRecipPoly_steinbergWD2 :
    eulerRecipPoly steinbergWD2 = 1 - X ∧ (eulerRecipPoly steinbergWD2).natDegree = 1 := by
  have hmem_iff : ∀ v : Fin 2 → ℚ, v ∈ inertKer steinbergWD2 ↔ v 1 = 0 := fun v => by
    rw [mem_inertKer_iff]
    refine ⟨fun hv => by
      simpa [steinbergWD2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hv 0,
      fun hv1 => vec2_ext
        (by simp [steinbergWD2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1])
        (by simp [steinbergWD2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])⟩
  have hendo_eq : inertFrobEndo steinbergWD2 = LinearMap.id := by
    ext v i
    have hv_app := coe_inertFrobEndo_apply isWeilDeligne_steinbergWD2 v
    have hv1 : v.1 1 = 0 := (hmem_iff v.1).mp v.2
    change (inertFrobEndo steinbergWD2 v : Fin 2 → ℚ) i = v.1 i
    rw [hv_app]
    fin_cases i
    all_goals simp [steinbergWD2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1]
  have hbot_lt : (⊥ : Submodule ℚ (Fin 2 → ℚ)) < inertKer steinbergWD2 :=
    bot_lt_iff_ne_bot.mpr fun hbot => by
      have hmem : (![(1 : ℚ), 0] : Fin 2 → ℚ) ∈ inertKer steinbergWD2 := (hmem_iff ![1, 0]).mpr rfl
      rw [hbot, Submodule.mem_bot] at hmem
      have h10 := congr_fun hmem 0
      norm_num at h10
  have hlt := Submodule.finrank_lt_finrank_of_lt hbot_lt
  rw [finrank_bot] at hlt
  have hlt2 := finrank_inertKer_lt_of_ne_zero isRamifiedPair_steinbergWD2.2
  have hpoly : eulerRecipPoly steinbergWD2 = 1 - X := by
    unfold eulerRecipPoly
    rw [hendo_eq, LinearMap.toMatrix_id, recipDetPoly_one, Fintype.card_fin,
      show Module.finrank ℚ (inertKer steinbergWD2) = 1 by omega, pow_one]
  refine ⟨hpoly, ?_⟩
  rw [hpoly]
  simpa using natDegree_one_sub_C_mul_X (a := 1) one_ne_zero
theorem eulerRecipPoly_jordanShearWD3 :
    eulerRecipPoly jordanShearWD3 = (1 - C 1 * X) * (1 - C 3 * X) ∧
      (eulerRecipPoly jordanShearWD3).natDegree = 2 := by
  have hmem_iff : ∀ v : Fin 3 → ℚ, v ∈ inertKer jordanShearWD3 ↔ v 2 = 0 := fun v => by
    rw [mem_inertKer_iff]
    refine ⟨fun hv => by
      simpa [jordanShearWD3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hv 0,
      fun hv2 => ?_⟩
    ext i
    fin_cases i
    all_goals simp [jordanShearWD3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv2]
  let eKer : inertKer jordanShearWD3 ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v => ![v.1 0, v.1 1]
      invFun := fun u => ⟨![u 0, u 1, 0], (hmem_iff ![u 0, u 1, 0]).mpr rfl⟩
      map_add' := fun _ _ => vec2_ext rfl rfl
      map_smul' := fun _ _ => vec2_ext rfl rfl
      left_inv := fun v => Subtype.ext (by
        have hv2 : v.1 2 = 0 := (hmem_iff v.1).mp v.2
        ext i
        fin_cases i
        · rfl
        · rfl
        · exact hv2.symm)
      right_inv := fun _ => vec2_ext rfl rfl }
  let A₂ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 2], ![0, 3]]
  have hcomm : ∀ v : inertKer jordanShearWD3,
      eKer (inertFrobEndo jordanShearWD3 v) = A₂.toLin' (eKer v) := fun v => by
    have hv_app := coe_inertFrobEndo_apply isWeilDeligne_jordanShearWD3 v
    have hv2 : v.1 2 = 0 := (hmem_iff v.1).mp v.2
    refine vec2_ext ?_ ?_
    · change (inertFrobEndo jordanShearWD3 v : Fin 3 → ℚ) 0 = (A₂.mulVec ![v.1 0, v.1 1]) 0
      rw [hv_app]
      simp [jordanShearWD3, A₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_two, hv2]
    · change (inertFrobEndo jordanShearWD3 v : Fin 3 → ℚ) 1 = (A₂.mulVec ![v.1 0, v.1 1]) 1
      rw [hv_app]
      simp [jordanShearWD3, A₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_two, hv2]
  have hpoly : eulerRecipPoly jordanShearWD3 = (1 - C 1 * X) * (1 - C 3 * X) := by
    unfold eulerRecipPoly
    rw [recipDetPoly_equiv_eq (Module.finBasis ℚ (inertKer jordanShearWD3))
      (Pi.basisFun ℚ (Fin 2)) eKer (inertFrobEndo jordanShearWD3) A₂.toLin' hcomm,
      toMatrix_toLin_std]
    unfold recipDetPoly
    rw [one_mat2_eq]
    simp only [A₂, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      map_ofNat, C_1, map_zero]
    ring
  refine ⟨hpoly, ?_⟩
  rw [hpoly, Polynomial.natDegree_mul (ne_zero_of_coeff_zero_one (by simp))
    (ne_zero_of_coeff_zero_one (by simp)),
    natDegree_one_sub_C_mul_X one_ne_zero, natDegree_one_sub_C_mul_X (by norm_num)]
/-- Rank-$2$ Steinberg local Euler triple over $\mathbb{Q}$ at $q_v = 3$. -/
noncomputable def steinbergTriple2 : EulerTriple ℚ := ⟨3, 1 - C 1 * X, 1 - C 1 * X, -1, 1⟩
/-- Rank-$2$ unramified self-dual local Euler triple over $\mathbb{Q}$ at $q_v = 5$. -/
noncomputable def unramTriple2 : EulerTriple ℚ :=
  ⟨5, (1 - C 1 * X) * (1 - C 2 * X), (1 - C 1 * X) * (1 - C 2 * X), 1, 0⟩
/-- Rank-$3$ ramified Jordan-shear local Euler triple over $\mathbb{Q}$ at $q_v = 5$. -/
noncomputable def jordanTriple3 : EulerTriple ℚ :=
  ⟨5, (1 - C 1 * X) * (1 - C 3 * X), (1 - C 1 * X) * (1 - C 3 * X), -3, 1⟩
theorem isNormalizedTriple_steinberg2 : IsNormalizedTriple steinbergTriple2 :=
  ⟨by decide, by simp [steinbergTriple2], by simp [steinbergTriple2],
    by norm_num [steinbergTriple2]⟩
private theorem dualReflected_linear {qv : ℕ} (hq : 1 ≤ qv) {a : ℚ} (ha : a ≠ 0) :
    dualReflectedPoly qv (1 - C a * X) = X - C (a * (qv : ℚ)⁻¹) := by
  have hqv_ne : (qv : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdeg : (1 - C a * X : Polynomial ℚ).natDegree = 1 := natDegree_one_sub_C_mul_X ha
  have hQdeg :=
    (natDegree_comp_scale (c := (qv : ℚ)⁻¹) (inv_ne_zero hqv_ne) (1 - C a * X)).trans hdeg
  have h11 : (1 : Polynomial ℚ).coeff 1 = 0 := by
    rw [← C_1, Polynomial.coeff_C]
    simp
  ext k
  rcases k with _ | _ | k
  · unfold dualReflectedPoly
    rw [Polynomial.coeff_reverse, Polynomial.revAt_zero, hQdeg, coeff_comp_scale]
    simp [h11]
  · unfold dualReflectedPoly
    rw [Polynomial.coeff_reverse, hQdeg, Polynomial.revAt_le (le_refl 1), Nat.sub_self,
      coeff_comp_scale]
    simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (hQdeg ▸ natDegree_reverse_le_self _) (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (le_of_eq (Polynomial.natDegree_X_sub_C _)) (by omega))]
private theorem isCoprime_linear_pair {a b : ℚ} (hab : 1 - a * b ≠ 0) :
    IsCoprime (1 - C a * X) (X - C b) := by
  refine ⟨C (1 - a * b)⁻¹, C (a * (1 - a * b)⁻¹), ?_⟩
  rw [show C (1 - a * b)⁻¹ * (1 - C a * X) + C (a * (1 - a * b)⁻¹) * (X - C b) =
      C ((1 - a * b)⁻¹ * (1 - a * b)) by
    simp only [C_mul, C_sub, C_1]
    ring, inv_mul_cancel₀ hab, C_1]
theorem isTemperedTriple_steinberg2 : IsTemperedTriple steinbergTriple2 := by
  refine ⟨isNormalizedTriple_steinberg2, ?_⟩
  unfold gammaDenomPoly steinbergTriple2
  rw [dualReflected_linear (by decide) one_ne_zero]
  exact isCoprime_linear_pair (by norm_num)
private theorem isCoprime_quad_self {qv : ℕ} (hq : 1 ≤ qv) {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (haa : 1 - a * (a * (qv : ℚ)⁻¹) ≠ 0) (hab : 1 - a * (b * (qv : ℚ)⁻¹) ≠ 0)
    (hba : 1 - b * (a * (qv : ℚ)⁻¹) ≠ 0) (hbb : 1 - b * (b * (qv : ℚ)⁻¹) ≠ 0) :
    IsCoprime ((1 - C a * X) * (1 - C b * X))
      (dualReflectedPoly qv ((1 - C a * X) * (1 - C b * X))) := by
  rw [dualReflectedPoly_mul, dualReflected_linear hq ha, dualReflected_linear hq hb]
  exact IsCoprime.mul_left
    (IsCoprime.mul_right (isCoprime_linear_pair haa) (isCoprime_linear_pair hab))
    (IsCoprime.mul_right (isCoprime_linear_pair hba) (isCoprime_linear_pair hbb))
/-- Temperedness of the rank-2 unramified Euler triple over Q. -/
theorem isTemperedTriple_unram2 : IsTemperedTriple unramTriple2 :=
  ⟨⟨by decide, by simp [unramTriple2], by simp [unramTriple2], by norm_num [unramTriple2]⟩,
    isCoprime_quad_self (qv := 5) (by decide) one_ne_zero (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
/-- Temperedness of the rank-3 Jordan-shear Euler triple over Q. -/
theorem isTemperedTriple_jordan3 : IsTemperedTriple jordanTriple3 :=
  ⟨⟨by decide, by simp [jordanTriple3], by simp [jordanTriple3], by norm_num [jordanTriple3]⟩,
    isCoprime_quad_self (qv := 5) (by decide) one_ne_zero (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
theorem ground_eulerTriples_fields :
    unramTriple2.qv = 5 ∧ unramTriple2.eulerPoly = unramTriple2.dualPoly ∧
      jordanTriple3.epsRoot = -3 ∧ jordanTriple3.conductorExp = 1 := ⟨rfl, rfl, rfl, rfl⟩
/-- Quasi-split rank-$2$ Steinberg unitary local representation ($\eta_v = +1$). -/
noncomputable def quasiSplitSteinberg2 : UnitaryLocalRep 2 ℚ :=
  ⟨1, Matrix.of ![![(0 : ℚ), 1], ![1, 0]], steinbergWD2, steinbergWD2, steinbergTriple2, -1, 1⟩
/-- Pure-inner rank-$2$ Steinberg unitary local representation ($\eta_v = -1$). -/
noncomputable def innerFormSteinberg2 : UnitaryLocalRep 2 ℚ :=
  ⟨-1, Matrix.of ![![(1 : ℚ), 1], ![1, 4]], steinbergWD2, steinbergWD2, steinbergTriple2, -1, 1⟩
/-- Quasi-split rank-$2$ unramified unitary local representation at $q_v = 5$. -/
noncomputable def quasiSplitUnram2 : UnitaryLocalRep 2 ℚ :=
  ⟨1, Matrix.of ![![(0 : ℚ), 1], ![1, 0]], unramOffDiagWD2, unramOffDiagWD2, unramTriple2, 1, 0⟩
/-- Pure-inner rank-$2$ unramified unitary local representation at $q_v = 5$. -/
noncomputable def innerFormUnram2 : UnitaryLocalRep 2 ℚ :=
  ⟨-1, Matrix.of ![![(2 : ℚ), 1], ![1, 3]], unramOffDiagWD2, unramOffDiagWD2, unramTriple2, 1, 0⟩
/-- Quasi-split rank-$3$ ramified Jordan-shear unitary local representation at $q_v = 5$. -/
noncomputable def quasiSplitJordan3 : UnitaryLocalRep 3 ℚ :=
  ⟨1, Matrix.of ![![(0 : ℚ), 0, 1], ![0, 1, 0], ![1, 0, 0]],
    jordanShearWD3, jordanShearWD3, jordanTriple3, -3, 1⟩
/-- Pure-inner rank-$3$ ramified Jordan-shear unitary local representation at $q_v = 5$. -/
noncomputable def innerFormJordan3 : UnitaryLocalRep 3 ℚ :=
  ⟨-1, Matrix.of ![![(2 : ℚ), 1, 0], ![1, 2, 1], ![0, 1, 2]],
    jordanShearWD3, jordanShearWD3, jordanTriple3, -3, 1⟩
/-- Second pure-inner rank-$3$ ramified Jordan-shear unitary local representation at $q_v = 5$. -/
noncomputable def innerFormAltJordan3 : UnitaryLocalRep 3 ℚ :=
  ⟨-1, Matrix.of ![![(3 : ℚ), 1, 0], ![1, 3, 1], ![0, 1, 3]],
    jordanShearWD3, jordanShearWD3, jordanTriple3, -3, 1⟩
theorem ground_localRep_fields : quasiSplitSteinberg2.baseChangeWD = steinbergWD2 ∧
      innerFormJordan3.dualBaseChangeWD = jordanShearWD3 ∧
      quasiSplitJordan3.gjEpsRoot = -3 ∧ quasiSplitSteinberg2.gjConductor = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩
private theorem hasSameGamma_refl {K : Type*} [Field K] (T : EulerTriple K) : HasSameGamma T T :=
  ⟨rfl, fun _ _ _ _ _ _ => rfl⟩
private theorem gj_eq_of_self {n : ℕ} {W : WeilDelignePair n ℚ} {P : Polynomial ℚ}
    (hP : eulerRecipPoly W = P) (η : ℤˣ) (G : Matrix (Fin n) (Fin n) ℚ) (ε₀ : ℚ) (c : ℕ) :
    gjBaseChangeTriple ⟨η, G, W, W, ⟨W.qv, P, P, ε₀, c⟩, ε₀, c⟩ = ⟨W.qv, P, P, ε₀, c⟩ :=
  EulerTriple.ext rfl hP hP rfl rfl
theorem hasSameGamma_qsSteinberg2 :
    HasSameGamma quasiSplitSteinberg2.doublingTriple (gjBaseChangeTriple quasiSplitSteinberg2) := by
  have hP : eulerRecipPoly steinbergWD2 = 1 - C 1 * X := by
    simpa using eulerRecipPoly_steinbergWD2.1
  rw [show gjBaseChangeTriple quasiSplitSteinberg2 = steinbergTriple2 from
    gj_eq_of_self hP 1 _ (-1) 1]
  exact hasSameGamma_refl steinbergTriple2
theorem isAdmissibleRep_qsSteinberg2 : IsAdmissibleRep quasiSplitSteinberg2 :=
  ⟨isWeilDeligne_steinbergWD2, isWeilDeligne_steinbergWD2, rfl,
    Ne.isUnit (by simp [quasiSplitSteinberg2, Matrix.det_fin_two])⟩
theorem isTemperedRep_qsSteinberg2 : IsTemperedRep quasiSplitSteinberg2 := by
  have hP : eulerRecipPoly steinbergWD2 = 1 - C 1 * X := by
    simpa using eulerRecipPoly_steinbergWD2.1
  refine ⟨isAdmissibleRep_qsSteinberg2, isTemperedTriple_steinberg2, ?_, rfl⟩
  rw [show gjBaseChangeTriple quasiSplitSteinberg2 = steinbergTriple2 from
    gj_eq_of_self hP 1 _ (-1) 1]
  exact isTemperedTriple_steinberg2
/-- Rank-$2$ pure-inner Steinberg Vogan packet at $q_v = 3$. -/
noncomputable def steinbergPacket2 : PureInnerPacket 2 ℚ :=
  ⟨quasiSplitSteinberg2, innerFormSteinberg2⟩
/-- Rank-$2$ pure-inner unramified Vogan packet at $q_v = 5$. -/
noncomputable def unramPacket2 : PureInnerPacket 2 ℚ := ⟨quasiSplitUnram2, innerFormUnram2⟩
/-- Rank-$3$ pure-inner Jordan-shear Vogan packet at $q_v = 5$. -/
noncomputable def jordanPacket3 : PureInnerPacket 3 ℚ := ⟨quasiSplitJordan3, innerFormJordan3⟩
/-- Alternate rank-$3$ pure-inner Jordan-shear Vogan packet at $q_v = 5$. -/
noncomputable def jordanAltPacket3 : PureInnerPacket 3 ℚ := ⟨quasiSplitJordan3, innerFormAltJordan3⟩
private theorem mk_self_packet_match {n : ℕ} {W : WeilDelignePair n ℚ} {P : Polynomial ℚ}
    {ε₀ : ℚ} {c : ℕ} {G₁ G₂ : Matrix (Fin n) (Fin n) ℚ}
    (hW : IsWeilDeligne W) (htemp : IsTemperedTriple ⟨W.qv, P, P, ε₀, c⟩)
    (hP : eulerRecipPoly W = P) (hg₁ : G₁.det ≠ 0) (hg₂ : G₂.det ≠ 0) (hne : G₁.det ≠ G₂.det) :
    HasPacketGammaMatch ⟨⟨1, G₁, W, W, ⟨W.qv, P, P, ε₀, c⟩, ε₀, c⟩,
      ⟨-1, G₂, W, W, ⟨W.qv, P, P, ε₀, c⟩, ε₀, c⟩⟩ := by
  have hgj₁ := gj_eq_of_self hP 1 G₁ ε₀ c
  have hgj₂ := gj_eq_of_self hP (-1) G₂ ε₀ c
  refine ⟨⟨⟨rfl, rfl, hne⟩, ⟨⟨hW, hW, rfl, Ne.isUnit hg₁⟩, htemp, hgj₁.symm ▸ htemp, rfl⟩,
    ⟨⟨hW, hW, rfl, Ne.isUnit hg₂⟩, htemp, hgj₂.symm ▸ htemp, rfl⟩, hgj₁.trans hgj₂.symm⟩, ?_, ?_⟩
  · rw [hgj₁]
    exact hasSameGamma_refl _
  · rw [hgj₂]
    exact hasSameGamma_refl _
theorem hasOppositeHasse_steinberg2 : HasOppositeHasse steinbergPacket2 :=
  ⟨rfl, rfl, by norm_num [steinbergPacket2, quasiSplitSteinberg2, innerFormSteinberg2,
    Matrix.det_fin_two]⟩
theorem hasPacketGammaMatch_steinberg2 : HasPacketGammaMatch steinbergPacket2 :=
  mk_self_packet_match isWeilDeligne_steinbergWD2 isTemperedTriple_steinberg2
    (by simpa using eulerRecipPoly_steinbergWD2.1) (by norm_num [Matrix.det_fin_two])
    (by norm_num [Matrix.det_fin_two]) hasOppositeHasse_steinberg2.2.2
theorem isPureInnerPacket_steinberg2 : IsPureInnerPacket steinbergPacket2 :=
  hasPacketGammaMatch_steinberg2.1
/-- Packet gamma matching for the rank-3 Jordan-shear pure-inner Vogan packet. -/
theorem hasPacketGammaMatch_jordan3 : HasPacketGammaMatch jordanPacket3 :=
  mk_self_packet_match isWeilDeligne_jordanShearWD3 isTemperedTriple_jordan3
    eulerRecipPoly_jordanShearWD3.1 (by norm_num [Matrix.det_fin_three])
    (by norm_num [Matrix.det_fin_three]) (by norm_num [Matrix.det_fin_three])
private theorem hasPacketGammaMatch_jordanAlt3 : HasPacketGammaMatch jordanAltPacket3 :=
  mk_self_packet_match isWeilDeligne_jordanShearWD3 isTemperedTriple_jordan3
    eulerRecipPoly_jordanShearWD3.1 (by norm_num [Matrix.det_fin_three])
    (by norm_num [Matrix.det_fin_three]) (by norm_num [Matrix.det_fin_three])
/-- Packet gamma matching for the rank-2 unramified pure-inner Vogan packet. -/
theorem hasPacketGammaMatch_unram2 : HasPacketGammaMatch unramPacket2 :=
  mk_self_packet_match isUnramifiedPair_unramWD2.1 isTemperedTriple_unram2
    eulerRecipPoly_unramOffDiagWD2.2.2.2 (by norm_num [Matrix.det_fin_two])
    (by norm_num [Matrix.det_fin_two]) (by norm_num [Matrix.det_fin_two])
/-- Global rank-$2$ unitary doubling lift over $\mathbb{Q}(i)/\mathbb{Q}$ at $q_v = 3, 5$. -/
noncomputable def globalRank2Lift : GlobalDoublingLift (Fin 2) 2 ℚ ℚ :=
  ⟨-1, -1, Finset.univ, ![steinbergPacket2, unramPacket2], ![1, -1], ![1 / 3, 1 / 5], 3 / 4⟩
/-- Global rank-$3$ unitary doubling lift over $\mathbb{Q}(\sqrt{-3})/\mathbb{Q}$. -/
noncomputable def globalRank3Lift : GlobalDoublingLift (Fin 2) 3 ℚ ℚ :=
  ⟨-3, -1, Finset.univ, ![jordanAltPacket3, jordanPacket3], ![-1, 1], ![1 / 4, 1 / 5], 5 / 6⟩
theorem ground_globalLift_fields_a :
    globalRank2Lift.quadDisc = -1 ∧ globalRank3Lift.archHasse = -1 ∧
      globalRank2Lift.ramifiedPlaces = Finset.univ ∧ globalRank3Lift.partialLVal = 5 / 6 :=
  ⟨rfl, rfl, rfl, rfl⟩
theorem ground_globalLift_fields_b : globalRank2Lift.localPacket 0 = steinbergPacket2 ∧
      globalRank3Lift.localPacket 0 = jordanAltPacket3 ∧
      globalRank2Lift.localHasse 1 = -1 ∧ globalRank3Lift.localEvalPt 0 = 1 / 4 :=
  ⟨rfl, rfl, rfl, rfl⟩
private theorem isNonsquare_of_neg {n : ℕ} {G : GlobalDoublingLift (Fin 2) n ℚ ℚ}
    (hneg : G.quadDisc < 0) : IsNonsquareExt G :=
  ⟨Module.finrank_pos, NumberField.discr_ne_zero ℚ, fun a ha =>
    not_lt_of_ge (sq_nonneg a) (ha.symm ▸ hneg)⟩
theorem isNonsquareExt_rank2Lift : IsNonsquareExt globalRank2Lift :=
  isNonsquare_of_neg (by norm_num [globalRank2Lift])
private theorem mk_global_fin2 {n : ℕ} {G : GlobalDoublingLift (Fin 2) n ℚ ℚ}
    (hneg : G.quadDisc < 0) (hhasse : globalHasseSign G = 1)
    (hp0 : HasPacketGammaMatch (G.localPacket 0)) (hp1 : HasPacketGammaMatch (G.localPacket 1))
    (hx0 : G.localEvalPt 0 ≠ 0) (hx1 : G.localEvalPt 1 ≠ 0) : HasGlobalGammaMatch G := by
  refine ⟨⟨isNonsquare_of_neg hneg, hhasse, fun v _ => ?_, fun v _ => ?_⟩, fun v _ => ?_⟩
  · fin_cases v
    · exact hp0.1
    · exact hp1.1
  · fin_cases v
    · exact hx0
    · exact hx1
  · fin_cases v
    · exact hp0
    · exact hp1
theorem hasGlobalGammaMatch_rank2Lift : HasGlobalGammaMatch globalRank2Lift :=
  mk_global_fin2 (by norm_num [globalRank2Lift]) (by
      unfold globalHasseSign globalRank2Lift
      decide)
    hasPacketGammaMatch_steinberg2 hasPacketGammaMatch_unram2
    (by norm_num [globalRank2Lift]) (by norm_num [globalRank2Lift])
theorem isCoherentLift_rank2Lift : IsCoherentLift globalRank2Lift :=
  hasGlobalGammaMatch_rank2Lift.1
private theorem hasGlobalGammaMatch_rank3Lift : HasGlobalGammaMatch globalRank3Lift :=
  mk_global_fin2 (by norm_num [globalRank3Lift]) (by
      unfold globalHasseSign globalRank3Lift
      decide)
    hasPacketGammaMatch_jordanAlt3 hasPacketGammaMatch_jordan3
    (by norm_num [globalRank3Lift]) (by norm_num [globalRank3Lift])
theorem ground_global_rallis_lifts :
    completedDoublingLVal globalRank2Lift = completedBaseChangeLVal globalRank2Lift ∧
      completedDoublingLVal globalRank3Lift = completedBaseChangeLVal globalRank3Lift ∧
      completedDoublingLVal globalRank2Lift ≠ 0 ∧ completedDoublingLVal globalRank3Lift ≠ 0 := by
  have hnz2 := (completedDoubling_ne_zero_iff hasGlobalGammaMatch_rank2Lift (fun v _ => by
    fin_cases v
    · change (eulerRecipPoly steinbergWD2).eval (1 / 3 : ℚ) ≠ 0
      rw [eulerRecipPoly_steinbergWD2.1]
      norm_num
    · change (eulerRecipPoly unramOffDiagWD2).eval (1 / 5 : ℚ) ≠ 0
      rw [eulerRecipPoly_unramOffDiagWD2.2.2.2]
      norm_num)).2.1.mpr (by norm_num [globalRank2Lift])
  have hnz3 := (completedDoubling_ne_zero_iff hasGlobalGammaMatch_rank3Lift (fun v _ => by
    fin_cases v
    · change (eulerRecipPoly jordanShearWD3).eval (1 / 4 : ℚ) ≠ 0
      rw [eulerRecipPoly_jordanShearWD3.1]
      norm_num
    · change (eulerRecipPoly jordanShearWD3).eval (1 / 5 : ℚ) ≠ 0
      rw [eulerRecipPoly_jordanShearWD3.1]
      norm_num)).2.1.mpr (by norm_num [globalRank3Lift])
  exact ⟨completedDoubling_eq_bc hasGlobalGammaMatch_rank2Lift,
    completedDoubling_eq_bc hasGlobalGammaMatch_rank3Lift, hnz2, hnz3⟩
/-- Tempered trivial self-dual reference Euler triple at $q_v = 9$. -/
noncomputable def nonTempTripleA : EulerTriple ℚ := ⟨9, 1, 1, 1, 1⟩
/-- Non-tempered self-dual complementary-series Euler triple $P(X) = P^\vee(X) = 1 - 3 X$ at
$q_v = 9$, sharing the pole root $X = 1/3$ with its $q_v$-reflected partner. -/
noncomputable def nonTempTripleB : EulerTriple ℚ := ⟨9, 1 - C 3 * X, 1 - C 3 * X, -1 / 3, 0⟩
/-- **Sharpness Counterexample 1: Failure of Unique Recovery Without Tempered Coprimality.** -/
theorem recovery_without_coprime_fails :
    IsNormalizedTriple nonTempTripleA ∧ IsNormalizedTriple nonTempTripleB ∧
      HasSameGamma nonTempTripleA nonTempTripleB ∧
      nonTempTripleA.eulerPoly ≠ nonTempTripleB.eulerPoly := by
  have hNA : IsNormalizedTriple nonTempTripleA :=
    ⟨by decide, by simp [nonTempTripleA], by simp [nonTempTripleA], by norm_num [nonTempTripleA]⟩
  have hNB : IsNormalizedTriple nonTempTripleB :=
    ⟨by decide, by simp [nonTempTripleB], by simp [nonTempTripleB], by norm_num [nonTempTripleB]⟩
  have hsame : HasSameGamma nonTempTripleA nonTempTripleB := by
    refine ⟨rfl, fun x hx _ _ _ hPdB => ?_⟩
    have hd_ne : 1 - 3 * ((9 : ℚ)⁻¹ * x⁻¹) ≠ 0 := by simpa [nonTempTripleB, dualArg] using hPdB
    have hden : 3 * x - 1 ≠ 0 := fun h0 => hd_ne (by
      rw [show x = 1 / 3 by linarith]
      norm_num)
    unfold gammaVal nonTempTripleA nonTempTripleB dualArg
    simp only [eval_epsMonom, pow_one, pow_zero, Polynomial.eval_one,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [show 1 - 3 * (((9 : ℕ) : ℚ)⁻¹ * x⁻¹) = (3 * x - 1) / (3 * x) by
      field_simp [hx]
      ring, inv_div]
    calc
      (1 : ℚ) * x * 1 * 1⁻¹ = x * ((3 * x - 1) * (3 * x - 1)⁻¹) := by
        rw [mul_inv_cancel₀ hden]
        ring
      _ = -1 / 3 * 1 * (1 - 3 * x) * (3 * x / (3 * x - 1)) := by ring
  refine ⟨hNA, hNB, hsame, fun hP => ?_⟩
  have hev := congrArg (Polynomial.eval 1) hP
  simp [nonTempTripleA, nonTempTripleB] at hev
  norm_num at hev
/-- **Sharpness Counterexample 2: Ramified Monodromy Degree Drop Breaks the Unramified Formula.** -/
theorem ramified_degree_drop_sharpness : (eulerRecipPoly steinbergWD2).natDegree < 2 ∧
      eulerRecipPoly steinbergWD2 ≠ recipDetPoly steinbergWD2.frob ∧
      (eulerRecipPoly jordanShearWD3).natDegree < 3 ∧
      eulerRecipPoly jordanShearWD3 ≠ recipDetPoly jordanShearWD3.frob := by
  refine ⟨natDegree_lt_of_ramified isRamifiedPair_steinbergWD2, fun heq => ?_,
    natDegree_lt_of_ramified ⟨isWeilDeligne_jordanShearWD3, fun h0 => ?_⟩, fun heq => ?_⟩
  · have hev := congrArg (Polynomial.eval (1 / 3 : ℚ)) heq
    rw [eulerRecipPoly_steinbergWD2.1] at hev
    unfold recipDetPoly steinbergWD2 at hev
    simp [Matrix.det_fin_two] at hev
    norm_num at hev
  · have h02 : jordanShearWD3.monodromy 0 2 = 0 := congr_fun (congr_fun h0 0) 2
    norm_num [jordanShearWD3] at h02
  · have hev := congrArg (Polynomial.eval (1 / 5 : ℚ)) heq
    rw [eulerRecipPoly_jordanShearWD3.1] at hev
    unfold recipDetPoly jordanShearWD3 at hev
    simp [Matrix.det_fin_three] at hev
    norm_num at hev
/-- **Sharpness Counterexample 3: Degenerate $q_v = 1$ Collapse.** -/
theorem degenerate_qv_one_obstruction : (1 : ℚ) - (1 : ℚ)⁻¹ = 0 ∧
      ¬ IsCoprime (1 - X : Polynomial ℚ) (dualReflectedPoly 1 (1 - X)) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℚ).trace ≠ 0 ∧
      ((1 : ℕ) : ℚ) • ((1 : Matrix (Fin 2) (Fin 2) ℚ) * 1) = 1 * 1 := by
  refine ⟨by norm_num, fun hcop => ?_, by simp [Matrix.trace], by simp⟩
  rcases hcop with ⟨U, V, hUV⟩
  have href : dualReflectedPoly 1 (1 - X : Polynomial ℚ) = X - C 1 := by
    simpa using dualReflected_linear (qv := 1) (by decide) one_ne_zero
  have hev := congrArg (Polynomial.eval 1) hUV
  rw [href] at hev
  simp at hev
/-- **Sharpness Counterexample 4: Non-Isometric Hermitian Forms Inside a Single Vogan Packet.** -/
theorem pureInner_gram_vs_lfactor_sharpness :
    steinbergPacket2.quasiSplitRep.hasseEps ≠ steinbergPacket2.innerFormRep.hasseEps ∧
      steinbergPacket2.quasiSplitRep.hermitianGram.det ≠
        steinbergPacket2.innerFormRep.hermitianGram.det ∧
      steinbergPacket2.quasiSplitRep.doublingTriple.eulerPoly =
        steinbergPacket2.innerFormRep.doublingTriple.eulerPoly := by
  have hind := (doubling_indep_of_hasse hasPacketGammaMatch_steinberg2 1 (-1) 0).1
  rw [packetMember_one, packetMember_neg_one] at hind
  exact ⟨by decide, hasOppositeHasse_steinberg2.2.2, hind⟩

end GroundProducersAndSharpness

/-- Closed ground witnesses for rank-2 pure-inner and unramified unitary local representations. -/
theorem isTemperedRep_rank2_forms :
    IsTemperedRep innerFormSteinberg2 ∧ IsTemperedRep quasiSplitUnram2 ∧
      IsTemperedRep innerFormUnram2 :=
  ⟨hasPacketGammaMatch_steinberg2.1.2.2.1, hasPacketGammaMatch_unram2.1.2.1,
    hasPacketGammaMatch_unram2.1.2.2.1⟩

/-- Closed ground witnesses for rank-3 Jordan-shear unitary local representations. -/
theorem isTemperedRep_rank3_forms :
    IsTemperedRep quasiSplitJordan3 ∧ IsTemperedRep innerFormJordan3 ∧
      IsTemperedRep innerFormAltJordan3 :=
  ⟨hasPacketGammaMatch_jordan3.1.2.1, hasPacketGammaMatch_jordan3.1.2.2.1,
    hasPacketGammaMatch_jordanAlt3.1.2.2.1⟩

/-- Closed ground evaluation of activeLocalRep and globalHasseSign on globalRank2Lift. -/
theorem activeLocalRep_and_hasse_verified :
    activeLocalRep globalRank2Lift 0 = quasiSplitSteinberg2 ∧
      globalHasseSign globalRank2Lift = 1 :=
  ⟨rfl, by decide⟩

end RepresentationTheory.ClassicalGroups.DoublingShahidiMatch

end
