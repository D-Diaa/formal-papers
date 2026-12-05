module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.NovikovSeries.Multiplication

import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Small Quantum Cohomology of Projective Spaces, Grassmannians, and Siebert–Tian Presentations

This module develops three foundational algebraic constructions in small quantum cohomology:

1. **Siebert–Tian presentation**: `SiebertTianPresentation`,
   `siebertTian_transitionMatrix_det_eq_one`, `siebertTian_evQ_surjective`,
   `siebertTian_ker_evQ`, `siebertTianQuantumPresentationIso`, and
   `siebertTianQuantumPresentationMvIso`.
2. **Projective space $\mathrm{QH}^*(\mathbb{P}^n)$**: `ProjectiveSmallQuantumCohom n Λ q`,
   `hyperplaneClass_pow_succ`, `projectiveSpaceSmallQuantumCohomIso`,
   `projectiveSpace_smallQuantumCohom_iso`, residue Poincaré pairing
   symmetry/Frobenius/nondegeneracy, and the Seidel `ZMod (n + 1)` action instantiated on
   `TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)`.
3. **Grassmannians $\mathrm{QH}^*(\mathrm{Gr}(k, k + m))$**: `schubertCompletePoly`,
   `quantumGiambelliPoly`, `GrassmannSmallQuantumCohom`, the `k = 1` isomorphism, the complete
   quantum Pieri/Giambelli relations of $\mathrm{Gr}(2, 4)$, and the explicit
   Siebert–Tian presentation `projectiveSiebertTianPresentation` for all `n : ℕ`.
-/

public section

namespace PaperLib.Geometry.QuantumCohomWDVVSeidel

/-! ## Section 1: The Siebert–Tian Algebraic Presentation Theorem -/

section SiebertTian

/-- Setting all quantum parameters `X (Sum.inr j)` to `0` while keeping `X (Sum.inl i)`. -/
noncomputable def qZeroEval (k : Type*) [CommRing k] (r m : ℕ) :
    MvPolynomial (Fin r ⊕ Fin m) k →ₐ[k] MvPolynomial (Fin r) k :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X fun _ ↦ 0)

theorem qZeroEval_def (k : Type*) [CommRing k] (r m : ℕ) :
    qZeroEval k r m = MvPolynomial.aeval (Sum.elim MvPolynomial.X fun _ ↦ 0) := by rfl

@[simp] theorem qZeroEval_X_inl (k : Type*) [CommRing k] (r m : ℕ) (i : Fin r) :
    qZeroEval k r m (MvPolynomial.X (Sum.inl i)) = MvPolynomial.X i := by simp [qZeroEval_def]

@[simp] theorem qZeroEval_X_inr (k : Type*) [CommRing k] (r m : ℕ) (j : Fin m) :
    qZeroEval k r m (MvPolynomial.X (Sum.inr j)) = 0 := by simp [qZeroEval_def]

/-- Lifting classical polynomials in `Fin r` variables into `Fin r ⊕ Fin m` variables. -/
noncomputable def xLift (k : Type*) [CommRing k] (r m : ℕ) :
    MvPolynomial (Fin r) k →ₐ[k] MvPolynomial (Fin r ⊕ Fin m) k :=
  MvPolynomial.rename Sum.inl

theorem xLift_def (k : Type*) [CommRing k] (r m : ℕ) :
    xLift k r m = MvPolynomial.rename Sum.inl := by rfl

@[simp] theorem xLift_X (k : Type*) [CommRing k] (r m : ℕ) (i : Fin r) :
    xLift k r m (MvPolynomial.X i) = MvPolynomial.X (Sum.inl i) := by simp [xLift_def]

@[simp] theorem qZeroEval_xLift (k : Type*) [CommRing k] (r m : ℕ) (p : MvPolynomial (Fin r) k) :
    qZeroEval k r m (xLift k r m p) = p := by
  rw [qZeroEval_def, xLift_def, MvPolynomial.aeval_rename]
  exact MvPolynomial.aeval_X_left_apply p

/-- Lifting quantum parameter polynomials in `Fin m` variables into `Fin r ⊕ Fin m` variables. -/
noncomputable def qLift (k : Type*) [CommRing k] (r m : ℕ) :
    MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin r ⊕ Fin m) k :=
  MvPolynomial.rename Sum.inr

theorem qLift_def (k : Type*) [CommRing k] (r m : ℕ) :
    qLift k r m = MvPolynomial.rename Sum.inr := by rfl

@[simp] theorem qLift_X (k : Type*) [CommRing k] (r m : ℕ) (j : Fin m) :
    qLift k r m (MvPolynomial.X j) = MvPolynomial.X (Sum.inr j) := by simp [qLift_def]

/-- Input presentation for the Siebert–Tian algebraic presentation theorem for a quantum
deformation `A` over `k[q_1, ..., q_m]`. -/
structure SiebertTianPresentation (k : Type*) [CommRing k] (r m s : ℕ)
    (B : Type*) [Fintype B] [DecidableEq B]
    (A : Type*) [CommRing A] [Algebra k A] [Algebra (MvPolynomial (Fin m) k) A]
    [IsScalarTower k (MvPolynomial (Fin m) k) A] where
  /-- Weighted degrees of the classical polynomial generators $x_1, \dots, x_r$. -/
  degX : Fin r → ℕ
  /-- Weighted degrees of the quantum parameters $q_1, \dots, q_m$. -/
  degQ : Fin m → ℕ
  degQ_pos : ∀ j, 0 < degQ j
  /-- Cohomological degrees of the free basis elements. -/
  degB : B → ℕ
  /-- Free $k[q_1, \dots, q_m]$-module basis of the deformed ring `A`. -/
  basisA : Module.Basis B (MvPolynomial (Fin m) k) A
  /-- Quantum evaluation algebra homomorphism $k[x, q] \to A$. -/
  evQ : MvPolynomial (Fin r ⊕ Fin m) k →ₐ[k] A
  evQ_q : ∀ j, evQ (MvPolynomial.X (Sum.inr j)) =
    algebraMap (MvPolynomial (Fin m) k) A (MvPolynomial.X j)
  /-- Classical defining relations $f_1, \dots, f_s \in k[x]$. -/
  classRel : Fin s → MvPolynomial (Fin r) k
  /-- Weighted homogeneous degrees of the defining relations. -/
  degRel : Fin s → ℕ
  /-- Quantum-deformed lifts $\tilde f_1, \dots, \tilde f_s \in k[x, q]$ of `classRel`. -/
  quantRel : Fin s → MvPolynomial (Fin r ⊕ Fin m) k
  quantRel_homog : ∀ a,
    MvPolynomial.IsWeightedHomogeneous (Sum.elim degX degQ) (quantRel a) (degRel a)
  qZeroEval_quantRel : ∀ a, qZeroEval k r m (quantRel a) = classRel a
  evQ_quantRel : ∀ a, evQ (quantRel a) = 0
  /-- Homogeneous polynomial representatives $g_b \in k[x]$ of the classical basis. -/
  classBasisRep : B → MvPolynomial (Fin r) k
  classBasisRep_homog : ∀ b, MvPolynomial.IsWeightedHomogeneous degX (classBasisRep b) (degB b)
  class_span : ∀ d p, MvPolynomial.IsWeightedHomogeneous degX p d →
    ∃ (c : B → k) (h : Fin s → MvPolynomial (Fin r) k),
      p = ∑ b, MvPolynomial.C (c b) * classBasisRep b + ∑ a, h a * classRel a ∧
      (∀ b, c b ≠ 0 → degB b = d) ∧
      (∀ a, h a ≠ 0 →
        degRel a ≤ d ∧ MvPolynomial.IsWeightedHomogeneous degX (h a) (d - degRel a))
  M_lt : ∀ b b', degB b < degB b' →
    basisA.repr (evQ (xLift k r m (classBasisRep b))) b' = 0
  M_eq : ∀ b b', degB b = degB b' →
    basisA.repr (evQ (xLift k r m (classBasisRep b))) b' = if b = b' then 1 else 0

private noncomputable def splitAlgEquiv (k : Type*) [CommRing k] (r m : ℕ) :
    MvPolynomial (Fin r ⊕ Fin m) k ≃ₐ[k] MvPolynomial (Fin m) (MvPolynomial (Fin r) k) :=
  (MvPolynomial.sumAlgEquiv k (Fin r) (Fin m)).trans (MvPolynomial.commAlgEquiv k (Fin r) (Fin m))

private theorem splitAlgEquiv_xLift (k : Type*) [CommRing k] (r m : ℕ)
    (p : MvPolynomial (Fin r) k) : splitAlgEquiv k r m (xLift k r m p) = MvPolynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [splitAlgEquiv, xLift_def]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, xLift_X]; simp [splitAlgEquiv, MvPolynomial.sumAlgEquiv_X_inl]

private theorem splitAlgEquiv_qLift (k : Type*) [CommRing k] (r m : ℕ)
    (u : MvPolynomial (Fin m) k) :
    splitAlgEquiv k r m (qLift k r m u) = MvPolynomial.map MvPolynomial.C u := by
  induction u using MvPolynomial.induction_on with
  | C c => simp [splitAlgEquiv, qLift_def]
  | add u v hu hv => simp [map_add, hu, hv]
  | mul_X u j hu =>
    rw [map_mul, map_mul, map_mul, hu, qLift_X, MvPolynomial.map_X]
    simp [splitAlgEquiv, MvPolynomial.sumAlgEquiv_X_inr]

private theorem splitAlgEquiv_symm_monomial (k : Type*) [CommRing k] (r m : ℕ)
    (μ : Fin m →₀ ℕ) (p : MvPolynomial (Fin r) k) :
    (splitAlgEquiv k r m).symm (MvPolynomial.monomial μ p) =
      qLift k r m (MvPolynomial.monomial μ 1) * xLift k r m p := by
  apply (splitAlgEquiv k r m).injective
  rw [AlgEquiv.apply_symm_apply, map_mul, splitAlgEquiv_qLift, splitAlgEquiv_xLift,
    MvPolynomial.map_monomial, map_one, mul_comm, MvPolynomial.C_mul_monomial, mul_one]

private theorem weight_mapDomain {α β : Type*} (w : β → ℕ) (f : α → β) (d : α →₀ ℕ) :
    Finsupp.weight w (d.mapDomain f) = Finsupp.weight (w ∘ f) d := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])

private theorem finsupp_split_sum {r m : ℕ} (d : Fin r ⊕ Fin m →₀ ℕ) :
    d = (d.comapDomain Sum.inl Sum.inl_injective.injOn).mapDomain Sum.inl +
      (d.comapDomain Sum.inr Sum.inr_injective.injOn).mapDomain Sum.inr := by
  ext x; cases x with
  | inl i =>
    have h0 : (d.comapDomain Sum.inr Sum.inr_injective.injOn).mapDomain Sum.inr (Sum.inl i) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, h⟩ ↦ Sum.inr_ne_inl h
    simp [h0, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  | inr j =>
    have h0 : (d.comapDomain Sum.inl Sum.inl_injective.injOn).mapDomain Sum.inl (Sum.inr j) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, h⟩ ↦ Sum.inl_ne_inr h
    simp [h0, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]

private theorem monomial_split (k : Type*) [CommRing k] (r m : ℕ)
    (d : Fin r ⊕ Fin m →₀ ℕ) (c : k) :
    MvPolynomial.monomial d c =
      qLift k r m (MvPolynomial.monomial (d.comapDomain Sum.inr Sum.inr_injective.injOn) 1) *
        xLift k r m (MvPolynomial.monomial (d.comapDomain Sum.inl Sum.inl_injective.injOn) c) := by
  nth_rw 1 [finsupp_split_sum d]
  rw [qLift_def, xLift_def, MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, add_comm]

private theorem qZeroEval_eq_killCompl (k : Type*) [CommRing k] (r m : ℕ) :
    qZeroEval k r m = MvPolynomial.killCompl Sum.inl_injective := by
  classical
  apply MvPolynomial.algHom_ext; rintro (i | j)
  · ext s
    rw [qZeroEval_X_inl, MvPolynomial.coeff_killCompl, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hm : (Finsupp.single i 1).mapDomain (Sum.inl : Fin r → Fin r ⊕ Fin m) =
        Finsupp.single (Sum.inl i) 1 := by simp [Finsupp.mapDomain, Finsupp.sum_single_index]
    have hi : Finsupp.single (Sum.inl i : Fin r ⊕ Fin m) 1 = s.mapDomain Sum.inl ↔
        Finsupp.single i 1 = s := by
      rw [← hm]; exact (Finsupp.mapDomain_injective Sum.inl_injective).eq_iff
    simp only [hi]
  · simp only [qZeroEval_X_inr]; symm
    rw [MvPolynomial.X, MvPolynomial.killCompl_monomial, ite_eq_right_iff]
    intro h; exfalso
    have hmem : (Sum.inr j : Fin r ⊕ Fin m) ∈
        (Finsupp.single (Sum.inr j : Fin r ⊕ Fin m) 1).support := by simp
    rcases h hmem with ⟨_, h0⟩; cases h0

section SiebertTianTheorems

variable {k : Type*} [CommRing k] {r m s : ℕ}
  {B : Type*} [Fintype B] [DecidableEq B]
  {A : Type*} [CommRing A] [Algebra k A] [Algebra (MvPolynomial (Fin m) k) A]
  [IsScalarTower k (MvPolynomial (Fin m) k) A]

/-- Transition matrix over `k[q]` expressing `evQ (xLift (classBasisRep b))` in `D.basisA`. -/
noncomputable def SiebertTianPresentation.transitionMatrix
    (D : SiebertTianPresentation k r m s B A) : Matrix B B (MvPolynomial (Fin m) k) :=
  fun b b' ↦ D.basisA.repr (D.evQ (xLift k r m (D.classBasisRep b))) b'

@[simp] theorem SiebertTianPresentation.transitionMatrix_apply
    (D : SiebertTianPresentation k r m s B A) (b b' : B) :
    D.transitionMatrix b b' = D.basisA.repr (D.evQ (xLift k r m (D.classBasisRep b))) b' := by
  rfl

private theorem evQ_qLift (D : SiebertTianPresentation k r m s B A) (p : MvPolynomial (Fin m) k) :
    D.evQ (qLift k r m p) = algebraMap (MvPolynomial (Fin m) k) A p :=
  DFunLike.congr_fun (by
    apply MvPolynomial.algHom_ext; intro j; simp [D.evQ_q]
    : D.evQ.comp (qLift k r m) = IsScalarTower.toAlgHom k (MvPolynomial (Fin m) k) A) p

private theorem evQ_qLift_mul (D : SiebertTianPresentation k r m s B A)
    (p : MvPolynomial (Fin m) k) (P : MvPolynomial (Fin r ⊕ Fin m) k) :
    D.evQ (qLift k r m p * P) = p • D.evQ P := by rw [map_mul, evQ_qLift, Algebra.smul_def]

/-- The determinant of the Siebert–Tian transition matrix is `1`. -/
theorem siebertTian_transitionMatrix_det_eq_one
    (D : SiebertTianPresentation k r m s B A) : D.transitionMatrix.det = 1 := by
  rw [Matrix.det_apply', Finset.sum_eq_single (1 : Equiv.Perm B)]
  · simp [SiebertTianPresentation.transitionMatrix_apply, fun b ↦ D.M_eq b b rfl]
  · intro σ _ hσ
    suffices hprod : ∏ b : B, D.transitionMatrix (σ b) b = 0 by rw [hprod, mul_zero]
    by_contra hne
    have hent : ∀ b : B, D.transitionMatrix (σ b) b ≠ 0 :=
      fun b hb ↦ hne (Finset.prod_eq_zero (Finset.mem_univ b) hb)
    have hle : ∀ b : B, D.degB b ≤ D.degB (σ b) := fun b ↦ by
      by_contra hlt; exact hent b (D.M_lt (σ b) b (Nat.lt_of_not_le hlt))
    have hsum : ∑ b : B, D.degB (σ b) = ∑ b : B, D.degB b := Fintype.sum_equiv σ _ _ fun _ ↦ rfl
    have heq : ∀ b : B, D.degB (σ b) = D.degB b := fun b ↦
      ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun b ↦ D.degB b)
        (g := fun b ↦ D.degB (σ b)) (fun b _ ↦ hle b)).mp hsum.symm b (Finset.mem_univ b)).symm
    refine hσ (Equiv.ext fun b ↦ ?_)
    have hb := hent b
    rw [SiebertTianPresentation.transitionMatrix_apply, D.M_eq (σ b) b (heq b)] at hb
    split_ifs at hb with h <;> [exact h; exact False.elim (hb rfl)]
  · exact fun hm ↦ absurd (Finset.mem_univ 1) hm

/-- The Siebert–Tian evaluation map `D.evQ` is surjective onto `A`. -/
theorem siebertTian_evQ_surjective
    (D : SiebertTianPresentation k r m s B A) : Function.Surjective D.evQ := by
  classical
  let M := D.transitionMatrix
  have hdet : IsUnit M.det := by rw [siebertTian_transitionMatrix_det_eq_one D]; exact isUnit_one
  let N := M⁻¹; have hNM : N * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hbasis : ∀ b'' : B, ∃ P : MvPolynomial (Fin r ⊕ Fin m) k, D.evQ P = D.basisA b'' := fun b'' ↦
    ⟨∑ b : B, qLift k r m (N b'' b) * xLift k r m (D.classBasisRep b), by
      simp only [map_sum, evQ_qLift_mul]
      have hrep : ∀ b : B, D.evQ (xLift k r m (D.classBasisRep b)) =
          ∑ b' : B, M b b' • D.basisA b' := fun b ↦ (D.basisA.sum_repr _).symm
      simp_rw [hrep, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      trans ∑ b' : B, (1 : Matrix B B (MvPolynomial (Fin m) k)) b'' b' • D.basisA b'
      · exact Finset.sum_congr rfl fun b' _ ↦ by rw [← Finset.sum_smul, ← Matrix.mul_apply, hNM]
      · simp [Matrix.one_apply]⟩
  intro y; choose sec hsec using hbasis
  refine ⟨∑ b'' : B, qLift k r m (D.basisA.repr y b'') * sec b'', ?_⟩
  simp only [map_sum, evQ_qLift_mul, hsec, D.basisA.sum_repr]

private theorem coeff_split_isWeightedHomogeneous (D : SiebertTianPresentation k r m s B A)
    {P : MvPolynomial (Fin r ⊕ Fin m) k} {W : ℕ}
    (hP : P.IsWeightedHomogeneous (Sum.elim D.degX fun _ ↦ 0) W) (μ : Fin m →₀ ℕ) :
    ((splitAlgEquiv k r m P).coeff μ).IsWeightedHomogeneous D.degX W := by
  conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun d hd ↦ ?_
  have hw : Finsupp.weight (Sum.elim D.degX fun _ : Fin m ↦ 0) d = W := hP (by simpa using hd)
  rw [finsupp_split_sum d, map_add, weight_mapDomain, weight_mapDomain] at hw
  have hz : Finsupp.weight ((Sum.elim D.degX fun _ : Fin m ↦ 0) ∘ Sum.inr)
      (d.comapDomain Sum.inr Sum.inr_injective.injOn) = 0 := by simp [Finsupp.weight_apply]
  rw [hz, add_zero] at hw
  rw [monomial_split k r m d (P.coeff d), ← splitAlgEquiv_symm_monomial k r m _ _,
    AlgEquiv.apply_symm_apply, MvPolynomial.coeff_monomial]
  split_ifs
  · exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _ hw
  · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

private theorem quantumTail_bound (D : SiebertTianPresentation k r m s B A) (a : Fin s) :
    ∀ d ∈ (D.quantRel a - xLift k r m (D.classRel a)).support,
      Finsupp.weight (Sum.elim D.degX fun _ ↦ 0) d < D.degRel a := by
  intro d hd; let tail := D.quantRel a - xLift k r m (D.classRel a)
  have hzero : qZeroEval k r m tail = 0 := by simp [tail, D.qZeroEval_quantRel]
  have hd_inr : ∃ j : Fin m, d (Sum.inr j) ≠ 0 := by
    by_contra hno; push Not at hno
    have hsplit : d = (d.comapDomain Sum.inl Sum.inl_injective.injOn).mapDomain Sum.inl := by
      ext x; cases x with
      | inl i =>
        rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.comapDomain_apply]
      | inr j =>
        rw [Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨_, h⟩ ↦ Sum.inl_ne_inr h), hno j]
    have hcoeff := congrArg (fun p : MvPolynomial (Fin r) k ↦
      p.coeff (d.comapDomain Sum.inl Sum.inl_injective.injOn)) hzero
    rw [qZeroEval_eq_killCompl, MvPolynomial.coeff_killCompl, ← hsplit] at hcoeff
    exact (MvPolynomial.mem_support_iff.mp hd) hcoeff
  have hd_in_q : d ∈ (D.quantRel a).support := by
    have hcoeff_xlift : (xLift k r m (D.classRel a)).coeff d = 0 := by
      rcases hd_inr with ⟨j, hj⟩; rw [xLift_def]
      refine MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu ↦ False.elim (hj ?_)
      exact hu ▸ Finsupp.mapDomain_of_notMem_range u (Sum.inr j) (fun ⟨_, h⟩ ↦ Sum.inl_ne_inr h)
    have hd_nz : tail.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_sub, hcoeff_xlift, sub_zero] at hd_nz
    exact MvPolynomial.mem_support_iff.mpr hd_nz
  have hhom := D.quantRel_homog a (MvPolynomial.mem_support_iff.mp hd_in_q)
  rw [finsupp_split_sum d, map_add, weight_mapDomain, weight_mapDomain] at hhom
  have hc1 : Sum.elim D.degX D.degQ ∘ Sum.inl = D.degX := rfl
  have hc2 : Sum.elim D.degX D.degQ ∘ Sum.inr = D.degQ := rfl
  rw [hc1, hc2] at hhom
  rcases hd_inr with ⟨j, hj⟩
  have hposQ : 0 < Finsupp.weight D.degQ (d.comapDomain Sum.inr Sum.inr_injective.injOn) :=
    lt_of_lt_of_le (D.degQ_pos j)
      (Finsupp.le_weight_of_ne_zero (fun _ ↦ Nat.zero_le _) (by simpa using hj))
  have hwX : Finsupp.weight (Sum.elim D.degX fun _ ↦ 0) d =
      Finsupp.weight D.degX (d.comapDomain Sum.inl Sum.inl_injective.injOn) := by
    nth_rw 1 [finsupp_split_sum d]; rw [map_add, weight_mapDomain, weight_mapDomain]
    simp [Finsupp.weight_apply]
  rw [hwX]; omega

private theorem support_weight_lt_mul_three (w : Fin r ⊕ Fin m → ℕ)
    {f g h : MvPolynomial (Fin r ⊕ Fin m) k} {a b c : ℕ}
    (hf : ∀ d ∈ f.support, Finsupp.weight w d ≤ a) (hg : ∀ d ∈ g.support, Finsupp.weight w d ≤ b)
    (hh : ∀ d ∈ h.support, Finsupp.weight w d < c) :
    ∀ d ∈ (f * g * h).support, Finsupp.weight w d < a + b + c := by
  intro d hd
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd) with ⟨d12, hd12, d3, hd3, rfl⟩
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd12) with ⟨d1, hd1, d2, hd2, rfl⟩
  have h1 := hf d1 hd1; have h2 := hg d2 hd2; have h3 := hh d3 hd3; rw [map_add, map_add]; omega

private theorem exists_basisRep_sub_mem_ideal (D : SiebertTianPresentation k r m s B A) :
    ∀ (W : ℕ) (P : MvPolynomial (Fin r ⊕ Fin m) k),
      P.weightedTotalDegree (Sum.elim D.degX fun _ ↦ 0) ≤ W →
      ∃ c : B → MvPolynomial (Fin m) k,
        P - ∑ b : B, qLift k r m (c b) * xLift k r m (D.classBasisRep b) ∈
          Ideal.span (Set.range D.quantRel) := by
  classical
  let wX0 : Fin r ⊕ Fin m → ℕ := Sum.elim D.degX fun _ ↦ 0
  let I : Ideal (MvPolynomial (Fin r ⊕ Fin m) k) := Ideal.span (Set.range D.quantRel)
  let qL := qLift k r m; let xL := xLift k r m
  let qm (μ : Fin m →₀ ℕ) := qL (MvPolynomial.monomial μ 1)
  intro W; induction W using Nat.strong_induction_on with
  | ind W ih =>
    intro P hPW
    let PW := MvPolynomial.weightedHomogeneousComponent wX0 W P
    have hPW_hom : PW.IsWeightedHomogeneous wX0 W :=
      MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous W P
    let Q := splitAlgEquiv k r m PW
    have hPW_sum : PW = ∑ μ ∈ Q.support, qm μ * xL (Q.coeff μ) := by
      conv_lhs => rw [← (splitAlgEquiv k r m).symm_apply_apply PW,
        show splitAlgEquiv k r m PW = Q from rfl, Q.as_sum, map_sum]
      exact Finset.sum_congr rfl fun μ _ ↦ splitAlgEquiv_symm_monomial k r m μ (Q.coeff μ)
    have hcoeff_hom : ∀ μ ∈ Q.support, (Q.coeff μ).IsWeightedHomogeneous D.degX W :=
      fun μ _ ↦ coeff_split_isWeightedHomogeneous D hPW_hom μ
    have hspan : ∀ μ : Fin m →₀ ℕ, ∃ (c : B → k) (h : Fin s → MvPolynomial (Fin r) k),
        (Q.coeff μ).IsWeightedHomogeneous D.degX W →
        Q.coeff μ = ∑ b, MvPolynomial.C (c b) * D.classBasisRep b + ∑ a, h a * D.classRel a ∧
        (∀ a, h a ≠ 0 → D.degRel a ≤ W ∧
          MvPolynomial.IsWeightedHomogeneous D.degX (h a) (W - D.degRel a)) := fun μ ↦ by
      by_cases hμ : (Q.coeff μ).IsWeightedHomogeneous D.degX W
      · obtain ⟨c, h, h1, _, h3⟩ := D.class_span W (Q.coeff μ) hμ; exact ⟨c, h, fun _ ↦ ⟨h1, h3⟩⟩
      · exact ⟨0, 0, fun hbad ↦ absurd hbad hμ⟩
    choose cμ hμ hspec using hspan
    let cTop (b : B) := ∑ μ ∈ Q.support, MvPolynomial.monomial μ (cμ μ b)
    let tail (a : Fin s) := D.quantRel a - xL (D.classRel a)
    let T0 := ∑ μ ∈ Q.support, ∑ a : Fin s, qm μ * xL (hμ μ a) * xL (D.classRel a)
    let T1 := ∑ μ ∈ Q.support, ∑ a : Fin s, qm μ * xL (hμ μ a) * tail a
    let P' := (P - PW) - T1
    have hcong : P - ∑ b : B, qL (cTop b) * xL (D.classBasisRep b) - P' ∈ I := by
      have hstep1 : PW = ∑ b : B, qL (cTop b) * xL (D.classBasisRep b) + T0 := by
        have hμ_eq : ∀ μ ∈ Q.support, qm μ * xL (Q.coeff μ) =
            (∑ b : B, qL (MvPolynomial.monomial μ (cμ μ b)) * xL (D.classBasisRep b)) +
            ∑ a : Fin s, qm μ * xL (hμ μ a) * xL (D.classRel a) := fun μ hμm ↦ by
          rw [(hspec μ (hcoeff_hom μ hμm)).1, map_add, map_sum, map_sum, mul_add,
            Finset.mul_sum, Finset.mul_sum]; congr 1
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hc : xL (MvPolynomial.C (cμ μ b)) = qL (MvPolynomial.C (cμ μ b)) := by
              simp [xL, xLift_def, qL, qLift_def]
            dsimp only [qm]
            rw [map_mul, hc, ← mul_assoc, ← map_mul, mul_comm (MvPolynomial.monomial μ 1),
              MvPolynomial.C_mul_monomial, mul_one]
          · exact Finset.sum_congr rfl fun a _ ↦ by rw [map_mul, mul_assoc]
        rw [hPW_sum, Finset.sum_congr rfl hμ_eq, Finset.sum_add_distrib]; congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ by dsimp only [cTop]; rw [map_sum, Finset.sum_mul]
      have hexpr : P - ∑ b : B, qL (cTop b) * xL (D.classBasisRep b) - P' =
          ∑ μ ∈ Q.support, ∑ a : Fin s, qm μ * xL (hμ μ a) * D.quantRel a := by
        rw [show P - ∑ b : B, qL (cTop b) * xL (D.classBasisRep b) - P' =
            (PW - ∑ b : B, qL (cTop b) * xL (D.classBasisRep b)) + T1 by dsimp [P']; ring,
          hstep1, add_sub_cancel_left]
        dsimp only [T0, T1, tail]; simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexpr]
      exact I.sum_mem fun _ _ ↦ I.sum_mem fun a _ ↦
        I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self a))
    have hP'_lt : ∀ d ∈ P'.support, Finsupp.weight wX0 d < W := by
      intro d hd
      rcases Finset.mem_union.mp (MvPolynomial.support_sub (Fin r ⊕ Fin m) _ _ hd) with h1 | h2
      · have hnz := MvPolynomial.mem_support_iff.mp h1
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_weightedHomogeneousComponent] at hnz
        split_ifs at hnz with heq
        · exact absurd (sub_self (P.coeff d)) hnz
        · exact lt_of_le_of_ne (le_trans (MvPolynomial.le_weightedTotalDegree wX0
            (MvPolynomial.mem_support_iff.mpr fun hc ↦ by simp [hc] at hnz)) hPW) heq
      · rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum h2) with ⟨μ, hμ_mem, hd_μ⟩
        rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hd_μ) with ⟨a, _, hd_a⟩
        obtain ⟨_, hhom_h⟩ := (hspec μ (hcoeff_hom μ hμ_mem)).2 a fun hz ↦ by simp [hz] at hd_a
        have hlt := support_weight_lt_mul_three wX0 (a := 0) (b := W - D.degRel a) (c := D.degRel a)
          (fun d1 hd1 ↦ by
            dsimp only [qm, qL] at hd1; rw [qLift_def, MvPolynomial.rename_monomial] at hd1
            rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd1),
              weight_mapDomain]
            simp [wX0, Finsupp.weight_apply])
          (fun d2 hd2 ↦ by
            have hd2_nz : (xL (hμ μ a)).coeff d2 ≠ 0 := MvPolynomial.mem_support_iff.mp hd2
            dsimp only [xL] at hd2_nz; rw [xLift_def] at hd2_nz
            obtain ⟨u, hu_eq, hu_nz⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd2_nz
            rw [← hu_eq, weight_mapDomain]; exact le_of_eq (hhom_h hu_nz))
          (quantumTail_bound D a) d hd_a
        omega
    by_cases hW : W = 0
    · subst hW
      have hP'0 : P' = 0 := by
        ext d; by_contra hne; have := hP'_lt d (MvPolynomial.mem_support_iff.mpr hne); omega
      exact ⟨cTop, by simpa [hP'0] using hcong⟩
    · obtain ⟨cBot, hcBot⟩ := ih (W - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hW) zero_lt_one) P'
        (Finset.sup_le fun d hd ↦ by
          have hlt : Finsupp.weight (Sum.elim D.degX fun _ ↦ 0) d < W := hP'_lt d hd
          omega)
      refine ⟨fun b ↦ cTop b + cBot b, ?_⟩
      rw [show P - ∑ b : B, qL (cTop b + cBot b) * xL (D.classBasisRep b) =
          (P - ∑ b : B, qL (cTop b) * xL (D.classBasisRep b) - P') +
          (P' - ∑ b : B, qL (cBot b) * xL (D.classBasisRep b)) by
        simp only [map_add, add_mul, Finset.sum_add_distrib]; ring]
      exact I.add_mem hcong hcBot

/-- Kernel of the Siebert–Tian map: `RingHom.ker D.evQ = Ideal.span (Set.range D.quantRel)`. -/
theorem siebertTian_ker_evQ (D : SiebertTianPresentation k r m s B A) :
    RingHom.ker (D.evQ : MvPolynomial (Fin r ⊕ Fin m) k →+* A) =
      Ideal.span (Set.range D.quantRel) := by
  classical
  let I : Ideal (MvPolynomial (Fin r ⊕ Fin m) k) := Ideal.span (Set.range D.quantRel)
  have hle_ker : I ≤ RingHom.ker (D.evQ : MvPolynomial (Fin r ⊕ Fin m) k →+* A) := by
    rw [Ideal.span_le]; rintro x ⟨a, rfl⟩; exact D.evQ_quantRel a
  apply le_antisymm _ hle_ker; intro P hP
  obtain ⟨c, hc_mem⟩ := exists_basisRep_sub_mem_ideal D
    (P.weightedTotalDegree (Sum.elim D.degX fun _ ↦ 0)) P (le_refl _)
  have hsum_zero : D.evQ (∑ b : B, qLift k r m (c b) * xLift k r m (D.classBasisRep b)) = 0 := by
    have h0 : D.evQ (P - ∑ b : B, qLift k r m (c b) * xLift k r m (D.classBasisRep b)) = 0 :=
      hle_ker hc_mem
    rwa [map_sub, show D.evQ P = 0 from hP, zero_sub, neg_eq_zero] at h0
  have hlin : ∑ b' : B, (Matrix.mulVec D.transitionMatrix.transpose c) b' • D.basisA b' = 0 := by
    calc ∑ b' : B, (Matrix.mulVec D.transitionMatrix.transpose c) b' • D.basisA b'
        = ∑ b : B, c b • ∑ b' : B, D.transitionMatrix b b' • D.basisA b' := by
          simp_rw [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_smul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun b' _ ↦ by rw [smul_smul, mul_comm]
      _ = ∑ b : B, c b • D.evQ (xLift k r m (D.classBasisRep b)) :=
          Finset.sum_congr rfl fun b _ ↦ congrArg (c b • ·) (D.basisA.sum_repr _)
      _ = D.evQ (∑ b : B, qLift k r m (c b) * xLift k r m (D.classBasisRep b)) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun b _ ↦ (evQ_qLift_mul D _ _).symm
      _ = 0 := hsum_zero
  have hvec : Matrix.mulVec D.transitionMatrix.transpose c = 0 := by
    funext b'; simpa [map_sum, map_smul, Finsupp.single_apply] using
      congrArg (fun x : A ↦ D.basisA.repr x b') hlin
  have hdetT : IsUnit D.transitionMatrix.transpose.det := by
    rw [Matrix.det_transpose, siebertTian_transitionMatrix_det_eq_one D]; exact isUnit_one
  have hc0 : c = 0 := by
    have hmul := congrArg (Matrix.mulVec D.transitionMatrix.transpose⁻¹) hvec
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
  simpa [hc0] using hc_mem

/-- Siebert–Tian `k`-algebra isomorphism `k[x, q] / ⟨quantRel⟩ ≃ₐ[k] A`. -/
noncomputable def siebertTianQuantumPresentationIso
    (D : SiebertTianPresentation k r m s B A) :
    (MvPolynomial (Fin r ⊕ Fin m) k ⧸ Ideal.span (Set.range D.quantRel)) ≃ₐ[k] A :=
  (Ideal.quotientEquivAlgOfEq k (siebertTian_ker_evQ D).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (siebertTian_evQ_surjective D))

@[simp] theorem siebertTianQuantumPresentationIso_mk (D : SiebertTianPresentation k r m s B A)
    (P : MvPolynomial (Fin r ⊕ Fin m) k) :
    siebertTianQuantumPresentationIso D
      (Ideal.Quotient.mk (Ideal.span (Set.range D.quantRel)) P) = D.evQ P := by rfl

theorem siebertTianQuantumPresentationIso_qLift
    (D : SiebertTianPresentation k r m s B A) (p : MvPolynomial (Fin m) k) :
    siebertTianQuantumPresentationIso D
      (Ideal.Quotient.mk (Ideal.span (Set.range D.quantRel)) (qLift k r m p)) =
      algebraMap (MvPolynomial (Fin m) k) A p := by
  rw [siebertTianQuantumPresentationIso_mk, evQ_qLift]

/-- Iterated quantum relations in `k[q_1, ..., q_m][x_1, ..., x_r]`. -/
noncomputable def SiebertTianPresentation.iterQuantRel
    (D : SiebertTianPresentation k r m s B A) :
    Fin s → MvPolynomial (Fin r) (MvPolynomial (Fin m) k) :=
  fun a ↦ MvPolynomial.sumAlgEquiv k (Fin r) (Fin m) (D.quantRel a)

/-- The `k[q]`-algebra presentation isomorphism `(k[q][x] / ⟨iterQuantRel⟩) ≃ₐ[k[q]] A`. -/
noncomputable def siebertTianQuantumPresentationMvIso
    (D : SiebertTianPresentation k r m s B A) :
    (MvPolynomial (Fin r) (MvPolynomial (Fin m) k) ⧸
      Ideal.span (Set.range D.iterQuantRel)) ≃ₐ[MvPolynomial (Fin m) k] A := by
  classical
  let eSum := MvPolynomial.sumAlgEquiv k (Fin r) (Fin m)
  let evIter : MvPolynomial (Fin r) (MvPolynomial (Fin m) k) →ₐ[MvPolynomial (Fin m) k] A :=
    MvPolynomial.aeval fun i ↦ D.evQ (MvPolynomial.X (Sum.inl i))
  have hev : ∀ P : MvPolynomial (Fin r ⊕ Fin m) k, evIter (eSum P) = D.evQ P := fun P ↦
    DFunLike.congr_fun (by
      apply MvPolynomial.algHom_ext; rintro (i | j) <;> simp [evIter, eSum, D.evQ_q]
      : (evIter.restrictScalars k).comp eSum.toAlgHom = D.evQ) P
  have hsurj : Function.Surjective evIter := fun a ↦ by
    obtain ⟨P, rfl⟩ := siebertTian_evQ_surjective D a; exact ⟨eSum P, hev P⟩
  have hker : RingHom.ker (evIter : MvPolynomial (Fin r) (MvPolynomial (Fin m) k) →+* A) =
      Ideal.span (Set.range D.iterQuantRel) := by
    apply le_antisymm
    · intro Q hQ; obtain ⟨P, rfl⟩ := eSum.surjective Q
      have hP : P ∈ RingHom.ker (D.evQ : MvPolynomial (Fin r ⊕ Fin m) k →+* A) := by
        change D.evQ P = 0; rw [← hev P]; exact hQ
      rw [siebertTian_ker_evQ D] at hP
      have himg : Ideal.span (Set.range D.iterQuantRel) =
          Ideal.map (eSum : MvPolynomial (Fin r ⊕ Fin m) k →+* _)
            (Ideal.span (Set.range D.quantRel)) := by
        rw [Ideal.map_span]; congr 1; ext y; simp [SiebertTianPresentation.iterQuantRel, eSum]
      rw [himg]; exact Ideal.mem_map_of_mem _ hP
    · rw [Ideal.span_le]; rintro y ⟨a, rfl⟩
      change evIter (eSum (D.quantRel a)) = 0; rw [hev, D.evQ_quantRel]
  exact (Ideal.quotientEquivAlgOfEq (MvPolynomial (Fin m) k) hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)

end SiebertTianTheorems

end SiebertTian

/-! ## Section 2: Small Quantum Cohomology of Projective Space $\mathbb{P}^n$ -/

section ProjectiveSpace

/-- Small quantum cohomology ring $\mathrm{QH}^*(\mathbb{P}^n; \Lambda)$ at parameter `q : Λ`. -/
@[ext]
structure ProjectiveSmallQuantumCohom (n : ℕ) (Λ : Type*) [CommRing Λ] (q : Λ) where
  /-- Coordinate of $H^i$ for $0 \le i \le n$. -/
  coeff : Fin (n + 1) → Λ

namespace ProjectiveSmallQuantumCohom

section AlgebraInstances

variable {n : ℕ} {Λ : Type*} [CommRing Λ] {q : Λ}

instance instZero : Zero (ProjectiveSmallQuantumCohom n Λ q) := ⟨⟨0⟩⟩

instance instOne : One (ProjectiveSmallQuantumCohom n Λ q) :=
  ⟨⟨fun k ↦ if k.val = 0 then 1 else 0⟩⟩

instance instAdd : Add (ProjectiveSmallQuantumCohom n Λ q) :=
  ⟨fun u v ↦ ⟨fun k ↦ u.coeff k + v.coeff k⟩⟩

instance instNeg : Neg (ProjectiveSmallQuantumCohom n Λ q) := ⟨fun u ↦ ⟨fun k ↦ -u.coeff k⟩⟩

instance instSub : Sub (ProjectiveSmallQuantumCohom n Λ q) :=
  ⟨fun u v ↦ ⟨fun k ↦ u.coeff k - v.coeff k⟩⟩

instance instSMul {R : Type*} [SMul R Λ] : SMul R (ProjectiveSmallQuantumCohom n Λ q) :=
  ⟨fun r u ↦ ⟨fun k ↦ r • u.coeff k⟩⟩

instance instMul : Mul (ProjectiveSmallQuantumCohom n Λ q) :=
  ⟨fun u v ↦ ⟨fun k ↦
    (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      if i.val + j.val = k.val then u.coeff i * v.coeff j else 0) +
    q * (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      if i.val + j.val = k.val + (n + 1) then u.coeff i * v.coeff j else 0)⟩⟩

@[simp, grind =] theorem zero_coeff (k : Fin (n + 1)) :
    (0 : ProjectiveSmallQuantumCohom n Λ q).coeff k = 0 := rfl

@[simp, grind =] theorem one_coeff (k : Fin (n + 1)) :
    (1 : ProjectiveSmallQuantumCohom n Λ q).coeff k = if k.val = 0 then 1 else 0 := rfl

@[simp, grind =] theorem add_coeff (u v : ProjectiveSmallQuantumCohom n Λ q) (k : Fin (n + 1)) :
    (u + v).coeff k = u.coeff k + v.coeff k := rfl

@[simp, grind =] theorem neg_coeff (u : ProjectiveSmallQuantumCohom n Λ q) (k : Fin (n + 1)) :
    (-u).coeff k = -u.coeff k := rfl

@[simp, grind =] theorem sub_coeff (u v : ProjectiveSmallQuantumCohom n Λ q) (k : Fin (n + 1)) :
    (u - v).coeff k = u.coeff k - v.coeff k := rfl

@[simp, grind =] theorem smul_coeff {R : Type*} [SMul R Λ] (r : R)
    (u : ProjectiveSmallQuantumCohom n Λ q) (k : Fin (n + 1)) :
    (r • u).coeff k = r • u.coeff k := rfl

@[simp, grind =] theorem mul_coeff (u v : ProjectiveSmallQuantumCohom n Λ q) (k : Fin (n + 1)) :
    (u * v).coeff k =
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i.val + j.val = k.val then u.coeff i * v.coeff j else 0) +
      q * (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i.val + j.val = k.val + (n + 1) then u.coeff i * v.coeff j else 0) := rfl

private theorem sum_fin_ite_eq {M : Type*} [AddCommMonoid M] {N : ℕ} (a : ℕ) (f : Fin N → M) :
    (∑ k : Fin N, if a = k.val then f k else 0) = if h : a < N then f ⟨a, h⟩ else 0 := by
  split_ifs with ha
  · exact (Finset.sum_eq_single ⟨a, ha⟩ (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (Fin.ext h.symm) hk) (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
  · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ k.isLt) ha

private noncomputable def toPoly (u : ProjectiveSmallQuantumCohom n Λ q) : Polynomial Λ :=
  ∑ i : Fin (n + 1), Polynomial.C (u.coeff i) * Polynomial.X ^ i.val

private theorem toPoly_coeff (u : ProjectiveSmallQuantumCohom n Λ q) (k : ℕ) :
    (toPoly u).coeff k = if hk : k < n + 1 then u.coeff ⟨k, hk⟩ else 0 := by
  rw [toPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  exact sum_fin_ite_eq k u.coeff

private theorem toPoly_natDegree_lt (u : ProjectiveSmallQuantumCohom n Λ q) :
    (toPoly u).natDegree < n + 1 := by
  by_cases hu : toPoly u = 0
  · rw [hu, Polynomial.natDegree_zero]; exact Nat.succ_pos n
  · rw [Polynomial.natDegree_lt_iff_degree_lt hu, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm; rw [toPoly_coeff]; split_ifs with hlt <;> [omega; rfl]

private noncomputable def toQuot (u : ProjectiveSmallQuantumCohom n Λ q) :
    Polynomial Λ ⧸ Ideal.span {Polynomial.X ^ (n + 1) - Polynomial.C q} :=
  Ideal.Quotient.mk _ (toPoly u)

private theorem toQuot_injective : Function.Injective (toQuot (n := n) (Λ := Λ) (q := q)) := by
  intro u v huv
  rcases subsingleton_or_nontrivial Λ with _ | hnontriv
  · ext k; exact Subsingleton.elim _ _
  · rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp huv) with ⟨g, hg⟩
    have hzero : toPoly u - toPoly v = 0 := by
      by_contra hne
      have hg0 : g ≠ 0 := fun h0 ↦ hne (by simp [hg, h0])
      have h1 : (toPoly u - toPoly v).natDegree = n + 1 + g.natDegree := by
        rw [hg, (Polynomial.monic_X_pow_sub_C q (Nat.succ_ne_zero n)).natDegree_mul' hg0,
          Polynomial.natDegree_X_pow_sub_C]
      have h2 : (toPoly u - toPoly v).natDegree < n + 1 := lt_of_le_of_lt
        (Polynomial.natDegree_sub_le _ _) (max_lt (toPoly_natDegree_lt u) (toPoly_natDegree_lt v))
      omega
    ext k; simpa [toPoly_coeff, k.isLt] using
      congrArg (fun p : Polynomial Λ ↦ p.coeff k.val) (sub_eq_zero.mp hzero)

private theorem toQuot_zero : toQuot (0 : ProjectiveSmallQuantumCohom n Λ q) = 0 := by
  simp [toQuot, toPoly]

private theorem toQuot_add (u v : ProjectiveSmallQuantumCohom n Λ q) :
    toQuot (u + v) = toQuot u + toQuot v := by
      simp [toQuot, toPoly, add_mul, Finset.sum_add_distrib]

private theorem toQuot_of_zero (a : Λ) :
    toQuot (⟨fun k ↦ if k.val = 0 then a else 0⟩ : ProjectiveSmallQuantumCohom n Λ q) =
      Ideal.Quotient.mk _ (Polynomial.C a) := by
  simp only [toQuot, toPoly]; congr 1; rw [Fin.sum_univ_succ]; simp

private theorem toQuot_one : toQuot (1 : ProjectiveSmallQuantumCohom n Λ q) = 1 := by
  change toQuot ⟨fun k ↦ if k.val = 0 then (1 : Λ) else 0⟩ = 1
  rw [toQuot_of_zero, Polynomial.C_1, map_one]

private theorem toQuot_smul {R : Type*} [CommRing R] [Algebra R Λ]
    (r : R) (u : ProjectiveSmallQuantumCohom n Λ q) :
    toQuot (r • u) = Ideal.Quotient.mk _ (Polynomial.C (algebraMap R Λ r)) * toQuot u := by
  simp only [toQuot, toPoly, smul_coeff, Algebra.smul_def, ← map_mul]
  congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.C_mul, mul_assoc]

private theorem toQuot_mul (u v : ProjectiveSmallQuantumCohom n Λ q) :
    toQuot (u * v) = toQuot u * toQuot v := by
  let I : Ideal (Polynomial Λ) := Ideal.span {Polynomial.X ^ (n + 1) - Polynomial.C q}
  have hXpow : Ideal.Quotient.mk I (Polynomial.X ^ (n + 1)) =
      Ideal.Quotient.mk I (Polynomial.C q) := Ideal.Quotient.eq.mpr (Ideal.subset_span rfl)
  let T (k i j : Fin (n + 1)) : Polynomial Λ :=
    (if i.val + j.val = k.val then Polynomial.C (u.coeff i * v.coeff j) * Polynomial.X ^ k.val
      else 0) +
    (if i.val + j.val = k.val + (n + 1) then
      Polynomial.C (q * (u.coeff i * v.coeff j)) * Polynomial.X ^ k.val else 0)
  have hsplit : ∀ i j : Fin (n + 1), Ideal.Quotient.mk I (∑ k : Fin (n + 1), T k i j) =
      Ideal.Quotient.mk I (Polynomial.C (u.coeff i * v.coeff j) *
        Polynomial.X ^ (i.val + j.val)) := by
    intro i j; have hi := i.isLt; have hj := j.isLt; simp only [T, Finset.sum_add_distrib]
    by_cases hlt : i.val + j.val < n + 1
    · rw [sum_fin_ite_eq, Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega]
      simp only [hlt, ↓reduceDIte, add_zero]
    · have hs : ∀ k : Fin (n + 1), (i.val + j.val = k.val + (n + 1) ↔
          i.val + j.val - (n + 1) = k.val) := fun k ↦ by omega
      rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega, zero_add]
      simp_rw [hs]; rw [sum_fin_ite_eq]
      simp only [show i.val + j.val - (n + 1) < n + 1 by omega, ↓reduceDIte]
      conv_rhs => rw [show i.val + j.val = (i.val + j.val - (n + 1)) + (n + 1) by omega,
        pow_add, ← mul_assoc, map_mul, hXpow, ← map_mul]
      congr 1; simp only [Polynomial.C_mul]; ring
  have hpoly : toPoly (u * v) = ∑ k, ∑ i, ∑ j, T k i j := by
    simp only [toPoly, mul_coeff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.C_add, Polynomial.C_mul, add_mul, map_sum, Finset.sum_mul, map_sum,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, Finset.sum_mul, map_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [T]; split_ifs <;> simp [Polynomial.C_mul]
  change Ideal.Quotient.mk I (toPoly (u * v)) =
    Ideal.Quotient.mk I (toPoly u) * Ideal.Quotient.mk I (toPoly v)
  rw [hpoly, Finset.sum_comm]
  have hsw : ∀ i, (∑ k, ∑ j, T k i j) = ∑ j, ∑ k, T k i j := fun _ ↦ Finset.sum_comm
  simp_rw [hsw]; rw [map_sum]
  trans ∑ i, ∑ j, Ideal.Quotient.mk I
      (Polynomial.C (u.coeff i * v.coeff j) * Polynomial.X ^ (i.val + j.val))
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ hsplit i j
  · simp_rw [← map_sum (Ideal.Quotient.mk I)]; rw [← map_mul]; congr 1
    rw [toPoly, toPoly, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.C_mul, pow_add]; ring

noncomputable instance instCommRing : CommRing (ProjectiveSmallQuantumCohom n Λ q) where
  add_assoc _ _ _ := by ext k; simp [add_assoc]
  zero_add _ := by ext k; simp
  add_zero _ := by ext k; simp
  nsmul := (· • ·)
  nsmul_zero _ := by ext k; simp
  nsmul_succ _ _ := by ext k; simp [add_smul]
  zsmul := (· • ·)
  zsmul_zero' _ := by ext k; simp
  zsmul_succ' _ _ := by ext k; simp [add_smul]
  zsmul_neg' _ _ := by ext k; simp [Int.negSucc_eq]; ring
  neg_add_cancel _ := by ext k; simp
  add_comm _ _ := by ext k; simp [add_comm]
  sub_eq_add_neg _ _ := by ext k; simp [sub_eq_add_neg]
  left_distrib _ _ _ := by apply toQuot_injective; simp only [toQuot_mul, toQuot_add, mul_add]
  right_distrib _ _ _ := by apply toQuot_injective; simp only [toQuot_mul, toQuot_add, add_mul]
  zero_mul _ := by apply toQuot_injective; simp only [toQuot_mul, toQuot_zero, zero_mul]
  mul_zero _ := by apply toQuot_injective; simp only [toQuot_mul, toQuot_zero, mul_zero]
  mul_assoc _ _ _ := by apply toQuot_injective; simp only [toQuot_mul, mul_assoc]
  one_mul _ := by apply toQuot_injective; simp only [toQuot_mul, toQuot_one, one_mul]
  mul_one _ := by apply toQuot_injective; simp only [toQuot_mul, toQuot_one, mul_one]
  mul_comm _ _ := by apply toQuot_injective; simp only [toQuot_mul, mul_comm]

instance instNontrivial [Nontrivial Λ] : Nontrivial (ProjectiveSmallQuantumCohom n Λ q) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (by simpa using congrArg (fun x ↦ x.coeff 0) h : (1 : Λ) = 0)⟩⟩

instance instModule {R : Type*} [Semiring R] [Module R Λ] :
    Module R (ProjectiveSmallQuantumCohom n Λ q) where
  one_smul _ := by ext k; simp
  mul_smul _ _ _ := by ext k; simp [mul_smul]
  smul_zero _ := by ext k; simp
  smul_add _ _ _ := by ext k; simp
  add_smul _ _ _ := by ext k; simp [add_smul]
  zero_smul _ := by ext k; simp

noncomputable instance instAlgebra {R : Type*} [CommRing R] [Algebra R Λ] :
    Algebra R (ProjectiveSmallQuantumCohom n Λ q) where
  algebraMap :=
    { toFun := fun r ↦ ⟨fun k ↦ if k.val = 0 then algebraMap R Λ r else 0⟩
      map_one' := by ext k; simp
      map_mul' := fun _ _ ↦ by
        apply toQuot_injective; simp only [toQuot_mul, toQuot_of_zero, map_mul]
      map_zero' := by ext k; simp
      map_add' := fun _ _ ↦ by ext k; simp only [add_coeff, map_add]; split_ifs <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := by
    apply toQuot_injective; simp only [toQuot_smul, toQuot_mul, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, toQuot_of_zero]

instance instIsScalarTower {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra S Λ] [Algebra R Λ] [IsScalarTower R S Λ] :
    IsScalarTower R S (ProjectiveSmallQuantumCohom n Λ q) where
  smul_assoc _ _ _ := by ext k; simp [smul_assoc]

@[simp, grind =] theorem algebraMap_coeff {R : Type*} [CommRing R] [Algebra R Λ]
    (r : R) (k : Fin (n + 1)) :
    (algebraMap R (ProjectiveSmallQuantumCohom n Λ q) r).coeff k =
      if k.val = 0 then algebraMap R Λ r else 0 := by rfl

@[simp] theorem algebraMap_eq_smul_one (r : Λ) :
    algebraMap Λ (ProjectiveSmallQuantumCohom n Λ q) r = r • 1 := by ext k; simp [smul_eq_mul]

end AlgebraInstances

section StructureTheory

/-- Standard basis element $H^i$ of `ProjectiveSmallQuantumCohom n Λ q` for `i : Fin (n + 1)`. -/
def basis (n : ℕ) (Λ : Type*) [CommRing Λ] (q : Λ) (i : Fin (n + 1)) :
    ProjectiveSmallQuantumCohom n Λ q :=
  ⟨fun j ↦ if i = j then 1 else 0⟩

@[simp, grind =] theorem basis_coeff {n : ℕ} {Λ : Type*} [CommRing Λ] {q : Λ}
    (i j : Fin (n + 1)) : (basis n Λ q i).coeff j = if i = j then 1 else 0 := by rfl

@[simp] theorem basis_zero {n : ℕ} {Λ : Type*} [CommRing Λ] {q : Λ} : basis n Λ q 0 = 1 := by
  ext j; simp [eq_comm]

private theorem toQuot_basis {n : ℕ} {Λ : Type*} [CommRing Λ] {q : Λ} (i : Fin (n + 1)) :
    toQuot (basis n Λ q i) =
      Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ (n + 1) - Polynomial.C q})
        (Polynomial.X ^ i.val) := by
  simp only [toQuot, toPoly, basis_coeff]; congr 1
  exact (Finset.sum_eq_single i (fun _ _ hji ↦ by simp [hji.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h)).trans (by simp)

/-- The hyperplane class $H \in \mathrm{QH}^*(\mathbb{P}^n; \Lambda)$. -/
def hyperplaneClass (n : ℕ) (Λ : Type*) [CommRing Λ] (q : Λ) :
    ProjectiveSmallQuantumCohom n Λ q :=
  if h : 1 ≤ n then basis n Λ q ⟨1, Nat.succ_le_succ h⟩ else q • 1

theorem hyperplaneClass_def (n : ℕ) (Λ : Type*) [CommRing Λ] (q : Λ) :
    hyperplaneClass n Λ q =
      if h : 1 ≤ n then basis n Λ q ⟨1, Nat.succ_le_succ h⟩ else q • 1 := by rfl

theorem hyperplaneClass_eq_basis {n : ℕ} {Λ : Type*} [CommRing Λ] {q : Λ} (h : 1 ≤ n) :
    hyperplaneClass n Λ q = basis n Λ q ⟨1, Nat.succ_le_succ h⟩ := by
  rw [hyperplaneClass_def]; split_ifs; rfl

@[simp] theorem hyperplaneClass_zero {Λ : Type*} [CommRing Λ] {q : Λ} :
    hyperplaneClass 0 Λ q = q • 1 := by simp [hyperplaneClass_def]

private theorem toQuot_pow_eq {n : ℕ} {Λ : Type*} [CommRing Λ] {q : Λ}
    (u : ProjectiveSmallQuantumCohom n Λ q) (m : ℕ) : toQuot (u ^ m) = (toQuot u) ^ m := by
  induction m with
  | zero => simp [toQuot_one]
  | succ m ih => rw [pow_succ u m, pow_succ (toQuot u) m, toQuot_mul, ih]

/-- For every `n : ℕ`, the hyperplane class satisfies $H^{n+1} = q \cdot 1$. -/
@[simp] theorem hyperplaneClass_pow_succ (n : ℕ) (Λ : Type*) [CommRing Λ] (q : Λ) :
    (hyperplaneClass n Λ q) ^ (n + 1) = algebraMap Λ (ProjectiveSmallQuantumCohom n Λ q) q := by
  by_cases hn : 1 ≤ n
  · apply toQuot_injective
    rw [hyperplaneClass_eq_basis hn, toQuot_pow_eq, toQuot_basis, ← map_pow, pow_one]
    have halg : toQuot (algebraMap Λ (ProjectiveSmallQuantumCohom n Λ q) q) =
        Ideal.Quotient.mk _ (Polynomial.C q) := by
      rw [algebraMap_eq_smul_one, toQuot_smul, toQuot_one, mul_one]; rfl
    rw [halg, Ideal.Quotient.eq]; exact Ideal.subset_span rfl
  · have hn0 : n = 0 := by omega
    subst hn0; simp

theorem hyperplaneClass_pow_of_lt {n : ℕ} {Λ : Type*} [CommRing Λ] {q : Λ}
    (hn : 1 ≤ n) {k : ℕ} (hk : k < n + 1) :
    (hyperplaneClass n Λ q) ^ k = basis n Λ q ⟨k, hk⟩ := by
  apply toQuot_injective
  rw [toQuot_pow_eq, hyperplaneClass_eq_basis hn, toQuot_basis, toQuot_basis, ← map_pow, pow_one]

/-- Forward `Λ`-algebra homomorphism to `Polynomial Λ ⧸ Ideal.span {X^(n + 1) - C q}`. -/
noncomputable def toQuotAlgHom (n : ℕ) (Λ : Type*) [CommRing Λ] (q : Λ) :
    ProjectiveSmallQuantumCohom n Λ q →ₐ[Λ]
      (Polynomial Λ ⧸ Ideal.span {Polynomial.X ^ (n + 1) - Polynomial.C q}) where
  toFun := toQuot; map_one' := toQuot_one; map_mul' := toQuot_mul; map_zero' := toQuot_zero
  map_add' := toQuot_add
  commutes' _ := by rw [algebraMap_eq_smul_one, toQuot_smul, toQuot_one, mul_one]; rfl

theorem toQuotAlgHom_bijective (n : ℕ) (Λ : Type*) [CommRing Λ] (q : Λ) :
    Function.Bijective (toQuotAlgHom n Λ q) := by
  refine ⟨toQuot_injective, fun x ↦ ?_⟩; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rcases subsingleton_or_nontrivial Λ with _ | hnontriv
  · exact ⟨0, Subsingleton.elim _ _⟩
  · let f : Polynomial Λ := Polynomial.X ^ (n + 1) - Polynomial.C q
    have hf1 : f ≠ 1 := fun h1 ↦ by
      have hdeg := congrArg Polynomial.natDegree h1
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_one] at hdeg; omega
    have hrem : (p %ₘ f).natDegree < n + 1 := by
      have hlt := Polynomial.natDegree_modByMonic_lt p
        (Polynomial.monic_X_pow_sub_C q (Nat.succ_ne_zero n)) hf1
      rwa [Polynomial.natDegree_X_pow_sub_C] at hlt
    refine ⟨⟨fun i ↦ (p %ₘ f).coeff i.val⟩, ?_⟩
    change toQuot (⟨fun i ↦ (p %ₘ f).coeff i.val⟩ : ProjectiveSmallQuantumCohom n Λ q) =
      Ideal.Quotient.mk (Ideal.span {f}) p
    have hpoly : toPoly (⟨fun i ↦ (p %ₘ f).coeff i.val⟩ : ProjectiveSmallQuantumCohom n Λ q) =
        p %ₘ f := by
      ext k; rw [toPoly_coeff]; split_ifs with hk
      · rfl
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hrem (by omega))).symm
    rw [toQuot, hpoly, Ideal.Quotient.eq, show p %ₘ f - p = -(f * (p /ₘ f)) by
      have := eq_sub_of_add_eq (Polynomial.modByMonic_add_div p f); rw [this]; ring,
      Ideal.mem_span_singleton]
    exact ⟨-(p /ₘ f), by ring⟩

/-- Free `Λ`-module basis of `ProjectiveSmallQuantumCohom n Λ q` given by `(basis i)`. -/
noncomputable def basisFun (n : ℕ) (Λ : Type*) [CommRing Λ] (q : Λ) :
    Module.Basis (Fin (n + 1)) Λ (ProjectiveSmallQuantumCohom n Λ q) :=
  Module.Basis.ofEquivFun
    { toFun := fun u ↦ u.coeff, invFun := fun f ↦ ⟨f⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp] theorem basisFun_repr {n : ℕ} {Λ : Type*} [CommRing Λ] {q : Λ}
    (u : ProjectiveSmallQuantumCohom n Λ q) (i : Fin (n + 1)) :
    (basisFun n Λ q).repr u i = u.coeff i := by rw [basisFun]; rfl

@[simp] theorem basisFun_apply {n : ℕ} {Λ : Type*} [CommRing Λ] {q : Λ} (i : Fin (n + 1)) :
    basisFun n Λ q i = basis n Λ q i := by
  ext j; rw [basis_coeff, basisFun]; simp [Pi.single_apply, eq_comm]

/-- Residue Poincaré pairing $\langle u, v \rangle = \sum_{i=0}^n u_i v_{n-i}$. -/
def projectivePoincarePairing {n : ℕ} {Λ : Type*} [CommRing Λ] {q : Λ}
    (u v : ProjectiveSmallQuantumCohom n Λ q) : Λ :=
  ∑ i : Fin (n + 1), u.coeff i * v.coeff ⟨n - i.val, by omega⟩

theorem projectivePoincarePairing_eq_mul_coeff_top {n : ℕ} {Λ : Type*} [CommRing Λ] {q : Λ}
    (u v : ProjectiveSmallQuantumCohom n Λ q) :
    projectivePoincarePairing u v = (u * v).coeff ⟨n, Nat.lt_succ_self n⟩ := by
  rw [projectivePoincarePairing, mul_coeff]
  have h1 : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      if i.val + j.val = n then u.coeff i * v.coeff j else 0) =
      ∑ i : Fin (n + 1), u.coeff i * v.coeff ⟨n - i.val, by omega⟩ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : ∀ j : Fin (n + 1), (i.val + j.val = n ↔ n - i.val = j.val) := fun j ↦ by omega
    simp_rw [hs, sum_fin_ite_eq]; simp only [show n - i.val < n + 1 by omega, ↓reduceDIte]
  have h2 : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      if i.val + j.val = n + (n + 1) then u.coeff i * v.coeff j else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      ite_eq_right_iff.mpr fun h ↦ by have := i.isLt; have := j.isLt; omega
  rw [h1, h2, mul_zero, add_zero]

theorem projectivePoincarePairing_comm {n : ℕ} {Λ : Type*} [CommRing Λ] {q : Λ}
    (u v : ProjectiveSmallQuantumCohom n Λ q) :
    projectivePoincarePairing u v = projectivePoincarePairing v u := by
  rw [projectivePoincarePairing_eq_mul_coeff_top, projectivePoincarePairing_eq_mul_coeff_top,
    mul_comm]

theorem projectivePoincarePairing_mul_assoc {n : ℕ} {Λ : Type*} [CommRing Λ] {q : Λ}
    (u v w : ProjectiveSmallQuantumCohom n Λ q) :
    projectivePoincarePairing (u * v) w = projectivePoincarePairing u (v * w) := by
  rw [projectivePoincarePairing_eq_mul_coeff_top, projectivePoincarePairing_eq_mul_coeff_top,
    mul_assoc]

theorem projectivePoincarePairing_nondegenerate_left {n : ℕ} {Λ : Type*} [CommRing Λ] {q : Λ}
    {u : ProjectiveSmallQuantumCohom n Λ q} (h : ∀ v, projectivePoincarePairing u v = 0) :
    u = 0 := by
  ext i; have hi := h (basis n Λ q ⟨n - i.val, by omega⟩)
  rw [projectivePoincarePairing, Finset.sum_eq_single i] at hi
  · simpa using hi
  · intro k _ hk; rw [basis_coeff, ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext (by
      have := congrArg Fin.val heq; dsimp at this; have := k.isLt; have := i.isLt; omega)) hk,
      mul_zero]
  · exact fun hm ↦ absurd (Finset.mem_univ i) hm

theorem projectivePoincarePairing_nondegenerate_right {n : ℕ} {Λ : Type*} [CommRing Λ] {q : Λ}
    {v : ProjectiveSmallQuantumCohom n Λ q} (h : ∀ u, projectivePoincarePairing u v = 0) :
    v = 0 :=
  projectivePoincarePairing_nondegenerate_left fun u ↦ by
    rw [projectivePoincarePairing_comm]; exact h u

section SeidelRepresentation

/-- The Seidel element $S(q^{1/(n+1)}) = q^{-1/(n+1)} H$. -/
def projectiveSeidelElement (n : ℕ) {Λ : Type*} [CommRing Λ] (qUnit qRoot : Λˣ) :
    ProjectiveSmallQuantumCohom n Λ (qUnit : Λ) :=
  ((qRoot⁻¹ : Λˣ) : Λ) • hyperplaneClass n Λ (qUnit : Λ)

theorem projectiveSeidelElement_def (n : ℕ) {Λ : Type*} [CommRing Λ] (qUnit qRoot : Λˣ) :
    projectiveSeidelElement n qUnit qRoot =
      ((qRoot⁻¹ : Λˣ) : Λ) • hyperplaneClass n Λ (qUnit : Λ) := by rfl

@[simp] theorem projectiveSeidelElement_pow_succ (n : ℕ) {Λ : Type*} [CommRing Λ]
    (qUnit qRoot : Λˣ) (hroot : qRoot ^ (n + 1) = qUnit) :
    (projectiveSeidelElement n qUnit qRoot) ^ (n + 1) = 1 := by
  rw [projectiveSeidelElement_def, smul_pow, hyperplaneClass_pow_succ,
    algebraMap_eq_smul_one, smul_smul, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    inv_pow, hroot, inv_mul_cancel, Units.val_one, one_smul]

/-- The Seidel element as a unit of `ProjectiveSmallQuantumCohom n Λ qUnit`. -/
noncomputable def projectiveSeidelUnit (n : ℕ) {Λ : Type*} [CommRing Λ]
    (qUnit qRoot : Λˣ) (hroot : qRoot ^ (n + 1) = qUnit) :
    (ProjectiveSmallQuantumCohom n Λ (qUnit : Λ))ˣ where
  val := projectiveSeidelElement n qUnit qRoot
  inv := (projectiveSeidelElement n qUnit qRoot) ^ n
  val_inv := by rw [← pow_succ', projectiveSeidelElement_pow_succ n qUnit qRoot hroot]
  inv_val := by rw [← pow_succ, projectiveSeidelElement_pow_succ n qUnit qRoot hroot]

@[simp] theorem val_projectiveSeidelUnit (n : ℕ) {Λ : Type*} [CommRing Λ]
    (qUnit qRoot : Λˣ) (hroot : qRoot ^ (n + 1) = qUnit) :
    ((projectiveSeidelUnit n qUnit qRoot hroot :
      (ProjectiveSmallQuantumCohom n Λ (qUnit : Λ))ˣ) :
        ProjectiveSmallQuantumCohom n Λ (qUnit : Λ)) =
      projectiveSeidelElement n qUnit qRoot := by rfl

private theorem projectiveSeidelUnit_pow_succ (n : ℕ) {Λ : Type*} [CommRing Λ]
    (qUnit qRoot : Λˣ) (hroot : qRoot ^ (n + 1) = qUnit) :
    (projectiveSeidelUnit n qUnit qRoot hroot) ^ (n + 1) = 1 := by
  ext k; simp [projectiveSeidelElement_pow_succ n qUnit qRoot hroot]

/-- Seidel representation $\mathbb{Z}/(n+1)\mathbb{Z} \to \mathrm{QH}^*(\mathbb{P}^n)^\times$. -/
noncomputable def projectiveSeidelZModHom (n : ℕ) {Λ : Type*} [CommRing Λ]
    (qUnit qRoot : Λˣ) (hroot : qRoot ^ (n + 1) = qUnit) :
    Multiplicative (ZMod (n + 1)) →* (ProjectiveSmallQuantumCohom n Λ (qUnit : Λ))ˣ :=
  let u := projectiveSeidelUnit n qUnit qRoot hroot
  let f : ℤ →+ Additive (ProjectiveSmallQuantumCohom n Λ (qUnit : Λ))ˣ :=
    { toFun := fun z ↦ Additive.ofMul (u ^ z)
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp [zpow_add] }
  let g := ZMod.lift (n + 1) ⟨f, by
    change Additive.ofMul (u ^ ((n + 1 : ℕ) : ℤ)) = 0
    rw [zpow_natCast, projectiveSeidelUnit_pow_succ]; rfl⟩
  { toFun := fun x ↦ Additive.toMul (g (Multiplicative.toAdd x))
    map_one' := by simp, map_mul' := fun _ _ ↦ by simp }

@[simp] theorem projectiveSeidelZModHom_ofAdd (n : ℕ) {Λ : Type*} [CommRing Λ]
    (qUnit qRoot : Λˣ) (hroot : qRoot ^ (n + 1) = qUnit) (a : ZMod (n + 1)) :
    projectiveSeidelZModHom n qUnit qRoot hroot (Multiplicative.ofAdd a) =
      (projectiveSeidelUnit n qUnit qRoot hroot) ^ a.val := by
  dsimp only [projectiveSeidelZModHom, MonoidHom.coe_mk, OneHom.coe_mk]
  have ha : ((a.val : ℤ) : ZMod (n + 1)) = a := by simp
  conv_lhs => rw [← ha]
  rw [show Multiplicative.toAdd (Multiplicative.ofAdd ((a.val : ℤ) : ZMod (n + 1))) =
      ((a.val : ℤ) : ZMod (n + 1)) from rfl, ZMod.lift_coe]
  dsimp; rw [zpow_natCast]

theorem projectiveSeidelZModHom_injective (n : ℕ) {Λ : Type*} [CommRing Λ] [Nontrivial Λ]
    (qUnit qRoot : Λˣ) (hroot : qRoot ^ (n + 1) = qUnit) :
    Function.Injective (projectiveSeidelZModHom n qUnit qRoot hroot) := by
  rw [injective_iff_map_eq_one]; intro x hx
  have ha : (projectiveSeidelUnit n qUnit qRoot hroot) ^ x.toAdd.val = 1 := by
    have hx' : projectiveSeidelZModHom n qUnit qRoot hroot (Multiplicative.ofAdd x.toAdd) = 1 := hx
    rwa [projectiveSeidelZModHom_ofAdd] at hx'
  by_cases h0 : x.toAdd.val = 0
  · exact (by rw [← ZMod.natCast_zmod_val x.toAdd, h0, Nat.cast_zero] : x.toAdd = 0)
  · exfalso; have hk_lt := ZMod.val_lt x.toAdd
    have hn : 1 ≤ n := by have := Nat.pos_of_ne_zero h0; omega
    have hval : (projectiveSeidelElement n qUnit qRoot) ^ x.toAdd.val = 1 := by
      simpa using congrArg (fun u : (ProjectiveSmallQuantumCohom n Λ (qUnit : Λ))ˣ ↦
        (u : ProjectiveSmallQuantumCohom n Λ (qUnit : Λ))) ha
    rw [projectiveSeidelElement_def, smul_pow, hyperplaneClass_pow_of_lt hn hk_lt] at hval
    have hc := congrArg (fun u : ProjectiveSmallQuantumCohom n Λ (qUnit : Λ) ↦
      u.coeff ⟨x.toAdd.val, hk_lt⟩) hval
    simp only [smul_coeff, basis_coeff, ↓reduceIte, one_coeff, smul_eq_mul, mul_one] at hc
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0] at hc
    exact ((qRoot⁻¹ : Λˣ).isUnit.pow x.toAdd.val).ne_zero hc

/-- Degree-`1` quantum Novikov unit $T^1$ in `TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)`. -/
noncomputable def novikovQUnit (R : Type*) [CommRing R] :
    (TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ))ˣ :=
  TauCeti.NovikovSeries.unitsSingle (1 : ℚ) (1 : Rˣ)

/-- Fractional Novikov root $T^{1/(n+1)}$ in `TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)`. -/
noncomputable def novikovQRoot (n : ℕ) (R : Type*) [CommRing R] :
    (TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ))ˣ :=
  TauCeti.NovikovSeries.unitsSingle (1 / (n + 1 : ℚ)) (1 : Rˣ)

theorem novikovQRoot_pow_succ (n : ℕ) (R : Type*) [CommRing R] :
    (novikovQRoot n R) ^ (n + 1) = novikovQUnit R := by
  ext; rw [Units.val_pow_eq_pow_val, novikovQRoot, novikovQUnit,
    TauCeti.NovikovSeries.val_unitsSingle, TauCeti.NovikovSeries.val_unitsSingle,
    TauCeti.NovikovSeries.single_pow, Units.val_one, one_pow, nsmul_eq_mul]
  congr 1; have hne : (n + 1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast; field_simp

/-- Unconditional Seidel `ZMod (n + 1)` representation over `TauCeti.NovikovSeries`. -/
noncomputable def novikovProjectiveSeidelZModHom (n : ℕ) (R : Type*) [CommRing R] :
    Multiplicative (ZMod (n + 1)) →*
      (ProjectiveSmallQuantumCohom n (TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ))
        ((novikovQUnit R : (TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ))ˣ) :
          TauCeti.NovikovSeries R ℚ (Rat.castHom ℝ)))ˣ :=
  projectiveSeidelZModHom n (novikovQUnit R) (novikovQRoot n R) (novikovQRoot_pow_succ n R)

theorem novikovProjectiveSeidelZModHom_injective (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    Function.Injective (novikovProjectiveSeidelZModHom n R) :=
  projectiveSeidelZModHom_injective n (novikovQUnit R) (novikovQRoot n R)
    (novikovQRoot_pow_succ n R)

end SeidelRepresentation

end StructureTheory

end ProjectiveSmallQuantumCohom

/-- The `Λ`-algebra isomorphism
$\mathrm{QH}^*(\mathbb{P}^n; \Lambda) \simeq_\Lambda \Lambda[X]/(X^{n+1} - q)$. -/
noncomputable def projectiveSpaceSmallQuantumCohomIso (n : ℕ) (Λ : Type*) [CommRing Λ] (q : Λ) :
    ProjectiveSmallQuantumCohom n Λ q ≃ₐ[Λ]
      (Polynomial Λ ⧸ Ideal.span {Polynomial.X ^ (n + 1) - Polynomial.C q}) :=
  AlgEquiv.ofBijective (ProjectiveSmallQuantumCohom.toQuotAlgHom n Λ q)
    (ProjectiveSmallQuantumCohom.toQuotAlgHom_bijective n Λ q)

@[simp] theorem projectiveSpaceSmallQuantumCohomIso_apply
    {n : ℕ} {Λ : Type*} [CommRing Λ] {q : Λ} (u : ProjectiveSmallQuantumCohom n Λ q) :
    projectiveSpaceSmallQuantumCohomIso n Λ q u =
      Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ (n + 1) - Polynomial.C q})
        (∑ i : Fin (n + 1), Polynomial.C (u.coeff i) * Polynomial.X ^ i.val) := by rfl

theorem projectiveSpaceSmallQuantumCohomIso_symm_mk_X_pow
    {n : ℕ} {Λ : Type*} [CommRing Λ] {q : Λ} (i : Fin (n + 1)) :
    (projectiveSpaceSmallQuantumCohomIso n Λ q).symm
      (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ (n + 1) - Polynomial.C q})
        (Polynomial.X ^ i.val)) = ProjectiveSmallQuantumCohom.basis n Λ q i := by
  apply (projectiveSpaceSmallQuantumCohomIso n Λ q).injective
  rw [AlgEquiv.apply_symm_apply, projectiveSpaceSmallQuantumCohomIso_apply]; congr 1; symm
  exact (Finset.sum_eq_single i (fun _ _ hji ↦ by simp [hji.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h)).trans (by simp)

/-- Existence of the canonical `Λ`-algebra isomorphism
$\mathrm{QH}^*(\mathbb{P}^n; \Lambda) \simeq_\Lambda \Lambda[X]/(X^{n+1} - q)$ mapping
`basis i` to `[X^i]`. -/
theorem projectiveSpace_smallQuantumCohom_iso (n : ℕ) (Λ : Type*) [CommRing Λ] (q : Λ) :
    ∃ e : ProjectiveSmallQuantumCohom n Λ q ≃ₐ[Λ]
        (Polynomial Λ ⧸ Ideal.span {Polynomial.X ^ (n + 1) - Polynomial.C q}),
      ∀ i : Fin (n + 1), e (ProjectiveSmallQuantumCohom.basis n Λ q i) =
        Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ (n + 1) - Polynomial.C q})
          (Polynomial.X ^ i.val) :=
  ⟨projectiveSpaceSmallQuantumCohomIso n Λ q, fun i ↦ by
    rw [← projectiveSpaceSmallQuantumCohomIso_symm_mk_X_pow (n := n) (Λ := Λ) (q := q) i,
      AlgEquiv.apply_symm_apply]⟩

end ProjectiveSpace

/-! ## Section 3: Quantum Giambelli–Pieri Presentation of $\mathrm{QH}^*(\mathrm{Gr}(k, k+m))$ -/

section Grassmannian

/-- Complete homogeneous Schubert polynomial $h_r(x_0, \dots, x_{k-1})$. -/
noncomputable def schubertCompletePoly (k : ℕ) (Λ : Type*) [CommRing Λ] :
    ℕ → MvPolynomial (Fin k) Λ
  | 0 => 1
  | r + 1 => ∑ i : Fin k,
      if i.val ≤ r then (-1 : Λ) ^ i.val • MvPolynomial.X i * schubertCompletePoly k Λ (r - i.val)
      else 0

@[simp] theorem schubertCompletePoly_zero (k : ℕ) (Λ : Type*) [CommRing Λ] :
    schubertCompletePoly k Λ 0 = 1 := by rw [schubertCompletePoly]

theorem schubertCompletePoly_succ (k : ℕ) (Λ : Type*) [CommRing Λ] (r : ℕ) :
    schubertCompletePoly k Λ (r + 1) = ∑ i : Fin k,
      if i.val ≤ r then (-1 : Λ) ^ i.val • MvPolynomial.X i * schubertCompletePoly k Λ (r - i.val)
      else 0 := by rw [schubertCompletePoly]

private theorem sum_fin_ite_le {k : ℕ} {M : Type*} [AddCommMonoid M] (r : ℕ)
    (hr : r + 1 ≤ k) (f : Fin k → M) :
    (∑ i : Fin k, if i.val ≤ r then f i else 0) = ∑ j : Fin (r + 1), f (Fin.castLE hr j) := by
  have hfilt : (Finset.univ.filter fun i : Fin k ↦ i.val ≤ r) =
      Finset.univ.image (Fin.castLE hr) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
      Fin.val_castLE]
    exact ⟨fun hi ↦ ⟨⟨i.val, Nat.lt_succ_of_le hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ by omega⟩
  rw [← Finset.sum_filter, hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hr h)]

@[simp] theorem schubertCompletePoly_one {k : ℕ} (hk : 1 ≤ k) (Λ : Type*) [CommRing Λ] :
    schubertCompletePoly k Λ 1 = MvPolynomial.X ⟨0, hk⟩ := by
  rw [schubertCompletePoly_succ, sum_fin_ite_le 0 hk, Fin.sum_univ_one]
  simp [show Fin.castLE hk 0 = ⟨0, hk⟩ from rfl]

@[simp] theorem schubertCompletePoly_two {k : ℕ} (hk : 2 ≤ k) (Λ : Type*) [CommRing Λ] :
    schubertCompletePoly k Λ 2 = MvPolynomial.X ⟨0, by omega⟩ ^ 2 - MvPolynomial.X ⟨1, hk⟩ := by
  rw [schubertCompletePoly_succ, sum_fin_ite_le 1 hk, Fin.sum_univ_two]
  simp only [pow_zero, one_smul, tsub_zero, pow_one, neg_smul, tsub_self,
    schubertCompletePoly_zero, mul_one, schubertCompletePoly_one (by omega : 1 ≤ k),
    show Fin.castLE hk 0 = ⟨0, by omega⟩ from rfl, show Fin.castLE hk 1 = ⟨1, hk⟩ from rfl]
  ring

theorem schubertCompletePoly_two_three (Λ : Type*) [CommRing Λ] :
    schubertCompletePoly 2 Λ 3 =
      MvPolynomial.X 0 ^ 3 - 2 * MvPolynomial.X 0 * MvPolynomial.X 1 := by
  rw [schubertCompletePoly_succ, Fin.sum_univ_two]
  simp [schubertCompletePoly_two (le_refl 2), schubertCompletePoly_one (by decide : 1 ≤ 2)]; ring

theorem schubertCompletePoly_two_four (Λ : Type*) [CommRing Λ] :
    schubertCompletePoly 2 Λ 4 =
      MvPolynomial.X 0 ^ 4 - 3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.X 1 ^ 2 := by
  rw [schubertCompletePoly_succ, Fin.sum_univ_two]
  simp [schubertCompletePoly_two_three, schubertCompletePoly_two (le_refl 2)]; ring

theorem schubertCompletePoly_three {k : ℕ} (hk : 3 ≤ k) (Λ : Type*) [CommRing Λ] :
    schubertCompletePoly k Λ 3 = MvPolynomial.X ⟨0, by omega⟩ ^ 3 -
      2 * MvPolynomial.X ⟨0, by omega⟩ * MvPolynomial.X ⟨1, by omega⟩ + MvPolynomial.X ⟨2, hk⟩ := by
  rw [schubertCompletePoly_succ, sum_fin_ite_le 2 hk, Fin.sum_univ_three]
  simp only [pow_zero, one_smul, tsub_zero, pow_one, neg_smul, show (-1 : Λ) ^ 2 = 1 by ring,
    tsub_self, schubertCompletePoly_zero, mul_one, schubertCompletePoly_two (by omega : 2 ≤ k),
    schubertCompletePoly_one (by omega : 1 ≤ k), show Fin.castLE hk 0 = ⟨0, by omega⟩ from rfl,
    show Fin.castLE hk 1 = ⟨1, by omega⟩ from rfl, show Fin.castLE hk 2 = ⟨2, hk⟩ from rfl]
  ring

theorem schubertCompletePoly_four {k : ℕ} (hk : 4 ≤ k) (Λ : Type*) [CommRing Λ] :
    schubertCompletePoly k Λ 4 = MvPolynomial.X ⟨0, by omega⟩ ^ 4 -
      3 * MvPolynomial.X ⟨0, by omega⟩ ^ 2 * MvPolynomial.X ⟨1, by omega⟩ +
      2 * MvPolynomial.X ⟨0, by omega⟩ * MvPolynomial.X ⟨2, by omega⟩ +
      MvPolynomial.X ⟨1, by omega⟩ ^ 2 - MvPolynomial.X ⟨3, hk⟩ := by
  rw [schubertCompletePoly_succ, sum_fin_ite_le 3 hk, Fin.sum_univ_four]
  simp only [Fin.isValue, pow_zero, one_smul, tsub_zero, pow_one, neg_smul,
    show (-1 : Λ) ^ 2 = 1 by ring, tsub_self, schubertCompletePoly_zero, mul_one,
    schubertCompletePoly_three (by omega : 3 ≤ k), schubertCompletePoly_two (by omega : 2 ≤ k),
    schubertCompletePoly_one (by omega : 1 ≤ k), show Fin.castLE hk 0 = ⟨0, by omega⟩ from rfl,
    show Fin.castLE hk 1 = ⟨1, by omega⟩ from rfl, show Fin.castLE hk 2 = ⟨2, by omega⟩ from rfl,
    show Fin.castLE hk 3 = ⟨3, hk⟩ from rfl]
  rw [show (-1 : Λ) ^ 3 = -1 by ring, neg_one_smul]; ring

@[simp] theorem schubertCompletePoly_one_var (Λ : Type*) [CommRing Λ] (r : ℕ) :
    schubertCompletePoly 1 Λ r = MvPolynomial.X 0 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [schubertCompletePoly_succ, Fin.sum_univ_one]; simp [ih, pow_succ']

/-- The Giambelli determinantal polynomial $\det(h_{\mu_i + j - i})_{0 \le i, j < k}$. -/
noncomputable def quantumGiambelliPoly (k : ℕ) (Λ : Type*) [CommRing Λ] (μ : Fin k → ℕ) :
    MvPolynomial (Fin k) Λ :=
  Matrix.det (Matrix.of fun i j : Fin k ↦
    let idx : ℤ := (μ i : ℤ) + j.val - i.val
    if 0 ≤ idx then schubertCompletePoly k Λ idx.toNat else 0)

theorem quantumGiambelliPoly_def (k : ℕ) (Λ : Type*) [CommRing Λ] (μ : Fin k → ℕ) :
    quantumGiambelliPoly k Λ μ = Matrix.det (Matrix.of fun i j : Fin k ↦
      let idx : ℤ := (μ i : ℤ) + j.val - i.val
      if 0 ≤ idx then schubertCompletePoly k Λ idx.toNat else 0) := by rfl

/-- The `j`-th Siebert–Tian / Witten quantum relation of $\mathrm{Gr}(k, k + m)$. -/
noncomputable def grassmannQuantumRel (k m : ℕ) (Λ : Type*) [CommRing Λ] (q : Λ)
    (j : Fin k) : MvPolynomial (Fin k) Λ :=
  schubertCompletePoly k Λ (m + 1 + j.val) +
    if j.val + 1 = k then MvPolynomial.C ((-1 : Λ) ^ k * q) else 0

theorem grassmannQuantumRel_def (k m : ℕ) (Λ : Type*) [CommRing Λ] (q : Λ) (j : Fin k) :
    grassmannQuantumRel k m Λ q j =
      schubertCompletePoly k Λ (m + 1 + j.val) +
        if j.val + 1 = k then MvPolynomial.C ((-1 : Λ) ^ k * q) else 0 := by rfl

/-- The quantum ideal of $\mathrm{Gr}(k, k + m)$ generated by `grassmannQuantumRel k m Λ q`. -/
noncomputable def grassmannQuantumIdeal (k m : ℕ) (Λ : Type*) [CommRing Λ] (q : Λ) :
    Ideal (MvPolynomial (Fin k) Λ) :=
  Ideal.span (Set.range (grassmannQuantumRel k m Λ q))

theorem grassmannQuantumRel_mem (k m : ℕ) (Λ : Type*) [CommRing Λ] (q : Λ) (j : Fin k) :
    grassmannQuantumRel k m Λ q j ∈ grassmannQuantumIdeal k m Λ q :=
  Ideal.subset_span (Set.mem_range_self j)

/-- Small quantum cohomology ring $\mathrm{QH}^*(\mathrm{Gr}(k, k + m); \Lambda)$. -/
abbrev GrassmannSmallQuantumCohom (k m : ℕ) (Λ : Type*) [CommRing Λ] (q : Λ) : Type _ :=
  MvPolynomial (Fin k) Λ ⧸ grassmannQuantumIdeal k m Λ q

/-- $\mathrm{QH}^*(\mathrm{Gr}(1, 1 + m); \Lambda) \simeq_\Lambda
`ProjectiveSmallQuantumCohom m Λ q`. -/
noncomputable def grassmannOneIsoProjectiveSpace
    (m : ℕ) (Λ : Type*) [CommRing Λ] (q : Λ) :
    GrassmannSmallQuantumCohom 1 m Λ q ≃ₐ[Λ] ProjectiveSmallQuantumCohom m Λ q := by
  let ePoly : MvPolynomial (Fin 1) Λ ≃ₐ[Λ] Polynomial Λ :=
    AlgEquiv.ofAlgHom (MvPolynomial.aeval fun _ ↦ Polynomial.X)
      (Polynomial.aeval (MvPolynomial.X 0))
      (by apply Polynomial.algHom_ext; simp)
      (by apply MvPolynomial.algHom_ext; intro i; fin_cases i; simp)
  have heId : Ideal.span {Polynomial.X ^ (m + 1) - Polynomial.C q} =
      Ideal.map (ePoly : MvPolynomial (Fin 1) Λ →+* Polynomial Λ)
        (grassmannQuantumIdeal 1 m Λ q) := by
    rw [grassmannQuantumIdeal, Ideal.map_span]; congr 1; ext y
    simp only [Set.mem_singleton_iff, Set.mem_image, Set.mem_range, exists_exists_eq_and]
    exact ⟨fun hy ↦ ⟨0, by subst hy; simp [grassmannQuantumRel_def, ePoly, sub_eq_add_neg]⟩,
      fun ⟨j, hj⟩ ↦ by fin_cases j; simp [← hj, grassmannQuantumRel_def, ePoly, sub_eq_add_neg]⟩
  exact (Ideal.quotientEquivAlg (grassmannQuantumIdeal 1 m Λ q)
    (Ideal.span {Polynomial.X ^ (m + 1) - Polynomial.C q}) ePoly heId).trans
    (projectiveSpaceSmallQuantumCohomIso m Λ q).symm

section Grassmann24

variable (Λ : Type*) [CommRing Λ] (q : Λ)

/-- Schubert class $\sigma_1$ in $\mathrm{QH}^*(\mathrm{Gr}(2, 4); \Lambda)$. -/
noncomputable def gr24Sigma1 : GrassmannSmallQuantumCohom 2 2 Λ q :=
  Ideal.Quotient.mk (grassmannQuantumIdeal 2 2 Λ q) (MvPolynomial.X 0)

/-- Schubert class $\sigma_2$ in $\mathrm{QH}^*(\mathrm{Gr}(2, 4); \Lambda)$. -/
noncomputable def gr24Sigma2 : GrassmannSmallQuantumCohom 2 2 Λ q :=
  Ideal.Quotient.mk (grassmannQuantumIdeal 2 2 Λ q) (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1)

/-- Schubert class $\sigma_{1,1}$ in $\mathrm{QH}^*(\mathrm{Gr}(2, 4); \Lambda)$. -/
noncomputable def gr24Sigma11 : GrassmannSmallQuantumCohom 2 2 Λ q :=
  Ideal.Quotient.mk (grassmannQuantumIdeal 2 2 Λ q) (MvPolynomial.X 1)

/-- Schubert class $\sigma_{2,1}$ in $\mathrm{QH}^*(\mathrm{Gr}(2, 4); \Lambda)$. -/
noncomputable def gr24Sigma21 : GrassmannSmallQuantumCohom 2 2 Λ q :=
  Ideal.Quotient.mk (grassmannQuantumIdeal 2 2 Λ q) (MvPolynomial.X 0 * MvPolynomial.X 1)

/-- Schubert class $\sigma_{2,2}$ in $\mathrm{QH}^*(\mathrm{Gr}(2, 4); \Lambda)$. -/
noncomputable def gr24Sigma22 : GrassmannSmallQuantumCohom 2 2 Λ q :=
  Ideal.Quotient.mk (grassmannQuantumIdeal 2 2 Λ q) (MvPolynomial.X 1 ^ 2)

theorem quantumGiambelliPoly_two_two_one :
    quantumGiambelliPoly 2 Λ ![2, 1] = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  rw [quantumGiambelliPoly_def, Matrix.det_fin_two]
  simp [schubertCompletePoly_two (le_refl 2), schubertCompletePoly_one (by decide : 1 ≤ 2),
    schubertCompletePoly_two_three]; ring

theorem quantumGiambelliPoly_two_two_two :
    quantumGiambelliPoly 2 Λ ![2, 2] = MvPolynomial.X 1 ^ 2 := by
  rw [quantumGiambelliPoly_def, Matrix.det_fin_two]
  simp [schubertCompletePoly_two (le_refl 2), schubertCompletePoly_two_three,
    schubertCompletePoly_one (by decide : 1 ≤ 2)]; ring

theorem gr24_giambelli_21 :
    Ideal.Quotient.mk (grassmannQuantumIdeal 2 2 Λ q) (quantumGiambelliPoly 2 Λ ![2, 1]) =
      gr24Sigma21 Λ q := by rw [quantumGiambelliPoly_two_two_one]; rfl

theorem gr24_giambelli_22 :
    Ideal.Quotient.mk (grassmannQuantumIdeal 2 2 Λ q) (quantumGiambelliPoly 2 Λ ![2, 2]) =
      gr24Sigma22 Λ q := by rw [quantumGiambelliPoly_two_two_two]; rfl

private theorem gr24_rel0_eq : grassmannQuantumRel 2 2 Λ q 0 =
    MvPolynomial.X 0 ^ 3 - 2 * MvPolynomial.X 0 * MvPolynomial.X 1 := by
  rw [grassmannQuantumRel_def]; simp [schubertCompletePoly_two_three]

private theorem gr24_rel1_eq : grassmannQuantumRel 2 2 Λ q 1 =
    MvPolynomial.X 0 ^ 4 - 3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      MvPolynomial.X 1 ^ 2 + MvPolynomial.C q := by
  rw [grassmannQuantumRel_def]; simp [schubertCompletePoly_two_four]

theorem gr24_sigma1_mul_sigma1 :
    gr24Sigma1 Λ q * gr24Sigma1 Λ q = gr24Sigma2 Λ q + gr24Sigma11 Λ q := by
  rw [gr24Sigma1, gr24Sigma2, gr24Sigma11, ← map_mul, ← map_add]; congr 1; ring

theorem gr24_sigma1_mul_sigma2 : gr24Sigma1 Λ q * gr24Sigma2 Λ q = gr24Sigma21 Λ q := by
  rw [gr24Sigma1, gr24Sigma2, gr24Sigma21, ← map_mul, Ideal.Quotient.eq,
    show MvPolynomial.X 0 * (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) -
      MvPolynomial.X 0 * MvPolynomial.X 1 = grassmannQuantumRel 2 2 Λ q 0 by
      rw [gr24_rel0_eq]; ring]
  exact grassmannQuantumRel_mem 2 2 Λ q 0

theorem gr24_sigma1_mul_sigma11 : gr24Sigma1 Λ q * gr24Sigma11 Λ q = gr24Sigma21 Λ q := by
  rw [gr24Sigma1, gr24Sigma11, gr24Sigma21, ← map_mul]

theorem gr24_sigma1_mul_sigma21 :
    gr24Sigma1 Λ q * gr24Sigma21 Λ q = gr24Sigma22 Λ q + q • 1 := by
  let I := grassmannQuantumIdeal 2 2 Λ q
  rw [gr24Sigma1, gr24Sigma21, gr24Sigma22, Algebra.smul_def, mul_one]
  change Ideal.Quotient.mk I _ = Ideal.Quotient.mk I (MvPolynomial.X 1 ^ 2 + MvPolynomial.C q)
  rw [Ideal.Quotient.eq, show MvPolynomial.X 0 * (MvPolynomial.X 0 * MvPolynomial.X 1) -
      (MvPolynomial.X 1 ^ 2 + MvPolynomial.C q) =
      MvPolynomial.X 0 * grassmannQuantumRel 2 2 Λ q 0 - grassmannQuantumRel 2 2 Λ q 1 by
    rw [gr24_rel0_eq, gr24_rel1_eq]; ring]
  exact I.sub_mem (I.mul_mem_left _ (grassmannQuantumRel_mem 2 2 Λ q 0))
    (grassmannQuantumRel_mem 2 2 Λ q 1)

theorem gr24_sigma1_mul_sigma22 :
    gr24Sigma1 Λ q * gr24Sigma22 Λ q = q • gr24Sigma1 Λ q := by
  let I := grassmannQuantumIdeal 2 2 Λ q
  rw [gr24Sigma1, gr24Sigma22, Algebra.smul_def]
  change Ideal.Quotient.mk I _ = Ideal.Quotient.mk I (MvPolynomial.C q * MvPolynomial.X 0)
  rw [Ideal.Quotient.eq, show MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 -
      MvPolynomial.C q * MvPolynomial.X 0 =
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) * grassmannQuantumRel 2 2 Λ q 0 -
        MvPolynomial.X 0 * grassmannQuantumRel 2 2 Λ q 1 by
    rw [gr24_rel0_eq, gr24_rel1_eq]; ring]
  exact I.sub_mem (I.mul_mem_left _ (grassmannQuantumRel_mem 2 2 Λ q 0))
    (I.mul_mem_left _ (grassmannQuantumRel_mem 2 2 Λ q 1))

theorem gr24_sigma22_mul_sigma22 : gr24Sigma22 Λ q * gr24Sigma22 Λ q = (q ^ 2) • 1 := by
  have h1 : gr24Sigma1 Λ q * gr24Sigma22 Λ q = algebraMap Λ _ q * gr24Sigma1 Λ q := by
    rw [gr24_sigma1_mul_sigma22, Algebra.smul_def]
  have h2 : gr24Sigma1 Λ q * gr24Sigma21 Λ q = gr24Sigma22 Λ q + algebraMap Λ _ q := by
    rw [gr24_sigma1_mul_sigma21, Algebra.smul_def, mul_one]
  rw [Algebra.smul_def, mul_one, map_pow]
  calc gr24Sigma22 Λ q * gr24Sigma22 Λ q
      = (gr24Sigma1 Λ q * gr24Sigma21 Λ q - algebraMap Λ _ q) * gr24Sigma22 Λ q := by
        rw [h2, add_sub_cancel_right]
    _ = gr24Sigma21 Λ q * (gr24Sigma1 Λ q * gr24Sigma22 Λ q) -
          algebraMap Λ _ q * gr24Sigma22 Λ q := by ring
    _ = algebraMap Λ _ q * (gr24Sigma1 Λ q * gr24Sigma21 Λ q - gr24Sigma22 Λ q) := by
        rw [h1]; ring
    _ = (algebraMap Λ (GrassmannSmallQuantumCohom 2 2 Λ q) q) ^ 2 := by rw [h2]; ring

end Grassmann24

section SiebertTianWitness

private theorem isWeightedHomogeneous_oneVar (k : Type*) [CommRing k] {d : ℕ}
    {p : MvPolynomial (Fin 1) k} (hp : p.IsWeightedHomogeneous (fun _ ↦ 1) d) :
    p = MvPolynomial.C (p.coeff (Finsupp.single 0 d)) * MvPolynomial.X 0 ^ d := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  refine hp.eq_monomial_of_unique_weight fun μ hμ ↦ Finsupp.ext fun i ↦ ?_; fin_cases i
  have hw : Finsupp.weight (fun _ : Fin 1 ↦ (1 : ℕ)) μ = μ 0 := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype μ (fun _ c ↦ c • 1) (fun _ ↦ zero_smul _ _)]
    simp
  dsimp; simp [← hw, hμ]

private noncomputable def projectiveWitnessEvQ (k : Type*) [CommRing k] (n : ℕ) :
    MvPolynomial (Fin 1 ⊕ Fin 1) k →ₐ[k]
      ProjectiveSmallQuantumCohom n (MvPolynomial (Fin 1) k) (MvPolynomial.X 0) :=
  MvPolynomial.aeval (Sum.elim
    (fun _ ↦ ProjectiveSmallQuantumCohom.hyperplaneClass n (MvPolynomial (Fin 1) k)
      (MvPolynomial.X 0))
    (fun _ ↦ algebraMap (MvPolynomial (Fin 1) k)
      (ProjectiveSmallQuantumCohom n (MvPolynomial (Fin 1) k) (MvPolynomial.X 0))
      (MvPolynomial.X 0)))

private theorem projectiveWitnessEvQ_xLift_pow (k : Type*) [CommRing k] {n : ℕ}
    (hn : 1 ≤ n) (b : Fin (n + 1)) :
    projectiveWitnessEvQ k n (xLift k 1 1 (MvPolynomial.X 0 ^ b.val)) =
      ProjectiveSmallQuantumCohom.basis n (MvPolynomial (Fin 1) k) (MvPolynomial.X 0) b := by
  rw [projectiveWitnessEvQ, map_pow, map_pow, xLift_X, MvPolynomial.aeval_X]
  exact ProjectiveSmallQuantumCohom.hyperplaneClass_pow_of_lt hn b.isLt

/-- Concrete `SiebertTianPresentation` witness on `ProjectiveSmallQuantumCohom` for all `n`. -/
noncomputable def projectiveSiebertTianPresentation (k : Type*) [CommRing k] (n : ℕ) :
    SiebertTianPresentation k 1 1 1 (Fin (n + 1))
      (ProjectiveSmallQuantumCohom n (MvPolynomial (Fin 1) k) (MvPolynomial.X 0)) where
  degX _ := 1; degQ _ := n + 1; degQ_pos _ := Nat.succ_pos n; degB b := b.val
  basisA := ProjectiveSmallQuantumCohom.basisFun n (MvPolynomial (Fin 1) k) (MvPolynomial.X 0)
  evQ := projectiveWitnessEvQ k n
  evQ_q j := by fin_cases j; simp [projectiveWitnessEvQ]
  classRel _ := MvPolynomial.X 0 ^ (n + 1); degRel _ := n + 1
  quantRel _ := MvPolynomial.X (Sum.inl 0) ^ (n + 1) - MvPolynomial.X (Sum.inr 0)
  quantRel_homog _ := by
    refine MvPolynomial.IsWeightedHomogeneous.sub ?_ ?_
    · convert (MvPolynomial.isWeightedHomogeneous_X k (Sum.elim (fun _ : Fin 1 ↦ 1)
        (fun _ : Fin 1 ↦ n + 1)) (Sum.inl 0)).pow (n + 1); simp
    · simpa using MvPolynomial.isWeightedHomogeneous_X k
        (Sum.elim (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ n + 1)) (Sum.inr 0)
  qZeroEval_quantRel _ := by simp
  evQ_quantRel _ := by simp [projectiveWitnessEvQ]
  classBasisRep b := MvPolynomial.X 0 ^ b.val
  classBasisRep_homog b := by
    convert (MvPolynomial.isWeightedHomogeneous_X k (fun _ : Fin 1 ↦ 1) 0).pow b.val; simp
  class_span d p hp := by
    have hp_eq := isWeightedHomogeneous_oneVar k hp
    let c0 := p.coeff (Finsupp.single 0 d)
    change p = MvPolynomial.C c0 * MvPolynomial.X 0 ^ d at hp_eq
    by_cases hd : d < n + 1
    · refine ⟨fun b ↦ if b.val = d then c0 else 0, 0, ?_, fun b hb ↦ by
        by_contra hne; exact hb (ite_eq_right_iff.mpr fun h ↦ absurd h hne),
        fun _ ha ↦ absurd rfl ha⟩
      rw [hp_eq]; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single (⟨d, hd⟩ : Fin (n + 1))]
      · simp
      · intro b _ hb; simp [show b.val ≠ d from fun h ↦ hb (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine ⟨0, fun _ ↦ MvPolynomial.C c0 * MvPolynomial.X 0 ^ (d - (n + 1)), ?_,
        fun _ hb ↦ absurd rfl hb, fun _ _ ↦ ⟨le_of_not_gt hd, by
          convert ((MvPolynomial.isWeightedHomogeneous_X k
            (fun _ : Fin 1 ↦ 1) 0).pow (d - (n + 1))).C_mul c0; simp⟩⟩
      rw [hp_eq]; simp [mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_not_gt hd)]
  M_lt b b' hlt := by
    by_cases hn : 1 ≤ n
    · rw [projectiveWitnessEvQ_xLift_pow k hn b, ProjectiveSmallQuantumCohom.basisFun_repr,
        ProjectiveSmallQuantumCohom.basis_coeff]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.ne_of_lt hlt)
    · omega
  M_eq b b' heq := by
    have hbb' : b = b' := Fin.ext heq; subst hbb'; simp only [↓reduceIte]
    by_cases hn : 1 ≤ n
    · rw [projectiveWitnessEvQ_xLift_pow k hn b, ProjectiveSmallQuantumCohom.basisFun_repr,
        ProjectiveSmallQuantumCohom.basis_coeff]; simp
    · have hb0 : b.val = 0 := by omega
      rw [hb0, pow_zero, map_one, map_one, ProjectiveSmallQuantumCohom.basisFun_repr,
        ProjectiveSmallQuantumCohom.one_coeff]; simp [hb0]

/-- Presentation isomorphism instantiated on `projectiveSiebertTianPresentation` for all `n`. -/
noncomputable def projectiveSiebertTianPresentationIso (k : Type*) [CommRing k] (n : ℕ) :
    (MvPolynomial (Fin 1 ⊕ Fin 1) k ⧸
      Ideal.span (Set.range (projectiveSiebertTianPresentation k n).quantRel)) ≃ₐ[k]
      ProjectiveSmallQuantumCohom n (MvPolynomial (Fin 1) k) (MvPolynomial.X 0) :=
  siebertTianQuantumPresentationIso (projectiveSiebertTianPresentation k n)

end SiebertTianWitness
end Grassmannian
end PaperLib.Geometry.QuantumCohomWDVVSeidel
