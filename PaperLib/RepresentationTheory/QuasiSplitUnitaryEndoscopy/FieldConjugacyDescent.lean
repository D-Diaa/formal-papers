module

public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.PID
import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Field-Extension Conjugacy Descent and Strongly Regular Semisimple Matrices

This module develops conjugacy descent across field extensions and the characteristic-polynomial
conjugacy criterion for strongly regular semisimple matrices in $\mathrm{GL}_n(E)$ and $M_n(E)$,
under standard Lean axioms.

## Main declarations

* **GL/Matrix conjugacy and rank invariance**: `UnitaryEndoscopy.gl_isConj_iff_matrix_isConj`,
  `UnitaryEndoscopy.rank_map_eq_of_field`, `UnitaryEndoscopy.matrix_aeval_map`,
  `UnitaryEndoscopy.finrank_ker_aeval_eq_of_isConj_map`,
  `UnitaryEndoscopy.isConj_iff_exists_aeval_linearEquiv`,
  `UnitaryEndoscopy.finrank_torsionBy_pow_of_irreducible`.
* **Field-extension conjugacy descent**: `UnitaryEndoscopy.isConj_map_iff_of_field` proves that
  for any field homomorphism $\iota : E \to K$, two matrices $A, B \in M_n(E)$ are conjugate over
  $K$ if and only if they are conjugate over $E$.
* **Strongly regular semisimple matrices**: `UnitaryEndoscopy.IsStronglyRegularSemisimple`
  (separable characteristic polynomial) and
  `UnitaryEndoscopy.isConj_iff_charpoly_eq_of_isStronglyRegularSemisimple`, proving that two
  matrices with a strongly regular semisimple first matrix are conjugate over $E$ if and only if
  they have the same characteristic polynomial.
* **Non-vacuity and sharpness witness**: `UnitaryEndoscopy.fieldConjugacyDescent_witness`,
  exhibiting rational conjugacy descent from $\mathbb{C}$ to $\mathbb{Q}$ for a non-split
  irreducible characteristic polynomial $X^2 + 1$ together with a non-semisimple counterexample
  for equal characteristic polynomials.
-/

public section

open Matrix Polynomial
open scoped BigOperators DirectSum

namespace UnitaryEndoscopy

section FieldDescent

/-- Conjugacy in $\mathrm{GL}_n(R)$ is equivalent to conjugacy of the underlying matrices in
$M_n(R)$. -/
theorem gl_isConj_iff_matrix_isConj {R : Type*} [CommRing R] {n : ℕ} (g₁ g₂ : GL (Fin n) R) :
    IsConj g₁ g₂ ↔ IsConj (g₁ : Matrix (Fin n) (Fin n) R) (g₂ : Matrix (Fin n) (Fin n) R) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [SemiconjBy]
    calc (c : Matrix (Fin n) (Fin n) R) * g₁
        = (c : Matrix (Fin n) (Fin n) R) * g₁ * ((c⁻¹ : GL (Fin n) R) * c) := by
          rw [Units.inv_mul, Matrix.mul_one]
      _ = ((c * g₁ * c⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * c := by
          simp [Matrix.mul_assoc]
      _ = g₂ * c := by rw [hc]
  · rintro ⟨c, hc⟩
    refine ⟨c, Units.ext ?_⟩
    calc (c : Matrix (Fin n) (Fin n) R) * g₁ * (c⁻¹ : GL (Fin n) R)
        = g₂ * c * (c⁻¹ : GL (Fin n) R) := by rw [hc.eq]
      _ = g₂ := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- Matrix rank is invariant under any field homomorphism $\iota : E \to K$. -/
theorem rank_map_eq_of_field {E K : Type*} [Field E] [Field K] (ι : E →+* K)
    {n : ℕ} (M : Matrix (Fin n) (Fin n) E) :
    (M.map ι).rank = M.rank := by
  obtain ⟨V, U, e, hV, hU, hVU⟩ := Matrix.exists_rank_normal_form M
  have hV' : IsUnit (V.map ι) := hV.map (RingHom.mapMatrix ι).toMonoidHom
  have hU' : IsUnit (U.map ι) := hU.map (RingHom.mapMatrix ι).toMonoidHom
  have hVU' : (V.map ι) * (M.map ι) * (U.map ι) =
      ((Matrix.fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) K) 0 0 0).submatrix e e) := by
    have hm := congrArg (Matrix.map · ι) hVU
    simp only [Matrix.map_mul] at hm
    rw [hm]
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply]
    rcases e i with a | a <;> rcases e j with b | b <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  rw [← Matrix.rank_mul_eq_right_of_isUnit_det (V.map ι) (M.map ι)
      (Matrix.isUnit_iff_isUnit_det _ |>.mp hV'),
    ← Matrix.rank_mul_eq_left_of_isUnit_det (U.map ι) (V.map ι * M.map ι)
      (Matrix.isUnit_iff_isUnit_det _ |>.mp hU'),
    hVU', Matrix.rank_submatrix]
  have hdiag : (Matrix.fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) K)
      (0 : Matrix (Fin M.rank) (Fin (Fintype.card (Fin n) - M.rank)) K) 0 0) =
      Matrix.diagonal (fun x : Fin M.rank ⊕ Fin (Fintype.card (Fin n) - M.rank) ↦
        match x with | Sum.inl _ => (1 : K) | Sum.inr _ => 0) := by
    ext (a | a) (b | b) <;> simp [Matrix.one_apply, Matrix.diagonal_apply]
  classical
  rw [hdiag, Matrix.rank_diagonal]
  have hcard : Fintype.card {i : Fin M.rank ⊕ Fin (Fintype.card (Fin n) - M.rank) //
      (match i with | Sum.inl _ => (1 : K) | Sum.inr _ => 0) ≠ 0} = M.rank := by
    let eqv : {i : Fin M.rank ⊕ Fin (Fintype.card (Fin n) - M.rank) //
        (match i with | Sum.inl _ => (1 : K) | Sum.inr _ => 0) ≠ 0} ≃ Fin M.rank :=
      { toFun := fun x ↦ match x with | ⟨Sum.inl i, _⟩ => i | ⟨Sum.inr _, h⟩ => absurd rfl h
        invFun := fun i ↦ ⟨Sum.inl i, one_ne_zero⟩
        left_inv := fun x ↦ by rcases x with ⟨a | a, h⟩ <;> [rfl; exact absurd rfl h]
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eqv, Fintype.card_fin]
  exact hcard

/-- Mapping matrix entries along a field homomorphism $\iota : E \to K$ commutes with polynomial
evaluation `Polynomial.aeval`. -/
theorem matrix_aeval_map {E K : Type*} [Field E] [Field K] (ι : E →+* K)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) E) (g : E[X]) :
    (Polynomial.aeval A g).map ι = Polynomial.aeval (A.map ι) (g.map ι) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    change RingHom.mapMatrix ι (Polynomial.aeval A (p + q)) =
      Polynomial.aeval (A.map ι) (Polynomial.map ι (p + q))
    rw [map_add, map_add, Polynomial.map_add, map_add]
    exact congrArg₂ (· + ·) hp hq
  | monomial k a =>
    have hpow : ∀ m : ℕ, (A ^ m).map ι = (A.map ι) ^ m := fun m ↦ by
      induction m with
      | zero => simp [Matrix.map_one]
      | succ m ihm => rw [pow_succ, Matrix.map_mul, ihm, ← pow_succ]
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      smul_mul_assoc, one_mul, one_mul, ← hpow k]
    ext i j
    simp [Matrix.map_apply, Matrix.smul_apply]

/-- If `A.map ι` and `B.map ι` are conjugate over $K$, then `g(A)` and `g(B)` have equal kernel
dimensions over $E$ for every polynomial $g \in E[X]$. -/
theorem finrank_ker_aeval_eq_of_isConj_map {E K : Type*} [Field E] [Field K] (ι : E →+* K)
    {n : ℕ} {A B : Matrix (Fin n) (Fin n) E} (hc : IsConj (A.map ι) (B.map ι)) (g : E[X]) :
    Module.finrank E (LinearMap.ker (Polynomial.aeval A g).mulVecLin) =
      Module.finrank E (LinearMap.ker (Polynomial.aeval B g).mulVecLin) := by
  obtain ⟨P, hP⟩ := hc
  have hP' : (P : Matrix (Fin n) (Fin n) K) * (A.map ι) =
      (B.map ι) * (P : Matrix (Fin n) (Fin n) K) := hP.eq
  have hconj : IsConj (Polynomial.aeval (A.map ι) (g.map ι))
      (Polynomial.aeval (B.map ι) (g.map ι)) := by
    refine ⟨P, ?_⟩
    rw [SemiconjBy]
    induction g.map ι using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, mul_add, add_mul, hp, hq]
    | monomial k a =>
      have hpow : ∀ m : ℕ, (P : Matrix (Fin n) (Fin n) K) * (A.map ι) ^ m =
          (B.map ι) ^ m * (P : Matrix (Fin n) (Fin n) K) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', ← mul_assoc, hP', mul_assoc, ihm, ← mul_assoc, ← pow_succ']
      simp [Algebra.algebraMap_eq_smul_one, hpow]
  have hrankK : (Polynomial.aeval (A.map ι) (g.map ι)).rank =
      (Polynomial.aeval (B.map ι) (g.map ι)).rank := by
    obtain ⟨Q, hQ⟩ := hconj
    have heq : (Q : Matrix (Fin n) (Fin n) K) * Polynomial.aeval (A.map ι) (g.map ι) *
        ((Q⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) =
        Polynomial.aeval (B.map ι) (g.map ι) := by
      rw [hQ.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [← heq, Matrix.rank_mul_eq_left_of_isUnit_det _ _
        (Matrix.isUnit_iff_isUnit_det _ |>.mp (Q⁻¹).isUnit),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _
        (Matrix.isUnit_iff_isUnit_det _ |>.mp Q.isUnit)]
  rw [← matrix_aeval_map, ← matrix_aeval_map, rank_map_eq_of_field,
    rank_map_eq_of_field] at hrankK
  have hA := (Polynomial.aeval A g).mulVecLin.finrank_range_add_finrank_ker
  have hB := (Polynomial.aeval B g).mulVecLin.finrank_range_add_finrank_ker
  change (Polynomial.aeval A g).rank +
      Module.finrank E (LinearMap.ker (Polynomial.aeval A g).mulVecLin) =
    Module.finrank E (Fin n → E) at hA
  change (Polynomial.aeval B g).rank +
      Module.finrank E (LinearMap.ker (Polynomial.aeval B g).mulVecLin) =
    Module.finrank E (Fin n → E) at hB
  omega

/-- Two square matrices $A, B \in M_n(E)$ are conjugate over $E$ if and only if their associated
$E[X]$-modules `Module.AEval' (Matrix.toLin' A)` and `Module.AEval' (Matrix.toLin' B)` are
$E[X]$-linearly isomorphic. -/
theorem isConj_iff_exists_aeval_linearEquiv {E : Type*} [Field E] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) E) :
    IsConj A B ↔
      Nonempty (Module.AEval' (Matrix.toLin' A) ≃ₗ[E[X]] Module.AEval' (Matrix.toLin' B)) := by
  let ψ : GL (Fin n) E ≃* ((Fin n → E) ≃ₗ[E] (Fin n → E)) :=
    (Units.mapEquiv Matrix.toLinAlgEquiv'.toMulEquiv).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv E (Fin n → E))
  constructor
  · rintro ⟨g, hg⟩
    let e : (Fin n → E) ≃ₗ[E] (Fin n → E) := ψ g
    have he : ∀ v : Fin n → E, e (Matrix.toLin' A v) = Matrix.toLin' B (e v) := by
      intro v
      have hmat : g.1 * A = B * g.1 := hg.eq
      change (Matrix.toLin' g.1) (Matrix.toLin' A v) = Matrix.toLin' B (Matrix.toLin' g.1 v)
      rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hmat, Matrix.toLin'_mul,
        LinearMap.comp_apply]
    refine ⟨{
      toFun := fun x ↦ Module.AEval'.of (Matrix.toLin' B)
        (e ((Module.AEval'.of (Matrix.toLin' A)).symm x))
      invFun := fun y ↦ Module.AEval'.of (Matrix.toLin' A)
        (e.symm ((Module.AEval'.of (Matrix.toLin' B)).symm y))
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_add' := fun x y ↦ by simp
      map_smul' := fun p x ↦ by
        obtain ⟨v, rfl⟩ := (Module.AEval'.of (Matrix.toLin' A)).surjective x
        rw [RingHom.id_apply, ← Module.AEval.of_aeval_smul, LinearEquiv.symm_apply_apply,
          LinearEquiv.symm_apply_apply, ← Module.AEval.of_aeval_smul]
        congr 1
        induction p using Polynomial.induction_on' with
        | add p q hp hq =>
          rw [map_add, map_add, add_smul, add_smul, map_add, hp, hq]
        | monomial k a =>
          have hpow : ∀ m : ℕ, e ((Matrix.toLin' A ^ m) v) = (Matrix.toLin' B ^ m) (e v) := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, he, ihm]
          simp [Algebra.algebraMap_eq_smul_one, map_smul, hpow] }⟩
  · rintro ⟨Φ⟩
    let e : (Fin n → E) ≃ₗ[E] (Fin n → E) :=
      (Module.AEval'.of (Matrix.toLin' A)).trans
        ((Φ.restrictScalars E).trans (Module.AEval'.of (Matrix.toLin' B)).symm)
    obtain ⟨g, hg⟩ := ψ.surjective e
    refine ⟨g, ?_⟩
    rw [SemiconjBy]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
    apply LinearMap.ext
    intro v
    have heX : e (Matrix.toLin' A v) = Matrix.toLin' B (e v) := by
      have h1 : Module.AEval'.of (Matrix.toLin' A) (Matrix.toLin' A v) =
          (X : E[X]) • Module.AEval'.of (Matrix.toLin' A) v :=
        (Module.AEval'.X_smul_of (Matrix.toLin' A) v).symm
      change (Module.AEval'.of (Matrix.toLin' B)).symm
          ((Φ.restrictScalars E) (Module.AEval'.of (Matrix.toLin' A) (Matrix.toLin' A v))) =
        Matrix.toLin' B (e v)
      rw [h1]
      change (Module.AEval'.of (Matrix.toLin' B)).symm
          (Φ ((X : E[X]) • Module.AEval'.of (Matrix.toLin' A) v)) = Matrix.toLin' B (e v)
      rw [map_smul, Module.AEval'.of_symm_X_smul]
      rfl
    have hg_app : ∀ w : Fin n → E, Matrix.toLin' g.1 w = e w := fun w ↦
      LinearEquiv.congr_fun hg w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hg_app, hg_app]
    exact heX

private lemma finrank_torsionBy_pow_eq {E : Type*} [Field E] {p : E[X]}
    (hp : Irreducible p) (hp_mon : p.Monic) (e k : ℕ) :
    Module.finrank E (LinearMap.ker ((p ^ k : E[X]) • (LinearMap.id :
        Module.End E (E[X] ⧸ Ideal.span {p ^ e})))) =
      min e k * p.natDegree := by
  let Q := E[X] ⧸ Ideal.span {p ^ e}
  let f : Q →ₗ[E] Q := (p ^ k : E[X]) • (LinearMap.id : Module.End E Q)
  have hf_apply : ∀ r : E[X],
      f (Submodule.Quotient.mk r) = Ideal.Quotient.mk (Ideal.span {p ^ e}) (p ^ k * r) :=
    fun _ ↦ rfl
  let m := min e k
  have hm_le_e : m ≤ e := min_le_left e k
  have hker : LinearMap.ker f = LinearMap.range
      ((p ^ (e - m) : E[X]) • (LinearMap.id : Module.End E Q)) := by
    ext z
    induction z using Submodule.Quotient.induction_on with
    | _ r =>
      rw [LinearMap.mem_ker, hf_apply,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, LinearMap.mem_range]
      constructor
      · intro hdvd
        have hp0 : p ≠ 0 := hp.ne_zero
        have hsub : p ^ e ∣ p ^ k * r ↔ p ^ (e - m) ∣ r := by
          rcases le_or_gt e k with hek | hke
          · have hm_eq : m = e := min_eq_left hek
            rw [hm_eq, Nat.sub_self, pow_zero]
            refine ⟨fun _ ↦ one_dvd _, fun _ ↦ dvd_mul_of_dvd_left (pow_dvd_pow p hek) r⟩
          · have hm_eq : m = k := min_eq_right hke.le
            rw [hm_eq]
            have hexp : e = k + (e - k) := (Nat.add_sub_cancel' hke.le).symm
            conv_lhs => rw [hexp, pow_add]
            exact mul_dvd_mul_iff_left (pow_ne_zero k hp0)
        obtain ⟨s, hs⟩ := hsub.mp hdvd
        refine ⟨Ideal.Quotient.mk _ s, ?_⟩
        change Ideal.Quotient.mk _ (p ^ (e - m)) * Ideal.Quotient.mk _ s =
          Ideal.Quotient.mk _ r
        rw [← map_mul (Ideal.Quotient.mk _), hs]
      · rintro ⟨w, hw⟩
        induction w using Submodule.Quotient.induction_on with
        | _ s =>
          have hmk : Ideal.Quotient.mk (Ideal.span {p ^ e}) (p ^ (e - m) * s) =
              Ideal.Quotient.mk _ r := hw
          obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hmk)
          have hr_eq : r = p ^ (e - m) * s - p ^ e * t := by
            rw [← ht]
            ring
          rw [hr_eq, mul_sub, mul_left_comm (p ^ k) (p ^ e) t]
          refine dvd_sub ?_ (dvd_mul_right _ _)
          rw [← mul_assoc, ← pow_add]
          have hm_le_k : m ≤ k := min_le_right e k
          exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) s
  rw [hker]
  let mulQX : E[X] →ₗ[E[X]] Q := (p ^ (e - m) : E[X]) • Submodule.mkQ (Ideal.span {p ^ e})
  have hmulQX_apply : ∀ r : E[X],
      mulQX r = Ideal.Quotient.mk (Ideal.span {p ^ e}) (p ^ (e - m) * r) :=
    fun _ ↦ rfl
  let gX : (E[X] ⧸ Ideal.span {p ^ m}) →ₗ[E[X]] Q :=
    Submodule.liftQ (Ideal.span {p ^ m}) mulQX (by
      intro r hr
      rw [LinearMap.mem_ker, hmulQX_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      rw [Ideal.mem_span_singleton] at hr
      obtain ⟨s, rfl⟩ := hr
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm_le_e]
      exact dvd_mul_right _ _)
  let g : (E[X] ⧸ Ideal.span {p ^ m}) →ₗ[E] Q := gX.restrictScalars E
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | _ r =>
      have hx' : Ideal.Quotient.mk (Ideal.span {p ^ e}) (p ^ (e - m) * r) = 0 := hx
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx'
      have hexp : p ^ e = p ^ (e - m) * p ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hm_le_e]
      rw [hexp] at hx'
      have hdvd : p ^ m ∣ r := (mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hx'
      change Ideal.Quotient.mk (Ideal.span {p ^ m}) r = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact hdvd
  have hrange : LinearMap.range g =
      LinearMap.range ((p ^ (e - m) : E[X]) • (LinearMap.id : Module.End E Q)) := by
    ext y
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      induction x using Submodule.Quotient.induction_on with
      | _ r => exact ⟨Ideal.Quotient.mk _ r, rfl⟩
    · rintro ⟨w, rfl⟩
      induction w using Submodule.Quotient.induction_on with
      | _ r => exact ⟨Ideal.Quotient.mk _ r, rfl⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]
  have hmon_pm : (p ^ m).Monic := hp_mon.pow m
  change Module.finrank E (E[X] ⧸ Ideal.span {p ^ m}) = m * p.natDegree
  let pb := AdjoinRoot.powerBasis' hmon_pm
  let toAdjoin : (E[X] ⧸ Ideal.span {p ^ m}) →ₐ[E] AdjoinRoot (p ^ m) :=
    Ideal.Quotient.liftₐ _ (AdjoinRoot.mkₐ (p ^ m)) fun r hr ↦ by
      rw [AdjoinRoot.coe_mkₐ, AdjoinRoot.mk_eq_zero]
      exact Ideal.mem_span_singleton.mp hr
  let fromAdjoin : AdjoinRoot (p ^ m) →ₐ[E] (E[X] ⧸ Ideal.span {p ^ m}) :=
    AdjoinRoot.liftAlgHom (p ^ m) (Algebra.ofId E _) (Ideal.Quotient.mk _ X) (by
      calc Polynomial.eval₂ (Algebra.ofId E (E[X] ⧸ Ideal.span {p ^ m})).toRingHom
            (Ideal.Quotient.mk (Ideal.span {p ^ m}) X) (p ^ m)
          = Polynomial.eval₂ ((Ideal.Quotient.mk (Ideal.span {p ^ m})).comp C)
              (Ideal.Quotient.mk (Ideal.span {p ^ m}) X) (p ^ m) := rfl
        _ = Ideal.Quotient.mk (Ideal.span {p ^ m}) (Polynomial.eval₂ C X (p ^ m)) :=
            (Polynomial.hom_eval₂ (p ^ m) C (Ideal.Quotient.mk (Ideal.span {p ^ m})) X).symm
        _ = Ideal.Quotient.mk (Ideal.span {p ^ m}) (p ^ m) := by rw [Polynomial.eval₂_C_X]
        _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
  have hto_X : toAdjoin (Ideal.Quotient.mk (Ideal.span {p ^ m}) X) =
      AdjoinRoot.root (p ^ m) := by
    change AdjoinRoot.mk (p ^ m) X = AdjoinRoot.root (p ^ m)
    exact AdjoinRoot.mk_X
  have hfrom_root : fromAdjoin (AdjoinRoot.root (p ^ m)) =
      Ideal.Quotient.mk (Ideal.span {p ^ m}) X :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  let eRoot : (E[X] ⧸ Ideal.span {p ^ m}) ≃ₐ[E] AdjoinRoot (p ^ m) :=
    AlgEquiv.ofAlgHom toAdjoin fromAdjoin
      (AdjoinRoot.algHom_ext <| by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, hfrom_root, hto_X])
      (Ideal.Quotient.algHom_ext E <| Polynomial.algHom_ext <| by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk,
          hto_X, hfrom_root])
  rw [eRoot.toLinearEquiv.finrank_eq, pb.finrank, AdjoinRoot.powerBasis'_dim,
    hp_mon.natDegree_pow]

/-- Dimension over $E$ of the kernel of multiplication by $p^k$ on the cyclic primary module
$E[X]/(q^e)$, for monic irreducibles $p, q \in E[X]$. -/
theorem finrank_torsionBy_pow_of_irreducible {E : Type*} [Field E] [DecidableEq E] {p q : E[X]}
    (hp : Irreducible p) (hq : Irreducible q) (hp_mon : p.Monic) (hq_mon : q.Monic)
    (e k : ℕ) :
    Module.finrank E (LinearMap.ker ((p ^ k : E[X]) • (LinearMap.id :
        Module.End E (E[X] ⧸ Ideal.span {q ^ e})))) =
      if p = q then min e k * p.natDegree else 0 := by
  let Q := E[X] ⧸ Ideal.span {q ^ e}
  let f : Q →ₗ[E] Q := (p ^ k : E[X]) • (LinearMap.id : Module.End E Q)
  have hf_apply : ∀ r : E[X],
      f (Submodule.Quotient.mk r) = Ideal.Quotient.mk (Ideal.span {q ^ e}) (p ^ k * r) :=
    fun _ ↦ rfl
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    exact finrank_torsionBy_pow_eq hp hp_mon e k
  · simp only [hpq, ↓reduceIte]
    have hcop : IsCoprime (p ^ k) (q ^ e) := by
      have hpq_cop : IsCoprime p q :=
        hp.coprime_iff_not_dvd.mpr fun h ↦ hpq <|
          Polynomial.eq_of_monic_of_associated hp_mon hq_mon (hp.associated_of_dvd hq h)
      exact hpq_cop.pow
    obtain ⟨a, b, hab⟩ := hcop
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      induction z using Submodule.Quotient.induction_on with
      | _ r =>
        have hz' : Ideal.Quotient.mk (Ideal.span {q ^ e}) (p ^ k * r) = 0 := by
          rw [← hf_apply]
          exact hz
        have h1 : Ideal.Quotient.mk (Ideal.span {q ^ e}) (a * (p ^ k * r) + b * q ^ e * r) =
            Ideal.Quotient.mk _ r := by
          have heq : a * (p ^ k * r) + b * q ^ e * r = (a * p ^ k + b * q ^ e) * r := by ring
          rw [heq, hab, one_mul]
        have hmul_a : Ideal.Quotient.mk (Ideal.span {q ^ e}) (a * (p ^ k * r)) =
            Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ (p ^ k * r) :=
          map_mul (Ideal.Quotient.mk _) _ _
        change Ideal.Quotient.mk (Ideal.span {q ^ e}) r = 0
        rw [← h1, map_add, hmul_a, hz', mul_zero, zero_add,
          Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]

private lemma aeval_finite_and_torsion {E : Type*} [Field E] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) E) :
    Module.Finite E[X] (Module.AEval' (Matrix.toLin' M)) ∧
      Module.IsTorsion E[X] (Module.AEval' (Matrix.toLin' M)) := by
  refine ⟨?_, ?_⟩
  · have : Module.Finite E (Module.AEval' (Matrix.toLin' M)) :=
      Module.Finite.equiv (Module.AEval'.of (Matrix.toLin' M))
    exact Module.Finite.of_restrictScalars_finite E E[X] (Module.AEval' (Matrix.toLin' M))
  · intro m
    obtain ⟨v, rfl⟩ := (Module.AEval'.of (Matrix.toLin' M)).surjective m
    refine ⟨⟨M.charpoly, mem_nonZeroDivisors_of_ne_zero (Matrix.charpoly_monic M).ne_zero⟩, ?_⟩
    change M.charpoly • Module.AEval'.of (Matrix.toLin' M) v = 0
    rw [← Module.AEval.of_aeval_smul]
    have hch : Polynomial.aeval (Matrix.toLin' M) M.charpoly = 0 := by
      change Polynomial.aeval (Matrix.toLinAlgEquiv' M) M.charpoly = 0
      rw [Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
    simp [hch]

private lemma exists_directSum_monic_pos.{u} {E : Type u} [Field E] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) E) :
    ∃ (ι : Type u) (_ : Fintype ι) (p : ι → E[X])
      (_ : ∀ i, Irreducible (p i) ∧ (p i).Monic) (e : ι → ℕ) (_ : ∀ i, 0 < e i),
      Nonempty (Module.AEval' (Matrix.toLin' M) ≃ₗ[E[X]]
        ⨁ i : ι, E[X] ⧸ Ideal.span {p i ^ e i}) := by
  classical
  obtain ⟨hFin, hTors⟩ := aeval_finite_and_torsion M
  obtain ⟨ι₀, hι₀, p₀, hp₀, e₀, ⟨Φ₀⟩⟩ := Module.equiv_directSum_of_isTorsion hTors
  let q : ι₀ → E[X] := fun i ↦ C (p₀ i).leadingCoeff⁻¹ * p₀ i
  have hunit : ∀ i : ι₀, IsUnit (C (p₀ i).leadingCoeff⁻¹) := fun i ↦
    (isUnit_C).mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hp₀ i).ne_zero)).isUnit
  have hq_irr : ∀ i : ι₀, Irreducible (q i) := fun i ↦
    ((irreducible_isUnit_mul (hunit i)).mpr (hp₀ i))
  have hq_mon : ∀ i : ι₀, (q i).Monic := fun i ↦ by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr (hp₀ i).ne_zero)
  have hspan_eq : ∀ i : ι₀, Ideal.span {p₀ i ^ e₀ i} = Ideal.span {q i ^ e₀ i} := fun i ↦ by
    apply Ideal.span_singleton_eq_span_singleton.mpr
    refine ⟨(hunit i).unit ^ e₀ i, ?_⟩
    simp [q, mul_pow, mul_comm]
  let ι : Type u := {i : ι₀ // 0 < e₀ i}
  let p : ι → E[X] := fun j ↦ q j.1
  let e : ι → ℕ := fun j ↦ e₀ j.1
  let Q₀ : ι₀ → Type u := fun i ↦ E[X] ⧸ Ideal.span {p₀ i ^ e₀ i}
  let Q : ι → Type u := fun j ↦ E[X] ⧸ Ideal.span {p j ^ e j}
  let f₀ : ∀ i : ι₀, Q₀ i ≃ₗ[E[X]] E[X] ⧸ Ideal.span {q i ^ e₀ i} := fun i ↦
    Submodule.quotEquivOfEq _ _ (hspan_eq i)
  let Ψ : (⨁ i : ι₀, Q₀ i) ≃ₗ[E[X]] (⨁ j : ι, Q j) :=
    { toFun := DirectSum.toModule E[X] ι₀ _ fun i ↦
        if h : 0 < e₀ i then
          (DirectSum.lof E[X] ι Q ⟨i, h⟩).comp (f₀ i).toLinearMap
        else 0
      invFun := DirectSum.toModule E[X] ι _ fun j ↦
        (DirectSum.lof E[X] ι₀ Q₀ j.1).comp (f₀ j.1).symm.toLinearMap
      left_inv := fun x ↦ by
        induction x using DirectSum.induction_on with
        | zero => simp
        | of i a =>
          by_cases h : 0 < e₀ i
          · change (DirectSum.toModule E[X] ι _ _) ((DirectSum.toModule E[X] ι₀ _ _)
              (DirectSum.lof E[X] ι₀ Q₀ i a)) = DirectSum.lof E[X] ι₀ Q₀ i a
            rw [DirectSum.toModule_lof]
            simp only [h, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
            rw [DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              LinearEquiv.symm_apply_apply]
          · have he0 : e₀ i = 0 := Nat.eq_zero_of_not_pos h
            have htop : Ideal.span {p₀ i ^ e₀ i} = ⊤ := by
              rw [he0, pow_zero, Ideal.span_singleton_one]
            have hz : ∀ z : Q₀ i, z = 0 := fun z ↦ by
              induction z using Submodule.Quotient.induction_on with
              | _ r =>
                rw [Submodule.Quotient.mk_eq_zero]
                change r ∈ Ideal.span {p₀ i ^ e₀ i}
                rw [htop]
                exact Submodule.mem_top
            rw [hz a, map_zero, map_zero, map_zero]
        | add x y hx hy =>
          rw [map_add, map_add, hx, hy]
      right_inv := fun x ↦ by
        induction x using DirectSum.induction_on with
        | zero => simp
        | of j a =>
          rcases j with ⟨j₀, hj₀⟩
          change (DirectSum.toModule E[X] ι₀ _ _) ((DirectSum.toModule E[X] ι _ _)
            (DirectSum.lof E[X] ι Q ⟨j₀, hj₀⟩ a)) = DirectSum.lof E[X] ι Q ⟨j₀, hj₀⟩ a
          rw [DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            DirectSum.toModule_lof]
          simp only [hj₀, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearEquiv.apply_symm_apply]
        | add x y hx hy =>
          rw [map_add, map_add, hx, hy]
      map_add' := map_add _
      map_smul' := map_smul _ }
  exact ⟨ι, inferInstance, p, fun j ↦ ⟨hq_irr j.1, hq_mon j.1⟩, e, fun j ↦ j.2,
    ⟨Φ₀.trans Ψ⟩⟩

private lemma finrank_ker_aeval_eq_sum_min {E : Type*} [Field E] [DecidableEq E] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) E) {ι : Type _} [Fintype ι] (p : ι → E[X])
    (hp : ∀ i, Irreducible (p i) ∧ (p i).Monic) (e : ι → ℕ)
    (Φ : Module.AEval' (Matrix.toLin' M) ≃ₗ[E[X]]
      ⨁ i : ι, E[X] ⧸ Ideal.span {p i ^ e i})
    {r : E[X]} (hr : Irreducible r) (hr_mon : r.Monic) (k : ℕ) :
    Module.finrank E (LinearMap.ker (Polynomial.aeval M (r ^ k)).mulVecLin) =
      r.natDegree * ∑ i ∈ Finset.univ.filter (fun i ↦ p i = r), min (e i) k := by
  classical
  let Q : ι → Type _ := fun i ↦ E[X] ⧸ Ideal.span {p i ^ e i}
  let D : (⨁ i : ι, Q i) ≃ₗ[E] (Π i : ι, Q i) := DirectSum.linearEquivFunOnFintype E ι Q
  let Θ : (Fin n → E) ≃ₗ[E] (Π i : ι, Q i) :=
    (Module.AEval'.of (Matrix.toLin' M)).trans ((Φ.restrictScalars E).trans D)
  have hΘ_aeval : ∀ (g : E[X]) (v : Fin n → E) (i : ι),
      Θ ((Polynomial.aeval M g).mulVecLin v) i = g • (Θ v i) := by
    intro g v i
    have hmul : (Polynomial.aeval M g).mulVecLin = Polynomial.aeval (Matrix.toLin' M) g := by
      change Matrix.toLinAlgEquiv' (Polynomial.aeval M g) =
        Polynomial.aeval (Matrix.toLinAlgEquiv' M) g
      exact (Polynomial.aeval_algHom_apply Matrix.toLinAlgEquiv' M g).symm
    have hof : Module.AEval'.of (Matrix.toLin' M) ((Polynomial.aeval M g).mulVecLin v) =
        g • Module.AEval'.of (Matrix.toLin' M) v := by
      rw [hmul, ← Module.AEval.of_aeval_smul]
      rfl
    change D (Φ (Module.AEval'.of (Matrix.toLin' M) ((Polynomial.aeval M g).mulVecLin v))) i =
      g • D (Φ (Module.AEval'.of (Matrix.toLin' M) v)) i
    rw [hof, map_smul]
    rfl
  let K : ι → Type _ := fun i ↦
    LinearMap.ker ((r ^ k : E[X]) • (LinearMap.id : Module.End E (Q i)))
  let eKer : LinearMap.ker (Polynomial.aeval M (r ^ k)).mulVecLin ≃ₗ[E] (Π i : ι, K i) :=
    { toFun := fun ⟨v, hv⟩ i ↦ ⟨Θ v i, by
        rw [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply,
          ← hΘ_aeval (r ^ k) v i, LinearMap.mem_ker.mp hv, map_zero, Pi.zero_apply]⟩
      invFun := fun w ↦ ⟨Θ.symm (fun i ↦ (w i).1), by
        rw [LinearMap.mem_ker]
        apply Θ.injective
        rw [map_zero]
        ext i
        rw [hΘ_aeval (r ^ k), Θ.apply_symm_apply]
        exact LinearMap.mem_ker.mp (w i).2⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (Θ.symm_apply_apply v)
      right_inv := fun w ↦ funext fun i ↦ Subtype.ext (congrFun (Θ.apply_symm_apply _) i)
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (congrFun (map_add Θ _ _) _)
      map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (congrFun (map_smul Θ _ _) _) }
  have hfin_pi : Module.Finite E (Π i : ι, K i) := Module.Finite.equiv eKer
  have hfin_i : ∀ i : ι, Module.Finite E (K i) := fun i ↦
    Module.Finite.of_surjective (LinearMap.proj i : (Π j : ι, K j) →ₗ[E] K i)
      (fun x ↦ ⟨fun j ↦ if h : j = i then h ▸ x else 0, by simp⟩)
  rw [eKer.finrank_eq, Module.finrank_pi_fintype]
  have hterm : ∀ i : ι, Module.finrank E (K i) =
      if p i = r then min (e i) k * r.natDegree else 0 := fun i ↦ by
    simpa [K, eq_comm] using
      finrank_torsionBy_pow_of_irreducible hr (hp i).1 hr_mon (hp i).2 (e i) k
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_mul,
    mul_comm _ r.natDegree]

/-- Field-extension conjugacy descent: for any field homomorphism $\iota : E \to K$, two matrices
$A, B \in M_n(E)$ are conjugate in $M_n(K)$ if and only if they are conjugate in $M_n(E)$. -/
theorem isConj_map_iff_of_field {E K : Type*} [Field E] [Field K] (ι : E →+* K)
    {n : ℕ} (A B : Matrix (Fin n) (Fin n) E) :
    IsConj (A.map ι) (B.map ι) ↔ IsConj A B := by
  classical
  refine ⟨fun hK ↦ ?_, fun hE ↦ (RingHom.mapMatrix ι).toMonoidHom.map_isConj hE⟩
  rw [isConj_iff_exists_aeval_linearEquiv]
  obtain ⟨ιA, hιA, pA, hpA, eA, heA, ⟨ΦA⟩⟩ := exists_directSum_monic_pos A
  obtain ⟨ιB, hιB, pB, hpB, eB, heB, ⟨ΦB⟩⟩ := exists_directSum_monic_pos B
  have hsum : ∀ (r : E[X]), Irreducible r → r.Monic → ∀ k : ℕ,
      ∑ i ∈ Finset.univ.filter (fun i ↦ pA i = r), min (eA i) k =
        ∑ j ∈ Finset.univ.filter (fun j ↦ pB j = r), min (eB j) k := by
    intro r hr hr_mon k
    have hker := finrank_ker_aeval_eq_of_isConj_map ι hK (r ^ k)
    rw [finrank_ker_aeval_eq_sum_min A pA hpA eA ΦA hr hr_mon k,
      finrank_ker_aeval_eq_sum_min B pB hpB eB ΦB hr hr_mon k] at hker
    have hdeg_pos : 0 < r.natDegree := by
      by_contra h0
      have hdeg0 : r.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      have hr0 : r ≠ 0 := hr.ne_zero
      have hC : r = C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hcoeff : r.coeff 0 ≠ 0 := by
        intro hc
        apply hr0
        rw [hC, hc, map_zero]
      exact hr.not_isUnit (hC ▸ isUnit_C.mpr hcoeff.isUnit)
    exact Nat.mul_left_cancel hdeg_pos hker
  have hge : ∀ (r : E[X]), Irreducible r → r.Monic → ∀ k : ℕ,
      (Finset.univ.filter (fun i ↦ pA i = r ∧ k + 1 ≤ eA i)).card =
        (Finset.univ.filter (fun j ↦ pB j = r ∧ k + 1 ≤ eB j)).card := by
    intro r hr hr_mon k
    have hstep : ∀ {α : Type _} [Fintype α] (p : α → E[X]) (e : α → ℕ),
        ∑ i ∈ Finset.univ.filter (fun i ↦ p i = r), min (e i) (k + 1) =
          (∑ i ∈ Finset.univ.filter (fun i ↦ p i = r), min (e i) k) +
            (Finset.univ.filter (fun i ↦ p i = r ∧ k + 1 ≤ e i)).card := by
      intro α _ p e
      have hsplit : ∀ i : α, min (e i) (k + 1) =
          min (e i) k + (if k + 1 ≤ e i then 1 else 0) := fun i ↦ by
        split_ifs <;> omega
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_filter]
      rfl
    have hk := hsum r hr hr_mon k
    have hk1 := hsum r hr hr_mon (k + 1)
    rw [hstep pA eA, hstep pB eB, hk] at hk1
    exact Nat.add_left_cancel hk1
  have hcard_eq : ∀ pair : E[X] × ℕ,
      (Finset.univ.filter (fun i : ιA ↦ (pA i, eA i) = pair)).card =
        (Finset.univ.filter (fun j : ιB ↦ (pB j, eB j) = pair)).card := by
    rintro ⟨r, m⟩
    simp only [Prod.mk.injEq]
    rcases eq_or_ne m 0 with rfl | hm0
    · have hA0 : Finset.univ.filter (fun i : ιA ↦ pA i = r ∧ eA i = 0) = ∅ := by
        ext i; simp [(heA i).ne']
      have hB0 : Finset.univ.filter (fun j : ιB ↦ pB j = r ∧ eB j = 0) = ∅ := by
        ext j; simp [(heB j).ne']
      rw [hA0, hB0]; rfl
    · by_cases hrm : Irreducible r ∧ r.Monic
      · have hsplit : ∀ {α : Type _} [Fintype α] (p : α → E[X]) (e : α → ℕ),
            (Finset.univ.filter (fun i ↦ p i = r ∧ m ≤ e i)).card =
              (Finset.univ.filter (fun i ↦ p i = r ∧ e i = m)).card +
                (Finset.univ.filter (fun i ↦ p i = r ∧ m + 1 ≤ e i)).card := by
          intro α _ p e
          have hdisj : Disjoint
              (Finset.univ.filter (fun i ↦ p i = r ∧ e i = m))
              (Finset.univ.filter (fun i ↦ p i = r ∧ m + 1 ≤ e i)) := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
            omega
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hpr : p i = r <;> simp [hpr]; omega
        have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
        have h1 := hge r hrm.1 hrm.2 (m - 1)
        rw [hm1] at h1
        have h2 := hge r hrm.1 hrm.2 m
        rw [hsplit pA eA, hsplit pB eB, h2] at h1
        exact Nat.add_right_cancel h1
      · have hA0 : Finset.univ.filter (fun i : ιA ↦ pA i = r ∧ eA i = m) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, _⟩
          exact hrm (hpA i)
        have hB0 : Finset.univ.filter (fun j : ιB ↦ pB j = r ∧ eB j = m) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, _⟩
          exact hrm (hpB j)
        rw [hA0, hB0]; rfl
  let fA : ιA → E[X] × ℕ := fun i ↦ (pA i, eA i)
  let fB : ιB → E[X] × ℕ := fun j ↦ (pB j, eB j)
  have hfiber_equiv : ∀ pair : E[X] × ℕ,
      Nonempty ({i : ιA // fA i = pair} ≃ {j : ιB // fB j = pair}) := fun pair ↦ by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hcard_eq pair
  let ePair : ∀ pair : E[X] × ℕ,
      {i : ιA // fA i = pair} ≃ {j : ιB // fB j = pair} :=
    fun pair ↦ Classical.choice (hfiber_equiv pair)
  let σ : ιA ≃ ιB :=
    (Equiv.sigmaFiberEquiv fA).symm.trans
      ((Equiv.sigmaCongrRight ePair).trans (Equiv.sigmaFiberEquiv fB))
  have hσ : ∀ i : ιA, pB (σ i) = pA i ∧ eB (σ i) = eA i := fun i ↦ by
    have hp_eq : fB (σ i) = fA i := by
      change fB (ePair (fA i) ⟨i, rfl⟩).1 = fA i
      exact (ePair (fA i) ⟨i, rfl⟩).2
    exact Prod.ext_iff.mp hp_eq
  let QA : ιA → Type _ := fun i ↦ E[X] ⧸ Ideal.span {pA i ^ eA i}
  let QB : ιB → Type _ := fun j ↦ E[X] ⧸ Ideal.span {pB j ^ eB j}
  let fQ : ∀ i : ιA, QA i ≃ₗ[E[X]] QB (σ i) := fun i ↦
    Submodule.quotEquivOfEq _ _ (by rw [(hσ i).1, (hσ i).2])
  let gQ : ∀ j : ιB, QB j ≃ₗ[E[X]] QA (σ.symm j) := fun j ↦
    Submodule.quotEquivOfEq _ _
      (by rw [← (hσ (σ.symm j)).1, ← (hσ (σ.symm j)).2, σ.apply_symm_apply])
  have hlofA : ∀ {i₁ i₂ : ιA} (h : i₁ = i₂) (r : E[X]),
      DirectSum.lof E[X] ιA QA i₁ (Submodule.Quotient.mk r) =
        DirectSum.lof E[X] ιA QA i₂ (Submodule.Quotient.mk r) := fun h r ↦ by
    subst h
    rfl
  have hlofB : ∀ {j₁ j₂ : ιB} (h : j₁ = j₂) (r : E[X]),
      DirectSum.lof E[X] ιB QB j₁ (Submodule.Quotient.mk r) =
        DirectSum.lof E[X] ιB QB j₂ (Submodule.Quotient.mk r) := fun h r ↦ by
    subst h
    rfl
  let ΦAB : (⨁ i : ιA, QA i) ≃ₗ[E[X]] (⨁ j : ιB, QB j) :=
    { toFun := DirectSum.toModule E[X] ιA _ fun i ↦
        (DirectSum.lof E[X] ιB QB (σ i)).comp (fQ i).toLinearMap
      invFun := DirectSum.toModule E[X] ιB _ fun j ↦
        (DirectSum.lof E[X] ιA QA (σ.symm j)).comp (gQ j).toLinearMap
      left_inv := fun x ↦ by
        induction x using DirectSum.induction_on with
        | zero => simp
        | of i a =>
          induction a using Submodule.Quotient.induction_on with
          | _ r =>
            change (DirectSum.toModule E[X] ιB _ _) ((DirectSum.toModule E[X] ιA _ _)
              (DirectSum.lof E[X] ιA QA i (Submodule.Quotient.mk r))) =
              DirectSum.lof E[X] ιA QA i (Submodule.Quotient.mk r)
            rw [DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              Submodule.quotEquivOfEq_mk, DirectSum.toModule_lof, LinearMap.comp_apply,
              LinearEquiv.coe_toLinearMap, Submodule.quotEquivOfEq_mk]
            exact hlofA (σ.symm_apply_apply i) r
        | add x y hx hy =>
          rw [map_add, map_add, hx, hy]
      right_inv := fun x ↦ by
        induction x using DirectSum.induction_on with
        | zero => simp
        | of j a =>
          induction a using Submodule.Quotient.induction_on with
          | _ r =>
            change (DirectSum.toModule E[X] ιA _ _) ((DirectSum.toModule E[X] ιB _ _)
              (DirectSum.lof E[X] ιB QB j (Submodule.Quotient.mk r))) =
              DirectSum.lof E[X] ιB QB j (Submodule.Quotient.mk r)
            rw [DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              Submodule.quotEquivOfEq_mk, DirectSum.toModule_lof, LinearMap.comp_apply,
              LinearEquiv.coe_toLinearMap, Submodule.quotEquivOfEq_mk]
            exact hlofB (σ.apply_symm_apply j) r
        | add x y hx hy =>
          rw [map_add, map_add, hx, hy]
      map_add' := map_add _
      map_smul' := map_smul _ }
  exact ⟨ΦA.trans (ΦAB.trans ΦB.symm)⟩

end FieldDescent

section StronglyRegularSemisimple

/-- A square matrix $M \in M_n(E)$ over a field $E$ is **strongly regular semisimple** if its
characteristic polynomial $\chi_M(X) \in E[X]$ is separable. -/
@[expose] def IsStronglyRegularSemisimple {E : Type*} [Field E] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) E) : Prop :=
  M.charpoly.Separable

/-- Definitional formula for `IsStronglyRegularSemisimple`. -/
theorem isStronglyRegularSemisimple_def {E : Type*} [Field E] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) E) :
    IsStronglyRegularSemisimple M = M.charpoly.Separable :=
  rfl

/-- Characterization of `IsStronglyRegularSemisimple`. -/
@[simp, grind =]
theorem isStronglyRegularSemisimple_iff {E : Type*} [Field E] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) E) :
    IsStronglyRegularSemisimple M ↔ M.charpoly.Separable :=
  Iff.rfl

/-- Conjugation preserves strong regular semisimplicity. -/
theorem isStronglyRegularSemisimple_conj {E : Type*} [Field E] {n : ℕ}
    (P : GL (Fin n) E) (M : Matrix (Fin n) (Fin n) E) :
    IsStronglyRegularSemisimple ((P : Matrix (Fin n) (Fin n) E) * M * (P⁻¹ : GL (Fin n) E).1) ↔
      IsStronglyRegularSemisimple M := by
  simp only [isStronglyRegularSemisimple_iff, Matrix.coe_units_inv, Matrix.charpoly_units_conj]

private lemma isConj_diagonal_of_roots_subset {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) K) (d : Fin n → K) (hd_inj : Function.Injective d)
    (hd_root : ∀ i : Fin n, M.charpoly.IsRoot (d i)) :
    IsConj M (Matrix.diagonal d) := by
  classical
  have hd_eig : ∀ i : Fin n, ∃ v : Fin n → K, Module.End.HasEigenvector M.toLin' (d i) v := by
    intro i
    have hspec : d i ∈ spectrum K M.toLin' := by
      rw [Matrix.spectrum_toLin', Matrix.mem_spectrum_iff_isRoot_charpoly]
      exact hd_root i
    exact (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hspec).exists_hasEigenvector
  choose v hv using hd_eig
  have hv_lin : LinearIndependent K v :=
    Module.End.eigenvectors_linearIndependent' M.toLin' d hd_inj v hv
  let b : Module.Basis (Fin n) K (Fin n → K) :=
    basisOfLinearIndependentOfCardEqFinrank hv_lin (by simp)
  have hb_apply : ∀ i : Fin n, b i = v i := fun i ↦ by simp [b]
  let Q : Matrix (Fin n) (Fin n) K := Matrix.of fun r c ↦ v c r
  have hQ_toLin : Q.toLin' = b.equivFun.symm.toLinearMap := by
    apply (Pi.basisFun K (Fin n)).ext
    intro i
    ext r
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Q, Matrix.of_apply,
      Pi.basisFun_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, LinearEquiv.coe_coe, Module.Basis.equivFun_symm_apply]
    rw [Finset.sum_eq_single i]
    · simp [hb_apply]
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hQ_unit : IsUnit Q := by
    have hu : IsUnit (Matrix.toLinAlgEquiv' (R := K) (n := Fin n) Q) := by
      change IsUnit Q.toLin'
      rw [hQ_toLin]
      exact isUnit_iff_exists.mpr ⟨b.equivFun.toLinearMap,
        LinearMap.ext fun x ↦ b.equivFun.symm_apply_apply x,
        LinearMap.ext fun x ↦ b.equivFun.apply_symm_apply x⟩
    simpa using (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).symm.toRingHom.isUnit_map hu
  let P : GL (Fin n) K := hQ_unit.unit⁻¹
  refine ⟨P, ?_⟩
  rw [SemiconjBy]
  have hMQ : M * Q = Q * Matrix.diagonal d := by
    ext r c
    have hmul : (M *ᵥ v c) r = (d c • v c) r := congrFun (hv c).apply_eq_smul r
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Q, Matrix.of_apply]
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm] using hmul
  have hP_inv : P⁻¹.1 = Q := by
    change (hQ_unit.unit : Matrix (Fin n) (Fin n) K) = Q
    exact hQ_unit.unit_spec
  have hPQ : P.1 * Q = 1 := by
    rw [← hP_inv]
    exact Units.mul_inv P
  have hQP : Q * P.1 = 1 := by
    rw [← hP_inv]
    exact Units.inv_mul P
  calc P.1 * M = P.1 * M * (Q * P.1) := by rw [hQP, Matrix.mul_one]
    _ = P.1 * (M * Q) * P.1 := by simp only [Matrix.mul_assoc]
    _ = P.1 * (Q * Matrix.diagonal d) * P.1 := by rw [hMQ]
    _ = (P.1 * Q) * Matrix.diagonal d * P.1 := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal d * P.1 := by rw [hPQ, Matrix.one_mul]

/-- **Characteristic-polynomial conjugacy criterion**: if $A \in M_n(E)$ is strongly regular
semisimple, then $A$ and $B \in M_n(E)$ are conjugate in $M_n(E)$ if and only if they have the
same characteristic polynomial. -/
theorem isConj_iff_charpoly_eq_of_isStronglyRegularSemisimple {E : Type*} [Field E] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) E} (hA : IsStronglyRegularSemisimple A) :
    IsConj A B ↔ A.charpoly = B.charpoly := by
  classical
  constructor
  · rintro ⟨P, hP⟩
    have hB : B = (P : Matrix (Fin n) (Fin n) E) * A * (P⁻¹ : GL (Fin n) E).1 := by
      rw [hP.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [hB, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  · intro hch
    rcases eq_or_ne n 0 with rfl | hn
    · rw [Subsingleton.elim A B]
    have : NeZero n := ⟨hn⟩
    rw [← isConj_map_iff_of_field (algebraMap E (AlgebraicClosure E)) A B]
    let K := AlgebraicClosure E
    let ι : E →+* K := algebraMap E K
    let A' : Matrix (Fin n) (Fin n) K := A.map ι
    let B' : Matrix (Fin n) (Fin n) K := B.map ι
    have hch' : A'.charpoly = B'.charpoly := by
      rw [Matrix.charpoly_map, Matrix.charpoly_map, hch]
    have hsepA : A'.charpoly.Separable := by
      rw [Matrix.charpoly_map]
      exact hA.map
    have hsplit : A'.charpoly.Splits := IsAlgClosed.splits A'.charpoly
    have hnodup : A'.charpoly.roots.Nodup := Polynomial.nodup_roots hsepA
    have hcard : A'.charpoly.roots.toFinset.card = n := by
      rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplit.natDegree_eq_card_roots,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    let e : Fin n ≃ A'.charpoly.roots.toFinset :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    let d : Fin n → K := fun i ↦ (e i).1
    have hd_inj : Function.Injective d := fun i j hij ↦ e.injective (Subtype.ext hij)
    have hd_rootA : ∀ i : Fin n, A'.charpoly.IsRoot (d i) := fun i ↦
      (Polynomial.mem_roots A'.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp (e i).2)
    have hd_rootB : ∀ i : Fin n, B'.charpoly.IsRoot (d i) := fun i ↦ by
      rw [← hch']
      exact hd_rootA i
    exact (isConj_diagonal_of_roots_subset A' d hd_inj hd_rootA).trans
      (isConj_diagonal_of_roots_subset B' d hd_inj hd_rootB).symm

/-- Non-vacuity and sharpness witness for rational conjugacy descent and strong regular
semisimplicity over $\mathbb{Q}$ and $\mathbb{C}$:
1. $A = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ and $B = \begin{pmatrix} 0 & 1 \\ -1 & 0
\end{pmatrix}$ have non-split separable characteristic polynomial $X^2 + 1 \in \mathbb{Q}[X]$,
are conjugate over $\mathbb{C}$, and descend to conjugacy over $\mathbb{Q}$.
2. The identity matrix $I_2$ and Jordan block $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$
have the same non-separable characteristic polynomial over $\mathbb{Q}$ yet fail to be
conjugate. -/
theorem fieldConjugacyDescent_witness :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; -1, 0]
    let J : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
    IsStronglyRegularSemisimple A ∧
      (∀ r : ℚ, ¬ (X ^ 2 + 1 : ℚ[X]).IsRoot r) ∧
      A.charpoly = X ^ 2 + 1 ∧ B.charpoly = X ^ 2 + 1 ∧
      IsConj (A.map (algebraMap ℚ ℂ)) (B.map (algebraMap ℚ ℂ)) ∧
      IsConj A B ∧
      ¬ IsStronglyRegularSemisimple (1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℚ).charpoly = J.charpoly ∧
      ¬ IsConj (1 : Matrix (Fin 2) (Fin 2) ℚ) J := by
  intro A B J
  have hcharA : A.charpoly = X ^ 2 + 1 := by
    rw [Matrix.charpoly_fin_two]
    simp [A]
  have hcharB : B.charpoly = X ^ 2 + 1 := by
    rw [Matrix.charpoly_fin_two]
    simp [B]
  have hsepA : IsStronglyRegularSemisimple A := by
    rw [isStronglyRegularSemisimple_iff, hcharA, Polynomial.separable_def]
    refine ⟨1, -C (1 / 2 : ℚ) * X, ?_⟩
    have hder : (X ^ 2 + 1 : ℚ[X]).derivative = 2 * X := by
      simp
      ring
    rw [hder]
    have h2 : (C (1 / 2 : ℚ) * (2 : ℚ[X])) = 1 := by
      rw [← map_ofNat C 2, ← C_mul]
      norm_num
    calc 1 * (X ^ 2 + 1 : ℚ[X]) + (-C (1 / 2 : ℚ) * X) * (2 * X)
        = X ^ 2 + 1 - (C (1 / 2 : ℚ) * 2) * X ^ 2 := by ring
      _ = 1 := by rw [h2]; ring
  have hno_root : ∀ r : ℚ, ¬ (X ^ 2 + 1 : ℚ[X]).IsRoot r := fun r hr ↦ by
    have hev : r ^ 2 + 1 = 0 := by simpa using hr
    nlinarith [sq_nonneg r]
  have hconjQ : IsConj A B :=
    (isConj_iff_charpoly_eq_of_isStronglyRegularSemisimple hsepA).mpr (hcharA.trans hcharB.symm)
  have hconjC : IsConj (A.map (algebraMap ℚ ℂ)) (B.map (algebraMap ℚ ℂ)) :=
    (isConj_map_iff_of_field (algebraMap ℚ ℂ) A B).mpr hconjQ
  have hchar1 : (1 : Matrix (Fin 2) (Fin 2) ℚ).charpoly = (X - 1) ^ 2 := by
    rw [Matrix.charpoly_fin_two]
    simp [map_ofNat]
    ring
  have hcharJ : J.charpoly = (X - 1) ^ 2 := by
    rw [Matrix.charpoly_fin_two]
    simp [J]
    ring
  have hnot_sep : ¬ IsStronglyRegularSemisimple (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    rw [isStronglyRegularSemisimple_iff, hchar1]
    intro hsep
    have hcop : IsCoprime ((X - 1 : ℚ[X]) ^ 2) ((X - 1 : ℚ[X]) ^ 2).derivative :=
      (Polynomial.separable_def _).mp hsep
    have hder : ((X - 1 : ℚ[X]) ^ 2).derivative = 2 * (X - 1) := by
      have hsq : (X - 1 : ℚ[X]) ^ 2 = X ^ 2 - 2 * X + 1 := by ring
      rw [hsq]
      simp
      ring
    rw [hder] at hcop
    obtain ⟨u, v, huv⟩ := hcop
    have hev := congrArg (Polynomial.eval (1 : ℚ)) huv
    simp at hev
  have hnot_conj : ¬ IsConj (1 : Matrix (Fin 2) (Fin 2) ℚ) J := by
    rintro ⟨P, hP⟩
    have hmul : (P : Matrix (Fin 2) (Fin 2) ℚ) = J * (P : Matrix (Fin 2) (Fin 2) ℚ) := by
      simpa using hP.eq
    have hJ1 : J = 1 := by
      calc J = J * ((P : Matrix (Fin 2) (Fin 2) ℚ) * (P⁻¹ : GL (Fin 2) ℚ).1) := by
            rw [Units.mul_inv, Matrix.mul_one]
        _ = (J * (P : Matrix (Fin 2) (Fin 2) ℚ)) * (P⁻¹ : GL (Fin 2) ℚ).1 := by
            rw [Matrix.mul_assoc]
        _ = (P : Matrix (Fin 2) (Fin 2) ℚ) * (P⁻¹ : GL (Fin 2) ℚ).1 := by rw [← hmul]
        _ = 1 := Units.mul_inv P
    have h01 := congrFun (congrFun hJ1 0) 1
    simp [J] at h01
  exact ⟨hsepA, hno_root, hcharA, hcharB, hconjC, hconjQ, hnot_sep,
    hchar1.trans hcharJ.symm, hnot_conj⟩

end StronglyRegularSemisimple

end UnitaryEndoscopy
