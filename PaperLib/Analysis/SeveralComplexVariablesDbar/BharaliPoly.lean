module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BivariatePolynomial
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Algebraic Structure and Linear Pullbacks of Bivariate Mixed Polynomials

Establishes the polynomial algebra utilities used in the Bharali–Stensønes bumping proof:

1. **Symmetrization and uniqueness**: `bivarToMvPoly`, `mvPolyToBivar`, `conjBivarPoly`,
   `symmetrizeBivarPoly`, and `eq_zero_of_mixedPolyEval_eq_zero` (linear independence of
   monomials in `BivarMixedPoly` via change of variables in `MvPolynomial (Fin 4) ℂ`).
2. **Linear coordinate pullbacks**: `linearPullbackBivar` acts algebraically on `BivarMixedPoly`,
   preserving pluriharmonic-freeness and total degree `2 * k`; `ℂ`-linear equivalences preserve
   `IsHarmonicOnComplexLine`, `IsBumpableHomogeneousPSH`, and
   `HasHomogeneousHolomorphicHarmonicCurve`.
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators ComplexConjugate ContDiff Topology

namespace Complex

/-! ### Section 1: Conversion to `MvPolynomial (Fin 4) ℂ`, symmetrization, and uniqueness -/

section BivarAlgebra

/-- Equivalence between `ℕ × ℕ × ℕ × ℕ` and `Fin 4 →₀ ℕ`. -/
noncomputable def tupleToDeg : ℕ × ℕ × ℕ × ℕ ≃ (Fin 4 →₀ ℕ) where
  toFun a :=
    Finsupp.single 0 a.1 + Finsupp.single 1 a.2.1 +
      Finsupp.single 2 a.2.2.1 + Finsupp.single 3 a.2.2.2
  invFun d := (d 0, d 1, d 2, d 3)
  left_inv := fun ⟨p, q, r, s⟩ ↦ by
    ext <;> simp
  right_inv d := by
    ext i
    fin_cases i <;> simp

@[simp] theorem tupleToDeg_apply_zero (a : ℕ × ℕ × ℕ × ℕ) : tupleToDeg a 0 = a.1 := by
  simp [tupleToDeg]

@[simp] theorem tupleToDeg_apply_one (a : ℕ × ℕ × ℕ × ℕ) : tupleToDeg a 1 = a.2.1 := by
  simp [tupleToDeg]

@[simp] theorem tupleToDeg_apply_two (a : ℕ × ℕ × ℕ × ℕ) : tupleToDeg a 2 = a.2.2.1 := by
  simp [tupleToDeg]

@[simp] theorem tupleToDeg_apply_three (a : ℕ × ℕ × ℕ × ℕ) : tupleToDeg a 3 = a.2.2.2 := by
  simp [tupleToDeg]

/-- Convert `BivarMixedPoly` into `MvPolynomial (Fin 4) ℂ` (`X 0 = z₀`, `X 1 = z̄₀`, `X 2 = z₁`,
`X 3 = z̄₁`). -/
noncomputable def bivarToMvPoly (P : BivarMixedPoly) : MvPolynomial (Fin 4) ℂ :=
  P.sum fun a c ↦ MvPolynomial.monomial (tupleToDeg a) c

/-- Convert `MvPolynomial (Fin 4) ℂ` back into `BivarMixedPoly`. -/
noncomputable def mvPolyToBivar (p : MvPolynomial (Fin 4) ℂ) : BivarMixedPoly :=
  p.support.sum fun d ↦ Finsupp.single (tupleToDeg.symm d) (p.coeff d)

theorem finsupp_finset_sum_apply {ι α β : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih]

theorem coeff_bivarToMvPoly (P : BivarMixedPoly) (d : Fin 4 →₀ ℕ) :
    (bivarToMvPoly P).coeff d = P (tupleToDeg.symm d) := by
  rw [bivarToMvPoly, Finsupp.sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases h : tupleToDeg.symm d ∈ P.support
  · rw [Finset.sum_eq_single (tupleToDeg.symm d)]
    · simp
    · intro b _ hne
      have hneq : tupleToDeg b ≠ d := fun heq ↦
        hne (tupleToDeg.injective (heq.trans (tupleToDeg.apply_symm_apply d).symm))
      simp [hneq]
    · intro hnot; exact absurd h hnot
  · have h0 : P (tupleToDeg.symm d) = 0 := Finsupp.notMem_support_iff.mp h
    rw [h0]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hneq : tupleToDeg b ≠ d := fun heq ↦ by
      have hbd : b = tupleToDeg.symm d :=
        tupleToDeg.injective (heq.trans (tupleToDeg.apply_symm_apply d).symm)
      exact h (hbd ▸ hb)
    simp [hneq]

theorem mvPolyToBivar_apply (p : MvPolynomial (Fin 4) ℂ) (a : ℕ × ℕ × ℕ × ℕ) :
    mvPolyToBivar p a = p.coeff (tupleToDeg a) := by
  rw [mvPolyToBivar, finsupp_finset_sum_apply]
  by_cases h : tupleToDeg a ∈ p.support
  · rw [Finset.sum_eq_single (tupleToDeg a)]
    · simp
    · intro d _ hne
      have hneq : tupleToDeg.symm d ≠ a := fun heq ↦
        hne ((tupleToDeg.apply_symm_apply d).symm.trans (congrArg tupleToDeg heq))
      exact Finsupp.single_eq_of_ne hneq.symm
    · intro hnot; exact absurd h hnot
  · have h0 : p.coeff (tupleToDeg a) = 0 :=
      MvPolynomial.notMem_support_iff.mp h
    rw [h0]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hneq : tupleToDeg.symm d ≠ a := fun heq ↦ by
      have hda : d = tupleToDeg a :=
        (tupleToDeg.apply_symm_apply d).symm.trans (congrArg tupleToDeg heq)
      exact h (hda ▸ hd)
    exact Finsupp.single_eq_of_ne hneq.symm

@[simp] theorem mvPolyToBivar_bivarToMvPoly (P : BivarMixedPoly) :
    mvPolyToBivar (bivarToMvPoly P) = P := by
  ext a
  rw [mvPolyToBivar_apply, coeff_bivarToMvPoly, tupleToDeg.symm_apply_apply]

@[simp] theorem bivarToMvPoly_mvPolyToBivar (p : MvPolynomial (Fin 4) ℂ) :
    bivarToMvPoly (mvPolyToBivar p) = p := by
  ext d
  rw [coeff_bivarToMvPoly, mvPolyToBivar_apply, tupleToDeg.apply_symm_apply]

/-- Evaluation of `bivarToMvPoly P` at `(z₀, z̄₀, z₁, z̄₁)` equals `mixedPolyEval P z`. -/
theorem eval_bivarToMvPoly (P : BivarMixedPoly) (z : EuclideanSpace ℂ (Fin 2)) :
    MvPolynomial.eval ![z.ofLp 0, conj (z.ofLp 0), z.ofLp 1, conj (z.ofLp 1)]
      (bivarToMvPoly P) = mixedPolyEval P z := by
  rw [bivarToMvPoly, mixedPolyEval_def, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [MvPolynomial.eval_monomial]
  have hprod : (tupleToDeg a).prod (fun i k ↦
      (![z.ofLp 0, conj (z.ofLp 0), z.ofLp 1, conj (z.ofLp 1)] i) ^ k) =
      z.ofLp 0 ^ a.1 * conj (z.ofLp 0) ^ a.2.1 *
        z.ofLp 1 ^ a.2.2.1 * conj (z.ofLp 1) ^ a.2.2.2 := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_four]
    simp [mul_assoc]
  rw [hprod]
  ring

theorem mixedPolyEval_mvPolyToBivar (p : MvPolynomial (Fin 4) ℂ)
    (z : EuclideanSpace ℂ (Fin 2)) :
    mixedPolyEval (mvPolyToBivar p) z =
      MvPolynomial.eval ![z.ofLp 0, conj (z.ofLp 0), z.ofLp 1, conj (z.ofLp 1)] p := by
  rw [← eval_bivarToMvPoly, bivarToMvPoly_mvPolyToBivar]

private lemma mvPoly_eq_zero_of_eval_ofReal {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (h : ∀ x : Fin n → ℝ, MvPolynomial.eval (fun i ↦ (x i : ℂ)) p = 0) : p = 0 := by
  induction n with
  | zero =>
    have h0 := h Fin.elim0
    have hp : p = MvPolynomial.C (MvPolynomial.eval Fin.elim0 p) := by
      ext d
      have hd : d = 0 := Subsingleton.elim d 0
      subst hd
      rw [MvPolynomial.coeff_C, ite_eq_left rfl, MvPolynomial.eval_eq']
      by_cases hs : (0 : Fin 0 →₀ ℕ) ∈ p.support
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; exact absurd (Subsingleton.elim b 0) hb
        · intro hns; exact absurd hs hns
      · have hzero : p.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp hs
        rw [hzero]
        exact (Finset.sum_eq_zero fun b hb ↦ by
          have : b = 0 := Subsingleton.elim b 0; subst this; exact absurd hb hs).symm
    rw [hp]
    have hfe : (fun i : Fin 0 ↦ ((Fin.elim0 i : ℝ) : ℂ)) = Fin.elim0 := funext fun i ↦ i.elim0
    rw [hfe] at h0
    rw [h0, map_zero]
  | succ n ih =>
    apply (MvPolynomial.finSuccEquiv ℂ n).injective
    rw [map_zero]
    set q : Polynomial (MvPolynomial (Fin n) ℂ) := MvPolynomial.finSuccEquiv ℂ n p
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    rw [Polynomial.coeff_zero]
    refine ih (q.coeff k) fun x ↦ ?_
    have hpoly : (q.map (MvPolynomial.eval (fun i ↦ (x i : ℂ))) : Polynomial ℂ) = 0 := by
      by_contra hne
      have hroot : ∀ r : ℝ,
          Polynomial.eval (r : ℂ) (q.map (MvPolynomial.eval (fun i ↦ (x i : ℂ)))) = 0 := by
        intro r
        have hev := h (Fin.cons (α := fun _ ↦ ℝ) r x)
        have hcons : (fun i : Fin (n + 1) ↦ ((Fin.cons (α := fun _ ↦ ℝ) r x i : ℝ) : ℂ)) =
            Fin.cons (α := fun _ ↦ ℂ) (r : ℂ) (fun i ↦ (x i : ℂ)) := by
          ext i; cases i using Fin.cases <;> simp
        rw [hcons] at hev
        have hfs := MvPolynomial.eval_eq_eval_mv_eval' (fun i ↦ (x i : ℂ)) (r : ℂ) p
        rw [← hfs]; exact hev
      have hinf : Set.Infinite {z : ℂ | Polynomial.IsRoot
          (q.map (MvPolynomial.eval (fun i ↦ (x i : ℂ)))) z} := by
        refine Set.Infinite.mono (s := Set.range (fun r : ℝ ↦ (r : ℂ))) ?_
          (Set.infinite_range_of_injective Complex.ofReal_injective)
        rintro _ ⟨r, rfl⟩
        exact hroot r
      have hfin : {z : ℂ | Polynomial.IsRoot
          (q.map (MvPolynomial.eval (fun i ↦ (x i : ℂ)))) z}.Finite := by
        have hsub : {z : ℂ | Polynomial.IsRoot
            (q.map (MvPolynomial.eval (fun i ↦ (x i : ℂ)))) z} ⊆
            ((q.map (MvPolynomial.eval (fun i ↦ (x i : ℂ)))).roots.toFinset : Set ℂ) := by
          intro z hz
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
          exact hz
        exact (Finset.finite_toSet _).subset hsub
      exact hinf hfin
    have hcoeff := congrArg (fun f : Polynomial ℂ ↦ f.coeff k) hpoly
    simpa [Polynomial.coeff_map] using hcoeff

/-- Linear independence of monomials in `BivarMixedPoly`: if `mixedPolyEval P z = 0` for every
`z ∈ ℂ²`, then `P = 0`. -/
theorem eq_zero_of_mixedPolyEval_eq_zero {P : BivarMixedPoly}
    (h : ∀ z : EuclideanSpace ℂ (Fin 2), mixedPolyEval P z = 0) : P = 0 := by
  let p : MvPolynomial (Fin 4) ℂ := bivarToMvPoly P
  let Φ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.aeval
      ![MvPolynomial.X 0 + MvPolynomial.C I * MvPolynomial.X 1,
        MvPolynomial.X 0 - MvPolynomial.C I * MvPolynomial.X 1,
        MvPolynomial.X 2 + MvPolynomial.C I * MvPolynomial.X 3,
        MvPolynomial.X 2 - MvPolynomial.C I * MvPolynomial.X 3]
  let Ψ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.aeval
      ![MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X 0 + MvPolynomial.X 1),
        MvPolynomial.C (-I / 2 : ℂ) * (MvPolynomial.X 0 - MvPolynomial.X 1),
        MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X 2 + MvPolynomial.X 3),
        MvPolynomial.C (-I / 2 : ℂ) * (MvPolynomial.X 2 - MvPolynomial.X 3)]
  have hcomp : Ψ.comp Φ = AlgHom.id ℂ (MvPolynomial (Fin 4) ℂ) := by
    have hCI : (MvPolynomial.C (σ := Fin 4) (I : ℂ)) * MvPolynomial.C (-I / 2 : ℂ) =
        MvPolynomial.C (1 / 2 : ℂ) := by
      rw [← map_mul]; congr 1
      calc (I : ℂ) * (-I / 2) = -(I ^ 2) / 2 := by ring
        _ = 1 / 2 := by rw [Complex.I_sq]; norm_num
    have hhalf : (MvPolynomial.C (σ := Fin 4) (1 / 2 : ℂ)) + MvPolynomial.C (1 / 2 : ℂ) = 1 := by
      rw [← map_add]; norm_num
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · dsimp only [Φ, Ψ, AlgHom.comp_apply, AlgHom.id_apply]
      simp only [MvPolynomial.aeval_X, Fin.mk_zero, Matrix.cons_val_zero, map_add, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.cons_val_one]
      rw [← mul_assoc, hCI]; linear_combination MvPolynomial.X 0 * hhalf
    · dsimp only [Φ, Ψ, AlgHom.comp_apply, AlgHom.id_apply]
      simp only [MvPolynomial.aeval_X, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, hCI]; linear_combination MvPolynomial.X 1 * hhalf
    · dsimp only [Φ, Ψ, AlgHom.comp_apply, AlgHom.id_apply]
      rw [MvPolynomial.aeval_X]
      change Ψ (MvPolynomial.X 2 + MvPolynomial.C I * MvPolynomial.X 3) = MvPolynomial.X 2
      simp only [Ψ, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      rw [← mul_assoc, hCI]; linear_combination MvPolynomial.X 2 * hhalf
    · dsimp only [Φ, Ψ, AlgHom.comp_apply, AlgHom.id_apply]
      rw [MvPolynomial.aeval_X]
      change Ψ (MvPolynomial.X 2 - MvPolynomial.C I * MvPolynomial.X 3) = MvPolynomial.X 3
      simp only [Ψ, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      rw [← mul_assoc, hCI]; linear_combination MvPolynomial.X 3 * hhalf
  have hΦ_zero : Φ p = 0 := by
    refine mvPoly_eq_zero_of_eval_ofReal (Φ p) fun x ↦ ?_
    let z : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![(x 0 : ℂ) + I * (x 1 : ℂ), (x 2 : ℂ) + I * (x 3 : ℂ)]
    have hev : MvPolynomial.eval (fun i ↦ (x i : ℂ)) (Φ p) =
        MvPolynomial.eval ![z.ofLp 0, conj (z.ofLp 0), z.ofLp 1, conj (z.ofLp 1)] p := by
      change (MvPolynomial.aeval (fun i ↦ (x i : ℂ))) (Φ p) =
        MvPolynomial.aeval ![z.ofLp 0, conj (z.ofLp 0), z.ofLp 1, conj (z.ofLp 1)] p
      rw [← AlgHom.comp_apply]
      congr 1
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;>
        simp [Φ, z, map_add, map_sub, map_mul, conj_ofReal, Complex.conj_I] <;> ring
    rw [hev, eval_bivarToMvPoly, h z]
  have hp0 : p = 0 := by
    have h1 := congrArg Ψ hΦ_zero
    rw [map_zero] at h1
    have h2 : Ψ (Φ p) = p := congrArg (fun f ↦ f p) hcomp
    exact h2.symm.trans h1
  rw [← mvPolyToBivar_bivarToMvPoly P]
  change mvPolyToBivar p = 0
  rw [hp0]
  ext a
  simp [mvPolyToBivar_apply]

/-- Swap holomorphic and antiholomorphic exponents `(p, q, r, s) ↦ (q, p, s, r)`. -/
def conjSwap (a : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (a.2.1, a.1, a.2.2.2, a.2.2.1)

theorem conjSwap_def (a : ℕ × ℕ × ℕ × ℕ) :
    conjSwap a = (a.2.1, a.1, a.2.2.2, a.2.2.1) := rfl

@[simp] theorem conjSwap_conjSwap (a : ℕ × ℕ × ℕ × ℕ) : conjSwap (conjSwap a) = a := by
  rcases a with ⟨p, q, r, s⟩; rfl

theorem conjSwap_involutive : Function.Involutive conjSwap := conjSwap_conjSwap

/-- Conjugate-reversed polynomial `Q*` whose evaluation is `conj (mixedPolyEval Q z)`. -/
noncomputable def conjBivarPoly (Q : BivarMixedPoly) : BivarMixedPoly :=
  Q.sum fun a c ↦ Finsupp.single (conjSwap a) (conj c)

theorem conjBivarPoly_apply (Q : BivarMixedPoly) (a : ℕ × ℕ × ℕ × ℕ) :
    conjBivarPoly Q a = conj (Q (conjSwap a)) := by
  rw [conjBivarPoly, Finsupp.sum, finsupp_finset_sum_apply]
  by_cases h : conjSwap a ∈ Q.support
  · rw [Finset.sum_eq_single (conjSwap a)]
    · simp
    · intro b _ hne
      have hneq : conjSwap b ≠ a := fun heq ↦
        hne ((conjSwap_conjSwap b).symm.trans (congrArg conjSwap heq))
      exact Finsupp.single_eq_of_ne hneq.symm
    · intro hnot; exact absurd h hnot
  · have h0 : Q (conjSwap a) = 0 := Finsupp.notMem_support_iff.mp h
    rw [h0, map_zero]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hneq : conjSwap b ≠ a := fun heq ↦ by
      have hba : b = conjSwap a :=
        (conjSwap_conjSwap b).symm.trans (congrArg conjSwap heq)
      exact h (hba ▸ hb)
    exact Finsupp.single_eq_of_ne hneq.symm

theorem mixedPolyEval_conjBivarPoly (Q : BivarMixedPoly) (z : EuclideanSpace ℂ (Fin 2)) :
    mixedPolyEval (conjBivarPoly Q) z = conj (mixedPolyEval Q z) := by
  have hlin : ∀ (s : Finset (ℕ × ℕ × ℕ × ℕ)) (f : (ℕ × ℕ × ℕ × ℕ) → BivarMixedPoly),
      mixedPolyEval (∑ a ∈ s, f a) z = ∑ a ∈ s, mixedPolyEval (f a) z := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, mixedPolyEval_add, ih]
  rw [conjBivarPoly, Finsupp.sum, hlin, mixedPolyEval_def, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mixedPolyEval_single, conjSwap]
  simp only [map_mul, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- Hermitian symmetrization `(1/2) • (Q + conjBivarPoly Q)` of a bivariate mixed polynomial. -/
noncomputable def symmetrizeBivarPoly (Q : BivarMixedPoly) : BivarMixedPoly :=
  ((1 / 2 : ℂ)) • (Q + conjBivarPoly Q)

theorem mixedPolyEval_symmetrize (Q : BivarMixedPoly) (z : EuclideanSpace ℂ (Fin 2)) :
    mixedPolyEval (symmetrizeBivarPoly Q) z = ((hermitianPart Q z : ℝ) : ℂ) := by
  rw [symmetrizeBivarPoly, mixedPolyEval_smul, mixedPolyEval_add, mixedPolyEval_conjBivarPoly,
    hermitianPart_apply, Complex.add_conj]
  push_cast; ring

theorem hermitianPart_symmetrize (Q : BivarMixedPoly) (z : EuclideanSpace ℂ (Fin 2)) :
    hermitianPart (symmetrizeBivarPoly Q) z = hermitianPart Q z := by
  rw [hermitianPart_apply, mixedPolyEval_symmetrize, Complex.ofReal_re]

theorem symmetrizeBivarPoly_apply (Q : BivarMixedPoly) (a : ℕ × ℕ × ℕ × ℕ) :
    symmetrizeBivarPoly Q a = (1 / 2 : ℂ) * (Q a + conj (Q (conjSwap a))) := by
  simp only [symmetrizeBivarPoly, Finsupp.smul_apply, Finsupp.add_apply, conjBivarPoly_apply,
    smul_eq_mul]

theorem symmetrizeBivarPoly_conj_symm (Q : BivarMixedPoly) (a : ℕ × ℕ × ℕ × ℕ) :
    symmetrizeBivarPoly Q (conjSwap a) = conj (symmetrizeBivarPoly Q a) := by
  rw [symmetrizeBivarPoly_apply, symmetrizeBivarPoly_apply, conjSwap_conjSwap]
  simp only [map_mul, map_div₀, map_one, map_ofNat, map_add, starRingEnd_self_apply]
  ring

theorem symmetrizeBivarPoly_support_deg {k : ℕ} {Q : BivarMixedPoly}
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k) :
    ∀ a ∈ (symmetrizeBivarPoly Q).support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k := by
  intro a ha
  rw [Finsupp.mem_support_iff, symmetrizeBivarPoly_apply] at ha
  have hne : Q a ≠ 0 ∨ Q (conjSwap a) ≠ 0 := by
    by_contra h
    push Not at h
    apply ha
    rw [h.1, h.2, map_zero, add_zero, mul_zero]
  rcases hne with h1 | h2
  · exact hQ_deg a (Finsupp.mem_support_iff.mpr h1)
  · have hd := hQ_deg (conjSwap a) (Finsupp.mem_support_iff.mpr h2)
    dsimp [conjSwap] at hd
    omega

theorem symmetrizeBivarPoly_isPluriharmonicFree {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q) :
    IsPluriharmonicFreeBivarPoly (symmetrizeBivarPoly Q) := by
  intro a ha
  rw [Finsupp.mem_support_iff, symmetrizeBivarPoly_apply] at ha
  have hne : Q a ≠ 0 ∨ Q (conjSwap a) ≠ 0 := by
    by_contra h
    push Not at h
    apply ha
    rw [h.1, h.2, map_zero, add_zero, mul_zero]
  rcases hne with h1 | h2
  · exact hQ_pf a (Finsupp.mem_support_iff.mpr h1)
  · have hpf := hQ_pf (conjSwap a) (Finsupp.mem_support_iff.mpr h2)
    dsimp [conjSwap] at hpf
    exact ⟨hpf.2, hpf.1⟩

/-- If `hermitianPart Q z = 0` for all `z`, then `symmetrizeBivarPoly Q = 0`. -/
theorem symmetrizeBivarPoly_eq_zero_of_hermitianPart_eq_zero {Q : BivarMixedPoly}
    (h : ∀ z : EuclideanSpace ℂ (Fin 2), hermitianPart Q z = 0) :
    symmetrizeBivarPoly Q = 0 :=
  eq_zero_of_mixedPolyEval_eq_zero fun z ↦ by
    rw [mixedPolyEval_symmetrize, h z, Complex.ofReal_zero]

/-- Real-homogeneity of `hermitianPart Q` of degree `2 * k` when all monomials have degree
`2 * k`. -/
theorem isRealHomogeneous_hermitianPart_even {k : ℕ} {Q : BivarMixedPoly}
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k) :
    IsRealHomogeneous 2 (2 * k : ℝ) (hermitianPart Q) := by
  intro t ht z
  rw [hermitianPart_apply, hermitianPart_apply, mixedPolyEval_def, mixedPolyEval_def,
    Finsupp.sum, Finsupp.sum]
  have hsm : ∑ a ∈ Q.support, Q a * (t • z).ofLp 0 ^ a.1 * conj ((t • z).ofLp 0) ^ a.2.1 *
      (t • z).ofLp 1 ^ a.2.2.1 * conj ((t • z).ofLp 1) ^ a.2.2.2 =
      ((t ^ (2 * k) : ℝ) : ℂ) * ∑ a ∈ Q.support, Q a * z.ofLp 0 ^ a.1 *
        conj (z.ofLp 0) ^ a.2.1 * z.ofLp 1 ^ a.2.2.1 * conj (z.ofLp 1) ^ a.2.2.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hdeg := hQ_deg a ha
    have h0 : (t • z).ofLp 0 = (t : ℂ) * z.ofLp 0 := by simp [Complex.real_smul]
    have h1 : (t • z).ofLp 1 = (t : ℂ) * z.ofLp 1 := by simp [Complex.real_smul]
    rw [h0, h1, map_mul, map_mul, conj_ofReal, mul_pow, mul_pow, mul_pow, mul_pow]
    have hexp : (t : ℂ) ^ a.1 * (t : ℂ) ^ a.2.1 * (t : ℂ) ^ a.2.2.1 * (t : ℂ) ^ a.2.2.2 =
        ((t ^ (2 * k) : ℝ) : ℂ) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← Complex.ofReal_pow, hdeg]
    calc Q a * ((t : ℂ) ^ a.1 * z.ofLp 0 ^ a.1) *
          ((t : ℂ) ^ a.2.1 * conj (z.ofLp 0) ^ a.2.1) *
          ((t : ℂ) ^ a.2.2.1 * z.ofLp 1 ^ a.2.2.1) *
          ((t : ℂ) ^ a.2.2.2 * conj (z.ofLp 1) ^ a.2.2.2)
        = ((t : ℂ) ^ a.1 * (t : ℂ) ^ a.2.1 * (t : ℂ) ^ a.2.2.1 * (t : ℂ) ^ a.2.2.2) *
            (Q a * z.ofLp 0 ^ a.1 * conj (z.ofLp 0) ^ a.2.1 *
              z.ofLp 1 ^ a.2.2.1 * conj (z.ofLp 1) ^ a.2.2.2) := by ring
      _ = _ := by rw [hexp]
  rw [hsm, Complex.re_ofReal_mul, show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_natCast]

end BivarAlgebra

/-! ### Section 2: Algebraic `ℂ`-linear pullbacks on `BivarMixedPoly` -/

section LinearPullback

/-- Algebra endomorphism of `MvPolynomial (Fin 4) ℂ` implementing the `ℂ`-linear substitution
`(z₀, z₁) ↦ (a₁ z₀ + a₂ z₁, b₁ z₀ + b₂ z₁)` and its complex conjugate on `(z̄₀, z̄₁)`. -/
noncomputable def pullbackHom (a₁ a₂ b₁ b₂ : ℂ) :
    MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.aeval
    ![MvPolynomial.C a₁ * MvPolynomial.X 0 + MvPolynomial.C a₂ * MvPolynomial.X 2,
      MvPolynomial.C (conj a₁) * MvPolynomial.X 1 +
        MvPolynomial.C (conj a₂) * MvPolynomial.X 3,
      MvPolynomial.C b₁ * MvPolynomial.X 0 + MvPolynomial.C b₂ * MvPolynomial.X 2,
      MvPolynomial.C (conj b₁) * MvPolynomial.X 1 +
        MvPolynomial.C (conj b₂) * MvPolynomial.X 3]

/-- Algebraic `ℂ`-linear pullback of `Q : BivarMixedPoly` under the map
`(z₀, z₁) ↦ (a₁ z₀ + a₂ z₁, b₁ z₀ + b₂ z₁)`. -/
noncomputable def linearPullbackBivar (a₁ a₂ b₁ b₂ : ℂ) (Q : BivarMixedPoly) : BivarMixedPoly :=
  mvPolyToBivar (pullbackHom a₁ a₂ b₁ b₂ (bivarToMvPoly Q))

theorem mixedPolyEval_linearPullbackBivar (a₁ a₂ b₁ b₂ : ℂ) (Q : BivarMixedPoly)
    (z : EuclideanSpace ℂ (Fin 2)) :
    mixedPolyEval (linearPullbackBivar a₁ a₂ b₁ b₂ Q) z =
      mixedPolyEval Q (WithLp.toLp 2 ![a₁ * z.ofLp 0 + a₂ * z.ofLp 1,
        b₁ * z.ofLp 0 + b₂ * z.ofLp 1]) := by
  rw [linearPullbackBivar, mixedPolyEval_mvPolyToBivar, ← eval_bivarToMvPoly]
  change (MvPolynomial.aeval ![z.ofLp 0, conj (z.ofLp 0), z.ofLp 1, conj (z.ofLp 1)]) _ =
    MvPolynomial.aeval _ (bivarToMvPoly Q)
  rw [← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
    simp [pullbackHom, map_add, map_mul]

theorem hermitianPart_linearPullbackBivar (a₁ a₂ b₁ b₂ : ℂ) (Q : BivarMixedPoly)
    (z : EuclideanSpace ℂ (Fin 2)) :
    hermitianPart (linearPullbackBivar a₁ a₂ b₁ b₂ Q) z =
      hermitianPart Q (WithLp.toLp 2 ![a₁ * z.ofLp 0 + a₂ * z.ofLp 1,
        b₁ * z.ofLp 0 + b₂ * z.ofLp 1]) := by
  simp only [hermitianPart_apply, mixedPolyEval_linearPullbackBivar]

private lemma linearPullback_biweight_mem {a₁ a₂ b₁ b₂ : ℂ} {p_deg q_deg : ℕ}
    (c : ℂ) (p q r s : ℕ) (hp : p + r = p_deg) (hq : q + s = q_deg)
    {d : Fin 4 →₀ ℕ}
    (hd : d ∈ (pullbackHom a₁ a₂ b₁ b₂
      (MvPolynomial.monomial (tupleToDeg (p, q, r, s)) c)).support) :
    d 0 + d 2 = p_deg ∧ d 1 + d 3 = q_deg := by
  let wH : Fin 4 → ℕ := ![1, 0, 1, 0]
  let wA : Fin 4 → ℕ := ![0, 1, 0, 1]
  have hX : ∀ (w : Fin 4 → ℕ) (i : Fin 4),
      MvPolynomial.IsWeightedHomogeneous w (MvPolynomial.X i : MvPolynomial (Fin 4) ℂ) (w i) :=
    fun w i ↦ MvPolynomial.isWeightedHomogeneous_X ℂ w i
  have hlinH0 : MvPolynomial.IsWeightedHomogeneous wH
      (MvPolynomial.C a₁ * MvPolynomial.X 0 + MvPolynomial.C a₂ * MvPolynomial.X 2) 1 := by
    have h0 := (MvPolynomial.isWeightedHomogeneous_C wH a₁).mul (hX wH 0)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C wH a₂).mul (hX wH 2)
    simpa [wH] using h0.add h2
  have hlinH1 : MvPolynomial.IsWeightedHomogeneous wH
      (MvPolynomial.C b₁ * MvPolynomial.X 0 + MvPolynomial.C b₂ * MvPolynomial.X 2) 1 := by
    have h0 := (MvPolynomial.isWeightedHomogeneous_C wH b₁).mul (hX wH 0)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C wH b₂).mul (hX wH 2)
    simpa [wH] using h0.add h2
  have hlinH0' : MvPolynomial.IsWeightedHomogeneous wH
      (MvPolynomial.C (conj a₁) * MvPolynomial.X 1 +
        MvPolynomial.C (conj a₂) * MvPolynomial.X 3) 0 := by
    have h1 := (MvPolynomial.isWeightedHomogeneous_C wH (conj a₁)).mul (hX wH 1)
    have h3 := (MvPolynomial.isWeightedHomogeneous_C wH (conj a₂)).mul (hX wH 3)
    simpa [wH] using h1.add h3
  have hlinH1' : MvPolynomial.IsWeightedHomogeneous wH
      (MvPolynomial.C (conj b₁) * MvPolynomial.X 1 +
        MvPolynomial.C (conj b₂) * MvPolynomial.X 3) 0 := by
    have h1 := (MvPolynomial.isWeightedHomogeneous_C wH (conj b₁)).mul (hX wH 1)
    have h3 := (MvPolynomial.isWeightedHomogeneous_C wH (conj b₂)).mul (hX wH 3)
    simpa [wH] using h1.add h3
  have hlinA0 : MvPolynomial.IsWeightedHomogeneous wA
      (MvPolynomial.C a₁ * MvPolynomial.X 0 + MvPolynomial.C a₂ * MvPolynomial.X 2) 0 := by
    have h0 := (MvPolynomial.isWeightedHomogeneous_C wA a₁).mul (hX wA 0)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C wA a₂).mul (hX wA 2)
    simpa [wA] using h0.add h2
  have hlinA1 : MvPolynomial.IsWeightedHomogeneous wA
      (MvPolynomial.C b₁ * MvPolynomial.X 0 + MvPolynomial.C b₂ * MvPolynomial.X 2) 0 := by
    have h0 := (MvPolynomial.isWeightedHomogeneous_C wA b₁).mul (hX wA 0)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C wA b₂).mul (hX wA 2)
    simpa [wA] using h0.add h2
  have hlinA0' : MvPolynomial.IsWeightedHomogeneous wA
      (MvPolynomial.C (conj a₁) * MvPolynomial.X 1 +
        MvPolynomial.C (conj a₂) * MvPolynomial.X 3) 1 := by
    have h1 := (MvPolynomial.isWeightedHomogeneous_C wA (conj a₁)).mul (hX wA 1)
    have h3 := (MvPolynomial.isWeightedHomogeneous_C wA (conj a₂)).mul (hX wA 3)
    simpa [wA] using h1.add h3
  have hlinA1' : MvPolynomial.IsWeightedHomogeneous wA
      (MvPolynomial.C (conj b₁) * MvPolynomial.X 1 +
        MvPolynomial.C (conj b₂) * MvPolynomial.X 3) 1 := by
    have h1 := (MvPolynomial.isWeightedHomogeneous_C wA (conj b₁)).mul (hX wA 1)
    have h3 := (MvPolynomial.isWeightedHomogeneous_C wA (conj b₂)).mul (hX wA 3)
    simpa [wA] using h1.add h3
  have heval : pullbackHom a₁ a₂ b₁ b₂ (MvPolynomial.monomial (tupleToDeg (p, q, r, s)) c) =
      MvPolynomial.C c *
        (MvPolynomial.C a₁ * MvPolynomial.X 0 + MvPolynomial.C a₂ * MvPolynomial.X 2) ^ p *
        (MvPolynomial.C (conj a₁) * MvPolynomial.X 1 +
          MvPolynomial.C (conj a₂) * MvPolynomial.X 3) ^ q *
        (MvPolynomial.C b₁ * MvPolynomial.X 0 + MvPolynomial.C b₂ * MvPolynomial.X 2) ^ r *
        (MvPolynomial.C (conj b₁) * MvPolynomial.X 1 +
          MvPolynomial.C (conj b₂) * MvPolynomial.X 3) ^ s := by
    rw [pullbackHom, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_four]
    simp [mul_assoc]
  have hwh : MvPolynomial.IsWeightedHomogeneous wH
      (pullbackHom a₁ a₂ b₁ b₂ (MvPolynomial.monomial (tupleToDeg (p, q, r, s)) c)) p_deg := by
    rw [heval]
    have h1 := ((MvPolynomial.isWeightedHomogeneous_C wH c).mul (hlinH0.pow p)).mul
      (hlinH0'.pow q)
    have h2 := (h1.mul (hlinH1.pow r)).mul (hlinH1'.pow s)
    simpa [hp, mul_zero, add_zero, zero_add] using h2
  have hwa : MvPolynomial.IsWeightedHomogeneous wA
      (pullbackHom a₁ a₂ b₁ b₂ (MvPolynomial.monomial (tupleToDeg (p, q, r, s)) c)) q_deg := by
    rw [heval]
    have h1 := ((MvPolynomial.isWeightedHomogeneous_C wA c).mul (hlinA0.pow p)).mul
      (hlinA0'.pow q)
    have h2 := (h1.mul (hlinA1.pow r)).mul (hlinA1'.pow s)
    simpa [hq, mul_zero, add_zero, zero_add] using h2
  have hcoeff_ne :
      (pullbackHom a₁ a₂ b₁ b₂ (MvPolynomial.monomial (tupleToDeg (p, q, r, s)) c)).coeff d ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hd
  have hw1 := hwh hcoeff_ne
  have hw2 := hwa hcoeff_ne
  rw [Finsupp.weight_apply, Finsupp.sum_fintype d (fun i c ↦ c • wH i) (fun _ ↦ zero_smul _ _),
    Fin.sum_univ_four] at hw1
  rw [Finsupp.weight_apply, Finsupp.sum_fintype d (fun i c ↦ c • wA i) (fun _ ↦ zero_smul _ _),
    Fin.sum_univ_four] at hw2
  simp only [wH, wA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add] at hw1 hw2
  exact ⟨hw1, hw2⟩

theorem linearPullbackBivar_mem_support (a₁ a₂ b₁ b₂ : ℂ) {Q : BivarMixedPoly}
    {a : ℕ × ℕ × ℕ × ℕ} (ha : a ∈ (linearPullbackBivar a₁ a₂ b₁ b₂ Q).support) :
    ∃ b ∈ Q.support,
      a.1 + a.2.2.1 = b.1 + b.2.2.1 ∧ a.2.1 + a.2.2.2 = b.2.1 + b.2.2.2 := by
  have hcoeff : (pullbackHom a₁ a₂ b₁ b₂ (bivarToMvPoly Q)).coeff (tupleToDeg a) ≠ 0 := by
    rw [Finsupp.mem_support_iff, linearPullbackBivar, mvPolyToBivar_apply] at ha
    exact ha
  rw [bivarToMvPoly, Finsupp.sum, map_sum, MvPolynomial.coeff_sum] at hcoeff
  obtain ⟨b, hbQ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  have hmem : tupleToDeg a ∈
      (pullbackHom a₁ a₂ b₁ b₂ (MvPolynomial.monomial (tupleToDeg b) (Q b))).support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hbw := linearPullback_biweight_mem (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
    (Q b) b.1 b.2.1 b.2.2.1 b.2.2.2 rfl rfl hmem
  refine ⟨b, hbQ, ?_, ?_⟩
  · simpa using hbw.1
  · simpa using hbw.2

theorem linearPullbackBivar_isPluriharmonicFree (a₁ a₂ b₁ b₂ : ℂ) {Q : BivarMixedPoly}
    (hQ : IsPluriharmonicFreeBivarPoly Q) :
    IsPluriharmonicFreeBivarPoly (linearPullbackBivar a₁ a₂ b₁ b₂ Q) := by
  intro a ha
  obtain ⟨b, hb, h1, h2⟩ := linearPullbackBivar_mem_support a₁ a₂ b₁ b₂ ha
  rw [h1, h2]
  exact hQ b hb

theorem linearPullbackBivar_deg {k : ℕ} (a₁ a₂ b₁ b₂ : ℂ) {Q : BivarMixedPoly}
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k) :
    ∀ a ∈ (linearPullbackBivar a₁ a₂ b₁ b₂ Q).support,
      a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k := by
  intro a ha
  obtain ⟨b, hb, h1, h2⟩ := linearPullbackBivar_mem_support a₁ a₂ b₁ b₂ ha
  have hd := hQ_deg b hb
  omega

/-- Linear equivalence invariance of `IsHarmonicOnComplexLine`. -/
theorem isHarmonicOnComplexLine_comp_equiv {m : ℕ}
    (L : EuclideanSpace ℂ (Fin m) ≃L[ℂ] EuclideanSpace ℂ (Fin m))
    {H : EuclideanSpace ℂ (Fin m) → ℝ} {v : EuclideanSpace ℂ (Fin m)} :
    IsHarmonicOnComplexLine m (H ∘ L) v ↔ IsHarmonicOnComplexLine m H (L v) := by
  constructor
  · rintro ⟨hv, h1, h2⟩
    exact ⟨fun h0 ↦ hv (L.injective (h0.trans (map_zero L).symm)),
      h1.congr fun ζ _ ↦ by simp [map_smul], h2.congr fun ζ _ ↦ by simp [map_smul]⟩
  · rintro ⟨hv, h1, h2⟩
    exact ⟨fun h0 ↦ hv (by rw [h0, map_zero]),
      h1.congr fun ζ _ ↦ by simp [map_smul], h2.congr fun ζ _ ↦ by simp [map_smul]⟩

/-- Linear equivalence invariance of `IsBumpableHomogeneousPSH`. -/
theorem isBumpableHomogeneousPSH_comp_equiv {m k : ℕ}
    (L : EuclideanSpace ℂ (Fin m) ≃L[ℂ] EuclideanSpace ℂ (Fin m))
    {H : EuclideanSpace ℂ (Fin m) → ℝ} :
    IsBumpableHomogeneousPSH m k (H ∘ L) → IsBumpableHomogeneousPSH m k H := by
  rintro ⟨G, ε, hε, hG_cont, hG_sm, hG_hom, hG_psh, hle, hlt⟩
  let G' : EuclideanSpace ℂ (Fin m) → ℝ := G ∘ L.symm
  refine ⟨G', ε, hε, hG_cont.comp L.symm.continuous, ?_, ?_, ?_, ?_, ?_⟩
  · have hsub : MapsTo L.symm {z | z ≠ 0 ∧ ¬ IsHarmonicOnComplexLine m H z}
        {z | z ≠ 0 ∧ ¬ IsHarmonicOnComplexLine m (H ∘ L) z} := by
      intro z hz
      refine ⟨fun h0 ↦ hz.1 (L.symm.injective (h0.trans (map_zero L.symm).symm)), fun hharm ↦ ?_⟩
      exact hz.2 (by simpa using (isHarmonicOnComplexLine_comp_equiv L).mp hharm)
    exact hG_sm.comp (L.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn hsub
  · intro t ht z
    dsimp only [G', Function.comp_apply]
    have hsm : L.symm (t • z) = t • L.symm z := by
      rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
    rw [hsm, hG_hom t ht]
  · exact (hG_psh.comp_continuousLinearMap L.symm.toContinuousLinearMap).mono (subset_univ _)
  · intro z
    simpa [G'] using hle (L.symm z)
  · intro z hz hnh
    have h1 : L.symm z ≠ 0 := fun h0 ↦ hz (L.symm.injective (h0.trans (map_zero L.symm).symm))
    have h2 : ¬ IsHarmonicOnComplexLine m (H ∘ L) (L.symm z) := fun hharm ↦
      hnh (by simpa using (isHarmonicOnComplexLine_comp_equiv L).mp hharm)
    simpa [G'] using hlt (L.symm z) h1 h2

/-- Linear equivalence invariance of `HasHomogeneousHolomorphicHarmonicCurve`. -/
theorem hasHomogeneousHolomorphicHarmonicCurve_comp_equiv
    (L : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2))
    {H : EuclideanSpace ℂ (Fin 2) → ℝ} :
    HasHomogeneousHolomorphicHarmonicCurve (H ∘ L) →
      HasHomogeneousHolomorphicHarmonicCurve H := by
  rintro ⟨d, g, U, ψ, hd, hg_diff, hg_hom, hU, hψ_an, ⟨w₀, hw₀, hderiv⟩, hg_one, hharm⟩
  refine ⟨d, g ∘ L.symm, U, L ∘ ψ, hd,
    hg_diff.comp L.symm.differentiable,
    fun ζ zw ↦ by simp [Function.comp_apply, map_smul, hg_hom], hU,
    fun w hw ↦ (L.toContinuousLinearMap.analyticAt _).comp (hψ_an w hw),
    ⟨w₀, hw₀, ?_⟩, fun w hw ↦ by simp [Function.comp_apply, hg_one w hw], ?_⟩
  · have hd' := (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt w₀
      (hψ_an w₀ hw₀).differentiableAt.hasDerivAt).deriv
    change deriv (L.toContinuousLinearMap ∘ ψ) w₀ ≠ 0
    rw [hd']
    intro h0
    exact hderiv (L.injective (h0.trans (map_zero L).symm))
  · simpa [Function.comp_assoc] using hharm

/-- For any nonzero vector `v₀ ∈ ℂ²`, there exists a `ℂ`-linear equivalence `L` with
`L (1, 0) = v₀` (and explicit matrix entries `a₁, a₂, b₁, b₂`). -/
theorem exists_equiv_single_zero (v₀ : EuclideanSpace ℂ (Fin 2)) (hv₀ : v₀ ≠ 0) :
    ∃ (a₁ a₂ b₁ b₂ : ℂ) (L : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2)),
      (∀ z, L z = WithLp.toLp 2 ![a₁ * z.ofLp 0 + a₂ * z.ofLp 1,
        b₁ * z.ofLp 0 + b₂ * z.ofLp 1]) ∧
      L (EuclideanSpace.single 0 1) = v₀ := by
  let a₁ : ℂ := v₀.ofLp 0
  let b₁ : ℂ := v₀.ofLp 1
  let a₂ : ℂ := -conj b₁
  let b₂ : ℂ := conj a₁
  have hdet : a₁ * b₂ - a₂ * b₁ = ((‖v₀‖ ^ 2 : ℝ) : ℂ) := by
    have hsq := EuclideanSpace.norm_sq_eq v₀
    rw [Fin.sum_univ_two] at hsq
    calc a₁ * b₂ - a₂ * b₁ = a₁ * conj a₁ + b₁ * conj b₁ := by
          dsimp only [a₂, b₂]; ring
      _ = ((‖v₀.ofLp 0‖ ^ 2 : ℝ) : ℂ) + ((‖v₀.ofLp 1‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.normSq_eq_norm_sq]
      _ = ((‖v₀‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_add, ← hsq]
  have hdet_ne : a₁ * b₂ - a₂ * b₁ ≠ 0 := by
    rw [hdet]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₀))
  set Δ : ℂ := a₁ * b₂ - a₂ * b₁
  let L : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z ↦ WithLp.toLp 2 ![a₁ * z.ofLp 0 + a₂ * z.ofLp 1,
        b₁ * z.ofLp 0 + b₂ * z.ofLp 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring
      invFun := fun z ↦ WithLp.toLp 2 ![Δ⁻¹ * (b₂ * z.ofLp 0 - a₂ * z.ofLp 1),
        Δ⁻¹ * (-b₁ * z.ofLp 0 + a₁ * z.ofLp 1)]
      left_inv := fun z ↦ by
        ext i; fin_cases i <;> simp <;> field_simp [hdet_ne] <;> dsimp [Δ] <;> ring
      right_inv := fun z ↦ by
        ext i; fin_cases i <;> simp <;> field_simp [hdet_ne] <;> dsimp [Δ] <;> ring
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop) }
  refine ⟨a₁, a₂, b₁, b₂, L, fun _ ↦ rfl, ?_⟩
  ext i; fin_cases i <;> simp [L, a₁, b₁]

end LinearPullback

end Complex
