module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinSato.Smooth

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Normal-Ordered Two-Variable Differential Operators and Functional-Equation Reduction

This module builds reusable characteristic-zero differential-operator infrastructure on
`MvPolynomial (Fin 2) K` for proving explicit Bernstein–Sato polynomial formulas under standard
Lean axioms:

1. **Normal-ordered monomial differential operators**: every element of
   `DifferentialOperator.derivationMulSubalgebra K (MvPolynomial (Fin 2) K)` is a `K`-linear
   combination of normal-ordered operators `x^p y^q ∂_x^r ∂_y^t`, whose action on monomials
   `x^m y^n` is expressed unconditionally by falling factorials `Nat.descFactorial`.
2. **Two-variable polynomial vanishing and denominator clearing**: if `F : MvPolynomial (Fin 2) K`
   vanishes on `[N, ∞) × [N, ∞)` over a characteristic-zero field `K`, then `F = 0`. Together with
   falling-factorial polynomials `descFactorialPoly` and shifted-factorial denominator-clearing
   polynomials `shiftedFactorialPoly`, this yields a general lower-bound engine for Bernstein–Sato
   ideals of two-variable polynomials.
3. **Functional-equation membership (`InBS`)**: algebraic closure properties, Tjurina-ideal base
   cases, first-order logarithmic derivation reduction, and a general second-order divergence
   identity for constructing upper-bound witnesses in `bernsteinSatoIdeal`.

## Main definitions

- `PaperLib.DifferentialOperator.pderivSubalg`: partial derivative as an element of
  `DifferentialOperator.derivationMulSubalgebra`.
- `PaperLib.DifferentialOperator.monomialDiffOp`: normal-ordered monomial differential operator
  `x^p y^q ∂_x^r ∂_y^t`.
- `PaperLib.DifferentialOperator.descFactorialPoly`: falling-factorial polynomial `∏ (L - m)`.
- `PaperLib.DifferentialOperator.shiftedFactorialPoly`: shifted-factorial denominator-clearing
  polynomial.
- `PaperLib.DifferentialOperator.InBS`: functional-equation membership predicate for
  `bernsteinSatoIdeal`.

## Main results

- `PaperLib.DifferentialOperator.mem_span_monomialDiffOp`,
  `PaperLib.DifferentialOperator.exists_finset_monomialDiffOp_poly`,
  `PaperLib.DifferentialOperator.monomialDiffOp_apply_X_pow_mul_X_pow`,
  `PaperLib.DifferentialOperator.coeff_monomialDiffOp_X_pow_mul_X_pow`
- `PaperLib.DifferentialOperator.mvPolynomial_fin2_eq_zero_of_eval_ge`,
  `PaperLib.DifferentialOperator.factorial_mul_eval_shiftedFactorialPoly`,
  `PaperLib.DifferentialOperator.prod_X_add_C_dvd_of_eval_neg_eq_zero`
- `PaperLib.DifferentialOperator.inBS_one_iff`,
  `PaperLib.DifferentialOperator.inBS_self`, `PaperLib.DifferentialOperator.inBS_pderiv`,
  `PaperLib.DifferentialOperator.InBS.of_log_step`,
  `PaperLib.DifferentialOperator.second_order_divergence_pow`

## References

- T. Yano, *On the theory of $b$-functions*, Publ. Res. Inst. Math. Sci. **14** (1978), no. 1,
  111–202, DOI: 10.2977/prims/1195189282.
- M. Kashiwara, *$D$-Modules and Microlocal Calculus*, Transl. Math. Monogr. **217**, Amer. Math.
  Soc., Providence, RI, 2003, ISBN 978-0-8218-2766-6.
-/

public section

open scoped Polynomial
open DifferentialOperator

namespace PaperLib.DifferentialOperator

/-! ### 1. Normal-ordered monomial differential operators on `MvPolynomial (Fin 2) K` -/

section MonomialDiffOp

/-- The partial derivative `MvPolynomial.pderiv i` viewed as an element of
`derivationMulSubalgebra K (MvPolynomial (Fin 2) K)`. -/
noncomputable def pderivSubalg (K : Type*) [CommRing K] (i : Fin 2) :
    derivationMulSubalgebra K (MvPolynomial (Fin 2) K) :=
  ⟨(MvPolynomial.pderiv (R := K) i : Module.End K (MvPolynomial (Fin 2) K)),
    derivation_mem_derivationMulSubalgebra (MvPolynomial.pderiv (R := K) i)⟩

/-- Definitional unfolding of `DifferentialOperator.pderivSubalg`. -/
theorem pderivSubalg_def (K : Type*) [CommRing K] (i : Fin 2) :
    pderivSubalg K i =
      ⟨(MvPolynomial.pderiv (R := K) i : Module.End K (MvPolynomial (Fin 2) K)),
        derivation_mem_derivationMulSubalgebra (MvPolynomial.pderiv (R := K) i)⟩ := by
  rfl

/-- Application of `pderivSubalg K i` on a polynomial. -/
@[simp, grind =]
theorem pderivSubalg_apply {K : Type*} [CommRing K] (i : Fin 2) (f : MvPolynomial (Fin 2) K) :
    (pderivSubalg K i : Module.End K (MvPolynomial (Fin 2) K)) f = MvPolynomial.pderiv i f := by
  rfl

/-- The normal-ordered monomial differential operator `x^p y^q ∂_x^r ∂_y^t` in
`derivationMulSubalgebra K (MvPolynomial (Fin 2) K)`. -/
noncomputable def monomialDiffOp (K : Type*) [CommRing K] (p q r t : ℕ) :
    derivationMulSubalgebra K (MvPolynomial (Fin 2) K) :=
  lsmulAlgHom K (MvPolynomial (Fin 2) K) (MvPolynomial.X 0 ^ p * MvPolynomial.X 1 ^ q) *
    pderivSubalg K 0 ^ r * pderivSubalg K 1 ^ t

/-- Definitional unfolding of `DifferentialOperator.monomialDiffOp`. -/
theorem monomialDiffOp_def (K : Type*) [CommRing K] (p q r t : ℕ) :
    monomialDiffOp K p q r t =
      lsmulAlgHom K (MvPolynomial (Fin 2) K) (MvPolynomial.X 0 ^ p * MvPolynomial.X 1 ^ q) *
        pderivSubalg K 0 ^ r * pderivSubalg K 1 ^ t := by
  rfl

private lemma pderivSubalg_comm (K : Type*) [CommRing K] :
    Commute (pderivSubalg K 1) (pderivSubalg K 0) := by
  refine Subtype.ext <| LinearMap.ext fun f ↦ ?_
  change MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 f) =
    MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f)
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g ihf ihg => simp [ihf, ihg]
  | mul_X f i ih =>
    simp only [Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X, map_add, ih]
    fin_cases i <;> simp <;> ring

private lemma pderivSubalg_one_mul_zero_pow (K : Type*) [CommRing K] (r : ℕ) :
    pderivSubalg K 1 * pderivSubalg K 0 ^ r = pderivSubalg K 0 ^ r * pderivSubalg K 1 :=
  (pderivSubalg_comm K).pow_right r

variable {K : Type*} [CommRing K]

private lemma lsmul_mul_monomialDiffOp_X0 (p q r t : ℕ) :
    lsmulAlgHom K (MvPolynomial (Fin 2) K) (MvPolynomial.X 0) * monomialDiffOp K p q r t =
      monomialDiffOp K (p + 1) q r t := by
  simp only [monomialDiffOp_def, ← mul_assoc, ← map_mul, pow_succ']

private lemma lsmul_mul_monomialDiffOp_X1 (p q r t : ℕ) :
    lsmulAlgHom K (MvPolynomial (Fin 2) K) (MvPolynomial.X 1) * monomialDiffOp K p q r t =
      monomialDiffOp K p (q + 1) r t := by
  simp only [monomialDiffOp_def, ← mul_assoc, ← map_mul, pow_succ']
  congr 3; ring

private lemma pderivSubalg_zero_mul_monomialDiffOp (p q r t : ℕ) :
    pderivSubalg K 0 * monomialDiffOp K p q r t =
      (p : K) • monomialDiffOp K (p - 1) q r t + monomialDiffOp K p q (r + 1) t := by
  refine Subtype.ext <| LinearMap.ext fun f ↦ ?_
  simp only [monomialDiffOp_def, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_mul,
    LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, lsmulAlgHom_apply_apply,
    pderivSubalg_apply]
  set g : MvPolynomial (Fin 2) K :=
    ((pderivSubalg K 0 ^ r : derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) :
      Module.End K _)
      (((pderivSubalg K 1 ^ t : derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) :
        Module.End K _) f)
  have hstep : ((pderivSubalg K 0 ^ (r + 1) : derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) :
      Module.End K _)
        (((pderivSubalg K 1 ^ t : derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) :
          Module.End K _) f) = MvPolynomial.pderiv 0 g := by
    rw [pow_succ', Subalgebra.coe_mul, mul_apply_eq_comp, pderivSubalg_apply]
  rw [hstep, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, Derivation.leibniz_pow, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  simp only [mul_one, mul_zero, smul_eq_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    map_natCast, eq_natCast]
  rcases p with _ | p
  · simp
  · simp only [Nat.add_sub_cancel]
    ring

private lemma pderivSubalg_one_mul_monomialDiffOp (p q r t : ℕ) :
    pderivSubalg K 1 * monomialDiffOp K p q r t =
      (q : K) • monomialDiffOp K p (q - 1) r t + monomialDiffOp K p q r (t + 1) := by
  refine Subtype.ext <| LinearMap.ext fun f ↦ ?_
  simp only [monomialDiffOp_def, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_mul,
    LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, lsmulAlgHom_apply_apply,
    pderivSubalg_apply]
  set g : MvPolynomial (Fin 2) K :=
    ((pderivSubalg K 0 ^ r : derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) :
      Module.End K _)
      (((pderivSubalg K 1 ^ t : derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) :
        Module.End K _) f)
  have hstep : ((pderivSubalg K 0 ^ r : derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) :
      Module.End K _)
        (((pderivSubalg K 1 ^ (t + 1) : derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) :
          Module.End K _) f) = MvPolynomial.pderiv 1 g := by
    have hcomm : pderivSubalg K 0 ^ r * pderivSubalg K 1 ^ (t + 1) =
        pderivSubalg K 1 * (pderivSubalg K 0 ^ r * pderivSubalg K 1 ^ t) := by
      rw [pow_succ', ← mul_assoc, ← pderivSubalg_one_mul_zero_pow, mul_assoc]
    have hEq := congrArg (fun T : derivationMulSubalgebra K (MvPolynomial (Fin 2) K) ↦
      (T : Module.End K _) f) hcomm
    simpa only [Subalgebra.coe_mul, mul_apply_eq_comp, pderivSubalg_apply, g] using hEq
  rw [hstep, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, Derivation.leibniz_pow, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  simp only [mul_one, mul_zero, smul_eq_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    map_natCast, eq_natCast]
  rcases q with _ | q
  · simp
  · simp only [Nat.add_sub_cancel]
    ring

private lemma derivation_fin2_eq
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    (D : Module.End K (MvPolynomial (Fin 2) K)) =
      Algebra.lsmul K K (MvPolynomial (Fin 2) K) (D (MvPolynomial.X 0)) *
        (MvPolynomial.pderiv (R := K) (0 : Fin 2) : Module.End K (MvPolynomial (Fin 2) K)) +
      Algebra.lsmul K K (MvPolynomial (Fin 2) K) (D (MvPolynomial.X 1)) *
        (MvPolynomial.pderiv (R := K) (1 : Fin 2) : Module.End K (MvPolynomial (Fin 2) K)) := by
  refine LinearMap.ext fun f ↦ ?_
  induction f using MvPolynomial.induction_on with
  | C c =>
    change D (algebraMap K _ c) = _
    simp
  | add f g ihf ihg =>
    simp only [map_add, ihf, ihg]
  | mul_X f i ih =>
    simp only [LinearMap.add_apply, mul_apply_eq_comp, Algebra.lsmul_apply, Derivation.coeFn_coe,
      Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X] at ih ⊢
    rw [ih]
    fin_cases i <;> simp <;> ring

/-- **Normal-ordered spanning theorem**: every operator in
`derivationMulSubalgebra K (MvPolynomial (Fin 2) K)` lies in the `K`-linear span of the
normal-ordered monomial differential operators `monomialDiffOp K p q r t`. -/
theorem mem_span_monomialDiffOp (T : derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) :
    T ∈ Submodule.span K
      (Set.range fun γ : ℕ × ℕ × ℕ × ℕ ↦ monomialDiffOp K γ.1 γ.2.1 γ.2.2.1 γ.2.2.2) := by
  let S : Submodule K (derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) :=
    Submodule.span K (Set.range fun γ : ℕ × ℕ × ℕ × ℕ ↦ monomialDiffOp K γ.1 γ.2.1 γ.2.2.1 γ.2.2.2)
  have hmem : ∀ p q r t : ℕ, monomialDiffOp K p q r t ∈ S := fun p q r t ↦
    Submodule.subset_span ⟨(p, q, r, t), rfl⟩
  have h1S : (1 : derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) ∈ S := by
    have h0 : monomialDiffOp K 0 0 0 0 = 1 := by simp [monomialDiffOp_def]
    exact h0 ▸ hmem 0 0 0 0
  let M : Subalgebra K (derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) :=
    { carrier := { A | ∀ U ∈ S, A * U ∈ S }
      mul_mem' := fun {A B} hA hB U hU ↦ by rw [mul_assoc]; exact hA _ (hB _ hU)
      one_mem' := fun U hU ↦ by simpa using hU
      add_mem' := fun {A B} hA hB U hU ↦ by rw [add_mul]; exact S.add_mem (hA _ hU) (hB _ hU)
      zero_mem' := fun U _ ↦ by simp
      algebraMap_mem' := fun c U hU ↦ by
        rw [← Algebra.smul_def]
        exact S.smul_mem c hU }
  have hmul_span : ∀ A : derivationMulSubalgebra K (MvPolynomial (Fin 2) K),
      (∀ p q r t : ℕ, A * monomialDiffOp K p q r t ∈ S) → A ∈ M := fun A hA U hU ↦ by
    refine Submodule.span_induction (p := fun U _ ↦ A * U ∈ S) ?_ ?_ ?_ ?_ hU
    · rintro _ ⟨⟨p, q, r, t⟩, rfl⟩; exact hA p q r t
    · simp
    · intro x y _ _ ihx ihy; rw [mul_add]; exact S.add_mem ihx ihy
    · intro c x _ ihx; rw [mul_smul_comm]; exact S.smul_mem c ihx
  have hX0 : lsmulAlgHom K (MvPolynomial (Fin 2) K) (MvPolynomial.X 0) ∈ M :=
    hmul_span _ fun p q r t ↦ by rw [lsmul_mul_monomialDiffOp_X0]; exact hmem _ _ _ _
  have hX1 : lsmulAlgHom K (MvPolynomial (Fin 2) K) (MvPolynomial.X 1) ∈ M :=
    hmul_span _ fun p q r t ↦ by rw [lsmul_mul_monomialDiffOp_X1]; exact hmem _ _ _ _
  have hlsmul : ∀ f : MvPolynomial (Fin 2) K, lsmulAlgHom K (MvPolynomial (Fin 2) K) f ∈ M := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      have hC : lsmulAlgHom K (MvPolynomial (Fin 2) K) (MvPolynomial.C c) = algebraMap K _ c := by
        refine Subtype.ext <| LinearMap.ext fun g ↦ ?_
        simp [Algebra.algebraMap_eq_smul_one]
      rw [hC]; exact M.algebraMap_mem c
    | add f g ihf ihg => rw [map_add]; exact M.add_mem ihf ihg
    | mul_X f i ih =>
      rw [map_mul]
      refine M.mul_mem ih ?_
      fin_cases i
      · exact hX0
      · exact hX1
  have hD0 : pderivSubalg K 0 ∈ M :=
    hmul_span _ fun p q r t ↦ by
      rw [pderivSubalg_zero_mul_monomialDiffOp]
      exact S.add_mem (S.smul_mem _ (hmem _ _ _ _)) (hmem _ _ _ _)
  have hD1 : pderivSubalg K 1 ∈ M :=
    hmul_span _ fun p q r t ↦ by
      rw [pderivSubalg_one_mul_monomialDiffOp]
      exact S.add_mem (S.smul_mem _ (hmem _ _ _ _)) (hmem _ _ _ _)
  have hT_mem : (T : Module.End K (MvPolynomial (Fin 2) K)) ∈
      Subalgebra.map (derivationMulSubalgebra K (MvPolynomial (Fin 2) K)).val M := by
    have hT2 : (T : Module.End K (MvPolynomial (Fin 2) K)) ∈
        Algebra.adjoin K
          (Set.range (fun a : MvPolynomial (Fin 2) K ↦ Algebra.lsmul K K _ a) ∪
            Set.range (fun D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) ↦
              (D : Module.End K (MvPolynomial (Fin 2) K)))) := by
      simpa [derivationMulSubalgebra_def] using T.2
    refine Algebra.adjoin_le ?_ hT2
    rintro Q (⟨f, rfl⟩ | ⟨D, rfl⟩)
    · exact ⟨lsmulAlgHom K (MvPolynomial (Fin 2) K) f, hlsmul f, coe_lsmulAlgHom_apply f⟩
    · refine ⟨lsmulAlgHom K _ (D (MvPolynomial.X 0)) * pderivSubalg K 0 +
          lsmulAlgHom K _ (D (MvPolynomial.X 1)) * pderivSubalg K 1,
        M.add_mem (M.mul_mem (hlsmul _) hD0) (M.mul_mem (hlsmul _) hD1), ?_⟩
      rw [map_add, map_mul, map_mul]
      change ((lsmulAlgHom K (MvPolynomial (Fin 2) K) (D (MvPolynomial.X 0)) :
          derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) : Module.End K _) *
          ((pderivSubalg K 0 : derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) :
            Module.End K _) +
        ((lsmulAlgHom K (MvPolynomial (Fin 2) K) (D (MvPolynomial.X 1)) :
          derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) : Module.End K _) *
          ((pderivSubalg K 1 : derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) :
            Module.End K _) = (D : Module.End K (MvPolynomial (Fin 2) K))
      rw [coe_lsmulAlgHom_apply, coe_lsmulAlgHom_apply, pderivSubalg_def, pderivSubalg_def]
      exact (derivation_fin2_eq D).symm
  obtain ⟨A, hAM, hAT⟩ := hT_mem
  have hEq : A = T := Subtype.ext hAT
  have hT1 := hAM 1 h1S
  simpa [hEq] using hT1

/-- Every operator polynomial `P : (derivationMulSubalgebra K (MvPolynomial (Fin 2) K))[X]` admits
a finite normal-ordered expansion `evalBaseScalar P m = ∑ γ ∈ s, (c γ).eval m • monomialDiffOp γ`.
-/
theorem exists_finset_monomialDiffOp_poly
    (P : (derivationMulSubalgebra K (MvPolynomial (Fin 2) K))[X]) :
    ∃ (s : Finset (ℕ × ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ × ℕ → K[X]),
      ∀ m : K, evalBaseScalar P m =
        ∑ γ ∈ s, (c γ).eval m • monomialDiffOp K γ.1 γ.2.1 γ.2.2.1 γ.2.2.2 := by
  classical
  have hcoeff : ∀ i : ℕ, ∃ (s : Finset (ℕ × ℕ × ℕ × ℕ)) (a : ℕ × ℕ × ℕ × ℕ → K),
      P.coeff i = ∑ γ ∈ s, a γ • monomialDiffOp K γ.1 γ.2.1 γ.2.2.1 γ.2.2.2 := fun i ↦ by
    have hmem := mem_span_monomialDiffOp (P.coeff i)
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨f, hf⟩ := hmem
    exact ⟨f.support, fun γ ↦ f γ, hf.symm⟩
  choose s_i a_i ha_i using hcoeff
  let s : Finset (ℕ × ℕ × ℕ × ℕ) := P.support.biUnion s_i
  let c : ℕ × ℕ × ℕ × ℕ → K[X] := fun γ ↦
    ∑ i ∈ P.support, if γ ∈ s_i i then Polynomial.monomial i (a_i i γ) else 0
  refine ⟨s, c, fun m ↦ ?_⟩
  rw [evalBaseScalar_eq_sum]
  have h1 : ∑ i ∈ P.support, m ^ i • P.coeff i =
      ∑ i ∈ P.support, ∑ γ ∈ s,
        (if γ ∈ s_i i then m ^ i * a_i i γ else 0) •
          monomialDiffOp K γ.1 γ.2.1 γ.2.2.1 γ.2.2.2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ha_i i, Finset.smul_sum]
    have hsub : s_i i ⊆ s := Finset.subset_biUnion_of_mem s_i hi
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      simp [hγ, mul_smul]
    · intro γ _ hγ
      simp [hγ]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  dsimp only [c]
  change _ = (Polynomial.evalRingHom m)
    (∑ i ∈ P.support, if γ ∈ s_i i then Polynomial.monomial i (a_i i γ) else 0)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hγ : γ ∈ s_i i
  · simp [hγ, Polynomial.eval_monomial, mul_comm]
  · simp [hγ]

private lemma pderivSubalg_zero_pow_apply_monomial (r m n : ℕ) :
    ((pderivSubalg K (0 : Fin 2) ^ r : derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) :
      Module.End K (MvPolynomial (Fin 2) K))
      (MvPolynomial.X (0 : Fin 2) ^ m * MvPolynomial.X (1 : Fin 2) ^ n) =
      (m.descFactorial r : K) •
        (MvPolynomial.X (0 : Fin 2) ^ (m - r) * MvPolynomial.X (1 : Fin 2) ^ n) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Subalgebra.coe_mul, mul_apply_eq_comp, ih, map_smul, pderivSubalg_apply]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.leibniz_pow,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [mul_one, mul_zero, smul_zero, nsmul_eq_mul, smul_eq_mul]
    rw [Nat.descFactorial_succ, Nat.cast_mul, mul_comm, mul_smul, Nat.sub_sub]
    rcases Nat.eq_zero_or_pos (m - r) with h0 | _
    · simp [h0]
    · simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_natCast]
      ring

private lemma pderivSubalg_one_pow_apply_monomial (t m n : ℕ) :
    ((pderivSubalg K (1 : Fin 2) ^ t : derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) :
      Module.End K (MvPolynomial (Fin 2) K))
      (MvPolynomial.X (0 : Fin 2) ^ m * MvPolynomial.X (1 : Fin 2) ^ n) =
      (n.descFactorial t : K) •
        (MvPolynomial.X (0 : Fin 2) ^ m * MvPolynomial.X (1 : Fin 2) ^ (n - t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Subalgebra.coe_mul, mul_apply_eq_comp, ih, map_smul, pderivSubalg_apply]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.leibniz_pow,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp only [mul_one, mul_zero, smul_zero, nsmul_eq_mul, smul_eq_mul]
    rw [Nat.descFactorial_succ, Nat.cast_mul, mul_comm, mul_smul, Nat.sub_sub]
    rcases Nat.eq_zero_or_pos (n - t) with h0 | _
    · simp [h0]
    · simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_natCast]
      ring

/-- Action of `monomialDiffOp K p q r t` on any monomial `X 0 ^ m * X 1 ^ n`. -/
theorem monomialDiffOp_apply_X_pow_mul_X_pow (p q r t m n : ℕ) :
    (monomialDiffOp K p q r t : Module.End K (MvPolynomial (Fin 2) K))
        (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) =
      ((m.descFactorial r * n.descFactorial t : ℕ) : K) •
        (MvPolynomial.X 0 ^ (m - r + p) * MvPolynomial.X 1 ^ (n - t + q)) := by
  simp only [monomialDiffOp_def, Subalgebra.coe_mul, mul_apply_eq_comp, lsmulAlgHom_apply_apply]
  rw [pderivSubalg_one_pow_apply_monomial, map_smul, pderivSubalg_zero_pow_apply_monomial,
    smul_smul, Nat.cast_mul, mul_comm (n.descFactorial t : K), mul_smul_comm]
  congr 1
  rw [pow_add, pow_add]
  ring

/-- The two-variable monomial `X 0 ^ a * X 1 ^ b` as `MvPolynomial.monomial`. -/
theorem X_pow_mul_X_pow_eq_monomial (a b : ℕ) :
    (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K) =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]

/-- Unconditional coefficient extraction formula for `monomialDiffOp K p q r t` acting on
`X 0 ^ m * X 1 ^ n`, using exact integer exponent matching. -/
theorem coeff_monomialDiffOp_X_pow_mul_X_pow (p q r t m n a b : ℕ) :
    ((monomialDiffOp K p q r t : Module.End K (MvPolynomial (Fin 2) K))
          (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n)).coeff
        (Finsupp.single 0 a + Finsupp.single 1 b) =
      if (m : ℤ) - (r : ℤ) + (p : ℤ) = (a : ℤ) ∧ (n : ℤ) - (t : ℤ) + (q : ℤ) = (b : ℤ) then
        ((m.descFactorial r * n.descFactorial t : ℕ) : K)
      else 0 := by
  rw [monomialDiffOp_apply_X_pow_mul_X_pow, X_pow_mul_X_pow_eq_monomial,
    AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, MvPolynomial.coeff_monomial]
  have hsingle : (Finsupp.single (0 : Fin 2) (m - r + p) + Finsupp.single 1 (n - t + q) =
      Finsupp.single 0 a + Finsupp.single 1 b) ↔ (m - r + p = a ∧ n - t + q = b) := by
    constructor
    · intro h
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
      exact ⟨by simpa using h0, by simpa using h1⟩
    · rintro ⟨h0, h1⟩; rw [h0, h1]
  by_cases hmr : m < r
  · have hd : m.descFactorial r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hmr
    simp [hd]
  · by_cases hnt : n < t
    · have hd : n.descFactorial t = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hnt
      simp [hd]
    · have hge_r : r ≤ m := not_lt.mp hmr
      have hge_t : t ≤ n := not_lt.mp hnt
      have hiff : (m - r + p = a ∧ n - t + q = b) ↔
          ((m : ℤ) - (r : ℤ) + (p : ℤ) = (a : ℤ) ∧ (n : ℤ) - (t : ℤ) + (q : ℤ) = (b : ℤ)) := by
        omega
      rw [if_congr (hsingle.trans hiff) rfl rfl]
      split_ifs <;> simp

end MonomialDiffOp

/-! ### 2. Two-variable polynomial vanishing, falling factorials, and root divisibility -/

section PolyVanishingAndFactorials

private lemma poly_eq_zero_of_eval_ge {K : Type*} [Field K] [CharZero K]
    {p : K[X]} {N : ℕ} (h : ∀ n : ℕ, N ≤ n → p.eval (n : K) = 0) : p = 0 := by
  classical
  by_contra hp
  let s : Finset K := (Finset.Ico N (N + p.natDegree + 1)).image (Nat.cast : ℕ → K)
  have hs_sub : s ⊆ p.roots.toFinset := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_Ico] at hn
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
    exact h n hn.1
  have hcard : s.card = p.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Ico]
    omega
  have hle1 : s.card ≤ p.roots.toFinset.card := Finset.card_le_card hs_sub
  have hle2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
  have hle3 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  omega

/-- If a two-variable polynomial `F : MvPolynomial (Fin 2) K` over a characteristic-zero field `K`
vanishes on `[N, ∞) × [N, ∞) ⊆ ℕ × ℕ`, then `F = 0`. -/
theorem mvPolynomial_fin2_eq_zero_of_eval_ge {K : Type*} [Field K] [CharZero K]
    {F : MvPolynomial (Fin 2) K} {N : ℕ}
    (h : ∀ a b : ℕ, N ≤ a → N ≤ b → MvPolynomial.eval ![((a : ℕ) : K), ((b : ℕ) : K)] F = 0) :
    F = 0 := by
  let e := MvPolynomial.finSuccEquiv K 1
  have heval_e : ∀ (G : MvPolynomial (Fin 2) K) (x y : K),
      ((e G).map (MvPolynomial.eval ![y])).eval x = MvPolynomial.eval ![x, y] G := fun G x y ↦ by
    induction G using MvPolynomial.induction_on with
    | C c =>
      change ((e (algebraMap K _ c)).map (MvPolynomial.eval ![y])).eval x =
        MvPolynomial.eval ![x, y] (MvPolynomial.C c)
      rw [AlgEquiv.commutes]
      simp [MvPolynomial.algebraMap_eq]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p i ih =>
      rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, MvPolynomial.eval_mul, ih]
      congr 1
      fin_cases i
      · simp [e, MvPolynomial.finSuccEquiv_X_zero]
      · change ((e (MvPolynomial.X (Fin.succ 0))).map (MvPolynomial.eval ![y])).eval x = _
        rw [MvPolynomial.finSuccEquiv_X_succ]
        simp
  let φ : MvPolynomial (Fin 1) K →ₐ[K] K[X] := MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X)
  let ψ : K[X] →ₐ[K] MvPolynomial (Fin 1) K := Polynomial.aeval (MvPolynomial.X (0 : Fin 1))
  have hψφ : ∀ q : MvPolynomial (Fin 1) K, ψ (φ q) = q := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C c =>
      simp [φ, ψ]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p i ih =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [φ, ψ, ih]
  have hφ_eval : ∀ (q : MvPolynomial (Fin 1) K) (y : K),
      (φ q).eval y = MvPolynomial.eval ![y] q := fun q y ↦ by
    induction q using MvPolynomial.induction_on with
    | C c =>
      simp [φ]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p i ih =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [φ, ih]
  suffices h0 : e F = 0 from e.injective (h0.trans (map_zero e).symm)
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [Polynomial.coeff_zero]
  suffices h1 : φ ((e F).coeff k) = 0 by
    have := congrArg ψ h1
    rw [hψφ, map_zero] at this
    exact this
  refine poly_eq_zero_of_eval_ge (N := N) fun b hb ↦ ?_
  have hb_poly : (e F).map (MvPolynomial.eval ![((b : ℕ) : K)]) = 0 := by
    refine poly_eq_zero_of_eval_ge (N := N) fun a ha ↦ ?_
    rw [heval_e]
    exact h a b ha hb
  have hc0 : ((e F).map (MvPolynomial.eval ![((b : ℕ) : K)])).coeff k = 0 := by
    rw [hb_poly, Polynomial.coeff_zero]
  rw [Polynomial.coeff_map] at hc0
  rw [hφ_eval]
  exact hc0

/-- The falling-factorial polynomial `∏_{m < r} (L - C m)` for any polynomial `L : K[X]`. -/
noncomputable def descFactorialPoly {K : Type*} [CommRing K] (L : K[X]) (r : ℕ) : K[X] :=
  ∏ m ∈ Finset.range r, (L - Polynomial.C (m : K))

/-- Evaluation of `descFactorialPoly L r` at any scalar `z : K`. -/
theorem eval_descFactorialPoly {K : Type*} [CommRing K] (L : K[X]) (r : ℕ) (z : K) :
    (descFactorialPoly L r).eval z = ∏ m ∈ Finset.range r, (L.eval z - (m : K)) := by
  rw [descFactorialPoly, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun m _ ↦ by simp

/-- Evaluation of `descFactorialPoly L r` when `L.eval z` is a natural number `n : ℕ`. -/
theorem eval_descFactorialPoly_nat {K : Type*} [CommRing K] (L : K[X]) (r n : ℕ) (z : K)
    (hL : L.eval z = (n : K)) :
    (descFactorialPoly L r).eval z = (n.descFactorial r : K) := by
  rw [eval_descFactorialPoly]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih, hL, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
    rcases le_or_gt r n with hle | hlt
    · rw [Nat.cast_sub hle]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]

/-- Vanishing criterion for `descFactorialPoly L r`: if `L.eval z = (m : K)` for some `m < r`,
then `(descFactorialPoly L r).eval z = 0`. -/
theorem eval_descFactorialPoly_eq_zero_of_lt {K : Type*} [CommRing K] (L : K[X]) (r m : ℕ)
    (hm : m < r) (z : K) (hL : L.eval z = (m : K)) :
    (descFactorialPoly L r).eval z = 0 := by
  rw [eval_descFactorialPoly]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hm) ?_
  rw [hL, sub_self]

/-- Polynomial factor clearing the factorial ratio `a! / (a + u)!` against
`∏_{s = 1}^M (a + s)` for any integer shift `u` with `|u| ≤ M`. -/
noncomputable def shiftedFactorialPoly (K : Type*) [CommRing K] (M : ℕ) (u : ℤ) : K[X] :=
  if 0 ≤ u then
    ∏ s ∈ Finset.Icc (u.toNat + 1) M, (Polynomial.X + Polynomial.C (s : K))
  else
    (∏ s ∈ Finset.range (-u).toNat, (Polynomial.X - Polynomial.C (s : K))) *
      (∏ s ∈ Finset.Icc 1 M, (Polynomial.X + Polynomial.C (s : K)))

/-- Evaluation identity for `shiftedFactorialPoly`: for all `a ≥ M` and `-M ≤ u ≤ M`,
`(a + u)! * (shiftedFactorialPoly K M u).eval a = a! * ∏_{s = 1}^M (a + s)`. -/
theorem factorial_mul_eval_shiftedFactorialPoly {K : Type*} [CommRing K] {M a : ℕ} {u : ℤ}
    (ha : M ≤ a) (hu1 : -(M : ℤ) ≤ u) (hu2 : u ≤ (M : ℤ)) :
    (((a : ℤ) + u).toNat.factorial : K) * (shiftedFactorialPoly K M u).eval (a : K) =
      (a.factorial : K) * ∏ s ∈ Finset.Icc 1 M, ((a : K) + (s : K)) := by
  have hprod_Icc : ∀ d : ℕ, (a.factorial : K) * ∏ s ∈ Finset.Icc 1 d, ((a : K) + (s : K)) =
      ((a + d).factorial : K) := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), mul_left_comm, ih,
        show a + (d + 1) = (a + d) + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
  have hdesc_fac : ∀ d : ℕ, d ≤ a → a.descFactorial d * (a - d).factorial = a.factorial := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      rw [Nat.descFactorial_succ, mul_comm (a - d), mul_assoc,
        show a - d = (a - (d + 1)) + 1 by omega, ← Nat.factorial_succ,
        show a - (d + 1) + 1 = a - d by omega]
      exact ih (Nat.le_of_succ_le hd)
  by_cases hu : 0 ≤ u
  · lift u to ℕ using hu
    have huM : u ≤ M := by omega
    have htoNat : ((a : ℤ) + (u : ℤ)).toNat = a + u := by omega
    rw [shiftedFactorialPoly, ite_eq_left_iff.mpr (fun h ↦ absurd (Int.natCast_nonneg u) h),
      Int.toNat_natCast, htoNat, Polynomial.eval_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [← hprod_Icc u, mul_assoc]
    congr 1
    have hdisj : Disjoint (Finset.Icc 1 u) (Finset.Icc (u + 1) M) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    have hunion : Finset.Icc 1 u ∪ Finset.Icc (u + 1) M = Finset.Icc 1 M := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← Finset.prod_union hdisj, hunion]
  · have hult : u < 0 := not_le.mp hu
    have hneg : 0 ≤ -u := by omega
    lift -u to ℕ using hneg with d hd
    have hdM : d ≤ M := by omega
    have hda : d ≤ a := le_trans hdM ha
    have htoNat : ((a : ℤ) + u).toNat = a - d := by omega
    have hu_not : ¬ (0 ≤ u) := not_le.mpr hult
    have hneg_toNat : (-u).toNat = d := by omega
    rw [shiftedFactorialPoly, ite_eq_right_iff.mpr (fun h ↦ absurd h hu_not), hneg_toNat, htoNat,
      Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [← mul_assoc]
    congr 1
    have hdesc : (((a - d).factorial : K) * ∏ s ∈ Finset.range d, ((a : K) - (s : K))) =
        (a.factorial : K) := by
      have h1 : ∏ s ∈ Finset.range d, ((a : K) - (s : K)) = (a.descFactorial d : K) := by
        simpa [eval_descFactorialPoly] using
          eval_descFactorialPoly_nat (K := K) Polynomial.X d a (a : K) (Polynomial.eval_X)
      rw [h1, ← Nat.cast_mul, mul_comm, hdesc_fac d hda]
    exact hdesc

/-- If a polynomial `b : K[X]` over a characteristic-zero field `K` vanishes at `-(β : K)` for
every `β ∈ s` (`s : Finset ℚ`), then `∏ β ∈ s, (X + C β)` divides `b`. -/
theorem prod_X_add_C_dvd_of_eval_neg_eq_zero {K : Type*} [Field K] [CharZero K]
    (s : Finset ℚ) {b : K[X]} (hb : ∀ β ∈ s, b.eval (-(β : K)) = 0) :
    (∏ β ∈ s, (Polynomial.X + Polynomial.C (β : K))) ∣ b := by
  classical
  refine Finset.prod_dvd_of_coprime ?_ fun β hβ ↦ ?_
  · intro β₁ hβ₁ β₂ hβ₂ hne
    dsimp only [Function.onFun]
    have hneK : (β₁ : K) ≠ (β₂ : K) := fun h ↦ hne (Rat.cast_injective h)
    have h1 : Polynomial.X + Polynomial.C (β₁ : K) = Polynomial.X - Polynomial.C (-(β₁ : K)) := by
      simp
    have h2 : Polynomial.X + Polynomial.C (β₂ : K) = Polynomial.X - Polynomial.C (-(β₂ : K)) := by
      simp
    rw [h1, h2]
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.mpr (neg_injective.ne hneK)))
  · rw [show Polynomial.X + Polynomial.C (β : K) = Polynomial.X - Polynomial.C (-(β : K)) by simp,
      Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    exact hb β hβ

end PolyVanishingAndFactorials

/-! ### 3. Functional-equation membership (`InBS`) and order-1 / order-2 divergence steps -/

section InBSAPI

/-- `InBS K f b u` asserts that `b(s) · u · f^s` belongs to `D[s] · f^{s+1}`, i.e. there exists an
operator polynomial `P : (derivationMulSubalgebra K (MvPolynomial (Fin 2) K))[X]` such that
`P(m)(f^{m+1}) = b(m) • (u * f^m)` for every `m : ℕ`. -/
def InBS (K : Type*) [CommRing K] (f : MvPolynomial (Fin 2) K) (b : K[X])
    (u : MvPolynomial (Fin 2) K) : Prop :=
  ∃ P : (derivationMulSubalgebra K (MvPolynomial (Fin 2) K))[X],
    ∀ m : ℕ, (evalBaseScalar P (m : K) : Module.End K (MvPolynomial (Fin 2) K)) (f ^ (m + 1)) =
      b.eval (m : K) • (u * f ^ m)

variable {K : Type*} [CommRing K]

/-- Definitional unfolding of `DifferentialOperator.InBS`. -/
theorem inBS_def (f : MvPolynomial (Fin 2) K) (b : K[X]) (u : MvPolynomial (Fin 2) K) :
    InBS K f b u ↔
      ∃ P : (derivationMulSubalgebra K (MvPolynomial (Fin 2) K))[X],
        ∀ m : ℕ,
          (evalBaseScalar P (m : K) : Module.End K (MvPolynomial (Fin 2) K)) (f ^ (m + 1)) =
            b.eval (m : K) • (u * f ^ m) :=
  Iff.rfl

/-- `InBS K f b 1` is equivalent to `b ∈ bernsteinSatoIdeal K (MvPolynomial (Fin 2) K) f`. -/
theorem inBS_one_iff {f : MvPolynomial (Fin 2) K} {b : K[X]} :
    InBS K f b 1 ↔ b ∈ bernsteinSatoIdeal K (MvPolynomial (Fin 2) K) f := by
  simp [inBS_def, mem_bernsteinSatoIdeal_iff]

theorem InBS.zero {f : MvPolynomial (Fin 2) K} {b : K[X]} : InBS K f b 0 :=
  ⟨0, fun m ↦ by simp⟩

theorem InBS.add {f : MvPolynomial (Fin 2) K} {b : K[X]} {u₁ u₂ : MvPolynomial (Fin 2) K}
    (h₁ : InBS K f b u₁) (h₂ : InBS K f b u₂) : InBS K f b (u₁ + u₂) := by
  obtain ⟨P₁, hP₁⟩ := h₁
  obtain ⟨P₂, hP₂⟩ := h₂
  refine ⟨P₁ + P₂, fun m ↦ ?_⟩
  rw [evalBaseScalar_add, Subalgebra.coe_add, LinearMap.add_apply, hP₁ m, hP₂ m, add_mul, smul_add]

theorem InBS.sub {f : MvPolynomial (Fin 2) K} {b : K[X]} {u₁ u₂ : MvPolynomial (Fin 2) K}
    (h₁ : InBS K f b u₁) (h₂ : InBS K f b u₂) : InBS K f b (u₁ - u₂) := by
  obtain ⟨P₁, hP₁⟩ := h₁
  obtain ⟨P₂, hP₂⟩ := h₂
  refine ⟨P₁ - P₂, fun m ↦ ?_⟩
  rw [sub_eq_add_neg, evalBaseScalar_add]
  have hneg : evalBaseScalar (-P₂) (m : K) = -evalBaseScalar P₂ (m : K) := by
    simp [evalBaseScalar_def]
  rw [hneg, Subalgebra.coe_add, Subalgebra.coe_neg, LinearMap.add_apply, LinearMap.neg_apply,
    hP₁ m, hP₂ m, sub_mul, smul_sub, sub_eq_add_neg]

theorem InBS.mul_left {f : MvPolynomial (Fin 2) K} {b : K[X]} {u : MvPolynomial (Fin 2) K}
    (h : MvPolynomial (Fin 2) K) (hu : InBS K f b u) : InBS K f b (h * u) := by
  obtain ⟨P, hP⟩ := hu
  refine ⟨Polynomial.C (lsmulAlgHom K _ h) * P, fun m ↦ ?_⟩
  rw [evalBaseScalar_C_mul, Subalgebra.coe_mul, mul_apply_eq_comp, lsmulAlgHom_apply_apply,
    hP m, mul_smul_comm, mul_assoc]

theorem InBS.smul {f : MvPolynomial (Fin 2) K} {b : K[X]} {u : MvPolynomial (Fin 2) K}
    (c : K) (hu : InBS K f b u) : InBS K f b (c • u) := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  exact hu.mul_left (MvPolynomial.C c)

theorem InBS.mul_poly {f : MvPolynomial (Fin 2) K} {b : K[X]} {u : MvPolynomial (Fin 2) K}
    (q : K[X]) (hu : InBS K f b u) : InBS K f (q * b) u := by
  obtain ⟨P, hP⟩ := hu
  refine ⟨Polynomial.map (algebraMap K (derivationMulSubalgebra K _)) q * P, fun m ↦ ?_⟩
  rw [evalBaseScalar_map_smul, Subalgebra.coe_smul, LinearMap.smul_apply, hP m, smul_smul,
    Polynomial.eval_mul]

theorem InBS.of_dvd {f : MvPolynomial (Fin 2) K} {b₁ b₂ : K[X]} {u : MvPolynomial (Fin 2) K}
    (hdvd : b₁ ∣ b₂) (hu : InBS K f b₁ u) : InBS K f b₂ u := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [mul_comm]
  exact hu.mul_poly q

/-- Base case: `InBS K f 1 f` (witnessed by `P = 1`). -/
theorem inBS_self (f : MvPolynomial (Fin 2) K) : InBS K f 1 f :=
  ⟨1, fun m ↦ by simp [pow_succ']⟩

/-- Base case: `InBS K f (X + 1) (pderiv i f)` (witnessed by `P = C (pderivSubalg K i)`). -/
theorem inBS_pderiv (f : MvPolynomial (Fin 2) K) (i : Fin 2) :
    InBS K f (Polynomial.X + 1) (MvPolynomial.pderiv i f) := by
  refine ⟨Polynomial.C (pderivSubalg K i), fun m ↦ ?_⟩
  rw [evalBaseScalar_C, pderivSubalg_apply, Derivation.leibniz_pow, Nat.add_sub_cancel,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, nsmul_eq_mul, smul_eq_mul,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, Nat.cast_add, Nat.cast_one]
  simp only [map_add, map_natCast, map_one]
  ring

/-- Base case for the Tjurina ideal: every element of `Ideal.span {f, pderiv 0 f, pderiv 1 f}`
satisfies `InBS K f (X + 1)`. -/
theorem inBS_of_mem_tjurina {f u : MvPolynomial (Fin 2) K}
    (hu : u ∈ Ideal.span ({f, MvPolynomial.pderiv 0 f, MvPolynomial.pderiv 1 f} :
      Set (MvPolynomial (Fin 2) K))) :
    InBS K f (Polynomial.X + 1) u := by
  refine Submodule.span_induction ?_ InBS.zero (fun _ _ _ _ h1 h2 ↦ h1.add h2)
    (fun a _ _ h ↦ h.mul_left a) hu
  rintro x (hx | hx | hx)
  · rw [hx]; exact (inBS_self f).of_dvd (one_dvd _)
  · rw [hx]; exact inBS_pderiv f 0
  · rw [hx]; exact inBS_pderiv f 1

private lemma pderiv_mul_pow (i : Fin 2) (u f : MvPolynomial (Fin 2) K) (m : ℕ) :
    MvPolynomial.pderiv i (u * f ^ m) =
      MvPolynomial.pderiv i u * f ^ m +
        (m : K) • (u * MvPolynomial.pderiv i f * f ^ (m - 1)) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.leibniz_pow, nsmul_eq_mul,
    smul_eq_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_natCast]
  rcases m with _ | m
  · simp
  · ring

end InBSAPI

section InBSLogStep

/-- **First-order logarithmic derivation step** for `InBS`: if `a * f_x + b * f_y = h * f`,
and both `a * u` and `b * u` satisfy `InBS K f B`, and the divergence identity
`(a * u)_x + (b * u)_y = c • (β • v) + r₀` and `h * u = c • v + r₁` hold with `InBS K f B r₀`,
`InBS K f B r₁`, and `c ≠ 0` over a field `K`, then `InBS K f ((X + C β) * B) v`. -/
theorem InBS.of_log_step {K : Type*} [Field K] {f a b h u v r₀ r₁ : MvPolynomial (Fin 2) K}
    {B : K[X]} {c β : K} (hc : c ≠ 0)
    (hlog : a * MvPolynomial.pderiv 0 f + b * MvPolynomial.pderiv 1 f = h * f)
    (hau : InBS K f B (a * u)) (hbu : InBS K f B (b * u))
    (hr₀ : InBS K f B r₀) (hr₁ : InBS K f B r₁)
    (hdiv : MvPolynomial.pderiv 0 (a * u) + MvPolynomial.pderiv 1 (b * u) =
      c • (β • v) + r₀)
    (hhu : h * u = c • v + r₁) :
    InBS K f ((Polynomial.X + Polynomial.C β) * B) v := by
  obtain ⟨Pa, hPa⟩ := hau
  obtain ⟨Pb, hPb⟩ := hbu
  obtain ⟨P₀, hP₀⟩ := hr₀
  obtain ⟨P₁, hP₁⟩ := hr₁.mul_poly Polynomial.X
  refine ⟨c⁻¹ •
    (Polynomial.C (pderivSubalg K 0) * Pa + Polynomial.C (pderivSubalg K 1) * Pb - P₀ - P₁),
    fun m ↦ ?_⟩
  have hsub1 : ∀ Q₁ Q₂ : (derivationMulSubalgebra K (MvPolynomial (Fin 2) K))[X],
      evalBaseScalar (Q₁ - Q₂) (m : K) = evalBaseScalar Q₁ (m : K) - evalBaseScalar Q₂ (m : K) :=
    fun Q₁ Q₂ ↦ by simp [evalBaseScalar_def]
  rw [evalBaseScalar_smul, hsub1, hsub1, evalBaseScalar_add, evalBaseScalar_C_mul,
    evalBaseScalar_C_mul]
  simp only [Subalgebra.coe_smul, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_add,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
    pderivSubalg_apply, hPa m, hPb m, hP₀ m, hP₁ m, map_smul]
  have hdiv_pow : MvPolynomial.pderiv 0 (a * u * f ^ m) + MvPolynomial.pderiv 1 (b * u * f ^ m) =
      ((MvPolynomial.pderiv 0 (a * u) + MvPolynomial.pderiv 1 (b * u)) +
        (m : K) • (h * u)) * f ^ m := by
    rw [pderiv_mul_pow, pderiv_mul_pow]
    rcases m with _ | m
    · simp
    · have hpow : f ^ (m + 1) = f * f ^ m := pow_succ' f m
      simp only [Nat.add_sub_cancel, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      calc MvPolynomial.pderiv 0 (a * u) * f ^ (m + 1) +
            MvPolynomial.C ((m + 1 : ℕ) : K) * (a * u * MvPolynomial.pderiv 0 f * f ^ m) +
            (MvPolynomial.pderiv 1 (b * u) * f ^ (m + 1) +
              MvPolynomial.C ((m + 1 : ℕ) : K) * (b * u * MvPolynomial.pderiv 1 f * f ^ m))
          = (MvPolynomial.pderiv 0 (a * u) + MvPolynomial.pderiv 1 (b * u)) * f ^ (m + 1) +
            MvPolynomial.C ((m + 1 : ℕ) : K) * u *
              (a * MvPolynomial.pderiv 0 f + b * MvPolynomial.pderiv 1 f) * f ^ m := by ring
        _ = (MvPolynomial.pderiv 0 (a * u) + MvPolynomial.pderiv 1 (b * u)) * f ^ (m + 1) +
            MvPolynomial.C ((m + 1 : ℕ) : K) * u * (h * f) * f ^ m := by rw [hlog]
        _ = (MvPolynomial.pderiv 0 (a * u) + MvPolynomial.pderiv 1 (b * u) +
            MvPolynomial.C ((m + 1 : ℕ) : K) * (h * u)) * f ^ (m + 1) := by rw [hpow]; ring
  rw [← smul_add, hdiv_pow, hdiv, hhu]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, map_add]
  have hcinv : MvPolynomial.C c⁻¹ * MvPolynomial.C c = (1 : MvPolynomial (Fin 2) K) := by
    rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  linear_combination (MvPolynomial.C (B.eval (m : K)) * ((MvPolynomial.C (m : K) +
    MvPolynomial.C β) * (v * f ^ m))) * hcinv

end InBSLogStep

section SecondOrderDivergence

variable {K : Type*} [CommRing K]

/-- **General second-order divergence identity** on `MvPolynomial (Fin 2) K`: if polynomials
`A, B, C, D₀, D₁, E₀, E₁, H₀, H₁, H₂` satisfy the three polynomial syzygy equations for `f`, then
for every `m : ℕ`,
`∂₀²(A f^m) + ∂₀∂₁(B f^m) + ∂₁²(C f^m) + ∂₀((D₀ + m D₁) f^m) + ∂₁((E₀ + m E₁) f^m) =
  (m^2 H₂ + m H₁ + H₀) f^m`. -/
theorem second_order_divergence_pow {f A B C D₀ D₁ E₀ E₁ H₀ H₁ H₂ : MvPolynomial (Fin 2) K}
    (heq1 : A * MvPolynomial.pderiv 0 f ^ 2 +
        B * MvPolynomial.pderiv 0 f * MvPolynomial.pderiv 1 f +
        C * MvPolynomial.pderiv 1 f ^ 2 +
        (D₁ * MvPolynomial.pderiv 0 f + E₁ * MvPolynomial.pderiv 1 f) * f = H₂ * f ^ 2)
    (heq2 : (2 * MvPolynomial.pderiv 0 A + MvPolynomial.pderiv 1 B + D₀ + D₁) *
          MvPolynomial.pderiv 0 f +
        (MvPolynomial.pderiv 0 B + 2 * MvPolynomial.pderiv 1 C + E₀ + E₁) *
          MvPolynomial.pderiv 1 f +
        A * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 f) +
        B * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f) +
        C * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 f) =
        (H₂ + H₁ - MvPolynomial.pderiv 0 D₁ - MvPolynomial.pderiv 1 E₁) * f)
    (heq3 : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 A) +
        MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 B) +
        MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 C) +
        MvPolynomial.pderiv 0 D₀ + MvPolynomial.pderiv 1 E₀ = H₀)
    (m : ℕ) :
    MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (A * f ^ m)) +
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (B * f ^ m)) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (C * f ^ m)) +
      MvPolynomial.pderiv 0 ((D₀ + (m : K) • D₁) * f ^ m) +
      MvPolynomial.pderiv 1 ((E₀ + (m : K) • E₁) * f ^ m) =
      (((m : K) ^ 2) • H₂ + (m : K) • H₁ + H₀) * f ^ m := by
  have hcomm_f : MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 f) =
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f) := by
    have h := congrArg (fun T : derivationMulSubalgebra K (MvPolynomial (Fin 2) K) ↦
      (T : Module.End K _) f) (pderivSubalg_comm K)
    simpa [Subalgebra.coe_mul, mul_apply_eq_comp] using h
  rcases m with _ | m
  · simp [heq3]
  · rcases m with _ | k
    · simp only [zero_add, pow_one, Nat.cast_one, one_pow, one_smul, Derivation.leibniz,
        smul_eq_mul, map_add]
      linear_combination f * heq3 + heq2
    · set n : ℕ := k + 2
      have hn1 : n - 1 = k + 1 := by omega
      have hfm : f ^ n = f * f ^ (k + 1) := pow_succ' f (k + 1)
      have hfm1 : f ^ (k + 1) = f * f ^ k := pow_succ' f k
      have hdx : ∀ u : MvPolynomial (Fin 2) K, MvPolynomial.pderiv 0 (u * f ^ n) =
          MvPolynomial.pderiv 0 u * f ^ n +
            MvPolynomial.C (n : K) * (u * MvPolynomial.pderiv 0 f) * f ^ (k + 1) := fun u ↦ by
        rw [pderiv_mul_pow, hn1, Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring
      have hdy : ∀ u : MvPolynomial (Fin 2) K, MvPolynomial.pderiv 1 (u * f ^ n) =
          MvPolynomial.pderiv 1 u * f ^ n +
            MvPolynomial.C (n : K) * (u * MvPolynomial.pderiv 1 f) * f ^ (k + 1) := fun u ↦ by
        rw [pderiv_mul_pow, hn1, Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring
      have hdx1 : ∀ u : MvPolynomial (Fin 2) K, MvPolynomial.pderiv 0 (u * f ^ (k + 1)) =
          MvPolynomial.pderiv 0 u * f ^ (k + 1) +
            MvPolynomial.C ((k + 1 : ℕ) : K) * (u * MvPolynomial.pderiv 0 f) * f ^ k := fun u ↦ by
        rw [pderiv_mul_pow, Nat.add_sub_cancel, Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring
      have hdy1 : ∀ u : MvPolynomial (Fin 2) K, MvPolynomial.pderiv 1 (u * f ^ (k + 1)) =
          MvPolynomial.pderiv 1 u * f ^ (k + 1) +
            MvPolynomial.C ((k + 1 : ℕ) : K) * (u * MvPolynomial.pderiv 1 f) * f ^ k := fun u ↦ by
        rw [pderiv_mul_pow, Nat.add_sub_cancel, Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring
      rw [hdx A, map_add, hdx (MvPolynomial.pderiv 0 A), hdx1,
        hdy B, map_add, hdx (MvPolynomial.pderiv 1 B), hdx1,
        hdy C, map_add, hdy (MvPolynomial.pderiv 1 C), hdy1,
        hdx (D₀ + (n : K) • D₁), hdy (E₀ + (n : K) • E₁)]
      simp only [map_add, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero,
        add_zero, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow]
      have hn_cast : (MvPolynomial.C ((k + 1 : ℕ) : K) : MvPolynomial (Fin 2) K) =
          MvPolynomial.C (n : K) - 1 := by
        simp only [n, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_one, map_ofNat]
        ring
      rw [hn_cast, hfm, hfm1]
      linear_combination
        (MvPolynomial.C (n : K) * (MvPolynomial.C (n : K) - 1) * f ^ k) * heq1 +
        (MvPolynomial.C (n : K) * f * f ^ k) * heq2 +
        (f * f * f ^ k) * heq3

end SecondOrderDivergence

end PaperLib.DifferentialOperator

end
