module

public import PaperLib.Analysis.Analytic.MultivariatePolyExp
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor

/-!
# Constant-Coefficient Differential Operators and Exponential-Polynomial Shifts

This module develops constant-coefficient linear partial differential operators $P(-iD)$ attached
to multivariate complex polynomials `P : MvPolynomial (Fin d) ℂ`, their algebra homomorphism
action on smooth complex-valued functions on `Fin d → 𝕜` (over `[NontriviallyNormedField 𝕜]
[NormedAlgebra 𝕜 ℂ]` and `[IsRCLikeNormedField 𝕜]`, covering both $\mathbb{R}^d$ and
$\mathbb{C}^d$), and the exponential-polynomial Taylor shift theorem under standard Lean axioms:

- Constant-coefficient differential operator `MvPolynomial.negIDiffOp 𝕜 P f x`, expanding
  $P(-iD) f(x) = \sum_{\gamma \in \mathrm{supp}(P)} c_\gamma (-i)^{|\gamma|} \partial^\gamma f(x)$,
  with its polynomial algebra (`negIDiffOp_zero`, `negIDiffOp_one`, `negIDiffOp_C`, `negIDiffOp_X`,
  `negIDiffOp_monomial`, `negIDiffOp_add`, `negIDiffOp_sub`, `negIDiffOp_neg`, `negIDiffOp_smul`,
  `negIDiffOp_sum`), function-argument linearity under $C^{\deg P}$ regularity at $x$
  (`negIDiffOp_add_fun`, `negIDiffOp_sub_fun`, `negIDiffOp_smul_fun`), global smoothness
  preservation (`contDiff_negIDiffOp`), and operator composition / multiplicativity
  (`negIDiffOp_mul`).
- The $\mathbb{C}$-submodule `MvPolynomial.smoothFunSubmodule 𝕜 d` of `ContDiff 𝕜 ⊤` functions on
  `Fin d → 𝕜`, the bundled $\mathbb{C}$-linear endomorphism `MvPolynomial.negIDiffOpLM 𝕜 P`, and
  the $\mathbb{C}$-algebra homomorphism `MvPolynomial.negIDiffOpAlgHom 𝕜 d` into
  `Module.End ℂ (smoothFunSubmodule 𝕜 d)`.
- The **exponential-polynomial shift theorem** (`MvPolynomial.negIDiffOp_expDot_mul_polyEvalFun`):
  $P(-iD)(e^{i x_0 \cdot y} p(y))(x) = e^{i x_0 \cdot x} (P(X + x_0)(-iD) p)(x)$, together with
  the explicit Taylor-monomial expansion (`MvPolynomial.negIDiffOp_taylor_monomial`) expressing
  $(P(X + x_0)(-iD) X^\alpha)(x)$ as a linear combination of lower-order monomials $X^\gamma$
  ($\gamma \le \alpha$) weighted by $(-i)^{|\alpha - \gamma|} \binom{\alpha}{\gamma}
  (\partial^{\alpha - \gamma} P)(x_0)$.
- Concrete 2D Laplace and Helmholtz non-vacuity witnesses on `Fin 2 → 𝕜`.

## Main declarations

- `MvPolynomial.negIDiffOp`, `MvPolynomial.negIDiffOp_def`, `MvPolynomial.negIDiffOp_zero`,
  `MvPolynomial.negIDiffOp_one`, `MvPolynomial.negIDiffOp_C`, `MvPolynomial.negIDiffOp_X`,
  `MvPolynomial.negIDiffOp_monomial`, `MvPolynomial.negIDiffOp_add`,
  `MvPolynomial.negIDiffOp_sub`, `MvPolynomial.negIDiffOp_neg`, `MvPolynomial.negIDiffOp_smul`,
  `MvPolynomial.negIDiffOp_sum`
- `MvPolynomial.negIDiffOp_add_fun`, `MvPolynomial.negIDiffOp_sub_fun`,
  `MvPolynomial.negIDiffOp_smul_fun`, `MvPolynomial.contDiff_negIDiffOp`,
  `MvPolynomial.negIDiffOp_mul`
- `MvPolynomial.smoothFunSubmodule`, `MvPolynomial.mem_smoothFunSubmodule_iff`,
  `MvPolynomial.negIDiffOpLM`, `MvPolynomial.negIDiffOpAlgHom`
- `MvPolynomial.negIDiffOp_expDot_mul_polyEvalFun`, `MvPolynomial.negIDiffOp_taylor_monomial`
- `MvPolynomial.laplace2D`, `MvPolynomial.helmholtz2D`,
  `MvPolynomial.laplace2D_annihilates_quad_harmonic`,
  `MvPolynomial.laplace2D_annihilates_expDot_linear`, `MvPolynomial.helmholtz2D_poly_witness`
-/

@[expose] public section

open Finset

namespace MvPolynomial

/-! ### Section 1: Constant-Coefficient Differential Operator `P(-iD)` -/

section OperatorBasic

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {d : ℕ}

/-- Constant-coefficient linear partial differential operator $P(-iD)$ associated with a
multivariate complex polynomial `P : MvPolynomial (Fin d) ℂ`, acting on `f : (Fin d → 𝕜) → ℂ` at
`x : Fin d → 𝕜` via
$P(-iD) f(x) = \sum_{\gamma \in \mathrm{supp}(P)} c_\gamma (-i)^{|\gamma|} \partial^\gamma f(x)$. -/
noncomputable def negIDiffOp (P : MvPolynomial (Fin d) ℂ) (f : (Fin d → 𝕜) → ℂ)
    (x : Fin d → 𝕜) : ℂ :=
  ∑ γ ∈ P.support,
    P.coeff γ * (-Complex.I) ^ γ.degree * partialDerivVec 𝕜 (MultiIndex.equivFinsupp.symm γ) f x

/-- Defining sum formula for `MvPolynomial.negIDiffOp`. -/
theorem negIDiffOp_def (P : MvPolynomial (Fin d) ℂ) (f : (Fin d → 𝕜) → ℂ) (x : Fin d → 𝕜) :
    negIDiffOp 𝕜 P f x =
      ∑ γ ∈ P.support, P.coeff γ * (-Complex.I) ^ γ.degree *
        partialDerivVec 𝕜 (MultiIndex.equivFinsupp.symm γ) f x :=
  rfl

private lemma negIDiffOp_eq_sum_of_support_subset {P : MvPolynomial (Fin d) ℂ}
    {S : Finset (Fin d →₀ ℕ)} (hS : P.support ⊆ S) (f : (Fin d → 𝕜) → ℂ) (x : Fin d → 𝕜) :
    negIDiffOp 𝕜 P f x =
      ∑ γ ∈ S, P.coeff γ * (-Complex.I) ^ γ.degree *
        partialDerivVec 𝕜 (MultiIndex.equivFinsupp.symm γ) f x := by
  rw [negIDiffOp_def]
  refine Finset.sum_subset hS fun γ _ hnot ↦ ?_
  rw [notMem_support_iff.mp hnot, zero_mul, zero_mul]

/-- The zero polynomial gives the zero differential operator. -/
@[simp]
theorem negIDiffOp_zero (f : (Fin d → 𝕜) → ℂ) (x : Fin d → 𝕜) :
    negIDiffOp 𝕜 (0 : MvPolynomial (Fin d) ℂ) f x = 0 := by
  simp [negIDiffOp_def]

/-- Evaluation of `MvPolynomial.negIDiffOp` on a single monomial `monomial γ a`. -/
@[simp]
theorem negIDiffOp_monomial (γ : Fin d →₀ ℕ) (a : ℂ) (f : (Fin d → 𝕜) → ℂ) (x : Fin d → 𝕜) :
    negIDiffOp 𝕜 (monomial γ a) f x =
      a * (-Complex.I) ^ γ.degree * partialDerivVec 𝕜 (MultiIndex.equivFinsupp.symm γ) f x := by
  rw [negIDiffOp_eq_sum_of_support_subset 𝕜 support_monomial_subset, Finset.sum_singleton,
    coeff_monomial, ite_eq_left rfl]

/-- A constant polynomial `C a` acts by scalar multiplication by `a`. -/
@[simp]
theorem negIDiffOp_C (a : ℂ) (f : (Fin d → 𝕜) → ℂ) (x : Fin d → 𝕜) :
    negIDiffOp 𝕜 (C a) f x = a * f x := by
  rw [← monomial_zero', negIDiffOp_monomial]
  have h0 : MultiIndex.equivFinsupp.symm (0 : Fin d →₀ ℕ) = 0 := by
    ext j; simp
  simp [h0]

/-- The unit polynomial `1` acts as the identity operator. -/
@[simp]
theorem negIDiffOp_one (f : (Fin d → 𝕜) → ℂ) (x : Fin d → 𝕜) :
    negIDiffOp 𝕜 (1 : MvPolynomial (Fin d) ℂ) f x = f x := by
  simpa using negIDiffOp_C 𝕜 1 f x

/-- A coordinate indeterminate `X j` acts as `-Complex.I * ∂_j`. -/
@[simp]
theorem negIDiffOp_X (j : Fin d) (f : (Fin d → 𝕜) → ℂ) (x : Fin d → 𝕜) :
    negIDiffOp 𝕜 (X j) f x =
      -Complex.I * partialDerivVec 𝕜 (Pi.single j 1) f x := by
  rw [X, negIDiffOp_monomial]
  have hs : MultiIndex.equivFinsupp.symm (Finsupp.single j 1) = Pi.single j 1 := by
    ext i
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  have hd : (Finsupp.single j 1 : Fin d →₀ ℕ).degree = 1 := by
    simp [Finsupp.degree_eq_sum]
  rw [hs, hd, pow_one, one_mul]

/-- Additivity of `MvPolynomial.negIDiffOp` in the polynomial symbol. -/
@[simp]
theorem negIDiffOp_add (P Q : MvPolynomial (Fin d) ℂ) (f : (Fin d → 𝕜) → ℂ) (x : Fin d → 𝕜) :
    negIDiffOp 𝕜 (P + Q) f x = negIDiffOp 𝕜 P f x + negIDiffOp 𝕜 Q f x := by
  classical
  rw [negIDiffOp_eq_sum_of_support_subset 𝕜 support_add,
    negIDiffOp_eq_sum_of_support_subset 𝕜 Finset.subset_union_left,
    negIDiffOp_eq_sum_of_support_subset 𝕜 Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  ring

/-- Scalar linearity of `MvPolynomial.negIDiffOp` in the polynomial symbol. -/
@[simp]
theorem negIDiffOp_smul (c : ℂ) (P : MvPolynomial (Fin d) ℂ) (f : (Fin d → 𝕜) → ℂ)
    (x : Fin d → 𝕜) :
    negIDiffOp 𝕜 (c • P) f x = c * negIDiffOp 𝕜 P f x := by
  have hsub : (c • P).support ⊆ P.support := by
    intro γ hγ
    rw [mem_support_iff, coeff_smul, smul_eq_mul] at hγ
    exact mem_support_iff.mpr (right_ne_zero_of_mul hγ)
  rw [negIDiffOp_eq_sum_of_support_subset 𝕜 hsub, negIDiffOp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [coeff_smul, smul_eq_mul]
  ring

/-- Negation linearity of `MvPolynomial.negIDiffOp` in the polynomial symbol. -/
@[simp]
theorem negIDiffOp_neg (P : MvPolynomial (Fin d) ℂ) (f : (Fin d → 𝕜) → ℂ) (x : Fin d → 𝕜) :
    negIDiffOp 𝕜 (-P) f x = -negIDiffOp 𝕜 P f x := by
  rw [← neg_one_smul ℂ P, negIDiffOp_smul, neg_one_mul]

/-- Subtraction linearity of `MvPolynomial.negIDiffOp` in the polynomial symbol. -/
@[simp]
theorem negIDiffOp_sub (P Q : MvPolynomial (Fin d) ℂ) (f : (Fin d → 𝕜) → ℂ) (x : Fin d → 𝕜) :
    negIDiffOp 𝕜 (P - Q) f x = negIDiffOp 𝕜 P f x - negIDiffOp 𝕜 Q f x := by
  rw [sub_eq_add_neg, negIDiffOp_add, negIDiffOp_neg, ← sub_eq_add_neg]

/-- Finite-sum linearity of `MvPolynomial.negIDiffOp` in the polynomial symbol. -/
@[simp]
theorem negIDiffOp_sum {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (Fin d) ℂ)
    (f : (Fin d → 𝕜) → ℂ) (x : Fin d → 𝕜) :
    negIDiffOp 𝕜 (∑ i ∈ s, P i) f x = ∑ i ∈ s, negIDiffOp 𝕜 (P i) f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => simp [Finset.sum_insert his, ih]

private lemma degree_symm_le_totalDegree {P : MvPolynomial (Fin d) ℂ} {γ : Fin d →₀ ℕ}
    (hγ : γ ∈ P.support) :
    (MultiIndex.equivFinsupp.symm γ).degree ≤ P.totalDegree := by
  rw [MultiIndex.equivFinsupp_def, Equiv.symm_symm, MultiIndex.degree_equivFunOnFinite]
  exact le_totalDegree hγ

/-- Additivity of `MvPolynomial.negIDiffOp 𝕜 P` in the function argument at any point where
`f` and `g` are `ContDiffAt 𝕜 P.totalDegree`. -/
theorem negIDiffOp_add_fun (P : MvPolynomial (Fin d) ℂ) {f g : (Fin d → 𝕜) → ℂ} {x : Fin d → 𝕜}
    (hf : ContDiffAt 𝕜 P.totalDegree f x) (hg : ContDiffAt 𝕜 P.totalDegree g x) :
    negIDiffOp 𝕜 P (f + g) x = negIDiffOp 𝕜 P f x + negIDiffOp 𝕜 P g x := by
  rw [negIDiffOp_def, negIDiffOp_def, negIDiffOp_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hle : ((MultiIndex.equivFinsupp.symm γ).degree : WithTop ℕ∞) ≤ P.totalDegree := by
    exact_mod_cast degree_symm_le_totalDegree hγ
  rw [partialDerivVec_add (hf.of_le hle) (hg.of_le hle), mul_add]

/-- Subtraction linearity of `MvPolynomial.negIDiffOp 𝕜 P` in the function argument at any point
where `f` and `g` are `ContDiffAt 𝕜 P.totalDegree`. -/
theorem negIDiffOp_sub_fun (P : MvPolynomial (Fin d) ℂ) {f g : (Fin d → 𝕜) → ℂ} {x : Fin d → 𝕜}
    (hf : ContDiffAt 𝕜 P.totalDegree f x) (hg : ContDiffAt 𝕜 P.totalDegree g x) :
    negIDiffOp 𝕜 P (f - g) x = negIDiffOp 𝕜 P f x - negIDiffOp 𝕜 P g x := by
  have hg' : ContDiffAt 𝕜 P.totalDegree (-g) x := hg.neg
  rw [sub_eq_add_neg, negIDiffOp_add_fun 𝕜 P hf hg']
  have hneg : negIDiffOp 𝕜 P (-g) x = -negIDiffOp 𝕜 P g x := by
    simp [negIDiffOp_def, Finset.sum_neg_distrib]
  rw [hneg, ← sub_eq_add_neg]

/-- Complex scalar linearity of `MvPolynomial.negIDiffOp 𝕜 P` in the function argument at any
point where `f` is `ContDiffAt 𝕜 P.totalDegree`. -/
theorem negIDiffOp_smul_fun (P : MvPolynomial (Fin d) ℂ) (c : ℂ) {f : (Fin d → 𝕜) → ℂ}
    {x : Fin d → 𝕜} (hf : ContDiffAt 𝕜 P.totalDegree f x) :
    negIDiffOp 𝕜 P (c • f) x = c * negIDiffOp 𝕜 P f x := by
  rw [negIDiffOp_def, negIDiffOp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hle : ((MultiIndex.equivFinsupp.symm γ).degree : WithTop ℕ∞) ≤ P.totalDegree := by
    exact_mod_cast degree_symm_le_totalDegree hγ
  have hsmul : c • f = fun y ↦ c * f y := rfl
  rw [hsmul, MultiIndex.partialDerivVec_const_mul c (hf.of_le hle)]
  ring

/-- Global smoothness preservation: `MvPolynomial.negIDiffOp 𝕜 P` maps `ContDiff 𝕜 ⊤` functions to
`ContDiff 𝕜 ⊤` functions. -/
theorem contDiff_negIDiffOp (P : MvPolynomial (Fin d) ℂ) {f : (Fin d → 𝕜) → ℂ}
    (hf : ContDiff 𝕜 ⊤ f) :
    ContDiff 𝕜 ⊤ (negIDiffOp 𝕜 P f) := by
  have hfun : negIDiffOp 𝕜 P f =
      fun x ↦ ∑ γ ∈ P.support, P.coeff γ * (-Complex.I) ^ γ.degree *
        partialDerivVec 𝕜 (MultiIndex.equivFinsupp.symm γ) f x :=
    rfl
  rw [hfun]
  exact ContDiff.sum fun γ _ ↦
    contDiff_const.mul (hf.partialDerivVec_top (MultiIndex.equivFinsupp.symm γ))

end OperatorBasic

/-! ### Section 2: Multiplicativity and Smooth Function Operator Algebra -/

section OperatorComposition

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
  {d : ℕ}

private lemma negIDiffOp_X_mul (j : Fin d) (Q : MvPolynomial (Fin d) ℂ) {f : (Fin d → 𝕜) → ℂ}
    (hf : ContDiff 𝕜 ⊤ f) (x : Fin d → 𝕜) :
    negIDiffOp 𝕜 (X j * Q) f x = negIDiffOp 𝕜 (X j) (negIDiffOp 𝕜 Q f) x := by
  induction Q using MvPolynomial.induction_on' with
  | monomial γ a =>
    have hmon_mul : (X j : MvPolynomial (Fin d) ℂ) * monomial γ a =
        monomial (Finsupp.single j 1 + γ) a := by
      rw [X, monomial_mul_monomial, one_mul]
    have hQf : negIDiffOp 𝕜 (monomial γ a) f =
        fun y ↦ a * (-Complex.I) ^ γ.degree *
          partialDerivVec 𝕜 (MultiIndex.equivFinsupp.symm γ) f y := by
      ext y
      exact negIDiffOp_monomial 𝕜 γ a f y
    have hcd_p : ContDiff 𝕜 ⊤ (partialDerivVec 𝕜 (MultiIndex.equivFinsupp.symm γ) f) :=
      hf.partialDerivVec_top (MultiIndex.equivFinsupp.symm γ)
    rw [hmon_mul, negIDiffOp_monomial, negIDiffOp_X, hQf,
      MultiIndex.partialDerivVec_const_mul _ (hcd_p.contDiffAt.of_le le_top)]
    have hsymm : MultiIndex.equivFinsupp.symm (Finsupp.single j 1 + γ) =
        Pi.single j 1 + MultiIndex.equivFinsupp.symm γ := by
      ext i
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij]
    have hdeg : (Finsupp.single j 1 + γ).degree = γ.degree + 1 := by
      rw [map_add, Finsupp.degree_eq_sum, Fintype.sum_eq_single j (fun i hij ↦ by simp [hij]),
        Finsupp.single_eq_same, add_comm]
    have hadd_idx :
        partialDerivVec 𝕜 (Pi.single j 1 + MultiIndex.equivFinsupp.symm γ) f x =
          partialDerivVec 𝕜 (Pi.single j 1)
            (partialDerivVec 𝕜 (MultiIndex.equivFinsupp.symm γ) f) x :=
      MultiIndex.partialDerivVec_add_index (Pi.single j 1) (MultiIndex.equivFinsupp.symm γ)
        (hf.contDiffAt.of_le le_top)
    rw [hsymm, hdeg, pow_succ, hadd_idx]
    ring
  | add Q₁ Q₂ h₁ h₂ =>
    have hsum_fun : negIDiffOp 𝕜 (Q₁ + Q₂) f = negIDiffOp 𝕜 Q₁ f + negIDiffOp 𝕜 Q₂ f := by
      ext y
      exact negIDiffOp_add 𝕜 Q₁ Q₂ f y
    have hcd₁ :
        ContDiffAt 𝕜 (MultiIndex.degree (Pi.single j 1 : MultiIndex d)) (negIDiffOp 𝕜 Q₁ f) x :=
      (contDiff_negIDiffOp 𝕜 Q₁ hf).contDiffAt.of_le le_top
    have hcd₂ :
        ContDiffAt 𝕜 (MultiIndex.degree (Pi.single j 1 : MultiIndex d)) (negIDiffOp 𝕜 Q₂ f) x :=
      (contDiff_negIDiffOp 𝕜 Q₂ hf).contDiffAt.of_le le_top
    rw [mul_add, negIDiffOp_add, h₁, h₂, negIDiffOp_X, negIDiffOp_X, negIDiffOp_X, hsum_fun,
      partialDerivVec_add hcd₁ hcd₂, mul_add]

/-- **Multiplicativity / composition of `negIDiffOp`.** For polynomials `P, Q` and any smooth
function `f` (`ContDiff 𝕜 ⊤ f`), `(P * Q)(-iD) f(x) = P(-iD) (Q(-iD) f)(x)`. -/
theorem negIDiffOp_mul (P Q : MvPolynomial (Fin d) ℂ) {f : (Fin d → 𝕜) → ℂ}
    (hf : ContDiff 𝕜 ⊤ f) (x : Fin d → 𝕜) :
    negIDiffOp 𝕜 (P * Q) f x = negIDiffOp 𝕜 P (negIDiffOp 𝕜 Q f) x := by
  induction P using MvPolynomial.induction_on generalizing Q f x with
  | C a =>
    have hCa : C a * Q = a • Q := (smul_eq_C_mul Q a).symm
    rw [hCa, negIDiffOp_smul, negIDiffOp_C]
  | add P₁ P₂ h₁ h₂ =>
    rw [add_mul, negIDiffOp_add, negIDiffOp_add, h₁ Q hf x, h₂ Q hf x]
  | mul_X P' j hP' =>
    have hXjQ : negIDiffOp 𝕜 (X j * Q) f = negIDiffOp 𝕜 (X j) (negIDiffOp 𝕜 Q f) := by
      ext y
      exact negIDiffOp_X_mul 𝕜 j Q hf y
    have hP'Xj : negIDiffOp 𝕜 (P' * X j) (negIDiffOp 𝕜 Q f) x =
        negIDiffOp 𝕜 P' (negIDiffOp 𝕜 (X j) (negIDiffOp 𝕜 Q f)) x :=
      hP' (X j) (contDiff_negIDiffOp 𝕜 Q hf) x
    rw [mul_assoc, hP' (X j * Q) hf x, hXjQ, ← hP'Xj]

end OperatorComposition

section OperatorAlgebra

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {d : ℕ}

/-- The $\mathbb{C}$-submodule of smooth (`ContDiff 𝕜 ⊤`) complex-valued functions on
`Fin d → 𝕜`. -/
def smoothFunSubmodule (d : ℕ) : Submodule ℂ ((Fin d → 𝕜) → ℂ) where
  carrier := {f | ContDiff 𝕜 ⊤ f}
  add_mem' {f g} hf hg := by
    change ContDiff 𝕜 ⊤ fun x ↦ f x + g x
    exact hf.add hg
  zero_mem' := by
    change ContDiff 𝕜 ⊤ fun _ ↦ (0 : ℂ)
    exact contDiff_const
  smul_mem' c f hf := by
    change ContDiff 𝕜 ⊤ fun x ↦ c * f x
    exact contDiff_const.mul hf

/-- Membership in `MvPolynomial.smoothFunSubmodule 𝕜 d` is `ContDiff 𝕜 ⊤`. -/
@[simp, grind =]
theorem mem_smoothFunSubmodule_iff {f : (Fin d → 𝕜) → ℂ} :
    f ∈ smoothFunSubmodule 𝕜 d ↔ ContDiff 𝕜 ⊤ f :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Bundled $\mathbb{C}$-linear operator `P(-iD)` on `MvPolynomial.smoothFunSubmodule 𝕜 d`. -/
noncomputable def negIDiffOpLM (P : MvPolynomial (Fin d) ℂ) :
    smoothFunSubmodule 𝕜 d →ₗ[ℂ] smoothFunSubmodule 𝕜 d where
  toFun f := ⟨negIDiffOp 𝕜 P f.1,
    (mem_smoothFunSubmodule_iff 𝕜).mpr
      (contDiff_negIDiffOp 𝕜 P ((mem_smoothFunSubmodule_iff 𝕜).mp f.2))⟩
  map_add' f g := by
    ext x
    exact negIDiffOp_add_fun 𝕜 P
      (((mem_smoothFunSubmodule_iff 𝕜).mp f.2).contDiffAt (x := x) |>.of_le le_top)
      (((mem_smoothFunSubmodule_iff 𝕜).mp g.2).contDiffAt (x := x) |>.of_le le_top)
  map_smul' c f := by
    ext x
    exact negIDiffOp_smul_fun 𝕜 P c
      (((mem_smoothFunSubmodule_iff 𝕜).mp f.2).contDiffAt (x := x) |>.of_le le_top)

/-- Underlying function of `MvPolynomial.negIDiffOpLM 𝕜 P f`. -/
@[simp]
theorem coe_negIDiffOpLM_apply (P : MvPolynomial (Fin d) ℂ) (f : smoothFunSubmodule 𝕜 d) :
    (negIDiffOpLM 𝕜 P f : (Fin d → 𝕜) → ℂ) = negIDiffOp 𝕜 P f.1 :=
  rfl

/-- Bundled $\mathbb{C}$-algebra homomorphism sending a polynomial `P : MvPolynomial (Fin d) ℂ` to
the constant-coefficient differential operator `P(-iD)` on `smoothFunSubmodule 𝕜 d`. -/
noncomputable def negIDiffOpAlgHom [IsRCLikeNormedField 𝕜] (d : ℕ) :
    MvPolynomial (Fin d) ℂ →ₐ[ℂ] Module.End ℂ (smoothFunSubmodule 𝕜 d) where
  toFun := negIDiffOpLM 𝕜
  map_one' := by ext f x; exact negIDiffOp_one 𝕜 f.1 x
  map_mul' P Q := by
    ext f x
    exact negIDiffOp_mul 𝕜 P Q (mem_smoothFunSubmodule_iff 𝕜 |>.mp f.2) x
  map_zero' := by ext f x; exact negIDiffOp_zero 𝕜 f.1 x
  map_add' P Q := by ext f x; exact negIDiffOp_add 𝕜 P Q f.1 x
  commutes' c := by ext f x; exact negIDiffOp_C 𝕜 c f.1 x

/-- Evaluation of `MvPolynomial.negIDiffOpAlgHom` as `MvPolynomial.negIDiffOpLM`. -/
@[simp]
theorem negIDiffOpAlgHom_apply [IsRCLikeNormedField 𝕜] (d : ℕ) (P : MvPolynomial (Fin d) ℂ) :
    negIDiffOpAlgHom 𝕜 d P = negIDiffOpLM 𝕜 P :=
  rfl

/-- Underlying function of `MvPolynomial.negIDiffOpAlgHom 𝕜 d P f`. -/
@[simp]
theorem coe_negIDiffOpAlgHom_apply [IsRCLikeNormedField 𝕜] (d : ℕ) (P : MvPolynomial (Fin d) ℂ)
    (f : smoothFunSubmodule 𝕜 d) :
    (negIDiffOpAlgHom 𝕜 d P f : (Fin d → 𝕜) → ℂ) = negIDiffOp 𝕜 P f.1 :=
  rfl

end OperatorAlgebra

/-! ### Section 3: Exponential-Polynomial Shift Theorem -/

section ExpShift

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
  {d : ℕ}

private lemma negIDiffOp_X_expDot_mul_polyEvalFun (j : Fin d) (x₀ : Fin d → ℂ)
    (p : MvPolynomial (Fin d) ℂ) (x : Fin d → 𝕜) :
    negIDiffOp 𝕜 (X j) (fun y ↦ Complex.expDot x₀ 𝕜 y * polyEvalFun 𝕜 p y) x =
      Complex.expDot x₀ 𝕜 x * negIDiffOp 𝕜 (taylor x₀ (X j)) (polyEvalFun 𝕜 p) x := by
  have he : ContDiffAt 𝕜 (MultiIndex.degree (Pi.single j 1 : MultiIndex d))
      (Complex.expDot x₀ 𝕜) x :=
    (Complex.contDiff_expDot x₀ 𝕜).contDiffAt.of_le le_top
  have hp : ContDiffAt 𝕜 (MultiIndex.degree (Pi.single j 1 : MultiIndex d))
      (polyEvalFun 𝕜 p) x :=
    (contDiff_polyEvalFun 𝕜 p).contDiffAt.of_le le_top
  have h0 : partialDerivVec 𝕜 (0 : MultiIndex d) (Complex.expDot x₀ 𝕜) x =
      Complex.expDot x₀ 𝕜 x := partialDerivVec_zero _ x
  have h1 : partialDerivVec 𝕜 (Pi.single j 1 : MultiIndex d) (Complex.expDot x₀ 𝕜) x =
      Complex.I * x₀ j * Complex.expDot x₀ 𝕜 x := by
    rw [Complex.partialDerivVec_expDot, MultiIndex.degree_single, pow_one,
      MultiIndex.monomial_single, pow_one]
  have hiic : MultiIndex.iicFinset (Pi.single j 1 : MultiIndex d) = {0, Pi.single j 1} := by
    ext β
    simp only [MultiIndex.mem_iicFinset_iff, Finset.mem_insert, Finset.mem_singleton,
      MultiIndex.le_iff]
    constructor
    · intro hle
      by_cases hβj : β j = 0
      · left
        ext i
        rcases eq_or_ne i j with rfl | hij
        · exact hβj
        · exact Nat.eq_zero_of_le_zero (by simpa [hij] using hle i)
      · right
        have hβj1 : β j = 1 := by
          have := hle j
          simp only [Pi.single_eq_same] at this
          omega
        ext i
        rcases eq_or_ne i j with rfl | hij
        · simp [hβj1]
        · have hi0 : β i = 0 := Nat.eq_zero_of_le_zero (by simpa [hij] using hle i)
          simp [hij, hi0]
    · rintro (rfl | rfl) <;> intro i
      · exact Nat.zero_le _
      · exact le_rfl
  have hne0 : (0 : MultiIndex d) ≠ Pi.single j 1 := by
    intro h
    have hj := congr_fun h j
    simp at hj
  have hsub0 : (Pi.single j 1 : MultiIndex d) - 0 = Pi.single j 1 := by
    ext i; simp
  have hsub1 : (Pi.single j 1 : MultiIndex d) - Pi.single j 1 = 0 := by
    ext i; simp
  rw [negIDiffOp_X, MultiIndex.partialDerivVec_fun_mul (Pi.single j 1) he hp, hiic,
    Finset.sum_pair hne0, MultiIndex.choose_zero_right, MultiIndex.choose_self,
    Nat.cast_one, one_mul, one_mul, hsub0, hsub1, h0, h1, partialDerivVec_zero,
    taylor_X, negIDiffOp_add, negIDiffOp_X, negIDiffOp_C]
  have hI : (-Complex.I) * Complex.I = 1 := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  linear_combination (x₀ j * Complex.expDot x₀ 𝕜 x * polyEvalFun 𝕜 p x) * hI

/-- **Exponential-polynomial shift theorem.** Applying `P(-iD)` to an exponential-polynomial
product `y ↦ exp(i x₀ · y) p(y)` factors out `exp(i x₀ · x)` and shifts the symbol `P` to
`MvPolynomial.taylor x₀ P` (`P(X + x₀)`):
`P(-iD)(e^{i x₀ · y} p(y))(x) = e^{i x₀ · x} (P(X + x₀)(-iD) p)(x)`. -/
theorem negIDiffOp_expDot_mul_polyEvalFun (P : MvPolynomial (Fin d) ℂ) (x₀ : Fin d → ℂ)
    (p : MvPolynomial (Fin d) ℂ) (x : Fin d → 𝕜) :
    negIDiffOp 𝕜 P (fun y ↦ Complex.expDot x₀ 𝕜 y * polyEvalFun 𝕜 p y) x =
      Complex.expDot x₀ 𝕜 x * negIDiffOp 𝕜 (taylor x₀ P) (polyEvalFun 𝕜 p) x := by
  induction P using MvPolynomial.induction_on generalizing p x with
  | C a =>
    rw [taylor_C, negIDiffOp_C, negIDiffOp_C]
    ring
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, negIDiffOp_add, negIDiffOp_add, h₁ p x, h₂ p x, mul_add]
  | mul_X P' j hP' =>
    have hcd_prod : ContDiff 𝕜 ⊤ (fun y ↦ Complex.expDot x₀ 𝕜 y * polyEvalFun 𝕜 p y) :=
      (Complex.contDiff_expDot x₀ 𝕜).mul (contDiff_polyEvalFun 𝕜 p)
    have hcd_p : ContDiff 𝕜 ⊤ (polyEvalFun 𝕜 p) := contDiff_polyEvalFun 𝕜 p
    have hX_step : negIDiffOp 𝕜 (X j) (fun y ↦ Complex.expDot x₀ 𝕜 y * polyEvalFun 𝕜 p y) =
        fun y ↦ Complex.expDot x₀ 𝕜 y *
          polyEvalFun 𝕜 (-Complex.I • pderiv j p + x₀ j • p) y := by
      ext y
      rw [negIDiffOp_X_expDot_mul_polyEvalFun 𝕜 j x₀ p y, taylor_X, negIDiffOp_add,
        negIDiffOp_X, negIDiffOp_C]
      have hp1 : partialDerivVec 𝕜 (Pi.single j 1) (polyEvalFun 𝕜 p) y =
          polyEvalFun 𝕜 (pderiv j p) y := by
        have h1 : (Pi.single j 1 : MultiIndex d) = Pi.single j 1 + 0 := (add_zero _).symm
        rw [h1, partialDerivVec_single_add j 0 (hcd_p.contDiffAt.of_le le_top)]
        have h0 : partialDerivVec 𝕜 (0 : MultiIndex d) (polyEvalFun 𝕜 p) = polyEvalFun 𝕜 p := by
          ext z
          exact partialDerivVec_zero _ z
        rw [h0, fderiv_polyEvalFun_single]
      rw [hp1, polyEvalFun_add, polyEvalFun_smul, polyEvalFun_smul]
    have hX_poly : negIDiffOp 𝕜 (taylor x₀ (X j)) (polyEvalFun 𝕜 p) =
        polyEvalFun 𝕜 (-Complex.I • pderiv j p + x₀ j • p) := by
      ext y
      rw [taylor_X, negIDiffOp_add, negIDiffOp_X, negIDiffOp_C]
      have hp1 : partialDerivVec 𝕜 (Pi.single j 1) (polyEvalFun 𝕜 p) y =
          polyEvalFun 𝕜 (pderiv j p) y := by
        have h1 : (Pi.single j 1 : MultiIndex d) = Pi.single j 1 + 0 := (add_zero _).symm
        rw [h1, partialDerivVec_single_add j 0 (hcd_p.contDiffAt.of_le le_top)]
        have h0 : partialDerivVec 𝕜 (0 : MultiIndex d) (polyEvalFun 𝕜 p) = polyEvalFun 𝕜 p := by
          ext z
          exact partialDerivVec_zero _ z
        rw [h0, fderiv_polyEvalFun_single]
      rw [hp1, polyEvalFun_add, polyEvalFun_smul, polyEvalFun_smul]
    rw [negIDiffOp_mul 𝕜 P' (X j) hcd_prod x, hX_step, hP' _ x, map_mul,
      negIDiffOp_mul 𝕜 (taylor x₀ P') (taylor x₀ (X j)) hcd_p x, hX_poly]

/-- **Taylor-monomial expansion of `negIDiffOp`.** For any multi-index `α : MultiIndex d`,
applying `(taylor x₀ P)(-iD)` to the monomial `X^α` expands over `γ ≤ α` with coefficients
`(-i)^{|α - γ|} * (α.choose γ) * (∂^{α - γ} P)(x₀)`, directly matching the entries of the
upper-triangular differential operator matrix on bounded-degree polynomial spaces. -/
theorem negIDiffOp_taylor_monomial (P : MvPolynomial (Fin d) ℂ) (x₀ : Fin d → ℂ)
    (α : MultiIndex d) (x : Fin d → 𝕜) :
    negIDiffOp 𝕜 (taylor x₀ P) (polyEvalFun 𝕜 (monomial (MultiIndex.equivFinsupp α) 1)) x =
      ∑ γ ∈ MultiIndex.iicFinset α,
        (-Complex.I) ^ (α - γ).degree * (α.choose γ : ℂ) *
          partialDerivVec ℂ (α - γ) (polyEvalFun ℂ P) x₀ *
            polyEvalFun 𝕜 (monomial (MultiIndex.equivFinsupp γ) 1) x := by
  let S : Finset (Fin d →₀ ℕ) :=
    (taylor x₀ P).support ∪ (MultiIndex.iicFinset α).map MultiIndex.equivFinsupp.toEmbedding
  have hsub_supp : (taylor x₀ P).support ⊆ S := Finset.subset_union_left
  rw [negIDiffOp_eq_sum_of_support_subset 𝕜 hsub_supp]
  have hzero_outside :
      ∀ β ∈ S, β ∉ (MultiIndex.iicFinset α).map MultiIndex.equivFinsupp.toEmbedding →
        (taylor x₀ P).coeff β * (-Complex.I) ^ β.degree *
          partialDerivVec 𝕜 (MultiIndex.equivFinsupp.symm β)
            (polyEvalFun 𝕜 (monomial (MultiIndex.equivFinsupp α) 1)) x = 0 := by
    intro β _ hnot
    have hnot_le : ¬ MultiIndex.equivFinsupp.symm β ≤ α := by
      intro hle
      apply hnot
      rw [Finset.mem_map]
      exact ⟨MultiIndex.equivFinsupp.symm β, MultiIndex.mem_iicFinset_iff.mpr hle, by simp⟩
    rw [partialDerivVec_polyEvalFun_monomial_equiv,
      MultiIndex.choose_eq_zero_of_not_le hnot_le, Nat.cast_zero, mul_zero, zero_mul, mul_zero]
  rw [← Finset.sum_subset Finset.subset_union_right hzero_outside, Finset.sum_map]
  have hsum_beta :
      (∑ β ∈ MultiIndex.iicFinset α,
        (taylor x₀ P).coeff (MultiIndex.equivFinsupp β) *
          (-Complex.I) ^ (MultiIndex.equivFinsupp β).degree *
          partialDerivVec 𝕜 (MultiIndex.equivFinsupp.symm (MultiIndex.equivFinsupp β))
            (polyEvalFun 𝕜 (monomial (MultiIndex.equivFinsupp α) 1)) x) =
      ∑ β ∈ MultiIndex.iicFinset α,
        (-Complex.I) ^ β.degree * (α.choose (α - β) : ℂ) *
          partialDerivVec ℂ β (polyEvalFun ℂ P) x₀ *
            polyEvalFun 𝕜 (monomial (MultiIndex.equivFinsupp (α - β)) 1) x := by
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβle : β ≤ α := MultiIndex.mem_iicFinset_iff.mp hβ
    have hdeg_eq : (MultiIndex.equivFinsupp β).degree = β.degree := by
      rw [Finsupp.degree_eq_sum, MultiIndex.degree_def]
      rfl
    have hp_x₀ : partialDerivVec ℂ β (polyEvalFun ℂ P) x₀ =
        (β.factorial : ℂ) * eval x₀ (hasseDeriv (MultiIndex.equivFinsupp β) P) := by
      rw [partialDerivVec_polyEvalFun, polyEvalFun_def]
      rfl
    have hchoose_symm : α.choose β = α.choose (α - β) := by
      simp only [MultiIndex.choose_def, Pi.sub_apply]
      exact Finset.prod_congr rfl fun j _ ↦ (Nat.choose_symm (hβle j)).symm
    rw [Equiv.symm_apply_apply, coeff_taylor, hdeg_eq,
      partialDerivVec_polyEvalFun_monomial_equiv, polyEvalFun_monomial_equivFinsupp, one_mul,
      one_mul, hp_x₀, hchoose_symm]
    ring
  change (∑ β ∈ MultiIndex.iicFinset α,
      (taylor x₀ P).coeff (MultiIndex.equivFinsupp β) *
        (-Complex.I) ^ (MultiIndex.equivFinsupp β).degree *
        partialDerivVec 𝕜 (MultiIndex.equivFinsupp.symm (MultiIndex.equivFinsupp β))
          (polyEvalFun 𝕜 (monomial (MultiIndex.equivFinsupp α) 1)) x) = _
  rw [hsum_beta]
  refine Finset.sum_bij (fun β _ ↦ α - β) ?_ ?_ ?_ ?_
  · intro β _
    exact MultiIndex.mem_iicFinset_iff.mpr fun j ↦ Nat.sub_le (α j) (β j)
  · intro β₁ hβ₁ β₂ hβ₂ heq
    have h1 := MultiIndex.sub_sub_self (MultiIndex.mem_iicFinset_iff.mp hβ₁)
    have h2 := MultiIndex.sub_sub_self (MultiIndex.mem_iicFinset_iff.mp hβ₂)
    rw [← h1, ← h2, heq]
  · intro γ hγ
    refine ⟨α - γ, MultiIndex.mem_iicFinset_iff.mpr fun j ↦ Nat.sub_le (α j) (γ j), ?_⟩
    exact MultiIndex.sub_sub_self (MultiIndex.mem_iicFinset_iff.mp hγ)
  · intro β hβ
    rw [MultiIndex.sub_sub_self (MultiIndex.mem_iicFinset_iff.mp hβ)]

end ExpShift

/-! ### Section 4: 2D Laplace and Helmholtz Witnesses -/

section Witnesses

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- 2D Laplace characteristic polynomial $P_1(X_0, X_1) = -X_0^2 - X_1^2$, so that
$P_1(-iD) = -(-i \partial_0)^2 - (-i \partial_1)^2 = \partial_0^2 + \partial_1^2 = \Delta$. -/
noncomputable def laplace2D : MvPolynomial (Fin 2) ℂ :=
  -X 0 ^ 2 - X 1 ^ 2

/-- 2D Helmholtz characteristic polynomial $P_5(X_0, X_1) = -X_0^2 - X_1^2 - 1$, corresponding to
$P_5(-iD) = \Delta - 1$. -/
noncomputable def helmholtz2D : MvPolynomial (Fin 2) ℂ :=
  -X 0 ^ 2 - X 1 ^ 2 - 1

private lemma negIDiffOp_X_sq {d : ℕ} (j : Fin d) {f : (Fin d → 𝕜) → ℂ} (hf : ContDiff 𝕜 ⊤ f)
    (x : Fin d → 𝕜) :
    negIDiffOp 𝕜 (X j ^ 2) f x =
      -partialDerivVec 𝕜 (Pi.single j 1) (partialDerivVec 𝕜 (Pi.single j 1) f) x := by
  have hXf : negIDiffOp 𝕜 (X j) f =
      fun y ↦ -Complex.I * partialDerivVec 𝕜 (Pi.single j 1) f y := by
    ext y
    exact negIDiffOp_X 𝕜 j f y
  have hcd_p : ContDiff 𝕜 ⊤ (partialDerivVec 𝕜 (Pi.single j 1) f) :=
    hf.partialDerivVec_top (Pi.single j 1)
  rw [sq, negIDiffOp_mul 𝕜 (X j) (X j) hf x, negIDiffOp_X, hXf,
    MultiIndex.partialDerivVec_const_mul _ (hcd_p.contDiffAt.of_le le_top)]
  have hI : (-Complex.I) * (-Complex.I) = -1 := by
    rw [neg_mul_neg, Complex.I_mul_I]
  linear_combination partialDerivVec 𝕜 (Pi.single j 1) (partialDerivVec 𝕜 (Pi.single j 1) f) x * hI

private lemma partialDerivVec_single_polyEvalFun {d : ℕ} (j : Fin d)
    (p : MvPolynomial (Fin d) ℂ) :
    partialDerivVec 𝕜 (Pi.single j 1) (polyEvalFun 𝕜 p) = polyEvalFun 𝕜 (pderiv j p) := by
  ext y
  have hcd_p : ContDiff 𝕜 ⊤ (polyEvalFun 𝕜 p) := contDiff_polyEvalFun 𝕜 p
  have h1 : (Pi.single j 1 : MultiIndex d) = Pi.single j 1 + 0 := (add_zero _).symm
  rw [h1, partialDerivVec_single_add j 0 (hcd_p.contDiffAt.of_le le_top)]
  have h0 : partialDerivVec 𝕜 (0 : MultiIndex d) (polyEvalFun 𝕜 p) = polyEvalFun 𝕜 p := by
    ext z
    exact partialDerivVec_zero _ z
  rw [h0, fderiv_polyEvalFun_single]

private lemma negIDiffOp_laplace2D_polyEvalFun (p : MvPolynomial (Fin 2) ℂ) (x : Fin 2 → 𝕜) :
    negIDiffOp 𝕜 laplace2D (polyEvalFun 𝕜 p) x =
      polyEvalFun 𝕜 (pderiv 0 (pderiv 0 p) + pderiv 1 (pderiv 1 p)) x := by
  have hcd_p : ContDiff 𝕜 ⊤ (polyEvalFun 𝕜 p) := contDiff_polyEvalFun 𝕜 p
  rw [laplace2D, negIDiffOp_sub, negIDiffOp_neg, negIDiffOp_X_sq 𝕜 0 hcd_p x,
    negIDiffOp_X_sq 𝕜 1 hcd_p x, partialDerivVec_single_polyEvalFun,
    partialDerivVec_single_polyEvalFun, partialDerivVec_single_polyEvalFun,
    partialDerivVec_single_polyEvalFun, polyEvalFun_add]
  ring

/-- Non-vacuity witness 1: the 2D Laplace operator `laplace2D(-iD)` annihilates the harmonic
polynomial `X 0 ^ 2 - X 1 ^ 2`. -/
theorem laplace2D_annihilates_quad_harmonic (x : Fin 2 → 𝕜) :
    negIDiffOp 𝕜 laplace2D (polyEvalFun 𝕜 (X 0 ^ 2 - X 1 ^ 2)) x = 0 := by
  rw [negIDiffOp_laplace2D_polyEvalFun]
  have hp0 : pderiv (0 : Fin 2) (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) = 2 * X 0 := by
    simp [sq, two_mul]
  have hp00 : pderiv (0 : Fin 2) (2 * X 0 : MvPolynomial (Fin 2) ℂ) = 2 := by
    have h2 : (2 : MvPolynomial (Fin 2) ℂ) = C 2 := rfl
    rw [h2, pderiv_mul]
    simp
  have hp1 : pderiv (1 : Fin 2) (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) = -(2 * X 1) := by
    simp [sq, two_mul]
  have hp11 : pderiv (1 : Fin 2) (-(2 * X 1) : MvPolynomial (Fin 2) ℂ) = -2 := by
    have h2 : (2 : MvPolynomial (Fin 2) ℂ) = C 2 := rfl
    rw [map_neg, h2, pderiv_mul]
    simp
  rw [hp0, hp00, hp1, hp11, add_neg_cancel, polyEvalFun_zero]

/-- Non-vacuity witness 2: the 2D Laplace operator `laplace2D(-iD)` annihilates the
exponential-polynomial product `exp(i (y₀ + i y₁)) * (y₀ + i y₁)` via the exponential-polynomial
shift theorem. -/
theorem laplace2D_annihilates_expDot_linear (x : Fin 2 → 𝕜) :
    negIDiffOp 𝕜 laplace2D
      (fun y ↦ Complex.expDot ![1, Complex.I] 𝕜 y * polyEvalFun 𝕜 (X 0 + Complex.I • X 1) y) x =
      0 := by
  rw [negIDiffOp_expDot_mul_polyEvalFun]
  have htaylor : taylor (![1, Complex.I] : Fin 2 → ℂ) laplace2D =
      laplace2D - (2 : ℂ) • X 0 - (2 * Complex.I) • X 1 := by
    apply polyEvalFun_injective ℂ
    ext z
    simp only [laplace2D, map_sub, map_neg, map_pow, taylor_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, polyEvalFun_sub, polyEvalFun_neg, polyEvalFun_pow, polyEvalFun_add,
      polyEvalFun_X, polyEvalFun_C, polyEvalFun_smul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -hI2
  have hp0 : pderiv (0 : Fin 2) (X 0 + Complex.I • X 1 : MvPolynomial (Fin 2) ℂ) = 1 := by
    rw [map_add, Algebra.smul_def, pderiv_mul]
    simp
  have hp1 : pderiv (1 : Fin 2) (X 0 + Complex.I • X 1 : MvPolynomial (Fin 2) ℂ) =
      C Complex.I := by
    rw [map_add, Algebra.smul_def, pderiv_mul]
    simp
  have hp00 : pderiv (0 : Fin 2) (1 : MvPolynomial (Fin 2) ℂ) = 0 := pderiv_one
  have hp11 : pderiv (1 : Fin 2) (C Complex.I : MvPolynomial (Fin 2) ℂ) = 0 := pderiv_C
  rw [htaylor, negIDiffOp_sub, negIDiffOp_sub, negIDiffOp_laplace2D_polyEvalFun,
    negIDiffOp_smul, negIDiffOp_smul, negIDiffOp_X, negIDiffOp_X,
    partialDerivVec_single_polyEvalFun, partialDerivVec_single_polyEvalFun,
    hp0, hp00, hp1, hp11, add_zero, polyEvalFun_zero, polyEvalFun_one, polyEvalFun_C]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination Complex.expDot ![1, Complex.I] 𝕜 x * (2 * Complex.I) * hI2

/-- Non-vacuity witness 3: the 2D Helmholtz operator `helmholtz2D(-iD)` maps
`2 * X 0 * X 1 - 3 * X 0 - X 1 ^ 2 - 4` to `2 + 3 * X 0 - 2 * X 0 * X 1 + X 1 ^ 2`. -/
theorem helmholtz2D_poly_witness (x : Fin 2 → 𝕜) :
    negIDiffOp 𝕜 helmholtz2D
      (polyEvalFun 𝕜 (2 * X 0 * X 1 - 3 * X 0 - X 1 ^ 2 - 4)) x =
      polyEvalFun 𝕜 (2 + 3 * X 0 - 2 * X 0 * X 1 + X 1 ^ 2) x := by
  have hdef : helmholtz2D = laplace2D - 1 := rfl
  let q : MvPolynomial (Fin 2) ℂ := 2 * X 0 * X 1 - 3 * X 0 - X 1 ^ 2 - 4
  have hq : 2 * X 0 * X 1 - 3 * X 0 - X 1 ^ 2 - 4 = q := rfl
  have h2 : (2 : MvPolynomial (Fin 2) ℂ) = C 2 := rfl
  have h3 : (3 : MvPolynomial (Fin 2) ℂ) = C 3 := rfl
  have h4 : (4 : MvPolynomial (Fin 2) ℂ) = C 4 := rfl
  have hp0 : pderiv (0 : Fin 2) q = X 1 * C 2 - C 3 := by
    dsimp [q]
    rw [h2, h3, h4]
    simp [sq]
  have hp00 : pderiv (0 : Fin 2) (X 1 * C 2 - C 3 : MvPolynomial (Fin 2) ℂ) = 0 := by
    simp
  have hp1 : pderiv (1 : Fin 2) q = C 2 * X 0 - (X 1 + X 1) := by
    dsimp [q]
    rw [h2, h3, h4]
    simp [sq]
  have hp11 : pderiv (1 : Fin 2) (C 2 * X 0 - (X 1 + X 1) : MvPolynomial (Fin 2) ℂ) =
      -(1 + 1) := by
    simp
  rw [hq, hdef, negIDiffOp_sub, negIDiffOp_laplace2D_polyEvalFun, negIDiffOp_one,
    hp0, hp00, hp1, hp11]
  simp only [q, polyEvalFun_add, polyEvalFun_sub, polyEvalFun_neg, polyEvalFun_mul,
    polyEvalFun_pow, polyEvalFun_X, polyEvalFun_one, zero_add]
  have hc2 : polyEvalFun 𝕜 (2 : MvPolynomial (Fin 2) ℂ) x = 2 := by rw [h2, polyEvalFun_C]
  have hc3 : polyEvalFun 𝕜 (3 : MvPolynomial (Fin 2) ℂ) x = 3 := by rw [h3, polyEvalFun_C]
  have hc4 : polyEvalFun 𝕜 (4 : MvPolynomial (Fin 2) ℂ) x = 4 := by rw [h4, polyEvalFun_C]
  rw [hc2, hc3, hc4]
  ring

end Witnesses

end MvPolynomial
