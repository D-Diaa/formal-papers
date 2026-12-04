module

public import PaperLib.NumberTheory.SiegelShidlovsky.Defs
public import PaperLib.NumberTheory.SiegelShidlovsky.DiffEq
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

import PaperLib.NumberTheory.SiegelShidlovsky.ShidlovskyProof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import TauCeti.NumberTheory.Transcendental.Lindemann.Theorem

/-!
# Admissible Siegel–Shidlovsky Solution Families and the Siegel–Shidlovsky Theorem

This module formalizes admissible Siegel–Shidlovsky solution families, establishes unconditional
base cases under standard Lean axioms and hypothesis-sharpness counterexamples covering every
critical hypothesis of
the Siegel–Shidlovsky theorem, proves the Siegel–Shidlovsky theorem
(`SiegelShidlovsky.IsSiegelShidlovskySolution.algebraicIndependent_eval`), and derives its general
consequences (explicit-hypothesis form, extension of scalars to `integralClosure ℚ ℂ`, coordinate
transcendence, nonvanishing, injectivity, linear independence over `ℚ` and `integralClosure ℚ ℂ`,
and bounded positive-integer evaluation witnesses).

In Shidlovsky's auxiliary-function architecture, homogenizing an inhomogeneous rank-$m$ system by
adjoining $1$ and prolonging to monomials of total degree at most $N$ yields linear forms
$R_0(z) = \sum_{k=1}^M P_{0,k}(z) Y_k(z)$ via Siegel's lemma with high-order vanishing at $z = 0$;
iterating the cleared differential operator $T(z) \frac{d}{dz}$ and applying Shidlovsky's
multiplicity estimate produces $M$ prolonged forms of maximal numerical rank at any nonsingular
nonzero algebraic point $\alpha \in \overline{\mathbb{Q}}^\times$, converting any nontrivial
polynomial relation over $\mathbb{Q}$ among $(f_0(\alpha), \dots, f_{m-1}(\alpha))$ into a
field-norm contradiction.

## Main declarations

* `SiegelShidlovsky.IsSiegelShidlovskySolution`,
  `SiegelShidlovsky.isSiegelShidlovskySolution_iff`,
  `SiegelShidlovsky.isSiegelShidlovskySolution_reindex`: admissible Siegel–Shidlovsky solution
  families and reindexing invariance across finite index equivalences.
* `SiegelShidlovsky.isSiegelShidlovskySolution_exp_ofReal_mul`,
  `SiegelShidlovsky.isSiegelShidlovskySolution_singleton_exp`,
  `SiegelShidlovsky.isSiegelShidlovskySolution_exp_pair_sqrt_two`,
  `SiegelShidlovsky.exists_isSiegelShidlovskySolution`,
  `SiegelShidlovsky.not_isSiegelShidlovskySolution_zero`,
  `SiegelShidlovsky.exists_not_isSiegelShidlovskySolution`: exponential admissible solution families
  and non-vacuity / non-tautology witnesses.
* `SiegelShidlovsky.algebraicIndependent_eval_of_isEmpty`,
  `SiegelShidlovsky.algebraicIndependent_exp_mul_of_linearIndependent`,
  `SiegelShidlovsky.algebraicIndependent_exp_ofReal_mul_of_isNonsingularAlgebraicPoint`,
  `SiegelShidlovsky.algebraicIndependent_singleton_exp_of_isNonsingularAlgebraicPoint`,
  `SiegelShidlovsky.algebraicIndependent_exp_pair_sqrt_two_of_isNonsingularAlgebraicPoint`,
  `SiegelShidlovsky.algebraicIndependent_exp_one_sqrt_two`: proved under standard Lean axioms,
  empty-index and exponential
  base cases proved unconditionally from `TauCeti.algebraicIndependent_exp`.
* `SiegelShidlovsky.isSiegelEFunction_sub_one_mul_exp`,
  `SiegelShidlovsky.satisfiesClearedLinearDiffEq_sub_one_mul_exp`,
  `SiegelShidlovsky.isAlgIndepOverRatFunc_sub_one_mul_exp`,
  `SiegelShidlovsky.isSiegelShidlovskySolution_sub_one_mul_exp`,
  `SiegelShidlovsky.algebraicIndependent_sub_one_mul_exp_of_isNonsingularAlgebraicPoint`: proved in
  standard Lean axioms, non-constant clearing-polynomial base case $T(z) = z - 1$ for $f_0(z) =
  (z - 1) \exp(z)$.
* `SiegelShidlovsky.exists_not_algebraicIndependent_at_zero`,
  `SiegelShidlovsky.exists_not_algebraicIndependent_at_singular_point`,
  `SiegelShidlovsky.exists_not_algebraicIndependent_of_algDep`,
  `SiegelShidlovsky.exists_not_algebraicIndependent_at_transcendental_point`,
  `SiegelShidlovsky.exists_not_algebraicIndependent_of_not_isSiegelEFunction`: proved in Lean with
  standard axioms, hypothesis-sharpness counterexamples refuting algebraic independence when each
  critical hypothesis
  is dropped ($\alpha \neq 0$, $T(\alpha) \neq 0$, functional algebraic independence over
  $\mathbb{C}(z)$, algebraicity of $\alpha$, and the Siegel $E$-function condition).
* `SiegelShidlovsky.IsSiegelShidlovskySolution.algebraicIndependent_eval`: the Siegel–Shidlovsky
  theorem asserting algebraic independence over $\mathbb{Q}$ of $(f_i(\alpha))_{i \in \iota}$
  at every nonsingular nonzero algebraic point $\alpha$ for $T$.
* `SiegelShidlovsky.algebraicIndependent_eval`,
  `SiegelShidlovsky.IsSiegelShidlovskySolution.algebraicIndependent_eval_integralClosure`,
  `SiegelShidlovsky.IsSiegelShidlovskySolution.transcendental_eval`,
  `SiegelShidlovsky.transcendental_eval`,
  `SiegelShidlovsky.IsSiegelShidlovskySolution.eval_ne_zero`,
  `SiegelShidlovsky.IsSiegelShidlovskySolution.injective_eval`,
  `SiegelShidlovsky.IsSiegelShidlovskySolution.linearIndependent_eval`,
  `SiegelShidlovsky.IsSiegelShidlovskySolution.linearIndependent_eval_integralClosure`,
  `SiegelShidlovsky.IsSiegelShidlovskySolution.exists_nat_algebraicIndependent_eval`: general
  consequences of the Siegel–Shidlovsky theorem.
-/

@[expose] public section

open Polynomial

namespace SiegelShidlovsky

/-! ### Admissible Siegel–Shidlovsky Solution Families -/

/-- Predicate asserting that $T \in \mathbb{C}[z]$ is nonzero and $f : \iota \to \mathbb{C} \to
\mathbb{C}$ is a finite family of Siegel $E$-functions satisfying the cleared inhomogeneous linear
differential system $(T, A, b)$ that is functionally algebraically independent over
$\mathbb{C}(z)$. -/
def IsSiegelShidlovskySolution {ι : Type*} [Fintype ι]
    (T : Polynomial ℂ) (A : Matrix ι ι (Polynomial ℂ)) (b : ι → Polynomial ℂ)
    (f : ι → ℂ → ℂ) : Prop :=
  T ≠ 0 ∧
  (∀ i : ι, IsSiegelEFunction (f i)) ∧
  SatisfiesClearedLinearDiffEq T A b f ∧
  IsAlgIndepOverRatFunc f

/-- Definitional unfolding lemma for `SiegelShidlovsky.IsSiegelShidlovskySolution`. -/
lemma isSiegelShidlovskySolution_def {ι : Type*} [Fintype ι]
    (T : Polynomial ℂ) (A : Matrix ι ι (Polynomial ℂ)) (b : ι → Polynomial ℂ)
    (f : ι → ℂ → ℂ) :
    IsSiegelShidlovskySolution T A b f =
      (T ≠ 0 ∧
        (∀ i : ι, IsSiegelEFunction (f i)) ∧
        SatisfiesClearedLinearDiffEq T A b f ∧
        IsAlgIndepOverRatFunc f) :=
  rfl

/-- Equivalence unfolding `SiegelShidlovsky.IsSiegelShidlovskySolution`. -/
@[grind =]
lemma isSiegelShidlovskySolution_iff {ι : Type*} [Fintype ι]
    (T : Polynomial ℂ) (A : Matrix ι ι (Polynomial ℂ)) (b : ι → Polynomial ℂ)
    (f : ι → ℂ → ℂ) :
    IsSiegelShidlovskySolution T A b f ↔
      T ≠ 0 ∧
      (∀ i : ι, IsSiegelEFunction (f i)) ∧
      SatisfiesClearedLinearDiffEq T A b f ∧
      IsAlgIndepOverRatFunc f :=
  Iff.rfl

/-- The clearing polynomial $T$ of an admissible Siegel–Shidlovsky solution family is nonzero. -/
theorem IsSiegelShidlovskySolution.clearingPoly_ne_zero {ι : Type*} [Fintype ι]
    {T : Polynomial ℂ} {A : Matrix ι ι (Polynomial ℂ)} {b : ι → Polynomial ℂ}
    {f : ι → ℂ → ℂ} (hf : IsSiegelShidlovskySolution T A b f) : T ≠ 0 :=
  hf.1

/-- Every coordinate function of an admissible Siegel–Shidlovsky solution family is a Siegel
$E$-function. -/
theorem IsSiegelShidlovskySolution.isSiegelEFunction {ι : Type*} [Fintype ι]
    {T : Polynomial ℂ} {A : Matrix ι ι (Polynomial ℂ)} {b : ι → Polynomial ℂ}
    {f : ι → ℂ → ℂ} (hf : IsSiegelShidlovskySolution T A b f) (i : ι) :
    IsSiegelEFunction (f i) :=
  hf.2.1 i

/-- Every admissible Siegel–Shidlovsky solution family satisfies the cleared inhomogeneous linear
differential system $(T, A, b)$. -/
theorem IsSiegelShidlovskySolution.satisfiesClearedLinearDiffEq {ι : Type*} [Fintype ι]
    {T : Polynomial ℂ} {A : Matrix ι ι (Polynomial ℂ)} {b : ι → Polynomial ℂ}
    {f : ι → ℂ → ℂ} (hf : IsSiegelShidlovskySolution T A b f) :
    SatisfiesClearedLinearDiffEq T A b f :=
  hf.2.2.1

/-- Every admissible Siegel–Shidlovsky solution family is functionally algebraically independent
over $\mathbb{C}(z)$. -/
theorem IsSiegelShidlovskySolution.isAlgIndepOverRatFunc {ι : Type*} [Fintype ι]
    {T : Polynomial ℂ} {A : Matrix ι ι (Polynomial ℂ)} {b : ι → Polynomial ℂ}
    {f : ι → ℂ → ℂ} (hf : IsSiegelShidlovskySolution T A b f) :
    IsAlgIndepOverRatFunc f :=
  hf.2.2.2

/-- Invariance of `SiegelShidlovsky.IsSiegelShidlovskySolution` under reindexing the finite
coordinate type along an equivalence $e : \iota \simeq \kappa$. -/
theorem isSiegelShidlovskySolution_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (T : Polynomial ℂ) (A : Matrix ι ι (Polynomial ℂ))
    (b : ι → Polynomial ℂ) (f : ι → ℂ → ℂ) :
    IsSiegelShidlovskySolution T (Matrix.reindex e e A) (b ∘ e.symm) (f ∘ e.symm) ↔
      IsSiegelShidlovskySolution T A b f := by
  simp only [isSiegelShidlovskySolution_iff, satisfiesClearedLinearDiffEq_reindex,
    isAlgIndepOverRatFunc_comp_equiv, Function.comp_apply]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h i ↦ by simpa using h (e i), fun h k ↦ h (e.symm k)⟩

/-- For any finite index type $\iota$ with decidable equality and any $\mathbb{Z}$-linearly
independent family $\mu : \iota \to \mathbb{R}$ of real algebraic numbers, the exponential family
$f_i(z) = \exp(\mu_i z)$ is an admissible Siegel–Shidlovsky solution family for
$\bigl(1, \mathrm{diag}(\mu_i), 0\bigr)$. -/
theorem isSiegelShidlovskySolution_exp_ofReal_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ι → ℝ} (halg : ∀ i : ι, IsAlgebraic ℚ (μ i)) (hlin : LinearIndependent ℤ μ) :
    IsSiegelShidlovskySolution 1 (Matrix.diagonal fun i ↦ Polynomial.C (μ i : ℂ)) 0
      (fun i (z : ℂ) ↦ Complex.exp ((μ i : ℂ) * z)) :=
  ⟨one_ne_zero,
    fun i ↦ isSiegelEFunction_exp_const_mul ((halg i).algebraMap (A := ℂ)),
    satisfiesClearedLinearDiffEq_exp_const_mul (fun i ↦ (μ i : ℂ)),
    isAlgIndepOverRatFunc_exp_ofReal_mul hlin⟩

/-- The rank-$1$ exponential tuple `![Complex.exp]` is an admissible Siegel–Shidlovsky solution
family for $1 \cdot y_0'(z) = 0 + 1 \cdot y_0(z)$. -/
theorem isSiegelShidlovskySolution_singleton_exp :
    IsSiegelShidlovskySolution 1 1 0 ![Complex.exp] :=
  ⟨one_ne_zero,
    fun i ↦ by fin_cases i; exact isSiegelEFunction_exp,
    satisfiesClearedLinearDiffEq_singleton_exp,
    isAlgIndepOverRatFunc_singleton_exp⟩

private lemma injective_of_isAlgIndepOverRatFunc {ι : Type*} {f : ι → ℂ → ℂ}
    (hf : IsAlgIndepOverRatFunc f) : Function.Injective f := by
  intro i j hij
  by_contra hne
  classical
  have hQ : (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial ι (Polynomial ℂ)) = 0 :=
    (isAlgIndepOverRatFunc_iff f).mp hf _ fun z ↦ by simp [hij]
  simpa [Ne.symm hne] using congr_arg
    (MvPolynomial.eval fun k ↦ if k = i then (1 : Polynomial ℂ) else 0) hQ

/-- The rank-$2$ exponential pair `![Complex.exp, fun z ↦ Complex.exp ((Real.sqrt 2 : ℂ) * z)]` is
an admissible Siegel–Shidlovsky solution family over `Fin 2`. -/
theorem isSiegelShidlovskySolution_exp_pair_sqrt_two :
    IsSiegelShidlovskySolution 1
      (Matrix.diagonal fun i : Fin 2 ↦ Polynomial.C ((![1, Real.sqrt 2] i : ℝ) : ℂ)) 0
      ![Complex.exp, fun z : ℂ ↦ Complex.exp ((Real.sqrt 2 : ℂ) * z)] := by
  refine ⟨one_ne_zero, ?_, ?_, isAlgIndepOverRatFunc_exp_pair_sqrt_two⟩
  · intro i
    fin_cases i
    · exact isSiegelEFunction_exp
    · exact isSiegelEFunction_exp_const_mul <| IsAlgebraic.of_pow two_pos <| by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        simpa using isAlgebraic_natCast 2
  · convert satisfiesClearedLinearDiffEq_exp_const_mul
      (fun i : Fin 2 ↦ ((![1, Real.sqrt 2] i : ℝ) : ℂ)) using 1
    ext i z
    fin_cases i <;> simp

/-- Non-vacuity witness for `SiegelShidlovsky.IsSiegelShidlovskySolution` on `Fin 2` with distinct
coordinate functions. -/
theorem exists_isSiegelShidlovskySolution :
    ∃ (T : Polynomial ℂ) (A : Matrix (Fin 2) (Fin 2) (Polynomial ℂ))
      (b : Fin 2 → Polynomial ℂ) (f : Fin 2 → ℂ → ℂ),
      IsSiegelShidlovskySolution T A b f ∧ f 0 ≠ f 1 :=
  ⟨1, Matrix.diagonal fun i : Fin 2 ↦ Polynomial.C ((![1, Real.sqrt 2] i : ℝ) : ℂ), 0,
    ![Complex.exp, fun z : ℂ ↦ Complex.exp ((Real.sqrt 2 : ℂ) * z)],
    isSiegelShidlovskySolution_exp_pair_sqrt_two,
    (injective_of_isAlgIndepOverRatFunc isAlgIndepOverRatFunc_exp_pair_sqrt_two).ne
      (by decide : (0 : Fin 2) ≠ 1)⟩

/-- On any nonempty finite index type $\iota$, the identically zero family
$0 : \iota \to \mathbb{C} \to \mathbb{C}$ is not an admissible Siegel–Shidlovsky solution family for
any system $(T, A, b)$. -/
theorem not_isSiegelShidlovskySolution_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (T : Polynomial ℂ) (A : Matrix ι ι (Polynomial ℂ)) (b : ι → Polynomial ℂ) :
    ¬ IsSiegelShidlovskySolution T A b 0 :=
  fun h ↦ not_isAlgIndepOverRatFunc_zero h.isAlgIndepOverRatFunc

/-- Non-tautology witness for `SiegelShidlovsky.IsSiegelShidlovskySolution` on `Fin 2` with a
nonzero clearing polynomial. -/
theorem exists_not_isSiegelShidlovskySolution :
    ∃ (T : Polynomial ℂ) (A : Matrix (Fin 2) (Fin 2) (Polynomial ℂ))
      (b : Fin 2 → Polynomial ℂ) (f : Fin 2 → ℂ → ℂ),
      T ≠ 0 ∧ ¬ IsSiegelShidlovskySolution T A b f :=
  ⟨1, 1, 0, 0, one_ne_zero, not_isSiegelShidlovskySolution_zero 1 1 0⟩

/-! ### Unconditional Base Cases (under standard Lean axioms) -/

/-- Under standard Lean axioms, empty-index base case: any family indexed by an empty type $\iota$
evaluates to a
$\mathbb{Q}$-algebraically independent family at every point $\alpha \in \mathbb{C}$. -/
theorem algebraicIndependent_eval_of_isEmpty {ι : Type*} [IsEmpty ι]
    (f : ι → ℂ → ℂ) (α : ℂ) :
    AlgebraicIndependent ℚ (fun i : ι ↦ f i α) :=
  algebraicIndependent_empty_type

/-- Unconditional verification of the exponential specialization of the Siegel–Shidlovsky theorem
from `TauCeti.algebraicIndependent_exp`: for any family $\mu : \iota \to \mathbb{C}$ of
$\mathbb{Z}$-linearly independent complex algebraic numbers and any nonzero complex algebraic
number $\alpha \in \overline{\mathbb{Q}}^\times$, the values $(\exp(\mu_i \alpha))_{i \in \iota}$
are algebraically independent over $\mathbb{Q}$. -/
theorem algebraicIndependent_exp_mul_of_linearIndependent {ι : Type*} {μ : ι → ℂ}
    (halg : ∀ i : ι, IsAlgebraic ℚ (μ i)) (hlin : LinearIndependent ℤ μ)
    {α : ℂ} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) :
    AlgebraicIndependent ℚ (fun i : ι ↦ Complex.exp (μ i * α)) := by
  let u : ι → integralClosure ℚ ℂ := fun i ↦ ⟨μ i * α, ((halg i).mul hα).isIntegral⟩
  have hu : LinearIndependent ℕ u := by
    rw [linearIndependent_iff_injective_finsuppLinearCombination]
    intro m₁ m₂ hm
    classical
    let s : Finset ι := m₁.support ∪ m₂.support
    have hcoe : ∀ (m : ι →₀ ℕ) (hs : m.support ⊆ s),
        ((Finsupp.linearCombination ℕ u m : integralClosure ℚ ℂ) : ℂ) =
          (∑ i ∈ s, (m i : ℂ) * μ i) * α := by
      intro m hs
      rw [Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset m hs (fun i a ↦ a • u i) (fun _ _ ↦ zero_smul ℕ _)]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [u, mul_assoc]
    have heq_mul : (∑ i ∈ s, (m₁ i : ℂ) * μ i) * α = (∑ i ∈ s, (m₂ i : ℂ) * μ i) * α := by
      rw [← hcoe m₁ Finset.subset_union_left, ← hcoe m₂ Finset.subset_union_right, hm]
    have heq_sum : ∑ i ∈ s, (m₁ i : ℂ) * μ i = ∑ i ∈ s, (m₂ i : ℂ) * μ i :=
      mul_right_cancel₀ hα0 heq_mul
    have hrel : ∑ i ∈ s, ((m₁ i : ℤ) - (m₂ i : ℤ)) • μ i = 0 := by
      have hsub : ∑ i ∈ s, ((m₁ i : ℂ) - (m₂ i : ℂ)) * μ i = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, heq_sum, sub_self]
      simpa [zsmul_eq_mul, Int.cast_sub, Int.cast_natCast] using hsub
    have hall := linearIndependent_iff'.mp hlin s (fun i ↦ (m₁ i : ℤ) - (m₂ i : ℤ)) hrel
    ext i
    by_cases hi : i ∈ s
    · have hi0 := hall i hi
      omega
    · simp only [s, Finset.mem_union, Finsupp.mem_support_iff, not_or, Classical.not_not] at hi
      rw [hi.1, hi.2]
  exact (TauCeti.algebraicIndependent_exp u hu).restrictScalars
    (RingHom.injective (algebraMap ℚ (integralClosure ℚ ℂ)))

/-- Unconditional verification of the real-exponent exponential family $f_i(z) = \exp(\mu_i z)$ at
every nonsingular nonzero algebraic point $\alpha \in \overline{\mathbb{Q}}^\times$ for any
clearing polynomial $T \in \mathbb{C}[z]$. -/
theorem algebraicIndependent_exp_ofReal_mul_of_isNonsingularAlgebraicPoint {ι : Type*}
    {μ : ι → ℝ} (halg : ∀ i : ι, IsAlgebraic ℚ (μ i)) (hlin : LinearIndependent ℤ μ)
    {T : Polynomial ℂ} {α : ℂ} (hα : IsNonsingularAlgebraicPoint T α) :
    AlgebraicIndependent ℚ (fun i : ι ↦ Complex.exp ((μ i : ℂ) * α)) := by
  have hlinC : LinearIndependent ℤ (fun i : ι ↦ (μ i : ℂ)) := by
    rw [linearIndependent_iff'] at hlin ⊢
    intro s g hg i hi
    refine hlin s g ?_ i hi
    apply Complex.ofReal_injective
    simpa [zsmul_eq_mul] using hg
  exact algebraicIndependent_exp_mul_of_linearIndependent
    (fun i ↦ (halg i).algebraMap (A := ℂ)) hlinC hα.isAlgebraic hα.ne_zero

/-- Unconditional verification of the rank-$1$ exponential case $1 \cdot y_0' = y_0$ ($y_0 = \exp$)
at every nonsingular nonzero algebraic point $\alpha \in \overline{\mathbb{Q}}^\times$ for $T$. -/
theorem algebraicIndependent_singleton_exp_of_isNonsingularAlgebraicPoint
    {T : Polynomial ℂ} {α : ℂ} (hα : IsNonsingularAlgebraicPoint T α) :
    AlgebraicIndependent ℚ (fun i : Fin 1 ↦ ![Complex.exp] i α) := by
  have halg1 : ∀ i : Fin 1, IsAlgebraic ℚ ((![1] : Fin 1 → ℝ) i) := by
    intro i
    fin_cases i
    exact isAlgebraic_one
  have hlin1 : LinearIndependent ℤ (![1] : Fin 1 → ℝ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    simpa using hg
  have h := algebraicIndependent_exp_ofReal_mul_of_isNonsingularAlgebraicPoint halg1 hlin1 hα
  convert h using 1
  ext i
  fin_cases i
  simp

/-- Unconditional verification of the rank-$2$ exponential pair
`![Complex.exp, fun z ↦ Complex.exp ((Real.sqrt 2 : ℂ) * z)]` at every nonsingular nonzero
algebraic point $\alpha \in \overline{\mathbb{Q}}^\times$ for $T$. -/
theorem algebraicIndependent_exp_pair_sqrt_two_of_isNonsingularAlgebraicPoint
    {T : Polynomial ℂ} {α : ℂ} (hα : IsNonsingularAlgebraicPoint T α) :
    AlgebraicIndependent ℚ
      (fun i : Fin 2 ↦ ![Complex.exp, fun z : ℂ ↦ Complex.exp ((Real.sqrt 2 : ℂ) * z)] i α) := by
  have halg2 : ∀ i : Fin 2, IsAlgebraic ℚ ((![1, Real.sqrt 2] : Fin 2 → ℝ) i) := by
    intro i
    fin_cases i
    · exact isAlgebraic_one
    · exact IsAlgebraic.of_pow two_pos <| by
        simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using isAlgebraic_natCast 2
  have h := algebraicIndependent_exp_ofReal_mul_of_isNonsingularAlgebraicPoint
    halg2 linearIndependent_one_sqrt_two hα
  convert h using 1
  ext i
  fin_cases i <;> simp

/-- Under standard Lean axioms, concrete witness at $\alpha = 1$: $\exp(1)$ and $\exp(\sqrt{2})$
are algebraically
independent over $\mathbb{Q}$. -/
theorem algebraicIndependent_exp_one_sqrt_two :
    AlgebraicIndependent ℚ ![Complex.exp 1, Complex.exp (Real.sqrt 2 : ℂ)] := by
  have h := algebraicIndependent_exp_pair_sqrt_two_of_isNonsingularAlgebraicPoint
    isNonsingularAlgebraicPoint_one_one
  convert h using 1
  ext i
  fin_cases i <;> simp

private lemma exists_two_pow_le_succ_rpow_mul {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (2 : ℝ) ^ n ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ ε⁻¹)
  refine ⟨(2 : ℝ) ^ N, by positivity, fun n ↦ ?_⟩
  by_cases hn : n < N
  · calc (2 : ℝ) ^ n
      _ ≤ (2 : ℝ) ^ N * 1 := by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn.le]
      _ ≤ (2 : ℝ) ^ N * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
          (by positivity)
  · push Not at hn
    have h2N : (2 : ℝ) ≤ (n + 1 : ℝ) ^ ε := by
      have h1 : (2 : ℝ) ^ ε⁻¹ < (n + 1 : ℝ) := by
        calc (2 : ℝ) ^ ε⁻¹
          _ < (N : ℝ) := hN
          _ ≤ (n : ℝ) := Nat.cast_le.mpr hn
          _ < (n + 1 : ℝ) := by linarith
      have h2 : ((2 : ℝ) ^ ε⁻¹) ^ ε ≤ (n + 1 : ℝ) ^ ε :=
        Real.rpow_le_rpow (by positivity) h1.le hε.le
      rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), inv_mul_cancel₀ hε.ne',
        Real.rpow_one] at h2
    have hpow_n : (2 : ℝ) ^ n ≤ ((n + 1 : ℝ) ^ ε) ^ n := pow_le_pow_left₀ (by norm_num) h2N n
    rw [← Real.rpow_natCast ((n + 1 : ℝ) ^ ε) n,
      ← Real.rpow_mul (by linarith [Nat.cast_nonneg (α := ℝ) n])] at hpow_n
    calc (2 : ℝ) ^ n
      _ ≤ 1 * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by linarith
      _ ≤ (2 : ℝ) ^ N * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)

/-- The entire function $z \mapsto (z - 1) \exp(z)$ is a Siegel $E$-function over $\mathbb{Q}$,
with integer Taylor numerators $a_n = n - 1$. -/
theorem isSiegelEFunction_sub_one_mul_exp :
    IsSiegelEFunction (fun z : ℂ ↦ (z - 1) * Complex.exp z) := by
  rw [isSiegelEFunction_iff]
  let K : IntermediateField ℚ ℂ := ⊥
  let a : ℕ → ℂ := fun n ↦ (((n : ℤ) - 1 : ℤ) : ℂ)
  let aK : ℕ → K := fun n ↦ (((n : ℤ) - 1 : ℤ) : K)
  refine ⟨a, K, inferInstance, aK, ?_, ?_, ?_, ?_⟩
  · intro z
    have hexp : HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp z
    have hzexp : HasSum (fun n : ℕ ↦ z ^ (n + 1) / (n.factorial : ℂ)) (z * Complex.exp z) := by
      refine (hexp.mul_left z).congr_fun fun n ↦ ?_
      rw [pow_succ']
      ring
    let g : ℕ → ℂ := fun n ↦ if n = 0 then 0 else z ^ n / ((n - 1).factorial : ℂ)
    have hg : HasSum g (z * Complex.exp z) := by
      refine (hasSum_nat_add_iff' 1).mp ?_
      simpa [g] using hzexp
    have hsub : HasSum (fun n : ℕ ↦ g n - z ^ n / (n.factorial : ℂ))
        ((z - 1) * Complex.exp z) := by
      simpa [sub_one_mul] using hg.sub hexp
    refine hsub.congr_fun fun n ↦ ?_
    cases n with
    | zero => simp [a, g]
    | succ k =>
      have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      simp only [a, g, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ,
        Nat.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      field_simp [hk, hk1]
  · intro n
    exact map_intCast (algebraMap K ℂ) ((n : ℤ) - 1)
  · intro ε hε
    obtain ⟨C, hC0, hC⟩ := exists_two_pow_le_succ_rpow_mul hε
    refine ⟨C, hC0, fun n σ ↦ ?_⟩
    have hmap : σ (aK n) = (((n : ℝ) - 1 : ℝ) : ℂ) := by
      simp [aK]
    rw [hmap, Complex.norm_real, Real.norm_eq_abs]
    have habs : |(n : ℝ) - 1| ≤ (n : ℝ) + 1 := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.lt_two_pow_self (n := n)
    exact (habs.trans h2).trans (hC n)
  · refine ⟨fun _ ↦ 1, fun _ ↦ le_rfl, ?_, ?_⟩
    · intro _ k _
      simpa [aK] using (isIntegral_intCast ((k : ℤ) - 1) : IsIntegral ℤ (aK k))
    · intro ε hε
      exact ⟨1, one_pos, fun n ↦ by
        simpa using Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩

/-- The rank-$1$ tuple `![fun z : ℂ ↦ (z - 1) * Complex.exp z]` satisfies the non-constant cleared
differential equation $(z - 1) y_0'(z) = z y_0(z)$. -/
theorem satisfiesClearedLinearDiffEq_sub_one_mul_exp :
    SatisfiesClearedLinearDiffEq (Polynomial.X - 1) (Matrix.of fun _ _ ↦ Polynomial.X) 0
      ![fun z : ℂ ↦ (z - 1) * Complex.exp z] := by
  rw [satisfiesClearedLinearDiffEq_iff]
  refine ⟨fun i ↦ ?_, fun i z ↦ ?_⟩
  · fin_cases i
    exact (differentiable_id.sub (differentiable_const 1)).mul Complex.differentiable_exp
  · fin_cases i
    have hd : HasDerivAt (fun w : ℂ ↦ (w - 1) * Complex.exp w) (z * Complex.exp z) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ w - 1) 1 z := (hasDerivAt_id z).sub_const 1
      have h2 : HasDerivAt Complex.exp (Complex.exp z) z := Complex.hasDerivAt_exp z
      convert h1.mul h2 using 1
      ring
    simp [hd.deriv]
    ring

private lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R]
    (P : Polynomial R) (c : R) (k : ℕ) :
    (P.comp (Polynomial.C c * Polynomial.X)).coeff k = P.coeff k * c ^ k := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp₁, hp₂, add_mul]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply]
    split_ifs with h
    · subst h; rfl
    · simp

private lemma isAlgIndepOverRatFunc_singleton_poly_mul_exp {p : Polynomial ℂ} (hp : p ≠ 0) :
    IsAlgIndepOverRatFunc ![fun z : ℂ ↦ p.eval z * Complex.exp z] := by
  rw [isAlgIndepOverRatFunc_iff]
  intro Q hQ
  let e : MvPolynomial (Fin 1) (Polynomial ℂ) ≃ₐ[Polynomial ℂ] Polynomial (Polynomial ℂ) :=
    MvPolynomial.uniqueAlgEquiv (Polynomial ℂ) (Fin 1)
  let P : Polynomial (Polynomial ℂ) := e Q
  let P' : Polynomial (Polynomial ℂ) := P.comp (Polynomial.C p * Polynomial.X)
  have hcomm : ∀ (R : Polynomial (Polynomial ℂ)) (z : ℂ),
      MvPolynomial.eval (fun i : Fin 1 ↦ ![fun w : ℂ ↦ p.eval w * Complex.exp w] i z)
        (MvPolynomial.map (Polynomial.evalRingHom z) (e.symm R)) =
        Polynomial.eval (p.eval z * Complex.exp z) (R.map (Polynomial.evalRingHom z)) := by
    intro R z
    induction R using Polynomial.induction_on' with
    | add r₁ r₂ hr₁ hr₂ =>
      rw [map_add, map_add, map_add, Polynomial.map_add, Polynomial.eval_add, hr₁, hr₂]
    | monomial n q =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [e, MvPolynomial.uniqueAlgEquiv]
  have hP'_zero : P' = 0 := by
    refine eval_poly_exp_eq_zero fun z ↦ ?_
    have hmap : P'.map (Polynomial.evalRingHom z) =
        (P.map (Polynomial.evalRingHom z)).comp (Polynomial.C (p.eval z) * Polynomial.X) := by
      simp [P', Polynomial.map_comp]
    rw [hmap, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hQz := hQ z
    rw [← e.symm_apply_apply Q] at hQz
    exact (hcomm P z).symm.trans hQz
  have hP_zero : P = 0 := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    have hk : P'.coeff k = 0 := by rw [hP'_zero, Polynomial.coeff_zero]
    rw [coeff_comp_C_mul_X] at hk
    simpa using (mul_eq_zero.mp hk).resolve_right (pow_ne_zero k hp)
  exact e.injective (hP_zero.trans (map_zero e).symm)

/-- The $1$-tuple `![fun z : ℂ ↦ (z - 1) * Complex.exp z]` is functionally algebraically
independent over $\mathbb{C}(z)$. -/
theorem isAlgIndepOverRatFunc_sub_one_mul_exp :
    IsAlgIndepOverRatFunc ![fun z : ℂ ↦ (z - 1) * Complex.exp z] := by
  have hne : (Polynomial.X - 1 : Polynomial ℂ) ≠ 0 := by
    intro h
    have h0 := congr_arg (Polynomial.eval 0) h
    simp at h0
  have h := isAlgIndepOverRatFunc_singleton_poly_mul_exp hne
  convert h using 1
  ext i z
  fin_cases i
  simp

/-- The non-constant clearing-polynomial family `![fun z : ℂ ↦ (z - 1) * Complex.exp z]` is an
admissible Siegel–Shidlovsky solution family for $(z - 1) y_0'(z) = z y_0(z)$. -/
theorem isSiegelShidlovskySolution_sub_one_mul_exp :
    IsSiegelShidlovskySolution (Polynomial.X - 1) (Matrix.of fun _ _ ↦ Polynomial.X) 0
      ![fun z : ℂ ↦ (z - 1) * Complex.exp z] := by
  refine ⟨?_, fun i ↦ by fin_cases i; exact isSiegelEFunction_sub_one_mul_exp,
    satisfiesClearedLinearDiffEq_sub_one_mul_exp, isAlgIndepOverRatFunc_sub_one_mul_exp⟩
  intro h
  have h0 := congr_arg (Polynomial.eval 0) h
  simp at h0

/-- Verification (under standard Lean axioms) of the non-constant clearing-polynomial base case
  $T(z)
= z - 1$ for
$f_0(z) = (z - 1) \exp(z)$ at every nonsingular nonzero algebraic point
$\alpha \in \overline{\mathbb{Q}} \setminus \{0, 1\}$. -/
theorem algebraicIndependent_sub_one_mul_exp_of_isNonsingularAlgebraicPoint
    {α : ℂ} (hα : IsNonsingularAlgebraicPoint (Polynomial.X - 1) α) :
    AlgebraicIndependent ℚ (fun i : Fin 1 ↦ ![fun z : ℂ ↦ (z - 1) * Complex.exp z] i α) := by
  have hsub_ne : α - 1 ≠ 0 := by
    simpa using hα.eval_ne_zero
  have htr : Transcendental ℚ ((α - 1) * Complex.exp α) := by
    intro halg
    have hinv : IsAlgebraic ℚ (α - 1)⁻¹ := (hα.isAlgebraic.sub isAlgebraic_one).inv
    have hexp_alg : IsAlgebraic ℚ (Complex.exp α) := by
      have hmul := hinv.mul halg
      rwa [← mul_assoc, inv_mul_cancel₀ hsub_ne, one_mul] at hmul
    exact Complex.transcendental_rat_exp_of_isAlgebraic hα.ne_zero hα.isAlgebraic hexp_alg
  have h : AlgebraicIndependent ℚ ![(α - 1) * Complex.exp α] :=
    algebraicIndependent_iff_transcendental.mpr htr
  convert h using 1
  ext i
  fin_cases i
  simp

/-! ### Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

/-- Sharpness of $\alpha \neq 0$: evaluating the admissible family `![Complex.exp]` (with
$T(z) = 1$, so $T(0) = 1 \neq 0$) at $\alpha = 0$ yields $\exp(0) = 1$, which is not algebraically
independent over $\mathbb{Q}$. -/
theorem exists_not_algebraicIndependent_at_zero :
    ∃ (T : Polynomial ℂ) (A : Matrix (Fin 1) (Fin 1) (Polynomial ℂ))
      (b : Fin 1 → Polynomial ℂ) (f : Fin 1 → ℂ → ℂ),
      IsSiegelShidlovskySolution T A b f ∧
      T.eval 0 ≠ 0 ∧
      ¬ AlgebraicIndependent ℚ (fun i : Fin 1 ↦ f i 0) :=
  ⟨1, 1, 0, ![Complex.exp], isSiegelShidlovskySolution_singleton_exp, by simp,
    fun h ↦ h.transcendental 0 (by simpa using isAlgebraic_one)⟩

/-- Sharpness of $T(\alpha) \neq 0$: evaluating the admissible family
`![fun z ↦ (z - 1) * Complex.exp z]` at the nonzero algebraic singular point $\alpha = 1$ of
$T(z) = z - 1$ yields $0$, which is not algebraically independent over $\mathbb{Q}$. -/
theorem exists_not_algebraicIndependent_at_singular_point :
    ∃ (T : Polynomial ℂ) (A : Matrix (Fin 1) (Fin 1) (Polynomial ℂ))
      (b : Fin 1 → Polynomial ℂ) (f : Fin 1 → ℂ → ℂ) (α : ℂ),
      IsSiegelShidlovskySolution T A b f ∧
      IsAlgebraic ℚ α ∧ α ≠ 0 ∧ T.eval α = 0 ∧
      ¬ AlgebraicIndependent ℚ (fun i : Fin 1 ↦ f i α) :=
  ⟨Polynomial.X - 1, Matrix.of fun _ _ ↦ Polynomial.X, 0,
    ![fun z : ℂ ↦ (z - 1) * Complex.exp z], 1,
    isSiegelShidlovskySolution_sub_one_mul_exp, isAlgebraic_one, one_ne_zero, by simp,
    fun h ↦ h.transcendental 0 (by simpa using isAlgebraic_zero)⟩

/-- Sharpness of `SiegelShidlovsky.IsAlgIndepOverRatFunc`: the functionally dependent pair
`![Complex.exp, fun z ↦ Complex.exp (2 * z)]` consists of Siegel $E$-functions solving the cleared
system $\bigl(1, \mathrm{diag}(1, 2), 0\bigr)$, yet its values $(e, e^2)$ at the nonsingular
algebraic point $\alpha = 1$ satisfy $X_0^2 - X_1 = 0$ and are not algebraically independent over
$\mathbb{Q}$. -/
theorem exists_not_algebraicIndependent_of_algDep :
    ∃ (T : Polynomial ℂ) (A : Matrix (Fin 2) (Fin 2) (Polynomial ℂ))
      (b : Fin 2 → Polynomial ℂ) (f : Fin 2 → ℂ → ℂ) (α : ℂ),
      T ≠ 0 ∧
      (∀ i : Fin 2, IsSiegelEFunction (f i)) ∧
      SatisfiesClearedLinearDiffEq T A b f ∧
      ¬ IsAlgIndepOverRatFunc f ∧
      IsNonsingularAlgebraicPoint T α ∧
      ¬ AlgebraicIndependent ℚ (fun i : Fin 2 ↦ f i α) := by
  let f : Fin 2 → ℂ → ℂ := ![Complex.exp, fun z : ℂ ↦ Complex.exp (2 * z)]
  refine ⟨1, Matrix.diagonal ![1, 2], 0, f, 1, one_ne_zero, ?_, ?_, ?_,
    isNonsingularAlgebraicPoint_one_one, ?_⟩
  · intro i
    fin_cases i
    · exact isSiegelEFunction_exp
    · exact isSiegelEFunction_exp_const_mul (isAlgebraic_natCast (R := ℚ) (A := ℂ) 2)
  · convert satisfiesClearedLinearDiffEq_exp_const_mul (![1, 2] : Fin 2 → ℂ) using 1
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [map_ofNat]
    · ext i z
      fin_cases i <;> simp [f]
  · intro hindep
    let Q : MvPolynomial (Fin 2) (Polynomial ℂ) :=
      MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1
    have hQ : Q = 0 := (isAlgIndepOverRatFunc_iff f).mp hindep Q fun z ↦ by
      simp only [Q, map_sub, map_pow, MvPolynomial.map_X, MvPolynomial.eval_X, f,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← Complex.exp_nat_mul]
      simp
    have hne := congr_arg (MvPolynomial.eval (![1, 0] : Fin 2 → Polynomial ℂ)) hQ
    simp [Q] at hne
  · intro hindep
    let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1
    have hP : P = 0 := algebraicIndependent_iff.mp hindep P (by
      simp only [P, map_sub, map_pow, MvPolynomial.aeval_X, f, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← Complex.exp_nat_mul]
      simp)
    have hne := congr_arg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) hP
    simp [P] at hne

/-- Sharpness of `IsAlgebraic ℚ α`: evaluating the admissible family `![Complex.exp]` at the
nonzero transcendental point $\alpha = \log 2$ (with $T = 1$, $T(\log 2) = 1 \neq 0$) yields
$\exp(\log 2) = 2$, which is not algebraically independent over $\mathbb{Q}$. -/
theorem exists_not_algebraicIndependent_at_transcendental_point :
    ∃ (T : Polynomial ℂ) (A : Matrix (Fin 1) (Fin 1) (Polynomial ℂ))
      (b : Fin 1 → Polynomial ℂ) (f : Fin 1 → ℂ → ℂ) (α : ℂ),
      IsSiegelShidlovskySolution T A b f ∧
      ¬ IsAlgebraic ℚ α ∧ α ≠ 0 ∧ T.eval α ≠ 0 ∧
      ¬ AlgebraicIndependent ℚ (fun i : Fin 1 ↦ f i α) := by
  let α : ℂ := (Real.log 2 : ℂ)
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hα0 : α ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_pos.ne'
  have hexp : Complex.exp α = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hnot_alg : ¬ IsAlgebraic ℚ α := fun hα ↦
    Complex.transcendental_rat_exp_of_isAlgebraic hα0 hα
      (hexp ▸ isAlgebraic_natCast (R := ℚ) (A := ℂ) 2)
  refine ⟨1, 1, 0, ![Complex.exp], α, isSiegelShidlovskySolution_singleton_exp, hnot_alg, hα0,
    by simp, fun h ↦ h.transcendental 0 ?_⟩
  simpa [hexp] using isAlgebraic_natCast (R := ℚ) (A := ℂ) 2

/-- Sharpness of `SiegelShidlovsky.IsSiegelEFunction`: the shifted exponential
`![fun z ↦ Complex.exp (z - 1)]` satisfies the cleared differential system $(1, 1, 0)$ and is
functionally algebraically independent over $\mathbb{C}(z)$, but fails to be a Siegel $E$-function
(since $\exp(-1)$ is transcendental) and evaluates to $1$ at the nonsingular algebraic point
$\alpha = 1$. -/
theorem exists_not_algebraicIndependent_of_not_isSiegelEFunction :
    ∃ (T : Polynomial ℂ) (A : Matrix (Fin 1) (Fin 1) (Polynomial ℂ))
      (b : Fin 1 → Polynomial ℂ) (f : Fin 1 → ℂ → ℂ) (α : ℂ),
      T ≠ 0 ∧
      ¬ (∀ i : Fin 1, IsSiegelEFunction (f i)) ∧
      SatisfiesClearedLinearDiffEq T A b f ∧
      IsAlgIndepOverRatFunc f ∧
      IsNonsingularAlgebraicPoint T α ∧
      ¬ AlgebraicIndependent ℚ (fun i : Fin 1 ↦ f i α) := by
  let f : Fin 1 → ℂ → ℂ := ![fun z : ℂ ↦ Complex.exp (z - 1)]
  refine ⟨1, 1, 0, f, 1, one_ne_zero, ?_, ?_, ?_, isNonsingularAlgebraicPoint_one_one, ?_⟩
  · intro hE
    have h0 : IsAlgebraic ℚ (Complex.exp (-1)) := by
      simpa [f] using (hE 0).isAlgebraic_apply_zero
    exact Complex.transcendental_rat_exp_of_isAlgebraic (neg_ne_zero.mpr one_ne_zero)
      isAlgebraic_one.neg h0
  · rw [satisfiesClearedLinearDiffEq_iff]
    refine ⟨fun i ↦ ?_, fun i z ↦ ?_⟩
    · fin_cases i
      exact Complex.differentiable_exp.comp (differentiable_id.sub (differentiable_const 1))
    · fin_cases i
      have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (w - 1)) (Complex.exp (z - 1)) z := by
        simpa using ((hasDerivAt_id z).sub_const 1).cexp
      simp [f, hd.deriv, Matrix.one_apply]
  · have hc_ne : (Polynomial.C (Complex.exp (-1)) : Polynomial ℂ) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (Complex.exp_ne_zero _)
    have h := isAlgIndepOverRatFunc_singleton_poly_mul_exp hc_ne
    convert h using 1
    ext i z
    fin_cases i
    change Complex.exp (z - 1) = (Polynomial.C (Complex.exp (-1))).eval z * Complex.exp z
    rw [Polynomial.eval_C, ← Complex.exp_add]
    congr 1
    ring
  · intro h
    exact h.transcendental 0 (by simpa [f] using isAlgebraic_one)

/-! ### The Siegel–Shidlovsky Theorem and General Corollaries -/

universe u in
/-- **The Siegel–Shidlovsky theorem** (Siegel 1929; Shidlovsky 1959, 1962): for any finite index
type $\iota$, any admissible Siegel–Shidlovsky solution family $f : \iota \to \mathbb{C} \to
\mathbb{C}$ for a polynomial-cleared first-order inhomogeneous linear differential system
$(T, A, b)$ over $\mathbb{C}[z]$, and any nonsingular nonzero algebraic point
$\alpha \in \overline{\mathbb{Q}}^\times$ for $T$ ($T(\alpha) \neq 0$), the values
$(f_i(\alpha))_{i \in \iota}$ are algebraically independent over $\mathbb{Q}$.

Reference: C. L. Siegel (1929), *Über einige Anwendungen diophantischer Approximationen*;
A. B. Shidlovsky (1959, 1962), *On criteria for algebraic independence of values of a class of
entire functions*, Izv. Akad. Nauk SSSR Ser. Mat. 23 (1959), 35–66 and 26 (1962), 877–910. -/
theorem IsSiegelShidlovskySolution.algebraicIndependent_eval
    {ι : Type u} [Fintype ι] {T : Polynomial ℂ}
    {A : Matrix ι ι (Polynomial ℂ)} {b : ι → Polynomial ℂ} {f : ι → ℂ → ℂ}
    (hf : IsSiegelShidlovskySolution T A b f)
    {α : ℂ} (hα : IsNonsingularAlgebraicPoint T α) :
    AlgebraicIndependent ℚ (fun i : ι ↦ f i α) :=
  algebraicIndependent_eval_main hf.isSiegelEFunction hf.satisfiesClearedLinearDiffEq
    hf.isAlgIndepOverRatFunc hα

/-- Explicit-hypothesis form of the Siegel–Shidlovsky theorem: if $f : \iota \to \mathbb{C} \to
\mathbb{C}$ is a finite family of Siegel $E$-functions satisfying the cleared inhomogeneous linear
differential system $(T, A, b)$ that is functionally algebraically independent over
$\mathbb{C}(z)$, then at every nonzero algebraic point $\alpha \in \overline{\mathbb{Q}}^\times$
with $T(\alpha) \neq 0$, the values $(f_i(\alpha))_{i \in \iota}$ are algebraically independent over
$\mathbb{Q}$. -/
theorem algebraicIndependent_eval {ι : Type*} [Fintype ι] {T : Polynomial ℂ}
    {A : Matrix ι ι (Polynomial ℂ)} {b : ι → Polynomial ℂ}
    {f : ι → ℂ → ℂ} (hE : ∀ i : ι, IsSiegelEFunction (f i))
    (hsol : SatisfiesClearedLinearDiffEq T A b f) (hindep : IsAlgIndepOverRatFunc f)
    {α : ℂ} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hTα : T.eval α ≠ 0) :
    AlgebraicIndependent ℚ (fun i : ι ↦ f i α) := by
  have hpt : IsNonsingularAlgebraicPoint T α :=
    (isNonsingularAlgebraicPoint_iff T α).mpr ⟨hα, hα0, hTα⟩
  exact IsSiegelShidlovskySolution.algebraicIndependent_eval
    ⟨hpt.clearingPoly_ne_zero, hE, hsol, hindep⟩ hpt

/-- Scalar extension of the Siegel–Shidlovsky theorem to the algebraic closure
$\overline{\mathbb{Q}} = \mathrm{integralClosure}(\mathbb{Q}, \mathbb{C})$: for any admissible
Siegel–Shidlovsky solution family $f$ and nonsingular nonzero algebraic point $\alpha$ for $T$, the
values $(f_i(\alpha))_{i \in \iota}$ are algebraically independent over
`integralClosure ℚ ℂ`. -/
theorem IsSiegelShidlovskySolution.algebraicIndependent_eval_integralClosure
    {ι : Type*} [Fintype ι] {T : Polynomial ℂ}
    {A : Matrix ι ι (Polynomial ℂ)} {b : ι → Polynomial ℂ} {f : ι → ℂ → ℂ}
    (hf : IsSiegelShidlovskySolution T A b f)
    {α : ℂ} (hα : IsNonsingularAlgebraicPoint T α) :
    AlgebraicIndependent (integralClosure ℚ ℂ) (fun i : ι ↦ f i α) :=
  (hf.algebraicIndependent_eval hα).integralClosure

/-- Coordinate transcendence consequence of the Siegel–Shidlovsky theorem: every coordinate value
$f_i(\alpha)$ of an admissible Siegel–Shidlovsky solution family at a nonsingular nonzero algebraic
point $\alpha$ for $T$ is transcendental over $\mathbb{Q}$. -/
theorem IsSiegelShidlovskySolution.transcendental_eval
    {ι : Type*} [Fintype ι] {T : Polynomial ℂ}
    {A : Matrix ι ι (Polynomial ℂ)} {b : ι → Polynomial ℂ} {f : ι → ℂ → ℂ}
    (hf : IsSiegelShidlovskySolution T A b f)
    {α : ℂ} (hα : IsNonsingularAlgebraicPoint T α) (i : ι) :
    Transcendental ℚ (f i α) :=
  (hf.algebraicIndependent_eval hα).transcendental i

/-- Explicit-hypothesis coordinate transcendence form of the Siegel–Shidlovsky theorem: every
coordinate value $f_i(\alpha)$ of a finite algebraically independent Siegel $E$-function solution
family at a nonzero algebraic point $\alpha \in \overline{\mathbb{Q}}^\times$ with
$T(\alpha) \neq 0$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_eval {ι : Type*} [Fintype ι] {T : Polynomial ℂ}
    {A : Matrix ι ι (Polynomial ℂ)} {b : ι → Polynomial ℂ}
    {f : ι → ℂ → ℂ} (hE : ∀ i : ι, IsSiegelEFunction (f i))
    (hsol : SatisfiesClearedLinearDiffEq T A b f) (hindep : IsAlgIndepOverRatFunc f)
    {α : ℂ} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hTα : T.eval α ≠ 0) (i : ι) :
    Transcendental ℚ (f i α) :=
  (algebraicIndependent_eval hE hsol hindep hα hα0 hTα).transcendental i

/-- Nonvanishing consequence of the Siegel–Shidlovsky theorem: every coordinate value $f_i(\alpha)$
of an admissible Siegel–Shidlovsky solution family at a nonsingular nonzero algebraic point $\alpha$
for $T$ is nonzero. -/
theorem IsSiegelShidlovskySolution.eval_ne_zero
    {ι : Type*} [Fintype ι] {T : Polynomial ℂ}
    {A : Matrix ι ι (Polynomial ℂ)} {b : ι → Polynomial ℂ} {f : ι → ℂ → ℂ}
    (hf : IsSiegelShidlovskySolution T A b f)
    {α : ℂ} (hα : IsNonsingularAlgebraicPoint T α) (i : ι) :
    f i α ≠ 0 :=
  fun h ↦ hf.transcendental_eval hα i (h ▸ isAlgebraic_zero)

/-- Distinctness consequence of the Siegel–Shidlovsky theorem: the evaluation tuple
$i \mapsto f_i(\alpha)$ of an admissible Siegel–Shidlovsky solution family at any nonsingular
nonzero algebraic point $\alpha$ for $T$ is injective. -/
theorem IsSiegelShidlovskySolution.injective_eval
    {ι : Type*} [Fintype ι] {T : Polynomial ℂ}
    {A : Matrix ι ι (Polynomial ℂ)} {b : ι → Polynomial ℂ} {f : ι → ℂ → ℂ}
    (hf : IsSiegelShidlovskySolution T A b f)
    {α : ℂ} (hα : IsNonsingularAlgebraicPoint T α) :
    Function.Injective (fun i : ι ↦ f i α) :=
  (hf.algebraicIndependent_eval hα).injective

/-- Linear independence over $\mathbb{Q}$ of the values $(f_i(\alpha))_{i \in \iota}$ of an
admissible Siegel–Shidlovsky solution family at any nonsingular nonzero algebraic point $\alpha$
for $T$. -/
theorem IsSiegelShidlovskySolution.linearIndependent_eval
    {ι : Type*} [Fintype ι] {T : Polynomial ℂ}
    {A : Matrix ι ι (Polynomial ℂ)} {b : ι → Polynomial ℂ} {f : ι → ℂ → ℂ}
    (hf : IsSiegelShidlovskySolution T A b f)
    {α : ℂ} (hα : IsNonsingularAlgebraicPoint T α) :
    LinearIndependent ℚ (fun i : ι ↦ f i α) :=
  (hf.algebraicIndependent_eval hα).linearIndependent

/-- Linear independence over $\overline{\mathbb{Q}} = \mathrm{integralClosure}(\mathbb{Q},
\mathbb{C})$ of the values $(f_i(\alpha))_{i \in \iota}$ of an admissible Siegel–Shidlovsky
solution family at any nonsingular nonzero algebraic point $\alpha$ for $T$. -/
theorem IsSiegelShidlovskySolution.linearIndependent_eval_integralClosure
    {ι : Type*} [Fintype ι] {T : Polynomial ℂ}
    {A : Matrix ι ι (Polynomial ℂ)} {b : ι → Polynomial ℂ} {f : ι → ℂ → ℂ}
    (hf : IsSiegelShidlovskySolution T A b f)
    {α : ℂ} (hα : IsNonsingularAlgebraicPoint T α) :
    LinearIndependent (integralClosure ℚ ℂ) (fun i : ι ↦ f i α) :=
  (hf.algebraicIndependent_eval_integralClosure hα).linearIndependent

/-- Every admissible Siegel–Shidlovsky solution family with clearing polynomial $T$ admits a
positive integer evaluation point $1 \le n \le \deg T + 1$ with $T(n) \neq 0$ at which
$(f_i(n))_{i \in \iota}$ is algebraically independent over $\mathbb{Q}$. -/
theorem IsSiegelShidlovskySolution.exists_nat_algebraicIndependent_eval
    {ι : Type*} [Fintype ι] {T : Polynomial ℂ}
    {A : Matrix ι ι (Polynomial ℂ)} {b : ι → Polynomial ℂ} {f : ι → ℂ → ℂ}
    (hf : IsSiegelShidlovskySolution T A b f) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ T.natDegree + 1 ∧ T.eval (n : ℂ) ≠ 0 ∧
      AlgebraicIndependent ℚ (fun i : ι ↦ f i (n : ℂ)) := by
  obtain ⟨n, hn1, hn_le, hpt⟩ :=
    exists_nat_isNonsingularAlgebraicPoint_of_ne_zero hf.clearingPoly_ne_zero
  exact ⟨n, hn1, hn_le, hpt.eval_ne_zero, hf.algebraicIndependent_eval hpt⟩

end SiegelShidlovsky
