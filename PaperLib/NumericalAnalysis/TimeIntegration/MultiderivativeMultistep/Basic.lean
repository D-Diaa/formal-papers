module

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic

import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Dahlquist
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Multiderivative Linear Multistep Methods: Core Definitions, Consistency, and Zero-Stability

Core algebraic and analytic foundations for $(K, L)$ multiderivative linear multistep integrators
on normed vector spaces: step-state and step-derivative coefficient arrays, real vector-space
operations, canonical identification of $(K, 1)$ methods with classical $K$-step linear multistep
methods, generating polynomials $\rho$ and $\sigma_i$, forward-derivative stencils, normed-space
truncation defects, algebraic error constants, polynomial and shifted-monomial consistency
characterizations, normalized companion-matrix zero-stability and Dahlquist's root-condition
equivalence, and linear test stability polynomials, regions of absolute stability, $A$-stability,
$A_0$-stability, and strong stability. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.MultiderivMultistep`, `PaperLib.MultiderivMultistep.equivLinearMultistep`,
  `PaperLib.MultiderivMultistep.rhoPoly`, `PaperLib.MultiderivMultistep.sigmaPoly`,
  `PaperLib.MultiderivMultistep.IsForwardDerivativeStencil`: core $(K, L)$ method structure,
  $(K, 1)$ linear multistep equivalence, generating polynomials, and forward-derivative stencils.
- `PaperLib.MultiderivMultistep.multiderivDefect`, `PaperLib.MultiderivMultistep.errorConstant`,
  `PaperLib.MultiderivMultistep.IsConsistent`,
  `PaperLib.MultiderivMultistep.IsConsistentOfOrder`: normed-space truncation defect, algebraic
  error constants, and consistency predicates.
- `PaperLib.MultiderivMultistep.normalizedLinearMultistep`,
  `PaperLib.MultiderivMultistep.companionMatrix`, `PaperLib.MultiderivMultistep.IsZeroStable`:
  normalized companion matrix and zero-stability.
- `PaperLib.MultiderivMultistep.stabilityPoly`,
  `PaperLib.MultiderivMultistep.stabilityLeadingCoeff`,
  `PaperLib.MultiderivMultistep.stabilityRegion`, `PaperLib.MultiderivMultistep.IsAStable`,
  `PaperLib.MultiderivMultistep.IsA0Stable`, `PaperLib.MultiderivMultistep.IsStronglyStable`:
  linear stability polynomial, region of absolute stability, $A$-stability, $A_0$-stability, and
  strong stability.

## Main results

- `PaperLib.MultiderivMultistep.multiderivDefect_monomial`,
  `PaperLib.MultiderivMultistep.errorConstant_zero_eq_eval_one`,
  `PaperLib.MultiderivMultistep.errorConstant_one_eq_deriv_sub_eval_one`,
  `PaperLib.MultiderivMultistep.isConsistentOfOrder_iff_polynomial_defect_eq_zero`,
  `PaperLib.MultiderivMultistep.isConsistentOfOrder_iff_shifted_monomial_defect_eq_zero`:
  monomial defect identity and polynomial / shifted-monomial consistency equivalences.
- `PaperLib.MultiderivMultistep.isZeroStable_iff_satisfiesDahlquistRootCondition`:
  companion-matrix zero-stability equivalence with Dahlquist's root condition.
- `PaperLib.MultiderivMultistep.equivLinearMultistep_isMultistepAStable_iff`,
  `PaperLib.MultiderivMultistep.IsAStable.isA0Stable`,
  `PaperLib.MultiderivMultistep.IsStronglyStable.isZeroStable`: compatibility of $(K, 1)$
  $A$-stability with classical linear multistep methods, $A$-stability implies $A_0$-stability, and
  strong stability implies zero-stability.

## References

- E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd rev. ed., Springer Series in Computational Mathematics
  **14**, Springer-Verlag, Berlin, 1996, `doi:10.1007/978-3-642-05221-7`,
  ISBN `978-3-540-60452-5`.
- R. Jeltsch, *Stiff Stability of Multistep Multiderivative Methods*, SIAM J. Numer. Anal.
  (1977), `doi:10.1137/0714052`.
-/

public section

open Polynomial

namespace PaperLib

/-- A $K$-step, $L$-derivative linear multistep method $(\alpha, \beta)$, where
$j \in \mathrm{Fin}\,(K + 1)$ indexes the step offset $0, \dots, K$ and $i \in \mathrm{Fin}\,L$
indexes the derivative order $i + 1 \in \{1, \dots, L\}$. -/
@[ext] structure MultiderivMultistep (K L : ℕ) where
  /-- Step-state coefficients $(\alpha_0, \dots, \alpha_K) \in \mathbb{R}^{K+1}$. -/
  alpha : Fin (K + 1) → ℝ
  /-- Step-derivative coefficients $\beta_{i, j} \in \mathbb{R}$ for derivative order $i + 1$ and
  step offset $j$. -/
  beta : Fin L → Fin (K + 1) → ℝ

namespace MultiderivMultistep

section AlgebraicAndGeneratingPolys
variable {K L : ℕ}

/-- Entrywise zero $(K, L)$ multiderivative linear multistep method. -/
instance instZero : Zero (MultiderivMultistep K L) :=
  ⟨⟨fun _ ↦ 0, fun _ _ ↦ 0⟩⟩

/-- Entrywise addition of $(K, L)$ multiderivative linear multistep methods. -/
instance instAdd : Add (MultiderivMultistep K L) :=
  ⟨fun M N ↦ ⟨fun j ↦ M.alpha j + N.alpha j, fun i j ↦ M.beta i j + N.beta i j⟩⟩

/-- Entrywise negation of a $(K, L)$ multiderivative linear multistep method. -/
instance instNeg : Neg (MultiderivMultistep K L) :=
  ⟨fun M ↦ ⟨fun j ↦ -M.alpha j, fun i j ↦ -M.beta i j⟩⟩

/-- Entrywise subtraction of $(K, L)$ multiderivative linear multistep methods. -/
instance instSub : Sub (MultiderivMultistep K L) :=
  ⟨fun M N ↦ ⟨fun j ↦ M.alpha j - N.alpha j, fun i j ↦ M.beta i j - N.beta i j⟩⟩

/-- Real scalar multiplication on $(K, L)$ multiderivative linear multistep methods. -/
instance instSMulReal : SMul ℝ (MultiderivMultistep K L) :=
  ⟨fun c M ↦ ⟨fun j ↦ c * M.alpha j, fun i j ↦ c * M.beta i j⟩⟩

@[simp, grind =] lemma zero_alpha (j : Fin (K + 1)) :
    (0 : MultiderivMultistep K L).alpha j = 0 := by rfl

@[simp, grind =] lemma zero_beta (i : Fin L) (j : Fin (K + 1)) :
    (0 : MultiderivMultistep K L).beta i j = 0 := by rfl

@[simp, grind =] lemma add_alpha (M N : MultiderivMultistep K L) (j : Fin (K + 1)) :
    (M + N).alpha j = M.alpha j + N.alpha j := by rfl

@[simp, grind =] lemma add_beta (M N : MultiderivMultistep K L) (i : Fin L) (j : Fin (K + 1)) :
    (M + N).beta i j = M.beta i j + N.beta i j := by rfl

@[simp, grind =] lemma neg_alpha (M : MultiderivMultistep K L) (j : Fin (K + 1)) :
    (-M).alpha j = -M.alpha j := by rfl

@[simp, grind =] lemma neg_beta (M : MultiderivMultistep K L) (i : Fin L) (j : Fin (K + 1)) :
    (-M).beta i j = -M.beta i j := by rfl

@[simp, grind =] lemma sub_alpha (M N : MultiderivMultistep K L) (j : Fin (K + 1)) :
    (M - N).alpha j = M.alpha j - N.alpha j := by rfl

@[simp, grind =] lemma sub_beta (M N : MultiderivMultistep K L) (i : Fin L) (j : Fin (K + 1)) :
    (M - N).beta i j = M.beta i j - N.beta i j := by rfl

@[simp, grind =] lemma smul_alpha (c : ℝ) (M : MultiderivMultistep K L) (j : Fin (K + 1)) :
    (c • M).alpha j = c * M.alpha j := by rfl

@[simp, grind =] lemma smul_beta (c : ℝ) (M : MultiderivMultistep K L) (i : Fin L)
    (j : Fin (K + 1)) : (c • M).beta i j = c * M.beta i j := by rfl

/-- Additive commutative group structure on `PaperLib.MultiderivMultistep K L`. -/
instance instAddCommGroup : AddCommGroup (MultiderivMultistep K L) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  add_comm a b := by ext <;> simp [add_comm]

/-- Real vector-space structure on `PaperLib.MultiderivMultistep K L`. -/
instance instModuleReal : Module ℝ (MultiderivMultistep K L) where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [mul_add]
  add_smul c d a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

/-- Canonical equivalence between $(K, 1)$ multiderivative methods and classical $K$-step linear
multistep methods, identifying `M.beta 0` with `LinearMultistep.beta`. -/
def equivLinearMultistep : MultiderivMultistep K 1 ≃ LinearMultistep K where
  toFun M := { alpha := M.alpha, beta := M.beta 0 }
  invFun M := { alpha := M.alpha, beta := fun _ ↦ M.beta }
  left_inv M := by
    ext i j
    · rfl
    · dsimp
      rw [Subsingleton.elim i 0]
  right_inv M := by ext <;> rfl

@[simp] lemma equivLinearMultistep_apply (M : MultiderivMultistep K 1) :
    equivLinearMultistep M = { alpha := M.alpha, beta := M.beta 0 } := by rfl

@[simp] lemma equivLinearMultistep_symm_apply (M : LinearMultistep K) :
    equivLinearMultistep.symm M = { alpha := M.alpha, beta := fun _ ↦ M.beta } := by rfl

/-- First generating polynomial
$\rho(\zeta) = \sum_{j=0}^K \alpha_j \zeta^j \in \mathbb{R}[\zeta]$. -/
noncomputable def rhoPoly (M : MultiderivMultistep K L) : ℝ[X] :=
  ∑ j : Fin (K + 1), C (M.alpha j) * X ^ (j : ℕ)

/-- Definitional unfolding of `rhoPoly`. -/
lemma rhoPoly_def (M : MultiderivMultistep K L) :
    M.rhoPoly = ∑ j : Fin (K + 1), C (M.alpha j) * X ^ (j : ℕ) := by rfl

/-- Generating polynomial
$\sigma_i(\zeta) = \sum_{j=0}^K \beta_{i, j} \zeta^j \in \mathbb{R}[\zeta]$ for derivative order
$i + 1$. -/
noncomputable def sigmaPoly (M : MultiderivMultistep K L) (i : Fin L) : ℝ[X] :=
  ∑ j : Fin (K + 1), C (M.beta i j) * X ^ (j : ℕ)

/-- Definitional unfolding of `sigmaPoly`. -/
lemma sigmaPoly_def (M : MultiderivMultistep K L) (i : Fin L) :
    M.sigmaPoly i = ∑ j : Fin (K + 1), C (M.beta i j) * X ^ (j : ℕ) := by rfl

private lemma coeff_fin_sum (c : Fin (K + 1) → ℝ) (j : Fin (K + 1)) :
    (∑ r : Fin (K + 1), C (c r) * X ^ (r : ℕ)).coeff (j : ℕ) = c j := by
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro r _ hr
    simp [show (j : ℕ) ≠ (r : ℕ) from fun h ↦ hr (Fin.ext h.symm)]
  · intro h
    exact False.elim (h (Finset.mem_univ j))

private lemma coeff_fin_sum_of_gt (c : Fin (K + 1) → ℝ) {m : ℕ} (hm : K < m) :
    (∑ r : Fin (K + 1), C (c r) * X ^ (r : ℕ)).coeff m = 0 := by
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun r _ ↦ by
    simp [coeff_C_mul, coeff_X_pow, show m ≠ (r : ℕ) by have := r.isLt; omega]

@[simp, grind =] lemma coeff_rhoPoly (M : MultiderivMultistep K L) (j : Fin (K + 1)) :
    M.rhoPoly.coeff (j : ℕ) = M.alpha j :=
  coeff_fin_sum M.alpha j

@[simp, grind =] lemma coeff_sigmaPoly (M : MultiderivMultistep K L) (i : Fin L)
    (j : Fin (K + 1)) : (M.sigmaPoly i).coeff (j : ℕ) = M.beta i j :=
  coeff_fin_sum (M.beta i) j

@[simp, grind =] lemma coeff_rhoPoly_of_gt (M : MultiderivMultistep K L) {m : ℕ} (hm : K < m) :
    M.rhoPoly.coeff m = 0 :=
  coeff_fin_sum_of_gt M.alpha hm

@[simp, grind =] lemma coeff_sigmaPoly_of_gt (M : MultiderivMultistep K L) (i : Fin L) {m : ℕ}
    (hm : K < m) : (M.sigmaPoly i).coeff m = 0 :=
  coeff_fin_sum_of_gt (M.beta i) hm

@[simp, grind =] lemma rhoPoly_zero : (0 : MultiderivMultistep K L).rhoPoly = 0 := by
  simp [rhoPoly]

@[simp, grind =] lemma sigmaPoly_zero (i : Fin L) :
    (0 : MultiderivMultistep K L).sigmaPoly i = 0 := by
  simp [sigmaPoly]

@[simp, grind =] lemma rhoPoly_add (M N : MultiderivMultistep K L) :
    (M + N).rhoPoly = M.rhoPoly + N.rhoPoly := by
  simp only [rhoPoly, add_alpha, map_add, add_mul, Finset.sum_add_distrib]

@[simp, grind =] lemma sigmaPoly_add (M N : MultiderivMultistep K L) (i : Fin L) :
    (M + N).sigmaPoly i = M.sigmaPoly i + N.sigmaPoly i := by
  simp only [sigmaPoly, add_beta, map_add, add_mul, Finset.sum_add_distrib]

@[simp, grind =] lemma rhoPoly_smul (c : ℝ) (M : MultiderivMultistep K L) :
    (c • M).rhoPoly = c • M.rhoPoly := by
  simp only [rhoPoly, smul_alpha, Finset.smul_sum, map_mul, smul_eq_C_mul, mul_assoc]

@[simp, grind =] lemma sigmaPoly_smul (c : ℝ) (M : MultiderivMultistep K L) (i : Fin L) :
    (c • M).sigmaPoly i = c • M.sigmaPoly i := by
  simp only [sigmaPoly, smul_beta, Finset.smul_sum, map_mul, smul_eq_C_mul, mul_assoc]

/-- For a $(K, 1)$ method, `equivLinearMultistep` preserves $\rho$. -/
lemma equivLinearMultistep_rhoPoly (M : MultiderivMultistep K 1) :
    (equivLinearMultistep M).rhoPoly = M.rhoPoly := by rfl

/-- For a $(K, 1)$ method, `equivLinearMultistep` maps $\sigma_0$ to $\sigma$. -/
lemma equivLinearMultistep_sigmaPoly (M : MultiderivMultistep K 1) :
    (equivLinearMultistep M).sigmaPoly = M.sigmaPoly 0 := by rfl

/-- The degree of $\rho$ is at most $K$. -/
@[simp] lemma natDegree_rhoPoly_le (M : MultiderivMultistep K L) :
    M.rhoPoly.natDegree ≤ K :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hm ↦ M.coeff_rhoPoly_of_gt hm

/-- The degree of $\sigma_i$ is at most $K$. -/
@[simp] lemma natDegree_sigmaPoly_le (M : MultiderivMultistep K L) (i : Fin L) :
    (M.sigmaPoly i).natDegree ≤ K :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hm ↦ M.coeff_sigmaPoly_of_gt i hm

/-- When the leading step coefficient $\alpha_K$ is nonzero, $\mathrm{natDegree}(\rho) = K$. -/
@[simp, grind =] lemma natDegree_rhoPoly_eq_of_ne_zero {M : MultiderivMultistep K L}
    (h : M.alpha (Fin.last K) ≠ 0) : M.rhoPoly.natDegree = K := by
  have hck : M.rhoPoly.coeff K = M.alpha (Fin.last K) := by
    simpa using M.coeff_rhoPoly (Fin.last K)
  exact le_antisymm M.natDegree_rhoPoly_le (le_natDegree_of_ne_zero (hck.symm ▸ h))

/-- Forward-derivative stencil property: $\beta_{i, j} = 0$ for all $i \in \mathrm{Fin}\,L$ and all
non-leading step offsets $0 \le j < K$. -/
def IsForwardDerivativeStencil (M : MultiderivMultistep K L) : Prop :=
  ∀ (i : Fin L) (j : Fin K), M.beta i (Fin.castSucc j) = 0

/-- Definitional unfolding of `IsForwardDerivativeStencil`. -/
lemma isForwardDerivativeStencil_def (M : MultiderivMultistep K L) :
    M.IsForwardDerivativeStencil =
      (∀ (i : Fin L) (j : Fin K), M.beta i (Fin.castSucc j) = 0) := by rfl

@[grind =] lemma isForwardDerivativeStencil_iff {M : MultiderivMultistep K L} :
    M.IsForwardDerivativeStencil ↔
      ∀ (i : Fin L) (j : Fin K), M.beta i (Fin.castSucc j) = 0 := by exact Iff.rfl

/-- Forward-derivative stencils are preserved under arbitrary real scalar multiplication. -/
lemma IsForwardDerivativeStencil.smul {M : MultiderivMultistep K L}
    (hM : M.IsForwardDerivativeStencil) (c : ℝ) : (c • M).IsForwardDerivativeStencil :=
  fun i j ↦ by simp [hM i j]

/-- Scaling a method by a nonzero real constant preserves `IsForwardDerivativeStencil`. -/
@[grind =] lemma isForwardDerivativeStencil_smul_iff {M : MultiderivMultistep K L} {c : ℝ}
    (hc : c ≠ 0) : (c • M).IsForwardDerivativeStencil ↔ M.IsForwardDerivativeStencil := by
  simp [IsForwardDerivativeStencil, hc]

/-- For a forward-derivative stencil method, every derivative generating polynomial reduces to a
single monomial $\sigma_i(\zeta) = \beta_{i, K} \zeta^K$. -/
theorem IsForwardDerivativeStencil.sigmaPoly_eq {M : MultiderivMultistep K L}
    (hM : M.IsForwardDerivativeStencil) (i : Fin L) :
    M.sigmaPoly i = C (M.beta i (Fin.last K)) * X ^ K := by
  rw [sigmaPoly_def, Fin.sum_univ_castSucc]
  simp [hM i, Fin.val_last]

end AlgebraicAndGeneratingPolys

section DefectAndConsistency
variable {K L : ℕ}

/-- Normed-space multiderivative truncation defect
$\mathcal{L}_{\mathcal{M}}[y; t, h] = \sum_{j=0}^K \alpha_j y(t + j h) -
\sum_{i=1}^L h^i \sum_{j=0}^K \beta_{i-1, j} y^{(i)}(t + j h)$. -/
noncomputable def multiderivDefect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : MultiderivMultistep K L) (y : ℝ → E) (t h : ℝ) : E :=
  (∑ j : Fin (K + 1), M.alpha j • y (t + (j : ℝ) * h)) -
    ∑ i : Fin L, (h ^ ((i : ℕ) + 1)) •
      ∑ j : Fin (K + 1), M.beta i j • iteratedDeriv ((i : ℕ) + 1) y (t + (j : ℝ) * h)

/-- Definitional unfolding of `multiderivDefect`. -/
lemma multiderivDefect_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : MultiderivMultistep K L) (y : ℝ → E) (t h : ℝ) :
    M.multiderivDefect y t h =
      (∑ j : Fin (K + 1), M.alpha j • y (t + (j : ℝ) * h)) -
        ∑ i : Fin L, (h ^ ((i : ℕ) + 1)) •
          ∑ j : Fin (K + 1), M.beta i j • iteratedDeriv ((i : ℕ) + 1) y (t + (j : ℝ) * h) := by
  rfl

@[simp, grind =] lemma multiderivDefect_zero_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (y : ℝ → E) (t h : ℝ) :
    (0 : MultiderivMultistep K L).multiderivDefect y t h = 0 := by
  simp [multiderivDefect]

@[simp, grind =] lemma multiderivDefect_add_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M N : MultiderivMultistep K L) (y : ℝ → E) (t h : ℝ) :
    (M + N).multiderivDefect y t h = M.multiderivDefect y t h + N.multiderivDefect y t h := by
  simp only [multiderivDefect, add_alpha, add_beta, add_smul, Finset.sum_add_distrib, smul_add]
  abel

@[simp, grind =] lemma multiderivDefect_smul_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) (M : MultiderivMultistep K L) (y : ℝ → E) (t h : ℝ) :
    (c • M).multiderivDefect y t h = c • M.multiderivDefect y t h := by
  simp only [multiderivDefect, smul_alpha, smul_beta, smul_sub, Finset.smul_sum, mul_smul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

/-- Algebraic error constants $(C_q(\mathcal{M}))_{q \ge 0}$ of a $(K, L)$ multiderivative linear
multistep method. -/
noncomputable def errorConstant (M : MultiderivMultistep K L) (q : ℕ) : ℝ :=
  (∑ j : Fin (K + 1), (((j : ℕ) : ℝ) ^ q / (q.factorial : ℝ)) * M.alpha j) -
    ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ (i : ℕ) + 1 ≤ q),
      ∑ j : Fin (K + 1),
        (((j : ℕ) : ℝ) ^ (q - ((i : ℕ) + 1)) / ((q - ((i : ℕ) + 1)).factorial : ℝ)) * M.beta i j

/-- Definitional unfolding of `errorConstant`. -/
lemma errorConstant_def (M : MultiderivMultistep K L) (q : ℕ) :
    M.errorConstant q =
      (∑ j : Fin (K + 1), (((j : ℕ) : ℝ) ^ q / (q.factorial : ℝ)) * M.alpha j) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ (i : ℕ) + 1 ≤ q),
          ∑ j : Fin (K + 1),
            (((j : ℕ) : ℝ) ^ (q - ((i : ℕ) + 1)) / ((q - ((i : ℕ) + 1)).factorial : ℝ)) *
              M.beta i j := by rfl

@[simp, grind =] lemma errorConstant_zero_method (q : ℕ) :
    (0 : MultiderivMultistep K L).errorConstant q = 0 := by
  simp [errorConstant]

@[simp, grind =] lemma errorConstant_add (M N : MultiderivMultistep K L) (q : ℕ) :
    (M + N).errorConstant q = M.errorConstant q + N.errorConstant q := by
  simp only [errorConstant, add_alpha, add_beta, mul_add, Finset.sum_add_distrib]
  ring

@[simp, grind =] lemma errorConstant_smul (c : ℝ) (M : MultiderivMultistep K L) (q : ℕ) :
    (c • M).errorConstant q = c * M.errorConstant q := by
  simp only [errorConstant, smul_alpha, smul_beta, mul_sub, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma iteratedDeriv_eval_poly (P : ℝ[X]) :
    ∀ m : ℕ, iteratedDeriv m (fun τ : ℝ ↦ P.eval τ) = fun τ ↦ (derivative^[m] P).eval τ
  | 0 => by rfl
  | m + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_eval_poly P m]
    ext τ
    rw [Function.iterate_succ_apply', Polynomial.deriv]

private lemma iterate_derivative_comp_affine (P : ℝ[X]) (t h : ℝ) :
    ∀ m : ℕ, derivative^[m] (P.comp (C t + C h * X)) =
      C (h ^ m) * (derivative^[m] P).comp (C t + C h * X)
  | 0 => by simp
  | m + 1 => by
    have hlin : derivative (C t + C h * X) = C h := by
      rw [derivative_add, derivative_C, derivative_C_mul, derivative_X, mul_one, zero_add]
    rw [Function.iterate_succ_apply', iterate_derivative_comp_affine P t h, derivative_C_mul,
      derivative_comp, hlin, ← mul_assoc, ← map_mul, ← pow_succ, Function.iterate_succ_apply']

private lemma multiderivDefect_eval_poly_eq (M : MultiderivMultistep K L) (P : ℝ[X]) (t h : ℝ) :
    M.multiderivDefect (fun τ ↦ P.eval τ) t h =
      M.multiderivDefect (fun s ↦ (P.comp (C t + C h * X)).eval s) 0 1 := by
  rw [multiderivDefect, multiderivDefect]
  simp_rw [iteratedDeriv_eval_poly, iterate_derivative_comp_affine]
  simp only [zero_add, mul_one, one_pow, eval_mul, eval_C, eval_comp, eval_add, eval_X,
    smul_eq_mul, one_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm h (j : ℝ)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm h (j : ℝ)]
    ring

private lemma multiderivDefect_eval_finsetSum {ι : Type*} (M : MultiderivMultistep K L)
    (S : Finset ι) (c : ι → ℝ) (F : ι → ℝ[X]) :
    M.multiderivDefect (fun τ ↦ (∑ r ∈ S, C (c r) * F r).eval τ) 0 1 =
      ∑ r ∈ S, c r * M.multiderivDefect (fun τ ↦ (F r).eval τ) 0 1 := by
  have hlhs : M.multiderivDefect (fun τ ↦ (∑ r ∈ S, C (c r) * F r).eval τ) 0 1 =
      (∑ j : Fin (K + 1), M.alpha j * ∑ r ∈ S, c r * (F r).eval (j : ℝ)) -
        ∑ i : Fin L, ∑ j : Fin (K + 1),
          M.beta i j * ∑ r ∈ S, c r * (derivative^[(i : ℕ) + 1] (F r)).eval (j : ℝ) := by
    rw [multiderivDefect]
    simp_rw [iteratedDeriv_eval_poly (∑ r ∈ S, C (c r) * F r)]
    simp only [zero_add, mul_one, one_pow, smul_eq_mul, one_mul, iterate_derivative_sum,
      iterate_derivative_C_mul, eval_finsetSum, eval_mul, eval_C]
  rw [hlhs]
  have hrhs : (∑ r ∈ S, c r * M.multiderivDefect (fun τ ↦ (F r).eval τ) 0 1) =
      ∑ r ∈ S, c r * ((∑ j : Fin (K + 1), M.alpha j * (F r).eval (j : ℝ)) -
        ∑ i : Fin L, ∑ j : Fin (K + 1),
          M.beta i j * (derivative^[(i : ℕ) + 1] (F r)).eval (j : ℝ)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [multiderivDefect]
    simp_rw [iteratedDeriv_eval_poly (F r)]
    simp only [zero_add, mul_one, one_pow, smul_eq_mul, one_mul]
  rw [hrhs]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · trans (∑ i : Fin L, ∑ r ∈ S, ∑ j : Fin (K + 1),
        M.beta i j * (c r * (derivative^[(i : ℕ) + 1] (F r)).eval (j : ℝ)))
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Monomial defect identity: evaluating `multiderivDefect` on $\tau \mapsto \tau^q$ at $t = 0$
and $h = 1$ yields $q! \, C_q(\mathcal{M})$. -/
theorem multiderivDefect_monomial (M : MultiderivMultistep K L) (q : ℕ) :
    M.multiderivDefect (fun τ : ℝ ↦ τ ^ q) 0 1 = (q.factorial : ℝ) * M.errorConstant q := by
  have hev : (fun τ : ℝ ↦ τ ^ q) = fun τ : ℝ ↦ (X ^ q : ℝ[X]).eval τ := by
    ext τ; simp
  rw [hev, multiderivDefect]
  simp_rw [iteratedDeriv_eval_poly, iterate_derivative_X_pow_eq_C_mul]
  simp only [zero_add, mul_one, one_pow, eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul, one_mul,
    errorConstant, mul_sub, Finset.mul_sum]
  have hfac : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hfac]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (i : ℕ) + 1 ≤ q
    · simp only [hi, ite_true]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub_fac : ((q - ((i : ℕ) + 1)).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hdesc : ((q - ((i : ℕ) + 1)).factorial : ℝ) *
          (q.descFactorial ((i : ℕ) + 1) : ℝ) = (q.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_mul_descFactorial hi
      rw [eq_comm]
      calc (q.factorial : ℝ) *
            ((((j : ℕ) : ℝ) ^ (q - ((i : ℕ) + 1)) / ((q - ((i : ℕ) + 1)).factorial : ℝ)) *
              M.beta i j)
          = (((q - ((i : ℕ) + 1)).factorial : ℝ) * (q.descFactorial ((i : ℕ) + 1) : ℝ)) *
              ((((j : ℕ) : ℝ) ^ (q - ((i : ℕ) + 1)) / ((q - ((i : ℕ) + 1)).factorial : ℝ)) *
                M.beta i j) := by rw [hdesc]
        _ = M.beta i j * ((q.descFactorial ((i : ℕ) + 1) : ℝ) *
              ((j : ℕ) : ℝ) ^ (q - ((i : ℕ) + 1))) := by field_simp [hsub_fac]
    · simp only [hi, ite_false]
      have hlt : q < (i : ℕ) + 1 := Nat.lt_of_not_ge hi
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
        simp

/-- The zeroth error constant $C_0(\mathcal{M})$ equals $\rho(1)$. -/
theorem errorConstant_zero_eq_eval_one (M : MultiderivMultistep K L) :
    M.errorConstant 0 = M.rhoPoly.eval 1 := by
  simp [errorConstant, rhoPoly, eval_finsetSum]

private lemma rhoPoly_derivative_eval_one (M : MultiderivMultistep K L) :
    M.rhoPoly.derivative.eval 1 = ∑ j : Fin (K + 1), M.alpha j * (j : ℝ) := by
  simp only [rhoPoly, derivative_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | _
  · simp [hj0]
  · rw [derivative_C_mul_X_pow]
    simp

/-- For $L \ge 1$, the first error constant $C_1(\mathcal{M})$ equals $\rho'(1) - \sigma_0(1)$. -/
theorem errorConstant_one_eq_deriv_sub_eval_one (M : MultiderivMultistep K L) (hL : 0 < L) :
    M.errorConstant 1 = M.rhoPoly.derivative.eval 1 - (M.sigmaPoly ⟨0, hL⟩).eval 1 := by
  have hfilt : Finset.univ.filter (fun i : Fin L ↦ (i : ℕ) + 1 ≤ 1) = {⟨0, hL⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [errorConstant, hfilt, Finset.sum_singleton, rhoPoly_derivative_eval_one]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, Nat.sub_self, pow_zero,
    Nat.factorial_zero, one_mul, sigmaPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    one_pow, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- A $(K, L)$ multiderivative linear multistep method is consistent if
$C_0(\mathcal{M}) = 0$ and $C_1(\mathcal{M}) = 0$. -/
def IsConsistent (M : MultiderivMultistep K L) : Prop :=
  M.errorConstant 0 = 0 ∧ M.errorConstant 1 = 0

/-- Definitional unfolding of `IsConsistent`. -/
lemma isConsistent_def (M : MultiderivMultistep K L) :
    M.IsConsistent = (M.errorConstant 0 = 0 ∧ M.errorConstant 1 = 0) := by rfl

@[grind =] lemma isConsistent_iff_errorConstant {M : MultiderivMultistep K L} :
    M.IsConsistent ↔ M.errorConstant 0 = 0 ∧ M.errorConstant 1 = 0 := by exact Iff.rfl

/-- Consistency of order at least $p$: $C_q(\mathcal{M}) = 0$ for all $0 \le q \le p$. -/
def IsConsistentOfOrder (M : MultiderivMultistep K L) (p : ℕ) : Prop :=
  ∀ q ≤ p, M.errorConstant q = 0

/-- Definitional unfolding of `IsConsistentOfOrder`. -/
lemma isConsistentOfOrder_def (M : MultiderivMultistep K L) (p : ℕ) :
    M.IsConsistentOfOrder p = (∀ q ≤ p, M.errorConstant q = 0) := by rfl

@[grind =] lemma isConsistentOfOrder_iff {M : MultiderivMultistep K L} {p : ℕ} :
    M.IsConsistentOfOrder p ↔ ∀ q ≤ p, M.errorConstant q = 0 := by exact Iff.rfl

/-- Algebraic characterization of consistency for $L \ge 1$: $\rho(1) = 0$ and
$\rho'(1) = \sigma_0(1)$. -/
theorem isConsistent_iff {M : MultiderivMultistep K L} (hL : 0 < L) :
    M.IsConsistent ↔
      M.rhoPoly.eval 1 = 0 ∧ M.rhoPoly.derivative.eval 1 = (M.sigmaPoly ⟨0, hL⟩).eval 1 := by
  rw [isConsistent_def, errorConstant_zero_eq_eval_one,
    errorConstant_one_eq_deriv_sub_eval_one M hL, sub_eq_zero]

/-- Consistency is equivalent to consistency of order at least $1$. -/
lemma isConsistent_iff_isConsistentOfOrder_one {M : MultiderivMultistep K L} :
    M.IsConsistent ↔ M.IsConsistentOfOrder 1 := by
  rw [isConsistent_def, isConsistentOfOrder_iff]
  exact ⟨fun ⟨h0, h1⟩ q hq ↦ by interval_cases q <;> assumption,
    fun h ↦ ⟨h 0 (by omega), h 1 le_rfl⟩⟩

/-- Order-$p$ consistency is invariant under nonzero real scalar multiplication. -/
@[grind =] lemma isConsistentOfOrder_smul_iff {M : MultiderivMultistep K L} {p : ℕ} {c : ℝ}
    (hc : c ≠ 0) : (c • M).IsConsistentOfOrder p ↔ M.IsConsistentOfOrder p := by
  simp [IsConsistentOfOrder, hc]

/-- Consistency is invariant under nonzero real scalar multiplication. -/
@[grind =] lemma isConsistent_smul_iff {M : MultiderivMultistep K L} {c : ℝ} (hc : c ≠ 0) :
    (c • M).IsConsistent ↔ M.IsConsistent := by
  simp [IsConsistent, hc]

/-- Polynomial exactness characterization of order-$p$ consistency: $\mathcal{M}$ is consistent of
order at least $p$ if and only if $\mathcal{L}_{\mathcal{M}}[P; t, h] = 0$ for every real
polynomial $P$ of degree at most $p$ and all $t, h \in \mathbb{R}$. -/
theorem isConsistentOfOrder_iff_polynomial_defect_eq_zero (M : MultiderivMultistep K L) {p : ℕ} :
    M.IsConsistentOfOrder p ↔
      ∀ P : ℝ[X], P.natDegree ≤ p → ∀ t h : ℝ,
        M.multiderivDefect (fun τ ↦ P.eval τ) t h = 0 := by
  refine ⟨fun hM P hPdeg t h ↦ ?_, fun hpoly q hq ↦ ?_⟩
  · rw [multiderivDefect_eval_poly_eq]
    let Q : ℝ[X] := P.comp (C t + C h * X)
    have haff_deg : (C t + C h * X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le h X).trans natDegree_X_le))
    have hQdeg : Q.natDegree ≤ p :=
      (natDegree_comp_le).trans ((Nat.mul_le_mul hPdeg haff_deg).trans (by omega))
    have hQexp : Q = ∑ q ∈ Finset.range (p + 1), C (Q.coeff q) * X ^ q := by
      simpa [C_mul_X_pow_eq_monomial] using as_sum_range' Q (p + 1) (Nat.lt_succ_of_le hQdeg)
    change M.multiderivDefect (fun s ↦ Q.eval s) 0 1 = 0
    rw [hQexp, multiderivDefect_eval_finsetSum]
    refine Finset.sum_eq_zero fun q hq_mem ↦ ?_
    have hq_le : q ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq_mem)
    have hm := M.multiderivDefect_monomial q
    simp only [eval_pow, eval_X]
    rw [hm, hM q hq_le, mul_zero, mul_zero]
  · have h0 := hpoly (X ^ q) (by simp [hq]) 0 1
    simp only [eval_pow, eval_X] at h0
    rw [multiderivDefect_monomial] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr q.factorial_ne_zero)

/-- Shifted-monomial characterization of order-$p$ consistency: for any shift $t_0 \in \mathbb{R}$,
$\mathcal{M}$ is consistent of order at least $p$ if and only if
$\mathcal{L}_{\mathcal{M}}[\tau \mapsto (\tau - t_0)^q; 0, 1] = 0$ for all $0 \le q \le p$. -/
theorem isConsistentOfOrder_iff_shifted_monomial_defect_eq_zero (M : MultiderivMultistep K L)
    (t₀ : ℝ) {p : ℕ} :
    M.IsConsistentOfOrder p ↔
      ∀ q ≤ p, M.multiderivDefect (fun τ : ℝ ↦ (τ - t₀) ^ q) 0 1 = 0 := by
  rw [isConsistentOfOrder_iff_polynomial_defect_eq_zero]
  refine ⟨fun hpoly q hq ↦ ?_, fun hshift ↦ ?_⟩
  · have hdeg : ((X - C t₀ : ℝ[X]) ^ q).natDegree ≤ p := by
      refine (natDegree_pow_le).trans ?_
      rw [natDegree_X_sub_C, mul_one]
      exact hq
    simpa using hpoly ((X - C t₀) ^ q) hdeg 0 1
  · rw [← isConsistentOfOrder_iff_polynomial_defect_eq_zero]
    intro q hq
    have hexp : (X ^ q : ℝ[X]) =
        ∑ r ∈ Finset.range (q + 1),
          C ((q.choose r : ℝ) * t₀ ^ (q - r)) * (X - C t₀) ^ r := by
      calc (X ^ q : ℝ[X]) = ((X - C t₀) + C t₀) ^ q := by ring
        _ = ∑ r ∈ Finset.range (q + 1),
              (X - C t₀) ^ r * (C t₀) ^ (q - r) * (q.choose r : ℝ[X]) := add_pow _ _ q
        _ = ∑ r ∈ Finset.range (q + 1),
              C ((q.choose r : ℝ) * t₀ ^ (q - r)) * (X - C t₀) ^ r := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              simp only [← C_pow, ← C_eq_natCast, map_mul]
              ring
    have hd : M.multiderivDefect (fun τ : ℝ ↦ τ ^ q) 0 1 = 0 := by
      have hev : (fun τ : ℝ ↦ τ ^ q) = fun τ : ℝ ↦ (X ^ q : ℝ[X]).eval τ := by ext; simp
      rw [hev, hexp, multiderivDefect_eval_finsetSum]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_le : r ≤ p := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans hq
      have hsr : (fun τ : ℝ ↦ ((X - C t₀ : ℝ[X]) ^ r).eval τ) = fun τ ↦ (τ - t₀) ^ r := by
        ext; simp
      rw [hsr, hshift r hr_le, mul_zero]
    rw [multiderivDefect_monomial] at hd
    exact (mul_eq_zero.mp hd).resolve_left (Nat.cast_ne_zero.mpr q.factorial_ne_zero)

end DefectAndConsistency

section ZeroStability
variable {K L : ℕ}

/-- Associated normalized $K$-step linear multistep method $(\alpha / \alpha_K, 0)$. -/
noncomputable def normalizedLinearMultistep (M : MultiderivMultistep K L) : LinearMultistep K where
  alpha j := M.alpha j / M.alpha (Fin.last K)
  beta _ := 0

/-- Definitional unfolding of `normalizedLinearMultistep`. -/
lemma normalizedLinearMultistep_def (M : MultiderivMultistep K L) :
    M.normalizedLinearMultistep =
      { alpha := fun j ↦ M.alpha j / M.alpha (Fin.last K), beta := 0 } := by rfl

@[simp, grind =] lemma normalizedLinearMultistep_alpha (M : MultiderivMultistep K L)
    (j : Fin (K + 1)) :
    M.normalizedLinearMultistep.alpha j = M.alpha j / M.alpha (Fin.last K) := by rfl

@[simp, grind =] lemma normalizedLinearMultistep_beta (M : MultiderivMultistep K L)
    (j : Fin (K + 1)) : M.normalizedLinearMultistep.beta j = 0 := by rfl

@[simp, grind =] lemma normalizedLinearMultistep_smul {M : MultiderivMultistep K L} {c : ℝ}
    (hc : c ≠ 0) : (c • M).normalizedLinearMultistep = M.normalizedLinearMultistep := by
  ext j
  · simp [mul_div_mul_left _ _ hc]
  · rfl

private lemma normalizedLinearMultistep_rhoPoly (M : MultiderivMultistep K L) :
    M.normalizedLinearMultistep.rhoPoly = C (M.alpha (Fin.last K))⁻¹ * M.rhoPoly := by
  simp only [LinearMultistep.rhoPoly_def, rhoPoly_def, normalizedLinearMultistep_alpha,
    div_eq_inv_mul, map_mul, Finset.mul_sum, mul_assoc]

/-- Normalized Frobenius companion matrix $C_\rho \in \mathbb{R}^{K \times K}$ of a $(K, L)$
multiderivative linear multistep method. -/
noncomputable def companionMatrix (M : MultiderivMultistep K L) : Matrix (Fin K) (Fin K) ℝ :=
  M.normalizedLinearMultistep.companionMatrix

/-- Definitional unfolding of `companionMatrix`. -/
lemma companionMatrix_def (M : MultiderivMultistep K L) :
    M.companionMatrix = M.normalizedLinearMultistep.companionMatrix := by rfl

@[simp, grind =] lemma companionMatrix_apply (M : MultiderivMultistep K L) (r s : Fin K) :
    M.companionMatrix r s =
      if (r : ℕ) + 1 < K then (if (s : ℕ) = (r : ℕ) + 1 then 1 else 0)
      else -(M.alpha (Fin.castSucc s) / M.alpha (Fin.last K)) := by rfl

@[simp, grind =] lemma companionMatrix_smul {M : MultiderivMultistep K L} {c : ℝ} (hc : c ≠ 0) :
    (c • M).companionMatrix = M.companionMatrix := by
  simp [companionMatrix, hc]

/-- Zero-stability of a $(K, L)$ multiderivative linear multistep method: $\alpha_K \ne 0$ and the
powers of the normalized companion matrix $C_\rho$ are uniformly bounded in $\|\cdot\|_\infty$. -/
def IsZeroStable (M : MultiderivMultistep K L) : Prop :=
  M.alpha (Fin.last K) ≠ 0 ∧
    ∃ C ≥ (1 : ℝ), ∀ n : ℕ, LinearMultistep.matrixInfNorm (M.companionMatrix ^ n) ≤ C

/-- Definitional unfolding of `IsZeroStable`. -/
lemma isZeroStable_def (M : MultiderivMultistep K L) :
    M.IsZeroStable = (M.alpha (Fin.last K) ≠ 0 ∧
      ∃ C ≥ (1 : ℝ), ∀ n : ℕ, LinearMultistep.matrixInfNorm (M.companionMatrix ^ n) ≤ C) := by rfl

@[grind =] lemma isZeroStable_iff {M : MultiderivMultistep K L} :
    M.IsZeroStable ↔ M.alpha (Fin.last K) ≠ 0 ∧
      ∃ C ≥ (1 : ℝ), ∀ n : ℕ, LinearMultistep.matrixInfNorm (M.companionMatrix ^ n) ≤ C := by
  exact Iff.rfl

/-- Zero-stability is invariant under nonzero real scalar multiplication. -/
@[grind =] theorem isZeroStable_smul_iff {M : MultiderivMultistep K L} {c : ℝ}
    (hc : c ≠ 0) : (c • M).IsZeroStable ↔ M.IsZeroStable := by
  simp [IsZeroStable, hc]

private lemma satisfiesDahlquistRootCondition_C_mul_iff {a : ℝ} (ha : a ≠ 0) (P : ℝ[X]) :
    LinearMultistep.SatisfiesDahlquistRootCondition (C a * P) ↔
      LinearMultistep.SatisfiesDahlquistRootCondition P := by
  simp [LinearMultistep.satisfiesDahlquistRootCondition_iff, ha]

/-- Dahlquist's root-condition characterization of zero-stability for $(K, L)$ multiderivative
linear multistep methods ($K \ge 1$): $\mathcal{M}$ is zero-stable if and only if $\alpha_K \ne 0$
and $\rho$ satisfies the Dahlquist root condition over $\mathbb{C}$. -/
theorem isZeroStable_iff_satisfiesDahlquistRootCondition {M : MultiderivMultistep K L}
    (hK : 1 ≤ K) :
    M.IsZeroStable ↔
      M.alpha (Fin.last K) ≠ 0 ∧ LinearMultistep.SatisfiesDahlquistRootCondition M.rhoPoly := by
  rw [isZeroStable_iff]
  refine and_congr_right fun ha ↦ ?_
  have hnorm : M.normalizedLinearMultistep.IsNormalized := by
    rw [LinearMultistep.isNormalized_iff, normalizedLinearMultistep_alpha, div_self ha]
  rw [companionMatrix_def, ← LinearMultistep.isZeroStable_iff,
    LinearMultistep.isZeroStable_iff_satisfiesDahlquistRootCondition hK hnorm,
    normalizedLinearMultistep_rhoPoly, satisfiesDahlquistRootCondition_C_mul_iff (inv_ne_zero ha)]

end ZeroStability

section LinearStability
variable {K L : ℕ}

/-- Linear test stability polynomial
$\pi_{\mathcal{M}}(\zeta; q) = \rho(\zeta) - \sum_{i=1}^L q^i \sigma_{i-1}(\zeta) \in
\mathbb{C}[\zeta]$. -/
noncomputable def stabilityPoly (M : MultiderivMultistep K L) (q : ℂ) : ℂ[X] :=
  M.rhoPoly.map (algebraMap ℝ ℂ) -
    ∑ i : Fin L, C (q ^ ((i : ℕ) + 1)) * (M.sigmaPoly i).map (algebraMap ℝ ℂ)

/-- Definitional unfolding of `stabilityPoly`. -/
lemma stabilityPoly_def (M : MultiderivMultistep K L) (q : ℂ) :
    M.stabilityPoly q =
      M.rhoPoly.map (algebraMap ℝ ℂ) -
        ∑ i : Fin L, C (q ^ ((i : ℕ) + 1)) * (M.sigmaPoly i).map (algebraMap ℝ ℂ) := by rfl

@[simp, grind =] lemma eval_stabilityPoly (M : MultiderivMultistep K L) (q ζ : ℂ) :
    (M.stabilityPoly q).eval ζ =
      aeval ζ M.rhoPoly - ∑ i : Fin L, q ^ ((i : ℕ) + 1) * aeval ζ (M.sigmaPoly i) := by
  simp [stabilityPoly, eval_finsetSum, aeval_def, eval_map]

@[simp, grind =] lemma stabilityPoly_zero (M : MultiderivMultistep K L) :
    M.stabilityPoly 0 = M.rhoPoly.map (algebraMap ℝ ℂ) := by
  simp [stabilityPoly]

@[simp, grind =] lemma stabilityPoly_smul (c : ℝ) (M : MultiderivMultistep K L) (q : ℂ) :
    (c • M).stabilityPoly q = (c : ℂ) • M.stabilityPoly q := by
  simp only [stabilityPoly, rhoPoly_smul, sigmaPoly_smul, smul_eq_C_mul, Polynomial.map_mul,
    map_C, Complex.coe_algebraMap, smul_sub, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Formal degree-$K$ coefficient
$a_K(\mathcal{M}; q) = \alpha_K - \sum_{i=1}^L q^i \beta_{i-1, K} \in \mathbb{C}$ of
$\pi_{\mathcal{M}}(\cdot; q)$. -/
def stabilityLeadingCoeff (M : MultiderivMultistep K L) (q : ℂ) : ℂ :=
  (M.alpha (Fin.last K) : ℂ) - ∑ i : Fin L, q ^ ((i : ℕ) + 1) * (M.beta i (Fin.last K) : ℂ)

/-- Definitional unfolding of `stabilityLeadingCoeff`. -/
lemma stabilityLeadingCoeff_def (M : MultiderivMultistep K L) (q : ℂ) :
    M.stabilityLeadingCoeff q =
      (M.alpha (Fin.last K) : ℂ) -
        ∑ i : Fin L, q ^ ((i : ℕ) + 1) * (M.beta i (Fin.last K) : ℂ) := by rfl

@[simp, grind =] lemma stabilityLeadingCoeff_zero (M : MultiderivMultistep K L) :
    M.stabilityLeadingCoeff 0 = (M.alpha (Fin.last K) : ℂ) := by
  simp [stabilityLeadingCoeff]

@[simp, grind =] lemma stabilityLeadingCoeff_smul (c : ℝ) (M : MultiderivMultistep K L) (q : ℂ) :
    (c • M).stabilityLeadingCoeff q = (c : ℂ) * M.stabilityLeadingCoeff q := by
  simp only [stabilityLeadingCoeff, smul_alpha, smul_beta, Complex.ofReal_mul, mul_sub,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] lemma coeff_stabilityPoly_last (M : MultiderivMultistep K L) (q : ℂ) :
    (M.stabilityPoly q).coeff K = M.stabilityLeadingCoeff q := by
  have hrho : M.rhoPoly.coeff K = M.alpha (Fin.last K) := by
    simpa using M.coeff_rhoPoly (Fin.last K)
  have hsig (i : Fin L) : (M.sigmaPoly i).coeff K = M.beta i (Fin.last K) := by
    simpa using M.coeff_sigmaPoly i (Fin.last K)
  rw [stabilityPoly, coeff_sub, coeff_map, hrho, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul, coeff_map, hsig, Complex.coe_algebraMap]
  rfl

@[simp, grind =] lemma coeff_stabilityPoly_of_gt (M : MultiderivMultistep K L) (q : ℂ) {m : ℕ}
    (hm : K < m) : (M.stabilityPoly q).coeff m = 0 := by
  rw [stabilityPoly, coeff_sub, coeff_map, M.coeff_rhoPoly_of_gt hm, map_zero, zero_sub,
    neg_eq_zero, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [coeff_C_mul, coeff_map, M.coeff_sigmaPoly_of_gt i hm, map_zero, mul_zero]

/-- The degree in $\zeta$ of $\pi_{\mathcal{M}}(\zeta; q)$ is at most $K$. -/
@[simp] lemma natDegree_stabilityPoly_le (M : MultiderivMultistep K L) (q : ℂ) :
    (M.stabilityPoly q).natDegree ≤ K :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hm ↦ M.coeff_stabilityPoly_of_gt q hm

/-- Whenever $a_K(\mathcal{M}; q) \ne 0$, $\pi_{\mathcal{M}}(\cdot; q)$ has exact degree $K$. -/
@[simp, grind =] lemma natDegree_stabilityPoly_eq_of_stabilityLeadingCoeff_ne_zero
    {M : MultiderivMultistep K L} {q : ℂ} (hq : M.stabilityLeadingCoeff q ≠ 0) :
    (M.stabilityPoly q).natDegree = K := by
  have hck : (M.stabilityPoly q).coeff K = M.stabilityLeadingCoeff q :=
    M.coeff_stabilityPoly_last q
  exact le_antisymm (M.natDegree_stabilityPoly_le q) (le_natDegree_of_ne_zero (hck.symm ▸ hq))

/-- Region of absolute stability $\mathcal{S}(\mathcal{M}) \subseteq \mathbb{C}$: points $q$ where
$a_K(\mathcal{M}; q) \ne 0$ and all complex roots of $\pi_{\mathcal{M}}(\cdot; q)$ lie in the open
unit disk $\{|\zeta| < 1\}$. -/
def stabilityRegion (M : MultiderivMultistep K L) : Set ℂ :=
  {q : ℂ | M.stabilityLeadingCoeff q ≠ 0 ∧ ∀ ζ : ℂ, (M.stabilityPoly q).eval ζ = 0 → ‖ζ‖ < 1}

/-- Definitional unfolding of `stabilityRegion`. -/
lemma stabilityRegion_def (M : MultiderivMultistep K L) :
    M.stabilityRegion =
      {q : ℂ | M.stabilityLeadingCoeff q ≠ 0 ∧
        ∀ ζ : ℂ, (M.stabilityPoly q).eval ζ = 0 → ‖ζ‖ < 1} := by rfl

@[grind =] lemma mem_stabilityRegion_iff {M : MultiderivMultistep K L} {q : ℂ} :
    q ∈ M.stabilityRegion ↔
      M.stabilityLeadingCoeff q ≠ 0 ∧ ∀ ζ : ℂ, (M.stabilityPoly q).eval ζ = 0 → ‖ζ‖ < 1 := by
  exact Iff.rfl

@[simp, grind =] lemma stabilityRegion_smul {M : MultiderivMultistep K L} {c : ℝ} (hc : c ≠ 0) :
    (c • M).stabilityRegion = M.stabilityRegion := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  ext q
  simp [mem_stabilityRegion_iff, smul_eq_C_mul, hcC]

/-- $A$-stability of a $(K, L)$ multiderivative linear multistep method: the open left half-plane
$\{q \in \mathbb{C} : \mathrm{Re}\,q < 0\}$ is contained in $\mathcal{S}(\mathcal{M})$. -/
def IsAStable (M : MultiderivMultistep K L) : Prop :=
  ∀ q : ℂ, q.re < 0 → q ∈ M.stabilityRegion

/-- Definitional unfolding of `IsAStable`. -/
lemma isAStable_def (M : MultiderivMultistep K L) :
    M.IsAStable = (∀ q : ℂ, q.re < 0 → q ∈ M.stabilityRegion) := by rfl

@[grind =] lemma isAStable_iff {M : MultiderivMultistep K L} :
    M.IsAStable ↔ ∀ q : ℂ, q.re < 0 → q ∈ M.stabilityRegion := by exact Iff.rfl

/-- $A$-stability is invariant under nonzero real scalar multiplication. -/
@[grind =] lemma isAStable_smul_iff {M : MultiderivMultistep K L} {c : ℝ} (hc : c ≠ 0) :
    (c • M).IsAStable ↔ M.IsAStable := by
  simp [IsAStable, hc]

/-- Compatibility of `IsAStable` with `LinearMultistep.IsMultistepAStable` for $(K, 1)$ methods. -/
lemma equivLinearMultistep_isMultistepAStable_iff (M : MultiderivMultistep K 1) :
    (equivLinearMultistep M).IsMultistepAStable ↔ M.IsAStable := by
  rw [LinearMultistep.isMultistepAStable_iff, isAStable_iff]
  simp only [mem_stabilityRegion_iff, stabilityLeadingCoeff, eval_stabilityPoly,
    LinearMultistep.eval_stabilityPoly, equivLinearMultistep_apply, Fin.sum_univ_one, Fin.val_zero,
    zero_add, pow_one]
  rfl

/-- $A_0$-stability of a $(K, L)$ multiderivative linear multistep method: the negative real ray
$(-\infty, 0)$ is contained in $\mathcal{S}(\mathcal{M})$. -/
def IsA0Stable (M : MultiderivMultistep K L) : Prop :=
  ∀ x : ℝ, x < 0 → (x : ℂ) ∈ M.stabilityRegion

/-- Definitional unfolding of `IsA0Stable`. -/
lemma isA0Stable_def (M : MultiderivMultistep K L) :
    M.IsA0Stable = (∀ x : ℝ, x < 0 → (x : ℂ) ∈ M.stabilityRegion) := by rfl

@[grind =] lemma isA0Stable_iff {M : MultiderivMultistep K L} :
    M.IsA0Stable ↔ ∀ x : ℝ, x < 0 → (x : ℂ) ∈ M.stabilityRegion := by exact Iff.rfl

/-- Every $A$-stable method is $A_0$-stable. -/
theorem IsAStable.isA0Stable {M : MultiderivMultistep K L} (hM : M.IsAStable) : M.IsA0Stable :=
  fun x hx ↦ hM (x : ℂ) (by simpa using hx)

/-- $A_0$-stability is invariant under nonzero real scalar multiplication. -/
@[grind =] lemma isA0Stable_smul_iff {M : MultiderivMultistep K L} {c : ℝ} (hc : c ≠ 0) :
    (c • M).IsA0Stable ↔ M.IsA0Stable := by
  simp [IsA0Stable, hc]

/-- Strong stability of a $(K, L)$ multiderivative linear multistep method: $\alpha_K \ne 0$,
$\zeta = 1$ is a simple root of $\rho$, and every complex root $\zeta \ne 1$ of $\rho(\zeta) = 0$
satisfies $|\zeta| < 1$. -/
def IsStronglyStable (M : MultiderivMultistep K L) : Prop :=
  M.alpha (Fin.last K) ≠ 0 ∧
    aeval (1 : ℂ) M.rhoPoly = 0 ∧
    aeval (1 : ℂ) M.rhoPoly.derivative ≠ 0 ∧
    ∀ ζ : ℂ, aeval ζ M.rhoPoly = 0 → ζ ≠ 1 → ‖ζ‖ < 1

/-- Definitional unfolding of `IsStronglyStable`. -/
lemma isStronglyStable_def (M : MultiderivMultistep K L) :
    M.IsStronglyStable =
      (M.alpha (Fin.last K) ≠ 0 ∧
        aeval (1 : ℂ) M.rhoPoly = 0 ∧
        aeval (1 : ℂ) M.rhoPoly.derivative ≠ 0 ∧
        ∀ ζ : ℂ, aeval ζ M.rhoPoly = 0 → ζ ≠ 1 → ‖ζ‖ < 1) := by rfl

@[grind =] lemma isStronglyStable_iff {M : MultiderivMultistep K L} :
    M.IsStronglyStable ↔
      M.alpha (Fin.last K) ≠ 0 ∧
        aeval (1 : ℂ) M.rhoPoly = 0 ∧
        aeval (1 : ℂ) M.rhoPoly.derivative ≠ 0 ∧
        ∀ ζ : ℂ, aeval ζ M.rhoPoly = 0 → ζ ≠ 1 → ‖ζ‖ < 1 := by exact Iff.rfl

/-- For $K \ge 1$, every strongly stable $(K, L)$ method is zero-stable. -/
theorem IsStronglyStable.isZeroStable {M : MultiderivMultistep K L} (hK : 1 ≤ K)
    (hM : M.IsStronglyStable) : M.IsZeroStable := by
  obtain ⟨ha, _, hd1, hlt⟩ := hM
  rw [isZeroStable_iff_satisfiesDahlquistRootCondition hK]
  refine ⟨ha, fun ζ hζ ↦ ?_⟩
  by_cases h1 : ζ = 1
  · subst h1
    exact ⟨by simp, fun _ ↦ hd1⟩
  · have hlt' := hlt ζ hζ h1
    exact ⟨hlt'.le, fun hnorm1 ↦ absurd hnorm1 hlt'.ne⟩

/-- Strong stability is invariant under nonzero real scalar multiplication. -/
@[grind =] lemma isStronglyStable_smul_iff {M : MultiderivMultistep K L} {c : ℝ}
    (hc : c ≠ 0) : (c • M).IsStronglyStable ↔ M.IsStronglyStable := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  simp [IsStronglyStable, Algebra.smul_def, Complex.coe_algebraMap, hc, hcC]

end LinearStability

end MultiderivMultistep

end PaperLib
