module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Fehér–Némethi–Rimányi Projective Cone Substitution and Torus-Fixed-Point Restriction

This module develops the algebraic formalism of Fehér–Némethi–Rimányi projective cone substitution
and torus-fixed-point restriction in equivariant cohomology of projective space:

1. **Torus weight tuples and the scalar-coweight condition** (`torusWeight`, `HasScalarCoweight`):
   for an integral weight matrix `s : Fin n → Fin k → ℤ`, the linear torus weights
   `torusWeight s j = ∑ i, (s j i : R) • MvPolynomial.X i` in `MvPolynomial (Fin k) R` and the
   condition `HasScalarCoweight s rVec r` expressing that `r ≠ 0` and the one-parameter coweight
   `rVec : Fin k → ℤ` pairs with every coordinate weight to the constant `r`.
2. **Equivariant cohomology of projective space** (`projEquivRelPoly`, `ProjEquivCohom`,
   `tautologicalClass`, `projEquivCohomBase`, `restrictFixedPtHom`,
   `restrictFixedPt_injective_of_pairwise_ne`): the monic universal relation polynomial
   $\prod_{j} (\xi - w_j)$ of degree $n$, the quotient ring $H^*_T(\mathbb{P}^{n-1}; R) =
   R[\alpha_1, \dots, \alpha_k][\xi] / \prod_j (\xi - w_j)$, the fixed-point restriction maps
   $\xi \mapsto w_j$, and equivariant localization injectivity over integral domains with pairwise
   distinct weights.
3. **Fehér–Némethi–Rimányi projective cone substitution** (`projConeShift`, `projConeSubstPoly`,
   `projConeSubst`, `restrictFixedPt_projConeSubst`, `projConeShift_torusWeight_self`,
   `projConeShift_torusWeight_apply`): over any commutative $\mathbb{Q}$-algebra $R$, the affine
   shift $\alpha_i \mapsto \alpha_i - \frac{r_i}{r} t$, the projective cone substitution
   $\alpha_i \mapsto \alpha_i - \frac{r_i}{r} \xi$, its commutation with fixed-point restriction,
   coordinate-axis vanishing and weight-difference formulas under `HasScalarCoweight`, homogeneous
   invariance under scalar shifts, and nontrivial positive and negative witnesses.

## Main declarations

- `AlgebraicGeometry.torusWeight`, `AlgebraicGeometry.HasScalarCoweight`,
  `AlgebraicGeometry.HasScalarCoweight.comp`, `AlgebraicGeometry.HasScalarCoweight.smul`.
- `AlgebraicGeometry.projEquivRelPoly`, `AlgebraicGeometry.monic_projEquivRelPoly`,
  `AlgebraicGeometry.natDegree_projEquivRelPoly`, `AlgebraicGeometry.ProjEquivCohom`,
  `AlgebraicGeometry.tautologicalClass`, `AlgebraicGeometry.projEquivCohomBase`,
  `AlgebraicGeometry.projEquivCohomBase_injective`,
  `AlgebraicGeometry.prod_tautologicalClass_sub_projEquivCohomBase`,
  `AlgebraicGeometry.restrictFixedPtHom`,
  `AlgebraicGeometry.restrictFixedPt_injective_of_pairwise_ne`,
  `AlgebraicGeometry.injective_pi_restrictFixedPtHom`.
- `AlgebraicGeometry.projConeShift`, `AlgebraicGeometry.projConeSubstPoly`,
  `AlgebraicGeometry.projConeSubst`, `AlgebraicGeometry.restrictFixedPt_projConeSubst`,
  `AlgebraicGeometry.projConeShift_torusWeight`,
  `AlgebraicGeometry.projConeShift_torusWeight_apply`,
  `AlgebraicGeometry.projConeSubst_torusWeight`, `AlgebraicGeometry.projConeShift_torusWeight_self`,
  `AlgebraicGeometry.eval_projConeShift_smul_of_isHomogeneous`,
  `AlgebraicGeometry.eval_projConeShift_smul_of_isHomogeneous_one`,
  `AlgebraicGeometry.eval_restrictFixedPt_projConeSubst_smul`,
  `AlgebraicGeometry.isHomogeneous_projConeShift`.
-/

@[expose] public section

namespace AlgebraicGeometry

open Polynomial

section TorusWeights

variable {R : Type*} [CommRing R] {n k : ℕ}

/-- Linear torus weight form $w_j = \sum_{i=0}^{k-1} s_{j, i} \alpha_i$ in
`MvPolynomial (Fin k) R` associated to an integral weight matrix `s : Fin n → Fin k → ℤ`. -/
noncomputable def torusWeight (s : Fin n → Fin k → ℤ) (j : Fin n) : MvPolynomial (Fin k) R :=
  ∑ i : Fin k, (s j i : R) • MvPolynomial.X i

lemma torusWeight_def (s : Fin n → Fin k → ℤ) (j : Fin n) :
    (torusWeight s j : MvPolynomial (Fin k) R) =
      ∑ i : Fin k, (s j i : R) • MvPolynomial.X i :=
  rfl

@[simp, grind =]
lemma torusWeight_zero (j : Fin n) :
    torusWeight (R := R) (0 : Fin n → Fin k → ℤ) j = 0 := by
  simp [torusWeight_def]

@[simp, grind =]
lemma torusWeight_neg (s : Fin n → Fin k → ℤ) (j : Fin n) :
    torusWeight (R := R) (-s) j = -torusWeight s j := by
  simp [torusWeight_def, neg_smul, Finset.sum_neg_distrib]

@[simp, grind =]
lemma torusWeight_add (s₁ s₂ : Fin n → Fin k → ℤ) (j : Fin n) :
    torusWeight (R := R) (s₁ + s₂) j = torusWeight s₁ j + torusWeight s₂ j := by
  simp [torusWeight_def, add_smul, Finset.sum_add_distrib]

@[simp, grind =]
lemma torusWeight_sub (s₁ s₂ : Fin n → Fin k → ℤ) (j : Fin n) :
    torusWeight (R := R) (s₁ - s₂) j = torusWeight s₁ j - torusWeight s₂ j := by
  simp [torusWeight_def, sub_smul, Finset.sum_sub_distrib]

@[simp]
lemma isHomogeneous_torusWeight (s : Fin n → Fin k → ℤ) (j : Fin n) :
    (torusWeight (R := R) s j).IsHomogeneous 1 := by
  rw [torusWeight_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul]
  exact MvPolynomial.isHomogeneous_C_mul_X _ i

@[simp, grind =]
lemma constantCoeff_torusWeight (s : Fin n → Fin k → ℤ) (j : Fin n) :
    MvPolynomial.constantCoeff (torusWeight (R := R) s j) = 0 := by
  rw [torusWeight_def, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [MvPolynomial.smul_eq_C_mul]

@[simp, grind =]
lemma coeff_single_torusWeight (s : Fin n → Fin k → ℤ) (j : Fin n) (i : Fin k) :
    (torusWeight (R := R) s j).coeff (Finsupp.single i 1) = (s j i : R) := by
  rw [torusWeight_def, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_X, smul_eq_mul,
    Finsupp.single_left_inj one_ne_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro m _ hm
    simp [hm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

@[simp, grind =]
lemma eval_torusWeight (s : Fin n → Fin k → ℤ) (j : Fin n) (x : Fin k → R) :
    MvPolynomial.eval x (torusWeight s j) = ∑ i : Fin k, (s j i : R) * x i := by
  rw [torusWeight_def, map_sum]
  simp [MvPolynomial.smul_eq_C_mul]

/-- Scalar-coweight condition for a torus weight matrix `s : Fin n → Fin k → ℤ`: `r ≠ 0` and the
integral coweight `rVec : Fin k → ℤ` pairs with every weight row `s j` to `r`. -/
def HasScalarCoweight (s : Fin n → Fin k → ℤ) (rVec : Fin k → ℤ) (r : ℤ) : Prop :=
  r ≠ 0 ∧ ∀ j : Fin n, ∑ i : Fin k, rVec i * s j i = r

lemma hasScalarCoweight_def (s : Fin n → Fin k → ℤ) (rVec : Fin k → ℤ) (r : ℤ) :
    HasScalarCoweight s rVec r ↔ r ≠ 0 ∧ ∀ j : Fin n, ∑ i : Fin k, rVec i * s j i = r :=
  Iff.rfl

@[simp, grind =]
lemma hasScalarCoweight_iff (s : Fin n → Fin k → ℤ) (rVec : Fin k → ℤ) (r : ℤ) :
    HasScalarCoweight s rVec r ↔ r ≠ 0 ∧ ∀ j : Fin n, ∑ i : Fin k, rVec i * s j i = r :=
  Iff.rfl

/-- Restricting/reindexing coordinates preserves `AlgebraicGeometry.HasScalarCoweight`. -/
theorem HasScalarCoweight.comp {m : ℕ} {s : Fin n → Fin k → ℤ} {rVec : Fin k → ℤ} {r : ℤ}
    (hs : HasScalarCoweight s rVec r) (f : Fin m → Fin n) :
    HasScalarCoweight (s ∘ f) rVec r :=
  ⟨hs.1, fun j ↦ hs.2 (f j)⟩

/-- Scaling a coweight tuple by a nonzero integer `c` scales the scalar weight by `c`. -/
theorem HasScalarCoweight.smul {s : Fin n → Fin k → ℤ} {rVec : Fin k → ℤ} {r c : ℤ}
    (hc : c ≠ 0) (hs : HasScalarCoweight s rVec r) :
    HasScalarCoweight s (c • rVec) (c * r) := by
  refine ⟨mul_ne_zero hc hs.1, fun j ↦ ?_⟩
  calc
    ∑ i : Fin k, (c • rVec) i * s j i
        = c * ∑ i : Fin k, rVec i * s j i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [mul_assoc]
    _ = c * r := by rw [hs.2 j]

/-- Positive witness for `AlgebraicGeometry.HasScalarCoweight`: for the $(\mathbb{C}^*)^3$-action
on $\mathbb{C}^2$ with weight rows $(3, -1, 1)$ and $(1, 2, 2)$, the coweight $(2, 1, 1)$ yields
the uniform scalar weight $r = 6$. -/
theorem hasScalarCoweight_threeTorusWitness :
    HasScalarCoweight (fun
      | (0 : Fin 2), (0 : Fin 3) => 3
      | 0, 1 => -1
      | 0, 2 => 1
      | 1, 0 => 1
      | 1, 1 => 2
      | 1, 2 => 2) ![2, 1, 1] 6 := by
  rw [hasScalarCoweight_iff]
  refine ⟨by decide, fun j ↦ ?_⟩
  fin_cases j <;> simp [Fin.sum_univ_three]

/-- Negative witness for `AlgebraicGeometry.HasScalarCoweight`: the weight matrix on `Fin 2` with
rows `(1, 0)` and `(0, 2)` and coweight `(1, 1)` fails `HasScalarCoweight · ![1, 1] 1` because the
second row pairs to `2 ≠ 1`. -/
theorem not_hasScalarCoweight_witness :
    ¬ HasScalarCoweight (fun
      | (0 : Fin 2), (0 : Fin 2) => 1
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => 2) ![1, 1] 1 := by
  rw [hasScalarCoweight_iff, not_and]
  intro _ h
  have h1 := h 1
  simp [Fin.sum_univ_two] at h1

/-- Negative witness for `AlgebraicGeometry.HasScalarCoweight`: a zero scalar `r = 0` is always
excluded even when every coweight pairing vanishes. -/
theorem not_hasScalarCoweight_zero_witness :
    ¬ HasScalarCoweight (fun (_ : Fin 2) (_ : Fin 2) ↦ (1 : ℤ)) ![1, -1] 0 :=
  fun h ↦ h.1 rfl

end TorusWeights

section ProjectiveEquivariantCohomology

variable {R : Type*} [CommRing R] {n k : ℕ}

/-- Universal projective equivariant cohomology relation polynomial
$\prod_{j=0}^{n-1} (X - w_j) \in R[\alpha_1, \dots, \alpha_k][X]$ for weights
`w : Fin n → MvPolynomial (Fin k) R`. -/
noncomputable def projEquivRelPoly (w : Fin n → MvPolynomial (Fin k) R) :
    Polynomial (MvPolynomial (Fin k) R) :=
  ∏ j : Fin n, (X - C (w j))

lemma projEquivRelPoly_def (w : Fin n → MvPolynomial (Fin k) R) :
    projEquivRelPoly w = ∏ j : Fin n, (X - C (w j)) :=
  rfl

/-- `AlgebraicGeometry.projEquivRelPoly w` is monic over any commutative ring `R`. -/
theorem monic_projEquivRelPoly (w : Fin n → MvPolynomial (Fin k) R) :
    (projEquivRelPoly w).Monic := by
  rw [projEquivRelPoly_def]
  exact Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

/-- `AlgebraicGeometry.projEquivRelPoly w` has `natDegree = n` over any nontrivial commutative ring
`R` (and `natDegree = 0` when `R` is subsingleton). -/
theorem natDegree_projEquivRelPoly [Nontrivial R] (w : Fin n → MvPolynomial (Fin k) R) :
    (projEquivRelPoly w).natDegree = n := by
  rw [projEquivRelPoly_def, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦
    Polynomial.monic_X_sub_C _]
  simp

/-- Algebraic $T$-equivariant cohomology ring
$H^*_T(\mathbb{P}^{n-1}; R) = R[\alpha_1, \dots, \alpha_k][\xi] / (\prod_{j=0}^{n-1} (\xi - w_j))$
for a weight tuple `w : Fin n → MvPolynomial (Fin k) R`. -/
abbrev ProjEquivCohom (w : Fin n → MvPolynomial (Fin k) R) : Type _ :=
  Polynomial (MvPolynomial (Fin k) R) ⧸ Ideal.span {projEquivRelPoly w}

/-- Tautological hyperplane/line-bundle class $\xi$ in `AlgebraicGeometry.ProjEquivCohom w`. -/
noncomputable def tautologicalClass (w : Fin n → MvPolynomial (Fin k) R) :
    ProjEquivCohom w :=
  Ideal.Quotient.mk (Ideal.span {projEquivRelPoly w}) Polynomial.X

lemma tautologicalClass_def (w : Fin n → MvPolynomial (Fin k) R) :
    tautologicalClass w = Ideal.Quotient.mk (Ideal.span {projEquivRelPoly w}) Polynomial.X :=
  rfl

/-- Canonical $R$-algebra map $H^*(BT; R) \to H^*_T(\mathbb{P}^{n-1}; R)$ embedding
`MvPolynomial (Fin k) R` into `ProjEquivCohom w`. -/
noncomputable def projEquivCohomBase (w : Fin n → MvPolynomial (Fin k) R) :
    MvPolynomial (Fin k) R →ₐ[R] ProjEquivCohom w :=
  (Ideal.Quotient.mkₐ R (Ideal.span {projEquivRelPoly w})).comp Polynomial.CAlgHom

lemma projEquivCohomBase_def (w : Fin n → MvPolynomial (Fin k) R) :
    projEquivCohomBase w =
      (Ideal.Quotient.mkₐ R (Ideal.span {projEquivRelPoly w})).comp Polynomial.CAlgHom :=
  rfl

@[simp, grind =]
lemma projEquivCohomBase_apply (w : Fin n → MvPolynomial (Fin k) R)
    (p : MvPolynomial (Fin k) R) :
    projEquivCohomBase w p =
      Ideal.Quotient.mk (Ideal.span {projEquivRelPoly w}) (Polynomial.C p) :=
  rfl

/-- The defining relation $\prod_{j=0}^{n-1} (\xi - w_j) = 0$ in `ProjEquivCohom w`. -/
theorem prod_tautologicalClass_sub_projEquivCohomBase (w : Fin n → MvPolynomial (Fin k) R) :
    ∏ j : Fin n, (tautologicalClass w - projEquivCohomBase w (w j)) = 0 := by
  have hmk : Ideal.Quotient.mk (Ideal.span {projEquivRelPoly w}) (projEquivRelPoly w) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hprod :
      Ideal.Quotient.mk (Ideal.span {projEquivRelPoly w}) (projEquivRelPoly w) =
        ∏ j : Fin n, (tautologicalClass w - projEquivCohomBase w (w j)) := by
    conv_lhs => rhs; rw [projEquivRelPoly_def]
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_sub, ← tautologicalClass_def, ← projEquivCohomBase_apply]
  exact hprod.symm.trans hmk

/-- Evaluating `projEquivRelPoly w` at `w j` vanishes identically. -/
@[simp]
theorem eval_projEquivRelPoly (w : Fin n → MvPolynomial (Fin k) R) (j : Fin n) :
    (projEquivRelPoly w).eval (w j) = 0 := by
  rw [projEquivRelPoly_def, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-- Fixed-point restriction `MvPolynomial (Fin k) R`-algebra homomorphism
$H^*_T(\mathbb{P}^{n-1}; R) \to H^*(BT; R)$ sending the tautological class $\xi$ to the weight
$w_j$ of the $j$-th coordinate line. -/
noncomputable def restrictFixedPtHom (w : Fin n → MvPolynomial (Fin k) R) (j : Fin n) :
    ProjEquivCohom w →ₐ[MvPolynomial (Fin k) R] MvPolynomial (Fin k) R :=
  Ideal.Quotient.liftₐ (Ideal.span {projEquivRelPoly w})
    (Polynomial.aeval (w j)) fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [map_mul, Polynomial.coe_aeval_eq_eval, eval_projEquivRelPoly, zero_mul]

lemma restrictFixedPtHom_def (w : Fin n → MvPolynomial (Fin k) R) (j : Fin n)
    (x : ProjEquivCohom w) :
    restrictFixedPtHom w j x =
      Ideal.Quotient.lift (Ideal.span {projEquivRelPoly w})
        (Polynomial.evalRingHom (w j))
        (fun p hp ↦ by
          obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
          rw [map_mul, Polynomial.coe_evalRingHom, eval_projEquivRelPoly, zero_mul]) x :=
  rfl

@[simp, grind =]
lemma restrictFixedPtHom_mk (w : Fin n → MvPolynomial (Fin k) R) (j : Fin n)
    (p : Polynomial (MvPolynomial (Fin k) R)) :
    restrictFixedPtHom w j (Ideal.Quotient.mk (Ideal.span {projEquivRelPoly w}) p) =
      p.eval (w j) :=
  rfl

@[simp, grind =]
lemma restrictFixedPtHom_tautologicalClass (w : Fin n → MvPolynomial (Fin k) R) (j : Fin n) :
    restrictFixedPtHom w j (tautologicalClass w) = w j := by
  rw [tautologicalClass_def, restrictFixedPtHom_mk, Polynomial.eval_X]

@[grind =]
lemma restrictFixedPtHom_projEquivCohomBase (w : Fin n → MvPolynomial (Fin k) R) (j : Fin n)
    (p : MvPolynomial (Fin k) R) :
    restrictFixedPtHom w j (projEquivCohomBase w p) = p := by
  rw [projEquivCohomBase_apply, restrictFixedPtHom_mk, Polynomial.eval_C]

/-- If `n > 0`, the canonical embedding `projEquivCohomBase w : R[α] →ₐ[R] ProjEquivCohom w` is
injective over any commutative ring `R`. -/
theorem projEquivCohomBase_injective (hn : 0 < n) (w : Fin n → MvPolynomial (Fin k) R) :
    Function.Injective (projEquivCohomBase w) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have j0 : Fin n := ⟨0, hn⟩
  have h0 := congrArg (restrictFixedPtHom w j0) hp
  simpa using h0

/-- Over an integral domain `R`, if the torus weights `w : Fin n → MvPolynomial (Fin k) R` are
pairwise distinct, then the joint fixed-point restriction
`p ↦ (restrictFixedPtHom w j p)_{j : Fin n}` is injective on `ProjEquivCohom w` (equivalently,
vanishing at every coordinate fixed point implies `p = 0`). -/
theorem restrictFixedPt_injective_of_pairwise_ne [IsDomain R]
    {w : Fin n → MvPolynomial (Fin k) R} (hw : Function.Injective w)
    {p : ProjEquivCohom w} (hp : ∀ j : Fin n, restrictFixedPtHom w j p = 0) : p = 0 := by
  induction p using Quotient.inductionOn' with | h f =>
  change Ideal.Quotient.mk (Ideal.span {projEquivRelPoly w}) f = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, projEquivRelPoly_def]
  let A := MvPolynomial (Fin k) R
  let K := FractionRing A
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  rw [← Polynomial.map_dvd_map (algebraMap A K) hinj
    (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _),
    Polynomial.map_prod]
  refine Fintype.prod_dvd_of_coprime ?_ fun j ↦ ?_
  · intro i j hij
    simp only [Function.onFun, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hij (hw (hinj h))))
  · simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.dvd_iff_isRoot,
      Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    have hj := hp j
    change restrictFixedPtHom w j
      (Ideal.Quotient.mk (Ideal.span {projEquivRelPoly w}) f) = 0 at hj
    rw [restrictFixedPtHom_mk] at hj
    rw [hj, map_zero]

/-- Product-map formulation of equivariant localization injectivity: under `[IsDomain R]` and
injective weights `w`, the `MvPolynomial (Fin k) R`-algebra homomorphism
`AlgHom.pi (restrictFixedPtHom w)` is injective. -/
theorem injective_pi_restrictFixedPtHom [IsDomain R] {w : Fin n → MvPolynomial (Fin k) R}
    (hw : Function.Injective w) :
    Function.Injective
      (AlgHom.pi (restrictFixedPtHom w) :
        ProjEquivCohom w →ₐ[MvPolynomial (Fin k) R] (Fin n → MvPolynomial (Fin k) R)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  exact restrictFixedPt_injective_of_pairwise_ne hw fun j ↦ congr_fun hp j

/-- Over a nontrivial commutative ring `R`, if `1 ≤ n`, then `ProjEquivCohom w` is nontrivial. -/
theorem nontrivial_projEquivCohom [Nontrivial R] (hn : 0 < n) (w : Fin n → MvPolynomial (Fin k) R) :
    Nontrivial (ProjEquivCohom w) := by
  rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top,
    (monic_projEquivRelPoly w).isUnit_iff]
  intro h1
  have hdeg := congrArg Polynomial.natDegree h1
  rw [natDegree_projEquivRelPoly, Polynomial.natDegree_one] at hdeg
  exact hn.ne' hdeg

/-- Negative witness for equivariant localization injectivity: when two weights coincide
(`w 0 = w 1 = 0`), the tautological class `tautologicalClass w` vanishes at all fixed points
(`restrictFixedPtHom w j _ = 0`) yet is nonzero in `ProjEquivCohom w` (over `ℤ`, `n = 2`). -/
theorem not_restrictFixedPt_injective_of_eq_weights :
    ∃ p : ProjEquivCohom (0 : Fin 2 → MvPolynomial (Fin 1) ℤ),
      (∀ j : Fin 2, restrictFixedPtHom (0 : Fin 2 → MvPolynomial (Fin 1) ℤ) j p = 0) ∧ p ≠ 0 := by
  refine ⟨tautologicalClass 0, fun j ↦ by simp, fun h0 ↦ ?_⟩
  rw [tautologicalClass_def, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    projEquivRelPoly_def] at h0
  have hprod :
      (∏ j : Fin 2, (Polynomial.X - Polynomial.C ((0 : Fin 2 → MvPolynomial (Fin 1) ℤ) j))) =
        Polynomial.X ^ 2 := by
    simp [pow_two]
  rw [hprod] at h0
  have hdeg := Polynomial.natDegree_le_of_dvd h0 Polynomial.X_ne_zero
  simp at hdeg

end ProjectiveEquivariantCohomology

section ProjectiveConeSubstitution

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n k : ℕ}

/-- Affine shift endomorphism on `MvPolynomial (Fin k) R` sending
$\alpha_i \mapsto \alpha_i - \frac{r_i}{r} t$ for a coweight tuple `rVec : Fin k → ℤ`,
nonzero scalar `r : ℤ`, and target element `t : MvPolynomial (Fin k) R`.
(Meaningful when `r ≠ 0`; guarded by `r ≠ 0` in theorems.) -/
noncomputable def projConeShift (rVec : Fin k → ℤ) (r : ℤ) (t : MvPolynomial (Fin k) R) :
    MvPolynomial (Fin k) R →ₐ[R] MvPolynomial (Fin k) R :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.X i - (algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ))) • t

lemma projConeShift_def (rVec : Fin k → ℤ) (r : ℤ) (t : MvPolynomial (Fin k) R) :
    projConeShift rVec r t =
      MvPolynomial.aeval fun i ↦
        MvPolynomial.X i - (algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ))) • t :=
  rfl

@[simp, grind =]
lemma projConeShift_X (rVec : Fin k → ℤ) (r : ℤ) (t : MvPolynomial (Fin k) R) (i : Fin k) :
    projConeShift rVec r t (MvPolynomial.X i) =
      MvPolynomial.X i - (algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ))) • t :=
  MvPolynomial.aeval_X _ i

/-- Unquotiented polynomial substitution
$R[\alpha_1, \dots, \alpha_k] \to_R R[\alpha_1, \dots, \alpha_k][X]$
sending $\alpha_i \mapsto \alpha_i - \frac{r_i}{r} X$. -/
noncomputable def projConeSubstPoly (rVec : Fin k → ℤ) (r : ℤ) :
    MvPolynomial (Fin k) R →ₐ[R] Polynomial (MvPolynomial (Fin k) R) :=
  MvPolynomial.aeval fun i ↦
    Polynomial.C (MvPolynomial.X i) -
      Polynomial.C (MvPolynomial.C (algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ)))) * Polynomial.X

lemma projConeSubstPoly_def (rVec : Fin k → ℤ) (r : ℤ) :
    (projConeSubstPoly (R := R) rVec r) =
      MvPolynomial.aeval fun i ↦
        Polynomial.C (MvPolynomial.X i) -
          Polynomial.C (MvPolynomial.C (algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ)))) * Polynomial.X :=
  rfl

@[grind =]
lemma projConeSubstPoly_X (rVec : Fin k → ℤ) (r : ℤ) (i : Fin k) :
    (projConeSubstPoly (R := R) rVec r) (MvPolynomial.X i) =
      Polynomial.C (MvPolynomial.X i) -
        Polynomial.C (MvPolynomial.C (algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ)))) * Polynomial.X :=
  MvPolynomial.aeval_X _ i

/-- Fehér–Némethi–Rimányi projective cone substitution
$H^*_T(\mathbb{C}^n; R) = R[\alpha_1, \dots, \alpha_k] \to_R H^*_T(\mathbb{P}^{n-1}; R)$
sending $\alpha_i \mapsto \alpha_i - \frac{r_i}{r} \xi$. -/
noncomputable def projConeSubst (w : Fin n → MvPolynomial (Fin k) R) (rVec : Fin k → ℤ) (r : ℤ) :
    MvPolynomial (Fin k) R →ₐ[R] ProjEquivCohom w :=
  (Ideal.Quotient.mkₐ R (Ideal.span {projEquivRelPoly w})).comp (projConeSubstPoly rVec r)

lemma projConeSubst_def (w : Fin n → MvPolynomial (Fin k) R) (rVec : Fin k → ℤ) (r : ℤ) :
    projConeSubst w rVec r =
      (Ideal.Quotient.mkₐ R (Ideal.span {projEquivRelPoly w})).comp (projConeSubstPoly rVec r) :=
  rfl

@[simp, grind =]
lemma projConeSubst_X (w : Fin n → MvPolynomial (Fin k) R) (rVec : Fin k → ℤ) (r : ℤ)
    (i : Fin k) :
    projConeSubst w rVec r (MvPolynomial.X i) =
      projEquivCohomBase w (MvPolynomial.X i) -
        (algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ))) • tautologicalClass w := by
  rw [projConeSubst_def, AlgHom.comp_apply, projConeSubstPoly_X, map_sub]
  have hC :
      Polynomial.C (MvPolynomial.C (algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ)))) *
          (Polynomial.X : Polynomial (MvPolynomial (Fin k) R)) =
        algebraMap R (Polynomial (MvPolynomial (Fin k) R))
            (algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ))) *
          Polynomial.X := rfl
  rw [hC, ← Algebra.smul_def, map_smul, Ideal.Quotient.mkₐ_eq_mk,
    ← projEquivCohomBase_apply, ← tautologicalClass_def]

/-- **Projective Cone Fixed-Point Restriction**: restricting the projective cone substitution
`projConeSubst w rVec r p` to the $j$-th fixed point via `restrictFixedPtHom w j` agrees with the
affine shift `projConeShift rVec r (w j) p`. -/
theorem restrictFixedPt_projConeSubst (w : Fin n → MvPolynomial (Fin k) R) (rVec : Fin k → ℤ)
    (r : ℤ) (j : Fin n) (p : MvPolynomial (Fin k) R) :
    restrictFixedPtHom w j (projConeSubst w rVec r p) = projConeShift rVec r (w j) p := by
  let f : MvPolynomial (Fin k) R →ₐ[R] MvPolynomial (Fin k) R :=
    ((restrictFixedPtHom w j).restrictScalars R).comp (projConeSubst w rVec r)
  have hf : f = projConeShift rVec r (w j) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [f, AlgHom.comp_apply, AlgHom.coe_restrictScalars', projConeSubst_X, map_sub,
      map_smul, restrictFixedPtHom_projEquivCohomBase, restrictFixedPtHom_tautologicalClass,
      projConeShift_X]
  exact congrArg (fun g : MvPolynomial (Fin k) R →ₐ[R] MvPolynomial (Fin k) R ↦ g p) hf

private lemma sum_ratDiv_mul_intCast {k : ℕ} (rVec : Fin k → ℤ) (sRow : Fin k → ℤ) (r : ℤ)
    (hr : r ≠ 0) (hs : ∑ i : Fin k, rVec i * sRow i = r) :
    ∑ i : Fin k, (sRow i : R) * algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ)) = 1 := by
  have hrq : (r : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hr
  have hq : ∑ i : Fin k, (sRow i : ℚ) * ((rVec i : ℚ) / (r : ℚ)) = 1 := by
    calc
      ∑ i : Fin k, (sRow i : ℚ) * ((rVec i : ℚ) / (r : ℚ))
          = (∑ i : Fin k, ((rVec i * sRow i : ℤ) : ℚ)) / (r : ℚ) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            push_cast
            ring
      _ = ((∑ i : Fin k, rVec i * sRow i : ℤ) : ℚ) / (r : ℚ) := by push_cast; rfl
      _ = (r : ℚ) / (r : ℚ) := by rw [hs]
      _ = 1 := div_self hrq
  have hmap := congrArg (algebraMap ℚ R) hq
  rw [map_one, map_sum] at hmap
  simpa [map_mul, map_intCast] using hmap

/-- Shifting a coordinate weight `torusWeight s m` along an arbitrary target
`t : MvPolynomial (Fin k) R` under `HasScalarCoweight s rVec r` yields `torusWeight s m - t`. -/
theorem projConeShift_torusWeight {s : Fin n → Fin k → ℤ} {rVec : Fin k → ℤ} {r : ℤ}
    (hs : HasScalarCoweight s rVec r) (t : MvPolynomial (Fin k) R) (m : Fin n) :
    projConeShift rVec r t (torusWeight s m) = torusWeight s m - t := by
  rw [torusWeight_def, map_sum]
  simp only [map_smul, projConeShift_X, smul_sub]
  rw [Finset.sum_sub_distrib]
  have hsum :
      (∑ i : Fin k, (s m i : R) • (algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ)) • t)) = t := by
    calc
      (∑ i : Fin k, (s m i : R) • (algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ)) • t))
          = (∑ i : Fin k, ((s m i : R) * algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ)))) • t := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul]
      _ = (1 : R) • t := by rw [sum_ratDiv_mul_intCast rVec (s m) r hs.1 (hs.2 m)]
      _ = t := one_smul R t
  rw [hsum]

/-- **Weight Shift Difference Formula**: under `HasScalarCoweight s rVec r`, shifting coordinate
weight `torusWeight s m` along fixed-point weight `torusWeight s j` equals
`torusWeight s m - torusWeight s j`. -/
theorem projConeShift_torusWeight_apply {s : Fin n → Fin k → ℤ} {rVec : Fin k → ℤ} {r : ℤ}
    (hs : HasScalarCoweight s rVec r) (j m : Fin n) :
    projConeShift rVec r (torusWeight (R := R) s j) (torusWeight s m) =
      torusWeight s m - torusWeight s j :=
  projConeShift_torusWeight hs (torusWeight s j) m

/-- **Projective Cone Weight Image**: under `HasScalarCoweight s rVec r`, the projective cone
substitution sends `torusWeight s m` to
`projEquivCohomBase (torusWeight s) (torusWeight s m) - tautologicalClass (torusWeight s)`. -/
theorem projConeSubst_torusWeight {s : Fin n → Fin k → ℤ} {rVec : Fin k → ℤ} {r : ℤ}
    (hs : HasScalarCoweight s rVec r) (m : Fin n) :
    projConeSubst (torusWeight (R := R) s) rVec r (torusWeight s m) =
      projEquivCohomBase (torusWeight s) (torusWeight s m) -
        tautologicalClass (torusWeight s) := by
  rw [torusWeight_def, map_sum]
  simp only [map_smul, projConeSubst_X, smul_sub]
  rw [Finset.sum_sub_distrib]
  have h1 :
      (∑ i : Fin k, (s m i : R) • projEquivCohomBase (torusWeight (R := R) s)
        (MvPolynomial.X i)) =
        projEquivCohomBase (torusWeight s) (torusWeight s m) := by
    rw [torusWeight_def, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
  have h2 :
      (∑ i : Fin k, (s m i : R) • (algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ)) •
        tautologicalClass (torusWeight (R := R) s))) =
        tautologicalClass (torusWeight s) := by
    calc
      (∑ i : Fin k, (s m i : R) • (algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ)) •
        tautologicalClass (torusWeight (R := R) s)))
          = (∑ i : Fin k, ((s m i : R) * algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ)))) •
              tautologicalClass (torusWeight (R := R) s) := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul]
      _ = (1 : R) • tautologicalClass (torusWeight s) := by
            rw [sum_ratDiv_mul_intCast rVec (s m) r hs.1 (hs.2 m)]
      _ = tautologicalClass (torusWeight s) := one_smul R _
  rw [h1, h2]
  rfl

/-- **Coordinate-Axis Vanishing**: under `HasScalarCoweight s rVec r`, the shift of
`torusWeight s j` at its own fixed point `torusWeight s j` vanishes identically. -/
@[grind =]
theorem projConeShift_torusWeight_self {s : Fin n → Fin k → ℤ} {rVec : Fin k → ℤ} {r : ℤ}
    (hs : HasScalarCoweight s rVec r) (j : Fin n) :
    projConeShift rVec r (torusWeight (R := R) s j) (torusWeight s j) = 0 := by
  rw [projConeShift_torusWeight_apply hs, sub_self]

/-- **Homogeneous Scalar-Action Invariance**: for a homogeneous polynomial `p` of degree `d` in
`MvPolynomial (Fin k) R`, scaling the evaluation point by `u : R` satisfies the scalar-invariance
law under `projConeShift` whenever `t` transforms linearly under scaling by `u`. -/
theorem eval_projConeShift_smul_of_isHomogeneous {p : MvPolynomial (Fin k) R} {d : ℕ}
    (hp : p.IsHomogeneous d) (rVec : Fin k → ℤ) (r : ℤ) (u : R) (t : MvPolynomial (Fin k) R)
    (x : Fin k → R) (ht : MvPolynomial.eval (u • x) t = u * MvPolynomial.eval x t) :
    MvPolynomial.eval (u • x) (projConeShift rVec r t p) =
      u ^ d * MvPolynomial.eval x (projConeShift rVec r t p) := by
  have hev : ∀ (y : Fin k → R),
      MvPolynomial.eval y (projConeShift rVec r t p) =
        MvPolynomial.eval (fun i ↦ y i - algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ)) *
          MvPolynomial.eval y t) p := by
    intro y
    rw [projConeShift_def, MvPolynomial.aeval_eq_eval₂Hom]
    change (MvPolynomial.eval y).comp
        (MvPolynomial.eval₂Hom (algebraMap R (MvPolynomial (Fin k) R))
          fun i ↦ MvPolynomial.X i -
            algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ)) • t) p =
      MvPolynomial.eval
        (fun i ↦ y i - algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ)) * MvPolynomial.eval y t) p
    have hcomp :
        (MvPolynomial.eval y).comp
            (MvPolynomial.eval₂Hom (algebraMap R (MvPolynomial (Fin k) R))
              fun i ↦ MvPolynomial.X i -
                algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ)) • t) =
          MvPolynomial.eval
            (fun i ↦ y i - algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ)) * MvPolynomial.eval y t) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [MvPolynomial.algebraMap_eq]
      · intro i
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', map_sub, MvPolynomial.eval_X,
          MvPolynomial.smul_eval, MvPolynomial.eval_X]
    exact congrArg (fun f : MvPolynomial (Fin k) R →+* R ↦ f p) hcomp
  rw [hev (u • x), hev x]
  have harg :
      (fun i : Fin k ↦ (u • x) i - algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ)) *
          MvPolynomial.eval (u • x) t) =
        u • (fun i : Fin k ↦ x i - algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ)) *
          MvPolynomial.eval x t) := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, ht]
    ring
  rw [harg]
  exact MvPolynomial.IsHomogeneous.eval_smul hp u
    (fun i : Fin k ↦ x i - algebraMap ℚ R ((rVec i : ℚ) / (r : ℚ)) * MvPolynomial.eval x t)

/-- **Homogeneous Scalar-Action Invariance** for linear targets: when `t` is homogeneous of degree
`1` (e.g. `t = torusWeight s j`), `projConeShift rVec r t p` preserves the degree-`d` scaling law of
`p` at `u • x`. -/
theorem eval_projConeShift_smul_of_isHomogeneous_one {p : MvPolynomial (Fin k) R} {d : ℕ}
    (hp : p.IsHomogeneous d) (rVec : Fin k → ℤ) (r : ℤ) (u : R) {t : MvPolynomial (Fin k) R}
    (ht : t.IsHomogeneous 1) (x : Fin k → R) :
    MvPolynomial.eval (u • x) (projConeShift rVec r t p) =
      u ^ d * MvPolynomial.eval x (projConeShift rVec r t p) := by
  refine eval_projConeShift_smul_of_isHomogeneous hp rVec r u t x ?_
  simpa [pow_one] using MvPolynomial.IsHomogeneous.eval_smul ht u x

/-- **Homogeneous Scalar-Action Invariance** under fixed-point restriction: for a homogeneous
polynomial `p` of degree `d` and linear weights `w j` homogeneous of degree `1`, evaluating the
fixed-point restriction of `projConeSubst w rVec r p` at `u • x` scales by `u ^ d`. -/
theorem eval_restrictFixedPt_projConeSubst_smul {p : MvPolynomial (Fin k) R} {d : ℕ}
    (hp : p.IsHomogeneous d) (w : Fin n → MvPolynomial (Fin k) R)
    (hw : ∀ j : Fin n, (w j).IsHomogeneous 1) (rVec : Fin k → ℤ) (r : ℤ) (j : Fin n)
    (u : R) (x : Fin k → R) :
    MvPolynomial.eval (u • x) (restrictFixedPtHom w j (projConeSubst w rVec r p)) =
      u ^ d * MvPolynomial.eval x (restrictFixedPtHom w j (projConeSubst w rVec r p)) := by
  rw [restrictFixedPt_projConeSubst]
  exact eval_projConeShift_smul_of_isHomogeneous_one hp rVec r u (hw j) x

/-- **Homogeneous Rescaling Invariance**: for a homogeneous polynomial `p` of degree `d` and a
linear target `t` homogeneous of degree `1`, `projConeShift rVec r t p` remains homogeneous of
degree `d`. -/
theorem isHomogeneous_projConeShift {p : MvPolynomial (Fin k) R} {d : ℕ}
    (hp : p.IsHomogeneous d) (rVec : Fin k → ℤ) (r : ℤ) {t : MvPolynomial (Fin k) R}
    (ht : t.IsHomogeneous 1) :
    (projConeShift rVec r t p).IsHomogeneous d := by
  rw [projConeShift_def, ← one_mul d]
  refine hp.aeval _ fun i ↦ ?_
  refine MvPolynomial.IsHomogeneous.sub (MvPolynomial.isHomogeneous_X R i) ?_
  rw [MvPolynomial.smul_eq_C_mul]
  exact ht.C_mul _

/-- Positive witness: for the $(\mathbb{C}^*)^3$-action on $\mathbb{C}^2$ with weight rows
$(3, -1, 1)$ and $(1, 2, 2)$ and scalar coweight $(2, 1, 1), r = 6$, the projective cone class of
the normal Euler class $w_1 = \alpha_1 + 2\alpha_2 + 2\alpha_3$ restricts to
$-2\alpha_1 + 3\alpha_2 + \alpha_3$ at coordinate point $0 = (1 : 0)$ and vanishes at coordinate
point $1 = (0 : 1)$. -/
theorem threeTorusPlane_restrictFixedPt_witness :
    let s : Fin 2 → Fin 3 → ℤ := fun
      | 0, 0 => 3
      | 0, 1 => -1
      | 0, 2 => 1
      | 1, 0 => 1
      | 1, 1 => 2
      | 1, 2 => 2
    restrictFixedPtHom (torusWeight (R := ℚ) s) 0
        (projConeSubst (torusWeight (R := ℚ) s) ![2, 1, 1] 6 (torusWeight s 1)) =
      -2 * MvPolynomial.X 0 + 3 * MvPolynomial.X 1 + MvPolynomial.X 2 ∧
    restrictFixedPtHom (torusWeight (R := ℚ) s) 1
        (projConeSubst (torusWeight (R := ℚ) s) ![2, 1, 1] 6 (torusWeight s 1)) = 0 := by
  intro s
  have hw0 : torusWeight (R := ℚ) s 0 =
      3 * MvPolynomial.X 0 - MvPolynomial.X 1 + MvPolynomial.X 2 := by
    rw [torusWeight_def, Fin.sum_univ_three]
    simp only [s, Int.reduceNeg, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, map_ofNat, map_neg, map_one, neg_mul, one_mul]
    ring
  have hw1 : torusWeight (R := ℚ) s 1 =
      MvPolynomial.X 0 + 2 * MvPolynomial.X 1 + 2 * MvPolynomial.X 2 := by
    rw [torusWeight_def, Fin.sum_univ_three]
    simp only [s, Int.cast_one, Int.cast_ofNat, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      map_one, one_mul, map_ofNat]
  have hsc : HasScalarCoweight s ![2, 1, 1] 6 := hasScalarCoweight_threeTorusWitness
  refine ⟨?_, ?_⟩
  · rw [restrictFixedPt_projConeSubst, projConeShift_torusWeight_apply hsc, hw0, hw1]
    ring
  · rw [restrictFixedPt_projConeSubst, projConeShift_torusWeight_self hsc]

/-- Negative witness: without `HasScalarCoweight` (e.g. `rVec = ![1, 0]`, `r = 1` on the weight
matrix with rows `(1, 0)` and `(0, 2)`), `projConeShift_torusWeight_self` fails at coordinate `1`:
`projConeShift ![1, 0] 1 (torusWeight s 1) (torusWeight s 1) = torusWeight s 1 ≠ 0` over `ℚ`. -/
theorem not_projConeShift_torusWeight_self_without_coweight :
    let s : Fin 2 → Fin 2 → ℤ := fun
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => 2
    projConeShift ![1, 0] 1 (torusWeight (R := ℚ) s 1) (torusWeight (R := ℚ) s 1) ≠ 0 := by
  intro s h0
  have hw1 : torusWeight (R := ℚ) s 1 = 2 * MvPolynomial.X 1 := by
    rw [torusWeight_def, Fin.sum_univ_two]
    simp only [s, Int.cast_zero, Int.cast_ofNat, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      map_zero, zero_mul, zero_add, map_ofNat]
  rw [hw1, map_mul, map_ofNat, projConeShift_X] at h0
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero, Int.cast_one,
    zero_div, map_zero, zero_smul, sub_zero] at h0
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℚ))) h0
  simp at hev

/-- Positive and negative witnesses for homogeneous scalar-action invariance:
for `p = X 0 ^ 2` (homogeneous of degree `2`) and `t = X 0 + X 1`, `projConeShift ![1, 0] 1 t p`
satisfies the degree-`2` scaling law under `u = 2`, whereas for the non-homogeneous polynomial
`1 + X 0` it fails the scaling law for every degree `d : ℕ` at `x = ![1, 2]`, `u = 2` (since
`eval (2 • ![1, 2]) (1 - X 1) = -3` while `2 ^ d * eval ![1, 2] (1 - X 1) = -(2 ^ d)` and
`2 ^ d ≠ 3`). -/
theorem projConeShift_isHomogeneous_witness :
    let t : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 + MvPolynomial.X 1
    let x : Fin 2 → ℚ := ![1, 2]
    MvPolynomial.eval ((2 : ℚ) • x)
        (projConeShift ![1, 0] 1 t ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2)) =
      2 ^ 2 * MvPolynomial.eval x
        (projConeShift ![1, 0] 1 t ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2)) ∧
    ∀ d : ℕ,
      MvPolynomial.eval ((2 : ℚ) • x)
          (projConeShift ![1, 0] 1 t (1 + MvPolynomial.X 0)) ≠
        2 ^ d * MvPolynomial.eval x
          (projConeShift ![1, 0] 1 t (1 + MvPolynomial.X 0)) := by
  intro t x
  have hhom : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2).IsHomogeneous 2 := by
    simpa only [one_mul] using (MvPolynomial.isHomogeneous_X ℚ 0).pow 2
  have ht : t.IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X ℚ 0).add (MvPolynomial.isHomogeneous_X ℚ 1)
  refine ⟨eval_projConeShift_smul_of_isHomogeneous_one hhom ![1, 0] 1 2 ht x, fun d hd ↦ ?_⟩
  have h1 : projConeShift ![1, 0] 1 t (1 + MvPolynomial.X 0) = 1 - MvPolynomial.X 1 := by
    simp only [map_add, map_one, projConeShift_X, Matrix.cons_val_zero, Int.cast_one, div_one,
      map_one, one_smul, t]
    ring
  rw [h1] at hd
  have hL : MvPolynomial.eval ((2 : ℚ) • x) (1 - MvPolynomial.X 1) = -3 := by
    simp [x]
    norm_num
  have hR : MvPolynomial.eval x (1 - MvPolynomial.X 1) = -1 := by
    simp [x]
    norm_num
  rw [hL, hR] at hd
  have hpow : (2 : ℚ) ^ d = 3 := by linarith
  rcases d with _ | _ | d
  · norm_num at hpow
  · norm_num at hpow
  · have hlt : (3 : ℚ) < (2 : ℚ) ^ (d + 2) := by
      have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ (d + 2) := by
        calc
          (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
          _ ≤ (2 : ℚ) ^ (d + 2) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 2 d)
      linarith
    linarith

end ProjectiveConeSubstitution

end AlgebraicGeometry
