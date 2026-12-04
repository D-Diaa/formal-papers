module

public import PaperLib.InformationTheory.Entropy.MatrixPhiEntropy.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Non-Commutative Convexity Class $\mathscr{F}_M$ and Ensemble Convexity

This module develops the non-commutative convexity class $\mathscr{F}_M$ (`MatrixPhiClass`)
for matrix $\Phi$-entropy on finite-dimensional matrix algebras `Matrix ι ι 𝕜` over an `RCLike`
scalar field `𝕜` (`ℝ` or `ℂ`):

1. **Matrix interpolation defect**: `matrixPhiDefect Φ t A B` measures
   $\mathrm{tr}_{\mathrm{norm}}\bigl(t\Phi(A) + (1 - t)\Phi(B) - \Phi(tA + (1 - t)B)\bigr)$,
   with nonnegativity (`matrixPhiDefect_nonneg`), symmetry (`matrixPhiDefect_symm`), and boundary
   vanishing (`matrixPhiDefect_zero_left`, `matrixPhiDefect_one_left`, `matrixPhiDefect_self`).
2. **Non-commutative convexity class $\mathscr{F}_M$**: `MatrixPhiClass Φ` requires $\Phi$ to be
   continuous and convex on $[0, \infty)$, $C^2$ on $(0, \infty)$, not affine on $[0, \infty)$, and
   to have jointly convex interpolation defect on pairs of positive semidefinite matrices across
   all finite dimensions $d \ge 1$. Via `RCLike` complexification and permutation reindexing,
   `MatrixPhiClass.convexOn_matrixPhiDefect` transfers joint convexity to arbitrary finite types
   `ι` and `RCLike` scalar fields `𝕜`.
3. **Canonical members and sharpness witnesses**: `sq_div_two_mem_matrixPhiClass` proves
   $\Phi_2(t) = t^2 / 2 \in \mathscr{F}_M$, while `id_not_mem_matrixPhiClass` and
   `const_not_mem_matrixPhiClass` show that affine generators are excluded.
4. **Ensemble convexity**: `convexOn_tupleMatrixPhiEntropy` establishes convexity of the
   finite-ensemble $\Phi$-entropy functional on tuples of positive semidefinite matrices.

## Main definitions

- `PaperLib.InformationTheory.matrixPhiDefect`: matrix interpolation defect.
- `PaperLib.InformationTheory.MatrixPhiClass`: non-commutative convexity class $\mathscr{F}_M$.

## Main results

- `PaperLib.InformationTheory.matrixPhiDefect_def`,
  `PaperLib.InformationTheory.matrixPhiDefect_symm`,
  `PaperLib.InformationTheory.matrixPhiDefect_self`,
  `PaperLib.InformationTheory.matrixPhiDefect_zero_left`,
  `PaperLib.InformationTheory.matrixPhiDefect_one_left`,
  `PaperLib.InformationTheory.matrixPhiDefect_nonneg`.
- `PaperLib.InformationTheory.matrixPhiClass_def`,
  `PaperLib.InformationTheory.MatrixPhiClass.continuousOn`,
  `PaperLib.InformationTheory.MatrixPhiClass.convexOn`,
  `PaperLib.InformationTheory.MatrixPhiClass.contDiffOn`,
  `PaperLib.InformationTheory.MatrixPhiClass.not_affine`,
  `PaperLib.InformationTheory.MatrixPhiClass.convexOn_matrixPhiDefect_fin`,
  `PaperLib.InformationTheory.MatrixPhiClass.convexOn_matrixPhiDefect`.
- `PaperLib.InformationTheory.sq_div_two_mem_matrixPhiClass`,
  `PaperLib.InformationTheory.id_not_mem_matrixPhiClass`,
  `PaperLib.InformationTheory.const_not_mem_matrixPhiClass`.
- `PaperLib.InformationTheory.convexOn_tupleMatrixPhiEntropy`.

## References

- R. Y. Chen and J. A. Tropp, *Subadditivity of matrix $\varphi$-entropy and concentration of
  random matrices*, Electronic Journal of Probability 19 (2014), no. 27, 1–30,
  DOI: 10.1214/EJP.v19-2964.
- R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997,
  DOI: 10.1007/978-1-4612-0653-8.
-/

public section

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace MatrixOrder NNReal

namespace PaperLib.InformationTheory

private lemma normTrace_sub {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] (A B : Matrix ι ι 𝕜) :
    normTrace (A - B) = normTrace A - normTrace B := by
  simp [normTrace_def, trace_sub, sub_div]

section InterpolationDefect

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The matrix interpolation defect of $\Phi : \mathbb{R} \to \mathbb{R}$ at parameter
$t \in \mathbb{R}$ on $A, B : \mathrm{Matrix}\,\iota\,\iota\,\mathbb{k}$:
`matrixPhiDefect Φ t A B =
normTrace (t • cfc Φ A + (1 - t : ℝ) • cfc Φ B - cfc Φ (t • A + (1 - t : ℝ) • B))`. -/
def matrixPhiDefect (Φ : ℝ → ℝ) (t : ℝ) (A B : Matrix ι ι 𝕜) : ℝ :=
  normTrace (t • cfc Φ A + (1 - t : ℝ) • cfc Φ B - cfc Φ (t • A + (1 - t : ℝ) • B))

/-- Definitional unfolding of `matrixPhiDefect`. -/
theorem matrixPhiDefect_def (Φ : ℝ → ℝ) (t : ℝ) (A B : Matrix ι ι 𝕜) :
    matrixPhiDefect Φ t A B =
      normTrace (t • cfc Φ A + (1 - t : ℝ) • cfc Φ B - cfc Φ (t • A + (1 - t : ℝ) • B)) :=
  (rfl)

/-- Symmetry of the matrix interpolation defect under $t \leftrightarrow 1 - t$ and
$A \leftrightarrow B$. -/
theorem matrixPhiDefect_symm (Φ : ℝ → ℝ) (t : ℝ) (A B : Matrix ι ι 𝕜) :
    matrixPhiDefect Φ t A B = matrixPhiDefect Φ (1 - t) B A := by
  simp only [matrixPhiDefect_def, sub_sub_cancel]
  rw [add_comm (t • cfc Φ A), add_comm (t • A)]

/-- The matrix interpolation defect vanishes on identical matrices. -/
@[simp]
theorem matrixPhiDefect_self (Φ : ℝ → ℝ) (t : ℝ) (A : Matrix ι ι 𝕜) :
    matrixPhiDefect Φ t A A = 0 := by
  have h1 : t • A + (1 - t : ℝ) • A = A := by
    rw [← add_smul, add_sub_cancel, one_smul]
  have h2 : t • cfc Φ A + (1 - t : ℝ) • cfc Φ A = cfc Φ A := by
    rw [← add_smul, add_sub_cancel, one_smul]
  rw [matrixPhiDefect_def, h1, h2, sub_self, normTrace_zero]

/-- The matrix interpolation defect vanishes at $t = 0$. -/
@[simp]
theorem matrixPhiDefect_zero_left (Φ : ℝ → ℝ) (A B : Matrix ι ι 𝕜) :
    matrixPhiDefect Φ 0 A B = 0 := by
  simp [matrixPhiDefect_def]

/-- The matrix interpolation defect vanishes at $t = 1$. -/
@[simp]
theorem matrixPhiDefect_one_left (Φ : ℝ → ℝ) (A B : Matrix ι ι 𝕜) :
    matrixPhiDefect Φ 1 A B = 0 := by
  simp [matrixPhiDefect_def]

/-- Nonnegativity of `matrixPhiDefect` for $\Phi$ convex on $[0, \infty)$, positive semidefinite
matrices $A, B$, and $t \in [0, 1]$, by Peierls–Bogoliubov trace Jensen inequality. -/
theorem matrixPhiDefect_nonneg {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Set.Ici 0) Φ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ matrixPhiDefect Φ t A B := by
  let P : Measure Bool :=
    ENNReal.ofReal t • Measure.dirac true + ENNReal.ofReal (1 - t) • Measure.dirac false
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_add ht0 (sub_nonneg.2 ht1), add_sub_cancel, ENNReal.ofReal_one]⟩
  have hPt : P.real {true} = t := by
    simp [P, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton true),
      ENNReal.toReal_ofReal ht0]
  have hPf : P.real {false} = 1 - t := by
    simp [P, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton false),
      ENNReal.toReal_ofReal (sub_nonneg.2 ht1)]
  let F : Bool → Matrix ι ι 𝕜 := fun b ↦ if b then A else B
  have hF : ∀ b, (F b).PosSemidef := fun b ↦ by cases b <;> simpa [F] using ‹_›
  have hexp1 : expectMatrix F P = t • A + (1 - t : ℝ) • B := by
    rw [expectMatrix_def, Fintype.sum_bool]
    simp [F, hPt, hPf]
  have hexp2 : expectMatrix (fun b ↦ cfc Φ (F b)) P = t • cfc Φ A + (1 - t : ℝ) • cfc Φ B := by
    rw [expectMatrix_def, Fintype.sum_bool]
    simp [F, hPt, hPf]
  have hnonneg := matrixPhiEntropy_nonneg hΦ hF P
  rw [matrixPhiEntropy_def, hexp1, hexp2, ← normTrace_sub, ← matrixPhiDefect_def] at hnonneg
  exact hnonneg

end InterpolationDefect

section ClassFMDefinition

/-- **Non-commutative convexity class $\mathscr{F}_M$**: a function
$\Phi : \mathbb{R} \to \mathbb{R}$ belongs to `MatrixPhiClass` if $\Phi$ is continuous and
convex on $[0, \infty)$, twice continuously differentiable ($C^2$) on $(0, \infty)$, not affine
on $[0, \infty)$, and for every finite matrix dimension $d \ge 1$ and every $t \in [0, 1]$, the
interpolation defect `matrixPhiDefect Φ t A B` is jointly convex on pairs of $d \times d$ positive
semidefinite complex matrices. -/
def MatrixPhiClass (Φ : ℝ → ℝ) : Prop :=
  ContinuousOn Φ (Set.Ici 0) ∧
  ConvexOn ℝ (Set.Ici 0) Φ ∧
  ContDiffOn ℝ 2 Φ (Set.Ioi 0) ∧
  (¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b) ∧
  ∀ (d : ℕ) [NeZero d] (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
    ConvexOn ℝ
      ({A : Matrix (Fin d) (Fin d) ℂ | A.PosSemidef} ×ˢ
        {B : Matrix (Fin d) (Fin d) ℂ | B.PosSemidef})
      (fun p ↦ matrixPhiDefect Φ t p.1 p.2)

/-- Definitional unfolding of `MatrixPhiClass`. -/
theorem matrixPhiClass_def (Φ : ℝ → ℝ) :
    MatrixPhiClass Φ ↔
      ContinuousOn Φ (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) Φ ∧
      ContDiffOn ℝ 2 Φ (Set.Ioi 0) ∧
      (¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b) ∧
      ∀ (d : ℕ) [NeZero d] (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        ConvexOn ℝ
          ({A : Matrix (Fin d) (Fin d) ℂ | A.PosSemidef} ×ˢ
            {B : Matrix (Fin d) (Fin d) ℂ | B.PosSemidef})
          (fun p ↦ matrixPhiDefect Φ t p.1 p.2) :=
  Iff.rfl

theorem MatrixPhiClass.continuousOn {Φ : ℝ → ℝ} (hΦ : MatrixPhiClass Φ) :
    ContinuousOn Φ (Set.Ici 0) :=
  hΦ.1

theorem MatrixPhiClass.convexOn {Φ : ℝ → ℝ} (hΦ : MatrixPhiClass Φ) :
    ConvexOn ℝ (Set.Ici 0) Φ :=
  hΦ.2.1

theorem MatrixPhiClass.contDiffOn {Φ : ℝ → ℝ} (hΦ : MatrixPhiClass Φ) :
    ContDiffOn ℝ 2 Φ (Set.Ioi 0) :=
  hΦ.2.2.1

theorem MatrixPhiClass.not_affine {Φ : ℝ → ℝ} (hΦ : MatrixPhiClass Φ) :
    ¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b :=
  hΦ.2.2.2.1

theorem MatrixPhiClass.convexOn_matrixPhiDefect_fin {Φ : ℝ → ℝ} (hΦ : MatrixPhiClass Φ)
    (d : ℕ) [NeZero d] {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ
      ({A : Matrix (Fin d) (Fin d) ℂ | A.PosSemidef} ×ˢ
        {B : Matrix (Fin d) (Fin d) ℂ | B.PosSemidef})
      (fun p ↦ matrixPhiDefect Φ t p.1 p.2) :=
  hΦ.2.2.2.2 d t ht

end ClassFMDefinition

section RCLikeAndDimensionTransfer

private noncomputable def toComplex (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun z :=
    (RCLike.re z : ℂ) + (RCLike.im z : ℂ) * if (RCLike.I : 𝕜) = 0 then 0 else Complex.I
  map_one' := by simp
  map_zero' := by simp
  map_add' z w := by
    simp only [map_add, Complex.ofReal_add]
    ring
  map_mul' z w := by
    by_cases hI : (RCLike.I : 𝕜) = 0
    · have him : ∀ u : 𝕜, RCLike.im u = 0 := fun u ↦ by
        have hre := RCLike.re_add_im u
        rw [hI, mul_zero, add_zero] at hre
        simpa using (congrArg RCLike.im hre).symm
      simp [hI, him z, him w, him (z * w)]
    · simp only [hI, ↓reduceIte, RCLike.mul_re, RCLike.mul_im, Complex.ofReal_sub,
        Complex.ofReal_add, Complex.ofReal_mul]
      calc (RCLike.re z : ℂ) * RCLike.re w - RCLike.im z * RCLike.im w +
            (RCLike.re z * RCLike.im w + RCLike.im z * RCLike.re w) * Complex.I
          = RCLike.re z * RCLike.re w + RCLike.re z * RCLike.im w * Complex.I +
              RCLike.re w * Complex.I * RCLike.im z +
              RCLike.im w * (Complex.I * Complex.I) * RCLike.im z := by
            rw [Complex.I_mul_I]
            ring
        _ = (RCLike.re z + RCLike.im z * Complex.I) * (RCLike.re w + RCLike.im w * Complex.I) := by
            ring

private lemma toComplex_ofReal (𝕜 : Type*) [RCLike 𝕜] (r : ℝ) :
    toComplex 𝕜 (r : 𝕜) = (r : ℂ) := by
  simp [toComplex]

private lemma toComplex_star (𝕜 : Type*) [RCLike 𝕜] (z : 𝕜) :
    toComplex 𝕜 (star z) = star (toComplex 𝕜 z) := by
  by_cases hI : (RCLike.I : 𝕜) = 0
  · simp [toComplex, hI]
  · simp [toComplex, hI, RCLike.star_def]

private lemma re_toComplex (𝕜 : Type*) [RCLike 𝕜] (z : 𝕜) :
    RCLike.re (toComplex 𝕜 z) = RCLike.re z := by
  by_cases hI : (RCLike.I : 𝕜) = 0 <;> simp [toComplex, hI]

private noncomputable def embedComplex (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] :
    Matrix ι ι 𝕜 →ₗ[ℝ] Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ where
  toFun A := Matrix.of fun i j ↦
    toComplex 𝕜 (A ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm j))
  map_add' A B := by
    ext i j
    simp [map_add]
  map_smul' r A := by
    ext i j
    simp [RCLike.real_smul_eq_coe_mul, toComplex_ofReal]

@[simp]
private lemma embedComplex_apply (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι]
    (A : Matrix ι ι 𝕜) (i j : Fin (Fintype.card ι)) :
    embedComplex 𝕜 ι A i j =
      toComplex 𝕜 (A ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm j)) :=
  rfl

private lemma embedComplex_one (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] [DecidableEq ι] :
    embedComplex 𝕜 ι 1 = 1 := by
  ext i j
  simp only [embedComplex_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (Fintype.equivFin ι).symm i ≠ (Fintype.equivFin ι).symm j :=
      fun h ↦ hij ((Fintype.equivFin ι).symm.injective h)
    simp [hij, hne]

private lemma embedComplex_mul (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι]
    (A B : Matrix ι ι 𝕜) :
    embedComplex 𝕜 ι (A * B) = embedComplex 𝕜 ι A * embedComplex 𝕜 ι B := by
  ext i j
  simp only [embedComplex_apply, Matrix.mul_apply, map_sum, map_mul]
  exact (Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ fun _ ↦ rfl).symm

private lemma embedComplex_conjTranspose (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι]
    (A : Matrix ι ι 𝕜) :
    embedComplex 𝕜 ι Aᴴ = (embedComplex 𝕜 ι A)ᴴ := by
  ext i j
  simp only [embedComplex_apply, conjTranspose_apply]
  exact toComplex_star 𝕜 (A ((Fintype.equivFin ι).symm j) ((Fintype.equivFin ι).symm i))

private lemma embedComplex_posSemidef {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) :
    (embedComplex 𝕜 ι A).PosSemidef := by
  classical
  let U : Matrix ι ι 𝕜 := hA.1.eigenvectorUnitary
  let D : Matrix ι ι 𝕜 := diagonal (RCLike.ofReal (K := 𝕜) ∘ fun i ↦ Real.sqrt (hA.1.eigenvalues i))
  have hD_herm : D.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have hDD : D * D = diagonal (RCLike.ofReal (K := 𝕜) ∘ hA.1.eigenvalues) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, diagonal_mul_diagonal, Function.comp_apply, diagonal_apply_eq,
        ← RCLike.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
    · simp [D, hij]
  have hspec : A = (U * D) * (U * D)ᴴ := by
    calc A = U * diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) * Uᴴ := hA.1.spectral_theorem
      _ = U * (D * D) * Uᴴ := by rw [hDD]
      _ = (U * D) * (Dᴴ * Uᴴ) := by rw [hD_herm.eq]; simp only [Matrix.mul_assoc]
      _ = (U * D) * (U * D)ᴴ := by rw [conjTranspose_mul]
  rw [hspec, embedComplex_mul, embedComplex_conjTranspose]
  exact posSemidef_self_mul_conjTranspose (embedComplex 𝕜 ι (U * D))

private lemma embedComplex_aeval (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) (q : Polynomial ℝ) :
    embedComplex 𝕜 ι (Polynomial.aeval A (q.map (algebraMap ℝ 𝕜))) =
      Polynomial.aeval (embedComplex 𝕜 ι A) (q.map (algebraMap ℝ ℂ)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
    have hpow : ∀ k : ℕ, embedComplex 𝕜 ι (A ^ k) = (embedComplex 𝕜 ι A) ^ k := fun k ↦ by
      induction k with
      | zero => simpa using embedComplex_one 𝕜 ι
      | succ m ihm => rw [pow_succ, pow_succ, embedComplex_mul, ihm]
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial,
      ← IsScalarTower.algebraMap_apply ℝ 𝕜, ← IsScalarTower.algebraMap_apply ℝ ℂ,
      ← Algebra.smul_def, map_smul, hpow]

private lemma embedComplex_cfc {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    embedComplex 𝕜 ι (cfc f A) = cfc f (embedComplex 𝕜 ι A) := by
  classical
  let A' := embedComplex 𝕜 ι A
  have hA' : A'.IsHermitian := by
    rw [IsHermitian, ← embedComplex_conjTranspose, hA.eq]
  let s : Finset ℝ := A.finite_real_spectrum.toFinset ∪ A'.finite_real_spectrum.toFinset
  let q : Polynomial ℝ := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have h1 : cfc f A = Polynomial.aeval A (q.map (algebraMap ℝ 𝕜)) := by
    rw [Polynomial.aeval_map_algebraMap, ← cfc_polynomial q A hA.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (Finset.mem_union_left _
      (A.finite_real_spectrum.mem_toFinset.2 ht))).symm
  have h2 : cfc f A' = Polynomial.aeval A' (q.map (algebraMap ℝ ℂ)) := by
    rw [Polynomial.aeval_map_algebraMap, ← cfc_polynomial q A' hA'.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (Finset.mem_union_right _
      (A'.finite_real_spectrum.mem_toFinset.2 ht))).symm
  rw [h1, h2, embedComplex_aeval]

private lemma normTrace_embedComplex {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (M : Matrix ι ι 𝕜) :
    normTrace (embedComplex 𝕜 ι M) = normTrace M := by
  rw [normTrace_def, normTrace_def, Fintype.card_fin]
  have htr : (embedComplex 𝕜 ι M).trace = toComplex 𝕜 M.trace := by
    simp only [trace, diag_apply, embedComplex_apply, map_sum]
    exact Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ fun _ ↦ rfl
  rw [htr, re_toComplex]

private lemma matrixPhiDefect_embedComplex {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (Φ : ℝ → ℝ) (t : ℝ) {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    matrixPhiDefect Φ t (embedComplex 𝕜 ι A) (embedComplex 𝕜 ι B) = matrixPhiDefect Φ t A B := by
  have hAB : (t • A + (1 - t : ℝ) • B).IsHermitian :=
    (hA.smul (IsSelfAdjoint.all _)).add (hB.smul (IsSelfAdjoint.all _))
  rw [matrixPhiDefect_def, matrixPhiDefect_def, ← embedComplex_cfc hA Φ, ← embedComplex_cfc hB Φ,
    ← (embedComplex 𝕜 ι).map_smul t (cfc Φ A), ← (embedComplex 𝕜 ι).map_smul (1 - t : ℝ) (cfc Φ B),
    ← (embedComplex 𝕜 ι).map_add, ← (embedComplex 𝕜 ι).map_smul t A,
    ← (embedComplex 𝕜 ι).map_smul (1 - t : ℝ) B, ← (embedComplex 𝕜 ι).map_add,
    ← embedComplex_cfc hAB Φ, ← (embedComplex 𝕜 ι).map_sub, normTrace_embedComplex]

/-- **Dimension and field transfer of joint defect convexity**: for any $\Phi \in \mathscr{F}_M$,
any `RCLike` scalar field `𝕜`, any nonempty finite index type `ι`, and any $t \in [0, 1]$, the
matrix interpolation defect `matrixPhiDefect Φ t` is jointly convex on pairs of positive
semidefinite matrices in `Matrix ι ι 𝕜`. -/
theorem MatrixPhiClass.convexOn_matrixPhiDefect {Φ : ℝ → ℝ} (hΦ : MatrixPhiClass Φ)
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ
      ({A : Matrix ι ι 𝕜 | A.PosSemidef} ×ˢ {B : Matrix ι ι 𝕜 | B.PosSemidef})
      (fun p ↦ matrixPhiDefect Φ t p.1 p.2) := by
  let d := Fintype.card ι
  let _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  let S : Set (Matrix ι ι 𝕜) := {A : Matrix ι ι 𝕜 | A.PosSemidef}
  have hS_pos : Convex ℝ S := fun A hA B hB a b ha hb _ ↦ (hA.smul ha).add (hB.smul hb)
  have hS_conv : Convex ℝ (S ×ˢ S) := hS_pos.prod hS_pos
  let L : Matrix ι ι 𝕜 × Matrix ι ι 𝕜 →ₗ[ℝ]
      Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ :=
    LinearMap.prodMap (embedComplex 𝕜 ι) (embedComplex 𝕜 ι)
  have hcomp := (hΦ.convexOn_matrixPhiDefect_fin d ht).comp_linearMap L
  have hsub : S ×ˢ S ⊆ L ⁻¹'
      ({A : Matrix (Fin d) (Fin d) ℂ | A.PosSemidef} ×ˢ
        {B : Matrix (Fin d) (Fin d) ℂ | B.PosSemidef}) := by
    rintro ⟨A, B⟩ ⟨hA, hB⟩
    exact ⟨embedComplex_posSemidef hA, embedComplex_posSemidef hB⟩
  refine (hcomp.subset hsub hS_conv).congr fun ⟨A, B⟩ ⟨hA, hB⟩ ↦ ?_
  exact matrixPhiDefect_embedComplex Φ t hA.1 hB.1

end RCLikeAndDimensionTransfer

section CanonicalMembersAndCounterexamples

private lemma cfc_sq_div_two {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) :
    cfc (fun x : ℝ ↦ x ^ 2 / 2) M = (2⁻¹ : ℝ) • (M * M) := by
  let q : Polynomial ℝ := (2⁻¹ : ℝ) • Polynomial.X ^ 2
  have hq : ∀ x : ℝ, q.eval x = x ^ 2 / 2 := fun x ↦ by
    simp [q, div_eq_inv_mul]
  have hcfc : cfc (fun x : ℝ ↦ x ^ 2 / 2) M = cfc (fun x : ℝ ↦ q.eval x) M :=
    cfc_congr fun x _ ↦ (hq x).symm
  rw [hcfc, cfc_polynomial q M hM.isSelfAdjoint]
  simp [q, sq]

private lemma convexOn_complex_norm_sq :
    ConvexOn ℝ Set.univ (fun z : ℂ ↦ ‖z‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [Complex.real_smul, Complex.real_smul, norm_mul, norm_mul,
          Complex.norm_of_nonneg ha, Complex.norm_of_nonneg hb]
  have hsq1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (a • x + b • y)]) htri
  have hsq2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
          = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
            rw [hab, one_mul]
        _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
    have hnonneg : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  exact hsq1.trans hsq2

/-- **Quadratic generator membership**: $\Phi_2(t) = t^2 / 2$ belongs to `MatrixPhiClass`
($\mathscr{F}_M$), establishing non-vacuity of `MatrixPhiClass`. -/
theorem sq_div_two_mem_matrixPhiClass :
    MatrixPhiClass (fun t : ℝ ↦ t ^ 2 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_id.pow 2).div_const 2).continuousOn
  · have hfun : (fun t : ℝ ↦ t ^ 2 / 2) = fun t : ℝ ↦ (2⁻¹ : ℝ) • t ^ 2 := by
      ext t; ring
    rw [hfun]
    exact (convexOn_pow 2).smul (by norm_num)
  · exact ((contDiff_id.pow 2).div_const 2).contDiffOn
  · rintro ⟨a, b, hab⟩
    have h0 := hab 0 (by norm_num)
    have h1 := hab 1 (by norm_num)
    have h2 := hab 2 (by norm_num)
    norm_num at h0 h1 h2
    linarith
  · intro d _ t ht
    let S : Set (Matrix (Fin d) (Fin d) ℂ) := {A : Matrix (Fin d) (Fin d) ℂ | A.PosSemidef}
    have hS_pos : Convex ℝ S := fun A hA B hB a b ha hb _ ↦ (hA.smul ha).add (hB.smul hb)
    have hS_conv : Convex ℝ (S ×ˢ S) := hS_pos.prod hS_pos
    have hquad_conv :
        ConvexOn ℝ Set.univ
          (fun p : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ ↦
            ((t * (1 - t) / 2) / d) *
              ∑ i : Fin d, ∑ k : Fin d, ‖p.1 i k - p.2 i k‖ ^ 2) := by
      have hsum_conv :
          ConvexOn ℝ Set.univ
            (fun p : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ ↦
              ∑ i : Fin d, ∑ k : Fin d, ‖p.1 i k - p.2 i k‖ ^ 2) := by
        refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
        simp only [smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hcomp : (a • x + b • y).1 i k - (a • x + b • y).2 i k =
            a • (x.1 i k - x.2 i k) + b • (y.1 i k - y.2 i k) := by
          simp [Complex.real_smul]
          ring
        rw [hcomp]
        exact convexOn_complex_norm_sq.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
      have hc : 0 ≤ (t * (1 - t) / 2) / (d : ℝ) :=
        div_nonneg (div_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (by norm_num))
          (Nat.cast_nonneg d)
      simpa [smul_eq_mul] using hsum_conv.smul hc
    refine (hquad_conv.subset (Set.subset_univ _) hS_conv).congr fun ⟨A, B⟩ ⟨hA, hB⟩ ↦ ?_
    have hAB_herm : (t • A + (1 - t : ℝ) • B).IsHermitian :=
      (hA.1.smul (IsSelfAdjoint.all _)).add (hB.1.smul (IsSelfAdjoint.all _))
    have hdiff_mat :
        t • cfc (fun x : ℝ ↦ x ^ 2 / 2) A + (1 - t : ℝ) • cfc (fun x : ℝ ↦ x ^ 2 / 2) B -
          cfc (fun x : ℝ ↦ x ^ 2 / 2) (t • A + (1 - t : ℝ) • B) =
        (t * (1 - t) / 2) • ((A - B) * (A - B)) := by
      rw [cfc_sq_div_two hA.1, cfc_sq_div_two hB.1, cfc_sq_div_two hAB_herm]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        RCLike.real_smul_eq_coe_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    rw [matrixPhiDefect_def, hdiff_mat, normTrace_smul, normTrace_def, Fintype.card_fin]
    have hM_herm : (A - B).IsHermitian := hA.1.sub hB.1
    have htr_eq : RCLike.re ((A - B) * (A - B)).trace =
        ∑ i : Fin d, ∑ k : Fin d, ‖A i k - B i k‖ ^ 2 := by
      simp only [trace, diag_apply, Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hki : (A - B) k i = star ((A - B) i k) := (congr_fun₂ hM_herm.eq k i).symm
      rw [hki, ← Matrix.sub_apply, RCLike.star_def, RCLike.mul_conj]
      norm_cast
    rw [htr_eq]
    ring

example : ∃ Φ : ℝ → ℝ, MatrixPhiClass Φ :=
  ⟨fun t ↦ t ^ 2 / 2, sq_div_two_mem_matrixPhiClass⟩

/-- **Sharpness counterexample (linear generator)**: the identity function $\Phi_1(t) = t$ does not
belong to `MatrixPhiClass` because it is affine on $[0, \infty)$. -/
theorem id_not_mem_matrixPhiClass : ¬ MatrixPhiClass id := fun h ↦
  h.not_affine ⟨1, 0, fun x _ ↦ by simp⟩

/-- **Sharpness counterexample (constant generator)**: any constant function $\Phi(t) = c$ does
not belong to `MatrixPhiClass`. -/
theorem const_not_mem_matrixPhiClass (c : ℝ) : ¬ MatrixPhiClass (fun _ : ℝ ↦ c) := fun h ↦
  h.not_affine ⟨0, c, fun x _ ↦ by simp⟩

end CanonicalMembersAndCounterexamples

section EnsembleConvexity

private lemma convexOn_finset_matrixPhiEntropy {Φ : ℝ → ℝ} (hΦ : MatrixPhiClass Φ)
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {β : Type*} :
    ∀ (n : ℕ) (s : Finset β), s.card = n →
      ∀ (w : β → ℝ), (∀ y ∈ s, 0 ≤ w y) → ∑ y ∈ s, w y = 1 →
        ConvexOn ℝ {G : β → Matrix ι ι 𝕜 | ∀ y ∈ s, (G y).PosSemidef}
          (fun G ↦ ∑ y ∈ s, w y * normTrace (cfc Φ (G y)) -
            normTrace (cfc Φ (∑ y ∈ s, w y • G y))) := by
  classical
  intro n
  induction n with
  | zero =>
    intro s hs w _ hw1
    rw [Finset.card_eq_zero.1 hs, Finset.sum_empty] at hw1
    exact absurd hw1 zero_ne_one
  | succ m ih =>
    intro s hs w hw0 hw1
    let S : Set (β → Matrix ι ι 𝕜) := {G : β → Matrix ι ι 𝕜 | ∀ y ∈ s, (G y).PosSemidef}
    have hS_conv : Convex ℝ S := fun G₁ hG₁ G₂ hG₂ a b ha hb _ y hy ↦
      (hG₁ y hy).smul ha |>.add ((hG₂ y hy).smul hb)
    have hs_ne : s.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨y₀, hy₀⟩ := hs_ne
    let s' : Finset β := s.erase y₀
    have hy₀_not : y₀ ∉ s' := Finset.notMem_erase y₀ s
    have hs_eq : s = insert y₀ s' := (Finset.insert_erase hy₀).symm
    have hs'_card : s'.card = m := by
      rw [Finset.card_erase_of_mem hy₀, hs, Nat.add_sub_cancel]
    have hwy₀_le : w y₀ ≤ 1 :=
      (Finset.single_le_sum hw0 hy₀).trans_eq hw1
    have hwy₀_nonneg : 0 ≤ w y₀ := hw0 y₀ hy₀
    by_cases hwy₀_eq : w y₀ = 1
    · have hw_zero : ∀ y ∈ s', w y = 0 := by
        intro y hy
        have hsum' : ∑ z ∈ s', w z = 0 := by
          have hadd := Finset.sum_insert hy₀_not (f := w)
          rw [← hs_eq, hw1, hwy₀_eq] at hadd
          linarith
        exact le_antisymm
          ((Finset.single_le_sum (fun z hz ↦ hw0 z (Finset.mem_of_mem_erase hz)) hy).trans_eq
            hsum')
          (hw0 y (Finset.mem_of_mem_erase hy))
      refine (convexOn_const (0 : ℝ) hS_conv).congr fun G _ ↦ ?_
      rw [hs_eq, Finset.sum_insert hy₀_not, Finset.sum_insert hy₀_not]
      have hsum1 : ∑ y ∈ s', w y * normTrace (cfc Φ (G y)) = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by rw [hw_zero y hy, zero_mul]
      have hsum2 : ∑ y ∈ s', w y • G y = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by rw [hw_zero y hy, zero_smul]
      simp only [hwy₀_eq, one_mul, one_smul, hsum1, hsum2, add_zero, sub_self]
    · have hr : 0 < 1 - w y₀ := sub_pos.2 (lt_of_le_of_ne hwy₀_le hwy₀_eq)
      let r : ℝ := 1 - w y₀
      let w' : β → ℝ := fun y ↦ w y / r
      have hw'0 : ∀ y ∈ s', 0 ≤ w' y := fun y hy ↦
        div_nonneg (hw0 y (Finset.mem_of_mem_erase hy)) hr.le
      have hw'1 : ∑ y ∈ s', w' y = 1 := by
        have hsum' : ∑ y ∈ s', w y = r := by
          have hadd := Finset.sum_insert hy₀_not (f := w)
          rw [← hs_eq, hw1] at hadd
          linarith
        rw [← Finset.sum_div, hsum', div_self hr.ne']
      have hsub_s' : S ⊆ {G : β → Matrix ι ι 𝕜 | ∀ y ∈ s', (G y).PosSemidef} :=
        fun G hG y hy ↦ hG y (Finset.mem_of_mem_erase hy)
      have hih := (ih s' hs'_card w' hw'0 hw'1).subset hsub_s' hS_conv
      have hterm1 : ConvexOn ℝ S
          (fun G ↦ r • (∑ y ∈ s', w' y * normTrace (cfc Φ (G y)) -
            normTrace (cfc Φ (∑ y ∈ s', w' y • G y)))) :=
        hih.smul hr.le
      let L : (β → Matrix ι ι 𝕜) →ₗ[ℝ] Matrix ι ι 𝕜 × Matrix ι ι 𝕜 :=
        { toFun := fun G ↦ (G y₀, ∑ y ∈ s', w' y • G y)
          map_add' := fun G₁ G₂ ↦ by
            ext <;> simp [Finset.sum_add_distrib, smul_add]
          map_smul' := fun c G ↦ by
            ext
            · simp
            · simp [Finset.smul_sum, smul_comm c] }
      have hdef_conv := (hΦ.convexOn_matrixPhiDefect (𝕜 := 𝕜) (ι := ι)
        ⟨hwy₀_nonneg, hwy₀_le⟩).comp_linearMap L
      have hsub_L : S ⊆ L ⁻¹'
          ({A : Matrix ι ι 𝕜 | A.PosSemidef} ×ˢ {B : Matrix ι ι 𝕜 | B.PosSemidef}) := by
        intro G hG
        change ∀ y ∈ s, (G y).PosSemidef at hG
        exact ⟨hG y₀ hy₀, posSemidef_sum s' fun y hy ↦
          (hG y (Finset.mem_of_mem_erase hy)).smul (hw'0 y hy)⟩
      have hterm2 := hdef_conv.subset hsub_L hS_conv
      refine (hterm1.add hterm2).congr fun G _ ↦ ?_
      simp only [Pi.add_apply, Function.comp_apply, L, LinearMap.coe_mk, AddHom.coe_mk,
        smul_eq_mul, matrixPhiDefect_def]
      have hlin_G :
          w y₀ • G y₀ + (1 - w y₀ : ℝ) • ∑ y ∈ s', w' y • G y = ∑ y ∈ s, w y • G y := by
        rw [hs_eq, Finset.sum_insert hy₀_not, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ hr.ne']
      have hlin_cfc :
          normTrace (w y₀ • cfc Φ (G y₀) + (1 - w y₀ : ℝ) • cfc Φ (∑ y ∈ s', w' y • G y) -
            cfc Φ (w y₀ • G y₀ + (1 - w y₀ : ℝ) • ∑ y ∈ s', w' y • G y)) =
          w y₀ * normTrace (cfc Φ (G y₀)) + r * normTrace (cfc Φ (∑ y ∈ s', w' y • G y)) -
            normTrace (cfc Φ (∑ y ∈ s, w y • G y)) := by
        rw [hlin_G, normTrace_sub, normTrace_add, normTrace_smul, normTrace_smul]
      have hsum_w' : r * ∑ y ∈ s', w' y * normTrace (cfc Φ (G y)) =
          ∑ y ∈ s', w y * normTrace (cfc Φ (G y)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [w', ← mul_assoc]
        rw [mul_div_cancel₀ _ hr.ne']
      rw [hlin_cfc, mul_sub, hsum_w']
      simp_rw [hs_eq, Finset.sum_insert hy₀_not]
      ring

/-- **Convexity of the ensemble matrix $\Phi$-entropy functional**: for any
$\Phi \in \mathscr{F}_M$, any nonempty finite matrix algebra `Matrix ι ι 𝕜`, and any probability
weight vector `w : β → ℝ`, the functional
`G ↦ ∑ y, w y * normTrace (cfc Φ (G y)) - normTrace (cfc Φ (∑ y, w y • G y))`
is convex on tuples of positive semidefinite matrices `G : β → Matrix ι ι 𝕜`. -/
theorem convexOn_tupleMatrixPhiEntropy {Φ : ℝ → ℝ} (hΦ : MatrixPhiClass Φ)
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {β : Type*} [Fintype β] {w : β → ℝ} (hw0 : ∀ y, 0 ≤ w y) (hw1 : ∑ y : β, w y = 1) :
    ConvexOn ℝ {G : β → Matrix ι ι 𝕜 | ∀ y, (G y).PosSemidef}
      (fun G ↦ ∑ y : β, w y * normTrace (cfc Φ (G y)) -
        normTrace (cfc Φ (∑ y : β, w y • G y))) := by
  have h := convexOn_finset_matrixPhiEntropy (𝕜 := 𝕜) (ι := ι) hΦ
    (Finset.univ : Finset β).card Finset.univ rfl w (fun y _ ↦ hw0 y) hw1
  simpa only [Finset.mem_univ, forall_true_left] using h

end EnsembleConvexity

end PaperLib.InformationTheory
