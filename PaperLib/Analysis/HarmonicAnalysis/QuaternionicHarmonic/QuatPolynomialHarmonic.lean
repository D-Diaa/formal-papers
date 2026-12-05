module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.HarmonicAnalysis.QuaternionicHarmonic.CasimirSymmetry
public import Mathlib.RingTheory.Derivation.Lie

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Lie.Symplectic.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.MvPolynomial.Laplacian

/-!
# Complex Quaternionic Harmonic Polynomials and Lie Actions

Bridge between real multivariate polynomials on $\mathbb{H}^n \cong \mathbb{R}^{4n}$ and complex
polynomials in the right complex coordinates $z_A^{A'}$, the space
$\mathcal{H}_d(\mathbb{H}^n)$ of complex harmonic homogeneous polynomials of degree $d$, and the
$\mathrm{Sp}(n)\mathrm{Sp}(1)$ action and infinitesimal Lie algebra derivations on $\mathbb{C}[z]$
(Wang 2010, *J. Geom. Phys.* 60; Wang 2019, *Linear Algebra Appl.* 562;
Ahrens–Cowling–Martini–Müller 2020, *Math. Z.* 294).

## Main declarations

* `PaperLib.Quaternion.quatRealToComplexPoly`,
  `PaperLib.Quaternion.quatPolyEval_quatRealToComplexPoly`,
    `PaperLib.Quaternion.isHomogeneous_quatRealToComplexPoly_iff`,
  `PaperLib.Quaternion.quatPolyEval_injective`,
    `PaperLib.Quaternion.quatPolyCasimirRight_eq_poly`,
  `PaperLib.Quaternion.quatPolyCasimirLeft_eq_poly`,
  `PaperLib.Quaternion.quatPolyLaplacian_quatRealToComplexPoly`,
    `PaperLib.Quaternion.quatPolyNormSq_eq_quatRealToComplexPoly`,
  `PaperLib.Quaternion.quatPolyEval_normSq_sphere`,
  `PaperLib.Quaternion.eq_zero_of_quatPolyEval_sphere_eq_zero`.
* `PaperLib.Quaternion.harmonicQuatPolySubmodule`,
    `PaperLib.Quaternion.instFiniteDimensionalHarmonicQuatPolySubmodule`,
  `PaperLib.Quaternion.quatPolySpAction`,
    `PaperLib.Quaternion.quatPolyEval_quatPolySpAction`,
  `PaperLib.Quaternion.quatPolyLaplacian_quatPolySpAction`,
  `PaperLib.Quaternion.quatPolySpAction_mem_harmonicQuatPolySubmodule`,
  `PaperLib.Quaternion.integral_star_quatPolyEval_quatPolySpAction`,
  `PaperLib.Quaternion.quatPolyCasimirLeft_quatPolySpAction`,
  `PaperLib.Quaternion.quatPolyCasimirRight_quatPolySpAction`.
* `PaperLib.Quaternion.quatPolyLieLeftDerivation`, `PaperLib.Quaternion.quatPolyLieRightDerivation`,
    `PaperLib.Quaternion.isHomogeneous_quatPolyLieLeft`,
  `PaperLib.Quaternion.isHomogeneous_quatPolyLieRight`,
    `PaperLib.Quaternion.quatPolyLaplacian_quatPolyLieLeft`,
  `PaperLib.Quaternion.quatPolyLaplacian_quatPolyLieRight`,
  `PaperLib.Quaternion.quatPolyLieLeft_mem_harmonicQuatPolySubmodule`,
  `PaperLib.Quaternion.quatPolyLieRight_mem_harmonicQuatPolySubmodule`,
  `PaperLib.Quaternion.quatPolyLieLeftDerivation_commutator`,
  `PaperLib.Quaternion.quatPolyLieRightDerivation_commutator`,
  `PaperLib.Quaternion.quatPolyLieLeft_quatPolyLieRight_comm`,
  `PaperLib.Quaternion.quatPolyLieRight_sl2BasisUNeg_sl2BasisU`,
  `PaperLib.Quaternion.integral_quatPolyEval_quatPolyLieLeft_mul_eq_neg`,
  `PaperLib.Quaternion.integral_quatPolyEval_quatPolyLieRight_mul_eq_neg`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric MulOpposite Set
open scoped ContDiff Matrix Quaternion RealInnerProductSpace RightActions

namespace PaperLib.Quaternion

open _root_.Quaternion

private lemma fin2_eq (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma ite_and_zero_poly {n : ℕ} {P Q : Prop} [Decidable P] [Decidable Q]
    (a : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    (if P ∧ Q then a else 0) = if P then (if Q then a else 0) else 0 := by
  split_ifs <;> simp_all

/-! ### 1. Real-to-Complex Polynomial Isomorphism and Evaluation Lifts -/

section RealToComplex

private def quatRealToComplexVar (n : ℕ) :
    Fin 4 × Fin n → MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ
  | (⟨0, _⟩, i) => MvPolynomial.C (1 / 2 : ℂ) *
      (MvPolynomial.X (Sum.inl i, 0) + MvPolynomial.X (Sum.inr i, 1))
  | (⟨1, _⟩, i) => MvPolynomial.C (-Complex.I / 2) *
      (MvPolynomial.X (Sum.inl i, 0) - MvPolynomial.X (Sum.inr i, 1))
  | (⟨2, _⟩, i) => MvPolynomial.C (1 / 2 : ℂ) *
      (MvPolynomial.X (Sum.inr i, 0) - MvPolynomial.X (Sum.inl i, 1))
  | (⟨3, _⟩, i) => MvPolynomial.C (Complex.I / 2) *
      (MvPolynomial.X (Sum.inr i, 0) + MvPolynomial.X (Sum.inl i, 1))

private def quatComplexToRealVar (n : ℕ) :
    (Fin n ⊕ Fin n) × Fin 2 → MvPolynomial (Fin 4 × Fin n) ℂ
  | (Sum.inl i, ⟨0, _⟩) => MvPolynomial.X (0, i) + MvPolynomial.C Complex.I * MvPolynomial.X (1, i)
  | (Sum.inl i, ⟨1, _⟩) => -MvPolynomial.X (2, i) - MvPolynomial.C Complex.I * MvPolynomial.X (3, i)
  | (Sum.inr i, ⟨0, _⟩) => MvPolynomial.X (2, i) - MvPolynomial.C Complex.I * MvPolynomial.X (3, i)
  | (Sum.inr i, ⟨1, _⟩) => MvPolynomial.X (0, i) - MvPolynomial.C Complex.I * MvPolynomial.X (1, i)

private lemma quatRealToComplex_left_inv (n : ℕ) :
    (MvPolynomial.aeval (quatComplexToRealVar n)).comp
      (MvPolynomial.aeval (quatRealToComplexVar n)) =
    AlgHom.id ℂ (MvPolynomial (Fin 4 × Fin n) ℂ) := by
  refine MvPolynomial.algHom_ext fun ⟨k, i⟩ ↦ ?_
  have hC_I2 : MvPolynomial.C (σ := Fin 4 × Fin n) Complex.I * MvPolynomial.C Complex.I = -1 := by
    rw [← MvPolynomial.C_mul, Complex.I_mul_I, map_neg, map_one]
  have hhalf : MvPolynomial.C (σ := Fin 4 × Fin n) (1 / 2 : ℂ) +
      MvPolynomial.C (1 / 2 : ℂ) = 1 := by rw [← map_add]; norm_num
  have hCI : MvPolynomial.C (σ := Fin 4 × Fin n) (-Complex.I / 2) =
      -MvPolynomial.C Complex.I * MvPolynomial.C (1 / 2 : ℂ) := by
    rw [← map_neg, ← map_mul]; congr 1; ring
  have hCI' : MvPolynomial.C (σ := Fin 4 × Fin n) (Complex.I / 2) =
      MvPolynomial.C Complex.I * MvPolynomial.C (1 / 2 : ℂ) := by
    rw [← map_mul]; congr 1; ring
  have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, MvPolynomial.aeval_X]
  rcases h4 with rfl | rfl | rfl | rfl
  · simp only [quatRealToComplexVar, map_mul, map_add, MvPolynomial.aeval_C,
      ← MvPolynomial.C_eq_algebraMap, MvPolynomial.aeval_X, quatComplexToRealVar]
    linear_combination MvPolynomial.X (0, i) * hhalf
  · simp only [quatRealToComplexVar, map_mul, map_sub, MvPolynomial.aeval_C,
      ← MvPolynomial.C_eq_algebraMap, MvPolynomial.aeval_X, quatComplexToRealVar, hCI]
    linear_combination MvPolynomial.X (1, i) * hhalf -
      2 * MvPolynomial.X (1, i) * MvPolynomial.C (1 / 2 : ℂ) * hC_I2
  · simp only [quatRealToComplexVar, map_mul, map_sub, MvPolynomial.aeval_C,
      ← MvPolynomial.C_eq_algebraMap, MvPolynomial.aeval_X, quatComplexToRealVar]
    linear_combination MvPolynomial.X (2, i) * hhalf
  · simp only [quatRealToComplexVar, map_mul, map_add, MvPolynomial.aeval_C,
      ← MvPolynomial.C_eq_algebraMap, MvPolynomial.aeval_X, quatComplexToRealVar, hCI']
    linear_combination MvPolynomial.X (3, i) * hhalf -
      2 * MvPolynomial.X (3, i) * MvPolynomial.C (1 / 2 : ℂ) * hC_I2

private lemma quatRealToComplex_right_inv (n : ℕ) :
    (MvPolynomial.aeval (quatRealToComplexVar n)).comp
      (MvPolynomial.aeval (quatComplexToRealVar n)) =
    AlgHom.id ℂ (MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) := by
  refine MvPolynomial.algHom_ext fun ⟨A, A'⟩ ↦ ?_
  have hC_I2 : MvPolynomial.C (σ := (Fin n ⊕ Fin n) × Fin 2) Complex.I *
      MvPolynomial.C Complex.I = -1 := by
    rw [← MvPolynomial.C_mul, Complex.I_mul_I, map_neg, map_one]
  have hhalf : MvPolynomial.C (σ := (Fin n ⊕ Fin n) × Fin 2) (1 / 2 : ℂ) +
      MvPolynomial.C (1 / 2 : ℂ) = 1 := by rw [← map_add]; norm_num
  have hCI : MvPolynomial.C (σ := (Fin n ⊕ Fin n) × Fin 2) (-Complex.I / 2) =
      -MvPolynomial.C Complex.I * MvPolynomial.C (1 / 2 : ℂ) := by
    rw [← map_neg, ← map_mul]; congr 1; ring
  have hCI' : MvPolynomial.C (σ := (Fin n ⊕ Fin n) × Fin 2) (Complex.I / 2) =
      MvPolynomial.C Complex.I * MvPolynomial.C (1 / 2 : ℂ) := by
    rw [← map_mul]; congr 1; ring
  simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, MvPolynomial.aeval_X]
  rcases A with i | i <;> rcases fin2_eq A' with rfl | rfl
  · simp only [quatComplexToRealVar, map_add, map_mul, MvPolynomial.aeval_C,
      ← MvPolynomial.C_eq_algebraMap, MvPolynomial.aeval_X, quatRealToComplexVar, hCI, Fin.isValue]
    linear_combination -(MvPolynomial.X (Sum.inl i, 0) - MvPolynomial.X (Sum.inr i, 1)) *
        MvPolynomial.C (1 / 2 : ℂ) * hC_I2 + MvPolynomial.X (Sum.inl i, 0) * hhalf
  · simp only [quatComplexToRealVar, map_sub, map_neg, map_mul, MvPolynomial.aeval_C,
      ← MvPolynomial.C_eq_algebraMap, MvPolynomial.aeval_X, quatRealToComplexVar, hCI', Fin.isValue]
    linear_combination -(MvPolynomial.X (Sum.inr i, 0) + MvPolynomial.X (Sum.inl i, 1)) *
        MvPolynomial.C (1 / 2 : ℂ) * hC_I2 + MvPolynomial.X (Sum.inl i, 1) * hhalf
  · simp only [quatComplexToRealVar, map_sub, map_mul, MvPolynomial.aeval_C,
      ← MvPolynomial.C_eq_algebraMap, MvPolynomial.aeval_X, quatRealToComplexVar, hCI', Fin.isValue]
    linear_combination -(MvPolynomial.X (Sum.inr i, 0) + MvPolynomial.X (Sum.inl i, 1)) *
        MvPolynomial.C (1 / 2 : ℂ) * hC_I2 + MvPolynomial.X (Sum.inr i, 0) * hhalf
  · simp only [quatComplexToRealVar, map_sub, map_mul, MvPolynomial.aeval_C,
      ← MvPolynomial.C_eq_algebraMap, MvPolynomial.aeval_X, quatRealToComplexVar, hCI, Fin.isValue]
    linear_combination (MvPolynomial.X (Sum.inl i, 0) - MvPolynomial.X (Sum.inr i, 1)) *
        MvPolynomial.C (1 / 2 : ℂ) * hC_I2 + MvPolynomial.X (Sum.inr i, 1) * hhalf

/-- `ℂ`-algebra isomorphism identifying complexified real polynomials on `ℝ^{4n}` with complex
polynomials in the right complex coordinates $z_A^{A'}$. -/
def quatRealToComplexPoly (n : ℕ) :
    MvPolynomial (Fin 4 × Fin n) ℂ ≃ₐ[ℂ] MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval (quatRealToComplexVar n))
    (MvPolynomial.aeval (quatComplexToRealVar n))
    (quatRealToComplex_right_inv n) (quatRealToComplex_left_inv n)

@[simp] theorem quatRealToComplexPoly_X_zero {n : ℕ} (i : Fin n) :
    quatRealToComplexPoly n (MvPolynomial.X (0, i)) = MvPolynomial.C (1 / 2 : ℂ) *
      (MvPolynomial.X (Sum.inl i, 0) + MvPolynomial.X (Sum.inr i, 1)) := by
  simp [quatRealToComplexPoly, quatRealToComplexVar]

@[simp] theorem quatRealToComplexPoly_X_one {n : ℕ} (i : Fin n) :
    quatRealToComplexPoly n (MvPolynomial.X (1, i)) = MvPolynomial.C (-Complex.I / 2) *
      (MvPolynomial.X (Sum.inl i, 0) - MvPolynomial.X (Sum.inr i, 1)) := by
  simp [quatRealToComplexPoly, quatRealToComplexVar]

@[simp] theorem quatRealToComplexPoly_X_two {n : ℕ} (i : Fin n) :
    quatRealToComplexPoly n (MvPolynomial.X (2, i)) = MvPolynomial.C (1 / 2 : ℂ) *
      (MvPolynomial.X (Sum.inr i, 0) - MvPolynomial.X (Sum.inl i, 1)) := by
  simp [quatRealToComplexPoly, quatRealToComplexVar]

@[simp] theorem quatRealToComplexPoly_X_three {n : ℕ} (i : Fin n) :
    quatRealToComplexPoly n (MvPolynomial.X (3, i)) = MvPolynomial.C (Complex.I / 2) *
      (MvPolynomial.X (Sum.inr i, 0) + MvPolynomial.X (Sum.inl i, 1)) := by
  simp [quatRealToComplexPoly, quatRealToComplexVar]

@[simp] theorem quatRealToComplexPoly_symm_X_inl_zero {n : ℕ} (i : Fin n) :
    (quatRealToComplexPoly n).symm (MvPolynomial.X (Sum.inl i, 0)) =
      MvPolynomial.X (0, i) + MvPolynomial.C Complex.I * MvPolynomial.X (1, i) := by
  simp [quatRealToComplexPoly, quatComplexToRealVar]

@[simp] theorem quatRealToComplexPoly_symm_X_inl_one {n : ℕ} (i : Fin n) :
    (quatRealToComplexPoly n).symm (MvPolynomial.X (Sum.inl i, 1)) =
      -MvPolynomial.X (2, i) - MvPolynomial.C Complex.I * MvPolynomial.X (3, i) := by
  simp [quatRealToComplexPoly, quatComplexToRealVar]

@[simp] theorem quatRealToComplexPoly_symm_X_inr_zero {n : ℕ} (i : Fin n) :
    (quatRealToComplexPoly n).symm (MvPolynomial.X (Sum.inr i, 0)) =
      MvPolynomial.X (2, i) - MvPolynomial.C Complex.I * MvPolynomial.X (3, i) := by
  simp [quatRealToComplexPoly, quatComplexToRealVar]

@[simp] theorem quatRealToComplexPoly_symm_X_inr_one {n : ℕ} (i : Fin n) :
    (quatRealToComplexPoly n).symm (MvPolynomial.X (Sum.inr i, 1)) =
      MvPolynomial.X (0, i) - MvPolynomial.C Complex.I * MvPolynomial.X (1, i) := by
  simp [quatRealToComplexPoly, quatComplexToRealVar]

/-- Evaluation intertwines `quatRealToComplexPoly n` with real Euclidean coordinates on
$\mathbb{H}^n$. -/
theorem quatPolyEval_quatRealToComplexPoly {n : ℕ} (P : MvPolynomial (Fin 4 × Fin n) ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : quatPolyEval (quatRealToComplexPoly n P) q =
      MvPolynomial.aeval (fun p ↦ (vecToRealIsometry n q p : ℂ)) P := by
  rw [quatPolyEval_def]
  change ((MvPolynomial.aeval (quatComplexCoord n q)).comp (quatRealToComplexPoly n).toAlgHom) P = _
  congr 1; refine MvPolynomial.algHom_ext fun ⟨k, i⟩ ↦ ?_
  fin_cases k <;> simp [quatRealToComplexPoly, quatRealToComplexVar, Complex.ext_iff] <;> ring

/-- `quatRealToComplexPoly n` preserves total homogeneous degree. -/
theorem isHomogeneous_quatRealToComplexPoly_iff {n d : ℕ} {P : MvPolynomial (Fin 4 × Fin n) ℂ} :
    (quatRealToComplexPoly n P).IsHomogeneous d ↔ P.IsHomogeneous d := by
  have hx (u : Fin 4 × Fin n) := MvPolynomial.isHomogeneous_X ℂ u
  have h1 : ∀ p : Fin 4 × Fin n, (quatRealToComplexVar n p).IsHomogeneous 1 := fun ⟨k, i⟩ ↦ by
    fin_cases k <;> exact .C_mul (by
      first | exact (MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_X _ _)
            | exact (MvPolynomial.isHomogeneous_X _ _).sub (MvPolynomial.isHomogeneous_X _ _)) _
  have h2 : ∀ v : (Fin n ⊕ Fin n) × Fin 2, (quatComplexToRealVar n v).IsHomogeneous 1 :=
    fun ⟨A, A'⟩ ↦ by
      rcases A with i | i <;> rcases fin2_eq A' with rfl | rfl <;>
        first | exact (hx _).add ((hx _).C_mul _) | exact (hx _).neg.sub ((hx _).C_mul _)
              | exact (hx _).sub ((hx _).C_mul _)
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa [quatRealToComplexPoly] using h.aeval _ h1⟩
  have hb : ((quatRealToComplexPoly n).symm (quatRealToComplexPoly n P)).IsHomogeneous d := by
    simpa [quatRealToComplexPoly] using h.aeval _ h2
  rwa [(quatRealToComplexPoly n).symm_apply_apply] at hb

/-- Injectivity of `quatPolyEval` on `MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ`. -/
theorem quatPolyEval_injective (n : ℕ) : Function.Injective (quatPolyEval (n := n)) := by
  intro P Q hPQ
  let P' := (quatRealToComplexPoly n).symm P; let Q' := (quatRealToComplexPoly n).symm Q
  suffices h : P' = Q' by simpa [P', Q'] using congrArg (quatRealToComplexPoly n) h
  refine MvPolynomial.funext_set (fun _ ↦ Set.range ((↑) : ℝ → ℂ))
    (fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective) fun x hx ↦ ?_
  choose y hy using fun p ↦ hx p trivial
  let q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] := (vecToRealIsometry n).symm (WithLp.toLp 2 y)
  have hq : (fun p ↦ (vecToRealIsometry n q p : ℂ)) = x := funext fun p ↦ by simp [q, hy p]
  have h1 := quatPolyEval_quatRealToComplexPoly P' q
  have h2 := quatPolyEval_quatRealToComplexPoly Q' q
  simp only [P', Q', AlgEquiv.apply_symm_apply, hq, MvPolynomial.aeval_eq_eval] at h1 h2
  rw [← h1, ← h2, hPQ]

@[simp] theorem quatPolyEval_inj {n : ℕ} {P Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ} :
    quatPolyEval P = quatPolyEval Q ↔ P = Q := (quatPolyEval_injective n).eq_iff

@[simp] theorem quatPolyEval_eq_zero_iff {n : ℕ}
    {P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ} : quatPolyEval P = 0 ↔ P = 0 := by
  rw [← show quatPolyEval (0 : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) = 0 from
    funext quatPolyEval_zero, quatPolyEval_inj]

/-- Polynomial-level $\mathrm{Sp}(1)$ Casimir identity in $\mathbb{C}[z]$. -/
theorem quatPolyCasimirRight_eq_poly {n : ℕ} (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyCasimirRight P = 4 * quatPolySympD P +
      (quatPolyEuler 0 (quatPolyEuler 0 P) - quatPolyEuler 0 (quatPolyEuler 1 P) -
       quatPolyEuler 1 (quatPolyEuler 0 P) + quatPolyEuler 1 (quatPolyEuler 1 P)) +
      2 * (quatPolyEuler 0 P + quatPolyEuler 1 P) :=
  quatPolyEval_injective n (funext (quatPolyCasimirRight_eq P))

/-- Polynomial-level $\mathrm{Sp}(n)$ Casimir identity in $\mathbb{C}[z]$. -/
theorem quatPolyCasimirLeft_eq_poly {n : ℕ} (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyCasimirLeft P =
      -(MvPolynomial.C (1 / 2 : ℂ) * quatPolyNormSq n * quatPolyLaplacian P) +
        2 * quatPolySympD P +
        quatPolyEuler 0 (quatPolyEuler 0 P) + quatPolyEuler 1 (quatPolyEuler 1 P) +
        MvPolynomial.C (2 * n : ℂ) * (quatPolyEuler 0 P + quatPolyEuler 1 P) :=
  quatPolyEval_injective n (funext (quatPolyCasimirLeft_eq P))

private noncomputable def partPoly {σ : Type*} (π : ℂ → ℝ) (P : MvPolynomial σ ℂ) :
    MvPolynomial σ ℝ := ∑ s ∈ P.support, MvPolynomial.monomial s (π (P.coeff s))

private lemma coeff_partPoly {σ : Type*} (π : ℂ → ℝ) (h0 : π 0 = 0)
    (P : MvPolynomial σ ℂ) (t : σ →₀ ℕ) : (partPoly π P).coeff t = π (P.coeff t) := by
  classical
  simp only [partPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Finset.sum_ite_eq', MvPolynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> [rw [h, h0]; rfl]

private lemma eq_map_re_add_I_im {σ : Type*} (P : MvPolynomial σ ℂ) :
    P = MvPolynomial.map Complex.ofRealHom (partPoly Complex.re P) +
      MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (partPoly Complex.im P) := by
  ext s; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_map,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, coeff_partPoly _ Complex.zero_re,
    coeff_partPoly _ Complex.zero_im]
  exact (Complex.re_add_im (P.coeff s)).symm.trans (by simp [mul_comm])

private lemma eval_map_ofReal {σ : Type*} (x : σ → ℝ) (Q : MvPolynomial σ ℝ) :
    MvPolynomial.eval (fun i ↦ (x i : ℂ)) (MvPolynomial.map Complex.ofRealHom Q) =
      (MvPolynomial.eval x Q : ℂ) := by
  rw [MvPolynomial.eval_map]
  exact (MvPolynomial.eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) x Q).symm

private lemma eval_ofReal_eq_re_im {σ : Type*} (x : σ → ℝ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval (fun i ↦ (x i : ℂ)) P = (MvPolynomial.eval x (partPoly Complex.re P) : ℂ) +
      (MvPolynomial.eval x (partPoly Complex.im P) : ℂ) * Complex.I := by
  conv_lhs => rw [eq_map_re_add_I_im P]
  simp only [map_add, map_mul, MvPolynomial.eval_C, eval_map_ofReal]; ring

/-- Intertwining of the real polynomial Laplacian and `quatPolyLaplacian` under
`quatRealToComplexPoly`. -/
theorem quatPolyLaplacian_quatRealToComplexPoly {n : ℕ} (P : MvPolynomial (Fin 4 × Fin n) ℂ) :
    quatPolyLaplacian (quatRealToComplexPoly n P) =
      quatRealToComplexPoly n (MvPolynomial.laplacian P) := by
  refine quatPolyEval_injective n (funext fun q ↦ ?_)
  rw [← laplacian_quatPolyEval, quatPolyEval_quatRealToComplexPoly]
  have hC (Q : MvPolynomial (Fin 4 × Fin n) ℝ) :
      ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 4 × Fin n) ↦ MvPolynomial.eval y Q) :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin 4 × Fin n) ℝ).toContinuousLinearMap _).contDiff
  have hEq : quatPolyEval (quatRealToComplexPoly n P) = ((Complex.ofRealCLM ∘ fun y :
      EuclideanSpace ℝ (Fin 4 × Fin n) ↦ MvPolynomial.eval y (partPoly Complex.re P)) +
      ((Complex.I • Complex.ofRealCLM) ∘ fun y : EuclideanSpace ℝ (Fin 4 × Fin n) ↦
        MvPolynomial.eval y (partPoly Complex.im P))) ∘ vecToRealIsometry n := funext fun x ↦ by
    rw [quatPolyEval_quatRealToComplexPoly, MvPolynomial.aeval_eq_eval, eval_ofReal_eq_re_im]
    simp [mul_comm Complex.I]
  rw [hEq, TauCeti.laplacian_comp_linearIsometryEquiv_right (vecToRealIsometry n),
    Function.comp_apply, ContDiffAt.laplacian_add (Complex.ofRealCLM.contDiff.comp
      (hC _)).contDiffAt ((Complex.I • Complex.ofRealCLM).contDiff.comp (hC _)).contDiffAt,
    (hC _).contDiffAt.laplacian_CLM_comp_left, (hC _).contDiffAt.laplacian_CLM_comp_left]
  simp only [Function.comp_apply, smul_apply, Complex.ofRealCLM_apply,
    MvPolynomial.laplacian_eval_euclidean]
  have hL (Q : MvPolynomial (Fin 4 × Fin n) ℝ) : MvPolynomial.laplacian
      (MvPolynomial.map Complex.ofRealHom Q) = MvPolynomial.map Complex.ofRealHom Q.laplacian := by
    simp [MvPolynomial.laplacian_apply, MvPolynomial.pderiv_map]
  conv_rhs => rw [eq_map_re_add_I_im P]
  rw [map_add, ← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul, hL, hL,
    map_add, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
    MvPolynomial.aeval_eq_eval, eval_map_ofReal, eval_map_ofReal]
  simp [smul_eq_mul, mul_comm Complex.I]

/-- Under `quatRealToComplexPoly n`, `quatPolyNormSq n` corresponds to `MvPolynomial.normSq`. -/
theorem quatPolyNormSq_eq_quatRealToComplexPoly (n : ℕ) :
    quatPolyNormSq n = quatRealToComplexPoly n (MvPolynomial.normSq (Fin 4 × Fin n) ℂ) := by
  refine quatPolyEval_injective n (funext fun q ↦ ?_)
  rw [quatPolyEval_quatPolyNormSq, quatPolyEval_quatRealToComplexPoly, MvPolynomial.normSq_def,
    map_sum]
  simp only [map_pow, MvPolynomial.aeval_X, ← Complex.ofReal_pow, ← Complex.ofReal_sum]
  congr 1; rw [← EuclideanSpace.real_norm_sq_eq, (vecToRealIsometry n).norm_map]

/-- On the quaternionic unit sphere, `quatPolyNormSq n` evaluates to `1`. -/
theorem quatPolyEval_normSq_sphere {n : ℕ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hq : q ∈ Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    quatPolyEval (quatPolyNormSq n) q = 1 := by
  rw [quatPolyEval_quatPolyNormSq, mem_sphere_zero_iff_norm.mp hq, one_pow]; simp

/-- Injectivity of unit-sphere evaluation for homogeneous polynomials in `ℂ[z]` (`n ≥ 1`). -/
theorem eq_zero_of_quatPolyEval_sphere_eq_zero {n d : ℕ} [NeZero n]
    {P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ} (hP : P.IsHomogeneous d)
    (h : ∀ q ∈ Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1, quatPolyEval P q = 0) :
    P = 0 := by
  have : Nonempty (Fin 4 × Fin n) := ⟨(0, ⟨0, NeZero.pos n⟩)⟩
  set Q := (quatRealToComplexPoly n).symm P
  have hQ : Q.IsHomogeneous d := isHomogeneous_quatRealToComplexPoly_iff.mp (by simpa [Q] using hP)
  have hhom (π : ℂ → ℝ) (h0 : π 0 = 0) : (partPoly π Q).IsHomogeneous d := fun s hs ↦
    hQ fun hs0 ↦ hs (by rw [coeff_partPoly _ h0, hs0, h0])
  have hsph (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4 × Fin n)) 1) :
      (MvPolynomial.sphereEval (partPoly Complex.re Q) u : ℂ) +
        (MvPolynomial.sphereEval (partPoly Complex.im Q) u : ℂ) * Complex.I = 0 := by
    let q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] := (vecToRealIsometry n).symm u.1
    have h1 := quatPolyEval_quatRealToComplexPoly Q q
    rw [show quatPolyEval (quatRealToComplexPoly n Q) q = 0 from by
        simpa [Q] using h q (mem_sphere_zero_iff_norm.mpr <| by
          rw [(vecToRealIsometry n).symm.norm_map]; exact mem_sphere_zero_iff_norm.mp u.2),
      show (fun p ↦ (vecToRealIsometry n q p : ℂ)) = fun p ↦ (u.1 p : ℂ) from
        funext fun p ↦ by simp [q], MvPolynomial.aeval_eq_eval, eval_ofReal_eq_re_im] at h1
    simpa [MvPolynomial.sphereEval_apply] using h1.symm
  have hre0 := (hhom _ Complex.zero_re).eq_zero_of_sphereEval_eq_zero
    (by ext u; simpa using congrArg Complex.re (hsph u))
  have him0 := (hhom _ Complex.zero_im).eq_zero_of_sphereEval_eq_zero
    (by ext u; simpa using congrArg Complex.im (hsph u))
  apply (quatRealToComplexPoly n).symm.injective
  rw [show (quatRealToComplexPoly n).symm P = Q from rfl, eq_map_re_add_I_im Q, hre0, him0]; simp

end RealToComplex

/-! ### 2. Complex Harmonic Polynomials, `Sp(n)Sp(1)` Action, and Lie Algebra Derivations -/

section HarmonicAndActions

/-- Space $\mathcal{H}_d(\mathbb{H}^n)$ of complex harmonic homogeneous polynomials of degree $d$
in the right complex coordinates $z_A^{A'}$. -/
def harmonicQuatPolySubmodule (n d : ℕ) :
    Submodule ℂ (MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) where
  carrier := {P | P.IsHomogeneous d ∧ quatPolyLaplacian P = 0}
  add_mem' {P Q} hP hQ := ⟨hP.1.add hQ.1, by
    have : quatPolyLaplacian (P + Q) = quatPolyLaplacian P + quatPolyLaplacian Q := by
      simp [quatPolyLaplacian_def, map_add, mul_add, Finset.sum_add_distrib]
    rw [this, hP.2, hQ.2, add_zero]⟩
  zero_mem' := ⟨MvPolynomial.isHomogeneous_zero _ _ d, by simp [quatPolyLaplacian_def]⟩
  smul_mem' c P hP := ⟨by simpa [MvPolynomial.smul_eq_C_mul] using
      (MvPolynomial.isHomogeneous_C _ c).mul hP.1, by
    have hsm : quatPolyLaplacian (c • P) = c • quatPolyLaplacian P := by
      simp only [MvPolynomial.smul_eq_C_mul, quatPolyLaplacian_def, quatPolyWirtinger_def,
        MvPolynomial.pderiv_C_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsm, hP.2, smul_zero]⟩

theorem harmonicQuatPolySubmodule_def (n d : ℕ) :
    (harmonicQuatPolySubmodule n d : Set (MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ)) =
      {P | P.IsHomogeneous d ∧ quatPolyLaplacian P = 0} := (rfl)

@[simp] theorem mem_harmonicQuatPolySubmodule_iff {n d : ℕ}
    {P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ} :
    P ∈ harmonicQuatPolySubmodule n d ↔ P.IsHomogeneous d ∧ quatPolyLaplacian P = 0 := Iff.rfl

/-- Finite-dimensionality of $\mathcal{H}_d(\mathbb{H}^n)$. -/
instance instFiniteDimensionalHarmonicQuatPolySubmodule (n d : ℕ) :
    FiniteDimensional ℂ (harmonicQuatPolySubmodule n d) :=
  Submodule.finiteDimensional_of_le (show harmonicQuatPolySubmodule n d ≤
    MvPolynomial.homogeneousSubmodule ((Fin n ⊕ Fin n) × Fin 2) ℂ d from fun _ hP ↦ hP.1)

private def quatPolySpActionHom {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (p : unitary ℍ[ℝ]) :
    MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ →ₐ[ℂ] MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ :=
  MvPolynomial.aeval fun v ↦ ∑ B, ∑ B',
    MvPolynomial.C (quatMatrixToComplex (U⁻¹).1 v.1 B * quatToComplexMatrix p.1 B' v.2) *
      MvPolynomial.X (B, B')

private lemma quatPolyEval_quatPolySpActionHom {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatPolyEval (quatPolySpActionHom U p P) q = quatPolyEval P (quatSpAction U⁻¹ p⁻¹ q) := by
  rw [quatPolyEval_def, quatPolyEval_def]
  change ((MvPolynomial.aeval (quatComplexCoord n q)).comp (quatPolySpActionHom U p)) P = _
  congr 1; refine MvPolynomial.algHom_ext fun ⟨A, A'⟩ ↦ ?_
  have hp : star (p⁻¹).1 = p.1 := by
    have hinv : p⁻¹ = star p := rfl; rw [hinv, Unitary.coe_star, star_star]
  simp only [AlgHom.comp_apply, quatPolySpActionHom, MvPolynomial.aeval_X, map_sum, map_mul,
    MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
    quatComplexCoord_quatSpAction, hp]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left regular `Sp(n)Sp(1)` action on $\mathbb{C}[z]$ satisfying
`quatPolyEval (quatPolySpAction U p P) q = quatPolyEval P (quatSpAction U⁻¹ p⁻¹ q)`. -/
def quatPolySpAction {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ]) :
    MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ :=
  AlgEquiv.ofAlgHom (quatPolySpActionHom U p) (quatPolySpActionHom U⁻¹ p⁻¹)
    (by ext1 P; exact quatPolyEval_injective n (funext fun q ↦ by
      simp [quatPolyEval_quatPolySpActionHom, quatSpAction_mul]))
    (by ext1 P; exact quatPolyEval_injective n (funext fun q ↦ by
      simp [quatPolyEval_quatPolySpActionHom, quatSpAction_mul]))

@[simp] theorem quatPolySpAction_X {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (p : unitary ℍ[ℝ]) (A : Fin n ⊕ Fin n) (A' : Fin 2) :
    quatPolySpAction U p (MvPolynomial.X (A, A')) = ∑ B : Fin n ⊕ Fin n, ∑ B' : Fin 2,
      MvPolynomial.C (quatMatrixToComplex (U⁻¹).1 A B * quatToComplexMatrix p.1 B' A') *
        MvPolynomial.X (B, B') := by simp [quatPolySpAction, quatPolySpActionHom]

@[simp] theorem quatPolyEval_quatPolySpAction {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatPolyEval (quatPolySpAction U p P) q = quatPolyEval P (quatSpAction U⁻¹ p⁻¹ q) :=
  quatPolyEval_quatPolySpActionHom U p P q

@[simp] theorem quatPolySpAction_one {n : ℕ} (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolySpAction (1 : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (1 : unitary ℍ[ℝ]) P = P :=
  quatPolyEval_injective n (funext fun q ↦ by simp)

@[simp] theorem quatPolySpAction_mul {n : ℕ}
    (U₁ U₂ : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p₁ p₂ : unitary ℍ[ℝ])
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) : quatPolySpAction (U₁ * U₂) (p₁ * p₂) P =
      quatPolySpAction U₁ p₁ (quatPolySpAction U₂ p₂ P) :=
  quatPolyEval_injective n (funext fun q ↦ by simp [mul_inv_rev, quatSpAction_mul])

@[simp] theorem quatPolySpAction_symm {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (p : unitary ℍ[ℝ]) (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    (quatPolySpAction U p).symm P = quatPolySpAction U⁻¹ p⁻¹ P := (rfl)

/-- `quatPolySpAction U p` preserves total homogeneous degree. -/
@[simp] theorem isHomogeneous_quatPolySpAction_iff {n d : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
    {P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ} :
    (quatPolySpAction U p P).IsHomogeneous d ↔ P.IsHomogeneous d := by
  have hfwd (W : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (r : unitary ℍ[ℝ])
      {Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ} (hQ : Q.IsHomogeneous d) :
      (quatPolySpAction W r Q).IsHomogeneous d := by
    change (quatPolySpActionHom W r Q).IsHomogeneous d; dsimp only [quatPolySpActionHom]
    simpa only [one_mul] using MvPolynomial.IsHomogeneous.aeval hQ _ fun v ↦
      MvPolynomial.IsHomogeneous.sum _ _ _ fun B _ ↦ MvPolynomial.IsHomogeneous.sum _ _ _ fun B' _ ↦
        .C_mul (MvPolynomial.isHomogeneous_X _ _) _
  refine ⟨fun h ↦ ?_, hfwd U p⟩
  have hb : ((quatPolySpAction U p).symm (quatPolySpAction U p P)).IsHomogeneous d := by
    rw [quatPolySpAction_symm]; exact hfwd U⁻¹ p⁻¹ h
  rwa [(quatPolySpAction U p).symm_apply_apply] at hb

/-- `quatPolySpAction U p` commutes with `quatPolyLaplacian`. -/
@[simp] theorem quatPolyLaplacian_quatPolySpAction {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLaplacian (quatPolySpAction U p P) = quatPolySpAction U p (quatPolyLaplacian P) := by
  refine quatPolyEval_injective n (funext fun q ↦ ?_)
  have heq : quatPolyEval (quatPolySpAction U p P) =
      quatPolyEval P ∘ quatSpLinearIsometryEquiv U⁻¹ p⁻¹ := funext fun x ↦ by simp
  rw [← laplacian_quatPolyEval, heq,
    TauCeti.laplacian_comp_linearIsometryEquiv_right (quatSpLinearIsometryEquiv U⁻¹ p⁻¹),
    Function.comp_apply, quatSpLinearIsometryEquiv_apply, laplacian_quatPolyEval,
    quatPolyEval_quatPolySpAction]

/-- `quatPolySpAction U p` preserves $\mathcal{H}_d(\mathbb{H}^n)$. -/
theorem quatPolySpAction_mem_harmonicQuatPolySubmodule {n d : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
    {P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ} (hP : P ∈ harmonicQuatPolySubmodule n d) :
    quatPolySpAction U p P ∈ harmonicQuatPolySubmodule n d :=
  ⟨(isHomogeneous_quatPolySpAction_iff U p).mpr hP.1,
    by rw [quatPolyLaplacian_quatPolySpAction, hP.2, map_zero]⟩

/-- $L^2(S^{4n-1})$ invariance of the `Sp(n)Sp(1)` action on polynomials. -/
theorem integral_star_quatPolyEval_quatPolySpAction {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
    (P Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      star (quatPolyEval (quatPolySpAction U p P) η.1) *
        quatPolyEval (quatPolySpAction U p Q) η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) =
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      star (quatPolyEval P η.1) * quatPolyEval Q η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) := by
  let φ := Subtype.map (quatSpAction U⁻¹ p⁻¹) (mapsTo_sphere_quatSpAction U⁻¹ p⁻¹)
  have hφm : Measurable φ := (Continuous.measurable <| by
    simpa only [← funext (quatSpLinearIsometryEquiv_apply U⁻¹ p⁻¹)] using
      (quatSpLinearIsometryEquiv U⁻¹ p⁻¹).continuous).subtype_map _
  have hint : Continuous fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
      star (quatPolyEval P η.1) * quatPolyEval Q η.1 :=
    (((contDiff_quatPolyEval (k := 1) P).continuous.comp continuous_subtype_val).star).mul
      ((contDiff_quatPolyEval (k := 1) Q).continuous.comp continuous_subtype_val)
  have hmap := integral_map
    (μ := TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]))
    hφm.aemeasurable hint.aestronglyMeasurable
  rw [map_uniformSphereMeasure_quatSpAction] at hmap
  simpa only [φ, Subtype.map, quatPolyEval_quatPolySpAction, inv_inv] using hmap.symm

/-- `quatPolySpAction U p` commutes with the $\mathrm{Sp}(n)$ Casimir operator. -/
theorem quatPolyCasimirLeft_quatPolySpAction {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyCasimirLeft (quatPolySpAction U p P) = quatPolySpAction U p (quatPolyCasimirLeft P) :=
  quatPolyEval_injective n (funext fun q ↦ by
    have heq : quatPolyEval (quatPolySpAction U p P) = quatPolyEval P ∘ quatSpAction U⁻¹ p⁻¹ :=
      funext (quatPolyEval_quatPolySpAction U p P)
    rw [← quatCasimirLeft_quatPolyEval, heq,
      quatCasimirLeft_comp_quatSpAction U⁻¹ p⁻¹ (contDiff_quatPolyEval (k := 2) P).contDiffAt,
      quatCasimirLeft_quatPolyEval, quatPolyEval_quatPolySpAction])

/-- `quatPolySpAction U p` commutes with the $\mathrm{Sp}(1)$ Casimir operator. -/
theorem quatPolyCasimirRight_quatPolySpAction {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyCasimirRight (quatPolySpAction U p P) = quatPolySpAction U p (quatPolyCasimirRight P) :=
  quatPolyEval_injective n (funext fun q ↦ by
    have heq : quatPolyEval (quatPolySpAction U p P) = quatPolyEval P ∘ quatSpAction U⁻¹ p⁻¹ :=
      funext (quatPolyEval_quatPolySpAction U p P)
    rw [← quatCasimirRight_quatPolyEval, heq,
      quatCasimirRight_comp_quatSpAction U⁻¹ p⁻¹ (contDiff_quatPolyEval (k := 2) P).contDiffAt,
      quatCasimirRight_quatPolyEval, quatPolyEval_quatPolySpAction])

/-- Left Lie algebra vector field $\pi_{\mathrm{poly}}(M)$ bundled as a `ℂ`-derivation. -/
def quatPolyLieLeftDerivation {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    Derivation ℂ (MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ)
      (MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :=
  ∑ A, ∑ B, ∑ A', (MvPolynomial.C (star (M B A)) * MvPolynomial.X (B, A')) • quatPolyWirtinger A A'

@[simp] theorem quatPolyLieLeftDerivation_apply {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieLeftDerivation M P = quatPolyLieLeft M P := by
  simp [quatPolyLieLeftDerivation, quatPolyLieLeft_def, smul_eq_mul]

/-- Right Lie algebra vector field $\pi_{\mathrm{poly}}(N)$ bundled as a `ℂ`-derivation. -/
def quatPolyLieRightDerivation {n : ℕ} (N : Matrix (Fin 2) (Fin 2) ℂ) :
    Derivation ℂ (MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ)
      (MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :=
  ∑ A, ∑ A', ∑ B', (MvPolynomial.X (A, B') * MvPolynomial.C (N B' A')) • quatPolyWirtinger A A'

@[simp] theorem quatPolyLieRightDerivation_apply {n : ℕ} (N : Matrix (Fin 2) (Fin 2) ℂ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieRightDerivation N P = quatPolyLieRight N P := by
  simp [quatPolyLieRightDerivation, quatPolyLieRight_def, smul_eq_mul]

@[simp] theorem quatPolyLieLeft_zero_left {n : ℕ} (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieLeft (n := n) 0 P = 0 := by simp [quatPolyLieLeft_def]

@[simp] theorem quatPolyLieRight_zero_left {n : ℕ} (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieRight (n := n) 0 P = 0 := by simp [quatPolyLieRight_def]

theorem quatPolyLieLeft_add_left {n : ℕ} (M₁ M₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieLeft (M₁ + M₂) P = quatPolyLieLeft M₁ P + quatPolyLieLeft M₂ P :=
  quatPolyEval_injective n (funext fun _ ↦ by
    simp [← quatLieActionLeft_quatPolyEval, quatLieActionLeft_add_left])

theorem quatPolyLieLeft_smul_left {n : ℕ} (c : ℂ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieLeft (c • M) P = star c • quatPolyLieLeft M P :=
  quatPolyEval_injective n (funext fun _ ↦ by
    simp [← quatLieActionLeft_quatPolyEval, quatLieActionLeft_smul_left])

theorem quatPolyLieRight_add_left {n : ℕ} (N₁ N₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieRight (N₁ + N₂) P = quatPolyLieRight N₁ P + quatPolyLieRight N₂ P :=
  quatPolyEval_injective n (funext fun _ ↦ by
    simp [← quatLieActionRight_quatPolyEval, quatLieActionRight_add_left])

theorem quatPolyLieRight_smul_left {n : ℕ} (c : ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieRight (c • N) P = c • quatPolyLieRight N P :=
  quatPolyEval_injective n (funext fun _ ↦ by
    simp [← quatLieActionRight_quatPolyEval, quatLieActionRight_smul_left])

private lemma isHomogeneous_X_mul_quatPolyWirtinger {n d : ℕ}
    {P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ} (hP : P.IsHomogeneous d)
    (B A : Fin n ⊕ Fin n) (B' A' : Fin 2) :
    (MvPolynomial.X (B, B') * quatPolyWirtinger A A' P).IsHomogeneous d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hP
    rw [hP, quatPolyWirtinger_C, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ 0
  · rw [quatPolyWirtinger_def]
    simpa [Nat.add_sub_of_le hd] using (MvPolynomial.isHomogeneous_X ℂ (B, B')).mul hP.pderiv

/-- `quatPolyLieLeft M` preserves total homogeneous degree. -/
theorem isHomogeneous_quatPolyLieLeft {n d : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    {P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ} (hP : P.IsHomogeneous d) :
    (quatPolyLieLeft M P).IsHomogeneous d := by
  rw [quatPolyLieLeft_def]
  exact .sum _ _ _ fun _ _ ↦ .sum _ _ _ fun _ _ ↦ .sum _ _ _ fun _ _ ↦ by
    rw [mul_assoc]; exact .C_mul (isHomogeneous_X_mul_quatPolyWirtinger hP _ _ _ _) _

/-- `quatPolyLieRight N` preserves total homogeneous degree. -/
theorem isHomogeneous_quatPolyLieRight {n d : ℕ} (N : Matrix (Fin 2) (Fin 2) ℂ)
    {P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ} (hP : P.IsHomogeneous d) :
    (quatPolyLieRight N P).IsHomogeneous d := by
  rw [quatPolyLieRight_def]
  exact .sum _ _ _ fun _ _ ↦ .sum _ _ _ fun _ _ ↦ .sum _ _ _ fun _ _ ↦ by
    rw [mul_comm (MvPolynomial.X _) _, mul_assoc]
    exact .C_mul (isHomogeneous_X_mul_quatPolyWirtinger hP _ _ _ _) _

private lemma quatPolyWirtinger_X_mul {n : ℕ} (A B : Fin n ⊕ Fin n) (A' B' : Fin 2)
    (Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyWirtinger A A' (MvPolynomial.X (B, B') * Q) =
      (if A = B ∧ A' = B' then Q else 0) + MvPolynomial.X (B, B') * quatPolyWirtinger A A' Q := by
  rw [quatPolyWirtinger_mul, quatPolyWirtinger_X]; split_ifs <;> simp

private lemma quatPolyWirtinger_quatPolyLieLeft {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (A : Fin n ⊕ Fin n) (A' : Fin 2)
    (Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyWirtinger A A' (quatPolyLieLeft M Q) =
      ∑ C : Fin n ⊕ Fin n, MvPolynomial.C (star (M A C)) * quatPolyWirtinger C A' Q +
        quatPolyLieLeft M (quatPolyWirtinger A A' Q) := by
  simp only [quatPolyLieLeft_def, map_sum, mul_assoc, quatPolyWirtinger_def,
    MvPolynomial.pderiv_C_mul]
  simp_rw [← quatPolyWirtinger_def, quatPolyWirtinger_X_mul, mul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by simp [ite_and_zero_poly])
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [quatPolyWirtinger_comm A _ A' _ Q])

private lemma quatPolyWirtinger_quatPolyLieRight {n : ℕ} (N : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Fin n ⊕ Fin n) (A' : Fin 2) (Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyWirtinger A A' (quatPolyLieRight N Q) =
      ∑ C' : Fin 2, MvPolynomial.C (N A' C') * quatPolyWirtinger A C' Q +
        quatPolyLieRight N (quatPolyWirtinger A A' Q) := by
  simp only [quatPolyLieRight_def, map_sum, mul_comm (MvPolynomial.X _) (MvPolynomial.C _),
    mul_assoc, quatPolyWirtinger_def, MvPolynomial.pderiv_C_mul]
  simp_rw [← quatPolyWirtinger_def, quatPolyWirtinger_X_mul, mul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·)
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ by simp [ite_and_zero_poly]))
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [quatPolyWirtinger_comm A _ A' _ Q, mul_comm])

private lemma quatPolyLieLeft_C_mul {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (c : ℂ) (Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieLeft M (MvPolynomial.C c * Q) = MvPolynomial.C c * quatPolyLieLeft M Q := by
  rw [← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
    ← quatPolyLieLeftDerivation_apply, Derivation.map_smul, quatPolyLieLeftDerivation_apply]

private lemma quatPolyLieRight_C_mul {n : ℕ} (N : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ)
    (Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieRight N (MvPolynomial.C c * Q) = MvPolynomial.C c * quatPolyLieRight N Q := by
  rw [← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
    ← quatPolyLieRightDerivation_apply, Derivation.map_smul, quatPolyLieRightDerivation_apply]

/-- For $M \in \mathfrak{sp}(2n, \mathbb{C})$, $\pi_{\mathrm{poly}}(M)$ commutes with
`quatPolyLaplacian`. -/
theorem quatPolyLaplacian_quatPolyLieLeft {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hM : M ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLaplacian (quatPolyLieLeft M P) = quatPolyLieLeft M (quatPolyLaplacian P) := by
  have hJK : quatSympJ (Fin n) * M.map star + (M.map star)ᵀ * quatSympJ (Fin n) = 0 := by
    have h := congrArg ((starRingEnd ℂ).mapMatrix) ((LieAlgebra.Symplectic.mem_sp M).mp hM)
    have hJ : (Matrix.J (Fin n) ℂ).map star = Matrix.J (Fin n) ℂ := by
      ext (x | x) (y | y) <;> simp [Matrix.J, Matrix.one_apply]
    simp only [map_mul, map_neg, RingHom.mapMatrix_apply,
      show (starRingEnd ℂ : ℂ → ℂ) = star from rfl, Matrix.transpose_map, hJ] at h
    rw [quatSympJ_eq_neg_J, Matrix.neg_mul, Matrix.mul_neg, ← neg_add, neg_eq_zero, add_comm,
      add_eq_zero_iff_eq_neg.mpr h]
  rw [quatPolyLaplacian_def, quatPolyLaplacian_def,
    show (4 : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) = MvPolynomial.C 4 from
      (map_ofNat MvPolynomial.C 4).symm, quatPolyLieLeft_C_mul]
  congr 1
  have hsum (A B) : quatPolyWirtinger A 0 (quatPolyWirtinger B 1 (quatPolyLieLeft M P)) =
      ∑ C, MvPolynomial.C (star (M B C)) * quatPolyWirtinger A 0 (quatPolyWirtinger C 1 P) +
      ∑ C, MvPolynomial.C (star (M A C)) * quatPolyWirtinger C 0 (quatPolyWirtinger B 1 P) +
      quatPolyLieLeft M (quatPolyWirtinger A 0 (quatPolyWirtinger B 1 P)) := by
    rw [quatPolyWirtinger_quatPolyLieLeft, map_add, map_sum, quatPolyWirtinger_quatPolyLieLeft]
    simp_rw [quatPolyWirtinger_def, MvPolynomial.pderiv_C_mul, ← quatPolyWirtinger_def]; ring
  simp_rw [hsum, mul_add, Finset.sum_add_distrib, ← quatPolyLieLeftDerivation_apply, map_sum,
    quatPolyLieLeftDerivation_apply, quatPolyLieLeft_C_mul]
  have h1 : (∑ A, ∑ B, MvPolynomial.C (quatSympJ (Fin n) A B) *
        ∑ C, MvPolynomial.C (star (M B C)) * quatPolyWirtinger A 0 (quatPolyWirtinger C 1 P)) =
      ∑ A, ∑ C, MvPolynomial.C ((quatSympJ (Fin n) * M.map star) A C) *
        quatPolyWirtinger A 0 (quatPolyWirtinger C 1 P) := by
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp_rw [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Matrix.map_apply]
  have h2 : (∑ A, ∑ B, MvPolynomial.C (quatSympJ (Fin n) A B) *
        ∑ C, MvPolynomial.C (star (M A C)) * quatPolyWirtinger C 0 (quatPolyWirtinger B 1 P)) =
      ∑ C, ∑ B, MvPolynomial.C (((M.map star)ᵀ * quatSympJ (Fin n)) C B) *
        quatPolyWirtinger C 0 (quatPolyWirtinger B 1 P) := by
    simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm (f := fun _ _ ↦ ∑ _, _)]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_))
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, map_sum, map_mul,
      Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; convert zero_add _ using 2
  rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun A _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun B _ ↦ ?_
  rw [← add_mul, ← map_add, show (quatSympJ (Fin n) * M.map star) A B +
    ((M.map star)ᵀ * quatSympJ (Fin n)) A B = 0 from congrFun (congrFun hJK A) B, map_zero,
    zero_mul]

/-- For $N \in \mathfrak{sl}(2, \mathbb{C})$, $\pi_{\mathrm{poly}}(N)$ commutes with
`quatPolyLaplacian`. -/
theorem quatPolyLaplacian_quatPolyLieRight {n : ℕ} {N : Matrix (Fin 2) (Fin 2) ℂ}
    (hN : N ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLaplacian (quatPolyLieRight N P) = quatPolyLieRight N (quatPolyLaplacian P) := by
  have htr : N 0 0 + N 1 1 = 0 := by
    change Matrix.trace N = 0 at hN; simpa [Matrix.trace, Fin.sum_univ_two] using hN
  have hskew (C' : Fin 2) : ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, MvPolynomial.C
      (quatSympJ (Fin n) A B) * quatPolyWirtinger A C' (quatPolyWirtinger B C' P) = 0 := by
    have hneg : ∑ A, ∑ B, MvPolynomial.C (quatSympJ (Fin n) A B) *
          quatPolyWirtinger A C' (quatPolyWirtinger B C' P) =
        -∑ A, ∑ B, MvPolynomial.C (quatSympJ (Fin n) A B) *
          quatPolyWirtinger A C' (quatPolyWirtinger B C' P) := by
      conv_lhs => rw [Finset.sum_comm]
      simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun A _ ↦ ?_
      have hJ : quatSympJ (Fin n) A B = -quatSympJ (Fin n) B A := by
        rw [← Matrix.transpose_apply (M := quatSympJ (Fin n)), quatSympJ_transpose,
          Matrix.neg_apply]
      rw [hJ, map_neg, quatPolyWirtinger_comm A B C' C' P]; ring
    exact (mul_eq_zero.mp (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hneg :
      (2 : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) * _ = 0)).resolve_left two_ne_zero
  rw [quatPolyLaplacian_def, quatPolyLaplacian_def,
    show (4 : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) = MvPolynomial.C 4 from
      (map_ofNat MvPolynomial.C 4).symm, quatPolyLieRight_C_mul]
  congr 1
  have hsum (A B) : quatPolyWirtinger A 0 (quatPolyWirtinger B 1 (quatPolyLieRight N P)) =
      MvPolynomial.C (N 1 0) * quatPolyWirtinger A 0 (quatPolyWirtinger B 0 P) +
      MvPolynomial.C (N 0 1) * quatPolyWirtinger A 1 (quatPolyWirtinger B 1 P) +
      quatPolyLieRight N (quatPolyWirtinger A 0 (quatPolyWirtinger B 1 P)) := by
    rw [quatPolyWirtinger_quatPolyLieRight, map_add, map_sum, quatPolyWirtinger_quatPolyLieRight]
    simp_rw [quatPolyWirtinger_def, MvPolynomial.pderiv_C_mul, ← quatPolyWirtinger_def,
      Fin.sum_univ_two]
    have htrC : MvPolynomial.C (N 0 0) + MvPolynomial.C (N 1 1) =
        (0 : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) := by rw [← map_add, htr, map_zero]
    linear_combination quatPolyWirtinger A 0 (quatPolyWirtinger B 1 P) * htrC
  simp_rw [hsum, mul_add, Finset.sum_add_distrib, ← quatPolyLieRightDerivation_apply, map_sum,
    quatPolyLieRightDerivation_apply, quatPolyLieRight_C_mul]
  have hz (c : ℂ) (C' : Fin 2) : ∑ A, ∑ B, MvPolynomial.C (quatSympJ (Fin n) A B) *
      (MvPolynomial.C c * quatPolyWirtinger A C' (quatPolyWirtinger B C' P)) = 0 := by
    rw [← mul_zero (MvPolynomial.C c), ← hskew C', Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hz _ 0, hz _ 1, zero_add, zero_add]

/-- For $M \in \mathfrak{sp}(2n, \mathbb{C})$, $\pi_{\mathrm{poly}}(M)$ preserves
$\mathcal{H}_d(\mathbb{H}^n)$. -/
theorem quatPolyLieLeft_mem_harmonicQuatPolySubmodule {n d : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hM : M ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ)
    {P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ} (hP : P ∈ harmonicQuatPolySubmodule n d) :
    quatPolyLieLeft M P ∈ harmonicQuatPolySubmodule n d :=
  ⟨isHomogeneous_quatPolyLieLeft M hP.1,
    by rw [quatPolyLaplacian_quatPolyLieLeft hM, hP.2, quatPolyLieLeft_def]; simp⟩

/-- For $N \in \mathfrak{sl}(2, \mathbb{C})$, $\pi_{\mathrm{poly}}(N)$ preserves
$\mathcal{H}_d(\mathbb{H}^n)$. -/
theorem quatPolyLieRight_mem_harmonicQuatPolySubmodule {n d : ℕ}
    {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
    {P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ} (hP : P ∈ harmonicQuatPolySubmodule n d) :
    quatPolyLieRight N P ∈ harmonicQuatPolySubmodule n d :=
  ⟨isHomogeneous_quatPolyLieRight N hP.1,
    by rw [quatPolyLaplacian_quatPolyLieRight hN, hP.2, quatPolyLieRight_def]; simp⟩

private lemma quatPolyLieLeft_X {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (D : Fin n ⊕ Fin n) (D' : Fin 2) : quatPolyLieLeft M (MvPolynomial.X (D, D')) =
      ∑ B : Fin n ⊕ Fin n, MvPolynomial.C (star (M B D)) * MvPolynomial.X (B, D') := by
  simp only [quatPolyLieLeft_def, quatPolyWirtinger_X, mul_ite, mul_one, mul_zero,
    ite_and_zero_poly]
  rw [Finset.sum_eq_single D (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ D) h)]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_eq_single D' (fun _ _ h ↦ by simp [h])
    (fun h ↦ absurd (Finset.mem_univ D') h)).trans (by simp)

private lemma quatPolyLieRight_X {n : ℕ} (N : Matrix (Fin 2) (Fin 2) ℂ)
    (D : Fin n ⊕ Fin n) (D' : Fin 2) : quatPolyLieRight (n := n) N (MvPolynomial.X (D, D')) =
      ∑ B' : Fin 2, MvPolynomial.X (D, B') * MvPolynomial.C (N B' D') := by
  simp only [quatPolyLieRight_def, quatPolyWirtinger_X, mul_ite, mul_one, mul_zero,
    ite_and_zero_poly]
  rw [Finset.sum_eq_single D (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ D) h),
    Finset.sum_eq_single D' (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ D') h)]
  simp

/-- Lie bracket commutator of two left polynomial Lie derivations. -/
theorem quatPolyLieLeftDerivation_commutator {n : ℕ}
    (M₁ M₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    ⁅quatPolyLieLeftDerivation M₁, quatPolyLieLeftDerivation M₂⁆ =
      quatPolyLieLeftDerivation (M₁ * M₂ - M₂ * M₁) := by
  refine MvPolynomial.derivation_ext fun ⟨C, C'⟩ ↦ ?_
  have hcomp (A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
      quatPolyLieLeft A (quatPolyLieLeft B (MvPolynomial.X (C, C'))) =
        quatPolyLieLeft (A * B) (MvPolynomial.X (C, C')) := by
    rw [quatPolyLieLeft_X B, ← quatPolyLieLeftDerivation_apply, map_sum]
    simp_rw [quatPolyLieLeftDerivation_apply, quatPolyLieLeft_C_mul, quatPolyLieLeft_X A,
      Finset.mul_sum]
    rw [Finset.sum_comm, quatPolyLieLeft_X (A * B)]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    simp only [Matrix.mul_apply, star_sum, star_mul', map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun B _ ↦ by rw [← mul_assoc, ← map_mul, mul_comm (star (A D B)) _]
  simp only [Derivation.commutator_apply, quatPolyLieLeftDerivation_apply, hcomp, sub_eq_add_neg]
  conv_rhs => rw [quatPolyLieLeft_add_left, ← neg_one_smul ℂ (M₂ * M₁),
    quatPolyLieLeft_smul_left, star_neg, star_one, neg_one_smul]

/-- Lie bracket commutator of two right polynomial Lie derivations. -/
theorem quatPolyLieRightDerivation_commutator {n : ℕ} (N₁ N₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    ⁅quatPolyLieRightDerivation (n := n) N₁, quatPolyLieRightDerivation (n := n) N₂⁆ =
      quatPolyLieRightDerivation (n := n) (N₁ * N₂ - N₂ * N₁) := by
  refine MvPolynomial.derivation_ext fun ⟨C, C'⟩ ↦ ?_
  have hcomp (A B : Matrix (Fin 2) (Fin 2) ℂ) :
      quatPolyLieRight (n := n) A (quatPolyLieRight B (MvPolynomial.X (C, C'))) =
        quatPolyLieRight (A * B) (MvPolynomial.X (C, C')) := by
    rw [quatPolyLieRight_X B, ← quatPolyLieRightDerivation_apply, map_sum]
    simp_rw [quatPolyLieRightDerivation_apply, mul_comm (MvPolynomial.X (C, _)) _,
      quatPolyLieRight_C_mul, quatPolyLieRight_X A, Finset.mul_sum]
    rw [Finset.sum_comm, quatPolyLieRight_X (A * B)]
    refine Finset.sum_congr rfl fun D' _ ↦ ?_
    simp only [Matrix.mul_apply, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun B' _ ↦ by rw [← mul_assoc (MvPolynomial.C _),
      mul_comm (MvPolynomial.C (B B' C')) _, mul_assoc, ← MvPolynomial.C_mul, mul_comm (B B' C')]
  simp only [Derivation.commutator_apply, quatPolyLieRightDerivation_apply, hcomp, sub_eq_add_neg]
  conv_rhs => rw [quatPolyLieRight_add_left, ← neg_one_smul ℂ (N₂ * N₁),
    quatPolyLieRight_smul_left, neg_one_smul]

/-- Left and right polynomial Lie actions commute. -/
theorem quatPolyLieLeft_quatPolyLieRight_comm {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieLeft M (quatPolyLieRight N P) = quatPolyLieRight N (quatPolyLieLeft M P) := by
  have hcomm : ⁅quatPolyLieLeftDerivation M, quatPolyLieRightDerivation (n := n) N⁆ = 0 := by
    refine MvPolynomial.derivation_ext fun ⟨C, C'⟩ ↦ ?_
    simp only [Derivation.commutator_apply, FunLike.coe_zero, Pi.zero_apply,
      quatPolyLieLeftDerivation_apply, quatPolyLieRightDerivation_apply]
    rw [quatPolyLieRight_X, quatPolyLieLeft_X, ← quatPolyLieLeftDerivation_apply, map_sum,
      ← quatPolyLieRightDerivation_apply, map_sum]
    simp_rw [quatPolyLieLeftDerivation_apply, quatPolyLieRightDerivation_apply,
      mul_comm (MvPolynomial.X (C, _)) (MvPolynomial.C _), quatPolyLieLeft_C_mul,
      quatPolyLieRight_C_mul, quatPolyLieLeft_X, quatPolyLieRight_X, Finset.mul_sum]
    rw [Finset.sum_comm, sub_eq_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simpa [Derivation.commutator_apply, sub_eq_zero] using congrArg (fun D ↦ D P) hcomm

/-- Structural $\mathfrak{sl}(2,\mathbb{C})$ identity
$\pi_{\mathrm{poly}}(U^-)\pi_{\mathrm{poly}}(U) P = R^{1'} P + \mathfrak{D} P$. -/
theorem quatPolyLieRight_sl2BasisUNeg_sl2BasisU {n : ℕ}
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyLieRight sl2BasisUNeg (quatPolyLieRight sl2BasisU P) =
      quatPolyEuler 1 P + quatPolySympD P := by
  have hU : quatPolyLieRight sl2BasisU P =
      ∑ B : Fin n ⊕ Fin n, MvPolynomial.X (B, 0) * quatPolyWirtinger B 1 P :=
    quatPolyEval_injective n (funext fun q ↦ by
      simp [← quatLieActionRight_quatPolyEval, quatLieActionRight_sl2BasisU, quatPolyEval_sum])
  have hUNeg (Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
      quatPolyLieRight sl2BasisUNeg Q =
        ∑ A : Fin n ⊕ Fin n, MvPolynomial.X (A, 1) * quatPolyWirtinger A 0 Q :=
    quatPolyEval_injective n (funext fun q ↦ by
      simp [← quatLieActionRight_quatPolyEval, quatLieActionRight_sl2BasisUNeg, quatPolyEval_sum])
  rw [hUNeg, hU, quatPolyEuler_def, quatPolySympD_def]
  simp only [map_sum, quatPolyWirtinger_X_mul, and_true, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by simp) ?_
  exact Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ by
    rw [quatPolyWirtinger_comm A B 0 1 P]; ring

/-- $L^2(S^{4n-1})$ skew-adjointness of $\pi_{\mathrm{poly}}(\tau(X))$ for skew-Hermitian
$X \in \mathfrak{sp}(n)$. -/
theorem integral_quatPolyEval_quatPolyLieLeft_mul_eq_neg {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hX : Xᴴ = -X)
    (P Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      quatPolyEval (quatPolyLieLeft (quatMatrixToComplex X) P) η.1 * quatPolyEval Q η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) =
    -∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      quatPolyEval P η.1 * quatPolyEval (quatPolyLieLeft (quatMatrixToComplex X) Q) η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) := by
  simpa only [← quatLieActionLeft_quatPolyEval] using
    integral_quatLieActionLeft_mul_eq_neg hX isOpen_univ (Set.subset_univ _)
      (contDiff_quatPolyEval P).contDiffOn (contDiff_quatPolyEval Q).contDiffOn

/-- $L^2(S^{4n-1})$ skew-adjointness of $\pi_{\mathrm{poly}}(\tau_1(Y))$ for purely imaginary
$Y \in \mathfrak{sp}(1)$. -/
theorem integral_quatPolyEval_quatPolyLieRight_mul_eq_neg {n : ℕ} {Y : ℍ[ℝ]} (hY : star Y = -Y)
    (P Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      quatPolyEval (quatPolyLieRight (quatToComplexMatrix Y) P) η.1 * quatPolyEval Q η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) =
    -∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      quatPolyEval P η.1 * quatPolyEval (quatPolyLieRight (quatToComplexMatrix Y) Q) η.1
      ∂TauCeti.Probability.uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) := by
  simpa only [← quatLieActionRight_quatPolyEval] using
    integral_quatLieActionRight_mul_eq_neg hY isOpen_univ (Set.subset_univ _)
      (contDiff_quatPolyEval P).contDiffOn (contDiff_quatPolyEval Q).contDiffOn


end HarmonicAndActions

end PaperLib.Quaternion
