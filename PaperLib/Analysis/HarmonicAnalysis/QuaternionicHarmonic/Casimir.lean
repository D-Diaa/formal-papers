module

public import PaperLib.Analysis.HarmonicAnalysis.QuaternionicHarmonic.ComplexAdjoint
public import Mathlib.Algebra.Lie.Classical

import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.Lie.Symplectic.Basic

/-!
# Lie Algebra Representation and Casimir Operators on $\mathbb{H}^n$

Infinitesimal Lie algebra actions $\pi(M)$ and $\pi(N)$ of $\mathfrak{sp}(2n, \mathbb{C})$ and
$\mathfrak{sl}(2, \mathbb{C})$ on smooth complex-valued functions and polynomials on
$\mathbb{H}^n = \mathrm{PiLp}\;2\;(\mathrm{Fin}\;n \to \mathbb{H})$, explicit second-order
identities for the Casimir operators $\Delta^L$ and $\Delta^R$, and formal polynomial Casimir
intertwining (Wang 2010, *J. Geom. Phys.* 60; Wang 2019, *Linear Algebra Appl.* 562;
Ahrens–Cowling–Martini–Müller 2020, *Math. Z.* 294; Humphreys 1972).

## Main declarations

* `PaperLib.Quaternion.quatLieActionLeft`, `PaperLib.Quaternion.quatLieActionRight`,
    `PaperLib.Quaternion.quatLieActionLeft_eq_fderiv`,
  `PaperLib.Quaternion.quatLieActionRight_eq_fderiv`,
  `PaperLib.Quaternion.quatLieActionLeft_quatLieActionLeft`,
  `PaperLib.Quaternion.quatLieActionRight_quatLieActionRight`.
* `PaperLib.Quaternion.spnBasisH`, `PaperLib.Quaternion.spnBasisX`,
  `PaperLib.Quaternion.spnBasisXNeg`,
    `PaperLib.Quaternion.spnBasisY`, `PaperLib.Quaternion.spnBasisYNeg`,
  `PaperLib.Quaternion.spnBasisU`,
    `PaperLib.Quaternion.spnBasisUNeg`, `PaperLib.Quaternion.sl2BasisH`,
  `PaperLib.Quaternion.sl2BasisU`,
  `PaperLib.Quaternion.sl2BasisUNeg`.
* `PaperLib.Quaternion.quatCasimirLeft`, `PaperLib.Quaternion.quatCasimirRight`,
    `PaperLib.Quaternion.quatSymQuad`, `PaperLib.Quaternion.quatRadialEulerSq`,
  `PaperLib.Quaternion.quatRadialEulerSq_eq`,
  `PaperLib.Quaternion.quatCasimirRight_eq_symQuad`, `PaperLib.Quaternion.quatCasimirRight_eq`,
  `PaperLib.Quaternion.quatCasimirLeft_eq_symQuad`, `PaperLib.Quaternion.quatCasimirLeft_eq`.
* `PaperLib.Quaternion.quatPolyLieLeft`, `PaperLib.Quaternion.quatPolyLieRight`,
  `PaperLib.Quaternion.quatPolyCasimirLeft`, `PaperLib.Quaternion.quatPolyCasimirRight`,
  `PaperLib.Quaternion.quatPolyCasimirRight_eq`, `PaperLib.Quaternion.quatPolyCasimirLeft_eq`.
-/

public section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric MulOpposite Set
open scoped ContDiff Matrix Quaternion RealInnerProductSpace RightActions

namespace PaperLib.Quaternion

open _root_.Quaternion

/-! ### 1. Lie Algebra Representation $\pi$ and Root-Basis Generators -/

section LieRepresentation

private lemma fin2_eq (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma ite_and_zero {P Q : Prop} [Decidable P] [Decidable Q] (a : ℂ) :
    (if P ∧ Q then a else 0) = if P then (if Q then a else 0) else 0 := by
  split_ifs <;> simp_all

private lemma sum6_congr {ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ α : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fintype ι₄] [Fintype ι₅] [Fintype ι₆] [AddCommMonoid α]
    {f g : ι₁ → ι₂ → ι₃ → ι₄ → ι₅ → ι₆ → α}
    (h : ∀ a b c d e k, f a b c d e k = g a b c d e k) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ k, f a b c d e k) =
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ k, g a b c d e k :=
  Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
    Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ h a b c d e k

private lemma sum6_swap_outer {ι α : Type*} {n : ℕ} [AddCommMonoid α] (s : Finset ι)
    (g : ι → (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) →
      (Fin n ⊕ Fin n) → Fin 2 → Fin 2 → α) :
    (∑ x ∈ s, ∑ A, ∑ B, ∑ C, ∑ D, ∑ A', ∑ C', g x A B C D A' C') =
    ∑ A, ∑ B, ∑ C, ∑ D, ∑ A', ∑ C', ∑ x ∈ s, g x A B C D A' C' := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Left Lie algebra vector field $\pi(M)f(q) = \sum_{A,B,A'} \overline{M_{BA}}\,z_B^{A'}(q)\,
\nabla_A^{A'} f(q)$ for $M \in M_{2n \times 2n}(\mathbb{C})$. -/
noncomputable def quatLieActionLeft {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : ℂ :=
  ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, ∑ A' : Fin 2,
    star (M B A) * quatComplexCoord n q (B, A') * quatWirtinger f q A A'

theorem quatLieActionLeft_def {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionLeft M f q = ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, ∑ A' : Fin 2,
      star (M B A) * quatComplexCoord n q (B, A') * quatWirtinger f q A A' := (rfl)

/-- Right Lie algebra vector field $\pi(N)f(q) = \sum_{A,A',B'} z_A^{B'}(q)\,N_{B'A'}\,
\nabla_A^{A'} f(q)$ for $N \in M_{2 \times 2}(\mathbb{C})$. -/
noncomputable def quatLieActionRight {n : ℕ} (N : Matrix (Fin 2) (Fin 2) ℂ)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : ℂ :=
  ∑ A : Fin n ⊕ Fin n, ∑ A' : Fin 2, ∑ B' : Fin 2,
    quatComplexCoord n q (A, B') * N B' A' * quatWirtinger f q A A'

theorem quatLieActionRight_def {n : ℕ} (N : Matrix (Fin 2) (Fin 2) ℂ)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionRight N f q = ∑ A : Fin n ⊕ Fin n, ∑ A' : Fin 2, ∑ B' : Fin 2,
      quatComplexCoord n q (A, B') * N B' A' * quatWirtinger f q A A' := (rfl)

@[simp] theorem quatLieActionLeft_zero_left {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : quatLieActionLeft (n := n) 0 f q = 0 := by
  simp [quatLieActionLeft_def]

@[simp] theorem quatLieActionRight_zero_left {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : quatLieActionRight 0 f q = 0 := by
  simp [quatLieActionRight_def]

theorem quatLieActionLeft_add_left {n : ℕ} (M₁ M₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionLeft (M₁ + M₂) f q = quatLieActionLeft M₁ f q + quatLieActionLeft M₂ f q := by
  simp [quatLieActionLeft_def, add_mul, Finset.sum_add_distrib]

theorem quatLieActionLeft_smul_left {n : ℕ} (c : ℂ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionLeft (c • M) f q = star c * quatLieActionLeft M f q := by
  simp only [quatLieActionLeft_def, Matrix.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum,
    mul_assoc]

theorem quatLieActionRight_add_left {n : ℕ} (N₁ N₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionRight (N₁ + N₂) f q = quatLieActionRight N₁ f q + quatLieActionRight N₂ f q := by
  simp [quatLieActionRight_def, mul_add, add_mul, Finset.sum_add_distrib]

theorem quatLieActionRight_smul_left {n : ℕ} (c : ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionRight (c • N) f q = c * quatLieActionRight N f q := by
  simp only [quatLieActionRight_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

theorem quatLieActionLeft_add {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    {f g : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    quatLieActionLeft M (fun x ↦ f x + g x) q =
      quatLieActionLeft M f q + quatLieActionLeft M g q := by
  simp [quatLieActionLeft_def, quatWirtinger_add hf hg, mul_add, Finset.sum_add_distrib]

theorem quatLieActionLeft_smul {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (c : ℂ) {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hf : DifferentiableAt ℝ f q) :
    quatLieActionLeft M (fun x ↦ c * f x) q = c * quatLieActionLeft M f q := by
  simp only [quatLieActionLeft_def, quatWirtinger_smul c hf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

theorem quatLieActionRight_add {n : ℕ} (N : Matrix (Fin 2) (Fin 2) ℂ)
    {f g : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    quatLieActionRight N (fun x ↦ f x + g x) q =
      quatLieActionRight N f q + quatLieActionRight N g q := by
  simp [quatLieActionRight_def, quatWirtinger_add hf hg, mul_add, Finset.sum_add_distrib]

theorem quatLieActionRight_smul {n : ℕ} (N : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ)
    {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hf : DifferentiableAt ℝ f q) :
    quatLieActionRight N (fun x ↦ c * f x) q = c * quatLieActionRight N f q := by
  simp only [quatLieActionRight_def, quatWirtinger_smul c hf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Identification of `quatLieActionLeft (τ X) f q` with `Df(q)(Xᴴ *ᵥ q)`. -/
theorem quatLieActionLeft_eq_fderiv {n : ℕ} (X : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionLeft (quatMatrixToComplex X) f q =
      fderiv ℝ f q (WithLp.toLp 2 (Xᴴ *ᵥ q.ofLp)) := by
  rw [fderiv_apply_eq_sum_quatComplexCoord_mul_quatWirtinger, quatLieActionLeft_def]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.sum_comm]; simp only [quatComplexCoord_mulVec, Finset.sum_mul]
  exact Finset.sum_congr rfl fun A' _ ↦ Finset.sum_congr rfl fun B _ ↦ by
    rw [quatMatrixToComplex_conjTranspose, Matrix.conjTranspose_apply]

/-- Identification of `quatLieActionRight (τ Y) f q` with `Df(q)(q <• Y)`. -/
theorem quatLieActionRight_eq_fderiv {n : ℕ} (Y : ℍ[ℝ])
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionRight (quatToComplexMatrix Y) f q = fderiv ℝ f q (q <• Y) := by
  rw [fderiv_apply_eq_sum_quatComplexCoord_mul_quatWirtinger, quatLieActionRight_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp only [quatComplexCoord_op_smul, Finset.sum_mul]

private lemma quatWirtinger_coord_mul_wirtinger {n : ℕ}
    {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hf : ContDiffAt ℝ 2 f q) (A B C : Fin n ⊕ Fin n) (A' B' C' : Fin 2) :
    quatWirtinger (fun x ↦ quatComplexCoord n x (B, B') * quatWirtinger f x C C') q A A' =
      (if A = B ∧ A' = B' then quatWirtinger f q C C' else 0) +
      quatComplexCoord n q (B, B') * quatWirtinger (fun x ↦ quatWirtinger f x C C') q A A' := by
  rw [quatWirtinger_mul (differentiableAt_quatComplexCoord q B B')
    (differentiableAt_quatWirtinger hf C C'), quatWirtinger_quatComplexCoord]
  split_ifs <;> simp

theorem contDiffOn_quatLieActionLeft {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {s : Set (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])}
    (hs : IsOpen s) {k : ℕ∞ω} (hf : ContDiffOn ℝ (k + 1) f s) :
    ContDiffOn ℝ k (quatLieActionLeft M f) s := by
  rw [funext (quatLieActionLeft_def M f)]
  exact ContDiffOn.sum fun A _ ↦ ContDiffOn.sum fun B _ ↦ ContDiffOn.sum fun A' _ ↦
    (contDiffOn_const.mul (contDiffOn_quatComplexCoord s k B A')).mul
      (contDiffOn_quatWirtinger hs hf A A')

theorem contDiffOn_quatLieActionRight {n : ℕ} (N : Matrix (Fin 2) (Fin 2) ℂ)
    {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {s : Set (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])}
    (hs : IsOpen s) {k : ℕ∞ω} (hf : ContDiffOn ℝ (k + 1) f s) :
    ContDiffOn ℝ k (quatLieActionRight N f) s := by
  rw [funext (quatLieActionRight_def N f)]
  exact ContDiffOn.sum fun A _ ↦ ContDiffOn.sum fun A' _ ↦ ContDiffOn.sum fun B' _ ↦
    ((contDiffOn_quatComplexCoord s k A B').mul contDiffOn_const).mul
      (contDiffOn_quatWirtinger hs hf A A')

private noncomputable def quatLieActionLeftQuad {n : ℕ}
    (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : ℂ :=
  ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, ∑ C : Fin n ⊕ Fin n, ∑ D : Fin n ⊕ Fin n,
    ∑ A' : Fin 2, ∑ C' : Fin 2, star (M B A) * star (N D C) *
      quatComplexCoord n q (B, A') * quatComplexCoord n q (D, C') *
      quatWirtinger (fun x ↦ quatWirtinger f x C C') q A A'

/-- Composition formula for two left Lie algebra actions on a $C^2$ function. -/
theorem quatLieActionLeft_quatLieActionLeft {n : ℕ}
    (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hf : ContDiffAt ℝ 2 f q) :
    quatLieActionLeft M (quatLieActionLeft N f) q =
      (∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, ∑ C : Fin n ⊕ Fin n, ∑ D : Fin n ⊕ Fin n,
        ∑ A' : Fin 2, ∑ C' : Fin 2, star (M B A) * star (N D C) *
          quatComplexCoord n q (B, A') * quatComplexCoord n q (D, C') *
          quatWirtinger (fun x ↦ quatWirtinger f x C C') q A A') +
      quatLieActionLeft (M * N) f q := by
  have hd (C D : Fin n ⊕ Fin n) (C' : Fin 2) :
      DifferentiableAt ℝ (fun x ↦ star (N D C) * quatComplexCoord n x (D, C') *
        quatWirtinger f x C C') q :=
    ((differentiableAt_quatComplexCoord q D C').const_mul _).fun_mul
      (differentiableAt_quatWirtinger hf C C')
  have hW (A : Fin n ⊕ Fin n) (A' : Fin 2) :
      quatWirtinger (quatLieActionLeft N f) q A A' =
        ∑ C : Fin n ⊕ Fin n, ∑ D : Fin n ⊕ Fin n, ∑ C' : Fin 2, star (N D C) *
          ((if A = D ∧ A' = C' then quatWirtinger f q C C' else 0) +
            quatComplexCoord n q (D, C') *
              quatWirtinger (fun x ↦ quatWirtinger f x C C') q A A') := by
    rw [funext (quatLieActionLeft_def N f), quatWirtinger_sum Finset.univ _
      (fun C _ ↦ DifferentiableAt.fun_sum fun D _ ↦ DifferentiableAt.fun_sum fun C' _ ↦ hd C D C')]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [quatWirtinger_sum Finset.univ _ (fun D _ ↦ DifferentiableAt.fun_sum fun C' _ ↦ hd C D C')]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [quatWirtinger_sum Finset.univ _ (fun C' _ ↦ hd C D C')]
    refine Finset.sum_congr rfl fun C' _ ↦ ?_
    rw [show (fun x ↦ star (N D C) * quatComplexCoord n x (D, C') * quatWirtinger f x C C') =
        fun x ↦ star (N D C) * (quatComplexCoord n x (D, C') * quatWirtinger f x C C') from
      funext fun _ ↦ mul_assoc _ _ _, quatWirtinger_smul _ ((differentiableAt_quatComplexCoord
        q D C').fun_mul (differentiableAt_quatWirtinger hf C C')),
      quatWirtinger_coord_mul_wirtinger hf]
  simp_rw [quatLieActionLeft_def, hW, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [add_comm]; congr 1
  · refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun D _ ↦ Finset.sum_congr rfl fun A' _ ↦
      Finset.sum_congr rfl fun C' _ ↦ by ring
  · have hCollapse (A B : Fin n ⊕ Fin n) (A' : Fin 2) :
        ∑ C : Fin n ⊕ Fin n, ∑ D : Fin n ⊕ Fin n, ∑ C' : Fin 2,
          star (M B A) * quatComplexCoord n q (B, A') *
            (star (N D C) * if A = D ∧ A' = C' then quatWirtinger f q C C' else 0) =
        ∑ C : Fin n ⊕ Fin n, star (M B A) * quatComplexCoord n q (B, A') *
          (star (N A C) * quatWirtinger f q C A') :=
      Finset.sum_congr rfl fun _ _ ↦ by simp [ite_and_zero]
    simp_rw [hCollapse]
    rw [show (∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, ∑ A' : Fin 2, ∑ C : Fin n ⊕ Fin n,
          star (M B A) * quatComplexCoord n q (B, A') * (star (N A C) * quatWirtinger f q C A')) =
        ∑ C : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, ∑ A' : Fin 2, ∑ A : Fin n ⊕ Fin n,
          star (M B A) * quatComplexCoord n q (B, A') * (star (N A C) * quatWirtinger f q C A')
        from (Finset.sum_congr rfl fun _ _ ↦
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans
          (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)))]
    refine Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun B _ ↦
      Finset.sum_congr rfl fun A' _ ↦ ?_
    simp only [Matrix.mul_apply, star_sum, star_mul', Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def quatLieActionRightQuad {n : ℕ}
    (N₁ N₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : ℂ :=
  ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, ∑ A' : Fin 2, ∑ B' : Fin 2,
    ∑ C' : Fin 2, ∑ D' : Fin 2, quatComplexCoord n q (A, B') * quatComplexCoord n q (B, D') *
      (N₁ B' A' * N₂ D' C') * quatWirtinger (fun x ↦ quatWirtinger f x B C') q A A'

/-- Composition formula for two right Lie algebra actions on a $C^2$ function. -/
theorem quatLieActionRight_quatLieActionRight {n : ℕ}
    (N₁ N₂ : Matrix (Fin 2) (Fin 2) ℂ) {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f q) :
    quatLieActionRight N₁ (quatLieActionRight N₂ f) q =
      (∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, ∑ A' : Fin 2, ∑ B' : Fin 2,
        ∑ C' : Fin 2, ∑ D' : Fin 2, quatComplexCoord n q (A, B') * quatComplexCoord n q (B, D') *
          (N₁ B' A' * N₂ D' C') * quatWirtinger (fun x ↦ quatWirtinger f x B C') q A A') +
      quatLieActionRight (N₁ * N₂) f q := by
  have hd (B : Fin n ⊕ Fin n) (C' D' : Fin 2) :
      DifferentiableAt ℝ (fun x ↦ quatComplexCoord n x (B, D') * N₂ D' C' *
        quatWirtinger f x B C') q :=
    ((differentiableAt_quatComplexCoord q B D').mul_const _).fun_mul
      (differentiableAt_quatWirtinger hf B C')
  have hW (A : Fin n ⊕ Fin n) (A' : Fin 2) :
      quatWirtinger (quatLieActionRight N₂ f) q A A' =
        ∑ B : Fin n ⊕ Fin n, ∑ C' : Fin 2, ∑ D' : Fin 2, N₂ D' C' *
          ((if A = B ∧ A' = D' then quatWirtinger f q B C' else 0) +
            quatComplexCoord n q (B, D') *
              quatWirtinger (fun x ↦ quatWirtinger f x B C') q A A') := by
    rw [funext (quatLieActionRight_def N₂ f), quatWirtinger_sum Finset.univ _
      (fun B _ ↦ DifferentiableAt.fun_sum fun C' _ ↦ DifferentiableAt.fun_sum fun D' _ ↦
        hd B C' D')]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [quatWirtinger_sum Finset.univ _ (fun C' _ ↦ DifferentiableAt.fun_sum fun D' _ ↦
      hd B C' D')]
    refine Finset.sum_congr rfl fun C' _ ↦ ?_
    rw [quatWirtinger_sum Finset.univ _ (fun D' _ ↦ hd B C' D')]
    refine Finset.sum_congr rfl fun D' _ ↦ ?_
    rw [show (fun x ↦ quatComplexCoord n x (B, D') * N₂ D' C' * quatWirtinger f x B C') =
        fun x ↦ N₂ D' C' * (quatComplexCoord n x (B, D') * quatWirtinger f x B C') from
      funext fun _ ↦ by ring,
      quatWirtinger_smul _ ((differentiableAt_quatComplexCoord q B D').fun_mul
        (differentiableAt_quatWirtinger hf B C')),
      quatWirtinger_coord_mul_wirtinger hf]
  simp_rw [quatLieActionRight_def, hW, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [add_comm]; congr 1
  · refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  · refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hCollapse (A' B' : Fin 2) :
        ∑ B : Fin n ⊕ Fin n, ∑ C' : Fin 2, ∑ D' : Fin 2,
          quatComplexCoord n q (A, B') * N₁ B' A' *
            (N₂ D' C' * if A = B ∧ A' = D' then quatWirtinger f q B C' else 0) =
        ∑ C' : Fin 2, quatComplexCoord n q (A, B') * N₁ B' A' *
          (N₂ A' C' * quatWirtinger f q A C') := by simp [ite_and_zero]
    simp_rw [hCollapse]
    rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))]
    refine Finset.sum_congr rfl fun C' _ ↦ Finset.sum_congr rfl fun B' _ ↦ ?_
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Cartan basis elements $H_{i,i} = E_{i,i} - E_{n+i,n+i}$ of $\mathfrak{sp}(2n,\mathbb{C})$. -/
def spnBasisH (n : ℕ) (i : Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.single (Sum.inl i) (Sum.inl i) 1 - Matrix.single (Sum.inr i) (Sum.inr i) 1

/-- Root generators $X_{i,j} = E_{i,j} - E_{n+j,n+i}$ of $\mathfrak{sp}(2n,\mathbb{C})$. -/
def spnBasisX (n : ℕ) (i j : Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.single (Sum.inl i) (Sum.inl j) 1 - Matrix.single (Sum.inr j) (Sum.inr i) 1

/-- Opposite root generators $X_{i,j}^- = X_{j,i}$ of $\mathfrak{sp}(2n,\mathbb{C})$. -/
def spnBasisXNeg (n : ℕ) (i j : Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := spnBasisX n j i

/-- Root generators $Y_{i,j} = E_{i,n+j} + E_{j,n+i}$ of $\mathfrak{sp}(2n,\mathbb{C})$. -/
def spnBasisY (n : ℕ) (i j : Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.single (Sum.inl i) (Sum.inr j) 1 + Matrix.single (Sum.inl j) (Sum.inr i) 1

/-- Opposite root generators $Y_{i,j}^- = E_{n+i,j} + E_{n+j,i}$ of
$\mathfrak{sp}(2n,\mathbb{C})$. -/
def spnBasisYNeg (n : ℕ) (i j : Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.single (Sum.inr i) (Sum.inl j) 1 + Matrix.single (Sum.inr j) (Sum.inl i) 1

/-- Long root generators $U_i = E_{i,n+i}$ of $\mathfrak{sp}(2n,\mathbb{C})$. -/
def spnBasisU (n : ℕ) (i : Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.single (Sum.inl i) (Sum.inr i) 1

/-- Opposite long root generators $U_i^- = E_{n+i,i}$ of $\mathfrak{sp}(2n,\mathbb{C})$. -/
def spnBasisUNeg (n : ℕ) (i : Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.single (Sum.inr i) (Sum.inl i) 1

theorem spnBasisH_mem_sp (n : ℕ) (i : Fin n) : spnBasisH n i ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ :=
  Matrix.single_inl_inl_sub_single_inr_inr_mem_sp i i

theorem spnBasisX_mem_sp (n : ℕ) (i j : Fin n) :
    spnBasisX n i j ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ :=
  Matrix.single_inl_inl_sub_single_inr_inr_mem_sp i j

theorem spnBasisXNeg_mem_sp (n : ℕ) (i j : Fin n) :
    spnBasisXNeg n i j ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ := spnBasisX_mem_sp n j i

theorem spnBasisY_mem_sp (n : ℕ) (i j : Fin n) :
    spnBasisY n i j ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ := by
  rw [Matrix.mem_symplecticLieAlgebra_iff]
  simp only [spnBasisY, Matrix.add_apply, Matrix.single_apply, reduceCtorEq, and_false,
    false_and, ↓reduceIte, add_zero, neg_zero, Sum.inl.injEq, Sum.inr.injEq]
  refine ⟨fun a b ↦ ?_, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  rw [add_comm]; congr 1 <;> exact if_congr (by rw [and_comm]) rfl rfl

theorem spnBasisYNeg_mem_sp (n : ℕ) (i j : Fin n) :
    spnBasisYNeg n i j ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ := by
  rw [Matrix.mem_symplecticLieAlgebra_iff]
  simp only [spnBasisYNeg, Matrix.add_apply, Matrix.single_apply, reduceCtorEq, and_false,
    false_and, ↓reduceIte, add_zero, neg_zero, Sum.inl.injEq, Sum.inr.injEq]
  refine ⟨fun _ _ ↦ trivial, fun a b ↦ ?_, fun _ _ ↦ trivial⟩
  rw [add_comm]; congr 1 <;> exact if_congr (by rw [and_comm]) rfl rfl

theorem spnBasisU_mem_sp (n : ℕ) (i : Fin n) : spnBasisU n i ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ :=
  Matrix.single_inl_inr_mem_sp i

theorem spnBasisUNeg_mem_sp (n : ℕ) (i : Fin n) :
    spnBasisUNeg n i ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ := Matrix.single_inr_inl_mem_sp i

private lemma quatLieActionLeft_single_real {n : ℕ} (B₀ A₀ : Fin n ⊕ Fin n)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionLeft (Matrix.single B₀ A₀ (1 : ℂ)) f q =
      ∑ A' : Fin 2, quatComplexCoord n q (B₀, A') * quatWirtinger f q A₀ A' := by
  rcases B₀ with b₀ | b₀ <;> rcases A₀ with a₀ | a₀ <;>
    simp [quatLieActionLeft_def, Matrix.single_apply, ite_and_zero, apply_ite star, zero_mul]

theorem quatLieActionLeft_spnBasisH {n : ℕ} (i : Fin n)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionLeft (spnBasisH n i) f q = ∑ A' : Fin 2,
      (quatComplexCoord n q (Sum.inl i, A') * quatWirtinger f q (Sum.inl i) A' -
        quatComplexCoord n q (Sum.inr i, A') * quatWirtinger f q (Sum.inr i) A') := by
  rw [spnBasisH, sub_eq_add_neg, quatLieActionLeft_add_left, ← neg_one_smul ℂ,
    quatLieActionLeft_smul_left, star_neg, star_one, neg_one_mul,
    quatLieActionLeft_single_real, quatLieActionLeft_single_real, ← sub_eq_add_neg,
    Finset.sum_sub_distrib]

theorem quatLieActionLeft_spnBasisX {n : ℕ} (i j : Fin n)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionLeft (spnBasisX n i j) f q = ∑ A' : Fin 2,
      (quatComplexCoord n q (Sum.inl i, A') * quatWirtinger f q (Sum.inl j) A' -
        quatComplexCoord n q (Sum.inr j, A') * quatWirtinger f q (Sum.inr i) A') := by
  rw [spnBasisX, sub_eq_add_neg, quatLieActionLeft_add_left, ← neg_one_smul ℂ,
    quatLieActionLeft_smul_left, star_neg, star_one, neg_one_mul,
    quatLieActionLeft_single_real, quatLieActionLeft_single_real, ← sub_eq_add_neg,
    Finset.sum_sub_distrib]

theorem quatLieActionLeft_spnBasisXNeg {n : ℕ} (i j : Fin n)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionLeft (spnBasisXNeg n i j) f q = ∑ A' : Fin 2,
      (quatComplexCoord n q (Sum.inl j, A') * quatWirtinger f q (Sum.inl i) A' -
        quatComplexCoord n q (Sum.inr i, A') * quatWirtinger f q (Sum.inr j) A') :=
  quatLieActionLeft_spnBasisX j i f q

theorem quatLieActionLeft_spnBasisY {n : ℕ} (i j : Fin n)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionLeft (spnBasisY n i j) f q = ∑ A' : Fin 2,
      (quatComplexCoord n q (Sum.inl i, A') * quatWirtinger f q (Sum.inr j) A' +
        quatComplexCoord n q (Sum.inl j, A') * quatWirtinger f q (Sum.inr i) A') := by
  rw [spnBasisY, quatLieActionLeft_add_left, quatLieActionLeft_single_real,
    quatLieActionLeft_single_real, Finset.sum_add_distrib]

theorem quatLieActionLeft_spnBasisYNeg {n : ℕ} (i j : Fin n)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionLeft (spnBasisYNeg n i j) f q = ∑ A' : Fin 2,
      (quatComplexCoord n q (Sum.inr i, A') * quatWirtinger f q (Sum.inl j) A' +
        quatComplexCoord n q (Sum.inr j, A') * quatWirtinger f q (Sum.inl i) A') := by
  rw [spnBasisYNeg, quatLieActionLeft_add_left, quatLieActionLeft_single_real,
    quatLieActionLeft_single_real, Finset.sum_add_distrib]

theorem quatLieActionLeft_spnBasisU {n : ℕ} (i : Fin n)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionLeft (spnBasisU n i) f q =
      ∑ A' : Fin 2, quatComplexCoord n q (Sum.inl i, A') * quatWirtinger f q (Sum.inr i) A' :=
  quatLieActionLeft_single_real (Sum.inl i) (Sum.inr i) f q

theorem quatLieActionLeft_spnBasisUNeg {n : ℕ} (i : Fin n)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionLeft (spnBasisUNeg n i) f q =
      ∑ A' : Fin 2, quatComplexCoord n q (Sum.inr i, A') * quatWirtinger f q (Sum.inl i) A' :=
  quatLieActionLeft_single_real (Sum.inr i) (Sum.inl i) f q

/-- Cartan basis element $H = E_{00} - E_{11}$ of $\mathfrak{sl}(2, \mathbb{C})$. -/
def sl2BasisH : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1 - Matrix.single 1 1 1

/-- Raising basis element $U = E_{01}$ of $\mathfrak{sl}(2, \mathbb{C})$. -/
def sl2BasisU : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1

/-- Lowering basis element $U^- = E_{10}$ of $\mathfrak{sl}(2, \mathbb{C})$. -/
def sl2BasisUNeg : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1

theorem sl2BasisH_mem_sl : sl2BasisH ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ)).2

theorem sl2BasisU_mem_sl : sl2BasisU ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 (by decide) (1 : ℂ)).2

theorem sl2BasisUNeg_mem_sl : sl2BasisUNeg ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  (LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 (by decide) (1 : ℂ)).2

private lemma quatLieActionRight_single {n : ℕ} (B₀ A₀ : Fin 2)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionRight (Matrix.single B₀ A₀ (1 : ℂ)) f q =
      ∑ A : Fin n ⊕ Fin n, quatComplexCoord n q (A, B₀) * quatWirtinger f q A A₀ := by
  simp [quatLieActionRight_def, Matrix.single_apply, ite_and_zero]

theorem quatLieActionRight_sl2BasisH {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionRight sl2BasisH f q = quatEuler 0 f q - quatEuler 1 f q := by
  rw [sl2BasisH, sub_eq_add_neg, quatLieActionRight_add_left, ← neg_one_smul ℂ,
    quatLieActionRight_smul_left, neg_one_mul, quatLieActionRight_single,
    quatLieActionRight_single, quatEuler_def, quatEuler_def, sub_eq_add_neg]

theorem quatLieActionRight_sl2BasisU {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionRight sl2BasisU f q =
      ∑ A : Fin n ⊕ Fin n, quatComplexCoord n q (A, 0) * quatWirtinger f q A 1 :=
  quatLieActionRight_single 0 1 f q

theorem quatLieActionRight_sl2BasisUNeg {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionRight sl2BasisUNeg f q =
      ∑ A : Fin n ⊕ Fin n, quatComplexCoord n q (A, 1) * quatWirtinger f q A 0 :=
  quatLieActionRight_single 1 0 f q

/-! ### 2. Casimir Operators $\Delta^L$, $\Delta^R$ and Explicit Second-Order Identities -/

/-- Casimir operator $\Delta^L = \pi(\Omega^L)$ of $\mathrm{Sp}(n)$ on $\mathbb{H}^n$. -/
noncomputable def quatCasimirLeft {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : ℂ :=
  ∑ i : Fin n, quatLieActionLeft (spnBasisH n i) (quatLieActionLeft (spnBasisH n i) f) q +
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
    (quatLieActionLeft (spnBasisX n i j) (quatLieActionLeft (spnBasisXNeg n i j) f) q +
     quatLieActionLeft (spnBasisXNeg n i j) (quatLieActionLeft (spnBasisX n i j) f) q +
     quatLieActionLeft (spnBasisY n i j) (quatLieActionLeft (spnBasisYNeg n i j) f) q +
     quatLieActionLeft (spnBasisYNeg n i j) (quatLieActionLeft (spnBasisY n i j) f) q) +
  2 * ∑ i : Fin n,
    (quatLieActionLeft (spnBasisU n i) (quatLieActionLeft (spnBasisUNeg n i) f) q +
     quatLieActionLeft (spnBasisUNeg n i) (quatLieActionLeft (spnBasisU n i) f) q)

theorem quatCasimirLeft_def {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatCasimirLeft f q =
      ∑ i : Fin n, quatLieActionLeft (spnBasisH n i) (quatLieActionLeft (spnBasisH n i) f) q +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (quatLieActionLeft (spnBasisX n i j) (quatLieActionLeft (spnBasisXNeg n i j) f) q +
         quatLieActionLeft (spnBasisXNeg n i j) (quatLieActionLeft (spnBasisX n i j) f) q +
         quatLieActionLeft (spnBasisY n i j) (quatLieActionLeft (spnBasisYNeg n i j) f) q +
         quatLieActionLeft (spnBasisYNeg n i j) (quatLieActionLeft (spnBasisY n i j) f) q) +
      2 * ∑ i : Fin n,
        (quatLieActionLeft (spnBasisU n i) (quatLieActionLeft (spnBasisUNeg n i) f) q +
         quatLieActionLeft (spnBasisUNeg n i) (quatLieActionLeft (spnBasisU n i) f) q) := (rfl)

/-- Casimir operator $\Delta^R = \pi(\Omega^R)$ of $\mathrm{Sp}(1)$ on $\mathbb{H}^n$. -/
noncomputable def quatCasimirRight {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : ℂ :=
  quatLieActionRight sl2BasisH (quatLieActionRight sl2BasisH f) q +
  2 * (quatLieActionRight sl2BasisU (quatLieActionRight sl2BasisUNeg f) q +
    quatLieActionRight sl2BasisUNeg (quatLieActionRight sl2BasisU f) q)

theorem quatCasimirRight_def {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatCasimirRight f q =
      quatLieActionRight sl2BasisH (quatLieActionRight sl2BasisH f) q +
      2 * (quatLieActionRight sl2BasisU (quatLieActionRight sl2BasisUNeg f) q +
        quatLieActionRight sl2BasisUNeg (quatLieActionRight sl2BasisU f) q) := (rfl)

/-- Symmetric second-order quadratic invariant
$\sum_{A,B,A',B'} z_A^{A'}\,z_B^{B'}\,\nabla_A^{B'}\nabla_B^{A'} f(q)$. -/
noncomputable def quatSymQuad {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : ℂ :=
  ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, ∑ A' : Fin 2, ∑ B' : Fin 2,
    quatComplexCoord n q (A, A') * quatComplexCoord n q (B, B') *
      quatWirtinger (fun x ↦ quatWirtinger f x B A') q A B'

theorem quatSymQuad_def {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatSymQuad f q =
      ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, ∑ A' : Fin 2, ∑ B' : Fin 2,
        quatComplexCoord n q (A, A') * quatComplexCoord n q (B, B') *
          quatWirtinger (fun x ↦ quatWirtinger f x B A') q A B' := (rfl)

/-- Radial second-order Euler invariant
$\sum_{A,B,A',B'} z_A^{A'}\,z_B^{B'}\,\nabla_A^{A'}\nabla_B^{B'} f(q)$. -/
noncomputable def quatRadialEulerSq {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : ℂ :=
  ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, ∑ A' : Fin 2, ∑ B' : Fin 2,
    quatComplexCoord n q (A, A') * quatComplexCoord n q (B, B') *
      quatWirtinger (fun x ↦ quatWirtinger f x B B') q A A'

theorem quatRadialEulerSq_def {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatRadialEulerSq f q =
      ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, ∑ A' : Fin 2, ∑ B' : Fin 2,
        quatComplexCoord n q (A, A') * quatComplexCoord n q (B, B') *
          quatWirtinger (fun x ↦ quatWirtinger f x B B') q A A' := (rfl)

private def casimirRightTensor (B' A' D' C' : Fin 2) : ℂ :=
  sl2BasisH B' A' * sl2BasisH D' C' +
    2 * (sl2BasisU B' A' * sl2BasisUNeg D' C' + sl2BasisUNeg B' A' * sl2BasisU D' C')

private lemma casimirRightTensor_eq (B' A' D' C' : Fin 2) : casimirRightTensor B' A' D' C' =
    (if B' = C' ∧ D' = A' then 2 else 0) - (if B' = A' ∧ D' = C' then 1 else 0) := by
  rcases fin2_eq B' with rfl | rfl <;> rcases fin2_eq A' with rfl | rfl <;>
    rcases fin2_eq D' with rfl | rfl <;> rcases fin2_eq C' with rfl | rfl <;>
    simp [casimirRightTensor, sl2BasisH, sl2BasisU, sl2BasisUNeg] <;> norm_num

private lemma casimirRightMatrix_sum :
    sl2BasisH * sl2BasisH + (2 : ℂ) • (sl2BasisU * sl2BasisUNeg + sl2BasisUNeg * sl2BasisU) =
      (3 : ℂ) • 1 := by
  ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp [sl2BasisH, sl2BasisU, sl2BasisUNeg, Matrix.mul_apply, Matrix.single_apply] <;> norm_num

private lemma sum_lt_add_symm_eq_sum_ne {n : ℕ} {α : Type*} [AddCommMonoid α]
    (F : Fin n → Fin n → α) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (F i j + F j i) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j), F i j := by
  simp only [Finset.sum_filter, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ if i < j then F j i else 0), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, lt_asymm h, h.ne]
  · simp
  · simp [h, lt_asymm h, h.ne']

private lemma sum_diag_add_ne {n : ℕ} {α : Type*} [AddCommMonoid α] (i : Fin n) (F : Fin n → α) :
    F i + ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j), F j = ∑ j : Fin n, F j := by
  rw [show Finset.univ.filter (fun j : Fin n ↦ i ≠ j) = Finset.univ.erase i by
      ext j; simp [ne_comm],
    Finset.add_sum_erase _ _ (Finset.mem_univ i)]

private lemma sum_single_swap {n : ℕ} (b a d c : Fin n) :
    ∑ i : Fin n, ∑ j : Fin n,
      (if i = b ∧ j = a then (1 : ℂ) else 0) * (if j = d ∧ i = c then 1 else 0) =
    if b = c ∧ d = a then 1 else 0 := by
  rw [Fintype.sum_eq_single b (fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi]),
    Fintype.sum_eq_single a (fun j hj ↦ by simp [hj])]
  by_cases hbc : b = c <;> by_cases hda : a = d <;> simp [hbc, hda, eq_comm]

private lemma sum_single_same {n : ℕ} (b a d c : Fin n) :
    ∑ i : Fin n, ∑ j : Fin n,
      (if i = b ∧ j = a then (1 : ℂ) else 0) * (if i = d ∧ j = c then 1 else 0) =
    if b = d ∧ a = c then 1 else 0 := by
  rw [Fintype.sum_eq_single b (fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi]),
    Fintype.sum_eq_single a (fun j hj ↦ by simp [hj])]
  by_cases hbd : b = d <;> by_cases hac : a = c <;> simp [hbd, hac]

private def casimirLeftTensor (n : ℕ) (B A D C : Fin n ⊕ Fin n) : ℂ :=
  ∑ i : Fin n, spnBasisH n i B A * spnBasisH n i D C +
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
    (spnBasisX n i j B A * spnBasisXNeg n i j D C + spnBasisXNeg n i j B A * spnBasisX n i j D C +
     spnBasisY n i j B A * spnBasisYNeg n i j D C + spnBasisYNeg n i j B A * spnBasisY n i j D C) +
  2 * ∑ i : Fin n,
    (spnBasisU n i B A * spnBasisUNeg n i D C + spnBasisUNeg n i B A * spnBasisU n i D C)

private lemma sum_spnBasisX_mul (n : ℕ) (B A D C : Fin n ⊕ Fin n) :
    ∑ i : Fin n, ∑ j : Fin n, spnBasisX n i j B A * spnBasisX n j i D C =
      match B, A, D, C with
      | Sum.inl b, Sum.inl a, Sum.inl d, Sum.inl c => if b = c ∧ d = a then 1 else 0
      | Sum.inr b, Sum.inr a, Sum.inr d, Sum.inr c => if b = c ∧ d = a then 1 else 0
      | Sum.inl b, Sum.inl a, Sum.inr d, Sum.inr c => -(if b = d ∧ a = c then 1 else 0)
      | Sum.inr b, Sum.inr a, Sum.inl d, Sum.inl c => -(if b = d ∧ a = c then 1 else 0)
      | _, _, _, _ => 0 := by
  rcases B with b | b <;> rcases A with a | a <;> rcases D with d | d <;> rcases C with c | c <;>
    simp only [spnBasisX, Matrix.sub_apply, Matrix.single_apply, reduceCtorEq, false_and,
      and_false, ↓reduceIte, sub_zero, zero_sub, mul_zero, zero_mul, neg_mul, mul_neg, neg_neg,
      neg_zero, Finset.sum_const_zero, Finset.sum_neg_distrib, Sum.inl.injEq, Sum.inr.injEq]
  · exact sum_single_swap b a d c
  · rw [sum_single_same b a d c]
  · rw [Finset.sum_comm, sum_single_same b a d c]
  · rw [Finset.sum_comm]; exact sum_single_swap b a d c

private lemma sum_spnBasisY_mul (n : ℕ) (B A D C : Fin n ⊕ Fin n) :
    (1 / 2 : ℂ) * ∑ i : Fin n, ∑ j : Fin n,
      (spnBasisY n i j B A * spnBasisYNeg n i j D C +
        spnBasisYNeg n i j B A * spnBasisY n i j D C) =
      match B, A, D, C with
      | Sum.inl b, Sum.inr a, Sum.inr d, Sum.inl c =>
          (if b = c ∧ d = a then 1 else 0) + (if b = d ∧ a = c then 1 else 0)
      | Sum.inr b, Sum.inl a, Sum.inl d, Sum.inr c =>
          (if b = c ∧ d = a then 1 else 0) + (if b = d ∧ a = c then 1 else 0)
      | _, _, _, _ => 0 := by
  have hcore (b a d c : Fin n) : (1 / 2 : ℂ) * ∑ i : Fin n, ∑ j : Fin n,
      (((if i = b ∧ j = a then (1 : ℂ) else 0) + (if j = b ∧ i = a then 1 else 0)) *
       ((if i = d ∧ j = c then 1 else 0) + (if j = d ∧ i = c then 1 else 0))) =
      (if b = c ∧ d = a then 1 else 0) + (if b = d ∧ a = c then 1 else 0) := by
    simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
    rw [sum_single_same b a d c, sum_single_swap b a d c,
      Finset.sum_comm (f := fun i j ↦ (if j = b ∧ i = a then (1 : ℂ) else 0) * _),
      sum_single_swap b a d c,
      Finset.sum_comm (f := fun i j ↦ (if j = b ∧ i = a then (1 : ℂ) else 0) * _),
      sum_single_same b a d c]; ring
  rcases B with b | b <;> rcases A with a | a <;> rcases D with d | d <;> rcases C with c | c <;>
    simp only [spnBasisY, spnBasisYNeg, Matrix.add_apply, Matrix.single_apply, reduceCtorEq,
      false_and, and_false, ↓reduceIte, add_zero, zero_add, mul_zero, zero_mul,
      Finset.sum_const_zero, Sum.inl.injEq, Sum.inr.injEq]
  · exact hcore b a d c
  · exact hcore b a d c

private lemma casimirLeftTensor_eq (n : ℕ) (B A D C : Fin n ⊕ Fin n) :
    casimirLeftTensor n B A D C = (if B = C ∧ D = A then 1 else 0) -
      quatSympJ (Fin n) B D * quatSympJ (Fin n) A C := by
  have hHX : ∑ i : Fin n, spnBasisH n i B A * spnBasisH n i D C +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (spnBasisX n i j B A * spnBasisXNeg n i j D C +
          spnBasisXNeg n i j B A * spnBasisX n i j D C) =
      ∑ i : Fin n, ∑ j : Fin n, spnBasisX n i j B A * spnBasisX n j i D C := by
    simp only [spnBasisXNeg]
    rw [sum_lt_add_symm_eq_sum_ne fun i j ↦ spnBasisX n i j B A * spnBasisX n j i D C,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      sum_diag_add_ne i fun j ↦ spnBasisX n i j B A * spnBasisX n j i D C
  have hYU : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (spnBasisY n i j B A * spnBasisYNeg n i j D C +
          spnBasisYNeg n i j B A * spnBasisY n i j D C) +
      2 * ∑ i : Fin n, (spnBasisU n i B A * spnBasisUNeg n i D C +
          spnBasisUNeg n i B A * spnBasisU n i D C) =
      (1 / 2 : ℂ) * ∑ i : Fin n, ∑ j : Fin n,
        (spnBasisY n i j B A * spnBasisYNeg n i j D C +
          spnBasisYNeg n i j B A * spnBasisY n i j D C) := by
    let G (i j : Fin n) : ℂ := spnBasisY n i j B A * spnBasisYNeg n i j D C +
      spnBasisYNeg n i j B A * spnBasisY n i j D C
    have hG : ∀ i j, G j i = G i j := fun i j ↦ by simp only [G, spnBasisY, spnBasisYNeg, add_comm]
    have hne : 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), G i j =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j), G i j := by
      rw [← sum_lt_add_symm_eq_sum_ne G, two_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦
        (Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun j _ ↦ by rw [hG i j]))
    have hdiag (i : Fin n) : 4 * (spnBasisU n i B A * spnBasisUNeg n i D C +
        spnBasisUNeg n i B A * spnBasisU n i D C) = G i i := by
      simp only [G, spnBasisY, spnBasisYNeg, spnBasisU, spnBasisUNeg, Matrix.add_apply]; ring
    have hall : 2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), G i j +
        2 * ∑ i : Fin n, (spnBasisU n i B A * spnBasisUNeg n i D C +
          spnBasisUNeg n i B A * spnBasisU n i D C)) = ∑ i : Fin n, ∑ j : Fin n, G i j := by
      rw [mul_add, hne, ← mul_assoc, show (2 : ℂ) * 2 = 4 by norm_num, Finset.mul_sum]
      simp_rw [hdiag, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (add_comm _ _).trans (sum_diag_add_ne i (G i))
    linear_combination (1 / 2 : ℂ) * hall
  have hsplit : casimirLeftTensor n B A D C =
      (∑ i : Fin n, ∑ j : Fin n, spnBasisX n i j B A * spnBasisX n j i D C) +
      (1 / 2 : ℂ) * ∑ i : Fin n, ∑ j : Fin n,
        (spnBasisY n i j B A * spnBasisYNeg n i j D C +
          spnBasisYNeg n i j B A * spnBasisY n i j D C) := by
    rw [← hHX, ← hYU, casimirLeftTensor]
    simp only [Finset.sum_add_distrib, add_assoc, add_left_comm, add_comm]
  rw [hsplit, sum_spnBasisX_mul, sum_spnBasisY_mul]
  rcases B with b | b <;> rcases A with a | a <;> rcases D with d | d <;> rcases C with c | c <;>
    simp only [quatSympJ_apply_inl_inl, quatSympJ_apply_inl_inr, quatSympJ_apply_inr_inl,
      quatSympJ_apply_inr_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_and,
      ↓reduceIte, mul_zero, zero_mul, sub_zero, add_zero, zero_add, ite_and_zero, neg_ite,
      neg_zero] <;>
    (split_ifs <;> ring)

private lemma casimirLeftMatrix_sum (n : ℕ) :
    ∑ i : Fin n, spnBasisH n i * spnBasisH n i +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (spnBasisX n i j * spnBasisXNeg n i j + spnBasisXNeg n i j * spnBasisX n i j +
         spnBasisY n i j * spnBasisYNeg n i j + spnBasisYNeg n i j * spnBasisY n i j) +
      (2 : ℂ) • ∑ i : Fin n, (spnBasisU n i * spnBasisUNeg n i + spnBasisUNeg n i * spnBasisU n i) =
      ((2 * n + 1 : ℂ) • 1) := by
  ext B C
  have hlhs : (∑ i : Fin n, spnBasisH n i * spnBasisH n i +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (spnBasisX n i j * spnBasisXNeg n i j + spnBasisXNeg n i j * spnBasisX n i j +
         spnBasisY n i j * spnBasisYNeg n i j + spnBasisYNeg n i j * spnBasisY n i j) +
      (2 : ℂ) • ∑ i : Fin n,
        (spnBasisU n i * spnBasisUNeg n i + spnBasisUNeg n i * spnBasisU n i)) B C =
      ∑ A : Fin n ⊕ Fin n, casimirLeftTensor n B A A C := by
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, casimirLeftTensor, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · exact Finset.sum_comm
      · have hswap (F : Fin n → Fin n → (Fin n ⊕ Fin n) → ℂ) :
            (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
              ∑ A : Fin n ⊕ Fin n, F i j A) =
            ∑ A : Fin n ⊕ Fin n, ∑ i : Fin n,
              ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), F i j A :=
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
        congr 1
        · congr 1
          · congr 1
            · exact hswap _
            · exact hswap _
          · exact hswap _
        · exact hswap _
    · rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      symm
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_comm
  rw [hlhs]; simp_rw [casimirLeftTensor_eq, Finset.sum_sub_distrib, and_true]
  have h1 : (∑ _A : Fin n ⊕ Fin n, if B = C then (1 : ℂ) else 0) =
      if B = C then (2 * n : ℂ) else 0 := by
    by_cases hBC : B = C <;> simp [hBC, Fintype.card_sum]; ring
  have h2 : ∑ A : Fin n ⊕ Fin n, quatSympJ (Fin n) B A * quatSympJ (Fin n) A C =
      (-1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) B C := by
    rw [← Matrix.mul_apply, quatSympJ_mul_self]
  rw [h1, h2, Matrix.neg_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma quatLieActionRight_one {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionRight 1 f q = quatEuler 0 f q + quatEuler 1 f q := by
  simp [quatLieActionRight_def, Matrix.one_apply, quatEuler_def, Fin.sum_univ_two,
    Finset.sum_add_distrib]

private lemma quatLieActionLeft_one {n : ℕ} (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ)
    (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionLeft 1 f q = quatEuler 0 f q + quatEuler 1 f q := by
  simp [quatLieActionLeft_def, Matrix.one_apply, quatEuler_def, Fin.sum_univ_two,
    Finset.sum_add_distrib]

private lemma quatEuler_quatEuler_eq {n : ℕ} (A' B' : Fin 2)
    {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ} {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hf : ContDiffAt ℝ 2 f q) : quatEuler A' (quatEuler B' f) q =
      (if A' = B' then quatEuler A' f q else 0) + ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n,
        quatComplexCoord n q (A, A') * quatComplexCoord n q (B, B') *
          quatWirtinger (fun x ↦ quatWirtinger f x B B') q A A' := by
  have hd (B : Fin n ⊕ Fin n) : DifferentiableAt ℝ
      (fun x ↦ quatComplexCoord n x (B, B') * quatWirtinger f x B B') q :=
    (differentiableAt_quatComplexCoord q B B').fun_mul (differentiableAt_quatWirtinger hf B B')
  have hW (A : Fin n ⊕ Fin n) : quatWirtinger (quatEuler B' f) q A A' =
      (if A' = B' then quatWirtinger f q A B' else 0) + ∑ B : Fin n ⊕ Fin n,
        quatComplexCoord n q (B, B') * quatWirtinger (fun x ↦ quatWirtinger f x B B') q A A' := by
    rw [funext (quatEuler_def B' f), quatWirtinger_sum Finset.univ _ (fun B _ ↦ hd B)]
    simp_rw [quatWirtinger_coord_mul_wirtinger hf, Finset.sum_add_distrib]
    congr 1; simp [ite_and_zero]
  simp_rw [quatEuler_def, hW, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · split_ifs with h <;> simp [h]
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma quatSymQuad_eq_sympD_add {n : ℕ} {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f q) :
    quatSymQuad f q = 2 * quatSympD f q +
      (∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, quatComplexCoord n q (A, 0) *
          quatComplexCoord n q (B, 0) * quatWirtinger (fun x ↦ quatWirtinger f x B 0) q A 0 +
       ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, quatComplexCoord n q (A, 1) *
          quatComplexCoord n q (B, 1) * quatWirtinger (fun x ↦ quatWirtinger f x B 1) q A 1) := by
  have h01 : ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, quatComplexCoord n q (A, 0) *
      quatComplexCoord n q (B, 1) * quatWirtinger (fun x ↦ quatWirtinger f x B 0) q A 1 =
      quatSympD f q := by
    rw [quatSympD_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
    rw [quatWirtinger_comm hf A B 0 1]; ring
  simp only [quatSymQuad, Fin.sum_univ_two, Finset.sum_add_distrib, h01, ← quatSympD_def]; ring

/-- Radial second-order Euler identity expressing `quatRadialEulerSq` in terms of $R^{0'}$ and
$R^{1'}$. -/
theorem quatRadialEulerSq_eq {n : ℕ} {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f q) :
    quatRadialEulerSq f q =
      quatEuler 0 (quatEuler 0 f) q - quatEuler 0 f q +
      quatEuler 1 (quatEuler 1 f) q - quatEuler 1 f q +
      quatEuler 0 (quatEuler 1 f) q + quatEuler 1 (quatEuler 0 f) q := by
  have h00 := quatEuler_quatEuler_eq 0 0 hf
  have h11 := quatEuler_quatEuler_eq 1 1 hf
  have h01 := quatEuler_quatEuler_eq 0 1 hf
  have h10 := quatEuler_quatEuler_eq 1 0 hf
  simp only [↓reduceIte, zero_ne_one, one_ne_zero, zero_add] at h00 h11 h01 h10
  simp only [quatRadialEulerSq, Fin.sum_univ_two, Finset.sum_add_distrib]
  linear_combination -h00 - h11 - h01 - h10

private lemma sum2_ite_eq_left {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [AddCommMonoid γ] (a : α) (b : β) (f : α → β → γ) :
    (∑ x : α, ∑ y : β, if a = x then if y = b then f x y else 0 else 0) = f a b := by
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- Quadratic-invariant decomposition of $\Delta^R$. -/
theorem quatCasimirRight_eq_symQuad {n : ℕ} {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f q) :
    quatCasimirRight f q = 2 * quatSymQuad f q - quatRadialEulerSq f q +
      3 * (quatEuler 0 f q + quatEuler 1 f q) := by
  rw [quatCasimirRight, quatLieActionRight_quatLieActionRight _ _ hf,
    quatLieActionRight_quatLieActionRight _ _ hf, quatLieActionRight_quatLieActionRight _ _ hf]
  have h1 : quatLieActionRight (sl2BasisH * sl2BasisH) f q +
      2 * (quatLieActionRight (sl2BasisU * sl2BasisUNeg) f q +
        quatLieActionRight (sl2BasisUNeg * sl2BasisU) f q) =
      3 * (quatEuler 0 f q + quatEuler 1 f q) := by
    rw [← quatLieActionRight_add_left, ← quatLieActionRight_smul_left,
      ← quatLieActionRight_add_left, casimirRightMatrix_sum, quatLieActionRight_smul_left,
      quatLieActionRight_one]
  have h2 : quatLieActionRightQuad sl2BasisH sl2BasisH f q +
      2 * (quatLieActionRightQuad sl2BasisU sl2BasisUNeg f q +
        quatLieActionRightQuad sl2BasisUNeg sl2BasisU f q) =
      2 * quatSymQuad f q - quatRadialEulerSq f q := by
    have hq : quatLieActionRightQuad sl2BasisH sl2BasisH f q +
        2 * (quatLieActionRightQuad sl2BasisU sl2BasisUNeg f q +
          quatLieActionRightQuad sl2BasisUNeg sl2BasisU f q) =
        ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, ∑ A' : Fin 2, ∑ B' : Fin 2,
          ∑ C' : Fin 2, ∑ D' : Fin 2, quatComplexCoord n q (A, B') * quatComplexCoord n q (B, D') *
            casimirRightTensor B' A' D' C' *
              quatWirtinger (fun x ↦ quatWirtinger f x B C') q A A' := by
      simp only [quatLieActionRightQuad, casimirRightTensor, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact sum6_congr fun _ _ _ _ _ _ ↦ by ring
    rw [hq]; simp only [casimirRightTensor_eq, mul_sub, sub_mul, Finset.sum_sub_distrib,
      ite_and_zero, mul_ite, ite_mul, mul_zero, zero_mul, sum2_ite_eq_left]
    congr 1
    · rw [quatSymQuad]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          ring)
    · rw [quatRadialEulerSq]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun A' _ ↦ by
          rcases fin2_eq A' with rfl | rfl <;>
            (simp only [Fin.sum_univ_two, zero_ne_one, one_ne_zero, ↓reduceIte]; ring)
  change (_ + _ + 2 * ((_ + _) + (_ + _))) = _
  change _ = 2 * quatSymQuad f q - quatRadialEulerSq f q at h2
  simp only [quatLieActionRightQuad] at h2; linear_combination h1 + h2

/-- Explicit formula for the $\mathrm{Sp}(1)$ Casimir operator on a $C^2$ function:
$\Delta^R f(q) = 4\mathfrak{D}f(q) + (R^{0'} - R^{1'})^2 f(q) + 2(R^{0'} + R^{1'}) f(q)$. -/
theorem quatCasimirRight_eq {n : ℕ} {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f q) :
    quatCasimirRight f q = 4 * quatSympD f q +
      (quatEuler 0 (quatEuler 0 f) q - quatEuler 0 (quatEuler 1 f) q -
       quatEuler 1 (quatEuler 0 f) q + quatEuler 1 (quatEuler 1 f) q) +
      2 * (quatEuler 0 f q + quatEuler 1 f q) := by
  have h00 := quatEuler_quatEuler_eq 0 0 hf
  have h11 := quatEuler_quatEuler_eq 1 1 hf
  simp only [↓reduceIte] at h00 h11
  rw [quatCasimirRight_eq_symQuad hf, quatSymQuad_eq_sympD_add hf, quatRadialEulerSq_eq hf]
  linear_combination -2 * h00 - 2 * h11

private lemma sum_quatLieActionLeft {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    ∑ x ∈ s, quatLieActionLeft (g x) f q = quatLieActionLeft (∑ x ∈ s, g x) f q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, Finset.sum_insert ha, quatLieActionLeft_add_left]

private noncomputable def quatCasimirLeftQuad {n : ℕ}
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : ℂ :=
  ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, ∑ C : Fin n ⊕ Fin n, ∑ D : Fin n ⊕ Fin n,
    ∑ A' : Fin 2, ∑ C' : Fin 2,
      casimirLeftTensor n B A D C * quatComplexCoord n q (B, A') *
        quatComplexCoord n q (D, C') * quatWirtinger (fun x ↦ quatWirtinger f x C C') q A A'

private lemma quatCasimirLeftQuad_eq_sum {n : ℕ}
    (f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    ∑ i : Fin n, quatLieActionLeftQuad (spnBasisH n i) (spnBasisH n i) f q +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (quatLieActionLeftQuad (spnBasisX n i j) (spnBasisXNeg n i j) f q +
         quatLieActionLeftQuad (spnBasisXNeg n i j) (spnBasisX n i j) f q +
         quatLieActionLeftQuad (spnBasisY n i j) (spnBasisYNeg n i j) f q +
         quatLieActionLeftQuad (spnBasisYNeg n i j) (spnBasisY n i j) f q) +
      2 * ∑ i : Fin n, (quatLieActionLeftQuad (spnBasisU n i) (spnBasisUNeg n i) f q +
        quatLieActionLeftQuad (spnBasisUNeg n i) (spnBasisU n i) f q) =
      quatCasimirLeftQuad f q := by
  have hstSingle {a b c d : Fin n ⊕ Fin n} :
      star (Matrix.single a b (1 : ℂ) c d) = Matrix.single a b (1 : ℂ) c d := by
    simp only [Matrix.single_apply]; split_ifs <;> simp
  have hstH (i : Fin n) (B A : Fin n ⊕ Fin n) :
      star (spnBasisH n i B A) = spnBasisH n i B A := by
    simp only [spnBasisH, Matrix.sub_apply, star_sub, hstSingle]
  have hstX (i j : Fin n) (B A : Fin n ⊕ Fin n) :
      star (spnBasisX n i j B A) = spnBasisX n i j B A := by
    simp only [spnBasisX, Matrix.sub_apply, star_sub, hstSingle]
  have hstXNeg (i j : Fin n) (B A : Fin n ⊕ Fin n) :
      star (spnBasisXNeg n i j B A) = spnBasisXNeg n i j B A := hstX j i B A
  have hstY (i j : Fin n) (B A : Fin n ⊕ Fin n) :
      star (spnBasisY n i j B A) = spnBasisY n i j B A := by
    simp only [spnBasisY, Matrix.add_apply, star_add, hstSingle]
  have hstYNeg (i j : Fin n) (B A : Fin n ⊕ Fin n) :
      star (spnBasisYNeg n i j B A) = spnBasisYNeg n i j B A := by
    simp only [spnBasisYNeg, Matrix.add_apply, star_add, hstSingle]
  have hstU (i : Fin n) (B A : Fin n ⊕ Fin n) :
      star (spnBasisU n i B A) = spnBasisU n i B A := hstSingle
  have hstUNeg (i : Fin n) (B A : Fin n ⊕ Fin n) :
      star (spnBasisUNeg n i B A) = spnBasisUNeg n i B A := hstSingle
  have h1 : ∑ i : Fin n, quatLieActionLeftQuad (spnBasisH n i) (spnBasisH n i) f q =
      ∑ A, ∑ B, ∑ C, ∑ D, ∑ A', ∑ C',
        ∑ i : Fin n, spnBasisH n i B A * spnBasisH n i D C * quatComplexCoord n q (B, A') *
          quatComplexCoord n q (D, C') * quatWirtinger (fun x ↦ quatWirtinger f x C C') q A A' := by
    simp only [quatLieActionLeftQuad, hstH]
    exact sum6_swap_outer Finset.univ _
  have h2 : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (quatLieActionLeftQuad (spnBasisX n i j) (spnBasisXNeg n i j) f q +
         quatLieActionLeftQuad (spnBasisXNeg n i j) (spnBasisX n i j) f q +
         quatLieActionLeftQuad (spnBasisY n i j) (spnBasisYNeg n i j) f q +
         quatLieActionLeftQuad (spnBasisYNeg n i j) (spnBasisY n i j) f q) =
      ∑ A, ∑ B, ∑ C, ∑ D, ∑ A', ∑ C',
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          (spnBasisX n i j B A * spnBasisXNeg n i j D C +
            spnBasisXNeg n i j B A * spnBasisX n i j D C +
            spnBasisY n i j B A * spnBasisYNeg n i j D C +
            spnBasisYNeg n i j B A * spnBasisY n i j D C) *
          quatComplexCoord n q (B, A') * quatComplexCoord n q (D, C') *
          quatWirtinger (fun x ↦ quatWirtinger f x C C') q A A' := by
    simp only [quatLieActionLeftQuad, hstX, hstXNeg, hstY, hstYNeg, ← Finset.sum_add_distrib]
    rw [show (∑ x : Fin n, ∑ x_1 ∈ Finset.univ.filter (fun j ↦ x < j), ∑ A, ∑ B, ∑ C, ∑ D,
        ∑ A', ∑ C', _) = ∑ x : Fin n, ∑ A, ∑ B, ∑ C, ∑ D, ∑ A', ∑ C',
        ∑ x_1 ∈ Finset.univ.filter (fun j ↦ x < j), _ from
      Finset.sum_congr rfl fun i _ ↦ sum6_swap_outer _ _, sum6_swap_outer Finset.univ _]
    exact sum6_congr fun _ _ _ _ _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : 2 * ∑ i : Fin n, (quatLieActionLeftQuad (spnBasisU n i) (spnBasisUNeg n i) f q +
        quatLieActionLeftQuad (spnBasisUNeg n i) (spnBasisU n i) f q) =
      ∑ A, ∑ B, ∑ C, ∑ D, ∑ A', ∑ C', ∑ i : Fin n, 2 *
        (spnBasisU n i B A * spnBasisUNeg n i D C + spnBasisUNeg n i B A * spnBasisU n i D C) *
        quatComplexCoord n q (B, A') * quatComplexCoord n q (D, C') *
        quatWirtinger (fun x ↦ quatWirtinger f x C C') q A A' := by
    simp only [quatLieActionLeftQuad, hstU, hstUNeg, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact (sum6_swap_outer Finset.univ _).trans
      (sum6_congr fun _ _ _ _ _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [h1, h2, h3, ← Finset.sum_add_distrib]; simp_rw [← Finset.sum_add_distrib]
  rw [quatCasimirLeftQuad]
  exact sum6_congr fun _ _ _ _ _ _ ↦ by
    simp only [casimirLeftTensor, Finset.sum_mul, Finset.mul_sum, add_mul, ← Finset.sum_add_distrib]

private lemma sum4_ite_eq_left {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [AddCommMonoid ε] (a : α) (b : β) (f : α → β → γ → δ → ε) :
    (∑ x : α, ∑ y : β, ∑ z : γ, ∑ w : δ, if a = x then if y = b then f x y z w else 0 else 0) =
    ∑ z : γ, ∑ w : δ, f a b z w := by simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

private lemma quatCasimirLeftQuad_eq {n : ℕ} {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f q) :
    quatCasimirLeftQuad f q = quatSymQuad f q - (((‖q‖ ^ 2 : ℝ) : ℂ) / 2) * Δ f q := by
  have hJ10 : ∑ A : Fin n ⊕ Fin n, ∑ C : Fin n ⊕ Fin n, quatSympJ (Fin n) A C *
      quatWirtinger (fun x ↦ quatWirtinger f x C 0) q A 1 = -(Δ f q / 4) := by
    rw [laplacian_complex_eq_four_sum_quatWirtinger hf,
      mul_div_cancel_left₀ _ (by norm_num : (4 : ℂ) ≠ 0), ← Finset.sum_neg_distrib,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hJt : quatSympJ (Fin n) A C = -quatSympJ (Fin n) C A := by
      rw [← Matrix.transpose_apply (M := quatSympJ (Fin n)), quatSympJ_transpose, Matrix.neg_apply]
    rw [hJt, quatWirtinger_comm hf C A 0 1, neg_mul]
  rw [quatCasimirLeftQuad]
  simp only [casimirLeftTensor_eq, sub_mul, Finset.sum_sub_distrib, ite_and_zero, ite_mul,
    zero_mul, one_mul]
  congr 1
  · rw [quatSymQuad, Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun A _ ↦ ?_
    rw [sum4_ite_eq_left B A]
    exact Finset.sum_congr rfl fun A' _ ↦ Finset.sum_congr rfl fun B' _ ↦
      by rw [quatWirtinger_comm hf A B A' B']
  · have hfac : ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, ∑ C : Fin n ⊕ Fin n,
        ∑ D : Fin n ⊕ Fin n, ∑ A' : Fin 2, ∑ C' : Fin 2,
        quatSympJ (Fin n) B D * quatSympJ (Fin n) A C * quatComplexCoord n q (B, A') *
          quatComplexCoord n q (D, C') * quatWirtinger (fun x ↦ quatWirtinger f x C C') q A A' =
        ∑ A' : Fin 2, ∑ C' : Fin 2,
          (∑ B : Fin n ⊕ Fin n, ∑ D : Fin n ⊕ Fin n, quatComplexCoord n q (B, A') *
            quatSympJ (Fin n) B D * quatComplexCoord n q (D, C')) *
          (∑ A : Fin n ⊕ Fin n, ∑ C : Fin n ⊕ Fin n, quatSympJ (Fin n) A C *
            quatWirtinger (fun x ↦ quatWirtinger f x C C') q A A') := by
      have hcomm4 (F : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) →
          (Fin n ⊕ Fin n) → Fin 2 → ℂ) :
          (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b, F a₁ a₂ a₃ a₄ b) =
            ∑ b, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b := by
        calc (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b, F a₁ a₂ a₃ a₄ b)
            = ∑ a₁, ∑ a₂, ∑ a₃, ∑ b, ∑ a₄, F a₁ a₂ a₃ a₄ b :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ a₁, ∑ a₂, ∑ b, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ a₁, ∑ b, ∑ a₂, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ b, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b := Finset.sum_comm
      refine (hcomm4 _).trans ((Finset.sum_congr rfl fun _ _ ↦ hcomm4 _).trans ?_)
      symm; simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A' _ ↦ Finset.sum_congr rfl fun C' _ ↦
        Finset.sum_congr rfl fun A _ ↦ ?_
      have hLHS : (∑ C : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, ∑ D : Fin n ⊕ Fin n,
          quatComplexCoord n q (B, A') * quatSympJ (Fin n) B D * quatComplexCoord n q (D, C') *
            (quatSympJ (Fin n) A C *
              quatWirtinger (fun x ↦ quatWirtinger f x C C') q A A')) =
          ∑ B : Fin n ⊕ Fin n, ∑ C : Fin n ⊕ Fin n, ∑ D : Fin n ⊕ Fin n,
            quatComplexCoord n q (B, A') * quatSympJ (Fin n) B D * quatComplexCoord n q (D, C') *
              (quatSympJ (Fin n) A C *
                quatWirtinger (fun x ↦ quatWirtinger f x C C') q A A') :=
        Finset.sum_comm
      exact hLHS.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hfac]
    simp only [quatComplexCoord_symp_norm_sq, Fin.sum_univ_two, sympSign2_zero_zero,
      sympSign2_zero_one, sympSign2_one_zero, sympSign2_one_one, zero_mul, one_mul, neg_one_mul,
      zero_add, add_zero, hJ10]
    rw [laplacian_complex_eq_four_sum_quatWirtinger hf]; ring

/-- Quadratic-invariant decomposition of $\Delta^L$. -/
theorem quatCasimirLeft_eq_symQuad {n : ℕ} {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f q) :
    quatCasimirLeft f q = -(((‖q‖ ^ 2 : ℝ) : ℂ) / 2) * Δ f q + quatSymQuad f q +
      (2 * n + 1 : ℂ) * (quatEuler 0 f q + quatEuler 1 f q) := by
  have hcomp (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
      quatLieActionLeft M (quatLieActionLeft N f) q =
        quatLieActionLeftQuad M N f q + quatLieActionLeft (M * N) f q :=
    quatLieActionLeft_quatLieActionLeft M N hf
  have hsplit : quatCasimirLeft f q =
      (∑ i : Fin n, quatLieActionLeftQuad (spnBasisH n i) (spnBasisH n i) f q +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          (quatLieActionLeftQuad (spnBasisX n i j) (spnBasisXNeg n i j) f q +
           quatLieActionLeftQuad (spnBasisXNeg n i j) (spnBasisX n i j) f q +
           quatLieActionLeftQuad (spnBasisY n i j) (spnBasisYNeg n i j) f q +
           quatLieActionLeftQuad (spnBasisYNeg n i j) (spnBasisY n i j) f q) +
        2 * ∑ i : Fin n, (quatLieActionLeftQuad (spnBasisU n i) (spnBasisUNeg n i) f q +
          quatLieActionLeftQuad (spnBasisUNeg n i) (spnBasisU n i) f q)) +
      (∑ i : Fin n, quatLieActionLeft (spnBasisH n i * spnBasisH n i) f q +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          (quatLieActionLeft (spnBasisX n i j * spnBasisXNeg n i j) f q +
           quatLieActionLeft (spnBasisXNeg n i j * spnBasisX n i j) f q +
           quatLieActionLeft (spnBasisY n i j * spnBasisYNeg n i j) f q +
           quatLieActionLeft (spnBasisYNeg n i j * spnBasisY n i j) f q) +
        2 * ∑ i : Fin n, (quatLieActionLeft (spnBasisU n i * spnBasisUNeg n i) f q +
          quatLieActionLeft (spnBasisUNeg n i * spnBasisU n i) f q)) := by
    rw [quatCasimirLeft]
    simp_rw [hcomp]
    simp only [Finset.sum_add_distrib, mul_add]
    ring
  have h1 : ∑ i : Fin n, quatLieActionLeft (spnBasisH n i * spnBasisH n i) f q +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (quatLieActionLeft (spnBasisX n i j * spnBasisXNeg n i j) f q +
         quatLieActionLeft (spnBasisXNeg n i j * spnBasisX n i j) f q +
         quatLieActionLeft (spnBasisY n i j * spnBasisYNeg n i j) f q +
         quatLieActionLeft (spnBasisYNeg n i j * spnBasisY n i j) f q) +
      2 * ∑ i : Fin n, (quatLieActionLeft (spnBasisU n i * spnBasisUNeg n i) f q +
        quatLieActionLeft (spnBasisUNeg n i * spnBasisU n i) f q) =
      (2 * n + 1 : ℂ) * (quatEuler 0 f q + quatEuler 1 f q) := by
    have h2s : (2 : ℂ) * ∑ i : Fin n, (quatLieActionLeft (spnBasisU n i * spnBasisUNeg n i) f q +
        quatLieActionLeft (spnBasisUNeg n i * spnBasisU n i) f q) =
        quatLieActionLeft ((2 : ℂ) • ∑ i : Fin n,
          (spnBasisU n i * spnBasisUNeg n i + spnBasisUNeg n i * spnBasisU n i)) f q := by
      rw [quatLieActionLeft_smul_left, star_ofNat]
      simp_rw [← quatLieActionLeft_add_left, ← sum_quatLieActionLeft]
    rw [h2s]
    simp_rw [← quatLieActionLeft_add_left]
    rw [sum_quatLieActionLeft, Finset.sum_congr rfl fun _ _ ↦ sum_quatLieActionLeft _ _ f q,
      sum_quatLieActionLeft, ← quatLieActionLeft_add_left, ← quatLieActionLeft_add_left,
      casimirLeftMatrix_sum, quatLieActionLeft_smul_left, star_add, star_mul', star_natCast,
      star_ofNat, star_one, quatLieActionLeft_one]
  have hQ := (quatCasimirLeftQuad_eq_sum f q).trans (quatCasimirLeftQuad_eq hf)
  rw [hsplit, hQ, h1]; ring

/-- Explicit formula for the $\mathrm{Sp}(n)$ Casimir operator on a $C^2$ function:
$\Delta^L f(q) = -\frac{\|q\|^2}{2}\Delta_0 f(q) + 2\mathfrak{D}f(q) +
(R^{0'})^2 f(q) + (R^{1'})^2 f(q) + 2n(R^{0'} + R^{1'}) f(q)$. -/
theorem quatCasimirLeft_eq {n : ℕ} {f : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) → ℂ}
    {q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f q) :
    quatCasimirLeft f q = -(((‖q‖ ^ 2 : ℝ) : ℂ) / 2) * Δ f q + 2 * quatSympD f q +
      quatEuler 0 (quatEuler 0 f) q + quatEuler 1 (quatEuler 1 f) q +
      2 * (n : ℂ) * (quatEuler 0 f q + quatEuler 1 f q) := by
  have h00 := quatEuler_quatEuler_eq 0 0 hf
  have h11 := quatEuler_quatEuler_eq 1 1 hf
  simp only [↓reduceIte] at h00 h11
  rw [quatCasimirLeft_eq_symQuad hf, quatSymQuad_eq_sympD_add hf]
  linear_combination -h00 - h11

end LieRepresentation

/-! ### 3. Polynomial Lie Algebra Actions and Casimir Operators -/

section PolynomialCasimir

/-- Formal polynomial left Lie algebra action $\pi_{\mathrm{poly}}(M)$ on
`MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ`. -/
noncomputable def quatPolyLieLeft {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ :=
  ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, ∑ A' : Fin 2,
    MvPolynomial.C (star (M B A)) * MvPolynomial.X (B, A') * quatPolyWirtinger A A' P

theorem quatPolyLieLeft_def {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) : quatPolyLieLeft M P =
      ∑ A : Fin n ⊕ Fin n, ∑ B : Fin n ⊕ Fin n, ∑ A' : Fin 2,
        MvPolynomial.C (star (M B A)) * MvPolynomial.X (B, A') * quatPolyWirtinger A A' P := (rfl)

/-- Formal polynomial right Lie algebra action $\pi_{\mathrm{poly}}(N)$ on
`MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ`. -/
noncomputable def quatPolyLieRight {n : ℕ} (N : Matrix (Fin 2) (Fin 2) ℂ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ :=
  ∑ A : Fin n ⊕ Fin n, ∑ A' : Fin 2, ∑ B' : Fin 2,
    MvPolynomial.X (A, B') * MvPolynomial.C (N B' A') * quatPolyWirtinger A A' P

theorem quatPolyLieRight_def {n : ℕ} (N : Matrix (Fin 2) (Fin 2) ℂ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) : quatPolyLieRight N P =
      ∑ A : Fin n ⊕ Fin n, ∑ A' : Fin 2, ∑ B' : Fin 2,
        MvPolynomial.X (A, B') * MvPolynomial.C (N B' A') * quatPolyWirtinger A A' P := (rfl)

/-- Formal polynomial $\mathrm{Sp}(n)$ Casimir operator $\Delta^L_{\mathrm{poly}}$. -/
noncomputable def quatPolyCasimirLeft {n : ℕ}
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ :=
  ∑ i : Fin n, quatPolyLieLeft (spnBasisH n i) (quatPolyLieLeft (spnBasisH n i) P) +
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
    (quatPolyLieLeft (spnBasisX n i j) (quatPolyLieLeft (spnBasisXNeg n i j) P) +
     quatPolyLieLeft (spnBasisXNeg n i j) (quatPolyLieLeft (spnBasisX n i j) P) +
     quatPolyLieLeft (spnBasisY n i j) (quatPolyLieLeft (spnBasisYNeg n i j) P) +
     quatPolyLieLeft (spnBasisYNeg n i j) (quatPolyLieLeft (spnBasisY n i j) P)) +
  2 * ∑ i : Fin n,
    (quatPolyLieLeft (spnBasisU n i) (quatPolyLieLeft (spnBasisUNeg n i) P) +
     quatPolyLieLeft (spnBasisUNeg n i) (quatPolyLieLeft (spnBasisU n i) P))

/-- Formal polynomial $\mathrm{Sp}(1)$ Casimir operator $\Delta^R_{\mathrm{poly}}$. -/
noncomputable def quatPolyCasimirRight {n : ℕ}
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ :=
  quatPolyLieRight sl2BasisH (quatPolyLieRight sl2BasisH P) +
  2 * (quatPolyLieRight sl2BasisU (quatPolyLieRight sl2BasisUNeg P) +
    quatPolyLieRight sl2BasisUNeg (quatPolyLieRight sl2BasisU P))

@[simp] theorem quatLieActionLeft_quatPolyEval {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionLeft M (quatPolyEval P) q = quatPolyEval (quatPolyLieLeft M P) q := by
  simp [quatLieActionLeft_def, quatPolyLieLeft_def, quatPolyEval_sum]

@[simp] theorem quatLieActionRight_quatPolyEval {n : ℕ} (N : Matrix (Fin 2) (Fin 2) ℂ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatLieActionRight N (quatPolyEval P) q = quatPolyEval (quatPolyLieRight N P) q := by
  simp [quatLieActionRight_def, quatPolyLieRight_def, quatPolyEval_sum]

@[simp] theorem quatCasimirLeft_quatPolyEval {n : ℕ}
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatCasimirLeft (quatPolyEval P) q = quatPolyEval (quatPolyCasimirLeft P) q := by
  have hL (M₁ M₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
      quatLieActionLeft M₁ (quatLieActionLeft M₂ (quatPolyEval P)) q =
        quatPolyEval (quatPolyLieLeft M₁ (quatPolyLieLeft M₂ P)) q := by
    rw [show quatLieActionLeft M₂ (quatPolyEval P) = quatPolyEval (quatPolyLieLeft M₂ P) from
      funext (quatLieActionLeft_quatPolyEval M₂ P), quatLieActionLeft_quatPolyEval]
  rw [quatCasimirLeft, quatPolyCasimirLeft, quatPolyEval_add, quatPolyEval_add,
    show (2 : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) = MvPolynomial.C 2 from
      (map_ofNat MvPolynomial.C 2).symm, quatPolyEval_mul, quatPolyEval_C]
  simp only [quatPolyEval_sum, quatPolyEval_add, hL]

@[simp] theorem quatCasimirRight_quatPolyEval {n : ℕ}
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatCasimirRight (quatPolyEval P) q = quatPolyEval (quatPolyCasimirRight P) q := by
  have hR (N₁ N₂ : Matrix (Fin 2) (Fin 2) ℂ) :
      quatLieActionRight N₁ (quatLieActionRight N₂ (quatPolyEval P)) q =
        quatPolyEval (quatPolyLieRight N₁ (quatPolyLieRight N₂ P)) q := by
    rw [show quatLieActionRight N₂ (quatPolyEval P) = quatPolyEval (quatPolyLieRight N₂ P) from
      funext (quatLieActionRight_quatPolyEval N₂ P), quatLieActionRight_quatPolyEval]
  rw [quatCasimirRight, quatPolyCasimirRight, quatPolyEval_add,
    show (2 : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) = MvPolynomial.C 2 from
      (map_ofNat MvPolynomial.C 2).symm, quatPolyEval_mul, quatPolyEval_C, quatPolyEval_add,
    hR, hR, hR]

/-- Evaluation-level $\mathrm{Sp}(1)$ Casimir identity on polynomials. -/
theorem quatPolyCasimirRight_eq {n : ℕ}
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatPolyEval (quatPolyCasimirRight P) q =
      quatPolyEval (4 * quatPolySympD P +
        (quatPolyEuler 0 (quatPolyEuler 0 P) - quatPolyEuler 0 (quatPolyEuler 1 P) -
         quatPolyEuler 1 (quatPolyEuler 0 P) + quatPolyEuler 1 (quatPolyEuler 1 P)) +
        2 * (quatPolyEuler 0 P + quatPolyEuler 1 P)) q := by
  have hE (A' B' : Fin 2) : quatEuler A' (quatEuler B' (quatPolyEval P)) q =
      quatPolyEval (quatPolyEuler A' (quatPolyEuler B' P)) q := by
    rw [show quatEuler B' (quatPolyEval P) = quatPolyEval (quatPolyEuler B' P) from
      funext (quatEuler_quatPolyEval B' P), quatEuler_quatPolyEval]
  rw [← quatCasimirRight_quatPolyEval,
    quatCasimirRight_eq (contDiff_quatPolyEval (k := 2) P).contDiffAt, quatSympD_quatPolyEval,
    hE, hE, hE, hE, quatEuler_quatPolyEval, quatEuler_quatPolyEval,
    show (2 : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) = MvPolynomial.C 2 from
      (map_ofNat MvPolynomial.C 2).symm,
    show (4 : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) = MvPolynomial.C 4 from
      (map_ofNat MvPolynomial.C 4).symm]
  simp only [quatPolyEval_add, quatPolyEval_sub, quatPolyEval_mul, quatPolyEval_C]

/-- Evaluation-level $\mathrm{Sp}(n)$ Casimir identity on polynomials. -/
theorem quatPolyCasimirLeft_eq {n : ℕ}
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatPolyEval (quatPolyCasimirLeft P) q =
      quatPolyEval (-(MvPolynomial.C (1 / 2 : ℂ) * quatPolyNormSq n * quatPolyLaplacian P) +
        2 * quatPolySympD P +
        quatPolyEuler 0 (quatPolyEuler 0 P) + quatPolyEuler 1 (quatPolyEuler 1 P) +
        MvPolynomial.C (2 * n : ℂ) * (quatPolyEuler 0 P + quatPolyEuler 1 P)) q := by
  have hE (A' B' : Fin 2) : quatEuler A' (quatEuler B' (quatPolyEval P)) q =
      quatPolyEval (quatPolyEuler A' (quatPolyEuler B' P)) q := by
    rw [show quatEuler B' (quatPolyEval P) = quatPolyEval (quatPolyEuler B' P) from
      funext (quatEuler_quatPolyEval B' P), quatEuler_quatPolyEval]
  rw [← quatCasimirLeft_quatPolyEval,
    quatCasimirLeft_eq (contDiff_quatPolyEval (k := 2) P).contDiffAt, laplacian_quatPolyEval,
    quatSympD_quatPolyEval, hE, hE, quatEuler_quatPolyEval, quatEuler_quatPolyEval,
    ← quatPolyEval_quatPolyNormSq,
    show (2 : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) = MvPolynomial.C 2 from
      (map_ofNat MvPolynomial.C 2).symm]
  simp only [quatPolyEval_add, quatPolyEval_neg, quatPolyEval_mul, quatPolyEval_C]; ring

end PolynomialCasimir

end PaperLib.Quaternion
