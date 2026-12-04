/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.GrassmannLocalization
public import PaperLib.Probability.RandomMatrix.Superspace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Parisi--Sourlas Super-Gaussian Regulator for Dyson Wishart Supermatrices

Elementary $(\gamma_1, \gamma_2)$ step block rectangular and Wick-rotated Wishart supermatrices,
their quadratic super-Gaussian regulator $Q = Q_{\mathrm{body}} + Q_{\mathrm{soul}}$,
Gaussian Lebesgue integral and integrability, top-degree Grassmann power of $Q_{\mathrm{soul}}$,
and exact Grassmann exponential $\exp(-t Q)$ with its $t$-derivative and Schwartz multiplier.

## Main definitions

* `ProbabilityTheory.dysonStepGrassmannRank`, `ProbabilityTheory.DysonStepBosonCoord`:
  Grassmann pair count $K_1 = \gamma_1 d + \gamma_2 c$ and bosonic coordinate space of an
  elementary $(\gamma_1, \gamma_2)$ step block.
* `ProbabilityTheory.rightChiIdx`, `ProbabilityTheory.rightZetaIdx`:
  Grassmann generator indices for the right step block inside $\mathrm{Fin}(K_0 + K_1)$.
* `ProbabilityTheory.dysonStepRectSupermatrix`, `ProbabilityTheory.dysonStepWishartSupermatrix`:
  elementary $(\gamma_1, \gamma_2)$ rectangular and Wick-rotated Wishart supermatrices over
  $\Lambda_{2(K_0 + K_1)}$.
* `ProbabilityTheory.dysonStepQBody`, `ProbabilityTheory.dysonStepQSoul`,
  `ProbabilityTheory.dysonStepQQuad`, `ProbabilityTheory.dysonStepExpNeg`:
  bosonic quadratic form, Grassmann quadratic form, combined quadratic regulator $Q$, and
  exact Grassmann exponential $\exp(-t Q)$.
* `ProbabilityTheory.schwartzSuperMulExpNeg`:
  pointwise right multiplication of a `SchwartzSuperfunction` by $\exp(-t Q)$ for $t \ge 0$.

## References

* G. Parisi and N. Sourlas, *Random Magnetic Fields, Supersymmetry, and Negative Dimensions*,
  Phys. Rev. Lett. **43** (1979), 744--745, doi:10.1103/physrevlett.43.744.
* F. Constantinescu, *The supersymmetric transfer matrix for linear chains with nondiagonal
  disorder*, J. Stat. Phys. **50** (1988), 1167--1177, doi:10.1007/bf01019159.
* M. Kieburg, H. Kohler, and T. Guhr, *Integration of Grassmann variables over invariant functions
  on flat superspaces*, J. Math. Phys. **50** (2009), 013528, doi:10.1063/1.3049630.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Superalgebra PaperLib.Superalgebra
open scoped BigOperators ContDiff ExteriorAlgebra Matrix Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Elementary Step Block Indices, Supermatrices, and Quadratic Regulator -/

/-- Grassmann pair count `K₁ = γ₁ d + γ₂ c` of an elementary `(γ₁, γ₂)` step block. -/
abbrev dysonStepGrassmannRank (β : DysonIndex) (c d : ℕ) : ℕ :=
  β.gamma1 * d + β.gamma2 * c

/-- Bosonic coordinate space of an elementary `(γ₁, γ₂)` step block. -/
abbrev DysonStepBosonCoord (β : DysonIndex) (c d : ℕ) : Type :=
  DysonRectBosonCoord β β.gamma1 β.gamma2 c d

/-- Right-block Grassmann index for `χ_{m, n}` (`m : Fin γ₁`, `n : Fin d`) inside
`Fin (K₀ + K₁)`. -/
def rightChiIdx (β : DysonIndex) (K₀ c d : ℕ) (m : Fin β.gamma1) (n : Fin d) :
    Fin (K₀ + dysonStepGrassmannRank β c d) :=
  finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl (finProdFinEquiv (m, n)))))

/-- Right-block Grassmann index for `ζ_{m, n}` (`m : Fin γ₂`, `n : Fin c`) inside
`Fin (K₀ + K₁)`. -/
def rightZetaIdx (β : DysonIndex) (K₀ c d : ℕ) (m : Fin β.gamma2) (n : Fin c) :
    Fin (K₀ + dysonStepGrassmannRank β c d) :=
  finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr (finProdFinEquiv (m, n)))))

theorem rightChiIdx_def (β : DysonIndex) (K₀ c d : ℕ) (m : Fin β.gamma1) (n : Fin d) :
    rightChiIdx β K₀ c d m n =
      finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl (finProdFinEquiv (m, n))))) := by
  rfl

theorem rightZetaIdx_def (β : DysonIndex) (K₀ c d : ℕ) (m : Fin β.gamma2) (n : Fin c) :
    rightZetaIdx β K₀ c d m n =
      finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr (finProdFinEquiv (m, n))))) := by
  rfl

theorem rightChiIdx_ne_rightZetaIdx (β : DysonIndex) (K₀ c d : ℕ)
    (m₁ : Fin β.gamma1) (n₁ : Fin d) (m₂ : Fin β.gamma2) (n₂ : Fin c) :
    rightChiIdx β K₀ c d m₁ n₁ ≠ rightZetaIdx β K₀ c d m₂ n₂ := by
  intro h
  exact Sum.inl_ne_inr (finSumFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective h)))

theorem rightChiIdx_injective (β : DysonIndex) (K₀ c d : ℕ) :
    Function.Injective (fun p : Fin β.gamma1 × Fin d ↦ rightChiIdx β K₀ c d p.1 p.2) := by
  intro p q h
  exact finProdFinEquiv.injective (Sum.inl.inj (finSumFinEquiv.injective
    (Sum.inr.inj (finSumFinEquiv.injective h))))

theorem rightZetaIdx_injective (β : DysonIndex) (K₀ c d : ℕ) :
    Function.Injective (fun p : Fin β.gamma2 × Fin c ↦ rightZetaIdx β K₀ c d p.1 p.2) := by
  intro p q h
  exact finProdFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective
    (Sum.inr.inj (finSumFinEquiv.injective h))))

theorem rightChiIdx_ne_castAdd (β : DysonIndex) (K₀ c d : ℕ)
    (m : Fin β.gamma1) (n : Fin d) (p : Fin K₀) :
    rightChiIdx β K₀ c d m n ≠ Fin.castAdd (dysonStepGrassmannRank β c d) p := by
  intro h
  have hv := congrArg Fin.val h
  simp [rightChiIdx] at hv
  omega

theorem rightZetaIdx_ne_castAdd (β : DysonIndex) (K₀ c d : ℕ)
    (m : Fin β.gamma2) (n : Fin c) (p : Fin K₀) :
    rightZetaIdx β K₀ c d m n ≠ Fin.castAdd (dysonStepGrassmannRank β c d) p := by
  intro h
  have hv := congrArg Fin.val h
  simp [rightZetaIdx] at hv
  omega

/-- Real coordinate projection onto `u.1 m n l` on `DysonStepBosonCoord β c d`. -/
def stepCoordXReal (β : DysonIndex) (c d : ℕ) (m : Fin β.gamma1) (n : Fin c) (l : Fin β) :
    DysonStepBosonCoord β c d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ u.1 m n l
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Real coordinate projection onto `u.2 m n l` on `DysonStepBosonCoord β c d`. -/
def stepCoordYReal (β : DysonIndex) (c d : ℕ) (m : Fin β.gamma2) (n : Fin d) (l : Fin β.dual) :
    DysonStepBosonCoord β c d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ u.2 m n l
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Complexified coordinate projection onto `(u.1 m n l : ℂ)` on `DysonStepBosonCoord β c d`. -/
def stepCoordX (β : DysonIndex) (c d : ℕ) (m : Fin β.gamma1) (n : Fin c) (l : Fin β) :
    DysonStepBosonCoord β c d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (stepCoordXReal β c d m n l)

/-- Complexified coordinate projection onto `(u.2 m n l : ℂ)` on `DysonStepBosonCoord β c d`. -/
def stepCoordY (β : DysonIndex) (c d : ℕ) (m : Fin β.gamma2) (n : Fin d) (l : Fin β.dual) :
    DysonStepBosonCoord β c d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (stepCoordYReal β c d m n l)

@[simp]
theorem stepCoordXReal_apply (β : DysonIndex) (c d : ℕ) (m : Fin β.gamma1) (n : Fin c)
    (l : Fin β) (u : DysonStepBosonCoord β c d) :
    stepCoordXReal β c d m n l u = u.1 m n l := by rfl

@[simp]
theorem stepCoordYReal_apply (β : DysonIndex) (c d : ℕ) (m : Fin β.gamma2) (n : Fin d)
    (l : Fin β.dual) (u : DysonStepBosonCoord β c d) :
    stepCoordYReal β c d m n l u = u.2 m n l := by rfl

@[simp]
theorem stepCoordX_apply (β : DysonIndex) (c d : ℕ) (m : Fin β.gamma1) (n : Fin c)
    (l : Fin β) (u : DysonStepBosonCoord β c d) :
    stepCoordX β c d m n l u = (u.1 m n l : ℂ) := by rfl

@[simp]
theorem stepCoordY_apply (β : DysonIndex) (c d : ℕ) (m : Fin β.gamma2) (n : Fin d)
    (l : Fin β.dual) (u : DysonStepBosonCoord β c d) :
    stepCoordY β c d m n l u = (u.2 m n l : ℂ) := by rfl

/-- Elementary `(γ₁, γ₂)` step rectangular supermatrix over `ComplexGrassmannAlgebra (K₀ + K₁)`
using the right-block Grassmann generators. -/
@[expose] def dysonStepRectSupermatrix (β : DysonIndex) (K₀ c d : ℕ)
    (u : DysonStepBosonCoord β c d) :
    RectSupermatrix (grassmannGrading (K₀ + dysonStepGrassmannRank β c d))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * β.gamma1)) (Fin (β.gamma1 * β.gamma2)) :=
  let K := K₀ + dysonStepGrassmannRank β c d
  dysonRectSupermatrix β β.gamma1 β.gamma2 c d K u
    (fun m n ↦ ⟨grassmannGen K (rightZetaIdx β K₀ c d m n), grassmannGen_mem_one K _⟩)
    (fun m n ↦ ⟨grassmannConjGen K (rightZetaIdx β K₀ c d m n), grassmannConjGen_mem_one K _⟩)
    (fun m n ↦ ⟨grassmannGen K (rightChiIdx β K₀ c d m n), grassmannGen_mem_one K _⟩)
    (fun m n ↦ ⟨grassmannConjGen K (rightChiIdx β K₀ c d m n), grassmannConjGen_mem_one K _⟩)

theorem dysonStepRectSupermatrix_def (β : DysonIndex) (K₀ c d : ℕ)
    (u : DysonStepBosonCoord β c d) :
    dysonStepRectSupermatrix β K₀ c d u =
      let K := K₀ + dysonStepGrassmannRank β c d
      dysonRectSupermatrix β β.gamma1 β.gamma2 c d K u
        (fun m n ↦ ⟨grassmannGen K (rightZetaIdx β K₀ c d m n), grassmannGen_mem_one K _⟩)
        (fun m n ↦ ⟨grassmannConjGen K (rightZetaIdx β K₀ c d m n),
          grassmannConjGen_mem_one K _⟩)
        (fun m n ↦ ⟨grassmannGen K (rightChiIdx β K₀ c d m n), grassmannGen_mem_one K _⟩)
        (fun m n ↦ ⟨grassmannConjGen K (rightChiIdx β K₀ c d m n),
          grassmannConjGen_mem_one K _⟩) := by
  rfl

/-- Elementary `(γ₁, γ₂)` step Wick-rotated Wishart supermatrix over
`ComplexGrassmannAlgebra (K₀ + K₁)`. -/
@[expose] def dysonStepWishartSupermatrix (β : DysonIndex) (K₀ c d : ℕ) (ψ : ℝ)
    (u : DysonStepBosonCoord β c d) :
    RectSupermatrix (grassmannGrading (K₀ + dysonStepGrassmannRank β c d))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d)) :=
  dysonWickWishartSupermatrix β (dysonStepRectSupermatrix β K₀ c d u) ψ

theorem dysonStepWishartSupermatrix_def (β : DysonIndex) (K₀ c d : ℕ) (ψ : ℝ)
    (u : DysonStepBosonCoord β c d) :
    dysonStepWishartSupermatrix β K₀ c d ψ u =
      dysonWickWishartSupermatrix β (dysonStepRectSupermatrix β K₀ c d u) ψ := by
  rfl

/-- Positive-definite bosonic quadratic form on `DysonStepBosonCoord β c d`:
`Q_body(x, y) = γ₁⁻¹ ∑ |x|² + γ₂⁻¹ ∑ |y|²`. -/
@[expose] def dysonStepQBody (β : DysonIndex) (c d : ℕ) (u : DysonStepBosonCoord β c d) : ℝ :=
  (β.gamma1 : ℝ)⁻¹ * (∑ m : Fin β.gamma1, ∑ n : Fin c, ∑ l : Fin β, (u.1 m n l) ^ 2) +
    (β.gamma2 : ℝ)⁻¹ * (∑ m : Fin β.gamma2, ∑ n : Fin d, ∑ l : Fin β.dual, (u.2 m n l) ^ 2)

theorem dysonStepQBody_def (β : DysonIndex) (c d : ℕ) (u : DysonStepBosonCoord β c d) :
    dysonStepQBody β c d u =
      (β.gamma1 : ℝ)⁻¹ * (∑ m : Fin β.gamma1, ∑ n : Fin c, ∑ l : Fin β, (u.1 m n l) ^ 2) +
        (β.gamma2 : ℝ)⁻¹ *
          (∑ m : Fin β.gamma2, ∑ n : Fin d, ∑ l : Fin β.dual, (u.2 m n l) ^ 2) := by
  rfl

/-- Grassmann quadratic form on the right `K₁` generators:
`Q_soul = ∑ ζ* ζ - ∑ χ* χ`. -/
@[expose] def dysonStepQSoul (β : DysonIndex) (K₀ c d : ℕ) :
    ComplexGrassmannAlgebra (K₀ + dysonStepGrassmannRank β c d) :=
  let K := K₀ + dysonStepGrassmannRank β c d
  (∑ m : Fin β.gamma2, ∑ n : Fin c,
      grassmannConjGen K (rightZetaIdx β K₀ c d m n) *
        grassmannGen K (rightZetaIdx β K₀ c d m n)) -
    (∑ m : Fin β.gamma1, ∑ n : Fin d,
      grassmannConjGen K (rightChiIdx β K₀ c d m n) *
        grassmannGen K (rightChiIdx β K₀ c d m n))

theorem dysonStepQSoul_def (β : DysonIndex) (K₀ c d : ℕ) :
    dysonStepQSoul β K₀ c d =
      let K := K₀ + dysonStepGrassmannRank β c d
      (∑ m : Fin β.gamma2, ∑ n : Fin c,
          grassmannConjGen K (rightZetaIdx β K₀ c d m n) *
            grassmannGen K (rightZetaIdx β K₀ c d m n)) -
        (∑ m : Fin β.gamma1, ∑ n : Fin d,
          grassmannConjGen K (rightChiIdx β K₀ c d m n) *
            grassmannGen K (rightChiIdx β K₀ c d m n)) := by
  rfl

/-- Combined super-Gaussian quadratic regulator `Q(u) = Q_body(u) + Q_soul`. -/
@[expose] def dysonStepQQuad (β : DysonIndex) (K₀ c d : ℕ) (u : DysonStepBosonCoord β c d) :
    ComplexGrassmannAlgebra (K₀ + dysonStepGrassmannRank β c d) :=
  algebraMap ℂ (ComplexGrassmannAlgebra (K₀ + dysonStepGrassmannRank β c d))
    (dysonStepQBody β c d u : ℂ) + dysonStepQSoul β K₀ c d

theorem dysonStepQQuad_def (β : DysonIndex) (K₀ c d : ℕ) (u : DysonStepBosonCoord β c d) :
    dysonStepQQuad β K₀ c d u =
      algebraMap ℂ (ComplexGrassmannAlgebra (K₀ + dysonStepGrassmannRank β c d))
        (dysonStepQBody β c d u : ℂ) + dysonStepQSoul β K₀ c d := by
  rfl

theorem dysonStepQBody_nonneg (β : DysonIndex) (c d : ℕ) (u : DysonStepBosonCoord β c d) :
    0 ≤ dysonStepQBody β c d u := by
  refine add_nonneg ?_ ?_
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem dysonStepQBody_smul (β : DysonIndex) (c d : ℕ) (r : ℝ) (u : DysonStepBosonCoord β c d) :
    dysonStepQBody β c d (r • u) = r ^ 2 * dysonStepQBody β c d u := by
  simp only [dysonStepQBody, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum]
  ring

@[simp]
theorem dysonStepQBody_zero (β : DysonIndex) (c d : ℕ) :
    dysonStepQBody β c d 0 = 0 := by
  simp [dysonStepQBody]

theorem finrank_dysonStepBosonCoord (β : DysonIndex) (c d : ℕ) :
    Module.finrank ℝ (DysonStepBosonCoord β c d) = 2 * dysonStepGrassmannRank β c d := by
  change Module.finrank ℝ
      ((Fin β.gamma1 → Fin c → Fin β → ℝ) × (Fin β.gamma2 → Fin d → Fin β.dual → ℝ)) =
    2 * dysonStepGrassmannRank β c d
  simp only [dysonStepGrassmannRank, Module.finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]
  rcases β.eq_cases with rfl | rfl | rfl <;>
    simp [DysonIndex.gamma1_orthogonal, DysonIndex.gamma2_orthogonal,
      DysonIndex.gamma1_unitary, DysonIndex.gamma2_unitary,
      DysonIndex.gamma1_symplectic, DysonIndex.gamma2_symplectic] <;> ring

private lemma exp_neg_mul_dysonStepQBody_eq_prod (β : DysonIndex) (c d : ℕ) (t : ℝ)
    (u : DysonStepBosonCoord β c d) :
    Real.exp (-t * dysonStepQBody β c d u) =
      (∏ m : Fin β.gamma1, ∏ n : Fin c, ∏ l : Fin β,
          Real.exp (-(t * (β.gamma1 : ℝ)⁻¹) * (u.1 m n l) ^ 2)) *
        (∏ m : Fin β.gamma2, ∏ n : Fin d, ∏ l : Fin β.dual,
          Real.exp (-(t * (β.gamma2 : ℝ)⁻¹) * (u.2 m n l) ^ 2)) := by
  simp only [dysonStepQBody, mul_add, neg_mul, Real.exp_add, ← Real.exp_sum, Finset.mul_sum]
  congr 1
  · congr 1
    simp only [Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun l _ ↦ by ring
  · congr 1
    simp only [Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun l _ ↦ by ring

private lemma hasTemperateGrowth_finset_prod {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, (f i).HasTemperateGrowth) :
    (fun u ↦ ∏ i ∈ s, f i u).HasTemperateGrowth := by
  induction s using Finset.cons_induction with
  | empty => simp [Function.HasTemperateGrowth.const]
  | cons a s ha ih =>
    simp_rw [Finset.prod_cons]
    exact (hf a (Finset.mem_cons_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

theorem hasTemperateGrowth_exp_neg_mul_dysonStepQBody (β : DysonIndex) (c d : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    (fun u : DysonStepBosonCoord β c d ↦
      (Real.exp (-t * dysonStepQBody β c d u) : ℂ)).HasTemperateGrowth := by
  have h1 : ∀ (m : Fin β.gamma1) (n : Fin c) (l : Fin β),
      (fun u : DysonStepBosonCoord β c d ↦
        Real.exp (-(t * (β.gamma1 : ℝ)⁻¹) * (u.1 m n l) ^ 2)).HasTemperateGrowth := fun m n l ↦ by
    have hc : 0 ≤ t * (β.gamma1 : ℝ)⁻¹ := mul_nonneg ht (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact (hasTemperateGrowth_exp_neg_mul_sq hc).comp
      (stepCoordXReal β c d m n l).hasTemperateGrowth
  have h2 : ∀ (m : Fin β.gamma2) (n : Fin d) (l : Fin β.dual),
      (fun u : DysonStepBosonCoord β c d ↦
        Real.exp (-(t * (β.gamma2 : ℝ)⁻¹) * (u.2 m n l) ^ 2)).HasTemperateGrowth := fun m n l ↦ by
    have hc : 0 ≤ t * (β.gamma2 : ℝ)⁻¹ := mul_nonneg ht (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact (hasTemperateGrowth_exp_neg_mul_sq hc).comp
      (stepCoordYReal β c d m n l).hasTemperateGrowth
  have hreal : (fun u : DysonStepBosonCoord β c d ↦
      Real.exp (-t * dysonStepQBody β c d u)).HasTemperateGrowth := by
    have heq : (fun u : DysonStepBosonCoord β c d ↦ Real.exp (-t * dysonStepQBody β c d u)) =
        fun u ↦ (∏ m : Fin β.gamma1, ∏ n : Fin c, ∏ l : Fin β,
          Real.exp (-(t * (β.gamma1 : ℝ)⁻¹) * (u.1 m n l) ^ 2)) *
        (∏ m : Fin β.gamma2, ∏ n : Fin d, ∏ l : Fin β.dual,
          Real.exp (-(t * (β.gamma2 : ℝ)⁻¹) * (u.2 m n l) ^ 2)) :=
      funext (exp_neg_mul_dysonStepQBody_eq_prod β c d t)
    rw [heq]
    exact (hasTemperateGrowth_finset_prod _ _ fun m _ ↦
        hasTemperateGrowth_finset_prod _ _ fun n _ ↦
          hasTemperateGrowth_finset_prod _ _ fun l _ ↦ h1 m n l).mul
      (hasTemperateGrowth_finset_prod _ _ fun m _ ↦
        hasTemperateGrowth_finset_prod _ _ fun n _ ↦
          hasTemperateGrowth_finset_prod _ _ fun l _ ↦ h2 m n l)
  exact Complex.ofRealCLM.hasTemperateGrowth.comp hreal

theorem integral_exp_neg_dysonStepQBody (β : DysonIndex) (c d : ℕ) :
    ∫ u : DysonStepBosonCoord β c d, Real.exp (-dysonStepQBody β c d u) =
      ((β.gamma1 : ℝ) * Real.pi) ^ (β.gamma2 * c) *
        ((β.gamma2 : ℝ) * Real.pi) ^ (β.gamma1 * d) := by
  let fX : (Fin β.gamma1 → Fin c → Fin β → ℝ) → ℝ := fun x ↦
    ∏ m : Fin β.gamma1, ∏ n : Fin c, ∏ l : Fin β,
      Real.exp (-(β.gamma1 : ℝ)⁻¹ * (x m n l) ^ 2)
  let fY : (Fin β.gamma2 → Fin d → Fin β.dual → ℝ) → ℝ := fun y ↦
    ∏ m : Fin β.gamma2, ∏ n : Fin d, ∏ l : Fin β.dual,
      Real.exp (-(β.gamma2 : ℝ)⁻¹ * (y m n l) ^ 2)
  have heq : (fun u : DysonStepBosonCoord β c d ↦ Real.exp (-dysonStepQBody β c d u)) =
      fun u ↦ fX u.1 * fY u.2 := by
    funext u
    simpa only [fX, fY, one_mul, neg_one_mul] using exp_neg_mul_dysonStepQBody_eq_prod β c d 1 u
  rw [heq]
  have hprod : ∫ u : (Fin β.gamma1 → Fin c → Fin β → ℝ) ×
        (Fin β.gamma2 → Fin d → Fin β.dual → ℝ), fX u.1 * fY u.2 =
      (∫ x, fX x) * (∫ y, fY y) :=
    integral_prod_mul fX fY
  change ∫ u : (Fin β.gamma1 → Fin c → Fin β → ℝ) ×
      (Fin β.gamma2 → Fin d → Fin β.dual → ℝ), fX u.1 * fY u.2 = _
  rw [hprod]
  have hpi : ∀ (a₁ a₂ a₃ : ℕ) (γ : ℝ), 0 < γ →
      ∫ x : Fin a₁ → Fin a₂ → Fin a₃ → ℝ,
        ∏ m : Fin a₁, ∏ n : Fin a₂, ∏ l : Fin a₃, Real.exp (-γ⁻¹ * (x m n l) ^ 2) =
        (Real.sqrt (γ * Real.pi)) ^ (a₁ * a₂ * a₃) := by
    intro a₁ a₂ a₃ γ hγ
    have h1 : ∫ x : Fin a₃ → ℝ, ∏ l : Fin a₃, Real.exp (-γ⁻¹ * (x l) ^ 2) =
        (Real.sqrt (γ * Real.pi)) ^ a₃ := by
      rw [integral_fintype_prod_volume_eq_prod (f := fun _ : Fin a₃ ↦ fun t : ℝ ↦
        Real.exp (-γ⁻¹ * t ^ 2))]
      simp_rw [integral_gaussian, div_inv_eq_mul, mul_comm Real.pi γ]
      simp [Finset.prod_const]
    have h2 : ∫ x : Fin a₂ → Fin a₃ → ℝ,
        ∏ n : Fin a₂, ∏ l : Fin a₃, Real.exp (-γ⁻¹ * (x n l) ^ 2) =
        (Real.sqrt (γ * Real.pi)) ^ (a₂ * a₃) := by
      rw [integral_fintype_prod_volume_eq_prod (f := fun _ : Fin a₂ ↦ fun y : Fin a₃ → ℝ ↦
        ∏ l : Fin a₃, Real.exp (-γ⁻¹ * (y l) ^ 2))]
      simp_rw [h1]
      simp [Finset.prod_const, ← pow_mul, mul_comm]
    rw [integral_fintype_prod_volume_eq_prod (f := fun _ : Fin a₁ ↦
      fun y : Fin a₂ → Fin a₃ → ℝ ↦ ∏ n : Fin a₂, ∏ l : Fin a₃, Real.exp (-γ⁻¹ * (y n l) ^ 2))]
    simp_rw [h2]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    congr 1; ring
  have hg1 : (0 : ℝ) < β.gamma1 := by
    rcases β.eq_cases with rfl | rfl | rfl <;> norm_num [DysonIndex.gamma1_orthogonal,
      DysonIndex.gamma1_unitary, DysonIndex.gamma1_symplectic]
  have hg2 : (0 : ℝ) < β.gamma2 := by
    rcases β.eq_cases with rfl | rfl | rfl <;> norm_num [DysonIndex.gamma2_orthogonal,
      DysonIndex.gamma2_unitary, DysonIndex.gamma2_symplectic]
  rw [hpi β.gamma1 c β β.gamma1 hg1, hpi β.gamma2 d β.dual β.gamma2 hg2]
  have h1 : β.gamma1 * c * (β : ℕ) = 2 * (β.gamma2 * c) := by
    rcases β.eq_cases with rfl | rfl | rfl <;>
      simp [DysonIndex.gamma1_orthogonal, DysonIndex.gamma2_orthogonal,
        DysonIndex.gamma1_unitary, DysonIndex.gamma2_unitary,
        DysonIndex.gamma1_symplectic, DysonIndex.gamma2_symplectic] <;> ring
  have h2 : β.gamma2 * d * (β.dual : ℕ) = 2 * (β.gamma1 * d) := by
    rcases β.eq_cases with rfl | rfl | rfl <;>
      simp [DysonIndex.gamma1_orthogonal, DysonIndex.gamma2_orthogonal,
        DysonIndex.gamma1_unitary, DysonIndex.gamma2_unitary,
        DysonIndex.gamma1_symplectic, DysonIndex.gamma2_symplectic] <;> ring
  rw [h1, h2, pow_mul (Real.sqrt _), pow_mul (Real.sqrt _),
    Real.sq_sqrt (mul_nonneg hg1.le Real.pi_pos.le),
    Real.sq_sqrt (mul_nonneg hg2.le Real.pi_pos.le)]

theorem integrable_exp_neg_dysonStepQBody (β : DysonIndex) (c d : ℕ) :
    Integrable (fun u : DysonStepBosonCoord β c d ↦ Real.exp (-dysonStepQBody β c d u)) := by
  have heq : (fun u : DysonStepBosonCoord β c d ↦ Real.exp (-dysonStepQBody β c d u)) =
      fun u ↦ (∏ m : Fin β.gamma1, ∏ n : Fin c, ∏ l : Fin β,
        Real.exp (-(β.gamma1 : ℝ)⁻¹ * (u.1 m n l) ^ 2)) *
      (∏ m : Fin β.gamma2, ∏ n : Fin d, ∏ l : Fin β.dual,
        Real.exp (-(β.gamma2 : ℝ)⁻¹ * (u.2 m n l) ^ 2)) := by
    funext u
    simpa only [one_mul, neg_one_mul] using exp_neg_mul_dysonStepQBody_eq_prod β c d 1 u
  rw [heq]
  have hpi : ∀ (a₁ a₂ a₃ : ℕ) (γ : ℝ), 0 < γ →
      Integrable (fun x : Fin a₁ → Fin a₂ → Fin a₃ → ℝ ↦
        ∏ m : Fin a₁, ∏ n : Fin a₂, ∏ l : Fin a₃, Real.exp (-γ⁻¹ * (x m n l) ^ 2)) := by
    intro a₁ a₂ a₃ γ hγ
    have h1d : Integrable (fun t : ℝ ↦ Real.exp (-γ⁻¹ * t ^ 2)) :=
      integrable_exp_neg_mul_sq (inv_pos.mpr hγ)
    have h1 : Integrable (fun x : Fin a₃ → ℝ ↦ ∏ l : Fin a₃, Real.exp (-γ⁻¹ * (x l) ^ 2)) :=
      Integrable.fintype_prod (f := fun _ : Fin a₃ ↦ fun t : ℝ ↦ Real.exp (-γ⁻¹ * t ^ 2))
        (fun _ ↦ h1d)
    have h2 : Integrable (fun x : Fin a₂ → Fin a₃ → ℝ ↦
        ∏ n : Fin a₂, ∏ l : Fin a₃, Real.exp (-γ⁻¹ * (x n l) ^ 2)) :=
      Integrable.fintype_prod (f := fun _ : Fin a₂ ↦
        fun y : Fin a₃ → ℝ ↦ ∏ l : Fin a₃, Real.exp (-γ⁻¹ * (y l) ^ 2)) (fun _ ↦ h1)
    exact Integrable.fintype_prod (f := fun _ : Fin a₁ ↦
      fun y : Fin a₂ → Fin a₃ → ℝ ↦ ∏ n : Fin a₂, ∏ l : Fin a₃,
        Real.exp (-γ⁻¹ * (y n l) ^ 2)) (fun _ ↦ h2)
  have hg1 : (0 : ℝ) < β.gamma1 := by
    rcases β.eq_cases with rfl | rfl | rfl <;> norm_num [DysonIndex.gamma1_orthogonal,
      DysonIndex.gamma1_unitary, DysonIndex.gamma1_symplectic]
  have hg2 : (0 : ℝ) < β.gamma2 := by
    rcases β.eq_cases with rfl | rfl | rfl <;> norm_num [DysonIndex.gamma2_orthogonal,
      DysonIndex.gamma2_unitary, DysonIndex.gamma2_symplectic]
  exact (hpi β.gamma1 c β β.gamma1 hg1).mul_prod (hpi β.gamma2 d β.dual β.gamma2 hg2)

/-! ### Section 2: Algebraic Powers of `Q_soul` and Exact Grassmann Exponential -/

private lemma grassmannPair_sq_eq_zero (K : ℕ) (p : Fin K) :
    (grassmannConjGen K p * grassmannGen K p) ^ 2 = 0 := by
  have hsq : grassmannConjGen K p * grassmannConjGen K p = 0 :=
    ExteriorAlgebra.ι_sq_zero _
  rw [sq, mul_assoc, ← mul_assoc (grassmannGen K p),
    odd_mul_odd_comm (grassmannGen_mem_one K p) (grassmannConjGen_mem_one K p),
    neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, hsq, zero_mul, zero_mul, neg_zero]

private lemma sum_nilpotent_comm_pow {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (a : ι → R) (hsq : ∀ i ∈ s, a i ^ 2 = 0) :
    ∀ k : ℕ, (∑ i ∈ s, a i) ^ k =
      (k.factorial : R) * ∑ t ∈ s.powersetCard k, ∏ i ∈ t, a i := by
  classical
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, mul_assoc, Finset.sum_mul]
    have hstep : ∑ t ∈ s.powersetCard k, (∏ i ∈ t, a i) * ∑ j ∈ s, a j =
        ∑ t ∈ s.powersetCard k, ∑ j ∈ s \ t, ∏ i ∈ insert j t, a i := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mul_sum]
      have hts : t ⊆ s := (Finset.mem_powersetCard.mp ht).1
      rw [← Finset.sum_subset Finset.sdiff_subset]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.prod_insert (Finset.mem_sdiff.mp hj).2, mul_comm]
      · intro j hjs hjnt
        have hjt : j ∈ t := by
          by_contra h
          exact hjnt (Finset.mem_sdiff.mpr ⟨hjs, h⟩)
        rw [← Finset.mul_prod_erase t a hjt, mul_comm (a j), mul_assoc, ← sq, hsq j hjs, mul_zero]
    rw [hstep]
    have hdouble : ∑ t ∈ s.powersetCard k, ∑ j ∈ s \ t, ∏ i ∈ insert j t, a i =
        ((k + 1 : ℕ) : R) * ∑ u ∈ s.powersetCard (k + 1), ∏ i ∈ u, a i := by
      have hfib : ∑ p ∈ (s.powersetCard (k + 1)).sigma (fun u ↦ u), (∏ i ∈ p.1, a i) =
          ∑ q ∈ (s.powersetCard k).sigma (fun t ↦ s \ t), ∏ i ∈ insert q.2 q.1, a i := by
        refine Finset.sum_bij'
          (fun (p : Σ _ : Finset ι, ι) _ ↦ ⟨p.1.erase p.2, p.2⟩)
          (fun (q : Σ _ : Finset ι, ι) _ ↦ ⟨insert q.2 q.1, q.2⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro ⟨u, j⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
          rcases hp with ⟨⟨hus, hucard⟩, hju⟩
          refine ⟨⟨Finset.Subset.trans (Finset.erase_subset _ _) hus, ?_⟩, hus hju,
            Finset.notMem_erase j u⟩
          rw [Finset.card_erase_of_mem hju, hucard]; rfl
        · intro ⟨t, j⟩ hq
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hq ⊢
          rcases hq with ⟨⟨hts, htcard⟩, hjs, hjnt⟩
          exact ⟨⟨Finset.insert_subset hjs hts, by rw [Finset.card_insert_of_notMem hjnt, htcard]⟩,
            Finset.mem_insert_self j t⟩
        · intro ⟨u, j⟩ hp
          simp only [Finset.mem_sigma] at hp
          exact Sigma.ext (Finset.insert_erase hp.2) HEq.rfl
        · intro ⟨t, j⟩ hq
          simp only [Finset.mem_sigma, Finset.mem_sdiff] at hq
          exact Sigma.ext (Finset.erase_insert hq.2.2) HEq.rfl
        · intro ⟨u, j⟩ hp
          simp only [Finset.mem_sigma] at hp
          rw [Finset.insert_erase hp.2]
      have hlhs : ∑ t ∈ s.powersetCard k, ∑ j ∈ s \ t, ∏ i ∈ insert j t, a i =
          ∑ q ∈ (s.powersetCard k).sigma (fun t ↦ s \ t), ∏ i ∈ insert q.2 q.1, a i :=
        Finset.sum_sigma' (s.powersetCard k) (fun t ↦ s \ t)
          (fun t j ↦ ∏ i ∈ insert j t, a i)
      have hrhs : ∑ p ∈ (s.powersetCard (k + 1)).sigma (fun u ↦ u), (∏ i ∈ p.1, a i) =
          ∑ u ∈ s.powersetCard (k + 1), ∑ _j ∈ u, ∏ i ∈ u, a i :=
        (Finset.sum_sigma' (s.powersetCard (k + 1)) (fun u ↦ u) (fun u _ ↦ ∏ i ∈ u, a i)).symm
      rw [hlhs, ← hfib, hrhs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.sum_const, (Finset.mem_powersetCard.mp hu).2, nsmul_eq_mul]
    rw [hdouble, ← mul_assoc, Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : R)]

theorem dysonStepQSoul_mem_zero (β : DysonIndex) (K₀ c d : ℕ) :
    dysonStepQSoul β K₀ c d ∈ grassmannGrading (K₀ + dysonStepGrassmannRank β c d) 0 := by
  refine Submodule.sub_mem _ ?_ ?_ <;>
    refine Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦ ?_
  · simpa using odd_mul_odd_mem_zero (grassmannConjGen_mem_one _ _) (grassmannGen_mem_one _ _)
  · simpa using odd_mul_odd_mem_zero (grassmannConjGen_mem_one _ _) (grassmannGen_mem_one _ _)

private lemma dysonStepQSoul_eq_sum_fin (β : DysonIndex) (K₀ c d : ℕ) :
    dysonStepQSoul β K₀ c d =
      ∑ r : Fin (dysonStepGrassmannRank β c d),
        ((match finSumFinEquiv.symm r with | Sum.inl _ => (-1 : ℂ) | Sum.inr _ => (1 : ℂ)) •
          (grassmannConjGen (K₀ + dysonStepGrassmannRank β c d) (finSumFinEquiv (Sum.inr r)) *
            grassmannGen (K₀ + dysonStepGrassmannRank β c d) (finSumFinEquiv (Sum.inr r)))) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, neg_one_smul, one_smul, Finset.sum_neg_distrib,
    ← sub_eq_neg_add]
  unfold dysonStepQSoul rightZetaIdx rightChiIdx
  dsimp only
  congr 1
  · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]

private lemma grassmannPair_mem_zero (K : ℕ) (p : Fin K) :
    grassmannConjGen K p * grassmannGen K p ∈ grassmannGrading K 0 := by
  simpa using odd_mul_odd_mem_zero (grassmannConjGen_mem_one K p) (grassmannGen_mem_one K p)

theorem dysonStepQSoul_pow_eq_zero_of_gt (β : DysonIndex) (K₀ c d : ℕ) {k : ℕ}
    (hk : dysonStepGrassmannRank β c d < k) :
    dysonStepQSoul β K₀ c d ^ k = 0 := by
  let K₁ := dysonStepGrassmannRank β c d
  let K := K₀ + K₁
  let a : Fin K₁ → ↥(grassmannGrading K 0) := fun r ↦
    ⟨(match finSumFinEquiv.symm r with | Sum.inl _ => (-1 : ℂ) | Sum.inr _ => (1 : ℂ)) •
      (grassmannConjGen K (finSumFinEquiv (Sum.inr r)) *
        grassmannGen K (finSumFinEquiv (Sum.inr r))),
      Submodule.smul_mem _ _ (grassmannPair_mem_zero K _)⟩
  have hq : dysonStepQSoul β K₀ c d = ((∑ r : Fin K₁, a r : ↥(grassmannGrading K 0)) : _) := by
    rw [dysonStepQSoul_eq_sum_fin, Submodule.coe_sum]
  rw [hq, ← SetLike.GradeZero.coe_pow]
  have hsq : ∀ r ∈ (Finset.univ : Finset (Fin K₁)), a r ^ 2 = 0 := fun r _ ↦ by
    apply Subtype.ext
    change ((match finSumFinEquiv.symm r with | Sum.inl _ => (-1 : ℂ) | Sum.inr _ => 1) •
      (grassmannConjGen K (finSumFinEquiv (Sum.inr r)) *
        grassmannGen K (finSumFinEquiv (Sum.inr r)))) ^ 2 = 0
    rw [smul_pow, grassmannPair_sq_eq_zero, smul_zero]
  rw [sum_nilpotent_comm_pow Finset.univ a hsq k]
  have hemp : (Finset.univ : Finset (Fin K₁)).powersetCard k = ∅ := by
    rw [Finset.powersetCard_eq_empty]
    simpa [Fintype.card_fin] using hk
  rw [hemp, Finset.sum_empty, mul_zero]; rfl

theorem dysonStepQSoul_top_pow (β : DysonIndex) (K₀ c d : ℕ) :
    (((-1 : ℂ) ^ dysonStepGrassmannRank β c d) /
        ((dysonStepGrassmannRank β c d).factorial : ℂ)) •
      dysonStepQSoul β K₀ c d ^ dysonStepGrassmannRank β c d =
      ((-1 : ℂ) ^ (β.gamma2 * c)) • grassmannTopRight K₀ (dysonStepGrassmannRank β c d) := by
  let K₁ := dysonStepGrassmannRank β c d
  let K := K₀ + K₁
  let signR : Fin K₁ → ℂ := fun r ↦
    match finSumFinEquiv.symm r with | Sum.inl _ => (-1 : ℂ) | Sum.inr _ => (1 : ℂ)
  let b : Fin K₁ → ↥(grassmannGrading K 0) := fun r ↦
    ⟨grassmannConjGen K (finSumFinEquiv (Sum.inr r)) *
        grassmannGen K (finSumFinEquiv (Sum.inr r)),
      grassmannPair_mem_zero K _⟩
  let a : Fin K₁ → ↥(grassmannGrading K 0) := fun r ↦ signR r • b r
  have hq : dysonStepQSoul β K₀ c d = ((∑ r : Fin K₁, a r : ↥(grassmannGrading K 0)) : _) := by
    rw [dysonStepQSoul_eq_sum_fin, Submodule.coe_sum]; rfl
  have hsq : ∀ r ∈ (Finset.univ : Finset (Fin K₁)), a r ^ 2 = 0 := fun r _ ↦ by
    apply Subtype.ext
    change (signR r • (b r : ComplexGrassmannAlgebra K)) ^ 2 = 0
    rw [smul_pow, grassmannPair_sq_eq_zero, smul_zero]
  have hpow : (∑ r : Fin K₁, a r) ^ K₁ =
      (K₁.factorial : ℂ) • ((∏ r : Fin K₁, signR r) • ∏ r : Fin K₁, b r) := by
    rw [sum_nilpotent_comm_pow Finset.univ a hsq K₁]
    have hpc : (Finset.univ : Finset (Fin K₁)).powersetCard K₁ = {Finset.univ} := by
      ext t
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ Finset.eq_univ_of_card t (by simpa [Fintype.card_fin] using h),
        fun h ↦ by simp [h]⟩
    rw [hpc, Finset.sum_singleton]
    have hprod_a : ∏ r : Fin K₁, a r = (∏ r : Fin K₁, signR r) • ∏ r : Fin K₁, b r := by
      simp only [a, Finset.prod_smul]
    rw [hprod_a]
    apply Subtype.ext
    simp only [SetLike.GradeZero.coe_mul, SetLike.GradeZero.coe_natCast, Submodule.coe_smul,
      Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have hsign : ∏ r : Fin K₁, signR r = (-1 : ℂ) ^ (β.gamma1 * d) := by
    rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
    simp [signR]
  have htop : ((∏ r : Fin K₁, b r : ↥(grassmannGrading K 0)) : ComplexGrassmannAlgebra K) =
      grassmannTopRight K₀ K₁ := by
    rw [grassmannTopRight_def, Fin.prod_univ_def, List.ofFn_eq_map]
    have hlist : ∀ L : List (↥(grassmannGrading K 0)),
        ((L.prod : ↥(grassmannGrading K 0)) : ComplexGrassmannAlgebra K) =
          (L.map Subtype.val).prod := by
      intro L; induction L with
      | nil => simp
      | cons x L ih => rw [List.prod_cons, List.map_cons, List.prod_cons,
          SetLike.GradeZero.coe_mul, ih]
    rw [hlist, List.map_map]; rfl
  have hcoe_pow : dysonStepQSoul β K₀ c d ^ K₁ =
      (K₁.factorial : ℂ) • ((-1 : ℂ) ^ (β.gamma1 * d) • grassmannTopRight K₀ K₁) := by
    rw [hq, ← SetLike.GradeZero.coe_pow, hpow, hsign]
    simp [htop]
  rw [hcoe_pow, smul_smul, smul_smul]
  congr 1
  have hfac : (K₁.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow_neg : (-1 : ℂ) ^ K₁ * (-1 : ℂ) ^ (β.gamma1 * d) = (-1 : ℂ) ^ (β.gamma2 * c) := by
    rw [← pow_add]
    have heq : K₁ + β.gamma1 * d = 2 * (β.gamma1 * d) + β.gamma2 * c := by
      dsimp only [K₁, dysonStepGrassmannRank]; ring
    rw [heq, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  calc (((-1 : ℂ) ^ K₁ / (K₁.factorial : ℂ)) * (K₁.factorial : ℂ)) * (-1 : ℂ) ^ (β.gamma1 * d)
      = (-1 : ℂ) ^ K₁ * (-1 : ℂ) ^ (β.gamma1 * d) := by rw [div_mul_cancel₀ _ hfac]
    _ = (-1 : ℂ) ^ (β.gamma2 * c) := hpow_neg

/-- Exact Grassmann exponential
`exp(-t Q(u)) = exp(-t Q_body(u)) ∑_{k=0}^{K₁} ((-t)^k / k!) Q_soul^k`. -/
@[expose] def dysonStepExpNeg (β : DysonIndex) (K₀ c d : ℕ) (t : ℝ)
    (u : DysonStepBosonCoord β c d) :
    ComplexGrassmannAlgebra (K₀ + dysonStepGrassmannRank β c d) :=
  (Real.exp (-t * dysonStepQBody β c d u) : ℂ) •
    ∑ k ∈ Finset.range (dysonStepGrassmannRank β c d + 1),
      (((-t : ℂ) ^ k) / (k.factorial : ℂ)) • dysonStepQSoul β K₀ c d ^ k

theorem dysonStepExpNeg_def (β : DysonIndex) (K₀ c d : ℕ) (t : ℝ)
    (u : DysonStepBosonCoord β c d) :
    dysonStepExpNeg β K₀ c d t u =
      (Real.exp (-t * dysonStepQBody β c d u) : ℂ) •
        ∑ k ∈ Finset.range (dysonStepGrassmannRank β c d + 1),
          (((-t : ℂ) ^ k) / (k.factorial : ℂ)) • dysonStepQSoul β K₀ c d ^ k := by
  rfl

@[simp]
theorem dysonStepExpNeg_zero (β : DysonIndex) (K₀ c d : ℕ) (u : DysonStepBosonCoord β c d) :
    dysonStepExpNeg β K₀ c d 0 u = 1 := by
  simp only [dysonStepExpNeg, neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_smul]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

theorem dysonStepExpNeg_mem_zero (β : DysonIndex) (K₀ c d : ℕ) (t : ℝ)
    (u : DysonStepBosonCoord β c d) :
    dysonStepExpNeg β K₀ c d t u ∈ grassmannGrading (K₀ + dysonStepGrassmannRank β c d) 0 := by
  have hpow : ∀ k : ℕ, dysonStepQSoul β K₀ c d ^ k ∈
      grassmannGrading (K₀ + dysonStepGrassmannRank β c d) 0 := by
    intro k; induction k with
    | zero => simpa using SetLike.one_mem_graded (grassmannGrading _)
    | succ k ih =>
      rw [pow_succ]
      simpa using SetLike.mul_mem_graded ih (dysonStepQSoul_mem_zero β K₀ c d)
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hpow k))

theorem grassmannDiffAt_dysonStepExpNeg (β : DysonIndex) (K₀ c d : ℕ) (t : ℝ)
    (u : DysonStepBosonCoord β c d) :
    GrassmannDiffAt (dysonStepExpNeg β K₀ c d t) u := by
  refine grassmannDiffAt_smul ?_ (grassmannDiffAt_const _ u)
  have hqb : DifferentiableAt ℝ (dysonStepQBody β c d) u := by
    refine DifferentiableAt.fun_add ?_ ?_
    · refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun m _ ↦
        DifferentiableAt.fun_sum fun n _ ↦ DifferentiableAt.fun_sum fun l _ ↦ ?_) _
      exact (stepCoordXReal β c d m n l).differentiableAt.fun_pow 2
    · refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun m _ ↦
        DifferentiableAt.fun_sum fun n _ ↦ DifferentiableAt.fun_sum fun l _ ↦ ?_) _
      exact (stepCoordYReal β c d m n l).differentiableAt.fun_pow 2
  exact Complex.ofRealCLM.differentiableAt.comp u ((hqb.const_mul (-t)).exp)

theorem hasDerivAt_dysonStepExpNeg_repr (β : DysonIndex) (K₀ c d : ℕ)
    (u : DysonStepBosonCoord β c d) (t : ℝ)
    (S : Finset (Fin (2 * (K₀ + dysonStepGrassmannRank β c d)))) :
    HasDerivAt (fun s : ℝ ↦
        (grassmannBasis (K₀ + dysonStepGrassmannRank β c d)).ExteriorAlgebra.repr
          (dysonStepExpNeg β K₀ c d s u) S)
      ((grassmannBasis (K₀ + dysonStepGrassmannRank β c d)).ExteriorAlgebra.repr
        (dysonStepExpNeg β K₀ c d t u * (-dysonStepQQuad β K₀ c d u)) S) t := by
  let K₁ := dysonStepGrassmannRank β c d
  let K := K₀ + K₁
  let Qs := dysonStepQSoul β K₀ c d
  let qb := dysonStepQBody β c d u
  let poly : ℝ → ComplexGrassmannAlgebra K := fun s ↦
    ∑ k ∈ Finset.range (K₁ + 1), (((-s : ℂ) ^ k) / (k.factorial : ℂ)) • Qs ^ k
  have hfs : ∀ t' : Finset ℕ, ∀ f : ℕ → Finset (Fin (2 * K)) →₀ ℂ,
      (∑ k ∈ t', f k) S = ∑ k ∈ t', f k S := by
    intro t' f; induction t' using Finset.cons_induction with
    | empty => simp
    | cons a l ha ih => rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih]
  have hpoly_deriv : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ (grassmannBasis K).ExteriorAlgebra.repr (poly r) S)
        ((grassmannBasis K).ExteriorAlgebra.repr (poly s * (-Qs)) S) s := fun s ↦ by
    have hsum : (fun r : ℝ ↦ (grassmannBasis K).ExteriorAlgebra.repr (poly r) S) =
        fun r : ℝ ↦ ∑ k ∈ Finset.range (K₁ + 1),
          (((-r : ℂ) ^ k) / (k.factorial : ℂ)) *
            ((grassmannBasis K).ExteriorAlgebra.repr (Qs ^ k) S) := by
      funext r
      dsimp only [poly]
      rw [map_sum, hfs]
      refine Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hsum]
    have hterm : ∀ k ∈ Finset.range (K₁ + 1),
        HasDerivAt (fun r : ℝ ↦ (((-r : ℂ) ^ k) / (k.factorial : ℂ)) *
            ((grassmannBasis K).ExteriorAlgebra.repr (Qs ^ k) S))
          ((match k with
            | 0 => 0
            | m + 1 => -(((-s : ℂ) ^ m) / (m.factorial : ℂ))) *
            ((grassmannBasis K).ExteriorAlgebra.repr (Qs ^ k) S)) s := fun k _ ↦ by
      cases k with
      | zero =>
        simpa using hasDerivAt_const s ((1 : ℂ) * (grassmannBasis K).ExteriorAlgebra.repr 1 S)
      | succ m =>
        have h1 : HasDerivAt (fun r : ℝ ↦ -(r : ℂ)) (-1 : ℂ) s :=
          (Complex.ofRealCLM.hasDerivAt (x := s)).neg
        have h2 : HasDerivAt (fun r : ℝ ↦ (-(r : ℂ)) ^ (m + 1))
            (((m + 1 : ℕ) : ℂ) * (-(s : ℂ)) ^ m * (-1 : ℂ)) s :=
          h1.pow (m + 1)
        have h3 := (h2.div_const (((m + 1).factorial : ℂ))).mul_const
          ((grassmannBasis K).ExteriorAlgebra.repr (Qs ^ (m + 1)) S)
        convert h3 using 1
        have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        have hfac : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        rw [hfac]
        field_simp [hm1]
    have htot := HasDerivAt.fun_sum hterm
    convert htot using 1
    have hmul : poly s * (-Qs) =
        ∑ k ∈ Finset.range (K₁ + 1),
          (match k with | 0 => 0 | m + 1 => -(((-s : ℂ) ^ m) / (m.factorial : ℂ))) • Qs ^ k := by
      dsimp only [poly]
      rw [Finset.sum_mul, Finset.sum_range_succ]
      have hlast : (((-s : ℂ) ^ K₁) / (K₁.factorial : ℂ)) • Qs ^ K₁ * (-Qs) = 0 := by
        rw [smul_mul_assoc, mul_neg, ← pow_succ,
          dysonStepQSoul_pow_eq_zero_of_gt β K₀ c d (Nat.lt_succ_self K₁), neg_zero, smul_zero]
      rw [hlast, add_zero]
      symm
      rw [Finset.sum_range_succ', zero_smul, add_zero]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [smul_mul_assoc, mul_neg, ← pow_succ, neg_smul, smul_neg]
    rw [hmul, map_sum, hfs]
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  have hexp_deriv : HasDerivAt (fun r : ℝ ↦ (Real.exp (-r * qb) : ℂ))
      ((Real.exp (-t * qb) : ℂ) * (-(qb : ℂ))) t := by
    have hlin : HasDerivAt (fun r : ℝ ↦ -r * qb) (-qb) t := by
      simpa using ((hasDerivAt_id t).neg).mul_const qb
    have hr := hlin.exp
    simpa [Complex.ofReal_mul, Complex.ofReal_neg, mul_comm] using hr.ofReal_comp
  have hprod := hexp_deriv.mul (hpoly_deriv t)
  have hfun : (fun r : ℝ ↦ (grassmannBasis K).ExteriorAlgebra.repr
        (dysonStepExpNeg β K₀ c d r u) S) =
      (fun r : ℝ ↦ (Real.exp (-r * qb) : ℂ)) *
        (fun r : ℝ ↦ (grassmannBasis K).ExteriorAlgebra.repr (poly r) S) := by
    funext r; simp [dysonStepExpNeg, poly, qb, K, K₁, Qs]
  rw [hfun]
  convert hprod using 1
  have hrhs : dysonStepExpNeg β K₀ c d t u * (-dysonStepQQuad β K₀ c d u) =
      ((Real.exp (-t * qb) : ℂ) * (-(qb : ℂ))) • poly t +
        (Real.exp (-t * qb) : ℂ) • (poly t * (-Qs)) := by
    change ((Real.exp (-t * qb) : ℂ) • poly t) *
        (-(algebraMap ℂ _ (qb : ℂ) + Qs)) = _
    rw [neg_add, mul_add, smul_mul_assoc, smul_mul_assoc, mul_neg,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_neg, smul_smul,
      ← neg_smul, ← mul_neg]
  rw [hrhs, map_add, Finsupp.add_apply, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul]

/-- Multiply a Schwartz superfunction on `DysonStepBosonCoord β c d` on the right by
`exp(-t Q(u))` for `t ≥ 0`. -/
def schwartzSuperMulExpNeg (β : DysonIndex) (K₀ c d : ℕ) (t : ℝ)
    (H : SchwartzSuperfunction (DysonStepBosonCoord β c d) (K₀ + dysonStepGrassmannRank β c d)) :
    SchwartzSuperfunction (DysonStepBosonCoord β c d) (K₀ + dysonStepGrassmannRank β c d) :=
  (H.smulTemperate (fun u ↦ (Real.exp (-t * dysonStepQBody β c d u) : ℂ))).mulGrassmannRight
    (∑ k ∈ Finset.range (dysonStepGrassmannRank β c d + 1),
      (((-t : ℂ) ^ k) / (k.factorial : ℂ)) • dysonStepQSoul β K₀ c d ^ k)

theorem schwartzSuperMulExpNeg_eval (β : DysonIndex) (K₀ c d : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (H : SchwartzSuperfunction (DysonStepBosonCoord β c d) (K₀ + dysonStepGrassmannRank β c d))
    (u : DysonStepBosonCoord β c d) :
    (schwartzSuperMulExpNeg β K₀ c d t H).eval u =
      H.eval u * dysonStepExpNeg β K₀ c d t u := by
  rw [schwartzSuperMulExpNeg, SchwartzSuperfunction.eval_mulGrassmannRight,
    SchwartzSuperfunction.eval_smulTemperate _
      (hasTemperateGrowth_exp_neg_mul_dysonStepQBody β c d ht),
    dysonStepExpNeg, smul_mul_assoc, mul_smul_comm]

end PaperLib.ProbabilityTheory
