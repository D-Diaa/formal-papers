/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.OscillatorDualPair

/-!
# Joint Harmonics and Compact Dual-Pair Stability on Bargmann–Fock Space

This module develops the Kashiwara–Vergne / Howe joint-harmonic theory on the Bargmann–Fock
space `MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ` for the reductive dual pair
$(\mathrm{U}(p, q), \mathrm{U}(r, s))$ under standard Lean axioms:

1. **Four contraction Laplacians and dual quadratic invariants**: the operators
   `contractionLaplacian{PQPos,PQNeg,RSPos,RSNeg}` and
   `quadraticInvariant{PQPos,PQNeg,RSPos,RSNeg}` arising in the $\mathfrak{p}^{\pm}$-blocks of
   `weilLieHomPQ` and `weilLieHomRS`, with exact `weylAdjoint` duality, joint-harmonics kernel
   `jointHarmonicsSubmodule`, trace ideal `traceIdealSubmodule = jointHarmonicsSubmoduleᗮ`, and
   degree-wise orthogonal decomposition `particleSector_eq_sup_harmonics_trace`.
2. **Compact dual-pair $K_{p,q} \times K_{r,s}$ stability**: the unitary Fock action
   `compactDualPairFockAction` preserves `traceIdealSubmodule`, `jointHarmonicsSubmodule`, and
   each `particleSector`.

## Main declarations

* `UnitaryHoweDuality.contractionLaplacianPQPos`, `UnitaryHoweDuality.contractionLaplacianPQNeg`,
  `UnitaryHoweDuality.contractionLaplacianRSPos`, `UnitaryHoweDuality.contractionLaplacianRSNeg`.
* `UnitaryHoweDuality.quadraticInvariantPQPos`, `UnitaryHoweDuality.quadraticInvariantPQNeg`,
  `UnitaryHoweDuality.quadraticInvariantRSPos`, `UnitaryHoweDuality.quadraticInvariantRSNeg`.
* `UnitaryHoweDuality.jointHarmonicsSubmodule`, `UnitaryHoweDuality.traceIdealSubmodule`,
  `UnitaryHoweDuality.jointHarmonicsSubmodule_eq_orthogonal_traceIdealSubmodule`,
  `UnitaryHoweDuality.particleSector_eq_sup_harmonics_trace`.
* `UnitaryHoweDuality.compactDualPairFockAction_mem_traceIdealSubmodule`,
  `UnitaryHoweDuality.compactDualPairFockAction_mem_jointHarmonicsSubmodule`,
  `UnitaryHoweDuality.compactDualPairFockAction_mem_particleSector`.
-/

public section

namespace UnitaryHoweDuality

open WeylAlgebra
open scoped InnerProductSpace ComplexOrder Matrix

/-! ### 1. Contraction Laplacians, Dual Quadratic Invariants, and Joint Harmonics -/

section Harmonics

/-- Left positive-sector contraction Laplacian
$\Delta^{\mathrm{PQ}+}_{i,j} = \sum_{\alpha} \partial_{(.inl\,i,.inl\,\alpha)}
\partial_{(.inr\,j,.inl\,\alpha)}$. -/
noncomputable def contractionLaplacianPQPos (p q r s : ℕ) (i : Fin p) (j : Fin q) :
    WeylAlgebra ℂ (ModeIndex p q r s) :=
  ∑ α : Fin r, D ℂ (.inl i, .inl α) * D ℂ (.inr j, .inl α)

/-- Left negative-sector contraction Laplacian
$\Delta^{\mathrm{PQ}-}_{i,j} = \sum_{\beta} \partial_{(.inl\,i,.inr\,\beta)}
\partial_{(.inr\,j,.inr\,\beta)}$. -/
noncomputable def contractionLaplacianPQNeg (p q r s : ℕ) (i : Fin p) (j : Fin q) :
    WeylAlgebra ℂ (ModeIndex p q r s) :=
  ∑ β : Fin s, D ℂ (.inl i, .inr β) * D ℂ (.inr j, .inr β)

/-- Right positive-sector contraction Laplacian
$\Delta^{\mathrm{RS}+}_{\alpha,\beta} = \sum_{i} \partial_{(.inl\,i,.inl\,\alpha)}
\partial_{(.inl\,i,.inr\,\beta)}$. -/
noncomputable def contractionLaplacianRSPos (p q r s : ℕ) (α : Fin r) (β : Fin s) :
    WeylAlgebra ℂ (ModeIndex p q r s) :=
  ∑ i : Fin p, D ℂ (.inl i, .inl α) * D ℂ (.inl i, .inr β)

/-- Right negative-sector contraction Laplacian
$\Delta^{\mathrm{RS}-}_{\alpha,\beta} = \sum_{j} \partial_{(.inr\,j,.inl\,\alpha)}
\partial_{(.inr\,j,.inr\,\beta)}$. -/
noncomputable def contractionLaplacianRSNeg (p q r s : ℕ) (α : Fin r) (β : Fin s) :
    WeylAlgebra ℂ (ModeIndex p q r s) :=
  ∑ j : Fin q, D ℂ (.inr j, .inl α) * D ℂ (.inr j, .inr β)

/-- Dual quadratic multiplication operator to `contractionLaplacianPQPos`. -/
noncomputable def quadraticInvariantPQPos (p q r s : ℕ) (i : Fin p) (j : Fin q) :
    WeylAlgebra ℂ (ModeIndex p q r s) :=
  ∑ α : Fin r, X ℂ (.inr j, .inl α) * X ℂ (.inl i, .inl α)

/-- Dual quadratic multiplication operator to `contractionLaplacianPQNeg`. -/
noncomputable def quadraticInvariantPQNeg (p q r s : ℕ) (i : Fin p) (j : Fin q) :
    WeylAlgebra ℂ (ModeIndex p q r s) :=
  ∑ β : Fin s, X ℂ (.inr j, .inr β) * X ℂ (.inl i, .inr β)

/-- Dual quadratic multiplication operator to `contractionLaplacianRSPos`. -/
noncomputable def quadraticInvariantRSPos (p q r s : ℕ) (α : Fin r) (β : Fin s) :
    WeylAlgebra ℂ (ModeIndex p q r s) :=
  ∑ i : Fin p, X ℂ (.inl i, .inr β) * X ℂ (.inl i, .inl α)

/-- Dual quadratic multiplication operator to `contractionLaplacianRSNeg`. -/
noncomputable def quadraticInvariantRSNeg (p q r s : ℕ) (α : Fin r) (β : Fin s) :
    WeylAlgebra ℂ (ModeIndex p q r s) :=
  ∑ j : Fin q, X ℂ (.inr j, .inr β) * X ℂ (.inr j, .inl α)

theorem contractionLaplacianPQPos_def (p q r s : ℕ) (i : Fin p) (j : Fin q) :
    contractionLaplacianPQPos p q r s i j =
      ∑ α : Fin r, D ℂ (.inl i, .inl α) * D ℂ (.inr j, .inl α) := by rfl

theorem contractionLaplacianPQNeg_def (p q r s : ℕ) (i : Fin p) (j : Fin q) :
    contractionLaplacianPQNeg p q r s i j =
      ∑ β : Fin s, D ℂ (.inl i, .inr β) * D ℂ (.inr j, .inr β) := by rfl

theorem contractionLaplacianRSPos_def (p q r s : ℕ) (α : Fin r) (β : Fin s) :
    contractionLaplacianRSPos p q r s α β =
      ∑ i : Fin p, D ℂ (.inl i, .inl α) * D ℂ (.inl i, .inr β) := by rfl

theorem contractionLaplacianRSNeg_def (p q r s : ℕ) (α : Fin r) (β : Fin s) :
    contractionLaplacianRSNeg p q r s α β =
      ∑ j : Fin q, D ℂ (.inr j, .inl α) * D ℂ (.inr j, .inr β) := by rfl

theorem quadraticInvariantPQPos_def (p q r s : ℕ) (i : Fin p) (j : Fin q) :
    quadraticInvariantPQPos p q r s i j =
      ∑ α : Fin r, X ℂ (.inr j, .inl α) * X ℂ (.inl i, .inl α) := by rfl

theorem quadraticInvariantPQNeg_def (p q r s : ℕ) (i : Fin p) (j : Fin q) :
    quadraticInvariantPQNeg p q r s i j =
      ∑ β : Fin s, X ℂ (.inr j, .inr β) * X ℂ (.inl i, .inr β) := by rfl

theorem quadraticInvariantRSPos_def (p q r s : ℕ) (α : Fin r) (β : Fin s) :
    quadraticInvariantRSPos p q r s α β =
      ∑ i : Fin p, X ℂ (.inl i, .inr β) * X ℂ (.inl i, .inl α) := by rfl

theorem quadraticInvariantRSNeg_def (p q r s : ℕ) (α : Fin r) (β : Fin s) :
    quadraticInvariantRSNeg p q r s α β =
      ∑ j : Fin q, X ℂ (.inr j, .inr β) * X ℂ (.inr j, .inl α) := by rfl

@[simp]
theorem weylAdjoint_contractionLaplacianPQPos (p q r s : ℕ) (i : Fin p) (j : Fin q) :
    weylAdjoint (ModeIndex p q r s) (contractionLaplacianPQPos p q r s i j) =
      quadraticInvariantPQPos p q r s i j := by
  simp [contractionLaplacianPQPos, quadraticInvariantPQPos, weylAdjoint_mul, weylAdjoint_D]

@[simp]
theorem weylAdjoint_contractionLaplacianPQNeg (p q r s : ℕ) (i : Fin p) (j : Fin q) :
    weylAdjoint (ModeIndex p q r s) (contractionLaplacianPQNeg p q r s i j) =
      quadraticInvariantPQNeg p q r s i j := by
  simp [contractionLaplacianPQNeg, quadraticInvariantPQNeg, weylAdjoint_mul, weylAdjoint_D]

@[simp]
theorem weylAdjoint_contractionLaplacianRSPos (p q r s : ℕ) (α : Fin r) (β : Fin s) :
    weylAdjoint (ModeIndex p q r s) (contractionLaplacianRSPos p q r s α β) =
      quadraticInvariantRSPos p q r s α β := by
  simp [contractionLaplacianRSPos, quadraticInvariantRSPos, weylAdjoint_mul, weylAdjoint_D]

@[simp]
theorem weylAdjoint_contractionLaplacianRSNeg (p q r s : ℕ) (α : Fin r) (β : Fin s) :
    weylAdjoint (ModeIndex p q r s) (contractionLaplacianRSNeg p q r s α β) =
      quadraticInvariantRSNeg p q r s α β := by
  simp [contractionLaplacianRSNeg, quadraticInvariantRSNeg, weylAdjoint_mul, weylAdjoint_D]

@[simp]
theorem weylAdjoint_quadraticInvariantPQPos (p q r s : ℕ) (i : Fin p) (j : Fin q) :
    weylAdjoint (ModeIndex p q r s) (quadraticInvariantPQPos p q r s i j) =
      contractionLaplacianPQPos p q r s i j := by
  rw [← weylAdjoint_contractionLaplacianPQPos, weylAdjoint_involutive]

@[simp]
theorem weylAdjoint_quadraticInvariantPQNeg (p q r s : ℕ) (i : Fin p) (j : Fin q) :
    weylAdjoint (ModeIndex p q r s) (quadraticInvariantPQNeg p q r s i j) =
      contractionLaplacianPQNeg p q r s i j := by
  rw [← weylAdjoint_contractionLaplacianPQNeg, weylAdjoint_involutive]

@[simp]
theorem weylAdjoint_quadraticInvariantRSPos (p q r s : ℕ) (α : Fin r) (β : Fin s) :
    weylAdjoint (ModeIndex p q r s) (quadraticInvariantRSPos p q r s α β) =
      contractionLaplacianRSPos p q r s α β := by
  rw [← weylAdjoint_contractionLaplacianRSPos, weylAdjoint_involutive]

@[simp]
theorem weylAdjoint_quadraticInvariantRSNeg (p q r s : ℕ) (α : Fin r) (β : Fin s) :
    weylAdjoint (ModeIndex p q r s) (quadraticInvariantRSNeg p q r s α β) =
      contractionLaplacianRSNeg p q r s α β := by
  rw [← weylAdjoint_contractionLaplacianRSNeg, weylAdjoint_involutive]

private lemma weilLieHomRS_single (p q r s : ℕ) (c d : Fin r ⊕ Fin s) :
    weilLieHomRS p q r s (Matrix.single c d 1) =
      bogoliubovDualPairEquiv p q r s
        ((∑ a : Fin p ⊕ Fin q, X ℂ (a, c) * D ℂ (a, d)) +
          (if c = d then (((p + q : ℂ) / 2) • (1 : WeylAlgebra ℂ (ModeIndex p q r s)))
            else 0)) := by
  rw [weilLieHomRS_def]
  congr 1
  have hsum :
      (∑ c' : Fin r ⊕ Fin s, ∑ d' : Fin r ⊕ Fin s,
          (Matrix.single c d (1 : ℂ) c' d') •
            (∑ a : Fin p ⊕ Fin q, X ℂ (a, c') * D ℂ (a, d'))) =
        ∑ a : Fin p ⊕ Fin q, X ℂ (a, c) * D ℂ (a, d) := by
    rw [Finset.sum_eq_single c
      (fun c' _ hc' ↦ Finset.sum_eq_zero fun d' _ ↦ by
        simp only [Matrix.single_apply, hc'.symm, false_and, ↓reduceIte, zero_smul])
      (fun hc ↦ absurd (Finset.mem_univ c) hc)]
    rw [Finset.sum_eq_single d
      (fun d' _ hd' ↦ by
        simp only [Matrix.single_apply, hd'.symm, and_false, ↓reduceIte, zero_smul])
      (fun hd ↦ absurd (Finset.mem_univ d) hd)]
    simp only [Matrix.single_apply, and_self, ↓reduceIte, one_smul]
  rw [hsum]
  congr 1
  by_cases hcd : c = d
  · subst hcd
    simp [Matrix.trace_single_eq_same]
  · simp [hcd, Matrix.trace_single_eq_of_ne _ _ _ hcd]

/-- Explicit matrix-unit action of $\mathfrak{gl}_r$ on `weilLieHomRS`. -/
theorem weilLieHomRS_single_inl_inl (p q r s : ℕ) (α α' : Fin r) :
    weilLieHomRS p q r s (Matrix.single (.inl α) (.inl α') 1) =
      (∑ i : Fin p, X ℂ (.inl i, .inl α) * D ℂ (.inl i, .inl α')) -
        (∑ j : Fin q, D ℂ (.inr j, .inl α) * X ℂ (.inr j, .inl α')) +
        (if α = α' then (((p + q : ℂ) / 2) • (1 : WeylAlgebra ℂ (ModeIndex p q r s)))
          else 0) := by
  rw [weilLieHomRS_single, map_add, map_sum, Fintype.sum_sum_type]
  simp only [map_mul, bogoliubovDualPairEquiv_X, bogoliubovDualPairEquiv_D,
    modeIsPositive_inl_inl, modeIsPositive_inr_inl, ↓reduceIte, Bool.false_eq_true, mul_neg,
    Finset.sum_neg_distrib, Sum.inl.injEq, ← sub_eq_add_neg]
  split_ifs with h
  · subst h; simp
  · simp

/-- Explicit matrix-unit action of $\mathfrak{gl}_s$ on `weilLieHomRS`. -/
theorem weilLieHomRS_single_inr_inr (p q r s : ℕ) (β β' : Fin s) :
    weilLieHomRS p q r s (Matrix.single (.inr β) (.inr β') 1) =
      -(∑ i : Fin p, D ℂ (.inl i, .inr β) * X ℂ (.inl i, .inr β')) +
        (∑ j : Fin q, X ℂ (.inr j, .inr β) * D ℂ (.inr j, .inr β')) +
        (if β = β' then (((p + q : ℂ) / 2) • (1 : WeylAlgebra ℂ (ModeIndex p q r s)))
          else 0) := by
  rw [weilLieHomRS_single, map_add, map_sum, Fintype.sum_sum_type]
  simp only [map_mul, bogoliubovDualPairEquiv_X, bogoliubovDualPairEquiv_D,
    modeIsPositive_inl_inr, modeIsPositive_inr_inr, ↓reduceIte, Bool.false_eq_true, mul_neg,
    Finset.sum_neg_distrib, Sum.inr.injEq]
  split_ifs with h
  · subst h; simp
  · simp

/-- Explicit matrix-unit action of $\mathfrak{p}^+_{r,s}$ on `weilLieHomRS`. -/
theorem weilLieHomRS_single_inl_inr (p q r s : ℕ) (α : Fin r) (β : Fin s) :
    weilLieHomRS p q r s (Matrix.single (.inl α) (.inr β) 1) =
      -(∑ i : Fin p, X ℂ (.inl i, .inl α) * X ℂ (.inl i, .inr β)) +
        (∑ j : Fin q, D ℂ (.inr j, .inl α) * D ℂ (.inr j, .inr β)) := by
  rw [weilLieHomRS_single]
  simp only [reduceCtorEq, ↓reduceIte, add_zero, map_sum, Fintype.sum_sum_type, map_add,
    map_mul, bogoliubovDualPairEquiv_X, bogoliubovDualPairEquiv_D, modeIsPositive_inl_inl,
    modeIsPositive_inl_inr, modeIsPositive_inr_inl, modeIsPositive_inr_inr, Bool.false_eq_true,
    mul_neg, Finset.sum_neg_distrib]

/-- Explicit matrix-unit action of $\mathfrak{p}^-_{r,s}$ on `weilLieHomRS`. -/
theorem weilLieHomRS_single_inr_inl (p q r s : ℕ) (β : Fin s) (α : Fin r) :
    weilLieHomRS p q r s (Matrix.single (.inr β) (.inl α) 1) =
      (∑ i : Fin p, D ℂ (.inl i, .inr β) * D ℂ (.inl i, .inl α)) -
        (∑ j : Fin q, X ℂ (.inr j, .inr β) * X ℂ (.inr j, .inl α)) := by
  rw [weilLieHomRS_single]
  simp only [reduceCtorEq, ↓reduceIte, add_zero, map_sum, Fintype.sum_sum_type, map_add,
    map_mul, bogoliubovDualPairEquiv_X, bogoliubovDualPairEquiv_D, modeIsPositive_inl_inl,
    modeIsPositive_inl_inr, modeIsPositive_inr_inl, modeIsPositive_inr_inr, Bool.false_eq_true,
    mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Decomposition of $\omega_{p,q}(E_{i, j})$ into quadratic creation and contraction
Laplacian. -/
theorem weilLieHomPQ_single_inl_inr_eq (p q r s : ℕ) (i : Fin p) (j : Fin q) :
    weilLieHomPQ p q r s (Matrix.single (.inl i) (.inr j) 1) =
      -quadraticInvariantPQPos p q r s i j + contractionLaplacianPQNeg p q r s i j := by
  rw [weilLieHomPQ_single_inl_inr, quadraticInvariantPQPos, contractionLaplacianPQNeg]
  congr 1; simp only [neg_inj]
  exact Finset.sum_congr rfl fun α _ ↦ X_mul_X _ _

/-- Decomposition of $\omega_{p,q}(E_{j, i})$ into contraction Laplacian and quadratic
creation. -/
theorem weilLieHomPQ_single_inr_inl_eq (p q r s : ℕ) (j : Fin q) (i : Fin p) :
    weilLieHomPQ p q r s (Matrix.single (.inr j) (.inl i) 1) =
      contractionLaplacianPQPos p q r s i j - quadraticInvariantPQNeg p q r s i j := by
  rw [weilLieHomPQ_single_inr_inl, contractionLaplacianPQPos, quadraticInvariantPQNeg]
  congr 1
  exact Finset.sum_congr rfl fun α _ ↦ D_mul_D _ _

/-- Decomposition of $\omega_{r,s}(E_{\alpha, \beta})$ into quadratic creation and contraction
Laplacian. -/
theorem weilLieHomRS_single_inl_inr_eq (p q r s : ℕ) (α : Fin r) (β : Fin s) :
    weilLieHomRS p q r s (Matrix.single (.inl α) (.inr β) 1) =
      -quadraticInvariantRSPos p q r s α β + contractionLaplacianRSNeg p q r s α β := by
  rw [weilLieHomRS_single_inl_inr, quadraticInvariantRSPos, contractionLaplacianRSNeg]
  congr 1; simp only [neg_inj]
  exact Finset.sum_congr rfl fun i _ ↦ X_mul_X _ _

/-- Decomposition of $\omega_{r,s}(E_{\beta, \alpha})$ into contraction Laplacian and quadratic
creation. -/
theorem weilLieHomRS_single_inr_inl_eq (p q r s : ℕ) (β : Fin s) (α : Fin r) :
    weilLieHomRS p q r s (Matrix.single (.inr β) (.inl α) 1) =
      contractionLaplacianRSPos p q r s α β - quadraticInvariantRSNeg p q r s α β := by
  rw [weilLieHomRS_single_inr_inl, contractionLaplacianRSPos, quadraticInvariantRSNeg]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ D_mul_D _ _

/-- The subspace of joint harmonics inside `MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ`:
all polynomials annihilated by all four contraction Laplacians. -/
noncomputable def jointHarmonicsSubmodule (p q r s : ℕ) :
    Submodule ℂ (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :=
  (⨅ i : Fin p, ⨅ j : Fin q,
      LinearMap.ker (fockRep _ (contractionLaplacianPQPos p q r s i j))) ⊓
  (⨅ i : Fin p, ⨅ j : Fin q,
      LinearMap.ker (fockRep _ (contractionLaplacianPQNeg p q r s i j))) ⊓
  (⨅ α : Fin r, ⨅ β : Fin s,
      LinearMap.ker (fockRep _ (contractionLaplacianRSPos p q r s α β))) ⊓
  (⨅ α : Fin r, ⨅ β : Fin s,
      LinearMap.ker (fockRep _ (contractionLaplacianRSNeg p q r s α β)))

theorem mem_jointHarmonicsSubmodule_iff {p q r s : ℕ}
    {P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ} :
    P ∈ jointHarmonicsSubmodule p q r s ↔
      (∀ i j, fockRep _ (contractionLaplacianPQPos p q r s i j) P = 0) ∧
      (∀ i j, fockRep _ (contractionLaplacianPQNeg p q r s i j) P = 0) ∧
      (∀ α β, fockRep _ (contractionLaplacianRSPos p q r s α β) P = 0) ∧
      (∀ α β, fockRep _ (contractionLaplacianRSNeg p q r s α β) P = 0) := by
  simp only [jointHarmonicsSubmodule, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  tauto

/-- The trace ideal inside `MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ`, spanned by the
ranges of the four quadratic multiplication operators. -/
noncomputable def traceIdealSubmodule (p q r s : ℕ) :
    Submodule ℂ (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :=
  (⨆ i : Fin p, ⨆ j : Fin q,
    LinearMap.range (fockRep _ (quadraticInvariantPQPos p q r s i j))) ⊔
  (⨆ i : Fin p, ⨆ j : Fin q,
    LinearMap.range (fockRep _ (quadraticInvariantPQNeg p q r s i j))) ⊔
  (⨆ α : Fin r, ⨆ β : Fin s,
    LinearMap.range (fockRep _ (quadraticInvariantRSPos p q r s α β))) ⊔
  (⨆ α : Fin r, ⨆ β : Fin s,
    LinearMap.range (fockRep _ (quadraticInvariantRSNeg p q r s α β)))

theorem fockRep_quadraticInvariantPQPos_mem_traceIdealSubmodule (p q r s : ℕ)
    (i : Fin p) (j : Fin q)
    (R : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :
    fockRep _ (quadraticInvariantPQPos p q r s i j) R ∈ traceIdealSubmodule p q r s := by
  refine Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left ?_))
  exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem j ⟨R, rfl⟩)

theorem fockRep_quadraticInvariantPQNeg_mem_traceIdealSubmodule (p q r s : ℕ)
    (i : Fin p) (j : Fin q)
    (R : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :
    fockRep _ (quadraticInvariantPQNeg p q r s i j) R ∈ traceIdealSubmodule p q r s := by
  refine Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right ?_))
  exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem j ⟨R, rfl⟩)

theorem fockRep_quadraticInvariantRSPos_mem_traceIdealSubmodule (p q r s : ℕ)
    (α : Fin r) (β : Fin s)
    (R : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :
    fockRep _ (quadraticInvariantRSPos p q r s α β) R ∈ traceIdealSubmodule p q r s := by
  refine Submodule.mem_sup_left (Submodule.mem_sup_right ?_)
  exact Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem β ⟨R, rfl⟩)

theorem fockRep_quadraticInvariantRSNeg_mem_traceIdealSubmodule (p q r s : ℕ)
    (α : Fin r) (β : Fin s)
    (R : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :
    fockRep _ (quadraticInvariantRSNeg p q r s α β) R ∈ traceIdealSubmodule p q r s := by
  refine Submodule.mem_sup_right ?_
  exact Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem β ⟨R, rfl⟩)

/-- **Exact Fischer orthogonality**: `jointHarmonicsSubmodule p q r s` is the exact orthogonal
complement of `traceIdealSubmodule p q r s`. -/
theorem jointHarmonicsSubmodule_eq_orthogonal_traceIdealSubmodule (p q r s : ℕ) :
    jointHarmonicsSubmodule p q r s = (traceIdealSubmodule p q r s)ᗮ := by
  ext P
  rw [Submodule.mem_orthogonal, mem_jointHarmonicsSubmodule_iff]
  have hiff : ∀ (w wadj : WeylAlgebra ℂ (ModeIndex p q r s)),
      weylAdjoint (ModeIndex p q r s) w = wadj →
      ((∀ u ∈ LinearMap.range (fockRep _ w), ⟪u, P⟫_ℂ = 0) ↔
        fockRep _ wadj P = 0) := by
    intro w wadj hadj
    constructor
    · intro h
      have h0 := h _ ⟨fockRep _ wadj P, rfl⟩
      rw [inner_fockRep_left, hadj, inner_self_eq_zero] at h0
      exact h0
    · rintro hp _ ⟨R, rfl⟩
      rw [inner_fockRep_left, hadj, hp, inner_zero_right]
  have hsub : ∀ (S₁ S₂ : Submodule ℂ (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ)),
      (∀ u ∈ S₁ ⊔ S₂, ⟪u, P⟫_ℂ = 0) ↔
        (∀ u ∈ S₁, ⟪u, P⟫_ℂ = 0) ∧ (∀ u ∈ S₂, ⟪u, P⟫_ℂ = 0) := by
    intro S₁ S₂
    refine ⟨fun h ↦ ⟨fun u hu ↦ h u (Submodule.mem_sup_left hu),
        fun u hu ↦ h u (Submodule.mem_sup_right hu)⟩, ?_⟩
    rintro ⟨h1, h2⟩ u hu
    rcases Submodule.mem_sup.mp hu with ⟨a, ha, b, hb, rfl⟩
    rw [inner_add_left, h1 a ha, h2 b hb, add_zero]
  have hiSup : ∀ {ι : Type}
      (S : ι → Submodule ℂ (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ)),
      (∀ u ∈ ⨆ i, S i, ⟪u, P⟫_ℂ = 0) ↔ ∀ i, ∀ u ∈ S i, ⟪u, P⟫_ℂ = 0 := by
    intro ι S
    refine ⟨fun h i u hu ↦ h u (Submodule.mem_iSup_of_mem i hu), fun h u hu ↦ ?_⟩
    exact Submodule.iSup_induction S (motive := fun y ↦ ⟪y, P⟫_ℂ = 0) hu h
      (inner_zero_left _) fun a b ha hb ↦ by rw [inner_add_left, ha, hb, add_zero]
  rw [traceIdealSubmodule, hsub, hsub, hsub, ← and_assoc, ← and_assoc]
  refine and_congr (and_congr (and_congr ?_ ?_) ?_) ?_ <;>
    exact (by
      rw [hiSup]
      refine forall_congr' fun _ ↦ (by
        rw [hiSup]; exact forall_congr' fun _ ↦ (hiff _ _ (by simp)).symm))

theorem traceIdealSubmodule_le_orthogonal_jointHarmonics (p q r s : ℕ) :
    traceIdealSubmodule p q r s ≤ (jointHarmonicsSubmodule p q r s)ᗮ := by
  rw [jointHarmonicsSubmodule_eq_orthogonal_traceIdealSubmodule]
  exact Submodule.le_orthogonal_orthogonal _

private lemma isHomogeneous_pderiv_succ {σ : Type*} {p : MvPolynomial σ ℂ} {n : ℕ}
    (hp : p.IsHomogeneous (n + 1)) (i : σ) : (MvPolynomial.pderiv i p).IsHomogeneous n := by
  intro d hd
  rw [MvPolynomial.coeff_pderiv] at hd
  have hdeg := hp (left_ne_zero_of_mul hd)
  simp only [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  omega

private lemma pderiv_eq_zero_of_isHomogeneous_zero {σ : Type*} {p : MvPolynomial σ ℂ}
    (hp : p.IsHomogeneous 0) (i : σ) : MvPolynomial.pderiv i p = 0 := by
  ext d
  have hdeg : (d + Finsupp.single i 1).degree ≠ 0 := by
    rw [map_add, Finsupp.degree_single]
    simp
  rw [MvPolynomial.coeff_pderiv, hp.coeff_eq_zero hdeg, zero_mul]
  simp

private lemma fockRep_mul_D_mem_particleSector {σ : Type*} {n : ℕ}
    {P : MvPolynomial.FischerSpace σ ℂ} (hP : P ∈ particleSector σ (n + 2)) (a b : σ) :
    fockRep σ (D ℂ a * D ℂ b) P ∈ particleSector σ n := by
  rw [mem_particleSector_iff] at hP ⊢
  rw [map_mul, mul_apply_eq_comp, fockRep_D, fockRep_D,
    MvPolynomial.FischerSpace.ofFischer_toFischer, MvPolynomial.FischerSpace.ofFischer_toFischer]
  exact isHomogeneous_pderiv_succ (isHomogeneous_pderiv_succ hP b) a

private lemma fockRep_mul_D_eq_zero_of_lt_two {σ : Type*} {n : ℕ} (hn : n < 2)
    {P : MvPolynomial.FischerSpace σ ℂ} (hP : P ∈ particleSector σ n) (a b : σ) :
    fockRep σ (D ℂ a * D ℂ b) P = 0 := by
  rw [mem_particleSector_iff] at hP
  rw [map_mul, mul_apply_eq_comp, fockRep_D, fockRep_D,
    MvPolynomial.FischerSpace.ofFischer_toFischer]
  rcases n with _ | _ | _
  · rw [pderiv_eq_zero_of_isHomogeneous_zero hP b, map_zero,
      MvPolynomial.FischerSpace.toFischer_zero]
  · have h1 := isHomogeneous_pderiv_succ hP b
    rw [pderiv_eq_zero_of_isHomogeneous_zero h1 a, MvPolynomial.FischerSpace.toFischer_zero]
  · omega

private lemma fockRep_mul_X_mem_particleSector {σ : Type*} {n : ℕ}
    {P : MvPolynomial.FischerSpace σ ℂ} (hP : P ∈ particleSector σ n) (a b : σ) :
    fockRep σ (X ℂ a * X ℂ b) P ∈ particleSector σ (n + 2) := by
  rw [mem_particleSector_iff] at hP ⊢
  rw [map_mul, mul_apply_eq_comp, fockRep_X, fockRep_X,
    MvPolynomial.FischerSpace.ofFischer_toFischer, MvPolynomial.FischerSpace.ofFischer_toFischer,
    show n + 2 = 1 + (1 + n) by omega]
  exact (MvPolynomial.isHomogeneous_X (R := ℂ) a).mul
    ((MvPolynomial.isHomogeneous_X (R := ℂ) b).mul hP)

private lemma fockRep_contractionLaplacian_mem_particleSector {σ : Type*} {ι : Type*}
    [Fintype ι] (f g : ι → σ) {n : ℕ} {P : MvPolynomial.FischerSpace σ ℂ}
    (hP : P ∈ particleSector σ (n + 2)) :
    fockRep σ (∑ k : ι, D ℂ (f k) * D ℂ (g k)) P ∈ particleSector σ n := by
  rw [map_sum, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun k _ ↦ fockRep_mul_D_mem_particleSector hP (f k) (g k)

private lemma fockRep_quadraticInvariant_mem_particleSector {σ : Type*} {ι : Type*}
    [Fintype ι] (f g : ι → σ) {n : ℕ} {P : MvPolynomial.FischerSpace σ ℂ}
    (hP : P ∈ particleSector σ n) :
    fockRep σ (∑ k : ι, X ℂ (f k) * X ℂ (g k)) P ∈ particleSector σ (n + 2) := by
  rw [map_sum, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun k _ ↦ fockRep_mul_X_mem_particleSector hP (f k) (g k)

private lemma particleSector_equiv_homogeneousSubmodule (σ : Type*) (n : ℕ) :
    particleSector σ n = (MvPolynomial.homogeneousSubmodule σ ℂ n).map
      (MvPolynomial.FischerSpace.equiv (σ := σ) (𝕜 := ℂ)).toLinearMap := by
  ext P
  rw [mem_particleSector_iff, Submodule.mem_map]
  constructor
  · intro h
    refine ⟨P.ofFischer, (MvPolynomial.mem_homogeneousSubmodule n P.ofFischer).mpr h, ?_⟩
    simp [MvPolynomial.FischerSpace.equiv_apply]
  · rintro ⟨p, hp, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, MvPolynomial.FischerSpace.equiv_apply,
      MvPolynomial.FischerSpace.ofFischer_toFischer]
    exact (MvPolynomial.mem_homogeneousSubmodule n p).mp hp

private lemma finiteDimensional_particleSector (σ : Type*) [Finite σ] (n : ℕ) :
    FiniteDimensional ℂ (particleSector σ n) := by
  rw [particleSector_equiv_homogeneousSubmodule]
  have := TauCeti.homogeneousSubmodule_moduleFinite (σ := σ) (R := ℂ) n
  exact Module.Finite.map _ _

private lemma exists_add_mem_mem_orthogonal_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : Submodule ℂ E) [FiniteDimensional ℂ T] (P : E) :
    ∃ y ∈ T, ∃ z ∈ Tᗮ, P = y + z := by
  let b := stdOrthonormalBasis ℂ T
  let y : E := ∑ k, ⟪(b k : E), P⟫_ℂ • (b k : E)
  refine ⟨y, Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (b k).2, P - y, ?_,
    (add_sub_cancel y P).symm⟩
  rw [Submodule.mem_orthogonal]
  have hbasis : ∀ j, ⟪(b j : E), P - y⟫_ℂ = 0 := fun j ↦ by
    have hyj : ⟪(b j : E), y⟫_ℂ = ⟪(b j : E), P⟫_ℂ := by
      simp only [y, inner_sum, inner_smul_right]
      have ho : ∀ k, ⟪(b j : E), (b k : E)⟫_ℂ = if j = k then 1 else 0 := fun k ↦
        orthonormal_iff_ite.mp b.orthonormal j k
      simp [ho]
    rw [inner_sub_right, hyj, sub_self]
  intro u hu
  have hu_eq : u = ∑ j, ⟪(b j : E), u⟫_ℂ • (b j : E) := by
    have hs := congrArg Subtype.val (b.sum_repr' ⟨u, hu⟩)
    simpa using hs.symm
  rw [hu_eq, sum_inner]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [inner_smul_left, hbasis j, mul_zero]

/-- **Degree-wise Kashiwara–Vergne orthogonal harmonic decomposition**: every homogeneous
polynomial of total degree $n$ in `MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ` splits
orthogonally into a joint harmonic polynomial and a trace-ideal polynomial of degree $n$. -/
theorem particleSector_eq_sup_harmonics_trace (p q r s n : ℕ) :
    particleSector (ModeIndex p q r s) n =
      (jointHarmonicsSubmodule p q r s ⊓ particleSector (ModeIndex p q r s) n) ⊔
        (traceIdealSubmodule p q r s ⊓ particleSector (ModeIndex p q r s) n) := by
  apply le_antisymm _ (sup_le inf_le_right inf_le_right)
  intro P hP
  let T : Submodule ℂ (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :=
    traceIdealSubmodule p q r s ⊓ particleSector (ModeIndex p q r s) n
  have : FiniteDimensional ℂ (particleSector (ModeIndex p q r s) n) :=
    finiteDimensional_particleSector _ n
  have : FiniteDimensional ℂ T := Submodule.finiteDimensional_inf_right _ _
  rcases exists_add_mem_mem_orthogonal_of_finiteDimensional T P with ⟨y, hy, z, hz, rfl⟩
  have hz_deg : z ∈ particleSector (ModeIndex p q r s) n := by
    have hsub := Submodule.sub_mem _ hP hy.2
    simpa [add_sub_cancel_left] using hsub
  have hz_harm : z ∈ jointHarmonicsSubmodule p q r s := by
    have kill_pair : ∀ (c qop : WeylAlgebra ℂ (ModeIndex p q r s)),
        weylAdjoint (ModeIndex p q r s) qop = c →
        (fockRep _ qop (fockRep _ c z) ∈ traceIdealSubmodule p q r s) →
        (fockRep _ qop (fockRep _ c z) ∈ particleSector (ModeIndex p q r s) n) →
        fockRep _ c z = 0 := by
      intro c qop hadj hT1 hT2
      have h0 : ⟪fockRep _ qop (fockRep _ c z), z⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal T z).mp hz _ ⟨hT1, hT2⟩
      rw [inner_fockRep_left, hadj, inner_self_eq_zero] at h0
      exact h0
    rcases Nat.lt_or_ge n 2 with hn | hn
    · rw [mem_jointHarmonicsSubmodule_iff]
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun α β ↦ ?_, fun α β ↦ ?_⟩
      · rw [contractionLaplacianPQPos_def, map_sum, LinearMap.sum_apply]
        exact Finset.sum_eq_zero fun _ _ ↦ fockRep_mul_D_eq_zero_of_lt_two hn hz_deg _ _
      · rw [contractionLaplacianPQNeg_def, map_sum, LinearMap.sum_apply]
        exact Finset.sum_eq_zero fun _ _ ↦ fockRep_mul_D_eq_zero_of_lt_two hn hz_deg _ _
      · rw [contractionLaplacianRSPos_def, map_sum, LinearMap.sum_apply]
        exact Finset.sum_eq_zero fun _ _ ↦ fockRep_mul_D_eq_zero_of_lt_two hn hz_deg _ _
      · rw [contractionLaplacianRSNeg_def, map_sum, LinearMap.sum_apply]
        exact Finset.sum_eq_zero fun _ _ ↦ fockRep_mul_D_eq_zero_of_lt_two hn hz_deg _ _
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [mem_jointHarmonicsSubmodule_iff]
      refine ⟨fun i j ↦ kill_pair _ _ (weylAdjoint_quadraticInvariantPQPos p q r s i j)
          (fockRep_quadraticInvariantPQPos_mem_traceIdealSubmodule p q r s i j _) ?_,
        fun i j ↦ kill_pair _ _ (weylAdjoint_quadraticInvariantPQNeg p q r s i j)
          (fockRep_quadraticInvariantPQNeg_mem_traceIdealSubmodule p q r s i j _) ?_,
        fun α β ↦ kill_pair _ _ (weylAdjoint_quadraticInvariantRSPos p q r s α β)
          (fockRep_quadraticInvariantRSPos_mem_traceIdealSubmodule p q r s α β _) ?_,
        fun α β ↦ kill_pair _ _ (weylAdjoint_quadraticInvariantRSNeg p q r s α β)
          (fockRep_quadraticInvariantRSNeg_mem_traceIdealSubmodule p q r s α β _) ?_⟩
      · rw [quadraticInvariantPQPos_def, contractionLaplacianPQPos_def]
        exact fockRep_quadraticInvariant_mem_particleSector _ _
          (fockRep_contractionLaplacian_mem_particleSector _ _ hz_deg)
      · rw [quadraticInvariantPQNeg_def, contractionLaplacianPQNeg_def]
        exact fockRep_quadraticInvariant_mem_particleSector _ _
          (fockRep_contractionLaplacian_mem_particleSector _ _ hz_deg)
      · rw [quadraticInvariantRSPos_def, contractionLaplacianRSPos_def]
        exact fockRep_quadraticInvariant_mem_particleSector _ _
          (fockRep_contractionLaplacian_mem_particleSector _ _ hz_deg)
      · rw [quadraticInvariantRSNeg_def, contractionLaplacianRSNeg_def]
        exact fockRep_quadraticInvariant_mem_particleSector _ _
          (fockRep_contractionLaplacian_mem_particleSector _ _ hz_deg)
  rw [add_comm y z]
  exact Submodule.add_mem_sup ⟨hz_harm, hz_deg⟩ hy

end Harmonics

/-! ### 2. Stability Under the Compact Dual-Pair Group $K_{p,q} \times K_{r,s}$ -/

section CompactStability

private lemma unitary_inv_apply {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (a b : Fin n) :
    ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) a b = star (U.1 b a) :=
  congrFun (congrFun (Matrix.UnitaryGroup.inv_val (A := U)) a) b

private lemma compactDualPairMatrix_inv (p q r s : ℕ)
    (k : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ)) :
    compactDualPairMatrix p q r s k⁻¹ = (compactDualPairMatrix p q r s k)ᴴ := by
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
  rw [Matrix.conjTranspose_apply, compactDualPairMatrix_def, compactDualPairMatrix_def]
  rcases a₁ with i₁ | j₁ <;> rcases c₁ with α₁ | β₁ <;>
    rcases a₂ with i₂ | j₂ <;> rcases c₂ with α₂ | β₂ <;>
    simp [unitary_inv_apply, star_mul] <;> ring

/-- Inverse of `compactDualPairFockAction` is given by `k⁻¹`. -/
theorem compactDualPairFockAction_symm (p q r s : ℕ)
    (k : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ)) :
    (compactDualPairFockAction p q r s k).symm = compactDualPairFockAction p q r s k⁻¹ := by
  refine LinearIsometryEquiv.ext fun P ↦ ?_
  apply (compactDualPairFockAction p q r s k).injective
  simp only [LinearIsometryEquiv.apply_symm_apply]
  apply MvPolynomial.FischerSpace.ofFischer_injective
  simp only [compactDualPairFockAction_def, ofFischer_fockUnitaryEquiv,
    ← TauCeti.polynomialAction_mul_apply, compactDualPairMatrix_inv,
    compactDualPairMatrix_mul_conjTranspose, TauCeti.polynomialAction_one, AlgHom.coe_id,
    id_eq]

private lemma weylUnitaryAlgEquiv_compact_X_inl_inl (p q r s : ℕ)
    (k : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ))
    (i₂ : Fin p) (α₂ : Fin r) :
    weylUnitaryAlgEquiv (compactDualPairMatrix p q r s k)
        (compactDualPairMatrix_conjTranspose_mul p q r s k)
        (compactDualPairMatrix_mul_conjTranspose p q r s k) (X ℂ (.inl i₂, .inl α₂)) =
      ∑ i₁ : Fin p, ∑ α₁ : Fin r,
        (k.1.1.1 i₁ i₂ * k.2.1.1 α₁ α₂) • X ℂ (.inl i₁, .inl α₁) := by
  rw [weylUnitaryAlgEquiv_X, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [Fintype.sum_sum_type, compactDualPairMatrix_def]

private lemma weylUnitaryAlgEquiv_compact_X_inl_inr (p q r s : ℕ)
    (k : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ))
    (i₂ : Fin p) (β₂ : Fin s) :
    weylUnitaryAlgEquiv (compactDualPairMatrix p q r s k)
        (compactDualPairMatrix_conjTranspose_mul p q r s k)
        (compactDualPairMatrix_mul_conjTranspose p q r s k) (X ℂ (.inl i₂, .inr β₂)) =
      ∑ i₁ : Fin p, ∑ β₁ : Fin s,
        (star (k.1.1.1 i₁ i₂) * star (k.2.2.1 β₁ β₂)) • X ℂ (.inl i₁, .inr β₁) := by
  rw [weylUnitaryAlgEquiv_X, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [Fintype.sum_sum_type, compactDualPairMatrix_def]

private lemma weylUnitaryAlgEquiv_compact_X_inr_inl (p q r s : ℕ)
    (k : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ))
    (j₂ : Fin q) (α₂ : Fin r) :
    weylUnitaryAlgEquiv (compactDualPairMatrix p q r s k)
        (compactDualPairMatrix_conjTranspose_mul p q r s k)
        (compactDualPairMatrix_mul_conjTranspose p q r s k) (X ℂ (.inr j₂, .inl α₂)) =
      ∑ j₁ : Fin q, ∑ α₁ : Fin r,
        (star (k.1.2.1 j₁ j₂) * star (k.2.1.1 α₁ α₂)) • X ℂ (.inr j₁, .inl α₁) := by
  rw [weylUnitaryAlgEquiv_X, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [Fintype.sum_sum_type, compactDualPairMatrix_def]

private lemma weylUnitaryAlgEquiv_compact_X_inr_inr (p q r s : ℕ)
    (k : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ))
    (j₂ : Fin q) (β₂ : Fin s) :
    weylUnitaryAlgEquiv (compactDualPairMatrix p q r s k)
        (compactDualPairMatrix_conjTranspose_mul p q r s k)
        (compactDualPairMatrix_mul_conjTranspose p q r s k) (X ℂ (.inr j₂, .inr β₂)) =
      ∑ j₁ : Fin q, ∑ β₁ : Fin s,
        (k.1.2.1 j₁ j₂ * k.2.2.1 β₁ β₂) • X ℂ (.inr j₁, .inr β₁) := by
  rw [weylUnitaryAlgEquiv_X, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [Fintype.sum_sum_type, compactDualPairMatrix_def]

private lemma unitary_col_inner_star_mul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (a b : Fin n) : (∑ c : Fin n, star (U.1 a c) * U.1 b c) = if a = b then 1 else 0 := by
  have h : (∑ c : Fin n, U.1 a c * star (U.1 b c)) = if a = b then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2) a) b
  have h' := congrArg star h
  simp only [star_sum, star_mul, star_star, mul_comm, apply_ite star, star_one, star_zero] at h'
  exact h'

private lemma unitary_col_inner_mul_star {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (a b : Fin n) : (∑ c : Fin n, U.1 a c * star (U.1 b c)) = if a = b then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
    congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2) a) b

private lemma sum_pair_mul_collapse {m₁ m₂ n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (f₁ f₂ : Fin n → Fin n → ℂ)
    (hf : ∀ γ₁ γ₂ : Fin n, (∑ c : Fin n, f₁ γ₁ c * f₂ γ₂ c) = if γ₁ = γ₂ then 1 else 0)
    (c₁ : Fin m₁ → ℂ) (c₂ : Fin m₂ → ℂ)
    (x₁ : Fin m₁ → Fin n → A) (x₂ : Fin m₂ → Fin n → A) :
    (∑ c : Fin n,
        (∑ j₁ : Fin m₂, ∑ γ₁ : Fin n, (c₂ j₁ * f₁ γ₁ c) • x₂ j₁ γ₁) *
        (∑ i₁ : Fin m₁, ∑ γ₂ : Fin n, (c₁ i₁ * f₂ γ₂ c) • x₁ i₁ γ₂)) =
      ∑ j₁ : Fin m₂, ∑ i₁ : Fin m₁, (c₂ j₁ * c₁ i₁) •
        ∑ γ : Fin n, x₂ j₁ γ * x₁ i₁ γ := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  have h1 : ∀ c : Fin n,
      (∑ x : Fin n, ∑ i₁ : Fin m₁, ∑ y : Fin n,
          (c₂ j₁ * f₁ x c * (c₁ i₁ * f₂ y c)) • (x₂ j₁ x * x₁ i₁ y)) =
        ∑ i₁ : Fin m₁, ∑ x : Fin n, ∑ y : Fin n,
          (c₂ j₁ * f₁ x c * (c₁ i₁ * f₂ y c)) • (x₂ j₁ x * x₁ i₁ y) := fun _ ↦
    Finset.sum_comm
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]
  have h2 : ∀ x : Fin n,
      (∑ c : Fin n, ∑ y : Fin n,
          (c₂ j₁ * f₁ x c * (c₁ i₁ * f₂ y c)) • (x₂ j₁ x * x₁ i₁ y)) =
        ∑ y : Fin n, (∑ c : Fin n, c₂ j₁ * f₁ x c * (c₁ i₁ * f₂ y c)) •
          (x₂ j₁ x * x₁ i₁ y) := fun x ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_smul.symm
  simp_rw [h2]
  have h3 : ∀ x y : Fin n,
      (∑ c : Fin n, c₂ j₁ * f₁ x c * (c₁ i₁ * f₂ y c)) =
        if x = y then c₂ j₁ * c₁ i₁ else 0 := fun x y ↦ by
    calc (∑ c : Fin n, c₂ j₁ * f₁ x c * (c₁ i₁ * f₂ y c))
        = ∑ c : Fin n, (c₂ j₁ * c₁ i₁) * (f₁ x c * f₂ y c) :=
          Finset.sum_congr rfl fun c _ ↦ by ring
      _ = (c₂ j₁ * c₁ i₁) * ∑ c : Fin n, f₁ x c * f₂ y c := (Finset.mul_sum _ _ _).symm
      _ = if x = y then c₂ j₁ * c₁ i₁ else 0 := by rw [hf x y]; split_ifs <;> ring
  simp only [h3, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.smul_sum]

private lemma weylUnitaryAlgEquiv_quadraticInvariantPQPos (p q r s : ℕ)
    (k : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ))
    (i₂ : Fin p) (j₂ : Fin q) :
    weylUnitaryAlgEquiv (compactDualPairMatrix p q r s k)
        (compactDualPairMatrix_conjTranspose_mul p q r s k)
        (compactDualPairMatrix_mul_conjTranspose p q r s k)
        (quadraticInvariantPQPos p q r s i₂ j₂) =
      ∑ j₁ : Fin q, ∑ i₁ : Fin p, (star (k.1.2.1 j₁ j₂) * k.1.1.1 i₁ i₂) •
        quadraticInvariantPQPos p q r s i₁ j₁ := by
  simp only [quadraticInvariantPQPos_def, map_sum, map_mul,
    weylUnitaryAlgEquiv_compact_X_inr_inl, weylUnitaryAlgEquiv_compact_X_inl_inl]
  exact sum_pair_mul_collapse (fun α₁ α ↦ star (k.2.1.1 α₁ α)) (fun α₂ α ↦ k.2.1.1 α₂ α)
    (unitary_col_inner_star_mul k.2.1) (fun i₁ ↦ k.1.1.1 i₁ i₂)
    (fun j₁ ↦ star (k.1.2.1 j₁ j₂))
    (fun i₁ α ↦ (X ℂ (.inl i₁, .inl α) : WeylAlgebra ℂ (ModeIndex p q r s)))
    (fun j₁ α ↦ (X ℂ (.inr j₁, .inl α) : WeylAlgebra ℂ (ModeIndex p q r s)))

private lemma weylUnitaryAlgEquiv_quadraticInvariantPQNeg (p q r s : ℕ)
    (k : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ))
    (i₂ : Fin p) (j₂ : Fin q) :
    weylUnitaryAlgEquiv (compactDualPairMatrix p q r s k)
        (compactDualPairMatrix_conjTranspose_mul p q r s k)
        (compactDualPairMatrix_mul_conjTranspose p q r s k)
        (quadraticInvariantPQNeg p q r s i₂ j₂) =
      ∑ j₁ : Fin q, ∑ i₁ : Fin p, (k.1.2.1 j₁ j₂ * star (k.1.1.1 i₁ i₂)) •
        quadraticInvariantPQNeg p q r s i₁ j₁ := by
  simp only [quadraticInvariantPQNeg_def, map_sum, map_mul,
    weylUnitaryAlgEquiv_compact_X_inr_inr, weylUnitaryAlgEquiv_compact_X_inl_inr]
  exact sum_pair_mul_collapse (fun β₁ β ↦ k.2.2.1 β₁ β) (fun β₂ β ↦ star (k.2.2.1 β₂ β))
    (unitary_col_inner_mul_star k.2.2) (fun i₁ ↦ star (k.1.1.1 i₁ i₂))
    (fun j₁ ↦ k.1.2.1 j₁ j₂)
    (fun i₁ β ↦ (X ℂ (.inl i₁, .inr β) : WeylAlgebra ℂ (ModeIndex p q r s)))
    (fun j₁ β ↦ (X ℂ (.inr j₁, .inr β) : WeylAlgebra ℂ (ModeIndex p q r s)))

private lemma weylUnitaryAlgEquiv_quadraticInvariantRSPos (p q r s : ℕ)
    (k : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ))
    (α₂ : Fin r) (β₂ : Fin s) :
    weylUnitaryAlgEquiv (compactDualPairMatrix p q r s k)
        (compactDualPairMatrix_conjTranspose_mul p q r s k)
        (compactDualPairMatrix_mul_conjTranspose p q r s k)
        (quadraticInvariantRSPos p q r s α₂ β₂) =
      ∑ β₁ : Fin s, ∑ α₁ : Fin r, (star (k.2.2.1 β₁ β₂) * k.2.1.1 α₁ α₂) •
        quadraticInvariantRSPos p q r s α₁ β₁ := by
  simp only [quadraticInvariantRSPos_def, map_sum, map_mul,
    weylUnitaryAlgEquiv_compact_X_inl_inr, weylUnitaryAlgEquiv_compact_X_inl_inl]
  have hsw : ∀ i : Fin p,
      (∑ i₁ : Fin p, ∑ β₁ : Fin s,
          (star (k.1.1.1 i₁ i) * star (k.2.2.1 β₁ β₂)) •
            (X ℂ (.inl i₁, .inr β₁) : WeylAlgebra ℂ (ModeIndex p q r s))) *
        (∑ i₁ : Fin p, ∑ α₁ : Fin r,
          (k.1.1.1 i₁ i * k.2.1.1 α₁ α₂) •
            (X ℂ (.inl i₁, .inl α₁) : WeylAlgebra ℂ (ModeIndex p q r s))) =
      (∑ β₁ : Fin s, ∑ i₁ : Fin p,
          (star (k.2.2.1 β₁ β₂) * star (k.1.1.1 i₁ i)) •
            (X ℂ (.inl i₁, .inr β₁) : WeylAlgebra ℂ (ModeIndex p q r s))) *
        (∑ α₁ : Fin r, ∑ i₁ : Fin p,
          (k.2.1.1 α₁ α₂ * k.1.1.1 i₁ i) •
            (X ℂ (.inl i₁, .inl α₁) : WeylAlgebra ℂ (ModeIndex p q r s))) := fun i ↦ by
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  simp_rw [hsw]
  exact sum_pair_mul_collapse (fun i₁ i ↦ star (k.1.1.1 i₁ i)) (fun i₁ i ↦ k.1.1.1 i₁ i)
    (unitary_col_inner_star_mul k.1.1) (fun α₁ ↦ k.2.1.1 α₁ α₂)
    (fun β₁ ↦ star (k.2.2.1 β₁ β₂))
    (fun α₁ i₁ ↦ (X ℂ (.inl i₁, .inl α₁) : WeylAlgebra ℂ (ModeIndex p q r s)))
    (fun β₁ i₁ ↦ (X ℂ (.inl i₁, .inr β₁) : WeylAlgebra ℂ (ModeIndex p q r s)))

private lemma weylUnitaryAlgEquiv_quadraticInvariantRSNeg (p q r s : ℕ)
    (k : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ))
    (α₂ : Fin r) (β₂ : Fin s) :
    weylUnitaryAlgEquiv (compactDualPairMatrix p q r s k)
        (compactDualPairMatrix_conjTranspose_mul p q r s k)
        (compactDualPairMatrix_mul_conjTranspose p q r s k)
        (quadraticInvariantRSNeg p q r s α₂ β₂) =
      ∑ β₁ : Fin s, ∑ α₁ : Fin r, (k.2.2.1 β₁ β₂ * star (k.2.1.1 α₁ α₂)) •
        quadraticInvariantRSNeg p q r s α₁ β₁ := by
  simp only [quadraticInvariantRSNeg_def, map_sum, map_mul,
    weylUnitaryAlgEquiv_compact_X_inr_inr, weylUnitaryAlgEquiv_compact_X_inr_inl]
  have hsw : ∀ j : Fin q,
      (∑ j₁ : Fin q, ∑ β₁ : Fin s,
          (k.1.2.1 j₁ j * k.2.2.1 β₁ β₂) •
            (X ℂ (.inr j₁, .inr β₁) : WeylAlgebra ℂ (ModeIndex p q r s))) *
        (∑ j₁ : Fin q, ∑ α₁ : Fin r,
          (star (k.1.2.1 j₁ j) * star (k.2.1.1 α₁ α₂)) •
            (X ℂ (.inr j₁, .inl α₁) : WeylAlgebra ℂ (ModeIndex p q r s))) =
      (∑ β₁ : Fin s, ∑ j₁ : Fin q,
          (k.2.2.1 β₁ β₂ * k.1.2.1 j₁ j) •
            (X ℂ (.inr j₁, .inr β₁) : WeylAlgebra ℂ (ModeIndex p q r s))) *
        (∑ α₁ : Fin r, ∑ j₁ : Fin q,
          (star (k.2.1.1 α₁ α₂) * star (k.1.2.1 j₁ j)) •
            (X ℂ (.inr j₁, .inl α₁) : WeylAlgebra ℂ (ModeIndex p q r s))) := fun j ↦ by
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  simp_rw [hsw]
  exact sum_pair_mul_collapse (fun j₁ j ↦ k.1.2.1 j₁ j) (fun j₁ j ↦ star (k.1.2.1 j₁ j))
    (unitary_col_inner_mul_star k.1.2) (fun α₁ ↦ star (k.2.1.1 α₁ α₂))
    (fun β₁ ↦ k.2.2.1 β₁ β₂)
    (fun α₁ j₁ ↦ (X ℂ (.inr j₁, .inl α₁) : WeylAlgebra ℂ (ModeIndex p q r s)))
    (fun β₁ j₁ ↦ (X ℂ (.inr j₁, .inr β₁) : WeylAlgebra ℂ (ModeIndex p q r s)))

theorem compactDualPairFockAction_mem_traceIdealSubmodule (p q r s : ℕ)
    (k : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ))
    {P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ}
    (hP : P ∈ traceIdealSubmodule p q r s) :
    compactDualPairFockAction p q r s k P ∈ traceIdealSubmodule p q r s := by
  have hinter : ∀ w Q, compactDualPairFockAction p q r s k (fockRep _ w Q) =
      fockRep _ (weylUnitaryAlgEquiv (compactDualPairMatrix p q r s k)
        (compactDualPairMatrix_conjTranspose_mul p q r s k)
        (compactDualPairMatrix_mul_conjTranspose p q r s k) w)
        (compactDualPairFockAction p q r s k Q) := fun w Q ↦ by
    rw [compactDualPairFockAction_def]
    exact (fockUnitaryEquiv_intertwine_fockRep _ _ _ w Q).symm
  have hmap : traceIdealSubmodule p q r s ≤
      (traceIdealSubmodule p q r s).comap (compactDualPairFockAction p q r s k).toLinearMap := by
    simp only [traceIdealSubmodule, sup_le_iff, iSup_le_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rintro i₂ j₂ _ ⟨R, rfl⟩
      rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv, hinter, weylUnitaryAlgEquiv_quadraticInvariantPQPos]
      simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      exact Submodule.sum_mem _ fun j₁ _ ↦ Submodule.sum_mem _ fun i₁ _ ↦
        Submodule.smul_mem _ _
          (fockRep_quadraticInvariantPQPos_mem_traceIdealSubmodule _ _ _ _ _ _ _)
    · rintro i₂ j₂ _ ⟨R, rfl⟩
      rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv, hinter, weylUnitaryAlgEquiv_quadraticInvariantPQNeg]
      simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      exact Submodule.sum_mem _ fun j₁ _ ↦ Submodule.sum_mem _ fun i₁ _ ↦
        Submodule.smul_mem _ _
          (fockRep_quadraticInvariantPQNeg_mem_traceIdealSubmodule _ _ _ _ _ _ _)
    · rintro α₂ β₂ _ ⟨R, rfl⟩
      rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv, hinter, weylUnitaryAlgEquiv_quadraticInvariantRSPos]
      simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      exact Submodule.sum_mem _ fun β₁ _ ↦ Submodule.sum_mem _ fun α₁ _ ↦
        Submodule.smul_mem _ _
          (fockRep_quadraticInvariantRSPos_mem_traceIdealSubmodule _ _ _ _ _ _ _)
    · rintro α₂ β₂ _ ⟨R, rfl⟩
      rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv, hinter, weylUnitaryAlgEquiv_quadraticInvariantRSNeg]
      simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      exact Submodule.sum_mem _ fun β₁ _ ↦ Submodule.sum_mem _ fun α₁ _ ↦
        Submodule.smul_mem _ _
          (fockRep_quadraticInvariantRSNeg_mem_traceIdealSubmodule _ _ _ _ _ _ _)
  exact hmap hP

theorem compactDualPairFockAction_mem_jointHarmonicsSubmodule (p q r s : ℕ)
    (k : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ))
    {P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ}
    (hP : P ∈ jointHarmonicsSubmodule p q r s) :
    compactDualPairFockAction p q r s k P ∈ jointHarmonicsSubmodule p q r s := by
  rw [jointHarmonicsSubmodule_eq_orthogonal_traceIdealSubmodule, Submodule.mem_orthogonal] at hP ⊢
  intro T hT
  have hT' : compactDualPairFockAction p q r s k⁻¹ T ∈ traceIdealSubmodule p q r s :=
    compactDualPairFockAction_mem_traceIdealSubmodule p q r s k⁻¹ hT
  rw [← compactDualPairFockAction_symm] at hT'
  have h1 := hP _ hT'
  simpa [LinearIsometryEquiv.inner_map_eq_flip] using h1

theorem compactDualPairFockAction_mem_particleSector (p q r s : ℕ)
    (k : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ))
    {n : ℕ} {P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ}
    (hP : P ∈ particleSector (ModeIndex p q r s) n) :
    compactDualPairFockAction p q r s k P ∈ particleSector (ModeIndex p q r s) n := by
  rw [mem_particleSector_iff] at hP ⊢
  rw [compactDualPairFockAction_def, ofFischer_fockUnitaryEquiv]
  exact hP.polynomialAction _

end CompactStability

/-! ### 3. Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness showing both summands of `particleSector_eq_sup_harmonics_trace` on
$\mathrm{U}(2, 1) \times \mathrm{U}(1, 1)$ at degree $2$ are simultaneously nontrivial and
preserved by `compactDualPairFockAction`: the monomial $z_{(+,0),(+,0)}^2$ is harmonic, while
$z_{(-,0),(+,0)} z_{(+,0),(+,0)}$ is nonzero in `traceIdealSubmodule`. -/
theorem witness_jointHarmonics_traceIdeal_u21_u11 :
    let m₀ : ModeIndex 2 1 1 1 := (.inl 0, .inl 0)
    let harm : MvPolynomial.FischerSpace (ModeIndex 2 1 1 1) ℂ :=
      MvPolynomial.FischerSpace.toFischer (MvPolynomial.X m₀ ^ 2)
    let tr : MvPolynomial.FischerSpace (ModeIndex 2 1 1 1) ℂ :=
      fockRep _ (quadraticInvariantPQPos 2 1 1 1 0 0) (MvPolynomial.FischerSpace.toFischer 1)
    harm ≠ 0 ∧ tr ≠ 0 ∧
      harm ∈ jointHarmonicsSubmodule 2 1 1 1 ⊓ particleSector (ModeIndex 2 1 1 1) 2 ∧
      tr ∈ traceIdealSubmodule 2 1 1 1 ⊓ particleSector (ModeIndex 2 1 1 1) 2 ∧
      ⟪tr, harm⟫_ℂ = 0 := by
  let m₀ : ModeIndex 2 1 1 1 := (.inl 0, .inl 0)
  let harm : MvPolynomial.FischerSpace (ModeIndex 2 1 1 1) ℂ :=
    MvPolynomial.FischerSpace.toFischer (MvPolynomial.X m₀ ^ 2)
  let tr : MvPolynomial.FischerSpace (ModeIndex 2 1 1 1) ℂ :=
    fockRep _ (quadraticInvariantPQPos 2 1 1 1 0 0) (MvPolynomial.FischerSpace.toFischer 1)
  have hharm_deg : harm ∈ particleSector (ModeIndex 2 1 1 1) 2 := by
    rw [mem_particleSector_iff]
    dsimp only [harm]
    rw [MvPolynomial.FischerSpace.ofFischer_toFischer, pow_two]
    have hx : (MvPolynomial.X m₀ : MvPolynomial (ModeIndex 2 1 1 1) ℂ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X (R := ℂ) m₀
    exact hx.mul hx
  have hharm_mem : harm ∈ jointHarmonicsSubmodule 2 1 1 1 := by
    have hkill : ∀ a b : ModeIndex 2 1 1 1, b ≠ m₀ →
        fockRep _ (D ℂ a * D ℂ b) harm = 0 := fun a b hb ↦ by
      rw [map_mul, mul_apply_eq_comp, fockRep_D, fockRep_D]
      dsimp only [harm]
      rw [MvPolynomial.FischerSpace.ofFischer_toFischer,
        MvPolynomial.FischerSpace.ofFischer_toFischer]
      have hp0 : MvPolynomial.pderiv b
          (MvPolynomial.X m₀ ^ 2 : MvPolynomial (ModeIndex 2 1 1 1) ℂ) = 0 := by
        rw [pow_two, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hb.symm]
        simp
      rw [hp0, map_zero, MvPolynomial.FischerSpace.toFischer_zero]
    rw [mem_jointHarmonicsSubmodule_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun α β ↦ ?_, fun α β ↦ ?_⟩
    · rw [contractionLaplacianPQPos_def, map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun α _ ↦ hkill _ _ (by simp [m₀])
    · rw [contractionLaplacianPQNeg_def, map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun β _ ↦ hkill _ _ (by simp [m₀])
    · rw [contractionLaplacianRSPos_def, map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ hkill _ _ (by simp [m₀])
    · rw [contractionLaplacianRSNeg_def, map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun j _ ↦ hkill _ _ (by simp [m₀])
  have htr_mem : tr ∈ traceIdealSubmodule 2 1 1 1 :=
    fockRep_quadraticInvariantPQPos_mem_traceIdealSubmodule 2 1 1 1 0 0 _
  have htr_deg : tr ∈ particleSector (ModeIndex 2 1 1 1) 2 := by
    dsimp only [tr]
    rw [quadraticInvariantPQPos_def]
    exact fockRep_quadraticInvariant_mem_particleSector _ _ (by
      rw [mem_particleSector_iff, MvPolynomial.FischerSpace.ofFischer_toFischer]
      exact MvPolynomial.isHomogeneous_one _ _)
  have hf0 : MvPolynomial.FischerSpace.ofFischer
      (0 : MvPolynomial.FischerSpace (ModeIndex 2 1 1 1) ℂ) = 0 := by
    rw [← MvPolynomial.FischerSpace.toFischer_zero, MvPolynomial.FischerSpace.ofFischer_toFischer]
  have hharm_ne : harm ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x ↦ MvPolynomial.eval (fun _ ↦ (1 : ℂ))
      (MvPolynomial.FischerSpace.ofFischer x)) h
    simp [harm, hf0, MvPolynomial.FischerSpace.ofFischer_toFischer] at h0
  have htr_ne : tr ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x ↦ MvPolynomial.eval (fun _ ↦ (1 : ℂ))
      (MvPolynomial.FischerSpace.ofFischer x)) h
    simp [tr, hf0, quadraticInvariantPQPos_def, map_mul, mul_apply_eq_comp, fockRep_X,
      MvPolynomial.FischerSpace.ofFischer_toFischer] at h0
  refine ⟨hharm_ne, htr_ne, ⟨hharm_mem, hharm_deg⟩, ⟨htr_mem, htr_deg⟩, ?_⟩
  rw [jointHarmonicsSubmodule_eq_orthogonal_traceIdealSubmodule, Submodule.mem_orthogonal]
    at hharm_mem
  exact hharm_mem tr htr_mem

end Witness

end UnitaryHoweDuality
