/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.CreationAnnihilation
public import PaperLib.Analysis.SymmetricFock.OccupationBasis

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Multi-Mode Site Operators, Site Number Operators, and Occupation Projections

Single-site creation, annihilation, quadrature (position and momentum), and unbounded number
operators together with bounded site and subset occupation projections on the multi-mode symmetric
Fock space `SymFock (EuclideanSpace ℂ (Fin n))`:

1. **Single-site ladder and quadrature operators**: `SymmetricFock.siteBasisVec`,
   `SymmetricFock.siteAnnihilOp`, `SymmetricFock.siteCreateOp`,
   `SymmetricFock.sitePositionOp`, and `SymmetricFock.siteMomentumOp`, with formal adjointness and
   exact canonical commutation relations on `(numberOp).domain`.
2. **Unbounded site number operators**: `SymmetricFock.siteNumberOp` on its maximal Bargmann
   domain `SymmetricFock.siteNumberOpDomain`, occupation-basis eigenvector equation,
   self-adjointness, nonnegativity, and inclusion `(numberOp).domain ≤ (siteNumberOp n i).domain`.
3. **Bounded site and subset occupation projections**: `SymmetricFock.siteOccProj`,
   `SymmetricFock.siteOccGeProj`, `SymmetricFock.siteOccGtProj`, `SymmetricFock.siteOccLtProj`,
   `SymmetricFock.siteOccLeProj`, `SymmetricFock.subsetOccGeProj`, `SymmetricFock.subsetOccLtProj`,
   `SymmetricFock.subsetOccLeProj`, and `SymmetricFock.multiSiteCutoffProj`, with orthogonal
   projection algebra, complementarity, monotonicity, commutativity, and the `siteNumberOp`
   eigenvalue equation on `siteOccProj n i k Ψ`.

## Main declarations

* `SymmetricFock.siteBasisVec`, `SymmetricFock.siteAnnihilOp`, `SymmetricFock.siteCreateOp`,
  `SymmetricFock.sitePositionOp`, `SymmetricFock.siteMomentumOp`
* `SymmetricFock.siteAnnihilOp_createOp_sub_createOp_annihilOp`,
  `SymmetricFock.sitePositionOp_momentumOp_sub_momentumOp_positionOp`
* `SymmetricFock.siteNumberOpDomain`, `SymmetricFock.siteNumberOp`,
  `SymmetricFock.isSelfAdjoint_siteNumberOp`, `SymmetricFock.isNonnegative_siteNumberOp`,
  `SymmetricFock.numberOp_domain_le_siteNumberOp_domain`
* `SymmetricFock.siteOccProj`, `SymmetricFock.siteOccGeProj`, `SymmetricFock.siteOccGtProj`,
  `SymmetricFock.siteOccLtProj`, `SymmetricFock.siteOccLeProj`,
  `SymmetricFock.subsetOccGeProj`, `SymmetricFock.subsetOccLtProj`,
  `SymmetricFock.subsetOccLeProj`, `SymmetricFock.multiSiteCutoffProj`
* `SymmetricFock.siteNumberOp_siteOccProj`
-/

@[expose] public section

noncomputable section

open Complex Filter Set Submodule ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap lp Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

/-! ### 1. Single-Site Basis Vectors, Ladder Operators, Quadratures, and CCR -/

section SiteLadderAndQuadrature

/-- Orthonormal single-site basis vector $e_i \in \mathbb{C}^n$. -/
def siteBasisVec (n : ℕ) (i : Fin n) : EuclideanSpace ℂ (Fin n) :=
  EuclideanSpace.single i (1 : ℂ)

theorem siteBasisVec_def (n : ℕ) (i : Fin n) :
    siteBasisVec n i = EuclideanSpace.single i (1 : ℂ) := rfl

@[simp] theorem siteBasisVec_ofLp (n : ℕ) (i j : Fin n) :
    (siteBasisVec n i).ofLp j = if j = i then 1 else 0 := by
  simp [siteBasisVec_def, PiLp.single_apply]

@[simp] theorem norm_siteBasisVec (n : ℕ) (i : Fin n) : ‖siteBasisVec n i‖ = 1 := by
  rw [siteBasisVec_def]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin n)).norm_eq_one i

theorem inner_siteBasisVec (n : ℕ) (i j : Fin n) :
    ⟪siteBasisVec n i, siteBasisVec n j⟫_ℂ = if i = j then 1 else 0 := by
  rw [siteBasisVec_def, siteBasisVec_def]
  exact (orthonormal_iff_ite.mp
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin n))) i j

@[simp] theorem inner_siteBasisVec_left (n : ℕ) (i : Fin n) (v : EuclideanSpace ℂ (Fin n)) :
    ⟪siteBasisVec n i, v⟫_ℂ = v.ofLp i := by
  rw [siteBasisVec_def, EuclideanSpace.inner_single_left, map_one, one_mul]

@[simp] theorem inner_siteBasisVec_right (n : ℕ) (i : Fin n) (v : EuclideanSpace ℂ (Fin n)) :
    ⟪v, siteBasisVec n i⟫_ℂ = starRingEnd ℂ (v.ofLp i) := by
  rw [siteBasisVec_def, EuclideanSpace.inner_single_right, one_mul]

/-- Single-site annihilation operator $b_i = a(e_i)$ on `SymFock (EuclideanSpace ℂ (Fin n))`. -/
def siteAnnihilOp (n : ℕ) (i : Fin n) :
    SymFock (EuclideanSpace ℂ (Fin n)) →ₗ.[ℂ] SymFock (EuclideanSpace ℂ (Fin n)) :=
  annihilOp (siteBasisVec n i)

theorem siteAnnihilOp_def (n : ℕ) (i : Fin n) :
    siteAnnihilOp n i = annihilOp (siteBasisVec n i) := rfl

@[simp] theorem siteAnnihilOp_domain (n : ℕ) (i : Fin n) :
    (siteAnnihilOp n i).domain = (numberOpSqrt (H := EuclideanSpace ℂ (Fin n))).domain := rfl

@[simp] theorem siteAnnihilOp_apply (n : ℕ) (i : Fin n)
    (Ψ : (numberOpSqrt (H := EuclideanSpace ℂ (Fin n))).domain) :
    siteAnnihilOp n i Ψ = annihilOp (siteBasisVec n i) Ψ := rfl

/-- Single-site creation operator $b_i^\dagger = a^*(e_i)$ on
`SymFock (EuclideanSpace ℂ (Fin n))`. -/
def siteCreateOp (n : ℕ) (i : Fin n) :
    SymFock (EuclideanSpace ℂ (Fin n)) →ₗ.[ℂ] SymFock (EuclideanSpace ℂ (Fin n)) :=
  createOp (siteBasisVec n i)

theorem siteCreateOp_def (n : ℕ) (i : Fin n) :
    siteCreateOp n i = createOp (siteBasisVec n i) := rfl

@[simp] theorem siteCreateOp_domain (n : ℕ) (i : Fin n) :
    (siteCreateOp n i).domain = (numberOpSqrt (H := EuclideanSpace ℂ (Fin n))).domain := rfl

@[simp] theorem siteCreateOp_apply (n : ℕ) (i : Fin n)
    (Ψ : (numberOpSqrt (H := EuclideanSpace ℂ (Fin n))).domain) :
    siteCreateOp n i Ψ = createOp (siteBasisVec n i) Ψ := rfl

/-- Single-site position quadrature operator
$\phi_i = \frac{1}{\sqrt{2}}(b_i + b_i^\dagger)$. -/
def sitePositionOp (n : ℕ) (i : Fin n) :
    SymFock (EuclideanSpace ℂ (Fin n)) →ₗ.[ℂ] SymFock (EuclideanSpace ℂ (Fin n)) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • fieldOp (siteBasisVec n i)

theorem sitePositionOp_def (n : ℕ) (i : Fin n) :
    sitePositionOp n i = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • fieldOp (siteBasisVec n i) := rfl

@[simp] theorem sitePositionOp_domain (n : ℕ) (i : Fin n) :
    (sitePositionOp n i).domain = (numberOpSqrt (H := EuclideanSpace ℂ (Fin n))).domain := rfl

@[simp] theorem sitePositionOp_apply (n : ℕ) (i : Fin n)
    (Ψ : (numberOpSqrt (H := EuclideanSpace ℂ (Fin n))).domain) :
    sitePositionOp n i Ψ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (siteCreateOp n i Ψ + siteAnnihilOp n i Ψ) := rfl

/-- Single-site momentum quadrature operator
$\pi_i = \frac{i}{\sqrt{2}}(b_i^\dagger - b_i) = \frac{-i}{\sqrt{2}}(b_i - b_i^\dagger)$. -/
def siteMomentumOp (n : ℕ) (i : Fin n) :
    SymFock (EuclideanSpace ℂ (Fin n)) →ₗ.[ℂ] SymFock (EuclideanSpace ℂ (Fin n)) :=
  (Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • antiFieldOp (siteBasisVec n i)

theorem siteMomentumOp_def (n : ℕ) (i : Fin n) :
    siteMomentumOp n i =
      (Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • antiFieldOp (siteBasisVec n i) := rfl

@[simp] theorem siteMomentumOp_domain (n : ℕ) (i : Fin n) :
    (siteMomentumOp n i).domain = (numberOpSqrt (H := EuclideanSpace ℂ (Fin n))).domain := rfl

@[simp] theorem siteMomentumOp_apply (n : ℕ) (i : Fin n)
    (Ψ : (numberOpSqrt (H := EuclideanSpace ℂ (Fin n))).domain) :
    siteMomentumOp n i Ψ =
      (Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
        (siteCreateOp n i Ψ - siteAnnihilOp n i Ψ) := rfl

/-- `siteAnnihilOp n i` and `siteCreateOp n i` are formal adjoints on `numberOpSqrt.domain`. -/
theorem siteAnnihilOp_isFormalAdjoint_siteCreateOp (n : ℕ) (i : Fin n) :
    (siteAnnihilOp n i).IsFormalAdjoint (siteCreateOp n i) :=
  annihilOp_isFormalAdjoint_createOp (siteBasisVec n i)

/-- `siteCreateOp n i` is formally adjoint to `siteAnnihilOp n i`. -/
theorem siteCreateOp_isFormalAdjoint_siteAnnihilOp (n : ℕ) (i : Fin n) :
    (siteCreateOp n i).IsFormalAdjoint (siteAnnihilOp n i) :=
  createOp_isFormalAdjoint_annihilOp (siteBasisVec n i)

/-- `sitePositionOp n i` is formally self-adjoint (symmetric) on `numberOpSqrt.domain`. -/
theorem sitePositionOp_isFormalAdjoint (n : ℕ) (i : Fin n) :
    (sitePositionOp n i).IsFormalAdjoint (sitePositionOp n i) := by
  intro Ψ Φ
  change ⟪(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • fieldOp (siteBasisVec n i) Ψ,
      (Φ : SymFock (EuclideanSpace ℂ (Fin n)))⟫_ℂ =
    ⟪(Ψ : SymFock (EuclideanSpace ℂ (Fin n))),
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • fieldOp (siteBasisVec n i) Φ⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    fieldOp_isSymmetric (siteBasisVec n i) Ψ Φ]

/-- `siteMomentumOp n i` is formally self-adjoint (symmetric) on `numberOpSqrt.domain`. -/
theorem siteMomentumOp_isFormalAdjoint (n : ℕ) (i : Fin n) :
    (siteMomentumOp n i).IsFormalAdjoint (siteMomentumOp n i) := by
  intro Ψ Φ
  change ⟪(Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • antiFieldOp (siteBasisVec n i) Ψ,
      (Φ : SymFock (EuclideanSpace ℂ (Fin n)))⟫_ℂ =
    ⟪(Ψ : SymFock (EuclideanSpace ℂ (Fin n))),
      (Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • antiFieldOp (siteBasisVec n i) Φ⟫_ℂ
  rw [inner_smul_left, inner_smul_right, map_mul, Complex.conj_I, Complex.conj_ofReal,
    inner_antiFieldOp_left (siteBasisVec n i) Ψ Φ]
  ring

theorem siteAnnihilOp_mem_numberOpSqrt_domain (n : ℕ) (i : Fin n)
    {Ψ : SymFock (EuclideanSpace ℂ (Fin n))}
    (hΨ : Ψ ∈ (numberOp (H := EuclideanSpace ℂ (Fin n))).domain) :
    siteAnnihilOp n i ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ ∈
      (numberOpSqrt (H := EuclideanSpace ℂ (Fin n))).domain :=
  annihilOp_mem_numberOpSqrt_domain (siteBasisVec n i) hΨ

theorem siteCreateOp_mem_numberOpSqrt_domain (n : ℕ) (i : Fin n)
    {Ψ : SymFock (EuclideanSpace ℂ (Fin n))}
    (hΨ : Ψ ∈ (numberOp (H := EuclideanSpace ℂ (Fin n))).domain) :
    siteCreateOp n i ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ ∈
      (numberOpSqrt (H := EuclideanSpace ℂ (Fin n))).domain :=
  createOp_mem_numberOpSqrt_domain (siteBasisVec n i) hΨ

theorem sitePositionOp_mem_numberOpSqrt_domain (n : ℕ) (i : Fin n)
    {Ψ : SymFock (EuclideanSpace ℂ (Fin n))}
    (hΨ : Ψ ∈ (numberOp (H := EuclideanSpace ℂ (Fin n))).domain) :
    sitePositionOp n i ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ ∈
      (numberOpSqrt (H := EuclideanSpace ℂ (Fin n))).domain :=
  (numberOpSqrt (H := EuclideanSpace ℂ (Fin n))).domain.smul_mem _
    (fieldOp_mem_numberOpSqrt_domain (siteBasisVec n i) hΨ)

theorem siteMomentumOp_mem_numberOpSqrt_domain (n : ℕ) (i : Fin n)
    {Ψ : SymFock (EuclideanSpace ℂ (Fin n))}
    (hΨ : Ψ ∈ (numberOp (H := EuclideanSpace ℂ (Fin n))).domain) :
    siteMomentumOp n i ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ ∈
      (numberOpSqrt (H := EuclideanSpace ℂ (Fin n))).domain :=
  (numberOpSqrt (H := EuclideanSpace ℂ (Fin n))).domain.smul_mem _
    (antiFieldOp_mem_numberOpSqrt_domain (siteBasisVec n i) hΨ)

/-- **Multi-mode bosonic CCR on $\mathcal{D}(N)$**:
`[b_i, b_j^\dagger] Ψ = δ_{ij} Ψ` for every `Ψ ∈ (numberOp).domain`. -/
theorem siteAnnihilOp_createOp_sub_createOp_annihilOp (n : ℕ) (i j : Fin n)
    {Ψ : SymFock (EuclideanSpace ℂ (Fin n))}
    (hΨ : Ψ ∈ (numberOp (H := EuclideanSpace ℂ (Fin n))).domain) :
    siteAnnihilOp n i ⟨siteCreateOp n j ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        siteCreateOp_mem_numberOpSqrt_domain n j hΨ⟩ -
      siteCreateOp n j ⟨siteAnnihilOp n i ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        siteAnnihilOp_mem_numberOpSqrt_domain n i hΨ⟩ =
      (if i = j then (1 : ℂ) else 0) • Ψ := by
  have h := annihilOp_createOp_sub_createOp_annihilOp (siteBasisVec n i) (siteBasisVec n j) hΨ
  rw [inner_siteBasisVec] at h
  exact h

/-- Single-site annihilation operators commute on `(numberOp).domain`. -/
theorem siteAnnihilOp_comm_on_numberOp_domain (n : ℕ) (i j : Fin n)
    {Ψ : SymFock (EuclideanSpace ℂ (Fin n))}
    (hΨ : Ψ ∈ (numberOp (H := EuclideanSpace ℂ (Fin n))).domain) :
    siteAnnihilOp n i ⟨siteAnnihilOp n j ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        siteAnnihilOp_mem_numberOpSqrt_domain n j hΨ⟩ =
      siteAnnihilOp n j ⟨siteAnnihilOp n i ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        siteAnnihilOp_mem_numberOpSqrt_domain n i hΨ⟩ :=
  annihilOp_comm_on_numberOp_domain (siteBasisVec n i) (siteBasisVec n j) hΨ

/-- Commutator `[b_i, b_j] Ψ = 0` on `(numberOp).domain`. -/
theorem siteAnnihilOp_sub_comm_on_numberOp_domain (n : ℕ) (i j : Fin n)
    {Ψ : SymFock (EuclideanSpace ℂ (Fin n))}
    (hΨ : Ψ ∈ (numberOp (H := EuclideanSpace ℂ (Fin n))).domain) :
    siteAnnihilOp n i ⟨siteAnnihilOp n j ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        siteAnnihilOp_mem_numberOpSqrt_domain n j hΨ⟩ -
      siteAnnihilOp n j ⟨siteAnnihilOp n i ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        siteAnnihilOp_mem_numberOpSqrt_domain n i hΨ⟩ = 0 :=
  sub_eq_zero.mpr (siteAnnihilOp_comm_on_numberOp_domain n i j hΨ)

/-- Single-site creation operators commute on `(numberOp).domain`. -/
theorem siteCreateOp_comm_on_numberOp_domain (n : ℕ) (i j : Fin n)
    {Ψ : SymFock (EuclideanSpace ℂ (Fin n))}
    (hΨ : Ψ ∈ (numberOp (H := EuclideanSpace ℂ (Fin n))).domain) :
    siteCreateOp n i ⟨siteCreateOp n j ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        siteCreateOp_mem_numberOpSqrt_domain n j hΨ⟩ =
      siteCreateOp n j ⟨siteCreateOp n i ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        siteCreateOp_mem_numberOpSqrt_domain n i hΨ⟩ :=
  createOp_comm_on_numberOp_domain (siteBasisVec n i) (siteBasisVec n j) hΨ

/-- Commutator `[b_i^\dagger, b_j^\dagger] Ψ = 0` on `(numberOp).domain`. -/
theorem siteCreateOp_sub_comm_on_numberOp_domain (n : ℕ) (i j : Fin n)
    {Ψ : SymFock (EuclideanSpace ℂ (Fin n))}
    (hΨ : Ψ ∈ (numberOp (H := EuclideanSpace ℂ (Fin n))).domain) :
    siteCreateOp n i ⟨siteCreateOp n j ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        siteCreateOp_mem_numberOpSqrt_domain n j hΨ⟩ -
      siteCreateOp n j ⟨siteCreateOp n i ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        siteCreateOp_mem_numberOpSqrt_domain n i hΨ⟩ = 0 :=
  sub_eq_zero.mpr (siteCreateOp_comm_on_numberOp_domain n i j hΨ)

private lemma linearPMap_smul_apply_dom {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T S : E →ₗ.[ℂ] E) (c : ℂ) {x : E} (hx : x ∈ S.domain)
    (h1 : (c • S) ⟨x, hx⟩ ∈ T.domain) (h2 : S ⟨x, hx⟩ ∈ T.domain) :
    T ⟨(c • S) ⟨x, hx⟩, h1⟩ = c • T ⟨S ⟨x, hx⟩, h2⟩ := by
  have hsub : (⟨(c • S) ⟨x, hx⟩, h1⟩ : T.domain) = c • ⟨S ⟨x, hx⟩, h2⟩ := Subtype.ext rfl
  rw [hsub]
  exact T.map_smul c ⟨S ⟨x, hx⟩, h2⟩

/-- **Quadrature canonical commutation relation on $\mathcal{D}(N)$**:
`[\phi_i, \pi_j] Ψ = i δ_{ij} Ψ` for every `Ψ ∈ (numberOp).domain`. -/
theorem sitePositionOp_momentumOp_sub_momentumOp_positionOp (n : ℕ) (i j : Fin n)
    {Ψ : SymFock (EuclideanSpace ℂ (Fin n))}
    (hΨ : Ψ ∈ (numberOp (H := EuclideanSpace ℂ (Fin n))).domain) :
    sitePositionOp n i ⟨siteMomentumOp n j ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        siteMomentumOp_mem_numberOpSqrt_domain n j hΨ⟩ -
      siteMomentumOp n j ⟨sitePositionOp n i ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        sitePositionOp_mem_numberOpSqrt_domain n i hΨ⟩ =
      (if i = j then Complex.I else 0) • Ψ := by
  let r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have h1 : sitePositionOp n i ⟨siteMomentumOp n j ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
      siteMomentumOp_mem_numberOpSqrt_domain n j hΨ⟩ =
      (r * (Complex.I * r)) • fieldOp (siteBasisVec n i)
        ⟨antiFieldOp (siteBasisVec n j) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
          antiFieldOp_mem_numberOpSqrt_domain (siteBasisVec n j) hΨ⟩ :=
    (congrArg (r • ·) (linearPMap_smul_apply_dom (fieldOp (siteBasisVec n i))
      (antiFieldOp (siteBasisVec n j)) (Complex.I * r)
      (numberOp_domain_le_numberOpSqrt_domain hΨ)
      (siteMomentumOp_mem_numberOpSqrt_domain n j hΨ)
      (antiFieldOp_mem_numberOpSqrt_domain (siteBasisVec n j) hΨ))).trans (smul_smul _ _ _)
  have h2 : siteMomentumOp n j ⟨sitePositionOp n i ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
      sitePositionOp_mem_numberOpSqrt_domain n i hΨ⟩ =
      (r * (Complex.I * r)) • antiFieldOp (siteBasisVec n j)
        ⟨fieldOp (siteBasisVec n i) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
          fieldOp_mem_numberOpSqrt_domain (siteBasisVec n i) hΨ⟩ := by
    rw [mul_comm r (Complex.I * r)]
    exact (congrArg ((Complex.I * r) • ·) (linearPMap_smul_apply_dom
      (antiFieldOp (siteBasisVec n j)) (fieldOp (siteBasisVec n i)) r
      (numberOp_domain_le_numberOpSqrt_domain hΨ)
      (sitePositionOp_mem_numberOpSqrt_domain n i hΨ)
      (fieldOp_mem_numberOpSqrt_domain (siteBasisVec n i) hΨ))).trans (smul_smul _ _ _)
  rw [h1, h2, ← smul_sub,
    fieldOp_antiFieldOp_sub_antiFieldOp_fieldOp (siteBasisVec n i) (siteBasisVec n j) hΨ,
    smul_smul, inner_siteBasisVec]
  congr 1
  have hr2 : r * r = (2⁻¹ : ℂ) := by
    dsimp [r]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]; push_cast; rfl
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, Complex.one_re, mul_one]
    calc r * (Complex.I * r) * (2 : ℝ) = Complex.I * (r * r) * (2 : ℂ) := by push_cast; ring
      _ = Complex.I * (2⁻¹ : ℂ) * 2 := by rw [hr2]
      _ = Complex.I := by ring
  · simp [hij]

end SiteLadderAndQuadrature

/-! ### 2. Unbounded Site Number Operator $N_i$ -/

section SiteNumberOperator

/-- Maximal Bargmann domain of the single-site number operator $N_i$ on
`SymFock (EuclideanSpace ℂ (Fin n))`. -/
def siteNumberOpDomain (n : ℕ) (i : Fin n) :
    Submodule ℂ (SymFock (EuclideanSpace ℂ (Fin n))) where
  carrier := {Ψ | Summable fun m : Fin n → ℕ ↦ ((m i : ℝ) ^ 2) * ‖bargmannIsometry n Ψ m‖ ^ 2}
  zero_mem' := by rw [Set.mem_ofPred_eq]; simp
  add_mem' {Ψ Φ} hΨ hΦ := by
    rw [Set.mem_ofPred_eq] at hΨ hΦ ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((hΨ.add hΦ).mul_left 2)
    have hmap : bargmannIsometry n (Ψ + Φ) m =
        bargmannIsometry n Ψ m + bargmannIsometry n Φ m := by rw [map_add]; rfl
    have hnorm : ‖bargmannIsometry n Ψ m + bargmannIsometry n Φ m‖ ^ 2 ≤
        2 * (‖bargmannIsometry n Ψ m‖ ^ 2 + ‖bargmannIsometry n Φ m‖ ^ 2) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le (bargmannIsometry n Ψ m) (bargmannIsometry n Φ m)) 2
      nlinarith [sq_nonneg (‖bargmannIsometry n Ψ m‖ - ‖bargmannIsometry n Φ m‖)]
    rw [hmap]; nlinarith [sq_nonneg (m i : ℝ)]
  smul_mem' c {Ψ} hΨ := by
    rw [Set.mem_ofPred_eq] at hΨ ⊢
    refine (hΨ.mul_left (‖c‖ ^ 2)).congr fun m ↦ ?_
    have hmap : bargmannIsometry n (c • Ψ) m = c * bargmannIsometry n Ψ m := by
      rw [map_smul]; rfl
    rw [hmap, norm_mul, mul_pow]; ring

theorem siteNumberOpDomain_def (n : ℕ) (i : Fin n) :
    (siteNumberOpDomain n i : Set (SymFock (EuclideanSpace ℂ (Fin n)))) =
      {Ψ | Summable fun m : Fin n → ℕ ↦ ((m i : ℝ) ^ 2) * ‖bargmannIsometry n Ψ m‖ ^ 2} :=
  rfl

@[simp] theorem mem_siteNumberOpDomain_iff (n : ℕ) (i : Fin n)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) :
    Ψ ∈ siteNumberOpDomain n i ↔
      Summable fun m : Fin n → ℕ ↦ ((m i : ℝ) ^ 2) * ‖bargmannIsometry n Ψ m‖ ^ 2 :=
  Iff.rfl

/-- Square-summability of `(m i : ℂ) * bargmannIsometry n Ψ m` on `siteNumberOpDomain n i`. -/
theorem memℓp_siteNumberOp (n : ℕ) (i : Fin n) (Ψ : siteNumberOpDomain n i) :
    Memℓp (fun m : Fin n → ℕ ↦ (m i : ℂ) * bargmannIsometry n (Ψ : SymFock _) m) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_natCast, mul_pow]
  exact Ψ.2

/-- Unbounded single-site number operator $N_i$ on `SymFock (EuclideanSpace ℂ (Fin n))`,
multiplying Bargmann coordinate `m` by `(m i : ℂ)`. -/
def siteNumberOp (n : ℕ) (i : Fin n) :
    SymFock (EuclideanSpace ℂ (Fin n)) →ₗ.[ℂ] SymFock (EuclideanSpace ℂ (Fin n)) where
  domain := siteNumberOpDomain n i
  toFun :=
    { toFun := fun Ψ ↦
        (bargmannIsometry n).symm
          ⟨fun m ↦ (m i : ℂ) * bargmannIsometry n (Ψ : SymFock _) m,
            memℓp_siteNumberOp n i Ψ⟩
      map_add' := fun Ψ Φ ↦ by
        apply (bargmannIsometry n).injective
        rw [LinearIsometryEquiv.apply_symm_apply, map_add, LinearIsometryEquiv.apply_symm_apply,
          LinearIsometryEquiv.apply_symm_apply]
        refine lp.ext (funext fun m ↦ ?_)
        simp only [lp.coeFn_add, Pi.add_apply, Submodule.coe_add, map_add]; ring
      map_smul' := fun c Ψ ↦ by
        apply (bargmannIsometry n).injective
        rw [LinearIsometryEquiv.apply_symm_apply, map_smul, LinearIsometryEquiv.apply_symm_apply,
          RingHom.id_apply]
        refine lp.ext (funext fun m ↦ ?_)
        simp only [lp.coeFn_smul, Pi.smul_apply, SetLike.val_smul, map_smul, smul_eq_mul]; ring }

@[simp] theorem siteNumberOp_domain (n : ℕ) (i : Fin n) :
    (siteNumberOp n i).domain = siteNumberOpDomain n i := rfl

theorem mem_siteNumberOp_domain_iff (n : ℕ) (i : Fin n)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) :
    Ψ ∈ (siteNumberOp n i).domain ↔
      Summable fun m : Fin n → ℕ ↦ ((m i : ℝ) ^ 2) * ‖bargmannIsometry n Ψ m‖ ^ 2 :=
  Iff.rfl

theorem siteNumberOp_def (n : ℕ) (i : Fin n) (Ψ : (siteNumberOp n i).domain) :
    siteNumberOp n i Ψ =
      (bargmannIsometry n).symm
        ⟨fun m ↦ (m i : ℂ) * bargmannIsometry n (Ψ : SymFock _) m,
          memℓp_siteNumberOp n i Ψ⟩ := rfl

@[simp] theorem bargmannIsometry_siteNumberOp (n : ℕ) (i : Fin n) (Ψ : (siteNumberOp n i).domain)
    (m : Fin n → ℕ) :
    bargmannIsometry n (siteNumberOp n i Ψ) m =
      (m i : ℂ) * bargmannIsometry n (Ψ : SymFock _) m := by
  rw [siteNumberOp_def, LinearIsometryEquiv.apply_symm_apply]

/-- Every Fock occupation basis vector belongs to `(siteNumberOp n i).domain`. -/
theorem fockOccupationBasis_mem_siteNumberOp_domain (n : ℕ) (i : Fin n) (m : Fin n → ℕ) :
    fockOccupationBasis n m ∈ (siteNumberOp n i).domain := by
  classical
  rw [mem_siteNumberOp_domain_iff]
  have hb : bargmannIsometry n (fockOccupationBasis n m) = lp.single 2 m (1 : ℂ) := by
    rw [← fockOccupationBasis_repr, (fockOccupationBasis n).repr_self]
  rw [hb]
  refine (hasSum_single m fun m' hm' ↦ ?_).summable
  simp [hm']

/-- Eigenvalue equation `N_i |m⟩ = m_i |m⟩` on Fock occupation basis vectors. -/
@[simp] theorem siteNumberOp_fockOccupationBasis (n : ℕ) (i : Fin n) (m : Fin n → ℕ) :
    siteNumberOp n i
        ⟨fockOccupationBasis n m, fockOccupationBasis_mem_siteNumberOp_domain n i m⟩ =
      (m i : ℂ) • fockOccupationBasis n m := by
  classical
  apply (bargmannIsometry n).injective
  refine lp.ext (funext fun m' ↦ ?_)
  have hb : bargmannIsometry n (fockOccupationBasis n m) = lp.single 2 m (1 : ℂ) := by
    rw [← fockOccupationBasis_repr, (fockOccupationBasis n).repr_self]
  rw [bargmannIsometry_siteNumberOp, map_smul, lp.coeFn_smul, Pi.smul_apply, hb,
    lp.coeFn_single, Pi.single_apply, smul_eq_mul]
  rcases eq_or_ne m' m with rfl | hne <;> simp [*]

/-- `(siteNumberOp n i).domain` is norm-dense in `SymFock (EuclideanSpace ℂ (Fin n))`. -/
theorem dense_siteNumberOp_domain (n : ℕ) (i : Fin n) :
    Dense ((siteNumberOp n i).domain : Set (SymFock (EuclideanSpace ℂ (Fin n)))) := by
  intro Ψ
  refine mem_closure_of_tendsto ((fockOccupationBasis n).hasSum_repr Ψ)
    (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun m _ ↦
      Submodule.smul_mem _ _ (fockOccupationBasis_mem_siteNumberOp_domain n i m))

private lemma complex_natCast_mul_inner (k : ℕ) (z w : ℂ) :
    z * starRingEnd ℂ ((k : ℂ) * w) = ((k : ℂ) * z) * starRingEnd ℂ w := by
  rw [map_mul, Complex.conj_natCast]; ring

/-- `siteNumberOp n i` is formally self-adjoint (symmetric) on its domain. -/
theorem siteNumberOp_isFormalAdjoint (n : ℕ) (i : Fin n) :
    (siteNumberOp n i).IsFormalAdjoint (siteNumberOp n i) := by
  intro Ψ Φ
  rw [← (bargmannIsometry n).inner_map_map, ← (bargmannIsometry n).inner_map_map,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [bargmannIsometry_siteNumberOp, bargmannIsometry_siteNumberOp, RCLike.inner_apply,
    RCLike.inner_apply]
  exact complex_natCast_mul_inner (m i)
    (bargmannIsometry n (Φ : SymFock _) m) (bargmannIsometry n (Ψ : SymFock _) m)

/-- `siteNumberOp n i` is self-adjoint on `SymFock (EuclideanSpace ℂ (Fin n))`. -/
theorem isSelfAdjoint_siteNumberOp (n : ℕ) (i : Fin n) :
    IsSelfAdjoint (siteNumberOp n i) := by
  rw [LinearPMap.isSelfAdjoint_def]
  have hdense := dense_siteNumberOp_domain n i
  refine le_antisymm ?_ ((siteNumberOp_isFormalAdjoint n i).le_adjoint hdense)
  refine LinearPMap.le_of_eqLocus_ge fun Φ hΦ ↦ ?_
  set Ξ : SymFock (EuclideanSpace ℂ (Fin n)) := (siteNumberOp n i)† ⟨Φ, hΦ⟩
  have hcoord : ∀ m : Fin n → ℕ,
      bargmannIsometry n Ξ m = (m i : ℂ) * bargmannIsometry n Φ m := fun m ↦ by
    have hpair := LinearPMap.adjoint_isFormalAdjoint hdense ⟨Φ, hΦ⟩
      ⟨fockOccupationBasis n m, fockOccupationBasis_mem_siteNumberOp_domain n i m⟩
    rw [siteNumberOp_fockOccupationBasis, inner_smul_right] at hpair
    have h1 : bargmannIsometry n Ξ m = ⟪fockOccupationBasis n m, Ξ⟫_ℂ := by
      rw [← (fockOccupationBasis n).repr_apply_apply, fockOccupationBasis_repr]
    have h2 : bargmannIsometry n Φ m = ⟪fockOccupationBasis n m, Φ⟫_ℂ := by
      rw [← (fockOccupationBasis n).repr_apply_apply, fockOccupationBasis_repr]
    rw [h1, h2]
    calc ⟪fockOccupationBasis n m, Ξ⟫_ℂ
        = conj ⟪Ξ, fockOccupationBasis n m⟫_ℂ := (inner_conj_symm _ _).symm
      _ = conj ((m i : ℂ) * ⟪Φ, fockOccupationBasis n m⟫_ℂ) := congrArg conj hpair
      _ = (m i : ℂ) * ⟪fockOccupationBasis n m, Φ⟫_ℂ := by
          rw [map_mul, Complex.conj_natCast, inner_conj_symm]
  have hΦ_dom : Φ ∈ (siteNumberOp n i).domain := by
    rw [mem_siteNumberOp_domain_iff]
    have hΞ_sum : Summable (fun m : Fin n → ℕ ↦ ‖bargmannIsometry n Ξ m‖ ^ 2) := by
      simpa using (lp.memℓp (bargmannIsometry n Ξ)).summable
        (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    refine hΞ_sum.congr fun m ↦ ?_
    rw [hcoord m, norm_mul, Complex.norm_natCast, mul_pow]
  refine ⟨hΦ, hΦ_dom, (bargmannIsometry n).injective (lp.ext (funext fun m ↦ ?_))⟩
  rw [hcoord m, bargmannIsometry_siteNumberOp]

private lemma complex_natCast_re_inner_self (k : ℕ) (z : ℂ) :
    (((k : ℂ) * z) * starRingEnd ℂ z).re = (k : ℝ) * ‖z‖ ^ 2 := by
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Nonnegativity of the quadratic form of `siteNumberOp n i`. -/
theorem re_inner_siteNumberOp_nonneg (n : ℕ) (i : Fin n) (Ψ : (siteNumberOp n i).domain) :
    0 ≤ (⟪(Ψ : SymFock (EuclideanSpace ℂ (Fin n))), siteNumberOp n i Ψ⟫_ℂ).re := by
  rw [← (bargmannIsometry n).inner_map_map]
  have hsum := (lp.summable_inner (𝕜 := ℂ)
    (bargmannIsometry n (Ψ : SymFock _)) (bargmannIsometry n (siteNumberOp n i Ψ))).hasSum
  rw [← lp.inner_eq_tsum] at hsum
  refine hasSum_le (fun m ↦ ?_) hasSum_zero (Complex.reCLM.hasSum hsum)
  rw [Complex.reCLM_apply, bargmannIsometry_siteNumberOp, RCLike.inner_apply,
    complex_natCast_re_inner_self (m i) (bargmannIsometry n (Ψ : SymFock _) m)]
  positivity

/-- Nonnegativity predicate `(siteNumberOp n i).IsNonnegative`. -/
theorem isNonnegative_siteNumberOp (n : ℕ) (i : Fin n) :
    (siteNumberOp n i).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]
  exact re_inner_siteNumberOp_nonneg n i

private lemma bargmannIsometry_eq_inner {n : ℕ}
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) (m : Fin n → ℕ) :
    bargmannIsometry n Ψ m = ⟪fockOccupationBasis n m, Ψ⟫_ℂ := by
  rw [← (fockOccupationBasis n).repr_apply_apply, fockOccupationBasis_repr]

private lemma fockOccupationBasis_sector_eq_zero {n : ℕ} (m : Fin n → ℕ) {r : ℕ}
    (hr : r ≠ ∑ j : Fin n, m j) :
    fockOccupationBasis n m r = 0 := by
  let H := EuclideanSpace ℂ (Fin n)
  let c : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hc_conj : starRingEnd ℂ c = c := Complex.conj_ofReal (1 / 2 : ℝ)
  have hconj : ∀ k : ℕ, starRingEnd ℂ (c ^ k) = c ^ k := fun k ↦ by rw [map_pow, hc_conj]
  let T : SymFock H →L[ℂ] SymFock H :=
    secondQuantContraction (c • ContinuousLinearMap.id ℂ H) (by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, one_mul]
      have hc1 : ‖c‖ ≤ 1 := by norm_num [c]
      exact mul_le_of_le_one_left (norm_nonneg x) hc1)
  have hsymMap : ∀ k : ℕ, symMap k (c • ContinuousLinearMap.id ℂ H) =
      c ^ k • ContinuousLinearMap.id ℂ (SymSector H k) := fun k ↦
    ext_symSector_clm fun f ↦ by simp [symMap_symPow, symPow_smul]
  have hT_sym : ∀ Ψ Φ : SymFock H, ⟪T Ψ, Φ⟫_ℂ = ⟪Ψ, T Φ⟫_ℂ := fun Ψ Φ ↦ by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    simp only [T, secondQuantContraction_apply, hsymMap k, smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right, hconj k]
  have hT_basis : T (fockOccupationBasis n m) =
      c ^ (∑ j : Fin n, m j) • fockOccupationBasis n m := by
    refine eq_of_forall_inner_expVec_right fun α ↦ ?_
    rw [hT_sym, secondQuantContraction_expVec, inner_smul_left, inner_fockOccupationBasis_expVec,
      inner_fockOccupationBasis_expVec, hconj _, bargmannCoeff_def, bargmannCoeff_def,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hα : ((c • ContinuousLinearMap.id ℂ H) α).ofLp j = c * α.ofLp j := rfl
    rw [hα, mul_pow]; ring
  have hsec := congrArg (fun Ψ : SymFock H ↦ Ψ r) hT_basis
  have hT_sec : T (fockOccupationBasis n m) r = c ^ r • fockOccupationBasis n m r := by
    simp [T, secondQuantContraction_apply, hsymMap r]
  rw [hT_sec, lp.coeFn_smul, Pi.smul_apply] at hsec
  have hsub : (c ^ r - c ^ (∑ j : Fin n, m j)) • fockOccupationBasis n m r = 0 := by
    rw [sub_smul, hsec, sub_self]
  have hne : c ^ r - c ^ (∑ j : Fin n, m j) ≠ 0 := by
    intro h0
    have heq : ((1 / 2 : ℝ) : ℂ) ^ r = ((1 / 2 : ℝ) : ℂ) ^ (∑ j : Fin n, m j) :=
      sub_eq_zero.mp h0
    have heq' : (1 / 2 : ℝ) ^ r = (1 / 2 : ℝ) ^ (∑ j : Fin n, m j) := by exact_mod_cast heq
    exact hr ((pow_right_strictAnti₀ (by norm_num) (by norm_num)).injective heq')
  exact (smul_eq_zero.mp hsub).resolve_left hne

private lemma bargmannIsometry_eq_sectorIncl {n : ℕ}
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) (m : Fin n → ℕ) :
    bargmannIsometry n Ψ m =
      bargmannIsometry n (sectorIncl (∑ j : Fin n, m j) (Ψ (∑ j : Fin n, m j))) m := by
  let k := ∑ j : Fin n, m j
  have hb : fockOccupationBasis n m = sectorIncl k (fockOccupationBasis n m k) := by
    refine lp.ext (funext fun r ↦ ?_)
    rcases eq_or_ne r k with rfl | hr
    · simp
    · rw [fockOccupationBasis_sector_eq_zero m hr, sectorIncl_apply_of_ne hr]
  rw [bargmannIsometry_eq_inner, bargmannIsometry_eq_inner]
  conv_lhs => rw [hb]
  conv_rhs => rw [hb]
  rw [inner_sectorIncl_left, inner_sectorIncl_left]
  dsimp only [k]
  rw [sectorIncl_apply_same]

private lemma bargmannIsometry_sectorIncl_eq_zero {n : ℕ}
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) {k : ℕ} {m : Fin n → ℕ}
    (hm : ∑ j : Fin n, m j ≠ k) :
    bargmannIsometry n (sectorIncl k (Ψ k)) m = 0 := by
  let r := ∑ j : Fin n, m j
  have hb : fockOccupationBasis n m = sectorIncl r (fockOccupationBasis n m r) := by
    refine lp.ext (funext fun s ↦ ?_)
    rcases eq_or_ne s r with rfl | hs
    · simp
    · rw [fockOccupationBasis_sector_eq_zero m hs, sectorIncl_apply_of_ne hs]
  rw [bargmannIsometry_eq_inner, hb, inner_sectorIncl_left, sectorIncl_apply_of_ne hm,
    inner_zero_right]

/-- The total number-operator domain `(numberOp).domain` is contained in `(siteNumberOp n i).domain`
for every site `i : Fin n`. -/
theorem numberOp_domain_le_siteNumberOp_domain (n : ℕ) (i : Fin n) :
    (numberOp (H := EuclideanSpace ℂ (Fin n))).domain ≤ (siteNumberOp n i).domain := by
  intro Ψ hΨ
  rw [mem_siteNumberOp_domain_iff]
  have hN := (mem_numberOp_domain_iff Ψ).mp hΨ
  let S : ℕ → Finset (Fin n → ℕ) := fun k ↦
    (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).filter
      (fun m ↦ ∑ j : Fin n, m j = k)
  have hS_mem : ∀ (k : ℕ) (m : Fin n → ℕ), m ∈ S k ↔ ∑ j : Fin n, m j = k := by
    intro k m
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ ?_, h⟩⟩
    have hj : m j ≤ ∑ j' : Fin n, m j' :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hS_norm : ∀ k : ℕ, ∑ m ∈ S k, ‖bargmannIsometry n Ψ m‖ ^ 2 = ‖Ψ k‖ ^ 2 := by
    intro k
    have hcongr : ∑ m ∈ S k, ‖bargmannIsometry n Ψ m‖ ^ 2 =
        ∑ m ∈ S k, ‖bargmannIsometry n (sectorIncl k (Ψ k)) m‖ ^ 2 := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [← (hS_mem k m).mp hm, ← bargmannIsometry_eq_sectorIncl]
    have htsum : (∑' m : Fin n → ℕ, ‖bargmannIsometry n (sectorIncl k (Ψ k)) m‖ ^ 2) =
        ∑ m ∈ S k, ‖bargmannIsometry n (sectorIncl k (Ψ k)) m‖ ^ 2 := by
      refine tsum_eq_sum fun m hm ↦ ?_
      rw [bargmannIsometry_sectorIncl_eq_zero Ψ (mt (hS_mem k m).mpr hm), norm_zero,
        zero_pow two_ne_zero]
    have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (bargmannIsometry n (sectorIncl k (Ψ k)))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
    rw [hcongr, ← htsum, ← hlp, LinearIsometryEquiv.norm_map, norm_sectorIncl]
  have hS_le : ∀ k : ℕ,
      ∑ m ∈ S k, ((m i : ℝ) ^ 2) * ‖bargmannIsometry n Ψ m‖ ^ 2 ≤
        (k : ℝ) ^ 2 * ‖Ψ k‖ ^ 2 := by
    intro k
    calc ∑ m ∈ S k, ((m i : ℝ) ^ 2) * ‖bargmannIsometry n Ψ m‖ ^ 2
        ≤ ∑ m ∈ S k, ((k : ℝ) ^ 2) * ‖bargmannIsometry n Ψ m‖ ^ 2 := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hi : m i ≤ k := by
            rw [← (hS_mem k m).mp hm]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have hir : (m i : ℝ) ≤ k := Nat.cast_le.mpr hi
          gcongr
      _ = (k : ℝ) ^ 2 * ∑ m ∈ S k, ‖bargmannIsometry n Ψ m‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = (k : ℝ) ^ 2 * ‖Ψ k‖ ^ 2 := by rw [hS_norm k]
  refine summable_of_sum_le (c := ∑' k : ℕ, (k : ℝ) ^ 2 * ‖Ψ k‖ ^ 2)
    (fun _ ↦ by positivity) (fun u ↦ ?_)
  let K := u.sup (fun m ↦ ∑ j : Fin n, m j)
  let f : (Fin n → ℕ) → ℝ := fun m ↦ ((m i : ℝ) ^ 2) * ‖bargmannIsometry n Ψ m‖ ^ 2
  have hpart : ∑ k ∈ Finset.range (K + 1),
      ∑ m ∈ u.filter (fun m ↦ ∑ j : Fin n, m j = k), f m = ∑ m ∈ u, f m := by
    calc ∑ k ∈ Finset.range (K + 1),
          ∑ m ∈ u.filter (fun m ↦ ∑ j : Fin n, m j = k), f m
        = ∑ k ∈ Finset.range (K + 1),
            ∑ m ∈ u, if ∑ j : Fin n, m j = k then f m else 0 := by simp_rw [Finset.sum_filter]
      _ = ∑ m ∈ u, ∑ k ∈ Finset.range (K + 1), if ∑ j : Fin n, m j = k then f m else 0 :=
          Finset.sum_comm
      _ = ∑ m ∈ u, f m := Finset.sum_congr rfl fun m hm ↦
          Finset.sum_ite_eq_of_mem (Finset.range (K + 1)) (∑ j : Fin n, m j) (fun _ ↦ f m)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hm)))
  calc ∑ m ∈ u, f m
      = ∑ k ∈ Finset.range (K + 1),
          ∑ m ∈ u.filter (fun m ↦ ∑ j : Fin n, m j = k), f m := hpart.symm
    _ ≤ ∑ k ∈ Finset.range (K + 1), ∑ m ∈ S k, f m :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ (hS_mem k m).mpr (Finset.mem_filter.mp hm).2) fun _ _ _ ↦ by positivity
    _ ≤ ∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2 * ‖Ψ k‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hS_le k
    _ ≤ ∑' k : ℕ, (k : ℝ) ^ 2 * ‖Ψ k‖ ^ 2 :=
        Summable.sum_le_tsum (Finset.range (K + 1)) (fun _ _ ↦ by positivity) hN

end SiteNumberOperator

/-! ### 3. Bounded Site and Subset Occupation Projections -/

section OccupationProjections

private lemma norm_indicatorDiag_le_one (n : ℕ) (P : (Fin n → ℕ) → Prop) [DecidablePred P]
    (hC : ∀ m, ‖if P m then (1 : ℂ) else 0‖ ≤ 1) :
    ‖fockDiagOp n (fun m ↦ if P m then (1 : ℂ) else 0) 1 hC‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Ψ ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (bargmannIsometry n (fockDiagOp n (fun m ↦ if P m then (1 : ℂ) else 0) 1 hC Ψ))
  have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (bargmannIsometry n Ψ)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h1 h2
  rw [h1, h2]
  have hs : Summable (fun m : Fin n → ℕ ↦ ‖bargmannIsometry n Ψ m‖ ^ 2) := by
    simpa using (lp.memℓp (bargmannIsometry n Ψ)).summable
      (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hpt : ∀ m, ‖(bargmannIsometry n
      (fockDiagOp n (fun m ↦ if P m then (1 : ℂ) else 0) 1 hC Ψ)) m‖ ^ 2 ≤
      ‖bargmannIsometry n Ψ m‖ ^ 2 := fun m ↦ by
    rw [fockDiagOp_apply, LinearIsometryEquiv.apply_symm_apply]
    simp only [lp.diagonalCLM_apply, norm_mul]
    have hmul : ‖(if P m then (1 : ℂ) else 0)‖ * ‖bargmannIsometry n Ψ m‖ ≤
        1 * ‖bargmannIsometry n Ψ m‖ := mul_le_mul_of_nonneg_right (hC m) (norm_nonneg _)
    rw [one_mul] at hmul
    exact pow_le_pow_left₀ (by positivity) hmul 2
  exact Summable.tsum_le_tsum hpt (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hs) hs

private lemma norm_sq_apply_of_isStarProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P : E →L[ℂ] E}
    (hidem : P ∘L P = P) (hadj : P.adjoint = P) (Ψ : E) :
    ‖P Ψ‖ ^ 2 = (⟪Ψ, P Ψ⟫_ℂ).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex,
    ← ContinuousLinearMap.adjoint_inner_right, hadj, ← ContinuousLinearMap.comp_apply, hidem]

private lemma bargmannIsometry_indicatorDiag (n : ℕ) (P : (Fin n → ℕ) → Prop) [DecidablePred P]
    (hC : ∀ m, ‖if P m then (1 : ℂ) else 0‖ ≤ 1)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) (m : Fin n → ℕ) :
    bargmannIsometry n (fockDiagOp n (fun m ↦ if P m then (1 : ℂ) else 0) 1 hC Ψ) m =
      if P m then bargmannIsometry n Ψ m else 0 := by
  rw [fockDiagOp_apply, LinearIsometryEquiv.apply_symm_apply]
  simp only [lp.diagonalCLM_apply]
  split_ifs <;> simp

private lemma indicatorDiag_comp_self (n : ℕ) (P : (Fin n → ℕ) → Prop) [DecidablePred P]
    (hC : ∀ m, ‖if P m then (1 : ℂ) else 0‖ ≤ 1) :
    fockDiagOp n (fun m ↦ if P m then (1 : ℂ) else 0) 1 hC ∘L
        fockDiagOp n (fun m ↦ if P m then (1 : ℂ) else 0) 1 hC =
      fockDiagOp n (fun m ↦ if P m then (1 : ℂ) else 0) 1 hC := by
  rw [fockDiagOp_comp]; exact fockDiagOp_congr n (fun m ↦ by split_ifs <;> simp) _ _ _ _

private lemma indicatorDiag_adjoint (n : ℕ) (P : (Fin n → ℕ) → Prop) [DecidablePred P]
    (hC : ∀ m, ‖if P m then (1 : ℂ) else 0‖ ≤ 1) :
    (fockDiagOp n (fun m ↦ if P m then (1 : ℂ) else 0) 1 hC).adjoint =
      fockDiagOp n (fun m ↦ if P m then (1 : ℂ) else 0) 1 hC := by
  rw [fockDiagOp_adjoint]; exact fockDiagOp_congr n (fun m ↦ by split_ifs <;> simp) _ _ _ _

private lemma indicatorDiag_nonneg (n : ℕ) (P : (Fin n → ℕ) → Prop) [DecidablePred P]
    (hC : ∀ m, ‖if P m then (1 : ℂ) else 0‖ ≤ 1) :
    0 ≤ fockDiagOp n (fun m ↦ if P m then (1 : ℂ) else 0) 1 hC := by
  have heq : fockDiagOp n (fun m ↦ if P m then (1 : ℂ) else 0) 1 hC =
      fockDiagOp n (fun m ↦ (((if P m then (1 : ℝ) else 0 : ℝ) : ℂ))) 1
        (fun m ↦ by split_ifs <;> simp) :=
    fockDiagOp_congr n (fun m ↦ by split_ifs <;> simp) _ _ _ _
  rw [heq]
  exact fockDiagOp_nonneg_of_real n (fun m ↦ if P m then 1 else 0)
    (fun m ↦ by split_ifs <;> positivity) _ _

private lemma indicatorDiag_le_one (n : ℕ) (P : (Fin n → ℕ) → Prop) [DecidablePred P]
    (hC : ∀ m, ‖if P m then (1 : ℂ) else 0‖ ≤ 1) :
    fockDiagOp n (fun m ↦ if P m then (1 : ℂ) else 0) 1 hC ≤ 1 := by
  have heq : fockDiagOp n (fun m ↦ if P m then (1 : ℂ) else 0) 1 hC =
      fockDiagOp n (fun m ↦ (((if P m then (1 : ℝ) else 0 : ℝ) : ℂ))) 1
        (fun m ↦ by split_ifs <;> simp) :=
    fockDiagOp_congr n (fun m ↦ by split_ifs <;> simp) _ _ _ _
  rw [heq]
  exact fockDiagOp_le_one_of_real n (fun m ↦ if P m then 1 else 0)
    (fun m ↦ by split_ifs <;> norm_num) _ _

/-- Any two diagonal Fock occupation operators commute. -/
theorem fockDiagOp_comm (n : ℕ) (w₁ w₂ : (Fin n → ℕ) → ℂ) (C₁ C₂ : ℝ)
    (hC₁ : ∀ m, ‖w₁ m‖ ≤ C₁) (hC₂ : ∀ m, ‖w₂ m‖ ≤ C₂) :
    fockDiagOp n w₁ C₁ hC₁ ∘L fockDiagOp n w₂ C₂ hC₂ =
      fockDiagOp n w₂ C₂ hC₂ ∘L fockDiagOp n w₁ C₁ hC₁ := by
  refine clm_ext_fockBasis n fun m ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, fockDiagOp_apply_basis, map_smul, smul_smul, mul_comm]

/-- Single-site exact occupation projection $\Pi_{i,k}$ onto $\{m \mid m_i = k\}$. -/
def siteOccProj (n : ℕ) (i : Fin n) (k : ℕ) :
    SymFock (EuclideanSpace ℂ (Fin n)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin n)) :=
  fockDiagOp n (fun m ↦ if m i = k then (1 : ℂ) else 0) 1 (fun m ↦ by split_ifs <;> simp)

theorem siteOccProj_def (n : ℕ) (i : Fin n) (k : ℕ) : siteOccProj n i k =
    fockDiagOp n (fun m ↦ if m i = k then (1 : ℂ) else 0) 1 (fun m ↦ by split_ifs <;> simp) :=
  rfl

@[simp] theorem siteOccProj_apply_basis (n : ℕ) (i : Fin n) (k : ℕ) (m : Fin n → ℕ) :
    siteOccProj n i k (fockOccupationBasis n m) =
      if m i = k then fockOccupationBasis n m else 0 := by
  rw [siteOccProj_def, fockDiagOp_apply_basis]; split_ifs <;> simp

@[simp] theorem bargmannIsometry_siteOccProj (n : ℕ) (i : Fin n) (k : ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) (m : Fin n → ℕ) :
    bargmannIsometry n (siteOccProj n i k Ψ) m =
      if m i = k then bargmannIsometry n Ψ m else 0 :=
  bargmannIsometry_indicatorDiag n (fun m ↦ m i = k) _ Ψ m

theorem siteOccProj_comp_self (n : ℕ) (i : Fin n) (k : ℕ) :
    siteOccProj n i k ∘L siteOccProj n i k = siteOccProj n i k :=
  indicatorDiag_comp_self n (fun m ↦ m i = k) _

@[simp] theorem siteOccProj_adjoint (n : ℕ) (i : Fin n) (k : ℕ) :
    (siteOccProj n i k).adjoint = siteOccProj n i k :=
  indicatorDiag_adjoint n (fun m ↦ m i = k) _

theorem siteOccProj_nonneg (n : ℕ) (i : Fin n) (k : ℕ) : 0 ≤ siteOccProj n i k :=
  indicatorDiag_nonneg n (fun m ↦ m i = k) _

theorem siteOccProj_le_one (n : ℕ) (i : Fin n) (k : ℕ) : siteOccProj n i k ≤ 1 :=
  indicatorDiag_le_one n (fun m ↦ m i = k) _

theorem norm_siteOccProj_le (n : ℕ) (i : Fin n) (k : ℕ) : ‖siteOccProj n i k‖ ≤ 1 :=
  norm_indicatorDiag_le_one n (fun m ↦ m i = k) _

theorem norm_sq_siteOccProj_apply (n : ℕ) (i : Fin n) (k : ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) :
    ‖siteOccProj n i k Ψ‖ ^ 2 = (⟪Ψ, siteOccProj n i k Ψ⟫_ℂ).re :=
  norm_sq_apply_of_isStarProj (siteOccProj_comp_self n i k) (siteOccProj_adjoint n i k) Ψ

/-- Single-site lower-cutoff projection $\Pi_{i,\ge N}$ onto $\{m \mid m_i \ge N\}$. -/
def siteOccGeProj (n : ℕ) (i : Fin n) (N : ℕ) :
    SymFock (EuclideanSpace ℂ (Fin n)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin n)) :=
  fockDiagOp n (fun m ↦ if N ≤ m i then (1 : ℂ) else 0) 1 (fun m ↦ by split_ifs <;> simp)

theorem siteOccGeProj_def (n : ℕ) (i : Fin n) (N : ℕ) : siteOccGeProj n i N =
    fockDiagOp n (fun m ↦ if N ≤ m i then (1 : ℂ) else 0) 1 (fun m ↦ by split_ifs <;> simp) :=
  rfl

@[simp] theorem siteOccGeProj_apply_basis (n : ℕ) (i : Fin n) (N : ℕ) (m : Fin n → ℕ) :
    siteOccGeProj n i N (fockOccupationBasis n m) =
      if N ≤ m i then fockOccupationBasis n m else 0 := by
  rw [siteOccGeProj_def, fockDiagOp_apply_basis]; split_ifs <;> simp

@[simp] theorem bargmannIsometry_siteOccGeProj (n : ℕ) (i : Fin n) (N : ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) (m : Fin n → ℕ) :
    bargmannIsometry n (siteOccGeProj n i N Ψ) m =
      if N ≤ m i then bargmannIsometry n Ψ m else 0 :=
  bargmannIsometry_indicatorDiag n (fun m ↦ N ≤ m i) _ Ψ m

theorem siteOccGeProj_comp_self (n : ℕ) (i : Fin n) (N : ℕ) :
    siteOccGeProj n i N ∘L siteOccGeProj n i N = siteOccGeProj n i N :=
  indicatorDiag_comp_self n (fun m ↦ N ≤ m i) _

@[simp] theorem siteOccGeProj_adjoint (n : ℕ) (i : Fin n) (N : ℕ) :
    (siteOccGeProj n i N).adjoint = siteOccGeProj n i N :=
  indicatorDiag_adjoint n (fun m ↦ N ≤ m i) _

theorem siteOccGeProj_nonneg (n : ℕ) (i : Fin n) (N : ℕ) : 0 ≤ siteOccGeProj n i N :=
  indicatorDiag_nonneg n (fun m ↦ N ≤ m i) _

theorem siteOccGeProj_le_one (n : ℕ) (i : Fin n) (N : ℕ) : siteOccGeProj n i N ≤ 1 :=
  indicatorDiag_le_one n (fun m ↦ N ≤ m i) _

theorem norm_siteOccGeProj_le (n : ℕ) (i : Fin n) (N : ℕ) : ‖siteOccGeProj n i N‖ ≤ 1 :=
  norm_indicatorDiag_le_one n (fun m ↦ N ≤ m i) _

theorem norm_sq_siteOccGeProj_apply (n : ℕ) (i : Fin n) (N : ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) :
    ‖siteOccGeProj n i N Ψ‖ ^ 2 = (⟪Ψ, siteOccGeProj n i N Ψ⟫_ℂ).re :=
  norm_sq_apply_of_isStarProj (siteOccGeProj_comp_self n i N) (siteOccGeProj_adjoint n i N) Ψ

/-- Single-site strict lower-cutoff projection $\Pi_{i,> N}$ onto $\{m \mid m_i > N\}$. -/
def siteOccGtProj (n : ℕ) (i : Fin n) (N : ℕ) :
    SymFock (EuclideanSpace ℂ (Fin n)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin n)) :=
  fockDiagOp n (fun m ↦ if N < m i then (1 : ℂ) else 0) 1 (fun m ↦ by split_ifs <;> simp)

theorem siteOccGtProj_def (n : ℕ) (i : Fin n) (N : ℕ) : siteOccGtProj n i N =
    fockDiagOp n (fun m ↦ if N < m i then (1 : ℂ) else 0) 1 (fun m ↦ by split_ifs <;> simp) :=
  rfl

@[simp] theorem siteOccGtProj_apply_basis (n : ℕ) (i : Fin n) (N : ℕ) (m : Fin n → ℕ) :
    siteOccGtProj n i N (fockOccupationBasis n m) =
      if N < m i then fockOccupationBasis n m else 0 := by
  rw [siteOccGtProj_def, fockDiagOp_apply_basis]; split_ifs <;> simp

@[simp] theorem bargmannIsometry_siteOccGtProj (n : ℕ) (i : Fin n) (N : ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) (m : Fin n → ℕ) :
    bargmannIsometry n (siteOccGtProj n i N Ψ) m =
      if N < m i then bargmannIsometry n Ψ m else 0 :=
  bargmannIsometry_indicatorDiag n (fun m ↦ N < m i) _ Ψ m

theorem siteOccGtProj_comp_self (n : ℕ) (i : Fin n) (N : ℕ) :
    siteOccGtProj n i N ∘L siteOccGtProj n i N = siteOccGtProj n i N :=
  indicatorDiag_comp_self n (fun m ↦ N < m i) _

@[simp] theorem siteOccGtProj_adjoint (n : ℕ) (i : Fin n) (N : ℕ) :
    (siteOccGtProj n i N).adjoint = siteOccGtProj n i N :=
  indicatorDiag_adjoint n (fun m ↦ N < m i) _

theorem siteOccGtProj_nonneg (n : ℕ) (i : Fin n) (N : ℕ) : 0 ≤ siteOccGtProj n i N :=
  indicatorDiag_nonneg n (fun m ↦ N < m i) _

theorem siteOccGtProj_le_one (n : ℕ) (i : Fin n) (N : ℕ) : siteOccGtProj n i N ≤ 1 :=
  indicatorDiag_le_one n (fun m ↦ N < m i) _

theorem norm_siteOccGtProj_le (n : ℕ) (i : Fin n) (N : ℕ) : ‖siteOccGtProj n i N‖ ≤ 1 :=
  norm_indicatorDiag_le_one n (fun m ↦ N < m i) _

theorem norm_sq_siteOccGtProj_apply (n : ℕ) (i : Fin n) (N : ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) :
    ‖siteOccGtProj n i N Ψ‖ ^ 2 = (⟪Ψ, siteOccGtProj n i N Ψ⟫_ℂ).re :=
  norm_sq_apply_of_isStarProj (siteOccGtProj_comp_self n i N) (siteOccGtProj_adjoint n i N) Ψ

/-- Single-site strict upper-cutoff projection $\Pi_{i,< N}$ onto $\{m \mid m_i < N\}$. -/
def siteOccLtProj (n : ℕ) (i : Fin n) (N : ℕ) :
    SymFock (EuclideanSpace ℂ (Fin n)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin n)) :=
  fockDiagOp n (fun m ↦ if m i < N then (1 : ℂ) else 0) 1 (fun m ↦ by split_ifs <;> simp)

theorem siteOccLtProj_def (n : ℕ) (i : Fin n) (N : ℕ) : siteOccLtProj n i N =
    fockDiagOp n (fun m ↦ if m i < N then (1 : ℂ) else 0) 1 (fun m ↦ by split_ifs <;> simp) :=
  rfl

@[simp] theorem siteOccLtProj_apply_basis (n : ℕ) (i : Fin n) (N : ℕ) (m : Fin n → ℕ) :
    siteOccLtProj n i N (fockOccupationBasis n m) =
      if m i < N then fockOccupationBasis n m else 0 := by
  rw [siteOccLtProj_def, fockDiagOp_apply_basis]; split_ifs <;> simp

@[simp] theorem bargmannIsometry_siteOccLtProj (n : ℕ) (i : Fin n) (N : ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) (m : Fin n → ℕ) :
    bargmannIsometry n (siteOccLtProj n i N Ψ) m =
      if m i < N then bargmannIsometry n Ψ m else 0 :=
  bargmannIsometry_indicatorDiag n (fun m ↦ m i < N) _ Ψ m

theorem siteOccLtProj_comp_self (n : ℕ) (i : Fin n) (N : ℕ) :
    siteOccLtProj n i N ∘L siteOccLtProj n i N = siteOccLtProj n i N :=
  indicatorDiag_comp_self n (fun m ↦ m i < N) _

@[simp] theorem siteOccLtProj_adjoint (n : ℕ) (i : Fin n) (N : ℕ) :
    (siteOccLtProj n i N).adjoint = siteOccLtProj n i N :=
  indicatorDiag_adjoint n (fun m ↦ m i < N) _

theorem siteOccLtProj_nonneg (n : ℕ) (i : Fin n) (N : ℕ) : 0 ≤ siteOccLtProj n i N :=
  indicatorDiag_nonneg n (fun m ↦ m i < N) _

theorem siteOccLtProj_le_one (n : ℕ) (i : Fin n) (N : ℕ) : siteOccLtProj n i N ≤ 1 :=
  indicatorDiag_le_one n (fun m ↦ m i < N) _

theorem norm_siteOccLtProj_le (n : ℕ) (i : Fin n) (N : ℕ) : ‖siteOccLtProj n i N‖ ≤ 1 :=
  norm_indicatorDiag_le_one n (fun m ↦ m i < N) _

theorem norm_sq_siteOccLtProj_apply (n : ℕ) (i : Fin n) (N : ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) :
    ‖siteOccLtProj n i N Ψ‖ ^ 2 = (⟪Ψ, siteOccLtProj n i N Ψ⟫_ℂ).re :=
  norm_sq_apply_of_isStarProj (siteOccLtProj_comp_self n i N) (siteOccLtProj_adjoint n i N) Ψ

/-- Single-site upper-cutoff projection $\Pi_{i,\le N}$ onto $\{m \mid m_i \le N\}$. -/
def siteOccLeProj (n : ℕ) (i : Fin n) (N : ℕ) :
    SymFock (EuclideanSpace ℂ (Fin n)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin n)) :=
  fockDiagOp n (fun m ↦ if m i ≤ N then (1 : ℂ) else 0) 1 (fun m ↦ by split_ifs <;> simp)

theorem siteOccLeProj_def (n : ℕ) (i : Fin n) (N : ℕ) : siteOccLeProj n i N =
    fockDiagOp n (fun m ↦ if m i ≤ N then (1 : ℂ) else 0) 1 (fun m ↦ by split_ifs <;> simp) :=
  rfl

@[simp] theorem siteOccLeProj_apply_basis (n : ℕ) (i : Fin n) (N : ℕ) (m : Fin n → ℕ) :
    siteOccLeProj n i N (fockOccupationBasis n m) =
      if m i ≤ N then fockOccupationBasis n m else 0 := by
  rw [siteOccLeProj_def, fockDiagOp_apply_basis]; split_ifs <;> simp

@[simp] theorem bargmannIsometry_siteOccLeProj (n : ℕ) (i : Fin n) (N : ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) (m : Fin n → ℕ) :
    bargmannIsometry n (siteOccLeProj n i N Ψ) m =
      if m i ≤ N then bargmannIsometry n Ψ m else 0 :=
  bargmannIsometry_indicatorDiag n (fun m ↦ m i ≤ N) _ Ψ m

theorem siteOccLeProj_comp_self (n : ℕ) (i : Fin n) (N : ℕ) :
    siteOccLeProj n i N ∘L siteOccLeProj n i N = siteOccLeProj n i N :=
  indicatorDiag_comp_self n (fun m ↦ m i ≤ N) _

@[simp] theorem siteOccLeProj_adjoint (n : ℕ) (i : Fin n) (N : ℕ) :
    (siteOccLeProj n i N).adjoint = siteOccLeProj n i N :=
  indicatorDiag_adjoint n (fun m ↦ m i ≤ N) _

theorem siteOccLeProj_nonneg (n : ℕ) (i : Fin n) (N : ℕ) : 0 ≤ siteOccLeProj n i N :=
  indicatorDiag_nonneg n (fun m ↦ m i ≤ N) _

theorem siteOccLeProj_le_one (n : ℕ) (i : Fin n) (N : ℕ) : siteOccLeProj n i N ≤ 1 :=
  indicatorDiag_le_one n (fun m ↦ m i ≤ N) _

theorem norm_siteOccLeProj_le (n : ℕ) (i : Fin n) (N : ℕ) : ‖siteOccLeProj n i N‖ ≤ 1 :=
  norm_indicatorDiag_le_one n (fun m ↦ m i ≤ N) _

theorem norm_sq_siteOccLeProj_apply (n : ℕ) (i : Fin n) (N : ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) :
    ‖siteOccLeProj n i N Ψ‖ ^ 2 = (⟪Ψ, siteOccLeProj n i N Ψ⟫_ℂ).re :=
  norm_sq_apply_of_isStarProj (siteOccLeProj_comp_self n i N) (siteOccLeProj_adjoint n i N) Ψ

/-- Subset lower-cutoff projection $\Pi_{X,\ge N}$ onto $\{m \mid \forall i \in X,\, m_i \ge N\}$.
-/
def subsetOccGeProj (n : ℕ) (X : Finset (Fin n)) (N : ℕ) :
    SymFock (EuclideanSpace ℂ (Fin n)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin n)) :=
  fockDiagOp n (fun m ↦ if ∀ i ∈ X, N ≤ m i then (1 : ℂ) else 0) 1
    (fun m ↦ by split_ifs <;> simp)

theorem subsetOccGeProj_def (n : ℕ) (X : Finset (Fin n)) (N : ℕ) : subsetOccGeProj n X N =
    fockDiagOp n (fun m ↦ if ∀ i ∈ X, N ≤ m i then (1 : ℂ) else 0) 1
      (fun m ↦ by split_ifs <;> simp) := rfl

@[simp] theorem subsetOccGeProj_apply_basis (n : ℕ) (X : Finset (Fin n)) (N : ℕ) (m : Fin n → ℕ) :
    subsetOccGeProj n X N (fockOccupationBasis n m) =
      if ∀ i ∈ X, N ≤ m i then fockOccupationBasis n m else 0 := by
  rw [subsetOccGeProj_def, fockDiagOp_apply_basis]; split_ifs <;> simp

@[simp] theorem bargmannIsometry_subsetOccGeProj (n : ℕ) (X : Finset (Fin n)) (N : ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) (m : Fin n → ℕ) :
    bargmannIsometry n (subsetOccGeProj n X N Ψ) m =
      if ∀ i ∈ X, N ≤ m i then bargmannIsometry n Ψ m else 0 :=
  bargmannIsometry_indicatorDiag n (fun m ↦ ∀ i ∈ X, N ≤ m i) _ Ψ m

theorem subsetOccGeProj_comp_self (n : ℕ) (X : Finset (Fin n)) (N : ℕ) :
    subsetOccGeProj n X N ∘L subsetOccGeProj n X N = subsetOccGeProj n X N :=
  indicatorDiag_comp_self n (fun m ↦ ∀ i ∈ X, N ≤ m i) _

@[simp] theorem subsetOccGeProj_adjoint (n : ℕ) (X : Finset (Fin n)) (N : ℕ) :
    (subsetOccGeProj n X N).adjoint = subsetOccGeProj n X N :=
  indicatorDiag_adjoint n (fun m ↦ ∀ i ∈ X, N ≤ m i) _

theorem subsetOccGeProj_nonneg (n : ℕ) (X : Finset (Fin n)) (N : ℕ) :
    0 ≤ subsetOccGeProj n X N := indicatorDiag_nonneg n (fun m ↦ ∀ i ∈ X, N ≤ m i) _

theorem subsetOccGeProj_le_one (n : ℕ) (X : Finset (Fin n)) (N : ℕ) :
    subsetOccGeProj n X N ≤ 1 := indicatorDiag_le_one n (fun m ↦ ∀ i ∈ X, N ≤ m i) _

theorem norm_subsetOccGeProj_le (n : ℕ) (X : Finset (Fin n)) (N : ℕ) :
    ‖subsetOccGeProj n X N‖ ≤ 1 := norm_indicatorDiag_le_one n (fun m ↦ ∀ i ∈ X, N ≤ m i) _

theorem norm_sq_subsetOccGeProj_apply (n : ℕ) (X : Finset (Fin n)) (N : ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) :
    ‖subsetOccGeProj n X N Ψ‖ ^ 2 = (⟪Ψ, subsetOccGeProj n X N Ψ⟫_ℂ).re :=
  norm_sq_apply_of_isStarProj (subsetOccGeProj_comp_self n X N) (subsetOccGeProj_adjoint n X N) Ψ

/-- Subset strict upper-cutoff projection $\Pi_{X,< N}$ onto
$\{m \mid \forall i \in X,\, m_i < N\}$. -/
def subsetOccLtProj (n : ℕ) (X : Finset (Fin n)) (N : ℕ) :
    SymFock (EuclideanSpace ℂ (Fin n)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin n)) :=
  fockDiagOp n (fun m ↦ if ∀ i ∈ X, m i < N then (1 : ℂ) else 0) 1
    (fun m ↦ by split_ifs <;> simp)

theorem subsetOccLtProj_def (n : ℕ) (X : Finset (Fin n)) (N : ℕ) : subsetOccLtProj n X N =
    fockDiagOp n (fun m ↦ if ∀ i ∈ X, m i < N then (1 : ℂ) else 0) 1
      (fun m ↦ by split_ifs <;> simp) := rfl

@[simp] theorem subsetOccLtProj_apply_basis (n : ℕ) (X : Finset (Fin n)) (N : ℕ) (m : Fin n → ℕ) :
    subsetOccLtProj n X N (fockOccupationBasis n m) =
      if ∀ i ∈ X, m i < N then fockOccupationBasis n m else 0 := by
  rw [subsetOccLtProj_def, fockDiagOp_apply_basis]; split_ifs <;> simp

@[simp] theorem bargmannIsometry_subsetOccLtProj (n : ℕ) (X : Finset (Fin n)) (N : ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) (m : Fin n → ℕ) :
    bargmannIsometry n (subsetOccLtProj n X N Ψ) m =
      if ∀ i ∈ X, m i < N then bargmannIsometry n Ψ m else 0 :=
  bargmannIsometry_indicatorDiag n (fun m ↦ ∀ i ∈ X, m i < N) _ Ψ m

theorem subsetOccLtProj_comp_self (n : ℕ) (X : Finset (Fin n)) (N : ℕ) :
    subsetOccLtProj n X N ∘L subsetOccLtProj n X N = subsetOccLtProj n X N :=
  indicatorDiag_comp_self n (fun m ↦ ∀ i ∈ X, m i < N) _

@[simp] theorem subsetOccLtProj_adjoint (n : ℕ) (X : Finset (Fin n)) (N : ℕ) :
    (subsetOccLtProj n X N).adjoint = subsetOccLtProj n X N :=
  indicatorDiag_adjoint n (fun m ↦ ∀ i ∈ X, m i < N) _

theorem subsetOccLtProj_nonneg (n : ℕ) (X : Finset (Fin n)) (N : ℕ) :
    0 ≤ subsetOccLtProj n X N := indicatorDiag_nonneg n (fun m ↦ ∀ i ∈ X, m i < N) _

theorem subsetOccLtProj_le_one (n : ℕ) (X : Finset (Fin n)) (N : ℕ) :
    subsetOccLtProj n X N ≤ 1 := indicatorDiag_le_one n (fun m ↦ ∀ i ∈ X, m i < N) _

theorem norm_subsetOccLtProj_le (n : ℕ) (X : Finset (Fin n)) (N : ℕ) :
    ‖subsetOccLtProj n X N‖ ≤ 1 := norm_indicatorDiag_le_one n (fun m ↦ ∀ i ∈ X, m i < N) _

theorem norm_sq_subsetOccLtProj_apply (n : ℕ) (X : Finset (Fin n)) (N : ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) :
    ‖subsetOccLtProj n X N Ψ‖ ^ 2 = (⟪Ψ, subsetOccLtProj n X N Ψ⟫_ℂ).re :=
  norm_sq_apply_of_isStarProj (subsetOccLtProj_comp_self n X N) (subsetOccLtProj_adjoint n X N) Ψ

/-- Subset upper-cutoff projection $\Pi_{X,\le N}$ onto $\{m \mid \forall i \in X,\, m_i \le N\}$.
-/
def subsetOccLeProj (n : ℕ) (X : Finset (Fin n)) (N : ℕ) :
    SymFock (EuclideanSpace ℂ (Fin n)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin n)) :=
  fockDiagOp n (fun m ↦ if ∀ i ∈ X, m i ≤ N then (1 : ℂ) else 0) 1
    (fun m ↦ by split_ifs <;> simp)

theorem subsetOccLeProj_def (n : ℕ) (X : Finset (Fin n)) (N : ℕ) : subsetOccLeProj n X N =
    fockDiagOp n (fun m ↦ if ∀ i ∈ X, m i ≤ N then (1 : ℂ) else 0) 1
      (fun m ↦ by split_ifs <;> simp) := rfl

@[simp] theorem subsetOccLeProj_apply_basis (n : ℕ) (X : Finset (Fin n)) (N : ℕ) (m : Fin n → ℕ) :
    subsetOccLeProj n X N (fockOccupationBasis n m) =
      if ∀ i ∈ X, m i ≤ N then fockOccupationBasis n m else 0 := by
  rw [subsetOccLeProj_def, fockDiagOp_apply_basis]; split_ifs <;> simp

@[simp] theorem bargmannIsometry_subsetOccLeProj (n : ℕ) (X : Finset (Fin n)) (N : ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) (m : Fin n → ℕ) :
    bargmannIsometry n (subsetOccLeProj n X N Ψ) m =
      if ∀ i ∈ X, m i ≤ N then bargmannIsometry n Ψ m else 0 :=
  bargmannIsometry_indicatorDiag n (fun m ↦ ∀ i ∈ X, m i ≤ N) _ Ψ m

theorem subsetOccLeProj_comp_self (n : ℕ) (X : Finset (Fin n)) (N : ℕ) :
    subsetOccLeProj n X N ∘L subsetOccLeProj n X N = subsetOccLeProj n X N :=
  indicatorDiag_comp_self n (fun m ↦ ∀ i ∈ X, m i ≤ N) _

@[simp] theorem subsetOccLeProj_adjoint (n : ℕ) (X : Finset (Fin n)) (N : ℕ) :
    (subsetOccLeProj n X N).adjoint = subsetOccLeProj n X N :=
  indicatorDiag_adjoint n (fun m ↦ ∀ i ∈ X, m i ≤ N) _

theorem subsetOccLeProj_nonneg (n : ℕ) (X : Finset (Fin n)) (N : ℕ) :
    0 ≤ subsetOccLeProj n X N := indicatorDiag_nonneg n (fun m ↦ ∀ i ∈ X, m i ≤ N) _

theorem subsetOccLeProj_le_one (n : ℕ) (X : Finset (Fin n)) (N : ℕ) :
    subsetOccLeProj n X N ≤ 1 := indicatorDiag_le_one n (fun m ↦ ∀ i ∈ X, m i ≤ N) _

theorem norm_subsetOccLeProj_le (n : ℕ) (X : Finset (Fin n)) (N : ℕ) :
    ‖subsetOccLeProj n X N‖ ≤ 1 := norm_indicatorDiag_le_one n (fun m ↦ ∀ i ∈ X, m i ≤ N) _

theorem norm_sq_subsetOccLeProj_apply (n : ℕ) (X : Finset (Fin n)) (N : ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) :
    ‖subsetOccLeProj n X N Ψ‖ ^ 2 = (⟪Ψ, subsetOccLeProj n X N Ψ⟫_ℂ).re :=
  norm_sq_apply_of_isStarProj (subsetOccLeProj_comp_self n X N) (subsetOccLeProj_adjoint n X N) Ψ

/-- Multi-site cutoff projection $\Pi_{\mathbf{N}}$ onto $\{m \mid \forall i,\, m_i \le N_i\}$. -/
def multiSiteCutoffProj (n : ℕ) (N : Fin n → ℕ) :
    SymFock (EuclideanSpace ℂ (Fin n)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin n)) :=
  fockDiagOp n (fun m ↦ if ∀ i, m i ≤ N i then (1 : ℂ) else 0) 1
    (fun m ↦ by split_ifs <;> simp)

theorem multiSiteCutoffProj_def (n : ℕ) (N : Fin n → ℕ) : multiSiteCutoffProj n N =
    fockDiagOp n (fun m ↦ if ∀ i, m i ≤ N i then (1 : ℂ) else 0) 1
      (fun m ↦ by split_ifs <;> simp) := rfl

@[simp] theorem multiSiteCutoffProj_apply_basis (n : ℕ) (N : Fin n → ℕ) (m : Fin n → ℕ) :
    multiSiteCutoffProj n N (fockOccupationBasis n m) =
      if ∀ i, m i ≤ N i then fockOccupationBasis n m else 0 := by
  rw [multiSiteCutoffProj_def, fockDiagOp_apply_basis]; split_ifs <;> simp

@[simp] theorem bargmannIsometry_multiSiteCutoffProj (n : ℕ) (N : Fin n → ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) (m : Fin n → ℕ) :
    bargmannIsometry n (multiSiteCutoffProj n N Ψ) m =
      if ∀ i, m i ≤ N i then bargmannIsometry n Ψ m else 0 :=
  bargmannIsometry_indicatorDiag n (fun m ↦ ∀ i, m i ≤ N i) _ Ψ m

theorem multiSiteCutoffProj_comp_self (n : ℕ) (N : Fin n → ℕ) :
    multiSiteCutoffProj n N ∘L multiSiteCutoffProj n N = multiSiteCutoffProj n N :=
  indicatorDiag_comp_self n (fun m ↦ ∀ i, m i ≤ N i) _

@[simp] theorem multiSiteCutoffProj_adjoint (n : ℕ) (N : Fin n → ℕ) :
    (multiSiteCutoffProj n N).adjoint = multiSiteCutoffProj n N :=
  indicatorDiag_adjoint n (fun m ↦ ∀ i, m i ≤ N i) _

theorem multiSiteCutoffProj_nonneg (n : ℕ) (N : Fin n → ℕ) : 0 ≤ multiSiteCutoffProj n N :=
  indicatorDiag_nonneg n (fun m ↦ ∀ i, m i ≤ N i) _

theorem multiSiteCutoffProj_le_one (n : ℕ) (N : Fin n → ℕ) : multiSiteCutoffProj n N ≤ 1 :=
  indicatorDiag_le_one n (fun m ↦ ∀ i, m i ≤ N i) _

theorem norm_multiSiteCutoffProj_le (n : ℕ) (N : Fin n → ℕ) : ‖multiSiteCutoffProj n N‖ ≤ 1 :=
  norm_indicatorDiag_le_one n (fun m ↦ ∀ i, m i ≤ N i) _

theorem norm_sq_multiSiteCutoffProj_apply (n : ℕ) (N : Fin n → ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) :
    ‖multiSiteCutoffProj n N Ψ‖ ^ 2 = (⟪Ψ, multiSiteCutoffProj n N Ψ⟫_ℂ).re :=
  norm_sq_apply_of_isStarProj (multiSiteCutoffProj_comp_self n N)
    (multiSiteCutoffProj_adjoint n N) Ψ

/-- Complementarity $\Pi_{i,< N} + \Pi_{i,\ge N} = 1$. -/
theorem siteOccLtProj_add_siteOccGeProj (n : ℕ) (i : Fin n) (N : ℕ) :
    siteOccLtProj n i N + siteOccGeProj n i N = 1 := by
  refine clm_ext_fockBasis n fun m ↦ ?_
  rw [add_apply, siteOccLtProj_apply_basis, siteOccGeProj_apply_basis, one_apply_eq_self]
  by_cases h : m i < N
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h]

/-- Complementarity $\Pi_{i,\le N} + \Pi_{i,> N} = 1$. -/
theorem siteOccLeProj_add_siteOccGtProj (n : ℕ) (i : Fin n) (N : ℕ) :
    siteOccLeProj n i N + siteOccGtProj n i N = 1 := by
  refine clm_ext_fockBasis n fun m ↦ ?_
  rw [add_apply, siteOccLeProj_apply_basis, siteOccGtProj_apply_basis, one_apply_eq_self]
  by_cases h : m i ≤ N
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]

/-- Shift identity $\Pi_{i,> N} = \Pi_{i,\ge N + 1}$. -/
theorem siteOccGtProj_eq_siteOccGeProj_succ (n : ℕ) (i : Fin n) (N : ℕ) :
    siteOccGtProj n i N = siteOccGeProj n i (N + 1) := by
  refine clm_ext_fockBasis n fun m ↦ ?_
  simp only [siteOccGtProj_apply_basis, siteOccGeProj_apply_basis, Nat.succ_le_iff]

/-- Antitonicity $N_1 \le N_2 \implies \Pi_{i,\ge N_2} \le \Pi_{i,\ge N_1}$. -/
theorem siteOccGeProj_anti (n : ℕ) (i : Fin n) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    siteOccGeProj n i N₂ ≤ siteOccGeProj n i N₁ := by
  rw [← sub_nonneg]
  have hsub : siteOccGeProj n i N₁ - siteOccGeProj n i N₂ =
      fockDiagOp n (fun m ↦ (((if N₁ ≤ m i ∧ m i < N₂ then (1 : ℝ) else 0 : ℝ) : ℂ))) 1
        (fun m ↦ by split_ifs <;> simp) := by
    refine clm_ext_fockBasis n fun m ↦ ?_
    rw [sub_apply, siteOccGeProj_apply_basis, siteOccGeProj_apply_basis, fockDiagOp_apply_basis]
    split_ifs <;> simp_all <;> omega
  rw [hsub]
  exact fockDiagOp_nonneg_of_real n (fun m ↦ if N₁ ≤ m i ∧ m i < N₂ then 1 else 0)
    (fun m ↦ by split_ifs <;> positivity) _ _

/-- Monotonicity $N_1 \le N_2 \implies \Pi_{i,\le N_1} \le \Pi_{i,\le N_2}$. -/
theorem siteOccLeProj_mono (n : ℕ) (i : Fin n) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    siteOccLeProj n i N₁ ≤ siteOccLeProj n i N₂ := by
  have h1 : siteOccLeProj n i N₁ = 1 - siteOccGtProj n i N₁ :=
    eq_sub_of_add_eq (siteOccLeProj_add_siteOccGtProj n i N₁)
  have h2 : siteOccLeProj n i N₂ = 1 - siteOccGtProj n i N₂ :=
    eq_sub_of_add_eq (siteOccLeProj_add_siteOccGtProj n i N₂)
  rw [h1, h2, sub_le_sub_iff_left, siteOccGtProj_eq_siteOccGeProj_succ,
    siteOccGtProj_eq_siteOccGeProj_succ]
  exact siteOccGeProj_anti n i (Nat.succ_le_succ hN)

/-- Commutativity of single-site exact occupation projections. -/
theorem siteOccProj_comm (n : ℕ) (i j : Fin n) (k₁ k₂ : ℕ) :
    siteOccProj n i k₁ ∘L siteOccProj n j k₂ = siteOccProj n j k₂ ∘L siteOccProj n i k₁ :=
  fockDiagOp_comm n _ _ 1 1 _ _

/-- Commutativity of single-site lower-cutoff projections. -/
theorem siteOccGeProj_comm (n : ℕ) (i j : Fin n) (N₁ N₂ : ℕ) :
    siteOccGeProj n i N₁ ∘L siteOccGeProj n j N₂ =
      siteOccGeProj n j N₂ ∘L siteOccGeProj n i N₁ :=
  fockDiagOp_comm n _ _ 1 1 _ _

/-- Commutativity of single-site upper-cutoff projections. -/
theorem siteOccLeProj_comm (n : ℕ) (i j : Fin n) (N₁ N₂ : ℕ) :
    siteOccLeProj n i N₁ ∘L siteOccLeProj n j N₂ =
      siteOccLeProj n j N₂ ∘L siteOccLeProj n i N₁ :=
  fockDiagOp_comm n _ _ 1 1 _ _

/-- Commutativity of subset upper-cutoff projections. -/
theorem subsetOccLeProj_comm (n : ℕ) (X Y : Finset (Fin n)) (N₁ N₂ : ℕ) :
    subsetOccLeProj n X N₁ ∘L subsetOccLeProj n Y N₂ =
      subsetOccLeProj n Y N₂ ∘L subsetOccLeProj n X N₁ :=
  fockDiagOp_comm n _ _ 1 1 _ _

/-- Commutativity of multi-site cutoff projections. -/
theorem multiSiteCutoffProj_comm (n : ℕ) (N₁ N₂ : Fin n → ℕ) :
    multiSiteCutoffProj n N₁ ∘L multiSiteCutoffProj n N₂ =
      multiSiteCutoffProj n N₂ ∘L multiSiteCutoffProj n N₁ :=
  fockDiagOp_comm n _ _ 1 1 _ _

/-- Monotonicity of multi-site cutoff projections. -/
theorem multiSiteCutoffProj_mono (n : ℕ) {N₁ N₂ : Fin n → ℕ} (hN : ∀ i, N₁ i ≤ N₂ i) :
    multiSiteCutoffProj n N₁ ≤ multiSiteCutoffProj n N₂ := by
  rw [← sub_nonneg]
  have hsub : multiSiteCutoffProj n N₂ - multiSiteCutoffProj n N₁ =
      fockDiagOp n (fun m ↦ (((if (∀ i, m i ≤ N₂ i) ∧ ¬ (∀ i, m i ≤ N₁ i)
        then (1 : ℝ) else 0 : ℝ) : ℂ))) 1 (fun m ↦ by split_ifs <;> simp) := by
    refine clm_ext_fockBasis n fun m ↦ ?_
    rw [sub_apply, multiSiteCutoffProj_apply_basis, multiSiteCutoffProj_apply_basis,
      fockDiagOp_apply_basis]
    by_cases h2 : ∀ i, m i ≤ N₂ i <;> by_cases h1 : ∀ i, m i ≤ N₁ i
    · simp [h2, h1]
    · simp [h2, h1]
    · exact absurd (fun i ↦ (h1 i).trans (hN i)) h2
    · simp [h2, h1]
  rw [hsub]
  exact fockDiagOp_nonneg_of_real n
    (fun m ↦ if (∀ i, m i ≤ N₂ i) ∧ ¬ (∀ i, m i ≤ N₁ i) then 1 else 0)
    (fun m ↦ by split_ifs <;> positivity) _ _

/-- Range of `siteOccProj n i k` lies in `(siteNumberOp n i).domain`. -/
theorem siteOccProj_mem_siteNumberOp_domain (n : ℕ) (i : Fin n) (k : ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) :
    siteOccProj n i k Ψ ∈ (siteNumberOp n i).domain := by
  rw [mem_siteNumberOp_domain_iff]
  have hs : Summable (fun m : Fin n → ℕ ↦ (k : ℝ) ^ 2 * ‖bargmannIsometry n Ψ m‖ ^ 2) :=
    ((lp.memℓp (bargmannIsometry n Ψ)).summable
      (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).congr
      (fun m ↦ by simp) |>.mul_left ((k : ℝ) ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hs
  rw [bargmannIsometry_siteOccProj]
  split_ifs with hm
  · rw [hm]
  · simp [mul_nonneg]

/-- Eigenvalue equation `N_i \Pi_{i,k} \Psi = k \Pi_{i,k} \Psi` for every `Ψ`. -/
theorem siteNumberOp_siteOccProj (n : ℕ) (i : Fin n) (k : ℕ)
    (Ψ : SymFock (EuclideanSpace ℂ (Fin n))) :
    siteNumberOp n i
        ⟨siteOccProj n i k Ψ, siteOccProj_mem_siteNumberOp_domain n i k Ψ⟩ =
      (k : ℂ) • siteOccProj n i k Ψ := by
  apply (bargmannIsometry n).injective
  refine lp.ext (funext fun m ↦ ?_)
  rw [bargmannIsometry_siteNumberOp, map_smul, lp.coeFn_smul, Pi.smul_apply,
    bargmannIsometry_siteOccProj, smul_eq_mul]
  split_ifs with hm
  · rw [hm]
  · simp

end OccupationProjections

/-! ### 4. Non-Vacuity and Non-Commutativity Witnesses -/

section Witnesses

/-- Non-commutativity witness on `1` mode:
`b_0 b_0^\dagger \Omega = \Omega \ne 0 = b_0^\dagger b_0 \Omega`. -/
theorem siteAnnihilOp_siteCreateOp_vacuum_ne :
    siteAnnihilOp 1 0
        ⟨siteCreateOp 1 0
            ⟨vacuum, vacuum_mem_numberOpSqrt_domain (H := EuclideanSpace ℂ (Fin 1))⟩,
          siteCreateOp_mem_numberOpSqrt_domain 1 0
            (vacuum_mem_numberOp_domain (H := EuclideanSpace ℂ (Fin 1)))⟩ ≠
      siteCreateOp 1 0
        ⟨siteAnnihilOp 1 0
            ⟨vacuum, vacuum_mem_numberOpSqrt_domain (H := EuclideanSpace ℂ (Fin 1))⟩,
          siteAnnihilOp_mem_numberOpSqrt_domain 1 0
            (vacuum_mem_numberOp_domain (H := EuclideanSpace ℂ (Fin 1)))⟩ := by
  have hccr := siteAnnihilOp_createOp_sub_createOp_annihilOp 1 0 0
    (vacuum_mem_numberOp_domain (H := EuclideanSpace ℂ (Fin 1)))
  simp only [↓reduceIte, one_smul] at hccr
  intro heq
  rw [heq, sub_self] at hccr
  exact vacuum_ne_zero hccr.symm

/-- Distinctness witness for orthogonal site occupation projections on `2` modes:
`\Pi_{0,0} \ne \Pi_{0,1}`. -/
theorem siteOccProj_zero_ne_one : siteOccProj 2 0 0 ≠ siteOccProj 2 0 1 := by
  intro heq
  have h0 := congrArg (fun T : SymFock (EuclideanSpace ℂ (Fin 2)) →L[ℂ] _ ↦
    T (fockOccupationBasis 2 0)) heq
  simp only [siteOccProj_apply_basis, Pi.zero_apply, ↓reduceIte, zero_ne_one] at h0
  have hn := (fockOccupationBasis 2).orthonormal.norm_eq_one 0
  rw [h0, norm_zero] at hn
  exact one_ne_zero hn.symm

/-- Positive single-boson excitation witness on `2` modes:
`N_0 |1, 0⟩ = |1, 0⟩` while `N_1 |1, 0⟩ = 0`. -/
theorem siteNumberOp_singleExcitation_witness :
    let m : Fin 2 → ℕ := fun j ↦ if j = 0 then 1 else 0
    let ψ := fockOccupationBasis 2 m
    ψ ≠ 0 ∧
      siteNumberOp 2 0 ⟨ψ, fockOccupationBasis_mem_siteNumberOp_domain 2 0 m⟩ = ψ ∧
      siteNumberOp 2 1 ⟨ψ, fockOccupationBasis_mem_siteNumberOp_domain 2 1 m⟩ = 0 := by
  intro m ψ
  refine ⟨fun h0 ↦ ?_, ?_, ?_⟩
  · have hn := (fockOccupationBasis 2).orthonormal.norm_eq_one m
    change ‖ψ‖ = 1 at hn
    rw [h0, norm_zero] at hn
    exact one_ne_zero hn.symm
  · rw [siteNumberOp_fockOccupationBasis]
    simp [m, ψ]
  · rw [siteNumberOp_fockOccupationBasis]
    simp [m]

end Witnesses

end SymmetricFock

end
