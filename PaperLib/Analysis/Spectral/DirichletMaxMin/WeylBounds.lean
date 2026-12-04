/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.BoxSineBasis
public import PaperLib.Analysis.Spectral.DirichletMaxMin.Basic

/-!
# Spectral Energy Expansion, Courant–Fischer Enumeration, and Weyl Bounds on `W^{1,2}_0(Ω)`

This module connects any `L²(Ω)`-orthonormal weak Dirichlet Laplacian eigenbasis on an open domain
`Ω ⊆ ℝ^d` to the `W^{1,2}_0(Ω)` Hilbert graph structure and the Courant–Fischer variational
max-min eigenvalues `λ_n(Ω)`, and establishes explicit positive two-sided Weyl polynomial bounds
`c₁ j^{2/d} ≤ λ_j(Ω) ≤ c₂ j^{2/d}` on arbitrary nonempty bounded open domains `Ω ⊆ ℝ^d` (`d ≥ 1`).

## Main declarations

* `TauCeti.PDE.dirichletBilin_eq_mul_dirichletL2Inner_of_eigenbasis`,
  `TauCeti.PDE.dirichletL2Inner_of_eigenbasis`, `TauCeti.PDE.dirichletL2NormSq_of_eigenbasis`,
  `TauCeti.PDE.dirichletEnergy_of_eigenbasis`,
  `TauCeti.PDE.dirichletBilin_eq_zero_of_ne_of_eigenbasis`: `L²` orthonormality and Dirichlet
  form orthogonality of weak Dirichlet eigenbases.
* `TauCeti.PDE.orthonormal_rescaled_eigenbasis`,
  `TauCeti.PDE.orthogonal_span_rescaled_eigenbasis_eq_bot`,
  `TauCeti.PDE.w1p0EigenHilbertBasis`, `TauCeti.PDE.w1p0EigenHilbertBasis_apply`,
  `TauCeti.PDE.w1p0EigenHilbertBasis_repr_apply`, `TauCeti.PDE.dense_span_range_of_eigenbasis`,
  `TauCeti.PDE.hasSum_dirichletEnergy_of_eigenbasis`: the rescaled `HilbertBasis`
  `k ↦ (1 + κ_k)^{-1/2} u_k` of `W^{1,2}_0(Ω)`, density of `span {u_k}` in `W^{1,2}_0(Ω)`, and
  the Dirichlet energy Parseval expansion `∑_k κ_k ⟨e_k, v⟩² = ‖∇v‖²_{L²(Ω)}`.
* `TauCeti.PDE.dirichletVariationalEigenvalue_succ_eq_of_eigenbasis`: Courant–Fischer variational
  identification `λ_{k+1}(Ω) = κ_k` for every nondecreasing weak Dirichlet eigenbasis.
* `TauCeti.PDE.exists_openBox_variationalEigenvalue_eq`,
  `TauCeti.PDE.exists_weyl_bounds_dirichletVariationalEigenvalue_openBox`: variational enumeration
  and two-sided polynomial Weyl bounds on open coordinate boxes `∏_i (a_i, b_i)`.
* `TauCeti.PDE.exists_weyl_bounds_dirichletVariationalEigenvalue`,
  `TauCeti.PDE.exists_dirichletEigenbasis_laplacian_with_weyl_bounds`: two-sided polynomial Weyl
  bounds `c₁ j^{2/d} ≤ λ_j(Ω) ≤ c₂ j^{2/d}` and the complete Dirichlet Laplacian spectral
  package on any nonempty bounded open domain `Ω ⊆ ℝ^d` (`d ≥ 1`).
* `TauCeti.PDE.dirichletVariationalEigenvalue_intervalDomain`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_intervalDomain_zero_one_eq`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_fin_zero`,
  `TauCeti.PDE.not_exists_pos_weyl_lower_bound_fin_zero`: exact all-index benchmark on `(a, b)`
  and `(0, 1)` and zero-dimensional hypothesis-sharpness witness for `[NeZero d]`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Dirichlet Eigenbasis Orthogonality, `W^{1,2}_0` Hilbert Basis, and Energy Parseval -/

section EigenbasisOrthogonality

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}

/-- Weak Dirichlet Laplacian eigenfunctions satisfy
`dirichletBilin (u k) v = kappa k * dirichletL2Inner (u k) v` for every `v ∈ W^{1,2}_0(Ω)`. -/
theorem dirichletBilin_eq_mul_dirichletL2Inner_of_eigenbasis
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (k : ℕ) (v : W1p0 volume Omega 2) :
    dirichletBilin (u k) v = kappa k * dirichletL2Inner (u k) v := by
  rw [dirichletBilin_eq_energyFormH1, heig k v, dirichletL2Inner_def]

/-- `L²(Ω)` orthonormality of a sequence `u : ℕ → W^{1,2}_0(Ω)` whose values form a
`HilbertBasis` of `L²(Ω)`. -/
theorem dirichletL2Inner_of_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {u : ℕ → W1p0 volume Omega 2}
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k) (j k : ℕ) :
    dirichletL2Inner (u j) (u k) = if j = k then 1 else 0 := by
  rw [dirichletL2Inner_def, hval j, hval k]
  exact orthonormal_iff_ite.1 basis.orthonormal j k

/-- Each mode `u k` of an `L²(Ω)`-orthonormal eigenbasis has unit squared `L²(Ω)` norm. -/
theorem dirichletL2NormSq_of_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {u : ℕ → W1p0 volume Omega 2}
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k) (k : ℕ) :
    dirichletL2NormSq (u k) = 1 := by
  rw [← dirichletL2Inner_self, dirichletL2Inner_of_eigenbasis hval, ite_eq_left rfl]

/-- Each mode `u k` of an `L²(Ω)`-orthonormal Dirichlet eigenbasis has Dirichlet energy
`kappa k`. -/
theorem dirichletEnergy_of_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (k : ℕ) :
    dirichletEnergy (u k) = kappa k := by
  rw [← dirichletBilin_self, dirichletBilin_eq_mul_dirichletL2Inner_of_eigenbasis heig,
    dirichletL2Inner_self, dirichletL2NormSq_of_eigenbasis hval, mul_one]

/-- Distinct modes of an `L²(Ω)`-orthonormal Dirichlet eigenbasis are orthogonal in the Dirichlet
bilinear form. -/
theorem dirichletBilin_eq_zero_of_ne_of_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    {j k : ℕ} (hjk : j ≠ k) :
    dirichletBilin (u j) (u k) = 0 := by
  rw [dirichletBilin_eq_mul_dirichletL2Inner_of_eigenbasis heig,
    dirichletL2Inner_of_eigenbasis hval, ite_eq_right hjk, mul_zero]

private theorem norm_add_energy_of_jet_add (x y z : W1p0 volume Omega 2)
    (hz : (z : Sobolev1JetLp volume Omega 2) =
      (x : Sobolev1JetLp volume Omega 2) + (y : Sobolev1JetLp volume Omega 2)) :
    dirichletL2NormSq z + dirichletEnergy z =
      (dirichletL2NormSq x + dirichletEnergy x) +
      (dirichletL2NormSq y + dirichletEnergy y) +
      2 * (dirichletL2Inner x y + dirichletBilin x y) := by
  have hxy : z = x + y := Subtype.ext (Subtype.ext hz)
  subst hxy
  have hL2 : dirichletL2NormSq (x + y) =
      dirichletL2NormSq x + 2 * dirichletL2Inner x y + dirichletL2NormSq y := by
    rw [← dirichletL2Inner_self, dirichletL2Inner_add_left, dirichletL2Inner_add_right,
      dirichletL2Inner_add_right, dirichletL2Inner_comm y x, dirichletL2Inner_self,
      dirichletL2Inner_self]
    ring
  have hEn : dirichletEnergy (x + y) =
      dirichletEnergy x + 2 * dirichletBilin x y + dirichletEnergy y := by
    rw [← dirichletBilin_self, dirichletBilin_add_left, dirichletBilin_add_right,
      dirichletBilin_add_right, dirichletBilin_comm y x, dirichletBilin_self,
      dirichletBilin_self]
    ring
  linarith

end EigenbasisOrthogonality

section W1p0HilbertBasis

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private theorem norm_sq_w1p0_eq (u : W1p0 volume Omega 2) :
    ‖u‖ ^ 2 = dirichletL2NormSq u + dirichletEnergy u := by
  rw [← Submodule.norm_coe, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← dirichletL2NormSq_def, ← dirichletEnergy_def]

private theorem inner_w1p0_eq (u v : W1p0 volume Omega 2) :
    ⟪u, v⟫_ℝ = dirichletL2Inner u v + dirichletBilin u v := by
  have hnorm := norm_add_sq_real u v
  rw [norm_sq_w1p0_eq (u + v), norm_sq_w1p0_eq u, norm_sq_w1p0_eq v] at hnorm
  have hadd := norm_add_energy_of_jet_add u v (u + v) rfl
  linarith

private theorem inner_w1p0_eigenbasis_left
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (k : ℕ) (v : W1p0 volume Omega 2) :
    ⟪u k, v⟫_ℝ = (1 + kappa k) * basis.repr (W1p.value (v : W1p volume Omega 2)) k := by
  rw [inner_w1p0_eq, dirichletBilin_eq_mul_dirichletL2Inner_of_eigenbasis heig,
    dirichletL2Inner_def, hval k, ← basis.repr_apply_apply]
  ring

/-- The rescaled eigenfunctions `k ↦ (1 + kappa k)^{-1/2} • u k` are orthonormal in
`W^{1,2}_0(Ω)` with respect to its Sobolev graph inner product. -/
theorem orthonormal_rescaled_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hpos : ∀ k, 0 < kappa k)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    Orthonormal ℝ (fun k : ℕ ↦ (1 / Real.sqrt (1 + kappa k)) • u k) := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [real_inner_smul_left, real_inner_smul_right, inner_w1p0_eigenbasis_left hval heig,
    basis.repr_apply_apply, hval k, orthonormal_iff_ite.1 basis.orthonormal j k]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, mul_one]
    have h1 : 0 < 1 + kappa j := by linarith [hpos j]
    have hsq : Real.sqrt (1 + kappa j) * Real.sqrt (1 + kappa j) = 1 + kappa j :=
      Real.mul_self_sqrt h1.le
    calc 1 / Real.sqrt (1 + kappa j) * (1 / Real.sqrt (1 + kappa j) * (1 + kappa j))
        = (1 + kappa j) / (Real.sqrt (1 + kappa j) * Real.sqrt (1 + kappa j)) := by ring
      _ = 1 := by rw [hsq, div_self h1.ne']
  · rw [ite_eq_right hjk, mul_zero, mul_zero, mul_zero]

/-- The orthogonal complement of `span {(1 + kappa k)^{-1/2} • u k}` in `W^{1,2}_0(Ω)` is
trivial. -/
theorem orthogonal_span_rescaled_eigenbasis_eq_bot
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hpos : ∀ k, 0 < kappa k)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    (Submodule.span ℝ (Set.range (fun k : ℕ ↦ (1 / Real.sqrt (1 + kappa k)) • u k)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hval0 : W1p.value (v : W1p volume Omega 2) = 0 := by
    apply basis.repr.injective
    rw [map_zero]
    ext k
    rw [lp.coeFn_zero, Pi.zero_apply]
    have hin := (Submodule.mem_orthogonal _ _).1 hv _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [real_inner_smul_left, inner_w1p0_eigenbasis_left hval heig] at hin
    have h1 : 0 < 1 + kappa k := by linarith [hpos k]
    have hfac : 0 < 1 / Real.sqrt (1 + kappa k) := div_pos one_pos (Real.sqrt_pos.2 h1)
    exact (mul_eq_zero.1 ((mul_eq_zero.1 hin).resolve_left hfac.ne')).resolve_left h1.ne'
  refine Subtype.ext (W1p.ext_value ?_)
  rw [hval0, Submodule.coe_zero, ← W1p.valueL_apply, map_zero]

/-- **Hilbert basis of `W^{1,2}_0(Ω)` induced by an `L²(Ω)`-orthonormal Dirichlet eigenbasis.**
Rescaling `u k` by `(1 + kappa k)^{-1/2}` produces a `HilbertBasis` of `W^{1,2}_0(Ω)` for its
Sobolev graph inner product `⟪v, w⟫_{L²(Ω)} + ⟪∇v, ∇w⟫_{L²(Ω)}`. -/
def w1p0EigenHilbertBasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hpos : ∀ k, 0 < kappa k)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    HilbertBasis ℕ ℝ (W1p0 volume Omega 2) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_rescaled_eigenbasis hpos hval heig)
    (orthogonal_span_rescaled_eigenbasis_eq_bot hpos hval heig)

theorem w1p0EigenHilbertBasis_def
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hpos : ∀ k, 0 < kappa k)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    w1p0EigenHilbertBasis hpos hval heig =
      HilbertBasis.mkOfOrthogonalEqBot
        (orthonormal_rescaled_eigenbasis hpos hval heig)
        (orthogonal_span_rescaled_eigenbasis_eq_bot hpos hval heig) := by rfl

@[simp, grind =]
theorem w1p0EigenHilbertBasis_apply
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hpos : ∀ k, 0 < kappa k)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (k : ℕ) :
    w1p0EigenHilbertBasis hpos hval heig k = (1 / Real.sqrt (1 + kappa k)) • u k :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) k

@[simp, grind =]
theorem w1p0EigenHilbertBasis_repr_apply
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hpos : ∀ k, 0 < kappa k)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (v : W1p0 volume Omega 2) (k : ℕ) :
    (w1p0EigenHilbertBasis hpos hval heig).repr v k =
      Real.sqrt (1 + kappa k) * basis.repr (W1p.value (v : W1p volume Omega 2)) k := by
  rw [HilbertBasis.repr_apply_apply, w1p0EigenHilbertBasis_apply, real_inner_smul_left,
    inner_w1p0_eigenbasis_left hval heig, ← mul_assoc]
  have h1 : 0 < 1 + kappa k := by linarith [hpos k]
  have hsqrt_ne : Real.sqrt (1 + kappa k) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  have hscalar : 1 / Real.sqrt (1 + kappa k) * (1 + kappa k) = Real.sqrt (1 + kappa k) := by
    calc 1 / Real.sqrt (1 + kappa k) * (1 + kappa k)
        = (Real.sqrt (1 + kappa k) * Real.sqrt (1 + kappa k)) / Real.sqrt (1 + kappa k) := by
          rw [Real.mul_self_sqrt h1.le, one_div_mul_eq_div]
      _ = Real.sqrt (1 + kappa k) := mul_div_cancel_right₀ _ hsqrt_ne
  rw [hscalar]

/-- **Dirichlet energy Parseval identity.** Along any `L²(Ω)`-orthonormal weak Dirichlet Laplacian
eigenbasis `(u_k)` with positive eigenvalues `(κ_k)`, every `v ∈ W^{1,2}_0(Ω)` satisfies
`∑_k κ_k ⟨e_k, v⟩_{L²(Ω)}² = dirichletEnergy v`. -/
theorem hasSum_dirichletEnergy_of_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hpos : ∀ k, 0 < kappa k)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (v : W1p0 volume Omega 2) :
    HasSum (fun k ↦ kappa k * (basis.repr (W1p.value (v : W1p volume Omega 2)) k) ^ 2)
      (dirichletEnergy v) := by
  let B := w1p0EigenHilbertBasis hpos hval heig
  have hH1 : HasSum
      (fun k ↦ (1 + kappa k) * (basis.repr (W1p.value (v : W1p volume Omega 2)) k) ^ 2)
      (dirichletL2NormSq v + dirichletEnergy v) := by
    have hterm (k : ℕ) :
        ⟪v, B k⟫_ℝ * ⟪B k, v⟫_ℝ =
          (1 + kappa k) * (basis.repr (W1p.value (v : W1p volume Omega 2)) k) ^ 2 := by
      have h1 : 0 ≤ 1 + kappa k := by linarith [hpos k]
      rw [real_inner_comm (B k) v, ← B.repr_apply_apply, ← sq,
        w1p0EigenHilbertBasis_repr_apply, mul_pow, Real.sq_sqrt h1]
    have hlim : ⟪v, v⟫_ℝ = dirichletL2NormSq v + dirichletEnergy v := by
      rw [real_inner_self_eq_norm_sq, norm_sq_w1p0_eq]
    simpa only [hterm, hlim] using B.hasSum_inner_mul_inner v v
  have hL2 : HasSum
      (fun k ↦ (basis.repr (W1p.value (v : W1p volume Omega 2)) k) ^ 2)
      (dirichletL2NormSq v) := by
    let fv := W1p.value (v : W1p volume Omega 2)
    have hterm (k : ℕ) : ⟪fv, basis k⟫_ℝ * ⟪basis k, fv⟫_ℝ = (basis.repr fv k) ^ 2 := by
      rw [real_inner_comm (basis k) fv, ← basis.repr_apply_apply, sq]
    have hlim : ⟪fv, fv⟫_ℝ = dirichletL2NormSq v := by
      rw [real_inner_self_eq_norm_sq, dirichletL2NormSq_def]
    simpa only [hterm, hlim] using basis.hasSum_inner_mul_inner fv fv
  convert hH1.sub hL2 using 1
  · ext k; ring
  · ring

/-- **Density of the algebraic span of a Dirichlet eigenbasis in `W^{1,2}_0(Ω)`.** -/
theorem dense_span_range_of_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hpos : ∀ k, 0 < kappa k)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    Dense (Submodule.span ℝ (Set.range u) : Set (W1p0 volume Omega 2)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v hv
  have hval0 : W1p.value (v : W1p volume Omega 2) = 0 := by
    apply basis.repr.injective
    rw [map_zero]
    ext k
    rw [lp.coeFn_zero, Pi.zero_apply]
    have hin := (Submodule.mem_orthogonal _ _).1 hv _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [inner_w1p0_eigenbasis_left hval heig] at hin
    have h1 : 0 < 1 + kappa k := by linarith [hpos k]
    exact (mul_eq_zero.1 hin).resolve_left h1.ne'
  refine Subtype.ext (W1p.ext_value ?_)
  rw [hval0, Submodule.coe_zero, ← W1p.valueL_apply, map_zero]

end W1p0HilbertBasis

section VariationalIdentification

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}

private theorem norm_sq_map_sum_smul {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (T : V →ₗ[ℝ] H) (Φ : Fin N → V) (c : Fin N → ℝ) :
    ‖T (∑ j, c j • Φ j)‖ ^ 2 = ∑ j, ∑ k, c j * c k * ⟪T (Φ j), T (Φ k)⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, real_inner_smul_left, inner_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, real_inner_smul_right]; ring

private theorem dirichletL2NormSq_sum_smul_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {u : ℕ → W1p0 volume Omega 2}
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    {N : ℕ} (c : Fin N → ℝ) :
    dirichletL2NormSq (∑ i : Fin N, c i • u i.1) = ∑ i : Fin N, (c i) ^ 2 := by
  have hsum : dirichletL2NormSq (∑ i : Fin N, c i • u i.1) =
      ∑ i : Fin N, ∑ j : Fin N, c i * c j * dirichletL2Inner (u i.1) (u j.1) := by
    simpa only [ContinuousLinearMap.coe_coe, W1p0.valueL_apply, ← dirichletL2NormSq_def,
      ← dirichletL2Inner_def] using
      norm_sq_map_sum_smul (W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)).toLinearMap
        (fun i : Fin N ↦ u i.1) c
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim),
    dirichletL2Inner_of_eigenbasis hval, ite_eq_left rfl]
  · ring
  · rw [dirichletL2Inner_of_eigenbasis hval, ite_eq_right (Fin.val_ne_of_ne hji.symm), mul_zero]

private theorem dirichletEnergy_sum_smul_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    {N : ℕ} (c : Fin N → ℝ) :
    dirichletEnergy (∑ i : Fin N, c i • u i.1) = ∑ i : Fin N, (c i) ^ 2 * kappa i.1 := by
  have hsum : dirichletEnergy (∑ i : Fin N, c i • u i.1) =
      ∑ i : Fin N, ∑ j : Fin N, c i * c j * dirichletBilin (u i.1) (u j.1) := by
    simpa only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
      Submodule.coe_subtype, W1p.gradientL_apply, ← dirichletEnergy_def,
      ← dirichletBilin_def] using
      norm_sq_map_sum_smul
        ((W1p.gradientL (mu := volume) (Omega := Omega) (p := 2)).toLinearMap.comp
          (w1p0Submodule volume Omega 2).toSubmodule.subtype)
        (fun i : Fin N ↦ u i.1) c
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim),
    dirichletBilin_self, dirichletEnergy_of_eigenbasis hval heig]
  · ring
  · rw [dirichletBilin_eq_zero_of_ne_of_eigenbasis hval heig (Fin.val_ne_of_ne hji.symm), mul_zero]

private theorem exists_nonzero_mem_inter_ker_abstract {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : Submodule ℝ V} [FiniteDimensional ℝ L] {m : ℕ} (hm : m < Module.finrank ℝ L)
    (F : V →ₗ[ℝ] (Fin m → ℝ)) :
    ∃ w ∈ L, w ≠ 0 ∧ w ∈ LinearMap.ker F := by
  let G : L →ₗ[ℝ] (Fin m → ℝ) := F.comp L.subtype
  have hrk := LinearMap.finrank_range_add_finrank_ker G
  have hrg : Module.finrank ℝ (LinearMap.range G) ≤ m :=
    (Submodule.finrank_le _).trans_eq (by simp)
  have : Nontrivial (LinearMap.ker G) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨⟨w, hwL⟩, hwG⟩, hwne⟩ := exists_ne (0 : LinearMap.ker G)
  exact ⟨w, hwL, fun h ↦ hwne (Subtype.ext (Subtype.ext h)),
    by simpa [G, LinearMap.mem_ker] using hwG⟩

private theorem eq_sSup_of_forall_le_of_mem_ge {S : Set ℝ} {c m₀ : ℝ}
    (hupper : ∀ m ∈ S, m ≤ c) (hm₀ : m₀ ∈ S) (hlower : c ≤ m₀) :
    sSup S = c :=
  le_antisymm (csSup_le ⟨m₀, hm₀⟩ hupper) (hlower.trans (le_csSup ⟨c, hupper⟩ hm₀))

/-- **Courant–Fischer variational identification.** Along any `L²(Ω)`-orthonormal weak Dirichlet
Laplacian eigenbasis `(u_k)` with positive nondecreasing eigenvalues `κ_0 ≤ κ_1 ≤ ⋯`, the
`(k + 1)`-st variational max-min Dirichlet eigenvalue equals `κ_k` for every `k : ℕ`. -/
theorem dirichletVariationalEigenvalue_succ_eq_of_eigenbasis
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {kappa : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hpos : ∀ k, 0 < kappa k) (hmono : Monotone kappa)
    (hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (k : ℕ) :
    dirichletVariationalEigenvalue Omega (k + 1) = kappa k := by
  let Φ : Fin (k + 1) → W1p0 volume Omega 2 := fun i ↦ u i.1
  let L : Submodule ℝ (W1p0 volume Omega 2) := Submodule.span ℝ (Set.range Φ)
  have : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ (Set.finite_range Φ)
  have hli : LinearIndependent ℝ Φ :=
    linearIndependent_of_almostOrthonormalL2 (ε₀ := 0) le_rfl (by simp) fun i j ↦ by
      rw [dirichletL2Inner_of_eigenbasis hval]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
        simp [hij, hne]
  have hrank : Module.finrank ℝ L = k + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hRayL : ∀ w ∈ L, w ≠ 0 → dirichletRayleighQuotient w ≤ kappa k := by
    intro w hwL hw0
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hwL
    rw [dirichletRayleighQuotient_def, div_le_iff₀ (dirichletL2NormSq_pos_iff.2 hw0),
      dirichletEnergy_sum_smul_eigenbasis hval heig c,
      dirichletL2NormSq_sum_smul_eigenbasis hval c, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm (kappa k)]
    exact mul_le_mul_of_nonneg_left (hmono (Nat.lt_succ_iff.1 i.2)) (sq_nonneg _)
  let F : W1p0 volume Omega 2 →ₗ[ℝ] (Fin ((k + 1) - 1) → ℝ) :=
    { toFun := fun w i ↦ dirichletL2Inner (u i.1) w
      map_add' := fun x y ↦ by ext i; exact dirichletL2Inner_add_right (u i.1) x y
      map_smul' := fun r x ↦ by ext i; exact dirichletL2Inner_smul_right r (u i.1) x }
  have huk_ker : u k ∈ LinearMap.ker F := by
    rw [LinearMap.mem_ker]
    ext i
    change dirichletL2Inner (u i.1) (u k) = 0
    rw [dirichletL2Inner_of_eigenbasis hval, ite_eq_right (by omega)]
  have huk_ne0 : u k ≠ 0 :=
    dirichletL2NormSq_pos_iff.1 (by rw [dirichletL2NormSq_of_eigenbasis hval]; exact zero_lt_one)
  have hkerF : (LinearMap.ker F : Set (W1p0 volume Omega 2)).Nontrivial :=
    ⟨u k, huk_ker, 0, (LinearMap.ker F).zero_mem, huk_ne0⟩
  have hker_ge : kappa k ≤ subspaceRayleighInf (LinearMap.ker F) := by
    refine le_subspaceRayleighInf hkerF fun w hwF hw0 ↦ ?_
    rw [dirichletRayleighQuotient_def, le_div_iff₀ (dirichletL2NormSq_pos_iff.2 hw0)]
    have hL2 : HasSum
        (fun m ↦ kappa k * (basis.repr (W1p.value (w : W1p volume Omega 2)) m) ^ 2)
        (kappa k * dirichletL2NormSq w) := by
      refine HasSum.mul_left (kappa k) ?_
      let fw := W1p.value (w : W1p volume Omega 2)
      have hterm (m : ℕ) : ⟪fw, basis m⟫_ℝ * ⟪basis m, fw⟫_ℝ = (basis.repr fw m) ^ 2 := by
        rw [real_inner_comm (basis m) fw, ← basis.repr_apply_apply, sq]
      have hlim : ⟪fw, fw⟫_ℝ = dirichletL2NormSq w := by
        rw [real_inner_self_eq_norm_sq, dirichletL2NormSq_def]
      simpa only [hterm, hlim] using basis.hasSum_inner_mul_inner fw fw
    have hEn := hasSum_dirichletEnergy_of_eigenbasis hpos hval heig w
    refine hasSum_le (fun m ↦ ?_) hL2 hEn
    by_cases hm : m < k
    · have hc0 : basis.repr (W1p.value (w : W1p volume Omega 2)) m = 0 := by
        have hFw := congrFun (LinearMap.mem_ker.1 hwF) ⟨m, by omega⟩
        simpa only [F, LinearMap.coe_mk, AddHom.coe_mk, dirichletL2Inner_def, hval m,
          ← basis.repr_apply_apply, Pi.zero_apply] using hFw
      rw [hc0]; simp
    · exact mul_le_mul_of_nonneg_right (hmono (not_lt.1 hm)) (sq_nonneg _)
  rw [dirichletVariationalEigenvalue_def]
  refine eq_sSup_of_forall_le_of_mem_ge (fun m hm ↦ hm.elim fun F' hF' ↦ hF'.2 ▸ ?_)
    ⟨F, hkerF, rfl⟩ hker_ge
  obtain ⟨w, hwL, hw0, hwF'⟩ := exists_nonzero_mem_inter_ker_abstract
    (L := L) (by omega) F'
  exact (subspaceRayleighInf_le hwF' hw0).trans (hRayL w hwL hw0)

end VariationalIdentification

/-! ### Variational Enumeration and Two-Sided Weyl Bounds on Open Coordinate Boxes -/

section OpenBoxWeyl

/-- **Courant–Fischer enumeration on an open coordinate box.** For `d ≥ 1` and `a_i < b_i`, there
is a bijection `e : ℕ ≃ (Fin d → ℕ)` ordering `openBoxDirichletEigenvalue a b` nondecreasingly
such that `dirichletVariationalEigenvalue (openBox a b) (k + 1) = openBoxDirichletEigenvalue a b
(e k)` for every `k : ℕ`. -/
theorem exists_openBox_variationalEigenvalue_eq {d : ℕ} [NeZero d] {a b : Fin d → ℝ}
    (hab : ∀ i : Fin d, a i < b i) :
    ∃ e : ℕ ≃ (Fin d → ℕ),
      Monotone (openBoxDirichletEigenvalue a b ∘ e) ∧
      ∀ k : ℕ,
        dirichletVariationalEigenvalue (openBox a b) (k + 1) =
          openBoxDirichletEigenvalue a b (e k) := by
  obtain ⟨e, B, hmono, -, hB, -⟩ := exists_openBoxSineHilbertBasis_nat_monotone hab
  choose u hu_val hu_eig using fun k : ℕ ↦ exists_w1p0_openBoxSineHilbertBasis hab (e k)
  refine ⟨e, hmono, ?_⟩
  exact dirichletVariationalEigenvalue_succ_eq_of_eigenbasis (basis := B)
    (kappa := openBoxDirichletEigenvalue a b ∘ e) (u := u)
    (fun k ↦ openBoxDirichletEigenvalue_pos hab (e k)) hmono
    (fun k ↦ (hu_val k).trans (hB k).symm) hu_eig

private theorem card_piFinset_range (d M : ℕ) :
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range M).card = M ^ d := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_range]

/-- **Two-sided polynomial Weyl bounds on an open coordinate box.** For `d ≥ 1` and `a_i < b_i`,
there exist constants `c₁, c₂ > 0` such that
`c₁ * j ^ (2 / d) ≤ dirichletVariationalEigenvalue (openBox a b) j ≤ c₂ * j ^ (2 / d)`
for every `j ≥ 1`. -/
theorem exists_weyl_bounds_dirichletVariationalEigenvalue_openBox {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} (hab : ∀ i : Fin d, a i < b i) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ j : ℕ, 1 ≤ j →
        c₁ * (j : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤
          dirichletVariationalEigenvalue (openBox a b) j ∧
        dirichletVariationalEigenvalue (openBox a b) j ≤
          c₂ * (j : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
  obtain ⟨e, hmono, hvar⟩ := exists_openBox_variationalEigenvalue_eq hab
  let Lmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin d ↦ b i - a i)
  let Lmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d ↦ b i - a i)
  have hLmin_pos : 0 < Lmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ sub_pos.2 (hab i)
  have hLmin_le (i : Fin d) : Lmin ≤ b i - a i :=
    Finset.inf'_le (fun j : Fin d ↦ b j - a j) (Finset.mem_univ i)
  have hle_Lmax (i : Fin d) : b i - a i ≤ Lmax :=
    Finset.le_sup' (fun j : Fin d ↦ b j - a j) (Finset.mem_univ i)
  have hLmax_pos : 0 < Lmax := hLmin_pos.trans_le ((hLmin_le 0).trans (hle_Lmax 0))
  let α : ℝ := (π / Lmax) ^ 2
  let β : ℝ := (π / Lmin) ^ 2
  have hα_pos : 0 < α := sq_pos_of_pos (div_pos Real.pi_pos hLmax_pos)
  have hβ_pos : 0 < β := sq_pos_of_pos (div_pos Real.pi_pos hLmin_pos)
  have hΛ_lower (m : Fin d → ℕ) :
      α * ∑ i : Fin d, ((m i + 1 : ℕ) : ℝ) ^ 2 ≤ openBoxDirichletEigenvalue a b m := by
    rw [openBoxDirichletEigenvalue_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hba : 0 < b i - a i := sub_pos.2 (hab i)
    have hdiv : π / Lmax ≤ π / (b i - a i) :=
      div_le_div_of_nonneg_left Real.pi_pos.le hba (hle_Lmax i)
    calc (π / Lmax) ^ 2 * ((m i + 1 : ℕ) : ℝ) ^ 2
        = ((π / Lmax) * ((m i + 1 : ℕ) : ℝ)) ^ 2 := (mul_pow _ _ 2).symm
      _ ≤ ((π / (b i - a i)) * ((m i + 1 : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)) 2
      _ = (((m i + 1 : ℕ) : ℝ) * π / (b i - a i)) ^ 2 := by ring
  have hΛ_upper (m : Fin d → ℕ) :
      openBoxDirichletEigenvalue a b m ≤ β * ∑ i : Fin d, ((m i + 1 : ℕ) : ℝ) ^ 2 := by
    rw [openBoxDirichletEigenvalue_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hba : 0 < b i - a i := sub_pos.2 (hab i)
    have hdiv : π / (b i - a i) ≤ π / Lmin :=
      div_le_div_of_nonneg_left Real.pi_pos.le hLmin_pos (hLmin_le i)
    calc (((m i + 1 : ℕ) : ℝ) * π / (b i - a i)) ^ 2
        = ((π / (b i - a i)) * ((m i + 1 : ℕ) : ℝ)) ^ 2 := by ring
      _ ≤ ((π / Lmin) * ((m i + 1 : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)) 2
      _ = (π / Lmin) ^ 2 * ((m i + 1 : ℕ) : ℝ) ^ 2 := mul_pow _ _ 2
  refine ⟨α, 4 * (d : ℝ) * β, hα_pos, by positivity, fun j hj ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [hvar k]
  constructor
  · set R : ℝ := openBoxDirichletEigenvalue a b (e k)
    have hR_pos : 0 < R := openBoxDirichletEigenvalue_pos hab (e k)
    let M : ℕ := Nat.floor (Real.sqrt (R / α))
    have hsub : (Finset.range (k + 1)).image e ⊆
        Fintype.piFinset (fun _ : Fin d ↦ Finset.range M) := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      have hn_le : n ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      have hRn : openBoxDirichletEigenvalue a b (e n) ≤ R := hmono hn_le
      have hcoord : α * ((e n i + 1 : ℕ) : ℝ) ^ 2 ≤ R := by
        have hsingle : ((e n i + 1 : ℕ) : ℝ) ^ 2 ≤ ∑ l : Fin d, ((e n l + 1 : ℕ) : ℝ) ^ 2 :=
          Finset.single_le_sum (f := fun l : Fin d ↦ ((e n l + 1 : ℕ) : ℝ) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        exact (mul_le_mul_of_nonneg_left hsingle hα_pos.le).trans ((hΛ_lower (e n)).trans hRn)
      have hsq : ((e n i + 1 : ℕ) : ℝ) ^ 2 ≤ R / α :=
        (le_div_iff₀ hα_pos).2 (by linarith)
      have hle_sqrt : ((e n i + 1 : ℕ) : ℝ) ≤ Real.sqrt (R / α) := Real.le_sqrt_of_sq_le hsq
      exact Nat.lt_of_succ_le (Nat.le_floor hle_sqrt)
    have hcard : k + 1 ≤ M ^ d := by
      have h1 := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ e.injective, Finset.card_range,
        card_piFinset_range] at h1
    have hcast : ((k + 1 : ℕ) : ℝ) ≤ (Real.sqrt (R / α)) ^ d :=
      (Nat.cast_le.2 hcard).trans <| by
        rw [Nat.cast_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg M) (Nat.floor_le (Real.sqrt_nonneg _)) d
    have hrpow : ((k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ R / α := by
      calc ((k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ))
          ≤ ((Real.sqrt (R / α)) ^ d) ^ ((2 : ℝ) / (d : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hcast (by positivity)
        _ = (Real.sqrt (R / α)) ^ ((d : ℝ) * ((2 : ℝ) / (d : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]
        _ = (Real.sqrt (R / α)) ^ (2 : ℝ) := by
            rw [mul_div_cancel₀ _ hd_rpos.ne']
        _ = R / α := by
            rw [Real.rpow_two, Real.sq_sqrt (div_nonneg hR_pos.le hα_pos.le)]
    rw [mul_comm]
    exact (le_div_iff₀ hα_pos).1 hrpow
  · set x : ℝ := ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    have hx_nonneg : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hx_ge_one : 1 ≤ x :=
      Real.one_le_rpow (by exact_mod_cast hj) (by positivity)
    let N : ℕ := Nat.floor x + 1
    have hxd_lt : ((k + 1 : ℕ) : ℝ) < (N : ℝ) ^ d := by
      have hlt : x < (N : ℝ) := by
        dsimp only [N]
        rw [Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one x
      calc ((k + 1 : ℕ) : ℝ)
          = x ^ ((d : ℝ)) := by
            dsimp only [x]
            rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hd_rpos.ne',
              Real.rpow_one]
        _ = x ^ d := Real.rpow_natCast x d
        _ < (N : ℝ) ^ d := pow_lt_pow_left₀ hlt hx_nonneg hd_pos.ne'
    have hk_lt_Nd : k < N ^ d :=
      (Nat.lt_succ_self k).trans ((Nat.cast_lt (α := ℝ)).1 (by rw [Nat.cast_pow]; exact hxd_lt))
    let TN : Finset (Fin d → ℕ) := Fintype.piFinset (fun _ : Fin d ↦ Finset.range N)
    let PN : Finset ℕ := TN.map e.symm.toEmbedding
    have hnot_sub : ¬ PN ⊆ Finset.range k := fun hsub ↦ by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map, card_piFinset_range, Finset.card_range] at hle
      omega
    obtain ⟨n, hnPN, hn_not⟩ := Finset.not_subset.1 hnot_sub
    have hk_le_n : k ≤ n := not_lt.1 (by simpa only [Finset.mem_range] using hn_not)
    obtain ⟨m, hmTN, hmn⟩ := Finset.mem_map.1 hnPN
    have hen_eq : e n = m := by
      rw [← hmn]
      exact e.apply_symm_apply m
    have hen_le (i : Fin d) : ((e n i + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      have hlt : m i < N := Finset.mem_range.1 ((Fintype.mem_piFinset.1 hmTN) i)
      rw [hen_eq]
      exact_mod_cast Nat.succ_le_of_lt hlt
    have hN_le : (N : ℝ) ≤ 2 * x := by
      dsimp only [N]
      rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le hx_nonneg]
    have hN_sq : (N : ℝ) ^ 2 ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
      calc (N : ℝ) ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 2
        _ = 4 * (x ^ (2 : ℝ)) := by rw [mul_pow, ← Real.rpow_two x]; norm_num
        _ = 4 * ((k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
            dsimp only [x]
            rw [← Real.rpow_mul (Nat.cast_nonneg _),
              show (1 : ℝ) / (d : ℝ) * 2 = (2 : ℝ) / (d : ℝ) by ring]
    calc openBoxDirichletEigenvalue a b (e k)
        ≤ openBoxDirichletEigenvalue a b (e n) := hmono hk_le_n
      _ ≤ β * ∑ i : Fin d, ((e n i + 1 : ℕ) : ℝ) ^ 2 := hΛ_upper (e n)
      _ ≤ β * ∑ _ : Fin d, (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (hen_le i) 2)
            hβ_pos.le
      _ = β * ((d : ℝ) * (N : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ β * ((d : ℝ) * (4 * ((k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_sq hd_rpos.le) hβ_pos.le
      _ = 4 * (d : ℝ) * β * ((k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by ring

end OpenBoxWeyl

/-! ### Two-Sided Weyl Bounds and Eigenbasis Package on Bounded Open Domains -/

section DomainWeyl

/-- **Two-sided Weyl polynomial bounds on nonempty bounded open domains.** For `d ≥ 1` and any
nonempty bounded open set `Ω ⊆ ℝ^d`, there exist constants `c₁, c₂ > 0` such that
`c₁ * j ^ (2 / d) ≤ dirichletVariationalEigenvalue Ω j ≤ c₂ * j ^ (2 / d)` for all `j ≥ 1`. -/
theorem exists_weyl_bounds_dirichletVariationalEigenvalue {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega_bdd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ j : ℕ, 1 ≤ j →
        c₁ * (j : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ dirichletVariationalEigenvalue Omega j ∧
        dirichletVariationalEigenvalue Omega j ≤ c₂ * (j : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  obtain ⟨x₀, hx₀⟩ := id hOmega_ne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  let δ : ℝ := ε / (2 * Real.sqrt (d : ℝ))
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos (Real.sqrt_pos.2 hd_pos))
  let a_in : Fin d → ℝ := fun i ↦ x₀ i - δ
  let b_in : Fin d → ℝ := fun i ↦ x₀ i + δ
  have hab_in : ∀ i : Fin d, a_in i < b_in i := fun i ↦ by dsimp only [a_in, b_in]; linarith
  have hbox_in : openBox a_in b_in ≤ Omega := fun x hx ↦ by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
    have hcoord (i : Fin d) : ‖(x - x₀) i‖ ^ 2 ≤ δ ^ 2 := by
      have hxi := (mem_openBox_iff a_in b_in x).1 hx i
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.2 ⟨by dsimp only [a_in] at hxi; linarith [hxi.1],
          by dsimp only [b_in] at hxi; linarith [hxi.2]⟩) 2
    have hsum : Real.sqrt (∑ i : Fin d, ‖(x - x₀) i‖ ^ 2) ≤ Real.sqrt ((d : ℝ) * δ ^ 2) := by
      refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hval : Real.sqrt ((d : ℝ) * δ ^ 2) = ε / 2 := by
      rw [Real.sqrt_mul hd_pos.le, Real.sqrt_sq hδ.le]
      dsimp only [δ]
      have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.2 hd_pos).ne'
      field_simp
    linarith
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hOmega_bdd
  let M : ℝ := max R 0 + 1
  have hM : 0 < M := by positivity
  let a_out : Fin d → ℝ := fun _ ↦ -M
  let b_out : Fin d → ℝ := fun _ ↦ M
  have hab_out : ∀ i : Fin d, a_out i < b_out i := fun _ ↦ by dsimp only [a_out, b_out]; linarith
  have hbox_out : Omega ≤ openBox a_out b_out := fun x hx ↦ by
    rw [mem_openBox_iff]
    intro i
    have hxi : |x i| ≤ R := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans (hR x hx)
    have hlt : |x i| < M := hxi.trans_lt (by dsimp only [M]; linarith [le_max_left R 0])
    exact abs_lt.1 hlt
  obtain ⟨c₁, _, hc₁, -, hbound_out⟩ :=
    exists_weyl_bounds_dirichletVariationalEigenvalue_openBox hab_out
  obtain ⟨_, c₂, -, hc₂, hbound_in⟩ :=
    exists_weyl_bounds_dirichletVariationalEigenvalue_openBox hab_in
  refine ⟨c₁, c₂, hc₁, hc₂, fun j hj ↦ ⟨?_, ?_⟩⟩
  · exact (hbound_out j hj).1.trans
      (dirichletVariationalEigenvalue_anti_domain hbox_out hOmega_ne j)
  · exact (dirichletVariationalEigenvalue_anti_domain hbox_in
      ((nonempty_openBox_iff a_in b_in).2 hab_in) j).trans (hbound_in j hj).2

/-- **Dirichlet Laplacian eigenbasis with Courant–Fischer identification and two-sided Weyl
bounds.** On any nonempty bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`), there exist an `L²(Ω)`
`HilbertBasis` `basis`, a positive nondecreasing sequence `kappa → ∞`, and weak eigenfunctions
`u : ℕ → W^{1,2}_0(Ω)` with dense span in `W^{1,2}_0(Ω)`, Dirichlet energy Parseval expansion,
exact Courant–Fischer equality `λ_{k+1}(Ω) = kappa k`, and two-sided Weyl polynomial bounds
`c₁ (k + 1)^{2/d} ≤ kappa k ≤ c₂ (k + 1)^{2/d}`. -/
theorem exists_dirichletEigenbasis_laplacian_with_weyl_bounds {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega_bdd : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ (basis : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))))
      (kappa : ℕ → ℝ) (u : ℕ → W1p0 volume Omega 2),
      (∀ k, 0 < kappa k) ∧
      Monotone kappa ∧
      Tendsto kappa atTop atTop ∧
      (∀ k, W1p.value (u k : W1p volume Omega 2) = basis k) ∧
      (∀ (k : ℕ) (v : W1p0 volume Omega 2),
        dirichletBilin (u k) v = kappa k * dirichletL2Inner (u k) v) ∧
      Dense (Submodule.span ℝ (Set.range u) : Set (W1p0 volume Omega 2)) ∧
      (∀ v : W1p0 volume Omega 2,
        HasSum (fun k ↦ kappa k * (basis.repr (W1p.value (v : W1p volume Omega 2)) k) ^ 2)
          (dirichletEnergy v)) ∧
      (∀ k : ℕ, dirichletVariationalEigenvalue Omega (k + 1) = kappa k) ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ k : ℕ,
          c₁ * ((k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ kappa k ∧
          kappa k ≤ c₂ * ((k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hweyl⟩ :=
    exists_weyl_bounds_dirichletVariationalEigenvalue hOmega_bdd hOmega_ne
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    refine (exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone
      hOmega_bdd hOmega_ne).elim fun basis h ↦ h.elim fun kappa h ↦ h.elim fun u h ↦ ?_
    have hpos : ∀ k, 0 < kappa k := fun k ↦ h.1.trans_le (h.2.1 (Nat.zero_le k))
    have hmono : Monotone kappa := h.2.1
    have htend : Tendsto kappa atTop atTop := h.2.2.1
    have hval : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k := h.2.2.2.2.1
    have heig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
        energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
          kappa k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ :=
      h.2.2.2.2.2.1
    have hvar : ∀ k : ℕ, dirichletVariationalEigenvalue Omega (k + 1) = kappa k :=
      dirichletVariationalEigenvalue_succ_eq_of_eigenbasis hpos hmono hval heig
    refine ⟨basis, kappa, u, hpos, hmono, htend, hval,
      dirichletBilin_eq_mul_dirichletL2Inner_of_eigenbasis heig,
      dense_span_range_of_eigenbasis hpos hval heig,
      hasSum_dirichletEnergy_of_eigenbasis hpos hval heig, hvar,
      c₁, c₂, hc₁, hc₂, fun k ↦ ?_⟩
    rw [← hvar k]
    exact hweyl (k + 1) (Nat.succ_pos k)

end DomainWeyl

/-! ### Exact 1D Interval Spectrum and Dimension-Zero Sharpness Witness -/

section BenchmarksAndSharpness

private theorem sSup_eq_zero_of_forall_eq_zero {S : Set ℝ} (hS : ∀ m ∈ S, m = 0) :
    sSup S = 0 := by
  rcases S.eq_empty_or_nonempty with h | ⟨m, hm⟩
  · rw [h, Real.sSup_empty]
  · have h0 : (0 : ℝ) ∈ S := hS m hm ▸ hm
    exact le_antisymm (csSup_le ⟨0, h0⟩ fun x hx ↦ (hS x hx).le)
      (le_csSup ⟨0, fun x hx ↦ (hS x hx).le⟩ h0)

/-- **Exact variational Dirichlet spectrum on `(a, b) ⊆ ℝ`.** For `a < b` and every `j ≥ 1`,
`dirichletVariationalEigenvalue (intervalDomain a b) j = (j * π / (b - a)) ^ 2`. -/
theorem dirichletVariationalEigenvalue_intervalDomain {a b : ℝ} (hab : a < b) {j : ℕ}
    (hj : 1 ≤ j) :
    dirichletVariationalEigenvalue (intervalDomain a b) j = ((j : ℝ) * Real.pi / (b - a)) ^ 2 := by
  let a₁ : Fin 1 → ℝ := fun _ ↦ a
  let b₁ : Fin 1 → ℝ := fun _ ↦ b
  have hab₁ : ∀ i : Fin 1, a₁ i < b₁ i := fun _ ↦ hab
  have hdom : intervalDomain a b = openBox a₁ b₁ := by
    ext x
    simp [mem_intervalDomain, a₁, b₁]
  let e₁ : ℕ ≃ (Fin 1 → ℕ) :=
    { toFun := fun k _ ↦ k
      invFun := fun m ↦ m 0
      left_inv := fun _ ↦ rfl
      right_inv := fun m ↦ funext fun i ↦ by fin_cases i; rfl }
  let B₀ := openBoxSineHilbertBasis hab₁
  let B : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (openBox a₁ b₁ : Set (EuclideanSpace ℝ (Fin 1))))) :=
    HilbertBasis.mk (B₀.orthonormal.comp e₁ e₁.injective)
      (by rw [e₁.surjective.range_comp, B₀.dense_span])
  have hB : ∀ k, B k = B₀ (e₁ k) := fun k ↦ by
    simp only [B, HilbertBasis.coe_mk, Function.comp_apply]
  choose u hu_val hu_eig using fun k : ℕ ↦ exists_w1p0_openBoxSineHilbertBasis hab₁ (e₁ k)
  have hkappa_eq (k : ℕ) :
      openBoxDirichletEigenvalue a₁ b₁ (e₁ k) = (((k + 1 : ℕ) : ℝ) * Real.pi / (b - a)) ^ 2 := by
    rw [openBoxDirichletEigenvalue_def, Fin.sum_univ_one]
    rfl
  have hmono : Monotone (openBoxDirichletEigenvalue a₁ b₁ ∘ e₁) := fun m n hmn ↦ by
    simp only [Function.comp_apply, hkappa_eq]
    have hba : 0 < b - a := sub_pos.2 hab
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    refine div_le_div_of_nonneg_right ?_ hba.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hmn 1) Real.pi_pos.le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [hdom, dirichletVariationalEigenvalue_succ_eq_of_eigenbasis (basis := B)
    (kappa := openBoxDirichletEigenvalue a₁ b₁ ∘ e₁) (u := u)
    (fun m ↦ openBoxDirichletEigenvalue_pos hab₁ (e₁ m)) hmono
    (fun m ↦ (hu_val m).trans (hB m).symm) hu_eig k, Function.comp_apply, hkappa_eq]

/-- **Exact variational Dirichlet spectrum on `(0, 1) ⊆ ℝ`.** For every `j ≥ 1`,
`dirichletVariationalEigenvalue (intervalDomain 0 1) j = π ^ 2 * j ^ 2`. -/
theorem dirichletVariationalEigenvalue_intervalDomain_zero_one_eq {j : ℕ} (hj : 1 ≤ j) :
    dirichletVariationalEigenvalue (intervalDomain 0 1) j = Real.pi ^ 2 * (j : ℝ) ^ 2 := by
  rw [dirichletVariationalEigenvalue_intervalDomain zero_lt_one hj, sub_zero, div_one]
  ring

/-- **Zero-dimensional vanishing.** On any open subset `Ω ⊆ ℝ^0`, every variational Dirichlet
eigenvalue vanishes identically. -/
theorem dirichletVariationalEigenvalue_fin_zero
    (Omega : Opens (EuclideanSpace ℝ (Fin 0))) (n : ℕ) :
    dirichletVariationalEigenvalue Omega n = 0 := by
  have hR0 (u : W1p0 volume Omega 2) : dirichletRayleighQuotient u = 0 := by
    have hgrad : W1p.gradient (u : W1p volume Omega 2) = 0 :=
      Lp.ext (Eventually.of_forall fun _ ↦ Subsingleton.elim _ _)
    rw [dirichletRayleighQuotient_def, dirichletEnergy_def, hgrad]
    simp
  rw [dirichletVariationalEigenvalue_def]
  refine sSup_eq_zero_of_forall_eq_zero fun m hm ↦ hm.elim fun F hF ↦ hF.2 ▸ ?_
  obtain ⟨u, huE, hu0⟩ := hF.1.exists_ne 0
  exact le_antisymm ((subspaceRayleighInf_le huE hu0).trans_eq (hR0 u))
    (subspaceRayleighInf_nonneg _)

/-- **Sharpness of `[NeZero d]` in `exists_weyl_bounds_dirichletVariationalEigenvalue`.** In
dimension `d = 0`, the ambient domain `⊤ : Opens (EuclideanSpace ℝ (Fin 0))` is both bounded and
nonempty, yet no positive Weyl lower bound holds. -/
theorem not_exists_pos_weyl_lower_bound_fin_zero :
    IsBounded ((⊤ : Opens (EuclideanSpace ℝ (Fin 0))) : Set (EuclideanSpace ℝ (Fin 0))) ∧
    ((⊤ : Opens (EuclideanSpace ℝ (Fin 0))) : Set (EuclideanSpace ℝ (Fin 0))).Nonempty ∧
    ¬ ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ j : ℕ, 1 ≤ j →
        c₁ * (j : ℝ) ^ ((2 : ℝ) / ((0 : ℕ) : ℝ)) ≤
          dirichletVariationalEigenvalue (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) j := by
  refine ⟨isBounded_iff_forall_norm_le.2 ⟨0, fun x _ ↦ by
      rw [Subsingleton.elim x 0, norm_zero]⟩,
    ⟨0, trivial⟩, fun ⟨c₁, hc₁, hle⟩ ↦ ?_⟩
  have h1 := hle 1 le_rfl
  rw [dirichletVariationalEigenvalue_fin_zero] at h1
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1
  linarith

end BenchmarksAndSharpness

end TauCeti.PDE

end
