/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.BoxSineBasis
public import PaperLib.Analysis.Spectral.DirichletMaxMin.Geometry
public import PaperLib.Analysis.Spectral.HilbertScaleOp

import Mathlib.Analysis.PSeries

/-!
# Weyl-Order Dirichlet Eigenvalue Lower Bounds and Grouped Spectral Powers

This module establishes coercivity and symmetry for general symmetric divergence-form elliptic
operators $-\mathrm{div}(a \nabla u) - c u$ ($c \le 0$) on bounded open sets
$\Omega \subset \mathbb{R}^d$, proves the Weyl-order eigenvalue lower bound
$\kappa_k \ge c_2 (k + 1)^{2/d}$ and inverse-power summability
$\sum_k \kappa_k^{-\theta_1} < \infty$ ($\theta_1 > d/2$) by variational comparison against an
enclosing coordinate cube, groups monotone eigenvalue sequences into strictly increasing
distinct-eigenvalue blocks with finite-rank orthogonal spectral projections, bridges fractional
spectral powers with `HilbertBasis.HilbertScale`, and supplies concrete positivity and
exponent-sharpness witnesses.

## Main declarations

* `TauCeti.PDE.openBox_eq_boxDomain`, `TauCeti.PDE.exists_subset_openBox_of_isBounded`,
  `TauCeti.PDE.memLp_energyIntegrand_neg_mass`, `TauCeti.PDE.energyFormH1_neg_mass_comm`,
  `TauCeti.PDE.mul_dirichletEnergy_le_energyFormH1_neg_mass`,
  `TauCeti.PDE.isCoercive_energyFormH1L0_neg_mass`
* `TauCeti.PDE.dirichletVariationalEigenvalue_le_div`,
  `TauCeti.PDE.dirichletEnergy_eq_tsum_openBox`,
  `TauCeti.PDE.openBoxDirichletEigenvalue_le_dirichletVariationalEigenvalue`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_openBox_eq`,
  `TauCeti.PDE.cube_eigenvalue_counting_bound`, `TauCeti.PDE.cube_eigenvalue_weyl_lower_bound`,
  `TauCeti.PDE.exists_weyl_lower_bound_of_dirichletEigenbasis`,
  `TauCeti.PDE.summable_rpow_neg_of_weyl_lower_bound`,
  `TauCeti.PDE.exists_hilbertBasis_nat_isDirichletEigenvalue_weyl_bound`
* `TauCeti.PDE.eigBlockStart`, `TauCeti.PDE.eigBlockEnd`, `TauCeti.PDE.distinctEigval`,
  `TauCeti.PDE.eigMultiplicity`, `TauCeti.PDE.eigvecBlock`, `TauCeti.PDE.spectralProj`,
  `TauCeti.PDE.spectralProjW1p0`, `TauCeti.PDE.summable_distinctEigval_rpow_neg_of_weyl`,
  `TauCeti.PDE.hasSum_spectralProj`, `TauCeti.PDE.hasSum_norm_sq_spectralProj`,
  `TauCeti.PDE.energyFormH1_spectralProjW1p0`
* `TauCeti.PDE.spectralPower`, `TauCeti.PDE.hasSum_spectralPower`, `TauCeti.PDE.spectralPower_comp`,
  `TauCeti.PDE.spectralProj_spectralPower`, `TauCeti.PDE.spectralPower_spectralProj`,
  `TauCeti.PDE.inner_spectralPower_comm`, `TauCeti.PDE.memHilbertScale_iff_summable_spectralProj`,
  `TauCeti.PDE.hilbertScaleNorm_sq_eq_tsum_spectralProj`,
  `TauCeti.PDE.spectralPower_eq_powerEquiv_val`,
  `TauCeti.PDE.spectralPower_eq_powerEquiv_symm_val`
* `TauCeti.PDE.dirichletWeylBound_openBox_zero_pi_witness`,
  `TauCeti.PDE.eigBlock_repeated_sequence_witness`,
  `TauCeti.PDE.not_summable_openBoxDirichletEigenvalue_inv_finTwo`
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Bornology Filter _root_.MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Matrix Real

/-! ### 1. Coercivity and Symmetry for `-div(a ∇u) - c u` (`c ≤ 0`) -/

section EllipticCoercivity

/-- The open coordinate box `openBox a b` coincides with `boxDomain a b`. -/
theorem openBox_eq_boxDomain {d : ℕ} (a b : Fin d → ℝ) : openBox a b = boxDomain a b :=
  Opens.ext (Set.ext fun x ↦ (mem_openBox_iff a b x).trans mem_boxDomain.symm)

/-- Every bounded open set `Ω ⊆ ℝ^d` lies in a symmetric open cube `(-R, R)^d` (`R > 0`). -/
theorem exists_subset_openBox_of_isBounded {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ R > 0, Omega ≤ openBox (fun _ ↦ -R) (fun _ ↦ R) := by
  obtain ⟨R, hR, hball⟩ := hOmega.subset_ball_lt 0 0
  refine ⟨R, hR, fun x hx ↦ (mem_openBox_iff _ _ x).2 fun i ↦ abs_lt.mp ?_⟩
  have hle : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at hle
  exact hle.trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hball hx)

/-- Essential boundedness of `energyIntegrand (a x) 0 (-c x)` from uniform ellipticity of `a`,
a.e. strong measurability of `a`, and `MemLp c ⊤`. -/
theorem memLp_energyIntegrand_neg_mass {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {σ Λ : ℝ} (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin d))) a σ Λ)
    (ha : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c ⊤ (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun x ↦ energyIntegrand (a x) 0 (-c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) := by
  set μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))
  let γ : ℝ := (eLpNormEssSup c μ).toReal
  have htop : eLpNormEssSup c μ ≠ ⊤ := by
    have hlt := hc.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hc.aestronglyMeasurable] at hlt; exact hlt.ne
  refine memLp_top_of_bound (f := fun x ↦ energyIntegrand (a x) 0 (-c x))
    (aestronglyMeasurable_energyIntegrand ha aestronglyMeasurable_const hc.aestronglyMeasurable.neg)
    (Λ + 0 + γ) ?_
  filter_upwards [ae_restrict_mem (μ := volume) Omega.isOpen.measurableSet,
    ae_le_eLpNormEssSup (f := c) (μ := μ)] with x hx hcx
  have hc_le : ‖-c x‖ ≤ γ := by
    rw [norm_neg, ← toReal_eNorm (c x)]; exact ENNReal.toReal_mono htop hcx
  exact opNorm_energyIntegrand_le_of_bounds h.upper_nonneg (h.upper_bound hx) (by simp) hc_le

/-- Symmetry of `energyFormH1 a 0 (-c)` when `a x` is symmetric on `Ω`. -/
theorem energyFormH1_neg_mass_comm {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_symm : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))), (a x).IsSymm)
    (u v : W1p volume Omega 2) : energyFormH1 a 0 (-c) u v = energyFormH1 a 0 (-c) v u :=
  energyFormH1_comm_of_isSymm_ae ((ae_restrict_mem Omega.isOpen.measurableSet).mono ha_symm) u v

/-- For uniformly elliptic `a` with lower constant `σ` and `c ≤ 0` a.e. on `Ω`,
`energyFormH1 a 0 (-c)` dominates `σ * dirichletEnergy w` on `W^{1,2}_0(Ω)`. -/
theorem mul_dirichletEnergy_le_energyFormH1_neg_mass {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {σ Λ : ℝ} (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin d))) a σ Λ)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 (-c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_nonpos : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))), c x ≤ 0)
    (w : W1p0 volume Omega 2) :
    σ * dirichletEnergy w ≤
      energyFormH1 a 0 (-c) (w : W1p volume Omega 2) (w : W1p volume Omega 2) := by
  set μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))
  have ha_ae : ∀ᵐ x ∂μ, ∀ ξ : EuclideanSpace ℝ (Fin d), σ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ) :=
    (ae_restrict_mem Omega.isOpen.measurableSet).mono fun x hx ξ ↦ by
      simpa [Matrix.toQuadraticForm'_apply] using h.lower_bound hx ξ
  have key := integral_mul_norm_snd_sq_le_energyFormIntegral_zero_drift_self
    (μ := μ) (a := a) (c := -c) (U := jetField (w : W1p volume Omega 2))
    ha_ae (hc_nonpos.mono fun _ hx ↦ neg_nonneg.2 hx)
    ((integrable_norm_jetField_snd_sq (w : W1p volume Omega 2)).const_mul σ)
    (integrable_energyIntegrand_jetField hcoeff (w : W1p volume Omega 2) (w : W1p volume Omega 2))
  rw [integral_const_mul, integral_norm_jetField_snd_sq_eq_norm_gradient_sq,
    ← dirichletEnergy_def] at key
  refine key.trans_eq ?_; rw [energyFormH1_def, energyFormIntegral_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ rfl)

/-- Coercivity of the bundled `W^{1,2}_0(Ω)` energy form of `-div(a ∇u) - c u` (`c ≤ 0`) on a
bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`), via `sharp_slab_poincare_w1p0_energy` on an enclosing cube. -/
theorem isCoercive_energyFormH1L0_neg_mass {d : ℕ} [Nonempty (Fin d)]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ} {σ Λ : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin d))) a σ Λ)
    (hc_nonpos : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))), c x ≤ 0)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 (-c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    IsCoercive (energyFormH1L0 hcoeff) := by
  obtain ⟨R, hR, hsub⟩ := exists_subset_openBox_of_isBounded hOmega
  let i₀ : Fin d := Classical.arbitrary (Fin d)
  let cP : ℝ := (Real.pi / (2 * R)) ^ 2
  have hcP : 0 < cP := by positivity
  have hslab (w : W1p0 volume Omega 2) : cP * dirichletL2NormSq w ≤ dirichletEnergy w := by
    simpa only [cP, show R - (-R) = 2 * R by ring] using
      sharp_slab_poincare_w1p0_energy (i := i₀) (by linarith : -R < R)
        (fun x hx ↦ (mem_openBox_iff _ _ x).1 (hsub hx) i₀) w
  let α : ℝ := σ * cP / (1 + cP)
  have hα : 0 < α := div_pos (mul_pos h.pos hcP) (by positivity)
  refine isCoercive_energyFormH1L0 hcoeff hα fun w ↦ ?_
  have hnorm_sq : ‖w‖ ^ 2 = dirichletL2NormSq w + dirichletEnergy w := by
    rw [← Submodule.norm_coe w, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      dirichletL2NormSq_def, dirichletEnergy_def]
  have hw_grad : cP / (1 + cP) * ‖w‖ ^ 2 ≤ dirichletEnergy w := by
    rw [hnorm_sq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith [hslab w]
  calc α * ‖w‖ ^ 2 = σ * (cP / (1 + cP) * ‖w‖ ^ 2) := by dsimp [α]; ring
    _ ≤ σ * dirichletEnergy w := mul_le_mul_of_nonneg_left hw_grad h.pos.le
    _ ≤ energyFormH1 a 0 (-c) (w : W1p volume Omega 2) (w : W1p volume Omega 2) :=
        mul_dirichletEnergy_le_energyFormH1_neg_mass h hcoeff hc_nonpos w

end EllipticCoercivity

/-! ### 2. Variational Comparison and Weyl-Order Lower Bound -/

section WeylComparison

private lemma norm_sq_sum_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} {b : Fin N → H} (hb : Orthonormal ℝ b) (α : Fin N → ℝ) :
    ‖∑ j : Fin N, α j • b j‖ ^ 2 = ∑ j : Fin N, (α j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_sum, Finset.sum_eq_single j]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, hb.1 j, one_pow, mul_one, sq]
  · intro i _ hij; rw [inner_smul_right, hb.2 hij.symm, mul_zero]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma exists_nonzero_mem_inter_ker {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : Submodule ℝ V} [FiniteDimensional ℝ L] {m : ℕ} (hm : m < Module.finrank ℝ L)
    (F : V →ₗ[ℝ] (Fin m → ℝ)) : ∃ w ∈ L, w ≠ 0 ∧ w ∈ LinearMap.ker F := by
  let G : L →ₗ[ℝ] (Fin m → ℝ) := F.comp L.subtype
  have hrk := LinearMap.finrank_range_add_finrank_ker G
  have hrg : Module.finrank ℝ (LinearMap.range G) ≤ m := (Submodule.finrank_le _).trans_eq (by simp)
  have : Nontrivial (LinearMap.ker G) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨⟨w, hwL⟩, hwG⟩, hwne⟩ := exists_ne (0 : LinearMap.ker G)
  exact ⟨w, hwL, fun h ↦ hwne (Subtype.ext (Subtype.ext h)),
    by simpa [G, LinearMap.mem_ker] using hwG⟩

private lemma dirichletBilin_sum_left {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (S : Finset ι) (α : ι → ℝ) (ψ : ι → W1p0 volume Omega 2)
    (v : W1p0 volume Omega 2) :
    dirichletBilin (∑ i ∈ S, α i • ψ i) v = ∑ i ∈ S, α i * dirichletBilin (ψ i) v := by
  let gL := (W1p.gradientL (mu := volume) (Omega := Omega) (p := 2)).comp
    (w1p0Submodule volume Omega 2).toSubmodule.subtypeL
  have hg (u : W1p0 volume Omega 2) : gL u = W1p.gradient (u : W1p volume Omega 2) :=
    W1p.gradientL_apply (u : W1p volume Omega 2)
  simp only [dirichletBilin_def, ← hg, map_sum, map_smul, sum_inner, real_inner_smul_left]

private lemma dirichletBilin_sum_right {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (u : W1p0 volume Omega 2) (S : Finset ι) (α : ι → ℝ)
    (ψ : ι → W1p0 volume Omega 2) :
    dirichletBilin u (∑ i ∈ S, α i • ψ i) = ∑ i ∈ S, α i * dirichletBilin u (ψ i) := by
  rw [dirichletBilin_comm, dirichletBilin_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [dirichletBilin_comm]

private lemma value_sum_orthonormal_eq {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {N : ℕ} {B : Fin N → Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {ψ : Fin N → W1p0 volume Omega 2}
    (hψ : ∀ j, W1p.value (ψ j : W1p volume Omega 2) = B j) (α : Fin N → ℝ) :
    W1p.value ((∑ j : Fin N, α j • ψ j : W1p0 volume Omega 2) : W1p volume Omega 2) =
      ∑ j : Fin N, α j • B j := by
  rw [← W1p0.valueL_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, W1p0.valueL_apply, hψ j]

private lemma linearIndependent_of_value_orthonormal {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {B : Fin N → Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    (hbo : Orthonormal ℝ B) {ψ : Fin N → W1p0 volume Omega 2}
    (hψ : ∀ j, W1p.value (ψ j : W1p volume Omega 2) = B j) : LinearIndependent ℝ ψ := by
  rw [Fintype.linearIndependent_iff]; intro α hα j
  have hval0 : ∑ i : Fin N, α i • B i = 0 := by
    rw [← value_sum_orthonormal_eq hψ α, hα, ← W1p0.valueL_apply, map_zero]
  exact (Fintype.linearIndependent_iff.1 hbo.linearIndependent) α hval0 j

private lemma energyFormH1L0_sum_diag {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 (-c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hval : ∀ j, W1p.value (u j : W1p volume Omega 2) = basis j)
    (heig : ∀ (j : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 a 0 (-c) (u j : W1p volume Omega 2) (v : W1p volume Omega 2) =
        κ j * ⟪W1p.value (u j : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    {N : ℕ} (α : Fin N → ℝ) :
    energyFormH1 a 0 (-c)
        ((∑ j : Fin N, α j • u j.1 : W1p0 volume Omega 2) : W1p volume Omega 2)
        ((∑ j : Fin N, α j • u j.1 : W1p0 volume Omega 2) : W1p volume Omega 2) =
      ∑ j : Fin N, (α j) ^ 2 * κ j.1 := by
  let B := energyFormH1L0 hcoeff
  have hB (x y : W1p0 volume Omega 2) :
      B x y = energyFormH1 a 0 (-c) (x : W1p volume Omega 2) (y : W1p volume Omega 2) :=
    energyFormH1L0_apply hcoeff x y
  rw [← hB, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, map_sum, sum_apply, Finset.sum_eq_single j]
  · rw [map_smul, smul_apply, smul_eq_mul, hB, heig j.1 (u j.1), hval j.1,
      real_inner_self_eq_norm_sq, basis.orthonormal.1 j.1, one_pow, mul_one]; ring
  · intro i _ hij; rw [map_smul, smul_apply, smul_eq_mul, hB, heig i.1 (u j.1), hval i.1,
      hval j.1, basis.orthonormal.2 (fun hji ↦ hij (Fin.ext hji)), mul_zero, mul_zero]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma rayleigh_extendByZeroL_le {d : ℕ}
    {Omega Q : Opens (EuclideanSpace ℝ (Fin d))} (hsub : Omega ≤ Q)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {σ Λ : ℝ} (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin d))) a σ Λ)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 (-c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_nonpos : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))), c x ≤ 0)
    {k : ℕ} {κ : ℕ → ℝ} (wΩ : W1p0 volume Omega 2) (hw_ne : W1p0.extendByZeroL hsub wΩ ≠ 0)
    (hform : energyFormH1 a 0 (-c) (wΩ : W1p volume Omega 2) (wΩ : W1p volume Omega 2) ≤
      κ k * dirichletL2NormSq (W1p0.extendByZeroL hsub wΩ)) :
    dirichletRayleighQuotient (W1p0.extendByZeroL hsub wΩ) ≤ κ k / σ := by
  have hEn : dirichletEnergy (W1p0.extendByZeroL hsub wΩ) = dirichletEnergy wΩ := by
    rw [dirichletEnergy_def, dirichletEnergy_def, W1p0.norm_gradient_extendByZeroL]
  have hσ_en : σ * dirichletEnergy (W1p0.extendByZeroL hsub wΩ) ≤
      κ k * dirichletL2NormSq (W1p0.extendByZeroL hsub wΩ) := by
    rw [hEn]; exact (mul_dirichletEnergy_le_energyFormH1_neg_mass h hcoeff hc_nonpos wΩ).trans hform
  rw [dirichletRayleighQuotient_def, div_le_div_iff₀ (dirichletL2NormSq_pos_iff.2 hw_ne) h.pos,
    mul_comm _ σ]
  exact hσ_en

/-- Variational comparison upper bound: if `Ω ≤ Q` and `(basis, κ, u)` is a monotone Dirichlet
eigenbasis of `energyFormH1 a 0 (-c)` on `Ω`, then
`dirichletVariationalEigenvalue Q (k + 1) ≤ κ k / σ`. -/
theorem dirichletVariationalEigenvalue_le_div {d : ℕ}
    {Omega Q : Opens (EuclideanSpace ℝ (Fin d))} (hsub : Omega ≤ Q)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {σ Λ : ℝ} (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin d))) a σ Λ)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 (-c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_nonpos : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))), c x ≤ 0)
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2} (hmono : Monotone κ)
    (hval : ∀ j, W1p.value (u j : W1p volume Omega 2) = basis j)
    (heig : ∀ (j : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 a 0 (-c) (u j : W1p volume Omega 2) (v : W1p volume Omega 2) =
        κ j * ⟪W1p.value (u j : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (k : ℕ) : dirichletVariationalEigenvalue Q (k + 1) ≤ κ k / σ := by
  let E : Fin (k + 1) → W1p0 volume Q 2 := fun j ↦ W1p0.extendByZeroL hsub (u j.1)
  have hbo : Orthonormal ℝ (fun j : Fin (k + 1) ↦ basis j.1) :=
    basis.orthonormal.comp (Fin.val (n := k + 1)) Fin.val_injective
  have hli : LinearIndependent ℝ E := by
    rw [Fintype.linearIndependent_iff]; intro α hα j
    have hExt0 : W1p0.extendByZeroL hsub (∑ i : Fin (k + 1), α i • u i.1) = 0 := by
      simpa only [E, map_sum, map_smul] using hα
    have hVal0 : ‖W1p.value ((∑ i : Fin (k + 1), α i • u i.1 : W1p0 volume Omega 2) :
        W1p volume Omega 2)‖ ^ 2 = 0 := by
      rw [← W1p0.norm_value_extendByZeroL hsub, hExt0, ← W1p0.valueL_apply, map_zero,
        norm_zero, zero_pow two_ne_zero]
    rw [value_sum_orthonormal_eq (fun i ↦ hval i.1), norm_sq_sum_orthonormal hbo] at hVal0
    exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ sq_nonneg _).1 hVal0 j (Finset.mem_univ j))
  let L : Submodule ℝ (W1p0 volume Q 2) := Submodule.span ℝ (Set.range E)
  have hfin : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ (Set.finite_range E)
  have hrank : Module.finrank ℝ L = k + 1 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine dirichletVariationalEigenvalue_le_of_finrank (Nat.succ_pos k) hrank fun w hwL hw0 ↦ ?_
  obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hwL
  let wΩ : W1p0 volume Omega 2 := ∑ j : Fin (k + 1), α j • u j.1
  have hw_eq : (∑ j : Fin (k + 1), α j • E j) = W1p0.extendByZeroL hsub wΩ := by
    simp only [E, wΩ, map_sum, map_smul]
  rw [hw_eq]
  have hL2 : dirichletL2NormSq (W1p0.extendByZeroL hsub wΩ) = ∑ j : Fin (k + 1), (α j) ^ 2 := by
    rw [dirichletL2NormSq_def, W1p0.norm_value_extendByZeroL,
      value_sum_orthonormal_eq (fun i ↦ hval i.1), norm_sq_sum_orthonormal hbo]
  have hform_le : energyFormH1 a 0 (-c) (wΩ : W1p volume Omega 2) (wΩ : W1p volume Omega 2) ≤
      κ k * dirichletL2NormSq (W1p0.extendByZeroL hsub wΩ) := by
    rw [energyFormH1L0_sum_diag hcoeff hval heig α, hL2, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [mul_comm (κ k)]
      exact mul_le_mul_of_nonneg_left (hmono (Nat.lt_succ_iff.1 j.isLt)) (sq_nonneg _)
  exact rayleigh_extendByZeroL_le hsub h hcoeff hc_nonpos wΩ (hw_eq ▸ hw0) hform_le

section EigenParseval

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
  (B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))))
  (μ : ℕ → ℝ) (ψ : ℕ → W1p0 volume Omega 2)

private lemma dirichletEnergy_sub (u v : W1p0 volume Omega 2) :
    dirichletEnergy (u - v) = dirichletEnergy u - 2 * dirichletBilin u v + dirichletEnergy v := by
  have hsub : W1p.gradient ((u - v : W1p0 volume Omega 2) : W1p volume Omega 2) =
      W1p.gradient (u : W1p volume Omega 2) - W1p.gradient (v : W1p volume Omega 2) := by
    simp only [Submodule.coe_sub, ← W1p.gradientL_apply, map_sub]
  rw [dirichletEnergy_def, hsub, norm_sub_sq_real, dirichletEnergy_def, dirichletEnergy_def,
    dirichletBilin_def]

private lemma dirichletEnergy_bessel_of_eigenbasis
    (hψ_val : ∀ j, W1p.value (ψ j : W1p volume Omega 2) = B j)
    (hψ_bilin : ∀ j v,
      dirichletBilin (ψ j) v = μ j * B.repr (W1p.value (v : W1p volume Omega 2)) j)
    (w : W1p0 volume Omega 2) :
    Summable (fun j : ℕ ↦ μ j * (B.repr (W1p.value (w : W1p volume Omega 2)) j) ^ 2) ∧
      ∑' j : ℕ, μ j * (B.repr (W1p.value (w : W1p volume Omega 2)) j) ^ 2 ≤
        dirichletEnergy w := by
  let c : ℕ → ℝ := fun j ↦ B.repr (W1p.value (w : W1p volume Omega 2)) j
  have hψ_self (i j : ℕ) : dirichletBilin (ψ i) (ψ j) = if i = j then μ i else 0 := by
    rw [hψ_bilin i (ψ j), hψ_val j, B.repr_self, lp.coeFn_single]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, Pi.single_eq_same, mul_one]
    · rw [ite_eq_right hij, Pi.single_eq_of_ne hij, mul_zero]
  have hle (S : Finset ℕ) : ∑ j ∈ S, μ j * (c j) ^ 2 ≤ dirichletEnergy w := by
    let P := ∑ j ∈ S, c j • ψ j
    have hP_w : dirichletBilin w P = ∑ j ∈ S, μ j * (c j) ^ 2 := by
      rw [dirichletBilin_sum_right]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [dirichletBilin_comm, hψ_bilin j w]; dsimp only [c]; ring
    have hP_P : dirichletEnergy P = ∑ j ∈ S, μ j * (c j) ^ 2 := by
      rw [← dirichletBilin_self, dirichletBilin_sum_left]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [dirichletBilin_sum_right, Finset.sum_eq_single j]
      · rw [hψ_self j j, ite_eq_left rfl]; ring
      · intro i _ hij; rw [hψ_self j i, ite_eq_right (Ne.symm hij), mul_zero]
      · intro hnj; exact (hnj hj).elim
    have hdiff := dirichletEnergy_nonneg (w - P)
    rw [dirichletEnergy_sub, hP_w, hP_P] at hdiff; linarith
  have hnn (j : ℕ) : 0 ≤ μ j * (c j) ^ 2 := by
    have hself := dirichletEnergy_nonneg (ψ j)
    rw [← dirichletBilin_self, hψ_self j j, ite_eq_left rfl] at hself
    exact mul_nonneg hself (sq_nonneg _)
  exact ⟨summable_of_sum_le hnn hle, Real.tsum_le_of_sum_le hnn hle⟩

private lemma dirichletEnergy_eq_tsum_testFunction
    (hψ_val : ∀ j, W1p.value (ψ j : W1p volume Omega 2) = B j)
    (hψ_bilin : ∀ j v,
      dirichletBilin (ψ j) v = μ j * B.repr (W1p.value (v : W1p volume Omega 2)) j)
    (φ : 𝓓(Omega, ℝ)) :
    let u : W1p0 volume Omega 2 :=
      ⟨W1p.ofTestFunctionₗ volume Omega 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    dirichletEnergy u = ∑' j : ℕ, μ j * (B.repr (W1p.value (u : W1p volume Omega 2)) j) ^ 2 := by
  intro u
  have hΔ : MemLp (Laplacian.laplacian (φ : EuclideanSpace ℝ (Fin d) → ℝ)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((φ.contDiff.of_le (by simp)).continuous_laplacian.memLp_of_hasCompactSupport
      φ.hasCompactSupport.laplacian).restrict _
  let g := hΔ.neg.toLp (-Laplacian.laplacian (φ : EuclideanSpace ℝ (Fin d) → ℝ))
  have hpair (v : W1p0 volume Omega 2) :
      dirichletBilin u v = ⟪g, W1p.value (v : W1p volume Omega 2)⟫_ℝ := by
    rw [dirichletBilin_eq_energyFormH1, energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
      (φ.contDiff.contDiffOn.of_le (by simp))
      (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ) hΔ v, L2.inner_def]
    refine integral_congr_ae ?_; filter_upwards [hΔ.neg.coeFn_toLp] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, Pi.neg_apply, mul_comm]
  have hcoord (j : ℕ) : B.repr g j = μ j * B.repr (W1p.value (u : W1p volume Omega 2)) j := by
    rw [B.repr_apply_apply, real_inner_comm, ← hψ_val j, ← hpair (ψ j), dirichletBilin_comm,
      hψ_bilin j u]
  have hp := B.hasSum_inner_mul_inner g (W1p.value (u : W1p volume Omega 2))
  rw [← hpair u, dirichletBilin_self] at hp
  exact (hp.congr_fun fun j ↦ by
    rw [(real_inner_comm _ _).trans (B.repr_apply_apply g j).symm, ← B.repr_apply_apply, hcoord j]
    ring).tsum_eq.symm

private def eigenSeq (hμ_nonneg : ∀ j, 0 ≤ μ j)
    (hψ_val : ∀ j, W1p.value (ψ j : W1p volume Omega 2) = B j)
    (hψ_bilin : ∀ j v, dirichletBilin (ψ j) v = μ j * B.repr (W1p.value (v : W1p volume Omega 2)) j)
    (v : W1p0 volume Omega 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun j ↦ Real.sqrt (μ j) * B.repr (W1p.value (v : W1p volume Omega 2)) j, by
    change Memℓp (fun j ↦ Real.sqrt (μ j) * B.repr (W1p.value (v : W1p volume Omega 2)) j) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    exact (dirichletEnergy_bessel_of_eigenbasis B μ ψ hψ_val hψ_bilin v).1.congr fun j ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (hμ_nonneg j)]⟩

private lemma dirichletEnergy_eq_tsum_of_eigenbasis (hμ_nonneg : ∀ j, 0 ≤ μ j)
    (hψ_val : ∀ j, W1p.value (ψ j : W1p volume Omega 2) = B j)
    (hψ_bilin : ∀ j v, dirichletBilin (ψ j) v = μ j * B.repr (W1p.value (v : W1p volume Omega 2)) j)
    (w : W1p0 volume Omega 2) :
    Summable (fun j : ℕ ↦ μ j * (B.repr (W1p.value (w : W1p volume Omega 2)) j) ^ 2) ∧
      dirichletEnergy w =
        ∑' j : ℕ, μ j * (B.repr (W1p.value (w : W1p volume Omega 2)) j) ^ 2 := by
  have hbes := dirichletEnergy_bessel_of_eigenbasis B μ ψ hψ_val hψ_bilin w
  refine ⟨hbes.1, le_antisymm ?_ hbes.2⟩
  let seq := eigenSeq B μ ψ hμ_nonneg hψ_val hψ_bilin
  have hseq_norm_sq (v : W1p0 volume Omega 2) :
      ‖seq v‖ ^ 2 = ∑' j : ℕ, μ j * (B.repr (W1p.value (v : W1p volume Omega 2)) j) ^ 2 := by
    have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (seq v)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp; rw [hlp]; refine tsum_congr fun j ↦ ?_
    change ‖Real.sqrt (μ j) * B.repr (W1p.value (v : W1p volume Omega 2)) j‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hμ_nonneg j)]
  have hseq_add (v₁ v₂ : W1p0 volume Omega 2) : seq (v₁ + v₂) = seq v₁ + seq v₂ := by
    ext j; change Real.sqrt (μ j) * B.repr (W1p.value ((v₁ + v₂ : W1p0 volume Omega 2) :
        W1p volume Omega 2)) j = Real.sqrt (μ j) * B.repr (W1p.value (v₁ : W1p volume Omega 2)) j +
      Real.sqrt (μ j) * B.repr (W1p.value (v₂ : W1p volume Omega 2)) j
    simp only [Submodule.coe_add, ← W1p.valueL_apply, map_add, lp.coeFn_add, Pi.add_apply, mul_add]
  have hseq_le_norm (v : W1p0 volume Omega 2) : ‖seq v‖ ≤ ‖(v : W1p volume Omega 2)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hseq_norm_sq,
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    have hb := (dirichletEnergy_bessel_of_eigenbasis B μ ψ hψ_val hψ_bilin v).2
    rw [dirichletEnergy_def] at hb; linarith [sq_nonneg ‖W1p.value (v : W1p volume Omega 2)‖]
  have hsqrt_le : Real.sqrt (dirichletEnergy w) ≤ ‖seq w‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hw_cl : (w : W1p volume Omega 2) ∈
        closure (Set.range (W1p.ofTestFunctionₗ volume Omega 2)) := by
      rw [← coe_w1p0Submodule]; exact w.2
    obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 hw_cl (ε / 2) (half_pos hε)
    let u : W1p0 volume Omega 2 :=
      ⟨W1p.ofTestFunctionₗ volume Omega 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    let wu : W1p volume Omega 2 := ((w - u : W1p0 volume Omega 2) : W1p volume Omega 2)
    have hgrad_tri : ‖W1p.gradient (w : W1p volume Omega 2)‖ ≤
        ‖W1p.gradient (u : W1p volume Omega 2)‖ + ‖W1p.gradient wu‖ := by
      have hgrad_eq : W1p.gradient (w : W1p volume Omega 2) =
          W1p.gradient (u : W1p volume Omega 2) + W1p.gradient wu := by
        simp only [wu, Submodule.coe_sub, ← W1p.gradientL_apply, map_sub, add_sub_cancel]
      rw [hgrad_eq]; exact norm_add_le _ _
    have hsqrt_u : ‖W1p.gradient (u : W1p volume Omega 2)‖ = ‖seq u‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← dirichletEnergy_def,
        dirichletEnergy_eq_tsum_testFunction B μ ψ hψ_val hψ_bilin φ, ← hseq_norm_sq,
        Real.sqrt_sq (norm_nonneg _)]
    have hseq_tri : ‖seq u‖ ≤ ‖seq w‖ + ‖seq (w - u)‖ := by
      rw [eq_sub_of_add_eq (by rw [← hseq_add, add_sub_cancel] : seq u + seq (w - u) = seq w)]
      exact norm_sub_le (seq w) (seq (w - u))
    have hwu_norm : ‖wu‖ < ε / 2 := by
      change ‖(w : W1p volume Omega 2) - W1p.ofTestFunctionₗ volume Omega 2 φ‖ < ε / 2
      rw [← dist_eq_norm]; exact hdist
    have hsqrt_w : Real.sqrt (dirichletEnergy w) = ‖W1p.gradient (w : W1p volume Omega 2)‖ := by
      rw [dirichletEnergy_def, Real.sqrt_sq (norm_nonneg _)]
    have hlt : Real.sqrt (dirichletEnergy w) < ‖seq w‖ + ε := by
      calc Real.sqrt (dirichletEnergy w)
          = ‖W1p.gradient (w : W1p volume Omega 2)‖ := hsqrt_w
        _ ≤ ‖W1p.gradient (u : W1p volume Omega 2)‖ + ‖W1p.gradient wu‖ := hgrad_tri
        _ < ‖seq u‖ + ε / 2 :=
            add_lt_add_of_le_of_lt hsqrt_u.le ((W1p.norm_gradient_le wu).trans_lt hwu_norm)
        _ ≤ (‖seq w‖ + ‖seq (w - u)‖) + ε / 2 := by gcongr
        _ < (‖seq w‖ + ε / 2) + ε / 2 := by
            gcongr; exact (hseq_le_norm (w - u)).trans_lt hwu_norm
        _ = ‖seq w‖ + ε := by ring
    exact hlt.le
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  rwa [Real.sq_sqrt (dirichletEnergy_nonneg w), hseq_norm_sq] at hsq

end EigenParseval

/-- **Parseval expansion of the Dirichlet energy on an open box** in the monotone sine basis. -/
theorem dirichletEnergy_eq_tsum_openBox {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (e : ℕ ≃ (Fin d → ℕ))
    (B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d))))))
    (hB : ∀ n, B n = openBoxSineHilbertBasis hab (e n)) (w : W1p0 volume (openBox a b) 2) :
    Summable (fun j : ℕ ↦
        openBoxDirichletEigenvalue a b (e j) *
          (B.repr (W1p.value (w : W1p volume (openBox a b) 2)) j) ^ 2) ∧
      dirichletEnergy w =
        ∑' j : ℕ, openBoxDirichletEigenvalue a b (e j) *
          (B.repr (W1p.value (w : W1p volume (openBox a b) 2)) j) ^ 2 := by
  let μ : ℕ → ℝ := openBoxDirichletEigenvalue a b ∘ e
  choose ψ hψ_val hψ_eq using fun j ↦ exists_w1p0_openBoxSineHilbertBasis hab (e j)
  have hψ_bilin (j : ℕ) (v : W1p0 volume (openBox a b) 2) :
      dirichletBilin (ψ j) v = μ j * B.repr (W1p.value (v : W1p volume (openBox a b) 2)) j := by
    rw [dirichletBilin_eq_energyFormH1, hψ_eq j v, hψ_val j, ← hB j, B.repr_apply_apply]; rfl
  exact dirichletEnergy_eq_tsum_of_eigenbasis B μ ψ
    (fun j ↦ openBoxDirichletEigenvalue_nonneg a b (e j))
    (fun j ↦ (hψ_val j).trans (hB j).symm) hψ_bilin w

private def boxCoordFunctional {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))))
    (k : ℕ) : W1p0 volume Omega 2 →ₗ[ℝ] (Fin (k + 1 - 1) → ℝ) where
  toFun w j := B.repr (W1p.value (w : W1p volume Omega 2)) j.1
  map_add' _ _ := by
    ext j; simp only [Submodule.coe_add, ← W1p.valueL_apply, map_add, lp.coeFn_add, Pi.add_apply]
  map_smul' _ _ := by
    ext j; simp only [SetLike.val_smul, ← W1p.valueL_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]

private lemma boxCoordFunctional_apply {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))))
    (k : ℕ) (w : W1p0 volume Omega 2) (j : Fin (k + 1 - 1)) :
    boxCoordFunctional Omega B k w j = B.repr (W1p.value (w : W1p volume Omega 2)) j.1 := rfl

private lemma rayleigh_ge_of_boxCoordFunctional {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (e : ℕ ≃ (Fin d → ℕ))
    (B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d))))))
    (hmono : Monotone (openBoxDirichletEigenvalue a b ∘ e))
    (hB : ∀ n, B n = openBoxSineHilbertBasis hab (e n)) (k : ℕ) {w : W1p0 volume (openBox a b) 2}
    (hwF : w ∈ LinearMap.ker (boxCoordFunctional (openBox a b) B k)) (hw0 : w ≠ 0) :
    openBoxDirichletEigenvalue a b (e k) ≤ dirichletRayleighQuotient w := by
  obtain ⟨hsumEn, hEn⟩ := dirichletEnergy_eq_tsum_openBox hab e B hB w
  have hL2_sum : HasSum (fun j : ℕ ↦ (B.repr (W1p.value (w : W1p volume (openBox a b) 2)) j) ^ 2)
      (dirichletL2NormSq w) := by
    have h := B.hasSum_norm_sq_inner (W1p.value (w : W1p volume (openBox a b) 2))
    rw [← dirichletL2NormSq_def w] at h
    exact h.congr_fun fun j ↦ by rw [B.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  have hterm_le (j : ℕ) :
      openBoxDirichletEigenvalue a b (e k) *
          (B.repr (W1p.value (w : W1p volume (openBox a b) 2)) j) ^ 2 ≤
        openBoxDirichletEigenvalue a b (e j) *
          (B.repr (W1p.value (w : W1p volume (openBox a b) 2)) j) ^ 2 := by
    by_cases hjk : j < k
    · have hj0 : B.repr (W1p.value (w : W1p volume (openBox a b) 2)) j = 0 := by
        rw [← boxCoordFunctional_apply (openBox a b) B k w ⟨j, by omega⟩]
        exact congrFun (LinearMap.mem_ker.1 hwF) ⟨j, by omega⟩
      simp [hj0]
    · exact mul_le_mul_of_nonneg_right (hmono (Nat.le_of_not_lt hjk)) (sq_nonneg _)
  have hmul_le :
      openBoxDirichletEigenvalue a b (e k) * dirichletL2NormSq w ≤ dirichletEnergy w := by
    rw [← hL2_sum.tsum_eq, ← tsum_mul_left, hEn]
    exact (hL2_sum.summable.mul_left _).tsum_le_tsum hterm_le hsumEn
  rw [dirichletRayleighQuotient_def, le_div_iff₀ (dirichletL2NormSq_pos_iff.2 hw0)]
  exact hmul_le

/-- **Box variational-vs-sine eigenvalue lower bound**: for a monotone enumeration `e` of the
Dirichlet sine basis on `openBox a b`, `openBoxDirichletEigenvalue a b (e k) ≤
dirichletVariationalEigenvalue (openBox a b) (k + 1)`. -/
theorem openBoxDirichletEigenvalue_le_dirichletVariationalEigenvalue {d : ℕ}
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (e : ℕ ≃ (Fin d → ℕ))
    (B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d))))))
    (hmono : Monotone (openBoxDirichletEigenvalue a b ∘ e))
    (hB : ∀ n, B n = openBoxSineHilbertBasis hab (e n)) (k : ℕ) :
    openBoxDirichletEigenvalue a b (e k) ≤
      dirichletVariationalEigenvalue (openBox a b) (k + 1) := by
  classical
  let μ : ℕ → ℝ := openBoxDirichletEigenvalue a b ∘ e
  choose ψ hψ_val hψ_eq using fun j ↦ exists_w1p0_openBoxSineHilbertBasis hab (e j)
  have hψ_bilin (i j : ℕ) : dirichletBilin (ψ i) (ψ j) = if i = j then μ i else 0 := by
    rw [dirichletBilin_eq_energyFormH1, hψ_eq i (ψ j), hψ_val i, hψ_val j, ← hB i, ← hB j]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, B.orthonormal.1 i, one_pow, mul_one]; rfl
    · rw [ite_eq_right hij, B.orthonormal.2 hij, mul_zero]
  have hbo : Orthonormal ℝ (fun i : Fin (k + 1) ↦ B i.1) :=
    B.orthonormal.comp (Fin.val (n := k + 1)) Fin.val_injective
  have hli := linearIndependent_of_value_orthonormal hbo (fun i ↦ (hψ_val i.1).trans (hB i.1).symm)
  let L : Submodule ℝ (W1p0 volume (openBox a b) 2) :=
    Submodule.span ℝ (Set.range (fun i : Fin (k + 1) ↦ ψ i.1))
  have hfin : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hrank : Module.finrank ℝ L = k + 1 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hL_bound : ∀ w ∈ L, w ≠ 0 → dirichletRayleighQuotient w ≤ μ k := by
    intro w hwL hw0; obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hwL
    have hL2 : dirichletL2NormSq (∑ i : Fin (k + 1), α i • ψ i.1) =
        ∑ i : Fin (k + 1), (α i) ^ 2 := by
      rw [dirichletL2NormSq_def, value_sum_orthonormal_eq
        (fun i ↦ (hψ_val i.1).trans (hB i.1).symm), norm_sq_sum_orthonormal hbo]
    have hEn : dirichletEnergy (∑ i : Fin (k + 1), α i • ψ i.1) =
        ∑ i : Fin (k + 1), (α i) ^ 2 * μ i.1 := by
      rw [← dirichletBilin_self, dirichletBilin_sum_left]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dirichletBilin_sum_right, Finset.sum_eq_single i]
      · rw [hψ_bilin i.1 i.1, ite_eq_left rfl]; ring
      · intro j _ hji; rw [hψ_bilin i.1 j.1, ite_eq_right (fun h ↦ hji (Fin.ext h).symm), mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [dirichletRayleighQuotient_def, div_le_iff₀ (dirichletL2NormSq_pos_iff.2 hw0), hEn, hL2,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [mul_comm (μ k)]
      exact mul_le_mul_of_nonneg_left (hmono (Nat.lt_succ_iff.1 i.isLt)) (sq_nonneg _)
  have hbdd : BddAbove {m : ℝ | ∃ (F : W1p0 volume (openBox a b) 2 →ₗ[ℝ] (Fin (k + 1 - 1) → ℝ)),
      (LinearMap.ker F : Set (W1p0 volume (openBox a b) 2)).Nontrivial ∧
      subspaceRayleighInf (LinearMap.ker F) = m} := by
    refine ⟨μ k, ?_⟩; rintro _ ⟨F, _, rfl⟩
    obtain ⟨w, hwL, hw0, hwF⟩ := exists_nonzero_mem_inter_ker (by rw [hrank]; omega) F
    exact (subspaceRayleighInf_le hwF hw0).trans (hL_bound w hwL hw0)
  let F₀ := boxCoordFunctional (openBox a b) B k
  have hψk_ker : ψ k ∈ LinearMap.ker F₀ := by
    rw [LinearMap.mem_ker]; ext j
    rw [boxCoordFunctional_apply, Pi.zero_apply, hψ_val k, ← hB k, B.repr_self, lp.coeFn_single]
    exact Pi.single_eq_of_ne (by have := j.isLt; omega) 1
  have hψk_ne : ψ k ≠ 0 := dirichletL2NormSq_pos_iff.1 <| by
    rw [dirichletL2NormSq_def, hψ_val k, ← hB k, B.orthonormal.1 k]; norm_num
  have hker₀ : (LinearMap.ker F₀ : Set (W1p0 volume (openBox a b) 2)).Nontrivial :=
    ⟨ψ k, hψk_ker, 0, (LinearMap.ker F₀).zero_mem, hψk_ne⟩
  rw [dirichletVariationalEigenvalue_def]
  exact (le_subspaceRayleighInf hker₀ fun _ hwF hw0 ↦
    rayleigh_ge_of_boxCoordFunctional hab e B hmono hB k hwF hw0).trans
    (le_csSup hbdd ⟨F₀, hker₀, rfl⟩)

/-- **Exact variational characterization of box Dirichlet eigenvalues**:
`dirichletVariationalEigenvalue (openBox a b) (k + 1) = openBoxDirichletEigenvalue a b (e k)`. -/
theorem dirichletVariationalEigenvalue_openBox_eq {d : ℕ}
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (e : ℕ ≃ (Fin d → ℕ))
    (B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d))))))
    (hmono : Monotone (openBoxDirichletEigenvalue a b ∘ e))
    (hB : ∀ n, B n = openBoxSineHilbertBasis hab (e n)) (k : ℕ) :
    dirichletVariationalEigenvalue (openBox a b) (k + 1) =
      openBoxDirichletEigenvalue a b (e k) := by
  refine le_antisymm ?_
    (openBoxDirichletEigenvalue_le_dirichletVariationalEigenvalue hab e B hmono hB k)
  have h1 := uniformlyEllipticOn_const_one_one (n := Fin d)
    (openBox a b : Set (EuclideanSpace ℝ (Fin d)))
  have hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) x)
      0 (-((0 : EuclideanSpace ℝ (Fin d) → ℝ) x))) ⊤
      (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) :=
    memLp_energyIntegrand_neg_mass h1 aestronglyMeasurable_const (MemLp.zero)
  choose ψ hψ_val hψ_eq using fun j ↦ exists_w1p0_openBoxSineHilbertBasis hab (e j)
  have heig : ∀ (j : ℕ) (v : W1p0 volume (openBox a b) 2),
      energyFormH1 (fun _ ↦ 1) 0 (-(0 : EuclideanSpace ℝ (Fin d) → ℝ))
          (ψ j : W1p volume (openBox a b) 2) (v : W1p volume (openBox a b) 2) =
        openBoxDirichletEigenvalue a b (e j) *
          ⟪W1p.value (ψ j : W1p volume (openBox a b) 2),
            W1p.value (v : W1p volume (openBox a b) 2)⟫_ℝ := fun j v ↦ by
    simpa [neg_zero] using hψ_eq j v
  have hle := dirichletVariationalEigenvalue_le_div (le_refl (openBox a b)) h1 hcoeff
    (Eventually.of_forall fun _ ↦ le_rfl) hmono (fun j ↦ (hψ_val j).trans (hB j).symm) heig k
  rwa [div_one] at hle

/-- **Elementary `Finset.pi` box-counting bound**: for any monotone enumeration `e` of
multi-indices on the cube `(-R, R)^d`, `(k + 1 : ℝ) ≤ ((2 * R / π) * √(μ_k)) ^ d`. -/
theorem cube_eigenvalue_counting_bound {d : ℕ} {R : ℝ} (hR : 0 < R) (e : ℕ ≃ (Fin d → ℕ))
    (hmono : Monotone (openBoxDirichletEigenvalue (fun _ ↦ -R) (fun _ ↦ R) ∘ e)) (k : ℕ) :
    (k + 1 : ℝ) ≤
      ((2 * R / Real.pi) *
        Real.sqrt (openBoxDirichletEigenvalue (fun _ ↦ -R) (fun _ ↦ R) (e k))) ^ d := by
  let μ : ℕ → ℝ := openBoxDirichletEigenvalue (fun _ ↦ -R) (fun _ ↦ R) ∘ e
  let X : ℝ := (2 * R / Real.pi) * Real.sqrt (μ k); let M : ℕ := Nat.floor X
  have hsub :
      (Finset.range (k + 1)).image e ⊆ Fintype.piFinset (fun _ : Fin d ↦ Finset.range M) := by
    intro m hm; rcases Finset.mem_image.1 hm with ⟨j, hj, rfl⟩
    rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_range]
    have hsingle : (((e j i + 1 : ℕ) : ℝ) * Real.pi / (2 * R)) ^ 2 ≤ μ j := by
      dsimp only [μ, Function.comp_apply]; rw [openBoxDirichletEigenvalue_def]
      simp only [show R - (-R) = 2 * R by ring]
      exact Finset.single_le_sum (f := fun m : Fin d ↦
        (((e j m + 1 : ℕ) : ℝ) * Real.pi / (2 * R)) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hsqrt := Real.le_sqrt_of_sq_le
      (hsingle.trans (hmono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))))
    have hle_X : ((e j i + 1 : ℕ) : ℝ) ≤ X := by
      dsimp only [X]; rw [div_le_iff₀ (by positivity)] at hsqrt
      rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; linarith
    have hle_M : e j i + 1 ≤ M := Nat.le_floor (n := e j i + 1) hle_X; omega
  have hcard : k + 1 ≤ M ^ d := by
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ e.injective, Finset.card_range, Fintype.card_piFinset,
      Finset.prod_const, Finset.card_range, Finset.card_univ, Fintype.card_fin] at h1
  exact (by exact_mod_cast hcard : (k + 1 : ℝ) ≤ (M : ℝ) ^ d).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) d)

/-- **Cube Weyl-order lower bound**:
`(π / (2 * R)) ^ 2 * (k + 1 : ℝ) ^ (2 / (d : ℝ)) ≤
openBoxDirichletEigenvalue (fun _ ↦ -R) (fun _ ↦ R) (e k)`. -/
theorem cube_eigenvalue_weyl_lower_bound {d : ℕ} [Nonempty (Fin d)] {R : ℝ} (hR : 0 < R)
    (e : ℕ ≃ (Fin d → ℕ))
    (hmono : Monotone (openBoxDirichletEigenvalue (fun _ ↦ -R) (fun _ ↦ R) ∘ e)) (k : ℕ) :
    (Real.pi / (2 * R)) ^ 2 * (k + 1 : ℝ) ^ (2 / (d : ℝ)) ≤
      openBoxDirichletEigenvalue (fun _ ↦ -R) (fun _ ↦ R) (e k) := by
  let μ_k := openBoxDirichletEigenvalue (fun _ ↦ -R) (fun _ ↦ R) (e k)
  have hd_r : (0 : ℝ) < d := Nat.cast_pos.2 (Fintype.card_pos (α := Fin d) |>.trans_eq
    (Fintype.card_fin d))
  let A : ℝ := (2 * R / Real.pi) * Real.sqrt μ_k
  have hcnt : (k + 1 : ℝ) ≤ A ^ (d : ℝ) := by
    simpa only [Real.rpow_natCast] using cube_eigenvalue_counting_bound hR e hmono k
  have hrpow : (k + 1 : ℝ) ^ (1 / (d : ℝ)) ≤ A := by
    have h1 := Real.rpow_le_rpow (by positivity) hcnt (by positivity : (0 : ℝ) ≤ 1 / d)
    rwa [← Real.rpow_mul (by positivity : 0 ≤ A), mul_one_div_cancel hd_r.ne', Real.rpow_one] at h1
  have hsq : (k + 1 : ℝ) ^ (2 / (d : ℝ)) ≤ (2 * R / Real.pi) ^ 2 * μ_k := by
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hrpow 2
    have hlhs : ((k + 1 : ℝ) ^ (1 / (d : ℝ))) ^ 2 = (k + 1 : ℝ) ^ (2 / (d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat]; congr 1; ring
    rw [hlhs, show A ^ 2 = (2 * R / Real.pi) ^ 2 * μ_k by
      dsimp only [A]; rw [mul_pow, Real.sq_sqrt (openBoxDirichletEigenvalue_nonneg _ _ _)]] at h2
    exact h2
  refine (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (Real.pi / (2 * R)) ^ 2)).trans_eq ?_
  dsimp only [μ_k]; field_simp [Real.pi_ne_zero, hR.ne']

/-- **Weyl-order lower bound** for any `ℕ`-indexed monotone Dirichlet eigenbasis of
`-div(a ∇u) - c u` (`c ≤ 0`) on a bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`). -/
theorem exists_weyl_lower_bound_of_dirichletEigenbasis {d : ℕ} [Nonempty (Fin d)]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ} {σ Λ : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin d))) a σ Λ)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 (-c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_nonpos : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))), c x ≤ 0)
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))}
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2} (hmono : Monotone κ)
    (hval : ∀ j, W1p.value (u j : W1p volume Omega 2) = basis j)
    (heig : ∀ (j : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 a 0 (-c) (u j : W1p volume Omega 2) (v : W1p volume Omega 2) =
        κ j * ⟪W1p.value (u j : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    ∃ c₂ > 0, ∀ k : ℕ, c₂ * (k + 1 : ℝ) ^ (2 / (d : ℝ)) ≤ κ k := by
  obtain ⟨R, hR, hsub⟩ := exists_subset_openBox_of_isBounded hOmega
  have hab : ∀ _i : Fin d, -R < R := fun _ ↦ by linarith
  obtain ⟨e, B, he_mono, -, hB, -⟩ := exists_openBoxSineHilbertBasis_nat_monotone hab
  have hσ : 0 < σ := h.pos
  refine ⟨σ * (Real.pi / (2 * R)) ^ 2, by positivity, fun k ↦ ?_⟩
  have hcomb := (cube_eigenvalue_weyl_lower_bound hR e he_mono k).trans
    ((openBoxDirichletEigenvalue_le_dirichletVariationalEigenvalue hab e B he_mono hB k).trans
      (dirichletVariationalEigenvalue_le_div hsub h hcoeff hc_nonpos hmono hval heig k))
  rw [le_div_iff₀ hσ] at hcomb; linarith

/-- **Inverse-power summability** from a Weyl-order lower bound: if `0 < d`, `0 < c₂`, and
`c₂ * (k + 1) ^ (2 / d) ≤ κ k`, then `∑_k (κ k) ^ (-θ₁)` converges for all `θ₁ > d / 2`. -/
theorem summable_rpow_neg_of_weyl_lower_bound {d : ℕ} (hd : 0 < d) {c₂ : ℝ} (hc₂ : 0 < c₂)
    {κ : ℕ → ℝ} (hweyl : ∀ k : ℕ, c₂ * (k + 1 : ℝ) ^ (2 / (d : ℝ)) ≤ κ k)
    {θ₁ : ℝ} (hθ₁ : (d : ℝ) / 2 < θ₁) : Summable (fun k : ℕ ↦ (κ k) ^ (-θ₁)) := by
  have hd_r : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hθ₁_pos : 0 < θ₁ := lt_of_le_of_lt (by positivity) hθ₁
  let p : ℝ := 2 * θ₁ / (d : ℝ)
  have hp : 1 < p := by dsimp only [p]; rw [one_lt_div hd_r]; linarith
  have hbase : Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ p)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (hbase.mul_left (c₂ ^ (-θ₁)))
  · have hpow := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) (2 / (d : ℝ))
    exact Real.rpow_nonneg ((mul_pos hc₂ hpow).trans_le (hweyl k)).le _
  · have hpow := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) (2 / (d : ℝ))
    refine (Real.rpow_le_rpow_of_nonpos (mul_pos hc₂ hpow) (hweyl k)
      (neg_nonpos.2 hθ₁_pos.le)).trans_eq ?_
    rw [Real.mul_rpow hc₂.le hpow.le, ← Real.rpow_mul (by positivity),
      show (2 / (d : ℝ)) * -θ₁ = -p by dsimp only [p]; ring,
      Real.rpow_neg hc₂.le, Real.rpow_neg (by positivity)]

/-- **End-to-end Dirichlet eigenbasis with Weyl-order lower bound and inverse-power summability**
for `-div(a ∇u) - c u` (`c ≤ 0`) on any bounded nonempty open set `Ω ⊆ ℝ^d` (`d ≥ 1`). -/
theorem exists_hilbertBasis_nat_isDirichletEigenvalue_weyl_bound {d : ℕ} [Nonempty (Fin d)]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {σ Λ : ℝ} (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin d))) a σ Λ)
    (ha : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (ha_symm : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))), (a x).IsSymm)
    (hc : MemLp c ⊤ (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_nonpos : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))), c x ≤ 0) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))))
      (κ : ℕ → ℝ) (u : ℕ → W1p0 volume Omega 2),
      0 < κ 0 ∧ Monotone κ ∧ Tendsto κ atTop atTop ∧
      (∀ k, W1p.value (u k : W1p volume Omega 2) = basis k) ∧
      (∀ (k : ℕ) (v : W1p0 volume Omega 2),
        energyFormH1 a 0 (-c) (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
          κ k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ) ∧
      (∃ c₂ > 0, ∀ k : ℕ, c₂ * (k + 1 : ℝ) ^ (2 / (d : ℝ)) ≤ κ k) ∧
      (∀ θ₁ : ℝ, (d : ℝ) / 2 < θ₁ → Summable (fun k : ℕ ↦ (κ k) ^ (-θ₁))) := by
  have hcoeff := memLp_energyIntegrand_neg_mass h ha hc
  have hcoer := isCoercive_energyFormH1L0_neg_mass hOmega h hc_nonpos hcoeff
  have hsymm : ∀ u v : W1p0 volume Omega 2,
      energyFormH1 a 0 (-c) (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        energyFormH1 a 0 (-c) (v : W1p volume Omega 2) (u : W1p volume Omega 2) :=
    fun u v ↦ energyFormH1_neg_mass_comm c ha_symm (u : W1p volume Omega 2) (v : W1p volume Omega 2)
  obtain ⟨basis, κ, u, hmono, htend, h0, hval, heig, -, -⟩ :=
    exists_hilbertBasis_nat_isDirichletEigenvalue_monotone hcoeff hcoer hOmega hsymm hOmega_ne
  obtain ⟨c₂, hc₂, hweyl⟩ :=
    exists_weyl_lower_bound_of_dirichletEigenbasis hOmega h hcoeff hc_nonpos hmono hval heig
  exact ⟨basis, κ, u, h0 ▸ firstDirichletEigenvalue_pos hcoeff hcoer hOmega hsymm hOmega_ne,
    hmono, htend, hval, heig, ⟨c₂, hc₂, hweyl⟩, fun θ₁ hθ₁ ↦
      summable_rpow_neg_of_weyl_lower_bound
        (Fintype.card_pos (α := Fin d) |>.trans_eq (Fintype.card_fin d)) hc₂ hweyl hθ₁⟩

end WeylComparison

/-! ### 3. Distinct Eigenvalue Grouping, Spectral Projections, and Fractional Spectral Powers -/

section EigenvalueGrouping

private lemma exists_gt_of_tendsto_atTop {κ : ℕ → ℝ} (htend : Tendsto κ atTop atTop) (s : ℕ) :
    ∃ k, s ≤ k ∧ κ s < κ k := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (htend.eventually (eventually_ge_atTop (κ s + 1)))
  exact ⟨max s K, le_max_left _ _, by linarith [hK (max s K) (le_max_right _ _)]⟩

/-- Starting index in `ℕ` of the `n`-th distinct eigenvalue block of `κ : ℕ → ℝ`. -/
def eigBlockStart (κ : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => by
      classical
      let s := eigBlockStart κ n
      exact if h : ∃ k, s ≤ k ∧ κ s < κ k then Nat.find h else s + 1

/-- Exclusive ending index in `ℕ` of the `n`-th distinct eigenvalue block of `κ : ℕ → ℝ`. -/
def eigBlockEnd (κ : ℕ → ℝ) (n : ℕ) : ℕ := eigBlockStart κ (n + 1)

/-- The `n`-th strictly increasing distinct eigenvalue of `κ : ℕ → ℝ`. -/
def distinctEigval (κ : ℕ → ℝ) (n : ℕ) : ℝ := κ (eigBlockStart κ n)

/-- Multiplicity of the `n`-th distinct eigenvalue of `κ : ℕ → ℝ`. -/
def eigMultiplicity (κ : ℕ → ℝ) (n : ℕ) : ℕ := eigBlockEnd κ n - eigBlockStart κ n

@[simp, grind =] theorem eigBlockStart_zero (κ : ℕ → ℝ) : eigBlockStart κ 0 = 0 := rfl
@[simp, grind =] theorem eigBlockStart_succ (κ : ℕ → ℝ) (n : ℕ) :
    eigBlockStart κ (n + 1) = eigBlockEnd κ n := rfl
theorem eigBlockEnd_def (κ : ℕ → ℝ) (n : ℕ) : eigBlockEnd κ n = eigBlockStart κ (n + 1) := rfl
theorem distinctEigval_def (κ : ℕ → ℝ) (n : ℕ) : distinctEigval κ n = κ (eigBlockStart κ n) := rfl
theorem eigMultiplicity_def (κ : ℕ → ℝ) (n : ℕ) :
    eigMultiplicity κ n = eigBlockEnd κ n - eigBlockStart κ n := rfl

private lemma eigBlockEnd_spec {κ : ℕ → ℝ} (htend : Tendsto κ atTop atTop) (n : ℕ) :
    eigBlockStart κ n < eigBlockEnd κ n ∧ κ (eigBlockStart κ n) < κ (eigBlockEnd κ n) ∧
      ∀ k, eigBlockStart κ n ≤ k → k < eigBlockEnd κ n → κ k ≤ κ (eigBlockStart κ n) := by
  classical
  have hex := exists_gt_of_tendsto_atTop htend (eigBlockStart κ n)
  rw [show eigBlockEnd κ n = Nat.find hex from by
    rw [eigBlockEnd_def, eigBlockStart]; exact dite_eq_left hex]
  have hspec := Nat.find_spec hex
  refine ⟨lt_of_le_of_ne hspec.1 fun heq ↦ lt_irrefl _ (by rw [← heq] at hspec; exact hspec.2),
    hspec.2, fun k hsk hkn ↦ not_lt.1 fun hlt ↦ Nat.find_min hex hkn ⟨hsk, hlt⟩⟩

theorem eigBlockStart_lt_eigBlockEnd {κ : ℕ → ℝ} (htend : Tendsto κ atTop atTop) (n : ℕ) :
    eigBlockStart κ n < eigBlockEnd κ n := (eigBlockEnd_spec htend n).1
theorem eigMultiplicity_pos {κ : ℕ → ℝ} (htend : Tendsto κ atTop atTop) (n : ℕ) :
    0 < eigMultiplicity κ n := Nat.sub_pos_of_lt (eigBlockStart_lt_eigBlockEnd htend n)
theorem strictMono_eigBlockStart {κ : ℕ → ℝ} (htend : Tendsto κ atTop atTop) :
    StrictMono (eigBlockStart κ) :=
  strictMono_nat_of_lt_succ fun n ↦ eigBlockStart_lt_eigBlockEnd htend n
theorem strictMono_eigBlockEnd {κ : ℕ → ℝ} (htend : Tendsto κ atTop atTop) :
    StrictMono (eigBlockEnd κ) := fun _ _ h ↦ strictMono_eigBlockStart htend (Nat.succ_lt_succ h)
theorem le_eigBlockStart {κ : ℕ → ℝ} (htend : Tendsto κ atTop atTop) (n : ℕ) :
    n ≤ eigBlockStart κ n := (strictMono_eigBlockStart htend).id_le n
theorem distinctEigval_zero_pos {κ : ℕ → ℝ} (hpos : 0 < κ 0) : 0 < distinctEigval κ 0 := hpos
theorem strictMono_distinctEigval {κ : ℕ → ℝ} (htend : Tendsto κ atTop atTop) :
    StrictMono (distinctEigval κ) :=
  strictMono_nat_of_lt_succ fun n ↦ (eigBlockEnd_spec htend n).2.1
theorem distinctEigval_pos {κ : ℕ → ℝ} (hpos : 0 < κ 0) (htend : Tendsto κ atTop atTop) (n : ℕ) :
    0 < distinctEigval κ n :=
  (distinctEigval_zero_pos hpos).trans_le
    ((strictMono_distinctEigval htend).monotone (Nat.zero_le n))
theorem tendsto_distinctEigval_atTop {κ : ℕ → ℝ} (hmono : Monotone κ)
    (htend : Tendsto κ atTop atTop) : Tendsto (distinctEigval κ) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ hmono (le_eigBlockStart htend n)) htend
theorem distinctEigval_le_of_le {κ : ℕ → ℝ} (hmono : Monotone κ) {n k : ℕ}
    (hk : eigBlockStart κ n ≤ k) : distinctEigval κ n ≤ κ k := hmono hk
theorem kappa_le_distinctEigval {κ : ℕ → ℝ} (hmono : Monotone κ)
    (htend : Tendsto κ atTop atTop) (n : ℕ) : κ n ≤ distinctEigval κ n :=
  hmono (le_eigBlockStart htend n)

theorem distinctEigval_eq_of_mem_Ico {κ : ℕ → ℝ} (hmono : Monotone κ)
    (htend : Tendsto κ atTop atTop) {n k : ℕ}
    (hk : k ∈ Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n)) : κ k = distinctEigval κ n := by
  rw [Finset.mem_Ico] at hk
  exact le_antisymm ((eigBlockEnd_spec htend n).2.2 k hk.1 hk.2) (hmono hk.1)
theorem eigBlockEnd_eq_of_spec {κ : ℕ → ℝ} (htend : Tendsto κ atTop atTop) {n m : ℕ}
    (hlt : eigBlockStart κ n < m)
    (heq : ∀ k, eigBlockStart κ n ≤ k → k < m → κ k ≤ κ (eigBlockStart κ n))
    (hgt : κ (eigBlockStart κ n) < κ m) : eigBlockEnd κ n = m := by
  rcases lt_trichotomy (eigBlockEnd κ n) m with h1 | h1 | h1
  · exfalso; exact (heq (eigBlockEnd κ n) (eigBlockStart_lt_eigBlockEnd htend n).le h1).not_gt
      (eigBlockEnd_spec htend n).2.1
  · exact h1
  · exfalso; exact ((eigBlockEnd_spec htend n).2.2 m hlt.le h1).not_gt hgt
theorem pairwise_disjoint_eigBlock {κ : ℕ → ℝ} (htend : Tendsto κ atTop atTop) :
    Pairwise fun m n ↦ Disjoint (Finset.Ico (eigBlockStart κ m) (eigBlockEnd κ m))
      (Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n)) := by
  intro m n hmn; rw [Finset.disjoint_left]; intro k hm hn; rw [Finset.mem_Ico] at hm hn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hle : eigBlockEnd κ m ≤ eigBlockStart κ n :=
      (strictMono_eigBlockStart htend).monotone (Nat.succ_le_of_lt hlt)
    dsimp only [eigBlockEnd] at hle hm; omega
  · have hle : eigBlockEnd κ n ≤ eigBlockStart κ m :=
      (strictMono_eigBlockStart htend).monotone (Nat.succ_le_of_lt hgt)
    dsimp only [eigBlockEnd] at hle hn; omega
theorem existsUnique_mem_eigBlock {κ : ℕ → ℝ} (htend : Tendsto κ atTop atTop) (k : ℕ) :
    ∃! n : ℕ, k ∈ Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n) := by
  classical
  have hex : ∃ n : ℕ, k < eigBlockEnd κ n :=
    ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (le_eigBlockStart htend (k + 1))⟩
  let n := Nat.find hex
  have hge : eigBlockStart κ n ≤ k := by
    cases hn : n with
    | zero => exact Nat.zero_le k
    | succ m => exact le_of_not_gt (Nat.find_min hex (by change m < n; rw [hn]; omega))
  refine ⟨n, Finset.mem_Ico.2 ⟨hge, Nat.find_spec hex⟩, fun m hm ↦ ?_⟩
  by_contra hne; exact Finset.disjoint_left.1 (pairwise_disjoint_eigBlock htend hne) hm
    (Finset.mem_Ico.2 ⟨hge, Nat.find_spec hex⟩)
theorem mem_eigBlock_iff {κ : ℕ → ℝ} (hmono : Monotone κ) (htend : Tendsto κ atTop atTop)
    {n k : ℕ} :
    k ∈ Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n) ↔ κ k = distinctEigval κ n := by
  refine ⟨distinctEigval_eq_of_mem_Ico hmono htend, fun hk ↦ ?_⟩
  obtain ⟨m, hm, -⟩ := existsUnique_mem_eigBlock htend k
  rwa [← (strictMono_distinctEigval htend).injective
    ((distinctEigval_eq_of_mem_Ico hmono htend hm).symm.trans hk)]
theorem summable_distinctEigval_rpow_neg_of_weyl {d : ℕ} (hd : 0 < d) {c₂ : ℝ} (hc₂ : 0 < c₂)
    {κ : ℕ → ℝ} (hmono : Monotone κ) (htend : Tendsto κ atTop atTop)
    (hweyl : ∀ k : ℕ, c₂ * (k + 1 : ℝ) ^ (2 / (d : ℝ)) ≤ κ k) {θ₁ : ℝ} (hθ₁ : (d : ℝ) / 2 < θ₁) :
    Summable (fun n : ℕ ↦ (distinctEigval κ n) ^ (-θ₁)) := by
  have hsum := summable_rpow_neg_of_weyl_lower_bound hd hc₂ hweyl hθ₁
  have h0 (n : ℕ) : 0 < κ n :=
    (mul_pos hc₂ (Real.rpow_pos_of_pos (by positivity) _)).trans_le (hweyl n)
  exact Summable.of_nonneg_of_le
    (fun n ↦ Real.rpow_nonneg ((h0 n).trans_le (kappa_le_distinctEigval hmono htend n)).le _)
    (fun n ↦ Real.rpow_le_rpow_of_nonpos (h0 n) (kappa_le_distinctEigval hmono htend n)
      (by have : 0 < θ₁ := lt_of_le_of_lt (by positivity) hθ₁; linarith)) hsum
private lemma hasSum_eigBlocks {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] [RegularSpace M] {κ : ℕ → ℝ} (htend : Tendsto κ atTop atTop) (g : ℕ → M)
    {a : M} (hg : HasSum g a) :
    HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n), g k) a := by
  classical
  let idx : ℕ → ℕ := fun k ↦ Nat.find (existsUnique_mem_eigBlock htend k).exists
  have hmem (k : ℕ) : k ∈ Finset.Ico (eigBlockStart κ (idx k)) (eigBlockEnd κ (idx k)) :=
    Nat.find_spec (existsUnique_mem_eigBlock htend k).exists
  refine ((Equiv.sigmaFiberEquiv idx).hasSum_iff.mpr hg).sigma fun n ↦ ?_
  let s := Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n)
  let e : (idx ⁻¹' {n}) ≃ s :=
    { toFun := fun p ↦ ⟨p.1, Finset.mem_Ico.2 <| by
        have hp : idx p.1 = n := p.2; simpa only [hp] using Finset.mem_Ico.1 (hmem p.1)⟩
      invFun := fun q ↦ ⟨q.1, (existsUnique_mem_eigBlock htend q.1).unique (hmem q.1) q.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine (e.hasSum_iff (f := fun q : s ↦ g q.1)).2 ?_
  rw [← Finset.sum_coe_sort s]; exact hasSum_fintype _

end EigenvalueGrouping

section SpectralProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (basis : HilbertBasis ℕ ℝ H) (κ : ℕ → ℝ)

/-- The orthonormal block of eigenvectors spanning the `n`-th eigenspace. -/
def eigvecBlock (n : ℕ) : Fin (eigMultiplicity κ n) → H :=
  fun j ↦ basis (eigBlockStart κ n + j.1)
/-- Finite-rank orthogonal spectral projection onto the `n`-th distinct-eigenvalue block. -/
def spectralProj (n : ℕ) : H →L[ℝ] H :=
  ∑ k ∈ Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n), (innerSL ℝ (basis k)).smulRight (basis k)
theorem spectralProj_apply (n : ℕ) (f : H) :
    spectralProj basis κ n f =
      ∑ k ∈ Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n), basis.repr f k • basis k := by
  simp only [spectralProj, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    HilbertBasis.repr_apply_apply]
@[simp, grind =]
theorem repr_spectralProj (n : ℕ) (f : H) (k : ℕ) :
    basis.repr (spectralProj basis κ n f) k =
      if k ∈ Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n) then basis.repr f k else 0 := by
  rw [basis.repr_apply_apply, spectralProj_apply, inner_sum]
  by_cases hk : k ∈ Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n)
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, basis.orthonormal.1 k, one_pow, mul_one]
    · intro j _ hjk; rw [inner_smul_right, basis.orthonormal.2 (Ne.symm hjk), mul_zero]
    · intro hnk; exact (hnk hk).elim
  · rw [ite_eq_right hk]; exact Finset.sum_eq_zero fun j hj ↦ by
      rw [inner_smul_right, basis.orthonormal.2 (ne_of_mem_of_not_mem hj hk).symm, mul_zero]
@[simp, grind =]
theorem spectralProj_basis (n k : ℕ) :
    spectralProj basis κ n (basis k) =
      if k ∈ Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n) then basis k else 0 := by
  classical
  apply basis.repr.injective; ext j
  by_cases hk : k ∈ Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n)
  · rw [ite_eq_left hk, repr_spectralProj]
    by_cases hj : j ∈ Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n)
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, basis.repr_self, lp.coeFn_single,
        Pi.single_eq_of_ne (ne_of_mem_of_not_mem hk hj).symm]
  · rw [ite_eq_right hk, map_zero, lp.coeFn_zero, Pi.zero_apply, repr_spectralProj]
    by_cases hj : j ∈ Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n)
    · rw [ite_eq_left hj, basis.repr_self, lp.coeFn_single,
        Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hk)]
    · rw [ite_eq_right hj]
theorem orthonormal_eigvecBlock (n : ℕ) : Orthonormal ℝ (eigvecBlock basis κ n) :=
  basis.orthonormal.comp (fun j : Fin (eigMultiplicity κ n) ↦ eigBlockStart κ n + j.1)
    fun _ _ h ↦ Fin.ext (Nat.add_left_cancel h)
theorem spectralProj_apply_eq_eigvecBlock (n : ℕ) (f : H) :
    spectralProj basis κ n f =
      ∑ j : Fin (eigMultiplicity κ n),
        ⟪eigvecBlock basis κ n j, f⟫_ℝ • eigvecBlock basis κ n j := by
  rw [spectralProj_apply]; let s := eigBlockStart κ n
  have heq : Finset.Ico s (eigBlockEnd κ n) =
      (Finset.univ : Finset (Fin (eigMultiplicity κ n))).image (fun j ↦ s + j.1) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨k - s, by rw [eigMultiplicity_def]; exact Nat.sub_lt_sub_right h1 h2⟩,
      Nat.add_sub_cancel' h1⟩, fun ⟨j, hj⟩ ↦ ⟨?_, ?_⟩⟩
    · subst hj; exact Nat.le_add_right _ _
    · have hjlt : j.1 < eigBlockEnd κ n - s := by simpa [eigMultiplicity_def, s] using j.isLt
      rw [← hj]; exact Nat.add_lt_of_lt_sub' hjlt
  rw [heq, Finset.sum_image]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp only [eigvecBlock, basis.repr_apply_apply, s]
  · intro a _ b _ hab; exact Fin.ext (Nat.add_left_cancel hab)
@[simp] theorem spectralProj_comp_self (n : ℕ) :
    spectralProj basis κ n ∘L spectralProj basis κ n = spectralProj basis κ n := by
  ext1 f; apply basis.repr.injective; ext k
  simp only [ContinuousLinearMap.comp_apply, repr_spectralProj]; split_ifs <;> rfl
@[simp] theorem spectralProj_spectralProj_self (n : ℕ) (f : H) :
    spectralProj basis κ n (spectralProj basis κ n f) = spectralProj basis κ n f :=
  DFunLike.congr_fun (spectralProj_comp_self basis κ n) f
@[simp] theorem adjoint_spectralProj [CompleteSpace H] (n : ℕ) :
    (spectralProj basis κ n).adjoint = spectralProj basis κ n := by
  ext1 f; apply ext_inner_left ℝ; intro g; rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [spectralProj_apply, inner_sum, sum_inner, inner_smul_right, inner_smul_left,
    starRingEnd_apply, star_trivial, basis.repr_apply_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm g (basis k)]; ring
theorem inner_spectralProj_left [CompleteSpace H] (n : ℕ) (f g : H) :
    ⟪spectralProj basis κ n f, g⟫_ℝ = ⟪f, spectralProj basis κ n g⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_spectralProj]
theorem spectralProj_comp_of_ne (htend : Tendsto κ atTop atTop) {m n : ℕ} (hmn : m ≠ n) :
    spectralProj basis κ m ∘L spectralProj basis κ n = 0 := by
  ext1 f; apply basis.repr.injective; ext k
  simp only [ContinuousLinearMap.comp_apply, zero_apply, repr_spectralProj, map_zero,
    lp.coeFn_zero, Pi.zero_apply]
  by_cases hkm : k ∈ Finset.Ico (eigBlockStart κ m) (eigBlockEnd κ m)
  · rw [ite_eq_left hkm, ite_eq_right
      (Finset.disjoint_left.1 (pairwise_disjoint_eigBlock htend hmn) hkm)]
  · rw [ite_eq_right hkm]
theorem spectralProj_spectralProj_of_ne (htend : Tendsto κ atTop atTop) {m n : ℕ} (hmn : m ≠ n)
    (f : H) : spectralProj basis κ m (spectralProj basis κ n f) = 0 :=
  DFunLike.congr_fun (spectralProj_comp_of_ne basis κ htend hmn) f
theorem inner_spectralProj_of_ne [CompleteSpace H] (htend : Tendsto κ atTop atTop) {m n : ℕ}
    (hmn : m ≠ n) (f g : H) : ⟪spectralProj basis κ m f, spectralProj basis κ n g⟫_ℝ = 0 := by
  rw [inner_spectralProj_left, spectralProj_spectralProj_of_ne basis κ htend hmn, inner_zero_right]
theorem hasFiniteRange_spectralProj (n : ℕ) :
    (spectralProj basis κ n : H →ₗ[ℝ] H).HasFiniteRange := by
  classical
  rw [LinearMap.hasFiniteRange_iff_range]
  have hrange : LinearMap.range (spectralProj basis κ n : H →ₗ[ℝ] H) =
      Submodule.span ℝ
        ((Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n)).image basis : Set H) := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩; change spectralProj basis κ n f ∈ _; rw [spectralProj_apply]
      exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hk)))
    · rw [Submodule.span_le]; intro x hx
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨k, hk, rfl⟩
      exact ⟨basis k, by
        change spectralProj basis κ n (basis k) = _; rw [spectralProj_basis, ite_eq_left hk]⟩
  rw [hrange]; exact Submodule.fg_span (Finset.finite_toSet _)
theorem norm_sq_spectralProj_eq_sum (n : ℕ) (f : H) :
    ‖spectralProj basis κ n f‖ ^ 2 =
      ∑ k ∈ Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n), (basis.repr f k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, spectralProj_apply, sum_inner]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_sum, Finset.sum_eq_single k]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, basis.orthonormal.1 k, one_pow, mul_one, sq]
  · intro j _ hjk; rw [inner_smul_right, basis.orthonormal.2 hjk.symm, mul_zero]
  · intro hnk; exact (hnk hk).elim
/-- Unconditional orthogonal decomposition `f = ∑' n, spectralProj basis κ n f`. -/
theorem hasSum_spectralProj (htend : Tendsto κ atTop atTop) (f : H) :
    HasSum (fun n : ℕ ↦ spectralProj basis κ n f) f := by
  simpa only [← spectralProj_apply] using hasSum_eigBlocks htend _ (basis.hasSum_repr f)
/-- Grouped Parseval identity `‖f‖² = ∑' n, ‖spectralProj basis κ n f‖²`. -/
theorem hasSum_norm_sq_spectralProj (htend : Tendsto κ atTop atTop) (f : H) :
    HasSum (fun n : ℕ ↦ ‖spectralProj basis κ n f‖ ^ 2) (‖f‖ ^ 2) := by
  have hbase : HasSum (fun k : ℕ ↦ (basis.repr f k) ^ 2) (‖f‖ ^ 2) :=
    (basis.hasSum_norm_sq_inner f).congr_fun fun k ↦ by
      rw [basis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  simpa only [← norm_sq_spectralProj_eq_sum] using hasSum_eigBlocks htend _ hbase

end SpectralProjections

section SpectralProjW1p0

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

section
variable (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))))
  (u : ℕ → W1p0 mu Omega 2) (κ : ℕ → ℝ)

/-- Continuous spectral projection lifting into `W^{1,2}_0(Ω)` along a Dirichlet eigenbasis. -/
def spectralProjW1p0 (n : ℕ) :
    Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) →L[ℝ] W1p0 mu Omega 2 :=
  ∑ k ∈ Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n), (innerSL ℝ (basis k)).smulRight (u k)
theorem spectralProjW1p0_apply (n : ℕ)
    (f : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))) :
    spectralProjW1p0 basis u κ n f =
      ∑ k ∈ Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n), basis.repr f k • u k := by
  simp only [spectralProjW1p0, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    HilbertBasis.repr_apply_apply]
end

@[simp, grind =]
theorem value_spectralProjW1p0
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))))
    {u : ℕ → W1p0 mu Omega 2} (hval : ∀ k, W1p.value (u k : W1p mu Omega 2) = basis k)
    (κ : ℕ → ℝ) (n : ℕ) (f : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))) :
    W1p.value ((spectralProjW1p0 basis u κ n f : W1p0 mu Omega 2) : W1p mu Omega 2) =
      spectralProj basis κ n f := by
  rw [spectralProjW1p0_apply, spectralProj_apply, ← W1p0.valueL_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, W1p0.valueL_apply, hval k]
private lemma energyFormH1_sum_left
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤
      (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))))
    (s : Finset ℕ) (α : ℕ → ℝ) (u : ℕ → W1p0 mu Omega 2) (v : W1p0 mu Omega 2) :
    energyFormH1 a b c ((∑ k ∈ s, α k • u k : W1p0 mu Omega 2) : W1p mu Omega 2)
        (v : W1p mu Omega 2) =
      ∑ k ∈ s, α k * energyFormH1 a b c (u k : W1p mu Omega 2) (v : W1p mu Omega 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Submodule.coe_add, SetLike.val_smul,
      energyFormH1_add_left hcoeff, energyFormH1_smul_left, ih]
/-- The lifted spectral block `spectralProjW1p0 basis u κ n f` satisfies the weak eigenfunction
equation with eigenvalue `distinctEigval κ n`. -/
theorem energyFormH1_spectralProjW1p0
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤
      (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))))
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))))}
    {u : ℕ → W1p0 mu Omega 2} {κ : ℕ → ℝ} (hmono : Monotone κ) (htend : Tendsto κ atTop atTop)
    (hval : ∀ k, W1p.value (u k : W1p mu Omega 2) = basis k)
    (heig : ∀ (k : ℕ) (v : W1p0 mu Omega 2),
      energyFormH1 a b c (u k : W1p mu Omega 2) (v : W1p mu Omega 2) =
        κ k * ⟪W1p.value (u k : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ)
    (n : ℕ) (f : Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))))
    (v : W1p0 mu Omega 2) :
    energyFormH1 a b c ((spectralProjW1p0 basis u κ n f : W1p0 mu Omega 2) : W1p mu Omega 2)
        (v : W1p mu Omega 2) =
      distinctEigval κ n * ⟪spectralProj basis κ n f, W1p.value (v : W1p mu Omega 2)⟫_ℝ := by
  rw [spectralProjW1p0_apply, energyFormH1_sum_left hcoeff, spectralProj_apply, sum_inner,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [heig k v, hval k, distinctEigval_eq_of_mem_Ico hmono htend hk, inner_smul_left,
    starRingEnd_apply, star_trivial]; ring

end SpectralProjW1p0

section SpectralPowers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H)

/-- Fractional spectral power `∑' k, (κ k) ^ γ • (b.repr f k • b k)` associated to `b` and `κ`. -/
def spectralPower (κ : ℕ → ℝ) (γ : ℝ) (f : H) : H := ∑' k : ℕ, (κ k) ^ γ • (b.repr f k • b k)
theorem spectralPower_def (κ : ℕ → ℝ) (γ : ℝ) (f : H) :
    spectralPower b κ γ f = ∑' k : ℕ, (κ k) ^ γ • (b.repr f k • b k) := rfl
theorem memHilbertScale_of_nonpos {κ : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hlow : ∀ k, c ≤ κ k)
    {γ : ℝ} (hγ : γ ≤ 0) (f : H) : b.MemHilbertScale κ γ f :=
  (b.memHilbertScale_zero_exp κ f).mono hc hlow hγ
private lemma rpow_sq_eq {x : ℝ} (hx : 0 ≤ x) (γ : ℝ) : (x ^ γ) ^ 2 = x ^ (2 * γ) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx, mul_comm γ 2]
theorem hasSum_spectralPower {κ : ℕ → ℝ} (hκ : ∀ k, 0 ≤ κ k) {γ : ℝ} {f : H}
    (hf : b.MemHilbertScale κ γ f) :
    HasSum (fun k : ℕ ↦ (κ k) ^ γ • (b.repr f k • b k)) (spectralPower b κ γ f) := by
  have hm : Memℓp (fun k ↦ (κ k) ^ γ * b.repr f k) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    exact hf.congr fun k ↦ by simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs,
      sq_abs, mul_pow, rpow_sq_eq (hκ k) γ]
  let y : H := b.repr.symm ⟨fun k ↦ (κ k) ^ γ * b.repr f k, hm⟩
  have hy : HasSum (fun k : ℕ ↦ (κ k) ^ γ • (b.repr f k • b k)) y := by
    refine (b.hasSum_repr y).congr_fun fun k ↦ ?_
    rw [show b.repr y k = (κ k) ^ γ * b.repr f k from by
      rw [show b.repr y = ⟨fun j ↦ (κ j) ^ γ * b.repr f j, hm⟩ from b.repr.apply_symm_apply _],
      smul_smul]
  rwa [spectralPower_def, hy.tsum_eq]
theorem summable_spectralPower {κ : ℕ → ℝ} (hκ : ∀ k, 0 ≤ κ k) {γ : ℝ} {f : H}
    (hf : b.MemHilbertScale κ γ f) : Summable (fun k : ℕ ↦ (κ k) ^ γ • (b.repr f k • b k)) :=
  (hasSum_spectralPower b hκ hf).summable
theorem hasSum_spectralPower_of_nonpos {κ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hlow : ∀ k, c ≤ κ k) {γ : ℝ} (hγ : γ ≤ 0) (f : H) :
    HasSum (fun k : ℕ ↦ (κ k) ^ γ • (b.repr f k • b k)) (spectralPower b κ γ f) :=
  hasSum_spectralPower b (fun k ↦ (hc.trans_le (hlow k)).le)
    (memHilbertScale_of_nonpos b hc hlow hγ f)
@[simp, grind =]
theorem repr_spectralPower {κ : ℕ → ℝ} (hκ : ∀ k, 0 ≤ κ k) {γ : ℝ} {f : H}
    (hf : b.MemHilbertScale κ γ f) (k : ℕ) :
    b.repr (spectralPower b κ γ f) k = (κ k) ^ γ * b.repr f k := by
  have hsum := ((innerSL ℝ (b k)).hasSum (hasSum_spectralPower b hκ hf))
  simp only [innerSL_apply_apply] at hsum; rw [← b.repr_apply_apply] at hsum
  refine hsum.unique ?_; convert hasSum_ite_eq k ((κ k) ^ γ * b.repr f k) using 1
  ext j; simp only [inner_smul_right]; by_cases hjk : j = k
  · subst hjk; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]
  · rw [ite_eq_right hjk, b.orthonormal.2 (Ne.symm hjk), mul_zero, mul_zero]
@[simp] theorem spectralPower_zero (κ : ℕ → ℝ) (γ : ℝ) : spectralPower b κ γ 0 = 0 := by
  simp [spectralPower_def]
@[simp] theorem spectralPower_zero_exp (κ : ℕ → ℝ) (f : H) : spectralPower b κ 0 f = f := by
  simp only [spectralPower_def, Real.rpow_zero, one_smul]; exact (b.hasSum_repr f).tsum_eq
@[simp] theorem spectralPower_basis (κ : ℕ → ℝ) (γ : ℝ) (k : ℕ) :
    spectralPower b κ γ (b k) = (κ k) ^ γ • b k := by
  classical
  rw [spectralPower_def, tsum_eq_single k]
  · simp [b.repr_self]
  · intro j hjk; simp [b.repr_self, Pi.single_eq_of_ne hjk]
theorem spectralPower_add {κ : ℕ → ℝ} (hκ : ∀ k, 0 ≤ κ k) {γ : ℝ} {f g : H}
    (hf : b.MemHilbertScale κ γ f) (hg : b.MemHilbertScale κ γ g) :
    spectralPower b κ γ (f + g) = spectralPower b κ γ f + spectralPower b κ γ g := by
  have hfg := b.memHilbertScale_add κ γ hf hg; apply b.repr.injective; ext k
  rw [map_add, lp.coeFn_add, Pi.add_apply, repr_spectralPower b hκ hfg k,
    repr_spectralPower b hκ hf k, repr_spectralPower b hκ hg k, map_add, lp.coeFn_add,
    Pi.add_apply, mul_add]
theorem spectralPower_smul (κ : ℕ → ℝ) (γ r : ℝ) (f : H) :
    spectralPower b κ γ (r • f) = r • spectralPower b κ γ f := by
  by_cases hr : r = 0
  · subst hr; simp
  rw [spectralPower_def, spectralPower_def]
  have hterm : (fun k : ℕ ↦ (κ k) ^ γ • (b.repr (r • f) k • b k)) =
      fun k ↦ r • ((κ k) ^ γ • (b.repr f k • b k)) := by
    ext k; simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_smul]; congr 1; ring
  rw [hterm]; by_cases hsum : Summable (fun k : ℕ ↦ (κ k) ^ γ • (b.repr f k • b k))
  · exact hsum.tsum_const_smul r
  · have hns : ¬ Summable (fun k : ℕ ↦ r • ((κ k) ^ γ • (b.repr f k • b k))) := fun hs ↦
      hsum ((hs.const_smul r⁻¹).congr fun k ↦ by rw [smul_smul, inv_mul_cancel₀ hr, one_smul])
    rw [tsum_eq_zero_of_not_summable hns, tsum_eq_zero_of_not_summable hsum, smul_zero]
theorem spectralPower_neg (κ : ℕ → ℝ) (γ : ℝ) (f : H) :
    spectralPower b κ γ (-f) = -spectralPower b κ γ f := by
  simpa using spectralPower_smul b κ γ (-1) f
theorem inner_spectralPower {κ : ℕ → ℝ} (hκ : ∀ k, 0 ≤ κ k) {γ : ℝ} {f : H}
    (hf : b.MemHilbertScale κ γ f) (g : H) :
    ⟪g, spectralPower b κ γ f⟫_ℝ = ∑' k : ℕ, (κ k) ^ γ * b.repr g k * b.repr f k := by
  have hp := b.hasSum_inner_mul_inner g (spectralPower b κ γ f)
  have hcongr : (fun k ↦ ⟪g, b k⟫_ℝ * ⟪b k, spectralPower b κ γ f⟫_ℝ) =
      fun k ↦ (κ k) ^ γ * b.repr g k * b.repr f k := by
    ext k; rw [real_inner_comm (b k) g, ← b.repr_apply_apply, ← b.repr_apply_apply,
      repr_spectralPower b hκ hf k]; ring
  rw [hcongr] at hp; exact hp.tsum_eq.symm
theorem inner_spectralPower_comm {κ : ℕ → ℝ} (hκ : ∀ k, 0 ≤ κ k) {γ : ℝ}
    {f g : H} (hf : b.MemHilbertScale κ γ f) (hg : b.MemHilbertScale κ γ g) :
    ⟪g, spectralPower b κ γ f⟫_ℝ = ⟪spectralPower b κ γ g, f⟫_ℝ := by
  rw [real_inner_comm f (spectralPower b κ γ g), inner_spectralPower b hκ hf g,
    inner_spectralPower b hκ hg f]; exact tsum_congr fun k ↦ by ring
theorem norm_spectralPower_sq {κ : ℕ → ℝ} (hκ : ∀ k, 0 ≤ κ k) {γ : ℝ} {f : H}
    (hf : b.MemHilbertScale κ γ f) :
    ‖spectralPower b κ γ f‖ ^ 2 = ∑' k : ℕ, (κ k) ^ (2 * γ) * (b.repr f k) ^ 2 := by
  rw [← b.tsum_norm_sq_inner (spectralPower b κ γ f)]; exact tsum_congr fun k ↦ by
    rw [← b.repr_apply_apply, repr_spectralPower b hκ hf k, Real.norm_eq_abs, sq_abs, mul_pow,
      rpow_sq_eq (hκ k) γ]
theorem memHilbertScale_spectralPower_iff {κ : ℕ → ℝ} (hκ : ∀ k, 0 < κ k)
    {α β : ℝ} {f : H} (hf : b.MemHilbertScale κ β f) :
    b.MemHilbertScale κ α (spectralPower b κ β f) ↔ b.MemHilbertScale κ (α + β) f := by
  simp only [HilbertBasis.memHilbertScale_def]; exact summable_congr fun k ↦ by
    rw [repr_spectralPower b (fun j ↦ (hκ j).le) hf k, mul_pow, ← mul_assoc,
      rpow_sq_eq (hκ k).le β, ← Real.rpow_add (hκ k)]; congr 2; ring
theorem spectralPower_comp {κ : ℕ → ℝ} (hκ : ∀ k, 0 < κ k) {α β : ℝ} {f : H}
    (hfβ : b.MemHilbertScale κ β f) (hfαβ : b.MemHilbertScale κ (α + β) f) :
    spectralPower b κ α (spectralPower b κ β f) = spectralPower b κ (α + β) f := by
  have hfα := (memHilbertScale_spectralPower_iff b hκ hfβ).2 hfαβ
  apply b.repr.injective; ext k
  rw [repr_spectralPower b (fun j ↦ (hκ j).le) hfα k,
    repr_spectralPower b (fun j ↦ (hκ j).le) hfβ k,
    repr_spectralPower b (fun j ↦ (hκ j).le) hfαβ k, ← mul_assoc, ← Real.rpow_add (hκ k)]
theorem spectralProj_spectralPower {κ : ℕ → ℝ} (hκ : ∀ k, 0 ≤ κ k)
    (hmono : Monotone κ) (htend : Tendsto κ atTop atTop) {γ : ℝ} {f : H}
    (hf : b.MemHilbertScale κ γ f) (n : ℕ) :
    spectralProj b κ n (spectralPower b κ γ f) =
      (distinctEigval κ n) ^ γ • spectralProj b κ n f := by
  apply b.repr.injective; ext k
  simp only [repr_spectralProj, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hk : k ∈ Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n)
  · rw [ite_eq_left hk, ite_eq_left hk, repr_spectralPower b hκ hf k,
      distinctEigval_eq_of_mem_Ico hmono htend hk]
  · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]
theorem spectralPower_spectralProj {κ : ℕ → ℝ} (hκ : ∀ k, 0 ≤ κ k)
    (hmono : Monotone κ) (htend : Tendsto κ atTop atTop) (γ : ℝ) (f : H) (n : ℕ) :
    spectralPower b κ γ (spectralProj b κ n f) =
      (distinctEigval κ n) ^ γ • spectralProj b κ n f := by
  have hfin : b.MemHilbertScale κ γ (spectralProj b κ n f) := by
    rw [HilbertBasis.memHilbertScale_def]
    exact summable_of_ne_finset_zero (s := Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n))
      fun k hk ↦ by rw [repr_spectralProj, ite_eq_right hk, zero_pow two_ne_zero, mul_zero]
  apply b.repr.injective; ext k
  simp only [repr_spectralPower b hκ hfin k, repr_spectralProj, map_smul, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  by_cases hk : k ∈ Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n)
  · rw [ite_eq_left hk, distinctEigval_eq_of_mem_Ico hmono htend hk]
  · rw [ite_eq_right hk, mul_zero, mul_zero]
private lemma tsum_eigBlock_weighted {κ : ℕ → ℝ} (hmono : Monotone κ)
    (htend : Tendsto κ atTop atTop) (γ : ℝ) (f : H) (n : ℕ) :
    ∑' i : (Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n) : Set ℕ),
        (κ i.1) ^ (2 * γ) * (b.repr f i.1) ^ 2 =
      (distinctEigval κ n) ^ (2 * γ) * ‖spectralProj b κ n f‖ ^ 2 := by
  let s := Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n)
  have heq : (∑' i : (s : Set ℕ), (κ i.1) ^ (2 * γ) * (b.repr f i.1) ^ 2) =
      ∑ k ∈ s, (κ k) ^ (2 * γ) * (b.repr f k) ^ 2 :=
    (Finset.hasSum s (fun k ↦ (κ k) ^ (2 * γ) * (b.repr f k) ^ 2)).tsum_eq
  rw [heq, norm_sq_spectralProj_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [distinctEigval_eq_of_mem_Ico hmono htend hk]
theorem memHilbertScale_iff_summable_spectralProj {κ : ℕ → ℝ} (hpos : 0 < κ 0) (hmono : Monotone κ)
    (htend : Tendsto κ atTop atTop) (γ : ℝ) (f : H) :
    b.MemHilbertScale κ γ f ↔
      Summable (fun n : ℕ ↦ (distinctEigval κ n) ^ (2 * γ) * ‖spectralProj b κ n f‖ ^ 2) := by
  rw [HilbertBasis.memHilbertScale_def]
  have hκ_pos (k : ℕ) : 0 < κ k := hpos.trans_le (hmono (Nat.zero_le k))
  let s : ℕ → Set ℕ := fun n ↦ (Finset.Ico (eigBlockStart κ n) (eigBlockEnd κ n) : Set ℕ)
  have hnn : 0 ≤ fun k ↦ (κ k) ^ (2 * γ) * (b.repr f k) ^ 2 := fun k ↦
    mul_nonneg (Real.rpow_nonneg (hκ_pos k).le _) (sq_nonneg _)
  rw [summable_partition hnn (existsUnique_mem_eigBlock htend)]
  refine ⟨fun ⟨_, hs⟩ ↦ hs.congr fun n ↦ tsum_eigBlock_weighted b hmono htend γ f n,
    fun h ↦ ⟨fun n ↦ ?_, h.congr fun n ↦ (tsum_eigBlock_weighted b hmono htend γ f n).symm⟩⟩
  have : Finite (s n) := (Finset.finite_toSet _).to_subtype; exact Summable.of_finite
theorem hilbertScaleNorm_sq_eq_tsum_spectralProj {κ : ℕ → ℝ} (hpos : 0 < κ 0) (hmono : Monotone κ)
    (htend : Tendsto κ atTop atTop) (γ : ℝ) (f : H) :
    (b.hilbertScaleNorm κ γ f) ^ 2 =
      ∑' n : ℕ, (distinctEigval κ n) ^ (2 * γ) * ‖spectralProj b κ n f‖ ^ 2 := by
  have hκ_pos (k : ℕ) : 0 < κ k := hpos.trans_le (hmono (Nat.zero_le k))
  have hnn (k : ℕ) : 0 ≤ (κ k) ^ (2 * γ) * (b.repr f k) ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (hκ_pos k).le _) (sq_nonneg _)
  rw [HilbertBasis.hilbertScaleNorm_def, Real.sq_sqrt (tsum_nonneg hnn)]
  by_cases hf : b.MemHilbertScale κ γ f
  · exact (hasSum_eigBlocks htend _ hf.hasSum).tsum_eq.symm.trans <| tsum_congr fun n ↦ by
      rw [norm_sq_spectralProj_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [distinctEigval_eq_of_mem_Ico hmono htend hk]
  · have hns : ¬ Summable
        (fun n : ℕ ↦ (distinctEigval κ n) ^ (2 * γ) * ‖spectralProj b κ n f‖ ^ 2) :=
      mt (memHilbertScale_iff_summable_spectralProj b hpos hmono htend γ f).2 hf
    rw [tsum_eq_zero_of_not_summable hf, tsum_eq_zero_of_not_summable hns]
theorem spectralPower_eq_powerEquiv_val {κ : ℕ → ℝ} (heig : ∀ k, 0 < κ k)
    {c γ : ℝ} (hc : 0 < c) (hlow : ∀ k, c ≤ κ k) (hγ : 0 ≤ γ) (u : b.HilbertScale κ heig γ) :
    spectralPower b κ γ u.val =
      (HilbertBasis.HilbertScale.powerEquiv b κ heig hc hlow (p := 0) (r := γ) (le_refl 0)
        (by linarith) ⟨u.val, by rw [zero_add]; exact u.mem⟩).val := by
  apply b.repr.injective; ext k
  rw [repr_spectralPower b (fun j ↦ (heig j).le) u.mem k,
    HilbertBasis.HilbertScale.repr_powerEquiv_apply]
theorem spectralPower_eq_powerEquiv_symm_val {κ : ℕ → ℝ} (heig : ∀ k, 0 < κ k)
    {c γ : ℝ} (hc : 0 < c) (hlow : ∀ k, c ≤ κ k) (hγ : γ ≤ 0) (f : H) :
    spectralPower b κ γ f =
      ((HilbertBasis.HilbertScale.powerEquiv b κ heig hc hlow (le_refl 0)
        (by linarith : 0 ≤ 0 + (-γ))).symm ⟨f, b.memHilbertScale_zero_exp κ f⟩).val := by
  apply b.repr.injective; ext k
  rw [repr_spectralPower b (fun j ↦ (heig j).le) (memHilbertScale_of_nonpos b hc hlow hγ f) k,
    HilbertBasis.HilbertScale.repr_powerEquiv_symm_apply]; simp

end SpectralPowers

/-! ### 4. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive PDE Weyl witness**: on `(0, π)² ⊆ ℝ²` for `-Δ + 1` (`a = 1`, `c = -1`). -/
theorem dirichletWeylBound_openBox_zero_pi_witness :
    let Q := openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ Real.pi)
    (∃ (basis : HilbertBasis ℕ ℝ
          (Lp ℝ 2 (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin 2))))))
        (κ : ℕ → ℝ) (u : ℕ → W1p0 volume Q 2),
        0 < κ 0 ∧ Monotone κ ∧ Tendsto κ atTop atTop ∧
        (∀ k, W1p.value (u k : W1p volume Q 2) = basis k) ∧
        (∃ c₂ > 0, ∀ k : ℕ, c₂ * (k + 1 : ℝ) ^ (2 / (2 : ℝ)) ≤ κ k) ∧
        Summable (fun k : ℕ ↦ (κ k) ^ (-(3 / 2 : ℝ)))) ∧
      dirichletVariationalEigenvalue Q 1 = 2 := by
  intro Q
  have h1 := uniformlyEllipticOn_const_one_one (n := Fin 2) (Q : Set (EuclideanSpace ℝ (Fin 2)))
  have hc : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (-1 : ℝ)) ⊤
      (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin 2)))) := memLp_top_const (-1 : ℝ)
  obtain ⟨basis, κ, u, hpos0, hmono, htend, hval, _, hc₂, hsum⟩ :=
    exists_hilbertBasis_nat_isDirichletEigenvalue_weyl_bound (isBounded_openBox _ _)
      ((nonempty_openBox_iff _ _).2 fun _ ↦ Real.pi_pos) h1 aestronglyMeasurable_const
      (fun _ _ ↦ Matrix.isSymm_one) hc (Eventually.of_forall fun _ ↦ by norm_num)
  refine ⟨⟨basis, κ, u, hpos0, hmono, htend, hval, hc₂, hsum (3 / 2 : ℝ) (by norm_num)⟩, ?_⟩
  have h0 : (fun _ : Fin 2 ↦ (0 : ℝ)) = ![0, 0] := by ext i; fin_cases i <;> rfl
  have hpi : (fun _ : Fin 2 ↦ Real.pi) = ![Real.pi, Real.pi] := by ext i; fin_cases i <;> rfl
  dsimp only [Q]; rw [openBox_eq_boxDomain, h0, hpi,
    dirichletVariationalEigenvalue_rect_one Real.pi_pos Real.pi_pos]
  simp only [sub_zero, div_self Real.pi_ne_zero, one_pow]; norm_num

/-- **Positive grouping witness** on `2, 2, 5, 5, 5, 6, 7, ...`. -/
theorem eigBlock_repeated_sequence_witness :
    let κ₀ : ℕ → ℝ := fun k ↦ if k < 2 then 2 else if k < 5 then 5 else (k : ℝ) + 1
    eigBlockStart κ₀ 0 = 0 ∧ eigBlockEnd κ₀ 0 = 2 ∧
      distinctEigval κ₀ 0 = 2 ∧ eigMultiplicity κ₀ 0 = 2 ∧
      eigBlockStart κ₀ 1 = 2 ∧ eigBlockEnd κ₀ 1 = 5 ∧
      distinctEigval κ₀ 1 = 5 ∧ eigMultiplicity κ₀ 1 = 3 ∧
      spectralProj HilbertBasis.stdL2Basis κ₀ 0 (HilbertBasis.stdL2Basis 1) =
        HilbertBasis.stdL2Basis 1 ∧
      spectralProj HilbertBasis.stdL2Basis κ₀ 1 (HilbertBasis.stdL2Basis 1) = 0 ∧
      spectralPower HilbertBasis.stdL2Basis κ₀ (-1) (HilbertBasis.stdL2Basis 2) =
        (5 : ℝ)⁻¹ • HilbertBasis.stdL2Basis 2 := by
  intro κ₀
  have hmono : Monotone κ₀ := fun a b hab ↦ by
    have h2 (n : ℕ) (hn : ¬ n < 2) : (2 : ℝ) ≤ (n : ℝ) + 1 :=
      le_trans (by exact_mod_cast (by omega : 2 ≤ n)) (le_add_of_nonneg_right zero_le_one)
    have h5 (n : ℕ) (hn : ¬ n < 5) : (5 : ℝ) ≤ (n : ℝ) + 1 :=
      le_trans (by exact_mod_cast (by omega : 5 ≤ n)) (le_add_of_nonneg_right zero_le_one)
    dsimp only [κ₀]; split_ifs with ha2 hb2 hb5 ha5 hb2' hb5'
    · exact le_rfl
    · norm_num
    · exact h2 b (by omega)
    · exfalso; omega
    · exact le_rfl
    · exact h5 b hb5'
    · exfalso; omega
    · exfalso; omega
    · exact_mod_cast Nat.add_le_add_right hab 1
  have htend : Tendsto κ₀ atTop atTop :=
    tendsto_atTop_mono' atTop (by
      filter_upwards [eventually_ge_atTop (5 : ℕ)] with k hk
      dsimp only [κ₀]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hs0 : eigBlockStart κ₀ 0 = 0 := rfl
  have he0 : eigBlockEnd κ₀ 0 = 2 := eigBlockEnd_eq_of_spec htend (n := 0) (m := 2) (by omega)
    (fun k _ hk2 ↦ by dsimp [κ₀]; rw [ite_eq_left hk2]) (by norm_num [κ₀])
  have hs1 : eigBlockStart κ₀ 1 = 2 := he0
  have he1 : eigBlockEnd κ₀ 1 = 5 := eigBlockEnd_eq_of_spec htend (n := 1) (m := 5) (by omega)
    (fun k hk2 hk5 ↦ by
      rw [hs1] at hk2 ⊢; dsimp [κ₀]; rw [ite_eq_right (by omega), ite_eq_left hk5])
    (by rw [hs1]; norm_num [κ₀])
  refine ⟨hs0, he0, by rw [distinctEigval_def, hs0]; norm_num [κ₀],
    by rw [eigMultiplicity_def, hs0, he0], hs1, he1, by rw [distinctEigval_def, hs1]; norm_num [κ₀],
    by rw [eigMultiplicity_def, hs1, he1],
    by rw [spectralProj_basis, ite_eq_left (Finset.mem_Ico.2 ⟨by omega, by omega⟩)],
    by rw [spectralProj_basis, ite_eq_right (by rw [Finset.mem_Ico, hs1, he1]; omega)],
    by rw [spectralPower_basis, show κ₀ 2 = 5 by norm_num [κ₀], Real.rpow_neg_one]⟩

/-- **Sharpness witness at the critical Weyl exponent `θ₁ = d / 2` in `d = 2`**: on `(0, π)²`,
the Dirichlet Laplacian eigenvalues fail to be `(-1)`-power summable at `θ₁ = 2 / 2 = 1`. -/
theorem not_summable_openBoxDirichletEigenvalue_inv_finTwo (e : ℕ ≃ (Fin 2 → ℕ)) :
    ¬ Summable (fun k : ℕ ↦
      (openBoxDirichletEigenvalue (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ Real.pi) (e k)) ^
        (-(1 : ℝ))) := by
  intro hsum
  let ev := openBoxDirichletEigenvalue (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ Real.pi)
  have hsum_m : Summable (fun m : Fin 2 → ℕ ↦ (ev m) ^ (-(1 : ℝ))) := (e.summable_iff).1 hsum
  let C : ℝ := ∑' m : Fin 2 → ℕ, (ev m) ^ (-(1 : ℝ))
  let block : ℕ → Finset (Fin 2 → ℕ) := fun r ↦
    Fintype.piFinset fun _ : Fin 2 ↦ Finset.Ico (2 ^ r) (2 ^ (r + 1))
  have hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (block r₁) (block r₂) := by
    intro r₁ r₂ hr; rw [Finset.disjoint_left]; intro m hm₁ hm₂
    dsimp only [block] at hm₁ hm₂; rw [Fintype.mem_piFinset] at hm₁ hm₂
    have h0₁ := Finset.mem_Ico.1 (hm₁ 0); have h0₂ := Finset.mem_Ico.1 (hm₂ 0)
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · have := Nat.pow_le_pow_right (n := 2) (by norm_num) hlt; omega
    · have := Nat.pow_le_pow_right (n := 2) (by norm_num) hgt; omega
  have hblock_card (r : ℕ) : (block r).card = 4 ^ r := by
    dsimp only [block]; rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.card_Ico, show 2 ^ (r + 1) - 2 ^ r = 2 ^ r by rw [pow_succ]; omega,
      ← pow_mul, mul_comm, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
  have hterm_ge (r : ℕ) {m : Fin 2 → ℕ} (hm : m ∈ block r) :
      (32 * (4 : ℝ) ^ r)⁻¹ ≤ (ev m) ^ (-(1 : ℝ)) := by
    dsimp only [block] at hm; rw [Fintype.mem_piFinset] at hm
    have h0 := Finset.mem_Ico.1 (hm 0); have h1 := Finset.mem_Ico.1 (hm 1)
    have h2r : 2 ^ (r + 1) + 1 ≤ 2 ^ (r + 2) := by
      have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; rw [pow_succ _ (r + 1), pow_succ _ r]; omega
    have hm0 : ((m 0 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 2) := by
      exact_mod_cast (by omega : m 0 + 1 ≤ 2 ^ (r + 2))
    have hm1 : ((m 1 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 2) := by
      exact_mod_cast (by omega : m 1 + 1 ≤ 2 ^ (r + 2))
    have heig_le : ev m ≤ 32 * (4 : ℝ) ^ r := by
      dsimp only [ev]; rw [openBoxDirichletEigenvalue_def, Fin.sum_univ_two]
      simp only [sub_zero, mul_div_cancel_right₀ _ Real.pi_ne_zero]
      have hpow : 2 * ((2 : ℝ) ^ (r + 2)) ^ 2 = 32 * (4 : ℝ) ^ r := by
        rw [pow_add, mul_pow, ← pow_mul, mul_comm r 2, pow_mul,
          show (2 : ℝ) ^ 2 = 4 by norm_num]; ring
      linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hm0 2,
        pow_le_pow_left₀ (Nat.cast_nonneg _) hm1 2]
    rw [Real.rpow_neg_one]
    exact inv_anti₀ (openBoxDirichletEigenvalue_pos (fun _ ↦ Real.pi_pos) m) heig_le
  let M : ℕ := Nat.ceil (32 * max C 0) + 1
  have hsum_ge : (M : ℝ) / 32 ≤ C := by
    let S := (Finset.range M).biUnion block
    have hS_le : ∑ m ∈ S, (ev m) ^ (-(1 : ℝ)) ≤ C :=
      hsum_m.sum_le_tsum S fun m _ ↦ Real.rpow_nonneg (openBoxDirichletEigenvalue_nonneg _ _ m) _
    have hS_eq : ∑ m ∈ S, (ev m) ^ (-(1 : ℝ)) =
        ∑ r ∈ Finset.range M, ∑ m ∈ block r, (ev m) ^ (-(1 : ℝ)) :=
      Finset.sum_biUnion fun _ _ _ _ hxy ↦ hdisj hxy
    have hr_ge (r : ℕ) : (1 / 32 : ℝ) ≤ ∑ m ∈ block r, (ev m) ^ (-(1 : ℝ)) := by
      have h1 : (block r).card • (32 * (4 : ℝ) ^ r)⁻¹ ≤ ∑ m ∈ block r, (ev m) ^ (-(1 : ℝ)) := by
        rw [← Finset.sum_const]; exact Finset.sum_le_sum fun m hm ↦ hterm_ge r hm
      refine le_trans ?_ h1
      rw [hblock_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; field_simp; exact le_rfl
    have hM_le : (M : ℝ) / 32 ≤ ∑ _r ∈ Finset.range M, (1 / 32 : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; linarith
    exact hM_le.trans ((Finset.sum_le_sum fun r _ ↦ hr_ge r).trans (hS_eq ▸ hS_le))
  exact (by linarith [Nat.le_ceil (32 * max C 0), le_max_left C 0,
    show (M : ℝ) = (Nat.ceil (32 * max C 0) : ℝ) + 1 by push_cast [M]; rfl] :
    C < (M : ℝ) / 32).not_ge hsum_ge
end Witnesses
end TauCeti.PDE
end
