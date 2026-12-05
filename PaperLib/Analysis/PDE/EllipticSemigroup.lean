/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DirichletSemigroup.Basic
public import PaperLib.Analysis.PDE.RectangleSpectrum
public import PaperLib.Analysis.Semigroups.CommutingPerturbation
public import PaperLib.Analysis.Spectral.FormPerturbation

import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Divergence-Form Elliptic Semigroups and Courant–Fischer Eigenvalue Comparison

Contraction-semigroup generation and full-spectrum Courant–Fischer variational comparison for
symmetric uniformly elliptic operators $-\mathrm{div}(a \nabla \cdot)$ with homogeneous Dirichlet
boundary conditions on bounded open Euclidean domains, plus isotropic scaling on $(0, 1)^2$.

## Main declarations (in `namespace EllipticPDE`)

* Coercivity & form bounds: `memLp_energyIntegrand_of_uniformlyEllipticOn`,
  `isCoercive_energyFormH1L0_of_uniformlyEllipticOn`, `memLp_energyIntegrand_const_mass`,
  `isCoercive_energyFormH1L0_const_mass`, `energyFormH1_zero_drift_le_of_ae`,
  `energyFormH1_zero_drift_le_mul_of_ae`.
* Semigroups: `modalParabolicContractionSemigroup`, `contractionSemigroup_eq_of_resolvent_one_eq`,
  `resolvent_modalParabolicContractionSemigroup_inner`, `ellipticDirichletSemigroup`,
  `ellipticDirichletSemigroup_resolvent_eq`, `ellipticDirichletSemigroup_generator_resolvent_eq`,
  `hilbertAdjoint_ellipticDirichletSemigroup`, `norm_ellipticDirichletSemigroup`,
  `ellipticDirichletSemigroup_eq_of_ae_eq`,
  `ellipticDirichletSemigroup_eq_dirichletSemigroupL2_one`.
* Courant–Fischer & unit-square scaling: `energyFormH1L0Bilin`, `l2ValueH1L0Bilin`,
  `isPosDefOn_l2ValueH1L0Bilin`, `courantFischer_energyFormH1L0_eq`,
  `dirichletEigenvalue_le_of_form_bounds`, `isBounded_unitSquareDomain`,
  `nonempty_unitSquareDomain`, `isDirichletEigenvalue_smul_one_iff`,
  `isDirichletEigenvalue_smul_one_unitSquare`, `exists_isotropic_unitSquare_dirichletEigenbasis`.
-/

public section
noncomputable section
namespace EllipticPDE

open Bornology Filter MeasureTheory Matrix Set TopologicalSpace
open TauCeti TauCeti.PDE TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal Real Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

local notation:max "Euc " d:max => EuclideanSpace ℝ (Fin d)
local notation "zeroEnergyIntegrand " ι " , " a => fun x : EuclideanSpace ℝ ι ↦
  energyIntegrand (a x) ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x)
    ((0 : EuclideanSpace ℝ ι → ℝ) x)
local notation "massEnergyIntegrand " ι " , " a " , " lam => fun x : EuclideanSpace ℝ ι ↦
  energyIntegrand (a x) ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x)
    ((fun _ : EuclideanSpace ℝ ι ↦ lam) x)
local notation "LpDom " d " , " Omega => Lp ℝ 2 (volume.restrict (Omega : Set (Euc d)))

/-! ### Bounded-domain uniform ellipticity, coercivity, and form bounds -/

/-- For uniformly elliptic measurable `a` on `Omega`, zero drift, and bounded measurable `c`, the
pointwise energy integrand belongs to `L^∞(Omega)`. -/
theorem memLp_energyIntegrand_of_uniformlyEllipticOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι → ℝ} {lam Lam gamma : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) :
    MemLp (fun x ↦ energyIntegrand (a x) ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) (c x))
      ⊤ (mu.restrict Omega) := by
  exact memLp_energyIntegrand_of_bounds (beta := 0) h.upper_nonneg ha aestronglyMeasurable_const
    hc (fun _ hx eta xi ↦ h.upper_bound hx eta xi) (fun _ _ ↦ by simp) hc_bound

/-- On any bounded open `Omega ⊆ ℝ^{n+1}`, the $H^1_0(\Omega)$ energy form of a uniformly elliptic
zero-drift operator `(a, 0, c)` with bounded measurable nonnegative `c` is coercive. -/
theorem isCoercive_energyFormH1L0_of_uniformlyEllipticOn {n : ℕ} {Omega : Opens (Euc (n + 1))}
    {a : Euc (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {c : Euc (n + 1) → ℝ}
    {lam Lam gamma : ℝ} (hOmega : IsBounded (Omega : Set (Euc (n + 1))))
    (h : UniformlyEllipticOn (Omega : Set (Euc (n + 1))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (Euc (n + 1))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (Euc (n + 1))), 0 ≤ c x)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) ((0 : Euc (n + 1) → Euc (n + 1)) x) (c x)) ⊤
      (volume.restrict Omega)) : IsCoercive (energyFormH1L0 hcoeff) := by
  obtain ⟨R, -, hball⟩ := hOmega.subset_ball_lt 0 0
  exact h.isCoercive_energyFormH1L0_of_subset_ball ha aestronglyMeasurable_const hc (beta := 0)
    (fun _ _ ↦ by simp) hc_bound hc_nonneg hball (by simpa using h.pos) hcoeff

section ZeroDriftForms
variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-- Shifting zero mass to constant `lam` preserves $L^\infty(\Omega, \mu)$ membership. -/
theorem memLp_energyIntegrand_const_mass {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hcoeff : MemLp (zeroEnergyIntegrand ι , a) ⊤ (mu.restrict Omega)) (lam : ℝ) :
    MemLp (massEnergyIntegrand ι , a , lam) ⊤ (mu.restrict Omega) := by
  have hm := memLp_energyIntegrand_mass_add_const hcoeff lam
  simp only [Pi.zero_apply, zero_add] at hm; exact hm

variable [mu.IsAddHaarMeasure]

/-- Adding a nonnegative constant mass `lam ≥ 0` preserves $H^1_0(\Omega, \mu)$ coercivity. -/
theorem isCoercive_energyFormH1L0_const_mass {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hcoeff : MemLp (zeroEnergyIntegrand ι , a) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    IsCoercive (energyFormH1L0 (memLp_energyIntegrand_const_mass hcoeff lam)) := by
  obtain ⟨γ, hγ, hlow⟩ := hcoercive; refine ⟨γ, hγ, fun u ↦ (hlow u).trans ?_⟩
  have hshift := energyFormH1_add_const_potential hcoeff lam (u : W1p mu Omega 2) u
  simp only [Pi.zero_apply, zero_add] at hshift
  rw [energyFormH1L0_apply, energyFormH1L0_apply, hshift, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖W1p.value (u : W1p mu Omega 2)‖]

private lemma integrable_matrixBilinearForm_gradient {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hcoeff : MemLp (zeroEnergyIntegrand ι , a) ⊤ (mu.restrict Omega)) (u : W1p mu Omega 2) :
    Integrable (fun x ↦ matrixBilinearForm (a x) (W1p.gradient u x) (W1p.gradient u x))
      (mu.restrict Omega) := by
  simpa [energyIntegrand_apply, jetField_apply] using
    integrable_energyIntegrand_jetField hcoeff u u

/-- Pointwise a.e. lower comparison `c * ξᵀ a₁(x) ξ ≤ ξᵀ a₂(x) ξ` integrates to `energyFormH1`. -/
theorem energyFormH1_zero_drift_le_of_ae {a₁ a₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c : ℝ}
    (hcoeff₁ : MemLp (zeroEnergyIntegrand ι , a₁) ⊤ (mu.restrict Omega))
    (hcoeff₂ : MemLp (zeroEnergyIntegrand ι , a₂) ⊤ (mu.restrict Omega))
    (hle : ∀ᵐ x ∂(mu.restrict Omega), ∀ ξ : EuclideanSpace ℝ ι,
      c * (ξ ⬝ᵥ (a₁ x *ᵥ ξ)) ≤ ξ ⬝ᵥ (a₂ x *ᵥ ξ)) (u : W1p mu Omega 2) :
    c * energyFormH1 a₁ 0 0 u u ≤ energyFormH1 a₂ 0 0 u u := by
  rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral,
    ← integral_const_mul]
  refine integral_mono_ae ((integrable_matrixBilinearForm_gradient hcoeff₁ u).const_mul c)
    (integrable_matrixBilinearForm_gradient hcoeff₂ u)
    (hle.mono fun _ hx ↦ by simpa [matrixBilinearForm_apply] using hx (W1p.gradient u _))

/-- Pointwise a.e. upper comparison `ξᵀ a₂(x) ξ ≤ c * ξᵀ a₁(x) ξ` integrates to `energyFormH1`. -/
theorem energyFormH1_zero_drift_le_mul_of_ae {a₁ a₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c : ℝ}
    (hcoeff₁ : MemLp (zeroEnergyIntegrand ι , a₁) ⊤ (mu.restrict Omega))
    (hcoeff₂ : MemLp (zeroEnergyIntegrand ι , a₂) ⊤ (mu.restrict Omega))
    (hle : ∀ᵐ x ∂(mu.restrict Omega), ∀ ξ : EuclideanSpace ℝ ι,
      ξ ⬝ᵥ (a₂ x *ᵥ ξ) ≤ c * (ξ ⬝ᵥ (a₁ x *ᵥ ξ))) (u : W1p mu Omega 2) :
    energyFormH1 a₂ 0 0 u u ≤ c * energyFormH1 a₁ 0 0 u u := by
  rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral,
    ← integral_const_mul]
  refine integral_mono_ae (integrable_matrixBilinearForm_gradient hcoeff₂ u)
    ((integrable_matrixBilinearForm_gradient hcoeff₁ u).const_mul c)
    (hle.mono fun _ hx ↦ by simpa [matrixBilinearForm_apply] using hx (W1p.gradient u _))
end ZeroDriftForms

/-! ### Modal parabolic contraction semigroup and elliptic Dirichlet semigroup -/

section ModalContraction
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (basis : HilbertBasis ℕ ℝ H) {κ : ℕ → ℝ} (hmono : Monotone κ) (h0 : 0 ≤ κ 0)

/-- Modal parabolic contraction semigroup $P_t f = \sum_{k=0}^\infty e^{-t \kappa_k}
\langle e_k, f \rangle e_k$ on a real Hilbert space for nondecreasing nonnegative $(\kappa_k)$. -/
def modalParabolicContractionSemigroup : ContractionSemigroup H where
  toFun t := modalParabolicSemigroup basis κ t
  map_zero' := by simpa only [NNReal.coe_zero] using modalParabolicSemigroup_zero basis hmono
  map_add' s t := by
    simpa [NNReal.coe_add] using modalParabolicSemigroup_add basis hmono s.coe_nonneg t.coe_nonneg
  continuousAt_zero' x := by
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    rw [NNReal.coe_zero, modalParabolicSemigroup_zero basis hmono, ContinuousLinearMap.id_apply]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (basis.hasSum_repr x).tendsto_sum_nat
      (ε / 3) (by positivity)
    let sN : H := ∑ k ∈ Finset.range N, basis.repr x k • basis k
    have hsN : ‖x - sN‖ < ε / 3 := by simpa [dist_eq_norm, norm_sub_rev] using hN N le_rfl
    have hcont : Continuous fun t : ℝ≥0 ↦ ∑ k ∈ Finset.range N,
        Real.exp (-(t : ℝ) * κ k) • (basis.repr x k • basis k) := by fun_prop
    filter_upwards [Metric.tendsto_nhds.mp (hcont.continuousAt (x := 0)).tendsto (ε / 3)
      (by positivity)] with t ht
    have hpt : modalParabolicSemigroup basis κ (t : ℝ) sN =
        ∑ k ∈ Finset.range N, Real.exp (-(t : ℝ) * κ k) • (basis.repr x k • basis k) := by
      simp only [sN, map_sum, map_smul, modalParabolicSemigroup_basis basis hmono t.coe_nonneg,
        smul_comm (basis.repr x _)]
    have ht0 : ∑ k ∈ Finset.range N,
        Real.exp (-((0 : ℝ≥0) : ℝ) * κ k) • (basis.repr x k • basis k) = sN := by simp [sN]
    rw [ht0, ← hpt, dist_eq_norm] at ht
    have htail := (norm_modalParabolicSemigroup_apply_le basis κ t (x - sN)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.coe_nonneg) h0)))
    have heq : modalParabolicSemigroup basis κ (t : ℝ) x - x =
        modalParabolicSemigroup basis κ (t : ℝ) (x - sN) +
          (modalParabolicSemigroup basis κ (t : ℝ) sN - sN) + (sN - x) := by rw [map_sub]; abel
    have htri := (norm_add_le (modalParabolicSemigroup basis κ (t : ℝ) (x - sN) +
        (modalParabolicSemigroup basis κ (t : ℝ) sN - sN)) (sN - x)).trans
      (add_le_add (norm_add_le _ _) (le_of_eq (norm_sub_rev sN x)))
    rw [dist_eq_norm, heq]; linarith
  contracting t := by
    rw [norm_modalParabolicSemigroup basis hmono t.coe_nonneg]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.coe_nonneg) h0)

/-- Definitional characterization of `modalParabolicContractionSemigroup`. -/
theorem modalParabolicContractionSemigroup_def :
    ⇑(modalParabolicContractionSemigroup basis hmono h0) =
      fun t : ℝ≥0 ↦ modalParabolicSemigroup basis κ t := by rfl

/-- Evaluation of `modalParabolicContractionSemigroup` at time `t : ℝ≥0`. -/
@[simp, grind =] theorem modalParabolicContractionSemigroup_apply (t : ℝ≥0) :
    modalParabolicContractionSemigroup basis hmono h0 t =
      modalParabolicSemigroup basis κ t := by rfl

/-- Symmetry of every time-$t$ operator of `modalParabolicContractionSemigroup`. -/
theorem isSymmetric_modalParabolicContractionSemigroup (t : ℝ≥0) :
    ((modalParabolicContractionSemigroup basis hmono h0 t : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric :=
  by intro f g; simpa using inner_modalParabolicSemigroup_left basis κ t f g

/-- Self-adjointness of every time-$t$ operator of `modalParabolicContractionSemigroup`. -/
theorem isSelfAdjoint_modalParabolicContractionSemigroup [CompleteSpace H] (t : ℝ≥0) :
    IsSelfAdjoint (modalParabolicContractionSemigroup basis hmono h0 t) := by
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (isSymmetric_modalParabolicContractionSemigroup basis hmono h0 t)

/-- The Hilbert-space adjoint semigroup of `modalParabolicContractionSemigroup` equals itself. -/
theorem hilbertAdjoint_modalParabolicContractionSemigroup [CompleteSpace H] :
    (modalParabolicContractionSemigroup basis hmono h0).hilbertAdjoint =
      modalParabolicContractionSemigroup basis hmono h0 := by
  refine ContractionSemigroup.ext fun t ↦ ContinuousLinearMap.ext fun x ↦ ?_
  rw [ContractionSemigroup.hilbertAdjoint_apply]
  exact DFunLike.congr_fun (ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (isSelfAdjoint_modalParabolicContractionSemigroup basis hmono h0 t)) x

/-- Modal coordinate formula $\langle e_k, R(\lambda) f \rangle = (\lambda + \kappa_k)^{-1}
\langle e_k, f \rangle$ for the resolvent of `modalParabolicContractionSemigroup`. -/
theorem resolvent_modalParabolicContractionSemigroup_inner [CompleteSpace H] {lam : ℝ}
    (hlam : 0 < lam) (f : H) (k : ℕ) :
    ⟪basis k, (modalParabolicContractionSemigroup basis hmono h0).resolvent lam hlam f⟫_ℝ =
      (lam + κ k)⁻¹ * ⟪basis k, f⟫_ℝ := by
  set S := modalParabolicContractionSemigroup basis hmono h0
  have hint := (S.toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
    S.hasGrowthBound lam hlam f).integrable
  rw [ContractionSemigroup.resolvent_apply, ← innerSL_apply_apply (𝕜 := ℝ),
    ← (innerSL ℝ (basis k)).integral_comp_comm hint]
  have hcongr : (fun t : ℝ ↦ (innerSL ℝ (basis k)) (Real.exp (-(lam * t)) • S.realOperator t f))
      =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ Real.exp (-(lam + κ k) * t) * ⟪basis k, f⟫_ℝ := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_; dsimp only
    rw [innerSL_apply_apply, real_inner_smul_right, StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      modalParabolicContractionSemigroup_apply, Real.coe_toNNReal t ht.le,
      inner_basis_modalParabolicSemigroup basis hmono ht.le f k, ← mul_assoc, ← Real.exp_add]
    congr 2; ring_nf
  have hk_pos : 0 < lam + κ k := by linarith [h0.trans (hmono (Nat.zero_le k))]
  rw [integral_congr_ae hcongr, integral_mul_const]
  simpa only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, pow_one, one_div, neg_mul,
    zero_add] using congrArg (· * ⟪basis k, f⟫_ℝ) (integral_pow_mul_exp_neg_mul_Ioi 0 hk_pos)
end ModalContraction

/-- Two contraction semigroups on a real Banach space with equal resolvents at $\lambda = 1$
coincide. -/
theorem contractionSemigroup_eq_of_resolvent_one_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {S T : ContractionSemigroup X}
    (hres : S.resolvent 1 one_pos = T.resolvent 1 one_pos) : S = T := by
  have hgen : LinearPMap.resolvent S.toStronglyContinuousSemigroup.generator 1 =
      LinearPMap.resolvent T.toStronglyContinuousSemigroup.generator 1 := by
    rw [S.generator_resolvent_eq one_pos, T.generator_resolvent_eq one_pos, hres]
  have hmemS := S.mem_resolventSet_generator one_pos
  have hmemT := T.mem_resolventSet_generator one_pos
  have hdom : S.toStronglyContinuousSemigroup.generator.domain =
      T.toStronglyContinuousSemigroup.generator.domain := by
    ext x; constructor <;> intro hx
    · have hxeq := LinearPMap.resolvent_smul_sub_apply hmemS ⟨x, hx⟩; dsimp only at hxeq
      rw [hgen] at hxeq; exact hxeq ▸ LinearPMap.resolvent_mem_domain hmemT _
    · have hxeq := LinearPMap.resolvent_smul_sub_apply hmemT ⟨x, hx⟩; dsimp only at hxeq
      rw [← hgen] at hxeq; exact hxeq ▸ LinearPMap.resolvent_mem_domain hmemS _
  refine ContractionSemigroup.eq_of_generator_eq (LinearPMap.ext hdom fun x hxS hxT ↦ ?_)
  set y : X := (1 : ℝ) • x - S.toStronglyContinuousSemigroup.generator ⟨x, hxS⟩
  have hRx : LinearPMap.resolvent T.toStronglyContinuousSemigroup.generator 1 y = x := by
    rw [← hgen]; exact LinearPMap.resolvent_smul_sub_apply hmemS ⟨x, hxS⟩
  have hB := LinearPMap.apply_resolvent hmemT y
  have heq_dom : (⟨LinearPMap.resolvent T.toStronglyContinuousSemigroup.generator 1 y,
      LinearPMap.resolvent_mem_domain hmemT y⟩ :
      T.toStronglyContinuousSemigroup.generator.domain) = ⟨x, hxT⟩ := Subtype.ext hRx
  rw [heq_dom, hRx] at hB; rw [hB]; dsimp only [y]; abel

private lemma dirichletSol_inner_eigenfunc {n : ℕ} {Omega : Opens (Euc (n + 1))}
    {a : Euc (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hcoeff : MemLp (zeroEnergyIntegrand (Fin (n + 1)) , a) ⊤ (volume.restrict Omega))
    (hsymm : ∀ u v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        energyFormH1 a 0 0 (v : W1p volume Omega 2) (u : W1p volume Omega 2))
    {basis : HilbertBasis ℕ ℝ (LpDom (n + 1) , Omega)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (h0 : 0 ≤ κ 0) (hmono : Monotone κ)
    (hu_val : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (hu_eig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 a 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        κ k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    {lam : ℝ} (hlam : 0 < lam) {f : LpDom (n + 1) , Omega} {w : W1p0 volume Omega 2}
    (hw : IsWeakSolutionDirichlet a 0 (fun _ ↦ lam) f w) (k : ℕ) :
    (lam + κ k)⁻¹ * ⟪basis k, f⟫_ℝ = ⟪basis k, W1p.value (w : W1p volume Omega 2)⟫_ℝ := by
  have hsol := (hw.energyFormH1_eq_dirichletForcing (u k)).trans
    ((dirichletForcing_apply f (u k)).trans (congrArg (⟪f, ·⟫_ℝ) (hu_val k)))
  have hz : (fun x : Euc (n + 1) ↦ (0 : Euc (n + 1) → ℝ) x + lam) = fun _ ↦ lam :=
    funext fun _ ↦ zero_add lam
  have hshift := (congrArg (fun c' ↦ energyFormH1 a 0 c' (w : W1p volume Omega 2)
    (u k : W1p volume Omega 2)) hz).symm.trans
      ((energyFormH1_add_const_potential hcoeff lam (w : W1p volume Omega 2)
        (u k : W1p volume Omega 2)).trans (congrArg (fun x ↦
          energyFormH1 a 0 0 (w : W1p volume Omega 2) (u k : W1p volume Omega 2) +
            lam * ⟪W1p.value (w : W1p volume Omega 2), x⟫_ℝ) (hu_val k)))
  have hmode := ((hsymm w (u k)).trans (hu_eig k w)).trans
    (congrArg (fun x ↦ κ k * ⟪x, W1p.value (w : W1p volume Omega 2)⟫_ℝ) (hu_val k))
  have hk_pos : 0 < lam + κ k := add_pos_of_pos_of_nonneg hlam (h0.trans (hmono (Nat.zero_le k)))
  have hcomm := real_inner_comm (basis k) (W1p.value (w : W1p volume Omega 2))
  have hprod : (lam + κ k) * ⟪basis k, W1p.value (w : W1p volume Omega 2)⟫_ℝ = ⟪basis k, f⟫_ℝ :=
    ((hshift.trans (congrArg₂ (· + ·) hmode (congrArg (lam * ·) hcomm))).trans
      (by ring)).symm.trans (hsol.trans (real_inner_comm (basis k) f))
  rw [← hprod, ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]

section EllipticSemigroupAPI
variable {n : ℕ} {Omega : Opens (Euc (n + 1))}
  {a : Euc (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  (hOmega : IsBounded (Omega : Set (Euc (n + 1)))) (hne : (Omega : Set (Euc (n + 1))).Nonempty)
  (hcoeff : MemLp (zeroEnergyIntegrand (Fin (n + 1)) , a) ⊤ (volume.restrict Omega))
  (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
  (hsymm : ∀ u v : W1p0 volume Omega 2,
    energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
      energyFormH1 a 0 0 (v : W1p volume Omega 2) (u : W1p volume Omega 2))

include hOmega hne hsymm in
private theorem exists_ellipticDirichletSemigroup :
    ∃ (S : ContractionSemigroup (LpDom (n + 1) , Omega))
      (basis : HilbertBasis ℕ ℝ (LpDom (n + 1) , Omega)) (κ : ℕ → ℝ)
      (u : ℕ → W1p0 volume Omega 2),
      Monotone κ ∧ 0 ≤ κ 0 ∧ κ 0 = firstDirichletEigenvalue hcoeff hcoercive ∧
      (∀ k, W1p.value (u k : W1p volume Omega 2) = basis k) ∧
      (∀ (k : ℕ) (v : W1p0 volume Omega 2),
        energyFormH1 a 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
          κ k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ) ∧
      (∀ (hmono : Monotone κ) (h0 : 0 ≤ κ 0),
        S = modalParabolicContractionSemigroup basis hmono h0) := by
  obtain ⟨basis, κ, u, hmono, _, hfirst, hval, heig, _⟩ :=
    exists_hilbertBasis_nat_isDirichletEigenvalue_monotone hcoeff hcoercive hOmega hsymm hne
  have h0 : 0 ≤ κ 0 :=
    hfirst ▸ (firstDirichletEigenvalue_pos hcoeff hcoercive hOmega hsymm hne).le
  exact ⟨modalParabolicContractionSemigroup basis hmono h0, basis, κ, u, hmono, h0, hfirst,
    hval, heig, fun _ _ ↦ rfl⟩

/-- Self-adjoint $L^2(\Omega)$ contraction semigroup of $-\mathrm{div}(a \nabla \cdot)$ with
homogeneous Dirichlet boundary conditions on a nonempty bounded open $\Omega$. -/
def ellipticDirichletSemigroup : ContractionSemigroup (LpDom (n + 1) , Omega) :=
  (exists_ellipticDirichletSemigroup hOmega hne hcoeff hcoercive hsymm).choose

/-- Symmetry of every time-$t$ operator of `ellipticDirichletSemigroup`. -/
theorem isSymmetric_ellipticDirichletSemigroup (t : ℝ≥0) :
    ((ellipticDirichletSemigroup hOmega hne hcoeff hcoercive hsymm t :
      (LpDom (n + 1) , Omega) →L[ℝ] (LpDom (n + 1) , Omega)) :
      (LpDom (n + 1) , Omega) →ₗ[ℝ] (LpDom (n + 1) , Omega)).IsSymmetric := by
  obtain ⟨basis, κ, _, hmono, h0, _, _, _, hS⟩ :=
    (exists_ellipticDirichletSemigroup hOmega hne hcoeff hcoercive hsymm).choose_spec
  dsimp only [ellipticDirichletSemigroup]; rw [hS hmono h0]
  exact isSymmetric_modalParabolicContractionSemigroup basis hmono h0 t

/-- Self-adjointness of every time-$t$ operator of `ellipticDirichletSemigroup`. -/
theorem isSelfAdjoint_ellipticDirichletSemigroup (t : ℝ≥0) :
    IsSelfAdjoint (ellipticDirichletSemigroup hOmega hne hcoeff hcoercive hsymm t) := by
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (isSymmetric_ellipticDirichletSemigroup hOmega hne hcoeff hcoercive hsymm t)

/-- The Hilbert-space adjoint of `ellipticDirichletSemigroup` equals itself. -/
theorem hilbertAdjoint_ellipticDirichletSemigroup :
    (ellipticDirichletSemigroup hOmega hne hcoeff hcoercive hsymm).hilbertAdjoint =
      ellipticDirichletSemigroup hOmega hne hcoeff hcoercive hsymm := by
  refine ContractionSemigroup.ext fun t ↦ ContinuousLinearMap.ext fun x ↦ ?_
  rw [ContractionSemigroup.hilbertAdjoint_apply]
  exact DFunLike.congr_fun (ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (isSelfAdjoint_ellipticDirichletSemigroup hOmega hne hcoeff hcoercive hsymm t)) x

/-- Exact spectral-gap norm $\|S_t\| = e^{-t \lambda_1(\Omega; a, 0, 0)}$ for $t \ge 0$. -/
theorem norm_ellipticDirichletSemigroup (t : ℝ≥0) :
    ‖ellipticDirichletSemigroup hOmega hne hcoeff hcoercive hsymm t‖ =
      Real.exp (-(t : ℝ) * firstDirichletEigenvalue hcoeff hcoercive) := by
  obtain ⟨basis, κ, _, hmono, h0, hfirst, _, _, hS⟩ :=
    (exists_ellipticDirichletSemigroup hOmega hne hcoeff hcoercive hsymm).choose_spec
  dsimp only [ellipticDirichletSemigroup]
  rw [hS hmono h0, modalParabolicContractionSemigroup_apply,
    norm_modalParabolicSemigroup basis hmono t.coe_nonneg, hfirst]

/-- Vector-level spectral-gap decay $\|S_t f\|_{L^2} \le e^{-t \lambda_1} \|f\|_{L^2}$. -/
theorem norm_ellipticDirichletSemigroup_apply_le (t : ℝ≥0) (f : LpDom (n + 1) , Omega) :
    ‖ellipticDirichletSemigroup hOmega hne hcoeff hcoercive hsymm t f‖ ≤
      Real.exp (-(t : ℝ) * firstDirichletEigenvalue hcoeff hcoercive) * ‖f‖ := by
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [norm_ellipticDirichletSemigroup])

/-- **Resolvent identification.** For $\lambda > 0$, the semigroup resolvent agrees on
$L^2(\Omega)$ with the Lax–Milgram solution operator `dirichletSolutionOperator`. -/
theorem ellipticDirichletSemigroup_resolvent_eq {lam : ℝ} (hlam : 0 < lam)
    (hcoeff_lam : MemLp (massEnergyIntegrand (Fin (n + 1)) , a , lam) ⊤ (volume.restrict Omega))
    (hcoercive_lam : IsCoercive (energyFormH1L0 hcoeff_lam)) :
    (ellipticDirichletSemigroup hOmega hne hcoeff hcoercive hsymm).resolvent lam hlam =
      dirichletSolutionOperator hcoeff_lam hcoercive_lam := by
  obtain ⟨basis, κ, u, hmono, h0, _, hval, heig, hS⟩ :=
    (exists_ellipticDirichletSemigroup hOmega hne hcoeff hcoercive hsymm).choose_spec
  dsimp only [ellipticDirichletSemigroup]; ext f : 1; apply basis.repr.injective; ext k
  rw [basis.repr_apply_apply, basis.repr_apply_apply, hS hmono h0,
    resolvent_modalParabolicContractionSemigroup_inner basis hmono h0 hlam f k,
    dirichletSolutionOperator_apply]
  exact dirichletSol_inner_eigenfunc hcoeff hsymm h0 hmono hval heig hlam
    (isWeakSolutionDirichlet_weakSolutionDirichlet hcoeff_lam hcoercive_lam f) k

/-- Generator-resolvent form of `ellipticDirichletSemigroup_resolvent_eq`. -/
theorem ellipticDirichletSemigroup_generator_resolvent_eq {lam : ℝ} (hlam : 0 < lam)
    (hcoeff_lam : MemLp (massEnergyIntegrand (Fin (n + 1)) , a , lam) ⊤ (volume.restrict Omega))
    (hcoercive_lam : IsCoercive (energyFormH1L0 hcoeff_lam)) :
    LinearPMap.resolvent (ellipticDirichletSemigroup hOmega hne hcoeff hcoercive
      hsymm).toStronglyContinuousSemigroup.generator lam =
      dirichletSolutionOperator hcoeff_lam hcoercive_lam := by
  rw [ContractionSemigroup.generator_resolvent_eq _ hlam]
  exact ellipticDirichletSemigroup_resolvent_eq hOmega hne hcoeff hcoercive hsymm hlam
    hcoeff_lam hcoercive_lam
end EllipticSemigroupAPI

section EllipticSemigroupUniqueness
variable {n : ℕ} {Omega : Opens (Euc (n + 1))}
  (hOmega : IsBounded (Omega : Set (Euc (n + 1)))) (hne : (Omega : Set (Euc (n + 1))).Nonempty)

/-- **Uniqueness and a.e.-congruence.** If `a₁ =ᵐ a₂` on `Omega`, any choices of witnesses produce
the exact same contraction semigroup on $L^2(\Omega)$. -/
theorem ellipticDirichletSemigroup_eq_of_ae_eq
    {a₁ a₂ : Euc (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hcoeff₁ : MemLp (zeroEnergyIntegrand (Fin (n + 1)) , a₁) ⊤ (volume.restrict Omega))
    (hcoercive₁ : IsCoercive (energyFormH1L0 hcoeff₁))
    (hsymm₁ : ∀ u v : W1p0 volume Omega 2,
      energyFormH1 a₁ 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        energyFormH1 a₁ 0 0 (v : W1p volume Omega 2) (u : W1p volume Omega 2))
    (hcoeff₂ : MemLp (zeroEnergyIntegrand (Fin (n + 1)) , a₂) ⊤ (volume.restrict Omega))
    (hcoercive₂ : IsCoercive (energyFormH1L0 hcoeff₂))
    (hsymm₂ : ∀ u v : W1p0 volume Omega 2,
      energyFormH1 a₂ 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        energyFormH1 a₂ 0 0 (v : W1p volume Omega 2) (u : W1p volume Omega 2))
    (hae : a₁ =ᵐ[volume.restrict Omega] a₂) :
    ellipticDirichletSemigroup hOmega hne hcoeff₁ hcoercive₁ hsymm₁ =
      ellipticDirichletSemigroup hOmega hne hcoeff₂ hcoercive₂ hsymm₂ := by
  refine contractionSemigroup_eq_of_resolvent_one_eq ?_
  have hc₁ := memLp_energyIntegrand_const_mass hcoeff₁ 1
  have hco₁ := isCoercive_energyFormH1L0_const_mass zero_le_one hcoeff₁ hcoercive₁
  have hc₂ := memLp_energyIntegrand_const_mass hcoeff₂ 1
  have hco₂ := isCoercive_energyFormH1L0_const_mass zero_le_one hcoeff₂ hcoercive₂
  rw [ellipticDirichletSemigroup_resolvent_eq hOmega hne hcoeff₁ hcoercive₁ hsymm₁ one_pos hc₁
      hco₁,
    ellipticDirichletSemigroup_resolvent_eq hOmega hne hcoeff₂ hcoercive₂ hsymm₂ one_pos hc₂ hco₂]
  ext f : 1; rw [dirichletSolutionOperator_apply, dirichletSolutionOperator_apply]
  refine congrArg (fun u : W1p0 volume Omega 2 ↦ W1p.value (u : W1p volume Omega 2)) ?_
  refine eq_weakSolutionDirichlet hc₂ hco₂
    ((isWeakSolutionDirichlet_iff f (weakSolutionDirichlet hc₁ hco₁ f)).mpr fun v ↦ ?_)
  have h1 := ((isWeakSolutionDirichlet_iff f (weakSolutionDirichlet hc₁ hco₁ f)).mp
    (isWeakSolutionDirichlet_weakSolutionDirichlet hc₁ hco₁ f)) v
  have hcongr : energyFormH1 a₁ 0 (fun _ ↦ 1)
      (weakSolutionDirichlet hc₁ hco₁ f : W1p volume Omega 2) (v : W1p volume Omega 2) =
      energyFormH1 a₂ 0 (fun _ ↦ 1)
        (weakSolutionDirichlet hc₁ hco₁ f : W1p volume Omega 2) (v : W1p volume Omega 2) := by
    rw [energyFormH1_def, energyFormH1_def]
    exact integral_congr_ae (hae.mono fun _ hx ↦ by simp [hx])
  exact hcongr.symm.trans h1

/-- **Consistency with the Dirichlet Laplacian semigroup.** For $a \equiv I$,
`ellipticDirichletSemigroup` coincides with `dirichletSemigroupL2 Omega`. -/
theorem ellipticDirichletSemigroup_eq_dirichletSemigroupL2_one
    (hcoeff : MemLp (zeroEnergyIntegrand (Fin (n + 1)) ,
      (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))) ⊤ (volume.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hsymm : ∀ u v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p volume Omega 2) (u : W1p volume Omega 2)) :
    ellipticDirichletSemigroup hOmega hne hcoeff hcoercive hsymm =
      dirichletSemigroupL2 Omega := by
  refine contractionSemigroup_eq_of_resolvent_one_eq ?_
  have hc₁ := memLp_energyIntegrand_const_mass hcoeff 1
  have hco₁ := isCoercive_energyFormH1L0_const_mass zero_le_one hcoeff hcoercive
  rw [ellipticDirichletSemigroup_resolvent_eq hOmega hne hcoeff hcoercive hsymm one_pos hc₁ hco₁,
    dirichletSemigroupL2_resolvent Omega one_pos]
  ext f : 1; rw [dirichletSolutionOperator_apply, dirichletResolventL2_apply]
  refine congrArg (fun u : W1p0 volume Omega 2 ↦ W1p.value (u : W1p volume Omega 2)) ?_
  refine eq_dirichletResolventW1p0 Omega one_pos fun v ↦ ?_
  have hshift := energyFormH1_add_const_potential hcoeff 1
    (weakSolutionDirichlet hc₁ hco₁ f : W1p volume Omega 2) (v : W1p volume Omega 2)
  simp only [Pi.zero_apply, zero_add] at hshift
  have h1 : dirichletForm Omega 1 (weakSolutionDirichlet hc₁ hco₁ f) v =
      energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ 1)
        (weakSolutionDirichlet hc₁ hco₁ f : W1p volume Omega 2) (v : W1p volume Omega 2) := by
    rw [dirichletForm_apply, ← energyFormH1_one_zero_zero_eq_inner]; exact hshift.symm
  exact h1.trans ((isWeakSolutionDirichlet_weakSolutionDirichlet hc₁ hco₁
    f).energyFormH1_eq_dirichletForcing v |>.trans (dirichletForcing_apply f v))
end EllipticSemigroupUniqueness

/-! ### Full-spectrum Courant–Fischer identification and eigenvalue comparison -/

section BilinForms
variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}

/-- Divergence-form energy form on $H^1_0(\Omega, \mu)$ as an algebraic `LinearMap.BilinForm`. -/
def energyFormH1L0Bilin
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    LinearMap.BilinForm ℝ (W1p0 mu Omega 2) := (energyFormH1L0 hcoeff).toBilinForm

/-- Definitional expansion of `energyFormH1L0Bilin`. -/
theorem energyFormH1L0Bilin_def
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    energyFormH1L0Bilin hcoeff = (energyFormH1L0 hcoeff).toBilinForm := by rfl

/-- Evaluation of `energyFormH1L0Bilin` as `energyFormH1`. -/
@[simp, grind =] theorem energyFormH1L0Bilin_apply
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (u v : W1p0 mu Omega 2) : energyFormH1L0Bilin hcoeff u v =
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) := by
  rw [energyFormH1L0Bilin_def]; simp
end BilinForms

/-- $L^2(\Omega, \mu)$ value inner product on $H^1_0(\Omega, \mu)$ as a `LinearMap.BilinForm`. -/
def l2ValueH1L0Bilin (ι : Type*) [Fintype ι] (mu : Measure (EuclideanSpace ℝ ι))
    [mu.IsAddHaarMeasure] (Omega : Opens (EuclideanSpace ℝ ι)) :
    LinearMap.BilinForm ℝ (W1p0 mu Omega 2) :=
  ((innerSL ℝ (E := Lp ℝ 2 (mu.restrict Omega))).bilinearComp
    (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2))
    (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2))).toBilinForm

/-- Definitional expansion of `l2ValueH1L0Bilin`. -/
theorem l2ValueH1L0Bilin_def {ι : Type*} [Fintype ι] (mu : Measure (EuclideanSpace ℝ ι))
    [mu.IsAddHaarMeasure] (Omega : Opens (EuclideanSpace ℝ ι)) :
    l2ValueH1L0Bilin ι mu Omega = ((innerSL ℝ (E := Lp ℝ 2 (mu.restrict Omega))).bilinearComp
      (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2))
      (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2))).toBilinForm := by rfl

/-- Evaluation of `l2ValueH1L0Bilin` as the $L^2$ inner product of values. -/
@[simp, grind =] theorem l2ValueH1L0Bilin_apply {ι : Type*} [Fintype ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure] (Omega : Opens (EuclideanSpace ℝ ι))
    (u v : W1p0 mu Omega 2) : l2ValueH1L0Bilin ι mu Omega u v =
      ⟪W1p.value (u : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ := by
  simp [l2ValueH1L0Bilin]

/-- Strict positive definiteness of the $L^2$-value bilinear form on $H^1_0(\Omega, \mu)$. -/
theorem isPosDefOn_l2ValueH1L0Bilin {ι : Type*} [Fintype ι] (mu : Measure (EuclideanSpace ℝ ι))
    [mu.IsAddHaarMeasure] (Omega : Opens (EuclideanSpace ℝ ι)) :
    (l2ValueH1L0Bilin ι mu Omega).IsPosDefOn ⊤ := by
  intro u _ hune; rw [l2ValueH1L0Bilin_apply, real_inner_self_eq_norm_sq]
  refine sq_pos_of_ne_zero fun hnorm ↦ hune (Subtype.ext (W1p.ext_value ?_))
  rw [norm_eq_zero.mp hnorm, ← W1p0.valueL_apply, map_zero]

section CourantFischerMain
variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-- **Full-spectrum Courant–Fischer identification.** For any symmetric coercive energy form on
$H^1_0(\Omega, \mu)$ and monotone $L^2$-orthonormal Dirichlet eigenbasis `(basis, κ, u)`, the
$k$-th Courant–Fischer min-max eigenvalue equals $\kappa_k$ for every $k \in \mathbb{N}$. -/
theorem courantFischer_energyFormH1L0_eq {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict Omega))} {κ : ℕ → ℝ} {u : ℕ → W1p0 mu Omega 2}
    (hmono : Monotone κ) (hu_val : ∀ j, W1p.value (u j : W1p mu Omega 2) = basis j)
    (hu_eig : ∀ (j : ℕ) (v : W1p0 mu Omega 2),
      energyFormH1 a b c (u j : W1p mu Omega 2) (v : W1p mu Omega 2) =
        κ j * ⟪W1p.value (u j : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ) (k : ℕ) :
    (energyFormH1L0Bilin hcoeff).courantFischer (l2ValueH1L0Bilin ι mu Omega) ⊤ k = κ k := by
  refine LinearMap.BilinForm.courantFischer_eq_eigenvalue_of_b_orthonormal
    (isPosDefOn_l2ValueH1L0Bilin mu Omega) (e := fun i : Fin (k + 1) ↦ u i.1)
    (μ := fun i : Fin (k + 1) ↦ κ i.1) (fun i j hij ↦ hmono hij)
    (fun i ↦ ⟨Submodule.mem_top, fun v _ ↦ by
      rw [energyFormH1L0Bilin_apply, l2ValueH1L0Bilin_apply, hu_eig i.1 v]⟩)
    (fun i j ↦ by
      rw [l2ValueH1L0Bilin_apply, hu_val i.1, hu_val j.1,
        orthonormal_iff_ite.mp basis.orthonormal]
      exact if_congr (by simp [Fin.ext_iff]) rfl rfl) (fun v _ hortho ↦ ?_)
  let vL := W1p.value (v : W1p mu Omega 2)
  let coeff : ℕ → ℝ := fun j ↦ ⟪basis j, vL⟫_ℝ
  let A := energyFormH1L0Bilin hcoeff
  have hpartial : ∀ N : ℕ, ∑ j ∈ Finset.range N, κ j * (coeff j) ^ 2 ≤ A v v := fun N ↦ by
    let sN : W1p0 mu Omega 2 := ∑ j ∈ Finset.range N, coeff j • u j
    have hnn : 0 ≤ A (v - sN) (v - sN) := hcoercive.apply_self_nonneg (v - sN)
    have hsN_v : A sN v = ∑ j ∈ Finset.range N, κ j * (coeff j) ^ 2 := by
      simp only [A, sN, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        energyFormH1L0Bilin_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hu_eig j v, hu_val j]; dsimp [coeff, vL]; ring
    have hsN_sN : A sN sN = ∑ j ∈ Finset.range N, κ j * (coeff j) ^ 2 := by
      simp only [A, sN, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        energyFormH1L0Bilin_apply]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hterm : ∀ m ∈ Finset.range N,
          coeff m * energyFormH1 a b c (u m : W1p mu Omega 2) (u j : W1p mu Omega 2) =
            if m = j then coeff j * κ j else 0 := fun m _ ↦ by
        rw [hu_eig m (u j), hu_val m, hu_val j, orthonormal_iff_ite.mp basis.orthonormal]
        split_ifs with hmj; · subst hmj; ring
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp only [hj, ↓reduceIte]; ring
    have hv_sN : A v sN = A sN v := by simp only [A, energyFormH1L0Bilin_apply, hsymm]
    have hexp : A (v - sN) (v - sN) = A v v - 2 * A sN v + A sN sN := by
      simp only [map_sub, LinearMap.sub_apply, hv_sN]; ring
    rw [hexp, hsN_v, hsN_sN] at hnn; linarith only [hnn]
  have hle_sum : ∀ N : ℕ, κ k * ∑ j ∈ Finset.range N, (coeff j) ^ 2 ≤ A v v := fun N ↦ by
    rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (hpartial N)
    by_cases hjk : j < k
    · have hcj : coeff j = 0 := by
        simpa [l2ValueH1L0Bilin_apply, hu_val j, coeff, vL] using hortho ⟨j, hjk⟩
      simp [hcj]
    · exact mul_le_mul_of_nonneg_right (hmono (not_lt.mp hjk)) (sq_nonneg _)
  have hhasSum : HasSum (fun j : ℕ ↦ (coeff j) ^ 2) (‖vL‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [sq, real_inner_comm, coeff] using basis.hasSum_inner_mul_inner vL vL
  simpa only [Fin.val_last, A, energyFormH1L0Bilin_apply, l2ValueH1L0Bilin_apply,
    real_inner_self_eq_norm_sq, vL] using
    le_of_tendsto (hhasSum.tendsto_sum_nat.const_mul (κ k)) (Eventually.of_forall hle_sum)

private lemma nonempty_courantFischerSet_of_hilbertBasis
    (A : LinearMap.BilinForm ℝ (W1p0 mu Omega 2))
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict Omega))} {u : ℕ → W1p0 mu Omega 2}
    (hu_val : ∀ j, W1p.value (u j : W1p mu Omega 2) = basis j) (k : ℕ) :
    (A.courantFischerSet (l2ValueH1L0Bilin ι mu Omega) ⊤ k).Nonempty := by
  let bL := l2ValueH1L0Bilin ι mu Omega; let e : Fin (k + 1) → W1p0 mu Omega 2 := fun i ↦ u i.1
  have hortho : ∀ i j : Fin (k + 1), bL (e i) (e j) = if i = j then 1 else 0 := fun i j ↦ by
    rw [l2ValueH1L0Bilin_apply, hu_val i.1, hu_val j.1, orthonormal_iff_ite.mp basis.orthonormal]
    exact if_congr (by simp [Fin.ext_iff]) rfl rfl
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hb0 : bL (∑ j, c j • e j) (e i) = 0 := by rw [hc, map_zero, LinearMap.zero_apply]
    simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hortho,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hb0
  exact ⟨A.subspaceRayleighSup bL (Submodule.span ℝ (Set.range e)),
    Submodule.span ℝ (Set.range e), ⟨le_top, Module.Finite.span_of_finite ℝ (Set.finite_range e),
    by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩, rfl⟩

/-- **Two-sided all-mode Dirichlet eigenvalue comparison.** If `0 < c₁`, `0 ≤ c₂`, and
$c_1 \xi^\top a_1(x) \xi \le \xi^\top a_2(x) \xi \le c_2 \xi^\top a_1(x) \xi$ a.e. on $\Omega$,
then $c_1 \kappa_1(k) \le \kappa_2(k) \le c_2 \kappa_1(k)$ for all $k \in \mathbb{N}$. -/
theorem dirichletEigenvalue_le_of_form_bounds {a₁ a₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hcoeff₁ : MemLp (zeroEnergyIntegrand ι , a₁) ⊤ (mu.restrict Omega))
    (hcoercive₁ : IsCoercive (energyFormH1L0 hcoeff₁))
    (hsymm₁ : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a₁ 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a₁ 0 0 (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hcoeff₂ : MemLp (zeroEnergyIntegrand ι , a₂) ⊤ (mu.restrict Omega))
    (hcoercive₂ : IsCoercive (energyFormH1L0 hcoeff₂))
    (hsymm₂ : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a₂ 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a₂ 0 0 (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    {basis₁ basis₂ : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict Omega))}
    {κ₁ κ₂ : ℕ → ℝ} {u₁ u₂ : ℕ → W1p0 mu Omega 2}
    (hmono₁ : Monotone κ₁) (hu₁_val : ∀ j, W1p.value (u₁ j : W1p mu Omega 2) = basis₁ j)
    (hu₁_eig : ∀ (j : ℕ) (v : W1p0 mu Omega 2),
      energyFormH1 a₁ 0 0 (u₁ j : W1p mu Omega 2) (v : W1p mu Omega 2) =
        κ₁ j * ⟪W1p.value (u₁ j : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ)
    (hmono₂ : Monotone κ₂) (hu₂_val : ∀ j, W1p.value (u₂ j : W1p mu Omega 2) = basis₂ j)
    (hu₂_eig : ∀ (j : ℕ) (v : W1p0 mu Omega 2),
      energyFormH1 a₂ 0 0 (u₂ j : W1p mu Omega 2) (v : W1p mu Omega 2) =
        κ₂ j * ⟪W1p.value (u₂ j : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ)
    (hbound : ∀ᵐ x ∂(mu.restrict Omega), ∀ ξ : EuclideanSpace ℝ ι,
      c₁ * (ξ ⬝ᵥ (a₁ x *ᵥ ξ)) ≤ ξ ⬝ᵥ (a₂ x *ᵥ ξ) ∧
        ξ ⬝ᵥ (a₂ x *ᵥ ξ) ≤ c₂ * (ξ ⬝ᵥ (a₁ x *ᵥ ξ))) (k : ℕ) :
    c₁ * κ₁ k ≤ κ₂ k ∧ κ₂ k ≤ c₂ * κ₁ k := by
  let bL := l2ValueH1L0Bilin ι mu Omega
  let A₁ := energyFormH1L0Bilin hcoeff₁; let A₂ := energyFormH1L0Bilin hcoeff₂
  have hb : bL.IsPosDefOn ⊤ := isPosDefOn_l2ValueH1L0Bilin mu Omega
  have hA₁_nn : A₁.IsNonnegOn ⊤ := fun v _ ↦ by
    rw [energyFormH1L0Bilin_apply, ← energyFormH1L0_apply hcoeff₁]
    exact hcoercive₁.apply_self_nonneg v
  have hA₂_nn : A₂.IsNonnegOn ⊤ := fun v _ ↦ by
    rw [energyFormH1L0Bilin_apply, ← energyFormH1L0_apply hcoeff₂]
    exact hcoercive₂.apply_self_nonneg v
  have hcf₁ := courantFischer_energyFormH1L0_eq hcoeff₁ hcoercive₁ hsymm₁ hmono₁ hu₁_val hu₁_eig k
  have hcf₂ := courantFischer_energyFormH1L0_eq hcoeff₂ hcoercive₂ hsymm₂ hmono₂ hu₂_val hu₂_eig k
  have hlow_form : ∀ v ∈ (⊤ : Submodule ℝ (W1p0 mu Omega 2)), A₁ v v ≤ c₁⁻¹ * A₂ v v :=
    fun v _ ↦ by
      rw [energyFormH1L0Bilin_apply, energyFormH1L0Bilin_apply]
      exact (le_inv_mul_iff₀ hc₁).mpr (energyFormH1_zero_drift_le_of_ae hcoeff₁ hcoeff₂
        (hbound.mono fun _ hx ξ ↦ (hx ξ).1) (v : W1p mu Omega 2))
  have hhigh_form : ∀ v ∈ (⊤ : Submodule ℝ (W1p0 mu Omega 2)), A₂ v v ≤ c₂ * A₁ v v :=
    fun v _ ↦ by
      rw [energyFormH1L0Bilin_apply, energyFormH1L0Bilin_apply]
      exact energyFormH1_zero_drift_le_mul_of_ae hcoeff₁ hcoeff₂
        (hbound.mono fun _ hx ξ ↦ (hx ξ).2) (v : W1p mu Omega 2)
  have hlow_cf := LinearMap.BilinForm.courantFischer_le_of_form_bounds (inv_pos.mpr hc₁).le
    one_pos hA₁_nn hb hb (nonempty_courantFischerSet_of_hilbertBasis A₂ hu₂_val k) hlow_form
    fun _ _ ↦ by rw [one_mul]
  have hhigh_cf := LinearMap.BilinForm.courantFischer_le_of_form_bounds hc₂ one_pos
    hA₂_nn hb hb (nonempty_courantFischerSet_of_hilbertBasis A₁ hu₁_val k) hhigh_form
    fun _ _ ↦ by rw [one_mul]
  rw [div_one, hcf₁, hcf₂] at hlow_cf hhigh_cf
  exact ⟨(le_inv_mul_iff₀ hc₁).mp hlow_cf, hhigh_cf⟩
end CourantFischerMain

/-! ### Isotropic scaling witness on $(0, 1)^2$ -/

/-- Boundedness of `unitSquareDomain` $(0, 1)^2$. -/
theorem isBounded_unitSquareDomain : IsBounded (unitSquareDomain : Set (Euc 2)) := by
  rw [unitSquareDomain_def]; exact isBounded_openBox (fun _ ↦ 0) (fun _ ↦ 1)

/-- Nonemptiness of `unitSquareDomain` $(0, 1)^2$. -/
theorem nonempty_unitSquareDomain : (unitSquareDomain : Set (Euc 2)).Nonempty := by
  rw [unitSquareDomain_def]
  exact (nonempty_openBox_iff (fun _ ↦ 0) (fun _ ↦ 1)).mpr fun _ ↦ zero_lt_one

private lemma energyFormH1_smul_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    (c : ℝ) (u v : W1p mu Omega 2) : energyFormH1 (fun _ ↦ c • (1 : Matrix ι ι ℝ)) 0 0 u v =
      c * energyFormH1 (fun _ ↦ 1) 0 0 u v := by
  conv_lhs => rw [energyFormH1_zero_zero_eq_setIntegral]
  conv_rhs => rw [energyFormH1_zero_zero_eq_setIntegral, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ matrixBilinearForm_smul_apply c 1 _ _)

/-- Scaling a zero-drift principal coefficient by $c > 0$ scales its Dirichlet eigenvalues. -/
theorem isDirichletEigenvalue_smul_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)} {c : ℝ} (hc : 0 < c) (kappa : ℝ) :
    IsDirichletEigenvalue mu Omega (fun _ ↦ c • (1 : Matrix ι ι ℝ)) 0 0 (c * kappa) ↔
      IsDirichletEigenvalue mu Omega (fun _ ↦ 1) 0 0 kappa := by
  rw [isDirichletEigenvalue_iff, isDirichletEigenvalue_iff]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [energyFormH1_smul_one_eq c, mul_assoc]; exact mul_left_cancel_iff_of_pos hc

/-- On `unitSquareDomain` $(0, 1)^2$, every $c (m^2 + n^2) \pi^2$ ($m, n \ge 1$, $c > 0$) is a
Dirichlet eigenvalue of $-\mathrm{div}(c I \nabla \cdot)$. -/
theorem isDirichletEigenvalue_smul_one_unitSquare {c : ℝ} (hc : 0 < c) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    IsDirichletEigenvalue volume unitSquareDomain (fun _ ↦ c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      0 0 (c * (((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * π ^ 2)) := by
  exact (isDirichletEigenvalue_smul_one_iff hc _).mpr
    (isDirichletEigenvalue_laplacian_unitSquare hm hn)

/-- **Isotropic scaling witness on $(0, 1)^2$.** For $c > 0$, $-\mathrm{div}(c I \nabla \cdot)$ on
`unitSquareDomain` has monotone eigenvalues $\kappa_{\mathrm{iso}}(k) = c \kappa_\Delta(k)$ with
$\kappa_{\mathrm{iso}}(0) = 2 c \pi^2$ and $\|S_t\| = e^{-2 c \pi^2 t}$. -/
theorem exists_isotropic_unitSquare_dirichletEigenbasis {c : ℝ} (hc : 0 < c) :
    ∃ (hcoeff : MemLp (zeroEnergyIntegrand (Fin 2) , (fun _ ↦ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
        ⊤ (volume.restrict unitSquareDomain))
      (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
      (hsymm : ∀ u v : W1p0 volume unitSquareDomain 2,
        energyFormH1 (fun _ ↦ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
          (u : W1p volume unitSquareDomain 2) (v : W1p volume unitSquareDomain 2) =
          energyFormH1 (fun _ ↦ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
            (v : W1p volume unitSquareDomain 2) (u : W1p volume unitSquareDomain 2))
      (basis : HilbertBasis ℕ ℝ (LpDom 2 , unitSquareDomain))
      (κ_lap κ_iso : ℕ → ℝ) (u : ℕ → W1p0 volume unitSquareDomain 2),
      Monotone κ_lap ∧ Monotone κ_iso ∧ (∀ k, κ_iso k = c * κ_lap k) ∧
      κ_lap 0 = 2 * π ^ 2 ∧ κ_iso 0 = 2 * c * π ^ 2 ∧
      (∀ k, W1p.value (u k : W1p volume unitSquareDomain 2) = basis k) ∧
      (∀ (k : ℕ) (v : W1p0 volume unitSquareDomain 2),
        energyFormH1 (fun _ ↦ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
          (u k : W1p volume unitSquareDomain 2) (v : W1p volume unitSquareDomain 2) =
          κ_iso k * ⟪W1p.value (u k : W1p volume unitSquareDomain 2),
            W1p.value (v : W1p volume unitSquareDomain 2)⟫_ℝ) ∧
      (∀ t : ℝ≥0, ‖ellipticDirichletSemigroup isBounded_unitSquareDomain nonempty_unitSquareDomain
        hcoeff hcoercive hsymm t‖ = Real.exp (-((t : ℝ) * (2 * c * π ^ 2)))) := by
  have hue := uniformlyEllipticOn_const_smul_one_self (n := Fin 2)
    (unitSquareDomain : Set (Euc 2)) hc
  have hcoeff := memLp_energyIntegrand_of_uniformlyEllipticOn (mu := volume) (c := 0) hue
    aestronglyMeasurable_const aestronglyMeasurable_const (gamma := 0) fun _ _ ↦ by simp
  have hcoercive := isCoercive_energyFormH1L0_of_uniformlyEllipticOn (c := 0)
    isBounded_unitSquareDomain hue aestronglyMeasurable_const aestronglyMeasurable_const
    (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hcoeff
  have hsymm := fun (u v : W1p0 volume unitSquareDomain 2) ↦ energyFormH1_comm_of_isSymm_ae
    (c := 0) (ae_of_all _ fun _ ↦ Matrix.isSymm_one.smul c) (u : W1p volume unitSquareDomain 2) v
  refine (exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone
    isBounded_unitSquareDomain nonempty_unitSquareDomain).elim fun basis hL ↦
    hL.elim fun κ_lap hL ↦ hL.elim fun u hL ↦ ?_
  have hmono_lap := hL.2.1; have hleast := hL.2.2.2.1; have hval := hL.2.2.2.2.1
  have heig := hL.2.2.2.2.2.1
  have hfirst_lap : κ_lap 0 = 2 * π ^ 2 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨v, hv, hveq⟩ := (isDirichletEigenvalue_iff _).1
        (isDirichletEigenvalue_laplacian_unitSquare one_pos one_pos)
      have hv_ne : W1p.value (v : W1p volume unitSquareDomain 2) ≠ 0 := fun h0 ↦
        hv (Subtype.ext (W1p.ext_value (h0.trans (by rw [← W1p0.valueL_apply, map_zero]))))
      have h1 := hleast.1 v; have h2 := hveq v
      rw [real_inner_self_eq_norm_sq, Nat.cast_one, one_pow] at h2
      nlinarith only [h1, h2, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv_ne)]
    · have hEig0 : IsDirichletEigenvalue volume unitSquareDomain (fun _ ↦ 1) 0 0 (κ_lap 0) :=
        (isDirichletEigenvalue_iff _).2 ⟨u 0, fun h0 ↦ by
          have hb0 : basis 0 = 0 := by
            rw [← hval 0, h0, Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
          have h1 := basis.orthonormal.1 0; rw [hb0, norm_zero] at h1; norm_num at h1, heig 0⟩
      rw [unitSquareDomain_def] at hEig0
      have hbox := (isLeast_isDirichletEigenvalue_laplacian_openBox (a := fun _ : Fin 2 ↦ (0 : ℝ))
        (b := fun _ ↦ 1) (fun _ ↦ zero_lt_one)).2 hEig0
      rw [Fin.sum_univ_two] at hbox; simp only [sub_zero, div_one] at hbox; linarith only [hbox]
  let κ_iso : ℕ → ℝ := fun k ↦ c * κ_lap k
  have hmono_iso : Monotone κ_iso := fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hmono_lap hij) hc.le
  have heig_iso : ∀ (k : ℕ) (v : W1p0 volume unitSquareDomain 2),
      energyFormH1 (fun _ ↦ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        (u k : W1p volume unitSquareDomain 2) (v : W1p volume unitSquareDomain 2) =
        κ_iso k * ⟪W1p.value (u k : W1p volume unitSquareDomain 2),
          W1p.value (v : W1p volume unitSquareDomain 2)⟫_ℝ := fun k v ↦
    (energyFormH1_smul_one_eq c _ _).trans
      ((congrArg (c * ·) (heig k v)).trans (by dsimp [κ_iso]; ring))
  have hfirst_iso : firstDirichletEigenvalue hcoeff hcoercive = 2 * c * π ^ 2 := by
    refine (exists_hilbertBasis_nat_isDirichletEigenvalue_monotone hcoeff hcoercive
      isBounded_unitSquareDomain hsymm nonempty_unitSquareDomain).elim fun _ h' ↦
      h'.elim fun _ h' ↦ h'.elim fun _ h' ↦ ?_
    have hcf1 := courantFischer_energyFormH1L0_eq hcoeff hcoercive hsymm hmono_iso hval heig_iso 0
    have hcf2 := courantFischer_energyFormH1L0_eq hcoeff hcoercive hsymm h'.1 h'.2.2.2.1
      h'.2.2.2.2.1 0
    rw [← h'.2.2.1, ← hcf2, hcf1]; dsimp only [κ_iso]; rw [hfirst_lap]; ring
  refine ⟨hcoeff, hcoercive, hsymm, basis, κ_lap, κ_iso, u, hmono_lap, hmono_iso, fun _ ↦ rfl,
    hfirst_lap, by dsimp only [κ_iso]; rw [hfirst_lap]; ring, hval, heig_iso, fun t ↦ ?_⟩
  rw [norm_ellipticDirichletSemigroup, hfirst_iso, neg_mul]
end EllipticPDE
end
